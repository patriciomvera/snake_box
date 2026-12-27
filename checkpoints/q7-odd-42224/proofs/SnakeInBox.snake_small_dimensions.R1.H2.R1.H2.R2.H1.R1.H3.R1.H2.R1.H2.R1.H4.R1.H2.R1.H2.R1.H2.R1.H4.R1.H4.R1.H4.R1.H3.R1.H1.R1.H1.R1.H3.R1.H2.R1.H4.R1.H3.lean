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
private def s2483391 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1105987) (lf 286739) (lf 286739)) (lf 129205167022243) (lf 15570960580) (lf 9298226494919463764140)) (node (node (lf 936845490254913676) (lf 125356405981236) (lf 936845490254913676) (lf 936845490254913676)) (lf 132504104607889) (lf 14698569875) (lf 17114783975)) (node (node (lf 120409073868947) (lf 14362001487) (lf 120409073868947) (lf 120409073868947)) (lf 68723839311931) (lf 121510330736797) (lf 141304358772929)) (node (lf 12013854883) (lf 140200551866543) (lf 1062975421309026468) (lf 3178833))) (node (node (node (lf 11074183301) (lf 16107044871) (lf 11074183301) (lf 11074183301)) (lf 130303739125925) (lf 1679437) (lf 131407411994799)) (node (node (lf 10537312403) (lf 131953610063926) (lf 10537312403) (lf 10537312403)) (lf 12550824099) (lf 6376054867) (lf 16980599003)) (node (node (lf 8117414157133615939732) (lf 125358553464916) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570745373) (lf 123710025195679) (lf 3482023)) (node (lf 11611185285) (lf 141300197744829) (lf 15638257893) (lf 3539301))) (node (node (node (lf 95117487743109) (lf 117658213859356) (lf 95117487743109) (lf 95117487743109)) (lf 11879702699) (lf 647239) (lf 132507192107217)) (node (node (lf 7822230220957683957892) (lf 13087801408) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4228309031) (lf 6241869907) (lf 139105067180221)) (node (node (lf 35736342749213) (lf 126459138850916) (lf 35736342749213) (lf 35736342749213)) (lf 103915996946589) (lf 123710025212065) (lf 3227943)) (node (lf 12282290339) (lf 680003) (lf 16040943787) (lf 3359091))) (node (node (node (lf 1433745) (lf 123156845821996) (lf 1433745) (lf 1433745)) (lf 62125695672337) (lf 16175079633) (lf 1007715)) (node (node (lf 10738647188) (lf 14362001475) (lf 10738647188) (lf 10738647188)) (lf 1531963) (lf 68725987057693) (lf 141304358887647)) (node (lf 123705863938193) (lf 69823216705567) (lf 15504023779) (lf 3440955)) (node (lf 15570698404) (lf 125908377247941) (lf 139104127639781) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 1105999) (lf 1335429) (lf 1335429)) (lf 1053944578930204834) (lf 876623) (lf 69826572574827)) (node (node (lf 82814444134824463330082835) (lf 139650057355316) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959857203) (lf 6241820741) (lf 16577781943)) (node (node (lf 981886983952621714) (lf 15301640271) (lf 981886983952621714) (lf 981886983952621714)) (lf 33539064438813) (lf 8265136760400524181660) (lf 141303419248833)) (node (lf 1351717) (lf 7084410014100092207262) (lf 1612349146651181094) (lf 3424597))) (node (node (node (lf 1105927) (lf 17046683655) (lf 1105927) (lf 1105927)) (lf 130304812884109) (lf 14832771277) (lf 8855513644349823500462)) (node (node (lf 117108525670547) (lf 13087752250) (lf 117108525670547) (lf 117108525670547)) (lf 4094074917) (lf 122609976533143) (lf 17114816699)) (node (node (lf 6375858207) (lf 139652204838996) (lf 6375858207) (lf 6375858207)) (lf 139101174472891) (lf 140202699612375) (lf 3244303)) (node (lf 15369281669) (lf 141300197728433) (lf 16175145189) (lf 3457383))) (node (node (node (lf 112711552966797) (lf 131951865233436) (lf 112711552966797) (lf 112711552966797)) (lf 11745452199) (lf 1695943) (lf 132507191877809)) (node (node (lf 12282159251) (lf 117660629778496) (lf 12282159251) (lf 12282159251)) (lf 105015642742935) (lf 14967087323) (lf 139104127525053)) (node (node (lf 53330676293661) (lf 131956831289446) (lf 53330676293661) (lf 53330676293661)) (lf 7084401006900703232156) (lf 141302345474209) (lf 3457325)) (node (lf 15503646887) (lf 1728707) (lf 68727060930667) (lf 3449251))) (node (node (node (lf 1695903) (lf 138550008840236) (lf 1695903) (lf 1695903)) (lf 106114751783085) (lf 8855446076609906966672) (lf 1666398938913718322)) (node (node (lf 1269787) (lf 15301640259) (lf 1269787) (lf 1269787)) (lf 105016045559979) (lf 139103322218715) (lf 140203773386943)) (node (lf 15101075617) (lf 106115691405495) (lf 15504007331) (lf 3522881)) (node (lf 58826892337187) (lf 1630279) (lf 132507057823917) (lf 10469212167)))) (node (node (node (node (lf 1335443) (lf 14362001415) (lf 1335443) (lf 1335443)) (lf 24741897609229) (lf 1794253) (lf 110620845065368920025317422)) (node (node (lf 10403111059) (lf 13087719478) (lf 10403111059) (lf 10403111059)) (lf 3959840787) (lf 121510330785941) (lf 8389615723)) (node (node (lf 121506572230805) (lf 16107044943) (lf 121506572230805) (lf 121506572230805)) (lf 35738221977629) (lf 9298167940976408625308) (lf 3162371)) (node (lf 10773132750418740527108) (lf 1581121) (lf 131407143297191) (lf 3318163))) (node (node (node (lf 1237127) (lf 100066027552796) (lf 1237127) (lf 1237127)) (lf 8707709976289488486540) (lf 15906480325) (lf 62129856946257)) (node (node (lf 14295474325) (lf 117660227125306) (lf 14295474325) (lf 14295474325)) (lf 103915996881045) (lf 1108007568553951382) (lf 1711436586065690716)) (node (node (lf 14966595743) (lf 131955757547606) (lf 14966595743) (lf 14966595743)) (lf 103916399599773) (lf 9371954918371161129118) (lf 3227927)) (node (lf 125906229436549) (lf 1153027620231151792) (lf 7449960547) (lf 3260783))) (node (node (node (lf 918828892453732493) (lf 100067101294636) (lf 918828892453732493) (lf 918828892453732493)) (lf 16040452263) (lf 62128917192781) (lf 141303419347121)) (node (node (lf 14429905047) (lf 131954281152576) (lf 14429905047) (lf 14429905047)) (lf 1107989974220161174) (lf 14967070931) (lf 1139548160517701820)) (node (node (lf 123705863954589) (lf 139654083887216) (lf 123705863954589) (lf 123705863954589)) (lf 9298023808193998979228) (lf 9445746397716005126304) (lf 3375413)) (node (lf 11879637157) (lf 46734412128261) (lf 68727060930637) (lf 3391869))) (node (node (node (lf 3288604689) (lf 105565196386356) (lf 3288604689) (lf 3288604689)) (lf 12953460909) (lf 5704933395) (lf 2023603)) (node (node (lf 50029725442067) (lf 16107044931) (lf 50029725442067) (lf 50029725442067)) (lf 9224227824150620029082) (lf 139103053766813) (lf 9445881521099197104318)) (node (lf 2617548835) (lf 106115691372719) (lf 1603340847750594628) (lf 3227975)) (node (lf 102816082665643) (lf 14027382981) (lf 139104127590605) (lf 12080021511)))) (node (node (node (node (lf 1089541) (lf 15301640199) (lf 1089541) (lf 1089541)) (lf 59927477723173) (lf 1794243) (lf 140203907735783)) (node (node (lf 29139004465171) (lf 117659958689846) (lf 29139004465171) (lf 29139004465171)) (lf 12148170899) (lf 117112082825364) (lf 8523833435)) (node (node (lf 121506572181645) (lf 17046683727) (lf 121506572181645) (lf 121506572181645)) (lf 68723839311901) (lf 69825498701855) (lf 3293443)) (node (lf 99517413499043) (lf 4362575921) (lf 9076843046387410583718) (lf 3375461))) (node (node (node (lf 24740957921293) (lf 13087506460) (lf 24740957921293) (lf 24740957921293)) (lf 3288719399) (lf 15906480269) (lf 1657386792661942320)) (node (node (lf 99516339626117) (lf 131953878499386) (lf 99516339626117) (lf 99516339626117)) (lf 846776247694688404) (lf 712789) (lf 1711436585126035516)) (node (node (lf 12819095703) (lf 126458870415456) (lf 12819095703) (lf 12819095703)) (lf 139101174472885) (lf 6510338129) (lf 3277089)) (node (lf 56628540203047) (lf 1153027620096835744) (lf 16846266603) (lf 3408241))) (node (node (node (lf 647215) (lf 11543371820) (lf 647215) (lf 647215)) (lf 62125695688749) (lf 12396644407632502292496) (lf 8892402629997261095088)) (node (node (lf 7896026205551422750854) (lf 1597519) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4362526773) (lf 1810525) (lf 1720444884832075838)) (node (lf 10805813393) (lf 69823350956079) (lf 6913040483) (lf 3359031)) (node (lf 127555161342116) (lf 15369609413) (lf 110016824868412175078228012) (lf 3506557))) (node (node (node (lf 14026940557) (lf 13893009460) (lf 14026940557) (lf 14026940557)) (lf 132504104607917) (lf 14698586323) (lf 1859795)) (node (node (lf 102815008792731) (lf 17046683715) (lf 102815008792731) (lf 102815008792731)) (lf 1548349) (lf 139103322218701) (lf 141304359002337)) (node (lf 11476967587) (lf 140200686117023) (lf 130307497435301) (lf 3244363)) (node (lf 129205167038635) (lf 13960265924) (lf 9298240007368016167116) (lf 12483354682))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1597575) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 837765199746654370) (lf 647245) (lf 9298240007367613317292)) (node (node (lf 1204243) (lf 126455917625396) (lf 1204243) (lf 1204243)) (lf 8855301943827497320592) (lf 8043744303020015894674) (lf 17114783959)) (node (node (lf 837756402579759250) (lf 14362992726) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064504365) (lf 139103053717661) (lf 141304224686305)) (node (lf 15235080355) (lf 140200551866527) (lf 1062977070777794724) (lf 3244369))) (node (node (node (lf 13221666949) (lf 16107233392) (lf 13221666949) (lf 13221666949)) (lf 130304812916909) (lf 5436448837) (lf 140203773485231)) (node (node (lf 12147925139) (lf 138550679928886) (lf 12147925139) (lf 12147925139)) (lf 12550824083) (lf 5839151175) (lf 16980598971)) (node (node (lf 8117414157133615939724) (lf 126458065109076) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557187765) (lf 140202833862871) (lf 3547567)) (node (lf 15369347237) (lf 141300197744817) (lf 16175145191) (lf 3359079))) (node (node (node (lf 95118293082253) (lf 123155772080156) (lf 95118293082253) (lf 95118293082253)) (lf 11879702695) (lf 778319) (lf 132507192107185)) (node (node (lf 1237015) (lf 12885549120) (lf 1237015) (lf 1237015)) (lf 11437260579116744491030) (lf 6241869851) (lf 141304224653533)) (node (node (lf 53328528793629) (lf 131956697071716) (lf 53328528793629) (lf 53328528793629)) (lf 139100905971885) (lf 123710025113761) (lf 3309863)) (node (lf 15503515811) (lf 811075) (lf 15772442795) (lf 3391859))) (node (node (node (lf 1302663) (lf 125355869110316) (lf 1302663) (lf 1302663)) (lf 62126769446929) (lf 15101206673) (lf 1007667)) (node (node (lf 1228948) (lf 14362894422) (lf 1228948) (lf 1228948)) (lf 94905178124558541550665770) (lf 68725718556701) (lf 141304358887615)) (node (lf 123708011454621) (lf 69823216672815) (lf 15772459235) (lf 3277119)) (node (lf 1400875) (lf 117111747289221) (lf 130307900350637) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 1695879) (lf 1597573) (lf 1597573)) (lf 1053944579064422562) (lf 12175328519692063703106) (lf 69826572574823)) (node (node (lf 10134659219) (lf 102266795671606) (lf 10134659219) (lf 10134659219)) (lf 3959873587) (lf 5704818709) (lf 16577650871)) (node (node (lf 1286173) (lf 15302516836) (lf 1286173) (lf 1286173)) (lf 68723570860077) (lf 9298167940976811344028) (lf 1157564759124345056)) (node (lf 55528357404707) (lf 9371810785588751483038) (lf 1612345298024710182) (lf 3211615))) (node (node (node (lf 188423) (lf 17046757502) (lf 188423) (lf 188423)) (lf 6936768500368374268044) (lf 15906513101) (lf 9372026984762365821102)) (node (node (lf 117110136283283) (lf 12482895930) (lf 117110136283283) (lf 117110136283283)) (lf 11363464594523139899412) (lf 135804116066455) (lf 16846250171)) (node (node (lf 10805829787) (lf 123159664394326) (lf 10805829787) (lf 10805829787)) (lf 103916399665325) (lf 140202699612319) (lf 3260687)) (node (lf 99517413499013) (lf 141300197728417) (lf 16175145189) (lf 3195245))) (node (node (node (lf 774704907479523460) (lf 138548935098396) (lf 774704907479523460) (lf 774704907479523460)) (lf 12819226795) (lf 1827023) (lf 141303419347177)) (node (node (lf 14429642899) (lf 123158187999296) (lf 14429642899) (lf 14429642899)) (lf 135802505322647) (lf 14832853203) (lf 1153060609606910172)) (node (node (lf 10625756967207516225552) (lf 138553901154406) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 9298023808194401697948) (lf 1153045214564942032) (lf 3522861)) (node (lf 127005875298467) (lf 1859779) (lf 68726792478821) (lf 3187075))) (node (node (node (lf 1695919) (lf 139649520484396) (lf 1695919) (lf 1695919)) (lf 12953460911) (lf 1728595) (lf 2056439)) (node (node (lf 17044376608787) (lf 15302418532) (lf 17044376608787) (lf 17044376608787)) (lf 105015911211163) (lf 123709890977949) (lf 9445881521099734106334)) (node (lf 123708011454609) (lf 106115691405487) (lf 15772442787) (lf 3547567)) (node (lf 58827831877675) (lf 12027664488512300269574) (lf 139104396091597) (lf 10470088732)))) (node (node (node (node (lf 1597587) (lf 14362402902) (lf 1597587) (lf 1597587)) (lf 33538393350181) (lf 1925325) (lf 132507192090855)) (node (node (lf 12013723795) (lf 12214460470) (lf 12013723795) (lf 12013723795)) (lf 12282405043) (lf 121510330671253) (lf 8389615707)) (node (node (lf 121508719730843) (lf 16107823216) (lf 121508719730843) (lf 121508719730843)) (lf 68723839311925) (lf 1826911) (lf 3195139)) (node (lf 11611185315) (lf 4362592317) (lf 9076870068535266394310) (lf 3342687))) (node (node (node (lf 1368199) (lf 102265050841116) (lf 1368199) (lf 1368199)) (lf 8707709974640019669132) (lf 13758931085) (lf 1657386792662171728)) (node (node (lf 12147925125) (lf 123157785346106) (lf 12147925125) (lf 12147925125)) (lf 103366241173668) (lf 1108003719927611542) (lf 1711436586065690684)) (node (node (lf 10671579287) (lf 138552827412566) (lf 10671579287) (lf 10671579287)) (lf 139100906021037) (lf 9371950412022486253726) (lf 3195163)) (node (lf 8412526040113556504708) (lf 1153027620231151776) (lf 7449960491) (lf 3285391))) (node (node (node (lf 918828892453707908) (lf 102266124582956) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040583343) (lf 53331750395921) (lf 132507057660081)) (node (node (lf 100615985488019) (lf 138551351017536) (lf 100615985488019) (lf 100615985488019)) (lf 1107986125593821334) (lf 16846151899) (lf 1153060608667254972)) (node (node (lf 12953329823) (lf 139654889193596) (lf 12953329823) (lf 12953329823)) (lf 1564735) (lf 1153045214564843680) (lf 3424565)) (node (lf 15637733541) (lf 55531042021381) (lf 68727060930605) (lf 3416479))) (node (node (node (lf 5436088337) (lf 12080144436) (lf 5436088337) (lf 5436088337)) (lf 11879686289) (lf 6107586579) (lf 2056419)) (node (node (lf 50031738724379) (lf 16107724912) (lf 50031738724379) (lf 50031738724379)) (lf 9224227824150619963546) (lf 123709890928845) (lf 9445881518900173848766)) (node (lf 2885984291) (lf 106115691372703) (lf 1603340847750594596) (lf 3293511)) (node (lf 129204361732267) (lf 15637995717) (lf 139104127590573) (lf 12080701492)))) (node (node (node (node (lf 4630814725) (lf 15301927012) (lf 4630814725) (lf 4630814725)) (lf 90673421238059478307651620) (lf 1925315) (lf 132507192058031)) (node (node (lf 29139004465157) (lf 123157516910646) (lf 29139004465157) (lf 29139004465157)) (lf 12550856883) (lf 990909030104334484) (lf 8523833403)) (node (node (lf 121508719730837) (lf 17047347326) (lf 121508719730837) (lf 121508719730837)) (lf 33538661785629) (lf 105784551419033653416149022) (lf 3326211)) (node (lf 125905692565667) (lf 11806208975238779502624) (lf 9076870068535266164902) (lf 3391845))) (node (node (node (lf 42333143965709) (lf 10469629980) (lf 42333143965709) (lf 42333143965709)) (lf 7449485359) (lf 8707854109071898083468) (lf 1657386792527724592)) (node (node (lf 117108525670533) (lf 138550948364346) (lf 117108525670533) (lf 117108525670533)) (lf 103366241058964) (lf 794711) (lf 141304224768237)) (node (node (lf 14966579351) (lf 131956428636256) (lf 14966579351) (lf 14966579351)) (lf 106115557073053) (lf 6510223393) (lf 3309861)) (node (lf 10846928735012479320070) (lf 1597507) (lf 15906726059) (lf 3441009))) (node (node (node (lf 9961593105864873607174) (lf 13892943916) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446959) (lf 15101206733) (lf 9445818464107209818288)) (node (node (lf 10805764245) (lf 1695939) (lf 10805764245) (lf 10805764245)) (lf 450613) (lf 68725987057755) (lf 1720444884831944766)) (node (lf 12953329821) (lf 69823350956063) (lf 6778806307) (lf 3473719)) (node (lf 127555161342116) (lf 15369674949) (lf 132507057873125) (lf 3539325))) (node (node (node (lf 11879587985) (lf 116560312827956) (lf 11879587985) (lf 11879587985)) (lf 12953460881) (lf 14295916691) (lf 1859763)) (node (node (lf 102814874558611) (lf 17047249022) (lf 102814874558611) (lf 102814874558611)) (lf 35738222026805) (lf 123709890863261) (lf 141304359002305)) (node (lf 12013838499) (lf 105015911309487) (lf 1062977070778040516) (lf 3342667)) (node (lf 102816082649251) (lf 127557309087940) (lf 9298240007368016167084) (lf 12885426183))))) (node (node (node (node (node (lf 1106053) (lf 647175) (lf 1106053) (lf 1106053)) (lf 1053937981860438178) (lf 745549) (lf 1957999)) (node (node (lf 1812127763) (lf 131953475846196) (lf 1812127763) (lf 1812127763)) (lf 1466419) (lf 1744981) (lf 17114783927)) (node (node (lf 981871590655615122) (lf 15033172047) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064504349) (lf 139103053652125) (lf 141304224686273)) (node (lf 15235113123) (lf 140200551833775) (lf 1892455) (lf 3342673))) (node (node (node (lf 13221798021) (lf 16912449543) (lf 13221798021) (lf 13221798021)) (lf 130304812884133) (lf 100344827939109294114897932) (lf 140203773452463)) (node (node (lf 14295408787) (lf 139650191573046) (lf 14295408787) (lf 14295408787)) (lf 6863008549520194945170) (lf 6376054855) (lf 17114816747)) (node (node (lf 8117414157133615890572) (lf 131955623329876) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557187757) (lf 123710025162911) (lf 3162383)) (node (lf 12148056197) (lf 141300197744801) (lf 16175145191) (lf 3408231))) (node (node (node (lf 112711552868493) (lf 125354795368476) (lf 112711552868493) (lf 112711552868493)) (lf 12819243183) (lf 909391) (lf 141303419363561)) (node (node (lf 10256777031044682629126) (lf 13893107776) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 105015642841255) (lf 6376087579) (lf 141304224653501)) (node (node (lf 35736342732817) (lf 138553766936676) (lf 35736342732817) (lf 35736342732817)) (lf 139100905971869) (lf 141302345474257) (lf 3195179)) (node (lf 12282355879) (lf 1614019) (lf 9224444023324234498218) (lf 3424627))) (node (node (node (lf 1433735) (lf 126455380754476) (lf 1433735) (lf 1433735)) (lf 11215908654132681342992) (lf 16174948497) (lf 811091)) (node (node (lf 1310870) (lf 15033172035) (lf 1310870) (lf 1310870)) (lf 94905178124558541550665754) (lf 68725718491165) (lf 141304358756543)) (node (lf 12953329809) (lf 69823216672799) (lf 15369789603) (lf 3350935)) (node (lf 32438747504683) (lf 125908377182341) (lf 139104127639725) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 14227767303) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 1695949) (lf 62129856897071)) (node (node (lf 10403094675) (lf 105565330604086) (lf 10403094675) (lf 10403094675)) (lf 3691405331) (lf 12544200348022960848916) (lf 2056315)) (node (node (lf 85837127663781805736280084) (lf 15435874383) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570860061) (lf 9298167940976811278492) (lf 1157564759124345024)) (node (lf 55528894341157) (lf 9371810785588483047582) (lf 1612349146650951718) (lf 3244383))) (node (node (node (lf 319495) (lf 94568469331996) (lf 319495) (lf 319495)) (lf 8707709976289488486564) (lf 14027432077) (lf 9372022478413690945710)) (node (node (lf 10537312389) (lf 13893058618) (lf 10537312389) (lf 10537312389)) (lf 103915996995749) (lf 1108007568553951430) (lf 16846119099)) (node (node (lf 10805829783) (lf 125358687682646) (lf 10805829783) (lf 10805829783)) (lf 103916399665309) (lf 140202699579551) (lf 3326223)) (node (lf 125906229502117) (lf 141300197630113) (lf 1908965) (lf 3211631))) (node (node (node (lf 918820095555379332) (lf 139648446742556) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040452267) (lf 1958095) (lf 132507057856689)) (node (node (lf 12282224791) (lf 125357211287616) (lf 12282224791) (lf 12282224791)) (lf 855784546461073558) (lf 16846135515) (lf 1153060609606910140)) (node (node (lf 10805829789) (lf 139653412798566) (lf 10805829789) (lf 10805829789)) (lf 9298023808194401632412) (lf 1013431976714698912) (lf 3178801)) (node (lf 127005875364007) (lf 1613893) (lf 68727060930661) (lf 3219847))) (node (node (node (lf 927837191354318982) (lf 100067638165556) (lf 927837191354318982) (lf 927837191354318982)) (lf 16174686383) (lf 5839167571) (lf 2023651)) (node (node (lf 32437673631771) (lf 15435874371) (lf 32437673631771) (lf 32437673631771)) (lf 7010609527555859234970) (lf 139103053766869) (lf 9445881521099734106302)) (node (lf 8265006124671624773776) (lf 106115691405471) (lf 8634112179769926238370) (lf 3178821)) (node (lf 10994736874783114616866) (lf 15503909063) (lf 139104396091565) (lf 11543085063)))) (node (node (node (node (lf 1597603) (lf 15033171975) (lf 1597603) (lf 1597603)) (lf 59926672416805) (lf 1794255) (lf 140203907735787)) (node (node (lf 7748434236364146507923) (lf 13893025846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550840499) (lf 120960574963908) (lf 8389615675)) (node (node (lf 88521223348365) (lf 16912449615) (lf 88521223348365) (lf 88521223348365)) (lf 35738221912093) (lf 69825498701915) (lf 3227907)) (node (lf 12148056227) (lf 4362592305) (lf 9076870068535266394278) (lf 3490145))) (node (node (node (lf 1630343) (lf 105563585773596) (lf 1630343) (lf 1630343)) (lf 8707709976289488437388) (lf 15906611405) (lf 1657386792662171696)) (node (node (lf 14295408773) (lf 125356808634426) (lf 14295408773) (lf 14295408773)) (lf 103366241173652) (lf 1108007568553853078) (lf 1711436586065559612)) (node (node (lf 12819095707) (lf 139652339056726) (lf 12819095707) (lf 12819095707)) (lf 106115557138605) (lf 1843297) (lf 3244315)) (node (lf 1368103) (lf 9445602264933595480224) (lf 16040960235) (lf 3342703))) (node (node (node (lf 647185) (lf 105564659515436) (lf 647185) (lf 647185)) (lf 8781505959783715651750) (lf 62127843418129) (lf 9445818464107210014928)) (node (node (lf 118209782145171) (lf 139650862661696) (lf 118209782145171) (lf 118209782145171)) (lf 1107989974220062870) (lf 14967070875) (lf 2089087)) (node (lf 15100813471) (lf 69823350956091) (lf 1153045214430625952) (lf 3473717)) (node (lf 15637815461) (lf 11953868503918561476612) (lf 68726792429613) (lf 3441021))) (node (node (node (lf 5436219409) (lf 13087703092) (lf 5436219409) (lf 5436219409)) (lf 16174686381) (lf 102157552558725185994768402) (lf 2056403)) (node (node (lf 10404368998033204142098) (lf 16912449603) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9224218816401005428890) (lf 139103322218709) (lf 9408965512754617893054)) (node (lf 3422904355) (lf 140200686117047) (lf 1603336999258325028) (lf 3342663)) (node (lf 102815948431523) (lf 15638077637) (lf 130307497500845) (lf 12214255623)))) (node (node (node (node (lf 10000375941) (lf 15435874311) (lf 10000375941) (lf 10000375941)) (lf 90673421238059478307602444) (lf 1925339) (lf 140203907735727)) (node (node (lf 46731190509573) (lf 125356540198966) (lf 46731190509573) (lf 46731190509573)) (lf 12282388643) (lf 120960574849172) (lf 17114833147)) (node (node (lf 121508719730829) (lf 117661971955796) (lf 121508719730829) (lf 121508719730829)) (lf 68723570810925) (lf 123710025195735) (lf 3350935)) (node (lf 125906229436579) (lf 106115691421873) (lf 9076870067985174806694) (lf 3424613))) (node (node (node (lf 24740957888517) (lf 13892812828) (lf 24740957888517) (lf 24740957888517)) (lf 7449468971) (lf 1695823) (lf 132507192107241)) (node (node (lf 117110136348821) (lf 139650460008506) (lf 117110136348821) (lf 117110136348821)) (lf 1499191) (lf 794709) (lf 141304224768189)) (node (node (lf 14966841503) (lf 138553498501216) (lf 14966841503) (lf 14966841503)) (lf 139101174472877) (lf 12986944728738600452128) (lf 3162407)) (node (lf 10847144907794593103878) (lf 565315) (lf 16040943843) (lf 3457393))) (node (node (node (lf 1187975) (lf 116559775957036) (lf 1187975) (lf 1187975)) (lf 35737416605713) (lf 16174948557) (lf 9445818464106941382832)) (node (node (lf 10738647188) (lf 14227767363) (lf 10738647188) (lf 10738647188)) (lf 532535) (lf 68725987057749) (lf 1720444884026638398)) (node (lf 15100813469) (lf 69823216705591) (lf 7181492323) (lf 3359035)) (node (lf 15570616484) (lf 14295801989) (lf 139104396091627) (lf 3359103))) (node (node (node (lf 14027071633) (lf 117659824472116) (lf 14027071633) (lf 14027071633)) (lf 16174817457) (lf 14698602707) (lf 1728691)) (node (node (lf 120409073885339) (lf 14227767375) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026797) (lf 139103322218653) (lf 141304358904033)) (node (lf 15235063971) (lf 105015911309471) (lf 1062977070778040484) (lf 3457357)) (node (lf 129204361715875) (lf 15570878660) (lf 8855504637150434525356) (lf 12886007872))))) (node (node (node (node (node (lf 1204357) (lf 1695751) (lf 1204357) (lf 1204357)) (lf 1053944579064430763) (lf 745551) (lf 62129856929895)) (node (node (lf 3422773267) (lf 138550545711156) (lf 3422773267) (lf 3422773267)) (lf 3691421747) (lf 5704933445) (lf 16577781975)) (node (node (lf 981886983952629915) (lf 15034081376) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570860085) (lf 9298167940976811344076) (lf 141304224555201)) (node (lf 8338730055520019054755) (lf 140200551833759) (lf 1612349146651181126) (lf 3342675))) (node (node (node (lf 882795696851353733) (lf 16912539772) (lf 882795696851353733) (lf 882795696851353733)) (lf 130303739076749) (lf 14027432133) (lf 9372026984762366017742)) (node (node (lf 99516339626131) (lf 105565599039546) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 118211661586583) (lf 17114816731)) (node (node (lf 6375596059) (lf 138552693194836) (lf 6375596059) (lf 6375596059)) (lf 106115557187741) (lf 140202833862815) (lf 3211535)) (node (lf 15369412773) (lf 106115557105825) (lf 1908967) (lf 3424615))) (node (node (node (lf 95118293049477) (lf 126454307012636) (lf 95118293049477) (lf 95118293049477)) (lf 16040468655) (lf 1712335) (lf 141303419363505)) (node (node (lf 10671546515) (lf 116561118134336) (lf 10671546515) (lf 10671546515)) (lf 100617327796375) (lf 6107586587) (lf 141304224522429)) (node (node (lf 53328528777233) (lf 139653278580836) (lf 53328528777233) (lf 53328528777233)) (lf 139100905906333) (lf 123709890896033) (lf 3244331)) (node (lf 15503581351) (lf 1630403) (lf 1941613) (lf 3252619))) (node (node (node (lf 1433759) (lf 131952938975276) (lf 1433759) (lf 1433759)) (lf 11879702701) (lf 132506252353681) (lf 811059)) (node (node (lf 1310868) (lf 15033983072) (lf 1310868) (lf 1310868)) (lf 94905178115550791936065562) (lf 123709890978005) (lf 140204578824383)) (node (lf 15100813457) (lf 96111964126363120197550110) (lf 15772475619) (lf 3408193)) (node (lf 32438613270563) (lf 8412670172895966150788) (lf 139104396091621) (lf 3539327)))) (node (node (node (node (lf 1335431) (lf 14228185172) (lf 1335431) (lf 1335431)) (lf 26941055131685) (lf 1679555) (lf 69826572574767)) (node (node (lf 12013707411) (lf 12214362166) (lf 12013707411) (lf 12013707411)) (lf 3959840803) (lf 121510330785989) (lf 8523849851)) (node (node (lf 85837127663781805736230924) (lf 15436734566) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738221977645) (lf 9298154428528259072156) (lf 1157563658807279808)) (node (lf 55528357404677) (lf 9371806279240076607646) (lf 131407277777095) (lf 3277151))) (node (node (node (lf 581639) (lf 98966515908636) (lf 581639) (lf 581639)) (lf 8707655931444491223180) (lf 14832738501) (lf 1974385)) (node (node (lf 12147990677) (lf 116560715481146) (lf 12147990677) (lf 12147990677)) (lf 103915996995733) (lf 999917328870719638) (lf 2072701)) (node (node (lf 12819112095) (lf 126458199326806) (lf 12819112095) (lf 12819112095)) (lf 139100906021045) (lf 8265145767599913156766) (lf 3424531)) (node (lf 125905692565637) (lf 869299194305052832) (lf 1974505) (lf 3244399))) (node (node (node (lf 918828891648401540) (lf 98967589650476) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226791) (lf 1712209) (lf 141303419347153)) (node (node (lf 14429708439) (lf 126456722931776) (lf 14429708439) (lf 14429708439)) (lf 1107989974220161190) (lf 14832853147) (lf 1153060609606779068)) (node (node (lf 106113677910173) (lf 138554572243056) (lf 106113677910173) (lf 106113677910173)) (lf 9298010295745849426076) (lf 1153045214564941984) (lf 3326257)) (node (lf 8486322024707295297670) (lf 55531042086981) (lf 62129722662957) (lf 3375485))) (node (node (node (lf 1187857) (lf 102266661453876) (lf 1187857) (lf 1187857)) (lf 132504104607919) (lf 6107603027) (lf 2023635)) (node (node (lf 32437539397651) (lf 15436636262) (lf 32437539397651) (lf 32437539397651)) (lf 9224227824150620029098) (lf 121510733455517) (lf 9445881521099733975230)) (node (lf 1335331) (lf 140200686117051) (lf 1876069) (lf 3227973)) (node (lf 96218878664867) (lf 8486466157489704943750) (lf 132507057627309) (lf 11543830572)))) (node (node (node (node (lf 873787397950718084) (lf 15033491552) (lf 873787397950718084) (lf 873787397950718084)) (lf 59927477755949) (lf 1925327) (lf 132507192090799)) (node (node (lf 1220629) (lf 116560447045686) (lf 1220629) (lf 1220629)) (lf 12148170915) (lf 120960574963860) (lf 8523833451)) (node (node (lf 121508719763613) (lf 16913129596) (lf 121508719763613) (lf 121508719763613)) (lf 68723839311917) (lf 69825498701911) (lf 3252619)) (node (lf 15369281699) (lf 4362592289) (lf 8781695141208057757862) (lf 3514795))) (node (node (node (lf 1155085) (lf 10469531676) (lf 1155085) (lf 1155085)) (lf 1433647) (lf 14832738445) (lf 13577312605488510795824)) (node (node (lf 14295670933) (lf 126456320278586) (lf 14295670933) (lf 14295670933)) (lf 99517749035156) (lf 6510272597) (lf 14020088513050138345532)) (node (node (lf 14966579355) (lf 125359358771296) (lf 14966579355) (lf 14966579355)) (lf 106115557138589) (lf 6510338141) (lf 3522845)) (node (lf 56628540137507) (lf 1153027620231053472) (lf 15906726115) (lf 3375473))) (node (node (node (lf 647199) (lf 13087637548) (lf 647199) (lf 647199)) (lf 1450033) (lf 62128917192721) (lf 9445818464107210014896)) (node (node (lf 118209782210711) (lf 647235) (lf 118209782210711) (lf 118209782210711)) (lf 9076653868811560468630) (lf 9224371956933029675162) (lf 1720444884832075870)) (node (lf 123708011454623) (lf 69823350956087) (lf 1859683) (lf 3522869)) (node (lf 11812520100) (lf 14295867589) (lf 68726792233005) (lf 3473789))) (node (node (node (lf 10805715085) (lf 12080242740) (lf 10805715085) (lf 10805715085)) (lf 106114751766673) (lf 14430150867) (lf 2056371)) (node (node (lf 87421711769747) (lf 16913031292) (lf 87421711769747) (lf 87421711769747)) (lf 9224227823600260169882) (lf 123709890928797) (lf 141304359002353)) (node (lf 11208532131) (lf 140200686117039) (lf 1603340847750348836) (lf 3195211)) (node (lf 129204227498147) (lf 127557309087940) (lf 139104127393965) (lf 12214919222)))) (node (node (node (node (lf 13221601413) (lf 15436144742) (lf 13221601413) (lf 13221601413)) (lf 97318390292645) (lf 1053962173398220994) (lf 140203773485287)) (node (node (lf 46732801187861) (lf 126456051843126) (lf 46732801187861) (lf 46732801187861)) (lf 12282388627) (lf 1761367) (lf 16980599019)) (node (node (lf 6936696433977169445004) (lf 123159530176596) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570810909) (lf 140202833862875) (lf 3449251)) (node (lf 12148121765) (lf 106115691421857) (lf 15638257893) (lf 3457381))) (node (node (node (lf 42334217805837) (lf 116558702215196) (lf 42334217805837) (lf 42334217805837)) (lf 7449468967) (lf 663631) (lf 141303419363565)) (node (node (lf 117110136283269) (lf 12885450816) (lf 117110136283269) (lf 117110136283269)) (lf 3691405351) (lf 1794139) (lf 139105067180253)) (node (node (lf 1318945) (lf 139653010145376) (lf 1318945) (lf 1318945)) (lf 139101174472861) (lf 123710025212113) (lf 3211559)) (node (lf 11745419427) (lf 581699) (lf 16846282987) (lf 3482023))) (node (node (node (lf 1302673) (lf 117659287601196) (lf 1302673) (lf 1302673)) (lf 62126769446957) (lf 132506252353741) (lf 9445818463007429755056)) (node (node (lf 10738647188) (lf 14228676692) (lf 10738647188) (lf 10738647188)) (lf 532533) (lf 68725987057741) (lf 141304358985951)) (node (lf 106113677893777) (lf 69823216705583) (lf 6913024035) (lf 3391803)) (node (lf 15570698406) (lf 15369543813) (lf 132507057873069) (lf 3383707))) (node (node (node (lf 14027202705) (lf 123157382692916) (lf 14027202705) (lf 14027202705)) (lf 16174686353) (lf 14430134419) (lf 1126035161941164210)) (node (node (lf 120409073901723) (lf 14228774996) (lf 120409073901723) (lf 120409073901723)) (lf 35738222026781) (lf 139103053717709) (lf 141304358904001)) (node (lf 11476983971) (lf 140200551866551) (lf 1044961022799544484) (lf 3490125)) (node (lf 129205167055019) (lf 15570960582) (lf 9298240007368015970476) (lf 1597447))))))
set_option maxRecDepth 524288 in
private def p2483391 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d1612082069687093c1c74b41834e0aca3bcc77908152cfe06884b28ea702443a94b378d3a222425c8b3712692cf60ad8124967719cc2d6857c967303441684b378d3a246c41586770cd60b6c16f88a511aa034451482d106e601b40b280e4966b0f642bd4b3384fa197a598c0c9002d2cbe2fb86d295cb1a7447d891b152a1a7c33a8ae4965b07041674b2b836a162a594c24902fe082a3a9c13302111c861ef857e8e3f1d4c3aa871f0e421f543cf86b70cc215ca4d4c15513512c9e06880e4964b03441694b238ac21a1c1f6859f0b312a4634a835d15221aca590c5a103b12c7e344868b163b248c58dc4b9125d2c662b986610d652c5633f82f708f22c5258bc2ef05da1ab458ac13302092c4e14d836905e12c4604684cf02092c3e0b2827b076d2c3619189fa961706a40ee4b09826206be03d806c833706bc0cd8016960719d45814b078672272a582c3390d9d2c0e24a869f0d420f8420f4b0183520f942bf4aff8c2a2bf62ee865495f7147423e84ac95f3033403649af935e1d7257bc47909292bd6136806c95e7158c2bd4af187b62bbe05a849895db0f741fe4aeb8c3207242ca4ae592f62b92530c69d14c12ba62d7865e95cf12a41fc4ae587ae1252571c28104de01b2570c46500d92b7e1f684b495bb01ec123806c95b715642b94ad988ae18ea56bc5a707dd2b5634786b292db0a2418382ab12da1aca569c69b05c52b4633186da959f2494381891e959b1874136865c9597056c0ae88ca9593094412381de958f1f243c44aad84e22ab2562cabb00da03e41be82f0957707c455d4ac3849e077a560c60b0c65272e37d89ca957f15942be4abd8eee102a55dc37b05dd2ae64f38816956f24f418b8860956b1a141684a5d91b62972559c381070601b2558c4bd11952abe29186830ddd26e614e89b8955b064c0eb4aab83ea0bd2554c0b10a062a9e23b849694bb28942d68a5c946b0dac51a4aa5897a241a551c5170db529ee09582f105ea04bc53d4aa184ce01b254fc37f05a12a760e2837b05992a6e33c84969533029c15a4a9788b6155254ac69f0d42107a549c0b101b92a4636d8a8f937e1f3a546c37706f201b2545c1df02ee07824eac9d50f452a261b482d0950f07041694a85838a01b2541c1f504592a0613681de94ff09d40d181e094fb05740724a7b849601b253cc19703b929de1a18a7583320ae2539c19914c929c62f3857c94df067c536c27503c129ae342838705a129a6218842f0d95299e0e481dc94cb0d0c1594a638d3a1b2a530c6190dd9297e34086ee94bb1034223844907ce0fe252dc6a905ed296625c887c94af0fb434384b294ab1a3c2ea86b294a7029423d849894a31a5435a4a4f85a2293633582f094970cd41594749843a1d243594a498f7e1f5a523c3db0afd291625c88c89487070414e82d2948306fc0eb4a3f8382075a2bac5590ae928f61ba86850dd928ee50b8016947325fc2ba4a37845608b421c804c946b0db40364a29838a28a41b88a338ce20b52518c017145f070414e82cc945b0914515c12f00d928a61b882cc944f09ac0e281de944b111c22483fe8e471c8c39b4a23897a205a3a4c7d70f7e1d22510c26b00d9287e3dc879b8fa61e6a50ec4bd10f5286e0f081df02ee06ca50cc1950565285e1e283c707f928561b782f094270a5c1594a1186720aca507c479092d28361ff83fd084e0f9a4fac6790aca27d424c4a0b8bd209e4504c4610e12197a503c29901460ad2502ca0504e209d44684a0590aa09f44334a0384e2067c0eb4a01814a038a4ffc7cd0e8927f61ec858093f70a5415948df91be005a4fcc46107fd27de230855493eb029400b49f388f602524f8c3db0b5a0ff24f7c7c90f3927b645487f9002d27ae37c88ca93d323340b4893693cf05a407249e58e0e15524f1c27d0cad278605b80e293bf16b40d381dc93bb1a0c37549db84fa19724ecc1370209275e05b8671056927563ef87b693a70d7436d49d180b6102c39387cd0eed273e20e850c939b140c36749cb8d3a1b323cac7970f29272623b84b2938f26343dc49c5937e1eda4e1c29901560ad23d3c7c90f4d270606482d0937f1f7c3ee49bd8d4619fa4ddc5610b4216524dcc29f002d26de28186d0936b13ec275841e93671c8c3ab49b188ee12b23e0c6690d6a1f044d7c7df0f9d26b6052847b092d26ae27186b49353059c03649a78f8219a24d2c27d02a60eda4d1c0bd0571268600c8002933f02dc15d471d80b61c74396499d836a075a4cdc043010126660bf81ce932f055c0b5806c932b09f40ec499384fe077a4b6c96d0fa926460b38552931f08d4118817904151d9e3b3898d8fa61f424c5c1a7056d26262c48799130f1f7c3d147598fbe1d624c2c10f021a00f407780ed1307000c02d87130f9a1c9a4c0c0030e2f1c5c38a497f8eaa25f63df879e8ed31c8c3b4497b89da13fc20f497986ea0dfc1a4497789d213e420f49758006102c38a87c70ef125ce27a86ca92e30ce4366496f883a143a4b6c71f0ea525ae34a86b28e37000c38e871a92d31c943e5874c92cf067c159416186620bac118415182c205440364965832a069400b49638b4a25860e481de92bf106c00b41b9837218342c4495d923a12ec48f495b87b612524acc8990976226a4abc2b3056a028c0598195002d25563fb82dd0ff9) (q (ReplayFast.packedGroup 6 0xbcc33b82ec83b712140ed87628a2312f4288479d881a105428347638d5e2e4c285827d0b5e1f420edc1db0ec51e263ce8a5c83b71c2423082790f1216bc32e8a0b1762001400581a114ba076c264825117452ec623085af0cbe10d42428bb087cf0f141f34bb18f3a0f9c200476388c21c2424286af10ae1fbc42d84b910be1e142a984c90a4a2b8c3b14baf8972217a5d5c325136b0dbc1da48a9915226d44194b9f8b46186432e4b638216143a3c4c2790b5e2e5a3b1c5af14b90d9e06584b0823b04741b3876316f604741b3876309b2235418e868f0d6a1f543e4878909b212f425c88cb11921184068868b173e038c5b183cd012e12325b1c8c508d611b446480d109622d8c0724a8585a20b3c0668a84973716ac2c14b598192037252ec65d0cbe10d42da841e8ec71abc2428785097a29742d7876296a70da41a74a5d8a162e4c40b85af04fa2d623e8c1df00662d623b1c70908c2154c22584c904fa0edc32e865f027a10d42da85330ec6107a3c2c15b02d2142a396c02101810d9e1b388d1097a12e449d893102d20b6c59388a0880b0d4c30286d886cf12e426c811d06ce1abc2428405097a24ac2d3868707da2e8428384cb899613242564405863a174c35c87d10fa61ee43e787df0fba12e425e85d3102a241449f89390d1e10121b3c4d9063a174c35c87d10fa61ee43e787df0fba047429a83670ff6230c46a868f0e5a233c25c84048e5b0d9c3fe88c51182169c522868707da2bec5d083ff16a6107c29f84630c422e6c25a44058c161b5c36c86330c6a04a403a825900b61cb43b287930f0a146c202845886cf047424283670972136418e85d30d7205a452e8ba90fb61dac3ab820d0d5e0a9c49a88e30d1e039c072808b175603040118b79089e15142318bad069e28d41db825716a12eb61d983b9027228825d5c16901ca039c045809711c613ec275811b022202b420f801705b622640e08b6111622e040c4818d03ba16b44964367890a05a452e876306cd2976357840d082a143c52e80ad01cd2ea601889e68ec7279c06882db11210d9e26c831d0ba61ae43e887d30f721f3c3ef87dd023a0a9c16d89e701a205a407385d30d5e22943fa88930d1e2ea436b86d9025218d41a9820d04ae098412c83af00b6046c395834f0f660b843b1836697531814305889f0d0e169c1f68b53174310bc1fe4a5f86e60dc4036479d878a0f1c1fb411d8f3a047452f8ba0974f09ec5104ba1973205a41ba8b0f076e09f413585bf0a7e2e822dfc6850de21bbc22686770b7e0b3c0e48628870f0e141c3806c974b118c2a94b998ffa231434284b91192148c06880e50962059c33e8a2a94bf1c042a486f389722c9c464411d8f3a04743808b7a823b04743ce853f0a8e111c379820d090a1abc15384b9174a2324409846301ce2e64546826b0766046c52f4ba5841a1abc1538b7b0a8e2e9413d8b0f0772039c1b7811b069d2e962a38447173209ac4f380311737033c036411d8f3a08345bd8169023a09ec1358b9a94bf1bc41a7896f0d52297c3144ba18aa6112c293806d006203925cdc4b90aa6112c2918527102601b208ec6af054e05a41db83b906de0d3c08e80811732112c2a946f38f3a083435782a70dfa2e8413e8169076e0ee41b78b9b069d1bc6379866b0de12e8e4cb855297330edc1dc836f06ee0de41a7806d02362e625d0c79d08c21ff446286fd097223242d78523159a26a42a94b9f8b5e10024b7c41312dd2e7623085230aa51e7625e879c97371bfc13e83b90236039a5ccc03101b92e5e22684470cb92e562ea85d312852e4e20784190a0d2e3e0e386250b291e7646586af0f3a241c40b820d054e2e3c5c8c2db1135144625c892a8a171444208850a971f0dd43428b0f171e071403680cd02a60b441d9829b069e046c06e4b8f8d0a0b3c16a867701a2033437784c90a5d1e7626c86ff05b6226c1ba8685063a24ec2e986b90faa1f243ce87db0ed61d5c5c78937031a15dc5ab848b05552e3e40b88e7097224ac2d680d105a2038c07289b900420eb40f04b8d8ff201b25c5c3cd08012e262e08204970f06a42be4b85832607d41154b838592077a5c0c289060e0aaa5bfc68f0db52df6021815902491c463e5871100051dbe3e3876e96f70b6c4464b7987f22b5c2004b778d0215a433f4b758bd61b2a5b9c4b3096a11f42984b7184e20ec25b7c43700992db634a8b6b89c21ad23bdc77b08152da614a832b05712d9e337849496cb13b426b4a2b85a60b441278a2a96c704c426485410a612d863558b1294a30c1c5284b5f856e19f424c4b5d866e0aea5adc66b059d2d660ad80e7151602b4050801696af198c33386b716ab1e7c2b94b5387da2bec2c98567083d2d463598b4f938e18ea5a6c27704d201b24b4c26512d2016a524c5710f3f29243cf4b038b9a1aca4bdc69d12361a7c47d86bd125225ec5814b4b886212525a4c72700b52cde2ac858695cb02dc24b4a95867225fe05b82b492ef1a7435e8ae5125125964bf82aa92af19d424b47818cea1252392c05b0f021f2c39246bd8d3a23ec48d8a95166e20ac35186a10d3e19dc33a866b097a12e449f893512ee116c4ab83450d7a1b041a18a9702aa26a40b3810712ca0adc05180b301b6005c02584b3037e10ec1f981dc92cb19dc4ab867512ca0ac45a3c0cb0129) (ReplayFast.packedGroup 6 0xdd437f83b68f470b6c24282a71062222c44d889909c6294432787850f9e279c07388a1114a1f7c06587a3018200840f081d70b5a169c0da889d113e1fb630587dd8ab216223d6c3750e020eda3c2c7010ebb148c2a741db803205cc000832505b60ebc1a9836906d60db41b78895106201b4452831f09c61a3c35a87cf0fbe1f745bf8513097a076c44d472b8d0e0fb42c9471787da0ff2389c72b00b5193e38489f688371bfc5d5438f8d0a1aa437a419b838e0952084c713000500660b980010eba0cec1d783b90d5e00641c78a5f06e20dcc0218b7d0246028405681090822107420c898f002e066c02183750c9d0e3e357801906760ebc1dc82db112212f444d87010e120e3c02180470972226453e8139019601b456f801680330cec1d782db06d228d4448804316fa1c5c00c80a1015a106a3bbc54d120d1d7622584470a9a2a920cdc7090bf2066c115817f1559193e357870b0c9e02021c7c123024a1d7409a808d071e04241258411083a1064115819b0bf11d760918231026a092c1c746f38fbe1d7220dc081170a068c1dc864f0856005c20d85f882e705cc3fe88c50de6099c4d48ab08e8b01ec516473784e62a8239ac565030d0d2e333857282e705cc4538b7b0ffa231435782a70de612f425c88cb159623244d4883506961a2c06881c509c6027c39b82d482e71bcc5bd829b0ffa23140b984bd0972232c464816701a228aa379c6f316f5192632486f08e4f1f7c4d347178662010c5be8231014202b45d9440b8d560bba175c389025e04e407240f581ea000c38b873483b7118c2a6411d881618443bb87cd0f590066198812305d608aa000c4850d5e04740ed801910aa1fbc42d80010f0a142e13d826b00da131606680e48003000435784850a16216c3f782a7098a15142a487270e2a297c54283af05360d3a393c68b175d1c5604080e7086e007402944c58002121435782a70f0a0edc5a983b880031c5439383ad09b2042c000885b0fde215c13d826b098a01b405080ad019a28c2399c51309591c9e26c810b000212143578785075e046c07080d1175d1c5626c810b000212143578785076e0ecc08d87ef10b61abc2428785098b09ec135806d019a0372000c85b0fde21643f6835306ea0da452f886b10a601bc3478289060e29443e787df0eba1f7456982e50db22dfc2d9823d024e131402d87270f9a1ccc3a280f5000207b200cc1db13360064138871481af1a2c06b82d08f3b19dc3774757899a132437745bf8b7e1bbc0e28677059d1c5635784850fa2142c3c28715076e1514153848514ba12e44f380e701a203244718b790046030238ac2a7090a1abc3c28a5d0fa2297c35784850a160a9c3ce40198032076c4cd87fd0d5e12143e8850b04ce26a4379401983b6266c0b980190ffa230435784850fa2142c38a89a902ce071454289b90e8f06840eb47158de6076a0b9c68b1489006600c824506a6266c41a809f063e1ff445f88c10ff61abc24287d112de142c0ed811d140a09cc1c3806d11aa0df409c868f114e22a414487cf0fb61f7c3b5875d0fba1d5c17182e50db22e04077860f0b66182c0b988cf03da1a240e4874705a61f1c4dc871513411cde18f87fd027e26a41258a510fb61dac39b8757021e2e0401b81890455006659888a70d2a0a24357899b054e0d2c1a98835013e0c7c3fe88bf0ff612143e881db023a13645cc838711aa29443e787db0fbe1dac3ae87dd0eae0b8c17286d91702078c0b985b3047a03bc0c481ed146e1d1c00c89809733076c35784851336142c598806100be2e641c54b3186a6266c41a831f0ffa1abc24287d10a16076c26c829b06fe0dec1be88d500da1a3c35a87cf0fbe1f7436c89a90c0a1ff44608bb711a2182c46786890392075c169819303422cc25dbc4670b5e02045dd822703c1266e0ed8bb7177a09c44cd4bc181a212ba5dfcb8d00da0a6c018803305992e364568b8c93370cec0b183af0676058c26c8353077215144cd82890d2a0c1c52887cf0fbe1d7417282e301d2078c5df811901cd2efe34a811f046208ac04b85c7031225b24cdc369115a1fe44cd8a5e977b2edc0ed84b91192034453e4bbb8cae151432c4bb985361aac0fc82ee976f076c25e851101a22b2c0724bb383ea005a5d4c6ab0b6a16ec5d986ec936b0c9c5d489b4976b060c0c0867e976719c41774bb18b56197a3a9c75301bd2ea6354836f064e09bc37f8ae301f20bb4178867105422e2437645078dfe186432b41db823a2dec0ed85069747018402f838e83b7076c5c9c2db10a10bce30f86ec83b71abc24281db0f0a0a9c16d8ba9112209c407389e701160bcc4b780c10012068400e81e103ae16b42d381cf049208bc21a85f885e709c419d8119015a0ebc00b82f315bf093c55644b58896111c2a944af895e19bc25a4a5d801a00c400280c101bd22a626c8a51115222f418f8a238d1e1ad2505c68715bd1f4620684150a1d1e763c284630102010c02089e701ce022c0604507823a141c25e88608a0f2dec138811d16f6076c35784850a0e142c19d8785075d1cae3d9872a8ec710a4234450784e2141c35784850a160cec51186af090a1e143ce8a8d0e160ee2283c6af090a142c19d8785172601740308277008602042148507099e047c05080ad002e0bce0c98a8b155a08ac2d3899885db))) (q (q (ReplayFast.packedGroup 6 0x1bb260bc249182d306615180fb05e1305e0bf820495eb09fc57a4c1584be304e55e85709823067c14a832b0565303e1e683f895130a6c5444c0d88c210023adc72f0eb5263e2a785550a4e263a605c4e70a3e153a604c817085e255a57cca5f059e0b440e68af8980f0a4c16949c98d1603444e44c05853a0a7c1e24c0387b615fc600c67909312ffe19b883297fb1b5c5fdc9c50c652fe631186ec97ef2b544e3c9c70c692fd617c8313062e0c64437885310662ef40d58199177f27b45df829905692fce4be87d70d652fc635989c70c652fbe13c833507712f8e19a8be297db20bc19d884e97d70ad415d8299052e06b40d887a897d320c405c87c697cf0a4c15b4be594be0eca5f1c3b3077209dc546478787d611643c3878e97c302e405387cc97bf1a5418689aa97bb185435286ea97b7168c5ecc6890ad2072c2ca4bbd85660aec14c82971779292e0d68a4a97af0c04183887097ab0d7436c4bd390920d044334ab586ea2ad25e8c337066a20b2474c2990f8d206648488e9103227425e7c47d0cfd2f36303858696a70ee45a983b28e4b15942c0423f8c6a18ec11f872501892f2e48b80150016004c3e4480991fe20225e4c5e70d952f1e34f86a1142d2f1650b85eb11a12f0e34f86a1149d1ffe3ff885486cb213c2fb85e5149d0d8e1b2836316912efe0538bbd817227b25ddc339068a20d25dbc29305692ece37d8707127d27ae4f588d4975b10fc222863897570d0c1a2882c97330f241e5867e972f1c1c382893a8b6316c436b4b8f86a62a625c4c9050e0624422f9c5f30da12e0622284430dad2de60d582ba96cb0d545584b5386e62b8a5a3c60b0dad2b1656287e09663271431a480980162022588c3450d9d0b9e07782e696130ee41d983731699285e4628a1692db002c4b64aff86b20d6c02d4adf8be21784527c879149d2b762da862895af225400a800b00261f1a562c79b0ae52af650f863495771a6c5514ab18d362a62550c5930b3209443154a9d848e18a254cc60b0db129fe0be867e9307002c4c14a7b826a04f426b4a77867a17b43694a738a2a14644e84a158016285252ec8790da61b3c2ee85eb0d42293e00a801300161f0a50bc0150026002c3e247ff8d9e1a8436985f70bca231450b80150ffd1b8625784b30dc2293a52dc29703320aca527c6790b25293614c8a98946311444e84a178d9e1b4c34f86a10bee002a50ac013002a1ea24d3c3ed0b2619e4256499b937e1b624c1c015002627b24b6c01500261eca404c015101123ee0f2898291ef1a0430f859291e7119c37e855491df09cc1338bbe91d70da419288e784e20eba205c1f508160052471c90711bf12ec48148db8ac619fa46cc29b06fe296a460c2a305421062448c0a5168d21d614d837f10af1aa417748398d522852413c6711499208e51a806d01f20bb240dc2a105e9205e33a8498901f19f424d45978b2e19b42cd410182021062404c0130f99200e1e2849a900323140fc800b118a07d40fc87ff80261f1220dc6ff08351fbe1988a308fd71a544b647d380c6285a00bc823002d1f2e40b87ca8f93209c3e447c78fee1f1a3e2c7fd0f891f0e3f987c28f9b203c46f47bf90261efa3dec81f0f791ece3f587b28f63206c3d847ab90561eaa3d4c7ef0f511e5e35089a68f2311244cd441f9016107a3b2c8090f2100a60148764878f00d41e343bb90020eea3bbc0330eed0fbe22483ee877f202c3cb402f88820efc017441f9006107a00ac015083d002e005841e8027004c20f401791e6005a3e5c8e7002d1f2647b80168f8f224400b47c59182005a3e1c875002d1efe47180168f7b23bc00b47b39072005a3d8c8eb002d1eae47d80168f53215c00b479791b6005a3c8c8d9002d1d963ff80168833106400b43c7878e005a1ddc3bb002d0f261e48016881f103c00b43c5878a005a1e5c3cb002d1d3e3b2874e80071e4400147738f221dca3c3c7b30f611d063e387408e631f1c39847718f8e1dc23bfc7cd157904263e681088ed71f343d5473d8f961cf23a5c76b0e9519a63e4866881131f2404447298fa61ca23afc7d30ebd1c663cb8718884b1efc212477d8f7e1ef2397c7bf0f5119a63e286688e531f0c33443c18f0e0f02212c77d08491c663bf842481131cbc044405b8e52016a001c719000526161848984936b00c45d6441b883626d23c4cb970f1128c614d8ac4823b111408e4a1780d229ea4fac3cb13e9283650b8a0c945b0a6c527441b84f2106a4c9c5af132526e63408b8e8c9f05a432749a788f22d924d0c6f715fd266e1e38ad693330a6c55d461185362a7228dc29714ed11d62d58a7e837700b40dd41bd805a06f21e0c3c108e91166222861087d7110c28d43d5877a0f52017c02f07d5031621f8458805700ac0624763888e1d8a1c7c37f071d25762268adc9153112c58447a3852e29ca234c44708d1036601880d88eef09244cc4629889a18a20e7c033039d1446288895c8a63112c29844838792120a313c44d0c4d18ae226862a8adb0f2c2b64533889614ca297c44b0a5d0fbe1e383ee8c5b113431641db849a2e22088c111162105ce22584470eed00660b980010032076c25c84bd054e1e8c25c84851152279c4cd80d11205266e07380e50116034406680c111c6008401181d716f207144c7c46300d922a659385108fbf) (ReplayFast.packedGroup 6 0x13c42828cf719f61b32053c10b0172029c3e38297194533f613e83b899f71a7c56b481b8d56206a20dc41b114933e62ed857c99ef10d427885dd15ad33d62ee86cc86cf11fc1b34cf38fa205ca678ccbf059e061c125838a99df0cc41784ccb8d5616ec17b423f805a08fa3abc6a70ead307618b8c1c8c07112422685968bf717ec2098602847f2eb411f4757883a1d5a304c4450c11115e21f8456931f12d44c74c758d5631d2657c67919951c461de87108dc31a04370440b8542102a515ccb1145531be2d08c6e96db0c345b64bbd86162ef23a3c2730e8d322e2d68caa98cb1bfc6454bed8d0a32ba59fc68b167d224623f88908fa7017c3e94be18b4631925e8cbd117d92ece05e8be093d72ecc4f54a778e0a29da47bc56711ed285642d8a14930722b44c14c59852a31623c8c0350f210fbe01a83ee99db19ac336824b04a617125e6c46f08e21c6c3ba877b005e2f32675c08b01c933a605981a5056d339e61b8ce584760362671c1f905e9338633882b699bf17943664111826a044266ec05f19b703640724cd9875e0edc194870a99af0da414d82ce97f72fec36e4cd581aa11fc2584b0b8b5a2c2a669c5ad0af52bce1ed85ad15e5309e2d08c2699a3174c4a24ccf8f4e1f8c5584a1f8b9e331c50f8ac0999b0a6c0e2837b059d332e24a84970046022c1e54cc98cfa12b2663c18d198b173c56d4b71867a2dc2661c27b03c12a3e5478ab0998315a40e18594990332043f04cbf85a604e41674cbd8d520dfc376415f87720ec41bb815e8907120c33f475b8eb60b0a4b2c5cf031a259456d4cbb863a063415549d593aa18ca65cc47b196e19f415b4cb7832a06941e44cb58312325a659c499092e0f3426c8c490ae132c6018803305a532be0e28385059d32b60c482b6992f17345f98c88965b0a745964b6183920b4a411c5d315a904ce14d8369064e0b4416781c50382325c138827b00da208c0998b6104092fd630585cd17ea18d41a987b7059e261c0da87dc995706a40f04bf58d1e173462a49fb85f227ec5fa4ca9832a06943d54a19852e286255dc35d1575329e2e68bf6994b1a8c14a832f05e12fa65268ca3052e1f1c5f481a50575328e4188a4d05660ad40ca8be899430c5c52a4c9f88620f9a64ec8c904be217a64dc8c704be217264cc337176d2efe2e68bbf1911325e193815f075d325614e829f0f89324e24b849501560f12648c9ef0faa2952647c369076132362dd820499170ddc30e86ec9913173456d4c8785822a62642c5cd0d1e31fc3584c8386820aea640c98d14a931fe30587cf130e1f7263ec28b06ba0b0a63dc7d70efa1f3c4df860b158214e436b4c79853a072c169499b8d1e182c56a8bf70f9e0e544cd4c77853a0f1a63ac41d0b820bd4048810498e7174c3f54c71863e0c444694b6b8d1e2daa637c5610352065c1e3859894670dfc1a6496d907a25b2166ca33059906be09581ae8b371a1c2d383ed0b3531b6125824f030d2f3e3538683179d284e0ce8a1298d70c241724c67802a319a240c481011a135a633c0130016107c1528b988b971a442e586b285ab09ec1358a5f00da033416a4c2b819228024f3c27d12c51fe604b82aa8a170b7c453850b11661fe416d888a8ff322b43fc84bb116212f406888af18ce03940b28a5e8a170b7c45382db111631ac45d831f02d2142c3d688bd13ce039c04580d1116212e44578c2b016a077c0eb89ed0b4e16bc0c48aad116e22e442985590b9a2d565aa8a5498d70b7c45382db1116042c153870702d222b43fc850b076e297c07380e50592022c0eb8021018213d423185548a1722b43fc850a95f31a04635476d8d122be2388c7110eda0f52635c62506ee1bb2634c68b167130ae45687f9038a07044d48c2b01cd319e06880e3140228bc05a89ec8477039c09680e2847308ec11c858898c7072434482ce94c31bdc3408a6082bf057c6314c658c26159c3954c63829e01b2630c70908c219725dec2f9063a0c844378bbd10652b865cf8c5f15c12f960ad83b88f3b0dd434283b307621e744ae475789921d5c5f286ea98bf186434086eb027a1bb262ec5cd15a9316e42985d511692efe3cf8ad4977b2ef40ce81b1177d1d6e3ad858a98b30a5c14c89ec8dc30fb43704b3196621b6262bc7e10f3615c2609c5cd1825315654c860b1661314e2b08565039d2a4e0ad8a9298a319bc24c479d825a04c43ce4b4f969e1ae2307c6610d611826307860913a1313e01081dc989b00940ee46e38dc6094c1c54c4b931a2b5259bc60b166d31263cf86b8988f02dc5af4c4587f20f342b8479d8f3a0b42325c6cf0c961b42621c42f07cd310654c86610b0d2dce05989ec81af12bc2598b730cfa04f406b4a65833e299261fc0e701160362572c47715c930f623b849494e7182c54c86dd0d2e29ca61dc7b70c7130e62b3867e986f02d40714c3589da125a577c6990dad28c61ee8aee88af115c518462d8cbe1954123862c9867275431c4c318b9e18d2617c6a109da1b3a4eac9d50b0d2f961bb8628944330bc5f28a5f029e28841d84c2f82be30b613d83b8985702d405289ec985306940ca89ec98470adc5af8299052e308a613c5610b31309633e849694e316ac5384c2387ca0f12610c88b0d2a228a60fc6690fa92fd61808bf4983b097c2e9839b0ece1aca60dc24f04a2)) (q (ReplayFast.packedGroup 6 0x2f8a3b6c0690ed9240e0348af491ff01a45a9400b80d2002a009c069002523be0348b4c91c701a4477401580d2005246fc06914bd1d160348744870f01a41c348c580d22aca456c0691519225603489b490f301a4542485b80d228aa41ec06915c5206e03489a8901701a44cb47ef80d21fba403c069146901b6034806c82a301a40a847dd92960c4c467473b827a04e425843e387c61272301cc7110960c4c41a44b598de2c82225c4950046125a224c07f03bd111e1ef83c48473125c0118c0484670f6c24e422785360b4a034c22711fe2a9411388ff00d212d41194069844e23fc03489170e0e08ce46284b905ba08e4481422780d2245c405822709ea111c38388c505ba225416f8879016e0a4c0718497056e032465b4227889208cc48189c9112a0b7446282db044e21e2223c069122e111c2258ca68a6f0d1468b444d8e822bfa21ec0b101cd0efe345829b167108e668888948467127c471422780d2245c19c8a19140e0efc0c8c1a51a1d01a60c8891b00d223146858701096906461198069118a1abc317844708961b54113870b02d208e443c843d0322112422385ad1035064611c8879046618bc36a86af044e1c2c03488c5088e112c0b48191087b23fc000854c882b09c400c419180d22314119862f0daa1abc113870b02d208e443c890b088e112c4e7883d063e0b6c0c888950c06243a11cc2330c5e1b5435782270e1614d411c8415082f02dc07344158d5e106c679423980d22314119862f0daa1abc11381690e15089e03488c5044e12f425a8906844f23fc113890b082a08e443c44159016069c5124227844e240c23b868f046601a44628449089608e443c85370f9e261c4df84ad0d0e1a2c4878895081b182c64387dc8473089c48182db15562252113c49f00d231b44624191846615642e68069100e10f43478ad50c162efc55187cf17e206344c389bf00ea08e45a38a99025225a2001c0030e760642034c227115a0b7444a840d00d1089e1808226881b0c4c18b88791822216a113c06905ba22520b9c295131501a668f8233082a105c225840d089a0a4c0348983071e246c0b98c11044e216c15b825f0ba6069c4858ca117ea1f5448789ef1959089e68f81730526112422688df121e07242ce82d30ad2022c11348df8466347c20b8415081a01a44c18c1110b6174c12f844d08960e3c48d87d18c162fda0b9c44d0896105c20a840d00d2260c1c7891b1a3e08cc3448c11121e216c305806b84be174c5fb40699a3e0a4c1c882e100d6242c0d38069056d01ae1708abd1a3e08cc1c885cd0d661f544f7806900d632b44878559192e15c40c483cd16be344468e406b9a3e0a4c55e82330d120adc65a890e80d31abc0358069016602bc05180b70fa20efc0e08173180e0b34342838a82e7036c06888df02e532b61498449089a07242ce8557195a15ca301c1c90b4e180a68fc2df10f117462e884e50d71347648184b911fd346e2e986b29a33056c1d74d17815e2eda68ac4771a2702dc24c4d0b91c61a0c6854d118892112c5e04d0f81660aea5aec0af16b934360d38a709a17241c224844b11c612f44d888fe9a1303241694b69833e2da2683c32f05692aae224844b155534160d68b689a07068400e82348a6f341468189c3143214da682c2f9066a295442d4d0393860aec50c81a5077d32ee0cf82ba993302f464c4ca789ea152a636c8e3096b05a425a4abd882a105c225840d089a1a543478983071e246a555c68b1361289605b8c22922715e40f0481b87b60fda39bc32f056508ce1198a248a6f02fc1df42338b5e244a113c0b3077d053e2e78abd198d048e0a78ada81f314dc198800f03ea089c40d8b850e8a064c39b823301f2048a40dc33103ea089c55582ec8a6f0cc400780090a6e07d411380151556206a632c001118d072e34481cb059d048e21a81228e67261c4df8b37168e0fa43994be98d561aa4315440b848e18aa113c00f001214dc1988049044e102a555c0f90e6d2a8e3058ca68e6f003c39b8b84939f13dc2a645f58d1e2a8a1c6c5e30be9089e0fa800f001214dc19882a10092010c00a8a35156615ac40d86ab026a1fbc1c68c6d04a6089c2e248c18bee179400a45f58bea005242bc8851532220a3afc5cd0aed1d4e36684350d9d17be20989ce8bbf13b427f8ad68a6f0cc407e86ad11822aaa20dc0af01cd0a060858be882c30dbc42b414f8c162af2027c15b009d03a633b8c64814f19742158656809f013c13c83af01d2013c13c80a70fee225451a80430246058407e85ef0bbe2b5a074c0a719760484074804f111629dc451828110da0c1c1448c2104f21fdc44a814f07720ebc452870906a6226c17286f30ebe1f3c3f0841b0a6e1b6a140c0a7009e02bc092804711d20ad2027c0e7009e0a043a94cfd8402206a5cdc0231735013e0278cbb84fa1d4e1dc87090ea5328e1448cba8ea7226c25e8ca2809f029c3fb88950242013c2088753146a03e457183ae809f029c092804f19fa029c092801f0e12226c25e849d112d340613e83b482bf1774369414f8dfe057c528814f15c533fe25e889691d30a5c4744cfb86d607fc1774cf7834a1f1a528c3b907660a04546441b8fee22545288a230836222a053c15b014e039a282c1ff05d9029e053886d072214144518001194702c444b45058e0a) (ReplayFast.packedGroup 6 0x2cb43df477b95fe1c744c0847101e2021c3bd855d0f8137061c983530f6621240e585d31336211a6dfc3571b7e37046b6832b10a137061aa83531b82214c0cf8be70146370a6e2c87902ce039a6e1c9b5016627b40e08a2f019a351a6e0c35306560efc5d74dbf86ae36f46b68c1110a136f614982b3140e36ee0cf8195034a1ea255fc19d157d1cde14a87369b731b541c880d69b6f06940ca80169b6b32fc48181d69b67286415d82b5034a067c6d8c2990f5136be1498a649b5b17ac3694dab8bee285a6d4c4710e4d369e0da8c849b4b1dbc1ea4da38bca07e41164c83815e320a6d0c2dd1149367e05981b10575367625e89290976273c49a4d0f9432281c6548d0f0f55366e05180b30f55339e05a89f4988302dc14c829719ce1f2a4acc60b130e26fc62040d792b2232c06b8d9985ba226a6cbca071a860aea6cac7cb1b230a6405182b699ff281c3e54b878ac617845c3495999fe36444ac8d93939e35aa6c8c0d712b2363e4468d8d85b621c261ac47918690f0638d83c09b1732e424b495999fe035c6c582dd12b1273e05b847709321b846b28671052e273c51883c492b3256423b89e11462032c4748d649b17035c6c4c2df05ba21b25fac0af17ea08ec0364d878322281c3e34d85940e1f226c1c5cf1661360612f85cf18a933fe67f84bd1aff0b744634d7d9432281c3e68d3b1a1d35a650c8a0703221f120a7c60b029d1b760d486dc9a0f06840c987c699ff035c67f46e181461b8267bca65033e0d0c68788e8937b0cbc14a8a191a0e33a405187c68f6b065467b46dd832e1f1a34cc0a51ad104d6177813505e9115e15089bc88a7115c22c811d0f6a114c38e46098dba1b6c34c8608826b04d40824d7b9a0e0bbc15980a3016605e43e34b7981662de2257c0cf095d35e62ee88089aef0a8c07d8ce3002534160578d04950706645414d75941a35ce01283fc999319c46644b0989da2c224d4c2950d4626a46834d71852a341a6b6c35706aa222a6abc2931aba359206bcd570526357406b8d65816e038c15b8ce90062065465b83c50931035e6b280d69a9b35741fe8a0d13be2fdc1ef80330789035e6ab8d5d0a2203446a580d7148635326a0ca431a81357605180c901c5355e6ab88cb05be21fa585c68b01a2352c52180a51615355e6ab8d5d0d1603446a580d7148635b46af4d6f85be21ea6b6ca01016a0f1a6abcd571ad712ec4644d69816a1f126abc68b01a2290c6ab84bd118d31be0e486890b4231bc5334d618b5e240c5768d609acf0b7c43e4d658d1614426b1c5af1109354e2d78d529ac32a2c51d4d5f85be28726aec2df1ab712ec43e4d598b5a2fdc1ff83fd07be28ec60280c901ca01f442d4d5781a228045854227806200cc0318065136a089c1c54d55897624b26a9c46507fd035e06880d69aa303244f94d4f8146353605983c68b530f6c2d483f69a9703440714d4987ba009a55ec67d157a2cfa6a3c19303ae099c139806c862321f418888409a8b07140eb4d43832a06943e54d4181661f2a69fc1090e7e06ea69ec195034a1f1269dc195034a1f3269cc195034a1efa69bc32f176e286405180b30f7d32b605982b690070f24401414d829a32b2571c9b515c60b3269ac1b1033a1f2a699c4bd123934c62f58a4e9a5f0c444164d2d814602cc3e249a9814602cc5cc4773868e26a23a1c7730e85349e0588d2698f31a2463c4d2b8d461b32694c0a1015a1efa693c0a1015a1f3208fc0fb023d34860e482930ad206546784c718d3e30e25a9c0ab017e2e62557c52301a212c433a84af006a1be45a98aaf04a631c41c34a87897a248a4e4c0d11392280407180b5157a2a1c3de4c379a421bba585c0d1139230dc1e34af583922c2c57a41598d4a1a9c00a40df82b2037a613c1c9178a309c55e82d2973f11945cf4d25819a29aa691c1c905a90bce35282f29a4314b40364d1f83920b540ef4d1d83920b3268bc16502a601b2688c52f0de1342e0688a8899e71a9c29486ea8dc3032c07144478b420fb459186e107fa070c0658446996b0f642bf4cad82b201b2653c4ef07c131de48189628c4b18942ce499188c22642638c81b174931b632a807f0cad1fbe35483310fdd319e658838710f12fde0e08a7897eb05640734be38a5e1bd24e3c9c70d652f160e482cd12c2313c3a280dc974f0394071874516fb00840eb47ef96fa1fba5a9c69d0df21baa2cec59d0f2216525a6cb4d06220bec419479d8df61a743ce4313918e0c4c4934b4d914e0c1441a4917867e245a099c1330066335a46dc6a511b52ce62d0856116022bd433f4b218dee1b3a584c4ff15490b5e1bf829b05ad2bd60e48abd184d2b8e0e2806c95c311fc33f4abd853e31da559c4f3152d2aae0058013002a1efa11cc4f508ee19fc11c8c3c954b004c00580150f950f861f283e1153f107c546c013002a0f12542c013002a002c3de4a5f85362a7a528c3dd093928d6354829b0cfd28ae46885dd178928862f5845d0ca9273e01880350965273630e806c8f3b1e7451e415182a2263a4dac03100660b324d4c9771399123e33c848f0b0103e615187ca80d301a407c499780d22e9a460c06911810e36034838c930701a452841af80d206ba16ac06905a9246e0348c66826701a4099491780d22882487c06915c1035e03480d6921701a4584490780d2)))) (q (q (ReplayFast.packedGroup 6 0x260e37f8982812b0a7c04a4ba582ce2e92618c3331b452a0e1958a8296431a745904af58ce22bd251ac6851469072e14e81ca85030cdc1404c2982ca03725fac031195d2fce3458cd4961313d45844bbf8d0633ca16bc68505ad297e3428a5e85e71a041794bad86722862597c335197523a614988e8964b032407249a78166028c3e4413f827e113c2a943c39532156462b4263897224c212dc68b164905c62db856c81ef182c2e6868f15aa2efc5518bf10f9e098c12d843f130e26fc3f686d9005a05c41ab80f6843713e45974121877a0f0c2b840fb81f6086c090444d970227145d6421b89d613ec6bb86ab002501ae18b806a81ef11340dd40d394d20f9a04ac0d301ee02520bac5af1206078208fc4f90d95043601b810d023e362416e817517a636e423883ed17d105d61c889551b72169c10d81a70ac2277c2bf81c707be206c0ba80e6843718bc2428db90722086c12e89a717d312e41ca49a78b4e0fb438b83ff141a35d423180b3189a078415d81c706860a0a10dc89d0b4e086c2e687cf073226fc3028b7f0a2612e41ca83598d0e269a10dc68f06b2086c428835b10610e6634786d916621f841cc8c4a823f043401b862d023e3622316c2dd113d047e1c889551b72047c5e9862d034e2c5c4fcc3ef08e118b608f8bd3072225546dc86d5090a27e4316825c97a70b74450462d8b5e11842388703181a0fbc58b81a5193e0f9c209862c962f16bc58b81dc93f336e408f82dd13f12c5e0f082431206206c57fc0cf01c927e6450889d0b5e15645378c0d10a20f3465085d51491047e1c889551b721214317811f13be069c2d681e10486206c0e78bf501ca004414b8a130aca2afc2bf843104460a0c66e846307fe12ac25384a90cfe153436084cd0a1d047e08f825d05ba182c44e89bd11162ac43f2877d14fa33dc428439585ba226212ec2dd1145047e3478a990fc2263408f821b06b20e52086c25d13f21a2c0864a7d84be30c24fcc25d05be1fcc6dc810d01a203940aa816710362b8c42d81c5174e2af2241c1c90b4e077c344859d17b219ec1e582cf189e0914411425d8daa12141c8829304ba156c4fc86890392089c16782d3197e03243a4859d04a60e2c63b862b17d2107424149f987221b542ad8b1a93db113c1fc48239036039a3a4c6730ad233a45cc446f8b9a2fcc3af425d852600dc36a848507221614237825d0ab633a41f785ad1a99097636a83910ab6097434d87490972208a4d5c1891b7633146db499b8b8e2b6a411cd3711611d2636a855b007d16c60ca87c88ab71a2c0688d4b0b62290c6a7425d852636e41c8803f14ca12e42c2892d0ab6217c3058c9d1b05051618a814504b916c634580d11a962cfc1138a430166028c1e4425d84ba0e6a237c293006e11bc2d881a719d20adc05185ad13be2fdc0198a3a8b631a3c2c28db9072216c410d8d5d0e9211c41f7868b01a2352c5218a7d0ef702cc3d94749928621246db8ca1015e2f4c15d45b18b0a1b543e789bf16fe144c25c8d5d0ab61a2c0688d4b0962089c52180b30791156e1f7893108e316bc4fc446f8d1e0a4c54c87e1131a086c1ac811f072a069c15b8ce9015e028c3d983978382277a08fc5cd023d0e56422886306b7067c6414359862e208a10dc3191355047e347899b0732315201bc03706ae047c0f4c2df10d905d63fb81c70386206c67587c6823f00dc1aa8353023e0b7c437411f877e043625c8d6681e30b7c3e1408784922c5a041c5d30fa100de1ab8353006e020c6b688a3052a0cbc3518d7a810700dc6df820d06aa0d4c6dc8083010e281c6148a07136a0a4c5db8021015e06543e4895f08321a8c65282ef020a019c102408786a626d41aa82b1010e30a406482cd038a3732043c2b1136a0cbc0ca81a51b9e1f22041c293006e36fc10682b306a626d414983551b721b541c8808311760adc67480a313da07045968a2f0cda1a2c06680db030e075c4818b4504820a0c03f841d0a661534363855281070cbc1df803f897224ca01bcdbf07260e541ab8db90d1e1dec6b687f51126223c0438189034e1ed444e8083014629542ea87db0e921d2c01b821b007e20c4196815d023d00fe347835b06b2138c01e803f00722bfc4c0855b03d205d44e8846f0f81021e6b6829507260e5c15b8357111e224c3fa868f06b60d646dc8535012e02bc05980a310621f1c271816f0d6a1f3c3ed89bf0e46043c08684b9007a00fc01c8aff0e3a26043c9847101e2021c4e883eb0b621f023bdcdbf07260e5c6488dc1176e281c057877b143237226e0cc911b7e0aec6e280af1b8132463478dbf07260d541a98db90722371c6e186891ba2069c0c48c91065a22d445b8dd394aa17546e5c79f15b5324615886af041a0d344228c911b95374615886af041a042c271834d0d6a1f544f781a71b9706244da8195034a372c6e7c0c90c22373640d80dc9b971ec43de85d515b5370e15882931b8537260d287b29b8f0a4c3578dbf041a0e446e3834d015e0ada6e3c2931b7e0cb46e282b71b830d4c4da82930166028c3d981c1145e03340eb89031b8137161498dbf07260e5c3bd82b69b8726d46e2477b8d1e138c35a87cf137e2e043ed872305260d6c1ac8353012e02cc051810f021a00f401f80390972370c34586890f7e2384408892f02de1dea6e1c2d101a2) (q (ReplayFast.packedGroup 6 0x27ac46885cf198e15cc467866117b2072c30283531662095c545437b8ffa171c56d88cf04432f6463c81cb0b6a03344bc840a811f0084047408d844223540558871011a234401080a50f8a0b6c0bb817b111a0d7e4c98c6684430884466808d11a202ac438802103121b5405280b101ae1f140c9885505b622344fc86d501ae025c3fe88d30baa1fac453835f0c0629546e588ce86bf16941bd81ca847b0d7c171823d0db108860108220811b00840468193011d0236010808d0443065c047c0a50f89023642a80b1011a02ac4388021031206cc0bb817902fa05ec46685cf0c5e025c16d888d011e233c631868918f232fc068859d04a6088445386e307161fac3738b7711a61244367422190ea31d4315408f85b6223456d87990f4227bc4df89b30faa0aac33182890d66229c46988750d4623545c782ee811b02ac438808d10aa0c6c0588834811b02ac438802103261f14046808f0152180c5a686a305ea088436884ed09fe20022adc08d011e156a672c411083a17f2653c6a30d9d316e208841d0c0127e6468870309ea1b4c36786a1145502ae0558d3c890715d456d83cd0b8e1754469870318b507460e88189119a235446787fd01ae27e462784830022028c04581b301ca099c40d49f984ae1ff4073823b1036240c13388d102462152241c8d5119e035c0e88189119a095c3fe8c4f0f8a064c42a812311a209b4481881b01ca033c4fc40c7800e004406381b301460372091c5cf0245102e0e480d701a2032463b81df0816120a64cc66f09ea125262dc4f50f0225ca58cc1c119052bae34285a515d5236e2ea8b188c4b339407145018062038a277c1c70c49056644d82dd1195035605e82930d0a32c46c586850526035405e8cb1197103563428293017a035446d8ca681ab02f4149868509de140406a8c3900262f34005841f002a0f1440b40d5817a0a4c06a82b682271ad435c869518b5035605e84991b82044c28084ef09ee140c3428c99052605640128cb1012a0f1400989f317da1a9406a806d0cfe0fbc2e08d530e1e29fe2de86ea82b3056453f4dc1817a2eda04ac063012a0f1261cc6a51871273635384d68b8314bc269841d0b81202e13e87df02d6202c4e6867717d936fe0b38d1701ad329e24c8ca7092d36d62e6892083b3065c0ec4d2f886a17fa668c25f14fa334431a4315862a34bc4274315862a0c3c417438d8aca2f3c1c64da38386061a268c4d10a65360e2328ae8939b1a141c389cc934316bc4d0411f8bd6047a6c0c2870512222a6bdcaa50bba24ea6bbc12f071114ae29586ee973b1bf45ce4d7586fe0b3a4b3c29312cd35c66dd82b29adb13e42fb8a628b8315b433f424d8b8209343144bcd883e004c5e644fb909613ec49e4ce391b2135609b84d50a5d20464808810997706b411649cd8dfa1bbc3768527139932960d28be693b313544ec48e189721efa05cc0b903620ae2408c8e11022274260ec68516592f162e08c16963f2e04347891494df0a3c0f38ad294cf06fc0c3455b8d56338a29bc1890ae90d5e03487bc844f12e44804037821a089c41f80371ade0d161a28d7c806f0434113883f0722249c01b8313062e21ec1ad885c806f0434113883f006e217409fc35b1add00de0868921006e04fc6dc4227821a00dc6dc822706ae2482238c3431af90d5e36a839105ba0b7c44b887b052636bc674885d1afa0cbc457869b08e2248c6c0835688e30a4c5b08bc501921f32113c921044e249a1dfc925073316bc53742278632089c1abc3571249089e16f887b0daa0e4416e88970ab60a4c07b85cd12462c7c1cc8b61044e18140648482827f04fc1abc2dd05be225c43d85af1aba11c469d803514cd04fe4938a550f9e26fc5bf85130fae1df42ea868f0daa0e443868925183a097c09f863a86ab220c1f6887c806f0d4c1aa8357006e043445788971ade26d429b832f1ae232945038a190166040465d80cd020900de01b8db887270a4c634403786ae0d541a98037072624844578897124e0a6c631892301ee0efc4924d4f856205d2601c3db0b5a069c2bf8c030cda19cc2b28b52953f112c24a83d7153d2b463058a7c8a331a6c076851915a231aa67bc6750d3e1a8467b4d4d8d3e2c226a3c18d16a915762ae85869a6f06d43f640bb817604923e4c9c3017e1f22649c44b1925348e05f80ab002d2ece15d82b3052e2eca5aac5d516a929b62d78a6c99f3158c67c4ce787b616b45238ce7180534862d789031515347e0aa84c494a302d45284d0b8e062f225c1c3e51a150dee1be837b1206206c5c180e49a1702d424e4b17804a0f12533c47114ce2c5c1f743bf877e318c4fc4cf787c21252679c097186933c605a80e6918323043684ceb832a077266ac0b303620ada2d8c1a50b612d863448b60998b170c0c2856c99771a8c197829505de329465d82b3056a28644da8021011a257a65dcdaf182e0b325e6c00b002a2e623bdc77b057526f64de886c8e871d0c017446d88da2f32620c293188132be3448d1e84731a2c11c43318d120cc2633c68518cd1c5e2d3871699431a2c6854c9d885210ac3694453888a114a648c29d19e11d263368748984f32c46da4bc58d1234825d3c005174d2ce63448b388b4300145e243318b42309a07dc33101f5320e0078d4698af1a246914aaf8d0a2aba4e4c68b1391) (ReplayFast.packedGroup 6 0x252c19b8323116e0be406a889f042225042d584610c9e2e842d485530992143a108c35d0d2a29543e789bf04fa1b6430285af18c10476546833912960cdc42384e10a6a18bc19a8865064622dc17c80d5113e23b440f8b6d0f9e1f543eb86f3137e27bc25e84bb124624bc05b8477092e12642f783cd07b610bc3b98601128212fc26684c9023a253437f868313621bbc1f983f1073a197a08ec5d50d2a0a2c1ae8ad316fe08f436c81eb0a7215dc08e821108491926384855308ce22b432483b6956713a45424aaf8d421a7c5424a8d940e28640c887bc950f09ac1d84a7f8d061bb210fc0bf0575081610f824104091f761dc83b306e6265a06ac0d5125e12e46ab89228ecf03240518a291a2e03722b6c5ab157d035606a881f052631a446f8165164d03562b680d512721f745578766946b02cc069c0d307f126be0518b588ecf1d9c58e47dd8ada0a4c3ee80af135e0ada3eec767124615b43ee837f07262c6a3eec7dd069a15b41498c6719d2067c02f8d9116321ef23b3c56d05261d9c51a4a3396320d323b3c56d0daa035401a89388b83355c01b456d929a233c6ab810d124505261e6857681ab14d406a86d501ad03564a68a8d01aa25dc5438535052602dc15b8685103e319c4e48cb90156065402f867f0b8229fc2b640d58292211c06a8a86829305240ca81a51aba1ef20a4cd91119e252c0a4831909c20a4c633805f021628cc3b38cad0f791d9e3428b2d147e2c641a9837f04ae0e6c3b3811294670a4c633805f0d0a2d046748d910f7a2cb458c8a32951b12f44918293151a28d651a80b7056d28d606a81a7033e06540d287bd138611ec1a68a5f146a024466288d8951b12f4491881f016e2edc65c86c7092d26be05780fb032a06943de47dd85260acc5038ce9032a1ef207dc0c9053e037c63340bb85ca26bc35940a992960be418e831f060e1f744328847116e058c27b806901761ef405480fa8177011c05d4a758d5a1aac5424a69939224ba4fcc297032a268a4e0c6811871263e2d381dc8e4f11f42568afb0a52035a00fc01f08660f9a259c2890d361c9a23fc47f019612ca4bec4e10ab925e61ba89c091f70ee41d88165100d208e34d82e515a603b407788fa900705941dc45f5990217d2400c01b1b491e1635286ef066614fc4c7477387ba0f5c54643338d4a2fe20a8cce70b5a27c45808197078d00d64bb8035066613d424b866f0df212741eb867d13f225cc2da86ed0dd6149c36785bb07ba11ec54d8151160a0cbc3b9838900ca093c4018195030d1dce1c284970cde19f4658882282a313d424b866f093a0f5c33e89f90df225cc2da86ed186a1dcc36781511b1220043c2887090030b6c3c2888c82a325e4658838502a11e5e24b847b06c319f46b2433389ea00d424b882b023e235465c82df1111047e0b480e6806b047c27a8977012e0ccc05b803512a222241b0870712e61b3c16c85c705f20ca419e841f117a21ac2db85e10b7616d41448947031a0aac3aa897d198e25342bb83cd1932125461e867d08f629443d58da30b1f05dc2ce4361816e25dc199803514e90b6627a8a69152e116c24a8c3d06c100d627a86f912e61b3c3b980b1135a1e5c1a482d9083e29a454b845b193230f40b383f9080200d41f7858f118a1bb216cc6f905b205540b380db020a297c400895511890b662dd85550a9e118c4ec88d9100223143fb87fd05b21fca400c5b50dda19c4665479789ea1be44b981691566107c2da878582d213d43c286f90a9e149c4d68a3d19b51dce37c84f51ada179420f448190022152199c535066627ac37c82df016e2222199c4f508f2256c20e8411023e25dc4b986cf0bfa0d0c1998773067a29d428f8c0b0f2e12040aa810294eb222451cc2df11a9047e27a89770e0625cc08f85dd083e28e461a441f883e00540058013078a0f2424a4a3992ee1c0c27a84610a96147c415855502621b3c6a784f508f225dc38189730bda11842a5851f1a1620ac225870309ea11842aa854b026216bc4818a1a93f330d424b866f1799264e34d8bd490eb1a5439348018bca36aa3c1ca3905551b8e14b8a748cc70cb441a45a5983e1ada2aec5d306421ae222bc76f0f05102e35482ef049a1bb21bdc4650cb90d862a583518262134211cc6851ae9049e1b082e5024e1b6a110c3291a55080635c84df0ef10746303855c81570a4c4c5408f84020bba046c08d01560624047819702ee064c0bc817d02f607441bd8871119a215400882f9012e1ff4058835106921a8c11088d508160b6c155888d0cc6199c11c88c908ae233c2d286038906331a2d2c5af11a1120e3cc89bf130e2cdc2528b4688af169434481cb0b3a23441a986050b9e2b1436c440b8eaa25f422b88d1198e102a22bc4830b4a233a110c6a304422dea205c5a7119d0dee055808f02fa064c046837b11950746055808f02fa064c04681d106f702c429a83510692035c25d88c908ee1a0c22b422185ae1a141bf8b1483a302ac438808f032e05f40c9808d05f2025c0c487fd11960dec3d089ef13661eec16d82ab111a0a2445380b106a213d4351823908161b2c11083ef02f6065c1ff8a8b08c6319c0e8440b832621540cb88cd0e061be446885cf1516095c0e886350c0a2f621bdc8cb10e2233442a80b106a20d2427a86a305b622341bd86cb0e06))) (q (q (ReplayFast.packedGroup 6 0x215e2c28adc86b30d6401a4847998200d20b8c58502e11d263a4803490732d8401a482b98c600d240fcc6f0069207663c8034902731c401a480b98ae00d2223c44700691ff64dd80348fef2bd401a47f392c200d23decb9f00691eb663b80348eef347401a42f385e600d23b6cb3900691c5e38b80348b43168401a4755995e00d2198c331006916762ce80348397072c01a472b941600d225ac4b500691c6e2c288568b37166c01a468995f200d2343c9e700691a0648780348c9f1cac01a4629954200d2313cbe10069188653080348c3f317c01a461b8eda00d2283c507006918665ed80348c2723dc01a419b833600d22d3c9b90069168e59180348b3f295c01a41cd839a00d20e3c1c7006916462c880348387070c01a43ed87da00d22ccc61b0069165e30f80348b2b184c01a45938c4200d22b4c569006907260e480348acf1a0401a45618d0e00d2280c5a70069136e344803488df167c01a43ef8b4600d21c5c5850eed0b662c28628839f16140e742d78b2e00d210dc5950069047e2cc803481e3164c01a40d58b0a189a032c6190069018e2b3803480bb158401a40478b0a0fba019c963006900c614a83231071003e37d8b04801b0f342b885a70ab200d2002c033057a003c0028031001a0b6c4aa87f301ca011c0b487cd097a1f2a023c0b70a0100ce3fb8065008e0b84019868500c601741c589b480bb1fdc019868b01a900ce01987fd00ba0356409803109762ae2019c0330fee00c460382df0fe5017600287f7006600c455e82d2808f1fdc018803300c601740328b8d05ae20ac0078005001a011c1b487c501aa003c002800d0a0202dc07840d5801e001400680a9821a1f32023c9b50fed00d608f803509b624e447588cf01521c1c0b480d51106207c16d889f122e011c68f8996808f0edc072808b05922df4060403589b624e447588cf02d2039c26d893911d6233c054870702d213d42a7851313ca113c10d8865008e035444180970c9e00d454b89490daa2abc16c86cb0d9e25042e38329031a22dc144869b05561d443aa89bf0efa1b6c1a983b704ae18ea054c0a91292136c49c88eb119e05a438489f709b624e4423892309ce02a44a480d51106207447588cf09b624e40b4870904fa0edc40f880b06e6272446f8533132102a642389231296136c49c88eb119e05a406a8883121a02a416d889f13920fbc08f8097014a02d43de871b076e11bc2a2878707f11c6e0e088eb119e03544418369116e2ab40eb8865031231ca237c847124602d405287bd0382252c26d893911d6233c0b487ad129a1a3c0238b2d16ce075c38d83cd031211bc4a0479f8f3e2c0a08fc4db127223ac08f88ce921b136c49c890d1a3e227a486c0d505b6220a423c0d51106207447588cf103e12e43ef892e86af04ec07240a991d6233c40f8996808f136c49c80d511060d5c4a580a9008e248a1abc4db127223ac467870706ad011e17c88eb01aa220c000831d063e0c1c4328847008e22da1abc8eb119e0be426d893902d20354441881f07720ecc4cb827106da219418188b6824b0ca447d83b304f6201a023c4db127223ac467816906ae011c09248f38d521bb437788ed03b60bbc17682a313b123b600882a113b20bc21f1c0b507c50b6626d893912e6178427a82d9150a11e44ad48eb81aa0b7c44142118d2a084210dc4db12721c1c475833d04362aba475c4db12720cf43ae821b15661b3a26dc0d51106136c40ec2db113d1f7e0688b271452345a3c9c33d0d4623ac4cc8d168f0f124c073478586d20a6c177475d867a337a023c069103e011a3abc347136d1c6e0cb8a3e84ef0ee41d98277100d0d5e05080ad06ad1c6615081c10472035c1b48a2f019a036c4cb8cd88c931a0c4568c3681d309f437f87df0d0a2c3c68b80e918cd18b61948c8e8b530c9c1b48d1888eb16ac13e8475144e0d3c68b83b883b307040ec40498e0a09f42f380c91452345c1db8d8311bd011e02180470092201c3de8a75183114660ad80e689b712f425d8a691245133606589e088ab1bdc5314361816e1e5a08ec361092d035608e88cf01aa18b2229c69309b61ac21f9c69b13a508461858d1a841f0a540b0411d823a083c0b484b9082e248a107c93909760476497820f129a047410889390a461c04341881f02d22e943ae8553115a1d5c21487851509084654683370672047429a892f041e2534341881f097a248c23b80b7092e12642f787730eae0eac073420f925e2a3419a88650672252c08e89490ba60c8c45b869501aa227c1458337108e0be4476881d06ba0844270897d0f9e1f5437989bf13de1464569823d18d61b640f580f308a612f44918477016e12641e683db12821d7c1078b4e84232434476881d00370d742e9869505162b5454880bb0f9e1f6c3ec80ed01de03cc37989bf0e960fac5698a6f047a1e2c3c7879303d61c6c3bf8713007a139413084550e32006c10e411d951a0c8c45b833912961a5406a889f05160cd44328337108e0be440f862f023a24e40b48211125e0fcc4a6835d097e1f3c5ef86b51246136457244bf8d2a1bcc4df8ad3024e08f46358b7f0db207ac079878687e7148c32442118422253440f8a8d066e0cd408e89390e1205a43248527107a0edc45684670e2a23ca108c49f07de047449c870902d22a3419a88650672) (ReplayFast.packedGroup 6 0xce46cb40f9927a29a416f88cb01f221840f98411083a1a84276847905b6226c17a8937031a10cc31785cf092a17f41e686d10aee0be419488b305120f8a219c861031a13b4350893b172e1b3c3658a8d05f2171c3438adb07c71e844d98cf305550bd6250876c85ab22b4295806c835f1a8c194862d06d22c4c1d9826b035d08865848a9e83e703e416f893d03e629a20fcc69f00c616542e241f385aa1dcc16a83cd1196218434f81f900c6129449d82db1136202c0e484db19ae22cc1448303044224dc0c685cf0aee1e844d982ab012e0f8c0f98813053e156a110c4db03921db423d84b483f30b544308b910d3e0f344658b0b125607e4249843304421b1c4f58b9715e624dc17a8cc709061e1434d88b285eb24dc66384830f0e1a6c4b981ff1165088624984330d3e088436688b309420bd43c380e312e60e9c06481c503fa156e4dc81d689432c2c02389f085eb2c2c49583cd126e06343c3857512e60e7c1d381c505ea095449f86170d36120c49d44338b6a16ec36186c9000a08ec4b9892f06e2071412a41f9961624ac34f8413119610cc25085c70bc216d42dd89370ab2331c3cc855b0d9e28f4194893f11661a6c0fc455b919627ac3628785154222ca250c69f11961b44365832913d622cc34d828909410bd6033862314fe344216ac8cb05ea0b52248c189113d0bd617a8491172112961f7870504fa17742ca8656892312445848499014a02d43e5856b053a19fc252837105962a12252ca2f019a036c49783af0d8e0eda248c49107c70f8c07344a391be21e21f1c66f0cfa25cc0b2837110f10b56465886105ea0f8c219862f05b6226c24a86790cde11ec23b892b02a2294424e89370f962cb416a871906ea1404459893f198e1a6c2414433972e35ec36543e39196218417a8433092a19e4337847b08ee128c1f1840e894724ac49d8413094624dc16d889b03822cb466b837506e222cc49f862b0d36180c2ce42d583820b5454544a38be2065c39244338e0a2dd217ac6750d3e2c2424a40f985be232c49e8a69067a03e458482f50cea1a8455285f7092a09c42198235032626b44dc42f5919603e4584833d0d9e1b444f585f7154a0bd40d08193135a1f2a17acb9108f20cf436885c70be629dc49d879311661a6c24a8937079a28940fccb0b0ab224ac241857083e7136c14e867e81f3232c138833d08261a7c2f287570eba27ac0f981f9186208c40d0819301f21f2c02682f50ab627020f9c5e50d3e1d5c421833d0da2107413888b305120c1416d889b0ea207cc47388df06e6041c58c84a3046a075c02082c914021f2a251c18903420aac3e58097053e35420f9c27112e605940f9822d046206845b744a192562bcc49b855909422d1c3f087e50e521cbc2518b368943156425084a50e521e9459b4aa18d3626fc25984a1168d1d462f28af30ea2261c53b893b05b6226c49b8aa10fbe156459b892b094612ca550c4db144a06840c987cb08f60a7c4094a77867a1c142f68a771a9a1b3254ec68519792a5e2d78656918b01941f788c495230b7c46548c58dda1bac32b8c6d027a2314122838707112a36142828911661a8c194836905de2c4c0028c8f048206ba542c97301c923fe47f83b106e225ca53ac32911f503a61ba80e884330864109863494d32e4416f88cb14cf1f7c2884a63874624bc530c0cd059903e615080f894af14043aa4a3b81a21442512c1c9113d2846066806c94170c141554405880a0b3a043c3ab02b6021c4b9407b80f601b24fbc27711f6054c47741fb854207ec53349f584f60202034c01103ea01a409a49e7886a2d2a4f2cb2d002d274e10685fa939324bc1d749c1812230a23eec97301cd001600287dc922f001448b4125800a04923efc0050fbd1e4e002879284ef001413b4719800a1c62324c0050c9103a600280e888eb001423a4049800a01223b3c0050ecd26ee0028dbe8ee700143b9414d800a05324dcc005162d0546002815091f7001447d4415800a10524dbc005180526d60028ce6935300146904999800a324a0bac00502e91d260028748932f001465c4991800a35624c7c0051ac1260e00289a88f3b00143ce480b800a202a223c005088d1fbe00287ee92e7001468b47ad800a1eb23aac0050ea90cc6002833092c700145a94961800a28924afc005130506be00281ae85ab001416a495d800a32da340c0050d0125560028c04921700144854907800a241a30dc0050c35240e0028902929b001461148ff800a23fa080c005020123be00288ee878b00141e243cb800a0f2a20cc0050831252e0028a3a929300144af43c9800a0f22207c005081d0066002801891bf001446f4745800a1d121c3c005070d231600288c4915b00144564879800a21e24a0c00512b920f6002883c91530014454481b800a206a403c005100d24e600289f480db0014036492f800a265a491c24d0acd243e16d8884921b0b6c45048238612208a39dc0050cfa19c41dc83b30e76265a47bcdb51249013e4468831009e2282475c677015228443e24585800a1f1c4748685173102a600283910daa035c207841912be161405448cf865e329a2c2c5351612107a1fdc5af08ca0fea277c585153909362c2824c806b13bc01a458f8b1e00d245bc9c10069102e2c2840a913f263c01a488395d600d2432cc390069)) (q (ReplayFast.packedGroup 6 0x14ac3d387e3088a110421f860904ae30ca304c8d70806015c02a880508860764655876501920a7c5148ab512e6246458f8b470c121a6c1a988ab06520eba2e5c5ab0b96006c25e871f11f9172e2d5871f08c230341ff80470b9624642fb88c304fa244c50445f7821a23f22e5c4610dfa2b3440d8b9c8a57110422285868a23326c49242018b96080207ec0fd19dd12fe19289f686e30f6c49c40f98dfe12fa06fcb570bed006e07c884300360d6c3b1887e8143032405080df01f601b4571837101ad0586139826700d905666a2897281f3042c3b1887f0036067c07c86af0a22226c0ac8271066a2cbc50180b70166028c0da852b0f962d040df817f03860e6449b8973045628dc2ac83af0772039400f807906a61c2c06183f902c20fa4459828b0eb514466ae8d570a221a2c0688d411a951d8e405891f05be0b6c465889b14ae2c2c02387851856006c58c898f0f9602d41ee8a510c8e1d8c1fc480b890a29a20d1c1a30f7b16b40f047779b06266c3de472184e20cd41d842d58d4e0b5235ac33514b504b6096812b1459102e14d837f0d0a102a340c0c914bd19162d781e088af2ca41174423853e3422169c6ff0d010a160ca81c307de2652062c297032a0ada043c42307aa115c062401b810e21fc16982850166028c05b87cb123e006c49b8d35097224ac0ac8a130b5a07841d38aff125d006e043887f050a02cc05187cb1a86006c104c1c3113d006e00d80f9010e21fc14280af108602dc48f820910c2175427186b50d721f5425c892b0d060b4c44d82dd119627bc05980a30f9615642b884870c8a1c84459828b0d2a19a2390c32306de23b4107824d0de91916043887f05a6226c07c8209050a02dc48f80af1086138c16e88cb0d1a191235ac08710fe0a1405980a30f960b4c2d78a8b04fa0562142c86101f21ad449b85d505091ad6043887f034e0adc33d852b09ab16b43904285810e21fc10480f909aa0e4435a828509b2039c565884309c61e5c48f46b5810e21fc26a82d311361f544f787cf01f2039c11d8973125e1ad42ac8adb0ae206241e682bb16be0c8c48f88b3090e1db614588748d6b071c28081de8c8f059407345ef934a01b226ac2d302b112fe4af83b102ca22b2206c32311f50ad613e88fa850b1ae407c42098036021c43f886101f21abc17c830b06422adc459884311961aa41b78b5d1832350a00dc08710fe035c00d8843015e146200dc08710fe24fc43080f90642006c3bb82d304120a146c88624850b03e4043887f10c206240d38dd3126d082600d80f90216021c43f80d70d5e140428880b7132e310424b8d6501ce0ad42f78011073e25cc1d3832304122b240cd401b90c203e4190808710fe24fc34782d31136127c26a86b50f9e10342b08647003633a41f684a10eda3594506401b90c203e4190808710fe24144728815050a0a54459835d003612fa323c501081b03e4043887f127e1a3c430832109aa1ad43e789bf130e0b4c44d86470b5a16bc49b840d1275191e07c808710fe24fc34788610642135435a87d513de127c169889b01ae241447288150eda24dc2ea8adb0312191a3b6c86101f20c84043887f05a6226c06b893f120a239440a81a70c8f2c340f088b304fa006c49d464581f2021c43f86b50faa27bc43085d515b615640c48571161a121c459860385161f0226ac0f909b2138c572891e85a7180c06b808710fe1a1414984d505a603446ab851089ab1354043887f01f2180c4658861062e0a4c0da81c918ce070432289370baa1acc3e787d5130e27bc2ac858b0ae20fa41e68d5707f2144403e8b268c8b0f8c0d38d9489ab180c043887f052603e4357868d0d2a035c459868506fe297c11c8393019203343b688d909aa1bbc37a870f0c8a191c6a181e08edb305c5e2841d17c5180e043887f0eda032414986031a860ada3bbc0b70a211db630180dd945225cc06e4603810e21fc05b8a66810f218407c831d05b6226c043893f01ae1db4301893714aa04cc3ed84db0eee26cc54488df116630a404b8ca28c070b6c44d808701ae180c3c2c1530989180e16d80870b5a226c06b860310c20b6c043889b127e035c3b687df140214423b6c0f90192033452b8133126e16b4301c92f03b2322c3e54133863a15646a3408785b6226c04382df14ae232a043c2db1136021c16f87df1195021e54882db1136011c07c8861010e04cc3ea86030ba61db2301c2db11360dd434280f910c20c7435986030d1a22cc51e86ef053608e45e28ce282671a14099876d81d224ea043c68501f20c7437f893b0ba6021c3ea813393de331c4c88936810f0dd43428b2d01f21ae430188b30536297c11c813312f2021c42187cb09c633c448f4757853608e23a8c6a514fd1c96217842908011c7e1ed89b513e2065c0d48047129611dc05284988e3315941e546c384fa077a316c5ab0c5709f40f04603860e25aa2fbc71f055517ce4dc84988ab71bc435284ee8a570a5c14c87ca896b054c41e44a187da11fa219c6790b010f8e1498cd483e7019437540f983e6232c6cc80f910fe0f8c6ae8d4287c703e443f81f3119636441f182b719d202dc3e58db9127e10cc3428a3b148510ce0f9815887c703e443f81f3052605620f9c93d01f221fc19c8bad03e603e443f80b319fd0bd62f28b29045507ce07c887f127a) (ReplayFast.packedGroup 6 0x1e1408f89110b9a0854050809b097621dc48c881107ba1d542b38bcf08ee21943b9411f8f0a184c20484070806016402b8055097620441ee85af099a21dc0248561023e12840e18764899b1d542668d648fcf15841f686270f97132c3b94785842a21dc3098409080e100c02c805700aa12ec68a88108eab0a6414b87648e0f0ad448a8445087e173431946138e0e184a3a6c46107fd14ae2ac852a8e0f1d544618703816e18e60b480e689a7085443b8443834e25820cec19d0ec9026e15a8915088a110421f809a86c30fb4256407d8a9e01f42a542b5856a230c38183610c7224445c4844309ea134c2fb89190d06148c5ee44438e060ad446183610e0e148c48c85f70e060d8438385230a4a110c024874d10ed06be11081af0bba1b2a383c7030c7224445c4878489a71c0c27c84d28c73110c15a88c30e060d8402488770812101c201805900ae01542228441087e18bc38389190d3a1a0c2af85230dde1bac12988570d9a0d0c42c825f0c7230cc3db8559130e20643adc58d036a277a383c2b51186110c02488770e060d8408688fd09ea2b9215ac7030886012443b833908ea1d6c15a891102d21114220843f07660ee41a9825712b230ea15ac70308ea110c024887706721c1c34f82b48da713e436947078e0611d4221804910ee0ce467a87068eb71c0c23a8443009221dc19c8361123225dc58385230e0e16d44ee47038886012443b875b0e06230a3adc443009221dc25e875a8f3b12ec4804361920212ec1b089008f2713d43c2c4610a951dae25c88fc8ec715642b843618886012443b84b911fa13d41b0471f88c2197a221c4430c27085443b44438a02110c46186130e3e1d6e47e875585ba355c449474d816e2a9c61a853109e91c7e221810d1185184e38f861311fa028c0598765044e1cfe2b481c3023d1c7e309871f11f91cf61ff83fd084e002a38fc44311861024203840300b2015c02a84b910220b746a588928c27246405b8c350c26240425d871e8c270fb423b86130e1d1c7e27a87968e1f1dcc24c42b58d420ad427c8dac8e0f1b3c3a984d389d20ad2221c707042a21dc19c8409080e100c02c805700aa110c222843f0e061c2c47e84b9102205a42b083b306a6134c27c84e9056a189c34f89110d9a171c2da8bfb1232148c37544d386722c142aa854f09a61a7c64e82b48e1706bc384c4f50d9d1c0e19c8409080e100c02c805700aa1c0a383c21510ee0ce420484070806016402b805508ea1c0e25d84bd102223f405b8a95140e11dc15d849902f626e2380c06d107a166432e46fd82d2155205dc695017508f634d823c824f1a6c09344158722105237cc31d1a8d1b0e2d786c2825b04bc09646f782ca27d2333c0611375035e38280d68a6b14d4385416d8a6a05b2286c5350a19142629a85088aa714d438744698a6a11a2298c5350a6114be29a852e8037154c00d454d8a9a006a2a8c5510035153e2a7801a8a97152c00d45558aaa006a0b3c167003505ae0b5801a82ab055400d415782ae006a28ec51d003513ae275801a89d313a400d45498a92006a273c4e7003505a60b4801a8a8b151400d45478a8e006a233c4670035150e2a1801a88c7118c00d446188c2006a2a0c541003514fe29f801a8a4b149400d45278a4e006a290c5210035147e28f801a8a47148c00d445f88be006a279c4f3003513e627c801a88b7116c00d46098dfa006a27bc4f7003505760ae801a89fb13f400d45d98e12006a27ac4f50035172e381801a8abf1be400d44dd8e02006a0b1c163003511d6383801a889b165457e40d78dee1c0c06b43a189d212f400d42b5802a004c005876485570ca438282b4842b0124280875b0eaa1c7a0d7c6750d3e1a84110411f8ac20fb408f40a18886111421f868f17f9026e2e6855913a9025649783b68093012448c85cb0ab224242ab82db05be224c461868506ea2cb404a8b0f18ce0a7c3b280998352135204ac2df1186012448c82db11261c0400d84bb0fbe2402024c5cb0ab224242af86610aae01245c087e50e5e0b6c16f8893118602544888099122a1c1c00d84bb097a240458588fc812b2e043f0898d0e0a16ac13e8709122a32ac0ec801b0eca03245148973012a0ebc1b48373115602845b6883a812b16ac13e8cab03b21d9414f80c90e12006c382891517021f844c682f90742288c3598b6b05a213742e3883b0cde15ec6938095014101262e585591212157c33082a705b60b7c44988c30092245458f87e10fca26343978099122216ac13e8cab03b223fc3b282f901921acc51485c712e6197c1db836906e6237c23380a108e9026602c805508861114220843f17fa11342c685d30376099439e874c80930b7c46182db1126172c2ac89090abe1984333855711ae10242018059100a110c2228441087e1abc48b81af107622ac182804912222ff45c0844d0fce1f944d9872f0b1a06ec39f876b0bb20854155809b013234fa024ca710b5601242f38197137215ea2e5c443088a14ac3d387e30b96244416d82df1126230c13e80e912322c7c36b870514ea18222e5c5cb121214ac3d2879b198e21643d387e308861114220843f13aa0b6c16f85cd1126230c48a8793067a22ac3ce89190d362d1a2e5c5cb0eb70b7c46145cb8b5a172a304c69b1155172e2e589110c121c7e16d88928c13))))) (q (q (q (ReplayFast.packedGroup 6 0x96c297813f02ce118c287855484b70a4c12d8d4b014602cc0e087cc8bf3104420e85f88e3f00dc463471d8ac20fb4265471399762482383c6a90dde0bbc49186f08e03281c3e6468982ae05ac03646878a3a152a314c09b1791185e2f58d788beb249456786cd0d9e1d4c2ee86288bdf0b7444b45bb924e0ce46be41ff819234ec44f419b915e0d3c145835d13262b4c30281e30dc2066c69d860b0c8a24920e6c46508ba08342b789270b5e078432b81890c0216e42dd81cd03fe15645aa89290e0212ec48e41ff8c4e066c344891d06a617d449441cd8b72171c03681cd115e1a5435987cf0faa26fc4f78adb0c4e187c343891d12522aec44b41cd8b7601b440381cd05da04ac1da41cd900e0be41918325064e17bc43d885d107e09bc30b81ff09c2095454b85c70bb61ae449087d5031a27bc16d8adb039917be40385ee8e032efc456875110111ba622f846700da202430b85dd0cad1b4e233801a8d7f176400d46bb849601b232ac5af0e3d193e29386e90c93240c32e4277864a09dc1d8816b100d02e626d80b880d72494035829b05be00dc43d83e3168202ac0d382e901461f340e0873480d70a6c16f882b10f6182c608806b10b918de27484f9014118a62748808839b073444b461381a205a4072460f88c217640b581570e0117de23c84e712b5179619b8a4c83e7159c0f94135820a04d40338c8c86c3158423b83608b470ce415d43d587aa1dbc2034583831a331c3d089b30ff20802007c69d001d15ee34e86fb0d9e1d742ef41f783ee17941164201954e26b43124049809208022adc049104514ae024897488db012423644d3809225a2266c04914e50d8e0248362894701244e8444780921dfa222c0490e39109e0248712881301245a4440780921de202dc04900b5100e0248984844f117c2aa409b844e026a05cc1c90ff9026e04d80b90d421a7c3398013002a26e46694227813619cc2d68b34823f11d4369409b81721a8404d81a715bd026e36080b90d421a7c2f88013001600544bd809b101204343e286bb08060b6c36e40b98172047c350869f149e19cc56f89fc823f089c350869f0ce6047c009801500160f142c086c10d76100c16d8ad688070f840b2800487c319ac33b84a2856b027c44b42278172026c4bd8227021a35ba113c6a10d3e285c08fc5f1167502e633980b90be227f205cc97b0d421a7c0098015001623aa050ca170026005400580a8813716b434f86a107c219cc2bd86bf19ed016623183f880af148c256405584f624bc135852d0ab61922024c11f11fa12f408f88fd044e0ad404d85250a46246458f87e10fca26343978049084e230a024c0a1009221dc204805500b2100c20380570a56206408f88fd056a24540d3892f161a322c455875517be2d0419b883a813702e4449809b05ba230a213c11f0bed026e050804910ee026c08f88fd056a245420484070806016402b80550362109c4568807123222ac58f87e10fca26343978bdf0a5620ec40c8163066e1cec5a0442781360fde0b480e5076e0856067892e81732fcc05c41b188c605ac00d40b98142012443b868b01a2352c52184cc81430fdc48880b912120ad448a85cd042a21dc0d8809b023e23f420484070806016402b8055097212f4408856107da109c3958bc1095a3324449867508820b7400d80a11186118c48c86890c91110606d82b6884f102402a805900ae100c203811f11fa12e440884bd017224241fb8911056a24542e68523014224621fbc11f11fa1024203840300b2015c02a84b9097a20441f683ef0e9906c605c89090136047c0c483f7122206c41f7802507ce327c21784270caa197c2cc809b023e23f425e8555087f22a42a543f7856a245408f88fd0e0e17343dc879b131a1d7c2b984890c1d06c61f7811f11fa1024203840300b2015c02a84b9097a06c4408438d8a4e1bc20d8c3ed08c20fda0cec1a71b2102e62d18901023e1daa04dc11f11fa1024203840300b2015c02a84b91022184c04d88190172134a04dc11f11fa12f430986091222102402a805900ae100c20384b91022148c0d888c301360fb416e8bc1112502e605c88590b5a0e3205cc6290812015402c80570806101c08f88fd097220443098683097a148c1b38609122206c446182b5122a111421f85d304be18dc3dc898d0d72084427188ab10760a5419680af0172067415c438d823e23f425e86130c122444204805500b2015c2018407097220442228441087e06b41c683df0b0615fc22385c70aae27521c6c40900aa016402b8403080e047c47e84b91022184c34184bd0a460d9c3aa8765071a2afa314c1b111860ad448a831706020c6442c88ab1a0a20ea309c1b11186047c2fb89188363047c47e84bd0812015402c80570806101c25c8811056a13742ec891912222c7c3f2877d0e0e20640d888770092168e2b085a30942070c38b83df0ec906c6204805500b2100c2038057023e23f425e85d912220ad426e8919163e1f943be870710321cbc22284410eb6047c47e840900aa016402b8403080e12e4408856107da11bc02e84a10c52193c2da8abf0afa06c43b244d390ee012422344cd81661d9208fc6130f3a1e1408f86790cda133443b80490ad2018c1f6859f0f962fd2266c3dd0999047e2698909056a24543098409080e100c02c805700aa) (q (ReplayFast.packedGroup 6 0x8ec121807a837b284c5038d9f0f99047e03381a70b5618ac03388c70b56069c39d82dd056e225c05980a317ee1f32042c06700ba069c26a889f1b22070c3e6406b82ba039a033c067010a231c0f9806a810b01dc42e892100d6019c08f86af07de09f4019840d112e22bc042892900ca141c05386010b6e16e42d382d2810b1a54185828b0baa18bc1ae8a5501761f3c3ac86f3137e08f453782e307e6264c09381eb0c0a116432e87af0e621d040de8c7d010a00ac28b846083e70b7401b8897125208bc3d6411f924e047c0f98976823f047c49481f3806e16ec463411f823e249c033806b0ace07cc0ff83390976247429486171189047e493806700d618bc08f85f50672231c01b820b1251047e03589770d3e1a8401b86171012231c19c811e84170fbc34e862103e6187c28f864f12061ba20ffc69d164207cc36684c90c2d073627484f9101103e60ab85250035019e035806708ca03e4149820b18ce24a207cc8971afe082c494806b0b5e019c0ff892100ee217413e86c30b762a2c07c86af039e0be430e81cc841701ac2d789210ab201dc42e8037118e09f42dd81e1081a0624457830b16a9019e0358067125200dc46385af04fa1b0c0f08a8b0cba34ec5648767039d019e105806b00ce09f446385ef045f0a4c69240678b5e019c3228a8b03be34ec0e78299019229aa105c9210ab201ac2d78903045e19740ef81e100da18140da818913121dda0ffc06b08c207fc46380371252082c0aa816700da08be2d78acc841707fc4638037125201ac23089210ab201dc42e855500361364293820b062e175435c87d513de15cc0c48174841707fc4638037125201ac230801b0aaa132449384f913422022102ca3501cd07fe035846102d2155400d84c903cb16bc13e878883370c2c4b5412d8a9e10a400d40d389f21b2a048cac1138a2ac2035c0d3115e01ac44b8091025a24a438f8137826e0db449788fa826f0a541d883b3125e1f4c09586ab05da2c3450c8204825b225c04882950bde231c018836f0e0e0ec409b892e81230c8c6bf406b81a622bc035809106d2323c1d9812d125d0246463806b01a622bc395829506fe102c415406b81a622bc490807705f20cbc1968323124e231c288809106fe01ac4944091852a24944158aa312522a743428a5f0b7e093446c809113b1034e6be82f905c2249403b885d01a6079444b828b05ba231c25d8337067216ec48e82110f9e1d6437989bf03ce02543388677055a0abc07383a712e6075c0cd8c1b1251025604a80e3019634ec15b40958562028c05987cd012a03941d38a4112e5025606784410129079e1a9839f073a039407380c30562267416141e581a612ec3a840d39afa0be4492892100ee21742e780d303ca0ce4493869504221f3c3ea89bf13de079c44b82931056156464485710312063c0ff825702b20eda0ffcb51138e2a8c3028929010e28f403783e083cf1a540b483b704ae24bc5a8844f0036144c29383f31251079606988c705ba225c01b829312521a1463382d1165a059c06487cd01db02cc07340d39afa0b84490807701da231c01b892905ba225c1c3816703ca03946ae80e70592034469d80af0166075c023834d00fe25dc06941e585ba225c1498839039207fa076c35305f2249403b885d066e0ce41cf839d107e249c10887cf137e03b44948ab10a02039c15881e081db08443ed87230f9e1bcc34a839106a6173c40688dd06ea22b444b806f051602ec17180ed01e6079c0f581e50c8e109c2048447012e1ce4272814b080506b61bc892e80ef01dc21541158276153a03bc3bf00ee0a4c08a862f11ee06b415b80b30146078e1cb87cc80ef01dc44b413f8b0219ec5a0407785ba231c19a81150b8e067c390827100ee0ee208acc11115e11c44938695022a231c18086b30f9e26fc1cc892505ba225c1498c11115e067c3ad8b651252319c1398a3f1aba32b43e64115827e09a40f18115124901de11a822d00ee092a08ac279066a067c597823517de007403b81150099078e1388471124e0cd460888af07620ee40f1830d02b620fa0f1c35304d211c44938335182222bc34a86b30f9e1f5437989ef03c601dc456824b0c361c4a0f1c235046206240d681e312420d2c171413f88e2249c60888af0d2a09a420987550416113c216813f107e0c345a88257033e08bc59481d6827f096c09f88c684b70d041058429085a02bc59e420b84160d6c41f420b84d2104c608825b0416231a125c12f0d75082e19a819f0e4209c4116824b0d6a082a12dcc11115e11c449386950eaa0c3435987cf137e0b7444b82930eb62d94494825b18ce24740228273010212ec0b3475b833e28923aac92508ba24941348ae904ea2492134c269085711c4493426984d21d5444b85ad035a10ac4b347559afa0cd46bf473b8cf60a6414b84d50f9910ae11181e084d310ac46383350e76241c4b9837704d20ec239dc9210732249421588c7182222bc30d830d107e067c19a8bb28c3724a419a8c11115e1a5462e87cf0de62de430d889705160d7417181e3033e1c841388be5174628da30dc3350526242c0b4816518f6186a215c42b0e5700dc494442b8e5610d421582dd112e0a4c39d875184b6247239dc4bb0aaa059c633472b87321abc2fc88090b6a1a9416e88970d0a1bac376813d070e) (ReplayFast.packedGroup 6 0x70406489b903a60ff206ec0e9144e25cc1b480dd06e62c943e6437381d2289c0ac80210c2d0da60ac8177151624bc11bc37314c1037652b8b0b008e0374513897315da13144a5892f151503a652b815903aa074c3ef85af0b5a011c31885bf185608dc1fc844f07ae03a4214836909761efa1b4c1590312295c0c9846906a60da42a285871aaa16042e786038976217a2c3cadb128e250c04888b48a8b1e644df84bb0c0511a60b28b0f075e2cb429a86c716cd10a646f8469081e10a45b38b2c87af295c3ef804707f230ac0b4846308b6237c30d854516ce2cb44a48419083d03a61ba8685059a2cb406689490832103c1e480e9083e126437d80b10a1908de61585ad0b5e1f7c0ac81d303aa0f344dc83f507ae05bc0bc81930c8e08dc1ba8c1c846f1f7c52b815903120af4327816512e6237c11b82550c0a35542ac85750f32261c2c38589037612ec3a1464f9aae1f7c52b80e7012e02c402986f711be186c1d785350652160425d887d125a0c0e42f88b105130a24181464794ae05a431c84c50f0e02c42aa854d00a6137429986f7083a237c03680d504a916fe52b81590fbe16bc2d68631123a12ec0b480e50b7e03344aa83f5003e0f9c37b8411085e319c299854c8b7f295c0ac87df0b5e16b4318804702d2039406483f91a761f34231817b0326319c2df89288c63011c01280210c62247425d86388c63294431c864707f210a423445bf808e2494490887b10ba182c2e78cc713de1eec4f6863281d31a141ba80e90b7e0edc29781688c571c542aa40dd8192029406e462194522a12307c28914150b264a48419081e143420f415982b20b24072455b94de156a164c621038a183c16446218c1e056400281d7125e0e7453042c9819a0b24587806c82b30fcc0ac461b876e1314497460f8c1e071431080cd00da185c064861b0382295c31580b50c6118ae24f8047078a18aa318c60f038a185c31080cd00da032452b861b093e011c0e084b90f9a008c315c3f90976118a310c60f0c3f0714542461b8c1e071430b89730382295c07284c50192034403680470f7e02d4011891d07f212f4231461792e6191c50880e08c1f298c0eb4603926224d455888b086070c0c4b245f59102251445a8863172a1faa2dcc02101cd160625d87df126115ce0b3815500d9145e0ae843c8a232c2c4f88047023d141e23d83c889e3121435e809b006d13be231806c89cb059c231801a89ab118c2aa44ab88f60f741e4447188ce201a22cc4610aa911362ec8d00885b13d44d6442b8672281c5d687b31b9202cc2d1440d85b620bc25d82dd106a1c0c25c883e88170a544bf440988120c8c331440997fe229a1f9c26b12e504d6009801502690f8639b83bf114e2eb42d18a0716e50efe1978339114d0e5e2ec8230843f296c4e187b30356087a140c86d050220c21c6c46f0c1d0b4e14c8ae085a311840ae8554855b164432c42698b5a291a12dc011133107fe12181ce83c717645f7406984b624a413480691a1e0be43388ce905a6251c12d892911f220a43458561114a15640f189511b3a0db4426838d03fe15c42b983cf07a606246c887ab02de0b444a984e305ba1ae446a87cf161a261c45e846d0d2a180a0ffc0690d16229468789ef0faa0b740ff88d505620ab419a8b0d12a621ac10888bc871b01a433882d3128e17342e7895314ca21aa196c44f0c6231120f1c0690ce233a4169825b125216bc50684ab0dc203943d581e3135101a612d8929097224d40348953055a343c46a832d055e0cc46d0432d84b624a425c81ff126901a61698947065a096c49484bd06da213427186af05a60e345ef86b10d7222f434682f906320c8414a88d510d62cbc1cc82711b3601a42fc8a82871b096c49484b9126a12f416989470f9e1f544c389ef03fe028c6cd8ca9052e0cc445282dd11aa05a407280cf125e07840eb8501036a06fc2ac858b00da15c41f48463181d0db6057806a869716bc230840086632c9c068866710b50cb62ea85cd10d60e644a842e3838e2a020ffc0e301a2032c45282dd03fe2352156c3391a1d096e6ab88a5055a02dc12d8ca913c2032c0738935097605a212dc0b7132e364415b829704b50b4e0d382d312c224a2169c19d0b5a0b4c1714301834e002465583e303ba09b40e742e3914a16b468781a703c20b7446a83a9073a12f425c83f712690b4e1f18bf70f550b466878339055b0b7446a4269897224d20ffc1ff1252265c062825b94621eaa0ffc0e7097a05a20f1c4bd02a906f627a86ca823f0cc4064881e812b0fbc230844c810b240c32d40779ade019e03b88c700ce17bc0d38d9107c6078a03bc06700ee249c19c81bc80ef019c0d38077097624746be85ad0e7607841ce809480ef047c492808500ee217403381a7161a22bc10887d70efa1f3c4df86950ba607fc12d89290dfa113c31d863304ae1814134807d115a1bc2134c543076e118c456425b8c162d1c3198513089e152a0ffc067023e2494042807710ba069c58688af04221f3c4df8bbd0ba607fc49487d11562095c1a9823083ff047c492807710ba019c0d38b0d115e08443e7875903fe0dd444b8d7d0516079a0ffc6af023e019c04281ff12de082c118c169076d082e277838d125d07fe19b81a7176507ce2788b1080f7017423781a70afe008c65589df01ce))) (q (q (ReplayFast.packedGroup 6 0x1f0c06480cd1632213c0e080fb004e2204008849f09b61eb42b4859d110a18142e78a7d0f721e6c2318501113e10040c4814881a303240668051016a02943e181c10022127c03680d109b615a40e582530b39034607d8011004e220402880b5014a1f0c06480cd163202c418a849f053a319c444806d01a203dc44384f501b60704002814d199a21e4437834906a609140eb818902b20f3424a867509a21b44325854d0b8e2214227809082b321bc34d88810aea120c6b1414d81f6009c4408051016a02943e180c9019a2c6442780b1062a0a74633888900da034407b888709ea070433682cb16ce0f340a681d70482061a0a6c18902f207542ba825513de18143dd8a7d1ac5032602880b5014a1f0c0e0829d016203ec0138881000a03a4072885b059a2074633815504961d14336866b111201b458c818703be18444278315031203dc1a488870e12172c442825f0245014607d80271102004424f800501c608ec07380c902ba059c03681c500a21f0c14e8b1918ce0c5444480d101ee221c27a8957093a125c54d83cd0cde03f46668c9104a621bc1a481890b3a1a6c32585750906221207bc5af0a0203dc442405181f608ec073816700da07140ae80e30192009c4408011093e00240288189137206846288c01093a213c18a8ccd09b213d427984e710de221c00586950baa1adc3ea89ef15b6164c2ce405181f608ec073816700da07140ae81d903ae1d1407e844b09e601446a440fd8cfa19bc43c402781f603f40d4810710f602d45788b8301ce009c23c848f09e613dc0b3800b0bc60142083c4b9002103f607e810d0a2221ea07ec0fb111203f40e087c3053e03240748c6681fb222434284230f8616b453c40fb89760042068c1c50022127c56481dd03be062412b890302c20914442884f0246136c2ce867b105501e657683ff0f860704224402787ca06a4013401180221a2c0688a43020e01e459f847f079101e6083801101f62c2c34580d100f201fc0208a43078e03f41b3410780222c2c6a5807f008202cc6af40fd8d160cc437284bd00ed03ee03c801101a20b145d38abc80ff004434580d100fe2af4074885b01c903a60b380e480ff004403c868b01a203945d38167058a216a03cc0110d160344634867d00f212c4072852502ce2b8a03cc01116160e4c6af8041800a004434580d1148601e43e28b271a96001405a88c70d16034403f8c69059a19f40e284b10262010203fcba7025e0714020c04100d901e60088d4b000a1a2c068829f014a231c593885b008312f40b34011800a232411b8685002201e403f88b100820c3c18b887d130624ca020c237000a2324008807f1162297c06680790d021efc14d8c670d520dfc17c885f1b7a2ee4471804103420c4411a8d2901fa1fbc21a8aaa80ff0bec17f82fd10fa21041ad885e80f3004411b800511920a740e08239071e22c417e885e802308dc3428005119201fc008829d038201e46138d391acd01e6181892d01f60014464823700f201fc0e08685053a08e44588559008e0e3c42f8b2d06a6290c1e6893104be173c0e982df0ae224cc43e87a113de1a74074819517ce1da43dd80db016e0e6c31d83f5040a14ec2af40fb80fe0a740e0838f046e08e43428bed165a004400288c9057a15a42ce8597040e0fea03fc079046e1a1403f8423078a008c4dc81d7000a2324073874507ae0b3a03fc07900fe0f1401180fb058e038a07dc07900fe0f1400288c919d2359a03fc1c900fe083403c8303046e0a7c064868101f629ac0ac8411020e0534139891d02ea24c46c8837284e702944f9414d8606001c03f820d1aba06ca03fc079060608dc34280051192217c03f829f0d02108c633827302b205340cf8d6682b3001c61583e6829b104c218804508ad01fe42f8079046e26e41e2807f03ae1d1c0b0838714c101fe42f80790046076403f814d108101fe42f823714da24c40e480051192042c03f81590656359a0acc6a906fe0a6c17782f113b2056203fc1c900f20f34181892d1162074c03f893283a715642e686950f3e15c203fc005119236bc6b3407985061e4411b800511920f5c633807f0382074c16f887d1aba0fe43df807906be009a03fc2370d0a108c1418791000a232463382df10fa34e40eb807f07f10fee2ce86e705be21f46748d39030e16121ebc2931acd0e3e11b86850846319c65f874716321efa1bec16701cd03ee07d823686bf02cc6b34283846e0d7c1c78c67053e0a743df837d18ce19ec00281c90b4e227c3f981a105050e3e1be81c9089210021afc237071e319c1af83fb008e07221c7c2370cf6220c1bec04707f90c0e11b8685023e011c4c840fb9a5203ea11bc005119224d4181887d0b82001446480ab016e08da181c00505be232211bc10d123907661338d4482b309340ac414d829a039a0acc6850dea0e3c3528b28823702cc65240e9838233aa06ec29d0382065c39a81d90482240c13a80cd059a0df467c8206800b1f7c06e84bd01d208dc497815902d2039c31080c901ba12141eb81950e5a16a40cb8193012e077c0c48a570b5e001423a84290bea21f41818930800b05a4073861b000a237c08d84d4885312e406e43d782b205a407380210c42032447080dc86e721f44588841125a217c04f828886d31e6c56d40e982b2187c52b80d1008e) (ReplayFast.packedGroup 6 0xfdc3d9892f09ba2a2c0348501061f0d7407b430385fe20bc38180b7097603144cb884105fa038c06587b285ff0b6c17dc00510610b1e00282c5106106b61d981ad07710b1616d842b105d08ce0de869f0d4202844bb42178a2a2bba109c21704262b6a06bc6c70d8a035c46683db0466256c04684328483069c4a640d78d8e023c06b88710f2e023c06b80b710e1035e00782a701ae0d2446882db0482223405a80a5011a1f140e0875711aa28940eb8257029d09063638aa711920a9c1a484bb05b6223424b866f199a083e2b980e6811f083c0478517067e140c0588240851b1a8420f408f841e145c107808f0162140c55384bb04d3004444c424b84c22b62122c6750d3e1a843b9849a83a7065c0e9408f841e023c55482db1ab5023e1078503011e083c28180bd04832a9c6b5420f918e00141a281cb912e061616d887a811f09a40474101838e075a05fc18d0aed023e05e849b101e11ec4ae89a280631aac150808e801f003c0188602801f040442e82fb10d2003c17c82c510aa02fc1228283184a20b44bf831f109d02fe080885d05f621a400784f7105a0c7c42782f9017e102c429410180622eba05fc00f058a21541868307051a20b2018c031017e21740808869058a215425e8169001e0be40c2882d061a214c47d83b304f6201a0c2c2c510aa12f40e5885105b60a32080c101105a003c17c818510a60c1412541858062003c17c82c510aa23ec092c3f302490406162885502b6039401880cf058a21540ad800f05f224bc1dc40bf858e213c00782f9017d00c600782f9058a215412082ff10d61a0c37d8869097a217423b830f105a0c3418f8853109e083c01886a9052a0bf418185c3030a258c080870e861f0c4412042ff84820b1442a82ff10ce1c1443484bd10ba0c3c141882c862312f442e82c505062152187c4bd10ba003c17c831f017e213a17fc6d5048218bc29a82fb801e0be40e5885105b6092e125884e84830b1442a847509ba1764434886b10ce090428085ad10c60b1442a81cb10a20b6c427828d105a05a407280cb019e105c6dd892f10ba075c2718da684830b1442a81cb10a20b6c427816901ce039405180cf1b7624bc0f0400f83962144007824084b7071c0ef400f801e21741628855097a12e442f825b10d6137429181b1115a0fda12dc2c510aa003c42e84bd02d212e442f825b10ce17642308555003614740f2425b858a2154007885d04b621a425e81690972217c07380e5014602cc0678dbb0f5224bc0eb87bd036a070c08c886284b70b1442a83390497281c6dd82c510aa0ce415d82b30166092a007c2c7109e0b1442a8703058e213c00788670976217c12d80bf817e270c6b8425b88ee213c05f82c510aa2f4419c832310d2214c5b687d513de02dc55382b7093206241e683db0fce15d4431417588ea1c2a007c2c7109e0b1442a80b70c72072c428800f10d60b1442a82c7109e02fc4bf832310a60d7454a88690d1e0a0c41680b709762dac42f87cf154e26fc54c871d02e9003e163884f058a215400780bf12fe0eac20b40bf8cfa0bfa007c2c510aa003c1bb82c7109e0b1442a80b70fb9003e00786a70d4a2854163884f016e3022007c2c7109e003c341847714fe0c0c37785bd0a521dcc689400f858e213c1628855001e180c05f825b0c461a2417d425b858a2154163884f001e180c05f825b0de2150417dc24501cd096e17883330c4619b433785c503fa266205fc2c510aa02fc23c851f09ce283c12d854f0de2273405e81571282040c19183b0817f0b1442a8a150ee613cc22d82f1093a10ec03080bd017e012a024c5cd0ab2322435c84530ae2137c4008048801f0b1c427800f0c5e17ec17d8d2f07b6125433e89b685f718bc163884f001e17ec2da86ed0ce226da007c2c510aa0ce40078b070d3a1d4c2768a150b6e0bec181c68308ee19fc17fc24b05fb0f7405f849885f70b1442a83390d3a180c38442f18d12153c2aa852709dd0b2e3178a05152d05d62b08174828f051c0a184d2858f072c5c942c583960b74428429f8aaa1b942a6428f808e0342146c1630836213a141c15b087909ce1a989c884d302f44fc82bb0bca26e2125c2971b6109160e58851016e090616d884e818f031c49740758c6a01d4319423988c2006a11bc28d1b5108d62ec865482eb11dc0ba407580ea134a103c6fb06521d4a0e5c005039501e603c827f0065072e0e582df10a9072e08381cb10b90816255849c83ab140439f41d38aca09a20e5cd57109d05d61f6859f136204ec29841598d22181c4e3403d89da2bda01cc03d00720a2c2ad414d829a0b9426184c70b4905363b086f30cd21f3c26086b68293176434483b6823331fc62e40f7951e084206dc02503ad03462d7874c80070a3c00140c99756212a03cc1c909b6004424f8c67070e19ec1668035142101460b3808101ce18ac08c8554804f009c083887a804f009c44080fb0022127c02880b5014a02c43e180c9019a036c58c884f062a03440a4855900f2118c0a68b2d0d0a222407b888709ea15545b385cb079a22142e7860b1829053623188810ab2011c427814d04fe22142e783f9079a1e1c2b8854d0aaa27bc37287bb15a222220a6c0810e2a18ac029854d08221b9429940798022127c0a4804701a2014405280788293034402880b5014a)) (q (ReplayFast.packedGroup 6 0x894007414b8656003a09bc1a1001d043e0c9800e81e70664007409d8356003a049c275001d01ce0cf800e80e30cec007406b8682003a02ac335001d00e61bf882a80570c8c09b40178456005c14a81fd19d20c8c46882dd114200ac4a8810d1aae2492015c0170d020dfc34289e4803b16b455f401784ca00e44878017003a00ac13288b900d621240fb81bb066a253c0078b6d0faa27bc05b82b70312069c4a18b9515b6105c2808973074e096a00bc02b00aa005c0498a0080ab05ec0c0801d04ca075c49781530976095200bc3070cfa00ac00b82fd05490076132801d00730014450401d80560b6c44280b700560b6c4428265013a0adc0c480c5132e06ec4a781f7066a003c0398b95128622e434a801d05160e44035884911e220844cc849909b2139c3b986b70f9e1f6c3ea86f3137e1c8c4f78adb116e25441ae805500720874093823d021e01c40a5409d85b6221401580c5132e0a6417e801680e70b6c442802b04820b6c44280b700550156132803b812e18e2015c313121e0aa4132802b0c72028c0598db70412005a00ec265072222e4035884905f20c241868305001e28144a78299052e2cbc0cf8017003a340c17a8a028057249425e81e704c622e4189805512a20d7434d828b124a0994035884911e2208423a894f061a138c5ef87cf0fb61f5c3ac86f3137e1c8c1ad82e5024e08f44c986db0b6603bc07983eb0f1a1e2c3c7873113fe111c213802b007631f40db898103da02741e885d7021e01cc21241e78626243c131893103fa099445c83130516249403588490672253c5ef87cf0eb2079c1fb426389722492105c25305b1015649284bd00a906c60b484dd036222b41c3854f12de082a02ac92504ca0ccc131826509ba01541c3433389ba249445684b907ce24c2189c8a1060f0014132430580d621241848305061a003c4428a65129d0aa625e892483ef28644e18d2303ed07f60c881fc84cb099449288d105ba041c450426591a20b7c4428d5717a5095657f893080d701ac057822b910a0b7c46880051219085e25e836c83e31054007406b80d612f44928217110a265c24c84970f0e045c0f88bb2842f0b7c28c88d083fb2864503801683ef36dc15d41f585262fb20f8c9c31b6d06ee5d683391386348c6db85a281c3032c07041ad999e1fb20bcc56b037e07f40c3416f83e2003a092c12514e904d60518b2e81ab08ac0074041897612f416d80111132225c020804987da158428081d509422bb44a54041897a12ec16d8011112e226423b8a31097a12ec16d82df087a004444c8897050620c402080d5019e032c49787c713522a2c45085ad113a05bc4528683009208340c68cc70f4227bc4d987d512fa228c09a86fb111636040d6860f0b06177c04b80e712e60e7c1994049887a00444978a8b0b5a22744d488a1111e225c0078c83036a06fc4b9806d01ce01bc058883102f2228c27085cd189217342ac80490f9e1f5c4c3877d0b12162c30683e9005e0cb43ba863b0e9e09920bcc33d0af505be49787c7151616b444e89a9114205bc447889902f2003c6838c83036a0e2c08c87ed11461e9419e81f70f3608b42ef85c7001a30f20bcc60b198e287c0a7879908a214e412c8987137e1b5c0dd82170d2e101a06aca9301c603945008831012e25cc0a987c704d606fc4d48a8b1906075c45085ad001e05ec0bc889d198e0a244f7888b0faa0dac4be8255114604d4351832919f60352047c3c50931010625d84bd060e0b7c16d843d03ea0c1402082ff011e228a0fac2db05be10f415482f90022226444b88a3011e222c23b8831055628c418d88a1001e15ec13884bf114a068c44e8313014a341c3e381d703ea07540da822d0fda171c1b487a48627039c1008c3501c608ec1d289730bbe032c0828504860f0b7c16d84bb0d5e0c1c18f8313086610f6008888c88670a0c17f4313897612f44578313123a328444b41bb8ee21d0401781bb0b1910c661a84808117039404580e6885705a40f1c1e3001d10a62308bb086e319e451883708837000416888348827019c43d434989ea11dc1a4440b89ce285a1a1c343001d101628e854e87f7069c65a43f58bba17ac05043f38f46003a103c5e9001d04d619489cb0d460dbc37d820711e62ea46538671104e13b409a43e78a4606c21afc46106bd0f9616e83dd804e21b20a5c4270e72052a185c4610df90876185835d0d721f3c3ed86f30e9600e410e43d987b2116c20043d7802a002c00983c6879715a41e543ab9516073a1c9c39309f213ea1c9cbcb09fa25b21c7c5d30c6902e605c84db03921fdc202438782d213741db437385ba21c21b1c4610c12152a1afc57300350d6e145835d15a50d262308687035d084e3f087e50f361df4109863484ef09dc0074175865205d213cc279001d0d162ee8d30864b0c94007433189b2153a124c257089e2d3a084c10906c506b60d6897306ee2a1a0edc1db0406092410d4303867a003a17dc559079e11b2170c30305c20bfc41742e185f60b8441f831192fe270c05b82971b920aea170c2e1097a05a407380a301661ecc0ca8169057a039418880cf062b10344204311925e0ee40eb83af09ba2d0a181c2c710961a5442282f916061f3c3ac82ff105e2f44002883105160c0c41f84bd097205a442080e701ca079c05180b3019e) (ReplayFast.packedGroup 6 0x18542ee86f10d9a1bac33685c505d233b43428d7704710b4603b88c6810b177430a85cb0a4e02142ee853f08a9015e1e483c70972015c3df426b84d60eba163c87118ca234a162c2db05be2232158c37310d90a6e14c81e983d2223214cc2dd1b190a1e1e681890ebd02f605e8034847b0f342ea876281bf1c5c44c409f831a15bc0348485006e234406f809f063612f425c8461119210f42d78299050e10042ac83cd0f05037e034823d0ade121401b88d101be00d425e84fd05a10a662d786270ac20fb40f187270e79037e2b78485006e234c06f84bd0835037e2ea818d01bd08f62b78069090a00dc00b823d050b0b6c141c1071119099600288a2847b12f42ec421f8ffe13e42748bc709021b320aec15d006908560458cdc825306ec18183b880eb04a403a41a398f61ac2058c0b1006901c6038803480d3068c03482db1111084e0f183df0e2d05461ed8a5302a1078e2b081e283df0a0c01a41a3914a01a444480051471058e27b8034827f13140b040df863e138c04f80de81ef058c01a40f384a2075a063c16b0da502e623a81bc806b031c01a883f01720bfc417839106220cf45dd884b016e265c079884904fa03dc42285d503361f544f786c301ce12644b98645079a14dc0e340f7817203cc424827d05fe20bc01a883f016e03142d5819d19561eca079c0b905fe20bc1c88035107e0cf422182e0818f02e417f882f006a20fc5e8821e817320d416f882f05ba20c401a8d57107d01fe05b8312807311dc2cf403581e604fc417803510660a5403f8835021a0b744268039106101fe09f882f01e602e4063807f032a227a063c0b9006a20cc09f882f01e600ac19183470146003c15d850103be0eb406340b9827e20bc07981c7038625cc03f80a301cd01fe09f882f006a20cc1918dc90ef500d625e813f105e03dc01a80f3090a02e4426856700fe20c416e883509ba0b8402e81a708de169c66183d905e20b54287407f897201fa05cc035109603dc086883501721f844c6821101ee0b84064c1bb034502e607b810d106a04fc41780f3017220c406489930c0a0b84237819d108e01ec3d940b9806a03dc086883510961a5407980b905c1078e28081d50942252a07bc1e3106a03cc424810d109a01e407b41e3909203cc0028831081a210425e816903c60b6c41741e3850a03b43d980a301c1052634786050b321b641a98148830f0f2c07840c98ac20c5201ac03510620b741628834806b00d414d80f3000a00e441a810d109900d635780f3006a04fc4178bbb01920434426856705ba20c40e480110526108c24f8ce90e921ecc2ce8195147e061c2cb823c83630fbc171413f85fe0b7c41a4035806a0b1c41a403589e2043442681b1021a213409f80f309e2043442685670d5e1b3c3a980350dd6165c1a0403581e61214086884d0ace0e4426485090726148c29385b505e6018c2ce803503920e220d8c6cd027f12f42af412781261952079c0f3106a12e400880f785ba20c207ac5d9061503ce163884b03620bfc41780f3108a0d1c1c88409027e12f425c88410c2620c41ae80f7034e18b442440f3858e212c0d8868f01e612f42ac813f05fe20bc1c888370fd212e442086131062078c17c840915aa2d541ae828b0f9e063c0c5814d01761bcc4df8237024e03d20f1c16903de21240f1835301ca08541d741ef8bb211841dc80f91079078e347860b15321f841098c4a827f03cc163884b03621a3c17f882f17a20d1c42284bd02d2078c4248263037601cc0eb8353036a0f0c2448c8481e70bfc41782c7109603cc02a85d30baa2124422813f03de16ac06283010f6507be09f82ff105e0b1c42580f300aa17544228299131504fe17f882f058e212c07980550baa21142e988490b8e0ac45cd8d9101e60bfc41782c7109601542ea88450ba621242e3856d0f6503ce2e382ff105e0b1c42580f31092174c2e68845142609945f582990f660084011813e81e7171c163884b05fe20bc1a388450baa0c2413c834d01461ecc07981a103de25cc25e81e2869b0bfc138882e868f284c5038d9f0f6506c642684bd068e212426e82ff105e0b1c242802b10660b840d387bd125e149c0d8434789ba0bfc417834706f222b441e846702d601440f1434784fa0e1a1a0c3a112d90cf6204831086770eac0ef43358b5633e217dc4930046310a0a5c14b00aa229a16cc0b311d10ae614a814b056508361e982fa813b0b6404e82b8840b081424b409d813a141a09ac5070931003e09a800e8347068c00740c7841a031a0edc20d03b50cce1068ce481af083406b4051841a01420ecc1d9001d0cae536800e86272da4007421f843e003a184cb79001d05860b0800e860f296c0074305841a316a089c20d02250bd658c800e85cb230400742d98dc6003a154c399001d0a96683800e84eb320c0074271965e003a133cb71001d0996525800e84c7239c007425591de003a00cc019001d09065c2800e847b08345a2422d955a003a115c51b001d08a6501800e844b083450d40438086003a0f7c1ef001d088e133800e80a70834029421d841a17fa101c229001d07f6111800e83ef083430041ed841a17f20f3c347001d06ee138800e8097083402541b3841a080a022c045001d06ae10681b2834308b4007419f841a0d320ccc20d069d064e2f6800e8303)))) (q (q (q (ReplayFast.packedGroup 6 0xffc2c886c2807304bc1f787050d9200e4137809e8073015c0af84ed007213fc097830306520dfc0d981f907a90dfe0af84ed09fe129400a415f825e0cfc1f7805706c215841f684cb17420e62097c12f07da057c1b0c05703bb12ec699412f83ba071c0978d5300d904be13e870505ae04bc1dc42d78e0a26920eec1dd0e0a1a8436683ef05ae19041ff41dd86fe0d8438283d903ba004a1bfc70507b2077400a43618e0a0d841bf83d98d3e33d21bfc00b03bb11742f581dc86c3252420781e307aa015a0afc0570e0a30bc0af84ff07b21b342ee83d5007300e41bf836087b31c140af84ff185e015c34f80130016005425d80490f7d057e617815f0d9e1dcc3c043d589762aaa1e8ca5d09fe13b45e183450d990dee0ad83b883bb0fbc59941d387de0dea0cfc08d0d320b3434c81c1016e21c404681d3144a07740eb88cd0b5e095c0c688d10246067c1738b2c833f02dc4388699011a025c0e98a25119a0a240c68123033d0b360e0827503ae0334262874505990f2e0588163092d0f1e0588aa6841702ac10540758c161f3c3eb8987137e1df40dc8b4700ea2a621dec25713390dfe09d837e875718141b943a7815a039a1d0c36906f10e7e09b87c484170de41058376862702bc01a8db2833f0c4c453410b8216067a0b6c10b02d90e6608585088333042c286410582160662060c10b0181014e0858052809b042c026404b8216012a081c10b020901ae0858102806b01ac01a41e783ce00d21c4c4fd00690e1e27580348087010c01a4117822e00d2056c0ad0069056e0ad8034870b140c01a4327864e00d219fc33f00690cde19b8034815f02bc01a43838daa14d21c0c6d50e190dfe36a853080d31bd403443798dd601a21bbc6ef00d10dd6376806886e71bc403443718a4e01a21b7c4dd00d10db62cb806886d3188c0344363870201a21adc38300d10d461bc8068869f0ddc034434d870a01a21a4c52900d10d1e296806886830dbc034433d86ea01a218ac61d00d10196032806886270dfc03443118dfe01a2185c6df00d10c0637d806885ff159c03442f38d4e01a2178c6a500d10ba6341806885cf1a1403442e38d5201a20a6c693029905662e4815885c305f42c740d7890a035a16ac3bd07a902fe2e780be85a316ac18042c98d1e1b620a8c07702a10a7e0d387bc846b09f411a42938b7608ba13fc27f1b0508f602a830883f317740fc410d821a0072117c01d118d085e44688c705f208bc10b88c6845f138c51187cf0faa26fc4f784b9119212f411788d1047a14040ea871703c634b462681c7041d08f63478c87023108be06882a9069608f41f64217842e00d208dc11b11a507d62d683fa82a321c416d843c8237015c00b40dd86e20542055c51f00d102a62af806880f324bc0a98afe80ef0b7c1f2401d8bde03ec16f807710f6007403482dd112e1a0408d868506fe2cb43e6407780ee0074034839105a2157c16e889705be21ec14980ab023606745a0822f015e28cc3e640778bde01dc00b801d00d2004403c849f015101de00e8069072218bc16f887b082601dc2a982dd112e1a14008829303ea127c6338573135e34ec07680e70f9a118c5128b2d008e0a7c17d83f880ef0b7400e806901ba157c03b40dd81f6225a00ec01d006d02a602384bb01a100762f7801d002e0b7c43d85ab07c6067406e87cc803b007435786d5072218bc3868076803b249c01b839105a20b7c16e887b112e06741f18d7d01521b1400e42398c1201a2119cc1f0d65089e29180688443064411082bb032a281c3d842218322028c50c87b083e727a407341eb84fa17640e6417b8c72146407180cb03d625145d6817b0b4507ae35784bd124211dc17e80c5059106be002889d04fa16bc3228a8b02f6064e16d888082f7069437087b0826319dc5ad412b897a015a093c0051139036625c892080b7016c251898103d60a44173409d892e309404e405f80be118c1ff80e501160fb406c40c782f619fa050c4e7141d027e2cc8656812b071c16b408594b2104a02bc0570b960214274830a80af02142e5805708f213a44d6844b083211640aa89a880af172c04284e90c52015c03480950c5e031c01b8871118e027c0c980950b9602142748629082208cc0934095810a1a842e584e903e6233c04a851d08fa1b8426b854f0256040a04ac5cb012a034402383ef08c2034432e859103bd02562e5808509d21a8404a86cb0ca615442908902812b172c04284e90d42240c098854b0ca61b2a042c05700d202141fa805700d202140d785cb012a028422f822107de197a110c05700d2021404a80a10c6e172c136845f087e089a04ac095035f015c03480850b9606bc31485e70c6e16ac19a8b870852065c4a4826d0ae6022a0d7c0570b96118411084f508b206bc2a5834906a1088602b8069010a18bc01b8a2b051e172c32a826d120614941af41278b96049c02b80690c5e1c7c03480c7006e027c43840c7806e233204ac5cb0129021604285cb0bba031a0e6c1690771031e13e8654810b172c13e86550bd6031a02bc08500ae13e422a40c7802a002c00983c701a102162f58057810a172c063879306c613a40e680150016004c25c80570d061efa063c5230a3e0054005801315560f2425c82211011021630a85cb010a1bc411c80c7115908e634e85cb010a) (ReplayFast.packedGroup 6 0x19d417982f109622b5c220812c80b308bc026c10717d1011618980768033013400c82e7033e083c03081c5069a04c443c8c2501ce15042a483768033013400c888d008a127c02c82db10e202dc20b8549040101660d78b7b10e202dc0b184171ad208040858573001615041b1836906e5011646482e9044e0d9c0a8804d1a7a0112026c22f020e016446980a912ee08bc44682db009901661178019003a03a411c80170506175445f87fb05b621c419184e3064212e435c88c90f9e1f543eb82e9044e1b844c389ef0efa34f40408559191215c40c5818f079a0f3c243848b0eda229c036857315fe0162036c2e306c601a412380f280b315cc03680e500de016406183e903a2162c0da82bf03ae08cc12b8693047e14ac075808881d308bc08386af045e006444682db10e22914191822709ca036c0858d6881b7089c17482e30026074c1bb4081844e14040f183ed06b207840768361128101364388d69065e291400fc2e9044e004c1bb825305d5006600c88d312ee02a410f887103b6007c11781bd033e10c200fc01911a602a410f813e8033006400f8073008b02dc6c88d5719c2265c15b84970cee1894073800b044e083c2a483a0803f21c400c81db05ce067c1078061044607141a682cf01fa036c64a401980322344502822f027e01cc3224019803a08bc00c813f0b9a12e44648011087a035411382e900e61abc00e81e103ae0134280846300c2059c0748081039e153400f8045052e060c1fc8b63094e0bcc33f414b9192004421e84e5009a03560b0815515fd013603984e303c2075c280838b0ab2013417c814b0d721a5414587d50f8227bc2438570809b0c240d0804d01a904fe25c8150803308bc191887103b6057409f801886470574177c0af01cd002e279800a843f0d0c10f428f861a229a0e9c25306b601b2031c31107de074c0538062830f061c07a428d8066152a12ac0f706820c9c2264221800203d206dc0db093107ce1dc83b306a209520d7c0b10519064e07b80a38162039a00ec01d014601dc466417b89d205a4202412783f20dda051c1270326007600e88cd0146251419c8220822720f440140d985f2015419181128147028c00e88cd01b2248405b84bb02f624b206cc4bd01470074466822100aa06bc0f980b71242036425c892d0166028c3d886af003a2334147805283e700740f941af803a233419b822081b3007446682ef02d206bc496841701b106be00e81af11990bbe00e88cd097606bc496424d85c60dcc1778377049a0bfa199c2950439013621c804c858f05ac616409d86660e6200ec2c7003a0b7404e428f834a06543d8428d82ba039a00ec107003908761718363051907560b486be80c70bfc03281f900c60a3a029c01702d203940ea80cf043a24bc0eb81bf00da118c37b8053003e10dc573854c86c30dc425743578b62191217dc371125d0b9601989d285af089c1bb42c785ba2272150c2a305421f0a147c06506220dd2146c16f05dd07fe0048c4f03fe32aa10ec005019203742d6862f053e069c4ef8243125e25cc62981cf03ea15f4509821d066e0ea420e8b63097a0454072425d8972249a12dc4bd124d08d612d8972840728643e441a9835201da0f3c0b103ce30d417241b1808221b20d4c03703520b7405b89971aae28c424b80e311d213d46b280cb097622620b1c0b7085a189204ecd57113900d605e803502c602720d4c0370722355c1034135806608d2028c27d03d60e5c082880708ce014204fc417036215ca04ac67505e60bc41eb822705d212b2009c22705d20de2005c4e7016e002c00a8013011f0f24047408d82160aca019c08d0c7a190c02b84350b6a00cc14681e08067023432086430b6a18f4019843500ae027c0f5839701e20e1c04a86f7040607840fb81a900a5025612981690c8218fc12e408d886a015c04a808d0366027a078c13515ad023604a843500ae0a3404686510c89023602b8435012a0a343228057086a0254146808d012609b432681f705a2067438c857f078a03c400a428d834e07dc039426f81ee0cdc1dc425d803604f403640958bb60252103c25d11a507e61a8834f00d9076e03b8b7a812b16bc04a8186836716bc23085d913b5061e07382fb0695057e2dc81d6812b05542a485470c910236046815f0a92039c17d809482bf11841f7865d04da240c2b98357003504d616d8a4e825f228c16d8886813f027c03b840a811b0fbc21a8057040e176c09781a7035215e40cb808d0722176413e838d07720edc32e8467100e04141c381630726004c52780010f99023604f8077011a04d2097c3ef03c2176c019843504fa09b432880f115ae0b7450b40f189920d7a04fc077058d00ce04f89030066004424f828e813f0554262409588c20fbc200406385fe19cc17982f107ae03c201cc03905fe1c144bb806506ea0d4441e834f03a601b201cc70507de04bc19483030672027c510803900c602544f1406387de136c30c806300160f5c009818680c7018c0ed81f8812b015c36085dd1236002c0098015097615843df4039813e0fbc3828039107a074c32e806d0366057c04a41b380ae071c2cd81dc807300e423c847d06c100e6350803914f60b5a0afc3f10079027e38280570072165404f845d0c82057c0d984bd101106ce35086ca82bf0a34365409f87de)) (q (ReplayFast.packedGroup 6 0x2425d84bd10fa012443d40bb897a028e051887a814f01040014089800a04ba02dc005112d012e28080e7047624bc11a402f805e0ec425a83b2805f0d4408981f88013007400180eb0282029c00b804b0012016c0c4802f016e265c6238d91018a0bf41e2402f800612ec00e80eb0282029c00b804b0012016c0c48005097a173c2ac80670526203444b891d09c225f417487cf0faa1f5c3ec8759130e27bc3be87950372092c034802f0cee19d418582b3095a0ea41f48b2b03ad01a60758005112e0d4c1a083a5074622bc07281d70516030c044405b897a173c56d89ef09761f544be8927139e24ca004c0eb00060c044bb8971160a0ce45d68435032200244e1894903d9012e00e8003014e005c02085cf01d6050400285590fe221cc436804b110e0c84270897d0f9e1f6c3ea87d70fb212f425d86f3130e1c8c4f7877d0f2a21ec43e81b915b615c412581890316063c1e680bb005e1a3417182f305e2205c03e80f1012e1db4201842102861c44239805a805f0ba400b80eb00060074063802f036a075c49783ad15fd00be2ac85890b1618141f4802f00d20cb43ba8513088a050c29e40c785d203ac00e855906ea0ddc30283470b1224bc4ce40bb86a60d0403e828b0eda053405d80ef0781012e0018041097a21ec02581891ab625dc07582e908ee28c406381d7176a03a63e180cb1401031e1748977060209ec49781f901d1012e00e8003014e005c02080eb02820c04092807d000a21b414584bd10f625dc2e78adb0f3227bc25d87590f7621f417484771462031c0b28973009607e423b82e912ee0ddc1ba83490c0a0da431980f10ee6113c27f89e70875031e002886d011603943e180c3019e24bc1db8353058606d40eb817d018d029e00e800301d600142ac827d062216bc36181310c8a036419d8a8b036a054c0c483b1062a195c05383730b8e05c456d8799130e162c1f481510672069418281f70a5e0bc40a2894882a335cc112414585d20b4a0a0c15b01460bbc0208a1c826309f418885af01b20eda075c0eb023a000a090c23b043625040ef411d808221c425e8d93045d045e14b83c481e7039c0728d2d019e26a206dc017016e105c61a823b1456036a075c07700060b7425e822f016e355c4f0899705fa23a46b280cb09760e52030c5af016e105c6ab823b04021c94481816d0332077c03084651aa60c1419d82ac81d30d1c1bb40db84fe05b206ccac3067502760e0829d197e26a204ac4bb0879009e01382b0811b105c08b8496811306d4161408580e6267a040c385078e35aa037c4bd000501b61a18d6880b30a5c51887c4809b2a2c4dc401b808221c2004c7530d9a027436740038036000c1b7800502d2002427a854f06e2089c02240098006006c00280590672007402b836f024a0cfc03e801702d204a44bb800900da0edc497837106ee0bfc042801385b60ad41444009803600740018169000a016419f833912ee0dbc1a7839d009a02040bd82e9044e0d9c1078013025a0304527800902be073c1b6404d869e07e41b7812500b20ce419f807d02d204a40028057002e25dc037817b05d2089c1078013025a025c026891a80df05a4002821480b30dbc16381f912ee0dbc1d9806f06e61504367401f86de016417d801e809b0a241b6401b80060014001801b009a0dbc0b483f7126604bc20b825c809b000c1b781f9009a089c272404d809a07e2036c2e905ad006e00d800300da005c13e839680db006c001836f003a0224036808d02d2006c001836f076e0ecc12b892f020a0dc41b98605071e1ee44c6833101b102360dd823080db02241b7808d04620c84171836f0b9a095c497837106e60ddc30282ff071e271c03681590f721a4c3cd898d191215742e8818f09c60b52046c1bb04ed02262e6836f01ee022412b81bb125e0dc41b980590c0a0e3c1d987b905f20cdc3cd898d0336236c0c6886e811303dc1db401b8112000c0fc816b06de1b4c00d407d8a1621ba00dc089000607e40b5833d06de007400b85cd009a0b1c17c82e900fa04b400d84d9089e1ae43eb877d0c66181404a83788103000c04081f88113000c0fc822701030cf4026406f87660ec40ab894080b30dbc171832704aa0ddc338824c809b05ac10a401f81ee0c9c1da401980aa0dbc0b481f280170dc41d540038032000c00582df09ea10b416e83dd016e0472005c01900ee000c05b8997092e039c00585730a921504178836906e60de43a2824f19da275c0eb82e50301000e00c800312ee02a416f804d093e004416e801e809b016400c401f937a007a001c003045e013424f8011040e01341138081002e08e4037826d06bd020600c804d00ee0ba41138367093e004419182dd0f6a0204044867705c60232044c4e3003a156418b85d504be15745a787cf0fb61f543eb89870ed227bc3be857119a20f3c302832d00d20fa41a9858b073605140a0823e80db271c3308c12809b013400c4045987e0392001c01d0032016424f8011040e0164117806d0472005c24f8011044e0ba41b380450632173427186b90faa0b744f781210fea0a9403b82df0102156456d857107a6121c044888b184208cc14880028113127c008822705d20d9c15282b880df1184146865480db089c1748367093e004416e82a5044e139406d82e9093e004403b801f0cee) (ReplayFast.packedGroup 6 0x3c0018013003a08bc01b84b90022085c6b4400f803a000c009829903d2003c00d82df02661be40cf81c909b614042ab812101cd006e0138870801f000c1178037050a21c2004c041005e12f411780b7001e0074003801300061a3c25e822f0d5e010401780b7132e0be40048b0302161f5414a89ef09320a1c15b40138052006c009802d00621c0c4934031805a00a400d8013000e12143178169064603b4073808b134e16c4029803e805b00a400d801300570ce423a82c702d2225407240298052004c00181a9111a355c141822e80530af400980030352234c00d8029045e13d405b82008053000c0d488d3002635a41df801b117e00b4522850107da078c1ff8ce901da150c664401b800606a4014801b04ca234a00dc0290026006c19c8bad000a361a014c01b0052004c00184bb1266001c317838311ea209401c802b00ca22ec0c480688053004c00d8339140e000c25d81a9175a06441dd80290f7e078c032818900d20f8200dc00303520472009c0030352004c438801b000e00742e7803110f60184438888702ea21bc27a847506ba0af40b486fd01ca153c227813b012200e402240318026000c0d4887100c2004c00181a9110e006c438847510e60494437802d00722962009c01b05b6004c00e80070062001400181a9000e0074469822f09ea067c58580a1041e0df424e8205092e30941e6877308d619bc07e80bf02f233341298799114e0b842ac84b2806307a4451889702ea11d427a888b0076013a009c01b05b6000c0d48013000a0a0a009c48503d2228c009850108ea12140b4805f01ca039c0458895067e030401184b901bd004e23a801d000e000c0a78257039a049419f80131115006e018801b00820186002886c806312ec15e801b000e00742e784bd030a0b6c3f88873110e21f423b80490ab201940c4806910de01842b883cd093230f401e806309fe00c40784061803a156400380030b9e1e644f78987137e1eec3f681b904960182034c003000e182c00e85cf0d360d740d683bd166100c61948cfd022200c2032c007000600742e7812315b60964130879913de261c4df87bb0fda018656082c108a2133201cc71703c6008c025401b800606a400d402d803a001c001835d035a00b401c405780061a3c003801d16061f544f785cf0c16156464b8aa317e215c40c78261010d0146001868f000e007458187cf137e156464b8aa3153208dc0c5818f04c20422027c1690092039408a8044807700ec1444039803a001c2ac828b00061a6c2e78ab1035a0f0c3f087e5036e1ca4397820c804b007400380030c16173c3cc87b70f9e322410c8ad4800f005c00e80390006013c01280070bb209f4137832114aa1f3c4df839706a60b2430281b2809f001c0278003004a027c068822f006e0fb4522404f803a1564003801d00721754012800306460c841a58a55079a292201cc017000600940d4811b026a03d2012c017000e009425e8039009e0074190800316d61f544f785d504fa00742d781e10976062456d80b2809f08bc35780608073001c25e82930072013c19c8bad0322270c05b808e809f09f405b84bb1266038c06583568073000c0d48007097a0a4c01288d31ad2035c06d4025800e009425e80af066e0aec0ca8039132e270c2f94039866e02bc15d8d3b02b612ec070891c804b12f4003822f001202f4007cbb71ad2270c15d82dd0f69002605e89970119001e0048007001e221403b88710bb2015c028400f80120c6c00e800700060094357813314aa1f3c00b89bf001e17640f5827d07de04140a4839708e21972012c007000606a408d801700ae0222003c00900822214003801d00060c8452a87d513de00bc2ea801d04fa16bc322822509760624012887d15b61c5a003c041000606a44388885110e002425d887d04fa001415580390e0a16bc361864501b2089419d8251134a0ec40038021004a195c03580e307fa0d1436486c1094e12a426b400980122214027807710e203dc0c3404f801200bc0ad80ba805f03ec15840098012005c02082db001e00bc0c9805a805f0e44110400f80060074099829b09b60fbc512809d03561eb406685a08013005c00181a90012001416d88a3067e013a004c0030352234c02b812b010208ba001c003001200bc25e80eb00de019402a807d16da1f3c3ac808501d600bc0048055000612f411e82a7082606ec039800f045201a41d787cd037e25ca03ec23d00aa31644bf80c7115e0ccc4b9406f80120c4c0174063814a02d43e1402f80de0194357800901d6000c00e8041037600bc031807d06820c94131897302a608740b782a105460bb409b81030bf20682031c065003a000c0758009008200bc00b85cd000a21b40dd87f109c20e44186869516da12f43e787d50fb212ec43d898713de1e5443e82e90092156464b81b90312075c0da858b0b120fa419689b1169e144c0a3853c805f00140dd8391062200bc2d786c30c8a018c19d825103020b2a037c0eb000601bc02080a2818f22bc1a082628147056c05140c5847a01541838d8480cb000c00480c500ca03ac02a82710406096a062c065011203aa061c50103c1019600480eb060204a4133816503f1018e032827900c5029e03881bb06f500260758009014e000c25d84bd0167012c05b80b303c62472053c003014e))) (q (q (ReplayFast.packedGroup 6 0x411382e90a9e04b402f8b628007039c00180548043008402380170027001c00080f508c2004c5d081d509922d8a010c007002e03d423085d901f200cc41e8654800f00240ee8007001701e40214007800a12f401b400182820c8c0448141000a00c40318017009a174c07b8391006e001c140831d00020034045802f03c2095c49787d106e20dbc2a74007809a018c00b80f700c20dbc00382db074e0034437808b0422252c3eb802115161df46618257125e07e4005838e80c300c40268063002e0c3c03082db10dd0186018803701ee0c9c16d80e5001a018419d892f019e2962031c0f508c217641c381e4806f00240e5401b8ce619ec00d8bcc806300dc018405f86de0bcc05584e5024d007e020801f01a5015604580c0808b11d40208389067e1b3a018c055006214040078023004e00e40e180450789015602f800905b6225c25c80551131017e004805f10f501861b5826a80bf015452c40258082007c0128bcc80bb009420f405b8026005a001c1ff00050166629800280af1c6400140558426000a029c335000501464c58002809f110c001404d8192000a025c1f5000501260b98002808b01ec0014043853e000a020c09b000500f61688002807717dc0014039833a000a01bc11f000500d604c800280630174001402f8dba000a016cabf000500a66868002804f277c00140258bc2000a011c57f000500860cb8002803f17c4001401d8afa000a00dc5630005004e2d58002801f069c001400d8b5a000a004c0dd0005001e1a0801e8007001c011801105ba00240d88003006e006c00481a900460b7444c84770d5e02dc57282fd093223a42178199099e22446b24007801e0034117805b001a0b6c007822f000e21ec02a823d00260fcc3804013801e104c001800900420e0a006c009001a0af404a8005001b0094004800d0976232423b8871016e001c0398d9100b20ada006c003003a00240038027097606ec43e8477005a221c1818029002e004c51880e9021e2a2c11681b50fda1e943cd838b0342171c1b2800d0079004e0038027001212ec009402d800e009c43e80090006007400d868f09c200b401780170b9a068a017c0070d860cac0bb813701d100b60038027002500a638283d08037006c012c0410011008e25d80088037008c00383130035008e0028023004a001c0588385048a079c10240258046003c44b8185001e001c03880af047a08ac380402383de002400380030046029c3178382802700e443e400f897a00260048025045e004c0038313001d0096014813f005a004c07b800700e200a413181bb03d607c444280e7004a022c056886f0f86201c0218240804b0d4c00380e501ce022c09c80ad0f86009413a402d802603dc003802d0053004c0038312804b000c00e81b5035a070a009c0250026002400780250012004c00380551af9009600180250026001c215801702d20074014868f09c6173435887cf137e001c02a8003037601cc1318b8f018500a600380c502d200a2012c01302d2000c0048037005e00c401a8025000a21b43f880030d1e007400385cd0d6212e443e80390ab201d201ac00703e100c60098007006a001c0188012805f004c00384e3005d00c600282db006100d60b48029110d00c60b480291145004e004822f000e004c00b82a9027d004e004822f003a000c01b80070c5e00c4153806d00260e0434784e30b9a12e435880111192052c3e782170a2626fc1848b4703c500c6004813f045d009e02a80848013009c0038003003a0024018868f0076011401a8b030f9e006c05b8073082e355c6c882b7132e08ec2b986250ce205843998100808b001c03f801a8077002400382a705be076c0cf8c2b041e08ec0ec82f5073d00c60018009000e06a400988d309ea10b452887c5021e0b34162400982d2039c045870303de18bc0038003003a00c4347803b00c6002411681b50fda04643d382f90fc6098c1a9871a8077000c347801d000a001c0dd831f16060b6c3e782a5130e030c69b81d6806b00ec01a8bd710dd00ee18c828e8063001c017c169005b0224014c4750251009e00b8007004a009c1548077000e0aa46c74027800e005c04985af065630ac026834a804b005c0b481868047005c010c007097a08bc02d82db055221ea009c8d300da21c2004c1c30459001e0048021004602dc0098007003a173c4cb804b03de15641908cb28047002400180070c5e004c010802302d2004c1918321011603b40128501129606541044025803a000c009868f000e2c0c3ea89ef0c5e046455189ab0779008e35784bd0706019a010c0090042008c0b484850006004c3478007003a173c0f780e701160c8405a8b0300ae1f5428089ef129608940e18257113e2d440c4844f17161d7a011c00300261a3c00e80070b9e12ec0f7897d18f60104024887c804300240078009003a001c2e7800300261a3c01381690972039c07280250a0200a40118021074e1004061844f04ae0c845a84029801200140138169097203940128501141a078c1aa82db11310096002800300261a3c003862f003a04cc01287f110e621b443e89bf00a2033c38d82f904e5009e25e800f90f60b6c02d4009801e002400180130d1e001c00e8027090a02dc4cb80e7079612642b98321079a2c0c02b87d5038e27bc248875e804f) (ReplayFast.packedGroup 4 0x1e00c804105f200442e98055008d000600c800f0072004400b805b000e014c01880af00ae007401180270086012c32883c502fe06fc48182971432005402686ad01fe0bdc1ad8745027a0024000835f001600aa028c01f113100ee00c803900a219ec14b803500750166012855c8023004416e8019003e004c13480d50085004600c80730082007c008800d004e010c11181fd00b2007202ac2570085000600080f2809f0004103404d8002042a01ec0011a5900c601e8030808f1f440184045839e00c2020c0011ad100fe62a8030807700043e2400b896e002a019c48d001500be2c5803080570004464402589c6002a010c00111190026004810c803f12e400540198032006e083800a8033000414d4013897a002e0048001045d001e0188017007200f4007805b00ae014408b8022800b174c12f8b4e8007007c0208003004a006c00e40038062107410540018002001c01580050062001c0b4800b0002000c022400b800211d400f8041007613d402e80b880030004019804f124e002c01f40018066008401880070032013c01780470026005c2e9800106de019c2718321006f0034021824907fd00860198001004200c4021804d04ae0c8404140218062013c010403380120014018800702d20004001c00d000500be003836f02d2)) (q (ReplayFast.packedGroup 3 0x64000800500120b74009800705b2000c02840078032001416e800f056e19ec01a88e8800b001c00980190002010401d82af0006007c01540038152001400782e9001a000a003c019001e00041f08021000a005c1ae869b001a009c0218257048600fc02285c70059001601c803100ae00a2000c019001e004402780010ba6001c4fd80130016009402c80050f9e1f542278987158e00340138043006e10040da824307d20f34107802f012e199401940078022013c00085d30032003c01c804105f2004c003800b004a013414a82e30092007c674803d0056015c0fd82e9006e15cc33f84a701c9002e00c80130645) (ReplayFast.packedGroup 0 0x36))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483391 : (runProg 6 (evenMask 217) (s2483391,get4 s2483391 0) p2483391).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h28 h44 h58 h60 h64 h76 h84 h92 h100 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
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
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R u60 (R u44 (R u28 Z3062 28) 44) 60)
  have u52 := (R u60 (R u44 (R u28 Z3072 28) 44) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2483391 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3913,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1067,(R (R u100 (R Z1870 u68 68) 100) u108 108),Z2804⟩,⟨⟨(R Z386 u68 68),Z4028,(R Z386 u68 68),(R Z386 u68 68)⟩,Z1228,(R u121 Z2109 121),(R u121 Z3036 121)⟩,⟨⟨Z644,Z4116,Z644,Z644⟩,Z1504,Z2373,Z3300⟩,⟨(R u65 Z851 65),Z1594,(R Z2592 u122 122),Z3689⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3931,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1109,Z1905,Z2845⟩,⟨⟨(R u76 Z467 76),Z4046,(R u76 Z467 76),(R u76 Z467 76)⟩,(R u121 Z1279 121),(R u44 Z2171 44),(R u121 Z3137 121)⟩,⟨⟨Z701,Z4134,Z701,Z701⟩,Z1520,Z2412,Z3335⟩,⟨(R u84 Z902 84),Z1636,(R u84 Z2677 84),Z3783⟩⟩,⟨⟨⟨Z285,Z3972,Z285,Z285⟩,(R u71 Z1158 71),(R u37 (R u7 Z1971 7) 37),Z2888⟩,⟨⟨Z491,Z4066,Z491,Z491⟩,(R u28 Z1346 28),(R u37 Z2281 37),Z3193⟩,⟨⟨Z761,Z4153,Z761,Z761⟩,Z1543,Z2465,Z3501⟩,⟨(R u84 Z945 84),(R u37 (R u1 Z1677 1) 37),(R u101 Z2742 101),Z3833⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4010,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1198,(R u100 Z2054 100),(R u57 Z2923 57)⟩,⟨⟨(R (R (R u76 Z595 76) u92 92) u108 108),Z4087,(R (R (R u76 Z595 76) u92 92) u108 108),(R (R (R u76 Z595 76) u92 92) u108 108)⟩,Z1447,Z2345,Z3245⟩,⟨Z799,Z1569,(R u121 Z2516 121),Z3593⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u92 92),Z1755,Z2784,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3919,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1074 u69 69),(R u37 Z1880 37),Z2808⟩,⟨⟨Z410,Z4033,Z410,Z410⟩,(R u57 Z1242 57),(R u44 Z2128 44),(R u121 Z3040 121)⟩,⟨⟨(R Z651 u69 69),Z4120,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1508,Z2377,Z3310⟩,⟨Z864,Z1600,(R (R Z2616 u52 52) u59 59),Z3710⟩⟩,⟨⟨⟨Z88,Z3937,Z88,Z88⟩,Z1122,(R u101 Z1933 101),Z2855⟩,⟨⟨Z473,Z4052,Z473,Z473⟩,(R u28 Z1299 28),Z2214,(R u121 Z3144 121)⟩,⟨⟨(R u7 Z725 7),Z4139,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1530,Z2420,Z3385⟩,⟨(R u84 Z906 84),Z1647,(R u100 Z2685 100),Z3789⟩⟩,⟨⟨⟨Z293,Z3976,Z293,Z293⟩,(R u71 Z1167 71),(R u101 (R u71 Z1997 71) 101),Z2895⟩,⟨⟨(R u76 Z522 76),Z4071,(R u76 Z522 76),(R u76 Z522 76)⟩,Z1384,(R u101 Z2304 101),Z3204⟩,⟨⟨Z774,Z4158,Z774,Z774⟩,Z1547,Z2477,Z3531⟩,⟨(R u84 Z952 84),(R u101 (R u65 Z1703 65) 101),Z2755,Z3861⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4015,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1210,Z2061,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z599,Z4091,Z599,Z599⟩,Z1475,Z2358,Z3257⟩,⟨(R u76 Z803 76),Z1580,(R u121 Z2529 121),Z3619⟩,⟨Z1030,Z1765,Z2792,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3923,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1082,(R u101 Z1891 101),Z2829⟩,⟨⟨(R u65 Z424 65),Z4037,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1254 57),Z2150,(R u57 Z3110 57)⟩,⟨⟨Z685,Z4124,Z685,Z685⟩,Z1512,Z2381,Z3317⟩,⟨(R Z885 u20 20),Z1606,Z2639,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3963,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1126,(R u101 Z1937 101),Z2862⟩,⟨⟨(R u76 Z479 76),Z4057,(R u76 Z479 76),(R u76 Z479 76)⟩,Z1331,(R Z2219 u108 108),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z740 71),Z4143,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1534,Z2432,Z3425⟩,⟨Z910,(R Z1654 u92 92),(R u37 Z2712 37),Z3822⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4000,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u71 Z1174 71),Z2025,Z2900⟩,⟨⟨(R u76 Z529 76),Z4075,(R u76 Z529 76),(R u76 Z529 76)⟩,(R Z1390 u92 92),(R u101 Z2313 101),(R Z3209 u122 122)⟩,⟨⟨Z788,Z4164,Z788,Z788⟩,Z1552,Z2485,Z3563⟩,⟨(R u84 Z997 84),Z1730,Z2767,Z3874⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4019,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z1219 84),(R u57 Z2074 57),(R u121 Z2938 121)⟩,⟨⟨Z606,Z4095,Z606,Z606⟩,Z1496,Z2365,Z3261⟩,⟨(R u1 Z814 1),Z1584,(R (R Z2562 u52 52) u58 58),Z3645⟩,⟨Z1051,(R u100 Z1845 100),Z2796,Z3903⟩⟩⟩,⟨⟨⟨⟨Z35,Z3927,Z35,Z35⟩,Z1094,(R u101 Z1898 101),Z2837⟩,⟨⟨Z446,Z4042,Z446,Z446⟩,(R u121 Z1271 121),(R (R Z2167 u108 108) u122 122),(R u57 Z3117 57)⟩,⟨⟨Z696,Z4130,Z696,Z696⟩,Z1516,Z2392,Z3325⟩,⟨Z895,(R u28 Z1617 28),Z2644,Z3775⟩⟩,⟨⟨⟨Z261,Z3967,Z261,Z261⟩,(R u7 Z1135 7),(R u101 Z1941 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z483,Z4061,Z483,Z483⟩,(R Z1339 u122 122),(R u60 (R u44 Z2226 44) 60),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 Z748 71),Z4148,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1539,(R u44 Z2440 44),Z3472⟩,⟨Z935,(R Z1658 u92 92),(R u101 Z2734 101),Z3827⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4006,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1186,(R Z2033 u36 36),Z2908⟩,⟨⟨Z545,Z4083,Z545,Z545⟩,(R u28 Z1395 28),Z2329,(R (R Z3233 u59 59) u64 64)⟩,⟨(R u76 Z795 76),Z1562,(R u57 Z2490 57),Z3572⟩,⟨(R (R u84 Z1018 84) u92 92),(R u100 Z1750 100),Z2778,Z3878⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4024,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1223,(R u121 Z2096 121),(R u121 Z2942 121)⟩,⟨⟨Z628,Z4101,Z628,Z628⟩,Z1500,Z2369,Z3293⟩,⟨(R u65 Z843 65),Z1589,Z2586,Z3665⟩,⟨Z1058,(R (R u100 (R Z1866 u68 68) 100) u108 108),Z2800,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3914,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1070 u69 69),(R u37 Z1873 37),Z2805⟩,⟨⟨Z387,Z4029,Z387,Z387⟩,Z1232,Z2112,(R u121 Z3037 121)⟩,⟨⟨(R Z646 u69 69),Z4117,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1505,Z2374,Z3304⟩,⟨(R u65 Z853 65),Z1595,(R Z2593 u122 122),Z3691⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3932,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1117,(R u37 Z1906 37),Z2847⟩,⟨⟨(R u76 Z469 76),Z4048,(R u76 Z469 76),(R u76 Z469 76)⟩,(R u121 Z1280 121),(R u44 Z2172 44),(R u121 Z3138 121)⟩,⟨⟨Z702,Z4135,Z702,Z702⟩,Z1527,Z2414,Z3339⟩,⟨(R u84 Z903 84),Z1641,(R u100 Z2679 100),Z3784⟩⟩,⟨⟨⟨Z287,Z3973,Z287,Z287⟩,(R u71 Z1161 71),(R u37 (R u7 Z1973 7) 37),Z2889⟩,⟨⟨Z493,Z4068,Z493,Z493⟩,(R Z1367 u59 59),(R u37 Z2285 37),Z3198⟩,⟨⟨Z762,Z4154,Z762,Z762⟩,Z1544,Z2470,Z3505⟩,⟨(R u84 Z947 84),(R u37 (R u1 Z1678 1) 37),(R u101 Z2745 101),Z3835⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4011,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1202,(R u100 Z2055 100),(R u57 Z2925 57)⟩,⟨⟨(R (R (R u76 (R Z596 u68 68) 76) u92 92) u108 108),Z4088,(R (R (R u76 (R Z596 u68 68) 76) u92 92) u108 108),(R (R (R u76 (R Z596 u68 68) 76) u92 92) u108 108)⟩,Z1469,Z2348,Z3246⟩,⟨Z800,Z1571,(R u121 Z2519 121),Z3610⟩,⟨Z1023,Z1756,Z2786,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3920,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1075 u69 69),(R u37 (R Z1888 u5 5) 37),Z2811⟩,⟨⟨(R u65 Z415 65),Z4034,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1248 57),(R u44 Z2132 44),(R u121 Z3041 121)⟩,⟨⟨Z652,Z4121,Z652,Z652⟩,Z1509,Z2378,(R Z3311 u124 124)⟩,⟨Z871,Z1603,(R (R Z2618 u52 52) u59 59),Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3938,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1123,(R u101 Z1934 101),Z2856⟩,⟨⟨Z476,Z4054,Z476,Z476⟩,(R Z1313 u58 58),Z2216,(R u121 Z3149 121)⟩,⟨⟨(R u71 Z733 71),Z4140,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1531,Z2424,Z3386⟩,⟨Z907,Z1648,(R u84 Z2686 84),Z3811⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3978,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u71 Z1169 71),(R u101 (R u71 Z1999 71) 101),Z2896⟩,⟨⟨(R u76 Z523 76),Z4072,(R u76 Z523 76),(R u76 Z523 76)⟩,Z1386,(R u101 Z2307 101),(R Z3205 u122 122)⟩,⟨⟨(R Z783 u12 12),Z4160,(R Z783 u12 12),(R Z783 u12 12)⟩,Z1549,(R Z2482 u108 108),Z3534⟩,⟨Z958,(R u101 (R u65 Z1704 65) 101),Z2758,Z3866⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4016,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u84 Z1213 84),Z2064,(R u121 Z2935 121)⟩,⟨⟨Z600,Z4092,Z600,Z600⟩,Z1487,Z2359,Z3258⟩,⟨Z804,Z1581,(R u121 Z2532 121),Z3620⟩,⟨Z1032,(R Z1787 u36 36),Z2793,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3924,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1087,(R u101 Z1892 101),Z2833⟩,⟨⟨(R u65 Z427 65),Z4039,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 Z1265 121),Z2161,(R u57 Z3111 57)⟩,⟨⟨Z688,Z4125,Z688,Z688⟩,Z1513,Z2382,Z3319⟩,⟨(R u84 Z891 84),(R u28 Z1607 28),Z2641,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3964,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1127,(R u101 Z1938 101),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u76 Z480 76),Z4058,(R u76 Z480 76),(R u76 Z480 76)⟩,(R (R Z1336 u92 92) u122 122),(R Z2220 u108 108),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u71 Z742 71),Z4145,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1535,Z2434,Z3443⟩,⟨Z915,(R Z1655 u92 92),(R u37 Z2716 37),Z3823⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4001,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1175 71),Z2026,Z2901⟩,⟨⟨Z531,Z4077,Z531,Z531⟩,(R Z1391 u92 92),(R u101 Z2316 101),(R Z3210 u122 122)⟩,⟨⟨(R u76 Z790 76),Z4167,(R u76 Z790 76),(R u76 Z790 76)⟩,Z1553,(R Z2486 u108 108),Z3566⟩,⟨(R u84 Z1000 84),Z1732,Z2768,Z3875⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4020,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u84 Z1220 84),(R u57 Z2083 57),(R u121 Z2939 121)⟩,⟨⟨Z609,Z4096,Z609,Z609⟩,Z1497,Z2366,Z3262⟩,⟨(R u1 Z817 1),Z1585,(R (R Z2563 u52 52) u58 58),Z3649⟩,⟨Z1053,(R u100 Z1847 100),Z2797,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3928,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1098,(R u101 Z1899 101),Z2839⟩,⟨⟨Z457,Z4043,Z457,Z457⟩,(R u121 Z1274 121),(R Z2168 u122 122),(R u57 Z3118 57)⟩,⟨⟨Z697,Z4131,Z697,Z697⟩,Z1517,Z2404,Z3327⟩,⟨Z897,(R Z1630 u64 64),Z2645,Z3776⟩⟩,⟨⟨⟨Z262,Z3969,Z262,Z262⟩,(R u7 Z1139 7),Z1957,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z484,Z4063,Z484,Z484⟩,(R (R Z1340 u92 92) u122 122),(R u60 (R u44 Z2229 44) 60),Z3186⟩,⟨⟨(R u71 Z749 71),Z4149,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1540,(R u44 Z2453 44),Z3495⟩,⟨(R Z938 u20 20),Z1659,(R u101 Z2736 101),Z3828⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4007,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1191,(R u100 Z2048 100),Z2909⟩,⟨⟨(R u76 Z573 76),Z4084,(R u76 Z573 76),(R u76 Z573 76)⟩,(R u60 (R u28 Z1398 28) 60),Z2332,(R (R Z3234 u59 59) u64 64)⟩,⟨(R u76 Z796 76),Z1563,(R u57 Z2497 57),Z3577⟩,⟨(R u84 (R Z1019 u68 68) 84),(R u100 Z1752 100),Z2780,Z3879⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4025,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u84 Z1225 84),(R u121 Z2100 121),(R u121 Z2943 121)⟩,⟨⟨Z631,Z4102,Z631,Z631⟩,Z1501,Z2370,Z3294⟩,⟨(R u65 Z845 65),Z1590,(R Z2588 u122 122),Z3670⟩,⟨Z1060,(R u100 (R Z1867 u68 68) 100),Z2801,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3917,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1072 u69 69),(R u37 Z1875 37),Z2806⟩,⟨⟨(R u1 Z398 1),Z4030,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1235,Z2117,(R u121 Z3038 121)⟩,⟨⟨(R Z647 u69 69),Z4118,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1506,Z2375,Z3305⟩,⟨(R u65 Z856 65),Z1597,Z2594,Z3696⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3935,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1120,Z1931,Z2850⟩,⟨⟨(R u76 Z470 76),Z4049,(R u76 Z470 76),(R u76 Z470 76)⟩,Z1282,(R u44 Z2175 44),(R u121 Z3142 121)⟩,⟨⟨Z704,Z4136,Z704,Z704⟩,Z1528,Z2415,Z3382⟩,⟨(R u84 Z904 84),Z1642,(R u84 Z2680 84),Z3786⟩⟩,⟨⟨⟨Z289,Z3974,Z289,Z289⟩,(R u71 Z1163 71),(R u37 (R u7 Z1974 7) 37),Z2890⟩,⟨⟨(R Z515 u12 12),Z4069,(R Z515 u12 12),(R Z515 u12 12)⟩,Z1378,(R u37 Z2291 37),Z3199⟩,⟨⟨Z772,Z4156,Z772,Z772⟩,Z1545,Z2475,Z3519⟩,⟨(R u84 Z948 84),(R u101 (R u65 Z1692 65) 101),Z2748,Z3837⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4012,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1203 u20 20),(R u100 Z2056 100),(R u57 Z2926 57)⟩,⟨⟨(R (R (R u76 (R Z597 u68 68) 76) u92 92) u108 108),Z4089,(R (R (R u76 (R Z597 u68 68) 76) u92 92) u108 108),(R (R (R u76 (R Z597 u68 68) 76) u92 92) u108 108)⟩,Z1470,Z2349,Z3247⟩,⟨(R u76 Z801 76),Z1572,(R u121 Z2523 121),Z3613⟩,⟨Z1025,Z1758,Z2788,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3921,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,(R u101 Z1889 101),Z2813⟩,⟨⟨(R u65 Z418 65),Z4035,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1251 57),(R Z2142 u58 58),Z3105⟩,⟨⟨Z675,Z4122,Z675,Z675⟩,Z1510,Z2379,(R Z3312 u124 124)⟩,⟨Z882,Z1604,(R (R Z2619 u52 52) u59 59),Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3961,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1124,(R u101 Z1935 101),Z2858⟩,⟨⟨(R u76 Z477 76),Z4055,(R u76 Z477 76),(R u76 Z477 76)⟩,Z1319,(R Z2217 u108 108),(R u121 Z3150 121)⟩,⟨⟨(R u71 Z736 71),Z4141,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1532,Z2427,Z3390⟩,⟨Z908,Z1652,(R u100 (R u84 Z2689 84) 100),Z3820⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3979,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1171 71),(R u101 (R u71 Z2000 71) 101),Z2898⟩,⟨⟨(R u76 Z525 76),Z4073,(R u76 Z525 76),(R u76 Z525 76)⟩,(R Z1388 u92 92),(R u101 Z2310 101),(R Z3206 u122 122)⟩,⟨⟨(R u76 Z785 76),Z4161,(R u76 Z785 76),(R u76 Z785 76)⟩,Z1550,(R Z2483 u108 108),Z3545⟩,⟨Z961,Z1712,Z2764,Z3868⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4017,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1215 84),(R u57 Z2067 57),(R u121 Z2936 121)⟩,⟨⟨Z602,Z4093,Z602,Z602⟩,Z1494,Z2361,Z3259⟩,⟨Z808,Z1582,Z2537,Z3632⟩,⟨(R Z1046 u5 5),(R u100 Z1799 100),Z2794,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3925,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1089,(R u101 Z1895 101),Z2834⟩,⟨⟨Z436,Z4040,Z436,Z436⟩,(R u121 Z1268 121),(R (R Z2164 u108 108) u122 122),(R u57 Z3112 57)⟩,⟨⟨Z689,Z4128,Z689,Z689⟩,Z1514,Z2385,Z3321⟩,⟨(R u84 Z892 84),(R u28 Z1611 28),Z2642,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3965,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1128,(R u101 Z1939 101),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u76 Z481 76),Z4059,(R u76 Z481 76),(R u76 Z481 76)⟩,(R (R Z1337 u92 92) u122 122),(R Z2221 u108 108),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u71 Z745 71),Z4146,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1537,Z2435,Z3445⟩,⟨Z917,Z1656,(R u101 Z2729 101),Z3825⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4002,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1177,Z2027,Z2906⟩,⟨⟨Z535,Z4078,Z535,Z535⟩,(R Z1392 u92 92),(R u101 Z2317 101),Z3211⟩,⟨(R u76 Z791 76),Z1557,(R Z2487 u108 108),Z3568⟩,⟨(R u84 Z1009 84),(R Z1734 u36 36),Z2771,Z3876⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4021,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1221 84),Z2086,(R u121 Z2940 121)⟩,⟨⟨(R Z621 u5 5),Z4099,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1498,Z2367,Z3263⟩,⟨(R u1 Z828 1),Z1586,(R (R Z2565 u52 52) u58 58),Z3651⟩,⟨Z1054,(R u100 Z1856 100),Z2798,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3929,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1102,(R u101 Z1901 101),Z2841⟩,⟨⟨Z458,Z4044,Z458,Z458⟩,(R u121 Z1276 121),(R (R Z2169 u108 108) u122 122),(R u121 Z3132 121)⟩,⟨⟨Z698,Z4132,Z698,Z698⟩,Z1518,Z2409,Z3328⟩,⟨Z899,Z1634,Z2646,Z3778⟩⟩,⟨⟨⟨Z264,Z3970,Z264,Z264⟩,(R u7 Z1145 7),Z1958,Z2886⟩,⟨⟨Z485,Z4064,Z485,Z485⟩,Z1341,(R u60 (R u44 Z2235 44) 60),Z3188⟩,⟨⟨(R u71 Z751 71),Z4151,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1541,(R Z2459 u64 64),Z3498⟩,⟨(R Z940 u20 20),(R u37 (R u1 Z1666 1) 37),(R u101 Z2738 101),Z3829⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4008,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1196,(R u100 Z2049 100),Z2910⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u92 92),Z4085,(R (R u76 (R Z593 u68 68) 76) u92 92),(R (R u76 (R Z593 u68 68) 76) u92 92)⟩,(R u60 (R u28 Z1401 28) 60),Z2341,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u76 Z797 76),Z1566,(R u57 Z2499 57),Z3589⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u92 92),(R u100 Z1753 100),Z2781,Z3880⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4026,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1226 84),(R u121 Z2102 121),(R u121 Z2944 121)⟩,⟨⟨Z635,Z4114,Z635,Z635⟩,Z1502,Z2371,Z3298⟩,⟨(R u65 Z847 65),Z1591,(R Z2589 u122 122),Z3675⟩,⟨Z1062,(R (R u100 (R Z1868 u68 68) 100) u108 108),Z2802,Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3918,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1073 u69 69),(R u37 Z1879 37),Z2807⟩,⟨⟨(R u1 Z404 1),Z4032,(R u1 Z404 1),(R u1 Z404 1)⟩,(R u57 Z1239 57),(R u44 Z2119 44),(R u121 Z3039 121)⟩,⟨⟨(R Z649 u69 69),Z4119,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1507,Z2376,Z3306⟩,⟨Z859,Z1598,(R (R Z2615 u52 52) u59 59),Z3706⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3936,(R Z87 u68 68),(R Z87 u68 68)⟩,Z1121,(R u101 Z1932 101),Z2853⟩,⟨⟨Z472,Z4050,Z472,Z472⟩,Z1288,Z2211,(R u121 Z3143 121)⟩,⟨⟨(R u7 Z720 7),Z4138,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1529,Z2418,Z3384⟩,⟨(R u84 Z905 84),Z1646,(R u100 (R u84 Z2683 84) 100),Z3787⟩⟩,⟨⟨⟨Z290,Z3975,Z290,Z290⟩,(R u71 Z1165 71),(R u101 (R u71 Z1988 71) 101),Z2894⟩,⟨⟨(R u76 Z520 76),Z4070,(R u76 Z520 76),(R u76 Z520 76)⟩,Z1381,(R u37 Z2294 37),Z3200⟩,⟨⟨Z773,Z4157,Z773,Z773⟩,Z1546,Z2476,Z3521⟩,⟨(R u84 Z950 84),(R u101 (R u65 Z1698 65) 101),Z2753,Z3854⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4013,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1209 84),Z2057,(R u57 Z2927 57)⟩,⟨⟨(R (R (R u76 (R Z598 u68 68) 76) u92 92) u108 108),Z4090,(R (R (R u76 (R Z598 u68 68) 76) u92 92) u108 108),(R (R (R u76 (R Z598 u68 68) 76) u92 92) u108 108)⟩,Z1472,Z2356,Z3252⟩,⟨(R u76 Z802 76),Z1574,(R u121 Z2525 121),Z3615⟩,⟨Z1028,Z1763,Z2790,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3922,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1077,(R u101 Z1890 101),Z2815⟩,⟨⟨(R u65 Z421 65),Z4036,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u57 Z1253 57),Z2148,(R u57 Z3106 57)⟩,⟨⟨Z678,Z4123,Z678,Z678⟩,Z1511,Z2380,(R Z3316 u124 124)⟩,⟨Z883,Z1605,Z2626,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3962,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1125,(R u101 Z1936 101),Z2859⟩,⟨⟨(R u76 Z478 76),Z4056,(R u76 Z478 76),(R u76 Z478 76)⟩,Z1320,(R Z2218 u108 108),Z3158⟩,⟨⟨(R u71 Z739 71),Z4142,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1533,Z2430,Z3405⟩,⟨Z909,(R Z1653 u92 92),(R u100 (R u84 Z2692 84) 100),Z3821⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3999,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1172 71),Z2011,Z2899⟩,⟨⟨(R u76 Z526 76),Z4074,(R u76 Z526 76),(R u76 Z526 76)⟩,(R Z1389 u92 92),(R u101 Z2311 101),(R Z3207 u122 122)⟩,⟨⟨Z787,Z4163,Z787,Z787⟩,Z1551,(R Z2484 u108 108),Z3551⟩,⟨Z969,Z1729,Z2766,Z3873⟩⟩,⟨⟨⟨Z334,Z4018,Z334,Z334⟩,Z1217,(R u57 Z2070 57),(R u121 Z2937 121)⟩,⟨⟨Z605,Z4094,Z605,Z605⟩,Z1495,Z2362,Z3260⟩,⟨Z811,Z1583,Z2541,Z3635⟩,⟨Z1050,Z1817,Z2795,Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3926,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1091,(R u101 Z1896 101),Z2836⟩,⟨⟨Z440,Z4041,Z440,Z440⟩,(R u121 Z1270 121),(R (R Z2166 u108 108) u122 122),(R u57 Z3116 57)⟩,⟨⟨Z694,Z4129,Z694,Z694⟩,Z1515,Z2388,Z3322⟩,⟨(R u84 Z894 84),(R u28 Z1612 28),Z2643,Z3763⟩⟩,⟨⟨⟨Z247,Z3966,Z247,Z247⟩,Z1129,(R u101 Z1940 101),(R Z2883 u64 64)⟩,⟨⟨(R u76 Z482 76),Z4060,(R u76 Z482 76),(R u76 Z482 76)⟩,(R (R Z1338 u92 92) u122 122),(R u44 Z2224 44),(R Z3183 u58 58)⟩,⟨⟨(R u71 Z746 71),Z4147,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1538,(R u44 Z2436 44),Z3458⟩,⟨Z932,(R Z1657 u92 92),(R u101 Z2732 101),Z3826⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4004,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1182,Z2031,Z2907⟩,⟨⟨Z538,Z4081,Z538,Z538⟩,Z1393,Z2325,(R (R Z3232 u59 59) u64 64)⟩,⟨Z794,Z1560,Z2488,Z3570⟩,⟨(R (R u84 (R Z1017 u68 68) 84) u92 92),(R u100 Z1749 100),Z2773,Z3877⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4023,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1222,(R u121 Z2093 121),(R u121 Z2941 121)⟩,⟨⟨Z626,Z4100,Z626,Z626⟩,Z1499,Z2368,Z3292⟩,⟨(R u65 Z840 65),Z1588,(R (R Z2567 u52 52) u58 58),Z3663⟩,⟨Z1056,(R (R u100 Z1865 100) u108 108),Z2799,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3930,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1103,(R u101 (R Z1904 u69 69) 101),Z2843⟩,⟨⟨Z459,Z4045,Z459,Z459⟩,(R u121 Z1277 121),Z2170,(R u121 Z3136 121)⟩,⟨⟨Z699,Z4133,Z699,Z699⟩,Z1519,Z2411,Z3333⟩,⟨(R u84 Z901 84),Z1635,(R u100 Z2676 100),Z3780⟩⟩,⟨⟨⟨Z267,Z3971,Z267,Z267⟩,(R u7 Z1148 7),(R u37 (R u7 Z1962 7) 37),Z2887⟩,⟨⟨Z486,Z4065,Z486,Z486⟩,(R u28 Z1343 28),Z2276,Z3192⟩,⟨⟨Z758,Z4152,Z758,Z758⟩,Z1542,Z2463,Z3500⟩,⟨(R u84 Z944 84),(R u37 (R u1 Z1672 1) 37),(R u101 Z2740 101),Z3830⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4009,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1197,Z2051,Z2911⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u108 108),Z4086,(R (R u76 (R Z594 u68 68) 76) u108 108),(R (R u76 (R Z594 u68 68) 76) u108 108)⟩,(R u60 (R u28 Z1407 28) 60),Z2343,Z3240⟩,⟨Z798,Z1568,(R u57 Z2503 57),Z3591⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u92 92),(R u100 Z1754 100),Z2783,Z3881⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4027,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u84 Z1227 84),(R u121 Z2106 121),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z641,Z4115,Z641,Z641⟩,Z1503,Z2372,Z3299⟩,⟨(R u65 Z849 65),Z1592,(R Z2591 u122 122),Z3677⟩,⟨Z1064,(R (R u100 (R Z1869 u68 68) 100) u108 108),Z2803,Z3912⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2483391 ok2483391)
