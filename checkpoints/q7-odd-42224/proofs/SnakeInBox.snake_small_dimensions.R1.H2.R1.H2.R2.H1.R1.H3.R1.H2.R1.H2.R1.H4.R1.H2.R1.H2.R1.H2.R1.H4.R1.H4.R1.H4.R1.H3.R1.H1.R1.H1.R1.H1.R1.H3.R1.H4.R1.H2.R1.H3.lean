import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s505344 : Store4 := (node (node (node (node (node (lf 1106053) (lf 8486466157489704943750) (lf 3424597) (lf 1106053)) (node (lf 46731190542357) (lf 136903762026697) (lf 100066027552796) (lf 46731190542357)) (node (lf 12013838499) (lf 62129454243941) (lf 14227767363) (lf 12013838499)) (node (lf 855784546461073558) (lf 843863) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 10000375941) (lf 6241755205) (lf 3178861) (lf 10000375941)) (node (lf 118209782145171) (lf 53332555767885) (lf 13892943916) (lf 118209782145171)) (node (lf 96768164659336) (lf 15638241481) (lf 15435874383) (lf 96768164659336)) (node (lf 855786745484361882) (lf 140203706269886) (lf 855786745484361882) (lf 855786745484361882))) (node (node (lf 9731907717) (lf 14430150867) (lf 3219847) (lf 9731907717)) (node (lf 1269787) (lf 140202699612375) (lf 117659958689846) (lf 1269787)) (node (lf 1062944631225090188) (lf 15906676941) (lf 139652339056726) (lf 1062944631225090188)) (node (lf 105015911309471) (lf 3514795) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 1187857) (lf 122610110881943) (lf 14362402902) (lf 1187857)) (node (lf 12819095707) (lf 1603340847951945764) (lf 125356808634426) (lf 12819095707)) (node (lf 16174686383) (lf 13577312605488510795824) (lf 16174686383) (lf 16174686383)) (node (lf 1728707) (lf 3440961) (lf 1728707) (lf 1728707)))) (node (node (node (lf 1335443) (lf 12101532530700077023240) (lf 3195229) (lf 1335443)) (node (lf 86321931657363) (lf 136903761928345) (lf 13892812828) (lf 86321931657363)) (node (lf 11611185315) (lf 62129454227529) (lf 15436636262) (lf 11611185315)) (node (lf 104465886920854) (lf 206716307046456) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 13221798021) (lf 647239) (lf 3482023) (lf 13221798021)) (node (lf 1253401) (lf 14832853149) (lf 125355869110316) (lf 1253401)) (node (lf 127555161342088) (lf 16040943787) (lf 17046683727) (lf 127555161342088)) (node (lf 532525) (lf 2089153) (lf 532525) (lf 532525))) (node (node (lf 13490069641) (lf 1744981) (lf 3473791) (lf 13490069641)) (node (lf 837756402579759250) (lf 1585320401457348688) (lf 131953610063926) (lf 837756402579759250)) (node (lf 16040468655) (lf 69826572574827) (lf 126459138850916) (lf 16040468655)) (node (lf 140200551833775) (lf 3162383) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 11879456905) (lf 972895731106496662) (lf 16644104312) (lf 11879456905)) (node (lf 1318945) (lf 1044961022799544484) (lf 139650460008506) (lf 1318945)) (node (lf 16174817457) (lf 16175194289) (lf 16174817457) (lf 16174817457)) (node (lf 55531042054213) (lf 3227975) (lf 55531042054213) (lf 55531042054213)))) (node (node (node (lf 1089541) (lf 8560262142083443769540) (lf 3440993) (lf 1089541)) (node (lf 117108257235077) (lf 1794139) (lf 126454307012636) (lf 117108257235077)) (node (lf 15369281669) (lf 136904835916005) (lf 116561655005256) (lf 15369281669)) (node (lf 4362543129) (lf 1933532) (lf 4362543129) (lf 4362543129))) (node (node (lf 1237127) (lf 1827023) (lf 3375481) (lf 1237127)) (node (lf 10330428900450345598996) (lf 14832803997) (lf 139649520484396) (lf 10330428900450345598996)) (node (lf 102815948431523) (lf 62129722712109) (lf 125358553464916) (lf 102815948431523)) (node (lf 69823350956079) (lf 1974465) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 95118293082253) (lf 186922681532436) (lf 11543830572) (lf 95118293082253)) (node (lf 990879889489084556) (lf 15101321377) (lf 12482797626) (lf 990879889489084556)) (node (lf 16040452263) (lf 140203907735783) (lf 131956831289446) (lf 16040452263)) (node (lf 1581121) (lf 3424537) (lf 1581121) (lf 1581121))) (node (node (lf 14027202705) (lf 119311441764553) (lf 100065759117336) (lf 14027202705)) (node (lf 53330676293661) (lf 128108608413863) (lf 116561118134336) (lf 53330676293661)) (node (lf 12282388627) (lf 15168323762) (lf 12282388627) (lf 12282388627)) (node (lf 7822338331541218279556) (lf 3424585) (lf 7822338331541218279556) (lf 7822338331541218279556)))) (node (node (node (lf 9463472261) (lf 12175328519692063703106) (lf 3539297) (lf 9463472261)) (node (lf 47830836387863) (lf 14967070875) (lf 100067101294636) (lf 47830836387863)) (node (lf 15503646887) (lf 16712016103) (lf 136352864600136) (lf 15503646887)) (node (lf 104466155454634) (lf 1720444884026638398) (lf 104466155454634) (lf 104466155454634))) (node (node (lf 40133852274697) (lf 62128917192777) (lf 3473785) (lf 40133852274697)) (node (lf 88520954912905) (lf 69825498701911) (lf 109963377180726) (lf 88520954912905)) (node (lf 3288703013) (lf 15906726117) (lf 125358687682646) (lf 3288703013)) (node (lf 106115691405471) (lf 3187075) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 1302673) (lf 972894631594852500) (lf 12886007872) (lf 1302673)) (node (lf 6375596055) (lf 15772442787) (lf 13893058618) (lf 6375596055)) (node (lf 62126769446957) (lf 1974385) (lf 139654083887216) (lf 62126769446957)) (node (lf 106115624206496) (lf 3506485) (lf 106115624206496) (lf 106115624206496))) (node (node (lf 10403111059) (lf 123709622509721) (lf 117657945423896) (lf 10403111059)) (node (lf 88521223381137) (lf 1044962122311188646) (lf 126456722931776) (lf 88521223381137)) (node (lf 169328549068820) (lf 991287) (lf 169328549068820) (lf 169328549068820)) (node (lf 98531217821735768159698950) (lf 3162443) (lf 98531217821735768159698950) (lf 98531217821735768159698950))))) (node (node (node (node (lf 1335429) (lf 1646665) (lf 3473749) (lf 1335429)) (node (lf 1677893637) (lf 136903762026649) (lf 105563585773596) (lf 1677893637)) (node (lf 8338730055520019054755) (lf 57731273498697) (lf 14228676692) (lf 8338730055520019054755)) (node (lf 104465887019174) (lf 843831) (lf 104465887019174) (lf 104465887019174))) (node (node (lf 13221601413) (lf 14027432133) (lf 3408241) (lf 13221601413)) (node (lf 118209782210711) (lf 53332555767837) (lf 116559775957036) (lf 118209782210711)) (node (lf 127555161342116) (lf 16712016073) (lf 15436734566) (lf 127555161342116)) (node (lf 532539) (lf 2089209) (lf 532539) (lf 532539))) (node (node (lf 10268778629) (lf 14698602707) (lf 3416479) (lf 10268778629)) (node (lf 102815008792731) (lf 9371954918371161129118) (lf 123157516910646) (lf 102815008792731)) (node (lf 1062946280693858444) (lf 15906676909) (lf 126458870415456) (lf 1062946280693858444)) (node (lf 140200551866551) (lf 3547567) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 9731940489) (lf 119311441649815) (lf 15033491552) (lf 9731940489)) (node (lf 14966579355) (lf 1603338648727093284) (lf 126456320278586) (lf 14966579355)) (node (lf 12953460909) (lf 13577312605488242360368) (lf 12953460909) (lf 12953460909)) (node (lf 1859779) (lf 3473729) (lf 1859779) (lf 1859779)))) (node (node (node (lf 1597587) (lf 12101532530700077006856) (lf 3211615) (lf 1597587)) (node (lf 117108525670547) (lf 8265118743802991411352) (lf 116558702215196) (lf 117108525670547)) (node (lf 15369281699) (lf 66527500738633) (lf 16107724912) (lf 15369281699)) (node (lf 855784546461073558) (lf 16712016089) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 73735) (lf 778319) (lf 3506545) (lf 73735)) (node (lf 31337759285257) (lf 15101305045) (lf 126455380754476) (lf 31337759285257)) (node (lf 127555161325704) (lf 1071986469458690218) (lf 17047347326) (lf 127555161325704)) (node (lf 532509) (lf 2040049) (lf 532509) (lf 532509))) (node (node (lf 13490135177) (lf 51132995510293) (lf 3506559) (lf 13490135177)) (node (lf 981886983952621714) (lf 1585320401457348640) (lf 136351656640566) (lf 981886983952621714)) (node (lf 12819226795) (lf 69826572574823) (lf 131956697071716) (lf 12819226795)) (node (lf 140200551833759) (lf 3211535) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 14026940553) (lf 999917878962077846) (lf 17046757502) (lf 14026940553)) (node (lf 35736342749209) (lf 1062975421309026468) (lf 13087801408) (lf 35736342749209)) (node (lf 16174686353) (lf 1859795) (lf 16174686353) (lf 16174686353)) (node (lf 117111747322053) (lf 3342663) (lf 117111747322053) (lf 117111747322053)))) (node (node (node (lf 2483101701) (lf 8560226109437932765320) (lf 3473761) (lf 2483101701)) (node (lf 117108525670533) (lf 6376104027) (lf 131951865233436) (lf 117108525670533)) (node (lf 12282290339) (lf 128108608659657) (lf 125357748158536) (lf 12282290339)) (node (lf 8120705081) (lf 2089087) (lf 8120705081) (lf 8120705081))) (node (node (lf 1368199) (lf 1958095) (lf 3408249) (lf 1368199)) (node (lf 10330428896601853558792) (lf 14832738461) (lf 102266795671606) (lf 10330428896601853558792)) (node (lf 129204227498147) (lf 62129722662989) (lf 126458065109076) (lf 129204227498147)) (node (lf 69823350956063) (lf 1843393) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 95118293049477) (lf 1531274456545656852) (lf 12214919222) (lf 95118293049477)) (node (lf 990878240020267148) (lf 15504023779) (lf 13087752250) (lf 990878240020267148)) (node (lf 16040583343) (lf 140203773485287) (lf 136354877866086) (lf 16040583343)) (node (lf 11806208975238511067168) (lf 3490073) (lf 11806208975238511067168) (lf 11806208975238511067168))) (node (node (lf 7674638256168252833928) (lf 136903762043093) (lf 102264782405656) (lf 7674638256168252833928)) (node (lf 53330676293657) (lf 131407143526599) (lf 117660629778496) (lf 53330676293657)) (node (lf 12550824099) (lf 1040505) (lf 12550824099) (lf 12550824099)) (node (lf 8412634141899923931268) (lf 3457353) (lf 8412634141899923931268) (lf 8412634141899923931268)))) (node (node (node (lf 10000343173) (lf 1794253) (lf 3391845) (lf 10000343173)) (node (lf 100615582834835) (lf 999920078253867162) (lf 102266124582956) (lf 100615582834835)) (node (lf 127005875298467) (lf 15638257865) (lf 139651399532616) (lf 127005875298467)) (node (lf 104466155454618) (lf 17114718431) (lf 104466155454618) (lf 104466155454618))) (node (node (lf 9739988966106397196292) (lf 123709085556881) (lf 3506553) (lf 9739988966106397196292)) (node (lf 720660063086346376) (lf 69825498701855) (lf 12214460470) (lf 720660063086346376)) (node (lf 130304007577771) (lf 15906726061) (lf 126458199326806) (lf 130304007577771)) (node (lf 106115691372719) (lf 3350935) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 1433745) (lf 990909030104334484) (lf 1695879) (lf 1433745)) (node (lf 10805829783) (lf 8634112179769926238370) (lf 116560715481146) (lf 10805829783)) (node (lf 62126769446929) (lf 62129856913457) (lf 139654620758136) (lf 62126769446929)) (node (lf 581699) (lf 3522869) (lf 581699) (lf 581699))) (node (node (lf 14161207443) (lf 136903762043081) (lf 126454038577176) (lf 14161207443)) (node (lf 123705863938193) (lf 1071984270166769830) (lf 131954281152576) (lf 123705863938193)) (node (lf 105015642841255) (lf 1040487) (lf 105015642841255) (lf 105015642841255)) (node (lf 127008023060679) (lf 3195211) (lf 127008023060679) (lf 127008023060679))))) (node (node (node (node (lf 1597573) (lf 12101532530700077023300) (lf 3490133) (lf 1597573)) (node (lf 5704458261) (lf 136904298930377) (lf 13087506460) (lf 5704458261)) (node (lf 1351717) (lf 62129454243913) (lf 14362894422) (lf 1351717)) (node (lf 104465887019158) (lf 712759) (lf 104465887019158) (lf 104465887019158))) (node (node (lf 11074183301) (lf 15906513101) (lf 3441009) (lf 11074183301)) (node (lf 6715326495144419672198) (lf 12839352759550854397980) (lf 117659287601196) (lf 6715326495144419672198)) (node (lf 1044931881714614408) (lf 9150666052579048063176) (lf 16107823216) (lf 1044931881714614408)) (node (lf 483373) (lf 2089201) (lf 483373) (lf 483373))) (node (node (lf 13490004101) (lf 14430134419) (lf 3359103) (lf 13490004101)) (node (lf 102814874558611) (lf 1843297) (lf 125356540198966) (lf 102814874558611)) (node (lf 11879702695) (lf 15906480301) (lf 136354475212896) (lf 11879702695)) (node (lf 140200551866543) (lf 3178761) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 14026940557) (lf 118211661586583) (lf 15436144742) (lf 14026940557)) (node (lf 12819095703) (lf 1062977070778040516) (lf 131953878499386) (lf 12819095703)) (node (lf 11879686289) (lf 13577312604388730732592) (lf 11879686289) (lf 11879686289)) (node (lf 1613893) (lf 3506497) (lf 1613893) (lf 1613893)))) (node (node (node (lf 1597603) (lf 119310502125705) (lf 3375457) (lf 1597603)) (node (lf 86321931657349) (lf 9150593986187843141784) (lf 123155772080156) (lf 86321931657349)) (node (lf 11611185285) (lf 66528037642313) (lf 16644595832) (lf 11611185285)) (node (lf 4362543159) (lf 16712007896) (lf 4362543159) (lf 4362543159))) (node (node (lf 581639) (lf 1712335) (lf 3539313) (lf 581639)) (node (lf 31338296188937) (lf 15101304989) (lf 131952938975276) (lf 31338296188937)) (node (lf 1400875) (lf 1941613) (lf 117661971955796) (lf 1400875)) (node (lf 1564735) (lf 2040033) (lf 1564735) (lf 1564735))) (node (node (lf 7379382255801213173892) (lf 186923151433796) (lf 10201653272) (lf 7379382255801213173892)) (node (lf 86322065875085) (lf 1585320401457250336) (lf 139650191573046) (lf 86322065875085)) (node (lf 16040452267) (lf 69826572574767) (lf 136354743648356) (lf 16040452267)) (node (lf 9371810785588751483038) (lf 3326223) (lf 9371810785588751483038) (lf 9371810785588751483038))) (node (node (lf 11879587985) (lf 999917328870719638) (lf 85772107743256) (lf 11879587985)) (node (lf 53330676293663) (lf 1062977070777794724) (lf 109964048269376) (lf 53330676293663)) (node (lf 12550856883) (lf 1859763) (lf 12550856883) (lf 12550856883)) (node (lf 125908377215173) (lf 3375433) (lf 125908377215173) (lf 125908377215173)))) (node (node (node (lf 4630585349) (lf 8560262138234951729288) (lf 3490145) (lf 4630585349)) (node (lf 954846693886673028) (lf 14967087323) (lf 136349911810076) (lf 954846693886673028)) (node (lf 15503515811) (lf 15638257893) (lf 126457259802696) (lf 15503515811)) (node (lf 8120639513) (lf 8523604031) (lf 8120639513) (lf 8120639513))) (node (node (lf 1630343) (lf 1712209) (lf 3424633) (lf 1630343)) (node (lf 10330428900450345598984) (lf 1826911) (lf 105565330604086) (lf 10330428900450345598984)) (node (lf 129205167038635) (lf 62129722662957) (lf 136353669906516) (lf 129205167038635)) (node (lf 106115691405495) (lf 16712081633) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 112711552966797) (lf 990910679573217476) (lf 12482723847) (lf 112711552966797)) (node (lf 990879889489035404) (lf 15772475619) (lf 109963645616186) (lf 990879889489035404)) (node (lf 1450033) (lf 140203773452463) (lf 139653412798566) (lf 1450033)) (node (lf 12953575601) (lf 3522841) (lf 12953575601) (lf 12953575601))) (node (node (lf 10134659219) (lf 119311441764505) (lf 105563317338136) (lf 10134659219)) (node (lf 53330676293649) (lf 1071984270166999238) (lf 123158187999296) (lf 53330676293649)) (node (lf 12550824083) (lf 991335) (lf 12550824083) (lf 12550824083)) (node (lf 8412670172895966150788) (lf 3490121) (lf 8412670172895966150788) (lf 8412670172895966150788)))) (node (node (node (lf 11074084997) (lf 1794243) (lf 3457381) (lf 11074084997)) (node (lf 100615985504407) (lf 1810525) (lf 105564659515436) (lf 100615985504407)) (node (lf 127005875364007) (lf 16175145189) (lf 14227767375) (lf 127005875364007)) (node (lf 104466155389082) (lf 17114718399) (lf 104466155389082) (lf 104466155389082))) (node (node (lf 9740205138888510980100) (lf 8855446076609906966728) (lf 3539321) (lf 9740205138888510980100)) (node (lf 972861642219094152) (lf 105785658223678075989245982) (lf 13893025846) (lf 972861642219094152)) (node (lf 130303739076749) (lf 16175177957) (lf 131955757547606) (lf 130303739076749)) (node (lf 106115691372703) (lf 3416479) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 1302663) (lf 990910679573102740) (lf 14227767303) (lf 1302663)) (node (lf 12819112095) (lf 1876069) (lf 117660227125306) (lf 12819112095)) (node (lf 11879702701) (lf 13577312605488510992464) (lf 11879702701) (lf 11879702701)) (node (lf 1614019) (lf 3359035) (lf 1614019) (lf 1614019))) (node (node (lf 12013756563) (lf 119311441666201) (lf 136349643374616) (lf 12013756563)) (node (lf 106113677861009) (lf 1071983720075411622) (lf 136352327729216) (lf 106113677861009)) (node (lf 105015642841239) (lf 1040471) (lf 105015642841239) (lf 105015642841239)) (node (lf 7896134315035445444742) (lf 3244363) (lf 7896134315035445444742) (lf 7896134315035445444742))))) (node (node (node (node (lf 1335431) (lf 12101424440460528091144) (lf 3539285) (lf 1335431)) (node (lf 5704491029) (lf 136904298930329) (lf 109961632350236) (lf 5704491029)) (node (lf 6778363941) (lf 66528037642341) (lf 15033983072) (lf 6778363941)) (node (lf 100617260679318) (lf 2039929) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 13221666949) (lf 15906480325) (lf 3457393) (lf 13221666949)) (node (lf 7895918115861830975622) (lf 14832853205) (lf 123156845821996) (lf 7895918115861830975622)) (node (lf 127554490237064) (lf 16040960235) (lf 16644694136) (lf 127554490237064)) (node (lf 483357) (lf 2089185) (lf 483357) (lf 483357))) (node (node (lf 10268844169) (lf 14698569875) (lf 3383707) (lf 10268844169)) (node (lf 120409073885339) (lf 53332690051105) (lf 126456051843126) (lf 120409073885339)) (node (lf 12819243183) (lf 1957999) (lf 139653010145376) (lf 12819243183)) (node (lf 140200551866527) (lf 3326217) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 10805715081) (lf 999917878962176198) (lf 16107233392) (lf 10805715081)) (node (lf 14966841503) (lf 1062977070778040484) (lf 136351925076026) (lf 14966841503)) (node (lf 12953460881) (lf 16175194349) (lf 12953460881) (lf 12953460881)) (node (lf 46734412161093) (lf 3522881) (lf 46734412161093) (lf 46734412161093)))) (node (node (node (lf 873787397950718084) (lf 128106595131529) (lf 3408225) (lf 873787397950718084)) (node (lf 117108525703317) (lf 9150593986187708924056) (lf 125354795368476) (lf 117108525703317)) (node (lf 15369347237) (lf 132506789404901) (lf 17047249022) (lf 15369347237)) (node (lf 3825655833) (lf 1941725) (lf 3825655833) (lf 3825655833))) (node (node (lf 1122439) (lf 1695943) (lf 3252619) (lf 1122439)) (node (lf 10330320810210796666888) (lf 14832804045) (lf 136350985551916) (lf 10330320810210796666888)) (node (lf 102816082665643) (lf 62129722712165) (lf 123159530176596) (lf 102816082665643)) (node (lf 69823350956087) (lf 2040001) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 86321394720901) (lf 186923151433748) (lf 10470088732) (lf 86321394720901)) (node (lf 720662262378037388) (lf 1585320401323032608) (lf 105565599039546) (lf 720662262378037388)) (node (lf 12819226791) (lf 132507192090855) (lf 139653278580836) (lf 12819226791)) (node (lf 9371810785588483047582) (lf 3408153) (lf 9371810785588483047582) (lf 9371810785588483047582))) (node (node (lf 14027071633) (lf 123709622509781) (lf 94568200896536) (lf 14027071633)) (node (lf 53328528777241) (lf 1892455) (lf 13893107776) (lf 53328528777241)) (node (lf 12282388643) (lf 1728691) (lf 12282388643) (lf 12282388643)) (node (lf 125908377182341) (lf 3408201) (lf 125908377182341) (lf 125908377182341)))) (node (node (node (lf 4630814725) (lf 8560262142083443769480) (lf 3514795) (lf 4630814725)) (node (lf 1237015) (lf 14832853147) (lf 139648446742556) (lf 1237015)) (node (lf 12282355879) (lf 16175145191) (lf 131954818023496) (lf 12282355879)) (node (lf 1414164371814563866) (lf 69826438225983) (lf 1414164371814563866) (lf 1414164371814563866))) (node (node (lf 1122313) (lf 62128917192781) (lf 3449251) (lf 1122313)) (node (lf 10330428900450345582600) (lf 69825498701915) (lf 13087719478) (lf 10330428900450345582600)) (node (lf 1053937981860438178) (lf 13429720636300764741676) (lf 139652204838996) (lf 1053937981860438178)) (node (lf 106115691405487) (lf 1144050660901912768) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 9961593105864873607174) (lf 990910679573217428) (lf 12483354682) (lf 9961593105864873607174)) (node (lf 2214846487) (lf 15504007331) (lf 12482895930) (lf 2214846487)) (node (lf 62126769446959) (lf 9372026984762365821102) (lf 136355548954736) (lf 62126769446959)) (node (lf 12953575585) (lf 3391797) (lf 12953575585) (lf 12953575585))) (node (node (lf 10403094675) (lf 136904298930391) (lf 13087473688) (lf 10403094675)) (node (lf 106113677910169) (lf 1071984270166999206) (lf 125357211287616) (lf 106113677910169)) (node (lf 303125) (lf 991319) (lf 303125) (lf 303125)) (node (lf 1630279) (lf 3539273) (lf 1630279) (lf 1630279)))) (node (node (node (lf 13221568645) (lf 1053962173398220994) (lf 3506533) (lf 13221568645)) (node (lf 118209782161559) (lf 53332555817045) (lf 13087637548) (lf 118209782161559)) (node (lf 15637733513) (lf 16712016101) (lf 14228774996) (lf 15637733513)) (node (lf 102816283967642) (lf 17114587327) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 84122371432581) (lf 8855446076609906966672) (lf 3187075) (lf 84122371432581)) (node (lf 972865490711134344) (lf 123710025195735) (lf 116560447045686) (lf 972865490711134344)) (node (lf 792728653582860428) (lf 16175177901) (lf 136353804124246) (lf 792728653582860428)) (node (lf 105015911309487) (lf 3449251) (lf 105015911309487) (lf 105015911309487))) (node (node (lf 927837191354318982) (lf 1761367) (lf 14228185172) (lf 927837191354318982)) (node (lf 10671579287) (lf 1603340847951945796) (lf 123157785346106) (lf 10671579287)) (node (lf 12953460911) (lf 13577312605488510992432) (lf 12953460911) (lf 12953460911)) (node (lf 1630403) (lf 3350935) (lf 1630403) (lf 1630403))) (node (node (lf 1220629) (lf 136903762043033) (lf 139648178307096) (lf 1220629)) (node (lf 123708011454617) (lf 1908841) (lf 139650862661696) (lf 123708011454617)) (node (lf 100617327796375) (lf 1040439) (lf 100617327796375) (lf 100617327796375)) (node (lf 8486430125394151096454) (lf 3391829) (lf 8486430125394151096454) (lf 8486430125394151096454))))))
set_option maxRecDepth 524288 in
private def p505344 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x138418984d481af035c06c82ca8a4b07641e681bc801f0cfc1a28525001a0014005800e8c0b0ea41d985468ae715cc27f460383c2078c1b845f7846e0a8416445b7849e0884128457f874a13ea2bdc4b10a9e147e1a1839081d703ac06c80b08a1f09ec1c6450d86fa14fa285c3390721142604b818a893f13bc24f43bf800a0efa188c31104d1141e20d83ee8a0b12f40068005001610da1afc2e108460d7a188c0a30586099a17ac0810546093a173c2d306220b9a0a8c2f505f205441ab450385a60fcc213836506c60cb41a382e505ea07940fb820488cf001423343bb800a0eea275c2b7057615c2115c005045512de1d783a309fd127e006800b000a10ba242c2b503ee09aa115c00b001a08aa23bc20b0497092c1674467801a002c26943bf801a002c1df43bb801a002c220422984520eec01641f1844e07c21a9c35305e911961a982d50655118e0ba85f7001508760ba8173043911860b681c30331117e020807288b305cc0cf44518a3e04c409a8005001610a2007c467001d113e23184b6889b113423b444188d2127a21bc453090910be22c84408853117c281441788c210da1efc465085d0efe2278428845f11ac20b422b88a20f7a10fc22f0455077e01a81de8403054c1df41ff845e08020fec22f03f9076e11781fe805b08a40ed802c801b003410f4005800a087a005c00b043d003e285800e896f141c007447788ee003a24fc50d001d121625b800e888313ac00744378a0a003a217c509001d10a6242800e882f143c00743df893e003a10ec21d001d077e0ef800e83c3078400741dd83ba003a0f1c1e3001d0f1e1ef83c687d310bc1f443fb88820fea204c44108110fc621b83f087eb105c1fa44278852109a1f9c42907e50efe1ce832706ce0d5a15ec0050b6d06e60b681b885330c341df403d8afe15ea015c02b0079050619d81408457077c14c412f82da04ba0fcc22b057900ee015803a805b00b40fc423f83860e82107c02f041d07c60ee81f0809b00bc026422d845a08fa11ec22d0479029e01880a6814b00c405242c384620b0a0f9c1dd03e50d5e119835685b7078c16d420183be08020fec1df03f907fe0ef81fe817300bc05c40e38462038a202c031080918060fd82f48bab07ec2ea409580ee009404a4447808204821eec44707b9037603680dc82bb05940ae45ff826206622fec043017d17ee05181848bcf13642f345f982da17de09a8198830300c401981808beb011c05d45f3821e0bb21fec37307f917c61bb8379098117be26f84e9057213722f6c10d025507d60ee81f48bd708cc11782fa8b1706140c1809d0b1517161b985c4837b06f40dd805e8887059c22145e98392072c02f45ad808a16b22f3c45700bd179608882e68bc70424098813e8bc304c408140f980a203e406a45df84d209ac12182c28bbb15541c184cc851b15041c284cc8173019c00d80b900990976158825b84b60974120828c8bb70a7419683908b1b0a041c64435850216321dfc23907120efc21a45d9832a175e04280b6841f007c107804c883b107416f45d5809608522e9c1e905bd174613d858c87ab044c2b743d1886e0f421dec307077a05e21e1c3c307a90f2e0c884fe80af0f2c02b45bb868a16ea2e7c3ad0a8d15a611c80f30416074c2b483f08b9b0b8c20e82508aef02840c343fd86f2133210cc3fd04310ffe2bb825287930f241ff45cb813e09a22e4c0f30161171e0f4825084a707a412945c586ea15522e1c10502f117060d184e88b7f068c27f43d7810a09421dec3d7077a10cc1c445bd8226060a2ddc05502850f4e1c480b10876105c1e945b986c608141a381f705f9050609a81408b6f07bc088812705ce0ba4113801f03e116d604f818686270b4c0fd831305f116ce17f82de8b630c5409145af82da06d40cd45ad8222049a0f6c2d303da0c4c17441ef822207bc17445ab8486099a0b0c16100bd16a60fd811905f50fe608c82f687730ee41fc82188b4f027c2c0429984020c6c0fe40e381c60a6416145a58232168e1bd85528b3b0e2418583730a9d05260a881490251100621b8400838f058c2ce41b9825e06e402f412f825e071a2d0c34b06b9167e0fd826c87f70fec10c41c7837e06620e2c1c5038e017a2cec1090241166e098819e811f023c2ccc2b10482095a2cbc16d0373030c0e0819a836f06dc0dc415d82ba017a2cac1c30309164e24683a7092d16460d481a30935163e0da81848b1b0c8c1c6458b822e017a1e2c3c504a116260d484ae8b0f0b4c172458586860b9a2c1c33d05cd16060fd82688aff07740ef8214837306e402f441d883a10a420141478376062206ec14701ba017a2bec15f022e04a2221c15f00bd108e211841b8886106a2bdc217042a088c0fa43bf859e0efc208457983f60be22bbc2cf0ad715ac1ff45758aca10ca281c503001d134e2698457001d15ce1d384f48ae3015c10c83cb08820fea2b7c183030e0394053456d8556095a20ac417082915ae221840e888b0904134443f888e1112202c0df00f202921edc3c307b50f6612082668793110c1e743c587820f6201ec057007a0f2421f83c4879b01440a143bb87d6015c1dd83cc87830f042024569886e0f822b3c42908390f9e1e183e68acb110c1ff456388860f5a2b0c317023204a22afc1ed04a9157626283070991) (ReplayFast.packedGroup 6 0x132a06fc0a9075e037a055c1e904720c241f88401041602ac12841f185a607c2004c00907a9103612280a104d906ce0d9838c84a70314069418d830e03940c140df81be06320d8c1e9047206c4129418d831a11c21ffc0310066061a1fdc19109d90fe6091801d02510f560b783d486b7059402085ec865305bc2de41a1865206821a6c34d06b50fa60bd81d50251029e03c80a6805f00bc0c18129009206f21f2c19109f10f8e0c884f686b70e8c1ad847e835f089411640f181e20a8c0d743c5806e04aa1dfc3a30ab107d611381f482b313cc0ac84a487730e8c258434d832212dc1d7834c841b0c8c1c681190252083417d807b061d0e5e1d783ab09f500be017803302510d860c884f086030c04170435b8ba20d3e1be8478831b063423a41af835e0b2a1a6c5d106fa064427940df832212d40c78474814f037c053434984de15b219cc16f03bd01a60918069024d0bce08c831905e60cc41878369025101ee0b8818302a6061c03d833106e10cde0b8857686630db416a8183073a0d5a0d9c119063206cc17b826306da061a088c2d30222042c0ef82f8861f00bc08c83190bd606cc17c836d05ae061c0c1860301ca054c020805e85d312241df42478a4e0ce41a083ba829f0c6c0fd82fa8297052c0a7810280ef091c03b829a85cf170c09042e582ce057c0de805f013a0622150c09f04ea111214fc1e90b990a46187858685070d3c16a82f681b3005c27382ff06ea0ddc1bc837309c6137425984e901b213941a8828305a6138418585a909a90a0e17f83f881b3046400b84e7061a0c1c06c4281847200aa126c2730719092e0aa8128846f09041398256845304a4091801d0ba2013210cc10505d1081e28382de83cf006c01281268053007c014812683670c6417d41b18c0e082a0d7c3ff081d047e18f838c81db047c05f40bd83d2138203ec26b04d2177c1b780e70bf5005e1d184e9017a005c1d184e9075e133c02b8191072d015e18c838c807308e41664017874613a41d584e5075e133c1d684df0c1a01f401c8057002e06cc15d80ed035e10ac16641af881a106421f83e707320d6c0e9405780fa18341c583ad075e133c1d583a309d2139426f823700ae17bc13f827b04e611cc26a84db01e60c2418282a109c2138c16782d3020210640d7849b07ce05640e94057875a137c1d584e5046e18341d784cf00ae17dc16684db01e60a0a02bc07d0c1a0e2c1d583a309d2139422b805709b609cc14084d503fa0c2418284e109c60b4c11482f880af103c2b2860d075a0eac27284df03ce16dc26a8289010a11ca01cc07d0c1a0e2c1d683af099e0eac1d184e909ca137c14882b7085600e4207837d0aca137413d827309aa136c1848305053e1384271824d05a60f140f282e480730b3416480f3053e160a00bc60d074613a4209807d0c1a0e2c1d683af099e0eac1d184e909ca137c11c8309060a138427182d300720d2402b8101093605641be84dd04fe06bc23980f3002d04061a18502802f074c00b836080af0cb419882e7021e126a01cc4e309c20b4c26f8239040613a422a84d109ae08641dc83fb07d2108402b85ef057209fc139802d08e6136c07981af007213ac1a6815708ee04041f1403981e608e40ad803903a60f841f283d107e2105405b824b040d06be0d681af096604640c480f584c60be202bc4e105a6115c22a84d70362015c07a815b059a10641f3822903a60be40d681af03fa12cc1318188836306c41a6815707321124080c42706c206a419b407d8c1a0e2c1d683af099e0eac1d184e909ca137c03e810101e60e5e239827f072d079e15081e70bee15ac1264101820210ae11c841388261352080c2cd08220fc408083470696138c114845705ee0bec16981f709c2104c26a81fd040a09cc0f484da882709ec1cb422982320dfc2594101859a1064209842708220fc41e1840d087e0e641b181af02aa12cc114803702021354144828108e6175c26d41018416040426d8273072f0df426e42298252046405e410183ca07a41cb84e080fb18341c583ad07460ad42f7827b04e6135426d822903ca07a4270842b09c60b4c17282e9078a0e3c121829b06e201f4080811109a510ae1d1837b09d10e5e1b1835d02b20cb42f9849a84530eb426f83ab09ca0e8c274860d0bde09ec26a827309b60ebc267827f08e603cc1c5839706f6135c2688455085608e415d82b909c6119c1f18413059e0a8423b822909d608141f8842506c60d740ac832d065e126c2708503821e0b9a23bc1b102ae074a233c3f3084e08141b18157045110ae11c82bb05720d2c1a68349045213ac15081e7059e119c1024397847203cc0ad803908560d8c1a5839709c6074c2b483e303d2140c270442b885a109421583c307e2105423b80b68c1b0e8c1c684e9063202f61bd84e28123024412c801f017917fe0aa836287ff15941274081810203bc15183fe8b07136c141c28308e5119e1f98412878b136419c834108cd0c7616982f881070c742c14017884e0f8a00ac27307b1004e0418013016e0f3c2b1856502f2005c1eb4013802600541e2458f82e617fa0b5c175018a066a0b0c16b02c10f260b6858e878b0f140bc41f3804e07ca0eec16f02e20772059c251079202ca0f8c2e703e20ba2305c085049d182605082450b01181e1f9840281b3)) (q (ReplayFast.packedGroup 6 0x154c29f84cb009a14d428c858103f6039401883d906220a541b8825504ae009c0ee419981e6182c203840107ce10440cc41a1897e0ac4240419985960e540e9418f8a6a0ac424a417d85620a9c15782e882e701ac01880a10372110408683cc816b0f0c1f381870306025c0d680b503a600dc12541678786068c0588065012e052e0b6818681cb0b5c1b581fb04e216041ec831100620a54072413d8866159421e83db010a0f5c0bc81e5043104ce18c8317076d01ae035852702660dec1bf8523027a12f2035c06b06e6136429583a9029505762ed82ce8297068c277413d82320c642f5406b846208cc1b983790a5608fc25e403d83ea084401e806b035d04ce1d1852a826306a424c4115849a16340fe4109831a06fc02f4007850a09dc0fe40038262000c0b980070186067a001c0030b1d015608a8108800f001c0ae85e2800704c40038003026605cc02a8051001a06dc0e282d908b203840dc81cf0296054c09e832a829b001c001813305620e441a2833b00190526112823c828709fc14481fc8267031c10e859a825f142c1c883410a0904a61e383ea821305cc16b81090bc1045e063829a82270cb419f82e1020e12c2088c3190365040e120834881cb0dac10d40df822e0af2057c27d0b4d02b618a8110814b05940a440998606174a04ac33d0521003e19d800e811718142b9407b85aa0d4a03cc4a1045501be29383ba80d300d410f4067806a076a032c01709cd012629580050091018e0d4857a80b705541e240498a560034005822e805700ac26685d1070a1502015c02b002e0ebc2df402b875e0c8c27f802b0a1e1502015c0f3064602a41a6808502da016c08c81bf08d614ac101825f03fe012420383e7078602c405b8097013206140d681c100be018401583ab0ab100ae079852903a6055c009802a809306fc054846b0a560b14042824906460bd41eb824f092e079414e83910756018c024859700bd018e1098225045a0194038806f01a204ac04a80d480b706fc235852b031a061c0bf818300be025c27f81ad009203cc2e4812907a205541f081d280b3099c135836b06de091405284050c02054407281a0809b14d4120853e803701640ca801b0a19007e0b88440803701640ca80df003615340c8801f09f900a60d284ae803f02a41c983590b460076293846902320b4c017831500d20cdc00e82f7088204441ab8029064e0bb200dc195032213f4054804d040608e4184808b056a0ae429f805b023205fc27381a5095e058c15c853f0152080c11c8309056a016c08c833705ba149c23483590726057c03c84e7003611040b7832905ae04240e381ad037a06ec081803700c6019c096813306ae0bf40fb820907da0f740cb80c1034e050c24a838f01a1006e08c815f0146025c18482390a4e11a40868149024206f402f8037003e006c00c818306da0dbc0a682fd03ee098c104825907ee14d41e1808503620b1c057405b85ba149c23483590aa6076c192818f081a007425781630216044c02d807b0881022e02683090472080c16e819506b204bc22484270116154c192834b06fa063c2d283630a7e12bc0aa83370215022e0ca830908960fd411c8415007202b410581e90a6a07940778495040611a416280a904ba022c0048093088100260b7800905ae09041b8412f82ce0134184823904060b740ca852708d2064427e8359039a12bc0b1807909ce0dec2a98119025e06b40de817d07320df41a3853f066e052422082d70212071c17e8103006e018c03381f7025a08241f683f107ba10440cb82c9034e030414e80d1092904be1bd85530232058c18482390a4e11a40c1832906da0dbc0b88441021a048401b8041003e006c00c837d0a7e028c02f812f05fa05360a6813e825f07dc131820904b20fbc29a856501b702142e3407982c6149c23481b502da076406d85af033204bc03c813100be11041ad818302320c920e6c04d061208e40ca819109fa063c2a98119034a139c0bfc1b502da060a0b3c195032213f40b384af07920694273416786fa14fc2d2815f82c6149c23483370312061c0de816f088205260868446809b06540c884fd0a32168c29384690a1a00be18d811903f600bc17c816702be0132085c3f902460424220402f82320c6c017857880d30ca408580690379045e19085ac805f0db408c831b005d02ae18a831c80bb0054018845b006a01742ef405986f6016203dc35b07a9016e1b7817f04d901361b683d4803b15f408b815f009a0074091405986020f9402d819103e6080c06f835907260bbc18c81190bd606cc0f8838d00f6016417c830f02920cc202cc347006a098c0c3818902de05b40a981df00b20fa402081bc80b3093411c80a907c613c40e680ab00b210942ff822887cb06441d7837d09e5063e19a818f08461682182c2f905f60db403d83ff0add016e0f9830900b60ebc1f1405b83e60c1417f820301be0d640f8805b02320b4c17c81fd806a07f202dc1f3060a0c02026c05b009a15f20f8c1f102320c021eac1bd0bf6017a0f8c1f106030ebc1f2423780d2013409341f1849a0b4c0d982bd00f604440f841bf82da045c0df81828437095412b802700ea078a0f9c0a9069a0ebc1fd418f820e0cd41804015849a0904139831f0632076c00a831104360a5411b81f304a9037e06f818f032a) (ReplayFast.packedGroup 6 0x21404b80a10036180c1e780450ac6170c0924095810a001c00a855b0b8a0ff408c846b03520c1c2588389087a10cc0d581a307b60f0c2b2849709d205e42ec80db00be041401b851b02ca0c6c0924013800e00542ad80830a9e0ddc2a085c507fa004c28d859d0866106c00380150ab617141bb854107fa004c28d830b02320edc099811305060e4415782a70091020e00380150ab60ddc2a085c507fa0464235831505a60c4c28d81090a6e04f41c4830d0ab20cf404a80830bca0774056824506e1042600380150ab6171416983fd02320c5405583770a8209040f7837101cb05c419c400b80160014006844e80270904072827103f60dc4304831102de0a9c009822e82070ea42ad410182da165204cc1ab0352068c0d98495095e019415982a9068601bc09a846108ca132c1c1855280c705b41b8401f82de007a01ac24103820ac40d84031806200d41344033806200cc0c4403d8a8e0ab424b402b8216155200ac3a3007a001c0848015020600ac266851b075612dc1c183bf01e6155411c81a9077204042a780db03d20c2420184010ace10440ae82de807b001c00a81030746001c084802b0a360eac1d784b7077e0f2c079823903520ee401e85550132153c18f8062813303cc06d84030802159c208815d0131018e079800705ba0d0c08782ed03ca0f5c2008411059e0a74031403d810a0e1c00381190202059c2a7840701b500560038015074613341c183850aaa071c2a04015800e02a41d1843502120b142358015075615041c0855500ae0c6408c803c82170e042a041098746173a081c3a30a6d01ae1a882f6805f01ac017400380d6000a07ac06b029903a603582e480fb01ac03e40dd80d60582002c06b0009002e035800a801b01ac00640d780d606f2065c06b01b902d603585e8816701ac0e2408180d6162a02fc06b0371016e035805e80b3033c06a8297019500a603585f908c60014301401d815a16c200dc08503221722003c373000e006c00e83b309f90076003837306fa14fc00d81a3003a0192011c31500b100760d481ab095e1254156839106760d1403782bf0375006e1bf8373000e132c1bd855302320df429f83370036155c18b801d00ca068c27e8169021600a200ec373000e0dec2a9801b0aae0c5c1bf84cb02320df429f816d0046061c1b5826505f1006e035837d06e6001c29f837f09960dec2a98119066e016c2a28085072602a41ac801b01ae13f40bf801d00ca1534059836d02de1104000802f0a3208e40f480db061202042038403092a0f6c1e183f30ace109c0bc80b505be16e40d2810501d20cb40aa8525095d02ce035808506fe0dcc00384cb06f6154c08c837d0a7e0ffc0c3818d005e025c221851903d2036c0598407006e0f6c17340d7800e0d641c981d1076d016e1bf8373000e132c1bd855302320df429f8535009a016c13782ab00260cdc0db405b86e6001c1be804d004601940d184fd0a7e0dfc265837b0aa60e4c29a8103040602a402d40b58036154c08c80b1012e06940af84ae80b7046419b81a5034e12bc24a815f02c600c408580090882029408680930242083c12e402380d60df41b980070a7e0dfc265837b0aa6046419b816d02fe0ffc084837109fa0b5c22080a50b11004e12a802704ad001e003837f00460df4260827b097209dc2618273097e0dec26384bb075e0eac25a84c9002606a414e8499020213141c8830903d2036c196841c800f008c1c5806b06f6001c011837d0a7609dc2a182730a6614841b983af09f20eac2a881a30352004c03284ab053a0a8c0b6839109220ffc28f833b000606e416d835b06e209143014007804602a402d8277000e0c6408c83b50609016e011837d06e60eac02d853d072e034c02ec1a300c9016e0548023063204641d5803d075e0df41b9805d010a02d413d8111066e0d1c02c80d300ca068c27a84f709da006c18481e90472036c203840307b60fcc213817904160d8c082805a81a7046419b8111063205b40df82f301e902d6035837306fa008c18c83af015204641d5803d051613cc10681a303520194252816d037e05941ff818d00bd017618c811901520d84296851d08ba1404278852f04f6044419b80f30a220d1c11c80590a620c2402e8419085a00e41b1835d056e0aec0ab815b06660cbc2b8405d816a068c0da405985a602b406f8236807b09cc08a830480470eb41bf805d023e12fc261837b098e0c641be84c109760dcc1c980a907560ebc26484b50026068c14e82a300ca12041c8832d004612e40d484990202131418480d6804707ec02c80e302a200f40228215004e008c069415185a6142c0a8411f875a0dec02b811f0756154208fc06b06f6015c2a1801b00ba14cc042811f06fa14ec1c985d10a2a019c06d807d080e025c1e185c9075e13e206bc0db03d21072009c60b0802104420383c307ce006c04280f308ee17240cc8013016e0b3c06b815b050106be0d5848080bb0dec1bf837d035e01740e384c680bb0eb402e41c78632093202ec39306f60df40d781c7040601720e3c057086a145208fc11f0a9106be02b853a8207092402684cb0a7e154c28c8271035e0aac0818254838309c42af41bb8486045a07ac0f5030d040e08180270c1206de220816f05ae0dc20dac16d00c906ce0d4851f095d06c60d58490835f))) (q (q (ReplayFast.packedGroup 6 0x66c1ef800580be031c08681650b760012005c01b06f2002c00480a9001e007402084b508a612fc0d581a9034602142408499096601540598039097200a417f83150712039c2624029897201440b2835b086e05d4062819f026a00a428f825301a2131405c830b03d204ac08285cc8073114c059805100aa0c6c0fd807b06b600a401c84368083002c004801d03860104054801b001e01141d2804e808b002408c839d029d010627881a309b5007600d8379001600241d2801d096a114c25f81ab0352068c2408499096601540b5843700a604340a080290a3e0114262855d0972036c2ba838880530aa41598504803b00241d280a90036003c0058119003a013c18d81fb05f20db40c08119063607ec17c836d0316028c05082d70012053c1aa807b0626006c02681e300b601040148165026e11842c884cf034e120a027c0a90012006c007804f09f613b418683890866159406d84f7062a0b4c09e404f810a046400d800901e6068c027800d07120f4c21980970aca024c1eb80bd09a9013e08c801b00120c5416980ab027a0e2406c809304ca018a026c1190036002418d831303f6053c03d82f906aa0db416b818b0142028c0f1805b0082013c014816500da01c409b821308c2009c02c4029810a0494056810509f60ef427b400f86ee003c279401d89e206ac0d481a30916128c26d816d08c201540b5819b030210a4063805f021a11440b2801c8037002400a802f002a006c2a983830996002423481ab0352068c24a84af00ca070c0b685f90006017c0b5819b02ca1104063810d00de00761a283cc803700241d4801500121514005853509fa007426583850a7e03cc014854d010a11a40d581a9034612542578065003602cc0b2804d0a32036c0f4840708060f6c1e1856702f202dc0828037079a04ac19685b2809b11a4059805100aa0c6c0fd835b00f6110401a8039848a094c03a839f0b3d006e0d484af0346019402a81ab092a1514079853508d202a41d2816b0aae1104029810d028200d40228519051e0c2411c80db03d2101c201840107860fcc208801b040a00e404b8484808b043418d804506b604ac093814500b6030c0ce813b072100d615482b300dd007600a80a9023211a40d581a90346007424a84af00ca070c0b685f900aa017c049819b02ca05cc063834500dd00a600a8029005f0ea427e4029802a0262011c02306ea0ddc29d40238a7e0e042a9401386da046417c83f901c9002e00583a90011002e004800b0afe002c0118009002a13d41ba84f906f212d41bb84f3048200a427b81190152004c2768239061a0e24218843308720f7420d8427005e0e44196836505be0d74170815503ca0d1c082813904b612741a2833b093e0b0414d8077074208fc06080e1019206b426780cd032e04b409f402f853a0ac414c80ef090500a618a82d303de00c41b84013848209c40fd814f0736099a005c009074a002a007c37706ea004a006c0790a960c2c28b400b809a0904011837906ea002400381ab0352068c017800f001a164c25384df0562070c0b68391033617e41a280c70015003e24884ab09c60ac407a81c300c6147c2fc82da801b0024011804d001a03cc1bc81ab0352068c017824106ee092400a8007015200d408c808300fe05dc0148493095a1394158859901260e441308117001d00a603c838908761054219841b00520b8c0f2825d04b6121c14e8298805312a4289848f09c2015401c82b104ba070c0b682b50722089c0c08117005100be1208249096612040d0849907220d1419d802f0a09020e0798119010601e41c483d3087a10ec04b83c307ea105404984d504720a6401c82b501d60a4c0fc826d081607dc20482a504420812049c1c302da062a041c54b09ca145c18581c302da14241e94079861a0c1c2894035834606ac124831505a607bc1b8803108a612cc0d0821d025d00c608c80e50155003607981a3035206ac1208271006207ec18d800d00f601fc0be82568063068c0d481ab04820de41ba84c7092212ac2718035038603d42fc82db00c50036120827100620de40fd831b0b02099c03d8097056a0b041e980b101b20f3c1e88563082205e41668105046a07b4108855d03d6070c0b68079001a00a2026c02306ee0dd400480a9002717c429d81190346004c26e4023802a13f412480090046154c1c0853f009a020a011c01509fa092400480230482020e0d581a9034612540c784af00ca0e441a2833b00de00be16081168047005427e8009015214fc1c284cb023200760d180650027070c0b6819b014e062a004c015000e156c23583fd0b8a0ddc08c8541002600bc19b851b001214dc042801d0046156200ec31702d2048c00e81050a9e0c2c14f4023800e002429b80150ab60ff400985c5023205fc27483770a8211ac017851b061a0e2421981a50aca182c06d829d0af5002600380150ab60ddc2a0846b0b8a0ff4009802f0a3602a408c83370046153c185817f09d21674219841b034e125c1588391065a0b7c0f2825d012600241174013800e00542ad80830a9e004c29b80950a361674073c57501b5025600380150ab6171427f854701e6020c2a780130a6e02542ac831707fa04641bb854103f60be416b836d06d6053c042846b06d20d9c056859f03160ad407380f10586125c1548390815b) (ReplayFast.packedGroup 5 0x1514001847d0ab60dfc265837d0a7e027c0038469030a06241b7801f023a0bc413682b501c6006c001800f08fa0dfc265837d0a7e027c01c82c9081e1594127807f010e02ec24a8019019d00de00780070762155c11c800308fa0dfc265837d0a7e027c2a681e9061201240eb8037083e0b7c19a84af0232057a01bc3f50782082c128803700fe02ea024c00f0006012423e403d86fe132c1be853f007a01261bf84cb06fa14fc022c09f008304640c4403d85a6027c23480d703ae00f400f817b007e0bdc05d8201004e161a01ec2d3013e11a40c383710236090c12281e1048e00fc2c38027017500e614e82a3092a023406a8019017500d60078007000611f42ad837f09960df429f809f08d200a406b81d7008e02fa014c469030a062400f811d0bfa006e07e80f700b5003e1d780078036003c26583850a7e0e0c2a9800709fa06ac0d481a3092a12bc0328039072200a401a4039871e0d1419d806f058206ea017c10f0b0900ae2b2841b04a205dc1714029826a1192007c0070006006c23e84fd001e027c080805c801f000c23e800f0045007606e856080130464004805b06da0d54005400f835612540d481a3001e12bc0328035038617e2007c1a90346003c2578065011a022402a8440801f11a40d481a3095e003c032401b8746001a004c3ff016a0202003c0070012156c1bf84ca801300a400e80030012006a014c5dd06f60dfc263401d851a0dfc1be84c0803711fc1bf8470800f000c003855b08fa13f41bd837d0aa614fc08c809f02960172009c043023206240c3801303ce032c05d4017862a037a00ac0250241001e001800708ea13fc1bd837d09f213cc004c27f00ad001e00a800700120a1c02b809f0ba20e3403385cb04d60dbc16880ed0b6900261438057001100560018015000e09fc04f807d071a0c641918066800f000c00a80070036034c0d180168037000c02b8006802b002418c8119002a015c0a182f905f60db40c381830136054c1794015869e11fa007c0f900bd0026015837b06fa14ea003c47f06f611ea001c01500060654003855b032200ba001c0090006001c0e882c50115002e17e806905ed002600380150012003c2e2855a8013001c00a80090016003e1d3800280170ff42ad40098006001c1d382c508d613fc0d581a90346125c01e84b109d2015402f80fb02ca014406880c7018a08bc086845f028208ec024400380120ea400d837906ea00240018543098613d40d581a90346123425384df038605b40b58055033617e40c08005089d000e00d837906ea002400584f9098e06ac0d481a3092212ac2718003038605b42fc816b0302)) (q (ReplayFast.packedGroup 4 0x77a00ac36d0232005c018400b800a0114004c005001e001c1bb84f3074a14f400481c303461372004c00706ee046400780410066060c194809b013a0db420b80090016005c05283470a7205642528307066a041c1af4005801e000c00283a908e90016001800f000a070c0d18472800b000c0024013840a082c0168129007500160d581a9034611b4237847302da01542fc816b0302066c002844c801f001c1bb837300060ff423f846b0a82027c007801309fe04640a585c08027006c08e8146801f001c1b9800308fe0ddc2a083fd013e11ac0098119001e010419b818701ae05bc02385f5002a08ba009c00706e60ddc2a0800308fe0ff400f8559013e11ac08c83170026006200fc00706e60ddc2a0800308fe0e1c1ac801f04f20eda00fc00706e6000c23f83770a820ff404f81190bfa006619b818702de08ba007c11901d1001e00780070032154c1bd81028033001c1d48003001e11f423480070ab60dfc1be84cb0a7e027c00c827901fe00a405f804701ad0066007800308fa156c1be853f006a09f428c82750a6a15141bf84cb013e001c23483b10aae08e401b82d3007a006406b81d703aa00e400f803f0176009c010802500e60524175403985a6027c0c3811b06e211a4121824503c2091c01f80bb004e00941754019801e) (q (ReplayFast.packedGroup 3 0x68c2714001801e0e9c00383790002003c00283a909690016000800706f2003c2f8800308e2001425c800900161312004c0070616064c1c4843300060de423880090be1002e1698315005e04c2004c009097e07a4015400984ea023c0d7400584fa07ec025831b0baa01ec10b82230a0a0b042d54001801e0ea4002800f000e0ddc1ba80030012027c00581cb02320cdc0c3836d06de05bc0578015002e003400c84f109ea10bc27684f70002004402181e9016a007403080a509f6127411c8335040e004a00cc119001e07240e181cb0031003617f806b001900660d481a30936179c05284d2802f027c13a82a10122) (ReplayFast.packedGroup 1 0xe00042e283a9000e0e1c000802306ea0de4263800308f6027c2e284f90202)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok505344 : (runProg 5 (evenMask 217) (s505344,get4 s505344 0) p505344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h30 h44 h58 h59 h64 h84 h92 h122 h125 h126 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s505344 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z1817,Z3710,(R u65 Z19 65)⟩,⟨Z453,Z2263,Z3963,Z453⟩,⟨(R u65 Z845 65),Z2648,Z4085,(R u65 Z845 65)⟩,⟨(R Z1388 u92 92),(R u59 (R u57 Z3013 57) 59),(R Z1388 u92 92),(R Z1388 u92 92)⟩⟩,⟨⟨(R u65 Z66 65),(R u37 Z1910 37),Z3810,(R u65 Z66 65)⟩,⟨Z535,Z2340,Z4007,Z535⟩,⟨(R (R u84 Z1017 84) u92 92),(R u84 Z2689 84),Z4122,(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z1499 u125 125),(R (R Z3263 u123 123) u125 125),(R Z1499 u125 125),(R Z1499 u125 125)⟩⟩,⟨⟨(R u84 Z179 84),(R u121 Z2093 121),Z3868,(R u84 Z179 84)⟩,⟨Z599,Z2420,Z4042,Z599⟩,⟨(R Z1127 u94 94),(R u126 Z2796 126),Z4146,(R Z1127 u94 94)⟩,⟨Z1591,Z3337,Z1591,Z1591⟩⟩,⟨⟨Z334,Z2203,Z3924,Z334⟩,⟨(R u71 Z745 71),(R (R Z2563 u49 49) u58 58),Z4059,(R u71 Z745 71)⟩,⟨(R u84 Z1215 84),(R Z2883 u64 64),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3616,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1843 u44 44),Z3743,(R u65 Z31 65)⟩,⟨Z467,Z2269,Z3970,Z467⟩,⟨(R u84 Z891 84),Z2659,Z4094,(R u84 Z891 84)⟩,⟨(R (R Z1392 u92 92) u123 123),(R (R (R Z3078 u44 44) u58 58) u64 64),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩⟩,⟨⟨(R u65 Z71 65),(R u37 (R u7 Z1971 7) 37),Z3830,(R u65 Z71 65)⟩,⟨Z546,(R u126 Z2365 126),Z4011,Z546⟩,⟨(R (R u84 Z1021 84) u92 92),(R u101 Z2742 101),Z4130,(R (R u84 Z1021 84) u92 92)⟩,⟨(R u30 (R u26 Z1511 26) 30),(R u128 (R u126 Z3294 126) 128),(R u30 (R u26 Z1511 26) 30),(R u30 (R u26 Z1511 26) 30)⟩⟩,⟨⟨(R u84 Z186 84),Z2117,Z3884,(R u84 Z186 84)⟩,⟨(R Z646 u69 69),(R (R Z2456 u44 44) u64 64),Z4046,(R Z646 u69 69)⟩,⟨(R u71 Z1165 71),Z2808,Z4153,(R u71 Z1165 71)⟩,⟨Z1597,Z3382,Z1597,Z1597⟩⟩,⟨⟨(R u71 Z366 71),(R Z2220 u123 123),Z3934,(R u71 Z366 71)⟩,⟨Z758,(R Z2591 u122 122),Z4064,Z758⟩,⟨(R u84 Z1226 84),(R u128 Z2894 128),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1726,Z3645,Z1726,Z1726⟩⟩⟩,⟨⟨⟨Z35,Z1865,Z3760,Z35⟩,⟨Z481,Z2276,Z3975,Z481⟩,⟨(R u84 Z906 84),Z2675,Z4105,(R u84 Z906 84)⟩,⟨(R u26 Z1406 26),(R u126 (R (R (R Z3209 u94 94) u122 122) u125 125) 126),(R u26 Z1406 26),(R u26 Z1406 26)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u101 (R u71 Z1999 71) 101),Z3858,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z569 u44 44),(R u126 Z2374 126),Z4016,(R Z569 u44 44)⟩,⟨Z1054,Z2757,Z4134,Z1054⟩,⟨Z1562,(R u128 (R u126 Z3305 126) 128),Z1562,Z1562⟩⟩,⟨⟨Z287,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3902,Z287⟩,⟨(R Z702 u94 94),(R u128 Z2471 128),Z4051,(R Z702 u94 94)⟩,⟨(R u71 Z1174 71),Z2837,Z4158,(R u71 Z1174 71)⟩,⟨Z1606,Z3434,Z1606,Z1606⟩⟩,⟨⟨(R u71 Z370 71),Z2251,Z3943,(R u71 Z370 71)⟩,⟨Z774,Z2630,Z4070,Z774⟩,⟨(R u121 Z1277 121),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1760,Z3654,Z1760,Z1760⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u37 (R Z1888 u5 5) 37),Z3764,(R u65 Z62 65)⟩,⟨Z500,(R u101 Z2317 101),Z4000,Z500⟩,⟨(R u84 Z952 84),(R u84 Z2682 84),Z4111,(R u84 Z952 84)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z3235 u61 61) u64 64),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩⟩,⟨⟨Z159,Z2028,Z3862,Z159⟩,⟨Z583,Z2388,Z4038,Z583⟩,⟨(R u30 Z1087 30),(R u126 Z2784 126),Z4141,(R u30 Z1087 30)⟩,⟨Z1582,Z3318,Z1582,Z1582⟩⟩,⟨⟨(R u71 Z320 71),(R Z2167 u122 122),Z3910,(R u71 Z320 71)⟩,⟨(R u7 Z723 7),(R u121 Z2532 121),Z4055,(R u7 Z723 7)⟩,⟨Z1197,Z2859,Z4164,Z1197⟩,⟨(R (R Z1653 u92 92) u94 94),Z3569,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩⟩,⟨⟨(R u65 Z424 65),Z2256,Z3952,(R u65 Z424 65)⟩,⟨Z795,(R Z2644 u123 123),Z4074,Z795⟩,⟨(R (R u26 (R Z1312 u25 25) 26) u58 58),(R u59 (R u57 Z3003 57) 59),(R (R u26 (R Z1312 u25 25) 26) u58 58),(R (R u26 (R Z1312 u25 25) 26) u58 58)⟩,⟨Z1791,Z3661,Z1791,Z1791⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1818,Z3712,(R u65 Z22 65)⟩,⟨(R u26 Z454 26),Z2265,Z3965,(R u26 Z454 26)⟩,⟨Z859,Z2650,Z4086,Z859⟩,⟨(R (R Z1389 u92 92) u123 123),(R u59 (R u57 Z3014 57) 59),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩⟩,⟨⟨(R u65 Z68 65),(R u101 Z1932 101),Z3827,(R u65 Z68 65)⟩,⟨Z538,Z2342,Z4008,Z538⟩,⟨(R (R u84 Z1018 84) u92 92),(R u84 Z2693 84),Z4123,(R (R u84 Z1018 84) u92 92)⟩,⟨(R u30 (R u26 Z1501 26) 30),(R u128 (R u126 Z3291 126) 128),(R u30 (R u26 Z1501 26) 30),(R u30 (R u26 Z1501 26) 30)⟩⟩,⟨⟨(R u84 Z181 84),(R u121 Z2102 121),Z3875,(R u84 Z181 84)⟩,⟨Z628,Z2432,Z4043,Z628⟩,⟨(R Z1128 u94 94),(R u126 Z2797 126),Z4148,(R Z1128 u94 94)⟩,⟨Z1592,Z3339,Z1592,Z1592⟩⟩,⟨⟨(R u71 Z361 71),Z2205,Z3926,(R u71 Z361 71)⟩,⟨(R u71 Z746 71),(R (R Z2565 u49 49) u58 58),Z4060,(R u71 Z746 71)⟩,⟨(R u84 Z1219 84),(R Z2884 u64 64),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3617,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1844 u44 44),Z3752,(R u65 Z32 65)⟩,⟨Z473,Z2271,Z3971,Z473⟩,⟨(R u84 Z894 84),Z2661,Z4096,(R u84 Z894 84)⟩,⟨(R Z1393 u123 123),(R u128 Z3095 128),(R Z1393 u123 123),(R Z1393 u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u37 (R u7 Z1973 7) 37),Z3831,(R u7 (R u1 Z89 1) 7)⟩,⟨Z560,(R u126 Z2367 126),Z4012,Z560⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z2748 u125 125),Z4131,(R (R u84 Z1022 84) u92 92)⟩,⟨(R u30 (R u26 Z1512 26) 30),(R u128 (R u126 Z3301 126) 128),(R u30 (R u26 Z1512 26) 30),(R u30 (R u26 Z1512 26) 30)⟩⟩,⟨⟨(R u84 Z187 84),Z2135,Z3885,(R u84 Z187 84)⟩,⟨(R Z651 u69 69),(R (R Z2458 u44 44) u64 64),Z4047,(R Z651 u69 69)⟩,⟨(R u71 Z1169 71),Z2811,Z4154,(R u71 Z1169 71)⟩,⟨Z1598,Z3384,Z1598,Z1598⟩⟩,⟨⟨(R u71 Z367 71),(R Z2221 u123 123),Z3938,(R u71 Z367 71)⟩,⟨Z764,(R Z2592 u122 122),Z4066,Z764⟩,⟨(R u84 Z1227 84),(R u121 Z2942 121),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1749,Z3651,Z1749,Z1749⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1867,Z3761,(R u1 Z38 1)⟩,⟨Z484,(R u37 Z2278 37),Z3976,Z484⟩,⟨(R u84 Z945 84),Z2676,Z4108,(R u84 Z945 84)⟩,⟨(R u26 Z1407 26),Z3211,(R u26 Z1407 26),(R u26 Z1407 26)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u101 (R u71 Z2000 71) 101),Z3859,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z570 u44 44),(R u126 Z2375 126),Z4034,(R Z570 u44 44)⟩,⟨Z1056,Z2765,Z4135,Z1056⟩,⟨Z1563,(R u128 (R u126 Z3306 126) 128),Z1563,Z1563⟩⟩,⟨⟨Z290,(R (R Z2143 u44 44) u58 58),Z3906,Z290⟩,⟨(R Z703 u94 94),(R u121 Z2516 121),Z4052,(R Z703 u94 94)⟩,⟨(R u71 Z1175 71),Z2843,Z4159,(R u71 Z1175 71)⟩,⟨(R Z1631 u64 64),Z3437,(R Z1631 u64 64),(R Z1631 u64 64)⟩⟩,⟨⟨Z386,Z2252,Z3944,Z386⟩,⟨Z777,Z2632,Z4071,Z777⟩,⟨(R u121 Z1279 121),(R u59 (R u57 Z3000 57) 59),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1761,Z3656,Z1761,Z1761⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 Z1891 101),Z3776,(R u65 Z63 65)⟩,⟨Z522,(R Z2325 u125 125),Z4001,Z522⟩,⟨Z958,(R u84 Z2683 84),Z4113,Z958⟩,⟨(R (R Z1496 u94 94) u125 125),(R u128 Z3245 128),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩⟩,⟨⟨(R Z162 u20 20),Z2052,Z3863,(R Z162 u20 20)⟩,⟨(R Z593 u92 92),Z2392,Z4039,(R Z593 u92 92)⟩,⟨Z1106,(R u126 Z2788 126),Z4142,Z1106⟩,⟨Z1584,Z3328,Z1584,Z1584⟩⟩,⟨⟨(R u71 Z321 71),(R Z2168 u122 122),Z3920,(R u71 Z321 71)⟩,⟨(R u71 Z736 71),Z2537,Z4056,(R u71 Z736 71)⟩,⟨Z1202,Z2866,Z4166,Z1202⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3570,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u65 Z428 65),Z2257,Z3955,(R u65 Z428 65)⟩,⟨Z799,(R Z2645 u123 123),Z4075,Z799⟩,⟨Z1378,(R u59 (R u57 Z3010 57) 59),Z1378,Z1378⟩,⟨Z1799,Z3663,Z1799,Z1799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z1839 u44 44),Z3713,(R u65 Z23 65)⟩,⟨(R u26 Z456 26),Z2266,Z3967,(R u26 Z456 26)⟩,⟨Z864,Z2653,Z4088,Z864⟩,⟨(R (R Z1390 u92 92) u123 123),(R u59 (R u57 Z3015 57) 59),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩⟩,⟨⟨(R u65 Z69 65),(R u101 Z1934 101),Z3828,(R u65 Z69 65)⟩,⟨Z540,(R Z2354 u62 62),Z4009,Z540⟩,⟨(R u84 Z1019 84),Z2694,Z4125,(R u84 Z1019 84)⟩,⟨(R u30 (R u26 Z1505 26) 30),(R u128 (R u126 Z3292 126) 128),(R u30 (R u26 Z1505 26) 30),(R u30 (R u26 Z1505 26) 30)⟩⟩,⟨⟨(R u84 Z183 84),(R u121 Z2106 121),Z3880,(R u84 Z183 84)⟩,⟨Z631,Z2435,Z4044,Z631⟩,⟨(R u71 Z1161 71),(R u126 Z2799 126),Z4150,(R u71 Z1161 71)⟩,⟨Z1594,Z3351,Z1594,Z1594⟩⟩,⟨⟨(R u71 Z364 71),Z2211,Z3930,(R u71 Z364 71)⟩,⟨(R u71 Z748 71),(R Z2588 u122 122),Z4061,(R u71 Z748 71)⟩,⟨(R u84 Z1220 84),(R Z2885 u64 64),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1712,Z3618,Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1853,Z3758,(R u65 Z33 65)⟩,⟨Z477,Z2274,Z3973,Z477⟩,⟨(R u84 Z902 84),Z2664,Z4098,(R u84 Z902 84)⟩,⟨(R u26 Z1395 26),(R (R (R Z3102 u92 92) u122 122) u123 123),(R u26 Z1395 26),(R u26 Z1395 26)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u101 (R u71 Z1988 71) 101),Z3832,(R u7 (R u1 Z101 1) 7)⟩,⟨Z563,(R u126 Z2371 126),Z4013,Z563⟩,⟨Z1023,Z2753,Z4132,Z1023⟩,⟨Z1553,(R u128 (R u126 Z3302 126) 128),Z1553,Z1553⟩⟩,⟨⟨Z189,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3896,Z189⟩,⟨Z683,(R (R Z2460 u44 44) u64 64),Z4049,Z683⟩,⟨(R u71 Z1171 71),Z2815,Z4155,(R u71 Z1171 71)⟩,⟨Z1603,Z3390,Z1603,Z1603⟩⟩,⟨⟨(R u71 Z368 71),(R Z2222 u123 123),Z3939,(R u71 Z368 71)⟩,⟨Z768,(R Z2593 u122 122),Z4067,Z768⟩,⟨(R u121 Z1274 121),(R u121 Z2943 121),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1752,Z3652,Z1752,Z1752⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1868,Z3762,(R u1 Z39 1)⟩,⟨(R Z490 u90 90),(R u101 Z2304 101),Z3977,(R Z490 u90 90)⟩,⟨(R u84 Z947 84),(R u84 Z2677 84),Z4109,(R u84 Z947 84)⟩,⟨(R u26 Z1410 26),(R u59 Z3230 59),(R u26 Z1410 26),(R u26 Z1410 26)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z2011,Z3860,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z571 u44 44),Z2382,Z4035,(R Z571 u44 44)⟩,⟨Z1058,Z2766,Z4137,Z1058⟩,⟨Z1580,(R u128 Z3307 128),Z1580,Z1580⟩⟩,⟨⟨Z293,(R Z2164 u122 122),Z3907,Z293⟩,⟨(R Z704 u94 94),(R u121 Z2525 121),Z4053,(R Z704 u94 94)⟩,⟨Z1182,Z2850,Z4161,Z1182⟩,⟨(R u128 Z1641 128),Z3439,(R u128 Z1641 128),(R u128 Z1641 128)⟩⟩,⟨⟨(R u65 Z415 65),Z2253,Z3945,(R u65 Z415 65)⟩,⟨Z778,(R Z2641 u123 123),Z4072,Z778⟩,⟨(R u121 Z1280 121),(R u59 (R u57 Z3001 57) 59),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1763,Z3658,Z1763,Z1763⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z1898 101),Z3780,(R u65 Z64 65)⟩,⟨Z525,Z2329,Z4002,Z525⟩,⟨Z961,(R u84 Z2686 84),Z4114,Z961⟩,⟨(R (R Z1497 u94 94) u125 125),(R u128 Z3246 128),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩⟩,⟨⟨(R Z164 u20 20),Z2058,Z3864,(R Z164 u20 20)⟩,⟨(R Z596 u92 92),Z2408,Z4040,(R Z596 u92 92)⟩,⟨Z1121,(R u126 Z2790 126),Z4143,Z1121⟩,⟨Z1585,Z3331,Z1585,Z1585⟩⟩,⟨⟨(R u71 Z327 71),(R Z2169 u122 122),Z3921,(R u71 Z327 71)⟩,⟨(R u71 Z739 71),Z2541,Z4057,(R u71 Z739 71)⟩,⟨(R u84 Z1209 84),(R Z2880 u64 64),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3589,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R u65 Z430 65),Z2258,Z3957,(R u65 Z430 65)⟩,⟨Z801,(R Z2646 u123 123),Z4076,Z801⟩,⟨Z1379,(R u59 (R u57 Z3011 57) 59),Z1379,Z1379⟩,⟨Z1813,Z3665,Z1813,Z1813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1840 u44 44),Z3715,(R u65 Z26 65)⟩,⟨(R u26 Z459 26),Z2268,Z3968,(R u26 Z459 26)⟩,⟨(R u26 Z882 26),Z2658,Z4090,(R u26 Z882 26)⟩,⟨(R (R Z1391 u92 92) u123 123),Z3052,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩⟩,⟨⟨(R u65 Z70 65),(R u101 Z1937 101),Z3829,(R u65 Z70 65)⟩,⟨Z541,(R u126 Z2361 126),Z4010,Z541⟩,⟨(R (R u84 Z1020 84) u92 92),(R u101 Z2729 101),Z4127,(R (R u84 Z1020 84) u92 92)⟩,⟨(R u30 (R u26 Z1506 26) 30),(R u128 (R u126 Z3293 126) 128),(R u30 (R u26 Z1506 26) 30),(R u30 (R u26 Z1506 26) 30)⟩⟩,⟨⟨(R u84 Z184 84),(R u121 Z2109 121),Z3881,(R u84 Z184 84)⟩,⟨Z635,Z2439,Z4045,Z635⟩,⟨(R u71 Z1163 71),Z2806,Z4152,(R u71 Z1163 71)⟩,⟨Z1595,Z3359,Z1595,Z1595⟩⟩,⟨⟨(R u71 Z365 71),(R Z2217 u123 123),Z3932,(R u71 Z365 71)⟩,⟨(R u71 Z751 71),(R Z2589 u122 122),Z4062,(R u71 Z751 71)⟩,⟨(R u84 Z1225 84),(R u128 Z2887 128),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1723,Z3619,Z1723,Z1723⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1860,Z3759,(R (R u65 Z34 65) u69 69)⟩,⟨Z479,Z2275,Z3974,Z479⟩,⟨(R u84 Z903 84),Z2674,Z4102,(R u84 Z903 84)⟩,⟨(R u26 Z1397 26),(R u128 (R u126 Z3198 126) 128),(R u26 Z1397 26),(R u26 Z1397 26)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u101 (R u71 Z1997 71) 101),Z3854,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z568 u44 44),(R u126 Z2372 126),Z4014,(R Z568 u44 44)⟩,⟨Z1051,Z2754,Z4133,Z1051⟩,⟨Z1560,(R u128 (R u126 Z3303 126) 128),Z1560,Z1560⟩⟩,⟨⟨Z284,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3898,Z284⟩,⟨(R Z699 u94 94),(R (R Z2461 u44 44) u64 64),Z4050,(R Z699 u94 94)⟩,⟨(R u71 Z1172 71),Z2833,Z4157,(R u71 Z1172 71)⟩,⟨Z1604,Z3433,Z1604,Z1604⟩⟩,⟨⟨(R u71 Z369 71),Z2250,Z3941,(R u71 Z369 71)⟩,⟨Z771,Z2594,Z4069,Z771⟩,⟨(R u121 Z1276 121),(R u121 Z2944 121),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1758,Z3653,Z1758,Z1758⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1869,Z3763,(R u1 Z45 1)⟩,⟨Z493,(R u101 Z2311 101),Z3979,Z493⟩,⟨(R u84 Z948 84),(R u84 Z2680 84),Z4110,(R u84 Z948 84)⟩,⟨(R (R Z1473 u25 25) u61 61),Z3231,(R (R Z1473 u25 25) u61 61),(R (R Z1473 u25 25) u61 61)⟩⟩,⟨⟨Z141,Z2025,Z3861,Z141⟩,⟨(R Z572 u44 44),Z2385,Z4037,(R Z572 u44 44)⟩,⟨(R Z1072 u69 69),(R Z2778 u62 62),Z4139,(R Z1072 u69 69)⟩,⟨Z1581,(R u128 Z3315 128),Z1581,Z1581⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z2166 u122 122),Z3908,(R u7 (R Z317 u5 5) 7)⟩,⟨(R u7 Z710 7),(R u121 Z2529 121),Z4054,(R u7 Z710 7)⟩,⟨Z1191,Z2856,Z4162,Z1191⟩,⟨(R u128 Z1642 128),Z3564,(R u128 Z1642 128),(R u128 Z1642 128)⟩⟩,⟨⟨(R u65 Z418 65),Z2255,Z3947,(R u65 Z418 65)⟩,⟨Z790,(R Z2642 u123 123),Z4073,Z790⟩,⟨(R u30 (R u26 Z1305 26) 30),(R u59 (R u57 Z3002 57) 59),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z1765,Z3660,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 (R Z1904 u69 69) 101),Z3782,(R u65 Z65 65)⟩,⟨Z529,Z2330,Z4004,Z529⟩,⟨(R u84 Z1006 84),(R u84 Z2688 84),Z4115,(R u84 Z1006 84)⟩,⟨(R (R Z1498 u94 94) u125 125),(R u128 Z3247 128),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩⟩,⟨⟨Z178,Z2061,Z3866,Z178⟩,⟨(R Z597 u92 92),Z2409,Z4041,(R Z597 u92 92)⟩,⟨(R Z1123 u94 94),(R u126 Z2794 126),Z4144,(R Z1123 u94 94)⟩,⟨Z1590,Z3333,Z1590,Z1590⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z2170,Z3922,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z742 71),(R (R Z2562 u49 49) u58 58),Z4058,(R u71 Z742 71)⟩,⟨(R u84 Z1213 84),(R Z2881 u64 64),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3613,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z440,Z2259,Z3959,Z440⟩,⟨Z803,Z2647,Z4078,Z803⟩,⟨Z1381,(R u59 (R u57 Z3012 57) 59),Z1381,Z1381⟩,⟨Z1814,Z3708,Z1814,Z1814⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p505344 ok505344)
