import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2458821 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138551351017536) (lf 286739) (lf 286739)) (lf 1053944579064430763) (lf 62128917192777) (lf 8523833435)) (node (node (lf 3288604689) (lf 139654083887216) (lf 3288604689) (lf 3288604689)) (lf 3959857203) (lf 69825498701915) (lf 3162383)) (node (lf 837756402579759250) (lf 106115557073053) (lf 9076870068535266394310) (lf 12482723847)) (node (lf 11476967587) (lf 11953832472922519257092) (lf 62129856929895) (lf 105564659515436))) (node (node (node (lf 4630814725) (lf 16107044931) (lf 4630814725) (lf 4630814725)) (lf 8707709976289488486564) (lf 14698602707) (lf 8389607516)) (node (lf 10134659219) (lf 29140480991253) (lf 9371954918371161129118) (lf 3227943)) (node (lf 846763051944411276) (lf 69823350956087) (lf 7449976939) (lf 15301640199)) (node (lf 11611185315) (lf 8486466157489704943750) (lf 140203773452463) (lf 12080144436))) (node (node (node (lf 9740205138888510980100) (lf 14362992726) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12819226795) (lf 1108007568553853078) (lf 140203773386943)) (node (lf 12147925139) (lf 12819292327) (lf 6913024035) (lf 3260747)) (node (lf 14966579355) (lf 105015911309471) (lf 68727060930661) (lf 548888)) (node (lf 8412526040113556504708) (lf 1695949) (lf 8892402629997261095088) (lf 12214460470))) (node (node (node (lf 647185) (lf 131955757547606) (lf 647185) (lf 647185)) (lf 132503030849709) (lf 16846151899) (lf 141303419248833)) (node (lf 18143619768341) (lf 9224227824150620029098) (lf 130307497681093) (lf 3211631)) (node (lf 87046200935750735069642768) (lf 106115691421857) (lf 139104127639725) (lf 105563585773596)) (node (lf 1908903) (lf 15906480325) (lf 1859763) (lf 123157785346106)))) (node (node (node (node (lf 1335429) (lf 647235) (lf 1335429) (lf 1335429)) (lf 59926672416811) (lf 132506252353741) (lf 16980599019)) (node (lf 10805715085) (lf 3691405331) (lf 69825364418591) (lf 3178773)) (node (lf 18143888236565) (lf 139100905971885) (lf 9076870068535266164902) (lf 548871)) (node (lf 15235113123) (lf 13490495621) (lf 69826438291503) (lf 11543371820))) (node (node (node (lf 13221601413) (lf 17046683715) (lf 13221601413) (lf 13221601413)) (lf 3288719403) (lf 1720516) (lf 140754468946156)) (node (lf 12013723795) (lf 29140413874196) (lf 436900847076114464) (lf 3244337)) (node (lf 4228128799) (lf 69823216705583) (lf 15906726115) (lf 16107044871)) (node (lf 125905692565667) (lf 1044949476249747652) (lf 1974385) (lf 13893009460))) (node (node (node (lf 900799099506311300) (lf 15302516836) (lf 900799099506311300) (lf 900799099506311300)) (lf 8781505959783715651750) (lf 712777) (lf 9445881521099197104318)) (node (lf 12147925125) (lf 1581239) (lf 15772475619) (lf 3178845)) (node (lf 1318945) (lf 140200551833775) (lf 68727060930605) (lf 1695768)) (node (lf 10846928735012479320070) (lf 1925327) (lf 1007715) (lf 125356540198966))) (node (node (node (lf 1187975) (lf 126458870415456) (lf 1187975) (lf 1187975)) (lf 12953460909) (lf 1126021967331868826) (lf 1157563658807279808)) (node (lf 1269787) (lf 9224227823600260169882) (lf 1044961022799544484) (lf 3195259)) (node (lf 106113677893777) (lf 9445602264933595480224) (lf 139104396091597) (lf 10469629980)) (node (lf 1044931881714614408) (lf 1695823) (lf 17114783959) (lf 138550948364346)))) (node (node (node (node (lf 1335443) (lf 14362001475) (lf 1335443) (lf 1335443)) (lf 216197523944275980) (lf 132505178546321) (lf 17114816731)) (node (lf 14027071633) (lf 12148170899) (lf 140202833862875) (lf 3244315)) (node (lf 414348759850450956) (lf 9298023808193998979228) (lf 15638257893) (lf 647175)) (node (lf 55528357404707) (lf 15369543813) (lf 132507192090855) (lf 125355869110316))) (node (node (node (lf 73735) (lf 117661166649416) (lf 73735) (lf 73735)) (lf 4228243499) (lf 1605780) (lf 140754468831420)) (node (lf 29138736029715) (lf 12685058197) (lf 1153045214564843680) (lf 3195205)) (node (lf 4228112407) (lf 106115691405495) (lf 15772442795) (lf 17046683655)) (node (lf 15369347237) (lf 647245) (lf 62129789829168) (lf 126455917625396))) (node (node (node (lf 112711552868493) (lf 16107823216) (lf 112711552868493) (lf 112711552868493)) (lf 35737416605713) (lf 794649) (lf 141304359002337)) (node (lf 30238650343447) (lf 279255615845777434) (lf 1876069) (lf 3211615)) (node (lf 18143888220177) (lf 9371806279240076607646) (lf 68726792233005) (lf 15435874328)) (node (lf 15503515811) (lf 1053962173398220994) (lf 2056439) (lf 139650191573046))) (node (node (node (lf 1302663) (lf 126459138850916) (lf 1302663) (lf 1302663)) (lf 132504104607917) (lf 68725987057741) (lf 3227907)) (node (lf 102815008792731) (lf 103916399665325) (lf 60480052543558) (lf 10469212167)) (node (lf 864779649745649808) (lf 811075) (lf 139104127590573) (lf 125354795368476)) (node (lf 129204361732267) (lf 909391) (lf 16577650871) (lf 109964048269376)))) (node (node (node (node (lf 1089541) (lf 15301640259) (lf 1089541) (lf 1089541)) (lf 130304812884139) (lf 12470404365078690807826) (lf 2072701)) (node (lf 1543675923) (lf 12550824099) (lf 140202833862815) (lf 3195173)) (node (lf 86322065875085) (lf 35738356244511) (lf 132506789388489) (lf 14362001415)) (node (lf 55528357404677) (lf 98530627489893313900199942) (lf 132507192058031) (lf 139649520484396))) (node (node (node (lf 1122439) (lf 131954818023496) (lf 1122439) (lf 1122439)) (lf 7449600047) (lf 1108007568553951430) (lf 69827176415294)) (node (lf 29139004465157) (lf 34088551858214) (lf 6913040483) (lf 3342663)) (node (lf 12819112095) (lf 140200686117047) (lf 68727060930667) (lf 12080021528)) (node (lf 99517413499013) (lf 745539) (lf 132507192107217) (lf 102266795671606))) (node (node (node (lf 918820095555379332) (lf 17047347326) (lf 918820095555379332) (lf 918820095555379332)) (lf 11215908654132681342992) (lf 6241869907) (lf 141304358772929)) (node (lf 118209782145171) (lf 105015911276699) (lf 59380406698020) (lf 3178861)) (node (lf 53330676293661) (lf 4362584096) (lf 139104396091627) (lf 94568469331996)) (node (lf 127005875298467) (lf 7315497029) (lf 2056419) (lf 109963645616186))) (node (node (node (lf 927837191354318982) (lf 131956831289446) (lf 927837191354318982) (lf 927837191354318982)) (lf 16174686353) (lf 12839366271999406604316) (lf 3326211)) (node (lf 120409073885339) (lf 139100906021037) (lf 131407277777123) (lf 12080021511)) (node (lf 2885984291) (lf 1859779) (lf 8855504637150434525356) (lf 139648446742556)) (node (lf 102816082649251) (lf 1958095) (lf 8389615723) (lf 123158187999296))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139650862661696) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053944579064422562) (lf 62127843385361) (lf 8523833403)) (node (node (lf 5436088337) (lf 139654889193596) (lf 5436088337) (lf 5436088337)) (lf 3557187619) (lf 69825498701911) (lf 3211535)) (node (lf 981871590655615122) (lf 139101174472877) (lf 9076870068535266394278) (lf 12483354682)) (node (lf 15235063971) (lf 13758963909) (lf 69826572574823) (lf 11543273516))) (node (node (node (lf 10000343173) (lf 16107724912) (lf 10000343173) (lf 10000343173)) (lf 8707709976289488486540) (lf 14430134419) (lf 8389492828)) (node (lf 10403094675) (lf 3557179428) (lf 9371950412022486253726) (lf 3195179)) (node (lf 846764701413179532) (lf 69823350956079) (lf 7315742763) (lf 15301927012)) (node (lf 12148056227) (lf 1646665) (lf 8855513644349823500462) (lf 13087703092))) (node (node (node (lf 9731907717) (lf 15033172047) (lf 9731907717) (lf 9731907717)) (lf 16040452267) (lf 9076798001593970114710) (lf 9445881521099734106334)) (node (lf 99516339626117) (lf 16577454263) (lf 15504023779) (lf 3293515)) (node (lf 12819095703) (lf 140200551866551) (lf 62129722662989) (lf 1597464)) (node (lf 1368103) (lf 1794253) (lf 9445818464107209818288) (lf 13893025846))) (node (node (node (lf 647199) (lf 138552827412566) (lf 647199) (lf 647199)) (lf 12953460911) (lf 14967070875) (lf 1157564759124345024)) (node (lf 2214797335) (lf 9224227824150620029082) (lf 130307497435301) (lf 3244399)) (node (lf 106113677910173) (lf 12953575601) (lf 139104396091621) (lf 10469531676)) (node (lf 1908901) (lf 13758931085) (lf 1728691) (lf 125356808634426)))) (node (node (node (node (lf 1597573) (lf 1695811) (lf 1597573) (lf 1597573)) (lf 59926403964965) (lf 132505178579089) (lf 16980599003)) (node (lf 14026940557) (lf 12282405043) (lf 105784551419033653416149022) (lf 3227925)) (node (lf 18143888187405) (lf 139100905971869) (lf 9076870067985174806694) (lf 1597575)) (node (lf 8338730055520019054755) (lf 125907571875973) (lf 110620845065368920025317422) (lf 13892943916))) (node (node (node (lf 13221666949) (lf 17047249022) (lf 13221666949) (lf 13221666949)) (lf 3288719399) (lf 1720468) (lf 1153060609606910140)) (node (lf 12013756563) (lf 3557064724) (lf 140752589668560) (lf 3326257)) (node (lf 6375612447) (lf 69823216705567) (lf 15906726059) (lf 16107233392)) (node (lf 125906229436579) (lf 936859236700815496) (lf 62129856946225) (lf 117659824472116))) (node (node (node (lf 86321394720901) (lf 15435874383) (lf 86321394720901) (lf 86321394720901)) (lf 1450033) (lf 5839069209) (lf 9445881518900173848766)) (node (lf 810733704834072708) (lf 1581237) (lf 15504007331) (lf 3244381)) (node (lf 35736342749213) (lf 140200551833759) (lf 62129722466349) (lf 14362001432)) (node (lf 10847144907794593103878) (lf 1794243) (lf 1007667) (lf 126456051843126))) (node (node (node (lf 1302673) (lf 131956428636256) (lf 1302673) (lf 1302673)) (lf 11879686289) (lf 68725987057755) (lf 3162371)) (node (lf 32437539397651) (lf 106115557187757) (lf 1062975421309026468) (lf 3219847)) (node (lf 123705863938193) (lf 565315) (lf 139104396091565) (lf 13892812828)) (node (lf 1400875) (lf 663631) (lf 17114783927) (lf 139650460008506)))) (node (node (node (node (lf 1597587) (lf 14362894422) (lf 1597587) (lf 1597587)) (lf 130304007577771) (lf 132506252353681) (lf 17114816699)) (node (lf 14027202705) (lf 12550856883) (lf 123710025195679) (lf 3326235)) (node (lf 88521223397525) (lf 1564735) (lf 132506789404873) (lf 1695751)) (node (lf 55528894275619) (lf 8412634141899923931268) (lf 140203907735787) (lf 126455380754476))) (node (node (node (lf 188423) (lf 123158724870216) (lf 188423) (lf 188423)) (lf 7449468971) (lf 1761367) (lf 2089087)) (node (lf 29139004465171) (lf 12148056213) (lf 1153045214564843680) (lf 3227973)) (node (lf 6375858207) (lf 106115691405487) (lf 9224444023324234498218) (lf 17046757502)) (node (lf 12148056197) (lf 745549) (lf 508967238280806448) (lf 131953475846196))) (node (node (node (lf 95118293049477) (lf 16912449615) (lf 95118293049477) (lf 95118293049477)) (lf 62126769446957) (lf 598041) (lf 141304359002305)) (node (lf 47832447000599) (lf 549473243359494186) (lf 59930162520101) (lf 3277151)) (node (lf 35736342732825) (lf 1581121) (lf 110016382146554406048989228) (lf 16107044888)) (node (lf 12282355879) (lf 6241787981) (lf 2023651) (lf 105565599039546))) (node (node (node (lf 1433735) (lf 131956697071716) (lf 1433735) (lf 1433735)) (lf 132503030833297) (lf 53332555702301) (lf 3252619)) (node (lf 120407194837147) (lf 103916399665309) (lf 60480052543526) (lf 10470088732)) (node (lf 1008911880453079184) (lf 1614019) (lf 130307497500845) (lf 126454307012636)) (node (lf 102815948431523) (lf 1712335) (lf 1144050110474928310) (lf 12885549120)))) (node (node (node (node (lf 2483101701) (lf 15302418532) (lf 2483101701) (lf 2483101701)) (lf 130303739125901) (lf 1761491) (lf 68727732019293)) (node (lf 1812111379) (lf 12550824083) (lf 140202699612375) (lf 3227941)) (node (lf 103914654638229) (lf 69823350956091) (lf 16175145189) (lf 14362402902)) (node (lf 55528894275589) (lf 127008023060679) (lf 140203907735727) (lf 100067638165556))) (node (node (node (lf 1237127) (lf 138551887888456) (lf 1237127) (lf 1237127)) (lf 12819243183) (lf 999917328870719638) (lf 69826371108926)) (node (lf 10182728842672787832836) (lf 34088551858198) (lf 7181475939) (lf 3162443)) (node (lf 14966595743) (lf 140200686117039) (lf 62129722712109) (lf 12214255640)) (node (lf 125906229502117) (lf 876611) (lf 141303419347177) (lf 105565330604086))) (node (node (node (lf 918828891648401540) (lf 123159664394326) (lf 918828891648401540) (lf 918828891648401540)) (lf 11216124826914795126800) (lf 8255152219) (lf 141304224686305)) (node (lf 118209782210711) (lf 105015911211163) (lf 55531914428452) (lf 3244397)) (node (lf 35736342700049) (lf 35738289045536) (lf 132507057873069) (lf 98966515908636)) (node (lf 1368229) (lf 7315628109) (lf 2056403) (lf 12482895930))) (node (node (node (lf 1187857) (lf 138553901154406) (lf 1187857) (lf 1187857)) (lf 132504104607889) (lf 12839492372788972978204) (lf 3350935)) (node (lf 102815008776339) (lf 139100906021021) (lf 131407277777095) (lf 12080701492)) (node (lf 6644080675) (lf 1613893) (lf 9298240007368015970476) (lf 98967589650476)) (node (lf 129204361715875) (lf 1712209) (lf 8389615707) (lf 125357211287616))))) (node (node (node (node (node (lf 1106053) (lf 13422362691) (lf 1106053) (lf 1106053)) (lf 1417261) (lf 62128917192721) (lf 114248139091603012690067514)) (node (lf 5436219409) (lf 3557187603) (lf 69825498701855) (lf 3244303)) (node (lf 981886983952621714) (lf 139101174472861) (lf 8781695141208057757862) (lf 12885426183)) (node (lf 11476983971) (lf 125907840344261) (lf 62129856897071) (lf 13087637548))) (node (node (node (lf 13221568645) (lf 16912449603) (lf 13221568645) (lf 13221568645)) (lf 8707709974640019669132) (lf 14698569875) (lf 139105067180221)) (node (lf 12013707411) (lf 3557179412) (lf 1843297) (lf 3309867)) (node (lf 2214846491) (lf 69823350956063) (lf 7449960491) (lf 15435874311)) (node (lf 15369281699) (lf 114912455614661) (lf 9372026984762365821102) (lf 109963242962996))) (node (node (node (lf 13490004101) (lf 15034081376) (lf 13490004101) (lf 13490004101)) (lf 12819226791) (lf 794711) (lf 9445881521099734106302)) (node (lf 10537312389) (lf 9076653868811560468630) (lf 15772459235) (lf 3342667)) (node (lf 14966579351) (lf 140200551866543) (lf 62129722662957) (lf 13422362648)) (node (lf 56628540137507) (lf 1925325) (lf 9445818464106941382832) (lf 117659958689846))) (node (node (node (lf 647215) (lf 139652339056726) (lf 647215) (lf 647215)) (lf 16174686383) (lf 14698569883) (lf 1157564759124213952)) (node (lf 2214797333) (lf 9224227824150619963546) (lf 1062977070778040516) (lf 3252619)) (node (lf 123705863954589) (lf 17248559295) (lf 132507057823949) (lf 13087506460)) (node (lf 1908913) (lf 15906480269) (lf 1126035161941164210) (lf 126456320278586)))) (node (node (node (node (lf 1204359) (lf 1597519) (lf 1204359) (lf 1204359)) (lf 26941055082509) (lf 132506252353737) (lf 16980598971)) (node (lf 10805715081) (lf 12550840499) (lf 105785658223678075989245982) (lf 3211543)) (node (lf 144131132739452940) (lf 139100905906333) (lf 132506789404901) (lf 13422362631)) (node (lf 1351717) (lf 15369609413) (lf 110621361578709332567638062) (lf 117659287601196))) (node (node (node (lf 13221798021) (lf 13422420040) (lf 13221798021) (lf 13221798021)) (lf 4228259887) (lf 14094467220) (lf 140754468946108)) (node (lf 7748434236364146507923) (lf 103915996995733) (lf 123709957996704) (lf 3350935)) (node (lf 4228112411) (lf 69823216672815) (lf 16846282987) (lf 16912449543)) (node (lf 12148121765) (lf 1044949476249747592) (lf 62129856716849) (lf 123157382692916))) (node (node (node (lf 95118293082253) (lf 15436734566) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622125) (lf 712729) (lf 9408965512754617893054)) (node (lf 1237015) (lf 12886393012) (lf 15772442787) (lf 3277149)) (node (lf 35736342749209) (lf 7084410014100092207262) (lf 68726792429645) (lf 15033171992)) (node (lf 11745419427) (lf 1925315) (lf 811059) (lf 131953610063926))) (node (node (node (lf 1433745) (lf 138553498501216) (lf 1433745) (lf 1433745)) (lf 16174686381) (lf 53332555816989) (lf 3187075)) (node (lf 50031738724379) (lf 106115557187741) (lf 1062977070777794724) (lf 196615)) (node (lf 123708011454621) (lf 581699) (lf 132507057627309) (lf 117658213859356)) (node (lf 10994736874783114616866) (lf 647239) (lf 16577781975) (lf 12885450816)))) (node (node (node (node (lf 1597603) (lf 15033172035) (lf 1597603) (lf 1597603)) (lf 103915460059301) (lf 8265082710607389065360) (lf 16846250171)) (node (lf 7674638256168252833928) (lf 12282388643) (lf 140202833862871) (lf 3178785)) (node (lf 88521223397517) (lf 35738356244535) (lf 16175145191) (lf 1105999)) (node (lf 29140078338053) (lf 1630279) (lf 132507192090799) (lf 131952938975276))) (node (node (node (lf 319495) (lf 125357748158536) (lf 319495) (lf 319495)) (lf 4228243495) (lf 6376054807) (lf 69827176546398)) (node (lf 29139004497941) (lf 846776247694688404) (lf 140752589553824) (lf 3211591)) (node (lf 10805829787) (lf 106115691405471) (lf 1941613) (lf 10469212184)) (node (lf 15369412773) (lf 745551) (lf 62129789599792) (lf 138550545711156))) (node (node (node (lf 112711552835717) (lf 16913129596) (lf 112711552835717) (lf 112711552835717)) (lf 62125695672337) (lf 1794139) (lf 141304358904033)) (node (lf 47832446984211) (lf 549473243359494170) (lf 59930162274341) (lf 3318163)) (node (lf 53328528777241) (lf 35738356162593) (lf 110016824868412175078228012) (lf 16912449560)) (node (lf 15503581351) (lf 7315529805) (lf 2023635) (lf 12482797626))) (node (node (node (lf 1695903) (lf 138553766936676) (lf 1695903) (lf 1695903)) (lf 12953460881) (lf 68725987057693) (lf 3285391)) (node (lf 102814874558611) (lf 139100906021045) (lf 56631426072614) (lf 11543085063)) (node (lf 1335331) (lf 1630403) (lf 139104127393965) (lf 131951865233436)) (node (lf 129204227498147) (lf 1695943) (lf 2056315) (lf 13893107776)))) (node (node (node (node (lf 2483200005) (lf 15435874371) (lf 2483200005) (lf 2483200005)) (lf 130303739076749) (lf 1794259) (lf 68727664902236)) (node (lf 3422724115) (lf 6863008549520194945170) (lf 140202699579551) (lf 3309861)) (node (lf 846764701413228692) (lf 35738356211759) (lf 15638241481) (lf 15033171975)) (node (lf 10773132750418740527108) (lf 7896134315035445444742) (lf 140203773485287) (lf 102266661453876))) (node (node (node (lf 1630343) (lf 139651399532616) (lf 1630343) (lf 1630343)) (lf 16040468655) (lf 1108007568553951382) (lf 141304358953151)) (node (lf 99516339626131) (lf 30239925518358) (lf 6778806307) (lf 3195211)) (node (lf 10671579287) (lf 140200686117023) (lf 68726792478821) (lf 12482723864)) (node (lf 125905692565637) (lf 876635) (lf 9445818464107210014928) (lf 13087719478))) (node (node (node (lf 253969) (lf 125358687682646) (lf 253969) (lf 253969)) (lf 11879702701) (lf 6241869851) (lf 141304224686273)) (node (lf 819742003734659206) (lf 138001528610971) (lf 486444291670442020) (lf 3309933)) (node (lf 53330676293657) (lf 4362469408) (lf 139104127639781) (lf 100066027552796)) (node (lf 1450151) (lf 14027432133) (lf 2056371) (lf 13893058618))) (node (node (node (lf 3288473613) (lf 139653412798566) (lf 3288473613) (lf 3288473613)) (lf 1466419) (lf 12839492374438441746460) (lf 3178761)) (node (lf 120409073901723) (lf 106115557138605) (lf 131407143526567) (lf 12214255623)) (node (lf 2886000675) (lf 55530505183301) (lf 9298226494919463764140) (lf 100067101294636)) (node (lf 129205167022243) (lf 62127843418185) (lf 8389615675) (lf 126456722931776))))) (node (node (node (node (node (lf 1204357) (lf 13423370312) (lf 1204357) (lf 1204357)) (lf 26941055131685) (lf 123709085556937) (lf 17114833147)) (node (lf 9731940489) (lf 3959873587) (lf 69825364451415) (lf 3326223)) (node (lf 1286173) (lf 103915996946589) (lf 9076843046387410583718) (lf 12886007872)) (node (lf 12013887651) (lf 15369576645) (lf 69826572574767) (lf 109962706092076))) (node (node (node (lf 10000375941) (lf 16913031292) (lf 10000375941) (lf 10000375941)) (lf 8707709976289488437388) (lf 14161584277) (lf 141304224653501)) (node (lf 10403111059) (lf 29140413874196) (lf 53332555735073) (lf 3178801)) (node (lf 2214846487) (lf 69823216705591) (lf 16040960235) (lf 15436144742)) (node (lf 99517413499043) (lf 128106595147973) (lf 9372022478413690945710) (lf 12080242740))) (node (node (node (lf 13490069641) (lf 15301640271) (lf 13490069641) (lf 13490069641)) (lf 16040583343) (lf 6510272537) (lf 9445881521099733975230)) (node (lf 12147990677) (lf 1499317) (lf 15369789603) (lf 3195219)) (node (lf 14966841503) (lf 140200551866527) (lf 68727060930637) (lf 647192)) (node (lf 56628540203047) (lf 1794255) (lf 9445818463007429755056) (lf 123157516910646))) (node (node (node (lf 9961593105864873607174) (lf 125359358771296) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132504104607919) (lf 16846119067) (lf 1157564758318907584)) (node (lf 144128933447761928) (lf 9224218816401005428890) (lf 1062977070778040484) (lf 3187075)) (node (lf 123708011454623) (lf 12953559201) (lf 132507057823917) (lf 109961632350236)) (node (lf 1908873) (lf 1062963875027648652) (lf 17114783975) (lf 131953878499386)))) (node (node (node (node (lf 1335431) (lf 1695939) (lf 1335431) (lf 1335431)) (lf 59926672416805) (lf 123709085524113) (lf 17114816747)) (node (lf 11879587985) (lf 12148170915) (lf 123710025195735) (lf 3195163)) (node (lf 414348759850500108) (lf 7084401006900703232156) (lf 128108608659657) (lf 13422878792)) (node (lf 29140078338083) (lf 13758931077) (lf 110621361574202983892762670) (lf 123156845821996))) (node (node (node (lf 7231862348606289805445) (lf 13893173320) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449485359) (lf 14094467220) (lf 139105000063164)) (node (lf 1220629) (lf 12685058213) (lf 140752589668512) (lf 3178821)) (node (lf 6375596059) (lf 69823216672799) (lf 16040943787) (lf 16912539772)) (node (lf 11611185285) (lf 1044949476249731208) (lf 62129789829200) (lf 125356405981236))) (node (node (node (lf 112710479126669) (lf 16107044943) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446959) (lf 794697) (lf 141304359002353)) (node (lf 30238247673875) (lf 1531963) (lf 8634112179769926238370) (lf 3293533)) (node (lf 53330676293663) (lf 9371810785588483047582) (lf 68726792429613) (lf 15301640216)) (node (lf 12282290339) (lf 1925339) (lf 67076786634802) (lf 138550679928886))) (node (node (node (lf 1695889) (lf 139653010145376) (lf 1695889) (lf 1695889)) (lf 106114751766673) (lf 68725718605853) (lf 3195139)) (node (lf 10404369013426501148690) (lf 139101174472891) (lf 1892455) (lf 1105944)) (node (lf 123708011454609) (lf 680003) (lf 139104127590605) (lf 123155772080156)) (node (lf 102816082665643) (lf 778319) (lf 16577781943) (lf 13087801408)))) (node (node (node (node (lf 873787397950718084) (lf 15033983072) (lf 873787397950718084) (lf 873787397950718084)) (lf 130303739125925) (lf 8855378520966094717072) (lf 16846119099)) (node (lf 1204243) (lf 12282388627) (lf 123710025162911) (lf 3178789)) (node (lf 103914654638235) (lf 35738356244527) (lf 15638257865) (lf 1695879)) (node (lf 55528894341157) (lf 56630687899719) (lf 140203907735783) (lf 138550008840236))) (node (node (node (lf 581639) (lf 126457259802696) (lf 581639) (lf 581639)) (lf 7449468967) (lf 47834326425623) (lf 69827176546366)) (node (lf 29138736029701) (lf 1499191) (lf 1859683) (lf 3227975)) (node (lf 10805829783) (lf 140200686117051) (lf 62129722712165) (lf 11543085080)) (node (lf 15369281669) (lf 876623) (lf 62129655382064) (lf 139650057355316))) (node (node (node (lf 112711552966797) (lf 17046683727) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446929) (lf 6376104027) (lf 141304358904001)) (node (lf 84023517546408279781031942) (lf 549471593488007194) (lf 59380406698052) (lf 3342687)) (node (lf 35736342732817) (lf 4362584112) (lf 132507057873125) (lf 17046683672)) (node (lf 15503646887) (lf 6241755205) (lf 2023603) (lf 13087752250))) (node (node (node (lf 1695919) (lf 139653278580836) (lf 1695919) (lf 1695919)) (lf 16174817457) (lf 68725718491165) (lf 3293443)) (node (lf 120407060603027) (lf 103916399599773) (lf 60480052314150) (lf 11543830572)) (node (lf 2617548835) (lf 1728707) (lf 9298240007368016167116) (lf 138548935098396)) (node (lf 129205167038635) (lf 1827023) (lf 8523849851) (lf 117660629778496)))) (node (node (node (node (lf 4630683653) (lf 15436636262) (lf 4630683653) (lf 4630683653)) (lf 6936768500368374268044) (lf 1728659) (lf 8389607532)) (node (lf 5570207763) (lf 1482805) (lf 8265145767599913156766) (lf 3211559)) (node (lf 846764701413228684) (lf 35738356211743) (lf 16175145161) (lf 15033491552)) (node (lf 10773348923200854310916) (lf 8486430125394151096454) (lf 140203773485231) (lf 105565196386356))) (node (node (node (lf 1122313) (lf 14362001487) (lf 1122313) (lf 1122313)) (lf 11745452199) (lf 1108003719927611542) (lf 141304358756543)) (node (lf 10537312403) (lf 34088551759894) (lf 7181492323) (lf 3244363)) (node (lf 12819095707) (lf 105015911309487) (lf 68726792478765) (lf 12885426200)) (node (lf 125906229436549) (lf 12175328519692063703106) (lf 9445818464107210014896) (lf 109963377180726))) (node (node (node (lf 385041) (lf 126458199326806) (lf 385041) (lf 385041)) (lf 106114751783085) (lf 14967070931) (lf 141304224555201)) (node (lf 963870386419851398) (lf 7010609527555859234970) (lf 59380406452260) (lf 3162479)) (node (lf 53330676293649) (lf 12953575613) (lf 130307900350637) (lf 102265050841116)) (node (lf 1368201) (lf 15906513101) (lf 1859795) (lf 117660227125306))) (node (node (node (lf 3288473609) (lf 138554572243056) (lf 3288473609) (lf 3288473609)) (lf 3691421747) (lf 1826911) (lf 3211529)) (node (lf 120409073868947) (lf 139101174472885) (lf 131407143297191) (lf 12214919222)) (node (lf 11208532131) (lf 55530236715013) (lf 1957999) (lf 102266124582956)) (node (lf 1053937981860438178) (lf 62128917192781) (lf 8523833451) (lf 131954281152576))))))
set_option maxRecDepth 524288 in
private def p2458821 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16322c5c3f10b15163e1f8858e891b0fbc246448b87de122a1c0c36b070101060188040873300dc1cc40d78066035a506c3431419012601c8048882f0fcc20b441587e6105206ec03b01b9037e01d80de8b470fe42d144a187ee12821c9c373072516961fc85a4914b0de445244cf86f2133a251c3f70945127e1fb849e87430dd41d0439d86ea0e722d3c3f90b4d0e7e1ba839e9397090c4e540a78076029a504c3f707e6282250dc40f00f128662c18a17897213ca50ac6591427125425749478bda0e6c280468d8006251c3464a118afe1932507c65713c128362f586130c99282e0ea82488cdf19bc0014a09895a2112471c08f11c524661358918940f131c0c54a058bb2140a501c5cd09b119ae001819f0cd61b9c34b4a018b9a0a9a4ffc495081a12aa130c27304c201e24fec1f305c127ee30a82e093f307d40c549f784d601e235ec3bf0b161af437586e08e071f7438149f5852627ce30a81f705c127be2b384ec93bf0bb44f789de8913146c2e344878912121c46249f18a6a170a4f7c613066e0bb41338657129e03c416f82e30bae0a644e5864493db195c2cb85be8d2b1a5403349eb8bd2193234ac6810dce1a524f4c567036213b24f3c06d00d60d424f2c59d0c8911061fb83f3096510ee21d85d508811a66375869885cb14d411342df85ca177416f49e38ada170a4f0c2eb13bf0cdc1b449dd8a26165c2e249db8bee18824ecc31305c122f62bf88bc93af176c321427585921cfa131c27504c527561a4834b00f1192e0cb874e8c93192c2e8864893a70fe41f985c493a3153c2a48872939f10042db47038e0601e24e6c0cd08fe10f24e5c52f03fd27260db84e6938f06840f9821e938b07cc0c549c381ea04724e0c5f70c7126fe373866b00051ace37286b2937b0c4c15c49bb8ba226e62b48628936f17f44dac4750c411b1636283be936711343ab49b1889a21924d7c5270b8926b614682f1056926ae29a862e935309fc15e49a7862a09ba4d2c0b50549268e21685e3056926862ef850a933f178c216499d84fe0a8a068c0d1019e19ca137c0d30575097e137825f00f11a9e12c86a700cd266e2a0861e932f181c4cb49138c0e244c41ec83d08a61d5a4ccc3e10851265e229891310791a0e3418066932b11443ab4993897213c24c8c5db085505060a08104931f15d44c1498d8a1a139a35fc6bf077d262e0a983589313144427349878a36139a489c607105621644c089128d9b0e3427546c18d9a19d61df86750d8126160e184f49307015c11349818bb625424bfc5d90c510e2e1c584e892fb0be40fb822492bb130c288895c92f7130c2f6839b0a1e141a4bcc549113125de0198035057925d626c85c90c3d25ce04780788d13000c05d866b0dce1a224b8c38d085125be20e842e92db0bfc316496b89860e1c28784e892d306dc1c884e892cf1d9c229873492cb113439a496386420d5a4b0c41d0851257e1c383a892bb0694273426584ca01e24adc41b111125662ab8957898a13924aac59703ae140a47dc60711f5254e28f85c692a30e0c214494f84f6099c03c46bb882201e2336c66d0d760efa4a6c4510e69252e14082a2929312e426c49478dd619ba4a2c257080a16da4a1c3a10a2e0e724a0c2e308c6193249fc5f70c3d24f609f81009277149c2d2824704860b8249cc60305a524de2e58638926b166c13285c492670c9c15d49318b9618821a0c92700f203c41a082e2924f07bc493492f870e1392496c5830b5d24ae26384e692531af41df4927867e0b82492c345068e01e2491c7fb0ac61ffa490c4950bd2191a48fc1f305cd247620d842a866b0ccc19a491b826a242e17182e70272242a48cc25d00f1245e2ef842a922b101c25a49138c12182c1e84911860a18b2477c76f0eee1de432888ee921f0cec19e8078921b07cc110490b848201e2484c4c309c9241e0d382b4920b15c427349038a6a1702480c56309cd23fe25584b5027605c247ec3e10c5123ee2cb864491f317c421e48f7873617b421f48f58bee23ce2a7861e91e317f431048ef8c0e18b2476c38709d123ae13f82a691d312e426d48e7867217ac32248e5843e08841f28058866b0cd403c48e3847604e403c426384c601e2470c41d0855237e33084b491bb17a421e48db8c0e18a246cc39b0a0d1a3e077868d0dd61a3a351c6eb0d45235e249846891ab10341d648d3881a12d23ebc7d70e06005a468c6510ff1233e1658738919b09dc2e248cb899a1792464c1410205231e1938638918b019c1df86830dd61af2461c41b087d230626185110a05029e09e80a701b922fe2c185b0917b11fc31a48bb883610f245cc41d0bc922de20d8438916b14d430f48b3818e0ad2418c745089a20c2343c04d044d19ee033867b0d0d22c60cb82a2915f159c0dd84e6915b159c27348ab82ba0d62454c2810549229e11382230302080a452c183099d19ce00180670cde1bac3414671800619cc33848a384fe0a92450c5630c51227e19c8343061d227600183bf0ce21b9435f489b882609e42e24679800619ec33c48998bfa187a44bc06704b61a9e34086e70d4d225617b82db0445224e0b5816500f12246180816d06d10f361e68016911f071c2c284f2911b2234222844f1061223642d84491065222e22284510e9522261c38428910f0c54442c25306ad) (q (ReplayFast.packedGroup 6 0x28fc4628b238bf2187a590c4011259080e0d78053044e087c2958202963f160c4c94b1d815e10aa58dc37b09ad2c6621f8439028a2c5e05080dc962729ac2e484f08bff17fc5894a898646093c1ad45378a6e2a2258ac41b085112162c18a6b0c7617fc2424b138c022312588c0cd08752c3e26485e4961b180431a4a5d880a297211ec5c70b7a08f42d34b0b8a8a16c236bc6d70efd2c263ee86310ab215a458187d6960f065c1554b058276128a581c60b0c592c06261850695ff033423f8a1c95fb178c2154afb92262282480c51b12012be63dc85fd0f9d2bde18f8af1829e0d6211fc23f15e12bd60cd82a693fb0a644fe4af3853603d41714af1830a07fa132c27904c92bbe13f832105752bb61cc86b70d7d2bae09b80dc95d310341d74ae788562b960158392943712bc25a849914352b8e0fe818a95c30a5414b837293c709cc20589e295bf0e1c56d84e895bb125445b4adb8bbe10b256cc59f0c8922be26388ae95af06fc36a4ad581b2108c47b40bd860e02f415a4ad3884a0a442f24ad18afe18d2092c31906b2049416a4acf845e1af2566c4bb09ad2b2e1f883ed096e130c278884a8d471a8c34146dd864e18da1dfc553077e1b72564c73110522312563c15b06b92b1643988670caa21da360c6c108f12b0e04185b695830fac1f885ae957f211c40c872111892af60ad86769577131c2754ab9829a0d6255bc855002a002c009876494a7182c30487490016294a55ac6090c16294252fcab114bd2ace2b58575155d2ac62b1856f155f214400a800b0026005a52fc873109215a400a800b14bd2ab63ba85630ee12aae3bd85750ac22962529c7490c12182c5294aa985020b52553c15906b12a9617f830b0ec12a8e329865f10dd2346468880295432a7c440865b10dd2a7e328864f10d52a76184830b0eb12a6e1bb83790bc92a66337869e952f197c32e886a952b053418c83589527210c32d884e952315c43174a8f8da2122a346c68d01ad2a361f883ef0c690dbe1b783710b9d161e30183290b0e18da545c57f0a052a262a186be950f0c6c31c4a85863629ba541c5830c692a061c2850f09c929fe25b84d894fb18242ae862e94f70c6c4c54a518fea2942527c00b149d29e619183250ced29de2b7855d14b31ea452c4a758a4e168a539c15d02a61dba538c7c3002a002c009870694df180c5354a6d86360d5a535c5830c6d1f5e00587d694d30c0c36b4a67827e051c2344a658606298e2b58630890b120424288c4934326842214a618f161e542b48a578016295a52fc0130dc9296600a801300161bca528c0150026002c37b46d78fba2942349c6930dad294652c8a5094bb0ffc4624a5b88fe0e5421d46a580061a940f64a598c5a18c4304860b0aea002a52bc013002a1b5252ac5df0871294e00a80130e85294631686310c12182c2ba87d7802a004c3eb4a4f802a004c3734a4d8da6122a525c2530b6d292629a84d8948f179c2ce8500948b0bdc026821e9487219c0c98a41902a210c38e8672947f093c29c88c48d0f0bdc3434a3d8bee27041ac83570c4204ac22b848b010219ec36b4a3b83e627ec00a4a3984e219841b449f3853627cc0094a37908a11443a44a27944e211251ac82f089e2112519c743089a1baa518c7c7145f114439d4a2d8e3e11443a14a2b9116216c226874c9453185c2344a27888a2102512c7bf08a61cea418c8310892114c3a54a2394421d3422988329443114450fc44f0e89287621d843d0bda0e7a507c4c50bc9277e14d82990795250e14182850ce124a61f0842e9237185c40782e291af0a4c1a1882b8c260b82413c41d0c2e03f446b4823866a01e407882de903f188c30f846f08ee17e435f481b85320b9a40bc5db0859204e13f82ba8a1309fc15c45058a0a174c284480f81fe0f2a406c5e30532201e1b9842e8fdf07bc0f986c700f11ef64df86710d2e1afc2a6819e8f47195c4ef434185ee0d023c2c0711235005e39580168e3f1c7c3f747658e5e1ef23a1c6ef0e851c1e37f87a28def1c1c3c246f38df61d92375c71b0dd51ba639386e88dcf1bcc37346e58e461b9236fc7330dbd1b5637b86d48d9f1c3c36747158c162872385c3f512850f4638b83d08d5b1c543564375807a0dd21d0c3f507410e761fa839c873f0fd41cf46c78e2e1b1a1ccc3ed06da0e621e8c70b07a1005600a83d08017002c1e8401380260f4200bc823002d1fbe40b80168f7b209c00b47438e86005a3d1c7bd002d1e163f780168ecb1e8c00b46eb9026005a374c81f002d1b9e3b280168dcb206c00b46df9056005a36ac785002d1b3e40380168d8f203c00b46ad901a005a1e5c3cb002d0dd61ba801686ef0ddc00b437386e6005a1bcc379002d1aae35686aa8d271ab434943bf8daa0efa001c6d500051b0e36a86ce8d431b94350469b8dca1a6a345c6e50d151ade37286b68c0b1bac30244198dd61062358c6eb125119be375866e8d0b1bac35840678dce019a340c6e70dbd1816374860488331b1c20c43bf8d860efa033c68100cd19de3428066800719dc00149df941e277a068c03301a10d0614983408d7b0fc435e493b87f224ea4a0c6171281246e03a891a941f09c45074a1d883a11a24bec56112f9250e1ba8942924f0a4c4934933850e24ca0e4c0350391072e01a81ca88330dbc20c458d87e2) (ReplayFast.packedGroup 6 0x1bfc105805700a6046408e880d009d046602980bf02321c1c0f982de8417048c06280bf138e1c1a0efc185009609c437f87c3066a013408f889501f215b42ad8a70830b061408e804b0f722994165879b15f2077c51c8a3083bf03a4140831305a906163dc82cb10461e6a025c2670096048c04588df1461021e14082d70546082c30f404f81f229c430a8bec80970b2c5f7879b0f461df4133827b06d2279c025811f01460b6c16c804f082628c2027c79b015e09ec04a8b0700461f2438384c7034a077c0c5404b8f361e8c133827b06d2279c3be80af0dfe013c0258119010e022c58387c90912155c538891b0c2e277c3838ba105ce061428d81e897e307f440d47a3815e1bfc3e187a311521ee2133cbf104ce1ee45fc8823815e22a2133cbf90efa1bfc3e1833517f61f241338bef06d1099e4a7826701e2208c08f802700b60f141f183e503fe131c0c084ea97f702bc5838bf097f3048c5fc83e308612fe6091805b005210c25fbc27706d12fd6029822697e718e411c863497e30b2c3cd4bef8cc228c25f6caf305c207f4383481b8c2a206a5f5c55709cd2fa60f7821e97cf185c07c82e293f714ac4fd4be582d2012c0914be38a9a1a56238862282c31a540b049c58532132c0d089c49517070c5454be18ada156c55b4bdf81f204825eec1f70ab616442994bdb81f228a25dec9130c51120e1b684829237003448d4a81899a2a025d7c6130c1e18443eb4b9387ea0fe42824b2584ae2c92552c5ed175d0aa655282a894bb0dac5de4a1b87d62972243c3ef090d11062208a1a89070fbc24143798bbe0de2348c36b0d21080e00482029593215c564482385da208a51dc29914752dae2888b92930715b44c14b6185022692406c29b1019246e30b891a95c717a45b0498d89862632540c29915c502f614880bc94c3130c540478595622982035c06b0f092ace2898b6a956315845594aa38aba2ac2468caa311a1299632e8a64948f13245234a578f16295a3ebc7dd0fad2e0630a8b808e1700f438543a1807a0e821cfc03d073d2f6617b8123023a014c07a86de97af0d5c1ae831702be19da5e7c85900162f3a5eac1f705cd2f4e1c3842c97a32c6c2144bcf90b2005400986de97430ccc173818103fd246e07f829b0022001c1e7891b17420b9a5e6c5d309cd2bb60eb85ef1601108e06c84230879120e241848115d92f2e28b8502979314742724957870e14744ab4b018a222c021cec03d07390de6214842b005602841bc4bc7860a18c25e2c1970a8a25225e1c4cb03a2140a5e0c2f701ea04825dfc7d516792ef61be837f11392eee30983430c890aa63cf87610552065c18687809773068c0d98376976f0e444b480c515b52ed620f80a1085d2ece0c786709763152449f4baf8736251c45e84388b130c8c2c48636975b068c0d986de97571fdc129878c97531ff41298792974f1aac3624ba5864e29ba5d1c42b085203041b94ba1848207fa5cfc59b0c892e761fc83f70c852e6e29385a69733057c1aa82d302f208a43394b97892218443234b95852a0dd24dac5f713692e4e26181b7034a0dd42834a4f8ed6293a5c8c65d119925ce09a89729703183430b8ab696ff0904122818a93af0fd41fb83f90bd2275c221429d802a0a725bcc425014611a2598c0130016032a14ec01300160f4414e8a9a93470e244d147db860e22ca3eac5f90a7a187a098c13116f51c060578b868cff179c33f41318e021f543ed81310fd22ddc0c9819b16620a940598671103e153429e86bf168311bc5a04b318b9624c44a18b3096ef0aac15180b30172172c14189310ce22cc630f846f08ee2cc25a2c1970a9e0a8c534c5cb0c3d04c609887d30cbe1cf405a8a69168a0aaa500c42908560dec0578a0109b52d9622287de8d2326fc35783808cff168419d864482631cf405a82a516ee04c43f2815306b20d741258313016a2d9428b818d04fa09fc3dc81d70bde0b140f480cd007e039a098cb770336064c5b283a316f21c043ea87db16fe1cf405a8153054a0d74142894316fa19bc348867f1702010459a813101cd2dfe5bf8356971f11443f04b8d889a1f7a5c5c32113812e262f688b696ef2ddc1554b8786f610c2595cb2b08552e163508676970702cc3384b8180ba055c03e810d022211740774b7f86b2052c0ab8b7d0cee19c44a18b7296fb08bc11584f296f72d8c3f048fb8c9e179c47d4b798b9a0a945bbc0b50e792dd60c9819b128619bc5b9c0b305492dc615185cd09b52dbe0c9867096db065c12d4b6982d22da25b5c5910992251a4c1c26d13052da60b180788d7727745af86ba96cf0b2c3ce4b399672187a5b2c7d908a61cf25b1c4510e792d8624a86550c852d7e2cb85e70c86051c3224b5d8a3e17125adc17705452d662fc853f0c3d2d5e0ae835c96ab150449f4b5384fe09ba5a8c06d00912d3e23888c4947f095c2a38a3e969b115c3604b4b892a10e421d85db084603740a186469693031c2154b47880623125a2c1970efd2d0e2358b418bf6188259fc4710a8e188a59ec6210c3e0f6c23586be96770d5c1ae8af7063a057c4624b398b92135a59bc2ab054602dc4a14b358d0619dc337894301620a92599ca0305452cc629e86be965f0e1c4b58431165b0634595c0af05552ca6191832511892c9e1bd842e964714e45914b25849e))) (q (ReplayFast.packedGroup 6 0xc4c18b869906ba28fc3348648947f05241f983f709591a66003854910161c4c1f48257147e1a0c22c86990b9e13040cf4bff8f5203843ee82810bfa001c092880b0e260fa416a835708ba28fa5fec0e10fba17f451bc99b000d12ce07087dd000e2a1442c40e18f52038442c8bff06420c943e1885917fa213449f8859096617dc003880b0e260fa4541835d0c42115c51f44b386a605242598a3697ff1ea407088590bee001c535884d17fa1f0c49f85090a82070c506884897fb001c1fa81d70bde2c045fdcb55109128362888b928967186400385a907e60fdc33184b281c3001c1fc83f7141a1f0c070824f04ae09fc405871307d22674451801d17f20c7c51d85e910822fec15e8177166a1d225fdc7c301a61d225fcc01d10161c4c1f483591026142404c81270ce705dc33940e186ae0d7418e831f133a1d24451801d04fe202c38983e902b6038459a817705792fd6061805302412fbe2a38bed88ee188a5d7c2310d492e862a4861e93430fd41fb83f9134124661fb83f906260c9c48c8858969f084c170426784ce0aaa52ac3f707f2181c2f5864c944f289c2f48ba0837f06ac0df89bd883e0dda428c1b51201001e51b874907f20fcc003885114aa16f42e0824b0cc21fd44de87c3169e0d5a5d0c3f507ee22dc5134a3b87ee0f041fc8a3a972306b44d64b83862a2a9a5a7c3f707f20c4c19088590caa19225a5c1bb135929565a788509473295428549d9835e2fd24e9c1af004e089a16cc28705b126f61fa83f7089a2e423ebc8410bd22d2a103c3f707f22e820c0c44d0e91001e42882070ace21241e38ab117c2060429a8007147221344e987c3137a12e4405871307d20f1c1e483c113b21ea44a4861f0326066c2fe85fb0bf21f5c45184d70c460bdc1eb8a4f14e32e0c35f49d985e229c24dec9d30f86159c4248a39109a12e4102853510160fa41e383c90782252430f85cb0bea17f42fd85f90fae135c311802107ae19b435f869713b21ea40ce828d038a26f417049d980420dec40587130326228c33880af0132204c4cf89d893a714d430f83c707920fdc1e083f90bfa17dc3eb8a0d10b1001e428800713a52e8619c8648972321044e2c5f1116d001e4288207078e2ac45f08181138a1ea41368535000e29c644c87dc800f06b41e3807500de0bc45c888e5000e040c1658a7097230a340d687da94e30bc4146807700ea0b9c16f8613058e0d3a4e2c1c310a2081c2b38849078e2ac45f08535138a202c38983e9078e0f241fb83c107f21954422861f0c461f542e585fd0bf611c415182a50fae1b140c9819b141a19e43e185bb81320af2103c851040e16ec42a865b146d16ee2dd83c9078218642be89e707ea0fcc4af4207840e21444e9c1e103ba274a10cc27f06420ae2103c78b10a2081c10c4a3b86260c545d7864c84330f241e0857d10aa28ec3fa851b0a6a29c44e9824b043129c642a8535146e19544e24a3b8a6a29c432b89c484330fdc1fc8357127e0c4c3248858840f214451c884d030214d41e383c914be08643ee8a3b0fea2e843e18b910f860c5414385350c9e081a5d0c7dd17420b1c4a587a89743065c16387a897231f743fa807700ea0fdc1fc82b7050e0c541a68649040f216430182d306ae081c4a44a3b9472213429a89d713ed086629a8a3b13ae1ea41658218947714d417a87a913af065c4a442198c1a12e410c87a9051a0b8403b8075058e18b4327834e8433065c26c41878c660d3a0c0c851078e01dc1e4821915621e1452f820103fe08fc0c381811476275c5a7c51f13cf20bc229874893af0fcc1fc8b910022183429a807700ea25240cb87a905ea0ad4163874901ba279c171834f0c9e275c51ac44d1081279e1e38075018e040a10cc53510a201dc1e483f707820fe442a89e704321e2c0ff857d0302062451a87f5169e1f0c50689c4969f146c405871307d20fcc1fc8ba10496093412885c5127e188c30f8b5910b217ec32a884515ee2d3a5d0c96310b2184c5d0831306ad2e861fb83f90c92193432a85e9144d28d651a8a718a3609dc4e94a358b7619844768a34843329c44288567109212e442a8219042e279c0f985350d8e2e843d446c7851a1b1a5d0c4d70c3e0dec2e58b9d854a02bc21846c7856a030406486c697130a2406782bc95f3075c5c94a71909a0fd41fb8749089a2e244204a45823e048c07a80c30d8d26862f689a093cf279c42a4a3b909a28e628a8b9293ef0b2c3d449e78fba27362fe88b4938b24fc42c491f866e2466329864891c7197c51b48df8ca62e7244ac4010b5d20ae4e68638843b07444e241df83e6003c00481df05ee087451d82df00ae03c40078919138d206e111821f0a6a063426c47a38c1a18b2366c1a90ae61b3210ec00f043a1e8c471823b103604fc4fb481b85ee047a199c55f066508760f9800f0012077c17b829900ae013400a8335124a133440d8615027e0d041a78b7f048e087429947a383e6003c00481df05ee0a640d089c7148a015c00a84cd10362dfc09f80788aaf15d42b080148913069c3ed43338ae6005216dc0b50555016e08e81210112016a16cc327057109ee49882a484cf02e44a1420b861a15c4305862e83bf0bdc07c861713be247a0c2c3371055046619982de809f17141ef85be8097012c0b68a308097012c138818503be) (q (ReplayFast.packedGroup 6 0xa4c16249a183ae2684580421b86f6086a4f5c37b12dd279e49284e891b304740908137011205ca03bc07711b1275620d895093430a5c5ca49738016004c00a86ea92bf004c00580150e3d253e2288868924b0e441c6891f87a22466009801506e5243e009801500161ba2485c56f11b5238e329891091bf131c2f248ad871a15cc27648938ca2181c24a841b123a23741a8862d095e028408d80ca90b3194432a887e90ab0284065484d871210c2424c6131081211600a86ce90830a4c2f2482f871a10ba405c389018a10c23fac30d15211fbe01d803d087d1f761f484408faf244c31647c3898606c427447a984a62d5a3c5c5970a051dae18989208e9320dc225885e8e2f0a6c38f42638362130c4564007800e098a2abc0070aad0cce003833283bf001c0ef4713800e25ca363c00716610a76003829c8d77001c35d4685800e2da2132c00704c9002e003800a8027001c00945d1800e27ca12fc00704bd005600380148967001c4ea4443800e24921fcc007121d0986003826087ef001c4a743f5800e242a1a0c00706810cd6003833480f3001c03c43e9800e224a1e4c561179d0f1e062838f08610f060c987bc804b06bc0f48025004610c21bcc2fb0f450d46214802b085508fe214842b11fa2b9210dc9ab09ad086623085e48227132430a8bdc81c30e1c21840dd90ba15c43c640a986360d6203bc4cb0bbe23dc03ac03b06f101be17c862e800f01dc03a80a90fea03743d482c70f86044c1a6806f10aa1f7414383150e9209bc003884110b2244c1a84007862a0a1c15c81c3057603340038a85109a26840704113858e01bc42a83c700ee01d41e08b81051a0bd4317862d043206b44d6823f069e0b8417189fd0436028c0818113148908fe037823f10a9086629a806f10aa0bd414683c1000e16a41e485790432216411fc651144d086600387f50f16094c03783c1170201dc03a83c90c660d3c170823f141a22fc4264207862a0d5a06ec0dd0fba02a43fa84430ba201bc42a8007040e18bc17d82f90ed61e2c12983f506b9081e29a8207108a279c1d180dd0fba110c05487f5000e251425985b10b6e08e41ff83e9043221221f4c5350fea1744189800700de21542d4871307d20f241fb83c107f213442bc82f90c5a199c52a864d0f86179c18f884d0d06252425c868503360e0426b44b38fea1744189806f10aa001c2d483f707f2094c3c582f90c5a199c52a864d0f8617541f9cb1d1145081e4f3844301521fd4003806f10aa1c4c1f483f307ee086425588490ca2216419083230f8612cc42689490b06064c50b85b10392095c3508a7881bb110c18980a90fea01bc42a80dd0636081c3e145d180de2154303860d10b20c6c3ee44b38a2e2be2221c0a90fea0d640a4874902ba28221fac14902b228221a8c3f707f227aa0afc15f05a3095c1ae420794aa21620c0c17905a1037605487f51152252c003831506ae095c1278bf8815301bc42a83f707f202a418980dd10b2181c48f833911be1f743e185e9050e0386420826f0e9103760548313000e01dc03a863301ba1f741a88a6f109a2be428b89e681bb02a40c0884105961ea418983f507ee0cc43e18b11102502a603788550152238c3a480dd0ba201bc316885481bb01bc42a82ff0f5201bc42a82ef060a1f745b0876a815301bc42a80e10fba0bbc1e08b81059201d410380a701ba02a417142078e9228d41fa83f70875038607082c90f8601bc42a800707ea0fdc1fc828712321d2413782bb1082033422189a10bb621343268a6f10b1038616481c30f861d2425987dd01c2210406982bd04fe27da070c0e1040d12ce0378855050e246415c420780de21541fa807507ee0f045c082ef05c6178c14d80dd088503861fa83f7014e10ea037c0e110b201bc3fa83f5144e196410381810fad03863a480e10432114c417421987ea0fcc28e895e81c32fec003400380061a740ce406f84321f0c0378849000e1504405871307d2187c2e585c90bf217ec26b8a370c460f5c18e831f164a2314561835c80df12cc2e980070c3216a4405871307d20f241e0821901c21f0c0da806f0f1615ec2a4825309ce144428e861f109a20bc2e485f90bf60d5c1ae86230b6e223c09483d3168d01be0378b4b0fb901be070874904321f0c0da84b3135a0bc438b806f0a6a1b1a38bc5d10bae092c0f28357179a0c4c5a746c785e2174430f893f0b9621642f4884104de0c4c4fe86c689672d2c3ee84b304321f0a259c00706a618642d483f707f203840da84b30e2e092c129878b00de14d430f893f0bea21643218a3b0cd228fc1ac471792c60d5c51d885880df0bc438b807500de0f04113822113a61fbc05e8058969708643e1800710161c4c1f48b4a896708643e1800710161c4c1f484b30fba2d2e2fe8287062a187c2a3869985aa0d5c092862108ba2c92259c2190f8612cc2e585fb0bee17e442c8a3b0d32212451bc0070a8208643e1880b0e260fa415d835706b22ce4311812704ae093c1eb88c48d3303840038b4b110a1e2a259c0e1000e28dc4248b4b17421e2a10cc2c701c3001c07087dd0bfa08644cd8848843312cc42687a907ea0fe428884c3172614040e181d70bce1f0c10c885889672ff425987a901c21f7414085fd000e0d4c30c85a907ee0fe430f812511520a8c310801d17fe) (ReplayFast.packedGroup 6 0x2e9e16387d08e130b1c3e6425b912e096c3848ba6999b0b1c3ae4ccb839a062a664cb7f069d331e0d182b4994b18546524bff8242047402b804d17fd2f565e0805717a9331632d8c1c97f3005c0028bf913b1330e0ef86e8998319c44a1818f054532fe3d8839b0f5532f600680050e8532ee62c82668d7b2a343588a8f0d7932e615c82bb038e07140684cb79842320265ac60d05ea18ba5e4c535179132ce1c3851d036a13a456f85d30bb2131c5a34cb1816a228a48fc35108520e0c48f4caf883e005a656c5df0996320a655c583161532a620683ad11fd329e05788a2994330846504ca58a560b9a637c5db0c12182c6374ca3850e09ba650cc0105360dd264fc2f90dad28ee49f89db07b6115c51d4c95851a325264ec93f13b62d6464dc3db0d8132662a8853f0d89325e25c8b1a992b0bcc4594c938aca1392648c0c901821c7a368c617124912fe29084bf09e1106624584190da1323e06281229917064c0cd8197191532361bd8b1499170a9449f87d516820a143de4c85984a3212644c0bf018a1c7a643c0bf002d2bfe3018aff126532160ef8c8099070d445d14c81885610a41a880bf06e531fe06480c1002d31f63d98b490ee931ee1278abc97d713145f5406f8c1a01ba5b4c60d16d131e632d88a098ef2a044924c75805a0dca639c689055531c62ed86150c2e31be492842898db185c00a4c6b815e2382634c0bf018a1d0a633c5570c5d319606480c10e8526160d9898498c700dc01a84f498c303d437445318a6206242674b758016005454d497d8b9a135a013c97d004e2dd2482c5111209317e17d82f90eb104ae1ac8357010204aa043c5fd010d238e30388e298bb0f7c3184c4985ee3122609c3eb18252dd61e28b74934317bc4d04bd983be2f62502c5e9140930d61868c1698530be461a4bf5898630a21d6c04707592436178890c97ab0bdc5ea42638a1a098a424c5eb10911f0e28887c297c30c1c5fa46cd898e1b32211c5f1084527ce2f589f293cb179c4f24a3f8bde28fa244c56b17c10f8e147848880530f8c014490589862412605c2f51815316e14282a498b3095c623c15706b92bbe57783591146311c4ce4c4398861ce262bc2c70e7131260ef8c4898ab15ac5224c3186ae0d6412b824f1861295e2b78a5698a7004c005884498a315d43184c4f8c1a0bd43164a638612298a626c30d0c61312e0dc89ac825704ac0b04abd829a2af2624c11d024603d4029801682fb05f40e5437186d60dc426b4bd597aa18540094c47824e0262480c65b12012c2e1298b0a988b14d44a4498583461d9246ac51f11a925fe1ca898486db0db41b884f09203158c4bf890095d3028c1744023804600ac5744c438e7a0bc439b4c41835a068c0d986d4951729cc1ac492b85b22a2c31b48d9835624aa212c0f511b22f0405680570bb610945ea4c3f858e1f3a481c57f120530f616285ef0be2217a36bc62d0c1a1b5a61dc23509e530e62ba8a508d0f15bc3174273868209cc3434c378d660e0261ac56103ee0882619c4c509cd305e2ba862e8ce7250c15145098bb6185c30a8c168133007440980990a1106fe1c3896b037e10b2284c35706b21424040822b0ce530c60a582669627160c5894c2f834207440f44c2d89de256c1d04c2b84a629b2614c51109d12dd62b082f903ee25f4110826b00b12b9e44487ae94972b9c58a42678d0619dc5ba8266880315142008a4a984f06bc0f44be984ba2fa2415c82b1025307e2668c1e95ff2bfc31c4c2583be0bdc2f185db083a107c1bb82e1078e07dc0054c2385f218342f1841d083e306c0fb862f0aea293a60dc2e118360b9a1f0c3e10af130862658c1f8532300251cc8f7073628e260ec30d14c5306e09f810297ab0a6c07a8bd5002524360d3890c9473033451c4c1983720ad251cc5ed057e0aec0e185cb126e18dc23f857f1471305e492842e805300a41c94c158bea18da609c08302c13046190831b0f71303e22287f6875b147c1d64c0d888a1eaa605c2f90ef50eb620883ac981307ac0c5414f9152053c4a54c07870e14641d44c05861a26443174c0385060f661ec8690969f0c345a74c018c1a17925ffcb8107e92ff62a0862297f71b842c64bf984ba09ac03c4487890e2a0a5f9c1a303661c7a5eec35906ae02041268160973319bc34f81c8972b068c0d986f6829f0074140831b0c060b54054814f06ad201e1bb8806950f180c5434a458c1a29125c9c3970ecd1a8e09887e289770c343eb41ed8b9e0b5416b84bb062e1a8c0f64b6985f22a425abc32515e1099e13382a2969f18b4317856b0ccd18ae306862a8d7b2fcc35e8634961f18245874a3f899628fa5a5c0c712392d1e06080c91535053e04d814e96631e5c1808776959f002c00a8ace963b183c30880149623157c2754af9882227724f2c60f13c92b963098af2837b0e440de84ea95c7075403c490583622412567c0130e852b0e18e8a5b849e0d5a52ac00b002600543724a4585f218aa508c78f0ac2257a049c5bd012616fa2d9ca110b6528fe0ec8506941f283c492414f829e2e6251dc521159d28560b68a14940b165c28a8a04946f114c41c4a3581ca0a92385c50b0e16140a513c4531075285e28a85970a0928165028ae2941b033452d4a09963210b24d0c511098625a44d085e493ef07040f449f38686)))) (q (q (ReplayFast.packedGroup 6 0x1ce20c1c74f11ea1d540c186ef005a2b842f78bc30afe080c1c18c01083a2b3c2c8869596161d4a101c18d1062106c59540c38186014c5f0828d0406048a112c74d06a61d1c3a086ed168a2ae439b873d044a172c4988bbf08ea250c39a801903be10943a142258dda1d0455c873d168a1cdc3ea874705460a940c6819b032628e42fa85fb0bee1d5c112889d0f7a1a52112c0af0e8e1d04376809701661cd417b81df0e8600bc0298bdf001607dc46b8225043e1cec29a824b0d2a2cea51ccbbf0c3e28e43384ab9850217f44a588a9136e187c0cd81930d1228e62698cc0946b0e1c3148889086215742b7841d0d8d07f60fe82e0940b114439f49558a8225d2194c4490fed08ce19482d3046618da3c5c5150bce1e2a4a7c18d055522964528b2d0f3d155e318862d0c16155a225c44b0fed24861e183cf0af115f61e183cf0af922960608b9490b311343fb47ef8baa10a23b5c0c5017e1bda212c0bf08491a6606089ac87d317ac28a895487a703441e983e88583153c4ba420186920b040c5852b040119f622887508b67184423445238bfa187c16982d50c42148c22e8c9a899f17f434c42098bfa187c169812506ae08a41048896872f0e5c27a440b883628e21e9c79707a6094c1ae835702a61ddc3b58c3e87a7216426740d187d201043be80d10f3611443e386550f9a094c2a4861f0b9628d41ae40d18efa28c432a8b970f9a106c1298b490eba054c1ae40418082281402083e9145619545cb8baa80830fa402080d108a21e3a068c7890f061bd42f4865515ba1e54229878707361e4c24e8ac312b61e444cd854109722b1c31183d709ad01061f48353059a0f4c20d84511446114c0208b4914e5010624e86bb0e3a210c40a841b0bd21fbc1ac835d19b60944309828d00ce32cc33e88670a9e102c4a78949085606640c880af00820344073440b8bd2106c2f287ef19590f4e32a83530836125446e80a7059a125420d85e9053e2d242d98153029a2b8c63e87690ebe1d8c37882530a92184c1ab861f0c46102c35d83d28b67106c24a85e906b20d74189831504a61f9c309828d0c9a179417481891395102e18983550b650fa61f4840b099f1144436440b87d228c41f4840b1455127618f8ab888170fa4267840b08a21e3c3d6881510861c74435825319d1102e2288a230f5a102c071c35901c6204a205c51f083617a43f7831319b6184c32286470b26166c24d849d00f2257c023840b07060eba267c3e9099e11443c7886b04a625e41ab835d171e0c4c53982f3192a2b945f944cf88360fa42288a23099e2d2454544cf883617a43f7831319b6184c14686450c8e179465985970b2622942678c951241330604f85ce924300440c488c905d10fa61f487970f9e15444ff887f110a0c4c18a8ccf12412f3655883f48ed70c4c18a87e905e6325457289848aa3113443143e987d215445028bcd0ed62eae22683530e3221845d5883f102233a43d54bcd979a1daa60cccc1032a2cda5e6c44d0e361eac41887dd19621db22a8c3e90aa228145cbcb970ed6054c0a48ae3171a284c06382f3192a04740d181b301ea28ca5cbc35d04a62dd622688608aa31544502c44d0f19269e14389a68aa31544502876b15c70a1c18a80e305752816679876a8aa315440a488d310611aee18e824d06ad154635d85510ed711343e246bb889a20c438d87df0c260d1c1a2844304ca1aec1d083ac8aa32e343b58a0506b20c7418f8550940b09441ae455196b2281429a854f0aa2284c5a08abf036a146c5f58bcd09da2e5c4924a058c3e188c2fd8a05142711343b64a05889a11dc60c476b851a184c0638c9505e606340da81a303660b8457281e303b6272c1ba86e5100e14142a789490e4d0fa64ff83e90efa1dac18983151242184c3bf476b8ed60d621f4c76b07d217f430f854919e61f323b5c14914250fa61a98495083617a43f7876b0a92187c2fa8a13140a2484321824707d11dae3f3876b06b1281624a841b11ba284c255813716e927fe24a841b11ba17a43f78add142627fc2558137073e104c5718a0499d32b0c442835d063e056c67443d387a62b1a3b5c6130ed5296e17c862c80d70c5c52d402f85ee06bc0298be9000a0e3c017899f024601ac03c442585ee0a6c2124c338abe30ca574c29b15d133ce18a8358840704d40b9c17300da09ac1014cf189361c525a3c1ad0c260a344d6821d168d1f7628f840d0fb927be28f81b1070e27ba677c3a11951324e4928c92942f075c50b4b75812205c2579c6070bd60bec14983430d0e29f45f38af316e92cf635f85fb167933064a18cc099db0f4c3604ceb832e2672660c2a501623302674c99d031e26740ca8b348fbb24d43ee4b6f83362dba0f2c1e511b1339e19984ea99cb07440c54ab18242022408e478595621e142ac8794805f010c0d7802e99c7117c2514b9f80f2110c5cf49538822254a3dcc27f05021ee2551c95f0ab221aa52fcaa314be1564439413982720d324ffc65513fd33863f2872706821e4a66fc57511b533762b48a4e983b193c60e4cdb8fc20c543e34a7f8a8a29fc2f24cd9862a1f3a66bcc3519a5335629782430b45334e1e8801316e9333e30386130fd12b1e2fd85f9158d306641f8cce958f23145928ac69193118c46440c381863062668c1ad0569333e40887191189) (q (ReplayFast.packedGroup 6 0x33b2199c333157528d62ef841f19ce0dda4d9c44d08a6217c4ad883693132dbc59b494f94f20d6463d835692730a3c0d188b292330a6c07a8bcc922b23c42fe8281164623f430f85470d82117416b8baf05a923f60588c5a8f7317f414088f10faa187c1ed86c109a61bce22c85ce8a4b130c4c4414188c6050227dc0f902422ffc02989de804f009c3a844418466007449c82d50c6e14940bc809b0d490ebe5618bef06c20c7c571436196462d045f788c5164a311a157c0a115d508063dc82a2834f0e241c18918811b183c56c40239226008c046842b0baa194421883830bc62cbc31485270c8a190c24c862d0a56238427d8389083e245c0d3896d05ea08041a68073048a201c0d1818a840310ac2f18917055e08045cb41a78856175421883830bc62cbc32886290a4e1914295862d08620e1c47084fb07120dec215841f0bc6245c29a81a70de61ebc26f84d7031a12e40c581d10f61069e18985350ca2069c391879114be22143fd833b06c211020d3c4df09ae06340cb84b90daa33943c9408d804624744d9886480472bfc4898023034e02343db80af075e21dc44485df1127224c473c55d0ade0f42449c387129e13aa1d7c8a90fd62c1c3cc806f0aea0eba046c6510c5218b404688e3146a0bbc44984fb0a6a02bc1b3835f122a0f4429389e511ce19143f7837b11fa1cdc3bd875916c21dfa47ec8fd0e721d3c3dc8197054d23f647e87b10f5e26f625c84d691fb1ee4458889f889a2172046c8930ca218a427d862d059a17ac5a4889f011913ee3288cdf075f15841e843ab937a1e02046c6510c52191c32284990a4e0f4447e8915080e05c4036808d14ea0ebc27d83aa969317ac08d80c5017e12d448a840f07a2149c32284b3001e28ca57fc9131692194457f4ba78bbe133448f4b49818203240d389130dbe2d243cc830918cd2d263ab80c70ef2008c44082cb100626e60a9882784a60d720d3c0af0046244c252841d085222241bd89b90cbe2344328873310ee2eac3db8b4919061d5c3bc81a70fd6262c18a8ba6834f21dc1e783c305ea32d441385350af227f40d3828f09ae12dc1638cc8975710a41bd88a914021fac0cb879900de14d426b85cd054926e620e888906a20f3c1e180af0046244c314862d0af20c2417c84bb137212445bc80ca93731edc45487ea8047244c32d8629137215641e8802311c10f461e880150016004c5c7c37306ee10a2011c0af1226196c20686290ad612ac63c849110ee1e6401187d1171e1edc0cb88ea971f196c4898aff856218b2011c9130cb618b415889130cb618a42b5840d095631e4247862d096a26e42ac8aff0cb6147c164802319dd2cbe4708aef08552bfe08d842b11c2178c577c5d519a529c62ed860b0c1210bc494800b072528f61938afe8dbb180c36e4a3b8b2e2eea4dec56118710b9612582e4920f0a3c48346d181460b8a34ac6150da110d620885c486570c6c20541bf8c2a17920c1c1df0e6d009e21a81bf0bde1bbc0138831083624740578183169632dc39c88a90e79060e37780271062106c1a881bf162a2b8448e87450892075c277818300220b1c0654183815e106c3778ba30e861ce40508423187a11fc1528313126d009e21a86ef0a2e26f43a78183172e0cac0578c650e7222a415282ab0e7a17340c681970e6e01bc01385350aea135c567852f86f625820c1c6ef00ee10d428b89bd0e9e06fc0eb85ef0c660a542658bc3147e15fc1cd82c70e72060c05788a90e7a08746108737171e1a520c1c8e108620e0c0c18acf0a5e062a21ac755086a1ce42fb81bf0bde13bc3a387410dda187c205831b13b61cf41ed8293147a1cd45a08a3b16ee1f540cd819314e2322a51ec1bf0e8213bc3aa843508160c6c39e829306261ce42f786ef190a1cdc5a28a3b8e9e130c6388b2f0bca106c4184435858e06fa205c5f7138218dc1ab893f0b5628ea0dfc077094a1bbc3a386ed0e760c840df87451062112420d840b0eaa17dc4e0863708fe287406682bf046e28f2205c6ef0e760c840df883108362bfc39e85ed0e8e1d04376891d1842319420541bf8e760c843a387410dda06fc205caef0e710cae6348b96837f1cec190840b0e960a7c0df874f06561d5421a88f504fa0a1c39b873d1886334410e8c6486572eac3778077195a1cec190828f03462f8439b821d0e7a180c1954be186b222140a487530cb6234a0dfc6ef037d2f2e2f6841b0bca0a3c6414bab98ca2e5e2158b958862106c20f8389146506fe0df896b035631924dec4c312d622244b481a5137910d619082bb086a27025c7c40d0cb6234c255813b19c5226e63788a080ef18cc44d8077145617b420d88c3163222dc0a288e1094127de19087470e821bb457740779446145c0eb80771455226e511839b145513fe51585ed08360e6c47b88b7028a12842308c83195a0a3c2f240778bde01da011c40d0046196c06588d311fe32a4008808f011a226c27f89f6897f187c31083db097e0efa195c28705720b4c0e18c08825f0cac16a812f0c7118ae177862a965b325439a4ae396820d5c1ac814b16492b1e14088b095730cd44fd411985ee1a140f781189473179c5e5420382b20d720e0cadb09d5060e1bd818d0e9e23a43a8802d06a61ce416681e304061cdc0e0818312961cf2101c02d03421d0c20f818d1656) (ReplayFast.packedGroup 6 0x764020439b873601022ccc599008116862d080408b3b167402045918b220102265c4cb0081075e0eb80408b2f179c02045178bda010228ac5150081144628880408a27145c020450f8bde0102286c50f0081142e28980408a0f13bc2d145058a160102281c50500811406281804089fb141c02044f98a020102264c5970081130e27c8040888313f402043a1899201021cfc4c300810cae27783a0824f13bc2d3412589de0e7a039c50d008101c627785f280d309a41b4403d8132204c01dc12706b100e60dd84c51621008e4a4802109ad003e05b8af4801b194c4b64005801e00140068a2d00461cbc01e8039001e001401d800d197a28cc229841b118610ec38788f70bd211fc02087330bee2a0c46a872a8047008c38784530ddd008e03480230e4501a60078005001a256c51940238656003c002800d1466008c092807300e201a401e803b083610ec48e8b1511ee11fc057837b0082231c25c870309ae14d465a88a30df50cae0078005001a28b2092c32b024a00ec01e88c286571bfc2f881258e36113437740438086309a06dc6130c8a191c06d89cb05c20b7c14d88c881b7004414c88c905c5010633e886900821ec440e87250f961ff406d887b024a194432d887d10f20cac3f2828108810cae374832b0ee6036c43d80410f961ff4092867d10d2196c43c82cd05f60a4c3068b690d0e29f43c9890f110a0c4c5f346e981b621ec33e886900821f2c3fe81250cb621c4195877310f21ec43a88a03089a1e4c42f8901123a208c3f2432b81b621ec02087cb0ffa049433e88690cb621e4328887d0ea21ec4425881d0e4a054c4d98359151231e443840db80821ec43a8867d10d2212c40e87250e9221e41958773193621c406d865510fa02d464582aa81b701043a887cb0656113442f841b0cfa21a43a48879059a1c9c4ff845301b620dc132840d082223fa195c82f0e9221e4469879306561f945f886e886571d2443c87cb0ffa1d4433e88690e4e0cac43e86550fba2bfa469c041168a1ec2374c2cf0cfa21a402087cb059a08141368b9b0dd205ac2b68ae319c11d2602087b10f960b343a8867d10d2212c40e88d3015e02d43b9874910e2266c4aa8b450f7217d45d087928e931d4446980af01c224743a44ba18fca33840b58b9a91a701043d882a50b96266c417cc9b10e11f2e4698879105e21ec02087b105921f2c3a888a3016a1dcc5d08793190a32a43f24ba180821ec433e8869105e234c43c82c90f96228c0578751016a1dcc0b6887b1776047407487270a922e84043893f175e1f9443e80f10cb2001c1b44bbb85da0c045f087e4905f01043d882c90f9609fc3a8867d10d2197c5dd8793114622c405780b510e220bc488877291a719f443488d302da1dcc16487cb00821ec4658875091a719f443486610ea2234c57f4bbb8cfa21a432f8c8f060631445dd4ca98cfa21a40b68bf11735327e05a853d0a9a23f415282ab0506066c44e8bc188de09ea374c72717e2077c17b8b9b13b21ba45e0891900ae2b8a64dc9b30ea1321602087b10ea20a042fe8c9b016a02dc33e884b103a1c944a5861f0c422c8c2a386c108b2173c0bd89148657207419544419152252c18d8603110a110263cc3251975240603785750ac2243c17c86190e4e2fc427d41258cfa21a43a880410f62321409287e506f21e8c306877305f231e405a8793160e21c2092c0410f621d4433e886916c2252c3b9818d198a24040924c858ea226cc43c80410f6221c45018793190a327c3f24c858f2601043d88751103a1c9414088a916c2252c3b984bb084f0c6c64240db8ea2113442f85f10cfa21a406d8497084d326e02082a50f61323e181862c990b180c2204a039162065c2a28a0286630cc414982e098fb0c343174c7b861a335c2b0862e98c306bc5f44b9b85ee2e6a417c5db105e2eea548ca7d04162a444928816988f2dbc35f4c3d85de1e8a5f8c0c5017e330a5cdc1df023a2d246304411882201b428f85c51736254a575c28105ad04963c9819710e10106092804110f60bd416387cb0f4619f44348bf10ca221f45758750970b24a420f8bb8808330f416587fd0c320b1c092828d0f961d440a9835906260c8443e861300820bc40d68cd10d3227f45c24c3d8ee62fc65a58bf098730c4c15d4c098c9e236a5ffc519125d04963f2867d10d20b2c3fe82c70f9604945ff80c70ea221ec16387cb08a620dc575802297ff24745f8c85f089a1d4230ec5fb08d61872463c603118d2f862fe8ba10f252f362068c069777182c304890e975f17f42fb87e5066e21f25c2c0c90dd128d62a78b38884f113421e885e857310742138a34845714d40bec37b09bd049642587250bfa0c54143820706b20ae41698125045602045c2817c85cb17f410382e50c3d2d260298c8e95ff114c41b4aeb90f61dcc393844d08a626cc42f883708362c54641838315fe2d243f2832715d603344994bab8c122ea62ac862895d7180c20d863914f611fc3fe843b087a197c5754b49851e2e0417a8cb505ce18b45f881f30cb615e257fc91d01821c9c20d8c83162a0adc05388c9087a10ec57583a50cbe196c25687fd10f2052409a832106b604040b8824b17520bd404489c695d712ac1d287ee95c7185c30a890e95b329f41c8896f0015129e2a48b230c3e188c2db85fb094e))) (q (q (ReplayFast.packedGroup 6 0x219c3058c7d0a6a21ac08581930336107438e8815096e12e40ab87e10b0e0b643e384c312d90b6616c89330396033c54c44c38a1e0a542f2410b89b2042c26f423190da00f43fc8a6510d61c7440a818d036206bc0d088670e3e025c20f82310ede238c644886f085e0dec47484db02ae173425e87e1001e161c337869f03960b64220c2c90f8d08c605a8b61054e1f842e68a4900dd08463fc8269060618242b08c7d0ede08440fb8c29066206343e388eb016a1d32108c5610c1231f4108410b86f617344b780af054d026617d862e807b21b401e809902161e3c11883fd90ce0f16515895b144508c60cb8213960e1c04474410b8ad601bc085821194861dba085c56b183a01bc43787e10e9a0a0415280e50151026601e85150132288c5158b150e36069a04cca23083a28ac1a888e10b46145c1cd80a116321ccc38f403d86a621b408580990ede00f41bc860d05f6199c317859702ae1e3c109886714fa29020abc86d05f61834317821d186a15846448a3e807b042c43587e105020a8c454818d007a02bc28781d702ae219c109878f042215842ba88e112bd084604c876f0fc221ac085828105460634454803d0a1e075c0ab886704261e3c1868353189a08c433341578ffa14943d8878f0a6a15fc12985b08133042c43580990fc208443fe878f050231644428833054622a418b8195031e055a108c28110d61c7440a884310ce22a461880b301723164419821105450266085835307fa199c04c83c5079e110443382130f1e284417c823088830e842cb855d0a22149439185ed139219f44d9841f10bd02662cb860d013201bc3c7821310ce14441cf872312d222e44924213940621aa07ec197166502662cb83fd0c1a21ac38e88151086189c5208867140630c43c783130aea0874508841d06a20262021c4c30b2e17944a082e305c211042d080fd0426010c03c40998132203c1714a418c1a15bc288839f12d2257c45cc09911710ff6306810710d6296c52041818c1a18a2085c86b07fa042c523876f0302052c419835d0fc2094c522878e948f0de446d87e1148e22a20c0c86b020e06045228a418f1e094c1ae8a730e9906064358c590fc20a044548a851296291c00e80b3007a244c0c085eb06260c5c3228a410afe05dc0bd84f282170ff41a986670c0e042c3c78c7d0ede08c417c8a438fc22d843a641819066007462c835706b2093c0848181148120ce18c814b06b108c6303862e84230c5c521410b8c0e21ac5018253110a219c1ae8129021606540c782110ede18bc17d87e1062e08c40ad874c84631c7440a8843166a0582108c1530e99055e0598a40821704a438e88151086252c15582a3133a1f8414182850f8e26843b780b902ae042c3378683046208421fec86b0e3a2054421853514ea1e3c5018253110a219c1ae85b10b6e04a42ae856f0b0208e4041895f08aa107446283fd111220ca53ac535040a15c42ba8867142212e4297c52f09ad298646b85311091291e4378a850e9a1f8405a83790edd0d362648515069928fe27d895e869b191432185bf0126051c221823b09660d3251ec33505c528ee2ae88da8e2f0fe4323409985321c5a01ec71d102a210c3e38cdb007900ee01d80989473034c4994a3383aa01e2516c29903f2332a50ec2c90f99285e00881f303be306a505c9ed0c1a0b8c3ca878513fa203a4ffc41b0a2e17924f6c2990536005a4efc99f17ca277a4f2c0b50ea500160028b848573001415c4919800a24624efc005157113ee00284fa89ff001427f4119800a046243ec00510f9069e00281a693bb001451e49b3800a31d24d0c00515e526360028b9e90e30014438497b800a32ca4b6c005190120de002883692d700146414273800a09ca4aec0051849201e00288068e2700143894947800a2ee2495c00517451a160028684921f00145704265800a0992484c0051535203e002880e920b00144ef425f800a097a406c00510190dce0028372879700141e543cd800a0f321bbc00506ed24060028a1c896700142594443800a110a1fcc00507f10986002826087ef00141fb43f5800a0fd21a0c00506810cd6002833480f3001403c4007800a001a47fc2cb0f6523ee43088f7889a1d4a46ac4510ea5234e0e88502810f17f430f88f1010e117464c468d80661a32025c7bb0eba012c3e643c18faa23f45a289310c42188c151800f0bf60f02464c005171d13be2cd833b0c91104627784108a6313bc29848c189de3352020ca3b00811496292804089ff13fc020407780ee010243ecbcb008121ee51c804087d30fa4020478b8f16010243cc4ef14e921c65a3804090d3285c020485f99420102425c92b008120de6568040905f2f0c020481d95da01023fec90500811f965fa80408fbb30bc02047cb984201023e1cb0f00811ec646080408f272be4020426384c601023b9c9e500811d464d080408e931f0c0204733947e0102385c70b0081044e0898040843b0874020472f954a0102395cb0100811c9e5b580408cff19fc020423d89de08f2392c94700811c8e48480408e372acc020470f931a0102381c8fb00811bfe5af80408df72b5402046ef94c20102374c9ed008119f652380408be7282c02045ef93ba01022f6c95d0081179e4b580408b4f25ec02045a391ee01020eac1d5008107460e8804083b3) (ReplayFast.packedGroup 6 0x28c45bd8b57154e080c14985f10c1a0c4c1168c0104ce14c412882e105f21cda112c0051116106c511820b0eaa24744ea80af1112294c3a78b07169e1cda105c1eb04160f14112874e8417114400241eb940a00120f1cc47077d076e2f880a1014a0b144bf843e8347004400480ca82e70324625411984d6097403c410b8a8221a205ec953188a1e4a002c0bd0ff2042c002876f017a082c3fc40938a2e0e6c58c4005817a1fe400287e102e6024c0ef83010d0a046407a811518c21c7a0b9c09303be1fe41808c8913862d2438f40058e9a024c05e87f9020e08140028843102a1c7416487c7050e0b2c3d6817310d617f430f82a50a8e14e405b894b11e2245420a86c082e7068c0b9886f017a1fe4049830104d207ac1b4868509de076c0f88a2b012617a424d895f0bda078c4c141db812602f43fc82690602068c0f583690d0a0ff4433817310de166c27782c90f8e001414385fd0be6092425c81c303b6173c27a82bd1306088421b855b10b6126c4af4173800a02f43fc81a301260c040f582cb0f5a0b243e3826906d21a140838843102a0fd443583fd10ce24fc2a6853d02e50ff60d885670a36088412185be87eb1d34002832716a6216c5d281d516aa219c2d38a2283d707ac1fa87ad031a252a0f5c00503d602f43fc8093060209a44e6822083d70c4c05e87f905921f1c14380050bfa07ac16943f5817a22320d1c0051132068c2c888668347001408380bd0ff2210c40a85410a9a14f4435865710de11040b9c8f1169a231a05ec0bd0e9903ce55883f5023900ee13f899d054a00ec15d40bd86a6024c0028843102a0ff4083866510ce02f40d681af02e61eb205ec35307fa024c05e87ad0cca219c08380051086205407982f70f1d03ce1a983fd0126068c435826d017a1eb43328867020e00144218815130603cc0b9c1730f1f1f84212c7b9129505ce04981df084a1c7a079c09300a603144ec821f0a56257c5a4812117be03cc0b940bd81260c1c05e41a38cca219c1fe80051086205438e8a2307460f040d187ac878315044aa861f0336064c2e484d711fa0f04172c3d70d21068e0498005060e32543ed82c70fc2068c3e3805305c919961fe85919446024c0d883870a3a13a42ef84c7191210ba20ac45d02f22baa1fec0050ede10543d6871d102a210c1fe84ff816a0a942e58c9f0c3d105620a886f14e60b1c10887c6882b13fc163841489ff024c0d68a7305e226b43098c9113fa0c4c1ac44158ede336c4c54093800a18642c887ad0e9a21443fc88b9012616443d684ff1445024e2c887ad000a186442887f90e9a1e3c049886711ea22e443740938b221eb4428885f000a18640da851b17d624f4437866512ae14d4276823d070e0e3420a806d024e024a4abc93f000924f62c887ad0e9a21443fc80050c3222e616380d08f17132c0e8878a90db10e432481250991217e42f85910f5a32445cb8a2290bf16443d6801117e6217c3b7886d10d5223616587f890db00142c887ad0f1e152430f85fd192a1f82434c61f0b92135c26c8bef103e008461b485f90d61e3c3a6885113721fe2428c59102151cbe28e84c711d90e2e28e838a8cfb144c39745918b221f1c3c78a231456106c002867d10d6256c433854f032e23d44a4886f073621a233ec0050a9219f44338387085a02bc419ca6905491c8e11c858c8b2309fc2c8888d0e03130c48e45918b221e3c67588668cfb065c4aa45ed811a166c027895e8b23256c515435b8b2e13243224231873e17920d1c28f05221c7a061c30b0fad016e2ef84ea807b13243214005846221b401e87ad000a1e3c18481ad00b602f606383e3017a030c38f405b8e9a08c43fc8a7304621fe43a68a2b08360f1401e87ad10da00143c782c70f8e0c24108835910de265c1898cdb0bd20a344388c010a620b82002c1a304621fe43a68253000a29cc1ae4005840a068c11887f910da00f43d680c706160b1c3e388870fc2325465a81b317e6001407a805a859f093c18e835a8347068c515421186420d620d1c03d0f5a068c648891c834700f43d6886d051e068c108830b11650846436803d0f5a21ac14782310ff21d3420d82c70f8e08443f082cf180217a4437832115150b3e17a8591051e00442e985d9099614c41738c1b014e118c45d42118ede08c43fc82cf14f608444374591898e2142108c86d0c0e2a7c008886b0bd218a42b48aa319e2126c1084231807a042e16587ac807b00f4085823109862382118c7f904fe1102108c93d0c8d042e085878f007a21b433e87c704fe1fe41088a970462257c2c88867071a2e722c8c1970bda1c044754231944608c45e28590846328ac20d8a2304621f1a108c7c704fe1d343fc82110c1224444d2876e84630e6c28b8231141108463a6895f042222c44334211987a15bc3f08bc7042119f616487f884631fe4118886b06f609fc2f688670aba14940c682a28bdb065c2a284de8b23219c2ae89568463145411844c3815e0a92118c65d04ee15642c885be821721b401e87f906061d34118862d11a2042c3b7820b84161102118c86d0c0e183443787e1021608465b0876e841709fc4d2874c821721b401e87f9046208441348303131e257c305841d041631f4433853502162f420abc4cb0985042e436803d04221fe41818a6504d208c44c7895f0416)) (q (ReplayFast.packedGroup 6 0x1de2457c75711221de444ec0c7112f1134215841b10c9224618a898b0ead22363e8875702a60d7424e86bb04a21cc4333882916b22d043c48bed159121f6165880290f305241ae486f8cee2fea435c021003e0aaa434c2f31385219e0cb8b7085a703941ae422996de1c7c168850c82f30a04169835706b2252c45488fd045205e438f801d0ce1019628f806490bf0c5401d485b881a12d2253c4a706ad215e637862c90a705ac03c4851866a0b82427c167092e12c2208c2790821212e28f8934908f01ec3a644db83320dfc26d484386322bc21a5c34b0932191a41fc3c3079e15da416c4070969170e13085c2903f059c0b78078902b123c2554415881a1052404c32101c51fe62d3862c8fe7153c4a44209882612c2103c287062a081c1ac808104111a1628f86848fc317a424a86468683184c1a047db808e07a2290cb6f09a60a142e7809f0549117e287845e877f0f6c29083be8f8f17dc53540f38c2e03e407947c18bda22823decbeb13cd1ee620e8888857b106c28b839b0872142c15e403d8b2e00f227bc517083613da3d8c4710f5b0e043598556801b181c00641f583ea158411047a7906e21f2253c35d025215242d884a704720d82093c06d024e170a030c0611679078e03081e28077018401d442580c210921e0c061078113fe03084fe82170184085479380c2253a1d7c061075d021e0308086894f0184253453780c214da25fc061097d148e03085228f1f01843dc420980c208221b0c06106c1133e03084ce8f13018464c476f80c2227212dc06104b51da60308c9c8e9b018465c474780c230c2399c06116511c7e0308abc82570184095426780c2099a38ec061112d1c6e0308bdc8bff01842ff41ed80c207b20a7c061029d058603081608d4f0184353471180c22f5a36dc061177d1b160308a5c8d8701845bb46c180c22c92242c06109091afe0308b3a8d63018453c468380c223121dfc061077d19ee03086c08cdb0184336467580c219d233bc0610d6119a603086c48ccf018433d45ef80c21a0a033c06100cd155e03086be8a1b018433b44ef80c21ef2233c061103d119620484b488bf075c3d8443b8aaa18c220ac14909690ff6305860907a10fd608380ca8433117c10c43f188ca119c2f243ed8a3622ba1f5c5e90793125421c43c5881e05bc25843b7892a12aa032c40d075101861e4806107ea215c3288065109d0af6206848f07361c6c0d383a880c3018415e849507ea215a15ec83f07fa01944278061076e211c20683f510ae126415e82650bdd0af625c82bc80cb13bc42983b700ca211a1dbc3ed105a256c3334061887601821dac40d09550ec620d8a4a82871024255406189de214c4278143076220fc03087a707e20fac56585af0a6a15243c481bb082a139a1d8c84709de214c42780658a822b02031c1b50bcd018656083ed105a0f142778853076e0ed41d8806500c6018429a8541157e0fbe286839f125d050e277885307de0fc40a188570bee18d227bc39b0871050e3a3841b11ba17a427b86470c86050c1238079012312bc04884aa89ef183c30884f708a6260441644ef8792199c277848f0aae2a4c427841b0e8e19a4356c91f08822ea2277c3c90aae2a4c427843b8d5a199c27783c50f4e12bc2558091081a049421d8137169605c22abc4ef0792199c2d483f510ae181c2f485a7092a191c321824710f2236a1fac3f509dd0f8631686310aae182463783e08d5b13bc1e282cb0f4d1a76255840d0ac616e411f85d50c851a1620685c68cd3114c4164667907e11343a346658996074421f4661834e10b232fc4410c5908ce3018232825f180c097465b806a2e6232cc3c31925195628d89e880ef197403b44a5894a199a256c4a50cd1128625284a0893f129424f4005895a0012258c4b1000912be2578004895712ac00244b5896a00120b7c16f000905960b2800482cf059c002448f891e0012209c4130009103e2078004881b10340024497892e001224cc4990009124e2498004892312440024495892a0012204c4090009101e20380048ca31954002416b82d600122f9c661000917b632d80048b4f194400245918cb200120b6c16d0009155632f800480ef193c32d80768a6315bc37744f7802a004c00586ac89df0fb441685130e8e113441f85170736106c48e88c306a2024c05087330d5911062ed86090c16247a21fc517073613f221bc1b10a490fb62298746878b0f1400283ed089e20b21f6c2bd0972211c2e484b707e20fac1c383ed109e2f242d743ed97fe14d42b1861f10a50f1615e84b9108e0fb442783c507ea215c092882d089220fc2f48adc87db129415e84b9098217242e683f107d60fb43f985b50b5e094c40483b7076a0ec438882a3054a00740cf86970d3a1a6c4df86c30db602cc23c86210aa90fb61fa8857057a13042e683f107da0fac32c874709ee10dc3e08339087e1e242da824b112226943b4443f9012019438882a311fa06545cc44378e8e0fd442b82bd0972211c45180af016a1da450a80e11061105628e83fd889220b21fac2bd0b922a321e4c4510e8d0f166168bcc857b0fb41f884f084d731f461a83c8844b077c4ae896c84170c9c42541eb85321bda03bc1eb000a114410587550eae00144458a23044a1cd44ad80051116106c03b87470dda1d043a789f7029e) (ReplayFast.packedGroup 6 0x1f0c60f8351172e12dc36a896d03b61d6418987469413114c3c3844d0f1a11443c186f5057a28241bd86b58972114c22688e90336064c47e866f0d6a1a7c1cc823789e208dc27a4a09889a2c543c649f78e6e11343c6841b08a627b648f8786846f08dc0e449cd939a1cda4f4c8fd0cb60a0c5ad43d985462dc45998283050a21ac1ec49e78e6e26fc3bf8281089a1c043c649cd889a114c4e4c78d12b61e1a47bc8f7192919862ed86090c1619824e1cb9512d506ae0d58ad68ccb144c33249bf858e1dea4c1c50f037d25f620680630656301a4aec65106b524d6228873690cf0e6c2d18867116d06fe1d081be91ef031c215841f128d219e0a284a090ab157452b423f8c16107411f470b85020a9436bc0b50e6d1b1e28e88ad18661ee43638ade8bff0d4442a842a827b04f4234453f87e211a227fc4910961121e21883eb86f623a20a7c40d000904ae140831b0c06053c31c82330255042605483eb021222a21f5c60306362aa21eac583110a094c19183250b6a0d742d883d5010614ec2ff848685a7065c58388e9003e065c58388b110ce252404e8c02836f06dc40340fd8056243a017c1310ebd005e3a98017041e114c226883910c2256c5638872802f005c43f802f0fce1834169877501fa18a455083eb064212964c5875287d700bc00b887f0fce1834169820f053e1f3414988f710c2106c58a85f108560d4405780cb0846123c5078b0710e503f600b887f0c1a03f44398a5f0f721074470883908520d4405784e113da17941f5842791461f321f5c20f10420adc28788490be2220443082a50b96173414182850b120e5c15581950cb50d061d0852713fe1c2a07ec20f0a6a03f2169c01710fe183410782fb0c5e14d416980fd14bd0b4e017801710fe183417d862f041e08141e183cf083a2f6c2bc848f0f7220c2107c753146e083c43989350f9a1e5400b887f08820b4c3f382f900de0a4c60b85350f0a1584597841d015e10a4152837b12f90b4e00b887f005e20843948281129622a405788e113221e1431484271541083e3ca801710fe31bc3fa8b690eea0b4c3f3402f888a083c439801710fe00bc0cb8ac70fce18341a08775013214d4599434190e600bc4f28b06805f005c43f83530f2a24d43e6802f154e0c4c1a087e70c1a0be414982e314b612942f5862f0f0a282c20e83f11282010e5308042868300bc169cb610ea500be49a87cd0f2a005c43f835310421ca43ba830d05a6053c4548881015e181c01742d38f2a0c343f386d70c1a0264149878512ba1292017c62f11c21e1200bc8210e52005c169887306822d142e585f70bfa1e5449a82a3054a22043f387cd031a02bc1a1802f0eea11d443e862286831ca4410801705a621cc22786db0c42187c3598471068214845b8434190d60e02169c017088a083e2278982802f0d043a980170c3e172c15282a3015e063448a8a36839f106c1f541c1834a086a00bc535068213fc3ba875311fa005c15280af036e07040ba89c283831d4c27f834111fa005c15280b70546134441087290cd6083c16940178a6a1dd4410827d04fe0a0414189310f9a1f9c1ed8017137e1e5429f867b08aa06dc4e181a5039e31dc55d41b7836e0e440e049bf83be0bdc07989be802f14d44108729015e031405f82ab002e06340e781df15762a043ca838d002a065429f84550edd0d0627f87750ea620843948873168a1e5449a84250f9a1f9c47e89890faa077c1a049c3995e25b21a0c3410a6a15342ab8455137e031464349bf85ee31245ea816517f10d0649f861f1102172c1a082a502d602bc62444ff8ea6208439484ff10e626c6229844d130720e44ad88608d8b1b0c0cd81930d8925fe20f837692bf252c421818f0ce224f4388495d86862f9a4abc205061d254e2078078929f046c0b841398c86191c2598443048e04e249ec251049a143249ac27f133a0a944108729126a217c3f34935831a02bc49a879510421ca401d88c5062600bc44049358eea32c43a946c590fa1b12017c61303be0bdc572801700a600bc5ef8aaf03ee087c16f80f1023124be2f98bf6922b147456f48f18642102a0c1c73d0e6a060c63448ed81922b62368c0a50da10e2e0db838a91cb0e7c27348c785961cfa44ac57f11292316190803a917301dc62a48af8cea293244ec1df12d9225e44b80770565225e5de80c30f6e158c2b588770f321f5c17d8ac70fd5224621888e1034d2236209816b0969198e03b84a488231cc433184110dbf064c0cd86c58c3e172c2e485f90bf60a9426b862301660f5c36286908cc7198c41487310a8214f42a686df082121f62a6853d0a821b7e5a081e3050a2dca331c19708230aac05a8756856701ec3db421b8a3a23b2008c01112d501ee163887d00f622743ab407b86a6086c30c82b30cc616a43ab84110fa21cc43bc8891131612741ae87eb063a092c45c888d0f321c740b981ad0d3201ec46286de90d3153c3114411829221a43bc82cb100610443f588af0fa121a63ab815310f910460638c9510d22eb210dc7571362086c4ad883c8437106c4418877122610ac3d38b15056212e410d42b385961f443ab88290e62200c45787eb189e220c45c883d089a225c43282b3018e0304064841b01261de446483af111a22043cc826d082223160f988e491730bc41798799111a))))) (q (q (q (ReplayFast.packedGroup 6 0x294202dc62701321fec0a0838701c22224452805a82831bcc3f8409981321e7c0a0842b08361fdc22688c682830264158879e8133003403b8a030ffd007e00683e5003e0bec18583050f3e1fc43e98281013201dc3ff817d0ff61514261814082fb130c070409988820c1431480990ff61ee44734099888218a429a830506161e7c04c814188620dec3854099860a0c2c3cf82fb0fa60a0408380af0551007e1f2801f0fe202642aa816d14120de43ac85db0c12182c06280bf0282211204cc4510e89007e242801f07fa18b200fc485001a007c33084410bda18bc04c87fb0af205f40638939138505f629a879f032e07640be843083b3065c29a80af0ed623ac3dd8949052a143c0ec83408133110433087b90d0d007e3bf80990f3e01dc33183eb0ffe121455a862f0a6a1fb43828107001a1fec2bc81970a52149c2958331178a23ac057887b123a070c3fb870b09b216ec00f84bd088e1a22198c7bb11ae1e0c3c040998efe121404c83310f032474445433187d628bc198845114a50cc632e862f0af214ac19887810f0702bc4548b628dab0694397409981320fae4ad888a81330adc32e88e30efe003422280990f6621cc4308197162a0fac36a4099801a1dfc4718485088a19743c18c0d10ba065c2a28bc511d6144c0578ac70e162d941bd860d013210bc4cf85790baa107c49d89df105e24223c1c2b70daa1e0c3c2c4510e9d1e0e5e2878188a21ce23bfc2cb018e2474607448593aa12143bec8590e7d12164ea888b0cc1120e2c183990d721adc241892d0b6202141ff8667065e1212241c53b0a96120c586855687cb0f9418286f28ef717c4505475990ae18c4538891087cb113c1f247378c1a31bc3f1470b832e137a343c68714fa2942105c60304150f961f286f28deb031c217899f083e251c45946f388a61cfa201c4030b6d0f962aa816d14121e8c2ed86090c160f440a0c63118ba24a41f284b1017e050408f41fd8c2a0a640fe46d78b0629ac2e58b130576283431d43b7892a1f841e283f8801b0edc3bd800d05961e0236ac41b0126238436a46618aaa197a216c389019210b221ecb1b0fdd105640f84af096a12644a943b7801a1e041db8799082a1e5c4718759087a19843be4415882a0edc3cc843d0efa27343c888a3015e1b5c5c380108daf1e5439b8451089a06043c646d58a2e219a330c6d711450ede20a83b70f2e10f43be800d0f02228c0578661123a1e3422285551222197c3ac82ef0e161dfa1dbc43d0efa09fc1db8791127e14d4151818d0daa0e1c20a46d580b610a21dbc43d0efa09fc3c186f5035717dc49f853d0a9a0a8c4ed852109a61bcc2ab400d887a1df43c186f5001a1e64190803b035509be20d85171055003649a800d04dd00462a08b38801b00445188787001a1dfc30989cd0f22106c2f48495087219341ca839b0afe264a008ca310f0e0044006877f088624d40b5840f096a18fc00241ab8022003447b877e830310340c04011926a28c43c3826f0dea10f43be80110f2e1e0c3ac83af0f2a10340c08799064229120c0c651076d00460c080110f2a24d42f64011801a1dfc30680110f0a1dec605862f10aa15bc518891b11da1e1c0d5872f0da91e1621e877d0f061bd401d8181087a1df419087990b4e28c422289c8802316a43c280110af228c43c389d504df1e34226873680231e140c0843d0efa1e44006877f0f061bd4008877b0e8e1d6413785e3053225b2137c6f50f0610f43be8791001a1dfc0c0878500221dec3a3875904fe14a431389fb194a0c4c09f89ed1802106c3c6826f0e6d27b60c0800d0efe10f41a985d50c7a0d3c500896d031a28b2008c3cf0c4e0a344fd8ca5027e27b40088103188232524f6c41f128e22cc0814785801a1dfc37a8783087a1df43c8860d01321d643a38cb50ef50606006877f0c1a18a420a8181001a1dfc1bc87590c1a10f43be87830dea1e1442a87910e8e302c31647478e8e3164561831f04cd1e160c085a907860f3c20e88890af10606006877f0c1a10f43be81810f0a18b46058c6b1145060600681810efd148e25c8bd0899f17f418a8287040e187c2a384ce882b28c43c3400d8f0610f43be800d0f2e0c54143873708a2262c291400d887a1df418a800d06b2057439b400d801a176c304860b146227b2006c00d0f2a17b421e877d062a28c43c3841506b1003652387990c0610f43be831514d629243bd87a70f1a003439b4a49887a1df43c186f510bd291e2d38607087a1df43c186f50c5a291c42f877a948f10f43be8315153a29164c587369487124434e48f791ee1dea499c59d0c99003621e877d01a6269c4998799001a1e02520c5a7121528fe26382990bc901c620e83a300e22c842478715014e24022c7c4d7159a12e42c74a3780ee226a518c4530e6d14ce29a8532945717e42fd85568b770a242dd46a78b621a9c2d74a238be61a12433c41b10cd28562f9816d10b528462d885af045a1a9e04286a694170a5446f4a098aaa18b2352c8fd0d4910f6164843c93ef17641f449e7897213cc5be823506ad16363e1858c937f184c4ae47c3847208bc1ab443d8e6e279c4df829f08a211343c6841b0be21f0c2478bdb0bfe10f23e1c9f70e6e11343c685f10836114c3c389cd0f22279c1498781137e0adc3c186f514121e541e087971802) (q (ReplayFast.packedGroup 6 0x1dc1698a370e9e09cc0a480a90e7a183445c87a3001a00ac4eb42d380b2052c3a980650e7201dc227874506fe0b4c5cb8a370c5202bc3a7856b160e00321bfc98114a50b4e445841b089e01640a5875300ca1ce403b80270dda28dc215862d0e9e068c18682d3001901960a58753004e0dfc1bd806486ff0164013837f1116113c58a8b4b0e8a0e1c39a874f02b212e426b8535196a02a439e437f80b2052c3a985ed189e226c39e831b04e605241ac4273896a216c20483b11061076e531800c807300e400640598eaa01643a7802702961d4c0ed873b04e6019658a806484e7146c1c38391071a1d144188125089e17c445b88c3091e03645678743034a2faa0edc14b0ea601643a785f70dda1d0419081db00761ce20edc51b036a22d446c84e718ca245a02cc14b0ea61bb43a0893f0a6a153c006826d00b21cec10388c50e7a310c39c828d121a3194668405982961d4c49f854f001a09b429a80270dda1d040ed8831065601941d6837b07120e0c163873909020dfc0d588e900b2176c140818d04e61cf20edc93f0a9a1bb43a0841b03b60e8c163873903560a14141837f10d61a421bfc6ed0e82009c0d582810e7a153c00688e910fa227439a41db82961d4c49f854f001a09b401384d103b60dfc0148c570903153c00685350dda1d040d588e90502063443e873d044e0bdc39a437f804e24fc0ed854f0dda1d041638739035623a4140887d030610c20edc7450dda1d0426a837f058e1ce40d586c3050a0a0c639406590620cac44580648297052c31d80270eaa16a4376874103b60d8649f87c70a8e14e4191832506c22a0c4ed84570cf5052e013814b150a1cf20a5c02702961d3c30082f505f2120439c4601804e052c3a784b90c1a1804129852f8a5e0032300c60d0c5e14d445f414b96d20034129863b004e160c300873b0cea052c2d84675852618343178a7d0ade29ac1e883130f720b8c418812508c6271231dc0270b0617d42fb86030eaa1cf431d874f16d2003412985b10a6a052c317463b804e17dc3aa86030e7a17242fa85831616003417c852f8c5e305c29a85610a5e0f42300c32114d5076e3a9875503b62d543a7448b8836107c4bf839d0e4e1cba0a5c14b03b7222c227841b11121d120a5cc6f005714d431485ed0ea600ac39a8c7d05f60034615873c805700ac006830905f21ce4084873c8057041c01386ed0e8214ec2a5825314da1cf417a873907aa1d2c48e8b15083602bc0d1802b0296258c15288c906261cec2e681da8297160c37687410c6e18ec30086750da60f541ac814b0915159e2b3800c8df324142f246f585de194c3d146f3888a1db2101c2530f52080c39a46e983e60784503422f8b6e08bc2d746ad8bda18a2351c0c5017e1b92343c1df16921b9405f8bd4835306a40064673802a002c009837489b71644308849109b506c60d8800c8c4f0d5c1288b590e36199c5a0878917da19a22dfc40d0ca212aa295c73907ef114422684530f561e941fb895b0f5e13c43db852b0aaa17b43cf87b30b7e10e41ca8b1f197d16fe2f885170f360c8436b452b88a211343d584530f4a0fdc4ad87af162a0dec22086290a6a14ac21c89bd0a2d15e620688150d5914ae22086290a6a1eac4ad87af162a0dec4de8cbe88732c5448e8441083610e44618b19091e17fc07e891f119625b2278cb150bd212542d388b709670e9425543f788a61e9422687ab08a2110c3cf83f70f6e16441db860f0c22260452c43f7889a1eac20d84530f4a2b9c3da84430f3e11343d584530f4a11445aa87b30be6103442783f7127e14d451144438f6a110c3db8451089a1eac22987a50966256c3d785f70f4223d4006893f0a6a14f42a685410f661884206826d0a3e19ec2e0845715a112ce22187b708a61e9422687ab12b614ac3d74443889a1eac22987a508a217a424a88b7197e1e94221841b092a17fc46e44438bd2125445b83950f6a1e8437c895b0f5e12e4278857f0af2110c3ce85fd099e266c3cd87b30966194432444438c26110c326457982d6103c002452b8f6a17dc22987a5089a11443d0815302161ecc206851f0c3e0d741ac85350a7a153412583250b822d042bf8677151e18d2294c2ef0cc1138630983370c8909c6138800c85d70bac00644db878a1c5a242c30309032f140064447860600321fec4530ecd0fae20d89dc86f3113c3b3436396c21a8a1a6c0b5160d0d061fe86288663112422784b90746318c26d835d06b2094c1288453024a0cc4189873b0e961d4c190841b0eae17a424a865110d90cc63a0874b0be222dc24a82c70eae1ce435881970ce50ca639c86f50e690c3e2408b0c81871d4c3aa87570e721cd432780c2855b08e461d41c9846a0722154c5eb0bd21f120ecc6ff0b2e132428a834d000e16fa0bec64f0b2e181c381834d06c61ba204ccc6f0fe901c60b28852803f01c400f8c6f0c52016c18483f30f3d01c603887f108360ca2038c01f070e01c42ef84eb114a0382038c01f070e31bc314842f00b602bc45183090f3d007e2ae856f14a21074444855d0ade294420e84290aba15bc528841d013202bc26889230fe215c429a8c6f0056138400f817d055a1cfc2f280710bd2112a038c2b700e2200a0bec8a30f3d007e3f8801f02fa0c3c482844913fe1fda0bec7a7106102662ae856f11c2) (ReplayFast.packedGroup 6 0x320f8c1f10019097612e800c83ef07dc0064481840a15ea236c5610019119e2af800c842f085c006405380a600320f9c1f300190c36186800c84d309a400641ff840a07fa213c8a70019088e111800c80af015c006405580aa0032028c0510019105e2b9800c880b15d4006422184420032113c2270019100e2ad800c870715b4006437f8ad60032188c57100190be617c800c85e30bc400641af835e00320d0c1a1001906e60dc800c842b0854006426d84da00320d6c1ad00190c06180800c85ef0bdc0064307860e003217ec2fd00190846102831083c71d4c0f187ff05921f341c18775042232c43d942118806078e00b87b30e121d4c00b87b3042221fc1c1877503c60dfc15b84051102102e190898a880b165c43880d0842308443a941e38ea60e0c3ba88210e52084443f89b110e6102c3d980b5160e10140d5893f0d860a142a6853d1782078a202c37f08161ecc00b87ff08a222043098591066e1012205c9b110e612e4108887f06fe0e0c3ba882105961ffc0a9835908160bc400687f3066227440cc84d708ce188c1eb8c3688170c4c43f837f058e1f3419088810c2603444fe8c7f172110163f08b7488070b2c3ff43e1921a0032108c21111020dfc20180170f660bd422883e0880722041bf86f50ffd0fc61898847066908461f880170f660e0c3ba8153058e08443e643f18ffe11441bf82ef0aaa1e8a1bfc37f143a0dfc47f83830eea27943f382870549091e123850686ff23543ff83830eea1f9c1bf83f111020c6c25243f187c221fc00b87b30e520b1c10387cc87c3181c3fc437f8ffe005c3d982b106fd0eb626689f8872302bc48e438386fe02bc1c182cb0f660b2421343838ffe005c3d980c706ff247447d433393a224fa0fdc7b3002e1ffa0e6c4cd039a07ec0c541ef83de00320e3c44f0666066c25c87d5038e188c26b861d06e21ec20e3c44f08a20ccc3ea819b032609fc4bb84450a8215343a08689035601842dd86b70a42071c1cc85fb10de264a199c27f12ee0f6210fc21f00190896112800c861f1cd4069876c86130ccc00642ff90c6256c41d429597261db213ac37b034e135c2ca89f084cf106c2bc425989e2217212ac45304aa1fdc40184f10fe109564cb8c8e83db0bfc1f0896a836f17ac01e41398972160c58f888f061e0e6424186b90d6e1aac29b85af0b62101412c40bd81860dfc50f40438612003201ec275004e1d5c30382c70e7204e439e8343052600f43a980bd0e9e280c00682f905c627d44fe806f182e2b3c20e8941101e010c1f840bd82721cf40138757017a268439a40bd807a1d4c09c873d018605641ae825300832da4006403d804e1d5c09c873d0c0e193c01e889b0e9d00f60138757068619142bf8647008200f425c874509e6070c4f9814504ca263428f80bd031a1f6a0bbc15f10861c44127850c82730b1c39c80270eae181c09c8735013e0a544a581770ea606dc3a78a03001a31f463d8535083a148c0ab41b781860b1c39c8139004e027c3ab86071416106c445409f8e6a31a414080270eae181c06186ed0e820a94421894b003a05dc3a9815f036e003461a8c7d061a2a4429a85610e9e2b3c0c9896f0d120dec04f809b09ae17240f641b785020a944a5801d031a1bb43a0819704a6257c3a78097122a06dc3a28535139d05de3ab864f183a2bec325800c82730b1c39c8281004e1d5c06186ed0e8205641ae8359054a0c4c1168319017202cc4a5895f001a04e43a9856b181104e600680c302b2009c3ab86070dda1d0412b82670cce1d3c33587fd098205dc279857f0b5a1604326847f095211b423986688187030c1c1873a8187095409c839105fe1cfc17a873d062a030a1c1c255058e04e2061c0c30ea60e0c006825502720e4417f88850e7d0e4612a83030fad0e0e12a8303122604e4184862c8607009c12a88c7027109562d385550eae08ce013873e82731ce409c80c30ea60954314862b0c6231bc489873d060a0c0c3a78735001a151411942558272030c3a98391060a0bbc18186250e6a1cf400682550eae0e0c1d6874e8707121433f881f082a0e0c25743ad872204e4182873505de1cf4181800d04aa1d5c061856f0aba2b3c24884ab01221ee420b42558a6a030c3a9823385021bb43a08233025e2b1c4a582a50e9e06340ca818f015e02cc48a866f0e8a17bc12a84028723215c31687a30e9e294c39e8575158e003209cc1390e7e009c489875701861d4c3148a3b0ac21d3c501800c82731cfc01389130c5218b439f802712261d5c061875302721244567857507be003425a825310f104e639f80270eae12bc255809107be2b3c09c85d508d204d408b8170818717b40618757004e1cfc44d839106ce09ca1c8c5ed0c6215a4529862c8187181c2f6862d0bda0e442b48559159e124425585690ab22b3c24886070bda16a420985b90c8619242f583f90e76030c39f43918bda236a061c0270eae1d4c1c885630e9e15ac006861919d61ce406182f517061cf21c8c5590ad22b3c327860714850c8e0cb83d8807b17ac01e83a3024a0e8c19188b710610e0e24a8830807b27dc01e83238892113c24a874a85a7278c00641bb8ca2125401e414b8a161c92095c1bb001904262ac80658ad20f4202cc5f70b120c8c205402b821204aa013c02702961d4c02c80650e72))) (q (q (ReplayFast.packedGroup 6 0x1dc40be875b013e252c3af80550eee15cc08982a7015e01bc115842e8227173426c853500dd01560ec877102fa1d6c04f894b0ebe0ff415182ab12aa02bc3ba81130856172c30f85350ec61bc420e897f149e00641c7805512860f9c36d840883b305f43ad809f12961d7c18483fd073e01043bb82a3055609f42e580af0c3e142429a85e5037a25fa04fc18d02fa1d6c3b186f1013e178413e81d90eee0a941058665003a1d743b881ab0dde1de41f4877483b3027c2f185dd07fa1d840be875b0ec61bc42bc877107a61d7414982970ebe1b9c015877903b21dd4277817716de162e47e873489df169c214862902aa0e3c2368101149e124438a43d382fa1d6c04f85e307fa1d843b186f110be1d7c14d832b86a21b9a125c2f90f45027e04f875d06121d840be875b0ec61bc410587770af21dc4388824a841705f43ad8761114600740c687630de223c4332803b0ef21dc4189831d03261bbc3ba832b0e2e1b6a04fc18d0ec205f43ad87630de2027c3ba858d0ee21cd4105875f06b61de41f485d903b21ddc384842484171d8c37887750e6a23f45b786e30336064c10587770faa1c241e98779068626fa1e9c5f700b224fc4ed858b07a613ba04fc18d07fa1d840be875b0cca1dc40cd83090ec61bc437787770e221d7c04f88fd00d72a5403582288e2f1a845b781cb0b751c463bb8573180212dc37cc06f0a6a2f42377c7630a82266c3ea80110c4617ec1eb867b089e1eb2332c3fd073e144421b85790b5a25a42b685350eee293c4bf893f0c3e22643bc85f50ebe165c37c458d8ace1c3a1fec3fd0565132e224876687fb19944b3402b86b600aa1e9c4570c690d6e301831b02f105f63b083fd02fa132c14782c70a2a1e2c3ae877906120c844b2882f0eda15fc60a89fe82fb0b1c0be420b86fe01ba0bec75d06120ff41e9835b06fe2a7406084cd0a2a17443af817d0bc2082c3bc435b87a60ff42d487610de21ddc16384cd06b50f4e3b080c10ec60b1c39a875d0b1a1bbc3bb83d311e21de2377c2f50ddd1636163875d0e6a03042c6828d0ddf1d7c4d3891d0ed9163606082b5036615964bf842a87fb1d843ba83fd0b1a1d7c2d1877705ea18342b2828d01820ad40c681b3036a25fc3b8830914fd15963b0877507fa15942d1c2530ec61bc425345658eee1d843ba83fd0e6a1594509458d910e33322b2c28f0996145c20d89ff1802244c615875e87fb1d8416387350eba13343af8315050e269c15d876d019a0ff2266c6d3043a030606080c91191104620d85a287fb106c2d183fc86b71d74103875e86970cdc3098591103e191c266849904bd0cae32884c906b61dcc3248611149e12641c184090b850c2628b82b392ca1db20ecc07706fe076213ac2c90eb909ce18f868284cf09b4342424b90be1d7a0aac5eb06950396228826702aa220c125807b0f6e039413a41a983520c22133c2671079055612588970ef205540a988d11226052445082728497092c1594267881a14641c38c070f72256c4ac8bcf06561594377424b889a20f4432895b08a220f422688650ac2099c4418877049609d641e8451089a219415e8877105216a420888a3054a1de450a880305561f542c6424b907a11442268865057a12e42b0840d015e02d43bc8a151006216c255843106ba01c4247824b04e915862268865083620f422882bd105216a403b85f31106200c38880af016a2f4c3bc8877168a0274218899107121e3c3f5856105ee077c48c83728e2311442f9880300ee220c41e844d10ca0af441487310b52256c43b809d11460a9435a85cb09aa187a384c8fd13121b6a1c9c42906a20e4c1e1840902862c1425a46db8db62f8c51546c593661392354c4b909ae188c30f83d71455020625c80808b1b064c0cd84b918c60a144a1866f0d521b8c34f81c901030d5c1ac8b7d01022db20e4c723039213ca04ec7d50972318c5a2899d11d20aac151836b10d60a0c04e89430d8a1b8c344858d13ce27a427947038ece1bfe224876c8deb0e2421442fd85e20bf43e94625883a18920dcc0c90372268a300c5db05e205cc335897e84ab180415a81b912fd08ee120823b043d03ce07986b6801b095400646e98dd20032343c68700190816102892080b7081402d409981320032363c6c700191b4e5c8800c8b87170c00646cd982e00320fac1f5001906f60de800c8d6f2f5400646999172003233aca5b001905ce0b9800c87db0fb4006466b942e0032135c26b0019199e63e800c823304640064437886e003232ac74900190ae615c800c8c9b1f74006421d843a0032089c113001901a6034800c8c972d24006463b931e003206dc20501b515f6102857c87a708141e944fb89f60032312cc6700190eb61d6800c81a30814068461d8d320032300c90700191746668800c8b732fa400645ad986600322cac655001916264f7800c8af72764006406f80de00322bcc7fd001915d661a800c8ae7308c00644bb897600322b8cc05001915b6456800c84c7098c00641df83be00322b5c9d300190096012800c8913122400643e387c600322b1c81b001915865ec800c8abf27f4006455b8d9a003229bc2051235148e2e8800c84bf097c006450b94ca0032283c9c7001913364f0800c898308144e5426184c20032252c9f5001912164d6800c8907249c006404d809a) (ReplayFast.packedGroup 6 0x1dd407f87770c0e01043b8805500ea15144eb875b08b2116c22a84b90b9e09f4064841b0bd21794089844f0ece2e9c4b54113839e13c409240ff8ec2168c03a408388b6115406d80830c3e1dda041c64f0105036e03a80410ee214d42a78c090eed03263b68449088a116c1d9845500ea01043b8805509721d843b186f101921dd42a2894902fa066423e86cb186e135a064c07500821dc4328808311e61dda041c8db0ab2337203ac0750106333205dc41d0c01020e041877700821dc405d85410eea14d403a87610ec61bc4267875f035a09b424283e1018102ee020877100aa12e426b837b162a0aca041c94d0ec201d402a8619153a23bc05d837f0eea020c542875e817718644a68075153a23bc3b0805500de18c43af85ed150a1dd204ec1f503ba0eb2040c5db0c4901d6020877100aa12e43b087630eb602ec06480750faa027436d8b4317c61a8433486770d561b8406d89db1262188c1518541032602040e381c881b71bc43b180410ee21b6c06d861b089e14841ec40db80821dc402a84b9170e135a04ec0410ee21d6c06487d50176015425c876301b6027426b862307ae19ea04ec75b0176032406d80410ee21d843ea80550ec614d42a0854d0eea19ec33489db0c421aac3bc809d0bea020432883130fc2099c38140db80ea01043b88055097217ec31084590b9e0a8424340c98eb602ec3b080410ee2015425c87630de21ddc06480830ebe00ac3bc8607010e14d4202846d0226135a064c75b01921d743bb804100aa036c17c85730496298433140db8ec21d6c06d877500821dc43b186f10ebe22a44a58177003a064c2c5867081b71ddc3b087630de20dfc34c875f005630243bc40c98eee1d843b186f110be1d7c041c2f90c1a020a05dc0410ee2015425c80af11521d7c03a87770ae61be2041c0410ee2015425c852e80eb1cd402a80410ee2228c3b182ab054a172c37880738c3e135435a404180e6020c05780410a6a0c443bb807510661d6a03ac07300820c443bb841708ce293c20e8535010604ac060828f098e22643af861705e207cc51f855f05ce062c18982c316fe04fc0e1875d069e01d415f4041810601cc020875f01761d6c06081e507c102ee05d875d194e020a020c0410ec202ec3ae8083015e01cc1438315057606c403a88a90eb501d606480c1061e0ae414784c70ab62c742f485e4808302ec3ae808300e61de403a804112ca1d6c3b6812b0182106c27584e7051e036c1c389dd0ebd02ee04180730ec2015405d877900ea01043ad812b01820a2c27380db0ebe2a141f6877481f724fc2fb86371382115c1df40db82561ba2020c0750ef2020c05787610ec61bc4015875f055601040c689870ee901d63bc808300e61d8426880550ec61bc42e984c5098e03043ad802b0ebe01bc3bb85f700821dd42ca8589124a049403a845511860a5425f40bb810602bc0398055017612dc2ec85df098e03043ad88a90ebe0cac1a185eb15d21b44050821513e6070c0f084ed070e1d9c09288c3072e1db205dc0af037a02ec3ad88a90ebe212420f80ca817717ac09580c105160ae42ad8b1d0bc90106039876100aa1d8c378877900821ddc591893f0bee01644ed87c70a8e0d84541846b0266057c341409f833e000600080ba810701cc0d889150ece10ac20d86fe80a30a6c17082e303de03fc07d80790a460464028822680e71cd4228876101061ddc039875b00aa1d8c378817d0eea036c4ed8769013e115c5c5875c81b71de406d81cf12b604920bec253094d027e3b080830eee01cc3ad87631762276c3b4877508ae270418d875f01b631c404f40db8eda25f4265408380e61d6c3b0805518de1f043ba825301061de42c18a850b621d7c17a89aa813f106c2f8891d14160302041c05518de021c520855d149e1ee43b38125039e1bfa039c07306f201cc4ad86f280e70a7c0398775146e08443b087630de2036c041835706261cd460c815b0e3e1ac435d8317013d05860b081299832143206dc29f00e61dd451b82110ec21d8c378835906ba036c49e8c190e69036e1898319063e0c9404fc75f0eba1de432885eb01b5020e3b080730eea28dc3bb87630de20d54041814d0e69020e126893d1832189a039c761053e01543b186f104a622141ae84a7029204a43bb8c6f00e6027c2a5853b02fa18bc04389570ef2258c2c183d50eba16d43b682930106106c2f88b150e661154507417d84061d8204fc0550ec2094c1ae8149110a04a43b186f1094e1ddc0398c6f0b62160c3bc8203010f169c31440738ec61bc429a855d0ade16c42db8a4f0b0616142c083fb08aa1de450d85a709fd01563b087630de205f43ad83fd00aa01cc0c68195031e065c3b885250a220e7c29a89690dce025c338808704a622141ae85b70b6204a404182390a19021e0be875b00aa0ff4039818f0ec61bc40ca81970ee20e7c28889690dce025c33c818d0a4a1dd455687bd0eee084404385370ebd01ce3ad894b05460aac3af85cd015e01cc3bb860d013e1dc4501877500ee18a43b885350ad2156426e811393d6293a04fc75b12961d7c03987770c1a0a8c142828304fa0aac18487630de20e7c11889ff12fe1db400c844d0d1101ce15580af0546172c13e894b0ebe0c245a2861f0ee214d42a4839f0a121dd42f280730e1e107c362405583b2)) (q (ReplayFast.packedGroup 6 0x106c2288971106a0f0c009855510722664214843b03da045a039c45110621254010847f083625c441a83c300e620ec009883913322a1c3ec806f196a0322039c45110621254010841b12e220d42fb80730a5626644cd80c7107101ce2288831092a00842fb849708fe106c4b88835100a1c341e088f5101220e4130838308120f640398ad10b8101ce0398514818f1254010841b12e220d447a891d018e010420d896b092a008424b826107c229ec3ec4117888e0326501852a811b0b243df400b88a2002c24a808d039e04942c88091095e0fe440f85a10c910236228800b092a17a42c8811709b6183c043c4ab080e0f42005c4510b2218cc1a9844d1062049c2958415010e218c0058607001a218433f8bc510ba242c3dc8a3b12e5021e22680c90fbe20c422885fd010e12443dc85bf10ba266c4304087889a11442c88831024e14ac20a833b01921f7c04381a7104610c2043c60f010e02342cf87730f8a174c2ea888910ba33ac25c81f10a6610f209ac5350a920422064c4510b22113419b86130fc220c4165852b034603240c2813503f21052064c451089a0b2c29582eb05da010405a85910c260cdc3f088310a52218c165852b0192152441940c99062032443041a38b22184c19b87e10bc60a6414d83510dd504d62c88185026a1754154813719d6222442e413783de207c03441358b22138412184c10695049e14f811b859614aa00dc4510cf6155c0a980b5166e0a94073801b1285045e2c883b6821322244ad81a90bbe107c0de86ea811f113422987e30fb2256c3ef406b86a607ec047852b08a601ac2a089551336004459183710c46066c2fd83d70f5901ae22988fd0e5a20943f4806b07b1023e1a981fb0a56077c020815302ea02d41ae88a3054a093c2e585cd050a0aac4cd819b0e5a20944f48679043a13d435c8453089a0e62043c5eb06920232036c5ed0026182c00a8a0900da0d9c42d406d8bda004c44d823e802b01b400a82cc80db021c2f680131136005430583cf0786030c20e83410c5a08fc4b088e106a20dfc206885b121e12ac0a4811b0926118c4ab81a302e201b40ff82e906260d6442c4087810e004c247860b084211a42f684af022e18b2043c013091e182c21084690bda12bc09a809102e100562f680130c1618b415888e0802717b40098109068218a43188409002a021c04784ab132204ec4a74087821217b42328340802b17b408483410812005404340df826e0abc48e80de810f14542e34065905e234c28b839c802b17b444d85ed17560054206800b0bda0f442b4851f0479005600585ed024a00541e88569137618c431485db00ca0e4c48e88c308ca046c2ff4065802600541e885690bda18c418584090ad2002c2f68465095604ec132812702e100562f68baa8027004c2ac86090105004e165852b00ca142c2f6889b0016008413b86850606114c41888350836065c595400b8c0e021c2b48203041616fc24880150016004c1bb891e841715a4101820b092a12444b9844918a5082e30385ed0d39080e3038559010d07d608c81af043d07960d785b883c3031c02041dd96822d642a788690582187c23b81990b921eb426b41d988362f4a0d4c3870f7206a20e0c2ad02661a9a090c97f12d900b60ef82f7044a25b44bf80c500a6192c2188071005a08ea072c46d07a101ee1808040804301ec3db81c104fe0a9415181dd00f61edc01084d10eae02bc05a8121008100863ab80e5110207740e0807b0f6e09fc4148731110607642a080110c3e2554152802106fa17ec2fc819301621dba0eec87700f61edc0e0827f0546228c0c680af122a20f20e0c9950381072640e851103ae0e7c287875112d2122a0e0c83d0eae070422681c883831d5c43b81dd01ca078c03d87b703820a8c5998a03050214d403787ea83bb21dc03d87b70336064c0e087d110521cc447e86790cde1ae434f8453089a20f443283990be210e41cd84b9046d048643b807b0f6e065c186818d03ba015c31d81230242097438941dd91c209ac3048bce838320f43ab80e503c6220c3e881c103ba0b2440141dd80821d5c1d181d910ee01ec3db88290e6207740be86c683bb063416d41c191061d5c07281e30746076443b851d176e22242ef81c112fd076603d87b710521cc41e04099813201020e4c95b10c9063e0b6804082bf1d544318ca30fd1044e0988b6680eb097c1b44041808209d44b2876d083601d41f9875a81ff0a040d540db8a3e10d2064c657081a212c20a40838aaa18a203ac2cb0081015614788de80831d84020877101061de403a88f50eee253402a8cab0eea17b406d80c90c7224dc2fa86030c5a1d7c17a88b10eb5032602a80830ef2253406481490ec201043b8807511ea1ddc65587750bda11fc25740db929a1d84020877101061de403a88f50eee015418d875f0c1a036c3ad8bc513ae1dd429a86ac81b71d84041877906423332064c76106ba1d84020877101061de403a88f50eee253402a86f104a60d643ba831b0bda1d7c1988c4f06461d6a041c94d010601d4020877100aa1d8443487770c0e1fe408980c90eda275c3ad82f5058e1d7c3ae89a70e69020e04180c900ea01043b8805509721d8c26b802306f6036c58a86fe81b70f5c1c087ad0d661b2c5ac847a819301d402087710a8a036c3ba40838106) (ReplayFast.packedGroup 6 0x2d401987211032023c06b802116c220243f1845308a21134005806b10ba21d42fb805f0b520d8402e802d08c213da02fc72116c21f8c035887502a6017c1ae40d7811e02dc228801a816f181c015408f806602dc04780210197114c228844d04b2002a047c03310321c840a980b5011d02de01988190e42054c05a887508a2114c226800b10ba01fc010808f86b20d7415588fd064a06540b0407f90321c840c0817d10e500ce0a9835d016a2c1c226845100b2054c05a83530066005c00a872d104a006c0108809054a0d641418285045a0c9438e807f0556039c0cd868c806711440a980b5115204c4035801b00660082035c60d0055017e010815306b20c945b0822d0e3a01f403f80b511fa039c088810d01ae11bc347402d841e00bc015829f00be10742158351005a0104065815316f200cc247885c805b0a7c016896d115201ac3f1405f841e00bc015829f00ba01044058121174e22a4035803080bb054c5b0803310ea2064390885d0f921f8c2fb841b0be20a4c1b081bf123d00ce02c88250e5a05ea018c85d0f921f8c20d85f1108100be3dc80370211006e229800b089a00bc0848453089a002c019887510321c8442e81810062106c24a88dd019a083c05b85390a8e0e4400d403380b2209439688630836073c09a8395030221fc019899311fa0f643e185ab16de1c7c1ae403389720164396882510fe01744a4402f88a6002c2268535005e00cc02c88250e5a218c244841b039e04d443f8395129212e402ec1930336264c27a88fd0f86196c24e82288067114c005802f006e14d40194037882e119c1e84033889a21d442e80318c3e172c380402f87860f3c3dc84910b7e15da015c0e5036e023c015802f08a2114c226800b09e20372017c037011e0dfc107853511fa2ccc1b8835d0062093c1148a9508a2048c2d38675005d00c6019803118d6039a01bc15d02a6048c020402b81ca06dc047837f041e14d420e802100562ccc1b8805d006e00d458f8157083a114c226800b12c20d4438c86fb06e5017647e8b6f0f26017c02e8228805706dc228802101ca06dc04783110c3206f4015830d03761f8a015c721103200aa0dec311083a0a7c404844d0bfe1f2406e848f11f1023e333806f011d06de072802700421d043768619036e1cec0de831106fe1d3c3a9885f0e8e1cf462f81a2837b009c01081b70e761d04376806f10be1cf2072c0e5037a023c37687410e7a009c0f68020811f01045b0802f011d07b60db885f0e7506f617c86cd07a211b403740e58cce15d407241bb83be13ec05f80c50795068e020873d030613ea0c2c60908da18ba0bac5a7004103ce14d80f28173031405f8764816702e4059876e806b00cc01a89a90df9000e0ba821d09722524011800282c32ecc49e401b803609ea0a6c2f7008104d62cb839b079104a6179804081f717dc30f862107b603ec19286b100ce04a460c86c90db20d7409a815308f103ee2fb862106b203ec4c5814d02c105ee168879311fa2dbc155417988a2009a0b6c651004104d61d983bd0aa504a6094871c824f1ee41c3840d0a32301c4ac86730cb2177c4b840e380b22064229844d0016256c408405988a20164229844d024e002a02cc451089a114c0058353053e038c2a081fb026a01641ec413582da12e463140e388a2114c22680e3002e266c1e085cb0e021c62071c135089a187c2fa85f70bfa00840dd895d0fbe0c4c1a180e30f8905b615e8718826b12e430f85cb054a02c463189890d51016647e84d30a7a153429a8453001610342d481930336065c226812704da147c13385c10ca215fc01085f700b2202431b89db0c6a0c9432d845709e61af2093c36b1022004441082bd081a2d14136851f06da240c1b841238c66169c25d40b78bf6266c05b8453001611342fd81350c3d046e24a8020816f02dc3f185fb08aa187c29a854916862d0402081df05ee1a8c34386b702ca046c37240b78246252c0938317077a0a042fe87211032188422e8459016e173c16b817b0d4902de14080b70549049e390881902f900ae0158020824717f4390881902f1046e08c857a81fb02d41f28040818f10ac57e82548153048c02040a78b32091428140a18432108a039c8b50e1d004e3a2800b906201cc512800b0042004c2958b4b0082028420587f08143046c009c073144a20c41c888a2801701cc51280131062106c228800b0bd212540e788dd0fe2049405385b318a6183c49987a70626038c295407380e60236163852a80e701cc418841b011a20d43bd842907221a5445487d8811b20c400984d1076101ce41885f10026106c228891d06a210a44b5896d01fa1b3c29585ff0082108c461848f024a314c4c18b610fb1004e418841b08a20f0c04687f100e62404054883b002620e448e8351085202bc05083dd119212ac00285a701be00842f888b7024a1f2c3ec88a914f630ac29583e3008102a604687f100e620c420d845112e220d4402870d018e0f1c5a5852b078220e42048143000a19442b0814911ea20243df85f1084622dc1ba81df01521f62063c831083602343f8807312021144063842907ba045e00282c701bd031e418808d0fe2106c03985ff12010236228883100160084063883b0236106c4b885f7106a266c41c84090be612d40b68041016a228c04640c79062)))) (q (q (ReplayFast.packedGroup 6 0x1ebc164874f0f9209fc32f883501fa0a9214ac39b047d0a2e005874e815b02b416587fa84f302e40e782e103da230406d4275851a06da08bc0570151039602986e4809f04242e2804f08260392056c74f015a002c226845110ba062411f811b162a0e9408b40ad8e9e02b4163840b0f9102b63a781e1089a02b2125c3130642020202ec05d0c3e14d41f0896a83ff02e40c281fe836f02e40db824a83b7038c0ed41ff829a03c417140e581b6042411e81ff01c9020605c82f1010106fe0df800684d7046c0f6422f8bc607ac148828f045e2322132ccd90fd108be216800a833b1774021862f0a6a11b40f184d709be2b341b883d1097a067422a86970d0219b41ff822f0b1e16ba130c10903bd09760af87e9062a200212cc39f01b6239424081bb01a213e4120839c81cb042407281de849707bc170405980b2013402983350abe1d9414d80f5147905fe3da80150ea9009e013852b06a600541194027804e0d4c0a7c00b046502b648e885c8103053c3694027815a05e40bf8081058e1f24190898b004d05fe10781e11386031e57e8cc6810301b40f18081041e078412388e108562bf465585d502fd020603681e30102094c4b18827058e054c39d40818882010c063862f0182020429a8027085229ec1bd84d7096e172425c867d099a2e320bfc8370862069c4e184410c5e0ad4293817f0a0a0e9c280424783c2085406342438bb625445c0414f8abe0302056c0ad00161d52056c875015a091c1218358815b092c3aa8259015a1fa418d8a8714de0d64455847f10fe05240a740ad83c20a3409482b5031a261447480f506f62ed4056425983c2178c163841b083e1f3c4c2832102be095609482b48497090c1ac824703c2238448e842b08620b1c20f81a707121f3c1b9898502be0744540424782a61d52122c4510ea9090e1908c3e8483046c0658020847f046c06588b6846302ec118423d830205ec03c42178a3e10342f988cc83ff036c2ec80d701a219cc27c4145874a258209ec1450279079620881e509ed07d632e8b330a6a18ac098820b161107ae00a83f6831707cc0c5822a8313032c08d88ba81170b9c23184b10116141c0fa880e830f013402040a58712029417382e304820e1c3fd837b194a069c20e8a29028e07ac102857d03fe1e8c0c480e318020b0c0c341eb814a0b9c10b81f30dee18743cf873f083a28a423f80a505c60c4c11e880108a2270400b40a5901a02940f5423d8c5e14d438584d7075612dc25c890513fe216211dc04d015108e6062897e844b005c1124237817e031437b423181e6077a115c14d03e601c407c82e68453106c4cc83b08407106c20884f701260514470820283cb05141014047808e103c04ac04d012901160a680f101ea03e408c80710dee011402981e500f205ac2078094831717640c542258042091c0f6421f895e02440b28078843309945ae41718806170a08fc40d10b6147c255813b002e09944d781a6820f041c0b84103820e040a080c1070201010608f8040823b04740204215860e0102109c30d008105960b2804082d705ac020416382c60102026c04d0081014e0298040818b0314020416982d20102108c2ed0081083e185804084170c1402040bf817e010202bc057008103e607c804081e303c40204115822a010207bc0f7008103d607a8040840718cc25041f98c6616920f8c63309450086321802083db191c01041df8c8a00820e7c649004106fe24c8020837b164401041bb8b3a00820dbc345004106161a3802083030cf4010417b867600820bbc3490041058624d802082bb0cdc010415b8c7a00820aac339004104d631f80208247166c01041218b260082084c4c9004103ee320802081e70d0c01040e58cae0082071c64f00410376329802081b7165c01040d78c220082068c60f0041032e2f48020817717ac01040b98c260082011c4b90045028614b80a0801b1134006409d8342027205bc36b0f59027e223862c811f17dc31b407f84f2036a038c2990cd501ae13b8a2280bf25fc495405d851a02ea02cc4471661002e229800a8067200403681e280630a0400a8177054a0a8c345869b003a027a017c6c10d7d00b60388040803719c449e40178922008200ac01508a61144226800b024e005c017802d0036038c4ad871902f900b63dc888901c2177c057889280370054229844d05fd00561a9801b005a01640cb8a03002e114400a8453089a20ec4318213057900b6228802d008200cc3f1801b06a600c42d4801510ea017c0108ac50c260174068405f8036017c126825106a600c400a88750b52206439080fa80bf0d5c01880330fc62064390801b005a010460c85a90e420d740ad871f0d621aec0108ac50f92184c02ec155111a17ac4c64031889a006c439825300662064390802d008200c425388748063217420d87e30e6e0bec4b6862f0722266410283b1174e228c018403390321c8400d805f089a2174229883508a2032c03f88748037114401980b7003500ce016804100420174019828100d60c3401581850c160f4420284c30ae101ae02c872d104a0d6a019c02d0082017402c845100d61fa417b81df017203cc019876480d700ac035844108a61f6202ec451005a010402e88190e42017e1ad802080bb1f8c17b81df0d4603cc372803380a6192c0f28070805b) (q (ReplayFast.packedGroup 6 0x3cc0814087837a021c07d8268810f03ec06f4007810e00a411e816f037a0824003411382621e72003c0070052057402081e3020b04f408940078052010400380fb859602565a2852a800f00a40de815d030208f40bd816f012a013403d8007030e02a40518105079e20fc2134095882612d2043c029023608f40b7815d008206f40438095022617f44cd8140812b01040148087089a0b2c0aa811b01f608f40b78181000e05740de87c50fbe1eac2fe899b03c6104c2e28ceb03ce0252043c35f0596055407d823d02de057439d873d0e7217f44cd81e319d6021a03ac1bd0172084403a81ed0bae09e20a4c18f04220da20a1c123042d040e0de80b905d604dc17082df0536040a0a0c44d0016216c4304129878a002a090c4b5095e103407ac11b1061037e0c7807b06d10246257811b002e218c224883b105a2ada044c0db01a206ec0ef408784e206f41b48181047a104c16981710962005c56740578236062406f84ae80530104043802900da078c02b80891372030a044c91302ea050c061802b07ed015e03681e3122605d43168213041e0322014c087005200540448057187e1ed2044c0870052015c04480f502a6047c0b680910aa1047e41381e281eb02240438029002a015c3da822f0082078448e80f503c605b4094883b1122147c20684310242047c2de412988a600a207ac1e10a8a097409480c7056a06340d984df12fe2c9a044c0870052005402b87b5045e03f40a98359056e092c1324057810e00a402080890a9e015c00583a306e2077202bc087002a0104295822f03c2002c44880f50862107c4a3837b0712201c00881cd03c600b402b408980160e8c045810b03c605b4044410b80220dac085408b845e005407e852a805300a439d808b18ad03d60f0842a811701043aa80290e762d1462b86ed0e8202cc3a084250e7a060c149814d019e013407a40298dda1d043aa8041010e00a4083852b02fa078c0b6808b012220c41d181dc81171d04376817d03c605b40f0891d1062103442d889102ca048410c4029810e1d54376874100521ce412383af03c6081c136816d0e7a310c040824b01720a343698275030a0d640608079029207cc045807080531d543768741008202cc02080870eaa1d04376814103c605b410381830052099c08f843080531bb43a08755010e01040a0820700521cf20a0c5410022266c5fe83af054e00ec1eb85fb0bf2095c1278272820f33ac02040fd842a07842e84029829a060c2188afd0052033c07ac16b0151033e0a681ff036e01e2043c04101fa041c043817502da03d44004087819e0504489806d0c5208143be811b0482021c1144141820e03f402088010efa024407ac1e3058e1c1407a879e820f03f40678041020e05d44008b450281041e39f80cf0082041c489806d01e2078c3cf8453178a216414a87f082830b1c3cf41078082033c400854f01fa02ec3be811b043e05dc0f685f50c3d03f639f804101fa05040ba816d1002041c0f1414182821df408d823f09662c52043c527010d041e3f68453021503f63dd873f019e0104675879f03c2247442c40cf819e20040ba800d0e7d03ce00b81ec819f03f407980410e7e033c3ff816d01222162067c541035a0a7c3f6870511321f4c17e80b902e6187416386f70f76000c2af8289019e30e207ec24701e7010438287ed0f3e02cc07940f58a821b7c4aa40f380821cfc07987ff01fa002a079c73f0f3e1c142a088990fa603cc3dd827f001e114c4aa80110c4623f40c982e481e702e4115814d090603cc14981ff05c601e407a804d02d61bdc06280a88167041c361819303362d043ea876f0166316a0a1c913008618b209ec5fd133504ee06b80d107a1022620680890955041e23b854d0c45022642d840d0276041c00b808904be04841e881a707060f9a048c11b0312106c0a1827707a2035c09e84af0122041a13bc0d10242090212fc17105a60f42118c0c30ea903f60b6885b081a05940b584ab00f2005c09181710b860e0c52840f1841e18b2074c0b9046102b605c822a80af05b442d404180ae1f2405687af1146010405687af016a1d3a02bc0ad0f5e0b2415040418f0a015c05687af00821d3c00a87fb031e03a42f980e481d303f4199887480af1d3c22880570e9d039642d800a809f09dc28a804e80eb063c0ae8211125d015e05687af002a1fec0c781bd052e12ba027c1bd009d01063c280ad0f5e0a6402087fb037a17cc02b87e300ea0c9c074405785161fec0c7807b01ca07cc2af81fd05be185c0788a5504be015c28340e581ca02fc06286e4851701041b287fa81d31d3c43980fd10ea17dc05687af174a03a2020c0ad0f5e0a6402040e5829a047405480f501c901063fd807b031e01a43fd804100eb0b243e440418ff6063c020887310b60a2a020c0ad0f5e03f443a87fb031e01043f18075062617f4535874f01d31134137885c80eb0c4c07e8875015a1ebc2fe828100f608f40c380e905a901063fd818f00f6010403a833500d101d60268187015203e407a80c500e21b92020c18f029a185c30a8a5500ae010416e80f100e90a9e00a803b06ba0c7418f8c130b6d03f605687af01fa0a863fd8299802a1d3a07ec0fd0f0a1552115c299045503f605687af01fa082c17787e3050226943a742978236227a07ec353015a) (ReplayFast.packedGroup 6 0x92016c0030466004413685f700da00b4012c025048e262c02e8c10805b000c02082bd0972106c219801104da1eec016879f035a10b412380530fa6187437b83e10a6a323426b40538bee0c9c1438052805b1eec3f68041000612e4631827f03550016001803d0466001400a808c800b078c019803d000602240028859046500161638003046601b40028025802a110a002c041057a12e42f8851f081a000c008826d0fda1c143cf80b301fe1f4c149814d000a0c4c252808b072a13d40e182c5004a03641ba81a10315001600185f70022023c31c857f08fe001401681d300d1022e45b83a9091e069a044c003007a053a03ec7bb00fa1f4a034c33f03de0922029c5cf025e0b5431c80eb01da106201ec1e30be6000c01985f7007a085c45e83b4807b00f4165800b0e7100f601981e30be6002c37687410006004402080b301fe021c03d818f0e7a060c11d83348067078c0018027006601b43aa8a2700da00442f9840d00d61224255848f0aa10046001803d002201042a2893e807b014c01e8068810b17bc286866f0d42072c5c4407d94720fac3fb405380fa014a040c2c70f75014e0298003004e20043f8803d002201042a282310882216403fcb15192e1e9a01ec03d00fb0b2c029406988a608c2029c52b0022280c020404b84161982008c04b03c600440018027006601a4005805280d300442f9806d0006103410b806b0afa149c42d84ab034e059c58a81f080a708c4008c011059600f2008c52b009600440298231069a0102029c52b0022014c4da800280cf0b2400d4053800601040cb81e3003609144a581f4802314ac008804b808223d4001400783ca001c27b401183c6000c013801100da08c440085f3031e0392008c003004e00f408382c9002100f6001801b88a208ca008c7cf0416012a003c4630239000e00182cb000e114400d801100821ce43a0803b8dda02ca008c00700221ce43c0802f815e22a40c1401b803602243aa402b81621a42010c0db074206ec280401b8022000c06e8913013d004e06680d30822218a008c0030596001c02080110a562d1412240118082001c2958451007a33ac39d400d851e0dca001c091000628840034003800e004c0018159104e001c020800d0026000c0f1801100760e8c02982448023078c1d1891301c6006c00885350c51006e07189130a3e036c0848069004201fc0a38079005608640538145093d00460ac84b912920d741ac8199041a0934128801b08e6318c26b862907020dec2b485590d5e004403380af025a043200dc4b902b20d644a4819103320834087811118c60dc4096809b003500360018007008200bc006817e805f0104001852b002a33ac01e80228027001c5028041005e000c003807d041e02040f181e1018e100400981e1172d020648980e301e101f60038041005e000c03e80c903c501f648980e30c5214d42b4855907a214ac00a89d701b60424222802102c21d2a017c003000e0104122802f0019014e2a787f30c3e188c0cc85fb0bf211c405b8a3480770424015888a805f07843c0402b906e052a011c73b002a1e6a006c451168a1ce2001c00d1226024400181e303b60062001c091001a001c0018023058e28ba011c913003300ac295401192de267c577842e80070244003800d008200440ac800300860be46798112800702440038011001a244c30c804117060064366802f00760f44581862f0a6a2d8c0208007128a0dc420e81ad056e244c266824b010205cc30e8485051a12e4631802314ce056c09a8909162e000c45d82890e9a0aec06a874a807706b401d873d045e0ad404e80c080770f3c0b9861d00e20f32017c6190a5600665c18159059e0adc13f803518b22bdc3a385ef07720eec302836e80230244045800d0426024400385a912260104366802f005603f41948291051e0dec1b980190339003600384510eaa02440038041001a078c136844f002214f42a687410dda00ec03e80b318ae1cea01dc0950dda1d042a6853d0a6a0f640c6819b03262d0c36d876f0a42025c2fe861b0e7a00ec029407d82b20d74553822d08ea26dc57b8b4304b6021403e84a90222043c222809b01de1a4c246403b926225dc1518193033609ec36d868900761a842dd831d038e072a008c0ad0e7206b400884750c4502b64ba86230c3e066c238846b0b9217e405b84d6812b1ce40d6801080a702b40a68227009a014c06782930e0d00360488007008216a4256800d0e7206b4227810b00231bb43a08b2d058e1cf4267873a801b1bb43a0854112ea004430f8bfd001a22640cd85fb0bf211c439d873d016e225407440918e7e0226228800680d3036c130403d817600f2017c02b0e7100a605f80c5119100364cd8bfd007617ec2fc8471063e00ba003c00700da244c01481bd0082078c16582c9001a01a4177835f06ce020c102852b178a036c044829d07be12d203ac1bd00ea06fc0a440698052001c48981bd0c5900360038029037a030c1a9800c800f00a416480070f9e00a416587b50eaa01a465881bd031e1134048886301a2032c135408784d2037a034c029047a001c3aa81bd089a218c08d8128800f01a40f18007005206f4043881f0246050c07a81ce810f00a40de812080d3001c0148041010e04141658087012a02e40de82eb026e01a417081670bae))) (q (q (ReplayFast.packedGroup 6 0x75c05680e301b2008406b8070801b001c00680118192038a006c007002200260068007002a143c16481d7018e02b400480a901c601dc29688a5002e016440b40178a1e02940658051073a02840444011859208ca003c00701b6029400880c900ce030c0ba80430c5a18a402b805d00da0e74024829f002a007c61e820b053a005c01981ed0e2a04fc0394049819205d431480db014a02b40378049014601d40e8801700660f2c05587148093032405280ad00de00ec053809b00da022420e8ad300a9001e00380670086002c061404381960314058802780da0f4200fc01f0f75008e06a80c9008618ba008c00d053e001c03380270092008c39d87bb031a0aac10080b5002100f601e81e2809306344ce4027801a0a7c166804900ce001c0de809f015a013c013404980ce0034003829f059a01240de80db014a02b4037806901ae10740198017120a07b4234818100e702ac0804049837a027c06d80a500ae0e74056806f01a2012427e81d106e5019e4458a210836024c06f4007801a001c0528233002a02b40378009114a019c2b2406980d202540444007801a001c3e7875500e6063447583910aa101ce004875480cb00dc0054009813e002a003c007001a00240c68065133a1cec228803714490026003800900cb2ec40f140098bee01ca003c00700f203640068755001201945b087e9014a02b403780d10eca025c14d89ff0aa1002604f800880cb027c05280ad00de01243b24009801202b4134809500c901e60698535127d019605680650c9a2d440fc4049817e03440568095011209a4052806f00f603dc08e816302d2012403c81d503d1015602a837280e302241e8805f00e1000e04c800280e701cc0014037824e000a018c03700050016002803081c7072400140e190ae000a06fc1d9000503760d4800280ab015400140d98362000a06ac3110005034e21b8002807300e400140d18caa000a066c6d50005032e1f78002803f007c00140c998de000a063c45f000503163dc8002817b086c00140b79112000a059c38b000502c62988002815b144400140a9903a000a053c525000502961cf800281471cac001409f8bce000a04ec0e10005026e3f28002812f1a5400140958b5a000a048c595000502364bd800281172fac0014089924a000a042c95b000501fe2ad800280ef1c9c001407594ee000a038c4eb000501be4b4800280db1574001406989d2000a033c1a50005018e002819e80bf105c001405d8ade000a02cc4e30005014627280028097139c001404589da000a020c4c7000500fe2b38002807b146c001403b836a000a017c385000500b61c38002804b1474001400d804a00ec01e8233005e000c1cf851112d206d401684e905220032017c233005d00f6165803b804a1ce2016c003073e14440da802d09d2179c1ce838d027627fa019c0d7002e107429f402780060e7c013402f800604ac06d839f0a2225a432a856d0b5a0f4406b841d15a601541b9402d8006036c1cf8511036a149427484f9071a04240dd8480804f13a41c68258804b000c1fb8063001500460ae8074800f098c001400589a2000e0018027000d000e00281790005001e002800300ce0014001801b005a001400180110082001c01280bd0e761bb404f844500ee1d2c3a9844f0e8a04e41014007800e0104012803b0ea900b600280030036001422888ce800f001c00180250465001e0038027804a1d02003c007004b1144002400f8a6a089a003c2c9000e004403d8003001e186405e873b0d9a142c317875308da2b3c5d281a2801f000c00380410972004403d83530dda1d54165873904d2009407f87530e7a060c007802702c605a403c833503de0b7c08a8562801f09a403d83cf080618540fb800f0442088c0d7804d0e860a6c428400780220b2c39c802f000a11143a58007143d009e08b80270239001e008807b000a000c003851302c605a448b8a33087d00ae06280bf0e85009e07c8ace8027172c141828514d608d432d400f8c2a01c2002c005008200b40208003002608cc0198011004e2004220800f0f3e010c16381b90c5e1eec02f8535075625841bd84d700fe12e43fb821d14721f4a007c0330026000c013880108821c143f68005008208cc008829f00561f4c1b182810b0e084c007862f0a6a0eac20e88e112c2280411b837b0326135c25c82d902ae1eea015c44100de0be41d5841d11c2258437a80a5008a028c1fa4013800a01040168005002200cc165803d00260b2401540138592004a015c23100060d8c02587cf0fd20c9c5d2860304de057a009c231000a0104001835300660e8c008852905961cb441287cf0f6a09fc00780130972160c50c888f07e2071401f832f0d4e14d42a18051031a23a401588ea80a314a41758269044207cc02c899100a221343b240598ad61d9412186d0807f113436b88628027000c02080330a520b2c3da88250e5a004417582690a26004c10e8813065e0cb401f818f00a6016201fc9a9038609fc00780b511d606340c981e9010a00fc0a880e6806700cc005823080b302a408b8b8100b1014e05f80c50ec900f63da84470aaa2c0c555863080670014020802d96aa000a012c041000615042fb80110972160c3e381c1150500160198003007a00440f1826d04660224002802d10b2000c2fb806d0022) (ReplayFast.packedGroup 5 0x40098047018a00c4015400383f600dc0234001800e000400280c900310006000847508a2113c3a2802d0c4614d406c8025008900060098003000a00040108046800b01343aa40018012114439c8007167e1d0459180610d361a2c3768013000a1cf400782a5054600740008062801300340fd803f007a0364048808b004e022401488e0800f0034004802f002e006c39f8013002220042a4861f0bfa1f4c146808d000e003409287f1047e112a005c1ad005a031406e803901822b6c0384009801a00bc39f800b001a002401680c500722942008c00d0026234400880c9003616a40708023003e01b405d804907a100be006873f005e010c005402f801a015439f401b801a1ffc39f8065002f00345024013801a08cc00d802f002e004c0a9811e80470034064862900b618ba009c00d00361ffc119802f002e004c5d888010016003401d80cd00660b1c06085e1003e0ad2009c00d03f607ac00680070b061fb43cf80b5054a228c2e684f3055606540094017801a08cc00b822f00460106046800a8047003411981eb002f006c0208007001a1ffc2c1801705fa1b740404017800e003401188010f8e0c4c16387bb002e1f4c36980c100fe157c0fe8c6c808300343cf8233005e2d843e98041009a032406a82f90c5d0106006823300361ffc01787ed08a201040218449009500be006800700a6006c11981e300ae00ec017822f04a6078402882c7056a304410787c714da1fa2017c00d00ae08cc017804e80af003411981eb00ab002c00680cd046e0272029c00d04660084005405183c20952027c00d00760784163807d051a095200dc00d04660194006801a809b00343da80151001012e00687a5002a1fc2024c007079e0892006c2cb0019011e0038125047e20c2020c0070bee160c0478a8316822c8c5f78040801b0034418852b0836003416483f31449010609988ae804f01040d0804a801b00d4006855500220324062802701050036165800d008702dc04e85df083e02cc1fa4035810a222a019c03b01790036165800c805f078404e4017974a001a006c00d013a0334029400d802e14ac164800d031e00bc0f185490c3e172c15280af013900be20685f30969008601680dd086208e4214400d800e00d40c7802103c60d4c00685f70b061f1c31a8133005614d4508402b81b200940168044804300fc035400981b2009402f8008802f0334228888b0056037a008c0c900ba18a2007c14d01b209f42e581ff019e187c08c804d001d00360de8269010e011c11e4009805e0112003c0070022002400b8755001a001c06380e3021202e43a989790e79005e0068007014a)) (q (ReplayFast.packedGroup 1 0xdc005817d0ea5000e003822f008200060008005000e07ac1184001801a00140008007002614ac00a87410dda05f4001400588a2113c01a87448003) (ReplayFast.packedGroup 0 0x2001c009800500061d043768231008e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458821 : (runProg 6 (evenMask 217) (s2458821,get4 s2458821 0) p2458821).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h30 h44 h52 h58 h59 h60 h64 h76 h84 h92 h106 h110 h122
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458821 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4077,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1073 u69 69),Z2028,(R u57 Z3117 57)⟩,⟨⟨(R u7 Z342 7),Z4164,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1242 57),Z2385,Z3382⟩,⟨(R Z646 u69 69),Z1540,Z2641,Z3907⟩,⟨(R u65 Z843 65),(R Z1734 u42 42),Z2807,Z4002⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4095,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1124,(R u121 Z2102 121),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u65 Z415 65),Z1296,Z2432,Z3501⟩,⟨(R Z703 u110 110),Z1560,(R u37 Z2703 37),Z3927⟩,⟨(R u84 Z891 84),Z1817,Z2850,Z4020⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4117,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u71 Z1169 71),(R Z2221 u108 108),Z3257⟩,⟨(R u106 Z476 106),(R u92 Z1372 92),(R u57 Z2503 57),Z3666⟩,⟨(R u71 Z746 71),Z1591,Z2764,(R Z3946 u76 76)⟩,⟨Z915,(R u101 Z1889 101),Z2908,Z4039⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4143,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1212,(R u101 Z2316 101),Z3310⟩,⟨Z547,Z1495,Z2573,Z3820⟩,⟨Z780,Z1635,Z2788,Z3965⟩,⟨(R u92 (R u84 Z1005 84) 92),(R u101 Z1937 101),(R u121 Z2943 121),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4081,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1080,Z2051,(R u121 Z3136 121)⟩,⟨(R u71 Z362 71),(R u57 Z1251 57),Z2401,Z3412⟩,⟨Z653,Z1544,Z2645,Z3911⟩,⟨(R u65 Z856 65),(R u106 Z1753 106),Z2824,Z4006⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4101,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1132 7),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩,⟨(R u65 Z427 65),(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R Z2459 u64 64) u176 176),Z3547⟩,⟨(R u7 Z713 7),Z1568,(R u101 Z2732 101),Z3931⟩,⟨Z897,(R Z1865 u108 108),Z2859,Z4024⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4121,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1177,(R u60 (R u44 Z2231 44) 60),Z3261⟩,⟨(R u106 Z486 106),(R u92 (R u84 Z1425 84) 92),(R u121 Z2525 121),Z3742⟩,⟨Z758,Z1597,Z2768,(R Z3950 u76 76)⟩,⟨(R Z938 u20 20),(R u101 Z1896 101),(R u57 Z2923 57),Z4044⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4148,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u84 Z1219 84),(R Z2325 u110 110),(R Z3316 u124 124)⟩,⟨Z599,Z1499,(R Z2591 u122 122),Z3867⟩,⟨Z798,Z1656,Z2793,Z3969⟩,⟨(R u84 Z1019 84),Z1958,(R u121 Z3037 121),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4087,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1097 u30 30) u150 150),Z2056,(R u121 Z3143 121)⟩,⟨(R u71 Z369 71),(R u121 Z1271 121),Z2411,Z3445⟩,⟨(R (R Z678 u30 30) u142 142),Z1552,(R u84 Z2677 84),Z3917⟩,⟨Z871,(R u106 Z1758 106),Z2833,Z4011⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4106,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1143 7),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),(R (R Z3210 u110 110) u122 122)⟩,⟨Z443,(R u92 Z1326 92),(R Z2485 u110 110),Z3633⟩,⟨(R u7 Z722 7),Z1580,(R u101 Z2745 101),Z3937⟩,⟨(R u84 Z903 84),(R u37 Z1873 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4029⟩⟩,⟨⟨⟨Z289,Z4125,Z289,Z289⟩,Z1196,(R u60 (R u44 Z2242 44) 60),Z3293⟩,⟨Z499,(R (R Z1468 u30 30) u157 157),Z2541,Z3752⟩,⟨Z769,Z1605,Z2773,(R Z3955 u76 76)⟩,⟨(R u84 Z947 84),(R u101 (R Z1904 u69 69) 101),(R u121 Z2935 121),Z4049⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4153,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1223,Z2343,Z3321⟩,⟨Z628,Z1531,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3897⟩,⟨(R Z805 u76 76),(R u37 (R u1 Z1678 1) 37),Z2797,Z3974⟩,⟨Z1053,(R u37 (R u7 Z1974 7) 37),(R u121 Z3041 121),Z4067⟩⟩⟩,⟨⟨⟨⟨Z35,Z4091,Z35,Z35⟩,Z1111,(R Z2086 u42 42),Z3158⟩,⟨(R u1 Z389 1),(R u121 Z1279 121),Z2418,Z3489⟩,⟨Z683,Z1556,Z2685,Z3923⟩,⟨Z883,Z1787,Z2839,Z4016⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4110,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1149 7),(R Z2217 u108 108),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z457,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u57 Z2490 57),Z3651⟩,⟨(R u71 Z739 71),Z1586,Z2755,(R Z3942 u76 76)⟩,⟨Z907,(R u37 Z1882 37),Z2888,Z4034⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4131,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1203 u20 20),(R u37 Z2281 37),Z3300⟩,⟨Z535,Z1485,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3810⟩,⟨Z774,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2781,Z3961⟩,⟨Z958,(R u37 Z1911 37),(R u121 Z2939 121),Z4053⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4158,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1227 84),(R Z2351 u42 42),Z3327⟩,⟨Z635,Z1535,Z2621,Z3903⟩,⟨(R u1 Z817 1),(R u101 (R u65 Z1704 65) 101),Z2802,Z3979⟩,⟨Z1060,(R u101 (R u71 Z2000 71) 101),(R u57 Z3110 57),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4078,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1075 u69 69),Z2030,(R u57 Z3118 57)⟩,⟨⟨(R u7 Z343 7),Z4167,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1244 57),Z2388,Z3384⟩,⟨(R Z647 u69 69),Z1541,Z2642,Z3908⟩,⟨(R u65 Z847 65),(R u106 Z1749 106),Z2811,Z4003⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4096,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1126,(R u121 Z2106 121),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u65 Z418 65),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2434,Z3519⟩,⟨(R Z704 u110 110),Z1562,(R u37 Z2710 37),Z3928⟩,⟨(R u84 Z892 84),Z1818,Z2855,Z4021⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4118,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u71 Z1171 71),Z2222,Z3258⟩,⟨Z483,(R u92 Z1374 92),(R u121 Z2516 121),Z3668⟩,⟨(R u71 Z748 71),Z1592,Z2765,(R Z3947 u76 76)⟩,⟨Z917,(R u101 Z1891 101),Z2909,Z4040⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4145,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u84 Z1213 84),(R u101 Z2317 101),(R Z3312 u124 124)⟩,⟨(R u44 Z553 44),Z1496,Z2586,Z3821⟩,⟨Z787,(R u92 Z1637 92),Z2790,Z3966⟩,⟨(R u92 (R u84 Z1011 84) 92),(R u101 Z1938 101),(R u121 Z2944 121),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4082,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1083,Z2053,(R u121 Z3137 121)⟩,⟨(R u71 Z364 71),(R u121 Z1265 121),Z2404,Z3415⟩,⟨Z663,Z1545,Z2646,Z3914⟩,⟨Z859,Z1754,Z2829,Z4007⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4102,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1135 7),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),(R Z3206 u122 122)⟩,⟨(R u65 Z430 65),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z2482 u108 108) u110 110),Z3551⟩,⟨(R u7 Z714 7),Z1569,(R u101 Z2736 101),Z3932⟩,⟨Z899,(R Z1866 u108 108),Z2863,Z4026⟩⟩,⟨⟨⟨Z284,Z4122,Z284,Z284⟩,Z1182,(R u44 Z2232 44),Z3262⟩,⟨(R Z487 u76 76),(R u92 (R u84 Z1431 84) 92),(R u121 Z2529 121),Z3745⟩,⟨Z761,Z1598,Z2769,(R Z3952 u76 76)⟩,⟨(R Z940 u20 20),(R u101 Z1898 101),(R u57 Z2925 57),Z4045⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4149,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1220 84),Z2332,Z3317⟩,⟨Z605,Z1528,(R Z2592 u122 122),Z3868⟩,⟨Z799,(R u37 (R u1 Z1666 1) 37),Z2794,Z3970⟩,⟨Z1023,(R u37 (R u7 Z1962 7) 37),(R u121 Z3038 121),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4088,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1106,Z2057,(R u121 Z3144 121)⟩,⟨(R u71 Z370 71),(R u121 Z1274 121),Z2412,Z3449⟩,⟨Z679,Z1553,Z2679,Z3918⟩,⟨Z873,Z1761,Z2834,Z4012⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4107,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1145 7),Z2170,Z3211⟩,⟨Z446,(R u92 Z1328 92),(R Z2486 u108 108),Z3635⟩,⟨(R u7 Z725 7),Z1581,Z2748,Z3938⟩,⟨(R u84 Z904 84),(R u37 Z1875 37),(R (R Z2883 u64 64) u184 184),Z4030⟩⟩,⟨⟨⟨Z290,Z4128,Z290,Z290⟩,Z1197,(R u60 (R u44 Z2243 44) 60),Z3294⟩,⟨Z503,(R (R Z1469 u30 30) u157 157),Z2548,Z3754⟩,⟨Z770,Z1606,Z2776,(R Z3956 u76 76)⟩,⟨(R u84 Z948 84),(R u37 Z1907 37),(R u121 Z2936 121),Z4050⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4154,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1224,Z2344,Z3322⟩,⟨Z629,Z1532,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3898⟩,⟨(R Z809 u76 76),(R u101 (R u65 Z1692 65) 101),Z2798,Z3975⟩,⟨Z1054,(R u101 (R u71 Z1988 71) 101),(R Z3050 u124 124),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4092,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1112,(R u121 (R u106 Z2093 106) 121),Z3166⟩,⟨(R u1 Z392 1),(R u121 Z1280 121),Z2420,Z3491⟩,⟨Z690,Z1557,(R u84 Z2686 84),Z3924⟩,⟨Z884,Z1799,Z2841,Z4017⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4112,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1163 71),(R Z2218 u108 108),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z462 u42 42),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u57 Z2493 57),Z3661⟩,⟨(R u71 Z740 71),Z1588,Z2757,(R Z3943 u76 76)⟩,⟨Z908,(R u37 Z1883 37),Z2896,Z4035⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4140,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1205 u20 20),(R u37 Z2284 37),Z3304⟩,⟨Z538,Z1487,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3813⟩,⟨Z775,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2783,Z3962⟩,⟨(R u92 (R u84 Z998 84) 92),(R u37 Z1913 37),(R u121 Z2940 121),Z4054⟩⟩,⟨⟨⟨Z334,Z4160,Z334,Z334⟩,Z1228,(R Z2354 u42 42),Z3328⟩,⟨Z637,Z1536,Z2626,Z3904⟩,⟨(R u1 Z821 1),Z1712,Z2803,Z3999⟩,⟨Z1062,Z2011,(R u57 Z3111 57),Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4079,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1076,Z2031,Z3129⟩,⟨(R u7 Z344 7),(R u57 Z1245 57),Z2392,Z3385⟩,⟨(R Z651 u69 69),Z1542,Z2643,Z3909⟩,⟨(R u65 Z849 65),Z1750,Z2813,Z4004⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4099,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1127,(R u121 Z2109 121),Z3193⟩,⟨(R u65 Z421 65),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2435,Z3524⟩,⟨(R u7 Z707 7),Z1563,(R u37 Z2716 37),Z3929⟩,⟨(R u84 Z894 84),Z1845,Z2856,Z4022⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4119,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u71 Z1172 71),(R u60 (R u44 Z2229 44) 60),Z3259⟩,⟨(R u106 Z484 106),Z1393,(R u121 Z2519 121),Z3670⟩,⟨(R u71 Z749 71),Z1594,Z2766,(R Z3948 u76 76)⟩,⟨Z932,(R u101 Z1892 101),Z2910,Z4042⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4146,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u84 Z1215 84),(R u101 Z2320 101),(R Z3313 u124 124)⟩,⟨(R u44 Z559 44),Z1497,(R Z2588 u122 122),Z3854⟩,⟨Z788,(R u92 Z1639 92),Z2791,Z3967⟩,⟨(R u92 (R u84 Z1014 84) 92),(R u101 Z1941 101),(R (R u121 Z2945 121) u122 122),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4083,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1088,Z2054,(R u121 Z3138 121)⟩,⟨(R u71 Z365 71),(R u121 Z1268 121),Z2408,Z3424⟩,⟨(R (R Z673 u30 30) u142 142),Z1546,Z2674,Z3915⟩,⟨Z864,(R u106 Z1755 106),Z2830,Z4009⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4103,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1137 7),(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R Z3207 u110 110) u122 122)⟩,⟨Z436,Z1320,(R (R Z2483 u108 108) u110 110),Z3613⟩,⟨(R u7 Z719 7),Z1571,(R u101 Z2740 101),Z3935⟩,⟨(R u84 Z901 84),(R Z1869 u108 108),Z2869,Z4027⟩⟩,⟨⟨⟨Z287,Z4123,Z287,Z287⟩,Z1184,(R u60 (R u44 Z2233 44) 60),Z3263⟩,⟨Z493,(R (R u92 (R Z1443 u76 76) 92) u124 124),(R u121 Z2532 121),Z3746⟩,⟨Z764,Z1600,Z2770,(R Z3953 u76 76)⟩,⟨(R u84 Z944 84),(R u101 Z1899 101),(R u57 Z2927 57),Z4046⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4151,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z1221 84),Z2333,Z3318⟩,⟨Z609,Z1529,(R Z2593 u122 122),(R Z3895 u76 76)⟩,⟨Z800,(R u37 (R u1 Z1672 1) 37),Z2795,Z3972⟩,⟨(R Z1046 u5 5),(R u37 (R u7 Z1971 7) 37),(R u121 Z3039 121),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4089,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1107,Z2059,(R u121 Z3149 121)⟩,⟨Z386,(R u121 Z1276 121),Z2414,Z3469⟩,⟨Z680,Z1554,(R u84 Z2680 84),Z3919⟩,⟨Z881,Z1765,Z2836,Z4013⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4108,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1146 7),(R u44 Z2177 44),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z452,(R Z1339 u122 122),(R (R Z2487 u108 108) u110 110),Z3644⟩,⟨(R u71 Z733 71),Z1582,Z2753,(R Z3939 u76 76)⟩,⟨(R u84 Z905 84),(R u37 Z1879 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4032⟩⟩,⟨⟨⟨Z292,Z4129,Z292,Z292⟩,Z1198,Z2276,Z3298⟩,⟨Z509,(R (R Z1470 u30 30) u157 157),Z2560,Z3756⟩,⟨Z771,Z1614,Z2778,(R Z3958 u76 76)⟩,⟨(R u84 Z950 84),(R u37 Z1908 37),(R u121 Z2937 121),Z4051⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4156,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1225 84),Z2345,Z3324⟩,⟨Z631,Z1533,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3901⟩,⟨Z811,(R u101 (R u65 Z1698 65) 101),Z2799,Z3976⟩,⟨Z1056,(R u101 (R u71 Z1997 71) 101),Z3105,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4093,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1121,(R u121 (R u106 Z2096 106) 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z395 1),Z1282,Z2427,Z3495⟩,⟨(R Z701 u110 110),Z1558,(R u84 Z2689 84),Z3925⟩,⟨(R Z885 u20 20),Z1813,Z2843,Z4018⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4113,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1165 71),(R Z2219 u108 108),Z3244⟩,⟨Z472,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u57 Z2497 57),Z3663⟩,⟨(R u71 Z742 71),Z1589,Z2758,(R Z3944 u76 76)⟩,⟨Z909,(R u37 Z1885 37),Z2906,Z4037⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4141,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u84 Z1209 84),(R u37 Z2285 37),Z3305⟩,⟨(R Z540 u76 76),Z1489,(R (R Z2566 u58 58) u178 178),Z3816⟩,⟨Z777,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2784,Z3963⟩,⟨(R u92 (R u84 Z1001 84) 92),(R u101 Z1932 101),(R u121 Z2941 121),Z4055⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4161,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1235,(R Z2355 u42 42),Z3351⟩,⟨Z641,Z1537,Z2633,Z3905⟩,⟨(R u1 Z823 1),Z1724,Z2804,Z4000⟩,⟨Z1067,Z2023,(R u57 Z3112 57),Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4080,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1077,Z2048,(R u121 Z3132 121)⟩,⟨(R u71 Z361 71),(R u57 Z1248 57),Z2394,Z3390⟩,⟨Z652,Z1543,Z2644,Z3910⟩,⟨(R u65 Z854 65),(R u106 Z1752 106),Z2815,Z4005⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4100,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1128,(R u106 Z2152 106),Z3199⟩,⟨(R u65 Z424 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2450,Z3545⟩,⟨(R u7 Z710 7),Z1566,(R u101 Z2729 101),Z3930⟩,⟨Z895,Z1847,Z2858,Z4023⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4120,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u71 Z1175 71),(R u44 Z2230 44),Z3260⟩,⟨(R u106 Z485 106),(R u92 (R u84 Z1422 84) 92),(R u121 Z2523 121),Z3699⟩,⟨(R u71 Z751 71),Z1595,Z2767,(R Z3949 u76 76)⟩,⟨Z935,(R u101 Z1895 101),Z2911,Z4043⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4147,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1217,(R u101 Z2322 101),(R Z3315 u124 124)⟩,⟨(R (R Z567 u28 28) u140 140),Z1498,(R Z2589 u122 122),Z3866⟩,⟨Z794,(R u92 Z1644 92),Z2792,Z3968⟩,⟨(R u92 (R u84 Z1016 84) 92),(R Z1957 u110 110),(R u121 Z3036 121),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4084,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1089,Z2055,(R u121 Z3142 121)⟩,⟨(R u71 Z368 71),(R u121 Z1270 121),Z2409,Z3443⟩,⟨(R (R Z676 u30 30) u142 142),Z1547,Z2676,Z3916⟩,⟨Z869,(R u106 Z1756 106),Z2832,Z4010⟩⟩,⟨⟨⟨Z87,Z4104,Z87,Z87⟩,(R u7 Z1139 7),(R (R (R u106 Z2168 106) u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩,⟨Z440,(R u92 Z1325 92),(R (R Z2484 u108 108) u110 110),Z3632⟩,⟨(R u7 Z720 7),Z1572,(R u101 Z2742 101),Z3936⟩,⟨(R u84 Z902 84),(R Z1870 u108 108),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4028⟩⟩,⟨⟨⟨Z288,Z4124,Z288,Z288⟩,Z1191,(R u60 (R u44 Z2240 44) 60),Z3292⟩,⟨Z496,Z1447,Z2537,Z3747⟩,⟨Z768,Z1604,Z2771,(R Z3954 u76 76)⟩,⟨(R u84 Z945 84),(R u101 Z1901 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4048⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4152,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1222,Z2339,Z3319⟩,⟨(R Z625 u5 5),Z1530,Z2594,(R Z3896 u76 76)⟩,⟨Z804,(R u37 (R u1 Z1677 1) 37),Z2796,Z3973⟩,⟨Z1051,(R u37 (R u7 Z1973 7) 37),(R u121 Z3040 121),Z4066⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4090,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1109,Z2060,(R u121 Z3150 121)⟩,⟨Z387,(R u121 Z1277 121),Z2415,Z3488⟩,⟨Z681,Z1555,(R u84 Z2683 84),Z3920⟩,⟨Z882,Z1773,Z2837,Z4015⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4109,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1148 7),Z2185,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z454,Z1341,Z2488,Z3645⟩,⟨(R u71 Z736 71),Z1583,Z2754,(R Z3941 u76 76)⟩,⟨(R u84 Z906 84),(R u37 Z1880 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4033⟩⟩,⟨⟨⟨Z293,Z4130,Z293,Z293⟩,Z1202,(R u37 Z2278 37),Z3299⟩,⟨Z519,(R (R Z1472 u30 30) u157 157),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3757⟩,⟨Z772,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2780,(R Z3959 u76 76)⟩,⟨(R u84 Z952 84),(R u37 Z1910 37),(R u121 Z2938 121),Z4052⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4157,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u84 Z1226 84),Z2349,Z3325⟩,⟨Z632,Z1534,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3902⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1703 65) 101),Z2800,Z3978⟩,⟨Z1058,(R u101 (R u71 Z1999 71) 101),(R u57 Z3106 57),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4094,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1123,(R u121 (R u106 Z2100 106) 121),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u1 Z396 1),Z1288,Z2430,Z3500⟩,⟨(R Z702 u110 110),Z1559,(R u84 Z2692 84),Z3926⟩,⟨(R Z887 u20 20),Z1814,Z2847,Z4019⟩⟩,⟨⟨⟨Z141,Z4116,Z141,Z141⟩,(R u71 Z1167 71),(R Z2220 u108 108),Z3247⟩,⟨(R u106 Z473 106),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u57 Z2499 57),Z3665⟩,⟨(R u71 Z745 71),Z1590,Z2762,(R Z3945 u76 76)⟩,⟨Z910,(R u37 (R Z1888 u5 5) 37),Z2907,Z4038⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4142,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1210,(R u101 Z2313 101),Z3306⟩,⟨(R Z544 u76 76),Z1494,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3818⟩,⟨Z778,(R u92 Z1633 92),Z2786,Z3964⟩,⟨(R u92 (R u84 Z1004 84) 92),(R u101 Z1934 101),(R u121 Z2942 121),Z4057⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4163,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1239 57),Z2382,Z3352⟩,⟨Z644,Z1539,Z2639,Z3906⟩,⟨(R u65 Z840 65),Z1728,Z2806,Z4001⟩,⟨(R Z1072 u69 69),Z2025,(R u57 Z3116 57),Z4075⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458821 ok2458821)
