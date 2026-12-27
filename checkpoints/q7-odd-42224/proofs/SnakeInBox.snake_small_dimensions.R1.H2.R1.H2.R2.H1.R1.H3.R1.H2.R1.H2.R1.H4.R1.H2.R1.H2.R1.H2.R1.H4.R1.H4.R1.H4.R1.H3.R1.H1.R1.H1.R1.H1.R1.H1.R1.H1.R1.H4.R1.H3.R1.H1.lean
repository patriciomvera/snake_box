import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2481725 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 105564659515436) (lf 286725) (lf 286725)) (lf 56628540203047) (lf 876623) (lf 7315742821)) (node (node (lf 9961593105864873607174) (lf 126456722931776) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11745452199) (lf 8043744303020015894674) (lf 1728691)) (node (lf 84022336846697872777953286) (lf 12953542829) (lf 12839492372788973043788) (lf 3227907)) (node (lf 14966595743) (lf 141300197744817) (lf 15772475619) (lf 1474567))) (node (node (node (lf 2483200005) (lf 1474627) (lf 2483200005) (lf 2483200005)) (lf 15637815463) (lf 6241755205) (lf 130307900350637)) (node (node (lf 5436219409) (lf 15436636262) (lf 5436219409) (lf 5436219409)) (lf 12953460911) (lf 990909030104334484) (lf 8255135803)) (node (lf 18143619768341) (lf 16980025517) (lf 53332690034775) (lf 3195157)) (node (lf 123705863954589) (lf 55531042086981) (lf 8707908163813707907236) (lf 14228185172))) (node (node (node (lf 581639) (lf 109963377180726) (lf 581639) (lf 581639)) (lf 129205167022243) (lf 778319) (lf 110621361574202983892762670)) (node (node (lf 14161191059) (lf 14362001487) (lf 14161191059) (lf 14161191059)) (lf 12282388643) (lf 119311441764505) (lf 8389492828)) (node (lf 972865490711117960) (lf 69823216705591) (lf 8265145767599913156766) (lf 3211591)) (node (lf 2617548835) (lf 8412634141899923931268) (lf 9076843046387410583718) (lf 100065759117336))) (node (node (node (lf 110511187435657) (lf 116560715481146) (lf 110511187435657) (lf 110511187435657)) (lf 130304007577741) (lf 123709085524113) (lf 1007715)) (node (node (lf 99516339658901) (lf 123159664394326) (lf 99516339658901) (lf 99516339658901)) (lf 100617327796375) (lf 14967087323) (lf 9445881521099734106302)) (node (lf 14832378013) (lf 140200551866551) (lf 141302345474209) (lf 3277151)) (node (lf 12148056227) (lf 468418346611163144) (lf 15638257865) (lf 12886179904)))) (node (node (node (node (lf 1335429) (lf 11543371820) (lf 1335429) (lf 1335429)) (lf 12282290339) (lf 1794253) (lf 59930565189677)) (node (node (lf 1302663) (lf 13423370312) (lf 1302663) (lf 1302663)) (lf 16040452263) (lf 46734747664404) (lf 17114783927)) (node (lf 118207768879251) (lf 12550840477) (lf 121510733455517) (lf 3326211)) (node (lf 12819095703) (lf 581699) (lf 1876069) (lf 12482723847))) (node (node (node (lf 11074084997) (lf 1695924) (lf 11074084997) (lf 11074084997)) (lf 15637717129) (lf 14027432133) (lf 1135037413930598572)) (node (node (lf 11879456905) (lf 17047249022) (lf 11879456905) (lf 11879456905)) (lf 864788446912544912) (lf 51682885648406) (lf 16980598971)) (node (lf 17593863929864) (lf 1135012671697289372) (lf 53332690001951) (lf 3326235)) (node (lf 106113677893785) (lf 97926681115943859833552900) (lf 1892455) (lf 15033491552))) (node (node (node (lf 1630343) (lf 117659958689846) (lf 1630343) (lf 1630343)) (lf 1053944578930204834) (lf 1827023) (lf 140203773452463)) (node (node (lf 1220629) (lf 15435874383) (lf 1220629) (lf 1220629)) (lf 6863008549520194945170) (lf 123709622493385) (lf 17249050845)) (node (lf 102815008792731) (lf 69823216672799) (lf 53332690051153) (lf 3195211)) (node (lf 6644129827) (lf 98530627489893313900199942) (lf 7047274597) (lf 13087473688))) (node (node (node (lf 1207006482650996740) (lf 126456320278586) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1433647) (lf 1728595) (lf 811059)) (node (node (lf 117110136316053) (lf 139652339056726) (lf 117110136316053) (lf 117110136316053)) (lf 1107989974220161190) (lf 16846119067) (lf 9408965512754617893054)) (node (lf 2214846491) (lf 140200551833759) (lf 9445746397716005191840) (lf 3285391)) (node (lf 12148121765) (lf 119311039013061) (lf 7449976939) (lf 1278031)))) (node (node (node (node (lf 1335443) (lf 123156845821996) (lf 1335443) (lf 1335443)) (lf 15503646887) (lf 1794243) (lf 7315693613)) (node (node (lf 927837191354318982) (lf 14227767363) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416622125) (lf 121510330785941) (lf 2056315)) (node (lf 100615985488019) (lf 16980074653) (lf 139103322218701) (lf 3326217)) (node (lf 35736342749209) (lf 1630403) (lf 486445941139210276) (lf 1105987))) (node (node (node (lf 11074183301) (lf 15302295652) (lf 11074183301) (lf 11074183301)) (lf 127555161342088) (lf 15906480325) (lf 1957999)) (node (node (lf 14027202705) (lf 117661166649416) (lf 14027202705) (lf 14027202705)) (lf 3691405331) (lf 9076798002144061571270) (lf 16846250171)) (node (lf 88520954929289) (lf 35738356244527) (lf 105784551419033653416149022) (lf 3309863)) (node (lf 106113677861009) (lf 125908377215173) (lf 468430992672604198) (lf 15436144742))) (node (node (node (lf 9739988966106397196292) (lf 138550679928886) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 59926672416805) (lf 6510223437) (lf 1144045712428351662)) (node (node (lf 1243039678052057092) (lf 17046683727) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 34638307680295) (lf 1008925627905638600) (lf 69826438225983)) (node (lf 120407194820755) (lf 140200686117051) (lf 53332622934096) (lf 3342667)) (node (lf 15235063971) (lf 7896134315035445444742) (lf 7047274569) (lf 123155503644696))) (node (node (node (lf 918820095555379332) (lf 13087801408) (lf 918820095555379332) (lf 918820095555379332)) (lf 4228243499) (lf 6107619411) (lf 2023651)) (node (node (lf 117110136283269) (lf 139653010145376) (lf 117110136283269) (lf 117110136283269)) (lf 9076653868811560468630) (lf 68725987057755) (lf 141304224555201)) (node (lf 2080595991) (lf 35738356162593) (lf 1859683) (lf 3187075)) (node (lf 15369412773) (lf 7969930299079227113608) (lf 15906726115) (lf 15033663584)))) (node (node (node (node (lf 1089541) (lf 139649520484396) (lf 1089541) (lf 1089541)) (lf 11879637157) (lf 1679437) (lf 68726792429613)) (node (node (lf 3288473609) (lf 15033172035) (lf 3288473609) (lf 3288473609)) (lf 4362477613) (lf 121510330671253) (lf 8389615675)) (node (lf 7895918115861830975622) (lf 12953428125) (lf 139103053717661) (lf 3244303)) (node (lf 53330676293649) (lf 55530505183301) (lf 130307766132933) (lf 1695751))) (node (node (node (lf 1105927) (lf 102266795671606) (lf 1105927) (lf 1105927)) (lf 102815948431523) (lf 15906480269) (lf 7449927727)) (node (node (lf 1812127763) (lf 138551887888456) (lf 1812127763) (lf 1812127763)) (lf 12550840499) (lf 9076798002144061472918) (lf 68727664902236)) (node (lf 7969714099905612644488) (lf 35738356211743) (lf 140202833862875) (lf 3350935)) (node (lf 7084274890716363292816) (lf 117111747289221) (lf 135805189808295) (lf 17046757502))) (node (node (node (lf 10268778629) (lf 13087752250) (lf 10268778629) (lf 10268778629)) (lf 486415151055273996) (lf 6510223377) (lf 60480388137008)) (node (node (lf 99516339626131) (lf 125358553464916) (lf 99516339626131) (lf 99516339626131)) (lf 30239925518358) (lf 6241869907) (lf 69826371108926)) (node (lf 10805813403) (lf 140200686117039) (lf 123710025212065) (lf 3178845)) (node (lf 1351717) (lf 44535120453701) (lf 7047258185) (lf 11544002604))) (node (node (node (lf 647185) (lf 116561118134336) (lf 647185) (lf 647185)) (lf 11879702699) (lf 14295916691) (lf 2056403)) (node (node (lf 30238650343447) (lf 138553901154406) (lf 30238650343447) (lf 30238650343447)) (lf 549471593488007194) (lf 68725987057741) (lf 141304157438144)) (node (lf 6375858207) (lf 35738289045536) (lf 7181492323) (lf 1277959)) (node (lf 125906229436549) (lf 8560262142083443753096) (lf 16846282987) (lf 17046929534))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11543273516) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10846928735012479320070) (lf 12175328519692063703106) (lf 8389501035)) (node (node (lf 1187975) (lf 138551351017536) (lf 1187975) (lf 1187975)) (lf 12819226795) (lf 1744981) (lf 1126035161941164210)) (node (lf 84023517438318590189256710) (lf 12953542813) (lf 123709890978005) (lf 3252619)) (node (lf 10671579287) (lf 17248559281) (lf 15504007331) (lf 1474695))) (node (node (node (lf 4630683653) (lf 1597620) (lf 4630683653) (lf 4630683653)) (lf 15637733513) (lf 7315497029) (lf 139104127590605)) (node (node (lf 9731940489) (lf 16912449603) (lf 9731940489) (lf 9731940489)) (lf 12953460909) (lf 990910679573102740) (lf 17114833147)) (node (lf 17593863946260) (lf 16980025501) (lf 69825498701915) (lf 3277077)) (node (lf 106113677910169) (lf 55531042021381) (lf 1044961022799544484) (lf 14362001415))) (node (node (node (lf 1122439) (lf 12214460470) (lf 1122439) (lf 1122439)) (lf 837765199746654370) (lf 909391) (lf 140203773485287)) (node (node (lf 10403111059) (lf 15033172047) (lf 10403111059) (lf 10403111059)) (lf 12282388627) (lf 123709622509769) (lf 17249050875)) (node (lf 1269787) (lf 69823216705583) (lf 9371954918371161129118) (lf 3227975)) (node (lf 2885984291) (lf 8412670172895966150788) (lf 9076870068535266164902) (lf 102264782405656))) (node (node (node (lf 13490069641) (lf 117660227125306) (lf 13490069641) (lf 13490069641)) (lf 11611185293) (lf 1008921229322191048) (lf 1007699)) (node (node (lf 117108525703317) (lf 125358687682646) (lf 117108525703317) (lf 117108525703317)) (lf 105015642742935) (lf 16846151899) (lf 9445881521099733975230)) (node (lf 14832345237) (lf 140200551866543) (lf 141302345441489) (lf 3318163)) (node (lf 15369281699) (lf 468418346611146760) (lf 15638241481) (lf 1278019)))) (node (node (node (node (lf 1597573) (lf 13892943916) (lf 1597573) (lf 1597573)) (lf 15503515811) (lf 1925325) (lf 68726792478765)) (node (node (lf 1433735) (lf 1695811) (lf 1433735) (lf 1433735)) (lf 16040583343) (lf 121510599237843) (lf 16577781975)) (node (lf 100615985504407) (lf 16980074677) (lf 123709890928845) (lf 3350935)) (node (lf 14966579351) (lf 680003) (lf 486445941139456068) (lf 12483354682))) (node (node (node (lf 13221568645) (lf 14228553812) (lf 13221568645) (lf 13221568645)) (lf 96768164659336) (lf 14832771277) (lf 1067481769849749676)) (node (node (lf 14026940553) (lf 13422420040) (lf 14026940553) (lf 14026940553)) (lf 1466419) (lf 47834259308566) (lf 17114816747)) (node (lf 88520954929301) (lf 1135009372759752860) (lf 69825498701855) (lf 3178785)) (node (lf 123705863938201) (lf 117111747322053) (lf 61029808136231) (lf 15301640199))) (node (node (node (lf 1122313) (lf 123157516910646) (lf 1122313) (lf 1122313)) (lf 1053944579064422562) (lf 1958095) (lf 1144045712696983758)) (node (node (lf 46730922074131) (lf 15436734566) (lf 46730922074131) (lf 46730922074131)) (lf 12148056213) (lf 123709622493337) (lf 1153060609606910172)) (node (lf 102814874558611) (lf 96111964126363120197550110) (lf 53332690051105) (lf 3244363)) (node (lf 11208532131) (lf 98531217785703672605851654) (lf 7047274597) (lf 10201194520))) (node (node (node (lf 86321394720901) (lf 138550948364346) (lf 86321394720901) (lf 86321394720901)) (lf 3288719399) (lf 5839167571) (lf 679987)) (node (node (lf 99516339626117) (lf 125359358771296) (lf 99516339626117) (lf 99516339626117)) (lf 1107989974220161174) (lf 9224371956933029675162) (lf 141304359002337)) (node (lf 2214846487) (lf 7084410014100092207262) (lf 9445746397716005126304) (lf 3309935)) (node (lf 11611185285) (lf 128107668906181) (lf 7315742763) (lf 1695900)))) (node (node (node (node (lf 1597587) (lf 125355869110316) (lf 1597587) (lf 1597587)) (lf 127005875298467) (lf 1925315) (lf 8389501005)) (node (node (lf 1187857) (lf 14228676692) (lf 1187857) (lf 1187857)) (lf 3288719405) (lf 117112149942421) (lf 8523849851)) (node (lf 118209782145171) (lf 12953493677) (lf 139103322218653) (lf 3326221)) (node (lf 53330676293663) (lf 1728707) (lf 130307766132963) (lf 1597575))) (node (node (node (lf 13221666949) (lf 15436513382) (lf 13221666949) (lf 13221666949)) (lf 127555161325704) (lf 13758931085) (lf 7449960551)) (node (node (lf 7674638256168252833928) (lf 123158724870216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959840803) (lf 8191327264458147414166) (lf 16846119099)) (node (lf 119307817394327) (lf 35738356244511) (lf 105785658228184424664121374) (lf 3326247)) (node (lf 123705863905425) (lf 117111478853765) (lf 495453140528185382) (lf 16912449543))) (node (node (node (lf 9740205138888510980100) (lf 139650191573046) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 216197523944275980) (lf 6510223433) (lf 7449976913)) (node (node (lf 86321931657363) (lf 17047347326) (lf 86321931657363) (lf 86321931657363)) (lf 34638307581975) (lf 1008925627905540248) (lf 69827176546398)) (node (lf 981871590655615122) (lf 106115691372719) (lf 53332622934048) (lf 3211601)) (node (lf 11476983971) (lf 8486430125394151096454) (lf 7047274569) (lf 126454038577176))) (node (node (node (lf 918828892453732493) (lf 109964048269376) (lf 918828892453732493) (lf 918828892453732493)) (lf 4228243495) (lf 5839151123) (lf 2023635)) (node (node (lf 7822230220957683957892) (lf 126459138850916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1531963) (lf 68725718605909) (lf 141304291885280)) (node (lf 6375596059) (lf 4362584112) (lf 6913040483) (lf 3219847)) (node (lf 15369281669) (lf 8560226109437932765320) (lf 16846266603) (lf 15302099044)))) (node (node (node (node (lf 1409359877) (lf 12215287862) (lf 1409359877) (lf 1409359877)) (lf 11208532105) (lf 5436448837) (lf 68726792233005)) (node (node (lf 5435957257) (lf 15033983072) (lf 5435957257) (lf 5435957257)) (lf 3288702993) (lf 990910679573217476) (lf 8523833451)) (node (lf 7896026205551489900678) (lf 16980123821) (lf 9298167940976811278492) (lf 3260687)) (node (lf 10625612834976808763408) (lf 55531042054213) (lf 128108474179749) (lf 1105999))) (node (node (node (lf 73735) (lf 105565330604086) (lf 73735) (lf 73735)) (lf 129204227498147) (lf 1695823) (lf 8523735087)) (node (node (lf 3422740499) (lf 139651399532616) (lf 3422740499) (lf 3422740499)) (lf 12148170915) (lf 9076798001593970114710) (lf 8389607532)) (node (lf 972865490711134356) (lf 69823350956087) (lf 123710025195679) (lf 3178821)) (node (lf 8265006124671624773776) (lf 125907840311429) (lf 9076870068535266394310) (lf 10470227992))) (node (node (node (lf 110511187370117) (lf 109963645616186) (lf 110511187370117) (lf 110511187370117)) (lf 11879686315) (lf 101553310987325458780586000) (lf 60480387940400)) (node (node (lf 117108525670547) (lf 126458065109076) (lf 117108525670547) (lf 117108525670547)) (lf 34088551759894) (lf 8255152219) (lf 141304358887647)) (node (lf 10537361549) (lf 140200686117023) (lf 123710025113761) (lf 3244381)) (node (lf 55528357404707) (lf 57729796874309) (lf 860233) (lf 1474716))) (node (node (node (lf 385055) (lf 117660629778496) (lf 385055) (lf 385055)) (lf 11879702695) (lf 14698602707) (lf 2056371)) (node (node (lf 47832447000599) (lf 139653412798566) (lf 47832447000599) (lf 47832447000599)) (lf 12819325099) (lf 68725718556749) (lf 3162371)) (node (lf 10805829787) (lf 4362469408) (lf 15504023779) (lf 1278087)) (node (lf 8412526040113556504708) (lf 647245) (lf 16040943787) (lf 12081004588))))) (node (node (node (node (node (lf 1106053) (lf 13087637548) (lf 1106053) (lf 1106053)) (lf 10847144907794593103878) (lf 1695949) (lf 7315742765)) (node (node (lf 1302673) (lf 139650862661696) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 50583239802948) (lf 17114783975)) (node (lf 87421443301523) (lf 16980123835) (lf 139103322218715) (lf 3260675)) (node (lf 12819095707) (lf 1153027620231053472) (lf 15772442787) (lf 12214255623))) (node (node (node (lf 4630814725) (lf 13423247432) (lf 4630814725) (lf 4630814725)) (lf 11879620745) (lf 7315628109) (lf 139104127590573)) (node (node (lf 11879456909) (lf 16913031292) (lf 11879456909) (lf 11879456909)) (lf 11879686289) (lf 1761367) (lf 16980599019)) (node (lf 13745371906056) (lf 16979959965) (lf 53332690034719) (lf 3211543)) (node (lf 123705863954585) (lf 97926090784102505085681668) (lf 1062975421309026468) (lf 14362402902))) (node (node (node (lf 1237127) (lf 13893025846) (lf 1237127) (lf 1237127)) (lf 1053937981860438178) (lf 1712335) (lf 131407411994799)) (node (node (lf 12013756563) (lf 15301640271) (lf 12013756563) (lf 12013756563)) (lf 12550824099) (lf 123709622509721) (lf 16980599021)) (node (lf 1270064574955216914) (lf 69823216705567) (lf 9371950412022486253726) (lf 3342663)) (node (lf 2886000675) (lf 1630279) (lf 9076870067985174806694) (lf 105563317338136))) (node (node (node (lf 13490135177) (lf 123157785346106) (lf 13490135177) (lf 13490135177)) (lf 15906218149) (lf 941365585509941392) (lf 1007667)) (node (node (lf 99516071190661) (lf 126458199326806) (lf 99516071190661) (lf 99516071190661)) (lf 135801968320663) (lf 14967070875) (lf 9445881521099197104318)) (node (lf 8117288054694580748428) (lf 140200551866527) (lf 9445746397716005191888) (lf 3342687)) (node (lf 125905692565667) (lf 114912455614661) (lf 128108541542600) (lf 1597596)))) (node (node (node (node (lf 1204359) (lf 116559775957036) (lf 1204359) (lf 1204359)) (lf 12282355879) (lf 1794255) (lf 8389501029)) (node (node (lf 1433759) (lf 1597519) (lf 1433759) (lf 1433759)) (lf 8781505959783715651750) (lf 119311307530437) (lf 16577781943)) (node (lf 118208171548823) (lf 12550774941) (lf 139103322218709) (lf 3178761)) (node (lf 14966841503) (lf 811075) (lf 486445941139456036) (lf 12885426183))) (node (node (node (lf 11074117765) (lf 14362771542) (lf 11074117765) (lf 11074117765)) (lf 127555161342116) (lf 15906513101) (lf 1135037413930401964)) (node (node (lf 11879587985) (lf 13893173320) (lf 11879587985) (lf 11879587985)) (lf 3959873587) (lf 51682885550102) (lf 17114816731)) (node (lf 84122774184073) (lf 1564735) (lf 69825364451415) (lf 3277089)) (node (lf 123705863938193) (lf 125907840344261) (lf 495453140528414790) (lf 15301927012))) (node (node (node (lf 40133852209157) (lf 125356540198966) (lf 40133852209157) (lf 40133852209157)) (lf 1417261) (lf 1712209) (lf 1076488969238724782)) (node (node (lf 46730922074117) (lf 16912449615) (lf 46730922074117) (lf 46730922074117)) (lf 99517749035156) (lf 119311307448473) (lf 2089087)) (node (lf 120409073885339) (lf 96114251522628260181950494) (lf 53332689952801) (lf 3260747)) (node (lf 11476967587) (lf 98531217821735768159698950) (lf 57731273498697) (lf 116558433779736))) (node (node (node (lf 95117487743109) (lf 139650460008506) (lf 95117487743109) (lf 95117487743109)) (lf 4228259887) (lf 6107603027) (lf 67076786634802)) (node (node (lf 117108525670533) (lf 126458870415456) (lf 117108525670533) (lf 117108525670533)) (lf 1107986125593821334) (lf 1810525) (lf 141304359002305)) (node (lf 4228128799) (lf 9371810785588751483038) (lf 9445746397715736690848) (lf 3342703)) (node (lf 15369347237) (lf 119310502109321) (lf 8255299691) (lf 14228357204)))) (node (node (node (node (lf 1597603) (lf 126455380754476) (lf 1597603) (lf 1597603)) (lf 127005875364007) (lf 1925339) (lf 8389500973)) (node (node (lf 2214731789) (lf 14362001475) (lf 2214731789) (lf 2214731789)) (lf 4362477615) (lf 121510599237829) (lf 8389615723)) (node (lf 118209782210711) (lf 12953493661) (lf 139103053717709) (lf 3162383)) (node (lf 35736342700049) (lf 1859779) (lf 130307497681093) (lf 13422362631))) (node (node (node (lf 13221798021) (lf 16912908412) (lf 13221798021) (lf 13221798021)) (lf 10994736881380318601250) (lf 15906611405) (lf 8523735147)) (node (node (lf 1204243) (lf 125357748158536) (lf 1204243) (lf 1204243)) (lf 3959840787) (lf 9076798002144061571222) (lf 2072701)) (node (lf 119307280507017) (lf 69823350956091) (lf 105785658223678075989245982) (lf 3195179)) (node (lf 123708011454617) (lf 125907571875973) (lf 128108608413863) (lf 16912539772))) (node (node (node (lf 84122371432581) (lf 105565599039546) (lf 84122371432581) (lf 84122371432581)) (lf 486415151055323172) (lf 53331750363153) (lf 7449976881)) (node (node (lf 99516071190675) (lf 117661971955796) (lf 99516071190675) (lf 99516071190675)) (lf 34088551858214) (lf 1794139) (lf 69827176546366)) (node (lf 981886983952629915) (lf 106115691372703) (lf 53332622835744) (lf 3244369)) (node (lf 15235080355) (lf 8486466157489704943750) (lf 860261) (lf 138548666662936))) (node (node (node (lf 253969) (lf 12885549120) (lf 253969) (lf 253969)) (lf 7449468967) (lf 14430150867) (lf 2023603)) (node (node (lf 1237015) (lf 138553766936676) (lf 1237015) (lf 1237015)) (lf 549473243359494186) (lf 53332555767885) (lf 141304291885248)) (node (lf 4228112407) (lf 4362584096) (lf 7181475939) (lf 10200743943)) (node (lf 125906229502117) (lf 8560262138234951729288) (lf 15906726059) (lf 15436316774)))) (node (node (node (node (lf 4630585349) (lf 12483723322) (lf 4630585349) (lf 4630585349)) (lf 15637733541) (lf 6241787981) (lf 110016824868412175078228012)) (node (node (lf 3288604689) (lf 15301640259) (lf 3288604689) (lf 3288604689)) (lf 4362477585) (lf 990910679573217428) (lf 8523833435)) (node (lf 7896026205551422750854) (lf 16980123805) (lf 9298154428528259072156) (lf 3293455)) (node (lf 10625756950164884619280) (lf 46734143692805) (lf 1062977070778040516) (lf 1695879))) (node (node (node (lf 188423) (lf 12214362166) (lf 188423) (lf 188423)) (lf 102816082649251) (lf 663631) (lf 69826438324327)) (node (node (lf 10134659219) (lf 14227767375) (lf 10134659219) (lf 10134659219)) (lf 12148170899) (lf 123709622509781) (lf 8389607516)) (node (lf 972861642219094152) (lf 69823350956079) (lf 140202833862871) (lf 3195205)) (node (lf 8265006124671624741008) (lf 125908377182341) (lf 9076870068535266394278) (lf 94568200896536))) (node (node (node (lf 13490004101) (lf 12482895930) (lf 13490004101) (lf 13490004101)) (lf 11611234469) (lf 123709085556937) (lf 60480119504944)) (node (node (lf 117110136283283) (lf 138552693194836) (lf 117110136283283) (lf 117110136283283)) (lf 105015642841255) (lf 6241869851) (lf 141304358756543)) (node (lf 14832345243) (lf 105015911309487) (lf 123709890961617) (lf 3277149)) (node (lf 55528357404677) (lf 468418346611163204) (lf 128108608659657) (lf 12215091254))) (node (node (node (lf 647199) (lf 123158187999296) (lf 647199) (lf 647199)) (lf 12819243183) (lf 14430134419) (lf 1859795)) (node (node (lf 47832446984211) (lf 139654889193596) (lf 47832446984211) (lf 47832446984211)) (lf 9224227823600260169882) (lf 12839366271999406669900) (lf 3187075)) (node (lf 10805829783) (lf 12953575601) (lf 15772459235) (lf 11543085063)) (node (lf 1368103) (lf 745549) (lf 9224444023324234498218) (lf 100067101294636))))) (node (node (node (node (node (lf 1204357) (lf 109962706092076) (lf 1204357) (lf 1204357)) (lf 11745419427) (lf 1679555) (lf 68726792478821)) (node (node (lf 1433745) (lf 13422362691) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 50583239802900) (lf 17114783959)) (node (lf 100615582834835) (lf 12550840493) (lf 139103053766869) (lf 3285391)) (node (lf 14966579355) (lf 565315) (lf 8634112179769926238370) (lf 12214919222))) (node (node (node (lf 10000343173) (lf 1474639) (lf 10000343173) (lf 10000343173)) (lf 15637815461) (lf 6241755149) (lf 130307497500845)) (node (node (lf 10805715081) (lf 17046683715) (lf 10805715081) (lf 10805715081)) (lf 12953460881) (lf 51682885648454) (lf 16980599003)) (node (lf 17593863946248) (lf 864793395117523100) (lf 69825498701911) (lf 3277079)) (node (lf 88521223381137) (lf 97926681079912863791333380) (lf 1062977070777794724) (lf 15033171975))) (node (node (node (lf 1368199) (lf 116560447045686) (lf 1368199) (lf 1368199)) (lf 1053944579064430763) (lf 1695943) (lf 140203773485231)) (node (node (lf 7748434236364146507923) (lf 15302516836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824083) (lf 119311441666201) (lf 17249050861)) (node (lf 87421711769747) (lf 69823216672815) (lf 1843297) (lf 3162443)) (node (lf 6644097059) (lf 56630687899719) (lf 1908841) (lf 10201096216))) (node (node (node (lf 7379382255801213173892) (lf 125356808634426) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8707655931444491223180) (lf 1008921229322190992) (lf 811091)) (node (node (lf 117108257235077) (lf 138552827412566) (lf 117108257235077) (lf 117108257235077)) (lf 855784546461073558) (lf 14698569883) (lf 9445881518900173848766)) (node (lf 1302559) (lf 140200551833775) (lf 8302034753247350751392) (lf 3178861)) (node (lf 125906229436579) (lf 110514274869385) (lf 1925227) (lf 13423050824)))) (node (node (node (node (lf 1335431) (lf 117659287601196) (lf 1335431) (lf 1335431)) (lf 15503581351) (lf 1925327) (lf 7315693645)) (node (node (lf 1695919) (lf 1695939) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 121510330785989) (lf 16577650871)) (node (lf 118209782161559) (lf 16980074669) (lf 123709890928797) (lf 3211529)) (node (lf 1318945) (lf 1614019) (lf 468429893160960036) (lf 12886007872))) (node (node (node (lf 13221601413) (lf 15033860192) (lf 13221601413) (lf 13221601413)) (lf 127554490237064) (lf 14832738501) (lf 1135037413527748780)) (node (node (lf 14027071633) (lf 116561655005256) (lf 14027071633) (lf 14027071633)) (lf 3691405347) (lf 119311441649815) (lf 17114816699)) (node (lf 119307280507029) (lf 35738356244535) (lf 69825364418591) (lf 3227943)) (node (lf 123708011454621) (lf 112713432342661) (lf 495453140528414758) (lf 15435874311))) (node (node (node (lf 40133852274697) (lf 126456051843126) (lf 40133852274697) (lf 40133852274697)) (lf 59926672416811) (lf 5436448841) (lf 1144045712696787118)) (node (node (lf 1243006692703223812) (lf 16913129596) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 1499191) (lf 123709622395033) (lf 69827243532351)) (node (lf 102815008776339) (lf 106115691405495) (lf 53332555735073) (lf 3293515)) (node (lf 12013838499) (lf 127008023060679) (lf 860263) (lf 117657945423896))) (node (node (node (lf 112711552868493) (lf 12885450816) (lf 112711552868493) (lf 112711552868493)) (lf 7449485359) (lf 5704933395) (lf 2056439)) (node (node (lf 117110136348821) (lf 138553498501216) (lf 117110136348821) (lf 117110136348821)) (lf 1107989974220062870) (lf 53332555817045) (lf 141304358772929)) (node (lf 6375612447) (lf 1581121) (lf 9445746396616225063072) (lf 3252619)) (node (lf 12148056197) (lf 128107668971721) (lf 16040960235) (lf 14362574934)))) (node (node (node (node (lf 873787397950718084) (lf 138550008840236) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486322024707295297670) (lf 1053962173398220994) (lf 7315497005)) (node (node (lf 2214731785) (lf 14362894422) (lf 2214731785) (lf 2214731785)) (lf 35737416605713) (lf 119311307415701) (lf 8389615707)) (node (lf 6715326495144419672198) (lf 16980123829) (lf 121510330736797) (lf 3211535)) (node (lf 53330676293657) (lf 1613893) (lf 125909316706469) (lf 13422878792))) (node (node (node (lf 7231862348606289805445) (lf 17047126142) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 96218878664867) (lf 14832738445) (lf 8523735143)) (node (node (lf 1543675923) (lf 126457259802696) (lf 1543675923) (lf 1543675923)) (lf 12282405043) (lf 9076770979996205891734) (lf 68727732019293)) (node (lf 720660063086346376) (lf 35738356211759) (lf 123710025195735) (lf 3277119)) (node (lf 123708011454609) (lf 125908377247941) (lf 131407143526599) (lf 17046683655))) (node (node (node (lf 9731907717) (lf 12482797626) (lf 9731907717) (lf 9731907717)) (lf 486415151055323148) (lf 5436416017) (lf 60480388137040)) (node (node (lf 117108257235091) (lf 123159530176596) (lf 117108257235091) (lf 117108257235091)) (lf 34088551858198) (lf 6376104027) (lf 69827176415294)) (node (lf 981886983952621714) (lf 140200686117047) (lf 53332488618016) (lf 3342673)) (node (lf 8338730055520019054755) (lf 1646665) (lf 7047258185) (lf 139648178307096))) (node (node (node (lf 385041) (lf 13893107776) (lf 385041) (lf 385041)) (lf 7449600047) (lf 14698586323) (lf 2056419)) (node (node (lf 30238247673875) (lf 139653278580836) (lf 30238247673875) (lf 30238247673875)) (lf 549473243359494170) (lf 68725987057749) (lf 141304291655872)) (node (lf 6375596055) (lf 35738289045536) (lf 6778806307) (lf 10201653272)) (node (lf 125905692565637) (lf 8560262142083443769480) (lf 16040943843) (lf 16912711804)))) (node (node (node (node (lf 2483134469) (lf 12886376512) (lf 2483134469) (lf 2483134469)) (lf 11879637129) (lf 7315529805) (lf 139104127639781)) (node (node (lf 5436088337) (lf 15302418532) (lf 5436088337) (lf 5436088337)) (lf 11879702701) (lf 972894631594852500) (lf 8523833403)) (node (lf 1253401) (lf 12148121757) (lf 1826911) (lf 3326223)) (node (lf 88521357631641) (lf 55530236715013) (lf 1062977070778040484) (lf 14227767303))) (node (node (node (lf 319495) (lf 13087719478) (lf 319495) (lf 319495)) (lf 129204361715875) (lf 647239) (lf 69826438291503)) (node (node (lf 12013707411) (lf 14228774996) (lf 12013707411) (lf 12013707411)) (lf 12550856883) (lf 119311441764553) (lf 68727664902236)) (node (lf 972865490711134344) (lf 69823350956063) (lf 140202833862815) (lf 3227973)) (node (lf 1335331) (lf 7822338331541218279556) (lf 8781695141208057757862) (lf 12080840728))) (node (node (node (lf 10268844169) (lf 13893058618) (lf 10268844169) (lf 10268844169)) (lf 15906250925) (lf 123709085556881) (lf 59380607877168)) (node (node (lf 86321931657349) (lf 139652204838996) (lf 86321931657349) (lf 86321931657349)) (lf 105015642841239) (lf 6376087579) (lf 9445881521099734106334)) (node (lf 10805813397) (lf 105015911309471) (lf 141302345474257) (lf 3211615)) (node (lf 11611185315) (lf 468414498119122952) (lf 15638257893) (lf 12483526714))) (node (node (node (lf 647215) (lf 125357211287616) (lf 647215) (lf 647215)) (lf 16040468655) (lf 14698569875) (lf 1859763)) (node (lf 47832447049751) (lf 12953542837) (lf 12839492374438441861196) (lf 3195139)) (node (lf 12819112095) (lf 17248559295) (lf 15369789603) (lf 11543830572)) (node (lf 56628540137507) (lf 745551) (lf 1941613) (lf 102266124582956))))))
set_option maxRecDepth 524288 in
private def p2481725 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf02325c44b0c95193e225864e8ca3112c3284587872a161a2a2c4490a891506224854087ab0e441ea43d187220f421e9c39107a5294e1428a52937711244dd492f808a24ba4dbc637136d2afe43485d310b52af607c86bc957714f42b44ab98d160f3c2dd4ab788d603ec2544a39879e28e238dc71b01012ad631886e893bf1a2435786e88697277c1a5498b8bbe262a559c6710b492ac62bd859e8dff1bfc0014aaf80ae08aa556c69315492aae1cd83de955318dc36a4aa78a3e1ba2552c4f70d711bce2a386f292c302b44b04aa389ee1af2550c57f03ad2a7e08982ea953b13dc4bc4a9b80b204fa54cc68f022a0baa54bc045008e1ee434482f0952b29bc371820d0cf60ba2549c10f09651e2e42f878a952319f433c85fc951f1a4c35f4a8d89da25e2545c05f026d1cae297852d127d12e625c8080833702040cd84b98e2a1dc439544b3896619cc25c49df93be020238dc7690e350b4e16984aa9513149c5254a8790ca21b42938862950b07ac11943c3871e0f0a541c10909692a060f6898a8b4307b42bd85a094ff03d44dc499385d60ba4085899294fb041c09b4a7b841a0ba253cc03101e529de2e785db116d29d607a84a894e701940a04a7186aa0d4c0484959854e2562537c6890dca1b8c225867b0bf20ba4108864c94db0d9c1b4809094d7043c09f4a6988d60f1c25546e780be02ca372c6e70cde1b92533c57d0b3d29960228043026d298e35e8a618cc6121252fc46b09552976015822a94b7114c32f49db80ba276a52cc6150d81295e34986bc8f171e2c0484a5581ea147c25a4a538bf60912528c23903ad293e0318230949b11c429084a694971a4c36b46fb8ee21bec001473f8ede1cfa21bc4b7097211ec2a14071886e01c23a8c75108052926156832f1461291e339849a948b146424e4a438a0e13aa4afc2ed05d60a1c4af4a4185ce086c1664a3f856e0b3251ec2cd0d02127a51dc60d0d8128e603283f48e0713dc24340f98cc6121a07bc0f901ee1c0a51bc39b143128d622983e294670e5c2ff85a4946303ec16b4a2f878e16c2516c20912791c5e38b808094571fe4191883694530c743fc4a2784f2091a508c5cb142128962358486944710cc2d24a21865a0baa505ca0b0d46287e19187f8943b06140aa474b8e96100a50dc46b090928662b9858a942f043c25b4a158a96048a509c39b0bae16420abc0c302ad28462b986110b19283e1cd8950941b03d41754a0b8d4620da504c11305d9281e08782ea940b0a641bd4a03826208aa500c20905d127fe1db85a48e9b1d74383c4030e0e1d324fec28103a6092a0abc18302ad27ee1da85a293f319842c649cd8af6177c4e649f593a607cc4fa49f7856e0bb24fac22f0b3e168c218802b077d27ce08782ec93e315ec34583cf0bba17024f7c615122527b62ef822c93d700f401f82d893d3124c1df49e78b1a279633086ba93af141c4eb49e383620a9c1c249e181020d344efc71b0ed21cda4eec60d0d75276e0f9822e93b30604056809093af11dc25049d58af60ec42ee85a293a707cc1de85a293a3042c04849cf86760dca4e6c1e30b3d272e073849e9393016c1d983f48e8f02b413f80908dfb1bf43a38402938f18dc29386d8938b15cc2c649c3853a270622c865e937f0f542f083d0937b1a4c35d49bb830e13942a149b988d612a24dbc5730b5d26d633286d693670a2413f823093630d0416b49af876216724d6c6370cad26ae34782ea8297052c4a347498e92100a4d4c68905d5269e37589a58a7a1a1c37149a381c6146423a849c9343149c36b499f86c20baa4cec20d06ba0b9a4cdc67d093926661968376932f0d641ad8090932b08c40e5823293270834048499183c608ba4c7c57b0b392636312859e931715ec2d149898d120da41754987886210bc3654985842208ba4c1c6a30d95260606a82cc92ff1abc17e497d879e1a2c25b497b8d26186435d49798d321af24bbc6630d7925d6338859e92e70ec42d1497184120b04176496f841208aa4b6c3570d121b824b5c5730b96163a4b4c01712cf0e3c1c883f492bb08344ae835312cb19d4177496384120b04173496184fa257e0bf809092bb0d4c173495b854208341184959854202424abc2330462072c0fd495588ee12724a9c3f707ea10a41e149498cfa15fc4a4849e92a311ac244494f8d0e12d24a6c4cd01ae04f239ac7730e69252e0f488129127224c00b48bf8f4222fc048494981ae005a4a3c479018d216642c878b002d25162f181f1045d250e1a086d6928318e4319893f8102100c38b87730e9124f617482ed0312046249dc67d091a168a49cc50f093924de23a84b6926b0adc17549338d521a0a498c57b0bbe16f2497c1830186045a496c5270aa524ae23a84b492530adc10882e90b82170c2c0828b0c9d249e0c284ea924b11d425849238bfe1aea490c0d708f2127238fc7450e170204385871e849f0bd435d824f06e5247e1cb8488923b065c1ba491b83e20b3248cc47f0d051c0e00180810dfe1dcc38b470180061c0c3804917810a021c1b549158006100c380876f0e951c26001870b0e11244e34c86ba922306b40d080908827104c00b490f8cd20b52486c0fb0955242e10086390b5d242607f85290672241e254866b05ad24161d8849a920717542e788f292030cbc47fc29906e5) (q (ReplayFast.packedGroup 6 0x11644ef4b8581f628c433584a89707184432c4b818c221ffa5bfc2bb14592df60f781e110b12dee0f7841296e30b3451e82bd05762dc25bcc57b0b812dde07a851f111d2dd6340849c96e7133424f4b71877a0e3a5b7c8390d3221420a9c2fd0606054a5b6c33916d7064c1ba4b69850e0a2437041d38502074c1224b678d3e21aa5b2c65307b92d8e15b82e896c31cf43a54a55824629542a94b5f82fa045a5aec6650da9274653882e905d608544e84b5b8482075a5acc2c105860e3a38ec2af05621bfa387c3a50e3a1c3a5abc3b116a6168a5aac53d12492d4e33e849e96a30c543ef47298a4e1b4a05cc2f70172051617a82f70bd605143948750969f1f6c18c87fa9283197c32c845908a225025a6c47f057a1a0a5a5c27104ad2d2643389f110b52d1e158866c968b05ac0bb855282d30ccc0b48374968703ac06c877a8aef0acc2bb42b5856a11bc336416982d20bda2bac5750b152d0633385b0967f110c21f85710af616b44644b3d8ef21f8c49f4b3b86821b5259cc19506f51d363a684fc93530d5c4d44b37862a0c4c3ec417182e20bda59ac4fb0c261ae2599c09f0cbd2cc621e84410aa12cbe15e87a0965b0e2c1c38484965727ac3c24b29887a110c32b4b2790121df4401893e964b032448f4b23918a22743d5893e964311ec3414b1f832a1c12307c57f0b4918060c88374874318041d0860f0e412c7646780150016004c3e44b1b872e169258cc19706f52c5e1a483470e2d2c560ba81229597197c56584590e2d13fe57f84fe9627036407587b096232bbc156883c807700f401d8126961f0c5c19187e0961b14942a94b0b887a110c32e4b0986420c8c3ec4b0787260e543414b058ea21bf4384873b056615dc1d34b03887a11042aa4b0188a213d42a84aff890e108424444ff8e0e1d7427f475995ea1c5438d87590ec214c42358951090e108427f4afd87160e1c2444afb83220ccc1ba4af9906e1bb440f4af7832205dc0914af588da135c2434af382da05bc36b4af1888611043694aef87160e343364acb8cbe19642288aca86871a7c1a1863b0da90e86300859107421c82576c6310b792bae19a86d695d30cd456b4ae78c6e1b4a300c6010aea1632572c3ad0bba16720a1c1430a3e13aa509c877142524a60058928824b00f401d812495c7188c30f8ac095c31a7c19a89a0958320a45604adf8bde193256ec2e905da062405e811895b7065c3f84ad98d3e268256bc69f15512b564d0884895a709fc3264ad18736163a567c4ef09ea1d42566c33506e52b2e31a8720959315ec32f865d0bfe18c42ce85bb072e2b1e1e283dc958b1c1439e83ca958715cc2d841d183a21a0a4bfc00b12fd15362a6865e95830054009800b0efd284e00a801300161e5a4f4c61114251b6e25984b70db627a2521c6770dbd27d615d87c893d319f42dd49df88a224fa4dfc5ff0cbd25fe00a801310b124a600a80130edd22a628f86e28e3f10fc38f83cc914b0a6432f48a18b46167c21883be913f1a1432185ba823b060c061811c913719e424e4897852a180c49f4239857e08e40ef820903ae19c417682e902160d74048805f054a08aa449c0d7020e053c09b899d00be0242447c4b3096a1a2c1e9488d8afa1a0a444c2bf06c225fa438c2c7058a104241fc43508621282411c057016515de2bb866c829f0b1c23c8105029e031a2e1c681094116fe2df86710b8520161c784a08fcb1a3449440178f52005a3e4c7b5107d1ec63bb87c88f431e1c41147978f1e20123bfc7830fc91dee3d088928ee71e943b947718f621dc23b7c77b0edd1da63d687688ec71ee43b1474f8efe1d3a3a4c7970e911e7635389e88f2700cc4ef4447888e26fa20bc79d082d1ce63cd8738872301241c843d5888e0f521e8c44707a10f4e22383d28e871e743a143cd887e0f321e5c43f07950f2621f83c8879b0e241e643cb87120f2a1e4c3890791105e3c98416802b005420b400b8016105a009c013082d005e44d8016907f229400b47c98f92005a411c83f002d201643880168fcb208c00b4773912e005a3b8c8a1002d1dbe3f280168ed3227c00b47639152005a3a7c805002d1d2644480168e87223c00b4739911a005a208c411002d0e461c8801687270e4c00b4407880e005a1c7c38f002d0e561ca80168e671ce439947298e721ca2389c7390e251c4639c871088071d8c20140818ec60202001c76900051cbe3b7872e8e7b1dbc3a147218ee61d2237fc7730dfd1c763b9873c8e331dcc39047158ee21c52201c74f0805020638e80808e2b1c5404047058e320202001c705000503de01e80f692cf002c4fa4949872a25224a9c96712a516862ef85a093d311dc52149df871e27a24e4c4cd139127162e589c4937f0e444df499d857e26724d8c2ad136125160328944840700fc1014101807a0402102c03f04090e9e1c383a68c83110c3204535888214d2298c4410a6114ce220853287530e1c1d443a5870e0e92029c03b00a5014601d8050879b01041e643cb80820f2a1e4c0410791116e21e845a820700f408149d986c2277a3a3c44b0e8d119622489d8877f0e3c1df40678086019a222c44508c9119e222846688c711142314119808a046208ec0450239045e02281168237011408d464d8896193210bc047042d150e224854289030e4c24043c1871e) (ReplayFast.packedGroup 6 0x1aea65bc527137132d6224844b0d461a243744cb38cc62b9a658c479072532be18c880a995b135c35e4cab81ea12b25dac449080a112c5da4ca9820e0bb2653c68f140d32960cc870a8b37128424e859b006a0fac1e04c8f855a323a651c40d081e1124202844b0d321a4c4bf89d911a5328614b893e993f0cb41b94bb5865a0cbc5da86e8993b1c8414882970e2d326e075874298db23cc63688ea9933311c62b809084271a3410982e894a3082c5284c978a5a1b5a4ffc1e50c4e27fa64ac6210c4e0052649caa910652b5656a884a992318342c84c8f86820b52646c2eb0cf60adc365883499170ef42e14b2f85762cba35fc6190d7d2a0e23e8a8299131a4435e4c87988e0ba40eb828306d932163888744897312e40ce4c838a3e2762528c2c50b06077c5284aed83fa2bb25dcca0b0a0e1b2a449c00d11252cf60078b3c8473003c11c4b5b8b0a2d6a5dac6af0d561ab44bf462f89ee295a314c629081618ba565c52715952c161c38b0496170a745da475988821d624a0cb0b12810e7e1c3839e8c6b110c31a49df887a277a395c4410e5510b60f9842c8df70e1c37d46db8d0a1b6a5bfc69d17712cf60088b7e93b71fa459e495f986a257a4b3c9db12cd25962ef8964945b003c5164aaf854a2aba51bc5cd146d309e2f18c269843178c6104c2f8d1230ba50bc68f142d2d6e1628b5a95cb15ec572471f80821c7a504c68f141131363478c4c969f2cdc5a74b4381de2d0a589c0e11625227e2c0889e92ff217c4bf414f81ae053a5eac2b917a9111e024844687ab01241ea43d380920f4a640c66f0ce20a0c14585fc98ff19c44504c7d81ca31ee0f782cc98f30ec424f4c77878e114c2e883dc98eb114c1ee4c738cc61aea638c5030a160052637c82517f620b2636c8b517f6238a635c5d1078e2e32634c09f013a196a5c6cb8d095510b62f183b5184e10b42d34c6784221a345bc4063854e018a632c34f057e0ba2557c1eb155d276e2f189da98c70b04630c2c30efd317e1bf86ca98bb178c2ce4c5b81da036c3bf4c5598aa20d25bcc5df16f1247e2b88667123e168a49ecc3512790f4602483d098b329c454c809080cf02a4033822e98af0afc106835d05d1315618d87fa98a71a042584bfb8ba218dc5fd4c5184be17bc3164ac38b9a2b0a516c0111459313e34986d4989b11f408984ba95a317342b98ad088ab11540cc8556945f17342b98a2e989707bc0788a3e873f0e641cf89149893149c4d08663094d311e176818905d131160c684ba988700cc1df4c418d261b4a61fc4810d0530f63f78319101d30ee23c8c390d020b3261cc1e103de0e4a61bc49f093a10bc1e04c35808a011c1764c33857a03641664c31845a02a41544c2f841a0d9c1744c2d8cc216c2615c22d005208c2516c2c11459015e1528057150928061608a00985319f42504b41968212aa613c05d076a0fca612c21105d9060e30a89bc8187030c0c14c23867a18fc36a4a21857e2882610c05d183f07cc119442d885a119a60ec5ff13791ae627b85270d261ae42a886530e51306e0f081ef0ec5306619187dc9113294c4444c1790f60a644074c158a4e26dc31b81fd1735304e43c82991019304644082991029303e19689c6981b0f3c1fa4c0b86822b5a604c49d093603741c74c078c1a271258bcb170e2e14ac36b4c058ae617242d74c0385321ef2031c0630465060e0c18118980314e435686e297ff0b0410982ec97fb0b041c840a9845a02a41174a09858628224b2c57b03e6078c1c885c092531fac49442e792ca0b9a5fdc3c70a4e16b433086d296430cec36b4a238d5a1a1c59044398872288a5fcc0150026002c20b82c9160d2fde07c86b897eb1a5430386ba97e719e425042ef854e0a84538809102160bba5f8c10712992fbe087868f098224da4e8c68d13a11bee37d873b07492fb6073885897d7042c09f4be9828205f409e47058e5e1c125f3c2110d1a0ba25f2c39b09112f8e0328232969308442ed85d516910ea600e83a897772eec35d40978136025c2aa4bcb9682129a44bc339112e13c45e54be18d2a182c35d48978d7a1b0434b889697bf18344de497789ee25dc3814bdd853a225e309889697b70f1c2564bd98ebe14ca5ebc4f109f21c825eac2bb057a216236dc3cf0db52f4e27b855297a319ac255493981f629a2066c0ef1271032e06580cd0dfd2f3e22b893e979b038c2514bcb89f22ed25e4c7ff063e1f7a5e3c673093d2f1627886970d792f0e27c8bc18c261b025dfc37306f62db419b8199127d2ef607a82ec977719842c54bb98a5a2b9a5dbc33d067e24fa5d9c60317652ed614a8897127e2ece34a86ba8c6b18ec31a893e976311ac3814027804e00c41174baf805600d41174ba788a62e9a5d6c0c9147d2eae0fe85b2820302dc0804ba981ea297a5d3c5d1078e0f8236ec10f142e12cc34086dd05d526de2e489b6947b03a451e4ba587e20e5c2c54999831e26625d1c4f70d812e8625b84b1031602f408b4b9f955219842d64acb86f21b644d08193033218ec31a869d127e2b2c4ef84250aa12e7619087fe886f12cc25b84370d02063454c4b9b85d20cb436c4b9988a615525cbc29906f12e5614e837a971f1a6c5c74b9388d6129a5c8c47509352e3e34e893e971b199c2d64b8b8b021a0a5c4c50709392e1e1d989ca93bf))) (q (ReplayFast.packedGroup 6 0x34dc6248041087e2b2a013c68d004e0adc61a821113ee0ba40878107025e3514670828b0c9e351c0f08b7a9a8f1a3410889f7025e28fa6a2c58318f60e526a1c395051633826a0c0d501ca1e5a69fc8e7196e2372697cd311a5e25ec4718ae110cd29d636a86d90d26149c4734027804e29d43f0485f90f6149c108868d1a76198c34f84a910be215253ac02710fa221469f887b14ea215434f8d3a94eb009c4428d3f04221a3415f82e9065a21ec43e831114e934fe108868d021e13042638a091a1a0bb45ff887910e61e5c642800501be016443f813712c208ac0ec81eb13d2200253aca891105009e41780270fb50f36557877e804f08443468837004e20b42938a7486ef34f4415409981be1dfa013c2110d1a16a408f84a5021e13042638a091a1a0bb45ff882b104a1dfc1968c85000a006401380df00b220c42e381370736063c22983e306ee02641e64a7595c234ec40e866314ea211269ec52713722b8407a8845103934ee29382110d1a2684369832d0c620ba433f8ce096d70cfc5b54d398a4e2e4a562c43f158934de1c48c49112934d601e804114be1e8a5b0c5271342312450d85510d361a741e5841b16c134ce3f78ae10fbd34c64738ae110d534be4078ae10ffd34b60718d209a57150c25d4bff8d1a2ffa694c1930aa5349e31787f69a3f04cc68f4d2581a6037c3e44d2381a6037c3b94d2181a6037c3bd414b857e041c0a54d1f834e257a0b8c47d0226031c4dd8c4c817305c405c4d1d859a07bc61b4d1b84220adc2c181e1190d339e3528b8a99ab03740788b06990b19fc1088ce719a90f361ee83e3079a32140284d198066168a68bc6ab0d5a005268ac211004e2de45fe82ec93970ef44e5498982162622689c21105dd344610882ef0461343e02c8065186d07de1de81f70b49343610882e69a17017c09f4d098362068c0484d07814a05924ecc32d06e926360f6898c8db7177c26383cf00ca27c436d83f5041604244ec4d05875a168a681c13b0282043402f8090875f0cdc1d74d01834e024267fc00b002600543b44cfd8c92338267dc519179933e63568ccc956b2ad432d4a99812229b454c4cf7986a29b44c949918412264267ac1f300d600da679c087037533c619686310a3e1b9202ac055028133be61a8a6d05d20bac10a810b012133b60308ce899d701840484ce9834e0502013c05904220b9c1768c2b004e258409b4ce78bbe259a672c059153604f44b080310455338e069879699c3171422385bc981b140c6064cdf8c8616042e24cdd86c2269266dc61f0b4930ae33f82110b8230ac5fe4cd98d562232667c5df0af6274c66a86828a2b14546674cd788420f72178c361057e0bc266ac21117fa2de2463c483115a231a669c20d01212ff61618bfc981b142c25e8c0d0016004c1c8892499a3002c00980150ee5333e009800b002a005a666c3bd076e332e20b8013002a0e3a4c1c5150c46260a664c57f0d05331e1db86270b4d267e15f899e998b0ecc2514cc38d5e0afc3414cbb808a012425b4cb5808a011c1734caf91ae144c3f64ca382ea049a64dc0c90245326607a8c9583fa31c619682e6891f19f424785a498b31d9429a4a0788ea281a047c08f1931256604789589867023c64a4c0d811e31c2177c08f05dd2fe60478bf8979f023c62c4437811e10da4e8c08f13a1002e047800a8027023c0094893811e224a11cc08f04710056047801494e3023c5384961811e2582536c08f14d9265e04789969327023c4c9495f811e257a3f2c08f0fc9024604780909223023c48843af852a0dca02ec05d075e30325dac96513d92cee2ef8b3a972b126c019849c967715ec4b2896700cd2cce05580b10461281e25f890493b30ed41c748d3809225a2467c3b10945232e2a9841d0aa9231e46e87f70a2e142458e48ad8a32141c28a892890ef0cd41ba485f81ea211615f82ec90171a7c59d47eb865e0dca202c1971409023e2028877011e233c42288ff10160c943f54845811e233c19688ad11a632d4422832f10bd22b604788cf066a217e42f83110fd5222e1cb83f290530a7459c47998d1e0afc503444b853a0de221dc1991729103e07a82e6881b114c32e4405811e233c18e87ea811f1fac0478877081a1a6420286ba881b217c047887706061faa202c615195d023e0478845080a231c306888b0f3210ec2ea86bb0cca198434a86970b16112c3608421066e0ce4585893f16660dea202c40d0ce21ad444587990876103c202808f105221140f889d9101618b430a82990b3e171c2ef85e30d76232c45686610d2a1a5c1b9837b0d82197c485816d083a2f3a4ecc829060e276442f440d93b2217c206808f10891036414840d05320c1c405440d939e10324ecc08f108a222c3cc843b0d320ab419786bb0c261d0e17b837302d21af426e8b0a88971834047884511161e6421d85d505ae0dcc1ba8bbb0d8205ac14e8295084224fa224c2b9123510364698bb506e5023e2258449081e1034202808f12fe27644698829060e060c405408f811e1a343448cbb1195023e41482f31946231c15b81f1059a10342078405011e08244948c331935023e15b81f1059a023c20782ed017a330c18f80eb048e2a843a14cc3881a103c20289289947328c4ee4cc183b228fa65fc3c7094d32f634c89dc99772ba44694cb98c2a) (q (ReplayFast.packedGroup 6 0x2842aa4ce38c5e220a05ac68117fa285a013c0b5106e009c07087f89837306c1664027816a20dc01388fb056e0b340ec81e903e2206450888f6992f077c115829f054a0242395c72b15cd31ee0bf8cf306d92c163b98a8797f61d220a4c20d045502d60a48a87056e02d4083812f143a0b3205aca87056e052401388ed016a03540728a1d002e08244b18971065a19c40eb82fb0c1318dc43281718d3e1b5205ac149004e21f45438171098e238426688d708d60f5c3d388c311da28fc0ec81e903e2287440888eb016a27144b5897b084618241d188ef0616219434f8335192e2c1250ec1e103de005a0b8c2b711da0f4c459817111c213441e380e9059a07640f081e903de07c4408801711d6251c561896b12f607f41cb88ef05ce0c8c18589d7143905c6347897102e2035455fc0e5002d05c615b817118f6005a543c149105d1ea61ba8373013a0a4425c442d876a33d42164523933a1ea402c805f002e02441af89628293052415b8a870a46041c09782cd03c207bc3cb4523950e009c44081490a4621ec2938abf19c6359607087e099c7149c3f08065026e35540cf8cd3065a354255fc87b056e21cc26883c701d20b340f8887f094e2b0c33181fd18e21b5a291c027098e0f4c29187e0950f0524543810f020e04bc55f4c95856e311465b82cd03c207bc3bd4c45859a2f6e0f081ef0ee52afe15b82cd03c207a40f781f117b61dba543c149004e2afc62284cd00ca2a1c472852719292a1e55f8ce30a4e2a1c18487ee9abf295c4734d3181aa03943b94ce380ca133464acc951a6603841918d55026e34c40cf8a4b065a334a64ac3090616312669387ec988b052455f82b7004e134407482cd03d207c45ed8bcb1af631125e5c8e5102a23cc570897b179531160a48abf09a20adc07482cd03e231146b4832d066a0b9c431885b10ce07f45174c4582922afc6a584d1056e03a416681e903e22f6c0f781e10616311419f833d0ede224c0a7818f03762c0c46580931ad9311652588b91892239a5edc323061234ba55fc2b7004e1a3c2638971186a0bac1e98523157e147c25d8c4d18720e4c07282cc957f0cb455f4bcb91f20c2c4344abf8dae1a7c55f8aeb86161f7a55fca4b0fed148e15b80e11889052601385230f1e052428f852710f61a3c08784c712e20f4c25d8c4d0d020e4c6af87e08293148c0138881029203d4087887b157e21e42668bdb10e52afe4dc887a8293148c0a487e08297129c33186670dae32542d841498a461e3c0138881029621e426084cd029221ec43988550ba60f1c56c832d05ce07f45e5414b8a46009c4408483029621ec2688065138e0cb44b182e7041a1e3c53a879701a635920a5c68f12e2052c1968cb505ce0bac10682c30f2e1f8453ac05901be35920a5c027098e0f4c36b869f10aa1f8434782bf186a26743cc835f012225c46aa8d5f19c505260718d55133a052c0a4835f0121148e53a8027157e35ac57580f5021e35c422085230a56149c47387a3112a1a4c35d8a570a962f741bd4d71906620945ed882c9ad7131c26688d511b62374293869315cd2bae55f8a75004e0f4c57584d103a6149c6ba88e701c6295c2a5887706ea218c196814b0291074e6b387db01c635544ce814b02920cb41af809114961ed20a4c2bf1aaa258c65a82e719a60bac0cf81490cde04dc17e830d00b2104c0e94aeb9ad635c428f8aea957f29d40138abf01ea043c6bc84cd11aa236c6bec527196732cc2544d799aee0c446bc8d7b8a4e1fba6bcc7ef1a9212b26bbcd770a4e20b26bbcd1f1aee1b5c19a885b17b6218a6bbc6630d3e12a44314abf94ea2afc26384cd11aa2b846b9c86106221fb255fca75157e35cc6bac5271ad61fba6b9cabf0a4e147c01383d314ea20b46b8c68f098212ec4b886811a42311255fc027157e347c6b7c3110fe92afe55f87da9adb1fbc6a28b8f15cd35ae26087ec957f009c1e98a7515d6134407185191aaa0c4455f82c3128e051c669832d1ad31b5c34f885b1892218a6b3c81d15c220b255fc0e31aaa2afc09b818f033e21dc669885b10c60cb4624c3c718912afe025804300b220144b18971065a19cc36b84a10d3e0e5c42d8863157e0f1c1ef4805872620126aac05f034e04da575c68f098225c46908c45057e2bac4304a759aaa009c53a8d4f8c5e23e253acd551a9e131c6938d630a4e29fc53a4d638c5e239a6abc62f106929d603284c714ea358c09b819f034e355c6694d639ac2355c4b14a759ac601944ce8a751ac2359609b8d01833e340253ac963065a18dc53a4d638c5e1ed26b0c62f1a49357e06f8c4482e30b0c0b84d5d996e1fba6adccb711c935563ed8d55066a0c4440e4d59864a1ffa6aacd4f098e009c6aa88e50a4e0c4468f4d559a9e131c1888d549aaf0cb46aacd51150f2ba45434cd3996a334c1734d518c6e1b626a7c0270fb6120c268810f1a9e034c06f8d511aa70b043bf4d518d1e0bb4104877e9a9f120c268810f0d1e0f4c622868105860b0415f84bb0a3e353c57588589a9f001402c8137031e069c0cf8091041a27641734d1f90d22bae34f8aea988b043c3478c3505d60bb468f817104120a1c09b805900be0e4c62280909a9b152c1ba4d4b87120e2c44a8527094d35263fa8d47878e1f9a6a2c03d008212b2675c29706f52dee0218cea9597) (ReplayFast.packedGroup 6 0x23b42918608881f1fbc0a587f485f7016c02f80f3056e009c17d80d5020e257c09d42fb804e016c03283d3086e012c07982fb081e10b647688d71166238447585cb078e2aaa207c06500be0164021840f056e264c196842d0ee208240478ad910d110b629388e50e9222dc2168970881f016415b877312e204b462242fb80ca016402182b703e20b3409682fb13ee0e5411188a080b703cc15b802711a6057c02d868d14ee103c2f087e5130a07840f78390881f0adc346821105d2234c2068d7902be103c46b88b311c22874475822b12c205040648a0e881f0adc34682111af227dc07a82e911a633a45ed822b12c205040e9c0e10fdd057e074813d059a31f402281e118720e3c24f405b804e03cc46982b702be016c338868f07aa31f435c85c70bc6074c00b88eb11da287410486370456075c147825b1265074e15b8c7d03a6103c4a688da881f149c469894d0ef6271c6598209065a103a4a6cae10a4e26e407a813d01c22bac69346b991a60fd44a9894513220ed4023838e80b7057c01380f311a60adc53b805b07aa119435c88eb11da28742e78637180a2ba40fe88650456023c14782a51267196430888108d73074c35c8527056e240c31b8b9b03fa23ce2d7866115cd016e087805b086e25c46ba415f804e03cc46982b702be23cc50e82cd01c21fc2479c68f03a6052c35cc8db0d7223ca0a5cbfb029522de07087e68297149c570885b0612052a0afc3d3004e03cc469843702be23b446b88b311c20f1c52f80f5027a25c455f415f804e0f4c21b80f311a60adc0af8c6d03a6149c60a88db116e114c2a884f711e71fd419188f882bf0adc0f882cd01ca057c17dc209140215fc64382fb03ad234e06a8107027910b607a8c9483a71fbc15b80e111e631120afcb050ee103ce417802701e6057c3c7893311061f844408693004e074c43d852715cd074e34788d282bf03cc013815f0d1a29dc68f87db03a61a3462480f519d220b20e9c95703a603d467441d384221a346868bff05da3394161877b0c5e1f220afc7db01e62534013842d0ce6057c071849d093e13b4284899d008601640328c37199a074c07a810705ca35dc1c781e316b5074e0e985271abd267633980e3093a05840a0415f81e62534013815f0086017c0328d67181e03d44ce8091033e0d7c09d89631489057e079894d12ae057c07a85271a9e352c4dc8d3f1a8a22f46114c0f92ae149c6b8415f804e057a216c0f3129a009c53b8c0f189203d4085842d00be01940488c571aed10b6624810b020e03d40718141034e02441068c571aee10b46978c97053e08ac0f5877e9893038c09e813b1aaa01644af868116b2127a607c9570a4e353c6a588e51a8a31240328c0f01ea34fc256843f1845303e4b88c0e989322e431788ae981f04f4522cd611a41255e6b188d4929b009c347810f00b610dc469897107a601946248377929a039c1c840f3804e0ddc3c780f31267347c42f40f3804e2204079887b0fc2149c4728873126619cc522887914fe149c472887300ca04fc0d3819f181e334a499c065126603d44dc84a910f211a4522493391e625c409e80df0f2d03ce44080270d1e016c21b88d307a61a3c087802700ca04fc49981fd086e0f14079895710fd0dde1bb87da99d3149c25486631a751036108868d0bbe25944c24377804e10343468a771a3e0844346837701c61464522899b0d02338462382e90516024402f8ce886ef084434683771059347e108868d021e10dc5048d0d12e233941c848d380b6034c4694cfb80ca32ae1d885e307e9052e3f38d490ba6052a206c7db081a1a3c63dc3111acd3046021813c948b038c522415f827a057c09f4acb937212b41e388ae881b10343ed49578ae6172c2d84933908a31ec173440d92660194206858914ee009c47988d31596038c28c8cfb064a33b45f48141093a226c4cd83b3075602443408477160e083462b8993002a321c4b08283051607644ab85fd0b8e17fc67d83970b212b2e03288f3105a20ac2938d3d1372082410680f514ea1dfa499c40d004e0f4c21b8833104a20b42e583c70a4e052a206c40d0fb5119603285e313220fdc1fa83b512d22d64083813f015e257a079c065021e04fc53b846518f625840798c21129a24ca232c065021e04fc17582e70d0202d410684b508ca3082079c5e300ca043c09f82bf0d521e644af8961015e308411983f901e6165c0608682881b29dc013840d085a20c2469c10f00b610dc4b880df072110b603288f30bc626444b488d301be0f542164a77808a011c044808b196a21141b648f3820e034c09e48d380b610dc06f80d311a5103601383d3086e103447188f3116a288629388e58ba60f1c0a5440d864a009c1e984370dee1034071851919f6127444d84770d96187c666440d94ee103429388e511b630446ad8d1f01ea288456548e586222fec570885a881b22c44728c170c6e10320a5ccab029535fe18787fa9af71fd45fd87e6886f043c21b4d79856e1a340878cf5086e2ffc06a8d7581ca0e426b6c1750951353e6a788da9ad70c1c40b405b8d1e043c21b8cf5027a016c1e949338d520afc347810f08ea211461a8b0703aa24ca6b4cae11039016e02d8bfc99eb1a3c087813d0276029c4af4c238d26149c52b84f909e2308c6208b6b0c7a24fc0cc837b19e7)))) (q (q (ReplayFast.packedGroup 6 0x19642d6841f08ae15e449f46d191ca174c1e386d10b6526760f7876e929b0c2c6b547d183d207840f7874e821b0434366836f105e253447780270fa20c8c4d1899c929b04341b786cd004e1f4441789a3129a204444c87a711861fc4184886514ae13ec279837315f62216148888493470cd443283090fe1267656d83749303065438b494d863e1fc2317cc8f15da1b52075c0eb0fed13fe18f8816821b1b341b7810c896b11f408984b4821b009c0868d5709fe0cd4317886b0612349a43bc3090fed03ae07587c890a71ef418387c289ff2474429410d90ee04344c040f989fe03e243bc981129a0c8c185819710ee1f7a4c0c94d105e065c1ba837b066a207418782990ff5253601388f18f7e23ae475833506161f0a475c32118060dca442cbe11941195636a83730caa26f2429c62f0fa91c9e3468211126116462108590807f2db464e8bbe804f00fc47888850e4e23f40138853106e253427c84f10ff2234445387b706120c7c436881911d61faa4a6c03f110a1c9c47e8837004e214c47888d1114e1edc35e86c10d321a5434b886d060e206430d8bbf11d70a4443ecb6d17c232845df4727807e28aa137c0e7129100fe01f872710fa009c42588ef0d260cec3d388c3023e1b544e78375013a09bc57984b8916f18dc5cf4727807e043441746ff857a26020e9c299159906062be8cda821b0c8c3f8403f804e00fc0e9883b0dfe0604441810d10f62a241a088550e330c243f04181807e1bfc0e9802710760c2c42a83410e4e060438c472789821c6656c887a8dff074c40f45b588ee2e220e9c03f004e1bfc0e9810d0b6a267447385270fee0c2445b45b590a21a4c3ee830902962b52086c0e9098211d424f849d0e4e10bc0b0851b09c22534507867505720aec42f84b506520e440868b8703760f4c55785b500ad074e01386ff106a267440d415f81d2074c0af847911d51c266bd87ee8dff1c6401f830b0e1206041918d32830303a423a89a3093e127428387270302253450786750576217c25a8cbb071e04c40f78b870dfe08ac1e985b50465283e0e9815e929b003455541818302150a475c2cd03e23472393c0e9028204ec021805903a6042450e47198fb600fc38489a318f51c2601f84c10e121f6c1858d328e130c8c01f84c118f501ee41c83110fb900fe013807b007e211c43c899d11b900fe03d802719c6047c317803e8dff05045f480ad0375175e0708ced17d2024201fc851106a0cec1ba87f7061221ac47582ad0a9600fa295cc13159911be2eb861108a62292081c5d70b1501ee237840f02062c04384832106160c8c19d837508aa063c07a813f1a66019403d403f867600f438c852b0dfe00fa384cb010676047c3c0882106ea1c240c981990fb60c4440e869f055a2c842a5803e8e331c241c38a1a807f0b5401f82d68a5714ac694470986762d6c01e8527141e24240cc894c8dff06641bc80a18142155a081c10308df20ac19187ec8207040c207cb0f103d040e08183210fb60c94081cb01020613441eb840f085b20b419187ee881f0cec293842d1a721b644da85ab05a9040e58084c700f7129419d811f081e1f6c22a830b06ea1f7c081807a88ab26c4575440f894a0cec08f86ff00f60c8c1888375103a040e2a5840e80f70cec5ad803d165a2d14081803f05aa19ac15782b1090a121c011807a8207066422a8379052e201a01fcb5b007e121c331846f0daa1c9c13a871a807f2d6c05b81030e4a1c9c38c871b019e09d4011803e8dff26c41888323103901ee38480030dfe1c9c081807b00ea2d1458b869b159d2d6e22184410db12c1642a83110fc129de0f98a769603009c55fcc1910352aae06a847d021204f4032888e94ef078c3d04a4596ee1b5a50ec2bb071d283e293833b1642199434d869d05aa242436c855504ea277a4cec6930676295c6a68b2091e718dc47949578bae0e6c1ee49538c6a2e3c36a494d8db21b5c31d8b01171d11be235846f020524ce163891891db0c8c19287fa91d70cec52588b796ce2c82459c27505a9217e33a8c528a2b141c28a47e58326329201fca610da900f601e803f05b500be01783c08c13000c39180ce8b2310942c84523813e12e227ac09d19e510de31881fd0b7d10b62528d371a72268421f83cb0d361a745b0874109ea1c82207c69f1641052e19d83351071016e61b8035093d009e02d8027029603cc41b42fb97c21af45eb87168297016c46f805b11e2009c3fc8837056e1ee4167811f01c20c8c67a88fd11d213dc17d805900be019445d840f11f61a34108808f13ee346c0a5440f88d60f1c25584a7090e12140bb80b70046040406787190e490bee07082b711a6306a0a5c1070ec503ce15b81d311a6057a02dc05b10fa03cc013814b1af2217a0a5c05b10fa009c440814b00ca21cc1e98a2110f61a3c21b414b80b603cc15b802711a631f43cb81e11aca0b3202dc0f3056e009c02d804300b2017c0e9814b0d1a35e4108899313ee311c04781070122346c6a141d380ca016402180e9059a07840f88cb1186d052e02d805f01e60adc01382fb0ce6052c06a8107018e04ec0bd81590375052e347806500b2012c207842d056e074c0a588db0ee207841668bcb01c20c8469341d397b6074c166440f8d1e019402c82b703e231fc166822301c204b4173832d081e) (q (ReplayFast.packedGroup 6 0x33bc344801f065a05b40ba817913721f7c431853d0dd21a2415b8be7140226ac6178113022a19345be885906f628142f785fb00d60a3c13387fe99ef007c42b885d0f122ce232dcbe1110a196a677ccef06620ccc1978843107a1e1459c4cef803e1e2442e885710720cdc19c8b399782283c5d987139616196e59c893e85e707bc51f42718df21b8a00fc01f08020ffc1fd807f00fa01e4221843d04e20c1c59342718532185432d401f97f633bc1b8819503220bcc07c871306121f8c3bc861513c209c45078be100d2007a389ccef032a064419b8a0f17c201a418489da84ab22543d1893e80d313ec679401f8ea21c4c12b8255003e01a21edc07704ee196c32c83db08b533ce30d86c0838f071c16c4cef86f60a645fd4ce9869a338c39b4ce5941e2f045854ce3941e1af43608a63165a1a542118706978313ec5e04a0f8d2e283a578caf10d26233235cc20703ad043607c8ce3101a1fb4086879f117a1ae42a38373052a2c7c36b869f061a2182671c6b911fd337e41983cf1059336e00680050f611ae619a86b901f235ca086c6cd06de009c08687cc8d73336c35c8bdf11b9336e35c88d8999f0adc65341ff85aa0b5c10081ff01ed32ce2e48cb2999717fc62e4cc58a4e2e12661cb9509360eac6654cb38c6e2b52658cbfb18921f6a652c0f9115d32861568a30993b10943a64c978c36182c3a846b18d6222322bcc5790b592f4607d8bd0992b325424e4a458d3e29144d84bd197a228c2604cb951811325624d8b9501b60e3a5aec4d708e2129a21bc0fb16ba10dc16d4c8f805e0f04218826684df0ec42f1897304de2d5a643c0e7198932161de80e7094531ee01a838e98db04740b2405581ce0152622c0f91055287607880dd0f6115de07281f9059911b62e985cb1169112e0f78a1c824b239c08787d481f331b4622812500f620844138781103a1a7c0868aa90a8e20cc1a186d50dae112c31880f918f6064409089810e1626c4065876510361a341088931106215dc235846c98f70dd4636cc45024a0cd440e4c49861a1fea622c531024a1e6261bcc4906f504962988c37024a2bf25adc8570d3e2c4257ec8ff1611049619a83230fbd03e603d812515fa01ec2258b5b021a151c29886b501f130963468c24986f0c2c2984b5d96ba28c2615c00b002a2c1a03dc53100f604342a38c45186e23fc1928373052a30aa61bc7e90ef21f7c34f8c36988b14c403d8c4498a7148c32f4c4985320c3a4c6c5df131930ae5ad87ff0efa30aa4f9c2110d1a19dc33d89f319c130ae34f8c2a988b23fc1874c37868630ae36b8b1f86ea0dcc04e8b1e98471a346884bd78d1a2f5a047c2bf011d306e3448cf69473178451c495396b6254a60ac2c1190d2b3e3388ace8a4710f42914c0f800a3392601c68d199d2f5e2ef8d14811f30d404746dd8d1e1b7253ac00514e92f260078c96973f1a346894b898d1a33ba5c3c675185528e62638a3880bb178402e411185860442562c04115892d262668b86965f19d46424af78d12330a540c5df1501084e1608212951706c454549ff8afe27fa04cc0e1013112d634784b48a2b143428a42f18d120bc24cfc689133d10ce3428cde805f10cc0174af3856e2cba4c6c57b13191c9e02f822a861f0c2c6bf407b8a620cd419d807b066a0cb4298830f0e4e173c2ea8b9e8e4f0cd43ef810d067e0cf42a38d590f12217414c837b0a46197432f86310c6e1844434872710cd0c3e1968531057e0c3c2e78be71add0c3e196833517ae0cb415f833f067a04342a38be7061e0c443f487d90fea0a6431b8b888f330c443ed463b969221a208ac045022a024207cc0f90dae2bdc31d453195e61e6441a446d88da14c238ec71d05ad1e665798bc90f3113fe14c84fe97930cd44d1c87710d51ae6579883515e61ae43ccc3730532205c18f87f68d731f540868483065a0cd419d833d067e21ac42882bf17ce23e42e78835057e2f9c47c86370f320f5447388cd11461ecc4a6829915aa268c32e88f51172113461386b89563177c5584b9f90d2219c3468c8517cd2bce5798654889706542254af3866a060c5e48af3180620843c08693166a2bc419f8a5717662e7c279837b032a2eda601c693166a060c578833f067a295c279830717661df44018b2716162ce2579caf30ca92fee1848b9b860e1f6232ac6930ca92bce196833506760cf419f8af317362f5e3ba8d350f321e225cdc18314ae13cc5cd8bc9979220725e5c31f0ffd2e6e5d98693166a060c5788bcb17352bce579881a97970a745858b27060e20825cdc2bf03061a4c578810d0a8e2e6c1bd84b90126214c65a89930d1a20cc183881490a7214c3df40f98d361a7407c463b8daa1b5c31d875881f3198c07c4b9f8d261aec5ee84f314ad2e6e08685470c6e173c5c4c37b0a46197248cc68f13e521c635987830efe21c448c4b838c4e18845604b7f8be2161a5bbc80f063e1fba4c0c19113012c7e0b784b881d7064458f40d98fee03640754b67838a08125b0c387071a162a5a2c7650a612c5e30a88069603261c1e141118222051c0634af383061ff418f87dc95db017c0a04ad585322e0a04cc0d301312b3e33b858318fa2c1a35cc4cf00ca178c35c4aab83b228443e84a2b8616216a50ec1e10f91286e2358cbe941f13cc35e49a3878e18dc2e88b7f0cba) (ReplayFast.packedGroup 6 0x1ecc4668a05031e1fdc287836306e62f4451882db120e0a44157851f01d615a439784c9066608121b1c32f0c7506e639a81b906c61fec2a386cd103606465028191032a20b407d885d0b6e1e043cfc79f087e1104256485d87120e2c25543638e6a06e40e187fd1112203a127c3090fb1070e50281c30fba18541848b6f0d75070e0ca81910a8e1b3412781c30b6e0c241b141c390ae1e2442e8299038522263ec830914921ffa127c699055a0cbc127479f8e361c2c3b087650d7a1aec64b847188e2135c25447658cc61a5c29984a88b6f0cdc148837286c71de45f085b707fa186c63983628b6f1fbc4ed80fb0d2e11c465684a886c71fbc3f480fb0e361d9425441b983721ff41b1832d065e269435787fe86c70dd43ec818f0a1e24d20dcc11f06de12f429e84750d0e32ec30a86c10d7613b434889350372269436f828b1221062625e853d08ea253c3438cbb123e03341b181b9181a1aac4d286df122e06241458090837312f429e8475129e24d42b2817d03710d8e29e86870d5e0ae44d286df0d060d8c2fb85b70c991cd600f836f11ba222437c801f0e6a2034448879f117a1b341b7854718261854502882911fe06445f086bb0d821a5c34c874d13c2109c5a54735803e2034448879f117a0dbc39a4889803e20ac00f88dd11ae2a5c344880d023e0adc59e861511fe1aec19686910d320bac370888910c10bee57d82fa91af2a5c00f88dd101a2a7c20288d6953f2a7c4f78860953f1abc66e4a97803e237440688910f3e22f41b788470e6b304c0e1c9ef140a064447f833713021cd40e14a67865a23fa50fc19706f60a5c44b891c941b188453349a78cf61ba24c7c2c3153d25460f48a3e846b065c11a8374926b12f455d4889818622220dcc0af0371180e500874e84af10743a64235963210ec44b41c397c2185436086bb0c06109c12b8259038608d248fc4bd16a921de61985a48b0f247c2d843f987f2111c1f840cb8d12024453686490dc1007e2c387db0196007c47f88ec8f3305fc1b545878196007c57e40cb8b0e20d42c388270f02208400f80ca8ecb1d84299475982ee14ca389c36105d1161e2c387f7063e1d6440b4587803e161c3f187790fd2032a2c3c31f0612007c3898759100620243be85868eb3007c47f471391fe1ffa350c2b7186916862bf8b1a8b0f007c1b98afb19c9032e1ba83730322339200fc0cb01f220dc06580f9003e13fe50f88fc885b261c311898e87b710fc2208b9285f32194197884a8393161c34140d9865e2142065c0d9019607242d080d90196072417c881b01f20cb43ed868914161bac3708c010a2618c43758a0b0d9623b457188310663175456a42f981b2032c0e4832f050b1e6440e41c9865a0724191828515b60dec14c83210fb10a1607c868914161bac371851f14fe24d20e4c3230fba0cbc57541758bf60a143264121882e0f6a065c0d908d6007c196883502421a240ba842d13721fdc065819709fd032e414801f0fee228c46687b30c76007c07c83310e2e1c2c3ac80cb0eca0acc29986a109be19b40e482f88c770c2443544ff89fe0dea216c2b714190cce1e388b88243007c428832f1345036606c842d01f203645058121065a269c19985a1905e101447687da86670cb407c8a0b134e0cbc199832315b50cce196833318310f6e0098c2a86670adc07c8a9714161a1c4d58a0101ea044c58381ef19360b3206cc121065e007c196883511ce214434382b713562804089844b01b20b32090c333065a007c0908835105a269c4178197186e2072199c01f02420cb4199886b10c6269c432840517390cce1858333003e23bc1838405102d0cce00f83330616239a199c01f02420cb44d286eb10ed048635186af10d5007e07c8121003e20da090c01f024220bc54e801f024220bc4138713059e2f4a139c16d1629048600f88210f02209c09086af103a0cc41998b388243007c4108781104e151c07c8273141e2ecc5e087210ea61d7c0ba8b39161614cc198837b137220743ed8121144a25441ed86b7179505d60ba8179137109ce00f88210f02209c3898689065a20b429e86e90c6218ec1bd8a0f17662f043908981003e1f6c1398331103a2f2c2d085cf16ed168633086590b5e17fc35b860d0c2a20cc53188310ff60e5c2d04bcb8d7618546244b778baa176c4198831104a337c633463b803e09b414c863b06662a66658881c8c77007c31d4713803e206c00f8337067218ee413878110422ce2301c6970d2a1c4a0e3c1c70cd909564608254803f03e400f863b0c061a44337867b065a33bc5e58331066603e454b82eb185e03d45d98bc1141e1aec30a8a9916ee26e452f8d3508820e2459c4a999532024c67b4bcb803e180c34887df17961aea3dbc4ed0d79196e30a8ba28c07007c07c86030c7721b4198833301f221b434c88a711a21edc50786bd0ff213ec32d831f1031180e31d833106661a643018195141e1aec5d98bc10c2a33da301c37b0d32283c35e86bb09f60a7414c860319ef276c18f8b2699d32e4c460463b99de0b3c00f885d0c7621945e9c197163209b4674817917a533a627b80f919d118ee677832d003e344467b827704da151c42b885d0d120adc07c863b10c6283c5d98bc10e421d7c2998d13941a26e231dc63b0fbe19645e5c615179518ee2e7863a9a23))) (q (q (ReplayFast.packedGroup 6 0x18645dd470581ca2c041f846a181aa29f229ac477092614d231dc3090fe917de44085f70c7623e417c87f5061221a22fbc8fb110217dc3e9801f0d4117de3fa80e1056e17dc16646a191b6029c3fa463b86461fd22fbc0e10b2e07840f787708b370b0410487271835165e08382c31aaa306a17ac3211065027646487af0d320cbc15687eb06ea0b5417a816904d602743828b6684af18545d986bb0d82197c34b854f04ad15e6619860e8a6b19f423c88770725040e3068102868b174c1e38344837b1a140de44dd80ca1784117437780ca1304347810f17de25c41bb813c896f2f840348a0f0e95042623e8109096d11c609580bd16bd113e13785e319f6274c0f183908853072c67044178cfa161466143ed882e00540058013071e0e4c24d43ab868229121b1c31f10010d3634c866c84b7096c17e434581f62f445c68cf109590bee39f875485f30cd432a42a9848e075a144c6890e2505ce1a282f702e61b5a128c6590cbe18e4291423586121eea0e8c6330af107263d882bd059906e661485a482bf0adc48d415d8952129c07f8ac482b708245e4403b832e154c0bc8b0300761c6c3b085570a6a1c6c39b86c10d7a107c34a8699127e0d3407d885c828f27bc3e440c381de030c24e868102bd04660228c1081870c2407780c3059a1bfc18f82bb0b860c8c08c83bd028e0e3a08cc0ef01860b342e1839705761bfc26084cb014e00bc0ad81b902ba063c0998323063e0c54184863b01de0c8c16682bb063e1bfc08c8bd50e9e1da42f587c882330c7c18a830914ea029c0778323059a19ec33a82ab09060dec3508b2b051e0cb417c822b160607f414486e90a3e232c2a984f50232072439a86b704a22bbc44b87fc8393029c1b188508373010c02c880482b703bc06182cd0b8600bc26080ef059a0aec33a867f063e1bfc18a80a7023a056c021804701060aa4115415b900a34046368a74823b083c67e40c38982132c18480a701de120c0618397006a07c401783c1081210641918315063e07840ad868503721be40a3811d011a19242a08a4319c1051e00687b510b227bc3a7411d900a34040b2811d028e355404841b9808e086c1078d0102bb059408e813682b7076408cc119102625ac40a411988e218ec08c884b1132230c47782f9055a08d208cc47109ba1e7c34c86bb0a2e13c45888619109a1eac462803e818703bc250832303e211e461d8b7d08961f442f587ac814f03bc15b868902ba30d40538c3b0941029e34482b7186a03bc166815d014e079c2cb8c7b08f217da053c0ef056e0b341918689186a057418a82fb0756046463d8c2f014e30ec088849d0b36024425f84cd07da13241f480c3042208640e480b302b6251c171844e81870bb411880c31a0d04661d58689056e30d407782cd002206e40e581d106d229b41768475091a33b408c42fb81de0adc16680350612057401783c1081210a405382fa8e6b1aec330869910c6216c0c888688bef128466c8cf90d05145e5fa8be11025057634482b702ba03bc61a8c3a82bb145c28484ed0d120adc0ae8cd90242322446344e38b961da20aec2b70d1213b4184831f02ba06f43cf88c682bb03bc15b8735059a03bc24f815d0a2e142428785190d120c5415b81d1006a30d4271838f0026251c35581130d0607242fb47358a3203bc15b868909da142428b8309063e12543cf8b1d0d561a0c2c282cd089605742878689062a0adc0778111128e1d0c08981c90e691e7e35e86990ffe219c3b2c6190d8117de37c85f70dbd1cd6287873483a3345c0e8474386d20adc07784790942127c3a18765022605744a34765856e143c077815d128e041c269474381de11e425085170a12004c34482b70d561a0c2fb850f0a32127c18a84bf0a821be436f47358dc6146437c46a186ea18ee441880110aa21fc2f5c6191225138e0448111071d137647a896b11f111c6434896b10cd06f63558b8a814f03bc18a8689056e30bc35082cd064605640b08d01122230ec0f781e1093a128440289470222044c0de84d3015a029c1f5823105c608440e4844f8df229ba0e4c54109c610540e442fb8d120adc0b2815705d60bb461a8a6d0432086c05942358d321aec17a82f70d7a17ac26e8c9c83871a643a141b98396073c1744195836634240134191878e174c2d8418982da328a075c44f08ae254a066c73501d6206c3fe8189038611d425e80cd0fb9062611a884a81d703ac0c4880f01f620243be86cd037218042a38829075e2ecc38d87610eca1aec35e861308e22c9a0c4c0eb0d9a06542a381c3032103ae39a80eb06de062437c8475097a1f6406687fa83131cd4075836f0df212f429e8687140a063c30a86bb0d821a442768567089a23fc1968371156903ae0758189102e1014477418981d606243fe884b103608d658c8291052e210c3c2883d046a20e45b782fa846b0c243ee418981d61b340c481b9832a1df44018809046a20420cac6010b6e065431d81b88c030ce4300463b832e2c0c01d8a1f06670e241c5890d112906e644c87a711c203ec3cf4195832a33aa0c4c0eb0d0e06e40c48405105d06e60758687031223fc1978a050372065c43241b9940a0c2456d418990222024401877d123a2c64196832f112e1ffc27a86af115103ae0dc88350372214440b873506de047c0c488e701f6) (ReplayFast.packedGroup 6 0x1e0e4c6809c8eef262c04e47098b521c22206c40d01391dc65ff809c8e3b339c04e46db973e0272346cb8901391a2e36d809c8d0b24c404e4651965e0272326cb870139192e686809c886710cc04e464998060272322ca810139190e51c809c8c13308c04e45fb97ae02722f2cce10139017602e809c8427084c04e45e1976a02722efcb3b013917762d48c928b8b294404e45c196f202722dfc965013916f655c809c8b77261404e45b993a202722c1cae50139160644f809c8af72b2404e4549939a0272243c9d501390f564f6809c87a727c404e43cf92fa027210ac2150139083e107809c8417082c04e4371879e0272180c64901390bc6321809c85b7191404e42b18b060272108c21101390abe2dc809c84e31a1404e42458d16027210bc5df013905d62f0809c82a71a3404e41398bba027208cc5a90c9903462d482168187171404e40b78b7e0272045c5bd013902262e0809c810716ec04e40498b52192a022c5a91205010e2d486508077160404e40398af6027200bc5a907a9003e2d485e4801b16a41e940058f06020c0458089007222fc00b80050eee132c3c3400585e2054c01d87a50106022c044800f000a003452481748077020c0458089007222fc00b82f10092011423a84bd197612cc343851f0f72010c3c787270075010e00b80830116022401c88bf097a11d465d86870f72012402284b30a3e0bc459086930d3e1ed4185878a80770bfc3c54039801e0014006803901a21e3a01cc0170086003c0028045001a007c3bb876f162606ac09b4017801e003400281190ede030c0078005001a005c01d877b02721ed427b82f10f221e6c01c8797016e0cdc19c82451546283c360869508462efc49f8371014109160078005001a0abc00b40b785e2003c002800d002e04e43da803b0ef613dc08c811f048a0b5c15880b7004609c2158c00f000a003400b81390f6a0abe01d877b09ee298a138cabd0f6902de3da84f7157a1ed408f879b016e033c6718722848b0bc43c880390cd60abc1588487090a008c3044139800a0034007876f023202641788139001e00140068797011602240418245031e0dd419787ab0f150916532811882730014006800f0ede0464061c1a90086003c0228099026d00ee3c181390232009c01d84cd01d202240418043008a04dc0dd8161018504663c18139001e0034002879702320bc404580890106003c002800d06ea0cbc0bac78b06121dba08cc783001e336c002800d02ea005a012c9c5004a162a023cb430edd00ee01d87a50f060014006800f002e046466d804700920114259851f0aa605d60cb815382721e3a01dc04705e2003c08c8cdb000a003400b87910f3600e407d8153032e24244968123024e154c2ab801b0a42026c01d82db0e3a0de4135871680770bc4045808901060cbc19b878b00761eac3da41538f1e1e0c09cc00f000a0034068c3150edd011e007811919b60014006801709da09143d28139019209c406880470ce612740ba40d1801e001400680170f4a0bc407d808b0112020c3c8803914622e1415782b1055a152c3c581270036000c39180d1001e0014006801709ee054c3b7427189da0bc40078005001a226c3bd84f7156e1ed42938a0a808f003c002800d002e046466d82450f4a04e406484ed008e25540bac77b09ee1dbc3c183230f69011e007811919b60bc412287a501f602242a081750f56003c002800d002e0bc408c8cdb048a1e9407d8139019202242a08175065a1ed40238797067609c43b14175865a0bc40078005001a216419789b10f1e1d8c37186ed0f6a1a643b78cb906321d3a0a9c3110f69011e276808b0112020c0248047001e001400684f7117e266c251849d0d0211a40a984a90a92149c3b186e902ea18c42fd85c1199a171c3d682fd8c1a195a122c00f000a003400b82450ef6007c27b878f0ede0c743da424580920114259851f05e2022c0448083126e1a1c3dc854313761c9c20a878b0ee219bc33a82f10116003c196833b0f1e0bf41808244827313b4178808b0112020c0078005001a03ec09c81230ede22fc2a584a908d212745a1878282732adc07d8a148233003c00680050086011408c87af027d0466007800d000a010c0228119027202643b74119801e022404181bb013204623c3c0e902310bc63c3879f0d1a0274022804705ce0cb4178868915ae1ee23d7c1a90edd1e7e0238787008a27dc3c142f18f0e022c0448083008e01143c588450f0e011402380890106022c3c582f10f72003c002800d0d1a1a3c3d2879f065a0d3c3cb87ab0f6a1ebc54480168f5f1ed404e85470d261e943c8879b01f2295c36b86d5137a14b431e8c9c8f57003c006800506221dba3d3c0f90ef51e7e65a87868ee31a2c343809d1aa21ee23b6c61511fe0dec32c865f02da09dc29147618672148a39ac065021e1cd44ae8d08892b125424c81408eab13dc51d42f589ee0bd23a1c1e312dd04ce684813312b91cde2668cfa813b02744194735898e29aa388c263005a07ea31dc059183d17de23a84c109390c4e388876c813b18ec04e42f58c1a2fda04ec313110217dc4278869013a23e448082f510291c9e34f894286270c4c40a831711f2185417f891310d11c6e049845a8bef17dc38d82ff10d11c6e38d85f7062e23e238dc6990bee0c4c65c88148e27)) (q (ReplayFast.packedGroup 6 0x1ce607287389183209c0de88bd08020ffc1fd807f00fa01e44ab8b23101307c42ed88088fd3265c46681bd12fa22f20dec1bd087b259446241bd904e26340de8441087e10f42a884ed0fd203bc250846908ea129c460498d887e10f41cb83b111560f741d889cc92cb265c4668443087a18344c642fd95e223420dec9d1132e23340de82fd118906f60de89d1104e27b445589af13e2259446049f1932e2236466853d111927b641381f11013110c21f843d167e0f745198656837b265c46681bd13da23044e88443087a195c2ff8615101225944c249ed918a265c466860d165227464e885d5118927462e78827135e27362ed88aa935f07c4243496f827200e44d741bd932e23340de8687111b25bc46841bd904e12f423a840107fe0fec03f807d00f224944e881bd001a27345918a070762142c281849f132603c406e857d0e720aec0f3888d0be616924e6c997119a0bf6221843d05f906f64e88827097a11d41b888ab13aa23440de8397139906f624f849b01e2037428585030e72264c15d81bc93ab265c57847a786e21e9a4e8c5cf0bb60dc445549cd887e10f41ee4965888210fc4b24957887e10f44ab4997932e209a4ddc53d15252696158820b1315265e20083ff07f601fc03e80790646276a0b9c69f02e504262638108832b021c0ca47f1899a321a2a3c50d195d13462a384d08377151c0dd451b8a8e146a269c54709a51bde2a386f68df3151c37c44678a8e119a231c54708c5150e2a385428a83151c2a0456d8ada1fc22b3c5670fe115ae2b587f08ad315a43f845658aca1fc22b7c56f0fe106ce0d987f0836f06dc3f841a183421fc20d2c1a50fe114de29b87f08a0b14143f845618ac21fc2281c5030fe106d60da87f0897b12f43f844c5898a1fc2261c4c30fe1133e26787f08abf157c3f8455d8aba1fc222fc45f0fe1156e2ad87f08ac7158c3f8446188c21fc22acc5590fe114fe29f87f08a7714ec3f845398a721fc229ec53d0fe1142e28587f08a2314443f8445d88ba1fc2287c50f0fe106ae0d587f0835b06b43f845138a261fc2265c4cb0fe1143628687f08dd71bac3f846ef8dde1fc20d7c1af0fe11bc637887f0899313243f845838c46160a4c9c0150026002c39c498d8baa195a4c5c24506e202224c2c1ed0f5525f627b8b3092df11042218c4092cb129c333896484df1334137496981f222f24b2c43f088616b2317c3410c5d0c3618687c28f730ec426687b892c30a9414f809092b322241068a0312b925561228371174120be083899e84cf27f41334811858632a23f8c7f110220c7c41748ef82a63192432c2bb03c20b3217dc41b074a0bec22d481191de20bc40886150fe223bc35d8699061221924a9c5e313f50d36156834c929f06c457649498d260ab41a089b1137a283c03480b892870adc4ae8a8b111220cc520813692770adc3c7493782ea019430449358ba20f1c616493183520e12137c3b100ca09bc39b81e303e6005c422847501ae127a3b6c2990b9e1db2496c3b116ae24ec250491f80721a0a48dc497059904261b881088aef0adc2bb4911898233d2477c7f111de0c8c4174295852a0cdc1bc490d897e0f3a484c4bf172117860a982110c9211e42f0449183c60602245c6c90709113e340867309161244227814100be240e41987d2889f19cc340888903620d4c3e940ab899a113a051c20914020bbc1a98833132a222405180ab0dcd23ee444813e91f30ac40a982c10d0523861bb800d17dd236e419838487030e043da88d782160b9a465c6370b9e0f1c5d585a8919329d4461c10b012122fe07d89b0915302b404846b9858a08f435c4629849a18a239ac475048a1a0a002c0050e6904ce00281328a6b001429a4195800a065244fc0051a010eae00283aa9137001463d444f800a113a065c005019522660028c2a912f001464a426f800a09ba448c00518111e4600287908baf00142eb488f800a30ea232c00508c9201600288048db7001436d468b800a1a2a444c0051a1122060028d028c13001430445fb800a17ea43fc00519a90bbe00282ee90ef001461c4869800a2f3a42ec00516b116e600285b8909f00145b8484b800a2c1a1c7c005071d0e560028394882300142084845800a25a2209c00508250e4e0028392880f00142034843800a223a419c00514e120a60028960902b001453647f5800a265a3e9c00513251d1e00287468f7300144a44091800a02423dac00512b11ebe10580b68f4f12fc25847a1804e0c5c3cb4307808e1ec435a83068a2b00143d08af30d122c1a183c0050906104c3b788c71a5a2012013c00506de011c3d886cd004e101c20884130a2a1e9a023c0470f6a1f22023c77f003e011c00287af003e1dec4028a8d0f6a1d8c3bf8005072a104c203841112fe0e4c57b87c9060e03323dac0050f691ebe00287af0f6b007c3bd877f08261ed445688048f6b007c02347af8f9200143bf801f0ef6295c27687ae8a2b151c265851507d91ebe02388048f5b1a3c50b810f098a34aa2d4c3c70ba618dc63580f518e222da08ec5a915a5027608e809c885310a404e47ab956202720dec1bd0139137626e809c8f4b16a456f40cb81960272216c42d013918be317809c886f10dc04e479f93e602723cdc5a916fd1e46567809c8f1f309404e478b97ce02723c3cc670139) (ReplayFast.packedGroup 6 0x222204bc039042e274c3d78410812b07cc4a940758072167a028c30b062e215201ec065099a0502000ccc50a4e129401e8d4b120e268436c89b501fe198c34e869b0c620b5425381fd04ea0f142d580b713be171c2a88075068602040ae84b50e1a1cc421083e300a2000410240758a4e268434e803d094a352c36c869b120e03fc4da82d504ea198c25385ab13be15442aa81fd0c620f1405b85c701fa2a2403a84f5012e02541f18421083210bc190865f0eba1d9c280839b073a187438081c1038a094a03ac0750a4e12946a589a109ea198c34e869b094e277c1e585510e821004212865e89eb149c27a47e9867619523f2c0dd01e2101a3e5c3970736237c265850f17991ede10888ee8f53019445d47398bc625ca2f0c153042219241b182170bc21944623847904fe25842df8c3089ff1ce427f47a78d1e20cc53d88688f4307c41d880390b451d461e38573073616b45b28a368ca711343298ba48e9b0654048474b997a21b239cc73910da0c243fc473993de206418f87f88e43035408389428e2f041c0698d550222024210ac21512051c5606f80d30ec51c2e28686ca842b0b041618762819709c406580910cf6085417445b38c6e2e3445b8c990b6510362fd8107081909ee2e983c70b590956415870b0fda0c8c46e825510c21a644068cb911b906b60d68090805700e410b81f10b4600ac019863b06ca05045f4827b115113c627c84f10985144615b898887b31444365439f878e172c2b986190b161aec5fa86630d2e0e7c07e84aa85f715cc04985d50c2227142c5865f03b2077417d83d907ae2b0c00781fd01511c3e1e8808286d30da429f86e28e170c7c3f644b18a7a12c2383c32f03850a0e0bf82828dfb16344e285710d4d0d9601c81f1042e25144b388a085070a0c048425b8d0e14f4371418792c20d94374818704b50d8e0a983628deb1a4c55446c58a0a144401346c389ca150a354c4770a062412353c2b702a61a0a352c24508ea1e9a337c3a50e7e0c8231ac70f00a5095e12b837a84ab0c2441540eb8c62020a05ec25501d602f40f8881e84ab282c05e825503e2311202ec05d1291095e02e8256896f017425b41c380ba070a2eec05d143d160602e8c968a57017448a41ff80ba07fa28ec05d176d13a602e898089cf017458f44df80ba221201fc05d007d130e02e887c897301743d444b580ba2e3a259c05d0fc90d2e02e834a833701740cd447b80ba12e21cfc05d073d110e02e8b0a888301745df40b980ba02e20a2c05d028910fe02e893e887b01743a643a180ba0e82201c05d080510be02e86fc88330174383440180ba1c821ffc05d0ea10fee02e870a87b7017438b408180ba02021a1c05d0e290c8602e874a82e701745ee40f780ba03da089c05d13c103ae08983210d8a19dc07583ad18b903ae50580bd03e6078c203831b08321aa4348866f103a1fec41285db02e6206c1a080eb0bba085a0b9c82507761774465832d131e20b2075c3430f02208415683410e4e202c0b985dd05ee137c31a80eb053615ea1ddc787042228241e8436384221a12190c6c5017a282c35386a50d521a44337867b0cee004c00a897f1136167410b821d1552302c19682e914ed044e0f880bd817a1a9c33b8ae30b3e085c05e86a70d4a2b0433b8ae30b4a0eb450583bb0d522074348866f0cf620942ee832d0682206c50082eb1196101c089882c85fb19bc33d8902817b19ec166825514161aa41908317017a21842958878817b0c5c361867705fa188c2d28033085e282c35486910cde1ad407c88550f562aa419683411076280464680bd080d0bf650586a70d4a004c00a800b0f41009e5098013002a002c01342558d4a1a9c666867704aa1b142ce42558d4a1a9c666867704aa1b142d24255842e07cc0f1821d03e21a9445686a50d4e333450586a90cde19e433d84a1103a1dfc31b80bd05da202c40d41bd88c20fc20dbc4e709d21a0a068c7bd003e200203fc0e1063e0d8c00f87bc80fb07c44a540798c720a4c32e405d8fd210fc22081bd117a33a44cb888d00ba2304455405d88020ffc1fd807f00fa01e44b28b23036e21d417e88d100ba209c0de88bd003e1f2c03283db04aa130c221899703e2178c4a2823304f603442eb82bb0afe288c2d183ad07ca14742b242fd837a25a20dbc4c30886265c0db843d0fea0bf221ec4430986265c46689d511a21a1c37186910d561ab44c9845d0f6e15921edc4c3104e110c0de88bd056e1a3c25a83db0f96007c43a81b710d220cc1068b62836f11840db856c87b7209c34782b7021e33d44b8873884ab130c12a8827132e2bc44688687096211f443b42558986265c12a84b10d0e0bf212ac3db0986217c2598827088619f423482550ad213b402e85cf037a22f420083ff07f601fc03e807912ca2c8c2428b29072e332a1edc4c3104e06f445e840107fe0fec03f807d00f22a4c3e5801f10ea0c544ed405d80ba10f212ac4710599017602e88ab1012209a02ec13908020ffc1fd807f00fa01e41ed8255048a0dc41e9820b0fd2130c4ea88d10b0214f4258847b08fa0e4c02e899287b706f41ed88bc8d1707c437f4443932e1fa422186ef05f9110e4138875132e230445586f5080201e403f807d07f60ffc0de88bd07b6095400f87cb12ca2c8c221843f0d16173c2d981fd1289))))) (q (q (q (ReplayFast.packedGroup 6 0x75c43682370d3220645a086bd095a080c48984d70e661602092c12511d222ec47e8ba70de1049607a837f024a0c7438486f086ff0dfc45c8d7d0de10dfe22f8a210de10cae6a388b70ff10c664748ad710c50b6e68c8c7e80e300345f7807080d70b6c4744045807604cc0d1838306fe329c0228065099a133c5f183ef0bc608ac2e381fd04120b8460d89a90dda1b9c083832b06060c6403587af0ef61d543e4432b8fda1fdc3aa87f285c31bcc18e87f904960b6e4db88e28497149c479404583460dfc653803b008a120c26886ef0de206c445d88b91162173c2d98d47137a0c6458b41b1994e00ec22f81b1137a06e430a8c3c8373232c01d41b1941e23a44538a1b078e2f045d9840114be1d7c3ac4045870600ec0d88045026a003c11940458362068c1bf8ca7007606e402284d102a31bc416d4045834626a41bf8963194e00ec265804501ce01c606b82e0808b132c1bf82e703fa068c17586731352258c4ae8ca7070600ec0998943026e2a2c025805905c201c424584a1008a0e5c51a814f916a26dc45d40718122053c38b832b00e212841e08c8f0816092a038c71701220544038840b04cd06e61bf81a3037200ea170c7730e9228843b141518e2e031c0a8851a83630dfc1c181a3007606c4119805f026a1f4c4ba81b98d8e0b6a0d8c1a306fe329c099803b05c206c417582e705b62acc11186f1026e125c26841b185c2068c1bf8ca7070604cc01d8107021604d4097822b0e8607f410682e5037222bc26888d50dde24d40d888de8373132c0dc84950b4a113c24586770afa1bcc08c86e8889f13842a041b983722012214c3c70322199c25542e183460dfc6538383007617fc363859305b6042c09a812f045607f410682e50f4a0b8426586f3085219e434886ab0d5a20fc35d8b1c88531a0c37484770a810b8646e88af11aa24d435d42db994e26a417386f303fa132c46f88dd115e235434981b18da22aa20d1c03b0cfe0b0c15f82c10362068c115823312b207f417082dd070a04fc09b842905b6178c2d285ff0d8e113c24086bb0d322fb4430444f8d8e17fc22784c50dde117c4de84858e2a1fe222fc8fd1172232c473444f8d8e0bba16dc03b08be0adc160844f0de60c7416d88368903237407387c888bf133c007444f80761bbc376800f099a0bbc69687ec85df03244bb8d250fed068e0d882c1056e1ed40d1810b05de04da214c03310b90bbe04c87da85bf039c3bf42db8fe626dc01d42158c6e30143b441b18cea06c410f82ee8363017c4198959070a0b0c1608059057e216420384110826217433f81b10ec61bb43e4869913ba33fc3b785a5063218b20d8c2c300ca0b0402c87490076174402f8833001a1a0433a88cb0ee6043c17384bb03fa147c479403b926e054c10886db007608ac1ea895900b2017c2dc88330cfe1a0416182c10c961da420987490822101c07a810b021e04b409a8cd1088a0244687809d0ef608542a2839b08d6121465b85aa80771b6c01d805f045219342dc403b8422054c16d808700760adc3c5872103c207bc48c83570db100ee16d808703b208440a982df0f162464176832d06ae041c01d81df056210a4318864f082a17bc2fc81b1089e18242e3840d0f6e1ebc22f8bdf0e95117e0b888fc889f1e2c0a9871d089e317a0d8c48111f105c636a89f90d3e2e0201dc21105be24643c5835702a60bb4083832d05b606c404386090b8e10340ec86db0f6e24dc44d86d9006200b40f588230282113401d86310c9e102c23184cb0cae117c47b817110cd117e22f86110daa1a7c3ff445f9176237c4f48818807706c40a0840d0422054c49b879f0bca15c401d845f0c56118c2b1855d0d9618242e3840d0f6e1ebc386c8350c1a163222fc67d0856117c25084d08db3104c1ca864f0bc90b7e16d81b1010a1a0416182c105be043c325813706ae00c45fe84110f590b7e16082c30cfe0b6c0d880870422054c2f286d906ae0b7c32781370062104a36cc1530cfe08442f282c30582226c16d81b1010e103436d89370c96278c38886e70db205040188413080e193c23186ee8db304bc2b184d108c610ac2e142db8c12171c20686db0f6e08440a989370b7220cc33f8681056e0b0c160864b1136042c08780910bca027416d870d0db2226c0ec871902821cc40f587370de60cac3d78767100e216c4f788b88ecf1d9c3e58c9111f91ebe47a886713de204a3b3cbdf10691cde378848b0b861342398c7690822101c0fd876317be0c6c58e471980621dfa36cc10f01ea06d40d486d88e1b192c08780f50db60e1449881b50db304ac099849f0ff235743f643638456256402f88da822b1e1c20683630bf619443c583d100be0a2c08a44b1897a11d434384b08d3b178c49641b983e60ef40dc469b83660694048437780ca0ddc39b80170819187623c83928b5713b42b344f5803e120c50580bd021912e6230856e873b1f6c1ce87f70fd2094c3dd80fb1362070222ac61517350e7612987bb01f61152129c0010fb6094c1ce87e10676047c3bc830b16121f7c25c869f055a05a21f1c4cb0a1a24821cec7db062e094a150c4cf14e5094e3fb89bd0fd21f8430a8b4e838b21ac18187f682bb08d43e1400182ba00041a0833b0383070417f871883832d4442a415d80021f6c19d881f06820c0c40e40fd8542) (q (ReplayFast.packedGroup 6 0xb0c08381a3027e26a40a8814f05cd054646f803b065a0d3c16d414f808a08640fe89a90076329c1c288d5024a0bd40a8402d828e01c44ad8889008a00ec018802d03460e0c085810f0f6a0244118882305c6278c2b1814f09a101c60e5895b1112011401d88e10496089c44d807103de07cc018802d03d6068c1be80f502161ed40488231104607f417182e513c60b842318409081610ac2a0811917e61ba2170c82d08520a9e40388b5117608564bd837e839701140e582e1132904761aa88d680e30bbc2658227049600ec470804508261dcc03882a70432047417e838112da0852038c22704960bbc265895b008a08c40fe80710216068c165877e80e3092c01d88e10ee6104420987490a8210a407a81a300e20d5c34489a90232269a177c227049600ec470895b111206e45f580f50f6a265411887490ee607f421442278076238400b824b12b6222426689c917d621143da8994828f00ec02285c7044e08740a380050bc6005c0a782ef099a2fc418d83f1089a06e407a845d090a122c25587731afa1d8a255c04503b200ec0ef84ab065a0d3c25684e10c2220640b8c63702e1138647b8ad710cd12b64e289ad11ed12ae4f18a010de61b24523448b9066119c203842b148e280222ec03b000a005c26683f117e206d4230845d106601542af8a471402104c20883ec890b0d5c34482e71402042c2098411080e0e4c24a83ed093e1bb4071851a8637178c1cb84cd01e600ec02281d912d620c2177c1470bc6236402281d900762714603861111ba0c6c406414f802e07bc01a8031105613343f8837d129e0fc42158466828f011410e803b028e0bbc24280450076053c3bd42ef80760b0c08382e713520cb41a788df05b72b5c430414780760034022821d044e2fbc125848b05de0b6c208876306ae1a2400782e718ca07b408588590e9e12543768146892b1a241ab8a95070a15040da42ef8916092c01d800d17de0bbc0228495029e1dca24ac03b008a08742d4448b80760114242c1f3001d0df60da84cb02810bbe02288af04960b6c3a481f304410b6e02281e30441092e08380d703450886007803a843f2b6426541b992ba23ea0d1c95d111204da0a7c1e3001d03f6022821b00be20cc17340df8e121fe2022c2ef03fa068c01d81b9008a329c196806b8b9e117a022c045029e03f4125821f026e032409f82ef041222c424284cf11aa25dc4738317105901160dc803b029e092c07e821f026e0bbc10481fd01be01140d183d70ba60df4242845f065a0e14175806b04420b6a242c0d701ce1dca1bec03b0ba606e417781fd0346329c196845e837303f4125821f026e0bbc10480df0909053e07e824b03720bd410f80450076068c06f82ef026e04fc265814f06fa08cc2e3832d041207f4242845f8c6e2aa41b1c6610b5d053e0fe838505d6088416d814f116a232c47b414f945e053a16dc67105b5087e17780fd008a017c10f88da85eb0194267813e84970bbc106804504950bbe022836305c31ed41be88d68497042c17189e30121088e18e8d24842b2a1c3b141b981fa037c022803b03720d8c1c281fd041220cc1718125151506e607e80df00761ed41be810b12c60b9c0fe821f026e04962e7824b090903f607e895880ab01541c240df808a068c60d835713c501565f587b4808b00ec0d18045024a08344448215002e0e0c10481b900aa037c4744215821e342c3d340df819226a437786ed0dba041c473877312ee039c46a405583720114092820d07060324444820903460854111810700aa1d2445d80e70dde1bb44578977117101560228125041a0e0c0d1888903720854111812d02161ed411985c701220b94083803b094a005c10481fd08ca0b8437786ed01be0154071876e81bf032406f87690f920bd43bd40df81be0bbc3f642e1894a005c1708762844726a43d4813e842b06e401d8045024a08341c18889041207f40d183d70ba610a407a89a9027e2a6c02f82230ec620cc3e980d711be31fc3a888f6837300ec0228125041a0e0c0fe845f037203d4085812d0f6a08cc2e38215078e2d0210ac125041a06e4022838305ca041c22f820903fa00ec10a80e70915085625280170e92119410a448b808a04941068383037204b408587b50466171c444809105ca041c01d845f094a005c366820903fa122c457877b08ca0b8601982e08917041c07a80c9168226e465b8a250a3e13b42b384610e92037c6a341b98d9a00ec0228125041a0e0c444820903fa068c09f8a9b00ca017c11188330fa606e43a480d718fe053a0dcc1b908bf1b3422f8045024a08341c18889041207f40d1803b090204fc5f58107021e0b943da8091002e22c43b98be308ca00cc2e382e187e20b84230448180ca017c3d388b088bf1b3401d8045024a08341c18889041207f40d183d708be04fc54d805f044620cc3d387d30ee619c406b88a100d5117e0228125041a0e0c104810f1a461fba1c1c889129e230c09d4125834600ec08f8381123208ac025806500b2017c60d88330fa60b9c33881070216024409283830ee61ae40eb8863046e27bc4074383859e00ec0d18919070208b42e3822b00ca016402f8c1b10661f4c33882e701ea041c0858091023e012c092838303721d2435c81d710b608dc4f78806870709a447488a711761d8c1e381bf0d72) (ReplayFast.packedGroup 6 0x2054048810b0c9504ce04786891022016c60d8c47155e056c3b9412581a60114047800f00ca20b4288815b1a622542069c08f01a604ac60d805f024a0a94119813183d220b2092c125008a04cc0478c1b11c6203c02f88b1000a21ec098846f0ee606cc083813701aa20b2099c08f1836017c01d882c82631844098846f036605042658a3711a904c6072882c824b023c60d805f0d12084409285ba81a7023c0698c1b02570adc41640d3808a238c0478689000a21ec069821109ba04964088bdb1059034e049806507ae22543d180170ae617241fa83f3099a133c22680b11666235411981fd03b216bc2d8863907921d043a283a107f612cc2928554808b01140478065081a005c2f185cf024a08cc147812b076a21740698c1b054a203a095c3f30b4e11344df412583e220b2069c08f0d120194002887b0bc626441da885d0ee6041c53382ea808b034c431808f0d12011400882c10412078c2bf805b183630bc6238aa1179208ac123880f015a17d409288d519b216942468493028104962058009090627bc1df849111cd011602287730d1620b208ecc210162309a069c08f105e1a241b08a010ee60116022882c811f20b43f788e9011e0c8c4718bdf11cd023e002887b02be03a404740a384120b0462b823d0ce219cc0eb81e31a1d023e07c88d480e313144dd405b80b2017c051877280ab0b0c48c847d041a1c5a024c05b0092201c41281e90dfd0126002887300b60b0c024805f183622ec44387950b9e329447080551161012602d800510e6023c08f8049021a22ec41280d500e1012602d81070586001406b8947026e04f40bd84cb02b201240dd408f8d162092038c5970fcd016e02d88bb01a601c4047811d0e920b04104859b183608bc14482a5001e216c4038aa1144e102c1df89ef030222e208ec045104903f614f814880e3016c45d80d3011e01c2069c05900be1d24051c2c11835023e0ec808f0e92078c0ef88b51422201a047c1ef104901c6047820900e1023e02d88bb0d1208ac117800f011e1d241608a011542306c1448829054a289c20585f519b2183c04fc793091a0502047c22f001e08ac02d88bb0d12039c1de8037014a306c047867f0b86216c2d2843909da09844bc80730a3222e202dc00510e603e4457805b00e31d2407382f31049015631b805480b7001443980f9115e23844588637110e1e542e78ae910b608e4403805591fe0a6419e833f0cba0dec32c841f013e181425a872a809335543f3404581ca0bca01dc20903c208ba016c059150900a61068090800b00ec022800500ca00a40f1846d0076001403280fd01ea043c0968045044a04c402f8833070a00a40e781df03c6086c08e8091185e08a40518673026a016c01681cd051a18c40ec804909022b444714049971a0f1c153402d91aa236446f8215101900a60228005044a03f402f8833025a04d4087810701ea086c08e80910052019401d889b0ee6104c3a485d3078e2e343188a5f051a1dec12e8249178e3192002c045007601c408e802d000a043c3478919141200340d181b905ce25c434084bb006213141ab84110a8500b6038811d0f6a00b402280d3037203d40838055024a0124064803108221dcc2358cb70e061d8c3e486ed0929012609280d30372041c0228141035201240f9876e8093034c4a781410352063c1c180450372041c092889b005a015401d801700e204743da8231001e0fc422684670812102c20381eb00921254376855709ee1fda024c35300920a341248305028d049602a80d30076005c038811d0f6a00b42418045001207340e781e3024a04ac1c1894f06a630bc146804908160f0c23383f0825701c408e87b5046201140f081e303be00b402a80d30372041c2e38483007607640958a7902a20c0c196835709c205c441b4125808a078c038811d0f6a0884118405580e204743da8231008a00ec09281e3001e011406981b5028206e4083802d090604940f08a79026606d40a080551066058c25c413380e204743da8231008a07840f185c70076076437888310ae61c32092c04501a606d40a080310372041c01d801700e204743da802d03b2226c2098773024a1da4568874907e2118441983850dde0b2c3984125805a0114018810701ea01c408e87b5046200ec2f18a690e91034e038811d0f6a08c42e3803b03620494161810703460b9c4d480d3065a0d3c09984cf06560c62099c07103620494083811d12ba0244390800702661ed4118802d0906011426885e307de07ec13186e6836301140f081e3026601c408e87b5046200b401d800f099e05441968357069e0c644e3883682a30b9c500838501ea1a24379882d196e1bb4514412580760114092877f03e22aac3b44125807601140ec815080e301140ec803b041201c4083812502a307bc0f981eb1062053e50887fa824b07643bf81f1062e1da4603844a80e3068c0388357065a0114018820903fa00ec0a781250e4213fc271845e824b0d3c1ab832d024a00ea0a7c34f06ae0cb4022803b03e2049641b8ad7103901c60d18125135201c2092c045059600c41048c6080e3068c0168ca7041207f401d8071029e04943f7414f8192088c5d88d22828f349c3fc4071808a08641068889070a00c410482f50de206c43a480d30fcd00b60a3895b1112072c038802d0ef6))) (q (q (ReplayFast.packedGroup 6 0x24c41b8a1b03a205dc04e80c9026e06cc40a8cd2813b2bfc57a807b88022f62037c00700aa016420684a5002e07cc022822f03fa08340378091036604ac08e813709962094064882b0ba20f1c2c3406f80aa01640f9822f041a10340228085034a04dc07380331056169c07c87a5106e14fc05a405580aa001c252811f00f620ac1bb83d1104a232c3c34055906e0154104877f0586041c0378c1a80ab011441b868910221dfc160897103c615fc0548c2f18360a2455085e300be06cc04782470bea102c014882b0996336406385a4808b001c252804501ea041c0858055013a0ddc1e888250f0e10a40fe8c6f106e1a24052877f0582078c2bf8c2f18360a242cd8aa100be023c05682470bea102c66c809f0b49031e3c98140814b001c252805901ce0ef40f98037045602940488c1b04fe034c2e140a98582078c0548c1a813b001c04e88370a4e011407a84a915c2198c40e87290dae0afc19686370f15027602a80450216041c00384a50d1202740638091102a306c1068a010d021dfc02c80e7175e26cc25080d3889e02d2063c09d0d1220c4022805f018e08442dd808f03b21fec2ea86110b1a2b542b886310115031e418800700aa011408384a5002e031c4128a2f03fa023c23787fa818f017c26689c907ee1dfc1048b32813b20c40038055008a041c2528447013a05d406980c7007a038c3ed40d38d12205460d8a010d022d243bf40c7899a019405680af07e20e5c1d9896b0efe07642cd40b58d1220544d38c1a813b209400386891062011408584a508de003c3fd8211011e024460d867f0139023e085810700be2abc0ad877e80ab20ac022810700aa023c17180c7016a0f32047c055010e047c022882b000e00a40868837106203d40478107000a28043bf85d51372147c53786f90d461ba43188ad50ff62abc0fe8c050421031e3fd8045000e00a441880f5065a026205ac05500be01144158007005220c407a808f021628040ad832d0ff602662ea861105322e5c2a689b880ab047c022882b000e00a4086883701ea023c0858107012220541068a0100aa1dfa014c10b020e03d400384a5012601942f1840d1322005c3bf81f3023a00a41174093894a0f444128a690f0d023e4158689196e20da02ac00700b220ac02280f5094a047c0868831106e1a24617867f0cf602742e589b90a3e1ba4318827f15aa08ac0f587fa808b01144b182e7041a1f6c02a889f0132001c252813b026e01942684037877a07cc01b40558fb601bc53a8c5b01221dfc23c8110808b0114104805500de205202ac04505ba08340028055018e0114104820d0efe024c02c80e706be1d3409b4045800e01141ae8367011d01160228005016a1dfc16188110d120154063c0d7128e0614048836d032a224a05ac00712e21dc43448055106e024c1af809100be065409f84cd14422092049c007011f35a441b4045811e303c02c832d000e015441b80e7026e05fc0ca809106ba087c40e4007823e001c087868f012602d426384c1008a003410885fb13ee043441b8007021e1a3c05a84c7008a003410889f712e228241c880d3011f0d9c0634055905603e441b4045808a001c06982c31412083404780d500aa1f6a022c0d3000e043c347813109760634092897101ca10442a1876f008a2052072c007021e016409a8a750266063c09b80e50fb504d6003810f0d1e016405a84c101a6024c08f820d06ce09f44fb822b03e6043441b4133812627640694131800e1a0423e868f021e25c433c884b18fa246410680c6816b034c05a818f13b2024a05ac0d3000e043c09f8a9b00ca017c05a8919041a08440988090824b034c003868f021e131409280b512320834108812b12be024417a8131831a0034549412b80be06cc09f4125800e1314069868f021e2a6c60781b305ba257a069c007021e0b9c106868f131e333c4b8877f018f29d43ed4093800e001440f868f021e25c400282b70f1e27dc4d58d41041a33d4263800d011e31f43cb408f99ea1314087847d0e2e031c626818509ca1b0c4cf815480df1f6c022c0991aa9001e02288e3011e024c00382090582172c2b98133101e0e5c037408f800e0b041048133101e023c344804511c6001443d805b8562175409a400781260114471808f0d12001443d800701a6204402d889b045e171c0a3808f01a61a24408805b0126226c1178045001e024c047868901a620441c7803300b6226c117822b07d60504414812b05d1034e049804511c608442b98007072e1724037c6110b15001e0498045011e1a2440780d3058620bc4088c1b00be0a94003813100dd001e00383c117e20f0a037c40b086201bc13340d3901e024c047805b11360e3c069822b155e258440a88d681a7203c047805b012600cc07e804504221fbc44f88c90282015c1f5800e8127011447180d3088e171c047800510f604944078c170c22052400780650256306c0a8809303fa0f5c2b988950f4630142d8858b0cbe18cc31c83c90ca6106c3a08745099a133c20083fb096623542778b0c82a3023c344881101a601140a4800f00ca111c60d82ed105a2f6c11580b107e204bc1664149800a0494407887b008a238c06985c7011e1a241088811028f04ac09a8791105904d62f2863115a904960478689024a084440881330cfe0b0404e8773155e) (ReplayFast.packedGroup 6 0x50c393403b8ff600ec59b8800821718342ea8bba82071a6c2b340fd88ea12f424e40a789921aa201dc03b014e205a079c337116503ae4858201066e243a073c33905ad03961d28023003a04a2069c699065e0ab435d8613038500f6074803c81a3065c4e180f70245032e3758982818f24bc42140b58bb631d2036c5ff0b3216540758656807700ec3fe806d0ff502ce2c585750ae6190203ec589057201f416640ad8d2a1a5c19040a7814e1aec34c8cb10ffd029e30987fb00761ff4401877d014e20045fd87ff055a1c1a054c07d0f55018605e891e801311ac267808700c20024592814080771fec59b803a814f0c543ec4085842205d404240a582a6084432882e8813b0b046644093897a2e4203fc5ad0b6209d4101403b9002200c3fd803b013a205c03f87bd01261a4c52b89bd084a093c3ff833514961b5448e84d70bd210f2049c03b101a1fec049881880ff200404e881700fe201c3fd803b101a0adc07482cd014a20640538329105e1f42052c80d0ff60adc07482cd00fa1a4c40687fb056e03a4488880f059a076440185890bb21af42c8851719621ffc19a8ae1149614b421e40a38cf2027e23a84790ce60adc43b82cd01d228b443f409d96121fea008c2b70d121a0c28686eb0e16004443f879b0b2a1282008c2b70022075449e4093814e1f6203fc7fb161201fa047c175134902362bf873880ff32c43fd803b101a200403f87bd0ffe0ca405380ef103228fc447833503c2247428784c9112d01fe3fd84cd01e500ee3fd803b1612034440080f91032144403f836716f60d843ff88170652175c54e84ce80ff200407c88190d12034415b82eb020e31f4301403b8ff6201c0688483056e200400384a507a203e440c807f185e306c35a8c7d00be253404786ff0e9e082401d806f001e2a840468246811f1f4416588d3020e134434d813680ff01fc1cd88170c1a2794081407f80fa28fc03f87d8811b20643448007094a120c15b84150d5602342e98751102615f43458c3e811b08442194035806a2972042c35510661ed45274073836e13aa037c2b108660aa2036c32306162c2402bc2990fd61f7a025c6230c3e004a022cb090fed00de1cb896a80530f1400b8a5f02a62ef2004c09116f606cc0de813f078a2ea2002c0450052002401b8005009604aa002c009006e01140d9805f00520014003882b08d620c42678825009604dc0648be48097017c042815b12c206cc083808f0efe084402b806d00e602ca01bc7fb000e12940228029106200144158009006e047c08688370d12175430884a50b162b542b885730c6208442f24009801200a408f8005021a20dc3448831008a306c40a867b05860b0437086e30efe14fc02c80910196083413f822b03b207ac0a740098052047c002810d106e20ac41880450dd620d42ea860d0012012c60d82bf00b7244c40e404b8c1a001c252805f054a00dc648858b03b215cc108822a806f017c1cb839b104a133c23083f8801300a4002811f021a20dc02288310baa20ac37588350c1a20843fd8517053227bc35d8a0f00d2197c40e866108020afc2c5875318360e6c38d40058052011400384a50012039c06b877f006e012c085815b000a016c03780731062172c2b980170ff6132c0078611174901ce230800e80df00a402d8005006e002407380d70efe012c085815b0ff608242418831008a08c414782fa80b700dc00480e701ae1dfc025810b02b61fec10480291062001c252815300b501563188330800b012c085800901ce035c3bf8209000e1294048800502a60ac4109828b0bc9001601b800901ce035c3bf804b0216056c0718091000a015462b832680ab01140148831006e002407380d70efe012c08582c1183620dc0488bdf106a143410484cb0ce2291c1cb8055045609e40eb405583b225aa025c0370012039c06b877f04120b0402284cb005220c4095813f12be0b9c3b881a5050619c40ad81d70ff6076450840378012039c06b877f058206fc01488311042001c167804b00ca017c096882518361dc441b85730b9a0f1c472852d158616b41ef863f0c7a0e64101873307fd002602284cb0012017c01b80910216069409d4037801201640328045099600a402a803700de1dfc23c8d0e80df02344b0820d0582077c11b81d7191e2d4a02ac05900ca132c0d5850f0276128c083802f071e0f040b280a30812055a01bc7fb0012016402a8837005220c4022803712f620d202ac20d0d1230bc4088d52806f016426580050a1a0f8c40280a3064d002602284cb005220c400384a5000a04f45f48141020e06cc048820d00121dfc1608c1b106e2f7c41a850d094612744cd83970ce600dc62b8c15051607644b585e4801301142658be9028206cc048813d020e00a4418800900aa226c0f58bc709461fec62b84ed0a1a207441a86990d7d015602284cb17d205040d98091041a00a441880fd04561fec4148747006e2e542868559106a02d44bd8836806f1a0433987d28053011402a805903e600a441584cb01ce272c6428141006e11dc247850b0a1e06cc005862100e500a6014800700aa01642068045104201bc2e385e3104a0f1c04f882b012611ac07c8167034a04dc0648a1b03a2027204fc4cb01ce04f2049c06f0bc62094003805500b210341e385c7008a2084415846b01f2)) (q (ReplayFast.packedGroup 6 0x1f8400f87bb0fb60adc07c87f90d12000c3fb80071612129460d801700be003c0ec81f103c21fcc4ce85cb0ae611bc06a810710221f9c09b821d015d003e0b887e1003e1eec3ee87db056e03e43fc80030fee31f458480070d1213d437f8515041228044b8832d01ea02643f989451a8e297a004c0710d120024007881516d21b8c173851f14fd01c6344836880432fac007c0090121000e00780031745003e00181710fc2007c3dd87e30ef2003c3f780710fba094c01086c10d76283c27d86650d2a039c03d89b901ea0bd40c7844306f501c600780170fde1f6c15b81710fc2007c3dd80f90ff21a2401084cf00e2172c23287f280e305c43f080f90ff2000c48986bb0fbe0a244cf81fd01ea0d8c4dc8631190500860b887e101f2000c3f187e71a8e286c52f86c10d76283c0bb84fb0d2a01ea007c7db02e21f8400f87bb001e003401087dd00e203e43fc402182e21f8400187e712261f7c3f1877903522fea007c7db02e21f84001801f0f76129400387dd12261f7c15c83d7098a1f8c3bc80f90d821aec3fc84fb0d22198405686870a7a1cf454183c90b9e068c2d885ad03fa18c43e88187128a003a001c7db00061af434c84550fbd000e30a877902e21f8465887df0fb61f8c00185710cce15cc3f981e503d6034c1cb87dd175a1222001c1710fc21adc65887df0fb613cc27d85ff003e1eec15a8145055619ac15982ad0fba000c0678489019200844b587f303ca0b32067c019072e0e8c3f981e50b4a1bfc307839480071f6c3dd84f309f617fc3f187790a56000c30387230fe6033c0f2857709121bfc2d0876e828b05c43f0801f0f761f8c0b4866d028a11ac196832f0fde333c3ee426f97f61f6a0b8c7db02e21fdc17f87df13de2cda0eac1b903a903fe48d85a281cf03fc0734267800e2122132c7d5003e237212fc01504bd08ee2c2823b0bf9098e51f82b70d1221fa04fc153056e027c47c86fd10fe3302130c83b108e007c3e0425f8026002c126c0470f61070e0748a1c818319f40608d19072500ee0e1803a805b00b401d408b849a022a12ecb83007501be126806e830f061c01d41f783ee00ea12dc98500750966322803a849f14d401d424b8b8a00ea124ca0d0075091e3c1803a8487331c01d423f93fe00ea11dc23b007508f6126862c8473097c01d42378c4200ea118c24d0c5508a6151803a844f093412342258c4e00ea111c24d06510886312803a843f099401d41e983d200ea10cc31f007508561b0878a842707c4427420798a21c3a08cc28b023102be057888b0b1d080e33f879084030adc61741fb8b0a081c11f81d6801f08ac1168065001d07e62f1826e83eb0e3c24f41ef8f7603ec3f741df8cfa2d243dc41d58af200ea0ccc45b07f61d5a052c1990f89027605287bf03de1f040ef8a0b0fae075401d83170f8a0c2c3e181f903ea096c371851f013a1f0415b87cf1a261f320f7c7bf062e1f1418587c3065e07ba0fcc2990d121fac3e041f5865a07ba04ec0a50f7e0adc0ea81df14161434385809f0d0617c404e862b130e20fc0498b3d1439027604f815f013a28720f7c1d500761efc18b88ff0f89077e3df81df062e1f12052c6eb0de21f5c0ef87c4810b021405241ed83e234120f5c5ff0c2a16940f2c1f5007504e60fc813913f506663df819911d61f520ccc69303be1dd43e38bc50d7a2dac4de817309f20dcc1bd81990a9614742f48c4083bf23c43ea81df00761a4c3ba81e50f7607ac19a830c83d7139c36b41e5867a19520efc8f103061f520eac3250f75073623a84790c3a0f442df808c82b720ac00f815a8397001440d41c38bc607b45f140b9817213e452b40b986820ab434c8913178a02e20dec3e107520f720ddc0bf059106e60f2803a836f31e4467868108f211dc21a8898836707b401d41b18c2a19620d6c5db14b506862948d6c819b20843c0881f034203340d4882483230f1c330866305a606420d4c5b70c2a0a642ed8a0506e6095c32f8339003e148a066ca59103e06a4066841d09f6186c210842710560a6432f810b04b2173c41881d9090d06a626d8cb8819b207c5f083d70f02208406681a1080210643af875d035a06c426f89cf0a6606a20d8c16f02d626e427e41ad86ea0dec19c84de83532f8420087410b6e068430a82990d760dcc1bd8663067213a425385230796173c45240cd903e20843c0882d0b6e033452c84f114b213b441087810c2a26f435d88370d221a1c29e82990346095c41585d5140e20c2066c81f059e093435a87e9106e06a406687be8353047c40f8781104a23fc19c85b70c2a0a642ed837b034b296c62941a3853218542db837306f62f845e08a0f065a0ce4374843f0c6231a201fcba30c36182c5e2803e83432f142db84c309f233ca0cac50d17221a1c29e86eb124a0f942b24185877608442ef4181803e1efa059c0b30cb105fe62d87da82f70e3c2d1408b94a6090c140808a82e30dbc58787da827f11d409f412d8bb204b20b1c4bd1249056e00287be82b3155c26b855482ab064c0cc83da82a30fec62c414f878e29320a4c7eb10d5051e55f8850828705743df413f897a0eaa09ac1a1035904ce14d89c08263078c046412d8c22286205bc5ef016d04ae46a8001108d049640d811d800220b2088c69f0c5d02e605c89b0821b0ab41a0869f05ee) (ReplayFast.packedGroup 6 0x356077800281a30ec405381d4819f038c00140cb89fe20da05dc3b50c8502ae1d880ab01ae11e45b94029898e091401440b18f0e0f442528007030902be3c38217042200e40a9864913a60732056c31d000500862678065004102a618880028137127404cc50f000502360d58002810f1a6c0a0813b00be230a03fc3c7002101f60b7819a80e323b4001406d835e000a022c7d511ce32844354009872e2b1c036400380121fdc00187da806f1bc43854003862e000a012c9ef038100260048b4f0005005e15d8cc8801327bc03880038fc200243f980030ff2011465980168007011400487f30c22000c3f687e100121fcc022802500fa1d9400b846f0fce15cc2e587e30b1a162c3ed81dd072e00dc46385e7011a021c3f784bf00fd023e2668a3c811b000c3f6818f032e00f43dd40878aae154c20d85210cdd01fe00187ed08ea1a1c24f80c901d21eec0cb8a54806f00243f980170ae6172c3f0807d0b160e5c00187ed008a11bc3f389090fc2011400487f3002e01f423787e70fb615cc2e5858d03b200943b287f70d46000c3f6807f0fba1a2401b8263099a28b203fc07d0fc2011400487f3002e11bc3f385730b9616340ee858b004a000c3f6807f099a1eec0f78197024e155c20d809b0c6901fe3f0804500121fcc00b807d0fb615cc2e5858b072e16340ed81dd00061fb43f184a3019203a404787ba80fb009402280090fe6005c2b985cb0fc2000c3f687650fee151c046808700fa1fbc2c6858b0fce1f6c0ec839709920c2c25180370fbe03a43ee8a490f7501f600487f3002e000c3f683d7001a12c43f78a2f03fa01143f0812d072e15cc2e58779010e16343ed81d903b601f43ee839f0fee1bac1a287bb099628f203ec689006e0adc51f84cb15b9009603e8087015213b402280090fe6005c2b985cb00061fb43f187790b1a162c01281db072e108404c8093087a13f41eb87ef0eb6351c13d872f0e0201fc2f68473168d02a602280090fe6005c2b985cb0fc2000c3f1846f0b1a162c0ee809988420e94337873f0eb62f842804037856e1a2401b82cd167a01da043c045001218443f9403781d228fc25181d9006d01f604387f70d46000c3f680090fe61f8400b80450fb6136426d84d509da15cc33682ab00fa11d43438683011a11bc3f384bf082e2242046c4b1097a065400640878fc2005c04c804480fb136426d801700121fcc2b9866d09ae0ff402285cb00061de43f78cbf095202ec308858d0b1607740ed86fa808b1f6c02280090fe6183404387da809b108421e400f88a6065c0ff8b9902b20ce40a840098fb6003c00482210fee17fc0434009801e002404687e100fa1f74026800f055a0cbc16b81b30fb6000c3f680e901e201dc0f7824f057615fc11f8d170d0e1a0a046c07d0fba013400780030fda1fe4046839d0fb61fbc0f284750b4a2fec1d8849707561f7a03ec00f0fc2005c03e87f90fb62fec57487de811b01343f08003011a1fb203ec04d001e1f8400187ed00fa02362bf80770fb501f600187ed03ee1f6c34481e500ee0adc127823f1a2e1a0a02bc43b087d01363ed800f0fc21f8c3bc807d02be1f7c3ee80d30089003e3f087db01521f74007844900ad003e05487dd0fc21f6c007801700061fb43f180c901d201dc3dd81bf03ce065c046812902461f9c2e9804d009e03ac07b40a98fc21f6c007801700061fb405480c901d201dc3dd81e7032e048c07a808d12e21a2434780de8153057c3ed400f8fc2003c3fb80170133000c3f1807b8b9e01ea008cb5d087a107466b400f8fb61f8400b800f0ff22ba4575400f802e02f400187e10fda026406586eb0c3e24a41858477014e1f7c3f3800d09621fbc00887dd075e0d140074011801a12c405e801101d2057a04cc6eb0e15005e00b87da811f065c14a80d080ef03a406e80f1008e2872037c4751219005e00b87f300de183403b808797f6244c3ef407780de01dc00187e10fc601ee14c825680df1f843fb804506160a643ef87eb0fba0adc64f878a802f1f8400187ed002e1fdc022830b017a0a643ef85e10fd61f7200bc1f1042e01d43f087e30ef21ad400b8bfb04721f7c1ea80d304221f7200bc1f1042e00e400187ed0b4601d42188223047a0ae403784490fba124c00b86b080ef000c3f685c70baa176c3f987a10fcd01be18587f717f60ae410a81830ff100ee114803a800701bc001800984de1f7a001c06f0fb600243fb80030d32244c4ee85ff01521fca037c7db00121fdc4f7806f003e0702037c0090fee000c3f1806f00ee01ec3f040778c2a0a645078bc117660dcc1bd8ba30832100c0b6872d0ed6067403b864118d101ee00487f713de01c63ef82ff0fb501be00487f713de1f6c29881c0805305d4032808f0212211200bc271048a1fe41ce87ee8013005c3ed8b0f0d6a01143ef800912021f72004c7db161e03e43fc801f0f761ad40228003056e1a34043878f0422001c63e810f020e1dbc01481e100dd000e0b887e10012000c3fb807112022c243ed40718fbe000c3fb801786161f6a007c779065e0ab43f582d706ea0a740b5847a801305c43f080f90ff21f6c00780030fee1bac3ee81710fc2007c3dd82b70d1213d42418c7d000e080460d869b00be1a8428a81e10b3625c451f80b101ea04bc2b680090a3e2b2a007c7dd02e2)))) (q (q (ReplayFast.packedGroup 6 0xa820e3c60d122632c442a41c5997a1f0a0d5c1950326097a00ac50b0029067604e87d4831b07542fe417d87361c4a0b9c32d0401036606c883081130dc412281750112020c10785ef03c905ae2e786370361059e0ce8170822f0cb40f040d982a223d4072886713de051205dc1ab05d101de1ed86170c0a100201ac9a3120228fc4284019857a27d2007c00f003e09540fb800f003202ec27682b705720aac01a837b1656013c35e86c10d2e2dbc34c860110ae05ca027c0d910d500d600783750033007c12a81970131003e01a801f04aa047c05d82bb057a093403b8681172a322c15b82b90556003c00c836f0df212f4595804f197a0114428404f82d623d200cc035003e095408f80bb05760af4126807719161ad411f80a1080a2c22007c11f06de007c12a80bb05760af412680770b860ecc3408b95031a134c252819705720adc645886710b6176441c88570f1200d41cb80190cea0aac0f5829502fa114c5cc804f07ba147c00783c50e3e12ec0b38116831b007c12a811f01760aec15e824d0d022e5415c82b700ee322c43385c3107200d41cb82ab097a218c518833b0142042c4354035806a051405d416b913a034c4264035806a02ec15c801f04aa047c15d82bd049a01dc2e1839719160adc0b589ef0216219a0b5c86b1202214201ac11f01760aec15e824d06de007c12a80770b860ee464582b7057219ec33a86b50d9608fc584816b046217bc065818d06d609f4143803482d719ec33a81df0bde08c205dc16b00e202ea0b5c16b103a02ec00f82550d0219ec33a89010532101440d83730a1a0b0c160832d066a0c1c05080ed03be1c2c64585ef107e08c20b5c0a9017720d405d810f8182207407d8c63103503ee3c0882101a5030616382c50efd02ee1b780bb057e037c65840bb803e095441a881d0d321af427680ed1916043c4184045808a21ac197888280eb00e40cd8075047a07540c9808303ea0f42014c8b911ea00a405d8945106902ee01c88b90bc6262c47387d504862374084846b010a214407d80bb156e297c1e283cb01121d140cd8733086e0d1c367820505a2071a014c8f5117207f410888510052239c060820b04ad03063ea80fb0176090c46e40bb890605ac084402991ea00a405d84bf049e042205dc21110a200a401c820b01820dc40fe80bb079e042407a816b85b20ab40e240b7816e20d2060c47d012a0e4a05dc487043632aa05bc5cf017602dc108885104161f542ed88b90baa23d401c85c7135e07c40b5813900ea04243e482ff057a21ac59b82cd047a03042f985ef0d0616f40cd82af11ce0d0421b40bb8bb622e42ea88f50b9e20d44a2820b04a500a605d8028816f173c2ea88f50b8e176c45c8835007226bc0f8816b0b4601d4084822d045e08a41f380b70479095e41a82538d1604e43e4424f83da20d2121c48703e220d20e9c23f106a08fc054807103a6207211fc15111ea093c1b98335048608fa127c2990289090e4358cb317f508fe196833b02e22142111c4991885088600f825483eb04bc0c780ca82c704bc0c78162802b140c26580e900160054009839303e906fe02f81af837e06bc048421d84be284a0a6c0390d4d01be25f806e81370c3c0d9824304922b0423b86b3029a092c01c80af090e274c40d88710676091441683d1000210dc04d87be829b20d40d9824304922b0434984770d6618dc369851f0236053210cc82100f602a441a418388ea12f40c7812f0306210a0a6c14d09d5026e26580cf0135085606785f6841303b430e41e78bfe18540d9859e8317033c04c84a280df11d403786a512aa062c2da81e6840318c40ef41658c62077208cc0cb02320782001c165000507fe2898002833f067c001416182c2000a076c0ed0005069e0d3800283ef146400141ef8606000a0f6c315000503860708002829b053400141eb8d9a1bda0f3c6cd0a85010e366804283cb1b3432740cb8dbe032a0f0c6e30195077e37080ca83bb1b9406541db8a7e032a0ebc6ef0195075617880ca839b191c06541bf86b6032a0d7c359019506ae1b380ca83530c0406541a386a2032a0cec3610195066e13880ca832b1ab406541938d56032a0c7c6870195061e34480ca830b1abc0654183897e24aa071c0bd01c505f62ed8a34803b007431a41778d6624ca09cc039027105c615b878a82df03e412a416b8bc607b20b4c7e5107d02ae0ef80aa826b04d4001415b8c622a9c06540db81b6000a0acc53901950556112823704bd028637580ca80830284020810180e220d2050c0a1103a095400f87bf1202072a050c00300820c4441a404184aa13dc35e8695165a2f145d18a6308460ffc020878102b6206c5b68337088212cc05083fa808313dc00f86bd178a2e8c53186650d2a2af41c3842306ea0dcc20081930e4a0554080815900821dd45958a5f000d05660c9817282ab27ac16a826b02a90546191800280af2f0c5d98bc516da015a072c309000502061a180810e761dac07280b2828b0864001412f8a7a032a094c4770996140c24e41278afe079c4b9412391ce0004428411b8a12000a071c70b0c46187c07140c78a6e031c275410f906a32f440e410984ca220a083c53b124d03de10581d681e305f423880fd023503be34d84c51101038e28684cb07d9037e40d80cd1069037641d80f9108d) (q (ReplayFast.packedGroup 6 0xa02fc3ad000500ee1d88002803b178c0014005803220d401d881f000a000c00e86150d761a44057401d8006207c3df800f02a600e402f801d009a055412d401d803a02ca02fc81f05f2026a01dc01b0031007600183b112de121c12e81b908ee046c04f84a08037000c0a980850161006600c801b106a00bc3ea401b8036006400e802f800603a401c821713a607c4345886502f5007600189af000600e410b89d303e2019c10581c30391006e00c87bf0036037c017801d0006066c40f8039042e274c12d825d021e013200ec0df003a066c059402f8006307412d401b805e006c01d81b503ae000c10b81b3045208cc0df83848077066c01d401d8006066c4b78487099a08dc12e81b9032a00740db403b800600ec059401b9036000c01c821713a606cc12d822904b209741ea8233041e082c02f8889012200741c78105027604a4260811c8033006c41a811f003101360ca81590a0611dc0394019800600e410b89d303e2168c00c848700ce0edc16680ff0416124c11188908037006c05d80d30006051406a804d013226bc07e83d10006066c01c821703e21eac2d18083076e075411e404d8006047c01c821713a607c43d585a30bfe03941db80d710762bcc02681ab0e69035e48988550f121772069c01b01760336001869303e2248c3d540bb823e207c40d80fb01be026e40e80030072085c4e9809b04b6092c3bf819b02ee055200dcb4f13de07b400d40b38006209412d82590bb6114c00440a38b12000a04fc0d502fd00f6222856a8007000c06c803d17be074a01ec09f040200f459b8c54813f027c06c408f9076023c42a4053903a0cd440f403d807a014a04fcbdf0005023e45f813f10f502060a8888280a7014c00181d3010207b4441408180a6000c0e98b0e80a7000c0e9881f015a20d201ec00312f6036200ec0d705bd000e00e8b4f0005007600181ed003a20d4001802f93de006a00ec0ad0005006e0f7881c800700f4207803d02a2000c04780d901460104241802f0c220a643df8781032e2294229845908a20de4198827701020624139801d003602cc1898052811f00f40a8881f007a054401e80a303962404142404d809a065c48e891306f60cb4148829702e21e1442486bb0226198c0d0403d81b2028c001803d038e023c20287d4811f015407284050389015620287be807b000c05180d90c2202ec14c80c301c2033401e80e510d61fac428818701a628fa01ec0e1111e036402a808f007a13340b0849c811f03642ea89dd035a1a444208049013d01562ea82cf13ce042c0d681d9072e023c02a40cd8186038430880cd02fa21440c3803501a7076422589c504222042066c2550c222e8a061c00501bd02ee10280d8814701c4117406d834e067c048404d846a244c3e140478396034c54c404582360872010c0db01da011a001c003015a0082017c5d501b10086001824f0042000c06c85d503ae00bc14782290f6a076c0ee8631036100be03683848043000c0d180d903da2d3c30c805a802b066c0c981d503bd001e25e812f030603c42b4400381b208340018a0b014201c40548151053220743f5881b030e0dcc0b983308007001c1068015001e0114026883510a202ec0518c4b01b2026406a81450042039409a84a109920e5c01783c1117204b4001840902ae24ea026c0070906030c06c85d50099030e10d80d8808b001c00a80c3106a047c04c80d501fa039402240c3800e083406c80e7019a026406a80c3099207f425140c3800e083406c80e7019a120c02685d901ca030a026c6190d761a5c3b28be116c2013438940e7828a08fa010c09901aa127200ac0150faa036411880d90bd6050a00ac021000e132c074888f1a1e12740a080150d3615842ac8193039a07740658829050e32041158629043d008641a818b000f08340038a0b01420084073818f025e299c0f040e7800e03642ea8021041a0a643088255003e02740508a0b0d6a039c133865f15aa113431881cb01e604f4267856d13320772079c46b028e061c065851f137203d449d8cbf0091039e2ea82990c22007c04e80a10cbe113407384cf011a07fc2b740e792020284505815d1a6a039c515882481cf175456a86310532184432f801f073604b422b858b033619a40ef80e701e60cb423d837882bb20b41858862804301c4003c20d000e036412a801f033a1efc4ee869902b9001e1178255041a036401084a5000e059c0d288b903ea037a0d2c4a5000e21443d980df01c203bc13485d9003e184414c8a0511fe0ce40d240c38bd6216a02ac8410f2a221c06980e510b5008606c820d02ce090c0c38005056e02ec02a8021117101561eb839b07a204b4108881104060154061424390a2037c0bec9011345059e10680d9048605f400282b70176277401086990092059c42d42438c32007c14c85d501be023407082a102fa21043ca88ff06f6229419b876082fb17540be422f845e036211fc0fb153108c6306891310a508be10d81451069008634d8021000d086e0a2860d12262a62106c40f038d02ee0c380ba840b081444141c7910603640e382058c32244c42a80e5103d08062078882827b11ac03284cf0a3e2e4c25483c501ea0bd409e855b0e09071e0e38071110502ee10680ba83170364265818b03fb0e5c08541c7838e03620fac08d01c2) (ReplayFast.packedGroup 6 0x84405180ff02162b72001c0010006001608a806502a9000e0028019003600060008003002a0c5c05e803902ee019c0178105013e036c00f819b0142008c1858227004e00a41c78139001614140ac81e1122e1e6401e4029817a2d34025402780ce00e415d80f6803f000c0028001002a0c5c12a80f900a2037401780db0d8a009c09d80bd00720444339810c802b00040018029003e0284015819b017a00e401180a9002a0dac48b879903b6032c0ea8bf90a0a041c2b5856908fe111404a83e90822035c082402b817a027c1ec40158142066c05e81e1002a05645fc4029800a007c12a80f9103d007e0568003800200ac01b8003003e214400280311106042414c80e102ce052200fc0030056000401b8005027600bc0188161005202cc08483d7077e08e40164003806e066c0158001000a00e409d8067005e008c06c84310006051c0ab820b071e04e4019814301de081a001c02b000a095409d80390006244c07281c1003e1f0a018c02f027600e403380d90862075c59b807500c600c411e40378056013400281ed006d0136066802a806306bc00a402b8012207c06f881b047e20d200cc2550302207a004c1ef106a2d3c30a805a800300040a88018800300640048001033604ec0338023006204ec01c806701b200bc002814702ae082c1c78139005601640a184d10072036421880e100da04dc62884af010500c60028255007200c4084401980120062018c0d901220e5c2ff84f714c22a92004c1ed015a002200bc05f00e5002600080170011008e0cd81a900c1005e5a788351042005c27b84b700d2298c55e83d70e7e008c05d4017833620d441284f7153a20740c281a30c2a176c229865702b61542004c005105500060188009000a095401c813b00ce00bc06c80dd000203e443d8245002e049c4394009800a00c400480411076000443d8245007204ec0888b04806302b4004c005001200c401bc16f110500c600c80050062095200cc0050082207a004c009003200140958123006313dc54785ff005d00660048245006200dc00b80b71172114c0338018806f00c42ff80050d262a9412a4031801200be033812e80130014017800502e207bc004402f8bfe20ac5568834802f00e4044400996b620ac41a881b00ba2072002c0310009001e05e8016800b001400380370012132c05080e3011a0132004c007005e00dc004800480df07dc10a4037810a0014045803701260f44003850d099603d41f18039027601bc013812f025a226c04d406f8276105420880970416035c0374093800e001428682148117001c017808a804f027c06d8026811704940028007010a02f409d81eb023a022c01380db03ee1b2a045c50704290216056800480df079413f822c80c3083c09a404d82b2140c2b44031800e04540558006800b0014003802f1041005e04f80db0241004e4f78854801f06540424007800e003c009800701622082009c007000a003e05e80ae800f053400988a30f8e20f400780170a1a02840038332801f004c0a688a3001e004c41e814d11460e1c1c48001112a01bc05a88868027024c00280170a1a028401b800707a202f4050870b033600e409d80e70026046c078820b02b2013420880c50f39005e0cd8009002702f401c813b01ce019c097810501b603cc23b8b4d002d00260cd803102ee209422985db017a066c01c813b01ce006406b80ed0c3a1dfc14c806115f2030405f811d0116004c00489d701e1004e05e80391772063400940318226019c089815f007603c423b89d700c200c40e780c10375006609d80390031024e0028169001f054401b800f013a206c01b813b02e900de286815f014e132409e80db07d9003e04e850d017a00e439a8093018e003c07980db006e103a0bac3d1105a10dc45f833b103a0c1440f40c788ee12f40634169800a05a4033881b0002035c03380390276039c05e877f105a091439a82c7022220720b4c005020a04ec01c80910226054440d88250002176c229882d048a00220a6c14d107a0e2c1c6834d10ae0394410414d8d6a0012093c4530bb6002200cc12f0012036200bc017071d001600c80b100090216079821d01660212058c0a302be044c0ba8127027207a430e814d02d217cc11e40a382a602c2001c1e7000500a60518028829b0534001407580ea000a071c0e30005045608a8002824f049c00140098012000a057c0af000502ae055800281a303440014017802e000a0bec213000505ee0d9800282ef091c0014173814606f20b8c25b0005059e224800282c3096400140b18162000a09cc1390005012e0258002826304c4001406180c2000a0afc96f000500ae0158002817b02f400140a7814e000a04bc0970005057634e800282af1a2c0014155881a000a0a3c3650005025604a8002828718ec001414183f2000a09fc92d000504f62c180028277085c00141358d0a000a097c7ab000500e601c8002825b1524001411d885a000a08dc5c10005044e2438002821f233c001410b87a6000a082c777000503fe0af800281f7092400140f5990a000a079cccd000503c6571800281db15ec00140e793a6000a06dc61f000503662d1800281af078c00140d383e6000a05dc0a3074d02ce1128002813f188c001409b8b3a000a048c59f000502162d2800280e7169c001406783e2))) (q (q (ReplayFast.packedGroup 5 0x4400a801900de07dc001800f03960012007c001075e20843c08825105a053c0074019802620d200ac0130201004600280090002002c009878d0022220c2e9807100de21ec1e38453149a074463b80790032185c21081330aae01f42a84013802a004c0a28001053218542e786c106f6153c4524013800a002407481670026051200cc009090621bc008887b085e1cec00c40158002173c00a803080330004229801e802f0014000804910810056000800510421e040e580eb00ad0046004800500020504439400d8012030c002400b823e0016004800b001a04240a88004801f000414c85cf16da10ec03b8940801b00340078023001608843ba876d0001003e0048023001608843ba87c704aa001454e84f70f862af40648bfb007e03fc130400b8002008c007800b033a1f1c241807b0019003e011800b000a035404c80e502a203f400788e701fe21ac428804f1941003e0008023000a0544006800b0132039400d8be101aa03f424180ff005e003c14c861513de0dcc35d819110c5003e00085d3107a2dbc424807f0d79002e002800f001605443ea400b8002003c3e3800d0016008a007c023080a00360a28005801200640078001001a00140118015106a02f4050870b0b9e0a642ff80f106e619640ac802a801f000401180050906208403d400d80460154002400b890601ea002c00100e220d40028015002e00340b18483104a20b441085d3078e07440088cb1001500163df80090046065c03886f9002a05ec00288251732147c00e881b030e003c0c981171239007611f8022800b00240bd8023000a04c400e802101f6011409f40238012008c01880250101008e0a28030801f00040048015023219dc00740158012000401c80a500760054110829901aa039407f814b02a21bd4566886a802b002401d8039014a00cc12a801502a2042200ac00900021e3431b8693004605ac0148c4f13de1b4c013829b0a5e0d2c49c8014806700240408033003600da01dc0090032000401c848300622ba410c881c80730514000800900e220d43498aa91962014a01bc00901aa03fc072808e8067002443780d501fe20ec05c81c08063002440f402f93de216a016c4cb02f900ae19681648053000430a869302d62aa45738a8f05260a6c0bc84d707f62d12013c00104d609b403540238d261854552401f878e05ca004c0ad03da002200ac0010c2a173c00a401b8992026406a810e802f00ec264809901a2128c104849a802b1a4c37a863702d62cd432b834706920a6c0cc400b92f22072002c17b003a02cc00b4003826200ec0ae84a101a61872000c001000a000c00082b702a6) (ReplayFast.packedGroup 3 0x94400040178016148a003c0f9000d004e31c80008023173c00040098012220a007c009000a20d43c088210062030c023400d8cb6001e12a8003800e001407480030059001e00280cf001a000400280030a1a04a426584a301e6038c050849d0ce62dd400383e301ea201405e803101ae07ec0438043152208ec120829902960dca006c0010b9e003400780030131003e00080050282005c00181290996248407a80fd094612745ba880504ce0e5c079846901ae0f1c1ee8cbf03f6113428f8102801b00c441a800d047d000e00280130022003c00180e9002b00244418067006900460a88002801f0514001c005019e)) (q (ReplayFast.packedGroup 2 0xdec1b9800b02da000c0028009000e0a640088067147e059c166804f0556185459580008017000c0028007001a0052004c007000600940044007828a000e018800b0532000c003800f014202f400881ff0d9617fc1b9837b0cb2197c0b680130f02005a005c071001d001607080048007000c02040018016) (ReplayFast.packedGroup 0 0x6054400480070532))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2481725 : (runProg 6 (evenMask 217) (s2481725,get4 s2481725 0) p2481725).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h14 h26 h28 h30 h44 h56 h58 h59 h60 h64 h84 h92 h94 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2481725 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4002,(R u1 Z6 1),(R u1 Z6 1)⟩,Z935,(R u37 Z1880 37),(R u56 Z2754 56)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4074,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1167 71),Z2112,(R u121 Z2944 121)⟩,⟨Z514,(R u94 Z1528 94),(R Z2354 u14 14),Z3321⟩,⟨(R u71 Z740 71),Z1641,(R u121 Z2525 121),(R Z3903 u26 26)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4020 u26 26),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z1003 84),(R u37 Z1910 37),Z2786⟩,⟨⟨(R u7 Z344 7),Z4094,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1213 84),(R Z2168 u122 122),(R u57 Z3124 57)⟩,⟨Z547,(R u94 Z1544 94),Z2383,Z3413⟩,⟨Z788,Z1729,Z2590,Z3922⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4038,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1067,(R u37 (R u7 Z1973 7) 37),Z2832⟩,⟨⟨(R u65 Z422 65),Z4116,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u121 Z1276 121),Z2253,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z598 u92 92),Z1566,Z2430,Z3644⟩,⟨(R u1 Z814 1),Z1761,Z2644,Z3943⟩⟩,⟨⟨⟨Z185,Z4056,Z185,Z185⟩,Z1118,Z2055,(R u57 Z2923 57)⟩,⟨⟨Z478,Z4140,Z478,Z478⟩,Z1381,(R u101 Z2304 101),Z3259⟩,⟨(R u94 Z694 94),Z1592,Z2477,Z3754⟩,⟨(R u84 Z892 84),(R (R Z1843 u44 44) u164 164),(R u84 Z2683 84),(R Z3965 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4006,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z945 84),(R u101 Z1891 101),Z2760⟩,⟨⟨(R u71 Z327 71),Z4080,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1174 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3038 121)⟩,⟨Z523,(R u94 Z1532 94),Z2362,Z3327⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1672 1) 37),Z2541,Z3907⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4024 u26 26),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z1012 84),(R u101 Z1932 101),(R Z2801 u120 120)⟩,⟨⟨(R u71 Z366 71),Z4102,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1232 u120 120),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3138 121)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u94 Z1550 94),Z2389,Z3449⟩,⟨Z796,Z1737,Z2594,Z3926⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4042,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1074 u69 69),(R u101 (R u71 Z1999 71) 101),Z2850⟩,⟨⟨Z440,Z4122,Z440,Z440⟩,Z1282,Z2260,(R u94 Z3200 94)⟩,⟨Z628,Z1572,Z2437,Z3663⟩,⟨(R u1 Z830 1),Z1787,(R u56 Z2648 56),Z3947⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4060,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1129,Z2064,(R u57 Z2927 57)⟩,⟨⟨Z482,Z4146,Z482,Z482⟩,(R Z1389 u92 92),(R u101 Z2322 101),Z3263⟩,⟨(R u7 Z707 7),Z1598,Z2484,Z3823⟩,⟨(R u84 Z901 84),Z1855,(R u37 Z2703 37),(R Z3969 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4010,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z952 84),(R u101 Z1898 101),(R u56 Z2766 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4085,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1184,Z2150,Z3105⟩,⟨Z531,(R u94 Z1536 94),Z2369,Z3359⟩,⟨Z764,(R u101 (R u65 Z1698 65) 101),(R (R Z2567 u58 58) u178 178),Z3913⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4028 u26 26),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1937 101),Z2806⟩,⟨⟨(R u71 Z370 71),Z4106,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1251 57),Z2217,(R u121 Z3149 121)⟩,⟨Z577,Z1555,Z2404,Z3505⟩,⟨Z801,Z1752,(R (R Z2618 u59 59) u179 179),Z3930⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4048,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1089,(R u56 Z2025 56),(R Z2857 u120 120)⟩,⟨⟨(R (R Z465 u14 14) u26 26),Z4130,(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,Z1352,(R Z2270 u124 124),Z3231⟩,⟨Z638,Z1583,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3670⟩,⟨(R u65 Z847 65),Z1813,(R u56 Z2653 56),Z3953⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4066,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1143 7),(R u57 Z2076 57),(R u121 Z2936 121)⟩,⟨⟨Z486,Z4152,Z486,Z486⟩,Z1393,Z2332,Z3306⟩,⟨(R u7 Z716 7),Z1614,Z2488,Z3866⟩,⟨(R u84 Z905 84),Z1866,(R u101 Z2732 101),(R Z3973 u14 14)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4016,Z35,Z35⟩,(R u84 Z997 84),Z1905,Z2771⟩,⟨⟨(R u7 Z340 7),Z4089,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u56 Z1197 56),Z2161,(R u57 Z3112 57)⟩,⟨Z541,(R u94 Z1540 94),Z2374,Z3385⟩,⟨Z778,Z1724,Z2579,Z3918⟩⟩,⟨⟨⟨Z88,Z4034,Z88,Z88⟩,Z1054,(R u101 Z1941 101),(R u56 Z2813 56)⟩,⟨⟨(R u1 Z398 1),Z4112,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1268 121),Z2221,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z594,Z1559,Z2411,Z3613⟩,⟨Z805,Z1756,Z2640,Z3938⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4052,(R u84 Z181 84),(R u84 Z181 84)⟩,(R (R Z1102 u30 30) u150 150),(R u56 Z2031 56),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨Z472,Z4134,Z472,Z472⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2281 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u94 Z681 94),Z1588,Z2465,Z3742⟩,⟨Z864,Z1819,(R u60 Z2661 60),(R Z3961 u14 14)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4070,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1158 71),(R u121 Z2100 121),(R u121 Z2940 121)⟩,⟨⟨Z499,Z4160,Z499,Z499⟩,(R (R Z1472 u30 30) u157 157),Z2343,(R (R Z3316 u120 120) u124 124)⟩,⟨(R u7 Z725 7),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2499 57),(R Z3897 u14 14)⟩,⟨Z910,Z1870,(R u101 Z2740 101),(R Z3979 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4003,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z938 u20 20),(R u37 (R Z1888 u5 5) 37),(R u56 Z2755 56)⟩,⟨⟨(R u71 Z319 71),Z4077,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1169 71),Z2117,(R (R u121 Z2945 121) u122 122)⟩,⟨Z515,(R u94 Z1529 94),Z2356,Z3322⟩,⟨(R u71 Z742 71),(R u94 Z1647 94),(R u121 Z2529 121),(R Z3904 u26 26)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4021 u26 26),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z1006 84),(R u37 Z1911 37),Z2796⟩,⟨⟨(R u71 Z361 71),Z4099,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u84 Z1219 84),(R Z2169 u122 122),(R u121 Z3132 121)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u94 Z1545 94),Z2385,Z3417⟩,⟨Z790,Z1732,(R Z2591 u122 122),Z3923⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4039,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1070 u69 69),(R u37 (R u7 Z1974 7) 37),Z2843⟩,⟨⟨(R u65 Z424 65),Z4118,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1277 121),Z2254,(R u94 Z3188 94)⟩,⟨Z599,Z1568,Z2432,Z3645⟩,⟨(R u1 Z817 1),Z1763,Z2645,Z3944⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4057,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u94 Z1119 94),(R Z2058 u120 120),(R u57 Z2924 57)⟩,⟨⟨Z479,Z4141,Z479,Z479⟩,Z1384,(R u101 Z2316 101),Z3260⟩,⟨(R u94 Z697 94),Z1594,Z2478,Z3756⟩,⟨(R u84 Z894 84),(R (R Z1844 u44 44) u164 164),(R u84 Z2689 84),(R Z3966 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4007,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z947 84),(R u101 Z1892 101),Z2762⟩,⟨⟨(R u71 Z328 71),Z4082,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1175 71),Z2144,(R u121 Z3039 121)⟩,⟨Z525,(R u94 Z1533 94),Z2366,Z3328⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1677 1) 37),(R (R Z2562 u58 58) u178 178),Z3908⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4025 u26 26),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1933 101),(R Z2802 u120 120)⟩,⟨⟨(R u71 Z367 71),Z4103,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1235,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3142 121)⟩,⟨Z573,(R u94 Z1551 94),Z2392,Z3469⟩,⟨Z797,Z1749,Z2613,Z3927⟩⟩,⟨⟨⟨Z141,Z4043,Z141,Z141⟩,(R Z1075 u69 69),(R u101 (R u71 Z2000 71) 101),(R Z2853 u120 120)⟩,⟨⟨Z444,Z4123,Z444,Z444⟩,(R u94 Z1331 94),Z2262,(R Z3205 u122 122)⟩,⟨Z631,Z1574,Z2439,Z3665⟩,⟨(R u65 Z840 65),Z1788,(R u60 Z2649 60),Z3949⟩⟩,⟨⟨⟨Z284,Z4063,Z284,Z284⟩,(R u7 Z1135 7),(R u57 Z2067 57),(R u57 Z2928 57)⟩,⟨⟨Z483,Z4147,Z483,Z483⟩,(R Z1390 u92 92),Z2325,Z3293⟩,⟨(R u7 Z710 7),Z1600,Z2485,Z3824⟩,⟨(R u84 Z902 84),Z1858,(R u37 Z2710 37),(R Z3970 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4011,(R u65 Z32 65),(R u65 Z32 65)⟩,Z958,(R u101 Z1899 101),(R u56 Z2767 56)⟩,⟨⟨Z334,Z4086,Z334,Z334⟩,(R u56 Z1186 56),Z2152,(R u57 Z3106 57)⟩,⟨Z535,(R u94 Z1537 94),Z2371,Z3380⟩,⟨Z768,(R u101 (R u65 Z1703 65) 101),Z2568,Z3914⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4029 u26 26),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1938 101),(R u56 Z2807 56)⟩,⟨⟨Z386,Z4107,Z386,Z386⟩,(R u57 Z1253 57),Z2218,(R u121 Z3150 121)⟩,⟨Z579,Z1556,Z2406,Z3506⟩,⟨Z802,Z1753,(R (R Z2619 u59 59) u179 179),Z3935⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4049,(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R Z1097 u30 30) u150 150),(R u56 Z2028 56),(R u56 Z2862 56)⟩,⟨⟨Z467,Z4131,Z467,Z467⟩,Z1358,(R Z2274 u124 124),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z647 u69 69),Z1584,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3690⟩,⟨(R u65 Z849 65),Z1814,(R u60 Z2655 60),Z3955⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4067,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u7 Z1146 7),(R u57 Z2080 57),(R u121 Z2937 121)⟩,⟨⟨Z491,Z4153,Z491,Z491⟩,Z1447,Z2335,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u7 Z720 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z2490 57),Z3868⟩,⟨(R u84 Z906 84),Z1867,(R u101 Z2734 101),(R Z3974 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4017 u26 26),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z999 84),(R u37 Z1906 37),Z2773⟩,⟨⟨(R u7 Z341 7),Z4090,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u56 Z1198 56),(R Z2164 u122 122),(R u57 Z3116 57)⟩,⟨Z544,(R u94 Z1541 94),Z2379,Z3386⟩,⟨(R Z779 u14 14),Z1726,Z2583,Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4035,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1056,Z1958,(R u56 Z2815 56)⟩,⟨⟨(R u1 Z401 1),Z4113,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u121 Z1270 121),Z2222,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z595 u92 92),Z1560,Z2412,Z3632⟩,⟨Z808,Z1757,Z2641,(R Z3939 u14 14)⟩⟩,⟨⟨⟨Z182,Z4053,Z182,Z182⟩,(R u94 Z1104 94),Z2033,(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨⟨Z473,Z4135,Z473,Z473⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2284 37),Z3245⟩,⟨(R u94 Z686 94),Z1589,Z2470,Z3745⟩,⟨Z871,Z1830,(R u60 (R u56 Z2664 56) 60),(R (R Z3962 u14 14) u26 26)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4071,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1161 71),(R u121 Z2102 121),(R u121 Z2941 121)⟩,⟨⟨Z503,Z4161,Z503,Z503⟩,(R u94 Z1475 94),Z2346,Z3317⟩,⟨(R u71 Z733 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z2516 121),(R Z3898 u14 14)⟩,⟨Z915,(R u37 Z1873 37),(R u101 Z2742 101),(R Z3999 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4004,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z940 u20 20),(R u101 Z1889 101),(R u56 Z2757 56)⟩,⟨⟨(R u71 Z320 71),Z4078,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1171 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3036 121)⟩,⟨Z520,(R u94 Z1530 94),Z2358,Z3323⟩,⟨(R u71 Z745 71),(R Z1657 u92 92),(R u121 Z2532 121),Z3905⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4022 u26 26),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z1008 84),(R u37 Z1913 37),Z2797⟩,⟨⟨(R u71 Z363 71),Z4100,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u84 Z1220 84),Z2170,(R u121 Z3136 121)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u94 Z1546 94),Z2386,Z3424⟩,⟨Z791,Z1734,(R Z2592 u122 122),Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4040,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1072 u69 69),(R u101 (R u71 Z1988 71) 101),Z2845⟩,⟨⟨(R u65 Z430 65),Z4120,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 Z1279 121),Z2256,(R u94 Z3193 94)⟩,⟨(R (R Z621 u5 5) u14 14),Z1569,Z2434,Z3651⟩,⟨(R u1 Z823 1),Z1765,Z2646,Z3945⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4058,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u94 Z1120 94),(R Z2060 u120 120),(R u57 Z2925 57)⟩,⟨⟨Z480,Z4142,Z480,Z480⟩,Z1387,(R u101 Z2317 101),Z3261⟩,⟨Z700,Z1595,Z2482,Z3757⟩,⟨Z897,Z1845,(R (R Z2694 u120 120) u124 124),(R Z3967 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z948 84),(R u101 Z1895 101),(R u56 Z2764 56)⟩,⟨⟨(R u71 Z330 71),Z4083,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1177,Z2145,(R u121 Z3040 121)⟩,⟨Z526,(R u94 Z1534 94),Z2367,Z3351⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1678 1) 37),(R (R Z2563 u58 58) u178 178),Z3909⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4026 u26 26),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R u84 Z1018 84) u92 92),(R u101 Z1934 101),(R Z2803 u120 120)⟩,⟨⟨(R u71 Z368 71),Z4104,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1248 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3143 121)⟩,⟨Z574,Z1553,Z2394,Z3472⟩,⟨Z799,Z1750,(R (R Z2615 u59 59) u179 179),Z3928⟩⟩,⟨⟨⟨Z156,Z4044,Z156,Z156⟩,Z1076,Z2011,(R Z2855 u120 120)⟩,⟨⟨Z455,Z4128,Z455,Z455⟩,(R (R Z1338 u92 92) u122 122),Z2264,Z3211⟩,⟨Z635,Z1579,Z2444,Z3666⟩,⟨(R u65 Z843 65),Z1791,Z2650,Z3951⟩⟩,⟨⟨⟨Z285,Z4064,Z285,Z285⟩,(R u7 Z1137 7),(R u57 Z2070 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z484,Z4148,Z484,Z484⟩,(R Z1391 u92 92),Z2329,Z3294⟩,⟨(R u7 Z713 7),Z1603,Z2486,Z3825⟩,⟨(R u84 Z903 84),Z1859,(R u37 Z2714 37),(R Z3971 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4012,(R u65 Z33 65),(R u65 Z33 65)⟩,Z961,(R u101 Z1901 101),(R u56 Z2768 56)⟩,⟨⟨(R u7 Z336 7),Z4087,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u56 Z1191 56),Z2154,(R u57 Z3110 57)⟩,⟨Z538,(R u94 Z1538 94),Z2372,Z3382⟩,⟨Z775,(R u101 (R u65 Z1704 65) 101),Z2573,Z3915⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4032 u26 26),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1049 u5 5),(R u101 Z1939 101),(R u56 Z2808 56)⟩,⟨⟨Z387,Z4108,Z387,Z387⟩,(R u57 Z1254 57),Z2219,Z3158⟩,⟨Z581,Z1557,Z2408,Z3519⟩,⟨Z803,Z1754,Z2630,Z3936⟩⟩,⟨⟨⟨Z178,Z4050,Z178,Z178⟩,(R (R Z1098 u30 30) u150 150),Z2029,(R u56 Z2863 56)⟩,⟨⟨Z469,Z4132,Z469,Z469⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2276,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z649 u69 69),Z1585,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3691⟩,⟨(R u65 Z853 65),Z1817,(R u60 (R u56 Z2658 56) 60),Z3958⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4068,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1148 7),(R u121 Z2093 121),(R u121 Z2938 121)⟩,⟨⟨Z493,Z4156,Z493,Z493⟩,(R (R Z1469 u30 30) u157 157),Z2340,(R (R Z3312 u120 120) u124 124)⟩,⟨(R u7 Z722 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z2493 57),Z3895⟩,⟨Z908,Z1868,(R u101 Z2736 101),(R Z3975 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4018 u26 26),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z1000 84),(R u37 Z1907 37),Z2778⟩,⟨⟨(R u7 Z342 7),Z4091,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u56 Z1202 56),(R Z2166 u122 122),(R u57 Z3117 57)⟩,⟨Z545,(R u94 Z1542 94),Z2380,Z3388⟩,⟨(R Z780 u14 14),Z1727,(R Z2588 u122 122),Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4036,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1060,(R u37 (R u7 Z1962 7) 37),Z2817⟩,⟨⟨(R u65 Z415 65),Z4114,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z1271 121),Z2250,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z596 u92 92),Z1562,Z2414,Z3633⟩,⟨Z809,Z1758,Z2642,Z3941⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4054,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u94 Z1107 94),Z2048,(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨Z476,Z4138,Z476,Z476⟩,Z1378,(R u37 Z2285 37),Z3247⟩,⟨(R u94 Z688 94),Z1590,Z2472,Z3746⟩,⟨Z883,(R (R Z1839 u44 44) u164 164),Z2676,(R Z3963 u14 14)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4072,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1163 71),(R u121 Z2106 121),(R u121 Z2942 121)⟩,⟨⟨Z509,Z4167,Z509,Z509⟩,Z1499,(R Z2351 u14 14),Z3318⟩,⟨(R u71 Z736 71),(R u94 Z1634 94),(R u121 Z2519 121),Z3901⟩,⟨Z917,(R u37 Z1875 37),Z2748,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4005,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z944 84),(R u101 Z1890 101),Z2758⟩,⟨⟨(R u71 Z321 71),Z4079,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1172 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3037 121)⟩,⟨Z522,(R u94 Z1531 94),Z2361,Z3324⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1666 1) 37),Z2537,Z3906⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4023 u26 26),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z1009 84),(R u37 Z1914 37),Z2798⟩,⟨⟨(R u71 Z365 71),Z4101,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1225 84),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3137 121)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u94 Z1547 94),Z2388,Z3427⟩,⟨Z795,Z1735,(R Z2593 u122 122),Z3925⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4041,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1073 u69 69),(R u101 (R u71 Z1997 71) 101),Z2847⟩,⟨⟨Z436,Z4121,Z436,Z436⟩,(R u121 Z1280 121),Z2258,(R u94 Z3199 94)⟩,⟨Z626,Z1571,Z2435,Z3661⟩,⟨(R u1 Z827 1),Z1773,Z2647,Z3946⟩⟩,⟨⟨⟨Z189,Z4059,Z189,Z189⟩,Z1125,(R Z2061 u120 120),(R u57 Z2926 57)⟩,⟨⟨Z481,Z4145,Z481,Z481⟩,(R Z1388 u92 92),(R u101 Z2320 101),Z3262⟩,⟨Z705,Z1597,Z2483,Z3810⟩,⟨Z899,Z1848,Z2700,(R Z3968 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4009,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z950 84),(R u101 Z1896 101),(R u56 Z2765 56)⟩,⟨⟨(R u71 Z332 71),Z4084,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1182,Z2148,(R u121 Z3041 121)⟩,⟨Z529,(R u94 Z1535 94),Z2368,Z3352⟩,⟨Z758,(R u101 (R u65 Z1692 65) 101),(R (R Z2565 u58 58) u178 178),Z3910⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4027 u26 26),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1936 101),(R Z2805 u120 120)⟩,⟨⟨(R u71 Z369 71),Z4105,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1250 57),Z2205,(R u121 Z3144 121)⟩,⟨Z576,Z1554,Z2401,Z3501⟩,⟨Z800,Z1751,(R (R Z2616 u59 59) u179 179),Z3929⟩⟩,⟨⟨⟨Z159,Z4045,Z159,Z159⟩,Z1080,(R u56 Z2023 56),(R Z2856 u120 120)⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4129,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,Z1341,Z2267,Z3227⟩,⟨Z637,Z1580,Z2450,Z3668⟩,⟨(R u65 Z845 65),Z1799,(R u60 (R u56 Z2652 56) 60),Z3952⟩⟩,⟨⟨⟨Z289,Z4065,Z289,Z289⟩,(R u7 Z1139 7),(R u57 Z2074 57),(R u121 Z2935 121)⟩,⟨⟨Z485,Z4151,Z485,Z485⟩,(R Z1392 u92 92),Z2330,Z3300⟩,⟨(R u7 Z714 7),Z1606,Z2487,Z3854⟩,⟨(R u84 Z904 84),Z1861,(R u101 Z2729 101),(R Z3972 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4015,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z969,(R u101 (R Z1904 u69 69) 101),(R u56 Z2769 56)⟩,⟨⟨(R u7 Z339 7),Z4088,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1196,Z2158,(R u57 Z3111 57)⟩,⟨Z540,(R u94 Z1539 94),Z2373,Z3384⟩,⟨Z777,Z1712,Z2577,Z3916⟩⟩,⟨⟨⟨Z87,(R Z4033 u26 26),Z87,Z87⟩,Z1050,(R u101 Z1940 101),(R u56 Z2811 56)⟩,⟨⟨(R u1 Z389 1),Z4109,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1265 121),Z2220,Z3166⟩,⟨(R Z593 u92 92),Z1558,Z2409,Z3610⟩,⟨Z804,Z1755,Z2632,Z3937⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4051,(R u84 Z179 84),(R u84 Z179 84)⟩,(R (R Z1100 u30 30) u150 150),(R u56 Z2030 56),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨Z470,Z4133,Z470,Z470⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2278 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z651 u69 69),Z1586,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3696⟩,⟨Z859,Z1818,(R u56 Z2659 56),Z3959⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4069,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1149 7),(R u121 Z2096 121),(R u121 Z2939 121)⟩,⟨⟨Z496,Z4157,Z496,Z496⟩,(R (R Z1470 u30 30) u157 157),Z2341,(R (R Z3315 u120 120) u124 124)⟩,⟨(R u7 Z723 7),(R (R (R Z1630 u30 30) u64 64) u160 160),(R u57 Z2497 57),Z3896⟩,⟨Z909,Z1869,(R u101 Z2738 101),(R Z3978 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4019 u26 26),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z1002 84),(R u37 Z1908 37),Z2784⟩,⟨⟨(R u7 Z343 7),Z4092,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u84 Z1209 84),(R Z2167 u122 122),(R u57 Z3118 57)⟩,⟨Z546,(R u94 Z1543 94),Z2382,Z3390⟩,⟨Z785,Z1728,(R Z2589 u122 122),Z3921⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4037,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1062,(R u37 (R u7 Z1971 7) 37),Z2824⟩,⟨⟨(R u65 Z421 65),Z4115,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 Z1274 121),Z2251,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R Z597 u92 92),Z1563,Z2418,Z3635⟩,⟨Z811,Z1760,Z2643,(R Z3942 u26 26)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4055,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u94 Z1117 94),Z2052,(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨Z477,Z4139,Z477,Z477⟩,Z1379,(R u37 Z2291 37),Z3258⟩,⟨(R u94 Z690 94),Z1591,Z2475,Z3752⟩,⟨(R u84 Z891 84),(R (R Z1842 u44 44) u164 164),(R u84 Z2677 84),(R Z3964 u14 14)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4073,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1165 71),(R u121 Z2109 121),(R u121 Z2943 121)⟩,⟨Z512,(R u94 Z1527 94),(R Z2353 u14 14),Z3319⟩,⟨(R u71 Z739 71),(R u94 Z1636 94),(R u121 Z2523 121),Z3902⟩,⟨Z932,(R u37 Z1879 37),Z2753,Z4001⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2481725 ok2481725)
