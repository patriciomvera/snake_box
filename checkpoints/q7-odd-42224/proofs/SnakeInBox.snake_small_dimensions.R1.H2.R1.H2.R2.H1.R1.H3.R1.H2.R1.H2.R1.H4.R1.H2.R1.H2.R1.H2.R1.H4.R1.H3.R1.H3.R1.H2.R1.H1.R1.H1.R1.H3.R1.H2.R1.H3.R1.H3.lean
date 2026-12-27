import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2486424 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 12953460911) (lf 123710025212113) (lf 1835104)) (node (lf 1252030385236402194) (lf 35738356211759) (lf 16040943787) (lf 1252030385236402194)) (node (lf 18143888220177) (lf 1794253) (lf 2056403) (lf 18143888220177)) (node (lf 26391030841352) (lf 123709622493337) (lf 3293455) (lf 26391030841352))) (node (node (lf 1155085) (lf 12282388627) (lf 15772459235) (lf 1155085)) (node (lf 396334361072549896) (lf 106115691405471) (lf 139104127639725) (lf 396334361072549896)) (node (lf 106113677893785) (lf 15906480325) (lf 8389615675) (lf 106113677893785)) (node (lf 10994736874783114616866) (lf 68725718605909) (lf 3260711) (lf 10994736874783114616866))) (node (node (lf 3288604689) (lf 855785096552431766) (lf 61029808365607) (lf 3288604689)) (node (lf 837756402579759250) (lf 35738289045536) (lf 17114718443) (lf 837756402579759250)) (node (lf 11476983971) (lf 1745107) (lf 16980599021) (lf 11476983971)) (node (lf 1941677) (lf 123709890977949) (lf 3342667) (lf 1941677))) (node (node (lf 10403111059) (lf 16980123835) (lf 1908841) (lf 10403111059)) (node (lf 6375596055) (lf 15302492357) (lf 129757943038128) (lf 6375596055)) (node (lf 56628540203047) (lf 9003002018649834406084) (lf 8523849793) (lf 56628540203047)) (node (lf 16040452263) (lf 69825498701855) (lf 3277175) (lf 16040452263)))) (node (node (node (lf 1122313) (lf 106114751733905) (lf 1013431976714764448) (lf 2080894)) (node (lf 10671562903) (lf 69823350956063) (lf 59930565189677) (lf 10671562903)) (node (lf 53330676293661) (lf 1679437) (lf 1728691) (lf 53330676293661)) (node (lf 468400752277372936) (lf 6241869851) (lf 3277079) (lf 468400752277372936))) (node (node (lf 42333143932933) (lf 1499191) (lf 15772442787) (lf 42333143932933)) (node (lf 14564139161) (lf 140200686117047) (lf 16980484301) (lf 14564139161)) (node (lf 106113677861009) (lf 6510223437) (lf 17114833147) (lf 106113677861009)) (node (lf 129205167038635) (lf 53332555767837) (lf 3326251) (lf 129205167038635))) (node (node (lf 14026940553) (lf 101717107875993) (lf 4058752127208773959718) (lf 14026940553)) (node (lf 50579481247756) (lf 12953526449) (lf 17114718383) (lf 50579481247756)) (node (lf 15369314467) (lf 1728659) (lf 2089087) (lf 15369314467)) (node (lf 7449485359) (lf 139103322218709) (lf 3277149) (lf 7449485359))) (node (node (lf 14295441555) (lf 16980123821) (lf 7047258153) (lf 14295441555)) (node (lf 12819112095) (lf 5436399685) (lf 974899) (lf 12819112095)) (node (lf 127004935774371) (lf 122060287918230) (lf 211114554818624) (lf 127004935774371)) (node (lf 26941189365801) (lf 123710025195679) (lf 3244417) (lf 26941189365801)))) (node (node (node (lf 2751537157) (lf 450611) (lf 1859683) (lf 2751537157)) (node (lf 12282159251) (lf 69823216705583) (lf 59930162339885) (lf 12282159251)) (node (lf 87046200935750735069642768) (lf 7315628109) (lf 16443547861) (lf 87046200935750735069642768)) (node (lf 128105521160359) (lf 16846135515) (lf 3244315) (lf 128105521160359))) (node (node (lf 1302673) (lf 531458844581576726) (lf 59380608049250) (lf 1302673)) (node (lf 32437673631771) (lf 140200551866543) (lf 139104127393965) (lf 32437673631771)) (node (lf 7084274890716363292816) (lf 123709085556881) (lf 17114816747) (lf 7084274890716363292816)) (node (lf 1417261) (lf 68725718556749) (lf 3309887) (lf 1417261))) (node (node (lf 7674638256168252833928) (lf 549473243359494186) (lf 131407277777063) (lf 7674638256168252833928)) (node (lf 1810589) (lf 5704884293) (lf 1144045712696983726) (lf 1810589)) (node (lf 15302230184) (lf 50583441154130) (lf 140204578693311) (lf 15302230184)) (node (lf 7449600047) (lf 139103322218653) (lf 3195235) (lf 7449600047))) (node (node (lf 14228357266) (lf 138551351525548) (lf 15638241449) (lf 14228357266)) (node (lf 12819095703) (lf 5973254153) (lf 811059) (lf 12819095703)) (node (lf 127005875298467) (lf 1777753) (lf 3285391) (lf 127005875298467)) (node (lf 26941055115281) (lf 17114587355) (lf 1277980) (lf 26941055115281)))) (node (node (node (lf 2751668233) (lf 3691405331) (lf 7181492323) (lf 2751668233)) (node (lf 17593863946248) (lf 96114251527134608856825886) (lf 15906726117) (lf 17593863946248)) (node (lf 123705863954589) (lf 14027432133) (lf 7986798647) (lf 123705863954589)) (node (lf 32438613270563) (lf 1810525) (lf 3178785) (lf 32438613270563))) (node (node (lf 2214731789) (lf 105015642742935) (lf 15638241477) (lf 2214731789)) (node (lf 120407194837147) (lf 7084410014100092207262) (lf 69826438291503) (lf 120407194837147)) (node (lf 441380254091886627) (lf 1728595) (lf 16846119099) (lf 441380254091886627)) (node (lf 26391299309580) (lf 105180088500219139439820828) (lf 3195211) (lf 26391299309580))) (node (node (lf 1237139) (lf 12819325083) (lf 1071984270166999238) (lf 1237139)) (node (lf 2214846487) (lf 6778560517) (lf 130857723297968) (lf 2214846487)) (node (lf 30239724216359) (lf 14832804051) (lf 140204511576254) (lf 30239724216359)) (node (lf 16040468655) (lf 8265136760400524181660) (lf 3285391) (lf 16040468655))) (node (node (lf 30238247673875) (lf 1564735) (lf 7449960491) (lf 30238247673875)) (node (lf 1318945) (lf 468418346409820168) (lf 2007267) (lf 1318945)) (node (lf 1035927981531652258) (lf 6510288921) (lf 3162383) (lf 1035927981531652258)) (node (lf 11215908654132681342992) (lf 6510338081) (lf 1490998) (lf 11215908654132681342992))))) (node (node (node (node (lf 1335443) (lf 11879686313) (lf 123710025113761) (lf 1867876)) (node (lf 100615582834835) (lf 35738356211743) (lf 9224444023324234498218) (lf 100615582834835)) (node (lf 35736342732825) (lf 1925325) (lf 2056371) (lf 35736342732825)) (node (lf 57177826205734) (lf 123159866671256) (lf 3326223) (lf 57177826205734))) (node (node (lf 24740152582149) (lf 12550824099) (lf 15369789603) (lf 24740152582149)) (node (lf 48380659310600) (lf 140200686117051) (lf 16980484325) (lf 48380659310600)) (node (lf 106113677893777) (lf 15906611405) (lf 8523833403) (lf 106113677893777)) (node (lf 10994736881380318601250) (lf 51133398294557) (lf 3326247) (lf 10994736881380318601250))) (node (node (lf 5436088337) (lf 855784546461073558) (lf 65427854647335) (lf 5436088337)) (node (lf 1286173) (lf 12953575609) (lf 16040943791) (lf 1286173)) (node (lf 12013854883) (lf 14698586323) (lf 16980599005) (lf 12013854883)) (node (lf 1433647) (lf 139103053766869) (lf 3227987) (lf 1433647))) (node (node (lf 12013723795) (lf 16980074669) (lf 7047274597) (lf 12013723795)) (node (lf 6375858207) (lf 1630279) (lf 1007735) (lf 6375858207)) (node (lf 10847144907794660253730) (lf 14967054535) (lf 8523620417) (lf 10847144907794660253730)) (node (lf 16040583343) (lf 1576312652513886238) (lf 3187075) (lf 16040583343)))) (node (node (node (lf 22541129293829) (lf 12953460905) (lf 1013431976714698912) (lf 22541129293829)) (node (lf 12282175639) (lf 34638576148527) (lf 68726792478765) (lf 12282175639)) (node (lf 35736342700049) (lf 7315529805) (lf 1126034062429536434) (lf 35736342700049)) (node (lf 57177826205704) (lf 4501428942933745877018) (lf 3326231) (lf 57177826205704))) (node (node (lf 42334217805837) (lf 34638307581975) (lf 1053968771944571042) (lf 42334217805837)) (node (lf 7969822190145161576584) (lf 140200686117039) (lf 16980484269) (lf 7969822190145161576584)) (node (lf 123705863905425) (lf 53331750395921) (lf 16980599019) (lf 123705863905425)) (node (lf 129205167055019) (lf 68725987057741) (lf 3178801) (lf 129205167055019))) (node (node (lf 11879587985) (lf 106115288604825) (lf 4353900032388126785574) (lf 11879587985)) (node (lf 50579682598924) (lf 12953460897) (lf 140203773485287) (lf 50579682598924)) (node (lf 15369347235) (lf 14698569875) (lf 8523800639) (lf 15369347235)) (node (lf 3154468903) (lf 123709890928797) (lf 3277151) (lf 3154468903))) (node (node (lf 14295474323) (lf 16980123805) (lf 15638257893) (lf 14295474323)) (node (lf 14966595743) (lf 4765294601) (lf 1007715) (lf 14966595743)) (node (lf 100617059377319) (lf 118761350283414) (lf 3195139) (lf 100617059377319)) (node (lf 35737416622125) (lf 17114603743) (lf 3277185) (lf 35737416622125)))) (node (node (node (lf 22541666230281) (lf 483379) (lf 6913040483) (lf 22541666230281)) (node (lf 12282224791) (lf 69823216705567) (lf 68726792233005) (lf 12282224791)) (node (lf 87046201075363972919820304) (lf 6241755149) (lf 138554908639444) (lf 87046201075363972919820304)) (node (lf 8560118009301034123400) (lf 14967070931) (lf 3277083) (lf 8560118009301034123400))) (node (node (lf 1433745) (lf 531454995955236886) (lf 57181383442500) (lf 1433745)) (node (lf 32437539397651) (lf 140200551866527) (lf 9298226494919463764140) (lf 32437539397651)) (node (lf 8265006124671624773784) (lf 14027432081) (lf 17114816731) (lf 8265006124671624773784)) (node (lf 59926672416811) (lf 51132995575837) (lf 3350935) (lf 59926672416811))) (node (node (lf 1812127763) (lf 549473243359494170) (lf 128108608413863) (lf 1812127763)) (node (lf 14832345229) (lf 6778626117) (lf 16040960209) (lf 14832345229)) (node (lf 1368103) (lf 48384216547396) (lf 140203773386943) (lf 1368103)) (node (lf 4058562945784431853606) (lf 139103053717709) (lf 3228003) (lf 4058562945784431853606))) (node (node (lf 14228357272) (lf 138551351525532) (lf 128108541542568) (lf 14228357272)) (node (lf 14966579351) (lf 7046995977) (lf 679987) (lf 14966579351)) (node (lf 127005875364007) (lf 6510288981) (lf 3293443) (lf 127005875364007)) (node (lf 35737416605713) (lf 17114587295) (lf 1376296) (lf 35737416605713)))) (node (node (node (lf 92919001391241) (lf 3959840803) (lf 6913024035) (lf 92919001391241)) (node (lf 396334361072549896) (lf 96114251527134608588390430) (lf 16980484331) (lf 396334361072549896)) (node (lf 106113677910169) (lf 14832771277) (lf 1684415537855905846) (lf 106113677910169)) (node (lf 58827831877675) (lf 53332555817045) (lf 3277089) (lf 58827831877675))) (node (node (lf 3288473613) (lf 855785096552530086) (lf 15906676933) (lf 3288473613)) (node (lf 120409073885339) (lf 9371810785588751483038) (lf 1648378493627318318) (lf 120409073885339)) (node (lf 1368227) (lf 6107603027) (lf 2072701) (lf 1368227)) (node (lf 59376849494058) (lf 105181121531399715726917660) (lf 3244363) (lf 59376849494058))) (node (node (lf 1269907) (lf 9224227823600260169882) (lf 1071984270166999206) (lf 1269907)) (node (lf 4228128799) (lf 55531042021381) (lf 1071986469257216176) (lf 4228128799)) (node (lf 56628003282983) (lf 121510599237829) (lf 140203706269886) (lf 56628003282983)) (node (lf 11745452199) (lf 9298154428528259072156) (lf 3309935) (lf 11745452199))) (node (node (lf 30238650343447) (lf 35738356244535) (lf 7181459499) (lf 30238650343447)) (node (lf 18144022470681) (lf 468422744456331272) (lf 2007251) (lf 18144022470681)) (node (lf 1384489) (lf 15101272277) (lf 3211535) (lf 1384489)) (node (lf 11879702701) (lf 6510321697) (lf 1523770) (lf 11879702701))))) (node (node (node (node (lf 1327250) (lf 12953460909) (lf 123709890961617) (lf 1884262)) (node (lf 10268893331) (lf 69823350956087) (lf 1941613) (lf 10268893331)) (node (lf 53328528777241) (lf 1925339) (lf 1859795) (lf 53328528777241)) (node (lf 468400752277372936) (lf 1794139) (lf 3211543) (lf 468400752277372936))) (node (node (lf 24740957921293) (lf 12550824083) (lf 15772475619) (lf 24740957921293)) (node (lf 10805780631) (lf 106115691372719) (lf 15906676941) (lf 10805780631)) (node (lf 123705863938193) (lf 14832738445) (lf 8255266875) (lf 123705863938193)) (node (lf 129204361732267) (lf 68725718605853) (lf 3195179) (lf 129204361732267))) (node (node (lf 2951695242168969035784) (lf 106115288719529) (lf 4353927054535982596166) (lf 2951695242168969035784)) (node (lf 17594132414476) (lf 12953575601) (lf 17114718439) (lf 17594132414476)) (node (lf 12013887651) (lf 14295916691) (lf 16980484317) (lf 12013887651)) (node (lf 3288719403) (lf 139103053766813) (lf 3277139) (lf 3288719403))) (node (node (lf 12013756563) (lf 16980074653) (lf 57731273498665) (lf 12013756563)) (node (lf 3468267126628559306774) (lf 21878325319) (lf 974947) (lf 3468267126628559306774)) (node (lf 10847144912193109418018) (lf 14966907031) (lf 8389402689) (lf 10847144912193109418018)) (node (lf 8781505959783715651750) (lf 15101321435) (lf 3219847) (lf 8781505959783715651750)))) (node (node (node (lf 1140924421) (lf 11879653521) (lf 1013431976446263456) (lf 1140924421)) (node (lf 100615985488019) (lf 34638576148511) (lf 68726792429645) (lf 100615985488019)) (node (lf 53328528744465) (lf 6241755205) (lf 16980549861) (lf 53328528744465)) (node (lf 11342766217) (lf 14967087323) (lf 3162395) (lf 11342766217))) (node (node (lf 112161730035853) (lf 279253416822489110) (lf 1876069) (lf 112161730035853)) (node (lf 1269787) (lf 140200686117023) (lf 15906480301) (lf 1269787)) (node (lf 123708011454617) (lf 6510223377) (lf 16980599003) (lf 123708011454617)) (node (lf 837765199746654370) (lf 53332555702301) (lf 3309873) (lf 837765199746654370))) (node (node (lf 14027071633) (lf 101717040758936) (lf 4353927053985891008550) (lf 14027071633)) (node (lf 1319069) (lf 869299194036617376) (lf 140203773485231) (lf 1319069)) (node (lf 15369347241) (lf 1744981) (lf 4686022498755334094910) (lf 15369347241)) (node (lf 4228243495) (lf 139103322218701) (lf 3318163) (lf 4228243495))) (node (node (lf 14295474329) (lf 16979959965) (lf 128108608659625) (lf 14295474329)) (node (lf 10671579287) (lf 5436399625) (lf 1007699) (lf 10671579287)) (node (lf 127005338443943) (lf 122060287819926) (lf 3227907) (lf 127005338443943)) (node (lf 35737416622121) (lf 15101321375) (lf 1245208) (lf 35737416622121)))) (node (node (node (lf 1677860873) (lf 3959873587) (lf 7181475939) (lf 1677860873)) (node (lf 819742003801809042) (lf 69823216672815) (lf 13429720636300764741676) (lf 819742003801809042)) (node (lf 87046201075363972919787536) (lf 7315496973) (lf 8523800679) (lf 87046201075363972919787536)) (node (lf 1400875) (lf 16846151899) (lf 3293467) (lf 1400875))) (node (node (lf 11678236816) (lf 531458844581478422) (lf 59380406698052) (lf 11678236816)) (node (lf 50031738724379) (lf 140200551833775) (lf 1957999) (lf 50031738724379)) (node (lf 8265006124671490523280) (lf 15101206673) (lf 17114816699) (lf 8265006124671490523280)) (node (lf 59926403964941) (lf 68725718556701) (lf 3211591) (lf 59926403964941))) (node (node (lf 5570224147) (lf 549471593488007194) (lf 127008828350631) (lf 5570224147)) (node (lf 1302559) (lf 6778691653) (lf 16040927441) (lf 1302559)) (node (lf 30239321546787) (lf 50583239802948) (lf 140204511707358) (lf 30239321546787)) (node (lf 11879702695) (lf 139103053717661) (lf 3309933) (lf 11879702695))) (node (node (lf 1237015) (lf 138550948757660) (lf 1925227) (lf 1237015)) (node (lf 14966841503) (lf 7047159817) (lf 549504032302579762) (lf 14966841503)) (node (lf 819750800968704162) (lf 53332287332377) (lf 3326211) (lf 819750800968704162)) (node (lf 35737416572945) (lf 1144037465621479582) (lf 1409068) (lf 35737416572945)))) (node (node (node (lf 10201727113) (lf 12550856883) (lf 13060772241828668530722) (lf 10201727113)) (node (lf 48380659310614) (lf 106115691405495) (lf 15906726061) (lf 48380659310614)) (node (lf 123705863954585) (lf 15906513101) (lf 2056315) (lf 123705863954585)) (node (lf 32438747488291) (lf 68725987057755) (lf 3211559) (lf 32438747488291))) (node (node (lf 2214731785) (lf 855785096552530070) (lf 9003074085041039229124) (lf 2214731785)) (node (lf 120407194820755) (lf 1581121) (lf 1648386740300103726) (lf 120407194820755)) (node (lf 1400995) (lf 5704933395) (lf 8389501021) (lf 1400995)) (node (lf 59376849494028) (lf 123709890978005) (lf 3260747) (lf 59376849494028))) (node (node (lf 1466515) (lf 12953542829) (lf 1044962122311188646) (lf 1466515)) (node (lf 2080595991) (lf 125908377247941) (lf 130857723101360) (lf 2080595991)) (node (lf 56628540153895) (lf 14564368581) (lf 1148555359906676926) (lf 56628540153895)) (node (lf 12819226795) (lf 1826911) (lf 3342703) (lf 12819226795))) (node (node (lf 30238650327059) (lf 35738356244527) (lf 16040960235) (lf 30238650327059)) (node (lf 35736342749209) (lf 468422745127436296) (lf 2007219) (lf 35736342749209)) (node (lf 57727649128487) (lf 14564368537) (lf 3244303) (lf 57727649128487)) (node (lf 106114751783081) (lf 6510223393) (lf 1572928) (lf 106114751783081))))) (node (node (node (node (lf 37384200716293) (lf 11879686289) (lf 1013431976714764496) (lf 2064508)) (node (lf 100615985504407) (lf 69823350956079) (lf 68726792478821) (lf 100615985504407)) (node (lf 53328528777233) (lf 15705260236) (lf 1859763) (lf 53328528777233)) (node (lf 57177356419080) (lf 6376104027) (lf 3227927) (lf 57177356419080))) (node (node (lf 24740957888517) (lf 837769598262853778) (lf 15504007331) (lf 24740957888517)) (node (lf 12416393367) (lf 106115691372703) (lf 15906676909) (lf 12416393367)) (node (lf 123708011454621) (lf 1712209) (lf 8255135803) (lf 123708011454621)) (node (lf 129204227498147) (lf 68725987057749) (lf 3309867) (lf 129204227498147))) (node (node (lf 11879456905) (lf 106115288719513) (lf 4353927054535982596134) (lf 11879456905)) (node (lf 50579682598938) (lf 12953575585) (lf 16040911023) (lf 50579682598938)) (node (lf 11611218083) (lf 1794259) (lf 1139548161054703836) (lf 11611218083)) (node (lf 3288719399) (lf 123709890928845) (lf 3342675) (lf 3288719399))) (node (node (lf 10537345171) (lf 12953428125) (lf 7047274537) (lf 10537345171)) (node (lf 10805829783) (lf 1884359) (lf 974931) (lf 10805829783)) (node (lf 100616656707747) (lf 122060287918278) (lf 211114689036352) (lf 100616656707747)) (node (lf 1450033) (lf 140202833862875) (lf 3211649) (lf 1450033)))) (node (node (node (lf 1677795333) (lf 12953460881) (lf 1013430876934635680) (lf 1677795333)) (node (lf 10671546515) (lf 69823216705591) (lf 68726792429613) (lf 10671546515)) (node (lf 53330676293657) (lf 7315497029) (lf 16980549845) (lf 53330676293657)) (node (lf 101716705222823) (lf 14832853203) (lf 3195163) (lf 101716705222823))) (node (node (lf 148437157003280) (lf 531458844581576742) (lf 486445941139456068) (lf 148437157003280)) (node (lf 17044376608787) (lf 140200551866551) (lf 139104127590605) (lf 17044376608787)) (node (lf 123708011454609) (lf 15101206733) (lf 16980598971) (lf 123708011454609)) (node (lf 1053937981860438178) (lf 68725987057693) (lf 3277119) (lf 1053937981860438178))) (node (node (lf 14027202705) (lf 105565532782744) (lf 131407277777095) (lf 14027202705)) (node (lf 14832378013) (lf 1613893) (lf 140203773452463) (lf 14832378013)) (node (lf 11544101026) (lf 414379549934633028) (lf 140204578824415) (lf 11544101026)) (node (lf 7449468967) (lf 123709890863261) (lf 3342687) (lf 7449468967))) (node (node (lf 10470228114) (lf 105565599924380) (lf 15638257833) (lf 10470228114)) (node (lf 12819095707) (lf 7047012361) (lf 811091) (lf 12819095707)) (node (lf 127005875314855) (lf 122059885166742) (lf 3252619) (lf 127005875314855)) (node (lf 35737416605737) (lf 140202833862815) (lf 100066027552796) (lf 35737416605737)))) (node (node (node (lf 2751602697) (lf 3691405347) (lf 6778806307) (lf 2751602697)) (node (lf 1253401) (lf 69823216672799) (lf 13429788191944845393964) (lf 1253401)) (node (lf 106113677910173) (lf 3984911095072614285324) (lf 8523800631) (lf 106113677910173)) (node (lf 32438747504683) (lf 9224371956933029675162) (lf 3326235) (lf 32438747504683))) (node (node (lf 1187857) (lf 105015642841255) (lf 59380608049220) (lf 1187857)) (node (lf 10404368998033204142098) (lf 140200551833759) (lf 69826438324327) (lf 10404368998033204142098)) (node (lf 2886000675) (lf 123159329734800) (lf 16846250171) (lf 2886000675)) (node (lf 59926672416781) (lf 68725718491165) (lf 3342663) (lf 59926672416781))) (node (node (lf 369322658980085779) (lf 12819325099) (lf 131407143297191) (lf 369322658980085779)) (node (lf 2214846491) (lf 5704818693) (lf 130857723298000) (lf 2214846491)) (node (lf 56627600613411) (lf 50583441154116) (lf 140204511707326) (lf 56627600613411)) (node (lf 12819243183) (lf 139103053652125) (lf 3211631) (lf 12819243183))) (node (node (lf 17044108140563) (lf 138551351410844) (lf 7315742763) (lf 17044108140563)) (node (lf 8191210140627843104918) (lf 396360752371892232) (lf 2056437) (lf 8191210140627843104918)) (node (lf 1035923583082487970) (lf 5973385241) (lf 3350935) (lf 1035923583082487970)) (node (lf 11215841098488869093392) (lf 1843297) (lf 102266795671606) (lf 11215841098488869093392)))) (node (node (node (lf 11275468937) (lf 12282388643) (lf 15504023779) (lf 11275468937)) (node (lf 48380189523976) (lf 106115691405487) (lf 139104127639781) (lf 48380189523976)) (node (lf 123708011454623) (lf 14832738501) (lf 8523849851) (lf 123708011454623)) (node (lf 58827831894059) (lf 53332555816989) (lf 3227943) (lf 58827831894059))) (node (node (lf 3288473609) (lf 828762948696850582) (lf 1892455) (lf 3288473609)) (node (lf 120409073901723) (lf 4362592289) (lf 16040943847) (lf 120409073901723)) (node (lf 1466531) (lf 1522266157712302098) (lf 68727664902236) (lf 1466531)) (node (lf 1417387) (lf 139103322218715) (lf 3293515) (lf 1417387))) (node (node (lf 1728659) (lf 12953542813) (lf 1071983720075411622) (lf 1728659)) (node (lf 4228112407) (lf 14228750533) (lf 130857454665904) (lf 4228112407)) (node (lf 56628540137507) (lf 16443449557) (lf 8523849825) (lf 56628540137507)) (node (lf 12819226791) (lf 69825498701915) (lf 3252619) (lf 12819226791))) (node (node (lf 1252017190694215698) (lf 69823350956091) (lf 16846266603) (lf 1252017190694215698)) (node (lf 53328528793625) (lf 181426532859980) (lf 2056419) (lf 53328528793625)) (node (lf 57727112241161) (lf 15101272217) (lf 3260687) (lf 57727112241161)) (node (lf 11879702697) (lf 3579091739248066953248) (lf 1736788) (lf 11879702697))))))
set_option maxRecDepth 524288 in
private def p2486424 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa3414585728eab13ec21e43df816a0f7a3a9c4b509ad1d4619e8352839f071c0fc41c9839e07240c1474f81b2027a3a6c1c90b7110be20a842e8d33085434c473b842a01ec39d474b898214c42aa47498b76105c2b745a58b4a15ea2d6c42702e2116a16dc2db0d6507e601785ad03f1125624a85d585fe17522dec58f016d0ee62de83b88e8f0aa411e474581ba094a3a1c41708611d061a3850a8e7f00540514669845e19a4118473d87d6102a39dc28d04611ce60b281828e6f143425185468e6b07c40c54733865e102a398c0130202028a397c4a9060d1cb614b82950af517261878356877715c42e483ba8e5715ac2ce438b867602d41d1838707151ca607e80e101390e1e19d838706a10f7e19d839b07be0e2a323c33d0c8e0202393c57902251c9616a86608e47167c0b2472184da17c238fc41508611c7619d839b06a1008601080508e3711a40c54719850e0a242b9471788261194218471580ea027a389c3750d791c4609d8174865b0b542194329865a0ca41f0470f8826112a386c4690d691c2e28686028e1309ac2f8441b84d217d21f0c3df07c218d2086c013021a028a09cc199083604e2383c1f1004a06f2382c33d06a1000600087038b4e0682368c28f0a2e0854336822f0cd305643344683832e1872334c1550d99179616b83568b07160c1724045804a0cb402245e38a2e08ba2f0c335081d177e26584250905174e29c83968ba31444210850a8447089411180048b9b084411845c7842208ba2e2c46d0d0516ce29686d08aeb16cc2ba45a98b6616a22d1c5b30b45165e2d985968b1716cc2c542ff8b9a0bfa017c5cd005d00062e680008b2b17342ca441d8bbe107219fc5df067d167e2ef859e8b0f177c2c345bf8bca16fa2e1c5e50cd115ae2f2856a8b1b178c2c6451b8bc2146a20ec5d3083916fe2e8841c867f170c19f45818b8e0cfa2bec5c5067d0bfe2df82fe805f160401745738afa00ba000c573000115d62ba800087fb0de41fe465b8492196a363c3c70d8d1b461a186d08cdb085433646d788de1b5a380c413088d1bfe15482cc8ceb0fac204457f8afe00ba323c0010cea16122b5c56b0001175e02586468b2313fc22d41fb840e07ec01a456d816e00042b685908b730bfc25d85b90bca175a37ec09304791bee26484dc8df3022c1b646f78982155a37ac31b06461372379c20f066a1372378c1430a15176626284d88af300bc2bc85e30b3116be265855685330a642d7802e8aff17642bf46ef895a1372376c0c307b51bae260849d09b9196e11e823b010e196a374c16b04751b9e1c7838d06cd1b9615382a5006917be12f85ee8c8b082432242b7856a0adc01a46e380360142370c4850a7d1b7e0b684cf08b51b7627383508db7107c22c46d984160b3236bc4f902da131c22d4459898a116236ac4a90a8d192612286488b83170417f46d3842208ca368c3c3072d1b3e1d383508d9b01ec03c861c87fb028c1fe82fc8d470de4351457b8af600ba365c37d06c11b2613c82cc8d8f140427b840f0d8b0c641b046c382de08ea360c091047d16ee2dd82fe8d7f0b541a946bd87520d4235dc5010d73022c1b546b786ea043c04e46b585aa1ace21984ef06a51ac61d483730d511abe29486088d5b0dd435146ab865e103a354c2d506ad1a9e045823c8d4b0c6427046a3820a1a7a350c3770d3f0064051469d8416138234dc167047516f62e4857185fe15c42de469982b20a2c11746978a1a13fc21086150a8d1a5629f84eb086118a608e86288d27022c11f469188ca1a3e0ae81828d1b057423381868d1704a4104824b059916be2bf85d90b5d1a26075804b00691a1e1f585548d0b02241b446838a52107c265849f08b6155c241816902da0a8c0a681ac8d0313043404625880e103c07586248d03126c26b467f87ca0d1c1b3467d810e00d20ffc1ff006919ee262864a8ca714a43294679841e080401a467789da0d4233ac5e50ad504d607780c0826704cc01881348ce7148c128467189d610ca337c4c903fe137a336c517051e08c2335c1df032519a62dc82fe8ccf14a42ac42b385620acc01a42a187d6156214fc29f054106e62b28606834706e40de847703451996295852d060d198e15582ad0069198620984328cbf04ec0c9465d853a08f232dc16b0069196603685f08caf107c21e432186420c7c2a346558a52151a328c4a30ca1194e26285568ca314a428685468c9f09ec160464d82ce087c11f464b8552155a150c2a1006919260b582a50481191e0eb80e9006919160fe80348c870fac1b44641876a14fa31fc5850b1f17942c745a58bca169231ec24b0bf918ee10584d88c7314a42aa45a18bb2168231bc4290a1518d601782ff0af617942dc463386820daa318c52f0a1503b620f846d08b501860768061012918be1a083688c5b0d041b3462b89a6102a314c12b006916de10886228b0716dc2bbc02f0aee160a07bc0ad01ed189e08f8625825e00d2311c51902ba08ba310c33508150d2e1a5850a8c3f032c0638027016602c430ec001005e15ac2f2857a8adf00042b6c56f0ad9186e1e1861987a60c1a30bc2a9055e09ba30ac3bf079a0c1a309c03100660ae2308c00105fe15b42ef85ba8c1f0f242a345ab866a083426f41f7805e07dc2bc85e30b55183609281190069182e237816f0325) (q (ReplayFast.packedGroup 6 0xf241bd854b08de0d840b7881b012201ac1b4824304de0fb415d84ab03c6075c26c481b86f61f2c40d45638c020e2e2b185fd0a2e17e428a81cf0be60e2c082870887170de4302816f013a01d41c547718c02073c2f985170bf20914312c5630bf9152e10e852f0a16107c21284d58c3611561b0832105c10d7e024804f0325073e2a581cf06f620da0e7c1cf073220c441186030a960d343f785170bf2145430284550bfa11a400c835f0c020f1c1de8307097e062c34a81e7090a123c26e86f30bea061c200815306d2024c3728035034a07921afc8311046180c22a8834839f152c0e7835f039e208c30184550bfa145430285170bf211a400c883709fa13e4272818b030e10c40f38153090a20ec3b8845f098e13543124771889e1bcc372824300ea0d943b88098907713f427c845b09c2131c19a86e5006a20e60498242906f208c30184551062180441ac3790219073e41186030a9611541a687ef08d220c4412837106f61804086c46900321394086809f0146062c0c3875d01b2073a1cac3950a1520c641186030a960d343f784550bfa181c41884690a1e20941bd826b0c0220be35185f08eab109429b8754904b13943da48238a9614542718605105e208c1cc846b0a7e157c2428601078e0ef418380191049208e2a585170bf2145430284550bfa025c00c88350c020dec41180f9024e04bc04c806f00ea088431386e502e6090a41ac55f105d1fa63f48004906703e4051482f8a960d34303882f10630f2440886a30c0120be28a86050a961ec439b882d85ba199240fc153030d02ee1e083470175152e2ff854b103e181a415c6dd10530ea4384454b8a2e11542fe84e309d2152c00c83770d42027c36e80d907420ed42f8863f04a605d231fc053016e18fc040482788d61264412c4bf0f5213640a981e70301208e2358409081e0fb41f2832f060e126425f867909b120860b8800488ab158422a860690371dbc40bc3210d8e18c6066806e88ab205c2b182bd02f6145c28a8549012e1804302824f0bf2206c40f85ff0fde143c1b088210442024436083690c6608f40b9845507da18c415d48218a1e0014037821f084e142c295852d060e0b741368150903f139c40f82cf06ee0d4a40fc81f0f06180a40fc515103b1ec4302481b8a2a18142b1860109ce0dc41bd85ff0f06180c40cc353059e1ec240bc8130c0e0e641e485ff102b0ddc36e48138ac61802408c5ff0be20f5430347b38f6605920bac25f0bf505060a08174901f09842fd480d820a028a405c50106dd178e10a85e29013079c0c54235846a13a411647238e461c622f1c28f0bc5201e2b5859d02c90c7626f831d09b12016173836e8fff0e9c3ff4803874e0d5a2edc02f0bb51bde29886f69003118426c47ff891e1ff6290853e8b1315fc2c480808ff7091c11e457987d60dfc20441118af204423fcc27904f6156429a85fa8ee7145c3b947558352127425f8482817702ec2e945058a0a1d523fbc6af0a1e149e1e18546871709143c541078a4e0e2a022c10700890f7e29383de8273086c09c47b189461ec22efc5310bbd1fd60a081768fe70ed41a847f185b210ca3f7c3410bfd1fb6209846308611d9e1b8837906e617b43b385fe8fd708f404880048fd301ac2f847e18fc217d23f3c29d043a08ea3c5c6c10f1608fa3f2c41b0c0d1f8e36087e1828e001237ec6e50dfa00d23efc50906cd1f76213816908b51c3e231870e8fb70d24048836e8fb30b4c16c861088b3116426283630aa91f5e1e083968d37087c34d47d5842613d23d2c2ab0f49023611086e5006a023411e45938afe164c31a80b70a4a094a3e9c00f0145067e2dd819f0ae51f461f385330ab11f3e21284bf08bd1f3615383f4803f007c05546c184421b023e5c14900091f2639b839906a11dbe1a0837b0a1e0f243b747c78426148412947c5893e12bc18347c38952126c18347c180320de405147418a661d023a4c4150e911efe125820903fa1b9401a87bd810e09023ddc08b0f730df431947b7899e0aac2ab47b586c20b3c21947b38b3e15ca307c50f0c1d1ec623587af883e1eb6286843c8f57131434341178246045a3d4c4bf084a116a08bc11700691b6e23586da8f4f13142aa80f50aad1e9626485568f47080c26c47a181f20b3230ec15902aa18723cfc3cb024e0d84207831905c11e7610284a7087a138418c82de8f3708cc225807505c60daa3ccc3eb06ce0db42808349012a03c42ac479783be05d210bc21704651e5608180a28f270dc435a466185aa118c3304289850e0a2431a479180b202523c7c2df08791e36212850a8f17087c002478989de10d23c3c4e109ae076426844f389e6139c334478388d20b543c1478586820d823c1c3770d651e0616a835509de10ca3bfc32105bd1df60a5826e8ef7052c00247798d5e1cda0f0c1df03c2155a0ffc20d03fd1dde1bb8775820602723b9c211050a08c232ec21d0cb91dc607c84088edf0b841b046ab878e1aaa3b6c14302e91dae1de83e7081119f612386e5047608f40b9867c8ed3122438f4767811618ca3b2c21f0442001210bc217043215aa377c4c907d6189c2064207840e0ccc377476386e60d5c38e876185a218d23afc0190d191d7624784308eb7094c029825104a611dc05b85970b811d6605880fb018d1d5e1ba86ce8517) (ReplayFast.packedGroup 6 0x181428c85f910760914154869b045a154628187ea845b018c01080950c0a14642fc824510760aa410588370dfe11c43258559009a138426083f1094a0c1a035c06b0009043630285190bf20aa4294850f0c9615641f887c30982186432a4095804220ec03184e509c613a430080950c0e15442fc85c50c06043427c84f7041611bc26285d9063a155c2aa845b090a09e415183f102a617ec1838475093a17d41168251086a14fc03c8199073a1f62086c0630aa2082c23784c5063a043423784c504160c741a085570aaa0a8c1f88307084a1ea4285816900ba089a2e2c06308da14442e285310a661e7c18384a50cad1716031846d041613142ec831d0aaa12641f883068aa3018c0b782a9048a08ec281867a812b018c294820b08de13142ec80950aa90196294850f04d60d042e2841f0e26142c183826107e216cc2ac80ef00c90e2e122876504750a9629885d0841b0fcc1b4410d8a6214cc18340218bfa18042b286010c0e20ec294810d0c0a0d342fe850f0fde14642fc883706f20b9c031820d021e025c0518009013a01d41b783dd07e21f0c32a839910220f541ff80cb02660c9c010410d9076181c294806308de13143d3855503fe136404ac3f10f85018e2f9838b021a0a9441d80630732138c04a82a90cc617e428c86050a7e121426286f2812b0e643e883eb0542156c2988307078e0c6c2ff86dd06e21bba031c38b021a20ec03180950556180c313867506f6210204ac10d10760e2c3e880630c060fac150855b0a620c1c420850107d60dec3638823099e189a031c38b021a20ec2738063012a14c429983070ed6154415586630c4e0cc4205840d07320dc41a8476b8716043441d80950a021dac1f5882306e20b9c00c871506dd1dae086883b07d61cf6262855a812b018c27184e9054209e415482a30556198c2fc85fb0c4e146430283eb0aaa094c26580ad0a260fac39e8331060e0d1c1cb4063812e17fc28887ef06f6018c2988533060e1e7c1e3878480c70dec1f5836905420aa415682ab012a189c03186750ed617441e3830690ab1d94121485389ce1fca152c10d054a20ea363c37b0d8d0a9615280970c0e180c2f0884081830f24287834106f62092032c06501811b3e28683cd0d9d21461a0884f8eca142a152c1cf0c120a94303484d87321ff2425c34900091e7e16e83068e2714441e986cf895e1952086c38b09ce180408687570e26110e38486068847139c1fec82b0d9e181a086c60107160af400c83791096181c08686010bfe00641bc81cf0c12144421184ff0a6214cc18384a505ba10f4230846b0c0a1e7c22182e907f9108e28881cf0c120e2c3008379068220342f8876d0c0a14642fc806b0eca0014211850a8edb1e9420f84c508d6142c22d864b0ed9212e135880d0be120ce1e983c30c631304183410d821a180a2f0c3eb06820dec1e4836908120164318438b8bc20ddc2f085f3071620ec27288330c06211400c8469098a062c218868703ce12142988533108e1372419c371108a107c262846b0fde116c34383eb06d214d42ad81df047203c415c482780b201ba2f0c5f30bc2180c3c188328bc317f42f9838b107620cc36e8399104e006435085e1013e03e42fa8075094e212c30282e70a3217e41f5862106de140441b484b898a11ac36d84d705c60c9c17e48278be6006423386a10c0a03e4262882707d61a1c20588498a66211e1978306906717f42f9838b107617fc00c87950be20fac1bd83cb10661022422c5ff05ce210e3f783eb06f60d9a420c7830bfd0a9642085ff06ee21042ff85290549210629484e309d2183c3e287d107ce16cc13c80ad04b2094c2fd42a5854a1b7241fc5650bf9110e233844305f50e2e2f985fd0716180241ec55709ba07ec30b483b839e18223e4c4e70d5e1f2241bc2b70ab2155c1f98835899200d2411c2e706cd205e06f80a08fc3121432a479f88ce0bf4221c443030d17860f7818a8ac7131422d4513873220521c5c10f0f810aee03a8632854b0e6439b41cf8a2a145c0e785f30c0a17e40b782bb09fa208c360823b0716205c2fe82a50dca189c3cf86070f96144c28b85f90a2a18140b786c10fc2138c1bd85110c06123c29f83990bc10e2e300838b0ac520c62af86069047073c2f985170bf209142fe881790361e7e15d84e70a1e14342ff87710c050aee28b85f90a2a18140e785f302de139c40b86c10f96180c15d877186ee1afa15dc5170bf2145430281cf0be605bc40b80970ee21b043e585ff0fde0dec15d85fd0f3e01ba15dc2bb1037158430348178576181c0e785f30a2e17e412285610bf91dc615d85638c0e152e2af86008577145c2fc85150c0a073c2f9816f09ce0aec1bb854b0576073c2f985150c0a145c2fc856306ee139c27184e9048a17f43b885fb04fe1b741cc825306a61afc05682cf0c0611b43d787c507ca0d1c29683968ee3073c2f985170bf20aec28a860506ee139c10e852f06a61afc167860308da107c3d7850b068e1f122b1c2bb0a2e17e428a8605039e17cc0b784e70c020dd43b8854b8d821f2c35f86028577145c2fc85150c0a073c2f9816f012e17fc3f7856306f60f241b082bb0d82001410f84270a1614ac2968817060d0aee2ff856306f60f242a485150a2e1fbc2fc8605039e17cc04b82450576140c39b84548577))) (q (q (ReplayFast.packedGroup 6 0x29e02582c3004217b40538184841b14c42d74185809600842f687ef0bfe0af431e85f3008e18241b483f107e606143018469008e182402584c50cf2155c27b85310c3220920c2c04b004217b402386090fde0da41f5860107e6019430381690cf2138c29f848508d61762023c0650c0e00842f6804706fe152a023c04b004217b428b85f9048e022c289845901561b9402380490eca08fc0b8800506921ae422b845309bd019601085ed030a019410685790c02180c1b9851a841b14a42ff87ef0a1e0df426a84250a160df4287852900d2115400285450419019603280210bda06142bc86010736012a032c04b030a14a428685ff0fde01943b6439b86e620aa0c2c0210bda012c273860904d20e6c2fa8603030a0dc41be86bf0bfd061602580210bda145c2fc8247009e17ec045851309ca13a422c80ab04f21b94004801b0eca17cc11f815308d210c433981b30309144e09486e508b10e6e02580210bda182428b85f907360d3425187b108d61d9416f867d0666083c270439b8a1a107c04585ff0fde144c1be852d08b20da41cd87cc8abb14cc1f8855c8ceb1d9400281710475196e034800488b3091c224c76504790306094811b0069013e045865c80970084060804b0bda17e428c8605009e0df42ff867509f213dc32d844908b119d601085ed009617e4027837f0c020df42ff85190c0a17f406084c50352196c30185650c0e1f0c32a8399069d196e01085ed009617e4027837f0c02146430280c1083e11ac41f84590a52181a027c04b0bf2146430280210bda0304027860107d6131434381a90ab6140429a853106d2184c1838089065e00d420381d70de915e61f586390996133c31486150af1013e027864b907e181a31fc46f0f4518de2fa84ad093a0c1a313c4a50bc3126418341a98a660fc42aa404f809617e428c8605018214a40d484f90a1a143c2ff84c50f4e15541f887c30892116c26b84d903c2013c01a44498892180a0d4c0c10a520fdc02585f90a32181426286530aaa0fc43e186550732178430181a9069e17fa30cc6f5060d06a629486550682186c21285df0352142c0ee814504ae06b22f0c46b0f62135c26c8321009e0cda2e2c1230be11356294834109a906a629484cb0942177c0d485570aaa069407a82b88b2319642ff451b85aa139c1a9450985e2062a0d4c1a90bbd08360a285de8097030401085ed0bfa146c0458591004217b4124808b02d61424106804b0036181c055812b0b431594300450982ce00842f6837106fa0dfc2ff8601004217b427381d90d7a17c2025c0210bda05ac10682490116006c055804b009a168417386b906da14241a3823d0aa611b63e184dc841b022c23680350a1208322d0c08b02de1646124878a8a3717f401085ed0182146c2c88601011616822c8c1b9004217b404585f30b2218042d0c3eb06fe0b9c1b645918a5218142a485910c06119438b8485012a00842f685ff0fde0df428787f7104a01a41e98765000a18dc1834591804217b42c885ff0a920dcc3e4459185ce1eea28dc0210bda022c2f985fd0182146c30385650c020fac1bf83690a020d1c1508555056a0adc2658629060e0cc4206451b8a5208a42a4843f0a36168427184e9098a194c41b855504f20abc1f885fb0f8609440ca85df060e081c19985f509ae07bc0cb819908c21ce22a8c04f09b1144e3f7884e893f177c183445d82e21172224c461089111b615b865a88930b54211c4e50865030606086090a2e17e21a7c4e705aa0dcc1a740c18042030430485ed0a2a0ff6124860502de022c3c540c18c1217f42f9810d0182206a0ecc0670009030630481d90c0603042ff809589ca0252060c4690181076601085ed06fe1454302841f0736128c3d8846b05be0f3419784e1081e101c26b81d90d110e6e28683c910a2073e416878482d30e9c2ff83af0cb1043630086250c110256234832c80c71d943f5402180c6180c273810d012a00840e781690c1104363b885fe80c7025430285190bf200840e7860907d60434303806302d217fc26084c906ee205442983990be21834310840b056e0cbc3e8830682d30d344224063812a181428c85f90042073c30483eb00c611c40b4422d8a620c1a0b4c55b0b560ada086c021039e182404b85e10d9e14342ff810d093e144c32a410d860e0efc3bc4095812a073c30480630bfe0434301846d083e158c031816d098a00841f58377102a0e6431c860710a617c43068687081614c44244095839e18242628021039e18240318095039e1824010806302d20d343f783eb06f60da402c8004812b11bc2c886868043008430085ff06ea025421185fc812b025430285190bf220ec01085ff0c020dd427184e90dba0ea41cd86b7045a09e415785fb04a60bb606e863e845b139c30080210bfe0dd403180950c0a14642fc856506a60b3c35b80750c0e025c17383830ee20dac3018509068e08f412187c50322141204ac601004202542ff4123878a0f5c1834095812a180c086c4e70ee102561ba84e7012a0ff42fe409586ea139c2b288190c0d008604a80211076018c30086050a3217e415482450d360434303822d0c06118c2a88063041614642fc82450dfe03e41bc82a909ca192c41b8559096a048c1ee85f1075e203404e83ff00ea0bb41208153089108b60318021012a) (ReplayFast.packedGroup 6 0x65c0cc83a30b121d7c2c785bf0a2613d220bc79506211046112800487fb0f2439b433d86de01841cb432d8926122c2e0430b8a6e174217cc4a508790bc62d58034850f0af413b4111818601ba036c2870bda044403487cb050e206c08885ed0a920af4086838100d20a14036852f000a051c13742878bda044415e8069050e0014178806d0ef90bc60888549057a043440d83c9050e14bc39b42878be604442a482bd0bda043440d83c90a1e14ec1c0860308d20bc414385fb0a46084c3678415050a01b413785010a5614b412985f103620d8418380b5059e0c2424b8436850f206c0888549057a17b40868381050d0bc60888549057a17b4086838104fe17ec143c52f050b0f2422a860f06861f0a0f0c6750c09070e2358047000904462b086070222152415e85ed021a128c0f084710bb20b7c181832f09ae070c3c341e18bda152415e810d0ac2181c08884a30be6078414285f90b6e181423580a7065e135c0e1c37f03850a160f085ed0042152415e810d0ac2181c08884a30a1a0a1c27582f10732151c280828485e313bc27585ff00420a1428081850c0a0b9c24f85a507ba15341aa835108820bc40c3428783c217b40108549057a04342b086070222128c28682870732151c280851d05090a1e0f085ed0042152415e810d0ac2181c088837f050e1ae414282e70a3a0612143c5ff0ac2181c08883390a0217340c285fb093e098c2fa81ef06aa14241a8428586fe022c25186b906d20b9c1ee846b014e1534197875283c317fc2b08607022209fc2fd82630a5e17d40c2873703de181424f83990316060c008801702ae1c642b7833d0b021c12088c5ed0042152415e810d065a04442f983fd0bf20a1440d860508de076c0a986dd03c2104427587a908b612d426381c30a9a18a419783dd060e0efc20441e18dba17b40108549057a04342ff881b065a04442f983fd0bf21dcc03a828503b6054c108860305aa18142378435090a1ea40f084f50a3a0d541cc854709f213ec22d836903860f9442341e1867213b41b483dd07ca0fb42a6830703fe12d418e41c3897e131c3148615081d04462a482bd021a17fc30185610c0e0fdc23482d50ce210dc21984f109de105420b81c30bf20a140ed877302b204442fa82630bf6094c128805301ba07820e1c6030bda00842a482bd021a17fc23485610c0e0b542198417082a13bc2788437090a19c41968605045217840e185f504c617ec13f8253050e0b8c390841509de0b542348437016a02cc1aa830b061a0be40088748850f1ae431e83491041070e16a846903de1c6c0c18017050e0b0407c83550732103c204833507ba0fb401a854d038612ec3658164850f0a1c391463d8d721aec33f87cf09f618f22f0c4690f250cb630185610c0e15242ff843f08261b6c15e810d0bc20cb236ec5ed0a920af41bf810c8db717fc2f984650e49173629185cc83eb140429b85390f3e0d820f0c4e9031607bc0fa81e089d3004427446cf8b9a0ce43da46cb8b461772363c3c1060d1afe10a85230d7e178a22cc02108b1135628c84d48b9b00843ea44558a1e115226ac46509a9013e123804e8b8f00842e641db8042171a0a0c1db0281166604980348b1b1ca41c386348af302dc2c68598874703f42bc411185aa07bc38d84910582005c06c81110c6a0e8c1aa46bf84a204dc0b146bd82a606020c4c01903111a5e27784468d17137c270849b09a1018e34d80628cf71f0c31ec3070c4b0f342a346198efe17622f0c60508c2118c30184a30bb20b7c181832f0f0d1766286847109461a5c21e45d58c9a212a2d7c4670be516961bf86f880b7016c12d458185e20d522bcc10b0af5152e1a4809106d107360e6844687f70fec3e0451b867a13d20c2c737030a1ec2289c33b067a02da188c2650be10c36186831089d3005c30e44e78aea1602170c2e10f090cae25d85b90bba0cac2bb44e587861e7a185c30b092d138e19e807e811302241b6434b844a0d2a26ac15d0e01133e0ae85e2892f175424b449f88ce1812188c311086d11760ac85b888b314843ea44498492022c326865a8847092404584488737104c232875c869f1894300420d83b61fd20f0c5a50341061618f80a682370fd41b740a785be1ec204ac1b1029d01963a2875a809714ac3c64047884e1172010c021009617b402386050a2a146430485f90552091c045823d0482140c10f855903c205dc1f9868b0069011e01085ed0096011c30480650252046c0608663099e1edc10684f70a0214cc18380a70cf2180c18e86f508c2108c16782d50d9617fa032c0650c0e00842f6839b0c0602541be837f0bfe18041d3834e812b0e6c04a80470c1200842f6804b098a06a40c282790546198c16285fb08b217cc00d846f0156197c042800488b3011c30484c50c06019430384e509c613a423482510eba10c40ca85f5090a081c24f4185830a0b321cdc0470c12012c1cd82ad014f19e4053439b812a011c304804b059a13140c2c67907e6156a054c16f0f7d025601085ed0152012c1618094814f131423581a909b20c742f04095814e012c01085ed057a18f42f98185012a180a0c2c0470c1206141cd83650db50e6e023873d0c11061602386090096061422c850107360da222cc04b008e18242ac839b87e619e20c2c20d098a11ac0d4831d060d)) (q (ReplayFast.packedGroup 6 0xb9c1b580750d6d03361f584f70f56033c15080f10d0e132401a80750e9603341a740bb8b42014427b83eb0f561a1c15084c9019e01d4078818f0176040c1da85c7006a17e401b82af0bf61484109825304a2032c3ac82c10a7e02d40e28477062a18d2067c4fb100902ee028874b0a7613dc2f880bb02460336306827f0d8e1882028c06d019e033415f86af0c0201441a6818501a71ac43014051819e040c0c782c100da033c06180cd057e1abc118813504ca08c403680cf019a0afc357874b018604d441b82bd012e04cc21a834d00a20c1c1a380d307060da2028c1e702060142132c1e700da033c06682bf0d5e08c441b82bd0186025c099843502060d341f883d900a30c6c19280510012028a09ac6550ef2126c3e1834707e20e5c2ac8259026a000c110842b0e8108c606780cd057e01b4357860101860d3415e822d046213143d381a907b21bd40ff86ad0be508c606780cd086a040c24b422d8caa1f0c0d4834707e213241cb855904b204d405e82b882470adc11840cd8246033c06180cd04e6033c061812300da1abc13287c30cf608b42608031066a20f2139c3bf0fa219542558616819b03341bb83eb0e9614cc183832f019e040c0c78273098a0a1416f85f284e7033c069827286a7032c18a853e819b048c06782a1055e030c066433d8936177a190c2a107d618e40f1874b0f56099419082b901e20b9c1b78347060d0c8613283eb0e960a8418383bf068e09641cb426589521892091c06d012e048c35783eb0f561d2c33d83bf0679048e09185f30c0e033c19083770bf217ec10a83eb0e96040c0c782650a660c1c1978353098a0b7e16f82c086a7063c31186048643048c2f985f9031e14d43d585b70c09048e30380cf06ee0fac3a582650a660c1c0918285865e1314237831d0ab6135c2eb844084cb1eac091c7f307d60b9c19c836f01a701d43ba40cf8be2063c142806d0d5e0994190843506a60e643008123106e043c06780d30e96028c16083dd0012079c1ff832700a10d4e19082850caa18043e186b703520d1c1f88075098a2012190c5f1050a0fac31c83d106421952132c06d050a1abc15e85f1089a0f5c24e83c504ca151415e8352893b01b435782bd04ca19541eb849b060e06a41a383f1072e13242ac80b9057111361e8865504ca0f5c24d844d060e04641f387d10c72078c15c44558422084c2fb444d87a219541eb849b060e0f9c315863883a7065c0e94353860e13043a5855701ea184c15c81d7066e137219ec2e7068e0fc419e43218992134c306840a81d303a415c42858c0e0d4c05d422d860e0adc2988230817717c42d080bb050a0ddc00c84c501460fac3d581a901f20c8411640bb889a043c30080bb0be111360c7837708a90a162f883eb017613143d581a909fe14c42f9830708de1b7c306832081770b9c0c782bd07d6127407c8321017617e42e3828500ea202c22640bb87d614d405d86310d0d127617380970f320dc424bc18f08ab17e430280210422028c00a800f021511361f5844c850b1594300828505dd113e183849d0be90d4e2b286010be20fac22782b506a60ada227c28505410d4e306862104fe0f04183853106a5113634384c103c60ae430680ef06420c1c1a387d688830c8c205443586ea18021a9c55509820c1c190c3cf0e650bbe15082bf8b42181a0c7c18f050701b43044281864212bc3d7418f80da0d4c357827905020afc0c7428186ea093a0c7c06d06a61abc13c82bd050217e441b855907e2155c260830706661f0c04b809d00ea1d940c74281886a09e403683530d5e008414082830146027438e822b0ff2155c1f883f3096a130426284c9060e181401a8309006e18d420c82ee886b09e403683530d5e093e1508600831f08f4121824f0322063c270435386a6181a1ebc4a907ae195220bc33b06a10ff60ab813887b70ea4063435380da0d4c30443bb85aa1e243b843538b420d8429a83530bf50ece22782e6850b14c429985f1050a0c1a177c44d05de111a1d1c307061218d21b0c27905410a161f5832f079e0a121a9c5330a620c1c13d85f904f20fac2ad84c9098a09cc03a859904fe0d3e3bb85f085bf079c0f784dd051312b42fa42858ab6102c264860c84ff18341e7862084e70fac2808804846315642ab83ef1069086e10d81990ce5081e3a4843282630c8c1ed410b845e08c40b0815f0d9903f601d80ca819b0af4139406d902603f440d850f07920dec03681cf0e6d01b640d80fd06820f24287837b06c2042c2fd852304fe01b40108097057a1dbc18c84070d560f741f680cd0262153413784b5040d042e409810b103614bc1fe80fc8217206c29780fd10260dec14240fd80da206c15e85ff069e0ddc07e85f3021617ec13f85230426094c12882890bea09b42f881030162028c1608015038a07da144c5fb07ee17fc1bb853b0362066c13780c30512180c2ec82cf06a60d5c16f833b06120eea144c37705aa1dc41ab84ef067610d424883ba821703f42f9881b057a0d3c2ff806d0a5e098c13285f50be2042c301850d0c31042e081837700420b543ca80150ee20d5c35984ed09de0cec1d98463086a122414482c103d61d342c6854c81fb01b42ff83770042206c00c8783082e17ec13f85230426028c08180fd021617c41288253013e09b402985f50336) (ReplayFast.packedGroup 6 0x13b22fbc3bf0bc30f3418345df823e0fb420645db806e042a2ecc409063610322d6c0b3016a18422b0c3eb06cd150e0fd84dc8a83047c09780348a5f070c39b44f1866a103222bc033066d109e0ff84de830b070c0c2439586420f5c24c85370906115c001813d00090b7e01884f0854304bc08f8560839f02cc06341c587ae0b7a070c0e10a99070e0a782a10bf9053e0e286af0a5a14ac297851d04d609a418383090bf617fc2fa85f10426053c2fc828f04a602cc1ca414f838a09ac2f885ff04d214ac296814f02f60c1c00185430a8214a4280850309fe143421381cf0bda1a8435680f9065e070c2058363081d073e123844d006204a4198837307520d5c16781cf08790cc6198837f081d109e29685290a02140c2d6824705ce109a2dfc32f081516b60e2826b0be217fc0a782bd0a7617b423386a100321ab42b480fb0202061c2f5815b0afd109e35382a702350e8e1f6840a83c30cbc207414f83c217ca001c003029d07860f08664872b094c128821b016202d40cb819b0746184401282d704e507862a084ff08e2082c35287ac81071fec04181e0839f1a4c213811a838b1abc03685fd0a1a14ac296879f09fe1cbc21e8471039e025c1358269038a053a0e7c5ed0a1a150c1be81ce87270e4c1ca45ab87d60dfc1b345a5823e00d22d0c2ad07de156a2c7c32f078e101a2c6c3350cc51606204804d080d158e1f5874a81d7101c20780eb025e158601a8679084a137a085c519021512b614786be81e30c0407842f184960bc21fbc12909590e0e1fb838287b30fdc1ec433787ee0cda1fac3f707e9103620686008817102c300440988121802203c4070c01103e2078600825704ac300412f825e180208cc1190c01047608e8600823f047c30043e587ca18021e0c3c10c010efe1df8600877b0ef4300412d825a18021bdc37b0c010dfe1bf8600880b101430043318662180219ac3350c01100e20186008803100430043ed87da18021f7c3ef0c010fa61f4860087cf0f9c30043eb87d61802197c32f0c010f1e1e38600879f0f3c30043cd879a18021e5c3cb0c010496092860087030e0430043c987921802093c1270c0112fe37a86c485e312fc178454f876a1aa2293c215045e09440a9819503c9089610a822483ab075438841ab835600d2289c7a500691426177832108e513c6043801e89db0d242aa44eb8a560c941eb848289a3143c2a344cb878a082c24d83d709b1099610d8264898f028c04f81010d99058e2f1866d02c601e439544c58a1e14b429344bf84e2006c372423184f208c225ec5b7051e203a256c2090dc5127e1a0850a82371ae4045837f0235127626482ab0ab5125e1da843f8cee14fa143c43f050d09c6138860488e7158c302433d867a1812140c2810c0911be21f868a8387070c302446b8fba18120c2c1850c09119e21f849e814f029c302404b80961812054c0a90c0903b6076860488bf18fc302445b8cae1812023c0470c09083621f820c88af1d5430244538f9e1812228c7a90c09113633e8604888316b430244358dae18120b9c1730c0905b60b686048857115c302442788a618120b8c1710c0910962638604883f11443024417899618121ebc4bf0c090f46213860482df05bc30243c588de18121d0c43f08e505de21f817682f310fc0bc436188be18121a7c45b0c090d262628604864b10943024321883e181217cc43f09a10b9e21f82e685e3182c30242ef88d6181216fc49909ad0afe105847109c10ae61d08416854301b4357428783c6134201ec03d05f90a16109825484ff01ec07d809c84e70034003410d868e0d9c33f83f1021909c63b286c2810b0d24042836a84cb148c1298673016202cc341407f846608bc06f807e824709742fd40a5814a048a118c15303b508b60f780190e3507762ab81dd0905089629084f48313119c0c4420382b6061a0e2c00300dd06e612b81dd0359063e234875c826b03842e340db81b6205a099c5db0979048e0738790821f1294270405b844a016a066c5f3019a043c02885ff0a5209b42f881030a1e12ac10186550c1e0e6430d86010dd61d2c19383dd06f20ffa087c607021e17ca078c79f05f1033606680f10be6048c02885ff0a1e14a42a486170ca6155c41981348247181c087c0510b42043c09182e681e317cc07880cd0be217e402885ff057a04cc0c782110042040c230847108de180c302841306f21fc405181a988660054175810b013a08ac387418f8a1e14a411683c30c361f0c260874b09b20fcc0ff413380a217fc2878529057a0c843004123898a0fac0d4874b050a0c1a087c8430bfd03c614380cd80a217fc066850f07aa1f8402885ff01e2180c29483d50a1e151c3e1810f035103c602885ff07aa1942066c5f50be6181c09180cd0a6614c418385650c0203c4197866f0c1a102c1f7854f05e1048e02885ff07961682066c0cd057a09c415782ee819b033402885ff0a1e030c29d8811093903360dc80510bf2180406681230bf609ec2e341238bf2014430080cd0b8e14d41b08600821f13143f6860481e311bc23886050c06033e24787ec819b17fc03a87ef06f6190a028c06d00a2182205dc70b0c0d014602880bb019a063c30386010a1a043c30180cf098a06a43e182c103ce136423787830be5033e02880cd0c0213ec1a680970706)))) (q (q (ReplayFast.packedGroup 6 0x142a1a2c3e508110c56238878e86271294300430f87d6156a133c4a70be9093e1f5824e8347143c1e98654822b15fc2cd811482ff14bc40e84e5030904c6206840f0bbe0f9433c825f02621382070c0e1065105f628f848f0a7d03861af826702ba0d14304806d0bfa05f40aa815902fe17ec12e85fb0c12147c03685fd01c20c3c0d185fe861f0c8428882058a720812111c2a109c2102c1f4867883471904097c25f0be103862fd86090a3e0e14216851708c21214196848b092616a42dd85b90b8610740d182230a2217fc097857500461cb431a80e10b8d088e29c830106421e3c102c223093d05fe1a28609051e08541bc835f0a3e099c1c2815d085a145c0bf817d08c205540ac866d062619cc1298053040a14fc23b84950c0a0c3c18a8006840b147c03685fd0bea129c10284d9096a15341ee80ad084a15041908385073210241c3847b0b9a0ce41cb84f706f61e721c3c0dd00a6147c0d083870b4e0edc2ca80b6862719b414782150a3e0e1428b867304a6066c06e8387092606f4189853e870f16e42b8854d0b960f8a1bcc3450c12157c1afc267060a0c040ae8321085a118430380bb0a5e128c30d878e84cf11840ae815300de0d14304835f0abe0d7c21683450c1201b42fe846102ba181c05d81c30a5e0a04133435f868a18240bf815d02aa05640a9835f00da17f4230862708a20c1c19784e10cf20a842ff85df07da0dc41bf840b0bda0e641e785e5098e17c21afc46102ba054c037c5110c4e116c228879e80bb0174037426d84da17d20a5c14b0be90d160ae81530a120ca6234860283b307642f842a78a321e6a0a6c14d0be90a1e26f831d04e30cdc1af8033009205e632f8178807b010c01e4269842a0a3c33942178a2e0a5c396861d042d099e13583d88247048c2fa4265840a17d2131c3d30da9097612e85f48483098c2fa41d783ae155a11fc2670be908e61bd862c8413122424885c2839b07440e64009801217e2092c52304a6086c2d64119823204920fec551066d06d61bc85ec82df00742fc416780c20da2097c2190a35039e1d885c881af039c01a40c5893a1504205409b87a6151a042c37b0f09018e0ae8612809b079c3644047804e009410a8264803b17cc04d801d048a0aa4031401d8be6021400480470136007406b85ff02d6091430480c508e2059c097804d106214bc23783d3066d0136122812f08e2182441882cd009a11ba0b3c0d7018a17fc0b382370dca00141a2816f038614bc2e8861a82df05bc30340c58c12054c122860303fa181c135826904c217c42fa85fb0a4604e4062402b804e00aa062c2130826118c3f687f10866122418785ad04aa094c0da82790f4203120fec6090bfe05ac12282e70abe15041668239022f0dec31940d7869a05ac12280d70dfe045c03940d78c1207f4303816b0abe09142a082cd0dca035c330860283fb0d341358072825f04bc2d282cc805700ac2d6408d8e4a180a00ec5f30136011c004801d011a0e2a097c12f05990236303824504f21b94154829d006e18242fd826b0be209a42fa808d0c0611c4251835f09c10236109841308c61fc4132401d8be6026c0238009011a00742fa408d819e180c04686e5055205be304855f01af11c419a84df09c211f4143408d848a033c301824100b21f2a023c0850bda011c2f98645054e091434d820903fa0234002409b810a17b4023c23f0bf900262f9816f010a17b4004823f0bfa007612287e2801317d42f983c502de02142f68021013608fc2fe82450c2a082c2fd819304e2084c004801d04f20aa401b86090d82035c3e5800506f2180c023844105c612d429186730a9a065c0cd83e106520b4c17b40d786f6035a11fc06d019a182206bc3c502de0914360876504e20b1c002823f0c1a011c1af83650819026e01083c502de17b42ff80510bfa091430a820b0bf61d940c9827104260ddc11f8009003a09e41548075006e1824291825304a2026c06b8197033615dc2e785dd097615341c383f907c5021604285f288470f9c1df840a8493168c2e0418d816a02c431a40858492022c326808505ce05bc3608004810b12dc042837d06e21124211818d01160dbc1ee80f50baa019c03685ff0c1217c42a983f108d9175604582490c9a0012236c3a902120ffc2b2832703fe11b225bc24901161752042c2490116193425b8085000912de12487650d260b9c0b7446d88da181a224c423011609241bf87650d2605ac0b78449006a03d417386f88893006c09580aa831b017c2fe411b866a103a054c2a70f79017e054824905ce1124045804f0c92063432685fb018202ac1b8837f0bfe07643b2800500c617c43a3860d00be1f6c13c82a70042084c1d48609006e046c1ee8523070a094c2a68357016212dc25c8760831b09240c6801b0dca0902178c65b0bfd02a605482f08ac3121422d42b786f60d042b0411d8256047401a42b3868a001213bc1b104ed093e1bf80e9849e15542c080e9081107ce2aa855901d30adc15981e301d107ae0f981eb0ae518660f887268c2f04b41664615848a05bc3f3411f825e047c01a80ed884a05b4076461380421b4a307c4350069183637286e90df90f2628783c90a8d182e14083c9014d002e005818a8c0b0a3c10a80010ce509be0d8826e824b049401a4601887a0c6426b44ed87ce) (q (ReplayFast.packedGroup 6 0x1904242848b092604c40f2818103ce07c426c863507ae0e1418341e580320bd41bc835082631184197810f0542079c098818106e20bcc1ab416b864205ac3c741c5859e15820cac3c1079e0c1a035c3c30a5d017609f806b00b90646304832903220a0c230817b0bfa119c0ca855f038907561c9835d0a95071619081a509b2099404a813b069d0696288845b084a0f5c2a0879f077a088c19a803507d20d7420441a183aa115c38841418282120a0cac3290c4e0d0c13384670642064428881950a160e4428886090876157c042419582f604fc04a419188c2119c3038003103a128c0bf82dd07ae07f40e2416b894a043c197845b0cf20a8418f83a282cf0fb401a40f787ca059c1cb40d584a2094c0d080b5095d031608e826509b2118418383350006181c06286090a3e0af412e85fb042605ac166823f0be2064401a80d501ee091c2f6801d048a1e0c00c81a50bfe0654339818b052207e4398837101260fb431741a588c210b42f983a1064a120c2818019030e054c41c40f7866a17e40dc80f6832317ec010842d034a07940c883a102e617e4147852682d704741328335085a150420181a501ee07942fc816b074205ca07bc11d04ca000c30380c50c12147c14782110042149c2e382530a8203dc01a41b98bf2047413283350006181c06286090a3e09742fd828f0bf200841f685270069031608e85a1018a0cbc19a80350cc612741f386f7060d031608e85a10cf2152415e80030c0e137426f848508c20c3c13c82a30bf603140dc830905121f1c2b386950712179c3b485c2837306e422740c58006181c1f3884d018906e60018607090a047415e842d07b21f1c23a85670d2a0e242f3830d0b85047625b8609037207742b1837f07d60c1c197840d080e047419184c909ba175c18741dd8bfa12dc30485ed00a217fc0dc81dd0ac60dec2c7830683bb12dc0ebc3eb0c1106e625b8609029e04942ff81a385ce0ada092c2d50006181c09285ed03460e641e0838f071a17c40dc81d70c1212dc12e85fb026a0dc41b48075011619b42fc41d7834604942f6838f029e0b9c2d541b9891e1e241aa41a3824a17b40d184b70c1214cc12741a3824a17b4096818c83330ec4246853e831b0dfc1a2414f8a6613b2092c2d50006181c1dd805106ee17f409a84aa80e7109426c4003829e04940018072829f09ac074400386fe000c074812d094d04962878003077e14bc180837b05c103a607484b70c1104660cc819b0c21000e0748609000612da06bc23b047a05cc06b4003800611843e181190416138419783070cca132c1e4846300e2180a08cc0030be6119c194800308c214bc286814f0c15000e13580030be103be14980ee820f126c275814108a502361bf84fb07da1a12001c107093614ac1e485ff000617cc265808d00e3126c18184210a1a0c52001c0c3093614ac1e4817b0836000c03841078f860c1c1e6852f0c06041c09681e106e20e0435a85fe820f0f34297860304c217ec109841b04d617c418480e90c1217b43b481190bfe0ddc16d8107024a170c1478291052617e42bd87310039046613085fb04d617c41e6841b065e0c2415e811906e2078441382cb0c6613841d984dc823317b408c813d82021cfa08cc52f0c06084c3b480e90c12148c29d80ef0526148c07782910afe17ac2b440ef84a2094c0cb818c81d303bc07483e70f8503a608c80e9018a163433341198a8a03be074852901de0cd4331866707de144a077c0e9027a03bc2a084230bc20fac06240ef84021bea074c52901de068c08c83cd08920cbc0f080e9097606e43448349023a13842f683a102f603342fe4119823204f418341b98992075c26e40e981de14a4074411981de14a408c41a381de14a43e1811987ce0efc07440ef87d604f42948119065e0cd420286670aaa134c2648655006a13ec0778397060d046629485590bfa06e409e811900a217b4095840b0846178208cc13d0232068c2ff4119837200cc09e84a903a60c1c211811904de17fc12c85b2837304f42fb852903e6102a09ec52909821554294849b09820fbc0ee868109ba07fc09e833d090610841d0413d87de130424d81dd0a5206c42ab813d037107761f7849b0a52100419a8655006a13e40ee44c7827a06b225dc4a9079a13740f081d70d1112de03685fc896719e430b446f8a420944129853f032e02d4058846e896305ec0a844af85fe169a0bac1750be112ae11f85f0894f0efc1a2406780ce17c2250c3cb0be1125613685f0824f049c2f8445788ae136a244c3e5081511ee1eb863a821f0cbc087443586f60ef41f282e10812150431682e70869115610885ef08a911be2bb832c8777123c1dd41a38a921fdc0d1830688db1f040664193874e10fa0bcc1790325117e109802109ea11ec14241a78852069c24144498a1a12bc1e686548363150c2fa40038362000a219c45f0be906e60d881b8883b1e742fa43f98ef617d20fdc1fb0be906960d285f4805b06c401641a7834e17d21f1c4a10be90f660d884b2835f06c40d741ad836206b21c5c4b10be905460d8815084eb06c413a41d3895617d20e0c1c10be906fe0df85f48027004c39a41c9839207a40ad81cd03a503de03a80f6826b0ed41ab40e381c604d20a3c1470be90e1e1bd83eb06d10de619d84e30b1617021afc2b30442) (ReplayFast.packedGroup 6 0xdfc1228088845b075c12f422383ce120a0efc20f059904a60f2825881af0b34281812901ad048609680f500be022c3b2869305be007c11186a703be19e419a80ab03e6048426e830304d60bba111c12d01ea0b7c33c84b30156048437a83a1083e1a4a103c1210599078e07a84d8835b0f14228402d8c2e050c016829f066a0fda0cac22304b104960eb8238820f075c13140f5820e000c30381250c4e180c191830708fa11fc24283990d2a118c23480f50be5041e00181250c4e18dc1cc8106824b06b425b8195024a180a0d6c391071a000c3038485035a17e412f81d5109a17ea0d6c0030c0e0ef42ff838f07220e34242839904be09e42e3807506d20dc421f41958006181c24283990c4e0e341c887fd0bf614fc28f81f504bd06162ff817f092d04961de81250bfd05fe1bb85ec82e3078c13581790036051611b822d0069041e303817d0c0503d61e2826304b2100407a842681a30c1c1c78368819b07b412740ab825a000c3728335081a0e3406886ed06b20e043b286b90d2601a417381710009012e0f9825e809307240e28306801300240f286af04b208dc33c822d006a06540f981f504c6106c16182c702fe0f140c280490a1e0d0418380cd028a012a024c19501760c1c24d810709ba0d8c1b280490156180c2ff85f30f0617b20cac4a9066613720c2c0090d5e0794110826282ff002435781e504b208dc33c826309b20c7424d8221060d01ce1008072808f0f443784045802e07c402240098176061428780030042180c130841b0e1217ec109817f08c20ca42f980090996186c0ca852d0a8e12141c2828f0a4609a412980470436066c0cb80ad016602c40de87d90b660f742a6874d06560eb418b4195899609842fd828f0416084c291841b0e12008400187c3060e136418484b504d2094c023821b0a9a066c0cb80b3016a16b41f087d904e505fe05d8603083605fc258800882ff09842fd821308361c24001800d851e148c134825304361da40cb80b3016202d43ec8437092206cc10381ad001a011205dc003038605fc25182ef032a0f5c05d4209878a1a720c2c5ff030a180c00186b10e1106b62bd8635041210ba0a2c14503590a461a0837b03ae0da2144c2ef01750a0e0b087268503075412c40f386d603cc136427d86ee00643a786a084ef07b412c40c3818609da137c0c304dd00b6061802c84eb0f3c2f840d181a217c2136c54907e909ae2a482f884c71554304425f8ab2182212cc5570c11093e2ad8608848b0fbc304423f882e182211ec4cd0c1108ee1588608846f0ab4304422d85561822111c2b50c1108861f8860883fb0fcc30441f5854618220f9c2a90c1107b6264860883cf130430441e5869218220eec5530c1107561578608839314cc30441c58a6218220d8c5350c11068e11081d48343149422f40d9842a03620cac50d0501053e29c834a8207143c13140ef86ee1792074c51103e902a612380a8819b126c2754051857a040c07480510bfe040c0a783d500da1824328806d0c12040c07780cd045a180a0a7c06d0c1220bc06641038c0e1594303810300da182402885ff012e0af40ee8603029e158c3cf414f8346053a0c8c3b706a505ce0f6827d0581040e0368609019a01442ff81730be2040c2b28019013201d43f7838682e701442ff8097057a05cc28886030aca07720b9c56500a217fc1e5808482d70f9c304409381260fb41b440ef80a217fc04b85290137026c1e181d309a1026e28780ef060e0e2c04d40ef84da17c41f1806d0c120f24084846d0bd9009e0638027019500ae10980210a1e000c2f6810507fa00ac297860308ca104c3b487170922004c0e484850c3e19542a3839f0c121474077863480570e6430d80c7019611d40154027804e16b20a1c0c304e904c6285805d827e0d34178805c809f1444027846102f6119c1908473069203c41a08131060e189c15285630eca0682098c7410aba050c11b879681e3144418180f081b309ec11740bb83fa135a05cc609029e18da053c0310c120cd40d884e107420d22027c329014e10b405d84fb09fa04c42fc8467032217fc14185fd0c12118402780d9038a17b400c83770abe043c09082c902d5013e0538609085a02ec2af80a70c4e126421680bb09f613dc23381310bf20c8414185fd017217b4027812d03c902e62428467032217fc23083770d42125c07c85f1032a122419a84d3069e0f940b98397017200d20e2c5ff01b217b400c83770abe04840b582c909c2136419a842507ae00d418383e90b32090c215836e82d71c5411e41218dca0b1419a84e081b3113410784e10abe0cd2053c4670322118406c860703860a04053404f8a76099c027827481b311840c88467050617f409885f90c1217fc06c85ed038a17c42af816b0242126431381e5832a06320e2c6090a3e0ed437083210c12116c3c78765063e11342af812906610366230819108ce17fc1bb80d9076a125c0e2835681b311840c88467050617f409886090a3e17fc1bb8321083a1a7c00c809f01b20ae407c855f0be2097c2fd821302d60bb424284990c4e1f1c12a853f032a1224148819b0762134c31a834f03e21af2098c0e1050617f430481310be2097c2f185fa8263064407085ff050617f4233860908c2178c2fd826104ba181c30981db0abe147c1da80df052a))) (q (q (ReplayFast.packedGroup 6 0x1442af817d07320f141bd80eb00ae0cbc2a0816d00e611441ec4057878a02e420480eb066a0b841f6860e80a3180c067800c8057123c320400d80a2181c026801b00da17f42ff800904c217ec006802b00ae17e417387ba80af133c00d400d8c0e006c03685fd04c217ec00d816f00da17f410986030012000c026846300190146303860300061ac4026c0d30152180c028801b00da17f42ff80a7024e0ca432c85ed009a08a41cd8131091e1a5400c843705b20b4c00981870e36063c3b4874303d213bc1dc87b3100e0e2403b8056809b17b400c817b091e00842fc8455049a10dc16c80130e36013433440d381520aa402840c58736180a054c01b00da110c2fe4051803601b42fe816f00a2181c0ba801b051e180c0be80cf04d21f1c1c48197095a19b42ce805301ba16f2053c55f0035014600d806d0e1217f2013c1c90442097a00dc01b02f20664053860300a2009c351801d0be617e40918105075e031c0108521039e1ff405a8191090a121c150857108260894358857c8037006c06285ed02f2009c028826501a6079405481f301ae09aa069c0d302f1047608e81a904d5034e1948051004e09940cc80a7075e180c0bd86950152121408e83a109b103162f6801b00a2091c0bc80a98bf2009c02881230652014401382650c06066405383af0422008415e85210d3214fc2428487091a00fc0a9815d02aa079406a80a909ba09e42ff8129018a093c1a084ff09ee07241b0830706c612fa00dc1790bda034c0288199004e029c00d86028137051c32d401b82a217cc0b7801d0bfe099400d80c103da026c1e282e706820df4052836a8137070426c401b84ba17ec108826500420ebc1668279028a00dc00d809b078a1ff424684130a4208941298251016602d4058833f033d034e06980a68137026c0e082a082a305442f641998c0e009c20d805082f3009c2558050819b09e42ed8144804f066401381790c0e029c1d78603091e0ca434a402780a2180c0538027033203340d38607035a17ec0d881f5025106b62f6848f0a420fec29f41a98a061a9a0d3c05102ea03343038603014e1ffc2c841998be605e40b7802700a20f140f2820b063a136402483d9035a08c40944179804e00240284151849617ca099c2150516042a013c60302a2009c1cd86068263084c0ba402782a204c402880a70c06033435784650042104c2f680130ed210c424881330bf209ac25a844702ae203c2f681050056009c41485fe826716dc26a806303a2037c09941518c0605e40a841938bfe0dd40c941798262029c30180cd0042104c2f6816f036a118c3f88105042206a4406416184020b32098c60300a2029c23181610262181c24783af0d2904c630180a700a2058435885ff0d5e143c08187ed090a131418385ff0fde196c214813082c31c240a8c0cf0c0d04760f68087848e07cc06081df010e00d2066c70900a301442fe409b8cd605e2028c0510bda026c30180a7019a047406186b10bfe05441e281e508d6196a0a8c17b02de143c35782e70fda12142a3861b03ce096413c85c700ea1ee208ec5fd00a217b430180cd0cb217fc33083c503ca11ac0ec40d98a3204241d480d907b6032c3278161016200ec0fb40cd82a2026a054c60306e61c3204dc0a9019a17fc2fe86af013602a42ff850f0d5e074c262854707a60c1c0f381a70cb5033605386030d621254054c64b014f000c3038603023a075c053819904be07240e28307019a15042ec837106f602a2066c1d7014e03320ccc11d024e029c0eb817784be07240e2830704ea16fa053c0a70c0604740eb827903ea05140bb85fb02f605bc0f085fb042a14840a180210b8e0a442ff822f04a219040cc81370396121c06a41e1806e07841bd84a10b01078601082150a4217fc1bb82d50b8e1d4403d822f04a20ae40cc81cb0b2505de2f6811d03ae05141bf812a8153153c2ff4087810e02a40bb821f0ff503160e2823f04b102e61e381e0807f076c0c18187051a00fa053c2a50556181c05380b90bf2180c24785f30e2e079413b81428173180c08e82bd052217cc2478021042208cc07082ac814f0aac08e8603014e17e40f980b9090a0314157c2e7024902e62f9811d0bf207cc301871701720316132812903ca072426e832f01890a4603a829083730dec15783c7077a0c1c0e2823f020d029e1528607004217cc08e82bd0c0608a41588485014e104c0ae85b708ca018c34881cd030e037c01fc03f03f1029e08e82650c06079426e80a7028a06e412742b18be6180c08e82bd0e2e0ab405c826503ca2002157c1d70522029420442ad8d2a10c42b383a5076e10542e185e685570a9430385ff076a0a4c2f942a585560a9408e82bd0c0617cc303848f055a19642f683290032159c2f4859f030e1c6c1cd8743038e0592156c5f30042047415e82ad025e17ec34c873b0ace17ac19480130afd0ab632c85ec85530aa430142ab854a180c2f986070bfe0aa6247860306520b5421b42a589560472151c15f0c2104ae09584f08543079421942938c060ca43c0423d838a079c0834195847a0652140c5fd00a217b213bc1b10501047608e8602847706c411d827684e7091c2598143010e19720b5c1d70df1012e0b5804a83bb0774205426b83e60962122c42102960d7c1fc4239828a08de02481288113) (ReplayFast.packedGroup 6 0x171c03a837f07ca03440c640438bf20a3c2f980050bfe006c2f685c700ea01ec03c83e5068e0dbc2f1817f05c613a407086a1009a0bf402186d080cf0e14180851f000a17fc25b801b0296052402c812f0c8212141bf83e500e604c4095808d0069016625b85f90be6147c00285ff0bda097409783b50c82122c249817f0b8603bc3f987310e5a13ca025c4b700960f1400d820b021e0c1c0b2847a8097006c25b85f9009617ec147805901ea0e3c1c682090b8e101403a836880b312dc02585fb0036015c1e2811f02f60164016805d80ce03ea02cc5f9051e00142ff801b0bda05fc24485c7064e01d41f2834706de09a410d82e3032e058c16b800f05ed012e00d80ed009603d41c7838d04120cd4202803506d2023c07d404b81da006c02b811f0096122427d83350a7200d409783e9072e02fc0a1402d8496082c087802c809f052401d404d85ae013201dc04f09ee052c0f2803a809f0794083401b801a006a025c14b029e03ea024c005029607940a48151009204c4131822102c9006e2fc814b106207940a4801b02a6076c13c812909ee00ee0a880488037052c0f28149069d00260f281490382099426c4005801a012c002800901861962002c01b007601b40a581e5029203c40e08441009205f402e8004809700ec00d81f3029605240788236808f091c3b28082803700ec023803b0035011e004806d029607940a480f1069e01241a0849f008e01a4113401b8362052c0f281490096013c00d404b829601b4235804a809f01b4102404b8822127a00dc14b029203c405e40098012006c140804f00b2012c0b28059045205bc0bd809480b307cc0a4806f039204a2027c00900360a040f985ed045205bc0278765020200640028059103e090a004c009003608a4303816f096e17b405d855f019e013c0a580f5029200640c38153069e134c1bd80ea819f08a40b7817b012a12da05dc0bb096d0176036814b00ba033a04ac14902ea110404a40bd829a0c1a02ec1a30235006e006801a8013002425b401b803600ec0dc401b850200ec0a5806d00ba02f400d809505660f1428580f10091006e071801a817b17b402b81010be61a8c3f4406f829603c40f2816502f100ee25b8607017a157c096803b02ce05240a5806d012a04fc09d849f00de0e440c6416780d203ea05ec0bd0c0d035e0a480eb08120cd40b340bd817601b42f6819f0abe02f406b80f5010902f60a48199029201cc0a5806d019e038c31d820901f60acc1eb8335023600d41de83e9017a174c0a1419f80da157c250819f01ae02120cfc149031e06662f98175009e006440484d8831f038c3f440bb8c0e157c01d400d817600320bec245001905e6144800c80e301c400640f181e20032035c06b001905d60d2800c809f013c006416d857e0032076c0ed0019043e087800c82cb189c006415f87f20032037c06f0019055e0e1800c82a30c4c006411f823e00320a6c3950019052e190800c82930bbc00641478f5a003209bc30b001904c63c7800c81d303a4006411b8f3e0032080c14b001903f6282800c81f71f2c00640f3883a0032072c52f0019038e0a4800c81af10ec00640d388720032067c43d00190316210800c815f11c400640a78946003204dc50d001901b6288800c809707240254057829a003201dc00d05de099c13281a509b1006e006832105de03c40f28239069e00cc388400d803612dc006803b0fc9013600882fa8077029c026803b0bfd0136006801b00da17f412e800d003601b42fe84ab001a17ec026801b00da17f420d8607076a0a4a026c00d003601b42fe816f0836181c2558603076a1ff4243848d0426006c291800d051e178c13481cb018900ee00d84b7001a12ac01d812d0702003413280b9009a091c04d404d8c06015c006803b0fca0e0409685f90422006c28f80210652013405783990d2a121c12e85fb051e09a42f18699018b04dc06a40af8422006c28f8021001a10241ee825d0bf60a3c13485e30d32153409b847901a90136246804c80770034255860300ae0ca400d80af0a3e0af400685ed0032062c0c381c7007608a412e85fb01520edc1d280c508261fb40ab87f1090e16b417f8703050903161d283b70c0614f42188743082a09240b240a98eb207e408080fc8077015c3018329015e17b400c818b030e071c010801b0a3e0af400685f90422055405485fb051e1cec0fc81010076064406580d50a7a1c7a057c00d0fc902ae11982350432085a054c00d04b9015e02b85f28137185c37280ab0235015e00d84b700ae003404d405780ee05bc05483c5001a006c12e85fb051e0dec0ed805702a610d42288306815317b41a6860308c6104c108801b0a3e0034255825d0bf6116414785c703b6094c3f8807902be02d427340778006181a02bc3c7065e03aa028c6e701e60d9a026c3b70a7d00ae08d801e801b006c006851f0c06123c0268051018a00ac2f687070a7e0e941db832900321d0c3b48437030e1c6c3ec85bb03d2167c31a816501f60a5c071807b015e0392015c01b00da17f4026800d00a2029c062851f0a76180c09680770bf200ac2ff83810652015a03bc273053a050a02bc01b0a3e180c24780210d2a0e641d283b708121c1c3b483dd0b861cb40ed845d0a99014600d800d0a3e180c29d804d00da17f42f9802b0bfe)) (q (ReplayFast.packedGroup 6 0xaec04c4009803614ec000800505ce0dec1a0862d022e02e41f28091060e057c0048142803700042f6801d0032119c00282bd004617fc0bf84ab014609f400d818a80470004250806d024e0b9c1bd8341010a18b420780b901260f9419a80350cf20c1c0b284c301a61362005c00500ee00042f6800b0be6006434685f8801700042fc82110bda008400282e7001603e40938023004e17fc0bf81350fe6028c3e9809d027a13bc17982eb021608ac225402786f602941b6402387ca100c0b2816c8017000428f853b0bf208442f6800b004617fc0bf81350c820ae413f813d05ae0b4402b810b09160a5431a4023815e015c0a1800506f6008c14f833502da03d42074023800200141bd820b021e0b9c01180f5077a078c0b68307080214dc24087df06da018412d402386820dec20780e90812044419a80f707da016c0d58306801705ec28f85f9042217b40108005057a12ac0c785ff02fe0ae409785fb051e19b4005873b04a6086c03c80b7008e15b42cb802300820cb40de401783ae0dfc1b385010459004e09680af0496004c36c401580020af413c8145019a08bc01b82830fa5004e1058145066a05b426f80f503b9003e096837f01160484015400d800602bc016400b800205bc10885ed013a028c03c8015001e04cc085856f045604e2002c0050016004c00e803b001a17b2009c001001609842fd80e507321c2420d82e70bf2004c2f680310be600042f6821300421a34008801707fa00bc03186990166015403e807503421d8c3dc85fe8027002c0728005014e00342f980af041600a40b684d905860c6c0f38027060d002e0008005057a181c005803b0bf200e410885f30b5e057400983af007a1a343478011002e07a4031862301be0a642b98521027215bc29f80b3036e032201ec001000a002c01d80390be616bc2fc815d00420af412e85fb0d3200fa017c56b0b0a00040ae807e8027000401d85f902ba0844255812f0d1a1a3c2fd8011002e148409c80630c460a2c2b7816900a614fc0d98254801717b4005801d0d4600042f6800b003a00642338229036a181c00282bd095604bc2fd82130a42004c0c581e9007a15dc01785b1053609440cd81b30a7e0eac1ce85c0807b03fc06d87450141002e00085ed036a001430382e70bf2084400583af020a027405180750032003c2f980cd015e082c013816509b205b40f38327060e0ffc18c83dd01fa0dba005c0010bf217b400580010c0e12ac2fc82110bda06d40c785ff0706064c01e83a70e0a1d5c07782b901ce122c19c84ef05460a9a01ec001036a17b417385ff07061d5c401833905e61c541b5403b800207cc123805f023900e6000824b015e082c01c828703da030201cc001049602bc10582cd050e079c0b84033813604c418f8146800b0004002837310621454072841b0e1220a413085fb0426148c019803900be00742d783df07fa1c141ab835105a20b5c27781190ade0a140228251016207342b94039800209842fd85f90062133c2f9403380020dcc1a682e707060d4419c80508063092c01440058bfe000400282e70f7620c400282290bda00340b74009843a04da002c0011062001401880090bf100c60b385fe8053000405780a701ca082c270831b04e1001641880050bda17cc006c6a30e11001641885ff0bf200040ab82e7015e029c072820b00d6040c130800509c217ec1ad8337051e00c42e3826d00ea0db2005c75f0be5002625e85f2800b055c0538103028e13140024007800207cc123805f02c2021a002c0c5060d00060068007007a181c0048007000a00a400086e5025a0524107833509c203d40054029800e181c0048043000b0af4000801d000a17fc11485ed06ee0064350827d013e0ae403a81490076147c01c801b0066060413c829d005217ec249821300c900e61da84970e0a0cb42c580808067000400e801b0302054c42a4029837606f40e580390e4d006e0f48618800f181c41f86070002157c0f9800700910026014803d0052000400d8009000200742f68019000a17fc1bb82bd0052181c114851f006609e414e86e50bf600dc10980a304a2094c13e809f0572014c02383b50fe603bc2c4819d0c8d011e2bc81128067000400e85ed003200142ff83770052052c04f81490382099403984d900ea03cc270810f07ae13f427d8335060e090c01a842b07d20dba014c607107e00a400088310065010e0238000805300a4303403d896e013a019c1f3008d00a6140855f0011007e0df8482803704b4123814903820994103400b848e017c045837f00ce00cc00f400789ee04a2000c01b009e006c00186070096010c02c85fb0be600f42fc828f0422147c00285ff009a0ed42f187fd02b20554070826904a611dc05980b50016035400082d100520044003400b88de124c0d9800b023101360b28149003600140a5804d04ea0c1c09883d708a213dc0a0404d896e006c0a4816500e6019a01ec5f9051e084428f8517000a17fc2f685c700f601e434c85e304a603841bb86a1057200f417285830b6a1cc42de403d86ee013401e86d080b3010c25b801b0292059402c8069060e0cbc087867906fe177a034c14902960f5c22885370281019e2a0837f01ad016625b80050bfe0164097833b02fe1fca021c0670bf217ec1478305060212dc00d8043025a) (ReplayFast.packedGroup 5 0x380030002006c00b4003800a000400e80030bf6002401e800b021200ac0658173004a187a005c0070012000c00681570002039405385c5018a0654263822280130014003800d0002007401081d3001204240158027003600e4007802d003e0ce4277836f07ba07f41ff81fb064e0ba426e84b50051002624a800c8007001c002800d02ae000400e817b03aa08740018109006a02b412d80270062090a001c3110019000600285f90002000c2f9801903de00e40c14003800e0014000800902ae029c0728399000617e40578011021200fc01a823b0082038c00980ad004606bc283802d04b609e42e382c101ba002c2c381ea8023039402085c48003001400480030bf2125412085fb04f600bc0004009801a17e400885f3000e006c0044011800e0034057801b007608f40218037060e07fc087400d8022181a004c00d0011004e00980328003005406c8000808702240044005800a17f2020c01300e100fe002826e807b0ff4000403b86fe002201cc467000100de002810c806b0f6c00a400b8016138c00a4031841a0002017c5b7000100b61a8801480570ea400a4029888a0002013c08b0011008e1b98014803f0d5c00a401b85ce000200cc15d0001005e004837f02d500562ff8013800a000400984b7055d004e00280110c0e055c25b834d01ca029c408861b018a079c241801304de095c12c4013800a004430384b701ca186c0538157018a079c00f4011800a20fa007c00105ce1d9a005c097001300141404007896e0016002800b001204b4003800900160014007400d801a0002007c0010bf20b9c00985f3001b16dc13c8016801300042f6800b000a0af40018607001a007400d800908ce00642ff817f0ace17ac13e8731040615fa006c0050006181c00582bd001a004400785ff02fe04d415c856705a206142f3848b0b85004600285f9042217b40058021024e04bc2fd800f0bfe05fc0eb873b002a05da007c00100160014157400d800217e400280030c0e17b4005802105ce0af402b84ab0be609740ae85fb024a1a640c485ff076a02a2005c00b001a001402f8247001d003600080050016008c2fc8211012e008415e80030c0e147c013800d0be616bc0ae868f0d1a07c40f48011015616dc14b8573022a15dc2c3819100fe014c02a80c709ea0e9420c85c0804f17e402b85f30246133c0004023804601742f94023800217e409784cf0bf5002e0028077000217b4005801d08ce006c00485ff02fe000400c813d013e09f41da8705045200842c483510972056c34b4009800217b400e801905ce002407c80a306e2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486424 : (runProg 6 (evenMask 217) (s2486424,get4 s2486424 0) p2486424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h36 h58 h60 h64 h74 h82 h94 h100 h107 h120 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u26 := (R (R (R Z4031 u60 60) u90 90) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u212 := (R u154 Z3568 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u170 := (R Z3715 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u211 := (R u212 Z3830 212)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u130 := (R Z3334 u211 211)
  have u136 := (R Z3393 u208 208)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2486424 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u120 Z1217 120),Z2463,(R (R Z4150 u60 60) u124 124)⟩,⟨(R (R Z519 u3 3) u43 43),Z1558,(R u101 Z2742 101),(R (R Z519 u3 3) u43 43)⟩,⟨Z769,(R u101 Z1891 101),(R u121 Z2940 121),Z769⟩,⟨(R (R (R Z991 u18 18) u28 28) u148 148),Z2262,Z3388,(R (R (R Z991 u18 18) u28 28) u148 148)⟩⟩,⟨⟨Z247,(R u121 Z1277 121),(R u121 Z2519 121),Z247⟩,⟨(R (R Z571 u28 28) u140 140),Z1582,Z2788,(R (R Z571 u28 28) u140 140)⟩,⟨Z796,(R u101 Z1937 101),(R u57 Z3112 57),Z796⟩,⟨(R Z1046 u5 5),Z2335,Z3503,(R Z1046 u5 5)⟩⟩,⟨⟨(R u7 Z342 7),(R Z1392 u123 123),Z2607,(R u7 Z342 7)⟩,⟨(R Z646 u69 69),(R (R (R Z1627 u28 28) u30 30) u160 160),(R u120 Z2834 120),(R Z646 u69 69)⟩,⟨(R u65 Z849 65),(R u121 (R u107 Z2093 107) 121),(R u94 Z3193 94),(R u65 Z849 65)⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2359,Z3670,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨(R u65 Z424 65),(R u94 Z1530 94),Z2647,(R u65 Z424 65)⟩,⟨(R u7 Z723 7),(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R u120 Z2911 120) u128 128),(R u7 Z723 7)⟩,⟨Z935,Z2164,(R u64 Z3268 64),Z935⟩,⟨(R u71 Z1174 71),Z2392,Z3855,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨Z141,Z1225,(R Z2484 u128 128),(R (R Z4166 u60 60) u124 124)⟩,⟨(R u107 Z526 107),Z1563,Z2760,(R u107 Z526 107)⟩,⟨Z774,Z1905,(R u121 Z2944 121),Z774⟩,⟨(R (R Z995 u28 28) u148 148),(R u37 Z2285 37),Z3427,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨Z265,Z1341,(R u121 Z2532 121),Z265⟩,⟨(R u74 Z588 74),Z1586,(R u120 Z2793 120),(R u74 Z588 74)⟩,⟨Z801,(R u36 Z2022 36),(R u121 Z3132 121),Z801⟩,⟨Z1058,Z2342,Z3525,Z1058⟩⟩,⟨⟨(R u71 Z367 71),Z1428,(R Z2617 u179 179),(R u71 Z367 71)⟩,⟨(R (R (R Z677 u10 10) u30 30) u142 142),(R u94 Z1643 94),(R u120 Z2841 120),(R (R (R Z677 u10 10) u30 30) u142 142)⟩,⟨(R u82 Z894 82),(R u121 (R u107 Z2106 107) 121),Z3211,(R u82 Z894 82)⟩,⟨(R u7 Z1139 7),Z2367,Z3746,(R u7 Z1139 7)⟩⟩,⟨⟨(R u74 Z470 74),(R u94 Z1541 94),(R u36 Z2663 36),(R u74 Z470 74)⟩,⟨(R u71 Z739 71),(R u36 Z1819 36),(R u57 Z2922 57),(R u71 Z739 71)⟩,⟨Z947,(R (R u107 Z2219 107) u123 123),(R u64 (R (R Z3290 u56 56) u60 60) 64),Z947⟩,⟨Z1183,Z2412,Z3889,Z1183⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),(R u57 (R u26 Z1239 26) 57),Z2488,(R u36 Z157 36)⟩,⟨(R u107 Z535 107),Z1568,Z2772,(R u107 Z535 107)⟩,⟨Z780,(R u37 Z1913 37),(R u121 Z2980 121),Z780⟩,⟨Z1005,(R u101 Z2310 101),Z3445,Z1005⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1364 u28 28) u155 155),(R (R (R Z2563 u18 18) u58 58) u178 178),(R u71 Z320 71)⟩,⟨Z602,Z1594,Z2799,Z602⟩,⟨Z805,Z2052,(R u121 Z3142 121),Z805⟩,⟨Z1076,Z2346,Z3611,Z1076⟩⟩,⟨⟨Z386,(R (R Z1469 u30 30) u157 157),Z2627,Z386⟩,⟨(R u94 (R u74 Z697 74) 94),(R u36 Z1723 36),(R Z2858 u103 103),(R u94 (R u74 Z697 74) 94)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R (R (R Z2140 u10 10) u58 58) u170 170),Z3253,(R (R u82 (R Z916 u66 66) 82) u90 90)⟩,⟨(R u7 Z1149 7),Z2371,Z3767,(R u7 Z1149 7)⟩⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),(R u94 (R Z1548 u90 90) 94),(R u120 Z2686 120),(R (R u74 (R Z491 u66 66) 74) u90 90)⟩,⟨(R u71 Z748 71),(R u36 Z1833 36),(R u57 Z2927 57),(R u71 Z748 71)⟩,⟨Z958,Z2223,Z3324,Z958⟩,⟨Z1194,(R u107 Z2420 107),(R (R Z3977 u60 60) u124 124),Z1194⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R u57 Z1251 57),(R u57 Z2499 57),(R u36 Z161 36)⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z1577,(R u120 Z2780 120),(R (R (R Z567 u10 10) u28 28) u140 140)⟩,⟨Z788,(R u101 Z1932 101),(R u57 Z3014 57),Z788⟩,⟨Z1028,Z2329,Z3469,Z1028⟩⟩,⟨⟨(R u7 Z336 7),Z1384,(R u82 Z2583 82),(R u7 Z336 7)⟩,⟨Z629,Z1600,Z2824,Z629⟩,⟨(R (R Z833 u18 18) u145 145),Z2064,(R u121 Z3150 121),(R (R Z833 u18 18) u145 145)⟩,⟨(R (R (R Z1097 u18 18) u30 30) u150 150),Z2351,Z3663,(R (R (R Z1097 u18 18) u30 30) u150 150)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R u94 Z1476 94),(R Z2641 u123 123),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u7 Z710 7),(R u36 Z1728 36),(R (R u120 Z2907 120) u128 128),(R u7 Z710 7)⟩,⟨Z922,(R u74 Z2150 74),(R (R Z3260 u123 123) u128 128),Z922⟩,⟨(R u71 Z1165 71),Z2377,Z3823,(R u71 Z1165 71)⟩⟩,⟨⟨Z496,Z1553,(R u37 Z2716 37),Z496⟩,⟨Z758,(R (R u36 Z1841 36) u164 164),(R u121 Z2932 121),Z758⟩,⟨(R Z969 u67 67),(R u36 Z2241 36),Z3382,(R Z969 u67 67)⟩,⟨(R Z1206 u56 56),(R u64 Z2445 64),(R (R Z4047 u60 60) u124 124),(R Z1206 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z1221 120),Z2470,(R (R Z4155 u60 60) u124 124)⟩,⟨Z522,Z1559,Z2748,Z522⟩,⟨Z770,(R u101 Z1892 101),(R u121 Z2941 121),Z770⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),(R (R Z2275 u100 100) u124 124),Z3390,(R (R (R Z992 u18 18) u28 28) u148 148)⟩⟩,⟨⟨Z259,(R u121 Z1279 121),(R u121 Z2523 121),Z259⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z1583,(R u120 Z2790 120),(R (R (R Z572 u10 10) u28 28) u140 140)⟩,⟨Z798,(R u101 Z1939 101),(R u57 Z3118 57),Z798⟩,⟨(R Z1049 u5 5),Z2336,Z3506,(R Z1049 u5 5)⟩⟩,⟨⟨(R u7 Z343 7),(R Z1393 u123 123),Z2614,(R u7 Z343 7)⟩,⟨Z652,(R u94 Z1633 94),(R u120 Z2836 120),Z652⟩,⟨(R u65 Z851 65),(R u121 Z2096 121),(R u94 Z3194 94),(R u65 Z851 65)⟩,⟨Z1129,Z2361,Z3701,Z1129⟩⟩,⟨⟨(R u65 Z427 65),(R u94 Z1535 94),(R u36 Z2650 36),(R u65 Z427 65)⟩,⟨(R u7 Z725 7),Z1765,(R u57 Z2919 57),(R u7 Z725 7)⟩,⟨(R Z940 u3 3),(R u107 Z2201 107),(R u64 Z3274 64),(R Z940 u3 3)⟩,⟨(R u71 Z1175 71),(R (R Z2404 u39 39) u43 43),Z3866,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨Z153,(R u120 Z1226 120),(R Z2485 u128 128),Z153⟩,⟨(R u107 Z529 107),Z1564,Z2762,(R u107 Z529 107)⟩,⟨Z775,(R u37 Z1908 37),(R (R u121 Z2945 121) u123 123),Z775⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),(R Z2299 u173 173),Z3430,(R (R (R Z996 u18 18) u28 28) u148 148)⟩⟩,⟨⟨Z267,Z1358,(R Z2537 u97 97),Z267⟩,⟨Z597,Z1588,(R u120 Z2794 120),Z597⟩,⟨Z802,Z2026,(R u121 Z3136 121),Z802⟩,⟨Z1064,Z2343,Z3545,Z1064⟩⟩,⟨⟨(R u71 Z368 71),Z1437,(R Z2618 u179 179),(R u71 Z368 71)⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),(R u94 Z1646 94),Z2843,(R (R (R Z678 u10 10) u30 30) u142 142)⟩,⟨(R u82 Z897 82),(R u121 Z2109 121),(R u64 Z3218 64),(R u82 Z897 82)⟩,⟨(R u7 Z1141 7),Z2368,Z3754,(R u7 Z1141 7)⟩⟩,⟨⟨(R u74 Z473 74),(R u94 Z1542 94),(R u120 Z2674 120),(R u74 Z473 74)⟩,⟨(R u71 Z740 71),(R u36 Z1822 36),(R u57 Z2923 57),(R u71 Z740 71)⟩,⟨Z948,(R (R u107 Z2220 107) u123 123),Z3319,Z948⟩,⟨Z1184,(R u107 Z2414 107),Z3890,Z1184⟩⟩⟩,⟨⟨⟨Z158,(R u57 (R u26 Z1242 26) 57),(R u57 Z2490 57),Z158⟩,⟨(R u107 Z538 107),Z1569,Z2773,(R u107 Z538 107)⟩,⟨Z782,(R u37 Z1914 37),(R (R Z2998 u90 90) u124 124),Z782⟩,⟨Z1021,(R u101 Z2313 101),Z3446,Z1021⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1365 u28 28) u155 155),(R (R (R Z2565 u18 18) u58 58) u178 178),(R u71 Z321 71)⟩,⟨Z605,Z1595,Z2804,Z605⟩,⟨Z807,(R u120 Z2053 120),(R u121 Z3143 121),Z807⟩,⟨Z1080,Z2347,Z3613,Z1080⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z1470 u30 30) u157 157),Z2630,(R u1 Z398 1)⟩,⟨(R u94 Z698 94),(R u36 Z1724 36),(R u120 Z2888 120),(R u94 Z698 94)⟩,⟨Z917,(R (R (R Z2141 u10 10) u58 58) u170 170),Z3257,Z917⟩,⟨(R Z1151 u151 151),Z2372,Z3769,(R Z1151 u151 151)⟩⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),(R u94 (R Z1549 u90 90) 94),(R (R Z2697 u100 100) u124 124),(R (R u74 (R Z492 u66 66) 74) u90 90)⟩,⟨(R u71 Z749 71),(R u36 Z1834 36),(R u57 Z2928 57),(R u71 Z749 71)⟩,⟨Z961,(R u36 Z2234 36),Z3325,Z961⟩,⟨Z1196,(R u107 Z2427 107),(R (R Z3996 u60 60) u124 124),Z1196⟩⟩⟩,⟨⟨⟨Z184,(R u57 Z1253 57),(R u57 Z2503 57),Z184⟩,⟨(R (R Z568 u10 10) u140 140),Z1578,(R u120 Z2781 120),(R (R Z568 u10 10) u140 140)⟩,⟨Z790,(R u101 Z1933 101),(R (R Z3024 u43 43) u60 60),Z790⟩,⟨Z1032,Z2330,Z3472,Z1032⟩⟩,⟨⟨(R u7 Z337 7),(R Z1389 u123 123),(R u82 Z2586 82),(R u7 Z337 7)⟩,⟨Z635,Z1603,(R (R Z2829 u39 39) u56 56),Z635⟩,⟨(R u82 (R u65 Z840 65) 82),(R u57 Z2070 57),Z3158,(R u82 (R u65 Z840 65) 82)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u150 150),Z2353,Z3665,(R (R (R Z1098 u18 18) u30 30) u150 150)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z1499,(R Z2642 u123 123),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u7 Z713 7),Z1732,(R u120 Z2908 120),(R u7 Z713 7)⟩,⟨Z924,Z2154,(R (R Z3262 u123 123) u128 128),Z924⟩,⟨(R u71 Z1167 71),Z2380,Z3824,(R u71 Z1167 71)⟩⟩,⟨⟨Z499,Z1554,(R u37 Z2719 37),Z499⟩,⟨Z759,(R (R u36 Z1842 36) u164 164),(R u121 Z2933 121),Z759⟩,⟨Z970,(R u107 Z2250 107),Z3384,Z970⟩,⟨(R u120 Z1212 120),(R u64 Z2451 64),(R (R Z4062 u60 60) u124 124),(R u120 Z1212 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R u120 Z1223 120),Z2472,(R (R Z4159 u60 60) u124 124)⟩,⟨(R u107 Z523 107),Z1560,Z2753,(R u107 Z523 107)⟩,⟨Z771,(R u101 Z1901 101),(R u121 Z2942 121),Z771⟩,⟨(R (R Z993 u18 18) u148 148),Z2276,Z3424,(R (R Z993 u18 18) u148 148)⟩⟩,⟨⟨Z261,(R u121 Z1280 121),(R u121 Z2525 121),Z261⟩,⟨(R u74 Z573 74),Z1584,(R u120 Z2791 120),(R u74 Z573 74)⟩,⟨Z799,(R u101 Z1940 101),(R u57 Z3123 57),Z799⟩,⟨Z1053,Z2339,Z3519,Z1053⟩⟩,⟨⟨(R Z360 u136 136),Z1425,(R Z2615 u179 179),(R Z360 u136 136)⟩,⟨(R (R (R Z673 u10 10) u30 30) u142 142),(R u94 Z1634 94),(R u120 Z2837 120),(R (R (R Z673 u10 10) u30 30) u142 142)⟩,⟨(R u65 Z854 65),(R u121 Z2100 121),(R u94 Z3204 94),(R u65 Z854 65)⟩,⟨(R u7 Z1132 7),Z2365,Z3703,(R u7 Z1132 7)⟩⟩,⟨⟨(R u65 Z430 65),(R u94 Z1536 94),Z2651,(R u65 Z430 65)⟩,⟨(R Z728 u143 143),(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),(R u57 Z2920 57),(R Z728 u143 143)⟩,⟨(R Z943 u3 3),(R u107 Z2214 107),(R u64 Z3280 64),(R Z943 u3 3)⟩,⟨Z1177,(R u107 Z2409 107),Z3868,Z1177⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),(R u120 Z1227 120),(R Z2486 u128 128),(R u36 Z154 36)⟩,⟨Z531,Z1565,Z2770,Z531⟩,⟨Z776,(R u37 Z1910 37),(R u121 Z2977 121),Z776⟩,⟨(R u82 Z999 82),(R u101 Z2304 101),Z3441,(R u82 Z999 82)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1362 u28 28) u155 155),Z2541,(R (R Z298 u66 66) u69 69)⟩,⟨Z599,Z1589,(R u120 Z2795 120),Z599⟩,⟨Z803,(R u36 Z2029 36),(R u121 Z3137 121),Z803⟩,⟨(R Z1070 u69 69),Z2344,Z3550,(R Z1070 u69 69)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1444 u90 90) u124 124),(R Z2620 u179 179),(R u71 Z369 71)⟩,⟨(R u94 (R u74 Z690 74) 94),(R Z1657 u128 128),Z2847,(R u94 (R u74 Z690 74) 94)⟩,⟨(R u82 Z903 82),Z2117,(R Z3237 u191 191),(R u82 Z903 82)⟩,⟨(R u7 Z1146 7),Z2369,Z3756,(R u7 Z1146 7)⟩⟩,⟨⟨(R u74 Z479 74),(R u94 Z1546 94),Z2677,(R u74 Z479 74)⟩,⟨(R u71 Z742 71),(R u36 Z1825 36),(R u57 Z2924 57),(R u71 Z742 71)⟩,⟨Z950,(R (R u107 Z2221 107) u123 123),Z3321,Z950⟩,⟨Z1187,(R u107 Z2415 107),(R (R Z3957 u60 60) u124 124),Z1187⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R u57 Z1248 57),(R u57 Z2493 57),(R u36 Z159 36)⟩,⟨(R Z540 u67 67),Z1571,(R Z2776 u56 56),(R Z540 u67 67)⟩,⟨Z783,(R u37 Z1915 37),(R u57 Z3010 57),Z783⟩,⟨Z1023,(R u101 Z2316 101),Z3447,Z1023⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z1366 u28 28) u155 155),(R (R (R Z2566 u18 18) u58 58) u178 178),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z609,Z1597,Z2806,Z609⟩,⟨Z810,(R u120 Z2057 120),(R u121 Z3144 121),Z810⟩,⟨Z1086,Z2348,Z3644,Z1086⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z1472 u30 30) u157 157),Z2636,(R u1 Z402 1)⟩,⟨Z705,(R u36 Z1726 36),(R u120 Z2891 120),Z705⟩,⟨Z919,(R (R (R Z2142 u10 10) u58 58) u170 170),(R (R Z3258 u123 123) u128 128),Z919⟩,⟨(R u71 Z1161 71),Z2374,Z3816,(R u71 Z1161 71)⟩⟩,⟨⟨Z493,(R u94 (R Z1551 u90 90) 94),Z2700,Z493⟩,⟨(R u71 Z751 71),(R u36 Z1838 36),(R (R (R u57 Z2929 57) u58 58) u185 185),(R u71 Z751 71)⟩,⟨(R Z964 u67 67),Z2236,Z3327,(R Z964 u67 67)⟩,⟨Z1199,(R Z2432 u103 103),(R (R Z4014 u60 60) u124 124),Z1199⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),(R u121 Z1274 121),(R Z2511 u33 33),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z1580,(R u120 Z2783 120),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,⟨Z791,(R u101 Z1934 101),Z3105,Z791⟩,⟨Z1034,Z2332,Z3500,Z1034⟩⟩,⟨⟨(R u7 Z339 7),(R Z1390 u123 123),Z2588,(R u7 Z339 7)⟩,⟨Z638,Z1606,(R (R Z2830 u39 39) u56 56),Z638⟩,⟨(R u82 (R u65 Z843 65) 82),(R u57 Z2074 57),(R u64 Z3172 64),(R u82 (R u65 Z843 65) 82)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u150 150),Z2356,Z3666,(R (R (R Z1102 u18 18) u30 30) u150 150)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R u94 Z1528 94),(R Z2644 u123 123),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u7 Z716 7),Z1755,(R (R u120 Z2909 120) u128 128),(R u7 Z716 7)⟩,⟨Z926,(R u74 Z2158 74),(R Z3263 u123 123),Z926⟩,⟨(R u71 Z1169 71),Z2382,Z3825,(R u71 Z1169 71)⟩⟩,⟨⟨Z505,Z1555,(R u101 Z2729 101),Z505⟩,⟨Z764,(R (R u36 Z1843 36) u164 164),(R u121 Z2934 121),Z764⟩,⟨Z977,(R u107 Z2253 107),Z3385,Z977⟩,⟨Z1213,(R u64 Z2455 64),(R (R Z4076 u60 60) u124 124),Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z61 u10 10) u18 18) u130 130),(R u120 Z1224 120),(R Z2482 u128 128),(R (R Z4165 u60 60) u124 124)⟩,⟨Z525,Z1562,Z2758,Z525⟩,⟨Z773,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2943 121),Z773⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),(R u37 Z2278 37),Z3425,(R (R (R Z994 u18 18) u28 28) u148 148)⟩⟩,⟨⟨Z264,(R Z1282 u90 90),(R u121 Z2529 121),Z264⟩,⟨(R u74 Z575 74),Z1585,(R u120 Z2792 120),(R u74 Z575 74)⟩,⟨Z800,Z2011,(R u57 Z3124 57),Z800⟩,⟨Z1056,Z2341,Z3524,Z1056⟩⟩,⟨⟨(R u71 Z366 71),Z1426,(R Z2616 u179 179),(R u71 Z366 71)⟩,⟨(R (R (R Z675 u10 10) u30 30) u142 142),(R u94 Z1635 94),(R u120 Z2839 120),(R (R (R Z675 u10 10) u30 30) u142 142)⟩,⟨(R u82 Z891 82),(R u121 (R u107 Z2102 107) 121),(R Z3205 u128 128),(R u82 Z891 82)⟩,⟨(R u7 Z1135 7),Z2366,Z3706,(R u7 Z1135 7)⟩⟩,⟨⟨(R u74 Z467 74),(R u94 Z1540 94),(R u36 Z2657 36),(R u74 Z467 74)⟩,⟨(R u71 Z736 71),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R u57 Z2921 57),(R u71 Z736 71)⟩,⟨Z945,(R (R u107 Z2217 107) u123 123),(R u64 (R (R Z3289 u56 56) u60 60) 64),Z945⟩,⟨Z1182,Z2411,Z3888,Z1182⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R u120 Z1228 120),(R Z2487 u128 128),(R u36 Z156 36)⟩,⟨(R u107 Z532 107),Z1566,Z2771,(R u107 Z532 107)⟩,⟨Z777,(R u37 Z1911 37),(R u121 Z2978 121),Z777⟩,⟨Z1001,(R u101 Z2307 101),Z3443,Z1001⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z1363 u28 28) u155 155),(R (R Z2562 u58 58) u178 178),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z600,Z1592,Z2796,Z600⟩,⟨Z804,(R u120 Z2051 120),(R u121 Z3138 121),Z804⟩,⟨(R Z1072 u69 69),Z2345,Z3610,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z1446 u90 90) u124 124),Z2626,(R u71 Z370 71)⟩,⟨(R u94 Z694 94),Z1712,Z2850,(R u94 Z694 94)⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R (R Z2138 u58 58) u170 170),Z3251,(R (R u82 (R Z911 u66 66) 82) u90 90)⟩,⟨(R u7 Z1148 7),Z2370,Z3757,(R u7 Z1148 7)⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),(R u94 (R Z1547 u90 90) 94),(R u120 Z2680 120),(R (R u74 (R Z487 u66 66) 74) u90 90)⟩,⟨(R u71 Z745 71),(R u36 Z1828 36),(R u57 Z2926 57),(R u71 Z745 71)⟩,⟨Z952,(R (R u107 Z2222 107) u123 123),Z3322,Z952⟩,⟨Z1193,Z2418,Z3963,Z1193⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R u57 Z1250 57),(R u57 Z2497 57),(R u36 Z160 36)⟩,⟨Z546,Z1572,(R Z2777 u56 56),Z546⟩,⟨Z787,(R Z1931 u166 166),(R u57 Z3012 57),Z787⟩,⟨Z1025,Z2325,Z3449,Z1025⟩⟩,⟨⟨Z334,Z1378,(R (R (R Z2567 u18 18) u58 58) u178 178),Z334⟩,⟨(R Z621 u5 5),Z1598,Z2817,(R Z621 u5 5)⟩,⟨(R u1 Z823 1),(R (R Z2059 u100 100) u103 103),(R u121 Z3149 121),(R u1 Z823 1)⟩,⟨Z1092,Z2349,Z3651,Z1092⟩⟩,⟨⟨(R (R Z410 u10 10) u137 137),(R u94 Z1475 94),Z2639,(R (R Z410 u10 10) u137 137)⟩,⟨(R u7 Z707 7),(R u36 Z1727 36),(R (R u120 Z2906 120) u128 128),(R u7 Z707 7)⟩,⟨Z921,(R (R (R Z2143 u10 10) u58 58) u170 170),(R (R Z3259 u123 123) u128 128),Z921⟩,⟨(R u71 Z1163 71),Z2375,Z3820,(R u71 Z1163 71)⟩⟩,⟨⟨Z494,(R u94 (R Z1552 u90 90) 94),(R u37 Z2710 37),Z494⟩,⟨Z754,(R (R u36 Z1840 36) u164 164),(R u121 Z2931 121),Z754⟩,⟨(R Z966 u67 67),(R u36 Z2238 36),Z3328,(R Z966 u67 67)⟩,⟨(R Z1205 u56 56),Z2435,Z4034,(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R u121 Z1276 121),(R u121 Z2516 121),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z1581,Z2784,(R (R (R Z570 u10 10) u28 28) u140 140)⟩,⟨Z794,(R u101 Z1936 101),(R u57 Z3106 57),Z794⟩,⟨Z1038,Z2333,Z3501,Z1038⟩⟩,⟨⟨(R u7 Z340 7),(R Z1391 u123 123),Z2594,(R u7 Z340 7)⟩,⟨Z641,(R u64 Z1616 64),(R u120 Z2833 120),Z641⟩,⟨(R u82 (R u65 Z845 65) 82),(R (R Z2086 u33 33) u43 43),(R (R (R Z3183 u30 30) u58 58) u190 190),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2358,Z3668,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R u94 Z1529 94),(R Z2646 u123 123),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u7 Z722 7),(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R u120 Z2910 120) u128 128),(R u7 Z722 7)⟩,⟨Z932,(R u74 Z2159 74),(R u64 Z3267 64),Z932⟩,⟨(R u71 Z1172 71),Z2385,Z3854,(R u71 Z1172 71)⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z1557,(R u101 Z2734 101),(R (R Z515 u3 3) u43 43)⟩,⟨Z765,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z2939 121),Z765⟩,⟨Z980,(R u107 Z2256 107),Z3386,Z980⟩,⟨(R u120 Z1215 120),(R Z2457 u176 176),(R (R Z4137 u60 60) u124 124),(R u120 Z1215 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486424 ok2486424)
