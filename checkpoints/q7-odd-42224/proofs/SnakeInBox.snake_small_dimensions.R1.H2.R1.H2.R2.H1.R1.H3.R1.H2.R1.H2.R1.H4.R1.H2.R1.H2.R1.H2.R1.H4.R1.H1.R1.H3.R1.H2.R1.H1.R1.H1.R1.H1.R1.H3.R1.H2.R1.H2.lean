import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2070506 : Store4 := (node (node (node (node (node (lf 17314234372) (lf 131957301805228) (lf 17314234372) (lf 17314234372)) (node (lf 10805829783) (lf 3162371) (lf 10805829783) (lf 10805829783)) (node (lf 12752216218) (lf 117659958689846) (lf 12752216218) (lf 12752216218)) (lf 120960776315028)) (node (node (lf 11678236816) (lf 974931) (lf 11678236816) (lf 11678236816)) (node (lf 3154452519) (lf 3162395) (lf 3154452519) (lf 3154452519)) (node (lf 106115691405495) (lf 1638472) (lf 106115691405495) (lf 106115691405495)) (lf 136903761928345)) (node (node (lf 5704425477) (lf 17181909224) (lf 5704425477) (lf 5704425477)) (node (lf 7449600047) (lf 3195211) (lf 7449600047) (lf 7449600047)) (lf 140750441922720) (lf 1826911)) (node (node (lf 720660063086346376) (lf 572024230804963390) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3355738132) (lf 117657945423896) (lf 3355738132) (lf 3355738132)) (lf 6241755205) (lf 64878165934118))) (node (node (node (lf 1122313) (lf 7584210991) (lf 1122313) (lf 1122313)) (node (lf 53328528744465) (lf 3285391) (lf 53328528744465) (lf 53328528744465)) (node (lf 1024059) (lf 136351656640566) (lf 1024059) (lf 1024059)) (lf 531476438915366982)) (node (node (lf 5435957257) (lf 679987) (lf 5435957257) (lf 5435957257)) (node (lf 11812544648) (lf 3244321) (lf 11812544648) (lf 11812544648)) (node (lf 106115691372719) (lf 138552827412566) (lf 106115691372719) (lf 106115691372719)) (lf 14967087323)) (node (node (lf 30238650343447) (lf 8523849851) (lf 30238650343447) (lf 30238650343447)) (node (lf 97318524526761) (lf 3178845) (lf 97318524526761) (lf 97318524526761)) (lf 1459208065542299652) (lf 69825498701855)) (node (node (lf 12550660251) (lf 140754603065534) (lf 12550660251) (lf 12550660251)) (node (lf 531458844581576742) (lf 138548666662936) (lf 531458844581576742) (lf 531458844581576742)) (lf 62128917192781) (lf 7584161833))) (node (node (node (lf 9740205152083120300036) (lf 1974385) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 10805780625) (lf 3227913) (lf 10805780625) (lf 10805780625)) (node (lf 1423205656265441324) (lf 1523770) (lf 1423205656265441324) (lf 1423205656265441324)) (lf 118761685827734)) (node (node (lf 1812127763) (lf 8121147447) (lf 1812127763) (lf 1812127763)) (node (lf 3288703013) (lf 3178813) (lf 3288703013) (lf 3288703013)) (node (lf 105015911309471) (lf 1966192) (lf 105015911309471) (lf 105015911309471)) (lf 53332555767885)) (node (node (lf 100615985504407) (lf 2072701) (lf 100615985504407) (lf 100615985504407)) (node (lf 106114751766673) (lf 3285391) (lf 106114751766673) (lf 106114751766673)) (lf 179226167279687) (lf 53332622934096)) (node (node (lf 2214846491) (lf 141304358969537) (lf 2214846491) (lf 2214846491)) (node (lf 1556663) (lf 1376296) (lf 1556663) (lf 1556663)) (lf 6107603027) (lf 136905372803273))) (node (node (node (lf 11611021453) (lf 508966138500743216) (lf 11611021453) (lf 11611021453)) (node (lf 3020234789) (lf 3260687) (lf 3020234789) (lf 3020234789)) (node (lf 69823216705583) (lf 1572928) (lf 69823216705583) (lf 69823216705583)) (lf 136904298930391)) (node (node (lf 46730922074131) (lf 974935) (lf 46730922074131) (lf 46730922074131)) (node (lf 129754184654988) (lf 3195205) (lf 129754184654988) (lf 129754184654988)) (node (lf 1581121) (lf 138554572243056) (lf 1581121) (lf 1581121)) (lf 139103053717709)) (node (node (lf 17593863946260) (lf 2089087) (lf 17593863946260) (lf 17593863946260)) (node (lf 483379) (lf 94568200896536) (lf 483379) (lf 483379)) (lf 128106595147913) (lf 7449944135)) (node (node (lf 6375596059) (lf 141304224686273) (lf 6375596059) (lf 6375596059)) (node (lf 4501284809600976371738) (lf 136350985551916) (lf 4501284809600976371738) (lf 4501284809600976371738)) (lf 50583239802900) (lf 62129722712109)))) (node (node (node (node (lf 2483101701) (lf 7584211051) (lf 2483101701) (lf 2483101701)) (node (lf 1318945) (lf 3195139) (lf 1318945) (lf 1318945)) (node (lf 1532058) (lf 123157516910646) (lf 1532058) (lf 1532058)) (lf 120960574849172)) (node (node (lf 1187857) (lf 974899) (lf 1187857) (lf 1187857)) (node (lf 3691323431) (lf 3195163) (lf 3691323431) (lf 3691323431)) (node (lf 106115691405487) (lf 1736788) (lf 106115691405487) (lf 106115691405487)) (lf 8265118743802991411352)) (node (node (lf 14295441557) (lf 17181909208) (lf 14295441557) (lf 14295441557)) (node (lf 16040468655) (lf 3244363) (lf 16040468655) (lf 16040468655)) (lf 140750441808032) (lf 69825498701915)) (node (node (lf 972865490711134344) (lf 572024230268092478) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1499191) (lf 1245208) (lf 1499191) (lf 1499191)) (lf 7315497029) (lf 531485236149141542))) (node (node (node (lf 22541666230281) (lf 69826572574767) (lf 22541666230281) (lf 22541666230281)) (node (lf 10625612834976808763408) (lf 3326211) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 532525) (lf 138550679928886) (lf 532525) (lf 532525)) (lf 531476438915366934)) (node (node (lf 5436088337) (lf 67078128812082) (lf 5436088337) (lf 5436088337)) (node (lf 127555161366664) (lf 3178789) (lf 127555161366664) (lf 127555161366664)) (node (lf 106115691372703) (lf 139652339056726) (lf 106115691372703) (lf 106115691372703)) (lf 122060556427418)) (node (node (lf 47832447000599) (lf 8523833451) (lf 47832447000599) (lf 47832447000599)) (node (lf 106114751783085) (lf 3277149) (lf 106114751783085) (lf 106114751783085)) (lf 1459212463857246212) (lf 12913153249393756520478)) (node (node (lf 14698373275) (lf 140754602934462) (lf 14698373275) (lf 14698373275)) (node (lf 531458844581576726) (lf 139648178307096) (lf 531458844581576726) (lf 531458844581576726)) (lf 62128917192777) (lf 8121032745))) (node (node (node (lf 92919001391241) (lf 508967238281003088) (lf 92919001391241) (lf 92919001391241)) (node (lf 12953329817) (lf 3162383) (lf 12953329817) (lf 12953329817)) (node (lf 1564735) (lf 131953878499386) (lf 1564735) (lf 1564735)) (lf 119311441764553)) (node (node (lf 3025491222364862709779) (lf 1040503) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 7315234853) (lf 3244349) (lf 7315234853) (lf 7315234853)) (node (lf 140200551866551) (lf 2031736) (lf 140200551866551) (lf 140200551866551)) (lf 12839492374438441861196)) (node (node (lf 118209782161559) (lf 17181941996) (lf 118209782161559) (lf 118209782161559)) (node (lf 106114751733905) (lf 3252619) (lf 106114751733905) (lf 106114751733905)) (lf 1638599) (lf 53332622934048)) (node (node (lf 4228128799) (lf 141304224751857) (lf 4228128799) (lf 4228128799)) (node (lf 12752183446) (lf 138549740404776) (lf 12752183446) (lf 12752183446)) (lf 5704933395) (lf 136904835670185))) (node (node (node (lf 13758734477) (lf 132507192107241) (lf 13758734477) (lf 13758734477)) (node (lf 2751766533) (lf 3326223) (lf 2751766533) (lf 2751766533)) (node (lf 69823216705567) (lf 136352327729216) (lf 69823216705567) (lf 69823216705567)) (lf 136903762043081)) (node (node (lf 5704425491) (lf 974903) (lf 5704425491) (lf 5704425491)) (node (lf 3288719399) (lf 3342661) (lf 3288719399) (lf 3288719399)) (node (lf 141300197744801) (lf 138555109113976) (lf 141300197744801) (lf 141300197744801)) (lf 14832804045)) (node (node (lf 13745371906056) (lf 69827243663423) (lf 13745371906056) (lf 13745371906056)) (node (lf 3959873587) (lf 100065759117336) (lf 3959873587) (lf 3959873587)) (lf 128107668906181) (lf 7449665575)) (node (node (lf 4228112407) (lf 141304224555201) (lf 4228112407) (lf 4228112407)) (node (lf 12752216218) (lf 139649520484396) (lf 12752216218) (lf 12752216218)) (lf 46734747664404) (lf 62129722466349)))) (node (node (node (node (lf 4630683653) (lf 69826572574827) (lf 4630683653) (lf 4630683653)) (node (lf 53328528793625) (lf 3227907) (lf 53328528793625) (lf 53328528793625)) (node (lf 532539) (lf 1490998) (lf 532539) (lf 532539)) (lf 1761367)) (node (node (lf 2214731785) (lf 1007699) (lf 2214731785) (lf 2214731785)) (node (lf 26940786663461) (lf 3326235) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691405471) (lf 1753174) (lf 106115691405471) (lf 106115691405471)) (lf 6376104027)) (node (node (lf 1237015) (lf 16712007896) (lf 1237015) (lf 1237015)) (node (lf 62125695672361) (lf 3260747) (lf 62125695672361) (lf 62125695672361)) (lf 1613893) (lf 69825498701911)) (node (node (lf 1270064574955216914) (lf 572022031244836926) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 34638307680279) (lf 131951596797976) (lf 34638307680279) (lf 34638307680279)) (lf 15906480325) (lf 8121098345))) (node (node (node (lf 40134926082057) (lf 8523735087) (lf 40134926082057) (lf 40134926082057)) (node (lf 10625756967207516225552) (lf 3350935) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1024065) (lf 139650191573046) (lf 1024065) (lf 1024065)) (lf 531476438915268630)) (node (node (lf 11879587985) (lf 8523817079) (lf 11879587985) (lf 11879587985)) (node (lf 1342130966160048171) (lf 3244331) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 140200686117047) (lf 1835104) (lf 140200686117047) (lf 140200686117047)) (lf 1810525)) (node (node (lf 10256777031044749778962) (lf 8523833435) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 106114751783081) (lf 3211615) (lf 106114751783081) (lf 106114751783081)) (lf 117111747322053) (lf 1843297)) (node (node (lf 120957017735316) (lf 141304359002361) (lf 120957017735316) (lf 120957017735316)) (node (lf 531454995955236886) (lf 94569274638376) (lf 531454995955236886) (lf 531454995955236886)) (lf 62128917192721) (lf 66528037642313))) (node (node (node (lf 110511187435657) (lf 508967238281003056) (lf 110511187435657) (lf 110511187435657)) (node (lf 12953329809) (lf 3211535) (lf 12953329809) (lf 12953329809)) (node (lf 69823350956087) (lf 139650460008506) (lf 69823350956087) (lf 69823350956087)) (lf 136903762043093)) (node (node (lf 1220629) (lf 8523800663) (lf 1220629) (lf 1220629)) (node (lf 11812577420) (lf 3350935) (lf 11812577420) (lf 11812577420)) (node (lf 140200551833775) (lf 2064508) (lf 140200551833775) (lf 140200551833775)) (lf 16980353243)) (node (node (lf 118209782210711) (lf 17181941980) (lf 118209782210711) (lf 118209782210711)) (node (lf 132504104607913) (lf 3187075) (lf 132504104607913) (lf 132504104607913)) (lf 1646665) (lf 53332622835744)) (node (node (lf 6375612447) (lf 141304224751841) (lf 6375612447) (lf 6375612447)) (node (lf 1531963) (lf 1409068) (lf 1531963) (lf 1531963)) (lf 1744981) (lf 131957033337000))) (node (node (node (lf 253969) (lf 132507192074417) (lf 253969) (lf 253969)) (node (lf 1315075283132653572) (lf 3211543) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 69823216672815) (lf 138551351017536) (lf 69823216672815) (lf 69823216672815)) (lf 136903762043033)) (node (node (lf 46730922074117) (lf 7986667575) (lf 46730922074117) (lf 46730922074117)) (node (lf 4228259887) (lf 3211591) (lf 4228259887) (lf 4228259887)) (node (lf 106115624206496) (lf 139654620758136) (lf 106115624206496) (lf 106115624206496)) (lf 16980353237)) (node (node (lf 17593863946248) (lf 572024230805094494) (lf 17593863946248) (lf 17593863946248)) (node (lf 3691405331) (lf 102264782405656) (lf 3691405331) (lf 3691405331)) (lf 181426532859980) (lf 64878568865862)) (node (node (lf 6375596055) (lf 9482770506747171700960) (lf 6375596055) (lf 6375596055)) (node (lf 1556667) (lf 105565330604086) (lf 1556667) (lf 1556667)) (lf 50583239688212) (lf 139104396091597)))) (node (node (node (node (lf 4630814725) (lf 8523751535) (lf 4630814725) (lf 4630814725)) (node (lf 35736342700049) (lf 3252619) (lf 35736342700049) (lf 35736342700049)) (node (lf 483373) (lf 131953610063926) (lf 483373) (lf 483373)) (lf 47834326425623)) (node (node (lf 3288473609) (lf 1007667) (lf 3288473609) (lf 3288473609)) (node (lf 468400752277356552) (lf 3178785) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 140200686117051) (lf 136353804124246) (lf 140200686117051) (lf 140200686117051)) (lf 4501428942933745877018)) (node (node (lf 30238247673875) (lf 140754200363224) (lf 30238247673875) (lf 30238247673875)) (node (lf 91880723694654925561987088) (lf 3342667) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 46734412128261) (lf 53332690001951)) (node (node (lf 1270064576834289691) (lf 140754603065566) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 34638307581975) (lf 136349643374616) (lf 34638307581975) (lf 34638307581975)) (lf 15906611405) (lf 7584161865))) (node (node (node (lf 9740205143287027277828) (lf 16108085422) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12953329823) (lf 3178761) (lf 12953329823) (lf 12953329823)) (node (lf 1024045) (lf 105565599039546) (lf 1024045) (lf 1024045)) (lf 122610110881943)) (node (node (lf 1812111379) (lf 991351) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 3178801) (lf 1417261) (lf 1417261)) (node (lf 105015911309487) (lf 138553498501216) (lf 105015911309487) (lf 105015911309487)) (lf 53332555817045)) (node (node (lf 10256777044239291965458) (lf 8523833403) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 106114751766697) (lf 3277151) (lf 106114751766697) (lf 106114751766697)) (lf 13691846853) (lf 53332690051105)) (node (node (lf 120957017735308) (lf 141304359002305) (lf 120957017735308) (lf 120957017735308)) (node (lf 12752183446) (lf 102265856147496) (lf 12752183446) (lf 12752183446)) (lf 5839167571) (lf 66528037642281))) (node (node (node (lf 109961364504713) (lf 508967238012370992) (lf 109961364504713) (lf 109961364504713)) (node (lf 106113677861009) (lf 3244303) (lf 106113677861009) (lf 106113677861009)) (node (lf 69823216705591) (lf 117660629778496) (lf 69823216705591) (lf 69823216705591)) (lf 119311441764505)) (node (node (lf 1677893651) (lf 8523800631) (lf 1677893651) (lf 1677893651)) (node (lf 15839109260) (lf 3178821) (lf 15839109260) (lf 15839109260)) (node (lf 140200551833759) (lf 2080894) (lf 140200551833759) (lf 140200551833759)) (lf 139103322218709)) (node (node (lf 1253401) (lf 16980476124) (lf 1253401) (lf 1253401)) (node (lf 450611) (lf 3219847) (lf 450611) (lf 450611)) (lf 468418346611146760) (lf 53332488618016)) (node (node (lf 2080595991) (lf 141304224751809) (lf 2080595991) (lf 2080595991)) (node (lf 8254873627) (lf 131952938975276) (lf 8254873627) (lf 8254873627)) (lf 50583239802948) (lf 1941613))) (node (node (node (lf 148437157003280) (lf 1007735) (lf 148437157003280) (lf 148437157003280)) (node (lf 30239724216359) (lf 3227927) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823216672799) (lf 139650862661696) (lf 69823216672799) (lf 69823216672799)) (lf 136904298930329)) (node (node (lf 5704458261) (lf 2039929) (lf 5704458261) (lf 5704458261)) (node (lf 7449468967) (lf 3342663) (lf 7449468967) (lf 7449468967)) (node (lf 140750441922736) (lf 139654889193596) (lf 140750441922736) (lf 140750441922736)) (lf 16980353229)) (node (node (lf 17593863929864) (lf 572024230805094462) (lf 17593863929864) (lf 17593863929864)) (node (lf 3959840787) (lf 105563317338136) (lf 3959840787) (lf 3959840787)) (lf 1786060) (lf 64878568865830)) (node (node (lf 3468267126628559306774) (lf 9482770506746634698944) (lf 3468267126628559306774) (lf 3468267126628559306774)) (node (lf 12752216218) (lf 116560447045686) (lf 12752216218) (lf 12752216218)) (lf 120960776315076) (lf 139104127393965)))))
set_option maxRecDepth 524288 in
private def p2070506 : Prog := (q (q (ReplayFast.packedGroup 6 0x5fe0aa81cf04aa06b4129824103ea06a410d834b02fe098a0c2c1cf068d053e0e78243041a066c190402d805a0d2a099c133039e090c11f810d0422061c0c282048267073c12181cd0482053c0f98057032a068c0d4810d020a0c4410882650266063a108c1a9032a073c1108255035a0b44082831104c6075609981d4829f073c12081a904ce07d4086810b066a0486108825304aa086c0a78120832b073c1218195021a0d1c1024267839e090c0cd820c829308e419540fb81f605220e7c267035209c40e74267835209b419a426584760c2a131c23b05fd08f611d8304842708e418b420d84720c92101c23b0405081611c8328840708e418041fd84760bf20f8c233058d079e17d810f067d0526188814906a506a6119833681b70c7c06d81a901ba09520f0c1070621075608280fd81fa0c420ccc029062104ee09d80f2830f0cec1978199065105fe11082d0814f09d4121400f8432029c1ae816b02da0a3c0074103844a0bda065c18703c102d60bf8103019602d2081c1cf00f902de081815e80fb040c0bf80b700fa0cd20e7c10d063106ee18c810d066905fe081801b02bd05360a681bb02fd06a613680d381a6094a081c06b0205053e0d4826681bb06d40af407581360a1201cc23700e900ce01c80dd006505260868148803b093400e412180fa07f2066c277019902560a78182811f092412e4029824203c2010c095011e0082013c02700520862040c093028500b60968141027e02040164025805200940ea4081810203ca0d2c095011e04a40d2418f84d6063c07941cb841608141a441b382d6079c10941a783e209120d2c2af027d05e60ff825682e7000c02f4167849609341a440df849a0972069c16704a9033606980df0252023c066813e81a70254069814282df09b412141618122018a0a4c109061d047615e81508237077c0ee80a10536054208cc235038a0972071c219042a05b40b4820281bf04a40a040d181a20d0a03ac12f00ea0d941a4409f81720064094813c811b081412f4055827a01541574087822e0ae2000c3350646000412a407d83fe057a000c001062101d608f811d0529000600082e2803f007c02dc17902c205ea00fc265059606ca005c0df003e098c16482cf039605bc151817902c206ca000c001020a0cdc137831880030aac000803f045a093c03e807500160ad402d805f010e023408b804704c2037c06c80e1013608f414182cd0395023617e827b060501d6116807d020a01d203ec24f00e601f402c4075845a093c06c80e10136027c03a82fd04f20c1c1b381cf05820232000c1050001037e0b881a502f1013e06f836080030004155401d82e206bc0e181a68003038c116824f007e0364070809b041a01d400e800b00b608ac0b781730002013a03ac24f00ea0b0402c807d0232023203ec24f00fa046a046c01f052a0adc141817302f205ec0b0814880eb093c039808d05520d84142407380e601d4130420d845a00fc12780d901c2026c1b482b5050e0b0414c81198232083412f4287807e08b415a836901b2038404d824f050e0d8c14a41cf85ae0a54141817302f206c40e7812f040a09721b4c24f0392046a1b3c24f02320d96105825e86c70a0c1b0c17304550a1e08c828704f20c6214cc29505320a0c0b9817902f606c40a4428784c2097c0e7817902e60cc4105828685570aac19a4353820a0c72155c2ab06650bde103823304b90b5e0b881af02f1046e08d82608257050c0a0812b055d0aae12a82ab020a0c4216ac24f05a50ae612782b885a708d41a942b98466081c12f42b58016022402f403382e6011c01941fd83fa0bda155c277063108260b9817881b709dc136831e80cb00c403282090099027e08b823701b604c4074809f06ad0a960908051827a0144157416582ce05940c140fb826603f2065c0cb01a2048c07d80208543035c075429f856a0a9214ec2d3053d04be16b812e85070b5c141429985ae0ae200fc2d5003d0a4e16a82a0803f0a4c00f4297852e007a098c0db0261098e14c801e80030004131829c85070a0c00041ef83de0cc2153c10906210a0606b80e8813b000404e828105aa0aaa02ac05501e5022e00f808b05260b54153435f840e077a168c03f02f10a661688298825304ac094802081330264178413781a6033209ac135026e0082028c05101e50d7616a828100010a461698290858f08ec186415d858e05721adc03f00bd0d66112817886af0124023828682af05ac0ab43558332090a11ec04b047a03aa07dc06901f50abe06880cb0041031e06382af003d0a5614a801e869f014c0c842c5833a090a160c00d00bd0a2602980f284cb057414482c483fb07f40af402d805a030c010426385ae0a0a10fc265043e098a111c223044e0982098c237022e03aa092c125004201a409880fe8427081c109412f85820572092c12f01f9010e021834e8247048c0924353838a09821a8c10d05d10d3e0de8180869b035c070434b825a09a2092c125004103360668020854705bc0bd4209853a0b5c15142038412080c1a4c01f02ba0a5416b82c0868f06f412a4345837a095a1a1c01901710a6e15f828d803e0a3414d42878002007c14182d705290a16000828705090b0e000815d050a0b4c161428b80020a3414542af85260b5415741bf837e057a1a0c1e50661) (ReplayFast.packedGroup 6 0x1f402482770666043400880d704f20cc4128801505c6010c00f80530621007e08680490022093c08b813106d2002c074808d004203e405682ad053a013c026401980d600640918100803b0c8407d816b003a009a007c0c5001d0036006803680330064037401b8036007a024c26f066d00f6119807a806f07b40ab4031837201ca014c26f010e0cda010c07700c9005e19082e3024e0cdc014801703ee06ca00bc02f00b600c401080170095009e0138036805305ac09c803d020e0c440148305010a0d3201ec03f010100160d78004804f0224013835a8073042c01e4013827a044c091801300c1007600e8215017602f40814037818e0862005c22d06cd001e0828049020608c4046800b01d2001c01c825f036200dc038403d815e00f2040c0af0101012e02582f480e705e417a402d805a0bd2028c05105e9016e04f82f480ab015417a403181a20bd200cc01905e900be06782f48037006c17a402b83fe0bd200fc0b905e9001e01f8225049605ec02d80070061002e00f800a803b02fc0608102800b05c40e1824d045a0974105801d00e60b5c04a802b052e00140178284811b092c046404386460c9402183348117022c078407b83d2081c0b5816d02d2025c0518109043e097405082250496059c0ee812f00f60472051c1e9040e05ac0b681c50392046a03dc1c700f5025e0e180de812b06bc0bb403d810200f41904071817e0d5a01ec323068e04ac191803d00e1023e01a8341040e03fc1a6403d807a0c8c18c80db0242033417a8107062200a4047830502260cdc05383248123081c1278118811f041c07e403d86660c8c01e8318810302041914085810a025a040c081068a05940de809481030c6401e8319019a020417a8107068a0d1c0fb827906620ccc0f6816b006a08640428305036600a418a408581620d32040c121063101c6100834480630b0c0ae8033053e03dc018807100cd01e6042811f00f101fe0f280e280f3012403c81c900fd018603080450209012e06480a88023012c008809301c9004604081bb014e0044040810f022e044c12c823f011e028c05a408f81aa023a008c0110102029c08a831d0126012a008c081014e0454008831c811f04940a0401182260044051833901aa0bca025c0910462071404780a7022e043c025814e812308c404080a7038a032c174404b838a012c0c681c5018607640ed809081cb029c08a831881ab035409e40a3814e071411880a2805700ac0e94081814e071411880810197012c061818b031a03b411281db0231020605381c504620204051c0a303d60244061c22901ca062a048c0ed0196030a040c011014e045c08a811301020c64178809105ca024c075409181220b8a040c2ef05ba0c3c18980d504f20202008c0a7038a00440f280e70211029e0e28231014e0b4a015c02b03a10486086812104a901e611b8078825709e40314125839a09f2090c1b70659043613d832c812309e406a809081ff02cc058821481d704f407f8069026d01ce0e4807303a5025e0598218812b055404a4091828604fc04b8122807b09dc1a34011846a0242001c003002100060d68000806f00f4075400b84be098405f800a806300dc018805881d7051c0be407980f201dc11180ea803f092400f410984660d7a082c0150541040e00a828081e70114079401f84960934112801f06b103c60d8816903ad03a612681c304c1029e113822501d2029c0c440dd8396059c12f40d38076082205ac2ef016a0bb203ec07d04a9030e115825b03bd029e0ed821e8123040c0c5406380c60c6203dc07b031501f606980dc80c70414188810b00a702d417a4015845e0052016c09305490056061801505ce01f4084823304760cf4184812d0511005603e8015048600b40ce80c300a6080c09680f0805b030c090802d00a70584099401580fa030c1388133029207c40ce80530322054c079813b025200540314043832e010a03ec0a700fa024406181fd040604840ce816f0219048611d82da821b0434132407d80fa029e095831a80fb024403e80a7024205640ce813502fe091a090c0a7030a09b409240a7842604140ea831080fb024406180a700fa048416f407d814e01f40928121826a04840a94135833a0d3a090c053033a03cc0a6813480fb01f4053c213014e043410240a78186029c136816f048206840fa810b0241029e11c82e080fb09b416280c300f902460f88091014e08cc19e40a78292029c0c2c19d00a60644122817f83e6054a053c0c30265024619981bb0122030c13a8355014e067c175823505c105861628148824b030c09240918122090c0ac819d02910566061807d05bd053e16c80b505b90246061809104fe04cc0a4819d00a606440d38152829b00540b0412586a20b7a048c0c304e604cc0a4819d00a609140c881f502b2018c061813304660c7c0828315012204920a4c233029104ce11982ea80fb0434085810505b201f416e412b821a042c08282f900fa0c42093c26f005904261178239064d03ee19881ed0641036e0c9814c819b09bc1a340c3845e0ccc0668233039e04cc06d824101f600b413281090622049c134813f043a073c099823301b603ec13281090622049c09f82690186083a07dc0fb03f9036e18f81e704760c340d2812a819b08cc09980db030a053c0bf80cd0479)) (q (ReplayFast.packedGroup 4 0x1413c8331009200d40c18181028a00341908193001d000603e827706660434024800504f20cc40298311001600541b480d900060c14128803f01c20004178802f002204f404180f300b1004608982b8800f000c182807d04ee0ccc13c8331021a03ec00b4001807e05d402b82b501360a5c142800101a50016001830500fa09dc199827906620434024825105c600b40498311000a010c16a811300a10016171800b002a0da40498005000e0154007c0910649001e09c81130252008c04580dc8007000c03e8277066604340248007007200fc1a68079016609e419882d7016201fa003c00303c20b8c03e82790092043413b8333000609440088043000e006400781b500250066047833080270b8c03e82790092043413b8333000609440088043000e06fc007c09300da01a409b8012800f0cc4178809903de0d3400280410076003c14581f903f60572001c07d04f20cc40018323000e00a41884007806202da001c07d04ee0ccc0868049003e09e41988251007e0d340018311022e04c40038047056a02240b9809c800701f413b8333021a012400f803f069a0b5c03c8279066204e412880f502220acc15882910526019c019807505e200bc00d815f036a01ac0d58257038207dc00c801d0106055402f80250005006e015801a803f) (q (ReplayFast.packedGroup 2 0xbc0038011027a020c077804500b2017401a8009030606040ad80aa8017000403e827706660434024800504f20cc40298311001600541b480d903de003c07082b501360a3415f800d0122081c01e8151042e02940f1400d856a0a3415d800d0296058c0d9400f80020c8c0de8053062201f413b8333021a) (ReplayFast.packedGroup 1 0x1066a043c000833500a60a9a000c06300060c14000810703310006001830500fa09e41988049000a015c029831100020c8c0de800b05e2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2070506 : (runProg 5 (evenMask 217) (s2070506,get4 s2070506 0) p2070506).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h50 h58 h64 h66 h73 h78 h92 h113 h114 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3927 u50 50) u114 114)
  have u67 := (R (R Z3928 u50 50) u114 114)
  have u33 := (R (R Z4091 u50 50) u114 114)
  have u97 := (R (R Z4092 u50 50) u114 114)
  have u39 := (R (R Z4120 u50 50) u114 114)
  have u103 := (R (R Z4121 u50 50) u114 114)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z811 81)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u90 := (R (R (R (R (R Z1336 u82 82) u89 89) u92 92) u94 94) u122 122)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u26 := (R (R (R Z4028 u50 50) u90 90) u114 114)
  have u51 := (R (R (R Z4153 u50 50) u114 114) u115 115)
  have good : Claims4 f s2070506 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R (R Z2802 u114 114) u117 117),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33)⟩,⟨(R u71 Z736 71),Z3317,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),Z4042,(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z1497 u85 85) u94 94) u125 125)⟩,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u57 Z2921 57),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u51 Z924 51),Z3441,(R u51 Z924 51),(R u51 Z924 51)⟩,⟨Z1580,(R (R Z4108 u50 50) u114 114),Z1580,Z1580⟩,Z2269⟩,⟨⟨(R u26 Z460 26),(R (R (R Z3100 u92 92) u122 122) u123 123),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u7 Z1149 7),Z3663,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z1655 u92 92) u94 94),Z2382⟩,⟨⟨(R Z593 u92 92),(R (R Z3234 u64 64) u191 191),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z3952,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,(R u37 Z1910 37),(R (R u51 (R Z2618 u49 49) 51) u179 179)⟩⟩,⟨⟨⟨Z141,(R u51 Z2813 51),Z141,Z141⟩,⟨Z776,Z3324,Z776,Z776⟩,⟨(R u30 (R u26 Z1507 26) 30),Z4047,(R u30 (R u26 Z1507 26) 30),(R u30 (R u26 Z1507 26) 30)⟩,(R (R Z2191 u44 44) u171 171)⟩,⟨⟨(R u7 Z341 7),(R u57 Z2928 57),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1017 u82 82) u83 83) u92 92),Z3471,(R (R (R Z1017 u82 82) u83 83) u92 92),(R (R (R Z1017 u82 82) u83 83) u92 92)⟩,⟨Z1584,Z4145,Z1584,Z1584⟩,(R u101 Z2304 101)⟩,⟨⟨Z499,(R u57 Z3106 57),Z499,Z499⟩,⟨Z1209,Z3742,Z1209,Z1209⟩,(R (R Z1735 u33 33) u50 50),Z2392⟩,⟨⟨(R u78 Z628 78),(R (R Z3259 u123 123) u125 125),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R (R Z1363 u28 28) u155 155),Z3958,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,Z2025,(R u51 Z2654 51)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z2859,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u78 Z795 78),Z3353,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u30 (R Z1524 u14 14) 30),(R (R Z4059 u50 50) u114 114),(R u30 (R Z1524 u14 14) 30),(R u30 (R Z1524 u14 14) 30)⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u1 Z398 1),(R u57 Z3003 57),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1087 30),Z3598,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1591,(R (R Z4154 u50 50) u114 114),Z1591,Z1591⟩,Z2340⟩,⟨⟨Z525,Z3158,Z525,Z525⟩,⟨Z1222,Z3823,Z1222,Z1222⟩,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z707 7),Z3297,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R (R Z1389 u83 83) u89 89) u92 92) u123 123),(R (R Z3993 u50 50) u114 114),(R (R (R (R Z1389 u83 83) u89 89) u92 92) u123 123),(R (R (R (R Z1389 u83 83) u89 89) u92 92) u123 123)⟩,(R u57 Z2070 57),Z2690⟩⟩,⟨⟨⟨(R u78 Z287 78),(R (R Z2885 u64 64) u184 184),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u26 Z875 26),Z3386,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1568,(R (R Z4073 u50 50) u114 114),Z1568,Z1568⟩,Z2255⟩,⟨⟨Z444,(R u57 (R u51 Z3013 51) 57),Z444,Z444⟩,⟨(R (R Z1128 u82 82) u94 94),Z3633,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z1606,Z4163,Z1606,Z1606⟩,Z2372⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z3211,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z3941,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,Z1854,(R u51 Z2600 51)⟩,⟨⟨(R u7 Z720 7),Z3305,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1473 u157 157),Z4014,(R Z1473 u157 157),(R Z1473 u157 157)⟩,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u51 Z2807 51),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z758,Z3319,Z758,Z758⟩,⟨(R (R (R (R Z1498 u85 85) u89 89) u94 94) u125 125),Z4043,(R (R (R (R Z1498 u85 85) u89 89) u94 94) u125 125),(R (R (R (R Z1498 u85 85) u89 89) u94 94) u125 125)⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨Z334,(R u57 Z2922 57),Z334,Z334⟩,⟨(R u51 Z926 51),Z3443,(R u51 Z926 51),(R u51 Z926 51)⟩,⟨Z1581,(R (R Z4134 u50 50) u114 114),Z1581,Z1581⟩,Z2271⟩,⟨⟨(R u78 Z479 78),(R (R (R Z3101 u92 92) u122 122) u123 123),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u71 Z1165 71),Z3665,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z1658 u92 92) u94 94),Z2385⟩,⟨⟨(R Z597 u92 92),(R (R Z3235 u64 64) u191 191),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1341,(R (R Z3954 u50 50) u114 114),Z1341,Z1341⟩,(R u37 Z1911 37),(R (R u51 Z2619 51) u179 179)⟩⟩,⟨⟨⟨Z158,Z2815,Z158,Z158⟩,⟨(R Z779 u14 14),Z3327,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u30 (R u26 Z1511 26) 30),Z4048,(R u30 (R u26 Z1511 26) 30),(R u30 (R u26 Z1511 26) 30)⟩,(R (R Z2193 u44 44) u171 171)⟩,⟨⟨(R u7 Z343 7),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u185 185),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1021 u83 83) u92 92),Z3488,(R (R Z1021 u83 83) u92 92),(R (R Z1021 u83 83) u92 92)⟩,⟨Z1585,Z4146,Z1585,Z1585⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z503,(R u57 Z3116 57),Z503,Z503⟩,⟨Z1210,Z3746,Z1210,Z1210⟩,(R (R Z1737 u33 33) u50 50),(R Z2404 u39 39)⟩,⟨⟨(R u78 Z635 78),(R (R Z3260 u123 123) u125 125),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1364 u28 28) u155 155),Z3959,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,Z2028,(R u51 Z2656 51)⟩⟩,⟨⟨⟨Z184,(R (R Z2880 u64 64) u184 184),Z184,Z184⟩,⟨(R u78 Z796 78),Z3382,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1553,Z4061,Z1553,Z1553⟩,Z2251⟩,⟨⟨(R Z410 u137 137),(R u57 (R u51 Z3010 51) 57),(R Z410 u137 137),(R Z410 u137 137)⟩,⟨(R u30 Z1094 30),Z3601,(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨Z1592,(R (R Z4155 u50 50) u114 114),Z1592,Z1592⟩,(R Z2353 u14 14)⟩,⟨⟨Z529,(R (R (R Z3206 u94 94) u122 122) u125 125),Z529,Z529⟩,⟨Z1225,Z3854,Z1225,Z1225⟩,(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z713 7),Z3301,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z3997,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩,(R u57 Z2074 57),Z2693⟩⟩,⟨⟨⟨(R u78 Z293 78),Z2886,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u26 Z878 26),Z3390,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1569,Z4076,Z1569,Z1569⟩,Z2257⟩,⟨⟨(R u26 Z450 26),(R u57 (R u51 Z3014 51) 57),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u7 Z1135 7),Z3641,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1642,Z4165,Z1642,Z1642⟩,(R u78 Z2373 78)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z3226,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨(R u57 Z1248 57),Z3943,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z1858,(R u51 Z2613 51)⟩,⟨⟨(R u7 Z722 7),Z3306,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1494 u85 85) u89 89) u94 94),Z4016,(R (R (R Z1494 u85 85) u89 89) u94 94),(R (R (R Z1494 u85 85) u89 89) u94 94)⟩,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z2808,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z765,Z3321,Z765,Z765⟩,⟨(R u30 (R u26 Z1501 26) 30),(R (R Z4044 u50 50) u114 114),(R u30 (R u26 Z1501 26) 30),(R u30 (R u26 Z1501 26) 30)⟩,Z2170⟩,⟨⟨(R u7 Z339 7),(R u57 Z2924 57),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z971,Z3449,Z971,Z971⟩,⟨Z1582,(R (R Z4141 u50 50) u114 114),Z1582,Z1582⟩,(R u37 Z2278 37)⟩,⟨⟨Z493,(R (R (R Z3102 u92 92) u122 122) u123 123),Z493,Z493⟩,⟨Z1195,Z3666,Z1195,Z1195⟩,Z1712,Z2388⟩,⟨⟨(R (R Z621 u5 5) u14 14),(R (R Z3236 u64 64) u191 191),(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,⟨Z1353,Z3956,Z1353,Z1353⟩,(R u101 Z1937 101),(R u51 Z2652 51)⟩⟩,⟨⟨⟨Z161,(R u51 Z2824 51),Z161,Z161⟩,⟨(R Z782 u14 14),Z3328,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u30 (R u26 Z1513 26) 30),Z4049,(R u30 (R u26 Z1513 26) 30),(R u30 (R u26 Z1513 26) 30)⟩,(R (R Z2195 u44 44) u171 171)⟩,⟨⟨(R u71 Z368 71),(R u57 Z3000 57),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1046 u5 5) u17 17),Z3521,(R (R Z1046 u5 5) u17 17),(R (R Z1046 u5 5) u17 17)⟩,⟨Z1586,(R (R Z4147 u50 50) u114 114),Z1586,Z1586⟩,Z2329⟩,⟨⟨(R Z515 u3 3),(R u57 Z3117 57),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1213,Z3752,Z1213,Z1213⟩,Z1749,Z2435⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z3291,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R (R Z1365 u28 28) u155 155),Z3980,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,Z2031,Z2664⟩⟩,⟨⟨⟨Z185,(R (R Z2881 u64 64) u184 184),Z185,Z185⟩,⟨(R u78 Z798 78),Z3384,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1560,Z4064,Z1560,Z1560⟩,Z2252⟩,⟨⟨Z440,(R u57 Z3011 57),Z440,Z440⟩,⟨(R (R (R Z1123 u82 82) u85 85) u94 94),Z3613,(R (R (R Z1123 u82 82) u85 85) u94 94),(R (R (R Z1123 u82 82) u85 85) u94 94)⟩,⟨Z1597,(R (R Z4156 u50 50) u114 114),Z1597,Z1597⟩,(R u78 Z2365 78)⟩,⟨⟨Z538,(R (R (R Z3207 u94 94) u122 122) u125 125),Z538,Z538⟩,⟨Z1226,Z3866,Z1226,Z1226⟩,Z1818,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z714 7),Z3302,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1447,(R (R Z4011 u50 50) u114 114),Z1447,Z1447⟩,Z2117,(R (R Z2696 u114 114) u115 115)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z2892,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z887 u17 17) u50 50),Z3424,(R (R Z887 u17 17) u50 50),(R (R Z887 u17 17) u50 50)⟩,⟨Z1571,Z4077,Z1571,Z1571⟩,Z2259⟩,⟨⟨Z455,(R u57 Z3015 57),Z455,Z455⟩,⟨(R u7 Z1137 7),Z3644,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1653 u92 92) u94 94),Z4166,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,(R u78 Z2374 78)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z3232 u64 64) u191 191),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨(R u57 Z1251 57),Z3944,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u51 (R Z2615 u49 49) 51) u179 179)⟩,⟨⟨(R u7 Z723 7),Z3311,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1495 u85 85) u89 89) u94 94) u125 125),Z4035,(R (R (R (R Z1495 u85 85) u89 89) u94 94) u125 125),(R (R (R (R Z1495 u85 85) u89 89) u94 94) u125 125)⟩,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R u51 Z2811 51),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z775,Z3322,Z775,Z775⟩,⟨(R u30 (R u26 Z1505 26) 30),Z4046,(R u30 (R u26 Z1505 26) 30),(R u30 (R u26 Z1505 26) 30)⟩,Z2185⟩,⟨⟨(R u7 Z340 7),(R u57 Z2925 57),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z996 u28 28) u148 148),Z3469,(R (R Z996 u28 28) u148 148),(R (R Z996 u28 28) u148 148)⟩,⟨Z1583,Z4144,Z1583,Z1583⟩,(R Z2299 u173 173)⟩,⟨⟨Z496,(R (R Z3103 u92 92) u123 123),Z496,Z496⟩,⟨Z1203,Z3670,Z1203,Z1203⟩,Z1730,Z2389⟩,⟨⟨(R (R Z623 u5 5) u14 14),(R (R Z3258 u123 123) u125 125),(R (R Z623 u5 5) u14 14),(R (R Z623 u5 5) u14 14)⟩,⟨Z1358,Z3957,Z1358,Z1358⟩,(R u101 Z1939 101),(R u51 Z2653 51)⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R (R Z2855 u103 103) u115 115) u117 117),(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u78 Z787 78),Z3351,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u30 (R u26 Z1518 26) 30),Z4050,(R u30 (R u26 Z1518 26) 30),(R u30 (R u26 Z1518 26) 30)⟩,Z2203⟩,⟨⟨(R u1 Z392 1),(R u57 (R u51 Z3001 51) 57),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1076,Z3545,Z1076,Z1076⟩,⟨Z1590,Z4151,Z1590,Z1590⟩,Z2330⟩,⟨⟨(R Z519 u3 3),(R u57 Z3118 57),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1219,Z3754,Z1219,Z1219⟩,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2439⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z3294,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R (R (R Z1388 u83 83) u89 89) u92 92),Z3983,(R (R (R Z1388 u83 83) u89 89) u92 92),(R (R (R Z1388 u83 83) u89 89) u92 92)⟩,(R u57 Z2067 57),Z2665⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z2884 u64 64) u184 184),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z801,Z3385,Z801,Z801⟩,⟨Z1566,Z4071,Z1566,Z1566⟩,Z2253⟩,⟨⟨(R u26 Z443 26),(R u57 Z3012 57),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R (R (R Z1127 u82 82) u85 85) u94 94),Z3632,(R (R (R Z1127 u82 82) u85 85) u94 94),(R (R (R Z1127 u82 82) u85 85) u94 94)⟩,⟨Z1598,(R (R Z4157 u50 50) u114 114),Z1598,Z1598⟩,Z2367⟩,⟨⟨Z546,(R (R (R Z3209 u94 94) u122 122) u125 125),Z546,Z546⟩,⟨(R u57 (R u26 Z1239 26) 57),Z3868,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,(R (R Z1844 u44 44) u164 164),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z716 7),Z3303,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u30 Z1457 30),Z4013,(R u30 Z1457 30),(R u30 Z1457 30)⟩,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2753⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u57 Z2919 57),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z922,Z3425,Z922,Z922⟩,⟨Z1572,Z4078,Z1572,Z1572⟩,Z2268⟩,⟨⟨(R u26 Z456 26),Z3052,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u7 Z1148 7),Z3651,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1654 u92 92) u94 94),Z4167,(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩,(R u78 Z2375 78)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z3233 u64 64) u191 191),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u57 Z1254 57),Z3945,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),(R (R u51 (R Z2616 u49 49) 51) u179 179)⟩,⟨⟨(R Z728 u143 143),Z3314,(R Z728 u143 143),(R Z728 u143 143)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z4041,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,(R (R Z2164 u105 105) u122 122),Z2799⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2070506 ok2070506)
