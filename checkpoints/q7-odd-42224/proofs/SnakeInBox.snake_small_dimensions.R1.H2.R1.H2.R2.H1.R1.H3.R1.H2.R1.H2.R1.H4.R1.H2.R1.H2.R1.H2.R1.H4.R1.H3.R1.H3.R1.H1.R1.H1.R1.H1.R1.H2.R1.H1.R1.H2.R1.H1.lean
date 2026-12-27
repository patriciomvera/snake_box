import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2460461 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16912449600) (lf 286725) (lf 286725)) (lf 35737416605713) (lf 105181121517887267174711324) (lf 8523833403)) (node (node (lf 1269909) (lf 138553766936676) (lf 1269909) (lf 1269909)) (lf 55531042054213) (lf 9445746397716005191888) (lf 3350935)) (node (lf 6375596059) (lf 7315628109) (lf 132506789404873) (lf 3244381)) (node (lf 1450149) (lf 119311307530437) (lf 62129856929895) (lf 117658213859356))) (node (node (node (lf 40133852274697) (lf 123158724870216) (lf 40133852274697) (lf 40133852274697)) (lf 1351829) (lf 139103053717661) (lf 68727664771132)) (node (lf 30238650343447) (lf 98530627489893313900199942) (lf 15772475619) (lf 3227927)) (node (lf 35736342749209) (lf 647239) (lf 16846266603) (lf 3342703)) (node (lf 102266259734699) (lf 9076798002144061571270) (lf 140203907735727) (lf 117659287601196))) (node (node (node (lf 647185) (lf 16107044943) (lf 647185) (lf 647185)) (lf 35738222026797) (lf 105784551419033653416149022) (lf 8523726942)) (node (lf 50031738724379) (lf 468418346611163144) (lf 1062977070777794724) (lf 3260715)) (node (lf 123705863938193) (lf 101553901283135817486237712) (lf 68727060930637) (lf 15435874311)) (node (lf 3984766962290204688396) (lf 8255152219) (lf 141303419314353) (lf 15033172022))) (node (node (node (lf 3288473609) (lf 123159664394326) (lf 3288473609) (lf 3288473609)) (lf 139650795946142) (lf 53332689952801) (lf 141304358904033)) (node (lf 3394471143134332141588) (lf 876623) (lf 9076870068535266164902) (lf 3293511)) (node (lf 1315106069726666786) (lf 14430150867) (lf 139104396091621) (lf 15033171992)) (node (lf 7449485359) (lf 53332555816989) (lf 2023635) (lf 126456320278586)))) (node (node (node (node (lf 2483101701) (lf 14362001475) (lf 2483101701) (lf 2483101701)) (lf 11215908654132681342992) (lf 123709890977949) (lf 16980599019)) (node (node (lf 115459056910484) (lf 138553901154406) (lf 115459056910484) (lf 115459056910484)) (lf 55531042021381) (lf 9445746397715736690848) (lf 3326217)) (node (lf 10805829783) (lf 14832771277) (lf 16175145189) (lf 3277151)) (node (lf 1908913) (lf 990910679573217428) (lf 62129856897071) (lf 131951865233436))) (node (node (node (lf 1155085) (lf 138551887888456) (lf 1155085) (lf 1155085)) (lf 3691397142) (lf 9298167940976811344028) (lf 141304224768221)) (node (lf 10256777031044749778950) (lf 117661570236615) (lf 486445941139456068) (lf 3326235)) (node (lf 35736342732825) (lf 1695943) (lf 15772442795) (lf 196615)) (node (lf 1417261) (lf 9076798002144061472918) (lf 9372022478413690945710) (lf 131952938975276))) (node (node (node (lf 9961593105864873607174) (lf 16912449615) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 68723570860077) (lf 123710025195735) (lf 141304358756543)) (node (lf 102815008792731) (lf 128107668906183) (lf 61029808136231) (lf 3309873)) (node (lf 123156108116112) (lf 132506252353741) (lf 68726792429613) (lf 17046683655)) (node (lf 95119232770189) (lf 6376087579) (lf 9445818464107209818288) (lf 983094))) (node (node (node (lf 5436219409) (lf 14362280022) (lf 5436219409) (lf 5436219409)) (lf 4362567712) (lf 53332622835744) (lf 141304291786976)) (node (lf 121506840682645) (lf 1695949) (lf 66527500755045) (lf 3244363)) (node (lf 15369347237) (lf 1761491) (lf 139104396091565) (lf 983064)) (node (lf 12819243183) (lf 53332555767885) (lf 137455464104146) (lf 139650460008506)))) (node (node (node (node (lf 4630814725) (lf 16107044931) (lf 4630814725) (lf 4630814725)) (lf 16174686383) (lf 123709890928845) (lf 17114816731)) (node (node (lf 46730922074117) (lf 139654083887216) (lf 46730922074117) (lf 46730922074117)) (lf 125908377215173) (lf 7181475939) (lf 3244303)) (node (lf 12819095707) (lf 15906480325) (lf 7449976939) (lf 3342691)) (node (lf 32438613270563) (lf 1761367) (lf 69826438291503) (lf 11543167020))) (node (node (node (lf 95118293082253) (lf 14362001487) (lf 95118293082253) (lf 95118293082253)) (lf 549472143847866410) (lf 69825498701915) (lf 140754468946140)) (node (lf 13745439023113) (lf 44535120453701) (lf 486445941139210276) (lf 3227941)) (node (lf 53330676293661) (lf 53331750395977) (lf 68727060930667) (lf 12482723847)) (node (lf 33538124898341) (lf 123709622509769) (lf 62129856716849) (lf 12482723894))) (node (node (node (lf 1695903) (lf 117661971955796) (lf 1695903) (lf 1695903)) (lf 68723839311901) (lf 123710025162911) (lf 9445881521099734106334)) (node (lf 12550660251) (lf 8560226109437932765320) (lf 495452590436827174) (lf 3277117)) (node (lf 2886000675) (lf 132505178546321) (lf 110016824881924623630434348) (lf 12482723864)) (node (lf 792728653582860428) (lf 14832853203) (lf 1007699) (lf 12482797626))) (node (node (node (lf 11879456909) (lf 126458870415456) (lf 11879456909) (lf 11879456909)) (lf 565315) (lf 141302345490653) (lf 3195139)) (node (lf 990879889489084556) (lf 1925327) (lf 66527500755017) (lf 3178833)) (node (lf 56628540203047) (lf 51132995624981) (lf 130307497500845) (lf 10469425180)) (node (lf 16040452267) (lf 53332555702301) (lf 139654554501334) (lf 1695808)))) (node (node (node (node (lf 319495) (lf 13422420040) (lf 319495) (lf 319495)) (lf 16174686353) (lf 123709890863261) (lf 2072701)) (node (lf 14295474325) (lf 125358554284229) (lf 7181459491) (lf 3195157)) (node (lf 14966841503) (lf 15906480269) (lf 7449960491) (lf 3211631)) (node (lf 10994736874783114616866) (lf 51682885648406) (lf 132507192090855) (lf 109962706092076))) (node (node (node (lf 112160656195725) (lf 15301640271) (lf 112160656195725) (lf 112160656195725)) (lf 104466155389082) (lf 69825364451415) (lf 69827243663455)) (node (lf 13745371906056) (lf 57729796874249) (lf 1062977070778040516) (lf 3227943)) (node (lf 53330676293649) (lf 62128917192777) (lf 68726792478765) (lf 14227767303)) (node (lf 59927477755949) (lf 123159866671304) (lf 508967238012370992) (lf 647222))) (node (node (node (lf 1140957193) (lf 131955623329876) (lf 1140957193) (lf 1140957193)) (lf 11658900734477227884572) (lf 9371954918371161129118) (lf 9445881518900173848766)) (node (lf 33537319477269) (lf 630851) (lf 9076870068535266394310) (lf 3195205)) (node (lf 1351717) (lf 5839167571) (lf 132507057873069) (lf 647192)) (node (lf 1062946280693858444) (lf 9224371956933029675162) (lf 679987) (lf 116560715481146))) (node (node (node (lf 14027071633) (lf 139653010145376) (lf 14027071633) (lf 14027071633)) (lf 1613893) (lf 141302345474265) (lf 3260675)) (node (lf 2214846491) (lf 5436448837) (lf 66528037642313) (lf 3195219)) (node (lf 15436464295) (lf 50583239802900) (lf 9298240007368015970476) (lf 109961632350236)) (node (lf 1450033) (lf 68725718556701) (lf 8389615707) (lf 15301640256))))) (node (node (node (node (node (lf 286727) (lf 17046683712) (lf 286727) (lf 286727)) (lf 62126769446957) (lf 105181121531399715324264476) (lf 8255266875)) (node (node (lf 1728661) (lf 139653278580836) (lf 1728661) (lf 1728661)) (lf 46734143692805) (lf 8302034753247350751392) (lf 3178761)) (node (lf 6375596055) (lf 6241755149) (lf 16175145191) (lf 3277149)) (node (lf 1351817) (lf 121510599237829) (lf 69826572574827) (lf 123155772080156))) (node (node (node (lf 9739988966106397196292) (lf 125357748158536) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1343636) (lf 139103053652125) (lf 563017030879117372)) (node (lf 47830836387863) (lf 98531217785703672605851654) (lf 128658297356515) (lf 3277079)) (node (lf 53328528793625) (lf 778319) (lf 15906726059) (lf 3252619)) (node (lf 128654538801323) (lf 8191327264458147414166) (lf 140203773485287) (lf 123156845821996))) (node (node (node (lf 385055) (lf 16107823216) (lf 385055) (lf 385055)) (lf 35738222026781) (lf 105785658228184424664121374) (lf 141304358953151)) (node (lf 1270046982769180699) (lf 468418346611146760) (lf 1892455) (lf 3309867)) (node (lf 88521290514576) (lf 101553901350691461298487312) (lf 68727060930605) (lf 16107044871)) (node (lf 3984766960640735870988) (lf 6241869851) (lf 9445818464107210014928) (lf 15301640246))) (node (node (node (lf 5435957257) (lf 125358687682646) (lf 5435957257) (lf 5435957257)) (lf 35738221944865) (lf 53332622934096) (lf 141304224686305)) (node (lf 88521223397525) (lf 745539) (lf 9076870067985174806694) (lf 3342663)) (node (lf 1417381) (lf 14698586323) (lf 132507057823949) (lf 15301640216)) (node (lf 3154468903) (lf 68725718605909) (lf 2056419) (lf 131953878499386)))) (node (node (node (node (lf 4630585349) (lf 15033172035) (lf 4630585349) (lf 4630585349)) (lf 11216124826914795126800) (lf 139103053766869) (lf 16980599003)) (node (node (lf 1220629) (lf 139653412798566) (lf 1220629) (lf 1220629)) (lf 97926090784102505085681668) (lf 9445746396616225063072) (lf 3195149)) (node (lf 12819112095) (lf 15906513101) (lf 15638241481) (lf 3293535)) (node (lf 1908873) (lf 972894631594852500) (lf 69826572574767) (lf 10469965852))) (node (node (node (lf 24740957888517) (lf 139651399532616) (lf 24740957888517) (lf 24740957888517)) (lf 30239925518358) (lf 9298167940976408625308) (lf 141304224653533)) (node (lf 10256777044239291965446) (lf 126457663258823) (lf 486445941139456036) (lf 3178785)) (node (lf 53328528777241) (lf 1827023) (lf 9224444023324234498218) (lf 10469212167)) (node (lf 26941055131685) (lf 9076798001593970114710) (lf 1974385) (lf 11543707692))) (node (node (node (lf 1302673) (lf 16913129596) (lf 1302673) (lf 1302673)) (lf 68723570860061) (lf 140202833862875) (lf 140204578824383)) (node (lf 12550643867) (lf 114912455598217) (lf 495453140528414790) (lf 3326257)) (node (lf 2617548835) (lf 123709085556881) (lf 59930162339885) (lf 10469212184)) (node (lf 130303739125925) (lf 6107586587) (lf 9445818464106941382832) (lf 16912449590))) (node (node (node (lf 2951695242168969035784) (lf 138552827412566) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 35738154827808) (lf 53332488618016) (lf 141304157569248)) (node (lf 121506572181645) (lf 1794253) (lf 57731273498697) (lf 3260747)) (node (lf 1368103) (lf 1794259) (lf 132507057627309) (lf 16912449560)) (node (lf 16040468655) (lf 68725987057749) (lf 17114783975) (lf 548928)))) (node (node (node (node (lf 2508919334607006007301) (lf 983107) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 11879686289) (lf 139103322218709) (lf 17114816699)) (node (node (lf 46731190509573) (lf 16912449656) (lf 46731190509573) (lf 46731190509573)) (lf 125908377247941) (lf 6778806307) (lf 3260687)) (node (lf 14966579355) (lf 13758931085) (lf 7315742763) (lf 3178861)) (node (lf 58827831877675) (lf 52232641470487) (lf 110620845065368920025317422) (lf 102266124582956))) (node (node (node (lf 112710479126669) (lf 14362992726) (lf 112710479126669) (lf 112710479126669)) (lf 549472143847866394) (lf 69825498701911) (lf 139105000063196)) (node (lf 18143619768329) (lf 40136939708425) (lf 130307497681093) (lf 3309861)) (node (lf 35736342700049) (lf 62127843418185) (lf 62129722712109) (lf 524295)) (node (lf 59926403964965) (lf 123709622493385) (lf 62129722499121) (lf 524342))) (node (node (node (lf 1695919) (lf 123159530176596) (lf 1695919) (lf 1695919)) (lf 68723570745373) (lf 140202833862815) (lf 9445881521099734106302)) (node (lf 120409073901723) (lf 8560262142083443769480) (lf 131407277777123) (lf 3326269)) (node (lf 3422871587) (lf 132506252353681) (lf 110016824868412175078228012) (lf 524312)) (node (lf 1062946280693907620) (lf 16846135515) (lf 1007667) (lf 109963645616186))) (node (node (node (lf 14026940557) (lf 131956428636256) (lf 14026940557) (lf 14026940557)) (lf 581699) (lf 123710025212065) (lf 3219847)) (node (lf 990878240020267148) (lf 1925339) (lf 66528037642341) (lf 3211601)) (node (lf 10846928735012479320070) (lf 46734814781461) (lf 139104127393965) (lf 102265050841116)) (node (lf 12819226791) (lf 68725987057693) (lf 2056315) (lf 14227767360)))) (node (node (node (node (lf 581639) (lf 13893173320) (lf 581639) (lf 581639)) (lf 3959873587) (lf 139103322218653) (lf 68726792364093)) (node (lf 1745045) (lf 125358554316997) (lf 106993846205060452603936802) (lf 3227925)) (node (lf 1318945) (lf 8707854109071898083468) (lf 4501501009324950700074) (lf 3244399)) (node (lf 10994736881380318601250) (lf 47834259308566) (lf 140203907735787) (lf 11543371820))) (node (node (node (lf 112161729937549) (lf 15302516836) (lf 112161729937549) (lf 112161729937549)) (lf 137451705688234) (lf 52232909938719) (lf 69827176546398)) (node (lf 17593863946248) (lf 468418346611163204) (lf 1062977070778040484) (lf 3309863)) (node (lf 87046200935750735069642768) (lf 53331750363153) (lf 68727060930661) (lf 14362001415)) (node (lf 59927477723173) (lf 1794139) (lf 508966138500743216) (lf 1695798))) (node (node (node (lf 2214731789) (lf 14228062292) (lf 2214731789) (lf 2214731789)) (lf 140200551866543) (lf 1843297) (lf 9408965512754617893054)) (node (lf 51131384602653) (lf 745549) (lf 9076870068535266394278) (lf 3227973)) (node (lf 55528357404707) (lf 6107603027) (lf 139104127639781) (lf 1695768)) (node (lf 1433647) (lf 1810525) (lf 67076786634802) (lf 117660227125306))) (node (node (node (lf 14027202705) (lf 126459138850916) (lf 14027202705) (lf 14027202705)) (lf 46734412161093) (lf 141302345474257) (lf 3285391)) (node (lf 2214846487) (lf 6241787981) (lf 132506789404901) (lf 3293523)) (node (lf 1368229) (lf 46734747664404) (lf 9298226494919463764140) (lf 10469629980)) (node (lf 35737416622125) (lf 68725718491165) (lf 8389615675) (lf 15435874368))))) (node (node (node (node (node (lf 1161964990027055108) (lf 1695811) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 62125695672337) (lf 123709890978005) (lf 8255135803)) (node (node (lf 1269911) (lf 131956831289446) (lf 1269911) (lf 1269911)) (lf 55530236715013) (lf 9445746397716005191840) (lf 3211529)) (node (lf 423355959239458838) (lf 3984911095072614285324) (lf 15638257865) (lf 3211615)) (node (lf 1908901) (lf 119311307415701) (lf 62129856929839) (lf 125354795368476))) (node (node (node (lf 9740205138888510980100) (lf 126457259802696) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 30239992635415) (lf 9298167940976811344076) (lf 68726725247036)) (node (lf 47832447000599) (lf 98531217821735768159698950) (lf 1876069) (lf 3195163)) (node (lf 53330676293663) (lf 909391) (lf 16040943843) (lf 3187075)) (node (lf 128655344107691) (lf 9076798002144061571222) (lf 8855513644349823500462) (lf 125355869110316))) (node (node (node (lf 647199) (lf 983119) (lf 647199) (lf 647199)) (lf 68723839311931) (lf 105785658228184424395685918) (lf 141304358887647)) (node (lf 1270064574955225115) (lf 114912455614661) (lf 61029808365639) (lf 3178801)) (node (lf 123156108132508) (lf 123709085556937) (lf 62129722466349) (lf 983047)) (node (lf 3984766962290204639244) (lf 6376087635) (lf 9445818464107210014896) (lf 15435874358))) (node (node (node (lf 3288604689) (lf 126458199326806) (lf 3288604689) (lf 3288604689)) (lf 35738154827808) (lf 436900847076114464) (lf 141304291885296)) (node (lf 121506572230805) (lf 876635) (lf 1908841) (lf 3162443)) (node (lf 15369347237) (lf 1745107) (lf 132507057823917) (lf 15435874328)) (node (lf 7449468971) (lf 51133398294557) (lf 2056403) (lf 12483231802)))) (node (node (node (node (lf 2483200005) (lf 15301640259) (lf 2483200005) (lf 2483200005)) (lf 11879702701) (lf 121510733455517) (lf 16980598971)) (node (node (lf 15944596496389) (lf 16107110512) (lf 15944596496389) (lf 15944596496389)) (lf 117111747322053) (lf 1859683) (lf 3162383)) (node (lf 14966595743) (lf 14027432077) (lf 16175145161) (lf 3318163)) (node (lf 1044931881714614408) (lf 990909030104334484) (lf 69826438324327) (lf 138548935098396))) (node (node (node (lf 42334217805837) (lf 14227767375) (lf 42334217805837) (lf 42334217805837)) (lf 3691298838) (lf 1826911) (lf 1153060609606910172)) (node (lf 14362591383) (lf 126458200178887) (lf 468429893160960036) (lf 3178789)) (node (lf 35736342732817) (lf 1958095) (lf 1941613) (lf 11543085063)) (node (lf 33538393350187) (lf 123709622509781) (lf 62129856946257) (lf 138550008840236))) (node (node (node (lf 1433745) (lf 17046683727) (lf 1433745) (lf 1433745)) (lf 35738221912093) (lf 123710025195679) (lf 140204578693311)) (node (lf 14698127515) (lf 8560262142083443769540) (lf 495453140528414758) (lf 3195197)) (node (lf 2885984291) (lf 132506252353737) (lf 68726792233005) (lf 11543085080)) (node (lf 130303739125901) (lf 4501428942933745877018) (lf 9445818463007429755056) (lf 17046683702))) (node (node (node (lf 9731940489) (lf 139652339056726) (lf 9731940489) (lf 9731940489)) (lf 4362469408) (lf 123710025212121) (lf 3162371)) (node (lf 720662262378037388) (lf 1925325) (lf 66528037642343) (lf 3293515)) (node (lf 30239724199971) (lf 1744981) (lf 139104127590605) (lf 17046683672)) (node (lf 11745452199) (lf 53332555767837) (lf 17114783959) (lf 13422362688)))) (node (node (node (node (lf 73735) (lf 16912449603) (lf 73735) (lf 73735)) (lf 16174686381) (lf 123709890928797) (lf 16846250171)) (node (node (lf 1243008891927830532) (lf 17046683768) (lf 1243008891927830532) (lf 1243008891927830532)) (lf 116561924391109) (lf 7181492323) (lf 3293455)) (node (lf 12819095703) (lf 15906611405) (lf 7449960547) (lf 3309933)) (node (lf 58827831861283) (lf 52232641372183) (lf 110621361578709332567638062) (lf 11543248940))) (node (node (node (lf 112711552868493) (lf 15033172047) (lf 112711552868493) (lf 112711552868493)) (lf 549471593488007194) (lf 53332690001951) (lf 140754468831452)) (node (lf 18143619751945) (lf 57729259986953) (lf 130307766132933) (lf 3326245)) (node (lf 53328528744465) (lf 62128917192781) (lf 68726792478821) (lf 548871)) (node (lf 33538393350181) (lf 119311374647496) (lf 508967238281003088) (lf 548918))) (node (node (node (lf 113261375897744) (lf 125358553464916) (lf 113261375897744) (lf 113261375897744)) (lf 11658630518499585654812) (lf 140202699612375) (lf 9445881521099733975230)) (node (lf 14698373275) (lf 8560262142083443753096) (lf 131407143526599) (lf 3350935)) (node (lf 6644097059) (lf 8265082710607389065360) (lf 132507057873125) (lf 548888)) (node (lf 1062946280693907596) (lf 14832853147) (lf 811091) (lf 12482895930))) (node (node (node (lf 10805715081) (lf 15033368672) (lf 10805715081) (lf 10805715081)) (lf 680003) (lf 141302345490649) (lf 3227907)) (node (lf 990879889489035404) (lf 128657491869900) (lf 62129454227529) (lf 3244369)) (node (lf 10847144907794593103878) (lf 51132995510293) (lf 9298240007368016167084) (lf 10469507100)) (node (lf 16040452263) (lf 68725718556749) (lf 8523849851) (lf 14362001472)))) (node (node (node (node (lf 1122313) (lf 116561655005256) (lf 1122313) (lf 1122313)) (lf 3691405347) (lf 139103053717709) (lf 68727664902236)) (node (lf 14295474325) (lf 1630279) (lf 15504023779) (lf 3277077)) (node (lf 18144022470681) (lf 1695823) (lf 16040960235) (lf 3285391)) (node (lf 102816082665643) (lf 51682885550102) (lf 140203907735783) (lf 13892943916))) (node (node (node (lf 253969) (lf 15435874383) (lf 253969) (lf 253969)) (lf 137451705688218) (lf 69825364451359) (lf 8523825262)) (node (lf 17593863929864) (lf 360328107062231048) (lf 1044961022799544484) (lf 3326247)) (node (lf 87046201075363972919820304) (lf 62128917192721) (lf 62129722662989) (lf 15033171975)) (node (lf 2213825486369090469900) (lf 6376104027) (lf 141303419363565) (lf 14227767350))) (node (node (node (lf 5435957261) (lf 138552693194836) (lf 5435957261) (lf 5435957261)) (lf 140200551866527) (lf 53332690051153) (lf 141304359002353)) (node (lf 51131384569877) (lf 876621) (lf 8781695141208057757862) (lf 3211591)) (node (lf 55528357404677) (lf 6107619411) (lf 130307900350637) (lf 14227767320)) (node (lf 3288719403) (lf 53332555817045) (lf 2056439) (lf 123157785346106))) (node (node (node (lf 7674638256168252833928) (lf 131956697071716) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 55530505183301) (lf 141302345441489) (lf 3293443)) (node (lf 6375612447) (lf 7315529805) (lf 128108608659657) (lf 3178845)) (node (lf 1450151) (lf 414377900465750036) (lf 9298240007367613317292) (lf 13892812828)) (node (lf 62125695688749) (lf 105180088500219139439820828) (lf 8523833451) (lf 16107044928))))) (node (node (node (node (node (lf 1409359877) (lf 14227767363) (lf 1409359877) (lf 1409359877)) (lf 62126769446929) (lf 139103322218715) (lf 17114833147)) (node (node (lf 1728667) (lf 15436021862) (lf 1728667) (lf 1728667)) (lf 55531042086981) (lf 9445746397716005126304) (lf 3227913)) (node (lf 10805829787) (lf 14027432133) (lf 132506789388489) (lf 3244383)) (node (lf 1450121) (lf 990910679573217476) (lf 69826572574823) (lf 126454307012636))) (node (node (node (lf 13490069641) (lf 13422755912) (lf 13490069641) (lf 13490069641)) (lf 3691397158) (lf 8265136760400524181660) (lf 141304224768237)) (node (lf 47832447049751) (lf 127008023060679) (lf 59930162274341) (lf 3277083)) (node (lf 18143888220177) (lf 1712335) (lf 16040943787) (lf 3219847)) (node (lf 128655344124075) (lf 9076770979996205891734) (lf 9372026984762365821102) (lf 126455380754476))) (node (node (node (lf 647215) (lf 1695864) (lf 647215) (lf 647215)) (lf 33539064438813) (lf 105785658223678075989245982) (lf 141304358887615)) (node (lf 1270064576834289691) (lf 119310502125765) (lf 61029808365607) (lf 3211569)) (node (lf 123156108132496) (lf 132505178579145) (lf 68726792429645) (lf 16912449543)) (node (lf 130304007577771) (lf 8255168603) (lf 8892402629997261095088) (lf 16107044918))) (node (node (node (lf 5436088337) (lf 131955757547606) (lf 5436088337) (lf 5436088337)) (lf 4362567728) (lf 53332622934048) (lf 141304291885280)) (node (lf 121506572230797) (lf 12175328519692063703106) (lf 62129454243941) (lf 3195211)) (node (lf 1876133) (lf 14698602707) (lf 139104396091597) (lf 16107044888)) (node (lf 7449468967) (lf 68725718605853) (lf 1859795) (lf 138550948364346)))) (node (node (node (node (lf 4630683653) (lf 15435874371) (lf 4630683653) (lf 4630683653)) (lf 132503030849709) (lf 139103053766813) (lf 17114816747)) (node (node (lf 46731190542357) (lf 138554572243056) (lf 46731190542357) (lf 46731190542357)) (lf 125907840344261) (lf 6913040483) (lf 3211535)) (node (lf 10671579287) (lf 14832738501) (lf 1925227) (lf 3342687)) (node (lf 1400875) (lf 990910679573102740) (lf 69826438324271) (lf 139648446742556))) (node (node (node (lf 9887797121271134814221) (lf 14228774996) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 1531963) (lf 53332690034775) (lf 140754468946156)) (node (lf 18143619768341) (lf 1646665) (lf 486444291670442020) (lf 3195173)) (node (lf 53328528777233) (lf 1712209) (lf 62129722712165) (lf 442375)) (node (lf 59926672416811) (lf 119311441764553) (lf 62129856946225) (lf 139649520484396))) (node (node (node (lf 1695889) (lf 17047347326) (lf 1695889) (lf 1695889)) (lf 68723839311917) (lf 140202833862871) (lf 140203773386943)) (node (lf 120409073885339) (lf 7969930299079227113608) (lf 468430992672604198) (lf 3244349)) (node (lf 3422855203) (lf 123709085524113) (lf 110016382146554406048989228) (lf 442392)) (node (lf 130303739076749) (lf 14967087323) (lf 1007715) (lf 12482773050))) (node (node (node (lf 10805715085) (lf 125359358771296) (lf 10805715085) (lf 10805715085)) (lf 35738154827808) (lf 123710025212113) (lf 3187075)) (node (lf 990879889489084564) (lf 1794255) (lf 62129454243913) (lf 3342667)) (node (lf 56628540137507) (lf 51132995625029) (lf 139104127590573) (lf 94568469331996)) (node (lf 12819226795) (lf 68725987057741) (lf 16577781975) (lf 647232)))) (node (node (node (node (lf 188423) (lf 17046683715) (lf 188423) (lf 188423)) (lf 132503030833297) (lf 139103322218701) (lf 16846119099)) (node (node (lf 1286293) (lf 139654889193596) (lf 1286293) (lf 1286293)) (lf 125358017413317) (lf 6913024035) (lf 3326223)) (node (lf 14966579351) (lf 14832738445) (lf 8255299691) (lf 3162479)) (node (lf 10994520702001000833058) (lf 51682885648454) (lf 110621361574202983892762670) (lf 11543273516))) (node (node (node (lf 112711552966797) (lf 15034081376) (lf 112711552966797) (lf 112711552966797)) (lf 105015911211163) (lf 69825498701855) (lf 2089087)) (node (lf 17593863946260) (lf 44535120437257) (lf 130307497435301) (lf 3211559)) (node (lf 53330676293657) (lf 53331750395921) (lf 59930565189677) (lf 1695751)) (node (lf 59926672416805) (lf 123159866687688) (lf 508967238281003056) (lf 13422362678))) (node (node (node (lf 1187857) (lf 126458065109076) (lf 1187857) (lf 1187857)) (lf 11658900736126696767516) (lf 8265145767599913156766) (lf 9445881521099197104318)) (node (lf 1286173) (lf 647245) (lf 131407143526567) (lf 3178821)) (node (lf 3615787041520735256611) (lf 1728595) (lf 139104396091627) (lf 13422362648)) (node (lf 1062944631225090188) (lf 14967070875) (lf 811059) (lf 13893058618))) (node (node (node (lf 11879587985) (lf 138553498501216) (lf 11879587985) (lf 11879587985)) (lf 811075) (lf 141302345490641) (lf 3252619)) (node (lf 1302559) (lf 1679437) (lf 66527500738633) (lf 3342673)) (node (lf 15503581351) (lf 50583239802948) (lf 8855504637150434525356) (lf 10469531676)) (node (lf 16040583343) (lf 51132995575837) (lf 8389615723) (lf 15033172032)))) (node (node (node (node (lf 40133852209157) (lf 117661166649416) (lf 40133852209157) (lf 40133852209157)) (lf 3959840803) (lf 121510330736797) (lf 68727664902204)) (node (lf 1237015) (lf 56630687899719) (lf 15772459235) (lf 3211543)) (node (lf 35736342749213) (lf 663631) (lf 15906726115) (lf 3309935)) (node (lf 129205167038635) (lf 135804250415255) (lf 132507192058031) (lf 116559775957036))) (node (node (node (lf 385041) (lf 15436734566) (lf 385041) (lf 385041)) (lf 137451504222362) (lf 69825364418591) (lf 8523825246)) (node (lf 1269787) (lf 468414498119122952) (lf 1062975421309026468) (lf 3195179)) (node (lf 123705863954589) (lf 101553310987325458780586000) (lf 62129722662957) (lf 15301640199)) (node (lf 3984712917445207425036) (lf 6241869907) (lf 132507192107217) (lf 14362001462))) (node (node (node (lf 2214731785) (lf 139652204838996) (lf 2214731785) (lf 2214731785)) (lf 105015844126878) (lf 53332690051105) (lf 141304359002337)) (node (lf 3394345040695296950284) (lf 745551) (lf 9076843046387410583718) (lf 3227975)) (node (lf 1315075282931302404) (lf 12470404365078758056002) (lf 139104127639725) (lf 14362001432)) (node (lf 3288719399) (lf 68725987057755) (lf 2023651) (lf 125356808634426))) (node (node (node (lf 1237141) (lf 15301804132) (lf 1237141) (lf 1237141)) (lf 42336097181701) (lf 141302345441441) (lf 3326211)) (node (lf 2080595991) (lf 6241755205) (lf 15638257893) (lf 3195229)) (node (lf 1908903) (lf 50583239688212) (lf 1957999) (lf 116558702215196)) (node (lf 62126769446959) (lf 105181121531399715726917660) (lf 8523833435) (lf 983104))))))
set_option maxRecDepth 524288 in
private def p2460461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5644c24a0383ae05643038a03130a1e3a501c6070c1a1fa4049882b1006075c0ac8a030f9a27843b68749109a04a404780b7017a028400e8009031a14342828891111609b40b8820711e9280e303860d0fd205ac3e689e18436089a0ebc6071006213c4b8860d0fd2075c27989e083af181c401884f12e218343f481d713c322442b38a030f5e09044f0876d11c621e2502c13104dd278633189e09407181c049882b0a1a213c4b883470ace18343048163042a074c2e381f1034d075e30388030c1a1fa40eb853f0f5e058c111876d0cea025c3c741d78c0e200c42789710c1a1fa4255849311361ebc2b9816304461db404581d694030c2c184863488a30d641bc40938c0e200c303884f12e2024c441856d0c1a1fa42f18167097612fc2848313031222440ec845093db05a4111467789f612ea049c607012613dc44a436f867211aa049c2810c0e213c4b882f70c1a1fa440b8749109a18241b7815902c61ebc04984b10f1e14b429f88af112218d4331876d100621e412088e286df0a04303860d0fd2200c3e6876d0436089c1118607109e25c430687e90be6022c4f9837b06fe052c2ea836f0a5a075e33a878f03ae27b233ac24313fd024e4f984ad012617542488493000a0ddc33a83e50cee1ba637482e693ff04a413449fd891e12a24fdc31703b127e614084f5096127de09b80b693eb0fb44f449f3895a27c62ea837a93df0a044a149e985020dfa339c27906fd0c6e2f1850b0975076e27f84ba83af182442788af0c6a25c430c85f30bc6046c09b8121026621e43318891112a27a40eb84bf1106076c1bd828110560d1418d803708a3226c3d741db90f2035c17b884f102e1d24426835910da27bc1408289105600141a283b10ce20c6c241867300661144347805503b601224f7c35b0baa0dfc25483ff0a5e1bae381867b85ce19ec37541d784f20c4c1bd80f10bb202fc11982350482063c0eb87ae93d3178c27284f313d127b6134826d048207e43d789eb806e07624f4c4bb1105234e2f1849f11a618b24f3c62313cb173c25549e3833e075a4f0c6350c5e182446949df893a17bc15384fd09bd27762a188cc93b7005c00c822a93b312ac2e7861e93af0524317830f12e1273e20589ce93ab14ec30f49d385260e1a4e8c09b0719273e1b1838c939b127414884fd0979272e2cc84a109b1272608d8268938f093c30f49c586c60e1a108c21100a9270e2aa89c1893e12e24dfc5e30ca526f628685cc9377155c372c56705e919be33786e505cd0dbe2ed836f095126e624784aa936f081c4dac33d0b7526ce1568505055126c62fa861e92df14742d381f703e208ea0a4c6350c62155c2b3896e828b05140258148935f018402f826c935b144428a84a89357044c1eb845893530d641cc49a7857e018c15d49a58c0208c24d1c5d30c7d268642c866310a5267e2d082110b952676331894a93370d5c1d24999852212e24cbc5870b69265615383aa9327032c49449918102088a4c7c167130926362b982f493171b9c173498982ce088a4c3c163130b025c111498384821f9a4c0c877049e1e8a4bfc25b04ba01524bec44f0bda19524bdc42106c20e224bcc60d0c26225a4bbc261047925d6219863e92e7041c4b6c23d047e042c4b649718c1225be30582f492db07bc02a496b893a12e24b4c1690ade12ea4b3c1670522158426049658ac212ea4b1c52d07b618b24b0c2150ad217324afc481091604340a1495d8c0e18b24adc2a70bde0e9a4acc5f512af152430f495586ca0e2a4a9c5df0975254624784e90959253e0e881d3063200e24a6c1e9021601524a5c5690c5d25261b18388928f0a4425f49458c5e18d430488d492870d641bd494184a2189249fc44f127b17b41d2493b87da0dfa352c7270d4924e63ca82150ff924de2b7862e926b0594285818c8d7f1c9c35f444d889a0f62499c09b044524c614784be925f058c3d2492d869a0b4a495c82f00a924a61b28088924f197c3fb46c18d4e1c7436049258bda1942480c55b1201248e2c4858112430124173868f123f1c9c373491d86c209e41c543818bce0e0425e491b882a0e2248cc4210c61245e303862e922b059c4114913810208f2488c3ed0262119a487c5290945243630685e89217127427f84da9213161c2db4907885a18ea482c3610749240e2108632920315b417a48ff8832102417a48fd849e1fb247dc361074123e61b2838891ef0fe431048f58092009434687250d0523ce04e822291e30f6c31248ef8062076234bc6e30d030124340869691db0fcc23348eb8462187c0d7826691d309e41bd48e78aca05a425d48e5834e0752471c13704d123861a9848691bf0dac2f448dd87b202141d548db800a012433887270d1d236600286770ce9235e1b383aa91ab102c20e82f491a7101c20b82f491a3012c026825e919f022c11148cd8bf6187a465c3530432172a464c2e70dde231e00286810cfd231610a85c491870194460c049041622fe34687250d8922f60b181d8917708dc0ea48b9828204fc02a48b785020dda45ac4cd1167175c11348b1814a0e6a457c40f08460bd2456c1710b121332455c0a7086a22a61cc85d90451229e19a83f108d522961f0842f08cd228e3e284ed0f8d22861488386913f1f0c27987c6913b1f943d5888d1137090444cc20304cd) (q (ReplayFast.packedGroup 6 0x9a2585c8350cc62102584c8030cba1ff2583c56f0c652c160908103016d2c0e1ad83bd06f12c0630081030c7d2bfe07e863e827b299c09e4afd864a0c8c31d4afb84ea09dc2ed4af98c022bde21b863e958716ec2db833515852bd63008af38b1618f2578cae509620a1c37c4aef8afe136a576c53d0dd12bae04b878c95d3161c31d4ae788d216c43204ae58a5e12442554ae386b60f741bc44618b7211843204149908e0522570c48d09552b7e00e80bc95bb18242ad863295b70d645664ad9802e005405c4ad7868219bc3784ad58a3a1692569c28105852b4609b81290f052b3e3dd82f4959b023c1f68378959718044ba4ac98c022af2563c3dd07d21bba562c33b06622aca561c5830df12b0624e85bb0b7214b42bf84b909b209e455fc29d05752af62c3863c957719f436f82a295730a044f94ab78ad218d24c6c84713192ad602486930d861a9c0cc80c504692ace21884371241286e50d83aa95631e7437287a8955f18c43058635155b15cc2af8aab8fe20bd2554c3c901892a9e3eb898c8d830314360819893f314fc4fc4aa58c0218f411a81e50a322a8e024871f0b252a8619a8920953f179c1d0498d8c6218d4304860b1319064e0c986e68d2f0c8434b82a4953b080c2dd4a9b952a1dbc12087729533127454bc4bd09760c4414a4a95848609343c94a938bca0e2246dc80b106a1cf446d4a9183fe14c44904a8f8bea28cc13482670c4203f41de844100ca2a36340870e9517168c250852a9513122c3248482950f29cc17a49b38c2e0f624c5c61701aa11241ec472787460e942f782aa8e4b127c2f4472386260e3238ec31506220e3238bc61701aa08f2226c3630c2e034c202844c8e1b124c2ed470b8c2e035411f44dd89ba177c27046ff905e067c17a46d5865226ca156c32905590aa619482a885570ca415542a586420a92151c32105450a8619082a0854b09cc15242a384e60a8a150c27305411b4e36a86d28d971b5436546bd8daa1af235ac6d50d691aa636a86a88d131b54344435f8e1a0d7a173c70d05cd01263868048800b1c3400246fb8e1a1c2a370c70d0dc119e638e86788d731c8c35c46b18e461ac2350c7230d411a6e391869a8dbf1c8c36f46918e4e1a4237cc727131519c639386708ddb1c9c37f46d98e4e1b62366c7270d991a6639386988d171c9c345468d8e4a1a3234ac7250e2d0d7e37d835e8d231be41af42e78dda0b9a024c69500911a3634680488cfb1a4402440058cfa001233cc679000929465268a50942f005c50b46e7864a1b9a24bc277092d25be196896e93bb093c4ee497380a225ca47ac01511e923fe3eb88fe93c7157c4f149b989d226e2542c21b045105ce00c817282eb00640ba435f84ea0d7a2cac3250b290d0618f83408b270c942c94597864a165a223c323088d1106191844088870c8c221428b84e20a2a012c0150049008e00a8022854b006c15242a380360a8a150c01b05410cfe18f833e86870c7c1a1444586461112055c017015502a600b80a894770cb451d4355864e0d52541c1ed02f1169619685a488b30cac22c45a7865a169a22bc32b08ad16a619685a8947307c451c4a0f8c0e283a4d5c32b135529de195832714ed2a061a7805494ff28643104a7d889e121253dc5ef054e136253cc359014a0e62349c6930091247e22082e7123e1c12338c671000929de2418836929b0a0415f471187d6187203bc077129919fe2f184da842f113c1a683b10901083e10b820f00a9126e002849b0cfe1b5438846e785ce164c37387270e31075618a831703a929d63eb805494e718540cf823a94e317d430e430986120c542e44a6f8aca1302536c43f08722482535c37306ed299e533804894d317b432d4a678d1a1c9435542cf8aca0594260418b83160b3a1d4c32b064e12221d1c3a30bc20ea2357c7270d5d29960b5822694c717bc15383a88d271c7434949bf8b3a26fc5174a61862a109252fc15903b129761e983d50479296e17482ef0849296601880ec91ff23fc3b94a578a0216742e54a55803a0b4a529c35906ed0dce2ea8373095929462e585cd062a147417a4a4f8afe18f2483c3d1079e0e8232cc57f120d195e32c85dd0cad293619683270b95292e3108a498ba20dda523c359073529162a4854310f9290e179842488570ce42dd442988560bac2144a418bea188251fc49d145d28f604f842d074928ee24e849f0b5128e629381a2946f032c0774a3586ba10bc1cb4a338bea18fa336c7250cda001236dc7230db528c60ef82268d0f1c8c3434a2f8bd6167426c4a2d8bf628ae1f986208ddf1bbc1734a2981360e2a513c51d0b952896296863294470ebc4bd4a2186c20ebc1c44a1f8a4e171a50ec2451199286e2f384e2892f125424b88c8943317441bc4a178142236a4fec28113f9285613c852d097d284e052822894230a7c26748bf841222fc0244a0f8126283604d885e9417181c42786090126217c46a89710bca0a4c4e84a0981360e22501c20304dd1a3e34780488637181c42786090126217c46a85e513a2181c049885f109e0c6c4b84945891e132a415c0f1010203d218dc3111289075e02486f10e4a1a32049c607112a181c4278971012620ac18d81d711050c6e2b681670635075e50181f90c0e1db4401860d0fd2075c3c78243140f04a413741d783ae) (ReplayFast.packedGroup 6 0xb241d24bc1886610c45e04caf8be618ca0fec53f03fa16da4e0c2910a162702656c55b0c5d23a624685d511d212f2655c297071932a61b2838c994f0bb414b4ca58a4a0da42f44ca3867604e42354ca1819603ca508c4eb091e284264fc27d050a232264ec43312ea17441cb49ab93560eaa64dc5f50c75326630386550ca207dc2d2851d0c5d325e14f84ca992b0fcc3124bd197a20e2a649c543136119661538a7b0cb20e82648c5910c79323e51c865a991b05640b38c7510dd322e04b87849913183411e496582ce2592643c24f12b13216188829a99071fd410187a099031fcc101879e98ff1fec10187a698fb1fe410187a498f71b2c3774c7983de068a63bc52303452bde57b868e98eb123c27384aa98e70ba4193832918e30a6c1664c6f954216c428d49d78ac2275c31785e3097d31b62fa8a2a98d71df417a49bb908e26ea270c5ef0a0a0a9c2704c698c1a185c5a64c678c2217b45ae4c6586d602041ec4c6394321872630c5f70a6a187a62fc37b18bb17542544c5b8bae12aa62cc3e10862119a60fc3db08d52e3e2488b8e87cf0f9c60f40dd81b2037423548d591aa1e4a336c66d18af1b5c1454c558d7219f2629c44f0bda0e82628c1e103be13324b5c4fb12d52e7e27d8b9e989f108c626c5670c6507460ec81d10ab2069a625c599094229ea624c599188f128426d48af8fae22ba622c21513d5310e0b48984988303bc0768317007530fe03080630b7528fe27d8a3e983b307430f4c3d889e19843284c3b8b3a17ac32881190ca530e6031805f08d130de28685ca85a3009c1684c358bee14e430f4a91840e15045484c338e0a110a618c3db182d30be1838294985b029414f8c2b873617641154c29891a12a2613c5d907353096052829f148d246e04e891a984702443384c218bc20e2a60fc5f90c4110d621a842f124130762e784a898370a7c1cd4c19980e12a260bc2790719304e2988c12982b07fc5488921182717dc30f4c11813223e2607c58b0b062482277c33909de265a606c12b11d9302e14f82c09813139c2c38944980f173c30e4c05849e099a601c2950ada0c3c600c6330bc612ea5ffc33908d12ff603f83a697f72af42e784ca97f316c455085fd0c792fae2fe8bea97ef1b8c340858b0c812fd61ac839697e7268c1134bf183fe09b2576c52f15d92fbe1b0838697db161c55e86410bfa2aca5f5c5ff12412fa625085e897cf102c1c44be58bfe18ea550c33d15412f8e0528a130bb20e620f5c5cd0b8607ac2d44be18a7e16da5efc60b17bb102c3184aa7954e1e4a4fac08f13e92f66304862e91ab2f64553855f11a92f6e305863097b318bc31a860911a92f5e4568a1697ab0d842f448d58fae23525e9c30f098124063eb8bd30c16182448082f5082e18d25e9c6310c5e101c4804bd187120c3c14b49018fae24025e7c09f085a1c9a5e6c31b169112de1c684b70c652f2e2848964979304941344bc783e607d432941ed83da068a5e2c0cb0479084610c8210978718043f34bc185422efe36f86e8947b02dc51e846695031214245845315012ef62e9863c97770d744644bb98dd210ec33e4bb7843a19c236cc28b0db21a125d9c291176612f25dac44f11f52ece2f3838a976312a42ea8376975f08c41198513018a1aa43774bad87c618825d5c5150bb5248e2dd85b7067a0cd44914ba981160dea5d3c3f914812e961f58620974715fc31d4ba1812e1e1a5cfc49d11cd2e7607d810308cd03e607c82688e1b087c38648f78bf6092c47b40f981f208ca5cdc1e10dcd2e6624884a8972f086c0508228972b166c307865097270c94190848d093a132c41e4b91812223625c7c6e9092623625c6c72b0eee24825afc44f16bd2e2e57989209713028405b454f8a9e2e1e1738714970b0d6c1bb4b838b1e18f25c0c749102e24825bfc743102224825bec13304dd2dee09180a101752de62c1863c8dd71bac1fe4b7781fe08ca5bac0970f052dce1fa85410c392dc618f832308c52dbe13a827106ed2db64ed872e96d70c7c19285b496d314b430d8673097d2d9e24e84fd09752d9656c8b0f12412d8e3cd872d0f2e24825b0c839101a1cfc4904b5f876212125aec3670bd12d6e0948a0296b3008405e49958bde265259bc9af166d2d5e2c084ca96ab04cc33e4b538482280a5a8c5d10c06181458a86ee969f04ac05b4af195ca2bc429e86f883af16dc2dd81e703ae0cfa5a6c84b05e92d2e41782f4969315843164b478c12182c55546e596821b925a2caab0ace1ff25a1c349090d2cfe2b48573167d2d062b0856d167f210c17a46e590fa20ec3724b1b8ad22c6a59ec7a90ac21e9259dc7890ac21e12557caaf0f292ce609b826e966f04cc05e49718eb625c259ac12f08d52cce1d583a5054e0ee2561c5bb15860cf43474b31848604c41344b2f96060de4589cb1516252cb633888d90d1e16143744b2b83c218f257dcafb04361ed2594c3dd08cd2c9e00b80150175249e4938802964b2c8c448866310f12c8e32f865d10e52c8618f83250b712c7e17d82f906fd2c7638f8596963715bc43e4b19863e0c8c2344b17866a0fa42314b1586f20bfc1bd4b138cf61c0c1ff46fd96061a3434986fd0e1211041ac894306f20bfc1ff40db81b60de2060c35b01820f9458183cc96232c0c2204b0f84ea09c41bd4b0d8242))) (q (q (ReplayFast.packedGroup 6 0x1b161e286ab8a1214340b1883b1036343445b882e807f20dc0d4884302fe201418e8327065a00fc021803d0d5609b40fc85c90cc2213c31e85110cde1b1410546ab82421d6a01fc837108605fc193832d181600fc09dc84f0cc208542e4403f84da201418e863f0c7a1444337867b0d561c242208d1f007e079c09d80a50459347e13688050e6e0c7449081330eb5302e421883709ca05fc4028737063a0c9c19681f90b921984427863f0c7a14440f08b9b124219ec03480610e1211042868c0b1035345e4028737063a345c42785f504ce18fc31e89b1148209a428881e106020ef468f4d21900a1cdc18e825107ce345c42785f504ce18f44d88a4104d214440f083011a3f2bfc03289209a2f05fc4218327065a198468785c894b71fc468b8a5a98a304e43404a5b9086116c30c84e505de014402782f105d21424281850d107620fc40d8c51049e0914128879d199231ac0b18d0d105e296c1f589e90116032c0a380ee98a3123c4028737063a31845e48d1f07be0fbc13386ef0df2314438287190d02165409c8069099611a414f84469a3f2f24630848f100a1cdc18e86250c42328c2a385f9124231441334d1d87d6346e1408a4a9a33058c4794d1788b61fc430c817f10860c9c19686370cce172468b85091075345e64382150f393456194832d0bc617742714d1189ca0bbc17882e9137220fc28084ab0962276440d85cf04f2094427d861d18d620bc1ed8d0b813a32a227dc2810961072e04f83aa82ff210c0bf82ef167e33340e584fa929f130c0bc44fb842a14b427d87d70bf6187c12287f089f7058c027894f019613ea313c9fd103513ee0298051047e08e4309826082ff210c27d817f02d6072c685884b0cba189c0b582ef00a6014417882e90f760984113821b04763322685c7f10f3a14b4127861f0ba6089c3dd4a4d840224820bfc4fb108605fc0be8a4c89f71e7442184fb10961e7417882e90af61fc412785091a162934687c1f904cd342e29689b1109e198441b8d0991c61d6a4c8c2670df207ec100868e89f7210c27d883f039614b417782f10dca26443eb87f10f76342468588469a131eec10d82410a5a19744278d09108d342e3eb87f10482014c028832b065a086c12f8657109e3426300823104ce06ac4dc49918a5a211c306848f09d208fc4c88159095531ce31b826083970bbc02982f103962cfc0d144fb8a0630520e5c05305e2068c27d88431a16072a530c933105d072e0e38a4d039a072c68489330aca20bc41d852d13fa206c639882f109614b417782f105d22984330847f08f2213c6898a7107f231aa530c75b105e212c29682ef00a2013c17882e9106e29840a387111a2617445668c6a9a17212c42185651076072c27d852d0f761fc4272848f0352210c402831d0a1a206c4fe84a9105e09f4686861f18c2174c2fc86ef0d96089c134826703be019410544fb908620fc27d8d0b107513ee178856509f607b460a4d0b8f76212c41f88431a1214b417882e9094a15ec0e581c7039a140c19683270b96343c4278c1502d617d430e83db13620bbc17882e91a1620dc3f8825118d6344c23f8d110459344e06580f09a23027c194832b074620cc052875a9a1717d417782f105d21c441f98d0b105d343e60a816b0cc21fc441b8d070e22187c4178d0d85de0bc417482511a1723cc6354a1b8bde286a684c05305e2069a683c5d3044d11b623684790ca134161ac88b088c311841364d038a7629c2680c60d123133fe2fa897499fb14ec2584cfb851a107c1c34cf98c5e0c543184cf7912a21d4330888c99eb03bc079806f0075290e1768a4299e715bc30586328c7712ec28582948b5b17fc218863b0b5a118a678c41b012618c2677cbbb099533b62e5830b0b8933ae27b8ce98502317a673c0cf01e133961f5837e99c7155c31a4ce180921c7a66fc03b01d933762e485c50a1a0d5266dc5550975336630b80cf0479335e3178c4f081e155c5674cd58aae18ba669c6930d4602aa668c54707de1892667c5630aaa2d32533ca6702752bbe0b58aee999b15ac2ac8b4c9987033c4d94c9f8bce12e25fcc31f17f1075e00c81d6965f2c3c5974c6f811e330a5ddc2731775312e309860f0c22332260ac329065a13722bec3eb148115d62ba82ed0af9303e1038c1497172bf45c54c03863e31ba0ebcb2103ad1bf619186fc8cb317bc32c49239642248a597c323165d2cb61928b2c978309c464f4ac586462b1214ccc0305312ee61928c0e95430c7c5504435864610d2540c323177129b61918a6c87530ea454040c18c0a0302559c32315652eee1918bc08cdb09c4336427584ea2eea5c0c84d17012dfe4208b7e971b1dec5c64a2d849628b2622c56b188926fe2f589be975b17e45d647178c2e1c5a4fec4eb13f930f62f68c3c8cef127433b469780361a5a4c5c36913152ac659f8ab092e7012c4b94b418a02312a4b5c56112d52cfe2af8b3e967b156c5a04b1b96362cf2545c60f1515332e3ce82f499931f5c17a4cc7908e0bd2634c61518d133162ee85df03de07dc2954b5786b6231c37186ef05422d5a661c3f906f133060cf823e997f157c3174b4f814a2d3a65ec2150b8d32ee2e8861e9973213c17a4c6f8b6631ba65bc85b06c221a265ac1a3047d1c5e06a82f30e2e31e663c823e99670a041bd4cb18756) (ReplayFast.packedGroup 6 0x29ac4f44d51824a119a6a7c29512d5353638e8576975f26ec3194b7796ee2eba6a5c60917d125ee04e897a9a93032c044497f8cba25fa6a3c6131789231628188c49a8b1eac2b58559198d350e2b18555198d350630884550ca134fe0bb80549a7b07fc1334d3b833e2a2a002c0050e3d34e63d18d378abe0bd203dc5c300f6171269ac411198d25fe51f856112d60aa4162897e9a6714ec3c24d318a222e6a3f8c63119f218bc3c787f10f5d34be303865f0ca119fe2ce85030cfd1b5627186d509b52cd62028b348cff19fc61e4a9f876214141538a9f09bd34b62078423198d34ae2ad84be9a530e24163838c9a4f19743184d25883a0bd268ac4f909e6208a67dc36d00a60ba23bec2790ef932fe3088a650979307e07780f3021201bc0a34c1586c20ebc67d4b45883a102c65c4b3588220bd2543c36707b129a61d8848894cb0a4c17a4a1b8c6233e42058cc6941f167461e49d78cbe1984447497f8b3a14042e1496d8ffa155c5a243a9905e0ea248cc31b12312496429841b0efd244e43c841b0f1d234e318855f081e2d2a45cc49d02ca12f2427c41d1555212e3878446908f11ac1de84468c53024c50786291526217a01fc03f13ad084601f821085eb00fc17a483f807e2a1a03bc03f00ed20ee01f897e841f00fc1074837807e234a419c03f12d9015601f8054905f00fc45c47f1881e157c65c47d7807e297417a47bb86561eaa3cec40b083a331a3beca2509511d6e304860b198d189e204832d86ce330a195c98d082e101c66383298c1232fa18ecb1b0f5a159444742fb8f3e2c1c42a42f190b61e2c210889285df119c17d846885d321743c6841f081a2d32029c421081610746354051983e18ca01fc03f108d013e29e8ab2807f00fc3f882ef009e1f5c44d879d130e1df433a875a809f1eec027884b00a601441748c690c6618c429682f102c62c1c111883b01160c741308912863b00fc279875b0fe2013c4258329063a0cac32f8837026e26dc05e80b7013e0294050883307462cd41dc882f04da0abc62f81ff001623d2178c75b0a5a013c42582e90fe200fc2d582f10f3a15dc101832d109e197c09d8836865b00fc3f8879d0406013c1748c6900a60144178863704c208ec0f68c15107e13b448442ef807e1fc417787d7065a226c3ce432d85de1f5c692882f009e212c01f832d01262b2441f87bb1a2a086c532432d82c60bbc3eb8d25105e0f6c01f805300a2088c04587bb04be114410d88330452089c534809f02d6213c50d8ac9107d0bbe692882f07b6013c42587f100a6014419582e9065a31a4313879d02c60bbc111862b01160204228823d106624941304627807e080c31342ef809e212c1748c690c5e0bbc029805102c6261c11184270102197c4bb4627809e212c133826d049a1df420d8627106d3496027884b08421df43f88413106e04c401f86ab0f3a348e1018d1f849a09aa60dc13714052f46098836e966b00fc2d5832906560e8c1b083ad075617b43344a6986560cb45344a77840e09ba530c33d1669013e02787f090370d945e848058a761c42027c04f108d1ace00286b302bd013e402804f107600fc29d861f0ba617dc2fc8d1e900b093c128879d130e1df2027c805007e013c3ce873784063012027c75b0f76059c39b85df1a1e013c296861f136229842e8884f04f217ac2f684bd107e20cc28580a51836206a530c223011626c442785ed1066250c53047378f761cdc402c24f04a21e74621877c8e6f00fc30c85ab100a1cdc18e832b065a059c13381f904061e74027852d0eb6187c4d886250ba617cc2fc884f07b6194433582691426116c08d8121106629dc60783ad07ea20ba027c04f05d207644c280389a4308cc13380f90c420f0c6074d1f807e14ec3dd88050e6e0c74279822904ce09a460e862501f6081c0ff82ff1241345e14f8396982b13fc60a4d118a821892686c5411a130fec3124cbd8a86187a50dc32906560cb450d4c0b8bfa17fc17e891e81b7308c37e40d981b2036a421c43312210c9e1de8620834f059c5e5417f84a6290201fc1a710960cb4193817f108600fc2e381f90fe2302c602879c9817210c01f817f064e0cb465e41a7807e05fc4218327065a171c2e18663106e1fc40fc875b027704dc136403f8fe200fc42581a702751706306862e834f0c9c0bf832d1086198c2e481f905de0bc419582e904da099c08d8487083631ac12682430f3a3324306899c8277210c01f884b0fe205fc09d81a7109e181c0e5c65d0c5d069e42187bb106e05fc177805300a20bc4174863704c2072c605862f026217046358bc5034d302e0bf8837039609b40fc81a7047a296e04088b782c6088a0d3c05305e2069c362c16303a5072e194832b0bca17742f9860d12ea1f5c41981cb15091aae0b1893282771fc4421803f109605fc177805300a20bc4174879d0d560904664860d0c5e1974130805305e204ea355c8371a121fc2313c1370eb504ee0d1823a807f1fc44218a5b106e345c127879d027600fc2e886aa82770bc417782e90fe2211c52d88371086345c6908c6b012e27b441d861b1a22056430d89ed1076210c686882f0a061434313883e807f0bc417782e90fe2296c41b87bb1a4231ac04b89ed1076187409d8547007d04ee52d88370fe2210c68b817f064e0cb43628a330275)) (q (ReplayFast.packedGroup 6 0x35c30c88e304da379c12081fb0fca2b14306832d0a1e313c6634ca388d60cc41978467086610b46518b171b7e16ac06b861904d229ac1368b6f03f237ac12081fb158a2fac287863d0afe37b46f7c8630fbe18341968c4f05e937b62b085090b8d37ae6c18b2b965623026f4c5070b8d379e58b86c90c7a360e30085fd0bfe096436986ee97072c64234863f068217f46ac86f295cf0d0437986f10df21a342fe8b82954b04dc58c84370d261a9c33e86a10d1e10cc5948d6b018a2a9410d821f0156308c05b4a1f84da081c57349ab927602f44b5c00b0d111a662ab8a1e8c7309a459489b90c7206e423486410a222e1a196c40f065911866b58764812b11843b387610ed2025434c83ed1bc91a6604587290eaa1d6430c869f06f225ac2ec85d106b21d8c31f863d0ebe29ac31c857f0eae1d94270816b044e1d3a04ac7610e521d543ac809507b60fb43a586790ec630043b287610eaa1d643a786991b061d7c3ab85ef054e26ac657c085183d300630c89b90c7214b4657863e8cf315840b385091801025639487551312088c3b181630e9a36ec3a78679012925ae04583790ba218fc1bf82790e521d544b587651ad62c7c23581311bcb025c3a544618b561d8439487550cd211841ed83e907ba18c431a85f312e2374c2b98cef0e99118639487550d3e1184571837906fe17441ac863d157a374c3af857f0eca0a1c13d87630eae12742828a7a88c31da434f8b170e521d5404589890ec613cc1b98ae506ee0a1c6d5843115662ee42304de38a822ee237bc56d0c651a261bf846b017a018c58f82b70682009434486f69bc3108c2078aaa9bbf18343184dd38c7a374c31f4a4d986a29326d1cba70f0511860ff846089cf18346d1404f8b0e139c55e8bed066a17f4320804f0b69377636d828a861f2d24187896a9bb70d6c0624dd98c1a36626ebc55f033e074a673c40f19cd37561f4833508d52b9e5f8826d1b5e10dc5734dd3886e2ee26b2cd650c5d374624f84ba9b9f155c17a4dcd8846372e2b986329b93103c6cc4bf9962e2fe42354dc78d9218f26e2c5d10bfa2cba6dec1650ade36f26e1c5ff086218fa4c8cbc9132137065e48c35149a099a4aac29112a936ce100826e97f7161c5fd4d2b893e34aa5f3c36317cd36a627b89ac9b2b079c5f54d5789fe12f24f1c55f033e278c0e982130071354614f84ff110d2596281896497e70a5c5f7457d849e15f227ac4f50a7e0ce454e4965893a25925dfc4e9128929ae27b8a6a9547052c0ba40959b7e364c5df8b6f162e1a7c04a8dbb15452efe34c827114a52a8e34f8b17044e02540988c5904da2a8c235469988661a645f94095844e025411446798bb208741bc8377051219e258bc4371aa11b26136846b03c21b22551c1df0d911a666df8d93086636cc34c88ab1aae190409c829f03ce2c5c5514ac787d219046df8ac70dce31446d4469f827209b4034846a8d3310cc5df8d570c82268c2648226812b36fc04a83790ba2369431e86a303ce1a4a04acdbf01521a7c35186990d2602540f3800f1b2936fe19283230c8136f660086350a1219a26c1c28109ee360a6ddc131084b093413441c981da03bc01b81c90e1610925e7cbcf0c7d36e64a887fa9b6f04c46dac25104d136ce219863f0ba617442fe85ff044e22ac1cb864108d2079c26483379542164c3738721066e1a026d8c7ad048a1e4a5c3c2fd170d36be5dc8beb0c7936b608d826a9b57190431f85ff17712c5e320863f0b162c5c5f54da995ce09b26d3cbeb0bb536961ac80a89b4718c467c862f081e36862ab8b4a9b3f155c5584d998196330417a4cdf83be07845de82268d9301a40248bf90d92082a34ec2610d3a012c66f4639891e13a4218895105020a1c31c863d157a35ac2c68d9919df04e4100826c8c7317f431c8cee9b3b18642c389b91b3214b42a586330dde0f6c6288466978728cc5e1863e9b37079c1134d99937225441438b87970e1542692c40b1a49365e27e8969893a25a2628c12518a13656524863c9b27005c00c822c9ac7358c56e85e50c1629941c64d8392a2360a34ec10b04c119e633c869d0129364617c83769b1f0a1c5298301096135760678d5c80cf019c5334d8d921a088c24681590959362e2af87909b1315bc2e04d7780ca35da6c3cac505753616374800d0d371a6c04a4d83850212c453584ad06020f742e78491092622cc374863d03ce1ae40ba4d818afe05ac26e4bbf872235546ab897506420a8c2fe85ff177e1b741f486f8954718fc4d186410bfa2db41928aa29aff1e9414087989afb0a044a849ab86d226ac0444d4986d235226bdc50d06a20b4a5d3c251174d213e205884e9af3108454986329aef01a42344d75865e11aa594c431165135ce63488329ae315a40ec4d6f8e3216526b6c26904ce01940fd8a66922b19c435b8172904b245441284f710f5245627884e9122935ae31e8c910b1a2aca6b4c1af0955359e317863119f221cc6b2c557081e0bd26b1c6330c6215843344d6180be299a6afc0cb14b201526aec40f01dd2e9612285fb1749356e08f812d0cf91b8637086ba9ab3119c17783dd0df1355e2198bf495770c8455d4d5584e632744044d4f802e006c523873a977f10cc4ba8c9d14a6118c2fe85ff05460be45df430f861e353a6a9c6310c6615a43344a6b8502) (ReplayFast.packedGroup 6 0x1a0c01240ab861202ac194c15904450c260558329093604dc593808b026e09a46df84a7161e0c22253c13711c606d4136408183b2074c18b8039033a0204025826119110c2609b8b2904da02f44d7830907da0fa46c18a1f0c7e10dc421430994320c2224dc0ab02b2088c6f287290156056409883ed1b760c24111808b14310ca61f585f5065204dc5938aa7061111864c2877086530fac30c80ab0eaa1d64194874d14e22e9c3a58dc3012e27b43b184a70a6a151c6c2837e86e3025c3c540ab8c6e0db40554017802e334a1a3c1690aca239c2e381d3033a28ea0d6c5650b9902ae027866701560ca409b8dbb154e2c9c3c688151092224c1348cef04da2ca410181fb037206b44c788810c7212ba0d6c137165206b458b846b068e29ac045898911010ca62be876a8157118409b8b27015617d41f583098c7e10c41918b6f061102ae09b8b27102a2124194826907da0fa41ee86f70c7a25d431f826d143e10dc4218061017a02ec0488371015609643e5821b13c2176c0aa84970a2a2e3c24d44618eaa1ca43b5874d0bea0fac5d387110e9614b4519863d0d3e370c58b80970afe378c4f687670ec623142a38460966714d430e4b2f8a8e1872553c24f11c51bde2fa881506520fa46c14309962e371a0eac1d5062e0c240f888e4812b108c37b404f809e0254553812915ce2c4e21287a295cf19d43ee860d0252023c05b80bd0e7a20d46a983db06f2286422885d906b61f04050863f044e26bc31e844103ce2a32553c04f012a1cf440588350c322a9c3e08ad30266048446d858f95be18f431f86fd03ce163c11385d9165d2b7e2e985d11b8a089c58a8d950c81236e04880af045208b42e9821d0c7a079c46d4ad383521e0c13682690406090443987dd0c1a313c5ba869d81962f1411f81ef0d392b1e5898a18954f013c04a873d0c321e8c3e0898d0fba18045cb8a8513c218f431f81e702c62a9409980af0df92a9639e8223011602f44d786fc931b1e0c3068d531b9a37224b5c1df1181210e6df8dea88bb081c13643d18a52068a1a3cb271b7e02f41bf8a19163e09c41e842bd8c621834553404f857a0d1c3c58dbb009d0f4615b8dd315cd013e1a3845d111a19a43d582bd012a26343c587451026211409b826d0cea2fc410387e50c1a24dc67c887f084e210c02783cf14ba0f541e88869110e08fc2f7819d04c2045459946c9817a25ac1bf445d868e0af422e80948d430784460445d8f1604dc1f6808f08d62c7c09b83ed08d61a7c58b8b290b561d14409884515ce1b246f8863c868f0af404a81370c3209a4593826d068e1174194824d04061e2222ecb291b7e0fb41f48777143e1e22194c137165236fc5b7846b06520cd450f4347812a04dc594826d1b7e2c9c13482bd068e09340dc81fb04021ddc22e83db0cf21e1460084af8d4217f4248863f095610dc27b84ae8d430fa45598ac688bb1ddc2d58dbf026e2c5c233846b035a29ac198878517d625946b58786868f16ac04a813704da36fc5938269057a186419483db07da0fa43bb876f1bce354c31f863d0c1a11740f08773154a19e41a389af0f0a13dc5694329826e2ca46df8b6f0d422c5c235869f011e24ec58f80bd056e2b9a15ec095057a19a456f888d06521eac5c1c20302750ca64c683291a592b7e334813704d22c9c1368b2915be0f6c1f486311bbe18d430586091706080c12087e2970714b46df8ab1143e09dc3cb8dbd1be92b7e09b826d04d2035c30c8b6f08ce11ac21684330d42080c12081fb10ce06b43f18ac514d61834196850f0dca18ba350c13708d62c5c5b78b291b7e09a46e38b6f0ba236446c1449981162b7c0c642bd99460f6c15e8499012a1eac1ed86a10c7e25d4216886911c609043f2860d065a2eba350c5f30c0218cc3f28717137512660b18d53188a1d6a15ecca307b619e41f48095026e2c9c2d580d704d236fc13682bd068e33bc12081b903f612642168437086637cc31e86a11bf22aca350c50f0a2a37bc257c4af06ea0a2447a80bc893318fc5c185cf1be90d1e09b826d03f236fc1ed867907ba0fa459385ab1bce18fc31e84370afe078446089af017a022c0488375068e354c3cb8498868f16ac305860904462ac40b181850f32332c1a385c68933354c31987a50a5a2e3c25740ab8d9e1b4435088d90cf602ac10e84990bb50af604a813704da36fc1348ca307b619e41ee83e9164e16ac06b82af07720af46778241037207ec6ce84371be637dc6fcc2771be937de31e8433086e10b46df89210a1e14546f7828109ee12a26f9c5cf1bea2faa6cecdbf07b619e41ee83e90b56190431f85f30b9e17f462786330aae37d43738df31b3a1f7a6fac271095e20326f9c63f0bfa17cc6df83dd07d2248407b82f5019e322411f81ef04c10af609b826d1b7e09a41f483db164e379c31f89750c7a10b421b845d03c223044d780bd01760dd404f82c3057a13dc14e83a310c5379e30c85f31b06354c3cb4ca3812a328c09b8b270b5606b216ec0cb047d06b634f813704da238c233843308d62c5c5948dbf16de2b9c16e82f9163e0ddc04885d90ba2175431e81e10d9219f419b88f5035a1a8446c80bb02ae05bc0554ca3812a04dc5938b291946379a6f8c5d106f20ddc04582810446059c43f4de7826e119c2198869102611ac198842d1b7e)))) (q (q (q (ReplayFast.packedGroup 6 0x8a411685d3043a18f455e85831b21034e3b48d41049a16ac05a860d01ae013c3a680d303fe162c0b182ed12162c1c31987630a5a13cc2db40d38b5602d46a0824d0e9a1d3c306804f01a607e41038a8f02c6375c48586330ae60bd44c5875f087e029c4d440d38b5602d46a0824d0e9a183406b804f0c6e09b408f812d151e058c10682ed121618cc2b981c705ea08fc11d80d304c10f361ad83cc86fb0a1c29e837c9a83099c13481f9040e07fc101811f151d0e562c3839515792a3e2d580b50ed2183402787290eaa1d340b182231bae022c4858b070c661d8c296857309e60bd41dd8a8f19e525a627f896894cf09a4133806514cd2d5e1ac8b56949b07ec5264ba197421dc2015c08d0055117609c845c9a4f13dc27d46298c0e18a2526c24f149934561278dc099e736fc6d74cdd8bea378a015c28500550cde1928336999f2c646ac4067863e019a600cd891801324e3318cdc970f198c64949e3863e2e1a176c2ed13c52e3e13b8b8e906f198c41b44e79a02139a33fc5ed0cfd333624e8d569577006c55d4ca3804e35ea605c6071a4d22e627f88b897ef103c6794bc38bda3502314c62906350c76252831c975f15a46664b898ac2333a588c313052d2a3e1fb828706f9242e20b8ca28d9b174448546b78c7e2c146e940b5951e2ebc4478849102a1d1c6fb87cb153e253404880b5014a284c45485d3176e10fc31e858b0d1d02d63a3881510922a7c4a68091162237dc027845b016a0284057826d17e2080c3478a170d261b345db870904b2089c117860102aa2f0c2ed835b088102d63a388151092224c6fb88b5111221ac2f78a9f129a0244116822902d608745db80b50d6e07fc0ba4b1184d234f428a80af15bf2edc1144a9f9bee013c22d8129011e2fec5f880a501421a4c3848b110c7e36ac1fb8a18929b37dc027845b129a04845c4494d95be374a45ac58709da2af445a85d30ba205c40b78229142e0284048890b962a2faa05ac89304da04844448df7109220543a3804f10d6253431f86411b562fdc2e8857f162a0a94270890b016a20a468a83330581253643588891092205422d842d153e20a427c894d0c7a16dc60585b8929b13e444487470afe162c48586970dfa220405a894c97f704a404780b6975f2a3c3b543958c822fec2e985ff04520e542204a8f975e20444208743009e2e9c3c48dc5118717d431e804f08b6230c13381e1151d230e52083e307ea17d4519863d04ce09a421f81e1149a230a6f5c20d00a92ebe6f58df5093637e40b381630f4a13cc5d74df99bd617d45198b730c7a160c2c58df715fa233c6fc4baf8bea2bf45198b730c7a160c2c58df71bf2024455e8dfb1b2637f44068baf07c610f430e868f0b5e2edc13680af045137f66c9858b0a7628ec53883e3175d37ee3da872f0f8614ec53883e306ea2e3c2544df9960a2c0c5b24df7826611726fac49b1be71eac5d38df182c60dc411144618f22058c2304def98261cb43cb8b63181e2df26f5cba70e96126c6f3c9870e99378e2fe85ff158d374e31e863f0b161bf2563c5d1158d37264c687a89b8f24b43f04d61802a35826dec2511b79371612782450f5226343f14dbd8f56368e1b889ec965f0fd45974d9d849a099a6ccc5690b8136562548b99092622cc6c8c6f90d6e05d25d7c58317721be405086b7175e08a228ac1210a29362e2b68cca980318345f08c009b0735ac6c14d858c1a2f84318862f19f21e14203824d05ea157c3d24c45953635ac6c18631188a18ba6c1c6090c1631aa6b5c4170ae618d2696c60d17c218c43178cf90ee2101c567824d1b153376306862f0c6233e4669c5571947101c17a4c938ad2267431a8c5d882e25c2622c55f183f101c6354c018c5e18c467c855b080e31ac1268cca97c3106c6ef4baf845a08740ba4ba188c22ca41108617019e10240778b55828220ca594c7710f22118411088c515df328401b8842925b1e1c49687a694cf03f45334ae782422d52569c231154b05440ba491f8f0a1e94645891e9533364c3974a3b84e209dc2544a1f81962314077498d812e247a496cba1123f032c4628ca101de236e01b80311066185c42148c588121064421cd990c2a0bd2015c02b02ba007c00940c782ce031a41bc149082e101c66389bb17b11bde27f8a9886fb31741be40c78cc6031a31cc20317c10a561a482948b1f1434496449b849e324a1e5c27304ee132a063c561106e2f2a055c3cb018d013e05586370ec2126c1b6863910ee013c0ac86f701ae202c39e88350446022c3e08ad3024204cc2c746f78f062b442124639893602ac3b0880b0e7a20d4127857d94820fd41f18c0504d207ec0908a4c893702ac31b836d0ec2202c39e87a302c6126c43b804f15ce1f044c687dd0c0227845cb863d0c7e052c0f386b3154a003409986fc893702ac3b0880b0e7a20d42fa863d09361f741228b0d1482187c133826907c62a4403286a0893702ac31b87a30bea18f42bf86190cce2e9c6d1816316ea27b4437857d04da07e431c849b14e118e6296853b11de27ac66e88728afb02ac3d18761174e368c5ba87c113da21bc2fa863d1466202c41a81210266236c2be849b87b6126a2becb0314e211442a38511123d1456099868e895f2784577863c894f035c5ba449b8196307c6508089006e17941b58d988613) (ReplayFast.packedGroup 6 0x2e9c3a580671186093c6f3483781962d523cec62f19f218c43adc557183d1b1603388c28b73013c3ae457d8afa20dc1b686190c6e16e420e879d08260bc43ad8d5b0f56157c31786691aae090c3f2819f042a1b126abc7690afa20dc6ab85b89ab720dc2be85b9082621d41b686191b760bc257dc227045205c40b78a168b7320dc2dc87690f92356c43a8be310d20ebc1b68afa9ab720dc2dc83b315e535661b18a089aaf104c6ab4bbd875e282257dccb7141120de42d8067111a013c41b857d95f6224c5de87690afa355e47188748afb2bec2dc857d076635024cccd590766141c4cc8d570aaa1c826acc3b30bce127c39088a09aaf0d944504d418a16059c04d8bb2995f04a46da4a4f949e171a579c365141115f642d8af30afa35043d5457d95e6224c2be885a95e7216c43f8893190e2bca5f1c43317c50e1e1c3828d851a0bd2651c5e7141131f62c3863898ef0d34651895e8b73356c3b48c770fca16e43d581630cea23cc3c545b998ee1f946ad85b906c2090463e4c779ab6355c63b85b90c3218dc3068caf01ae35643d581631aa60bb43ce4caf86da1e2c178809d195e35226adcd57009e216a6accd571b7621d26abcc770b720e4441b888d00ce355a613c361184d355e42d8cb70826309a2dcc8690b7221d4219876917c61f222dcc5b90fca21a43b48d310f9116e663b8769106e22342dc885b08261aac3d5820304da046c094878b1aa3027451b4d358a4608fa698c21b142531de4498afb177a31dc69887ab1a82216c1c88d349a83224c5d38da29a63224c57d8bbd18ee0e44698885b1a6b32dc63ec76911c609a443a812918f934c6449857d8ed22ef44228745102615f22b1c5630981336e4d88a4106020ef46984c7d8f160eb448d4c778f921da457d882710d20aa44a68d51129a228c14f8886984f0eb45044bcf86021baa5dec24f1b792c062a685390ddd1c9630a872495f7224c43f8c870f56058c579893310b52bce6f9889295a72c441c6437186e2287a54fc68d0de20d0a25cc5630971125624a84ca929b02944a64a8f849e1e424c2c601179e2a124a6cc271425250e48d878892130ef41ae8396916b07fc57348a3814a05546c0822c913f127c66d4721880a34d235ec60d0c651ade3068b068657159c4b84277883e1034421420d849e27b43a640e389e213a4411401b8036006426740a9843627844d2863d03ce146408085930d7a1c82040c15b092612aa033ca9901c6019c04080a906561b340488df7041a07fc10186b704ed1b363e8860115f51ade0458dbf044602440ac816302ce1e4c3d28601150a13cc1b9870d142d09de1018460841b09b413380af041a09045428460841b36fc3e886b70f6102a604080670252023c33a8b27161e1f5454f87b08103038c040832b0116088c0ac8167041a2a64054420d84e209dc40684f3095902a605480e301020cac045822302ce058c03380911bee36fc117804f0c321b345f8826d04d2080c63e8259174213cc368869301fe083405081048d9b022c6df811b015e14f435bc229176e174c57985148a7b1dc4065841b01dd0cae0338ad9161e019c6fb8dbf009e116c054861919ba1ada040c32b015218340718067009e16ac31b80d70252023c5fd8bf1164e2c3c04f8dbf1bee09b454f81f9040614f43c887bf12d2058c3e1889f0446375c36680810c651b36296857319d22b3c3db8449079514f604780a30a7a11421e5c3b114c50cae054822f01c6019c02786190d9a36fc6fb832b1b260f2c40787871b8e253420d8203011609b408d8a368797364c6df8587116a13b41e5432b8c1a0caa44eca250b6d0cae3b88ba10836080c19586328d9b019c094808f164e2c3c3668dbf153d1b36033808f161e04a45938bf11b7e37dc3e28587157a190458286cc865716ac29688a312121f12071c0a9009e16e4195878b01c622744c387aa913b16ac0d4889c81c71e2c3068943028220cc04280e31a91250e20d8221930a088451b432b80ce0cac33a87e48657019c09480d70b72013c054863704da07e410187ab02c60cac111894302c6375c30686330ae6262c663496f9be21eaa4a1c62b010116e63e4804f00ce02a443480a50b721e2c20d8943150a1f924a1c78b0c1a18cc1b8822302c6032c5e286a3847e07bc63b45b980ce02945fd4155977a284a069c3b1055502a62d580b480cf16ac05a81550b721da43a6806709da13cc3b289690ec5019e0aa87510e9e086c3b485ab016a013c22d80d30e9616e43a68729083627845428af5159205ac580876512d21d8c054820704da2a3c29686330bc6177403345b98406099c1208750872b25a43c2415581a61d2c4a18de6815313cc3aa87590e52012434086930d761c3c35183951b4a05d40a581550152363c6d340678eb21ca40338d610b7215fc26d84e30a0a0a741608756928716ac05a80d30e96013c20d87290e9e18dc3b4860d08b6080c13686330a5a25bc4a185b70b162a3a4a1c4e509da13cc27c87650ec61d5c24e816714f612f4111875f04f2022c4a14a8f951e019c2dd4a8f81f62bfc2e9822881a7034c54782430ea12a3e06982691a7a1d443a78d931b7e356c35c8ac90203086c3008ad313c103fe08080ff134608a229ec3e507ee33ca21ec14b0d650836081820d045214f414385d7095108366df843d0206)) (q (ReplayFast.packedGroup 6 0x1b0c34987090cfa1a1c05e8ae30eb6111c0cb8bff000200923adc6930e122b8c05e8b0f088e11a45ff88f500160dec2e885d518051cee39e8137164d1cd62cd82f48dfb13444eb897d10d6219c67c862f19a6302a268c6070c261f9a15ac4d1099a0ad415046778bf217dc33b447d906211f2366c3490832195c24385a1105d1a8e417841911c1158e61a8a4d0ac51a8605a8bad182619de607856396fa248229ec2110d450f3641a831d826e2c62070c033109a184c5e2823d0ef602fc0948251011e0fe407042e381ae0b8a10fcbad0066046c0948137079a04cc090821f0a7a2b443bb872b0f0208e44be87850cc227b43c4808b063914f61e68bc4843f2eb4019821f016a37ba23ec8090e7624821ffc3f506d50f3630986150c2e21e43d7878f1972106401b8d1286d71534312412d9016205c404812d102108e65d68c61047224821a3c5f907c60f3218ecc13016a2d92184c0b5181d0b8e44a8d470f1508e61fa82871495087e3d787a30f521e84309812d8cc225f205ac3f51a2100ee3c787830f121e1c5078780806700ec11c8269024204a41338065006604b416c804f08b61d1c3f388150c0218f431f81e106d62b9c28a809111b21a9410f8aa9046500ee11c82690242099c0328033025a0b6405a80670bea29044d88a330c7a0f8c1fa852d085a15fc0f085110076321c5b0804f03f20c74284816712a617142e384bb0cee11f42f382ab0742353c3668a4c80772304105873518f500ce096823904d204a4171878d0e8e048408d826700ca013c22d890b11020c243d681fb06d6022c06588c3007600ca184c78d15d6287a171c23904d20484094811b04ce019409682d90bea29044d8863d07b60f8c1fa81e10a222d945c6808b146d0b6657e85f5109106465c784ac825b2a6411c812d0612099c033804f04d20194090845b0a7a0d1c0fd8dbf0c321454376836b015e064416c82e307fe2dba0c8c09118462b7c3d8821f032226921b5cdbf161e0daa1a3cdbf068e1e4c396860116550d1e331899d068e360a29ec0651b7e186440887430fc6180431e81e106d602bc54287c6825b186411c804f08b6019c0968309052a20443a188410f52099c13481fb00ca046c090851506d6022c0578c230a7a0874114436b99ba1bf431f4309847227fa096c60d035226743e3898d025a1e2214ac6630c1a18bc3188cf917c21d6a11cc04f00ce08e4094824d011e2fec14a83090c1a0dac3d486630c6218bc2038d9e86d702f4593899d10821f1c050826d135e23041b581df1a0d0c261218a950fc6198c4ce8d6b0c12182c6644295847209441268295110221240478b0f025202f4593806704da26bc1b585d10bfa17fc1bd8b150cde0a04144830886d718f4350863e8473013c033823906d61e243b982450f1a198c622436b8472013c033836b0f3a1f8c12087a90ac6022c45b49778c12182c17a456380ce013c11c836b0f3a1f8c300863f0c7a1d0c30c845b160a158c3e3479d8836198c318863519c6182c2b38ab1048233221a3c41b068d158e4f081e70ac51a8e013807c86d708e418cc9870d8908e602780670472183418c87890cc61e7218cc239009e2634065841b0d7a18343518c8884730dac11c878d049e1dba11cc0cb009e08e418c8aeb118703cc0768419028235ca18cc36b04722bac18c4563966e1bf218cc295007600cc440403b91b60c642bd40338afa013c111871702b202d401d8419069200cc0778833027e17cc1088185149d00ee01d8c69169a0d4c038823f0a4e230c2e388290a0635f4444423986d60a5411c88db0af60c64027824f0ac5236e30a8d348473093c1b5804f0472158e04b80f301da102420c8141199618544194239849e0dac05a85f5009e025c31b82230e2e08e431e857f0ac600ec20c834901de01dc0c285c68ac701340258260847308e411e8a390c2a332c0c281810692171a1b5c0b511b61e342b185590ad631ac06a836a8d432c14350436b8ab215ac635852d14e20f6c519842d06d626ca2b1c8db0f1a02d40b1821503b2074c0ce819f0ac6034406a8055006a31aa2b1c21502c6074c0cf819d03b217d414a8785009e25dc1a48223011618f42bf88c30b8e1de4272856292ef18dc01c8c6b0096185c4bb49838c2a330246dc04f118a032c02780971942236c50f4563850233a430d837e868f198c55b431d869a37a214ac563016a019c14a812904a2093404780bd063a1eb400e850902ce08545cf818d1506074a14ac2950d8a27b45758245012e1dca14ac0b5009e18dc1b6890b130605a4284821514de0d1c1a682949307093c4c7876e9217059c480caeb04451b166d885b9849e260a2b1c4a5009e019c2b181670b72035c121824d0fc62c6c3d486bd05da242a2dcc067009e158c4c787888ac715843318c010c6a240420d86751889031e03380a90b721d9c063820d0ac2198c31a8c5d0c5d08363b5820d04a23792063c5630152019c3b380c70b71158e3ac87550e521b143b5428f851e158a054c0a90eb9230e1a6850d0b8d02a605487628657182417a412d9b7e364c1338269025a047c66f88c083570f8c5c240a980ce16e43a787671186198c054874b083618c41958634815316e42be80670ece230c6498b870ea22a543a68601043602a44d2848f09d2099c0d58d6891871dac39487550eb2) (ReplayFast.packedGroup 6 0x99c58c8735930e1eba096c0a5102a21243a38a13045a2b7c612821b02e21a143f38515107604b405d472f86a226f237ec3cb10511b061d58cb105551186309897d10760d4c5078889187a15fc12e836d0422118437e8829042e0ec428680270d811bf62eb84f1099a08945fd4461902a2124227808f02522fec04f81891052085c1d8850d127a0d9c52840d386ae118406983a4816b27fc05a46cd869216742818ced0cae170c03b88bc8313062405e46c194a2173416a8c6709663212350c35918dd11861ab83ab013e2fea078c6030c0a2b1a06dc36708aa237205ac4610d42118447180b50d821b3401980930c32202c41a873d0f82036c07888610fba0cb413382030f4637346ec46cd91c62c8a360c033012618c43178cf9081e1b041338269040604dc69c46c18066024c67c862f11c6193617a855710e5192e2ad82f48ae32cf4372855710f9097e085825e88c300cc05a865f19e21dec3958777012618643b880db0c621e0420385ed089e29bc697437189ee0a04674896306fd055e24b84cd0a32055a10bc661042d0d2e330834d089e29a2184c7090885072661d825e8313008400f8afa825b015c01240f7812e287c6a3825b105d038637e840911c102d605a80e10e8e212440a87cb01b702944d48a13045a09a4133821d03be0484099813701b61452070c0b5072200cc6a7826904ce2eb40908133026e03843da87b916321182070c3911a9e02944a68a79045a0c8422181df151902d605a80f701c202d42fd88e303921dc43e086610f8e275444c87c318861e42070c0b501c203de3a38849102a1f2c078c21b0452089c5cb826904ce02bc0ef81330a2a1a043528b51046603146ed83c306f1038605a85fb11c603c43e0880b106a0382078c0b50bf60db407885e30c22183c07b864b0c9a07243b88acf0c3e14b40c487c713aa22643e1812d0f210626351834900ee172207bc0f10c1e18442f180b50bf60db40c487bf0ee22b3c22786cd0f8e275444c87c30f2205a42b880f68313072405a412d82d203de49889eb03122a5a078c0b50bf608bc07881c90f7e1ed439787b90ee217b4227865103ee097c41780f7022a099c310812d07b61f1c5af8a0f0b361a8c15588d7159d072610d85fb172e089c119823104ce2eb430f81df02a2144c0d786c081e317ec4be883110121efc070c21b04522eb430f862106022dda05ac0b50c26134462588e30fb61f4439887d50ee60bdc3ee844f04d2099c5d6811b0242303c3f186610d4502d607880e1016a14b40e4830904d2099c09b887713ae080c3d6830b82c62402184c34b0c92198418587bf06121dc2185c661061609a41338bad0c4a187c090813303f20fd42e985f70e6a08a411380af02d6077c5b28b7f16c62dac27c84f31076206448f802712690c2e1b8878a8393096c0e4878d10d60c2c313c8e310ed0c2e2f6882f089e1944313851d05ea0c2c45ec315090d072629681c9069723bc39d83cd11c6202c41d826904ce2eb4312861f00ae04841fa85d30bee28c449041c984b6072445e883a839314b41348267175a189430f811b024204cc1ed83f50ba617dc11381df171a11f42f6844f0ca2121c313883b0a3a0d2c17a40f18fce1f6c3e887310faa238c3ee826904ce046c090812d0fc6198461e80f112fa07dc08888d114e903c62f6844f0ca21dcc2cd86a311fe2a1c66440b581c203c405a878d107609a4133813703f221dc46289d6816b02d40e486a195a209a20e4c36d0e760f34471880b107609a4133811b024207e458c81c8816b198405a87770e561dec1348789024234f435043098f8e189c18440b58cc219241348267175a048409981f90e6a372469e80b5182611f45b181630c4e27ac0e9819f05e90dc622d825b006633dc417837081e3096c078883b117a23be47187c0917b1efc2f68771089e1944313821f0f8e0c2644c8b2881e3096c6c9826904ce046c09081f901e21e343c087770ef62b445d68b190ede01b4184878880db17b42278651141e166c0bc88bd05ea319c251816903b2142401c806d031922f61a48487062e22f2078c26703f209a409b825b01e221ac43b883b0bda113c328821f111e231610187ad02c623ba078c26703f209a409b81210236364c1b680f1079a202c58c883b03931e8c01888ef16ea22ec0e440f184ce07e413481210236364c51b8831101220ec58c87a1006222ec46280f0946f2eb413381f904d204cc090811b0bda113c32886270dfa1cd46e480b51a7a304c5b1816313d628dc0e94735975a080c1ff8c3503f62dfa37ec6510b360bd4351c41916850dc644c878b06e21eaa10fc82f11c21024351873481c32f143c687810e561dec1348121026e2b444be866104ce03843c481ff043d04b605a8bad181d038601981fb040604b407086fd10ed03861ff8bad01c2158a58cc3ff175a2932489c9130c651fc612082430fe1018603088f4960b159c6354ae18f16090c12687e515c21eaa3ddc78b10ea093432f87ba839f073c06680f295fb0cf423541498cba0524317840f13752bae1ab8acc95c3296c6444aa98a7e2b842f4493182d224c254cc15d09552a5604580b694ef159c211895c94df33e4317851d05e9293e29381f10b4928de29382f4933b04cc53b490b853e20a2461c65f19e11e761ad8378865b115419641978092))) (q (q (ReplayFast.packedGroup 6 0x75a036c73d106a202c1ed842306f20bd41ab835b0a1e025c6a58921044621c42a28c8c80c32c8c6b3402f930e00bc01980131186035c117861904da02d410181ff040e1e8c39687970f3609643c886cf0da21a4c050822913ee08745c8402f802600cc049803b04da05240098033012602d4017808b044605640b3817b030a01843d4887d0372032c5e289b9047e096c4428a39034617ac62340619816197453b8d6480771f1c605865d19ad00be0198013016a230c049873b079a02f405b8b0f135e0284052802f0f52219c43981b903f60cb4571868f0d261a3438486f1088e119c23482ef199e0f6c1a0850f0d7a0ae467486e4805f302c32e83db081e18bc1bf8571058e002c14081fb00c1004e05a80130c261b1401787e7016a090c185402f816a004c30986c5016a261c0174013816a0394009802f0fce090c3c6402f84a209143b9401381ca004c3e5878d011e04a4424802f10ee0fb41368bfb017a24ec34f846b0142002c15b88bd0d1100be05a80e500261e3412687ad02c605243e5808f02521d1c40a8849005e37dc1368bfb017a07e40ff809f0142029400e868f10d617b4227864900da2edc33888f50076089c0a58ab9110101b6047801f001620a41bd83cb01a500ee3a3881510922edc1138afb02d60ad4444402f81ca004c3e5878d17f6039400989d7111e1e340a480a508c221aa009c0b504a2093c3b7816300262b443c1826d119e060a009c0b504a2093c3b78163119e02d41288771032a04cc090811b02921dec3958777049e08bc019803b002608b411480b90ba6175c2ec821d16e60de41bd83e30c36002c4648adf165a14540f1851a802702d4131813302420944127876f02c6116c0a4872b0eee0db404f80a501661e04227823500da004c26385b703ae16243c2878707961bda009c0b504c604cc09082510ef61cac3bb824f00661454349868d0d161a9435787090de2030c2228347002614c42a08b8c802700042dd81d7163e0cfc0b0802f0506004a036c0b504c604cc0908251049e1dbc0b1872b0eee01b418c84c79a662da4246849d115a1e1a18cc5b70b76318c0f38b1f07c6089c10e8b2c80db02d412880a50f02027c0998121049e1dbc0b1845b0ef61cac3bb803306da14543498a170d4a2edc38480c3044e2bec222834702961e1c57883cb0dee1e1201dc76f02c61dc439587770f12085401d822d045202e40b585d9003a0de41bd818d0c36002c272850909a61e1201dc7890cc2116c3b880a50f0200ec2f6844f069607c43bc806d09e214b42b28ce90f09065605a8251049e1dbc0b1822f119e052405a825104da07e422d877b0e561ddc1278033017a02dc4d7809f014202943c0844f032a07fc34987090d4e1114061834715220c6400f800b0ef2135c1bd43198e561dec347801d0eee23d45db8ceb044e2bec3c2816b0f0e0ad627f818c846b13b427c878707961de20cac77b0e561ddc01d88c103c2077c4598227056a176436e837b00162eda00bcb9d002d06266ea821b044e077c5cb80490d7619f43478a1315c61d6c49081950a320622062c13704da00cc34f89af1aee0fa41ee80bd088e0244383870511b21a9437c8151018a180c11a40e5816a039418c40f1972e012435d867d0d1e086c1138c2302ea06240788581098e176c1ad8ab48c9313b427c86fd1111062636f82271426308c46c8175017a0624276800b054227c426541d78b7633ac62f8b1f03ad135e1ab83b11279134e10e86b318b511ee0458b75026e060c136446d836a06e425541d783ae0a2419f8227176e1bca105c22d04522b7c0ef85d30d8e1c442d9820a83070fac235837f18c602f400585b30d110396072898706da025c0658bc5047e096c41d812d1486068a096c0f300de03ba07bca8f0f95039607285e10bda025c46b40e5816a0db4072898d01ee0f6c20c840908f211ec17a80970446059c0bd818503060a6c16a80cb178a08fc323852909b617a41ab836906ee19246bf824f025903de07b8bc4825b1f2c4408889051204b20f8c25b047607c432d40f784b620bc11040e581ee106420482f508da058c11180e5130511b605a80f709a6102420c82f507b6351c324825b105e20ec529827908a2022c1118167030a060c06580ed047e01cc293865108da10b416a8a790e6a35fa269c40908320bd42278ca50ca103de26b80f701ae02d41b68d4704b620bc41d84d3076a0d3c243842d0c9229e45d08735849e1f2a324c86b049e1e82269c83b04b620bc2698a8889af25f412d844f105e20ec24384d380e620aa163cb3f1562155c3d4414991c21cd405a81490f161eec04787c9058e2d3c43442c7816a1e2c12187e5049a1eac0b1822305da00cc04988dd0bda240441d8213004e0b1c2b98cc708aa319c632862b0ca2326426984d703190b1e2f6816304460bb4317864906d201fc486893d196226541d582c70982128a480cae1016923fe101826c91c31cd44138033012602d40a4878b0f7604a412683ed0f5623741b7888c91bb19744a541498e6a00cc04980d7118605244b788751706223246bc0cb178a0224462c25d01590e961b3845507491cd639a8892917b07fc47a4735816a0944127896e816b00cc05a88bd112e238c134887902521e3c1338cf1164a080c39a48bd816a00cc4ff878f102e21343a482690242) (ReplayFast.packedGroup 6 0x181c32f84130c6101d6303801310b6223432e8cd5143500ce00b87ab0f1600cc1268b5a8067224c019887f0f56152400b878b049a325444687c90026216c31b887519ee02fc03a88870b3a232c06280d305520d341d9899f12be0154390860f1875034e2ce85eb137e28bc26e883b0bc62f1c0e440c58b3a17ac2278bc3172a1b346634075817e18dc67b8875111a004c42d84c300ea209c1a683b3018a0ab463b858f080a061c52840c58bda113c10b8b950e4101d6261801310ea0abc03a40bf802621d444685030a1a221c4138075855602d442d8869196e0eb46294033802e004c42d87ab0f1609344498813108a1d140b380750a5a150c29c854d111a00cc284889f098229941dd899080eb1eac126812914061eac1268c950067004c42d8167111a142444f80750c6e21d467b803280eb178c65f40338026216c4cc882702ce142444f87210f9200cc0698887018a177c2f085ed12a612f44348a65053e112c1ec80bf00ea1f9410d85fb046501d6225844d00ea232c41d865680eb08442d085bf00aa121c03a818d02d630aa062c01310b6266406980c5110d034e51f8a0f0551031641380130f92216c26182ab00c221a405ac29f129900be42e854910a9005e01786070c32035c009885b0f560bc405a80c504821f9404e8d5112e6005c0a340c5816a21d400980d70c320bc430386310cba306c44640b58026035c30c82f10c0e197c31840b38c260d946a380cb0e4a02c612d8cb4805f00bc3d58aa7112502be127826880db30d42a186250c3e19dc18181c1038a05340cd402f8f9221d401787e50436004c0198228805f004c43a885b082a00bc08d8d5080c30eb45da402f805e1b14134403b933e0ea2019c85b013e02944348cb7075a24fa017c01310b618dc43a8415013a0b8c41d8017819604b2009c033002602d401787e9048a225c04987f1002e19a42d582410f5e354c1ed8879026e21343a487cd04362e5c113826d0d3e25aa00bc03b0066004c3e6802f0fd2086c00b80b5048a225c04987f108b62c9412087af04861e3c20d8b07110608a45cb8df7122614b440b874904c602bc059403b8066004c01787e90f9a086c00b80b5048a225c04987f108b62c9412087af04861e3c20d8b07110613cc1138b971bee3734489855f19720eec40b884d0e9209b40ff868f01e2052c578402f802600cc117802f0f1e00ec019801310f204a413683ed016a093404787cd032e26aa01dc013006602d4017878f049a1ebc12888970252058c3e682ed04da2fec0fc80a5032a21b465c8407131500be4c38013006600bc44b89790f5e00ec43c813704da080c4488c4f012e1a7201dc01300661ebc017889708b6106c6788b25040609b408d8220805f00cc00987cd016a093c3d7898d10f20fac34f813708d609b406b88170e9211ec0c180910416027c0528d4910d9005e0198895002702d400b802f153600cc0098093029223740308ad1016a2a6c019806d04861ddc395877b0f121e0c1368df70ee207fc0c4821b172e08a4113868f0122285c0b7814b0f0e00ec1ca406d8fba1f8c3b9808f00da09b2030ca9b0cbe35ac62286310c5e090c203855f199100be00b80330026024c0a480b5118600bc0908133026e098c3ee87c100c2202c41a873d0482086c3d18dcd0452089c0b180af01620f6c207837906fe0bd41ad82790a1e34ac43784f306fa0a24490816d119102c639e880b0c662c1c29680b310dd01b647f81970f6100be01980130292005c461802f130e23fc01987910f461cb43cb879b0f26086c5cb8a130452089c1368df7190605ac0ef81890d1e19f404880b118461b7c57d814b054a1e9c01d87a502ce33344ef82790f3213e415f403b89e62bc41b986050e1900be0198013016a230c06b8017012600ec0308b27079a09b401787e31022090410d8b971426089c0ef80c5118100be32e8c0b0c5e103c2ab82c7048222ba00bc0330026024c0a480b5005e005c0948121026604dc1318ad10ee2197c60087850e561ddc14a862f0f1214b427980b3011602bc111822902b2316a00bc26d045e00bc03680d302c222dc04588ff03f207fc1038179032e1ee43b883ed016e114400b4197840e07fc019873b079a02dc05080a5032d05e6009822f005e01b40698161116e022c019809306da1e0c3e081631bae2fec05e809f014a007443085ed032a0bd422a8367074a07c41d583b9054e0b240bc818c832b15cc4fd86bc82c323fc019872d0f461dbc3cd8791011e117413681ff17f62d3c050819681a701b4009802f0066024c06988b711ba022c3c4887301cb0fb436440d38066004c0498149016a0394069826c81cb1e8c3b783ed011e1b22069c1f9049a06d40dc87890f061974605862f07b62cec23589b914d60cbc3c38a570ef101b6009802f0066024c0a480b50cbe30046c286310c5e33e469683db080e01b42798d3704da080c0ff82070ede332c0478bfb0a1e0df41bc80a106b62d8a036c2c7049a0a543c4402f8066004c0a480b5005e0484099813704c6024c461806d094e22da036c0610f82046c3d1806d011602bc111822902b2059c43784f30a7e316a036c7a301ae01b45ba8d5c80db018406983db084611441bc82f510c20d5c2ec85ed044e01b46a5817110e1034e39e880b144a02cc43780c3812a2b7417a40b389e6)) (q (ReplayFast.packedGroup 6 0x86c1338269044e08c407c81df00ca3154552445d813a115642b844d80261d92222c7650ff6004c47988568887203c15f43ff84d222d413343d1896230c453843cd8bd605b21e5cc070955076e24e81da878730d41ff8bad0dd10a6e189829a87530fcc18c418b83160b321d2cd0d042d0e563d289510f4d0dee556879486e72f9c17a4017802e22521b3c38d06971c7414b43478c0218f21a0c3f90c390cb65a384230ee90c9e3ba85571bc10c662a1830b84a61892184c5f716650c0e04782f387f229fa178c6db0de90b8e1a885ca859318542f442bf8bea28cc31e8267136216bc66d42b98d561d3215ac5ef17a90a562b385570e2e0bd213fcdbb0e95096612782510e9a34643a54235818e1d72110c8f30e95087e2c08494842f0f9c1338269023e303a105c1311a3d07c62b682f483cb108431a41e38a7e26e20eec4f70fd9071611881e50c7906962f1849f034a068c0f7823c835b0bac179857680eb0e641cb80a71575018628481ac806723cc019806100761daa030c1c500c205643a6876306ca093c2a489b90eca17ac0b680750163184c5e280cb0161071601d874e80eb018403a403380661da203ac74d0ec607143a8403b80da01d401d41c98ff220043ca87cf038b152446641c38c0e18ca0d7c6c510021e5412487ce832b318461a87a48313091413441799b721fe20b6c60f17d1052612285fb0c3e08c411986210a260f0c5e74121848a17ec69040f78bf6187c11880f904ce07740d788c081c30a7c27884ce803f007c13f82c280eb005c070801310ba0d940b3888102c61eb40ac807513ae13cc29f889b0956134424685e880eb01d444480e102c61eb433585030c4e1b1412686130f1a05ec0658d47189202c203ac1671102058c3d68159002601d442e40e182ce22040b187ad02b2004c42e85eb111201d64dc853f13ae21dc31381370f5a09343c688f304da05640dc89b880db00ec017806101ee1e44477866100ea1f1c1b083ad0406246c503877080c300ec017806100da078c3d080a50f361cb431b81c9161a116c33087a9133a34f460986930e1205b430f86210a8205e45b1406d80c200ec0178637049e0384330807480c300bc2f6836100c21b14127812080c300bc01d8061038a0d8433083ad0f522c3469e806d12361dba036cc13133a1e6c3cb872d02520f9c137814916c50186017803b00da17b403040b3864a33842ca406d8cc20eb41b0844f127a027c58680d3032a246c05981290f121dec3bb872b0d1e1afc0c4820300d902ce58680d3032a2c9c50180bb016e20444208943000e1a3c34083e7176e19c42b18b01045605440a5802d038500ee017803b01661eb443b88e30d8a0934309878d013a0d940658d47125208fc12e825b015a068c2f685290bd102ce01d80b301ee23ba059c03b005e18dc05981c903c71b1412782510ede075e04e80cb1a8e231449441c981c2071647187a281c32c340698195154e03820cbc8b110110386405873d10c202940704195826636ca059c03b005e0d842f680b30f46238c362812184a2184c3b785e90196351c11f825b07a102ce2f6824f00c302bc08d813715a206243ee809d016621bc065854911e203ba01dc03b0f961eb4017806102421b141268613032e1e320c1c0cb025b03bc0968832824321ac0528747109209a408d81290f1a1054133894d142608b445481fb043a10b457384850d720ecc485817481c3060c1908323073900ee0178061038a00ec070807584d201d444c87c680eb04cc09081290236116c31b81890392034c0ca807483931cdc3f141c58d8a093c12886130ede065e20a88371aa100ee01d80e18f221e84134811b02521dbc20a8d511a621e4a01dc45b002603842fd8269025206243da87b90f7e1dc401d82a90f6e30d4310861f0a9215343e186eb147e242414f87c4831317ec10d88ea81c309a408d8129024204cc07087b1032a1dc2070c45b0c6e038406981950fb61f4439887d50311065620a8d50831302940c1c6930d021c240b686210c3e2c040bcc35d077a0e620b6c5d10bf2110c1cc40e180ea034e0fd8c0480eb1cac61a80d305b6153465d807481a71e045c680a50bf20d74193839880eb1e043bd80a50d260c241cc406181c20eb42278361127a17b4030891b02da01d459a860f12fa1944468811503ee015203ac3ad089e0d8449e80d30902042403a416d889e17b4309897d0ca217a412d852509aa1692070c3ad089e0d8449e85ed00c22e5459a80d3042e120408482ab06a634fc33f402f8026217401780130f3e2a9c42986610e6e2162017c017002621743cf824f154e226400988530f7a21743cf824f10b200bc3ec821b1426089c428816b0bda113c33f8b950cea09a43bf811b0d460d2c5a582ab0c22102406d402f8026216442987bd10ba1e7c127816d10a20294134811b02521dfc3cf885d186a214c403882d01c217ac42b898f10aa00bc274848f0c4a187c25485f905fe1baa070c8510c26351c12d825d115224ac21680e082db184c009844f12fa30f412d825d1256087c4ff877e82c33734469862e829b15746e8414995223422078c1651a55034e1d68a7c802f005c00986ab10b500ee286834d0766105401d40c5803e0afa05fca65097101d603c8142802f00cc00b87ab0f1601d412680bf183621d205fc01310b6) (ReplayFast.packedGroup 6 0x106c019447588ea00ca23cc4790065104e20980328cc7198c019465f8cbe00ca1d9c3b300651e0e18a8bd28ecb155c3b0c56705e91d6e063882c8e831794304860b070d1cf628082a709411cee0b2803a8e131c243ac473589f22daa16cc2d910991cc6190831f09d61c8614082ba8e1b0e5c2ea86fc8e13004c41646fd86420c9426546f79902216230ac55f0c2910d6235846700d210d2370c24504cd1b3e1098dea88c314041538bfc809f032c02740338fee1d8400988530d561d843fb84610c321b8401987f70f46118412786cf10de059c01d86f58a5a26c2019c4610c321fdc3b087a3049e00cc43789590dc301b443c40338ec21fdc00988530066118430c81670a12227c37088790cce1bd429684c103d60a441498355009a110c03d46f58fee11843d186e5849e26c2370c7610fee118436ac61900d91b3e23087a3190e1fda261c25307f2130a019c7f7006621cc3d186cf0ec100ce37288730dc2059c36a885308c21e8c2a186190fee00cc4d888788dcb118430c89810fed0bc617c828b05e20cfa370c87308c21b8441a880b0e7a07943fb46e18f061b5447988528dab1d8400987f689b315fc26c45bf89c616fa368c3650e4919e66338a648c9b33b417a438185222ecc1c0838c88c3118443a40d984da036413344d388ba1942230c7f70ec2004c42984610d561e8a230c64d0fee1d841018679035219343fb87610026214c43b809d0842226c3ee86bd09a61182367c78315a2348a33cc78315a2347a326c7610f8219e443088730fee004c42988770c9a1b36052894d02aa08b414e857f02d61324364c4ff096d1b1e1d785628cf31d8433c87830fee2b440098853013622dc589464d964a0c6c439887710f22c94605862f19f2102c32646798fee1d84009885301360d8443988770842288c1c68679104209e4588886f09ee03d408d826904da1fdc3b0801310a623cc45b81590f461b060dc84b08d7f0ebc5f743879a4a0e1a357c60908aa141429546a79a5209e461484a08d4b026c38e4575835215d2351c1db0a051a7e21b8aff08cd0cce1d783a085a314341a882d0803f0ccc00f44c39432188a077c4c301dd1a76261890e83b7130c527403b83b600ea15ac2b500750f361e6803a82f3130c0bc416d82da00ea1cac4c307291a4e2618ad48d17130c36044af895e00ea33fc9cb007519de451803a8cb325a401d430f861e00ea324c9650075189e6cb803a8c37352c01d46159a7600ea302c97f0075180e45c803a8be31b5401d45ef94c600ea2f5c995007516fe32c803a89c3138401d45af973e00ea0f5c4c303d516a653d803a8b4b2d0401d45a3989200ea2cfcb6700751676545803a8b332b0401d458f94ae00ea2c4c9cd0075158e4ad803a82ef05dc01d42a7854e00ea292c59f007514662d1803a8a0b166401d45038bd600ea280c5ef007513fe281803a89fb13fc01d44e38a0a00ea26fc4fd00751376280803a89b7130c54144d989c600ea25bc4dd0075128e26d803a8943137c01d449d89b200ea22ec59d00751156250803a889b127401d42ad89860ab2221c4c30b510aae26182aa874b130c2f8437387c61e7213bc2a30dc205d20efc9b9002212a209ac13508d5073e0508123016d031e00980c6837f17ec0df40ef83ee16a2027c27701dd00ee3fd8455039e013c01d88890ff60e946ef837310e2077c331888518fe099a1b9c7fb06e604dc3b24373809e00ec44483a50d7a073c3fd83730ae6159c4428c7f04dd0dce01d8889009e0e9435e844305ea026c1b186bd1bbe18341118373139e12dc45b857709460a5c32e890d075e17c2221c03b11121fec2af8557110a31fc13643a58076222420988710ff610843c3813104d2073e01d88890ff611340e78421074a1e1a0e7c44d009e00ec44487fb0d7a110c3c3845d039e134e1b2871c839f013c01d8889089a110c3c386bd0c1a073c3fd845d08c3032c67a444585d6033c67a4443889a1fec1d2c24d0d561e9a0efc7fb0eca22dc00984608077013c1d287870ff611740ef88710c321d94009885711e624b445b824f0076110c44543a58ff609444ff876483cb09441d241df8ff6077c3d38aa70ec9077e3fd88b71b6e11743c340f987d61892027c8870ff61f143f080f91112077c29684d303ca111442b804f1116024c0e5444583ca16ac3fd88710a5a1f1407c88890436203c3a0844509ae222c300863f0eca10c421b8137044e18f40f385110dce0cdc289c30108d5135e32e895c888b1fec43887c501f2111444444d58816107417a849f034d11162108b310f0d0796296844510ae1fec43887c501f222245988787084207940e1866889a71fec26987e083bf1fec3f081df10e2134e22a87fb0f8a03e4444841304361d945098c2710c9077e3fd87e116621f840ef844d90ae111622687fa83bf1fec3e280f90f0e1114444842103be222c60584d30ec9073e44487870842157c6e681cf05e9134e44287fb026e058c5a987a683bf1fec3e280f911121084222815908ba116c31b8d6310f62b2c432897b06c20ebc1c6882503bd13462fc83df0c39131e300863e837f092465e4029805206fa0e7c09d039e23ca25cc0a1016e03f445444a78142047405b449587f2092c520447b8bda194a230c09b10ad08c612785491839077e13c84b081f320f43a085fb048a))))) (q (q (q (ReplayFast.packedGroup 6 0x109a3f7c24f0b5e1e7a3f0c363080a22823eecb45189a32e2269c50309a51c8e67a872301e5030e0f880c2866714041b083328fab0a2c36d83208db31b6401247c599460ad23e0c9510a050ffe46c831e827b15fc24e405f80be04f2020c04107fd079602081e4878701041e147bf80822bb20a4c04102911eee0208ad6888b010422240f7808203da10bc041042d0486020812082af01040ab47b980822c023dac041119108e602082388f63010454f4191808206423cdc0411b29145602085148ef70104573475b808233723acc04114cd1cd60208a4c8e630104460472180822642384c0411a291bf60208d6c8df301045f546ef80822e3a375c04118a11ba60208b568d27010445f468f80822f02346c04115ed1a060208bec84eb010413a467d80822f5a33dc041158504f6020813c8cf30104490454f8082153a337c0410dd516260208af08a5701045b242e780820b9a282c0410cdd12fe020867a892f010437c447d80821bba1d1c0410d010c96020868e80930104024432380821a32190c0410dd10c7e020867c863b010424b42e18082285a16fc04111e907c60b381f0844b15f43ff41f19416178c4bb856d044a07c42f980c7179600ec55e87fc844b25dc2b685e303e2282c30687d9179600ec564885883e318243058a650bc6059c0f884be81c3175c11280e081b30d6406c42d9841e076216bc74d00261e520f4c167125d0626223810980821c1c38286df0df20a8410f407b854e0ec4166404180821ed44164047889a059c27e84ba80830c74020404586c20f342268678808301ec6df884d0cc2210442282e105be0b5c023804500820c9418f810916c20e8c2da8b930a5a06240b38947103104260848849064a0c7c29d84f30b6901ee03d81e9089e1eea0f4c323064216220c4c167064a0c8418f8b93057628542da407b83121a4c386807b0a0a0bd203dc47d0312042403d82d88343059c44f407b893e15542cd860f0cae14ac28485c500f6239c0f4883b034114161b18405141111f6422847d107213a424786fc88fb04240c486930e1a11f426e834d090200cc20282f514a2141403b865705b111f640c88390d260624084870d05c20b7c16b8047008a0104384847d0a022fcc20282f5172a0b62386c34908221202384c693108a13dc1918321063e1c22349c32306420eb42c4c8310eb20e7405287b883130424424884103121a4c4188589064a0c7c2da852d0a861e6c386873a8e130e5c15d835704f228a2349c83902122124420853b16d616261d1883909e621121d1c3a309da21121d1c3a3103213e442243a382ce16220c4c7ef0212212419183250312326c4264333854e0cca0c4c759075a0e8c1b0893d0bda042442482e105be0b5c02380450082062432a8651022a07dc02a8079082a36d45c64079890a01e424041898212212430981890fa90e8e08d8129090a10543bd4109908a1fbc18e87350d262104585810908261ec43ad884d0bda113c5ca4109863a1fbc39a8109089e21343ad831d0e6a0424224869316162104384872106c22fbc13c8731103213c41d14731870e19ac2ab862c87470c8418f82ba82130c743498b0b10821c2439a8721090a120403c834d05560e8c084873112f6050a398c31d0d262104585870909020d3440c87210fde0b8416f82d7008e0114020882d0e622d843ad8bcc8e131fbc18e8735075a1c223d8c31d0f47105c3d146938e421fbc18e87350b561ec442686070bda197c22786550ca207dc349895d08261c223d8c7ef063a1cd4033882d06c2104c3a0c3ad14110c7618e87ee8e6b211439082e105be0b5c023804500821cd4416874109ca13c427684e9103221044b38b608e8320c438687208e6b0c841918bf510611c3619183210e1917361a685cc8e4321146df884d0c0e1ec440c87210e6a33e431786310a5a102c17a85570f811cd66df884d0c0e1ec440c865d0cbe210439a852d0e8218ca390cdbf109a1ec440c82e105be0b5c0238045008220b43908b610f8a19743f788410f7e13e459047c585c2010402382d705be01143d88819105a1c845b08dbf109a181c3e2862e8e430c8418f84f70e411f16296830f0f831cd442047bf840619643cd47b18f62140c3ddcdbf10991ec63dd87ef0f6a20b43d88be706ca0e2c30d828c8f771ed404d882c8f6b1fbc00987588f630ecc18ec31d0eb11e9e3188cf90f47101c17a4787882618c23a0c3db16e1111612280f6842f094410b41c58c0207120e4c1af039110361278c1a85d7103422240198032245205fc2eb017d0e1e1d983868a7b012c29e466b87661d02167c509059d199e209892488b7116c33343b988b60ee20a3c45b028d109e22d8426876f116c1db466988b619a2244c45b0cd50d5622d8354828b116c0a2445988b6116222bc45b08ad10a622d8428806712240194483890600ca243c48700651216242803289031204019448b891600ca09fc13f006511262248032881310240194407880e00ca202c40500650eb61d6803288ff11fc01943b1876200ca1a9c35300650d3e1a78032869b0d34019447388e600ca237c46f006511de23b803288a7114c019444b889600ca227c44f006511c6238803286930d240194411882200ca20cc4190065105e20b8032868b0d1401946618cc200ca20ac415006505060a080328837) (q (ReplayFast.packedGroup 6 0x134e401842910be11ec26987e90a5e225c12285fb07b61882297c76d09cf246433a878e89a710a442f876d116e1ebc269889712f234045a284130c5e1e3c09b85571a462242269c42910be1db45538445082a1e3a23dc429141911ce33a876c888b1db4126812904de2c3406982010e920e8c40b8c3507ce1ee46848b8088531db4009880287ef13cc29d8c5e85ab14341a682d487cb13dc14084a919d212c45cc85d5092600341bb88c707ca0fdc23e43cf892e35ba1e4c251049e1dfc621879e874f12c417885ba873313c464b406f80e2263c0374353919e02e20f1c14100a901be3bf81e300de1e7c3ae87f30dee093450341e380de078c42f87f3102201c42b081f10c5d07ae1ed848683c71fcc037879f074e1f64120835300e20e6428381e30c6e059c44f81eb069a238c3ae43a786a601c41cc85070c6e078c0378167113e13040f583070e2e2d2a1ccc1e300e20d4c31b81670a12130444f8c2f03d50d4e03887f300de1e7c2b0885d049e1bd20f1c1e30eb90b6622584d283c701c4324806f03c6217c01787f283c701c4324885d02ce00ec29687f30fde26c2067cc8710a901c63f980cf0eba01c4037879f005e0b6447180cf0c6e1d74037802f063601c42d581e285b3090412688250fb1033e3ae807100de1e7c06787f3154e04dc42e8dbb04d21dfc12084e70fb1033e42f87f310aa01c42d5806f0f3e321c42e80cf0f4618240f1424984922332119c07f01060e9a089c15d050a12b2038c85b10aa01bc3cf885904661f64038885f0fe61bdc0548c05113209b442e824d026e18343fd407190b213cc037879f0a7e0b643f988590c2601bc3cf8203041601c42db877f079e08f42bf8cd9022611ec22b42d990b2184c3de84f300de1e7c29f87f30dee16ec2db82d900e320ec133824d00e21dfa16cc57f09e601bc3cf853f0e72195c3298821085a140c428848f1372077c2c0875d0952056c05282f904ea0e62119c85900de1e7c44d87f282c3086c300810104661aec1e486fb088103a61208c1a80df1ce4403806f0fb203a4296816110ba18d431786090c160f6c0f8831b1696215421184170efe0b6442c852f0eba04ac57c8af50b5a2a8423542d982c22174074852d0c5e18d4304860b169601bc1a9416982d2167a0b0c7bd00de1f6407482d910b215043de81610fe50b662d5806f0fb21ce416c43d7889e0e82074c85b00de1f64074885d0bf61fcc122861e82c3086c39c8807024103a6074862f03e218243058855169628040b084e509e6258442c416181d218bc18d86350c12182c5a5841708461dfc18b81f110aa0f6c03787d90e72201c3ae816110b20d4e10a81d482c304ac57c8af508d63164550867b15ca07e452f40e981d221742b9855f1696182c0b0877f0c62101c03787d916621fca074c06f0fb217ec30e80e90c3d0b663f98237848a11120e6c501054e241a074c3db101501be3f9806f10be1ce440380e910ba0d4c305863102c236641dd83db080e1dfc42c813104da07fc5fc41c790121dfa074c1630446025c0e6406f81d2184c03786550bda21443f981c71a8e1dfa0e3c7bd02c6088c3ae808b0252051605280b680df184c0a281c710b61fcc03781cd8efe094413481290eb9071e46e885c80df20ec01888090fe609740b182d900de1d720a2c85b01d20f3c12e825b10761fcc0a2877f00e2025c134811b1abd051642c80e9079e1fcc41d861301ae08dc42e83530b8218c41ed840707aa04c41b7823f103a071c0e68027028a35d403e43cf8c26195411d86a30cad08de39c880703ca1fca074ca5b085211cc30980e9089608f441d86150efe0f5c1e782370fe511ce42f83cf085a28ca214c3cf0fe603a423988090efe09444e440e9879e16740748809028903a61e7859d0c3210a407488b6879f08bc0d4885d06a60f3c15e459d94b61fcc2ce8613047a20ec30a8db70efd185604b8a588b3b10b4519885e86a72174306835287af193c32281630c2608f41eb81130476067c5a5819d00aa00d416c885906a61fcc39c88070196149e0f2877e85b31b8416c435390ba18bc67c855f169508de39c880704a2079442c8db71a1e1b841a940cf90ba18c442e860b019e18d20f7c1f11691033e2b38da080df20ec038859c8053033c66c861700de00a44198ce683c721644d0862f0c6233e42ab87f680e3012c02682610c26032c014c9870f3e093c3cf823f009a068c026885d0096236c04b862f0446263c0ac885504c2217406b8237005101be4c3879f04821f64127885d0c1a01c4037883280e3261c3cf82410fb2093c42e860d047e07bc06b861511b6149c04b862f0446263c0ac88551882012c0388073030a09842e380298052078c42c4615930e1e7c12087d9049e21743068c788b3b238c20442378cba139a014c85d00521834319850302da021c46d402990ba197442c860d0efe18ac20784231696263c2ce8615012e21543cf86f7044605645e2853f031e08dc136811b005203b2416c65f0ff520ae2a489b8904b139c3bf435386a61722370c56b0ab22d2a222c21b0dc209a403284448b9b14342e648218bda113c32a4819804e0632408c02f0eb9203e10885ca90171fcc12882450efe1f64404c097025b04b4577454f860214442a747fb8cce18c2096c617019e04b23fbc40716951fc635e8717131e) (ReplayFast.packedGroup 6 0x198c3ca87a90aee37dc17b88a902aa08b421c843f03ce33ca0e1c0210f2601143068633055e0d8404d836680431e443d5874d008a1e9415787970e5a2e5c06d87a106c2070c3d789e1068e131c4c283ad004209e44e8402183ce13dc6d48ac505860aec01081e885271d343c887ab0f4a036c3d08361055e26141d689e1068e079c2638b9709ee1e5c39687950cea1dbc04e838d04f22c446d480f501e62b1408381470576015c0f4c4c90d2d070e3ca86750ede02740e18c0b1a9902161b08740808b01141b289d0808b299422b8045096a1eb43c8872d046e1e52022c74d14ca01143d784570f5a17d41c2836305260abc2d5857903d20e942c38ae9068e10b43c989b3198602143b78727075a04ac1f9836e83d312940f44457870a01143d784b50e9a17743c8821b0c02115c3d08501157a00f43d4438586c60e143d681f10bd212cc319438586c601143d78385096b1c5c3c943858f221d342fa82af04362a142638457013e10b43d083ab0556113427e84ae808b01141c28d58808b2524022874d12920eb43d0861106c6112c1ec80d50f26036e6988790808b184415783b70bda036c1558044827b14b425a84b3027a16d22a9c4a91732123c2cb453d8bee17e4190448b8b6e122c2da41e983d200ea297c1f10c61139e1918c56891701a43494395872a165220fc3ad17dd0e7e330858e872b078413343018a1217841b18c9f0da2299216ec3010951075e13c8ca8816302c4479416d88260ecc5794135876623e2058c09d05d6075c1ca80b106ca032c4948723082a107c1db8ccb073e1c92058c39503ae1e6404e82eb02b21e940b68361075a1d3405887af026a14041648ccb083e14ba164c455059104d63d587970e5a25444dc827904fa0e341ed84210f5a17d4519863d0a6a1a7c21885910cf22b1409a40b186c2184c2f680b10bd21a7416e416d83ae1e6404e87a106ca122c3d7879101620a7c4a6874c8163140c0b680b089171e643d587a509ee1e840ac84e7071a09e425685d70e9a115e5098790872b059c0eb809d1035075e04e81590f56075c245895518421e9413c83950f82140422b87ae8917059c0eb853d0f5e140c2ee81590f561e944dc852d1206122a29ec3af08af154c3d041d783ae0ecc1d787a10a7a0ebc1d9809d05d6115c3d741d783ae02740ac89550b261ebc60884210917122c3d645938f4a1eac2c9838f0b3b09e44a845938f56139c3d0891d0729075e04e82eb03ae1ebc2a987a1075e0d84153856311f6304408b84590829154e2738c11076614f6000879089cf108420a8cff0f59122e3ca86d50e99115e2458613047a08ec0648457191d075e04e82eb03ae0d8460a816d1995122e04e825d015a264a23dc55b1b1511ce14f89090736345c24b80a31865111620589c486a30d4429e410f821e0f62214c65f0c610f5e2b6864a876b2c5458183a7892e30ca1cbc3ad06c217b41eb43818a160e02049c01306da024c0f880a887230d3c0194337853a2512141c487090a0d341da425787660d34245401f803e1e343a580a50eee1dd4009894d02aa08b43bf84c9057e093c355876e803f1dd43a580a5150a1dcc39587770002004c4a68155045a22a4333829d0992079c21f84391bbe19dc33184e50f1237dc1928bb91576007c56f41bd869a170a04cc0990e950546110875c825f29c44004075862a0bd201ec5610c6500065f184330722364c6aa88a912ea19044d180a70ba217fc2fe857f044e0e5c0b581e7053a132425b833709ca118c01e8323009201d437c86830d760bfc1618023000205d201ec43312ea17fc6c983911aaa19042fe88a9014e268c11381e70ba20e5c264833708c611a40b5857f053a12dc2728cff159600f41d38c39025e04e402d82c305fe11f437384bf0a0a0c8436985bb0e061c4c20082810506154c46c814b02a2095c0de405d80b60174234403d807a10cc1c88d5512ea19041d385d10bfe17f41cb83370546118c36e86df092e1c6c18085bb0b250e9e2198d7680bf02dc02f80b88293026c504838d07660a5a003c803074e11cc003861908b610a442f87cd082a052427387e8874f001c214885f0f1e111435587ae856f15243124007912e11ec214885f08261674436876d10061f34003811b02521e3c6a8859e800f225c239847b164a10a442f84130b3a21b43b688030f9a34c43f48979000e220c0b38b0711e61ebc691878e800f225c214885f08f6104c3b687cd08e6200c44a859d10da2c9469887e90d7a14b405284f3016e022c05d88b7044630fc00387af02b2080c54e84b1056e0e9a23dc59d10da1db43e6847b0b3f34c43f4447b8852217c44b88030eda04dc3e684730b3a21b433480a512f202dc04588b70e2e1f742ab847a8b3b10a442f859d02ce24ca2cec42910be225c44a8473110616742098b25075a13cc31487c517de123c3be459d912e16743f4897908e610a442f866908f615a42ab87170fb911ee214885f1006240c23d878f116e36ec3d7459d88e610a442f88030eda04dc3348361166209a4136878f048207e404e842114461ebc1c68b1102c635c2269c1670522113425e447388521f3440184d308e61fa46ef889709cf10a442f84e70f1e027445b83650a5f032c39144e78eda32bc40144738eda217c0a484e7112d052610d876d102e091447184730291))) (q (q (ReplayFast.packedGroup 6 0x79c0ad8019004614fc2544023853e123c27b801b099612a415d8da90a9609d43d88d1702060e6a00ac019091e13dc10181fb004605740ad81b70952123c27b801b14220a7c138827d086a005416087b1014e0d0c0818adf0de5005627b848f04e2284421a829f0996005405180a7016607a4070839a816717641c98228814f0a7c1ce88d9014e0c7a051c01504fa09c413a80a31502345a051c01511b1008e13581bb050a09f413881fb04060a7c24784f70036132c4dc8437058214dc1378023014629b41ca80b30e3210ec09240a3853e345c1ce835d014619e2137c53704fa09c43428687024a2a041ae8d1684d7123c27b84ac83770064101827d06861bc434a86f304e207ec14f848f09ee006c26589b90f6214dc0928595087611520b9c3ad11f5049629b854b092d044e27b8112803336ec00c405d891e13dc00d831f0d720e8c38786790a6e26e40ad8173142213342c68446803306ec13c8281003207ec136813700ba1dac3ae83870e9501760698019891e13dc00d801904d6017421b826c80bb09ac1378bc904020c9200cc4f70376123c02e84cb0562133400c828504fa0a04138801b024a0b9435d835f0bb6054c338406b80d611aa1afc3c506bd0b9627b848f003606ec138828104fa006402e84cb056204942668285078e176c1e28690824b1bb417284970bee17f4200846b08c60494375884a878b0f141df8462878f054c5db817285cb0f1c1e08462827310c45f2405d89ea13dc247801b00ba0b9421e81250272370c05944558bfe18fa21ec26d079f10dc134406b877a11a202ec4f7037609c413e848f0036017421b806b092e0f3a035c1bb09ee017421b8285091e006c29b89b902b601ac1e7c26d04d7049409c8324832b0e8c425405d89ea13dc0dd827104fa0654140848f003609ac29b84f509ee123c00d81bb04e20a0413e819504d6163400c82851372056c02e806b803609c4338405d80361c145e48447064a01741008139067630e4035426b892e12fc13587190e0608042ca8401162e19e20cac1a9094a1524643824f09a206541e7401989ee13d4247801b037609c413e829f099628d450881e7087a14dc4dc815b050a006221fc8d90e0100663388019115633bc192443d892e1c6464e8594886f06e40da89b8886b0a7c26581e7003109ae23e86eb04d506ee24784f7095a12a40db81bb04cd10a61ee8376881706ec0db826a879b0eb44c241e3827e078a1dbc20513690e962f286090c160a341c643878842342a1c2c58705421b7c1c289970b6e01a419a8680870b14cc2a28bbb17ca0c821c0c5450b6903363048cac818707c42108add012a02740618cf5019a2992061c421139e030a19bc601095d0b5e23f80f4858f178c22a862f19f215da091c42d013e17ba07fc12301fd00860108794858704ac1b742b58b5624e428685c4816317e41ef8620810b14ec2798c1c80430b5c3cf8085004202c43c9429380d21eea042c76f010a1eb4657874c845f0d841d6838883df0ecc3f041e98a2e2eaa090c12504d904164568171116503765ce8228812704e457e408585ae1e7c04280930f52198c01087930f2219743d780b10ede04c4396874d04da337c07f8731026209b413489af00d2037405e40ff814203fc21b810481271e7c01087930c1a024c09086330e2e11ea090c74d010a0f6c2058413083a18ac09b8ccb06de27043cc409380421e4c3cf80930a5a1eac3d284f30c1a1d3409084ab02b224ca090c791091a175c2478a13056a1e8206dc28b001e002c05e40938f561e9427985ab010a00843c9860d0f2e1cb4481876f0d7a0f6c2058413083a19a40988ccb17e20dbc287879904da11ac45384670b6210d421687a106c217b41d783cd066e23ea042c0210f26183431780930f32021401087931a021dbc3068ddf0f0e0f6c5e840938a5a021401087931a021dbc30687ab0f2e1cb4049847b0f4a377c3c38cf907b604c46658bf10a1e1474136809b0446229c0ac817b086a26e427087a0812700843c9860d17b9021601087930c1a02145ee82c6810b00842e0879280431e4411787970e5a00843d686c5008b17ec10d82370c3e15040904021810a2cc43b781e9084202740108add008a1e640b3838080431d3401080db0f41008604e842114460d843cc838d194e0082042c085082607a2042c0850bca024c304860b0f3e00841c38798810b0a4c3d780850f52198c0f782c30f3e0d4e00980a8858702143d482bd8cc61e1a042c2930f5e1804033879f010a1e6455e80670f3e0ecc3e287a101b61d32149c1e90cbe181c3c34085810a2b7414942a58bca19ac0f88ad283d30b5c3cf41c3883610a2062c4f700022acc218863d0642079c2c886df044e0a9410e88d90d1e03120aac3090c3a151c23e4085810a1e8401087ad008a1e940aa853b0f521e443a687950d9a01b43d7415580421eb43c8874d02aa070c2eb8a130f420d841d68389013a1dbc128879483871e443d5874d008a1e9427b87970e5a12ac254815904f20a1420f87a1014a070c2ec843d0455070e1cd82b306a5055601087ad0f221eac3a680450f4a13dc30f85d30b9e12a413c841f14261e82010c0210f221d340228793057a183431982af03861e8405281550f5e302c32f87950aee0edc09b8311152a0e3a0aac7910e9a02943cb872d0002) (ReplayFast.packedGroup 6 0x321c3c740538ab21dfc111816700a6302c1c4878f003e1e0451083ad06ce238c35e83ee89a715643bf87750f1215a444d87730e6e1e34306809b0446056426981670ee20d943c2855f155115a62ac81610efd13961b086c689a715643bf878b09ca13cc27c878509a61de22b2c15919f9157e28185010f1e007c3c0455d80922c722acc77500261d2a2a9c1b30b99154612a86d308f912ce285878314ba109a1e2c55105ce1c520eac2eb0c5e182430583c505ea06cc0ea43e78206111a1e3c76b0026217218fc75700262072107c63119f203342038aaa81cf12cc1f380e70192083c18f435d8f661ef4009874e825b04b442a40a78512029a048c289012227ca0d6c3c705e904b61ae87f8804304b401041a9835206b2163c1a9058d07560ea80208a8b310c010453390120082297c1a90fe1145e6e5802089b3261c01044d59b320082017c1a9005d13360d486f689931b3c01044bf8c06008225ac627004106960d481a480c3018401041af835206ba036c1a900d907260d481c881e303c4010414d829a0082167c2cf004112ce4c18020895f1adc010449b8cb2008223dcdcd0041118e6eb802085db0bb4010445f9086008222bc5af004111564f68020888b2ebc010443d83521c5a21dc1a9190507460e8802083db06a40f644358dfe0082215c83f00410fbe0d48a9a841f083c01043e794e600821e6c935004100c60188020833f067c01043c78abe00821cec55d00410e560d4857a870f06a42bb41a38352068a1c2c8e5004100de01b8020806b00d401043498ae600820e9c1d3004107660ec8020863f22ec010431b8ab2008217bc56b00410bae2b48020842b15bc0104213842600820d9c2150041058e0b18020833706cc124819a85af0d9415ec41304460e2438e8167070d030e3b380c30f121ff4009812910b2026c0618789116e109401041838e8608dc3e340c38ece1ff40098859013a1f1c0618183111e2a9c0a841838ffa1d9c0098859013a108415e860d03050af63b387fd018604dc3f182bd0042090413442bd8ffa1d9c0098d1910b1030e3b3801310b2027420a822f10ce0af4447816d018634c43f140c3813a22dc35e80c3057f0d941b342bd8ece004c42c809d116e23cc01086d502ce093c4488a4513610a5e18f8020833b067401042958bfa2de20e3c1c7004109fe3a580a50f0108d642384688413243434e823e8273123c2c38c09115a04e415083850dc61b7c36587bf0b6a16dc19e82088387278431e816b09b10366027875280cb09fc010825900ca0c6c3b682350ece18bc318878703861e8c3ae874b0a3a1d4c10182950ca2113c06c42958bda036606c875e84ff0964032831b0eda245c2af87a684b3197c12c4235846a09663b6806580ca1d4a11acc0b0cc61e8c2ab8916840f13742d4412d9a8e09746af4099850e2924597404f846a0194096876b040e013c3a8809904b21d2c210809d159609a43af811b06c2288c56980f484b3013c3a88b3100c90266096876b00ca08d431b839d09aa0e52027c20700ca08d412c802104d2046c098874b0132013a12cc12d0ed6019411a829504b2340413f4295825a1dac3068065046a240c13f42598c6e019433481a9025a0a543b54207825a1dac03282350c6e081c0d48241049a1d443a5860d1a02027417589030eca19a2103c23502c3026c0a8c8b7004104b611a82590bea0194310826908be18fa032c06502c200840a8876b046a0914128875101321d2c20a812c80cb05443b585f50e521d5410380650eb218fa103c5f519220afa032c7550e5205443b581610bea079415f826704d2324408f80650e6105860a8876b0bea1ca43aa824f0c7e034c13482c1023e1d6207bc2670436080407b4151846a05442f289710d4a05443068751046a17cc31e857f0c7e10b44b8841302c20084120820711361d9a103c6630692172424381f91b5905860a8860d0ea208d44b884130c6a081c3a5824302c2198c3b34207882618d404e803705ae35e20b0c1510c1a1d442f9863d0b062bd455e87550e5218fc4b882f704ce09a41038aff14da05843a74151846a104c0a88763052e1d9c15e856f0042030c1018d9d0e950af61b58234852f198c5a44151846a054415e876682a30a5c101853f0afa13cc11a841306da0f1c6ce8150878f056425883638136075a14bc23500420dac2af84131b960bd414b875707660f1c5f34297846a12941578363052e11121b1c23506c612941c383c7813608d21e2cab700410e763b3839d0ed608342fa89b1093614b40108abd0e750e7631b8669046a14bc0668d24872b07c4297803d0cd10e4e2b28020870f0ecc2098caa86d7104c31941e18b7607842da435f97ee00820b4c16900410d76009876286871d7c0098850863f07c449b416582ca0082187c15902a10b962a185b6858b13e421540fb81fa03ec45442c1980a08041278c350dfa0e8c1f387b91a1211f2158c24f0bea26c45198267148209a457f854d077a1cd213ac24f01f2153429c80b10e4109c612780b101a61c241f7836a84df086c4d2426b88262fbc2f6844f0cbe23ec1628480837707c418741b781221bba092c3f50ddd044e2a985b68167096c11d407b869a137403d40a7891e0a0414386e881470d841e64023891e044c24784f7095a0a7c27b89a714220a7c27b848f0996)) (q (ReplayFast.packedGroup 6 0xeec03485b10b6618f414a85d30b9e089c25584a90296004434782f080db01043ec885d006a1834036404b80821f6442e8035083614ca01cc0410fb221742be80298052099a01ac0410fb2217401a8051065e18342be86370e7201bc334804f0b56313c09b87bd0072215407f826d11c607e40348cdf00521cc43b282f5086e1abc27f86988073217402087d90c1a00d431b806f0cd2313c2a285610a5d00d600c885d00821f64306863700de19a46dd81b302c60bac31981d903a60c5c01c819d0096098401a405180821f6442e813b01de02a402884cd05c604dc23583db0d7a10f43b2405180e204ec07780a910ba01043ec860d0c6e054404b80190252051433482eb00a1051609d80ef015201043ec8151012e0064094885d0f7a022c0fc816308c6183403687a3169605141df885080e304ec03880ef90ba07e402087d90c6e01bc07785ab040619a412c40ef82ce088c037860d018626842b081a70c92142401e81a1012e1e0c26087d7084e03bc38583d5053237b426d81a505960f3209dc85d0afa090c1fe8855015213cc061813b05c50ff642e80410fb20ff410a856d0ab610f45a543fd90ba01043ec86bd07b610041de424380821f6442e824307fa21541ff86bd07b61006027813708d50ffe31b85610cd201ba1fec243094a04ec054424390ba0b8c06180410fb21834121885504b20ef45128a9c877b059c03787a3082e18ac24f863b1a5509660b384af0a8a0bb43d142438c1a16ec296853f0c66058c3d1841b05d9010602082410486040626c801880830104471804e80832174020825900dd010642e82e300de26843008739157a2bd402086b9020209fa0e3c06f0c6e186433285ab0fb21ce411b87bc81cf030c0378661000e0b8c42e85f501ce14b430f861d04a20f6c0e340e7818601bc3308007009e030c073801905c632bc42e40e78a66102420c80e705e907be3308006817f07bc1d982910a0e270c17a80bf0bce0ef217fc3af06c2137419982a70ac610b404f846901760cbc52a426b869a09ac17f85c687bf113c00340f581ea00621e7c5711712223a1e0c40f0031070e2f085e70c02070a1dfc44918c90ef620889d2873f23cc00c4397878e200219dc5ab044a33da171c66305c6101c5ed42ff9746001a171c2e305ea159c33187a30c690b8e331855717b10b6e248853709550b66203841715550b0618f87ec856f0d0c3fa427190ba1ce4403827084ff1ecc3de80670f8d027604e8018818b0cec06240f793ba03da135c34d073d047e12880d304d232bc08f82c0842f0b6400341fb955e105c2038b4706f618ba0eacd0d042d072e61f82de827b0b7c05c4133882a006207ec129003101b620b851680bb13540ea40538ed621ac69887e680471434171401f84f22afc09e40198eea01b43c281cb0f1e15a43c58c870f1a006402984e918fa1e2433185590efe007c31f85f30f0d007e02981cb0f1e09ac2c8801903f6046c3ba806d0f0a15a43c58c870f1a13a463e87890cc61564333877f04ae1de43bb842d01fa12141d687810e96007c0118439026609f402e426b803207ec08d877500da1e140e5878f0ad21e2c643878d00a613a463e87890cc61564333877f04ae1de42478641073210b43c083ad090907ee3ba826d0eea01b43c285690f160f3c02940198eea1e2c2b4806d0f0a014c24784e90eee1cac00c84ab03be056c135843703f608045e483fe84d71dd409d874a80331dd43a581370f1615a4036878500a600642ac854b04d6036c205895084d701b43c285690a6e152c0e5878f0eee1b5c6e18504839715a403687850eea09ac145878d0c0e09fc296853f03961e2213fc5590efe1dd403687850ad209ac3c582b70516014c00c8779091e13a43bb84ab0952057413c827f19f6143c1cb82ff0f020ebc16d4397826e1d2a17fc46b08ce0be421787d485b715643bf83610bda0e2c045874b026e28f213fc78b00da1e14029848f09d21dd415b84a904f215643bf856900321de435f87710f160adc3ba856900da1e140298019091e13a4255815d095209ac2ac874b04fe04dc05d846b05f2018c36c42b784d615a403687850eea1564145878d0c0e20b2145c24f056d09ae1ed826b05b60a2c2b4878b00da1e14029848f09d215643bb872b095612a40ef815b05fe10fc1fe428b8ad21e2c036878500a6123c27487750ab21ddc00c84ab0952057417f828b0faa1b6c3808401049e30d216dc56900da1e1429f83bd0f1109ae1df878907821e342ac877f00da1e143ba80530f1615a41ed82db06c209ac00c8bbd0ef109ae1cb83ad04d60aaa1e0c7750e6e15a21dfc3c107760f6c2b48775077a0efc4e3878c877f197421543bd8ad201b43c2852d0a92135c3c642db877e014c0368785091e1e2c1de82db07b615a427485590e561e0468b840307be1e34264852d0a7e135c3c444c9895612a40ae815b0cd9100e1e082db07760f6c2b4878b00da1e14029848f09d21dd42ac84c90f1214fc4dc873702ba100c3808ddd095113262b4806d0f0a1dd4330842b0f1a093c4ab442b92ba155c58243ef85fe19ba068c9b10bea18f451983bd0a9d00d611d823d033a035406880550856132401a81d880db26242ac809b0efd014e2b4877509a61dc42af874b09fe15643bf809b044605ec0b385a306ca1e14029878d00da) (ReplayFast.packedGroup 6 0x8943e4814d027621a414f894d0ed10d6e19d831506a6331c28e822506b60d341d0835f037d0e860cd825a86bf06ec12d435b8fca14b41ed82e311260d4c6a287ff049e17ec3114353880a0cf6191885a865714742de83150a5a0f6c17182f5080a090c037839706561d4c0478c62865714b41ed8940825f0364009812e86471da400987fe862f012c097430589fe05340ef81c708de046440741178292051417a410f822e043a103c3af040d0a56272829506650c0e20e8bdf06550bee5ef8ce30ec218d2016c54b07e200b413e830480e701cc1aa42f1826e238c236826c85db13cc31c42df8ff20a043ff853b09ee1ccc1fb8095035612c4254800d0ddd0ac60b286c8802314ec2798a130ba6175c10e8c5b13aa12a40ac801104461acc129809c81fb0d841d6813b07be03f439342a7885a027c2f541bd89ba06f214ec40512910a6630d884e840f0d84272833308c2045c5f38206852b045c103426b87421fd210cc21904d50a3e1ed8aae80fb009c1a7803100f900de01b81d884e3094c181426b87822aaa130c29d054e34143fa421f853e087c239410b8336042c3d987cf0066086c1d8825d94261fd212dc211186d05d62bf8165091e0e620a1c17500a904361a682570a1a120408680350422289c14640ed94761e6a06bc0d702850066076801881e703cc00c413f827e00620a0c1410031096620d8018848b106400c424388120062018c031003103ae0758018846b108400c4097812e006201bc0370031086621180188193032400c40cb81960062107c6370cd1082631b845a840f18dc22c41ff8c6e110a0f1c6370b4d001e32d800683bf194400341d58caa001a0e3c653000d06fe32b80068377114c00341a58a32001a0d0c25b000d066e12e80068333190c00341758b42001a0b4c59b000d059622e800682af1974003414d8a06001a0a4c611000d05163078006827717b400341138c26001a07ec3af120903be30380068007000c0ab40e789ba09aa068cb0f0769017e56c805e819f066c0cc40c7891e077a059c60d041102a66c98ade813307c4107409587ea026200ac2010029021e1ad842881070d940a440818bea18f200bc57d002d008e10c802280e314240d0406183660182036c2190e5d01a625283ce80a3141c147404b86a60022024c0c70011011e00487f2808b2004020c2e3018500e60f18018806b112c003402f883a145a014c65f000d008641d800680130104004875d004221741e488e28043010400480210fb21d7409b816700de129401a80070c0e197406180e905f60f6c598836f0032207428580448043008442e804100121d746db802f0a8a0062010c035000e01bc32e80c30012184c02080390052011c0b28021095e00644a783db02620dbc40e84b3001200d4003883b04da07e428588188053216c01a800700de1974061861300820024101820b003202540248029169501262ad852e808f0d7c04a845e808b181c1af847b029a2d2a017c035005e001a020c009006a001c403873900de198432f80c310ba0f2439b854503aa006201cc041001200d40038039089a140c2f4808308a900e601a80070012010401c806f008a012c22685030bd2137c25a8087191208fc32384a303da156c0234045807200243ec80450186012442e84b5048200d4003806f0cbe306c3ae4049808a030c3ec800900720f242fd861f037e14b40b4404580de00e4004844d006a001c22e820708ae181413886608073002427e8045089a00e40b28a96807300d4003803900a1011642d881d006a001c281800909fa0114061833909f216641018165097e007c01d4045801200d40038457009619740dd4041806a001c309800903e221743ec88070e720102004c85b001200d4003804b0092030c01a8045000d0126004804900a300d4003804b805e1d72024c75d0012215429f820309e600d4003873900de197c09b8a9d06720cf419a812117e20c8c02486d70e3e036c0894021833a02ca004c75d10b6215401a80070042217400480458cba01ba004c85d006a001c00480398cbe01ba004c85d018600e401a84f3008a04dc39c826d03fe05443de808b012e073c05e80b700320c8c1d180a5114e1b5c3878235067216cc16f80db001212c2022c093136e0f6c29686bc8073217401c852d006a001c037865f026e181c31983db08d616cc136403989e600d4003806f0cbe04dc3ec8739136e1ef4698821b17e22e5c136822706460e8c02486d70dc61c3c35d82350b620cd419c80db054212a45df849302e900864038739007200843ec8041848a01143de40218c3201bc24480c3006a001c30980210476012c66c80410869012e06188070e72149a020c4190a65008601a8007100e1ce441d825b03ca006404b8141004100e60378035000e19846db8100806b010401a8039019d010601a86190c6e01bc33285ab08b6039c0e34039806a186431b806f0cca16ac1e484a5100e1ce42fa86210562034201ac85d00821f640288855006a0ef456e86bd0ada0bd402782e300961334136803901f9014642e804f006a0b8c02584cd0afa030c403873909e614fc13685b718fa162c3de85150ef61ae4028808102e9014611388b315322eda025c57d10ba00d417180c300a201043ec8739009600640368163009e1ef412c82ed025221545a5826d09e6)))) (q (q (q (ReplayFast.packedGroup 6 0xcc121824503d7001455581690b8506b62a485ab049229e43e7842d035a06840cd8a1300aa174c0a0834f03d618720e8c42d14f1071e1ef83b103a2071c12487ce83a305041c841ab8ffe1ccc092880101de00a41b8808f03a1049614084f70a9206ac6938bb109520574092425981de07420e3c3df0276044c19d81c703a900ce019824b900200a40fd403382c2011c08083f901ee00cc0f7824b018500ce023810107f203dc12c87fd04c61fb41a6855300660c6c17b87531556023c01a845109020ec43fa426387f20a043a9808f06fd0966023810107f203dc125c7530483023c10041b789e614ec1fb81b70951032614084f7176206ac1fa80c8828b03bc0148786821f0ecc14e82f5051a10441c740fd868a0e1a03cc3df01fa0d841d6870d028a0bd40a48405021e121403c80d6828b05140b4833a845302dc1bc809f1335080629d8c6283d3092c3e741db80ca1daa0e6c1cd0c49074612c863081930a0427b8ceb096212a45cc800d09261414356815e80eb01d40648054839b306430e8309050e17e42fd8550838f07dc0cd8054837f043416a41b98a3e14742d44037869200da07bc0f70ff106b608981bf047607540ed814c81bf017c57f80b680b323dc02c40ab89da161c17240198062006202cc5f507f2023c53885310a82129c1b98379171611f409386a9017a02ac02c80de825b09d408f40f781ee1d8c0948425035903de0968763191606b41b280f71102003c07782350c6618c41c68311057a055c1c3887d0a46147c2f4819901d208ec3ef40f78ec61f0c0968c8b035a1cfc1278aa701ee04cc3ef838d0106032c18980f28033032c00c40c98226066c06440758226068403a41ad82c204b202ec15700b90326064823c830704ac233402d866200b2002c0050ae9040e50e853b0305038e0b281c680eb067411d404f8c5e0c0c31a402f8d7a01d4017400f801e038c081804b013a08d402782bf0d79013e02581b9009e06b43e941b9813a08d40e681d10f0e0d941c68389162206e20e8c5e506cd073611a836b0c6a2a4c15281b988fe03d2027c04f035b06b406c41b586ce18ca0d6c1370096027411a88e304da09040fc8ca906ca2c4407a80f3020e051c026834b0c6618241c24153935a0e8c23e8ac51b0e11ac34b84c505b9013e025809d046a15f43ef87d109ee013c471813704da07e40a987db06c20e3413c8b1101ea03cc0838147009a05c40b188d503a2083a0b8c1b50d81054e09b8dc3086625d464e82ef17fe19042fe829f1735040e007810302c2012a017c60d005e17045ef81ac820709346dd826705c6080c06140e3801e040c071804b0afa054c24784e9009e0bc40b0415381c6012c3e1800110c6045c034c04b009e01a44714117846a0274510410381c6012c06c809b026e09b4271836502a2088c6dd820302f608d406183a51a520bec31985bd096d038e0b6804a81c30ebc3e281cd052901d6175820e80df0ebc17f859d0715003e025800f00de09b408d876b026e0382037c04b110201bc007807504c6046c3b588e301c304a4099809d06ca0e3458880f480eb20a440a82690f961dac66f8161036a08040dc84b10956316c142849305c208a2007c88100960384007826d055e038c03a4077813a01da071c57d086e0582070c269001f003c04e80e080df15f4440804b09d213dc414806f013a01d413480e18ed604dc03bc3b3026623e203ac82900de02743e5876b02a216e41b280cb0112027c114822d0ba6054c4d1863d085a0ccc43581e704ee2532037c00f04d201a61268160801f04a43b5400585c616ac002800f006601a42228801009604cc12689ff01b100ce002852d07b629c2007c0050a5a0f6c1718405025e011a004c0130011001619581ef062a001408b833a800b14b41ed82e3000a101412182b7008e1144045808f0ea60e5c0158150800b01d40078005063500ae1278624800b00141a681ef0b9614b41ed82e3069a07bc12d81bb037e01dc0cd8033035e0ecc3128396801f1434002c315000a155417a802b00de0cac002839303de14b41ed82e307760f4c121821706760c2c3a3881510521f2c435845106b2294c14f800f1a2e09ec18e8a470732040c07081e9074d01be18a80050aaa0bd40f7840500dd0016195831501c6045c002885510460b8c1ed852d00560cf4015880d0e7e07bc29683db0676218c228835914a6003c13d8171053e0e6c3e180e1044e05bc46c853d0c39038e0f7802b062a0d4c0718165022e0c121a9c2e3000a0c541ad831b00560d4c0f7811706560cec40f83db103a1144296833d06be23f44f3435f81160ca21adc02b000a0d4c0f78315022e0cac19d881f103a0f6c228808b0a5a0bd410b832913710d4e00281ef06a60a0403743538a5a0f6c5d8806e867b20a4440885d09ee0a045d8433b87be04ec0ef4005880a0c54002831b05e9001609982e30a5a0f6c002830b1101001609982e3062a0e5428785210a3a001412983db0a5a1892002c1ef005614b417185ab0e8e205441483050556123c0b9886b14220e644dc814b03ce16540ae800482e70f7c09d817282e307bc182402b862a16ac409874506760d4c6a28cc71a86143c290851d10fe08943e4835b104e0d7c0ef83df10d20cf4099830509d6123c3b4802b185a325c0b78171000a16521afc35b104e) (ReplayFast.packedGroup 6 0x5644dc801786ca053400b401d9002152402383eb0c4a20043a981af0f66044c1f585490fd61ccc38881250ba21fb40d6850d06ee13a413c814d04c20ac433f82d102ee07b402a801d022208fa010c0f70062002c002853f09e60084049876b078e03a404e87e7044605641b28c750051024e27982030a7e16ac049824f13b202140ac81370441024e127804716721d543948274804300c407b84f3000a002c29f8801012602740e48113044605641b2802081271fac39980f709e6011c1f581ac8063002c07b87ff112615241278323008e027446687e502260d940658929002e08f409d819b0159005e08980cb0bd208f411f81a10a52068a00ac0170ffd002e0058031002a058c499835c802b0054002810102622fc40b08079808e004c1f68163122229843948223011611443ce83790bb203740ca401580160054018c05d01850056018801480eb1a9c1c640318ffe03dc27980050fd61d4c3d9810102560fb44fa808f169e2b342538dd503061e743f680b70fea0d5c0c4842d04c2027c09d83aa801b0a1c5d8400b8016003400cc013002b0584023400d8ed6002c00280f7003205843b48047002a14b429a854702c6030c0d98ba5001a01e43a881d9006201d203cc3eb16de04c41288a0508d602c4149400d87d62dbc1408d1d14d627a40438251001a1a6c19040158ed2011c1f58755012a03245d284d10c4a0c243a8825100ea005402b811b0f7611aa00cc00b000a03dc39487550032058c0f2822080331ca43aa853b008e0fac100808b012a2e9407c871109a20c24049875104a2174c24b874f00ea037400c80790649002e400875302c2001402380a1020204ac04783eb017a1a240058ce4815f025c11140a187d603dc120853b0ffe13cc3f581cc8107366c2ae407982362fc2036c62f17be25b202fc6310c5e0f041bd405381de014c318862f078226ec061405b829a038a029c1571119008601084aa806703bc3fe8b090c620c9c3174029822605341b682c900420ba460b84ac80431234247814d0bd10076089823a802b01d404b8018800f03dc27980c2800b00840a2800500be1f2a002c0070052016c07b802100be01b4041824d025202140f7807910d6029400a83b30a1a0d3400282ad05a6007405d401590d6021441482a900a6044c13281ef03f2005401940859406030a041c06d0042017c01480f70266027404280c303de020c41483b3021e14341a6838f02d204342e1408381ee0084014805f00da04cc04e822f010a030c0f7886b02ea088c0c0818519da020a042c09d0a7e13cc03ec22302b2075c258406d82c2008202fc00700b632bc02f4005869a07bc0b281bd04b600140dd848080bf008403b8021000e03dc014816102660274117824f0a920db4154861f0be6017c0f7806d09d20ac40be803280db093c2a4861f0bf20a2c61a8a3b07de08c202fc7370185016e3b580f700520084003805b00be1ca43aa811e80bf0db439b80c303de04cc04e805f069a095c087813f02d2096a02fc24f0a921d5c27b830f13b1016e15c80208067085c0a6816509fe19fc3264029800e005e00b8768804f05bc3da4021800e011c00980f7004e076c0108029063e00cc1ef83b10026076c12785490e6e030c0f7834d11e21202019c00701ee011c01380210686004c0ed8029049e152439487550e9e04b404a80d3078631845d680af05ce1b7c3ac80fb0d862fd439a82390546016c41581c102b6033a014c4f7050208c2013c00701ee011c009802903de030c3b480130e521d540ed81e5004d00a602380130e521d540ed8021004e09441fc81e51a361894061831f0a5a154a013c01303b61d54394874f02c6009c061823703661d4403a814100620d440ec831f0a5a0322013c01303b61d542d5853b020603243a8831f00ea0504109807c8043004c3b4401184a60fe431240078ea600cc07b87b3000e0084013802903de200400880c2804f009c0778787000d009e01080070f661d4c01980f7100200443fe807900be0ecc286834d010a095c24081bb01ae009c0df806c810b00cc208840503d5004612985490ffe1fac39980850c4a09e41ed841f00210086050802903de008406140a1800e04cc05080ef0c61028600381330f661d4c07b80210ffa0274117813500bf1fd405287ff0fda0aa40ba894d045a0a7c0b586c8804303dc400800702661ffc3d987530fd61ccc04e822f002300443fa4007808e1d4c01980f7000e00844008041005203dc3a9808f0ffe13cc3d980330a7e317c1448287094e0b8c07781ab0fda017c3fa80a506b229e422880b7085a03441ed811b0a1e18b407e848680bf03bc3d9813b07be0ec419d81d503ee017c6ef825f0909017e1ef813b011e1ffc27984a70e660f6c16c879d0452143c0d286ef024e22b42954021811e1524261400781ee00cc3a987ff0f66011c0d587eb0e66050c01481ef1002030c2a484f3012a07240d683db07c606dc13c828906ea001c3fa80a514f212e402f83a70b0a07f2003c7ff09e61fb41ef83b1000e120c0c5811b04c202dc05e848f115a02840e5400787be04ec089832f069e16d42bf8021000d06b604a854917620f2c184861d0512056c2fc87b48287096407b80330ea61ecc02381ab0fda20042a481c70fea06b43fe850d069a07441218283027e05040a1825a8487)) (q (ReplayFast.packedGroup 6 0x13bc1638007067216d42c181e10b760edc39987eb000a011c3d9800101fe10ec34b83610a020aec486827d0f9e2acc26340218006003c3d98003001e20043f68021004e05b40234027800600840ed800f0fda1fac01384e304c200e433b87f480730ec4280803902b208cc1114039802e000c00685ab000e03dc29f84ab13ca123401640218042000c00787b28063162c0fe402180060034000800f002e16ac00380f710021fac39987ed0fea036409c8207008e00840148030800b005c00185ab001a001c19c80f70a7e16d42c184fb1b8600140ad815d0f6900b61d883690b7d009e0068017000603dc2d580070a7e161c24789b9018e16dc2da84a902b6081417c833f0cfa02a43794021801a03dc00b853f0b56001c0018a3b1b860edc00289e515ca16245c580430d1900762d481b90e7a07d40f14017818603dc0108003044a007400b802d0fda009c07b80210a92000c27b8047013a088c0ac836507a100b60018c8701ed005e0018225003a005c01080f700261ccc09287ec803b008400180f7003a009e1298958803b00740138077008d00ae04e88f8804f008400185f501ee15241a080170026007401583b10fea000c1b680270a1a0d74130867680570074010861901ee152400185f5002e009c286801300060db41a6831706ba0f6c1308c71059a0b4c18881870b8e039c292842d0072120a013c017000603dc00987330fd6089401085f50a92123c4ac89b914e206c40ad815d07c60fd400587b480430074001800f008900760618021003a00961298c6d00050076001800f0f66000c00788010fd600940238021005604ac00680f700021fd41b0801d0a020bfc3f6802d004e1f3c30682c9109e026c0da4027848e009a00ec003025603dc62c80010fea1ccc02384e9003a014c3f6822302b205e416d868f043a05bc113405386c20ca40374033930a1f3a015c003001e1d4a013c4c7043609bc1a38431038a064a012c021002e008e047812b01c900860118021008e0034001809d01ee152453883db1952321c13c87b30002088c3fa8159144207742584023800603dc01085490bea1c42010c003001e200400680170f66000c07b80ff00021fd439987eb0042011c04e8235022e0d8465487ed04f22c4427b80f301ea041c08d814700ae008c2808d8d0f9e131c1a389e11b86079c0a94023865205e2010c0310042000c07b80010fea1ccc04b80230fda13dc5358281000a02441ee8190804709842d2821900461f3c35e8ddf044605ec2de84e08047131c54281c3054d008604b8329012e03dc00184e9000a00043fa87330fd626e416d80910a5a00843e786bd04320da40658c89011202cc662811518e500864f08dc3004d005e06c8002801b0894001400b8b1a146a002c3e90a960032001c00501ee002c00b802100061fb401180250ffe1d4c4fa8047067214fc27b87b305860f6c1f083f103c20d8c07640258fda0ce43ff80f70a7e13dc399848f1372056c25485b50b021d4c095806b0d1d008e01080f70016005c00187ed000a0094400875313ea011c061815701de01b2001c021002e002c00280f70006008c1d488008047008c0a687ff09e614fc157873301de1d4c095802b008e00cc3fa88a7114a1ecc5a784c9011a1bba019c361075e0a643e2402b8ea6008c014c08f07da04ac56d8183016e1fd4216809f15d617aa011c7ff055e1fac3998753091e13cc29f812b1372056c25488a70992029c566400381ee008400b800b000a1d4c0018029018605940a680ef02ae016c01181df023201540d081f30f661f3c270821b04b9000e010800501ee005c005800300532004012c54904a63252001c0210186055c077800300da011a001c02101ee002c00b82af0ea6001404783ed0e661ffc274812b0fd62b6c49d87b3050e0a2405e84a706f22b8c2ec80250ce2125c0ad816f000500963428705004a111c03184648043001400b8dbb0015007604d8046802f002c07b8017003a0084019853f09e600a40238235013a01f2014c017004200cc3a9801d0016001407b8029029a1ecc279853f076e00ac018c159015d00ae279853f0fd6316c4fc84ab01221fb4246849309c60984250849d02d615fc11581fd05c100a6279853f0ea61fac399848f095627f40ad815d076e1ecc456867d0052308c3428325004a2dea014c1cf0279008607b801d002e002c00280210186001c29f8029046a02740158223153a05640c2817b067226e41b287b7029a01d2015c36d040614fc09084f505da26dc2dd8335005602741948c5b15ca2db4041402b891e031c082801b09ce12a2014c0210186080c29f804700261d543948121153a0ce418f82ed0afe00a40a68097044605640bd84ab09c212342f8402998ea248c0ac88cf15c5008607781570c6233e431783c11b9d007600b80ef00161ffc02985ab0ed2004c0238235013a18c431987c903520d94579838d06ce0ebc14688690a46147c2f48199047634c43f240178016001407b8031003a00843b583c7026e09a413685b9086e005a010c021154e1d3a010c24f0a9203e4023809d004200a40498a2107b600aa049c24f0a9202c46688c610c3e174c2e889db0e4209cc0cb875480532a9c3ab4021849e152427b89d902b22a9c110401d8042030c018800b000a03dc400801d013a152412487cf0446) (ReplayFast.packedGroup 6 0x2017c12716b100b600085f5157900ae58f8380804f07d40ff40258a5a008200fc06100d218c200ec3f918c600c41794001803a015c01d8001029a018446f806a8003000400e800505c609fc020804700ce016c02b8065003e1f3c19b8d310a020ada00fc03b00d610f4037401d803a00141cb401d800a0074023803b00b6015c007802b062209e400983f914a60adc00f82f5005e094c525401f80ae05340a48b5c803b001403d8013000a00ec296804707f229c2009c00f015d000600a801d0002053400280570066030c007805b005609e401d802d004e01bc0308047003e004c44d8751121a088c1ab8ba8803f015c46f8aaa803b016c0078005008e015c1cb802b004a09e429683eb14921c42000c051000a011c02b805b0066003c01d802b04fe030c00080670fea140400e87ed09f2007a034c06904310146002805100f701244004051800a011c2fa87110a5a00ee007803a803b015c271801c802f005c061401f8672007a001c051000501de05f8002803f007c00140758132000a039c0f1000501c610a800280df126c001406d852e000a035c3d7000501a6066800280c70c04001406183e2000a01ec03d0005017e038800280b713f4001403b8076000a02bc44d00050156030800280a70b3c001404f9a82000a025c20d0005010e5328002807f254c001403991d2000a01bc03f000500ce0d3800280632da4001402f873a000a016c55b000500ae25e80028053141c00140278ada000a012c4bb00050086260800280370e4c00140178a12000a008c5610005003e0b38002801b0a44001400b8a16000a002c09b0009001e04e80059312000e0018225000e1fac00240078022000c0348024800b00140038046800b03dc001801101b21ecc07f800d000a1ccc0b1801709d2002c2d58027041e14b4027400b81ee13a4247800502c6000c00887b300021fd43fe8939001e0bac4dc80c70952074c0c784db00361fb413e80210bfa002a010c011004a04ac0018c59000a0c84358815f029e052c113401b800a058c07b8011004a04ac286849900a5005e00180110f6600043fa80d9004a001410387ed002e16ac161820f051d005e00880050ffa24e417584ff03b2074c00b830d00e5005e00282eb0022000c2e386990afe005a007c00300221864002800f0a1e144400bc84f068e00bc3e7400f80220094095800318b200141e289e30a2500364008011000603dc01280070bea0fcc023873301b21ecc095800108d6188453887f505fa005c29a800d181a003c06287ec801b03dc2748003091e004400d802507e600342fa812b08d623b462c80c502aa1ad419086db0022009409580f7091e001c002800317761eec06d84cf00c612b40a580bd011a057a007c0110006038430b8294801b000c68180f6800f00441b6800f001a0084001800701ee004427985ab001e0db402580050fd61ccc400827f041e000401589f50fda04e4014402b955e0cb402f402180060db40258752800f0db4003400f800617d41b6801101ee201400740118006004402587ff0042009600281008043004400180d9009600140108045100216ac0fd827f004a11e423a802b0f9e183435e815118ca0dea015c011008e023c00180f7094e13cc02587eb0c022bd40608d3113c2131c55e84410e0e1c1435c8aa30b1100960088047011e000c07b85ab000a012c13f84a703f613cc39987eb004a0f6c16c847108a21e7450c837f06fa143c3fa8b8b0502125c09386dd04520a846048500804b0044023808f000603dc2d5804b04fe129c39987eb004a1fb41f289ef196614b43fa83570d7a00ca012c0030b560044002804b04fe011c07b81fb09e61ccc01287cf0c1a1af40a8852d06f6317c13c802709c60984166847718c9009e002800301ee123c2c388ad091500963008d31150a131c3fa8abd0245008600280030022012c06c8163008e0fe430c80f7025e1254296853b0f9e030c49c826303b2074c35087ed053606740cf87f5069a143403d81ff0b8d005e12881e8802300140b0400f801a0fac00185f5018603dc02580050fd6003c15782811a3a0ee41318a530f660ddc04387f506ae05544c286d304a9003e001804b0c3208243f683eb00060014538852d056a15fc040400d808e000c02580051272030c001880101b20bac0b181d9004600dc5a3822301d618ca003c00300961ffa002c003000a17d400b800d0b56001c07b853f001e004453889d507b6094c04e8ca9044609e42b24011800a005c001804700960b7a007c00f000600142fa801701ee14fc00886e50fda29c44ea83b307b6094c01540118006036400780050bea005c00680f70a7e011c02580110e661fb4538809507c600c40db8375004203641ae80df013e02943fa83b1005a179c2b14021800600142fa800d01ee005c4ea84370155003e00180050bea005c00685ab000e03dc29f8711008e003c162802514e2275404e83db195209e40b8400f800a03dc00b853f000617d4388804701b2103401287ed013a29c41ed8a210fea00043d940058006008400780051002076c0138047055e1ecc01c809b008500c600b8003001a16ac003803101ed010e20987cf05ae1af201ccd3101461fd2013c00d01ee005c2d58007004214fc27d835f19d5001600180d9001e200400680170b56083c07b853f0042))) (q (q (ReplayFast.packedGroup 4 0x461a6802903de173401f821102160752006c7fd0ea600640038047002609c44008011011e005c007802104f224ea003c0010ffa1d4c005800700ee0aac3f681730fea1ecc05a8000800f00643a980070ffa00cc00080170ffa094c1f98a2d1456017c00787cf0ba617cc3128c0d0a5a10b4010803f00c6003402182ab01aa1ecc1ec8a13070609aa00cc1010ffa1d4c029827902c2011c047893b06fe0fe4022400b81b2006c00f8019001604a4126808480171ecc000801b0ffa161c00c822509da001402380d9003e023c015802d072e003c39987eb094e002c160802f0062173c45686f8801700042c3822509da00ac030800b007222b40188a190df20f6c102889c8033036400c801b0ffa007c06c8161008e023c013839700c201c4319802300d9009e39987eb00b21eca011c20f07b61e8c1bf827900e5007e06c800f003e0e7c004401f8002003c00d80c30fd6001c023802d072e007c107822301161d6c55e401b800a01242d5801b008a0364023801307f205fc1fc808f0ce6014a00dc00500360e5c024804701b216ac02f802300c2086401e401b8c320824002804701b2003c02f801b04e202ba00dc0010b56005c00d8053036601542e2830703fe009c026818d05960d52019c80100c2017c427803c804f009c0004031957a) (ReplayFast.packedGroup 3 0x18942e883fb003200043ff84ed0fd60aac3f68173043e1fd200cc3b3009d0046003800b049600043a98161008e004c0478163000e002c1fc86a1003a0dfc63182b70bbe179c13c852d02a20f7c010807f0d150036005892700e9001e00087ff000613b43a987eb0016001402380130256023c56d88a707da0dbc57180b702120f9c0c1400380021ff43ff87530e661fac0058019000e011c00680450026023c1fc800305820aac2788451056e130c09d83df005e0dfc1b983790a9a14e41ab85d5092e0eac04f80b9016e0acc08e84cb099e079c19240038ea6011c047800b00be003c00182f5029200d4008852d0985)) (q (ReplayFast.packedGroup 2 0x76c005839706ba01743b384ed020a01e40804007800e000c00280090c32012c023800f00260fe418c8a4b0c4a005c13c8024800f0014080800300121864025804705e6022c0a840038ea6000c02380110026023c00c8801000e003200cc25305e5000e0088013000e000c3a9800b001a200412985430c3e) (ReplayFast.packedGroup 1 0x15000a000c004800b000e076c1cb80010026082c101800f0ece055c01b4001800200140018009000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460461 : (runProg 6 (evenMask 217) (s2460461,get4 s2460461 0) p2460461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h31 h44 h58 h59 h64 h73 h84 h90 h92 h94 h122 h188
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2460461 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4077 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1196,Z2354,(R u57 Z3118 57)⟩,⟨⟨(R u73 (R u65 Z418 65) 73),Z4156,(R u73 (R u65 Z418 65) 73),(R u73 (R u65 Z418 65) 73)⟩,Z1726,Z2482,Z3328⟩,⟨(R u7 Z720 7),(R u37 Z1913 37),Z2679,Z3745⟩,⟨(R u92 (R u84 Z1007 84) 92),Z2145,Z2807,Z3972⟩⟩,⟨⟨⟨Z159,Z4107,Z159,Z159⟩,(R u92 (R u90 Z1328 90) 92),Z2374,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z499,Z1787,(R u121 Z2525 121),Z3425⟩,⟨Z764,(R u37 (R u7 Z1971 7) 37),(R u101 Z2734 101),Z3825⟩,⟨(R (R Z1070 u69 69) u81 81),Z2217,Z2841,Z4009⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4124,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1502,Z2404,(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z609,(R (R Z1843 u44 44) u164 164),(R Z2593 u122 122),Z3522⟩,⟨Z799,Z2034,Z2767,Z3929⟩,⟨(R Z1100 u150 150),(R u37 Z2284 37),Z2903,(R Z4043 u91 91)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4140,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1604 u91 91) u96 96),Z2444,Z3298⟩,⟨(R Z675 u142 142),(R u37 Z1880 37),Z2645,Z3649⟩,⟨(R (R Z886 u20 20) u26 26),(R u121 Z2093 121),Z2790,(R Z3953 u76 76)⟩,⟨(R u7 Z1139 7),Z2333,(R u121 Z2937 121),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4087,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1203 u20 20),Z2359,(R u121 Z3136 121)⟩,⟨⟨(R (R u73 Z436 73) u89 89),Z4160,(R (R u73 Z436 73) u89 89),(R (R u73 Z436 73) u89 89)⟩,Z1732,Z2486,Z3359⟩,⟨(R u71 Z736 71),(R u101 Z1933 101),(R u84 Z2686 84),Z3754⟩,⟨(R u92 (R u84 Z1014 84) 92),(R Z2166 u122 122),Z2813,Z3976⟩⟩,⟨⟨⟨Z247,Z4112,Z247,Z247⟩,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),Z2378,Z3187⟩,⟨(R Z515 u9 9),(R (R Z1813 u67 67) u97 97),(R (R Z2562 u58 58) u178 178),Z3449⟩,⟨Z770,(R u101 (R u71 Z1997 71) 101),(R u101 Z2745 101),(R Z3895 u76 76)⟩,⟨Z1076,Z2221,Z2858,Z4013⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4128,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1509,Z2409,Z3247⟩,⟨Z628,Z1852,Z2613,Z3550⟩,⟨(R (R Z810 u76 76) u96 96),Z2051,Z2771,Z3937⟩,⟨Z1108,(R u37 Z2291 37),Z2909,(R (R Z4047 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z4144 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z3315 u96 96) u124 124)⟩,⟨Z691,(R u101 Z1889 101),Z2649,Z3665⟩,⟨(R u90 Z908 90),(R u121 (R u73 Z2106 73) 121),Z2794,(R (R Z3957 u76 76) u124 124)⟩,⟨(R u71 Z1163 71),Z2340,(R (R u121 (R Z2945 u89 89) 121) u122 122),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4095,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z1215 84),Z2366,(R u121 Z3143 121)⟩,⟨⟨Z455,Z4164,Z455,Z455⟩,Z1752,(R u57 Z2493 57),Z3385⟩,⟨(R u71 Z745 71),(R u101 Z1937 101),(R u37 Z2703 37),Z3774⟩,⟨Z1028,Z2170,Z2824,(R Z4000 u91 91)⟩⟩,⟨⟨⟨Z287,Z4116,Z287,Z287⟩,(R (R Z1469 u31 31) u157 157),Z2385,(R (R Z3207 u94 94) u122 122)⟩,⟨Z548,Z1819,(R (R Z2567 u58 58) u178 178),Z3491⟩,⟨Z774,Z2022,Z2755,Z3907⟩,⟨Z1081,Z2254,Z2869,(R Z4034 u91 91)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4132,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1516,Z2415,Z3258⟩,⟨(R u73 Z637 73),Z1867,(R (R Z2620 u59 59) u179 179),Z3602⟩,⟨(R u1 Z823 1),Z2056,Z2777,(R Z3944 u76 76)⟩,⟨(R Z1123 u94 94),(R u101 Z2307 101),(R u57 Z2924 57),Z4051⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4148,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u37 (R u1 Z1666 1) 37),Z2464,Z3319⟩,⟨(R Z702 u94 94),(R u101 Z1896 101),Z2655,Z3689⟩,⟨Z935,Z2124,Z2798,(R Z3963 u91 91)⟩,⟨(R u71 Z1171 71),Z2344,(R (R Z3050 u91 91) u124 124),(R Z4069 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4103,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z1227 84),Z2370,Z3158⟩,⟨(R u73 Z473 73),(R (R Z1762 u66 66) u97 97),(R u57 Z2506 57),Z3413⟩,⟨(R u71 Z751 71),(R u101 Z1941 101),(R u37 Z2716 37),Z3820⟩,⟨(R Z1046 u5 5),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2833,Z4005⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4120,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R (R Z1494 u89 89) u94 94),Z2394,Z3225⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1837,(R Z2588 u122 122),Z3501⟩,⟨Z778,Z2028,Z2762,Z3921⟩,⟨Z1091,(R (R Z2275 u76 76) u124 124),(R (R Z2884 u64 64) u184 184),(R Z4039 u91 91)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4136,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1525 u26 26),Z2432,Z3262⟩,⟨Z664,(R u37 Z1874 37),Z2641,Z3633⟩,⟨Z864,(R u57 Z2067 57),Z2783,(R Z3949 u76 76)⟩,⟨(R Z1128 u94 94),Z2325,(R u57 Z2928 57),Z4056⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4152,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1712,Z2473,Z3323⟩,⟨(R u7 Z707 7),(R u37 Z1906 37),Z2664,Z3699⟩,⟨(R (R (R Z969 u67 67) u81 81) u91 91),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2803,Z3968⟩,⟨Z1182,Z2348,(R u57 Z3111 57),(R Z4073 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4078 u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1197,Z2355,(R u57 Z3123 57)⟩,⟨⟨(R u73 (R u65 Z422 65) 73),Z4157,(R u73 (R u65 Z422 65) 73),(R u73 (R u65 Z422 65) 73)⟩,Z1727,Z2483,Z3351⟩,⟨(R u7 Z723 7),(R u37 Z1914 37),(R u84 Z2680 84),Z3746⟩,⟨(R u92 (R u84 Z1010 84) 92),Z2154,Z2808,Z3973⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4108,(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z2375,(R (R Z3183 u58 58) u190 190)⟩,⟨Z500,Z1788,(R (R Z2537 u81 81) u97 97),Z3427⟩,⟨Z765,(R u37 (R u7 Z1973 7) 37),(R u101 Z2736 101),Z3854⟩,⟨(R (R Z1072 u69 69) u81 81),Z2218,Z2843,Z4010⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4125,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1503,Z2406,Z3244⟩,⟨(R (R Z620 u5 5) u9 9),(R (R Z1844 u44 44) u164 164),Z2594,Z3524⟩,⟨(R (R Z805 u76 76) u96 96),Z2035,Z2768,Z3931⟩,⟨(R Z1101 u150 150),(R u37 Z2285 37),Z2906,(R Z4044 u91 91)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4141,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1620,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3304⟩,⟨Z679,(R u37 Z1882 37),Z2646,Z3651⟩,⟨(R u90 (R u84 Z901 84) 90),(R u121 Z2096 121),Z2791,(R Z3954 u76 76)⟩,⟨(R u7 Z1141 7),Z2335,(R u121 Z2939 121),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4089,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1205 u20 20),Z2361,(R u121 Z3137 121)⟩,⟨⟨Z440,Z4161,Z440,Z440⟩,Z1734,Z2487,Z3373⟩,⟨(R u71 Z739 71),(R u101 Z1934 101),(R u84 Z2689 84),Z3755⟩,⟨(R u92 (R u84 Z1016 84) 92),(R Z2167 u122 122),Z2815,(R Z3977 u124 124)⟩⟩,⟨⟨⟨Z264,Z4113,Z264,Z264⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2381,Z3198⟩,⟨(R Z519 u9 9),(R (R Z1814 u67 67) u97 97),(R (R Z2563 u58 58) u178 178),Z3469⟩,⟨Z771,(R u101 (R u71 Z1999 71) 101),Z2748,Z3897⟩,⟨Z1077,Z2222,Z2859,(R Z4014 u124 124)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4129,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1510,Z2411,Z3252⟩,⟨(R u73 Z631 73),Z1857,(R (R Z2615 u59 59) u179 179),Z3551⟩,⟨(R u1 Z814 1),Z2052,Z2772,(R Z3939 u76 76)⟩,⟨Z1109,(R u37 Z2294 37),Z2910,(R Z4048 u91 91)⟩⟩,⟨⟨⟨(R Z360 u136 136),Z4145,(R Z360 u136 136),(R Z360 u136 136)⟩,(R (R (R Z1630 u31 31) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z3316 u96 96) u124 124)⟩,⟨Z696,(R u101 Z1891 101),Z2650,Z3666⟩,⟨Z917,(R u121 (R u73 Z2109 73) 121),Z2795,(R Z3958 u76 76)⟩,⟨(R u71 Z1165 71),Z2341,(R u121 Z3036 121),(R Z4065 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),(R Z4097 u124 124),(R Z61 u130 130),(R Z61 u130 130)⟩,(R u84 Z1220 84),Z2367,(R u121 Z3144 121)⟩,⟨⟨Z458,(R Z4165 u124 124),Z458,Z458⟩,Z1755,(R u57 Z2497 57),Z3386⟩,⟨(R u71 Z746 71),(R u101 Z1938 101),(R u37 Z2710 37),Z3810⟩,⟨Z1032,Z2183,Z2829,Z4001⟩⟩,⟨⟨⟨Z288,Z4117,Z288,Z288⟩,(R (R Z1470 u31 31) u157 157),Z2388,(R (R Z3209 u94 94) u122 122)⟩,⟨Z551,Z1822,Z2573,Z3495⟩,⟨Z775,Z2023,Z2757,(R Z3909 u96 96)⟩,⟨Z1083,Z2260,Z2875,(R (R Z4035 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4133,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1520,Z2418,Z3259⟩,⟨Z641,Z1869,Z2621,Z3604⟩,⟨(R u1 Z825 1),Z2057,Z2778,(R (R Z3945 u76 76) u96 96)⟩,⟨(R Z1124 u94 94),(R u101 Z2310 101),(R u57 Z2925 57),Z4053⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4149,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u37 (R u1 Z1672 1) 37),Z2465,Z3320⟩,⟨(R Z703 u94 94),(R u101 Z1901 101),Z2658,Z3690⟩,⟨(R Z938 u20 20),Z2126,Z2799,Z3964⟩,⟨(R u71 Z1172 71),Z2345,Z3105,(R Z4070 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4104,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1248 57),Z2371,Z3178⟩,⟨(R u90 (R u73 Z476 73) 90),(R (R Z1763 u66 66) u97 97),Z2511,Z3415⟩,⟨Z758,Z1957,(R Z2722 u181 181),Z3821⟩,⟨(R Z1049 u5 5),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2834,Z4006⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4121,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R Z1495 u89 89) u94 94),Z2395,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1839 u44 44) u164 164),(R Z2589 u122 122),Z3505⟩,⟨Z780,Z2029,Z2764,Z3923⟩,⟨Z1094,Z2276,(R (R Z2885 u64 64) u184 184),(R Z4040 u91 91)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z4137 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1594,Z2435,Z3263⟩,⟨Z668,(R u37 Z1875 37),Z2642,Z3635⟩,⟨Z871,(R u57 Z2070 57),Z2784,(R Z3950 u76 76)⟩,⟨Z1129,Z2329,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4057⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4153,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1723,Z2475,Z3324⟩,⟨(R u7 Z710 7),(R u37 Z1907 37),Z2674,Z3704⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2804,Z3969⟩,⟨Z1184,Z2349,(R u57 Z3112 57),(R Z4074 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z4082,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,Z1198,Z2356,(R u57 Z3124 57)⟩,⟨⟨(R u73 (R u65 Z424 65) 73),Z4158,(R u73 (R u65 Z424 65) 73),(R u73 (R u65 Z424 65) 73)⟩,Z1728,Z2484,Z3352⟩,⟨(R (R Z728 u31 31) u143 143),(R Z1931 u166 166),(R u84 Z2683 84),Z3752⟩,⟨(R u92 (R u84 Z1011 84) 92),Z2158,Z2810,Z3974⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4109,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1355,Z2376,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z503,Z1791,Z2541,Z3443⟩,⟨Z768,(R u37 (R u7 Z1974 7) 37),(R u101 Z2738 101),Z3866⟩,⟨(R (R Z1074 u69 69) u81 81),Z2219,Z2855,Z4011⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4126 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1504,Z2407,Z3245⟩,⟨(R (R Z621 u5 5) u9 9),Z1845,Z2606,Z3545⟩,⟨(R (R Z807 u76 76) u96 96),Z2048,Z2769,(R Z3933 u124 124)⟩,⟨(R Z1102 u150 150),(R u37 Z2287 37),Z2907,(R Z4045 u91 91)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4142,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R Z1627 u28 28) u31 31) u160 160),(R (R Z2457 u44 44) u176 176),(R (R Z3312 u96 96) u124 124)⟩,⟨Z685,(R u37 Z1885 37),Z2647,Z3661⟩,⟨(R u84 Z903 84),(R u121 (R u73 Z2100 73) 121),Z2792,(R Z3955 u76 76)⟩,⟨(R u7 Z1145 7),Z2336,(R u121 Z2940 121),(R Z4062 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4091,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z1209 84),Z2362,(R u121 Z3138 121)⟩,⟨⟨Z451,(R Z4162 u124 124),Z451,Z451⟩,Z1749,Z2488,Z3382⟩,⟨(R u71 Z740 71),(R u101 Z1935 101),(R u84 Z2692 84),Z3756⟩,⟨(R u84 Z1019 84),(R Z2168 u122 122),Z2817,Z3978⟩⟩,⟨⟨⟨Z267,Z4114,Z267,Z267⟩,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),Z2382,(R Z3205 u122 122)⟩,⟨(R (R (R Z544 u67 67) u76 76) u91 91),(R (R Z1817 u67 67) u97 97),(R (R Z2565 u58 58) u178 178),Z3488⟩,⟨Z772,(R u101 (R u71 Z2000 71) 101),Z2753,Z3901⟩,⟨Z1078,Z2250,Z2862,Z4015⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4130,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1514,Z2412,Z3253⟩,⟨(R u73 Z632 73),Z1865,(R (R Z2616 u59 59) u179 179),Z3599⟩,⟨(R u1 Z817 1),Z2054,Z2773,(R Z3941 u76 76)⟩,⟨Z1112,(R Z2299 u173 173),Z2911,(R Z4049 u91 91)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4146,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2462,Z3317⟩,⟨(R Z699 u94 94),(R u101 Z1892 101),Z2652,Z3668⟩,⟨Z928,Z2117,Z2796,(R Z3959 u76 76)⟩,⟨(R u71 Z1167 71),Z2342,(R u121 Z3037 121),(R Z4067 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4099,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z1221 84),Z2368,(R u121 Z3149 121)⟩,⟨⟨(R (R Z461 u9 9) u26 26),(R Z4166 u124 124),(R (R Z461 u9 9) u26 26),(R (R Z461 u9 9) u26 26)⟩,(R (R Z1760 u66 66) u97 97),(R u57 Z2499 57),Z3388⟩,⟨(R u71 Z748 71),(R u101 Z1939 101),(R u37 Z2712 37),Z3816⟩,⟨Z1041,Z2188,Z2830,(R Z4002 u96 96)⟩⟩,⟨⟨⟨Z289,Z4118,Z289,Z289⟩,(R (R Z1473 u31 31) u157 157),Z2389,(R (R Z3210 u94 94) u122 122)⟩,⟨Z557,Z1828,Z2579,Z3496⟩,⟨Z776,Z2025,Z2758,Z3911⟩,⟨Z1087,(R (R Z2273 u76 76) u124 124),(R (R Z2880 u64 64) u184 184),(R Z4036 u91 91)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4134,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R Z1521 u26 26),Z2420,Z3260⟩,⟨(R u73 Z644 73),Z1870,Z2632,Z3613⟩,⟨(R u1 Z827 1),Z2059,Z2780,(R Z3946 u76 76)⟩,⟨(R Z1126 u94 94),(R u101 Z2311 101),(R u57 Z2926 57),Z4054⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z4150 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u37 (R u1 Z1677 1) 37),Z2467,Z3321⟩,⟨(R Z704 u94 94),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2659,Z3691⟩,⟨(R Z940 u20 20),Z2135,Z2801,(R Z3965 u96 96)⟩,⟨(R u71 Z1174 71),Z2346,(R u57 Z3106 57),(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z141,Z4105,Z141,Z141⟩,(R u57 Z1250 57),Z2372,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u90 Z485 90),Z1765,(R u121 Z2516 121),Z3417⟩,⟨Z759,Z1958,(R u101 Z2729 101),Z3823⟩,⟨Z1051,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2837,Z4007⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4122,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1496 u89 89) u94 94),Z2398,(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z1840 u44 44) u164 164),(R Z2591 u122 122),Z3506⟩,⟨Z782,Z2031,Z2765,Z3925⟩,⟨(R Z1097 u150 150),(R u37 Z2278 37),Z2887,(R Z4041 u91 91)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4138,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1595,Z2437,Z3292⟩,⟨Z671,(R u37 Z1876 37),Z2643,Z3644⟩,⟨Z883,(R u57 Z2076 57),Z2786,(R Z3951 u76 76)⟩,⟨(R u7 Z1132 7),Z2330,(R u121 Z2935 121),Z4058⟩⟩,⟨⟨⟨Z386,Z4154,Z386,Z386⟩,Z1724,Z2478,Z3325⟩,⟨(R u7 Z714 7),(R u37 Z1908 37),Z2676,Z3742⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R Z2142 u58 58) u170 170),Z2805,Z3970⟩,⟨Z1186,Z2351,(R u57 Z3116 57),(R Z4075 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z4085,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1202,Z2358,(R u121 Z3132 121)⟩,⟨⟨(R u73 (R u65 Z431 65) 73),(R Z4159 u124 124),(R u73 (R u65 Z431 65) 73),(R u73 (R u65 Z431 65) 73)⟩,Z1729,Z2485,Z3353⟩,⟨(R u71 Z733 71),(R u101 Z1932 101),Z2685,Z3753⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z2164 u122 122),Z2811,Z3975⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4111 u124 124),(R u84 Z186 84),(R u84 Z186 84)⟩,(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),Z2377,Z3186⟩,⟨Z512,Z1799,Z2560,Z3446⟩,⟨Z769,(R u101 (R u71 Z1988 71) 101),(R u101 Z2742 101),Z3868⟩,⟨(R (R Z1075 u69 69) u81 81),Z2220,Z2856,Z4012⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4127 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1508,Z2408,Z3246⟩,⟨(R (R Z625 u5 5) u9 9),Z1846,Z2607,Z3546⟩,⟨(R (R Z809 u76 76) u96 96),Z2049,Z2770,Z3935⟩,⟨Z1106,(R u37 Z2290 37),Z2908,(R Z4046 u91 91)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4143,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z3313 u96 96) u124 124)⟩,⟨Z687,(R u37 (R Z1888 u5 5) 37),Z2648,Z3663⟩,⟨(R u90 (R u84 Z905 84) 90),(R u121 Z2102 121),Z2793,(R Z3956 u76 76)⟩,⟨(R u7 Z1148 7),Z2339,(R u121 Z2942 121),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4093,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1212,Z2365,(R u121 Z3142 121)⟩,⟨⟨Z453,Z4163,Z453,Z453⟩,Z1750,(R u57 Z2490 57),Z3384⟩,⟨(R u71 Z742 71),(R u101 Z1936 101),Z2700,Z3757⟩,⟨Z1023,(R Z2169 u122 122),Z2821,Z3979⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4115,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1447,Z2383,(R (R Z3206 u94 94) u122 122)⟩,⟨Z547,Z1818,(R (R Z2566 u58 58) u178 178),Z3489⟩,⟨Z773,Z2011,Z2754,(R Z3905 u91 91)⟩,⟨Z1080,Z2251,Z2863,Z4016⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4131,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1515,Z2414,Z3257⟩,⟨Z635,Z1866,(R (R Z2618 u59 59) u179 179),Z3601⟩,⟨(R u1 Z819 1),Z2055,Z2776,(R (R Z3943 u76 76) u91 91)⟩,⟨Z1121,(R u101 Z2304 101),(R u57 Z2923 57),(R Z4050 u96 96)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4147,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2463,Z3318⟩,⟨(R Z701 u94 94),(R u101 Z1895 101),Z2653,Z3670⟩,⟨Z932,Z2122,Z2797,Z3961⟩,⟨(R u71 Z1169 71),Z2343,(R u121 Z3039 121),(R Z4068 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4101,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1224,Z2369,(R u121 Z3150 121)⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z4167,(R u90 (R u73 Z472 73) 90),(R u90 (R u73 Z472 73) 90)⟩,(R (R Z1761 u66 66) u97 97),(R u57 Z2503 57),Z3390⟩,⟨(R u71 Z749 71),(R u101 Z1940 101),(R u37 Z2714 37),Z3818⟩,⟨(R Z1044 u5 5),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2832,Z4003⟩⟩,⟨⟨⟨Z293,Z4119,Z293,Z293⟩,Z1487,Z2392,Z3211⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1831,Z2586,Z3500⟩,⟨Z777,Z2026,Z2760,Z3918⟩,⟨Z1089,(R (R Z2274 u76 76) u124 124),(R (R Z2881 u64 64) u184 184),(R Z4038 u91 91)⟩⟩,⟨⟨⟨Z334,Z4135,Z334,Z334⟩,(R Z1523 u26 26),Z2430,Z3261⟩,⟨Z652,(R u37 Z1873 37),Z2633,Z3632⟩,⟨(R Z833 u145 145),Z2064,Z2781,(R Z3948 u76 76)⟩,⟨(R Z1127 u94 94),(R u101 Z2317 101),(R u57 Z2927 57),Z4055⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4151,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u37 (R u1 Z1678 1) 37),Z2469,Z3322⟩,⟨Z705,Z1905,Z2661,Z3696⟩,⟨(R u84 Z950 84),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2802,Z3966⟩,⟨(R u71 Z1175 71),Z2347,(R u57 Z3110 57),(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z156,Z4106,Z156,Z156⟩,(R u57 Z1253 57),Z2373,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z493,Z1773,(R u121 Z2519 121),Z3424⟩,⟨Z761,(R u37 (R u7 Z1962 7) 37),(R u101 Z2732 101),Z3824⟩,⟨Z1058,Z2206,Z2839,Z4008⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4123,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1498 u89 89) u94 94),Z2401,(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z599,(R (R Z1842 u44 44) u164 164),(R Z2592 u122 122),Z3519⟩,⟨Z788,Z2033,Z2766,Z3927⟩,⟨(R Z1099 u150 150),(R u37 Z2281 37),Z2888,(R Z4042 u91 91)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4139,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1600 u91 91) u96 96),Z2439,Z3293⟩,⟨(R Z674 u142 142),(R u37 Z1879 37),Z2644,Z3645⟩,⟨(R (R Z885 u20 20) u26 26),(R Z2086 u9 9),Z2788,(R Z3952 u76 76)⟩,⟨(R u7 Z1135 7),Z2332,(R u121 Z2936 121),Z4059⟩⟩,⟨⟨⟨(R u73 (R u65 Z415 65) 73),(R Z4155 u124 124),(R u73 (R u65 Z415 65) 73),(R u73 (R u65 Z415 65) 73)⟩,Z1725,Z2480,Z3327⟩,⟨(R u7 Z716 7),(R u37 Z1910 37),(R u84 Z2677 84),Z3743⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2806,Z3971⟩,⟨Z1191,Z2353,(R u57 Z3117 57),(R (R Z4076 u96 96) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460461 ok2460461)
