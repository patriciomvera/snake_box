import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2479641 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260675) (lf 155653) (lf 155653)) (node (lf 3422855203) (lf 117661166649416) (lf 3422855203) (lf 3422855203)) (lf 4362469408) (lf 6913024035)) (node (node (lf 86321394720901) (lf 3277151) (lf 86321394720901) (lf 86321394720901)) (lf 102815948431523) (lf 647245) (lf 7315742763)) (node (node (lf 46732801155093) (lf 10201194520) (lf 46732801155093) (lf 46732801155093)) (lf 11879702701) (lf 6107603027) (lf 140203907735787)) (node (node (lf 17594132414484) (lf 1597622) (lf 17594132414484) (lf 17594132414484)) (lf 102816351084699) (lf 16846119067) (lf 8389615675))) (node (node (node (lf 1089541) (lf 3244303) (lf 1089541) (lf 1089541)) (node (lf 55528357404677) (lf 16107823216) (lf 55528357404677) (lf 55528357404677)) (lf 46734412161093) (lf 468429893160960036)) (node (node (lf 647215) (lf 10201653272) (lf 647215) (lf 647215)) (lf 59926403915789) (lf 1925339) (lf 68727060930667)) (node (node (lf 99516339626117) (lf 13087506460) (lf 99516339626117) (lf 99516339626117)) (lf 1466419) (lf 46734747664404) (lf 62129856716849)) (node (node (lf 2080595991) (lf 12482895930) (lf 2080595991) (lf 2080595991)) (lf 139100906021037) (lf 16980222109) (lf 8389607532))) (node (node (node (lf 13221666949) (lf 3227941) (lf 13221666949) (lf 13221666949)) (node (lf 125906229502117) (lf 139652339056726) (lf 125906229502117) (lf 125906229502117)) (lf 117111747289221) (lf 131407277777123)) (node (node (lf 5435957257) (lf 1597575) (lf 5435957257) (lf 5435957257)) (lf 8707709974640019669132) (lf 1679501) (lf 110016824881924623630434348)) (node (node (lf 118209782145171) (lf 11543273516) (lf 118209782145171) (lf 118209782145171)) (lf 1482805) (lf 122610110881991) (lf 8892402629997261095088)) (node (node (lf 35736342749209) (lf 117660629778496) (lf 35736342749209) (lf 35736342749209)) (lf 35738356244511) (lf 105785658228184424664121374) (lf 69826371108926))) (node (node (node (lf 9740205138888510980100) (lf 3195205) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1450151) (lf 44535120453641) (lf 7584161893)) (node (node (lf 1812127763) (lf 15436144742) (lf 1812127763) (lf 1812127763)) (lf 12819226795) (lf 101553901283135817486237712) (lf 130307497500845)) (node (node (lf 50031738724379) (lf 12080144436) (lf 50031738724379) (lf 50031738724379)) (lf 1581237) (lf 123709622395033) (lf 2056403)) (node (node (lf 123705863954585) (lf 14362894422) (lf 123705863954585) (lf 123705863954585)) (lf 140200686117023) (lf 53332622835744) (lf 141304358904033)))) (node (node (node (node (lf 548899) (lf 3350935) (lf 548899) (lf 548899)) (node (lf 3615787041520735256611) (lf 139651399532616) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 12953575585) (lf 15369789603)) (node (node (lf 112711552868493) (lf 3244397) (lf 112711552868493) (lf 112711552868493)) (lf 129205167055019) (lf 876623) (lf 4501501009324950700074)) (node (node (lf 46732801122309) (lf 123155503644696) (lf 46732801122309) (lf 46732801122309)) (lf 16174686383) (lf 6107586579) (lf 140203907735727)) (node (node (lf 88521223397517) (lf 14228570196) (lf 88521223397517) (lf 88521223397517)) (lf 9224227824150620029082) (lf 16980336853) (lf 8255135803))) (node (node (node (lf 4630585349) (lf 3178773) (lf 4630585349) (lf 4630585349)) (node (lf 12148056227) (lf 17047347326) (lf 12148056227) (lf 12148056227)) (lf 55531042086981) (lf 130307497435301)) (node (node (lf 1433745) (lf 11543830572) (lf 1433745) (lf 1433745)) (lf 486415151055273996) (lf 7315529805) (lf 68726792478765)) (node (node (lf 6641530511650192507012) (lf 116558702215196) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959840803) (lf 14295916693) (lf 508967238280806448)) (node (node (lf 6375858207) (lf 123157785346106) (lf 6375858207) (lf 6375858207)) (lf 106115557073053) (lf 1135026967093543068) (lf 16980599021))) (node (node (node (lf 73735) (lf 3309863) (lf 73735) (lf 73735)) (node (lf 1324083581831888902) (lf 138553498501216) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 8412670172895966150788) (lf 9076870068535266394278)) (node (node (lf 14026940557) (lf 1695751) (lf 14026940557) (lf 14026940557)) (lf 3288719399) (lf 778319) (lf 132507057873069)) (node (node (lf 7896026205551489900678) (lf 13892943916) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 29140413874196) (lf 9076770979996205891734) (lf 1007715)) (node (node (lf 53328528777241) (lf 131954281152576) (lf 53328528777241) (lf 53328528777241)) (lf 69823216705583) (lf 140202833862871) (lf 140204310388959))) (node (node (node (lf 110511187370117) (lf 3227975) (lf 110511187370117) (lf 110511187370117)) (lf 1351817) (lf 468418346611163204) (lf 132506789404901)) (node (node (lf 14161240211) (lf 16912539772) (lf 14161240211) (lf 14161240211)) (lf 16040583343) (lf 123709085556881) (lf 9298240007368015970476)) (node (node (lf 102815008792731) (lf 13893009460) (lf 102815008792731) (lf 102815008792731)) (lf 1531963) (lf 6376087635) (lf 1728691)) (node (node (lf 123705863938201) (lf 15302418532) (lf 123705863938201) (lf 123705863938201)) (lf 140200551866543) (lf 15101321425) (lf 141304224686273)))) (node (node (node (node (lf 1335429) (lf 3293449) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 14362992726) (lf 15235113123) (lf 15235113123)) (lf 581699) (lf 8634112179769926238370)) (node (node (lf 918820095555379332) (lf 3244399) (lf 918820095555379332) (lf 918820095555379332)) (lf 1053944579064430763) (lf 1695949) (lf 15906726059)) (node (node (lf 117108257235091) (lf 138548666662936) (lf 117108257235091) (lf 117108257235091)) (lf 16174686381) (lf 14698602707) (lf 9372026984762366017742)) (node (node (lf 10805813389) (lf 15436529766) (lf 10805813389) (lf 10805813389)) (lf 106115557187765) (lf 16980386005) (lf 16980598971))) (node (node (node (lf 4630683653) (lf 3277079) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436579) (lf 126458065109076) (lf 125906229436579) (lf 125906229436579)) (lf 97926681115943859833552900) (lf 1044961022799544484)) (node (node (lf 1433759) (lf 1491079) (lf 1433759) (lf 1433759)) (lf 130304007577771) (lf 7315496973) (lf 68727060930637)) (node (node (lf 47830433718291) (lf 126454307012636) (lf 47830433718291) (lf 47830433718291)) (lf 12148170915) (lf 972894631594852500) (lf 141303419363565)) (node (node (lf 10671579287) (lf 138550948364346) (lf 10671579287) (lf 10671579287)) (lf 139100905971885) (lf 53332690034719) (lf 1153060609606910140))) (node (node (node (lf 1122439) (lf 3178801) (lf 1122439) (lf 1122439)) (node (lf 15503515811) (lf 139653278580836) (lf 15503515811) (lf 15503515811)) (lf 98531217821735768159698950) (lf 9076870067985174806694)) (node (node (lf 14027071633) (lf 14228185172) (lf 14027071633) (lf 14027071633)) (lf 7449468971) (lf 1827023) (lf 139104396091621)) (node (node (lf 144128933447761928) (lf 125355869110316) (lf 144128933447761928) (lf 144128933447761928)) (lf 846776247694688404) (lf 119311441764553) (lf 811059)) (node (node (lf 35736342700049) (lf 13423370312) (lf 35736342700049) (lf 35736342700049)) (lf 106115691405495) (lf 140202699579551) (lf 9445881521099734106302))) (node (node (node (lf 13490069641) (lf 3260747) (lf 13490069641) (lf 13490069641)) (lf 1044931881714614408) (lf 110514274869385) (lf 16175145191)) (node (node (lf 46730922074131) (lf 94568200896536) (lf 46730922074131) (lf 46730922074131)) (lf 62125695688749) (lf 132505178546321) (lf 69826572574827)) (node (node (lf 120409073901723) (lf 125356405981236) (lf 120409073901723) (lf 120409073901723)) (lf 549473243359494170) (lf 1827035) (lf 17114783927)) (node (node (lf 123705863905425) (lf 16107724912) (lf 123705863905425) (lf 123705863905425)) (lf 7084410014100092207262) (lf 141302345490593) (lf 1157564759124213952)))) (node (node (node (node (lf 1335443) (lf 3244301) (lf 1335443) (lf 1335443)) (node (lf 55528357404707) (lf 15302516836) (lf 55528357404707) (lf 55528357404707)) (lf 1630403) (lf 59930430971941)) (node (node (lf 253959) (lf 3252619) (lf 253959) (lf 253959)) (lf 59926672416811) (lf 1794255) (lf 15772442795)) (node (node (lf 86321931657349) (lf 12215091228) (lf 86321931657349) (lf 86321931657349)) (lf 12953460881) (lf 1744981) (lf 1974385)) (node (node (lf 2214846491) (lf 105565599039546) (lf 2214846491) (lf 2214846491)) (lf 103916399665325) (lf 16980385949) (lf 16846250171))) (node (node (node (lf 10000375941) (lf 3277083) (lf 10000375941) (lf 10000375941)) (node (lf 12148056197) (lf 123159664394326) (lf 12148056197) (lf 12148056197)) (lf 125908377215173) (lf 495453140528414790)) (node (node (lf 1140957193) (lf 12886007872) (lf 1140957193) (lf 1140957193)) (lf 6936768500368374268044) (lf 1679557) (lf 68726792429613)) (node (node (lf 118207768879251) (lf 98967589650476) (lf 118207768879251) (lf 118207768879251)) (lf 12282388627) (lf 51682885648454) (lf 132507192074449)) (node (node (lf 14966579351) (lf 109964048269376) (lf 14966579351) (lf 14966579351)) (lf 9298023808194401632412) (lf 69825364451415) (lf 69826438225983))) (node (node (node (lf 1122313) (lf 3211583) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 138554572243056) (lf 127005875298467) (lf 127005875298467)) (lf 8486466157489704943750) (lf 57731273498697)) (node (node (lf 1543675923) (lf 15033491552) (lf 1543675923) (lf 1543675923)) (lf 11879702699) (lf 62128917192781) (lf 139104396091565)) (node (node (lf 17593863929864) (lf 139649520484396) (lf 17593863929864) (lf 17593863929864)) (lf 1499317) (lf 119311441666201) (lf 2023651)) (node (node (lf 87046200935750735069642768) (lf 1695939) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115691372719) (lf 1843297) (lf 9408965512754617893054))) (node (node (node (lf 24740957921293) (lf 3211601) (lf 24740957921293) (lf 24740957921293)) (lf 10994736874783114616866) (lf 8560226109437932765320) (lf 15638241481)) (node (node (lf 29139004497941) (lf 105563317338136) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446929) (lf 8855378520966094717072) (lf 69826438324327)) (node (node (lf 1286173) (lf 139650057355316) (lf 1286173) (lf 1286173)) (lf 105016045559979) (lf 14967070931) (lf 2056315)) (node (node (lf 8265006124671490523280) (lf 17047249022) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 4362584112) (lf 6913040483) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (node (lf 6644080675) (lf 125357748158536) (lf 6644080675) (lf 6644080675)) (lf 12953575613) (lf 7181459491)) (node (node (lf 95117487743109) (lf 3318163) (lf 95117487743109) (lf 95117487743109)) (lf 129204227498147) (lf 630851) (lf 7449960547)) (node (node (lf 29139004465157) (lf 13892780056) (lf 29139004465157) (lf 29139004465157)) (lf 106114751783085) (lf 5704933395) (lf 132507192090799)) (node (node (lf 17594132414476) (lf 13423263816) (lf 17594132414476) (lf 17594132414476)) (lf 138001260044443) (lf 15101288661) (lf 8523833451))) (node (node (node (lf 872488965) (lf 3260687) (lf 872488965) (lf 872488965)) (node (lf 55528894275589) (lf 16912449615) (lf 55528894275589) (lf 55528894275589)) (lf 55530505183301) (lf 486445941139210276)) (node (node (lf 9961593105864873607174) (lf 10469212167) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 216197523944275980) (lf 1053962173398220994) (lf 62129722712109)) (node (node (lf 117108525670533) (lf 109961632350236) (lf 117108525670533) (lf 117108525670533)) (lf 3959857203) (lf 46734747664404) (lf 62129722499121)) (node (node (lf 4228112411) (lf 13893058618) (lf 4228112411) (lf 4228112411)) (lf 139100906021021) (lf 1135030266031145164) (lf 1024122))) (node (node (node (lf 13221798021) (lf 3309861) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565637) (lf 125359358771296) (lf 125905692565637) (lf 125905692565637)) (lf 125907840311429) (lf 131407143526567)) (node (node (lf 3288604689) (lf 13422362631) (lf 3288604689) (lf 3288604689)) (lf 8707709976289488437388) (lf 1695823) (lf 110016824868412175078228012)) (node (node (lf 118209782210711) (lf 13087637548) (lf 118209782210711) (lf 118209782210711)) (lf 29140480991253) (lf 9076798002144061571270) (lf 9445818464107209818288)) (node (node (lf 53328528793625) (lf 123158187999296) (lf 53328528793625) (lf 53328528793625)) (lf 69823350956091) (lf 105785658223678075989245982) (lf 141304358985967))) (node (node (node (lf 9731907717) (lf 3227973) (lf 9731907717) (lf 9731907717)) (lf 1368201) (lf 44535120437257) (lf 62129454227529)) (node (node (lf 3422740499) (lf 16107044871) (lf 3422740499) (lf 3422740499)) (lf 16040452267) (lf 101553901350691461298487312) (lf 139104127393965)) (node (node (lf 10404224882845128286226) (lf 13087703092) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1482905) (lf 1008925627905638552) (lf 2056371)) (node (node (lf 123708011454623) (lf 15033172035) (lf 123708011454623) (lf 123708011454623)) (lf 105015911309487) (lf 53332622835744) (lf 141304358904001)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178761) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 14227767375) (lf 11476967587) (lf 11476967587)) (lf 9445602264933595480224) (lf 15772475619)) (node (node (lf 95118293049477) (lf 3309933) (lf 95118293049477) (lf 95118293049477)) (lf 129205167022243) (lf 876611) (lf 16040960235)) (node (node (lf 83418980732527781374738436) (lf 125354526933016) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132504104607919) (lf 14430150867) (lf 140203773485287)) (node (node (lf 10805813403) (lf 14362787926) (lf 10805813403) (lf 10805813403)) (lf 9224227824150619963546) (lf 14698586269) (lf 17114833147))) (node (node (node (lf 2483134469) (lf 3227925) (lf 2483134469) (lf 2483134469)) (node (lf 15369281699) (lf 117661971955796) (lf 15369281699) (lf 15369281699)) (lf 55531042021381) (lf 1062977070778040516)) (node (node (lf 1695889) (lf 12080021511) (lf 1695889) (lf 1695889)) (lf 97318390292645) (lf 5436448781) (lf 68727060930661)) (node (node (lf 7822122132367603810436) (lf 117658213859356) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959840787) (lf 117112149942421) (lf 508967238012370992)) (node (node (lf 10805829783) (lf 125356808634426) (lf 10805829783) (lf 10805829783)) (lf 139101174472877) (lf 1826911) (lf 17249050861))) (node (node (node (lf 188423) (lf 3326247) (lf 188423) (lf 188423)) (node (lf 1324114368627269638) (lf 139653010145376) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 1630279) (lf 8781695141208057757862)) (node (node (lf 11879456905) (lf 1105999) (lf 11879456905) (lf 11879456905)) (lf 4228259887) (lf 909391) (lf 139104127639781)) (node (node (lf 1253401) (lf 116559775957036) (lf 1253401) (lf 1253401)) (lf 29140413874196) (lf 9076798002144061472918) (lf 1007699)) (node (node (lf 35736342732817) (lf 138551351017536) (lf 35736342732817) (lf 35736342732817)) (lf 69823216705567) (lf 123710025162911) (lf 140204310257855))) (node (node (node (lf 13490004101) (lf 3162443) (lf 13490004101) (lf 13490004101)) (lf 1908901) (lf 468414498119122952) (lf 128108608659657)) (node (node (lf 7748434236364146507923) (lf 17046683655) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8781505959783715651750) (lf 132505178579089) (lf 9298226494919463764140)) (node (node (lf 102814874558611) (lf 116560312827956) (lf 102814874558611) (lf 102814874558611)) (lf 67624193450011) (lf 8255168603) (lf 1126035161941164210)) (node (node (lf 106113677893777) (lf 15435874371) (lf 106113677893777) (lf 106113677893777)) (lf 140200551866527) (lf 17248821471) (lf 141304224555201)))) (node (node (node (node (lf 1597573) (lf 3326217) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 15033172047) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 680003) (lf 1876069)) (node (node (lf 139271) (lf 3285391) (lf 139271) (lf 139271)) (lf 1053944579064422562) (lf 1679555) (lf 16040943843)) (node (node (lf 99516339626131) (lf 139648178307096) (lf 99516339626131) (lf 99516339626131)) (lf 106114751766673) (lf 14430134419) (lf 8855513644349823500462)) (node (node (lf 12684894365) (lf 16107618416) (lf 12684894365) (lf 12684894365)) (lf 106115557187757) (lf 15101239453) (lf 17114816747))) (node (node (node (lf 4630814725) (lf 3326231) (lf 4630814725) (lf 4630814725)) (node (lf 12148121765) (lf 131955623329876) (lf 12148121765) (lf 12148121765)) (lf 117111747322053) (lf 1062975421309026468)) (node (node (lf 1695903) (lf 12482723847) (lf 1695903) (lf 1695903)) (lf 103915460059301) (lf 14027432133) (lf 68727060930605)) (node (node (lf 47830836387863) (lf 131951865233436) (lf 47830836387863) (lf 47830836387863)) (lf 12148170899) (lf 1761367) (lf 132507192107217)) (node (node (lf 12819095707) (lf 139650460008506) (lf 12819095707) (lf 12819095707)) (lf 139100905971869) (lf 69825498701911) (lf 2089087))) (node (node (node (lf 1237127) (lf 3244337) (lf 1237127) (lf 1237127)) (node (lf 12282355879) (lf 131956831289446) (lf 12282355879) (lf 12282355879)) (lf 127008023060679) (lf 1908841)) (node (node (lf 14027202705) (lf 14362001415) (lf 14027202705) (lf 14027202705)) (lf 4228243495) (lf 1958095) (lf 132507057823949)) (node (node (lf 17593863946260) (lf 126455380754476) (lf 17593863946260) (lf 17593863946260)) (lf 16577454263) (lf 119311441764505) (lf 679987)) (node (node (lf 53328528744465) (lf 647235) (lf 53328528744465) (lf 53328528744465)) (lf 106115691405487) (lf 8265145767599913156766) (lf 9445881521099733975230))) (node (node (node (lf 13490135177) (lf 3293515) (lf 13490135177) (lf 13490135177)) (lf 1400875) (lf 114912455614601) (lf 15638257865)) (node (node (lf 29139004465171) (lf 98966247473176) (lf 29139004465171) (lf 29139004465171)) (lf 62126769446959) (lf 132506252353681) (lf 69826572574823)) (node (node (lf 120409073868947) (lf 126455917625396) (lf 120409073868947) (lf 120409073868947)) (lf 549473243359428634) (lf 1794259) (lf 16577781975)) (node (node (lf 123708011454609) (lf 16912449603) (lf 123708011454609) (lf 123708011454609)) (lf 9371810785588483047582) (lf 15101272273) (lf 1157564758318907584)))) (node (node (node (node (lf 1597587) (lf 3326221) (lf 1597587) (lf 1597587)) (node (lf 55528894275619) (lf 15435874383) (lf 55528894275619) (lf 55528894275619)) (lf 1728707) (lf 59930162274341)) (node (node (lf 385031) (lf 3187075) (lf 385031) (lf 385031)) (lf 59926403964965) (lf 1925327) (lf 9224444023324234498218)) (node (node (lf 117108525703317) (lf 102265050841116) (lf 117108525703317) (lf 117108525703317)) (lf 16174817457) (lf 46734814781461) (lf 62129856946257)) (node (node (lf 2214846487) (lf 12482797626) (lf 2214846487) (lf 2214846487)) (lf 103916399665309) (lf 16980287693) (lf 16846119099))) (node (node (node (lf 11074117765) (lf 3178785) (lf 11074117765) (lf 11074117765)) (node (lf 15369412773) (lf 125358687682646) (lf 15369412773) (lf 15369412773)) (lf 117111478853765) (lf 495453140528414758)) (node (node (lf 3288473613) (lf 548871) (lf 3288473613) (lf 3288473613)) (lf 8707709976289488486564) (lf 15906480325) (lf 59930162339885)) (node (node (lf 118208171548823) (lf 12215222316) (lf 118208171548823) (lf 118208171548823)) (lf 12550824099) (lf 51682885648406) (lf 141303419314353)) (node (node (lf 14966841503) (lf 12885549120) (lf 14966841503) (lf 14966841503)) (lf 9298023808193998979228) (lf 52232909938719) (lf 69827176546398))) (node (node (node (lf 40133852209157) (lf 3277119) (lf 40133852209157) (lf 40133852209157)) (node (lf 127005875364007) (lf 139654083887216) (lf 127005875364007) (lf 127005875364007)) (lf 1646665) (lf 7584161895)) (node (node (lf 1812111379) (lf 15301640199) (lf 1812111379) (lf 1812111379)) (lf 12819243183) (lf 62128917192777) (lf 132507057627309)) (node (node (lf 10805780617) (lf 12215287860) (lf 10805780617) (lf 10805780617)) (lf 1581239) (lf 123709622493385) (lf 2023635)) (node (node (lf 88521357631641) (lf 14227767363) (lf 88521357631641) (lf 88521357631641)) (lf 106115691372703) (lf 53332689952801) (lf 141304359002353))) (node (node (node (lf 24740957888517) (lf 3293521) (lf 24740957888517) (lf 24740957888517)) (lf 10994736881380318601250) (lf 8560262138234951729288) (lf 16175145161)) (node (node (lf 46731190542357) (lf 10201096216) (lf 46731190542357) (lf 46731190542357)) (lf 11215908654132681342992) (lf 8855446076609906966672) (lf 69826438291503)) (node (node (lf 18143888236565) (lf 12483739706) (lf 18143888236565) (lf 18143888236565)) (lf 103916399648939) (lf 16846151899) (lf 8523849851)) (node (node (lf 1335331) (lf 13422420040) (lf 1335331) (lf 1335331)) (lf 4362584096) (lf 7181475939) (lf 3195139))))) (node (node (node (node (node (lf 548869) (lf 3293443) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 131954818023496) (lf 2886000675) (lf 2886000675)) (lf 106115691421873) (lf 15504023779)) (node (node (lf 95118293082253) (lf 3342687) (lf 95118293082253) (lf 95118293082253)) (lf 129205167038635) (lf 745549) (lf 8255299691)) (node (node (lf 46731190509573) (lf 116558433779736) (lf 46731190509573) (lf 46731190509573)) (lf 132503030849709) (lf 6107619411) (lf 140203907735783)) (node (node (lf 15944663597068) (lf 1491023) (lf 15944663597068) (lf 15944663597068)) (lf 7010609527555859234970) (lf 16980386011) (lf 8523833435))) (node (node (node (lf 1409359877) (lf 3293455) (lf 1409359877) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 16913129596) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 55531042054213) (lf 130307497681093)) (node (node (lf 1187975) (lf 10470088732) (lf 1187975) (lf 1187975)) (lf 486415151055323172) (lf 1679437) (lf 68726792478821)) (node (node (lf 117110136348821) (lf 10469629980) (lf 117110136348821) (lf 117110136348821)) (lf 3557187619) (lf 5704810516) (lf 508967238281003088)) (node (node (lf 4228112407) (lf 116560715481146) (lf 4228112407) (lf 4228112407)) (lf 106115557138589) (lf 1008926177527169180) (lf 8389607532))) (node (node (node (lf 7231862348606289805445) (lf 3211559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229436549) (lf 126458870415456) (lf 125906229436549) (lf 125906229436549)) (lf 125908377182341) (lf 135805726941383)) (node (node (lf 5436088337) (lf 13422878792) (lf 5436088337) (lf 5436088337)) (lf 1433647) (lf 663631) (lf 132507057873125)) (node (node (lf 6715326495144419672198) (lf 109962706092076) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3557179428) (lf 8191327264458147414166) (lf 9445818464106941382832)) (node (node (lf 53330676293663) (lf 125357211287616) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956079) (lf 123710025195735) (lf 141304358887647))) (node (node (node (lf 110510650499205) (lf 3342661) (lf 110510650499205) (lf 110510650499205)) (lf 1908903) (lf 57729259970569) (lf 7047258185)) (node (node (lf 10403094675) (lf 16107233392) (lf 10403094675) (lf 10403094675)) (lf 12819226791) (lf 132505178579145) (lf 9298240007368016167116)) (node (node (lf 10404368998033204142098) (lf 109963242962996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1581209) (lf 977398781112287384) (lf 1859795)) (node (node (lf 88521223381137) (lf 15033983072) (lf 88521223381137) (lf 88521223381137)) (lf 105015911309471) (lf 6510215200) (lf 141304358772929)))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 14228774996) (lf 11476983971) (lf 11476983971)) (lf 1597507) (lf 15504007331)) (node (node (lf 112710479093893) (lf 3162479) (lf 112710479093893) (lf 112710479093893)) (lf 837765199746654370) (lf 876635) (lf 15906726115)) (node (node (lf 83418980840616371454885892) (lf 126454038577176) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12953460909) (lf 14698586323) (lf 140203773485231)) (node (node (lf 10537361557) (lf 15033876576) (lf 10537361557) (lf 10537361557)) (lf 9224218816401005428890) (lf 16980336797) (lf 16980599019))) (node (node (node (lf 4630618117) (lf 3211543) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499043) (lf 123159530176596) (lf 99517413499043) (lf 99517413499043)) (lf 97926090784102505085681668) (lf 1062977070778040484)) (node (node (lf 1302663) (lf 12080701492) (lf 1302663) (lf 1302663)) (lf 103915728511147) (lf 7315497029) (lf 62129722662989)) (node (node (lf 1237015) (lf 123155772080156) (lf 1237015) (lf 1237015)) (lf 12282405043) (lf 119311307415701) (lf 508966138500743216)) (node (node (lf 12819112095) (lf 126456320278586) (lf 12819112095) (lf 12819112095)) (lf 139101174472861) (lf 53332690034775) (lf 17249050813))) (node (node (node (lf 319495) (lf 3195179) (lf 319495) (lf 319495)) (node (lf 11745419427) (lf 131956697071716) (lf 11745419427) (lf 11745419427)) (lf 56630687899719) (lf 9076843046387410583718)) (node (node (lf 14026940553) (lf 1695879) (lf 14026940553) (lf 14026940553)) (lf 7449485359) (lf 1712335) (lf 130307900350637)) (node (node (lf 18143619768341) (lf 117659287601196) (lf 18143619768341) (lf 18143619768341)) (lf 3557064724) (lf 9076798001593970114710) (lf 1007667)) (node (node (lf 53328528777233) (lf 139650862661696) (lf 53328528777233) (lf 53328528777233)) (lf 11732417495893935505438) (lf 140202833862815) (lf 140203773386943))) (node (node (node (lf 10268844169) (lf 3195211) (lf 10268844169) (lf 10268844169)) (lf 1908913) (lf 468418346611163144) (lf 15638257893)) (node (node (lf 1220629) (lf 17046757502) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 132506252353737) (lf 9298240007367613317292)) (node (node (lf 120409073885339) (lf 117659824472116) (lf 120409073885339) (lf 120409073885339)) (lf 279255615845777434) (lf 6376087579) (lf 17114783975)) (node (node (lf 123705863938193) (lf 15436636262) (lf 123705863938193) (lf 123705863938193)) (lf 140200551833775) (lf 15101321377) (lf 141303419248833)))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 15034081376) (lf 1351717) (lf 1351717)) (lf 811075) (lf 59930162520101)) (node (node (lf 253969) (lf 3309935) (lf 253969) (lf 253969)) (lf 1417261) (lf 1794253) (lf 16846282987)) (node (node (lf 117108525670547) (lf 94568469331996) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607917) (lf 14698569875) (lf 9372026984762365821102)) (node (node (lf 10537312397) (lf 16912924796) (lf 10537312397) (lf 10537312397)) (lf 106115557187741) (lf 16980385997) (lf 17114816731))) (node (node (node (lf 11074084997) (lf 3195163) (lf 11074084997) (lf 11074084997)) (node (lf 11611185285) (lf 138552693194836) (lf 11611185285) (lf 11611185285)) (lf 125907840344261) (lf 1062977070777794724)) (node (node (lf 927837191354318982) (lf 12483354682) (lf 927837191354318982) (lf 927837191354318982)) (lf 95119232770189) (lf 1712333) (lf 62129722466349)) (node (node (lf 10256524826167014998022) (lf 138548935098396) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12550856883) (lf 52232641470487) (lf 132507192107185)) (node (node (lf 14966579355) (lf 12885450816) (lf 14966579355) (lf 14966579355)) (lf 139100905906333) (lf 53332690001951) (lf 69827243663455))) (node (node (node (lf 1368199) (lf 3309873) (lf 1368199) (lf 1368199)) (node (lf 15503581351) (lf 138553901154406) (lf 15503581351) (lf 15503581351)) (lf 7896134315035445444742) (lf 62129454243941)) (node (node (lf 7674638256168252833928) (lf 14362402902) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449468967) (lf 1712209) (lf 132507057823917)) (node (node (lf 13745371906056) (lf 131952938975276) (lf 13745371906056) (lf 13745371906056)) (lf 9076653868811560468630) (lf 123709622509769) (lf 67076786634802)) (node (node (lf 53330676293657) (lf 1695811) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405471) (lf 9371954918371161129118) (lf 9445881521099197104318))) (node (node (node (lf 7379382255801213173892) (lf 3342667) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 32438613270563) (lf 8560262142083443769540) (lf 132506789388489)) (node (node (lf 46732801122323) (lf 12215058456) (lf 46732801122323) (lf 46732801122323)) (lf 35737416605713) (lf 8855446076609906966728) (lf 62129856897071)) (node (node (lf 981871590655615122) (lf 131953475846196) (lf 981871590655615122) (lf 981871590655615122)) (lf 549471593488007194) (lf 2056411) (lf 16577781943)) (node (node (lf 8265006124671624773784) (lf 16913031292) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1581121) (lf 9445746397715736690848) (lf 1157563658807279808)))) (node (node (node (node (lf 1597603) (lf 3162383) (lf 1597603) (lf 1597603)) (node (lf 29140078338053) (lf 15436734566) (lf 29140078338053) (lf 29140078338053)) (lf 1859779) (lf 486445941139456068)) (node (node (lf 385055) (lf 3219847) (lf 385055) (lf 385055)) (lf 26941055082509) (lf 1794243) (lf 1941613)) (node (node (lf 117108257235077) (lf 105563585773596) (lf 117108257235077) (lf 117108257235077)) (lf 16174686353) (lf 5704925252) (lf 62129856946225)) (node (node (lf 4228128799) (lf 13087752250) (lf 4228128799) (lf 4228128799)) (lf 139100906021045) (lf 14295867549) (lf 2072701))) (node (node (node (lf 13221601413) (lf 3178789) (lf 13221601413) (lf 13221601413)) (node (lf 15369281669) (lf 131955757547606) (lf 15369281669) (lf 15369281669)) (lf 125907571875973) (lf 468430992672604198)) (node (node (lf 2214731785) (lf 1597447) (lf 2214731785) (lf 2214731785)) (lf 8707655931444491223180) (lf 13758931085) (lf 68726792233005)) (node (node (lf 118209782161559) (lf 102266124582956) (lf 118209782161559) (lf 118209782161559)) (lf 12550824083) (lf 47834259308566) (lf 9445818464107210014928)) (node (node (lf 1318945) (lf 13893107776) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 69825364418591) (lf 69827176546366))) (node (node (node (lf 40133852274697) (lf 3350935) (lf 40133852274697) (lf 40133852274697)) (node (lf 8486322024707295297670) (lf 139654889193596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 44535120453701) (lf 62129454243913)) (node (node (lf 3422724115) (lf 15301927012) (lf 3422724115) (lf 3422724115)) (lf 16040468655) (lf 53331750363153) (lf 139104127590605)) (node (node (lf 7969714099905612644488) (lf 102266661453876) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12953510041) (lf 123709622493337) (lf 2023603)) (node (node (lf 106113677910173) (lf 14228676692) (lf 106113677910173) (lf 106113677910173)) (lf 140200686117047) (lf 6510329936) (lf 141304359002337))) (node (node (node (lf 9887797112474236461060) (lf 3342673) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 102816082665643) (lf 8560262142083443769480) (lf 1925227)) (node (node (lf 29138736029701) (lf 13087473688) (lf 29138736029701) (lf 29138736029701)) (lf 11216124826914795126800) (lf 1728595) (lf 110621361578709332567638062)) (node (node (lf 144131132739452940) (lf 12886392896) (lf 144131132739452940) (lf 144131132739452940)) (lf 105015911276699) (lf 14967070875) (lf 8389615723)) (node (node (lf 2617548835) (lf 13893173320) (lf 2617548835) (lf 2617548835)) (lf 35738289045536) (lf 6778806307) (lf 3227907))))) (node (node (node (node (node (lf 286739) (lf 3326211) (lf 286739) (lf 286739)) (node (lf 3422871587) (lf 138551887888456) (lf 3422871587) (lf 3422871587)) (lf 12953575601) (lf 15772459235)) (node (node (lf 112710479126669) (lf 3178861) (lf 112710479126669) (lf 112710479126669)) (lf 102816082649251) (lf 745551) (lf 7449960491)) (node (node (lf 46732801187861) (lf 117657945423896) (lf 46732801187861) (lf 46732801187861)) (lf 12953460911) (lf 5839151123) (lf 132507192058031)) (node (node (lf 17594132365324) (lf 1695926) (lf 17594132365324) (lf 17594132365324)) (lf 9224227824150620029098) (lf 15101288605) (lf 8523833403))) (node (node (node (lf 2483101701) (lf 3326223) (lf 2483101701) (lf 2483101701)) (node (lf 11611185315) (lf 17046683727) (lf 11611185315) (lf 11611185315)) (lf 55530236715013) (lf 130307766132933)) (node (node (lf 1302673) (lf 11543085063) (lf 1302673) (lf 1302673)) (lf 486415151055323148) (lf 5436448837) (lf 59930565189677)) (node (node (lf 117110136283269) (lf 13892812828) (lf 117110136283269) (lf 117110136283269)) (lf 3557187603) (lf 14295916741) (lf 508967238281003056)) (node (node (lf 6375596055) (lf 117660227125306) (lf 6375596055) (lf 6375596055)) (lf 139101174472885) (lf 1135030266031079580) (lf 1024108))) (node (node (node (lf 1105927) (lf 3227943) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 131956428636256) (lf 1368103) (lf 1368103)) (lf 7822338331541218279556) (lf 9076870068535266394310)) (node (node (lf 5436219409) (lf 647175) (lf 5436219409) (lf 5436219409)) (lf 3288719403) (lf 647239) (lf 139104396091627)) (node (node (lf 7895918115861830975622) (lf 11543371820) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3557179412) (lf 9076798002144061571222) (lf 9445818463007429755056)) (node (node (lf 35736342732825) (lf 126456722931776) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956063) (lf 140202833862875) (lf 140204578693311))) (node (node (node (lf 10268778629) (lf 3211591) (lf 10268778629) (lf 10268778629)) (lf 1450149) (lf 57729796874249) (lf 7584161865)) (node (node (lf 10403111059) (lf 16912449543) (lf 10403111059) (lf 10403111059)) (lf 16040452263) (lf 132506252353741) (lf 9298240007368016167084)) (node (node (lf 10404369013426501148690) (lf 12080242740) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 105565331554456) (lf 1794139) (lf 1859763)) (node (node (lf 106113677893785) (lf 15301640259) (lf 106113677893785) (lf 106113677893785)) (lf 140200551866551) (lf 15101321433) (lf 141304224686305)))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 14362001487) (lf 12013854883) (lf 12013854883)) (lf 565315) (lf 15772442787)) (node (node (lf 112711552966797) (lf 3211631) (lf 112711552966797) (lf 112711552966797)) (lf 1053937981860438178) (lf 12175328519692063703106) (lf 16846266603)) (node (node (lf 86321931657363) (lf 131951596797976) (lf 86321931657363) (lf 86321931657363)) (lf 11879686289) (lf 14295916691) (lf 140203773452463)) (node (node (lf 10537361549) (lf 15302312036) (lf 10537361549) (lf 10537361549)) (lf 9224227823600260169882) (lf 15101239501) (lf 16980599003))) (node (node (node (lf 2483200005) (lf 3227927) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565667) (lf 125358553464916) (lf 125905692565667) (lf 125905692565667)) (lf 97926681079912863791333380) (lf 8707908163813707907236)) (node (node (lf 1433735) (lf 1490951) (lf 1433735) (lf 1433735)) (lf 97318390292621) (lf 5167947789) (lf 62129722662957)) (node (node (lf 17044108140563) (lf 125354795368476) (lf 17044108140563) (lf 17044108140563)) (lf 12550840499) (lf 14295802005) (lf 132507192107241)) (node (node (lf 14966595743) (lf 131953878499386) (lf 14966595743) (lf 14966595743)) (lf 103915996946589) (lf 69825498701915) (lf 16980484285))) (node (node (node (lf 581639) (lf 3309867) (lf 581639) (lf 581639)) (node (lf 12282290339) (lf 138553766936676) (lf 12282290339) (lf 12282290339)) (lf 98530627489893313900199942) (lf 9076870068535266164902)) (node (node (lf 11879587985) (lf 14227767303) (lf 11879587985) (lf 11879587985)) (lf 4228243499) (lf 1695943) (lf 139104127639725)) (node (node (lf 18143619751945) (lf 123156845821996) (lf 18143619751945) (lf 18143619751945)) (lf 12148170901) (lf 123709622509781) (lf 811091)) (node (node (lf 53330676293661) (lf 13422362691) (lf 53330676293661) (lf 53330676293661)) (lf 11732696719070832476190) (lf 140202699612375) (lf 9445881521099734106334))) (node (node (node (lf 110511187435657) (lf 3244363) (lf 110511187435657) (lf 110511187435657)) (lf 1908873) (lf 468418346611146760) (lf 132506789404873)) (node (node (lf 29138736029715) (lf 85772107743256) (lf 29138736029715) (lf 29138736029715)) (lf 35737416622125) (lf 123709085524113) (lf 1957999)) (node (node (lf 102815008776339) (lf 123157382692916) (lf 102815008776339) (lf 102815008776339)) (lf 549473243359494186) (lf 549490837693284378) (lf 17114783959)) (node (node (lf 123708011454621) (lf 16107044931) (lf 123708011454621) (lf 123708011454621)) (lf 140200551833759) (lf 141302345490641) (lf 1157564759124345024)))) (node (node (node (node (lf 1335431) (lf 3195149) (lf 1335431) (lf 1335431)) (node (lf 29140078338083) (lf 15301640271) (lf 29140078338083) (lf 29140078338083)) (lf 1614019) (lf 55531981545509)) (node (node (lf 647185) (lf 3342703) (lf 647185) (lf 647185)) (lf 26941055131685) (lf 1925325) (lf 16040943787)) (node (node (lf 117110136283283) (lf 98966515908636) (lf 117110136283283) (lf 117110136283283)) (lf 132503030833297) (lf 8043744303020015894674) (lf 9372022478413690945710)) (node (node (lf 6936696433977169445004) (lf 17047142526) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139101174472891) (lf 15101173917) (lf 17114816699))) (node (node (node (lf 13221568645) (lf 3244315) (lf 13221568645) (lf 13221568645)) (node (lf 15369347237) (lf 139652204838996) (lf 15369347237) (lf 15369347237)) (lf 112713432342661) (lf 1892455)) (node (node (lf 1187857) (lf 12885426183) (lf 1187857) (lf 1187857)) (lf 130303739076749) (lf 15906513101) (lf 68726792429645)) (node (node (lf 10256777031044682629126) (lf 139648446742556) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12282388643) (lf 52232641372183) (lf 141303419363561)) (node (node (lf 12819095703) (lf 13087801408) (lf 12819095703) (lf 12819095703)) (lf 7084401006900703232156) (lf 69825498701855) (lf 69827243532351))) (node (node (node (lf 1630343) (lf 3326257) (lf 1630343) (lf 1630343)) (node (lf 15503646887) (lf 139653412798566) (lf 15503646887) (lf 15503646887)) (lf 8486430125394151096454) (lf 7047274597)) (node (node (lf 1204243) (lf 15033171975) (lf 1204243) (lf 1204243)) (lf 7449600047) (lf 53331750395977) (lf 139104396091597)) (node (node (lf 17593863946248) (lf 138550008840236) (lf 17593863946248) (lf 17593863946248)) (lf 12953510069) (lf 123709622509721) (lf 2056439)) (node (node (lf 53330676293649) (lf 1597519) (lf 53330676293649) (lf 53330676293649)) (lf 140200686117051) (lf 9371950412022486253726) (lf 9445881518900173848766))) (node (node (node (lf 1155085) (lf 3178833) (lf 1155085) (lf 1155085)) (lf 58826892337187) (lf 7969930299079227113608) (lf 16175145189)) (node (node (lf 15944596496389) (lf 102264782405656) (lf 15944596496389) (lf 15944596496389)) (lf 62126769446957) (lf 8265082710607389065360) (lf 69826572574767)) (node (node (lf 981886983952621714) (lf 138550545711156) (lf 981886983952621714) (lf 981886983952621714)) (lf 105016045559987) (lf 1794203) (lf 16577650871)) (node (node (lf 8265006124671624741008) (lf 17046683715) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738356162593) (lf 1859683) (lf 3162371)))) (node (node (node (node (lf 873787397950718084) (lf 3211535) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894341157) (lf 16107044943) (lf 55528894341157) (lf 55528894341157)) (lf 1613893) (lf 486445941139456036)) (node (node (lf 647199) (lf 10200743943) (lf 647199) (lf 647199)) (lf 59926672416805) (lf 1925315) (lf 62129722712165)) (node (node (lf 117110136316053) (lf 10469531676) (lf 117110136316053) (lf 117110136316053)) (lf 132504104607889) (lf 5704925204) (lf 62129856913457)) (node (node (lf 6375612447) (lf 109963645616186) (lf 6375612447) (lf 6375612447)) (lf 103916399599773) (lf 16980287645) (lf 8389607532))) (node (node (node (lf 11074183301) (lf 3195173) (lf 11074183301) (lf 11074183301)) (node (lf 99517413499013) (lf 138552827412566) (lf 99517413499013) (lf 99517413499013)) (lf 125908377247941) (lf 495453140528185382)) (node (node (lf 3288473609) (lf 1105987) (lf 3288473609) (lf 3288473609)) (lf 8707709976289488486540) (lf 1941709) (lf 110016382146554406048989228)) (node (node (lf 118208171532435) (lf 105564659515436) (lf 118208171532435) (lf 118208171532435)) (lf 6863008549520194945170) (lf 51682885550102) (lf 9445818464107210014896)) (node (node (lf 35736342749213) (lf 116561118134336) (lf 35736342749213) (lf 35736342749213)) (lf 35738356244527) (lf 105784551419033653416149022) (lf 69827176415294))) (node (node (node (lf 9739988966106397196292) (lf 3178821) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1368229) (lf 40136939708425) (lf 7047274569)) (node (node (lf 5570207763) (lf 15435874311) (lf 5570207763) (lf 5570207763)) (lf 11745452199) (lf 62128917192721) (lf 139104127590573)) (node (node (lf 1269787) (lf 105565196386356) (lf 1269787) (lf 1269787)) (lf 1499289) (lf 119311307448473) (lf 2056419)) (node (node (lf 123705863954589) (lf 14362001475) (lf 123705863954589) (lf 123705863954589)) (lf 140200686117039) (lf 6510329888) (lf 141304359002305))) (node (node (node (lf 9887797121270329483268) (lf 3211615) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 129204361732267) (lf 8560262142083443753096) (lf 7449976939)) (node (node (lf 46730922074117) (lf 109961363914776) (lf 46730922074117) (lf 46730922074117)) (lf 91882494649641645491191824) (lf 5839167571) (lf 132507192090855)) (node (node (lf 144131132739452940) (lf 1491011) (lf 144131132739452940) (lf 144131132739452940)) (lf 105015911211163) (lf 14698569883) (lf 8389615707)) (node (node (lf 2885984291) (lf 116561655005256) (lf 2885984291) (lf 2885984291)) (lf 35738289045536) (lf 7181492323) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p2479641 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4044774449882e1122617c393185b0f5c2054c2b8cde1c143a24c2980e2035254bc7010d921d0a2f6c5ed03e62a5c58787090fa9309e02c847c984b022c11a82c09847022c0c78b070719146e3a7851b0c41308609c8546983f08dc57f462f846e18143174c1d8e8a1d1c25f868b09450f6e2b985710a850f661ed83d90169306e1ca89189833105c20c847486330d6c47c430786320c1a3ebc3ed07de02d2036c06d01a91f563eb87570fa9305e0838aa4982b19dc609c6c5181f181c3164c099812303c33b8bf9180a085420f8bd30c69304626984cd0e89303e5f78c0f06ca30344854c0f938a303610f8bf898133024605cc07139130265f78365121e301e35987a6980b1e8c601c74b0a39300627f853c97ff124c24e85a297fb12842d14bfb84aa1c3c3244bf996660d125fbc4b50e8d2fd63bd87a297e718145ec4bf1916a02d25f7c10117752fb6599834697d71814303871697d31ddc3b54be78d2e0a3a5f2c23d0c592f8e113828105712f86140821297bf14142d6853897bb1dec3df4bdb91361fdc00548639132218a407c899101d2f663b687050c8d2f5e0838bbb97760d1a43ac875091d2f56197839906a12f4e34e87a697a304041a34bcf81f20d1a5e6c6970e812f2e1de8354979304040ac4bc780e611ea2ffc5ff0c0229e25e2c74b0a3d2f0e2128b9c9783136c2374bbf883e1a743194bbd86922eee3a9851e9773113431e485186260c0c05a42fb85f621440514bb7839217925dac2f70801207e40f80a297670bdc5d54bb1974625e2540c78b14521e344fc8a67150228da5d7c5f90c712eb609c80ea9757073c2004ba984820d425d3c6690c592e9626d85e494cf299c3c58ba290df21bc2474ba386b2265a5d0c1c707f52e7e27f851c973b17e430e4b9b82022e660ea8152972f041c5cac4250a492e4e11b862c971b1d7c33c862c94cf1e2c4fc878d1452299c5c64b91820214825c7c35b132d2e363c58979126e1e443c589b31717041c5484b8986be265a5c3c31b0e8d21c621f86329007123c4018870970b023c1614a7d8c0e29f25c1c43d0c612e061d0828505812d76302866d16b92a9e0f08aa696ff18143b984530cd619325bec61f16f71d243d04b798ed60e3c28681b102e92c463d884b916212dde080834c96eb12fc34884a296e703942bb817496e3028c1e78b6f9046224c42d4b6d8d561e82414c00b02161fdc44d882896d7090c117801e964f0e9c5934b698c0a10e4335863096cf08f4222863096cb04ec2a34b638e022d86363873c96bf1714288854296bb08ac3164b5b861202d25acc6c516af181c3154b55823a14c2034c069087611ea5a9c70504ae19225a8c75f0fa12be63c58af890d70c7c18580b48ff31fe4435848e969f17e430f4b4d913a1fea5a5c4590ce611525a4c3890afa1f620fcc77b0f4107d60fa80a703f12d1e0fe8248968b19fc341861c968713fc29d4b4188d603042344b3f82022cf61a38b3b8ea6148259cc78706dd2cde38483090e892cd63f38adc96671d343d14b31963a02d4597c16907ca0e2258ec27d16392cb621c862a965714042914b298de61c92593c7df15792c96229854c964709f405a4b2186b223d2436c86d091d2c7e1cc8388963b0f8c1c34b1b87d20fac05a4b198fba2c5e2e4876f0fa52c561af895a96270a041c648099066123c404887495c30f4c57046818b661efa154c301016909ee15182a90d0209ea588c78d0f1e128a587c3df07c202d2586c02506992c2e14082ba96130ef41c44b07867a0cec00f4b058c0a18aa581c3b1045a0d42580c6df0c592bfe302863095fb1b443164afb86221b643a34af98e0a1f4257bc797071d2bd622987730a912bce3bd86b90f412bc63c087a295df1d2c3d14aed8eb218b2575c75707112ba621c863095cf17e432b862095cb0f743b887d095c7007c20b841908f52b861ea80b495bf0b6c0d680b4860f0c1c05a4add8db21ec256dc4390c652b363b28609159a14c256cc4ff0a412b5e27687ed0e8d2b564168835913a20d2569cad3061a0c444e44ad3927e0c6c4aa4ad18dbe1ec2426c89d109927764ee801e959f234450680b4959b044400f4acb8a1e03aa4cec99d116a007a564c7dd13852b1e1b18ac586ca257a561c31b0e892b060da8174957f028c247881f113a21b255ec78b0f612aee28585489573073c2ef4ab78f221daa55ac6050cda1922559c5b30bbd2ac60e38400955f142c2a34aad8b2e161c2514aab8a16150a554c35f13052a9e0f880b4954b13fc28f4aa380b2055a550c0a300c2207444d880a953f02141614827814620244134a9d842a0d1254dc21f06892a66106825c952f078c0f980b4952b1a743d24a938daa09043164a9186460d1a547c2c3057e082c1494a8d83aa0fea545c1cf07f52a2628a876a950f0d644c14a858016028c3fd889d103d1ffe00587fd8ffe1ff2541c32306892a062c4859b094529fe1ee83e7076d29f62c28595094529ee05380a907e129e6005848f0ffa22644374a77874e1ec253ac36511fd29ce279831d0e89201e0058809100d0336066827094e31e043d04a6f820e0d1a536c3110e7d29ae05182fd10a3207444d885086ff0e7c1bf82be94d30ea40f7840a893f127c00f4a678b1a16842514a6589b21792531c9910cb6264a530c98f0cc2264a52fc2f707f1) (ReplayFast.packedGroup 6 0x23f400f49639302007a4a1c9b7003d24864b1801e917b278400f489d93da007a44dc921003d22664f4801e912727e400f488d9286007a441c9d1003d21ee4ec801e90e7275c00f485d917a007a24ec49d003d106620c801e881b103400f441b8836007a249c493003d105e20b801e883b107400f485790ba215a425c85d109520ce42e88329037217440d481390ba204a247c883091d028e44180a28017220c005486d910621ea408c883102120064498800908f2264423484191322102417c899105d20ae44c882a90d322644344861913a21b23fdc89d0ff5209644e8860902f227440b481d91362072410c89b1119123e439848e81472094051481d903a028a402c8210145002e402800a900320040054c2d893a30e260ccc45185930466088c1896630cd459845ed8fda17b22ffc4150bfd2c4620b8b1096931e6c5a44acd883a2b32550c049154129f620e8a7c988b0c546224bfb8eda2fea317c66d0c5d01a62af8068968f01245a34b818d9e2e025b1c7db16c52fae32b8b4e969710645a54b1d866a2c72581c331160509260268248826b012c09a424b809a092a37ec4cb0df9138626284e0885f103c21745c38992170a2dfc4c90b7d170626485c08863103c218442d881e10b2030c04900c1017e024805e88a3013c228444f809e113a271c4c509c504de025813697cf134c5f54b6f87ce2dba223c417088d01d6028807489f3133427c44f7899a13da27dc4cd09f513d626684f4828f014c0a3414580a605120a4c05302912a6616f8a988e27134c389425d80aa09722eac4d10ba9145e20d85168e23134c388471589a61c52308c41d0c21175e26885d68ba713442e944598832116222ac41908a91c5e269871688af106422b4b7385c62f9a0c6c18d16e531662fc863a98af2f143d14c538ee6114c3234bc788a62f1a411c82301452d360058b4d105931163f18c2e96df1dc43cb87d8879b2dbc1e64aff8cda2bfa621c7590c6530f6302862c85d7095417547fb8ff6002a56fc5ab0fb1033e0678ade85530c3c1544c358c12084a611c75f0c9130763a8861e8fef002c11287f7113620f2604c35f12f90c1618b830501692ffe1408386960f1e641c348378506084a3fec16500161ff441b40d198122c1c068893f06ba2fbc47840d1960e0d6c0684bf18aea15c43e94bdd897e130415f4aad80a60154476877106a90f96384874281a303442de891c81a32c1c1ad80d08323268c5f840d1960e03444de89b7155a2f740c882db061e22e44de8b07016a0f9462b419181a226f44db8aad160e06445eecaf113322e3619a8b75873e168a2d4c3350b471e641428386870b1c043e8419181a22c1c0c8839f18ad06464de89b71172161c0c8869d16ea07e44e683e70fae26640428323153a0ae2157cbf51399064645c89bd136e308c62b40d1960e0d6c068418f896a12fc3a140d198ae1e7428c8b071172063c4e6877b073e0cd406889c3137626d445b8c3517fe1e7c34e86ab0d621a844e281910b5230dc2d184b909820abc0c5838507120aac5b5c75f0c650abe3bd879f0d56271434e871911722dac4dc839f06020c3c11b8b8d055d2dae176866709b62dac39586350de619b44e345a98ef60ef41f183e517ba1ef405a85b70b5e1bdc05b8abe832303444e1879d0a322c1c45c818f139a1dec3cf86ab138a1a741cf8335186a2ffc61e85a9186e168c2608b85188a08540c845a98d3a1dec1cf83bd07c60f943de80b50e3602142f281bd1889063e1cf8335186a2ffc3cb83e7070e0e245988c3705022dd40c5818d031e05ac2d1801f097212d42d482ab019601122d4c5a90585034662b8b0718a627343bd879d0fe2272445c8c090f3e1a7462189b915a60e7c19a877b0f3a146461a8bff187a034461b85a3092e12d42608c1d0e860afc33782e30e2d310e6048ad318a627343bd879f0d3a0e7c58383350f3a1fc44e488b90a3230d461e80d1186e168c2608b85042a2dac0c8cbbd0322040447c40d1873e0ef41f183e50f7a02d437780850e8603446214c53939222e43ce8519160e314c62bcaf11331315636a863498a730d45ff8335073e1e5c1f38b31070e0e2461b8317010a0a045ba818b02d6168c161801f096a16a601a85a8989b1e64345869118a61f42616c395189a30b2107c20f0ed5314e3ae838698a319dc3a345bd820e2fb22dcc5bd0b722afa611caad050a1e6461182be96d70e7c45c89b7042a2ef4076819702d62dac4e28665084a313e28d851c98470e7c6114c4d8f2e0f5c1ca830b0fc621ac0b4838b07121d7419d8be70fa1312e1b288f4907720ec0514c498bba117429c4c478ede1f6241dc81d113620ea0c8c39f032131160cb82c302d62daa591c6d5046e18d20c8c19103ca076c59182be98870dfc0cb4b0792fa0d94583454b8e161f422a2c5450eb6152a41fc89d107d31063b984530a952c1e5f788f4855f02d40b4838b07120aac15882af0ece2c1c0cb8021008203b43198bbd0a3e14943a584130a021e7c30d84ad149a285c21786a10ff2217a5b7cb6f0145208e4498822987f14dc31e4b518e0a2d445ec438b87161d8c1c24c3d81da06545de851f042a1d2c54a82c298772bc44bd4c398aee30dc0cb808b160d30de2ba8577071130d624884990b4530ce04281969833306460e45a981aa130404285a89863)) (q (ReplayFast.packedGroup 6 0x1bc455f4d8d89fe362e080851e9653136c32e8b289b1308d404582c305721a441494d878392177a6bfcd7f1279361606c81349b0711342364d818b562aaa6bfc22f048626726becc790e9218e26bdc81d102a01f26bcc4db0bc535de17c84009adf1e0c6b74d7589fe14e26b9c3c505e60ffa652c69f194935c621389f09adf1e1455f4d6d8a721d3c31c4d6b8c161daa6b4c7850f75359e21d8b54909f137c42742dd8e8e1cf416e87169acb12e402184469abb1abc3934d559aba1b1c6aa4d638f1a1ec26b0c21f0699357e22689a69abb1ec43c68d55934616246aa4d5b8392054a6acc6d10f622c443af862a9a5b34b43e74d578c0a19326aac59b18c92bf633b8afc9aa7157c2984d5192f61e044ca4d4f838a0fea6a3c2df1a8d353611183489a97352446a8bff86762ffa6a4c33d02d60e226a3c20d051d2d6e18e8b5a9a8b14142838a789a871ddc09e8aba9a830a2c1094d3f866e0ce420b4d3d90de16ec4024d3b826604c45424d39885a20944064d37887234bc3184d358ede1574699c5c9155534c63cc87e107ce1dc41c24d2f8eca14c21d2c3a512351c3638687d09a5b1bbc31c4d2b8b661eea694c61d0e9e1472693c6091525349648c81211189348e1d7811306a11a0e34187549a2f1454199876a953f284c68b431386262a7a690c5030a41066e0cd81a70bbd06661e0819907f517f619485fd0ea90cae19585030ea906660cc83709a3f17ec30e4d1d8e021e4c3e74d1b8996131c2fb86050c72286a68cc86f0bfa1ffa12cc7750c1a096432446bf8d7e222e247888a9a2f235c4f18abe9a2b07442004d13949a290c3f08a509a230bb43934d0f8de21ef2686c92d0226048446c4d0b898a13242ee4d0986662312683c413081e1472682c4c509961c92681c155197e2afa680c947114e250455f4cff942e279c46d8abe99fb071c5da4b258ee62c9267dc1d1100933e633a844699ef0a9415184b100f933d60458044825f03c409781528d5b1ab434f861b10ea201c28180f10a4133ce512801d0026006c46a4981941a2602678c41f0c6533be3c6878f18d531c66748c7099db31ac36b89c899d71b643718ce699d31b4436e8ce794420074009801b003d31c65268a190dae00740098c7099cb25d4368897099971b646654ce392aa1b444a84ce192661b444974cdf8f1a1e3c6364cdd83aa10020e6c1cd0bc9336e16687bc8093012c024815699b30e9c1d9891c99af1f7c3f58a4a95932b244e64cd599a6296c3f38a4a99a71f743ed8a4699a31314265872a999f129c2924ccd87620ecc48a4ccb8dbe2932664c41b083a1daa663c4c50992178a662c4d90bb9330e64f882311022a942df4cc1993e16fa65fc413081e148265ec1c107820fea65dca130fce287a65cccb9139a1f6c4e44cb98fbe1fa452d4cb78382069c0a94cb582022a42659c5010b5e15ba658c4ff0a0632be5a68136995b06740cf87be9957132c26487ba9953104c20a875487971e1c2db83ca994f1e1c1e486f70f793296356886e990b0f0c642483390661382436c86d1091328e2f187210f81328634f85fb0c3d327e280851e993b1bc434f872687970f2c3df4c9b886a19ac3154833906621f24c0c013130132661e18ba0992f1c9c1de86ef0fa131ae4de8c6a98c7004c6314c9589ce1d1a0aac04b00920552649c3c5078e2012648c4e10ff221da647c6dd0d9631b64b48c6c991b1a2c3894c8b83aa071c4964c89930e0074009801b1189321e07d851e990b1e1c63c4c83884a1882640c3c307f131fe26e84d718e931f6302872d0e561a74377862b0c8e107c63dc44b08d131e637987bc98ef17e431e4c658026319263ac5af0b6e2afa639c94912aa1b5c633c01318cd31c600d889898df140c28f4c6d803a006c00988bc98d7007400d8013117131a62a285490f8a1d94323484f89b22afa13cc00b109e09e2633c01b003a2232632c01d00362672631c01d0036226a4c0c01d1301318617b872c897718c431684bb088d317e3b6870b0c8d3176521821b18b7278c50988d71509311617986a1157d30e627987e10e8d30b61cf8a9e98331c2c305869a975b10344398a849697111402186e505852cc61408b070039168e19e85a300352bde2a285470ee6115a575c6070ed52a6619a83e715ed27e619e833b093927d60888bac93e30c9419387fe93db1e6c4db838893d30cd41f38797070d277603180d486070e4c181831313b927963ae8aea93c30cf456549dd95c202d40b4838a93b30cec1c649d78ec214c2325c64b0eb2193a4dbc1730939260600d88a892c709f4140887b0169250e01e8090907b2f6c3ff883d10de1adc1124921937a0a1400989bd05020a1400d88b891fb0e7c61648e58fc6306246ec39f1661007e472801e91b323644db48d591d22602468c8a111f923164588962917322e44a148bd915a2482454c8d113b9229646a88bc913b238444e489b914a226a44cc8dd1131224e4768892911b22a44464883918a220a4e8c4cf1695128e46684a290e7232c439485d808e217220cc0570831103645f840c9183015454c4459899e116222ac4cf08a9115e267845690f7233443d4451898e1142227c4c7089d11462088450889f104422744a39182128a00ec01d0945004e00984a28037006c251401f93e2007a4dbc9e5003d26064fa801e91fb) (ReplayFast.packedGroup 6 0x89c5f04e51873e0e22727c6db0d9233ca726c2850d921bfc34d4e4b8f321a441c74e499a5e18aa715cb2d0872157c6974b4b88822d2a658c413196127b600a89ec9a83183c6a04e078f2e1e4c3ca8c648ddb133c269864a8dcf1b9c24b86ec9b230be46c84dfb898a381a661c4c919852f2e6638bca969700f45a54c7f899231fa378c4cb0de1213e262884e8b5b13242d64d3b809634ea69ec4c91a7916e626485b8975b21745d64c75899231d25c9c669172502ee20780ba98d31db46344d89802236226a5c39f1a9535162098d449963012c6584b3186762cc26fbc66d1bf5373636d8dcc96a31db45a84dd386462f3a4f6c79b13d92f0e32c8bc29b831dbc6e04ba78c0a2e9a6a0c33b1a81348e1998d2299671e146594c9b8c0a326a189c3a9062527d628989f498e7338c6394ceb8eee38aa629c66f18a533a63688dd299c71b3c6754cd78d9633a2564ccd71591332e6658ce298331e4c60c4c5f8c16317a633c94918cd31964d18c6493a31e646fb4943897a250a02bc05713a1116602b845888af015c22b4e478eae1d6417082e90d3539161fc8401077e075c4024e0f9452004c7074e43850a0e32720c4390a6138fe36787b09c7b136c32e84689c77160c2c7801c9c73109c11186209c1f28a400e801b1125381e3918e06856717e432c861e806b020c007803505660aac1c480d5031605d24f6c173067a006400784a113da383c1c64e3784ae1dd46ab4b57887219e45ab4e358246045445e4e33888a18cc30385890b36004a6abc66d1aad38c63c686cb0f611ab610d86ac88ab015c22a4655843e1abc32a4df98cba1bcc6fc4e2f81f62e52716c60d04a2192263bc65918ed38ae28981410a99320e32c85f9190538a626e81d70bc92ee632c85f91771389e26e846e808301042234e258ef61eea711c79707ce1f42710c081032d387e3e887cf0376174a70ecb670c0e16742c580129c370c3c6164e198d6607e2702c0e71c091bee1e286fb0f79385e3c8832f073a0e2270ac9bf05ee252a709c85710e93846229847a9c1f0b841474e0d8b6e1efa32ac5f90caa187a705c3331171382626984d10f9d381e42787210d112dae0eb83f706de07fc1638a8496231b445888b6b0f6138160d8814680b703f402d81589c07171c3ca87d29c0300dc2244dff866e10626fec10701f224126fdc605047a08ac20c864c963f0cbc58f4c63924e318a6fcc44d0b6618e43a487ba8c9f1dcc33984530c9d37de3c8879b19e537d617082e5042537ce251801b003a106c20c88a50b921dbc2a685430aae05126f7c01d1bdd04a600d8013025137be00d801309460cfc6644deb8efa1a943d04de78d72379610f8d98965714843a7861c8d5b186c59586ac9bc716bc2ef4d5f89b6177268cc5fb1a31350e09e87770aa62aea005c00b13320d6c4bd4d3581f22fb2572c34510ab1d343d041518e022b9205dcbdb10be10b2005cde301f20d1c42a80bb135a071c1fd840105da0ef407c800b0ce60854190897b04ae1dd41aa8271025a01640a840bb90aa088c10d800b08b6379c459899b1342195c69a8de111ee03e40e3834708020c9c6f687fb101a02ec0308d9b034a054269acdef07f122d605f8b7090ab37941a6400b916a002c459899b068a0d341928327020e040c3ff89a51166268442a89a9039e0fec5e5c2cb0bca177c06381a9100922d60058bab13520d141a68107134a21562c88b331361002e4cf86651bce22d410d8bcb0c6e115c5cb89a500162eac4d488b3134210041fc81bf038e072c47b855d12f6350c4d3844d0c7218f416b8249108e2012005cb97134a088c10d86651bce22cc4cd89a11be603b407980f900161fec47b8855109234d406380bf08de11b420f844d134e37ac2a985309a6b379c3328ded172e2694111821b1166266c4d0881f1baa06fc6f783c7035226cc6bc8249135218f469a8d5e9be737b4111821b043e0d1c19389f100161fec40c88531092092431d8df3084602ec40f807f037e061a05dc1cb0176061a6f9c61d0e3a375406380bf08dd37c62128b3c9bdf0fec0df81cb1bda20143ff89f11bb537b616682c90c752f2e4d68de5068e0c844bd82570eea378447b81c702a60fec0968bca9bd713f428589a5020e10942904de98ce22f626f3c751068e379607c8de391ee37861af897a95f31f6c3b68af89bbf1f9c57d4ddd8436088c4f887fb1bb703cc1a34dd9868a1d443104dd784361ffa6eac21f05f9374e3348b049ba30b0c15c86c90525372e0f58dca98a71bfc3058c529b9f1bfc30586489b9b0c445c24dcb83ba02d25c9c6050daa2e4a6e4c36112b9371e0b3817e9b8b02fc060872c9b8700a42184bf38cd22fca6e0c5c90fc21f3a6dfc7050eda1f3c0dd87d0817b030405e85e29b7b19ec3a24dbb80e211e26dcc2171b3536de0fe83449b6b1df435487a09b6724f435c89aa9b63086c1a24c4585f21ac46224daf90fe17026d6c1b9028931a62298c689b5707542ef4da989fa14726d3c0f101fe1fea6d2c6050c1209723adc75b0a61368e3bf87a29b431ac43d34d9f83ae10022d6c5b50b5a2afa696c5ab1a5936761a6834501fa27c26cdc81f100a1fec4f880ef068d366660e83449b2f2dec30e4d9596662f426c9c2150699363e1e283c7157d1a863508d8e9b230bcc6228abf1b1f1df43d046f18dee))) (q (q (ReplayFast.packedGroup 6 0x240c07a810913aa232426784c3099a10944fe807308ee158450a81c5103e20143fd89f11b6139e67578a2501561c6456885990fe5382627f8b6b1346148439dce93137a02ac4ea88c9098613442698347069a0fe41fd89870e9a0804193803305f20bcc5b787ff100a32b4514451f941a13fc28f83bd1d5e041c49380f50202289439d8dab9452126624c89869b0b075c6bb473b9d5e3a4c4de8a250e7610046d583c71192130c2d981d71686324c4178d848e773abc1e38a250156232426182f9192616644178a15026a1cea5b5ce93137a3abc5128a8306462a44017810701ea261c5b583bd078612645144b6b924e3abc51283f907f62dac6d5c59914292dae05582f305f2275446484c3038a207c5b588350ff61e240b28c4983fe0db20e6c4df03992c2626d872a959703bc07e880694431e045b64969899e134c3b986050cda191a466c45f0c7121ee226853890671acc3d04809899e1344753473b8b662d0a24dce790699126626884d30f161dc43ec422f84762bf2055c0ab130e289474c87a2815702ac7468a21099a134c3a0873d0fd21f9c50a89bd05da08bc66e8902845f0d7c4c340ab9d523abc51280ab099a3a342698a210fce1d0c1768499093612444c38e091452320463287910b2228342cc8c630f620e745eb896881573abc7548eb50156261a059c23317a902ae51284cf09a20d644b480ab042a02cc6758777045e286439d89031a8604f4506854d0a8a13f42ac8ea30a391cee24c849b09222ddc506859f1cfe318a117c243045e21ea059c0ab144228547048a29142216cc2ef81d5142a28442d982150936126424885df03ae073c0e28c6301661d4c1a240b38bba085429d859f141a2ef45cf8d85094e312441940ab893612642488a21142a38245148eb918ca0e8419a87911d1a2334508873b07421e447468499016602ac24882c3101202440078ebb02ea2c22404c3a11d1a0aec14082c30b661e4451089d50986022c43d816b1a920ef4340874b0f061e1429d812d1b56240c0878acb01d628343b28cf90a3e14740cd8a191b0a10a440448cd89a2133c67583a1066a1e447468a21119a126405980ab1d760ef41c3838912c605d404582c30e771cec3d84ebb919a126405980ab093612441fc83fb05da073c15d82c318c6022c4b14eb993aa23242618eb786460f2c5418a9107861e1c1b8802f07f20fec06d8b6a9c131dc47044eb59d5228844a48e91142a194c4ea88c90986126424d84d10922134c4c386771432087c1a2834d15061d343a88c1d18ca188435d86a716de00c451489f110de16bc3df8eb39926367e17a8d9e9d6303f40ac802706993abe3d18e99130d3ab61208bd49d57075c4134ea99d1a288426684d3137a0c6c3a187e30fd228a45fa8a249d4f04f42a64e67846a399a01cc23500720b0a752c55315553a7e21286229d33126424d84d10922134c3c0877b18ca2dbc5144e8d94423a3424c8ce31d32393a746ce8d12921a7424c849b1d322894638898704ae3a7c5f58a1c9d430bd455f4e958d3a07e2746c9491d2a3a3274cc69d0932126c268849109a607e43d08a290f02319474bcb6f130d3a565108e95143a3a5c24c849b18e23a6475089869d4710944fe4ea193463a7c1ac8a8312d138263c587db1c113a7e10f835912d13a6634e8e990d3a0e744b48e9d843e2faa74cc7910bf2195c74c8969065e0e3474e82150c3d3a760598e9b831a0d4274cc21f0c3d3a5e510849909363a346718c7318e2351c74b869d17d6087c748c96906b2261a746c69d09a2134c5128e91130e2dbc74646ed84ae1bb2748ce9114493a5e50e8e958ce21bb2749c35b130d3a464d18e8f8f022a52746c1f914513a0e2d0858d00392c4e0d2815293b30c1436d82be856f27641cf8281056e089c25f82c093b30e7c00b801116260a0415b801d1d062762745c0d1137d2d362e4845485530e7c14082b7169a0cec1548169071a12fc4e84e898f321e5c38a4e879a0e03d43fd4e8597b6202a5a6c39f05020adc11382c09663042407a8b4d1b090ade00b801116260e7c04782b716612f861288be09d0705a4154c01705522f8a438c22f0dc221c26fac6cd1d050ade140801700222c4c1cf833b011e021400e8ae11636183c4ec8799036623741f98df505d20adc34d4e838dc20072740c43b024614c273fc0f9069939f625f87b097fb125c5fe4e7b8b12166c6444e79820627c2589c39f02da1e6c4fc8b128d5b04046a686ad069103c60788c6e87a70f4c1c54e77950625ea73ac745096e1cfa14dc32306ea0d1414d87a09ce708744f84e718d8a1c043a14e6f884a2caa736c23106a139ae18d840a91cb2394734c36112b5399e04582c29a130cc46844e658f7e0b5c3dd4e5b8146225211cc2391189358e3af87d2870b1e4c1c248e59cb6358c45889871cca239461d4e659ac62fd44cb4e5b9ac622c44c38dcb031607ac72d8c3b15c20a241c54e5b9cb6358e6b189949cb70fd47324cf98c6618b425c8cf893b31e644ec4d638fd216342d08e5b1ac63222732ce6501a22622732c59d0b163222731c21516ed398613e82b89cbf1e6c0b68388960f1a445834e5d8f62396e2d0858d1cb31b1c6444e578d8e1ec2610c513184120c64118831026d395635b87a690771b4c3628cf283b320ec0ec4e538b562dba5f0c33b0c1a) (ReplayFast.packedGroup 6 0x111a7a2c3a11271332e2c48cca9e87069429d4f418afe145a791c1691e453cfe21c867508e938ae33a8e2a817712b405d4f3d818e178a79dc4d112513ce626a85e49e6f1aac3d34f35911e1bf2799c50701b214f2798c1fd0c793cbe180830f01693cb63fd884504913cae226846a9dcf076c77347b58e921ed431d4f298daa0c141614edf8f223b7a793cbf514693c96208841313be16cc29c4f2383b6065a77ac58d1de93c862d08e0e9e3f11344914f1d8096013c29f406f85ea1002028c05100dd30ce00a816b186602d278dc6d718d908361aa820d070d3c66191878707861334548817b06e13c5e00589aa9e2b06fc0e588049bb70c9c6ed4f13878e353a788c04b009e3004469449b89360d12787c3c315153c3625c8f089e0b046c7824c4f884a313c5ca4f0b838a177a784cce90da2111c0218ba69e0f1e443d84f05821e0464454444388860112781c78d1ad53c0608b812719912d961af89908ca3155c2e487050ce21f8470e865114e61f543b082e516ca02d277fc46b1682017a77ec59b1dd13bee4ab83a912693be61d58ad09dd3004c00e8ee89def1e4c3ca801c9deb16840094ef389aa11a25aac44516a93bc62788c2a8a971e4c2a54eef8f2a173c3ec4eed8f2e3522775c445048618ca536c67114d933d63ca85cf0f9d034e06984f698d3046467a4b01846e2c02481c66d0ab2114c0398b7f18d211ec128813912053ba600d88d09dcf079405a4ee58026006c00e88989dc70a1460c4ee18b163a3276fc3a10f612a9e0098aa69dbb253c3678e929db71cf476cc0d30e7d3b5e36f86329dab08f404080449da72bac746406f80de02d270dce1b11b9308e0a583668ca31c143388c2280af194402b8648961f160c5874ed18ce21c143254c2398463702767c1a916e13b362c685a119113b2e1878eca924f06844934ecb8dc630b2764c35b13213b1e36586329d8b0d6c4c64de78cca379a761c79315d53af6336860516ce3af43b54ec18b363a4a75fc3e7066a0d5275ec2571bfe355a75dc51909a2134a75cce8d0c613ad62e78cea9d5f08545414ea987460e22753c5891c1d37fe19c8dfe961f163c2a78b0f0026006c20c8aaa9d4704a42984e998aaa17d274bc013003600744524e938036004c00e88d89d23105c3184e8d888a10fc2518e838036007420b4e7980360074726c013113938ee304876a9c6710fc37086349c3b1c146e04e118fba1f8452c4e098e0a19bc39e4df58f2e37d26fdc01d110537d619a876a99db27243638cec8ba31f5c3e987d10ba237ce38480b49bdf28b42cc89289b97166449b4db18d9e16344c04dad834a055a6d5c2cb1b3536a638286489ab328d44a589290f160ed45684ccb8b3631aa623c7650a4e18ca5b5c8850b852d6e6d68542963708746dc40ab81563a0a15bc0ab056d276605589d8860f02ac1834b11815637d2587c0ab1c750aa605582a895c302ac7194ad581562c42094c0ab02512a9e0558df2950b02ac6f74a7d81563872537c0ab1b9528a60558d58944b02ac5ad40138156004a00dc0ab0035168e05585a290a302ac428430381560c0a00ec0ab00390f6605583d8819f02ac06747d781561f5a50ec0ab163528660558b0e8bdb02ac2f6430581560c12435c0ab10d528560558a7c942302ac55348dd81562372506c0ab15c102d605580b493fb0bcc1fc49d580d610dc7084177832e15dc0bb49bd815630dc00d8013094633224d1c59f09a20a1448a4987843620f22bdc57b0ed5252630587991c99249e070816515aa04da481c43d082d232666589570daa29623dbc79914aa255c52c860b1c991bb64c4859f1231134e51a89350b3a162c67944d18b3e16242cd8c62899b0f0c1fd44c380ce011224cc3a30f6112460148aa0815702ac748420180220a4a055c0ab1d2626f47578a2513aa232426884d3040212441de86ed1206268c266859f0b22249c50a81cf08020bdc1798949074212643d586df0faa286451483c7130e0cd426183870bca177c6f18a1d04e61edc2fc8dfa89333abc51283a101561c6424c87b092d307545da490389220ef474989bd1d5e28941e18daa8ddb3abc512878b0f2228a41e189a2899b08047578a25099a249c2c88e93137a02ac4fe8a150a3f073c5d244cf889a38f2266ceaf144a167c100449989321fca261c6730dd912461008eaf144a3a4c4de84910b3e249a248ceaf144a0fec0e785911429080674989bd01563abc5128a0d0922080452f894907420ed44d18b8b124d08067578a25077a36ac7578a250156275446484c307860f141e389a307420e8c4a4892705ee041c2008347069a072c1008327043a2a12248ca0d1d2626f4757849116d6268c4e884cf142213341de851f14520f141e3898706be240c08080ab13aa2324261880997a22ddc3a982010a4200cc6cd873b85f2345228fc4d109a6311a266c4cf14223abc2488a0d16d6268c4e88e93137a02ac26884d307f20fec17c82f3130e2dbc3bb851f14321cec08084cd120636a4404473b8156198426984d1130e2dbc5148e93137a0fe41a3873b0e9a1d443de871d0c39147e51480ab137a297c4a48969143a39e463c89270e9a29ba267ca0d09fe147c28e8e09020e249c757849116d6268c4e88e93137a02ac26884d307f20fec17b82f905e625242668a191d2e39e2266c41f0202)) (q (ReplayFast.packedGroup 6 0x21ea765ca1515f93a861dd8386979b1acc49944df85de3a82016c02d0f660fd428c82a9026f119c4b740e583a2207a016c7b307ea14641548d9f026e2fd4072897711e6075454683c3005a25741d083a3080224e448b829d01f6061a016c0e50f660fd428c82a917ea25dc1de83c312ba256c6cf88f31156259c3c883350712057c0168917077a0f0c4ae895b0f220cd41c383c503aa259c4b088ab09be177c2f28975179a259463f83f38cfa3e8a095c791066a0e242d4812a805b075407d817f0a4a00b47d6412b8f2222b40b688dd1d9631b2072cf9d151a3e6a01cc35900720b0c15d812b0982024413e80e5014e0fcc70b4f9b8f660fd428c8f9a9f3b09dc3d9813717ea08541978f9d03aa0124417839d06a203b41ac898502b2009c7d6c1d509be204a7cec3f51f393eae01e8446826f1ecc1fa8519026d20c602588309e53090c7944f9f8daa1d1a2a3c5130282151a09bc2a9026e31866308ca397ea20be1ac89948c073ce43a1418f97ba13040c782e3151d04de09b8ca308cf0d644c6427786b23d4209bcfab1f363e7c0ea804900de07542ef87b90b66179466380f11a0e0f141e38c93103e20bc42381371732055c07f8da71542118c63f846108ce147413b86030c721d4c12582089f573e6c0ea80491f3e07542f28fab018e10027d5c1d5198e0f141e3840109be29aa7d4c2cd14d53e7e5468f9a99b7336c5354ca39f360aa44b781d519460fec20083c312ba0e8c1d08917127203ec292818705ee00b44094ca3855225bc7cd81d51bc6259c4b088ab1f3e25d45328ca309bf0f1c0ea8d730bbe17940788ba50b66137c649882f026e055c0a980251541328e1ff82f919453e7e154896f1f36075438c8f9f122e03ec7d3c52502b200a44094f9f855225bc7cd81d51f3e25941fd83bd0786256c4ae83350f220e1c5e6c8ad066a1e445978a250cf6179426a8bcd1f453e961718716979b1b1c5e64fa38b1a3e862d08c6c9f3f25bc0ea8f9f077a0f0c1e2895b12ba0cd43c88961115625bc2ef85e50b6631fc4b6867d0eee02ac2d089bc9f3f2a344b74f9d9b3e2c827cdc2a91b3e3e6659088f29f2f1e6c0b689f907113e56169863a9f271b8c6354f918dde1d02154c2a91f1f26fc6cf8bef11f1204e29285e502b20304667846309c20184409887c9f1b16842c68c6a9d4336d47504f7f91ba0c5c6164f61848e01641384f0d8f220e8c7b04eb39e1a33a2739cbd11ce62dda743c6cf050a0aea6b7c4290a49328e6b983ff1ade16dc6514c318b42163477442a985523c9c1548d9f17de2e6e5fa89108553367c154890917de28b258dc0bf004e366a154cd9f1e262e445cd8d0b1d6e0aa458d8905125207545468ddb184b3dfc2004b1b97ae30c45dd42a99b3e2e445cd8d0b1d6e3c4c6128905134a07545468791074610042f283bd078a0bb45e580c709aa262419a8ea902da0aa44a58b1b1b3930966cf8b911736342c75b8bbb18de040408488f71d663a1c47883a318493a1e10b87ff1d0d3ace6cf8bbb02022e6c5c88d0b02123adc47b83a3068a27c47438c2511e13a1e7598e8685530cd43c88b2f163a2b3c3ce82a9171a35241c3898111521b8c01a8c2c905b086c4168825085d30963ce82a90f2216842c68f5d1dd223443678285184932c610d8cb09f17181c10a8afc9723104c20789db172223ea5cdc04b119e2e6c44f4c6980ce11146344d9f9b3e2e2208ec11d15993e260df8ddc9afb1bcc6be4ec78c0e3b1a6cfcd9f1f0f0d7c4c64f85820e07626cfc35f1b3e25f27c1c66516892e0636783a1050a2e0415d830f0121367e1af8f5506c60d7c6cf895a9f030d8c48b4df99326262c6fc89829b3f0d7c6cf859f1f0224626eec81f100a377424d4f81839e26144bf88af1bb60fec2008eb7078e3dfe1e28de302cf17945e580c70936208c40e8839102a059c0c08183020612ac14e807e9b3f367c7bec35f1ea931865fa89768cc7198c35784db18c12ebe32b8bae9ef7031c2f24f7986c625aa690c0f51a413dde26584c90f813dd611a82709ee7085c10e88289edb08f47b64f71846a089c4624f5b846e2bb26cfc35f13123dbc1af897d130a25fc457879d17ae367c48c893b1d6e25ec1548f5b118a08d40458b811d9939861808e609edf0d8c4ad4239845208e26cfc97d130a25fc4578bd712323adc4bd8f130f220e8c74383bd078a35247b7898f043e0d141a68325064e04243fd8d9f103d3dbe76686070d961ec43f9867715fa2f947b6c22b11893a1e78983f905de0bd4402881f177604247438f6b93e2085c1a24f6993e61dec65449a387421e443b4850d0a1e268c0d9c38703660e327b3c60d06762ada069c0d30e7d3d962c48e8c8d8312a43604f63887a18d26b7c6f11ade1ef2637c0f518dd3a16742805e836706cc0ba454589fa1d5209dc13b0a892a2619e8a889ec339f43d8858d1ebf1b1c4c04f5b8f220e8c087833d02d635241c6828504fa3d6c0cb808f0b1a006a7aec33d02d6390c00d4b0b8b1a168404582431702004a116c22d1615222e11f83508d83222c3604ec18b123b02755c1c51d553d4e1188f529eb706b41f94f59818a07627abc6df1dbd3cf60618f3c9eab2fd44ca4f53848a23127a8c3c312f53d3e10f8dd89e9b14042e14c69848631a27a5c073087219e423d4f4997ca111c3154f478026) (q (ReplayFast.packedGroup 6 0x263a811c35f131140864c7835f1215407e1af8904a03b269c1cd892aa03702fc1778aa0a033254c15b8f5d1139405e49d82b71eba231280acab31315404e48f839f12813f367e68ecaa023403c48b839f1271403e1cd8399122940360808b949acb3e8c6b28ecaa00f3d9c803500b8d220e32804c6cb1301401e55b9005867a10626dccdb91b391aa635e86a910e9400e3cc8aea903b207443b84e2a0031b4c3154fff8f361daa7fec79b1d193fee36d87469ff3164c48c4fdb85e633ea08ec4390cf22ba408e8d368cbb1bcc32e86388087010c20b4e598dae39627e7c3a111ed3d0619a839f171a397c7744ccf822a048c4684cc18b3a162c7ae45bf824e045c468456f8cbe195c5014537809e013431e40c19096225a01cc19f0ade00e40808536807315bc0608039033e25844b388ab12ba1e1c0168c790bb225cc65387bd0f7e3f6c37785371982070407288271b4e22144ad877504ae2ad44b885fd09fe16fa660c3fb0adf030401c83c7078a0f0c667895c818300e42b7819f018200b4660853702020682660c3c7078a333c6604d7d8eea095c1aa4ccf833e04040aa814b0a322e445e88185101104ae09582351179330601c856f005a03040d0c599122d03060cf81c701820fea070c1a101c220c2060c19f01f632fc0e380491ae60f1c0608809068e06163a68caa818300e44ad833512ce0ef40cf81c701f615bc3c8840105ee3d141c4815f154a061203cc0fb038e39cc6498079030d00e62b780c10072067c620cc990d330d644bd4537833e05540cf8fdb005a17647e74039807215bc060c537005900e6060856f073a0cbc0cf802d02961c643d9851907ea05e40e380fb1fda04b466083ff05da0bdc3e083591276262c5808233131e29841a88e8700721a743718e6f1912260c2e286988f8303ec55246998aaa3102060c56f005a030429bc3591fe905fe34c82110c2103060cf80fb01820d643e08990818314dc299819f01f632fc0e38159009235cc01685d90ade1c641de83c71c2e057c1ac898514c6264437981850e5603040bf4185878e067c07d8cbf038e01246b9802d0bb20be40c247c1978a31e229bc19f1fda33041ac871914c626444c58d7d0de614dc3e04cc1833e071c07d856f077a385c0af818081d303a47a0471f80260074664456f8e323182028c05108ed067e016871918c233047fa856f19821c64667898511ea25ec3c387bd07f20bdc38f819f1edd15be38c8ccf0ade297c1fc81070e32333c7bb819f0e3e1ef47f9c74d068d067e6608719199e31840cf893b12fe22bc4c88f891602263a2b7ccc10e32333c1fc82ed05ee3dbc2b747b58f6a24e22b7c71918c200b447988f104663a1c2b74b018cda2c023dac6530cb619847f9419f8e32333c7bb86f318f2067c3e0804d0f693fde1d183a1122933061af8cc083b30fec1fc80c303b1330638c8c61005a33047f84035892a00d2095c35902553a7e3328e9e85371e0414d4bc78ce62f1a0b3c2cb02cd00d60538034895f103c257412b876a04aa7acc4c51eb11b0626286c09703125c5c0420d866e083268cc4151a3130ce1cf8c329d7b1dd475e45d18ee21742328c76f0ca13ca60068f289e1b167c7864ed580c63b525e3c559178d275633989d49d0f0e847434b2f866a2cba6b3c55f1acd08b61cc822c9ebb0e7c7ae4ea98f223aa26fac7711be9307e3368c1e90e3182443845478eee151a760c5911d813bbe3b78eee99eb1dbc67a4ebf8ee23afa2a5c76d0a95232630988c89c9f1b64727483b8da220ea684c32d1a113fce4b88973160318145804cc1999e0d7c6604f45873a3d12660c901113e0fe41fd82f905e606fc4028cc11f8d333e630802d199e3fcc7fac59912313fce6678c61005a0d7c7f8c59911dd3efe1938346999f333c47a836312b63fac08383470ea622bc4bf8985192612bc2914ccf9fa60d7c7f5889f1202324c660c89f11f6041c1a384af167515be2ca8fbe8963014c0a180b482ff208c4408bc519821eec2b786f1199e05fc258872c830b208c4408bc519821eec2b786f1030a14922b7c5010add3fae17c81cb83961002257c49b1f6e0d1a0c2c4af0309318601685d917ea239c52c8feb18c204047f88fdb1f9f2f143df8cb71f9d3fc651189f311ce0f141e38809820220227f7c82f12ed16fe28085be9fdb071c07d81529fd72fd47f34fe9883e2e7a7c2c35f1221067e01685d90de61ef43e083f907f61d340cf82f905e63e141a34fe792223f961af89949fc7243c7f0c35f13253f7e1ac8992987b19b461e4fdd86be23ea7edc1d105f20ffa7ecc59719113f5e35088a7128234047eacd911a293f4e1af8fc69fa33dbc47a4fcf8f7a1efc37b8cc29f9b099c3a34fcb8dc21b346364fc98db23b7a7e3c35911e503960e080e49f130fe41fd82f905e63e226fdc01b002637ea7e2c5950f1a1e3c6314fc38dc632227e0c3bd1ea21e441978e17070e1ec473e85770d2232227dfc5851dd13ef62c28c629f6b08fc5ea4d2592320e6c49d82b71a4a08fc7da88c483b3067c0ec4cfb838233ea5d6c01317593eee20784150c393ee63cd8d489f6f00cc4f84fb58b0e165c7aecf5d0f32006a692c9191a4634945ea4fb38b2e004a7d8c2b7003d3ebe25c84489f5b08ec7654d5d85ee35727d1c6770da228543154f9d8822105431c4f9b89fe) (ReplayFast.packedGroup 6 0xb451384c7099235d4507876f0f2e122424384810142027c04b84cb098a172458b87d90fc2287c1088d010a2e2c7c492815f038e409a28bc32f0736397c6a483870d2e2ffc7d9887284230bdc3598728841315f456041a18242222a015c32f077a00b410481c703aa00ac8078211070e145c19783bd005a08240e381d5005608448078389029606842998e0504ea0cbc108900f070e397c290828506b23f644c64521865e0e1c4a7893b0ee23afc2478cb68343071c0ea802d04ea0684108832f201e397c1c48169070e0a141ac8521131908366d1802d038e0754108900f03a20704197820d11a6322c48f88a31256333458b892f0fc22ea449980ed197d234e1978211201e0e1c14283891cbe05a446984a5154e3a4a469c32f0422403c1c481691cbe0e1c1428bff1b4614844f188d7153e343466686a1178914862cb8aa6841b368c0168b351b423f5a015c02d1c2608241fb81d10382071c1b483bd005a234c2998f1116e20b14167802b00fb0e6c13a402b805a2e8c0a58533065e0e247028387049636d46d1829503aa07440e081c7005a01f4645891f123221d43b8820d10360a3c0158d31179901f60a58533065e0e247028387052a1e7428c807d131a1dc41068bfc80fb0cbc1c48d49029614cc7028387052a336c1258db51b4613fc2998295065e14644bf886110ea21fc40d85c100562d0c34e86b30d7205344c9898f0a421f847a9841f188601f2469c20907ee07540e881c1038e0da41de802d11a60e6c6d3891f11461acc5b882cf1b4636d41258a3891a700b45d1832f077a0e1c139820907ee07540e881c711a6322c48f892b162e1f844998da31b6a092c3598a3990ea206c01548d3865e0ef41c38389052a052c469898b1472381466dc771041a2dcc65bcb6f0bd61f42469c3bd11a6119a5fecbfd051d234e3b7832f1cbe0e1c14a85c90fb21a5c5b98597003923364ef88d3157d08463cb87990f36292c10889368a2f292c4ac8937050a397c108c5971c1d01f63cb8e5f1a921f441c3851716e608443b5402b854e0a94015807c912b2dcc3e8448f8d2e351a232cecf0bbd092e35e87a68413336c2008cb7005a0bdc17a83691b4636d43d187a70e921af435c829f0532344c6028099034a103c0ab815301e2123c43780250412212444a8863085e092c37e84651199384e3cb8ba2895f278c4fb89df095e27ba6d3c3690736407449b8933095e24b2689c3cf16e240f442c4cb7996e340e3d1874b190d330e1e78cc310b532de65b8cdb85961002666cda31bd6395455f4cbf8d4236846814cb7996e2c4c65b84010092056465f8da3017e29ac6d08d908413368c599820914f1330e6d187a30f4e3014683877d095a200a65bc0ed201e0cbc620cfbd03412f161978b35175228ec5288d1314861e5c58b4b3592b2253c4aa894d0f2e12be3f08b1686530d644c7407994d60bf445d8e12805b00b40c28039095e0fe41fd80c3038201e45fa88e712ee0ca408082ef178a32da257c3c7078a01e45fa8329805a0614473897713e604045bb8bd1167a0c9401983291b3633ec20080bf17910ca67db8b7684eb0d6448c41a186b224ea0c2ccab0ef6288a03ccca3005b00b40c2827500f20ca465a81a08653166448d407984ea061464c84af00f2257213ac27504ef0d644574275830a310413b83f9007200b41fd80c3038217647ef8b3505de3ddc0728cc31a0e369c34c832904ea2ce259acf77199a2cd449e88a70f0e336a59acb350b323f12620cc41030b00b42ec8fc1201606147658f7707f20fec06181c11ce6398c17781a1020205546614e73807227bc471897512aa39cc17788049d9706148058fc1005a40c473181a116ee085410f8ecb0b3224ba731ce63127140c61e2803913de238c50f897512aa39cc815cc9319f601ba0c2cfc1038e03ec7f684af07f610040ac83c5017e409c03c8967154a038203cc0fb197e071c02483fb17a2061403c502781f60602805cfc1005a0a542578bef034112be01c81c701f60fec200804902b20f1c1e280bf05fa29ac42984af12cd3f060168039073a3f048058fde99872f1466187be9f830e740168039038e0fec1ac89930fce3f02805c7e70f221ec473e8599205532de3de8cb70f7d3f361988fbd84660d42126c24d042508a611483509f531e648054cb7996e3ea2721c7991c853cbe0068f2f1ccd398e73185991229398e1888e631f793eae25e8faa992b32547a44d65a0863eb401c8d6517ae40c26b2cfcd1aca40fa7e6cfad204e377c81f8fcd00723f827e6c6d10fce13b433a8fcc9acb377c6b29026a08740fc7d6902706be3fd2820c2b7127540fe5fa899506be3eb2257c107095e2cf281ec8bb10c140ee1af8f6ea0730d7c4574ff186be25fa7d6cb9b1bbe00e448790271f5a3b2c4798215205e3fc481350379ed640d60849029843a0d327b5cf6b0ffd377e6f890291bbe263a819c97308a625b2818c36312e9377e81488f5204e377c48c85991ea9377e5fa89951bbe3dba7dec5951d0e16647de502f820e0d32815c6c71f7940a61af9029204e242c1ac902aa05b005400688d09be3407c4c44ddf8072264c0838df1130613b41a6821f0cf6377c49d502b91e616644778dfd0072243c6f888ff09da0d3410f867b1bbe23c2814c35f1735409e3d983f51b3e00b4482502586be))))) (q (q (q (ReplayFast.packedGroup 6 0x32221f9c02b151903fe1ac899501fe14cc0158f1107f60fe40e081d512fe26144c680ab1a4a08466a887a2841b0fec1fc81c1042103fe4ca8af1005603fc3cb8e07151a246c2cb89a881ff25ec07f820d07e61246015849087e71f8401583f2841b0fac015820d09232a344c6420d93161dbc48c85c90f9e08341f9c99314be3492106c5870b2e1c0455340ff87e600ac49a892b114624941fd81c103a207546458b170fc20fe407f893305e608321f9c02b13162a343b7832f1cbe0e1c4c685c90fb21a5c7ec42119b42368c6c840ff868200b417782f7095e03fc58f8a4881ff092c6d18db5153e084444540ab8496368c26f402b815600b41f98979144e23ac01581d501fd00ae055802d07e625e451388eb0056071c07f402b805a02ac525802b1b96297222fc6651cdd0fce1ac802d0156265a1a7c4b90dba2c12055cbef0155068632d863a8257131c2648d7481ff0404016834708020c8c16585c1116a2f22055c02d015613fc09580ff115625840d0896f03aa10041658c87122e0d3c3ed89750e7629942ef83f30b590d3e4ad877114ce0ef461441a1815604ac07f895b0ee2259c0168a67077a1f7470187d30fa216ac2cc8917069e06844ba434f89fe03ec7a181c70e7635d455882cb02b22b6422f849083431c042ca8c6c82ef04b45a141318fa22fc473e87b10d16128a07fc359137a03fc4ee873b0a663c4429087dd005a0fd40a583b3130a26340ea896919ba24ec17682cb103e2dc411983691a4605dc1a881a101da04c45cc41779a120d3c0bb41a19a4625fc0d08351118a03b40fd815915b200a43fd49dd8fb6264a07fc3bd13ba00b453384ff131a075464385df123216ac07f87d494c71a5c171871293bb16644dec7c11231128e25189bc8d330ec456840ff87661ec43458ecc81c329643b88e110fa2380c380859719e502ae055896d06b2262a055c02d0256299c05583c1077e0ef458c80e112ce22ac4b781d50d3236144138885174a177c07885c3106203fc64f4699877a00b45338b1912de07543b78cb712e903861df8699077a0d6407040ff82ae03fc55040e1805a299c58c898d130a2774070891894c3298c5808a6081c303ec0ea8bab02a60be4070818093bb2c644c681d5076627746848ecd176a100449d82ed0d9e399a4eec3b3163226340ea88b11d9a2ed4200893b05da068436782330576348c141849e8d330ef41ac8698937b006c38f4699805a299c58c876f132632fc4c641f7926a165c524412b805633344bb40ab815600ac04383bd005a07dc4bb8967115625b44ae8b1912de256c6c2896919ba3d1449c82cb17fe2dc40d28fed122e3bb409541f7937a1a620bbcd89011602a405881f702ed26f61ac89bd13ba07544c649dd93ba0ef470b815f204e0ef4197839d1c2e2464776816904723a6a4eec02b132926f60158087077a27741ac89bc93bb0cbc51f87dd073a39f43d883870d222c4a4dec3bd0056021c58b87dd132902ae1de802b163e26f405589a786b225d2055c77100560ef44d380ab010e26a44d8895d0fb61f4c3e885ab0b9e1c046328e7d07662ae448d40ab8ee200ac04383bd066a02ac07d835912ee245c3ed83a31cbe330c3e840ab877a00b419a8aad0056021c055897712ce22ac4b787db03aa174405b840105962772055c3350ee200ac04383bd0a3202ac666c02b105d26f64c983bd005626f44d34cc38e023e82055c7db073a1f4c3e88e7d0155269e0438a3f12da269c3ed839d065e39f43d88c370d8e3a5a4dec3bd00562c7c043876f137a26a44d88cbf83aa32de3ed8c298fa62f362d585de937b00ac1de85190ede26544ad87db073a1f4c3e88e7d0b9e1c0476685a48157173c38089bd0156169258fc0871c222c5c51f896d147a269c1ce8e7d0f621b1c589c5851d2d021e3c58797136100ae0168087005628e65f78978810f2fbc04349dd8b822dc2469c4eb062e3fea043caf10056021c4b78967147121fe2648b1e8d271a5c3498a9901d237d22e0c19d1625021e6ca802b010e1e5c274caf112b905363c9859718d9021e01589611156259c2ec802d010e25d42748da30d423684430887f0a4236442e08401168605345524521834a06a45a144e98056021c4ba89611156259c5e68771077a25b42e487d90dde13a42008da30d42368443080e5005610040e3891705a60efc4ae88d313ba196c29049dd8e921c9c31d869d0d561acc4b98c0512e224e420f862e91a722b45b687a112e21a743598939046e386a290c6610cce25cc4b88965206638da274c02b12ea22b41de82ed05960bdc49c8d03122e14841e0895d066a404446e85a9056e397c6a481ed010a31b445e84e913b9148601589611156259c2904087805622b45e68771077a1f844698e03162e1f4c3e880a709e625b42d587050e0235d45a1897318da069422684a512ca30a42008ab1037a021c48b4c299b4602dc4b088ab12ce0bb416584df166a24e436a867518712ff66d18a78979b00ac5e2cd9512b5233650788cc966b259c4558961199a25c2043c0870a2d2c7e2638d75141d28e60ea8cdd059628e4560c1a90bbd28e60168cc280570d6401548d38fc21f4c3e885cd1be500ae578802a911736d426f8d15157d14866d186a11b423f5455f402b805625ea28bca25185100ae01583bd0422284c0ea8cc68423) (ReplayFast.packedGroup 6 0x62415f48df81fa40a20a6cf4512e60fd42ec8a1b13d6237c0a687b31b3e0aa44868b1b12623b445fa814d9e8a25cc50d89eb11be2d94486802b03aa069451883fb01f20ef4498814d135a167c5788a54829b24340158a3114ae26447a28973143627ac46f8ccd0f2e0cd41b488e112a626f47c68cc11c9a0adc1cf80a713b21b6c275814d113906961a38325069a07540a9815907f610040d280bf004e36aa0b3cddb1b46059a7c6c953073e23840458085011e406450e8f969eef1dfc3cf4f6389da156c79f4d638eb2358a2f6c5ed13b935963b787d08a5700ac6b243f38a1a14ac1f94f59877a0fea7a9cd2515153d161ac89909e0f1b14369801287e71d9428783f30835393615b839f07ce0cd45c68eed1cbe393277ecc0712a522d650d89eb11be03e40e38b1b17420d1c20085c106460b2c45a81589637071c07c8ba1068e10041e383c5064a0d3458d81589d47160c7514ed18b3e2952741cc9307f63f6c1fc4bfd8fd21ec214cc76d05312d7e0778fbe967331bc5fe47bd9b6a092c56c46878a22150c5af85cf1b3d12f633c8f6286e300f425e84488273144c09c854884f30b440178b3906e21ef434381ff01b609e26c8c011046233e20e5c6a11b46368455f8d91039510ce21d84331d051c363c9870c9d9f047433c8f4b16ce08ac20c4e4b8d161f443ae8e4a9ce739cc49f4ecd8cc23792765c751068d3a6e0178d9a9d331b843668c6a9d271c147114e9180ba074c0ab4e738d9e3e4a2a0c54108a939be33a8a289b1b36344e04e63923a1b1c7c64e5b87120ab41c74e1d996a26621cdc39b1239386e3cc8ffc9c2713c43a24e118f321daa703c2b711e130967cc8e03184a23bc2cf8b9a984b242447d889f12023adc0e78ddb15163c4c6124e039f5a24126f9c7270e5a1bd47ac4dd7872e3c1a6e5c5891df937066d183f907f606fc6c84db386462a6a6d8c28506060afa1e9c39f14de09f41e94dad85160e1a6d4c10101f226fc6d3c59f123936261bc82e105190f263558ae485a30f241b782d10f7935ae338876d1b5134ce08b8bd49a6319dc7cf4b538ee219c45a9485b83aa177c0d48cc70092208c42d87a30f020f3a692c1d517ea3374165804915e2361c2f28cc70352031c5b84c4f8cca313a691cdeb1b6a254268ac7a30f4e1e046d942998f2635aa0ccc7810f420dbc0cc83f9058e0a645354d0d889a197c31e4d01833a36b2232ca9f0bfa24ec23287e11a012c3e2658e5b0df92a7e4ca8a9f127611964c68a8d19ba0bbc17a81d50422261445787b306d21192037c1d100dd2a7e54f8994954f2a9c10e8d9c953f17f454f8b0e9a0334046864d139aa21e82686cbb513252c3e49d8af1161e34060e38ff899c70bbc1fc4b0f8f6622bc4c2898b08020bd417783fb16e206940d48aef0a752a7e51c8a9f127528e62e4876f1a3a2c3a2fec7b30056282c46789db129628d42fe8989147228b4666835912d533360ea840105ea0bbc5468a99100a2dc45538aad81fa2a4254cc1d5158128e6015894b0fc22a622fec02b146a252c2fe8ccd12d628e45568a2c947300ac4a58c0d145e2bc44d28a391533301c5194a398cee1dc43cb83e70fa61f4470185cd147122563b88797112a2a6266dc6d30e8d33361ac85fc82631e2c1d0813099873b7c2c48ce2997f0f9c4c44b4b876a16846d887b093fb0efc4fe4045873e022c0228b4b050a0ae2607c6cd181d32de11b8a7d083a3a42639c2371d8d30e60ff87fe98533dec5354bc58cf608dc21c8c5497333a348004b3584ae3b4258fc1c702a52c6631a8b17897e1ba2556c7a7155a3372589c411081e273c71e89ea962316742c58e9295b3368c4374aa793e22a9a556c29f17f12a9e1a380ef1ed52a7e60389928567087c1594a398e121c045678981063a1b4c61c48098a9e34ca2fec02b131114861118dd6895f0484089889287db1dc412983ed06a912462fe842e87e72c44319420d99c631cc3638954835b1f6c56e414d806a3dfa016c063046a0112015c02b005a28e41ac802d0056265a032c2c907f100ae03281c7005504c61f38335026101965f7806481570c8c4bd4065815601941f9896e805700ac1fd40658156245c2cc8064815702ac1ac849081ff335c63886c7149903860d683f081570d647fa8065805603fc032893501562a3452440ab92ee26544f98a2311ce00ac0558a5907f20bcc1fd81c1101102ae5e887190646021c4d883e701c1019607f806507e62fbc4b7406581fe148410680651b2a1f840158917015613b461582ed07f102ae4b280ab08aa25b45f98971084a2e7a055c7050fc2387467a814c80cb083425784ed0fc236540158967115625844b983fb07f206f40e081d105da02ac44580650f421a743a386530cea37b459a4065927222b448b87790f0225741f39011056e23746a488bd010a019406a49dd8fc213b42e48e98895f12bc106cd950056259c4558961041a25d2257cd95095d26f64d688e111ba254a257c7190056259c455896112ca25cc32f83f9111637b4257488b8e921e8a290c0ff178912be01583fb07f207040e880ab14d503fe07f8359095d137e36986750e7912be4ca891900560ebc25785331e220fec1fc81c112fe2614055893a895f12441d784df095e262a26fc02b1276297c4c944af895e1e543c98fd8895f370438085970b0e)) (q (ReplayFast.packedGroup 6 0x5140d5c1b70356102a6fbca0d0711373e6e78de99d8a270a6e7ca2d005636fe7c38908849b0cec143824c8367006414082b703651b9e14a86e69b771dd41aa4d7d8a161dcc3b54a1b86760cf400f485190a2264a006c00d1435062600681888bdb00342f643f3801a0fca1e9c00d07a510ce00684329ad700347734043801a010a6adc00d1d9d32de0068cb68e3f003438f4517801a145a08ec00d0239355e0068f7e9207003448148fd801a23f22e8c00d0ba1194600686509a7f00347804ce3801a34fa512c00d144933260068cc8936f00344db49f9801a27e24b1c00d12c5105e0068416883b003420e4ae3801a2b8a24fc00d093d106e006841a860700341814493801a124a57bc00d15ed0f6600683d8819f003406747d7801a1f5a50ec00d143928660068a18860b0034182486b801a21aa508c00d1421237600688dc941b00345064acd801a2b3205ac00d01690c1e006830690a30d6c4e4438384a2192a037c06f06460d1410b8347197a3a6c1df8ce286ff00341cf84b5097e022c0b4885117ba0b0c1bf827d07060e0401a80b49a9b25ec8208918995f012c6574ce992fa239648c88e5132532b62db8cad0bbd326e2a88542992b03e46ad4c8d80a60d8445c4883893a234444183631179220e006849f093a234464d88d90f3a32340e780531126106c20e887310ba103420b8bab15160b2c64a899d15222a0c1e080ed042a14c42af8883174a38a400f8ddd15fa226264ac00d19d132360068c9480a700341fa849d11a21ecc6cf849f1936014a24ec49d191a235224ec71715e212724c3cdeb16be303459987a30f4e0d14023877f130d1c5e38b8c8d87ea32341ac88c4893b0034449849f092612746328ce9883610746744c9b8bb23b02646c8bd0f3a22e401588a9191a326c548899c9937003445e88b908361074439885d081a326c58d889319d337d44624c9b801a1e7445c802b1152325624f8eba991b003424f80f91d752d6e33d84f11b752156338877504ae19322a4cb5b0a911c5e5fa88d48697041c42a834a8c6f18dc38b4c7d8c6e3e920bfc63702fd298e31b8a62829b3a4c0a64c5f9bd2053261ecc3d02990a6614c814c96a72d4c0a64c539ad60532628c63719192c4e31b8b12966b2cd40a6434f869e0532615d0070299307e6be814c983338b40a64bfb9c6e0532580cb0102992bfe57f814c97e73d9c0a64be19d6605325eccf0902992f1e781814c9207240c0a64ab5956a05325d3cee302992e4e778814c94db29b40a6454b8a9605325bfce0902992da675e814c8ca319440a64b65983e05325aecbc70299015e02b814c93ab27540a6494992920532592cb2502992d465f0814c8c9f193c0a64b059aae053257ccdf702990b7631b82dc95eb2e4c0a64add96a2053256bcb0502992b3e629814c94af373c0a64a55974e0532529caf902992916674814c946336fc0a64a1597e605324f5cc9b0299096612c814c932330640a6497398be0532498cc7d02990bae175814c91db2fec0a6462f8c5e0532474cc2b0299232e5ec814c91832d740a648bf96d20532458cb7f029922b657a814c84b7096c0a6425584aa0532128c2510299114e229814c8e0f1c1c0a6470f8e1e0532385c70b02991bfe37f814c8c1b18340a6425784ae05323b6c76d02991dce3b9814c8ce319c40a6466d8cda0532339c67302991dd63ba814c8cd719ac0a6466f8cde0532450c63711811c4e31b871284bb18dc12e464b8c960532324c64902991936326814c8c8f191c0a647118c6e1c42382c70502991916322814c8c8319040a646438c860532308c6370c21182e305814c8c0b18140a644598c6e116222bc63708ad19a6334814c83231b1439e40af86363142056c30d081502960c5838a80ab2fac019861c808f03f46a6401783a6179200ac7570fd22b72006c931002e003400a88b91162011c454802b1141011e00b8015001a015402388b106b20d7c456902d06460d1c07c859f113501564748af1008d014e29588a8808f22c405680a5015e06441ad88a100a6015475f88ed06b2005c00a800d117222fc4658047115a25cc58d889a92e7005c00a800d1172029405780ad00562b3c2cf8bf511d122861af88a092630d6c4584293803a0a4a031c0631ee924361a3810901ea39e2470c7970fa21f4c4708b73070e0e2c19e820891c3006419d8209071105364c8835f029a295447089eb146105367a2897311c228c4486814d148a285407c8593126128567a28bed12e520ce3c088328e2f0ba438b48e1921a00ac47049eb829a16445224279878609e24e3c6d1142a2b5c64a49ad8ee21e2c1ee87df0fa522d61a282798f0e09e244eca9b043e1abc60e414d96ca22d452a8f4512e63654518814b029a294c69a889d17ea24c41b38a570b3a3bf472689ea916b3b2445a4953875638fa45ac9c7005628c42cf89311e8a22d44b9489d9e8a25cc6ca8a31029a294c69a893115e21e9c4d6869d0d6622744a94f4b86ca367a5b2cb65121936c64028db1157d3b5e11b8ed69da3157c7a54b3d82122cf4019834c9cf33dac3de4db18a4232826d5c52110dd29be16b872a9437157c08e48e19d92271a44ec2b707522384660859d0b16227473c808b1b6127ae57889ac93b305a4754414d829a26424dec6651b3105360a6835b138d062653783d304fa) (q (ReplayFast.packedGroup 6 0x278e48f84a1092e250480982b71eba1b24733840c93530b2c0ea85e5018e216a418c1d5198e01242008a8d0f4e1e8c2f28bcb130e1dfc2548723154e1afa3dbce1514651c5e3678ba68df717942ef80c70b591a060b68e50879b135c2f242a99cfa1b3c753409d866a25f2022cd9f01a6027447c89cd1f1e01144e589b5116e26ec6d380bd96be32546e980f903920d1c0ac834d0e9a0c9401382a9195e16cc34080bd1cca0f32154c5c11c190276069809d03aa012466386fb055224dc4fb80f903490aa637d80d3013a07546638f13151a10045af82cb0552247c7928c9501f214cc0ac80bf10610aa6069809d151a0ef4154804503aa012466386fb0e2e133458d891b12320bfc48a8ff70b52134217fc1d508022a341658f13198e012417f4717926a27cc58d46fb81a602740ea8cc7009201144d48a5d13e61bec7898a8d08020b2c17fc2ff20551bee02289a9013a297406981d5099a26c44ab802b146a330415b87170b1601244f18013156617942ef8a3f0a161bec50385511d011bee33e84cd136227cc5d28c7f0f6e0f1437d865f07f21d246f649e38056167451a49a9813a00ac4d4859f146d26a62cf82a885ff075420082f5198e01240d280fd1b710abe2cf88ee813b367c6128912808b367c04e82af005601141548a36808b01145fa89f6808b2fd406982af03aa331c0248ccd05fe011406982af03aa01246638401151a0b2c61442ff81a60abc0ea8cc700922a341de82ff0782265c66689b3066a25641cf8b8d1cbe1674707404581a60abc0ea8049198e0694076840105da2a3416582ff0f3a1c6417b8d8515e22fd44d9895916e20adc6608d01093a016411a804492df36ac35f42ff9b3e0bfc5fa893685ff34d404ecbf5122502560ab8caf013a025468083fb05fd24b621c855f159924263b38445152a18ca46cc1271f69235e3b687d286070e4c18182b885570aac1814301861e0c0405a40d381a637a2233cff30f4104de1cf8c2d143a3bb2069cdbf08ce290c0698a1313c6235c4c3813688cf119c4848237005628b4484892d13520adc1cf8cc111b2022c58882c1850a1b34160492d95e2034a233c0d3125a119c69a896e938718341288c529213242409b498d8cf22e0a4a7ccf508a924267c380d3129e24246038a469213034c4a78909181a290a484c0d312122fd45254909921226344a780d30f3a284c4f188d70ee23b144e185fd00de26a419a8c8b1622387e33b86c50c0e400c609862b0a1e08ac0214c8b81a624b464580f90f4e100414f834c9b9f0b5c37e411d887201cc08e8ed1045608f422c8ae30a1604442984d658c1210726adc76d0e0a1f426a1c6050ed53356229813899a71b4452a4c978e0a1f3a62ec6710c95034e0698136989315444564a7f8c1208ba524c78d0c161bfc34d49918d962d5a1f8c6710fd20c6c36386ff0e7d06fe2af8d5a81a7034c6f441318ee2388a069cdcf149204c40df8e3f07e21c641fa834102f2034c4d483b71892334c3c58e571d81034e0bc80d31d820fd46cf83f10e32334c3c883410d8e1c043d8899114fe26324c8c7d10ee22632069c3f1129e242407c899101a635845214a978e0238b2069c71919aa292c36886770b363b045b1870116ae034a4c8c90911ae278c5098b1a87e31c641fa83110b3e24b41f88cc307421f6c760859b0b12367c7438909046a089c5d088d9077a168a1f8c59f125a0c4436c871907ea26a46248cd30f161624760859b152e1c0439f867b08ae13dc05480a707e231744c843f19c3e174c3b883f10fa931766b28d4314f5316e2fc8eb31bba0efc6f683f898930fd46cf89919ba624220dfca49026206fc6e742a58e32334c3c58990837f0a941fa88d713c6284c760859f0f1a24b40df871919a626463b68e36854b1b1c76041bf9496367c58d8c248263373c5248e3f0262291c0df89a9054a2c044a783231fd6297c759834515220efc10e8217192d0a961918a4711ae278c5098a4315223e2407981031fd63acc62e8344837f04c452383f5037e1fcc76087ab18922e9c4c88a43129e09cc17b86af043e0a92624c60b0eda1b2c3368c3d15ae23045f289730086143c615454b8d5e3b320dfca470a9639e40df454b948e3b7c0dfc94f1d820bdc0bc83f514be10041de8c8b0a96367c4844131948e04c474d859f125a31240df8eb3080226a417b8edf129d31266248edf1d26253a624ca471fd6196c4d48323152232145418e4d005e03cc4c68a8118921dc41de83bf0fa2316c75ec6ef03fa080c31d4e9b82620fd43f98e93129e1eb474d4c499d6600bc7f583f907f60bcc0bd8c4918b53ace1e081bf07f53a6e7608e9b13520a144f4898c9d373b04523859f125a3fac46b89e314262a44541802f01e6263410a8e9b14863e241e08c5d877e317274dc77118e62b846238ce31d853a4e52382f7080238fc0e38dbe992f03cc62d41318f5604c20bfc9e902fe37d2098c69d148e196c0988e4d0f1626343b88c97129e1b8c2c48edc992f0bdc64b8a5e9cf31b3c7604e4d87ea367c48480f91c7f167c4964131948e196c1fa88d714262a444d483470e9a1d44192898d0262292c6cf86f30df6242431d872704920be44238e8282631dc40988e23129e1bbc17b8726972728945c94e378e0a19c4716c7d10f9e1cfc76d81bb143a0b6c3eb83f09c13) (ReplayFast.packedGroup 6 0x285a0c2c231030a287c4398ba712ce2efc4fd8a1111121d3c5074889918e288c2e48889144d2efe4398967153f08ec534c4cb098e131468d8469177e1c920c2c23114d206144fd4a69887219d45ac8a138ae2163c4e341858cee19444b3823b1826231c118835906c20d8c4dd8901030a289c2e38a9f1d1a1fd2264c23b182508c626489fb0462163c5cc8a270b06271c68e876d0ede29a2264c4c90462163c21c867516b2160c4e344c98992285c4c2c6570c7f17e450944c9918e08c431f858f099219bc27680d30b06271c60886ff019e1f544ee44c993f6285c24484870902028404f8097099223343b982310b1e231c2c189c71a3a2772264c63f0cca0a663288967118e132426384c50a72061423484fd0532289a31fc231118e153c2ad8a0f13f6115431f8a17128f251c0c28a27166a26124a3c6650e9d18fe31f860510aa2612118c8c71446287c1188c25141e2e9c26584c50e4a1a7435989470e9e232a14cc41f0531309650b88c71446287c3558d05174f2e0c3308a169707196c43989671422199c4fd4a11847622fa439c489090e1204050809f012e19442f689fb17063414329866119fe181445f8b2d16ce163c2c1822b138e21cc347850f14212e0e32889fb0bda231c5118489090e1204050809f012e1a743558cff169b19ac3028b2c8463231c118876f13bb06145134231943e2e0c4b3854f0a16122424384810142027c04b8aab169a277422b8ba719fe10e42c785830a62271c09381170c0e21cc198823115d61a3c3194ba7918e288c404c4cb098a20224eeca1f169a2e0c4b3854f0a16114c4fd8b99144e277414cc531024e045c2c7858310e6271c19882989733231c0c24b838a1619442f689fb0ee62d862298c9a969b196c333845313f52cde3b785c91a391d3e26484c70e9d2c8e276874694d3283c31fc65f099218fc43d4925898e13144d048c7918e24944b3464d8c1a094432648c7918e29a45054b1188fa11ec259801294d329a44dd8add80560d8c48048c7899213144634a738b921f3a534c92506c2259a168c78705a1292e1fa80d0809b01347964a47892a2e624d1c295134522561f388948a2f029c28b4a438ab2335226fc4e509bd1fd633b8b228fe316446f740458fd201122ecc5d90fe1158e2ec85628b4f17642d345a58bb216923f9c5d90fe517d62ec87f489ef176427b44fb8bb213ea27ac5d909e907d62ec81f48bab17642ea45d38bb2174a069c5f501a507c60f880d283e707cc06941df83be034a0f0c1e101a5078e0f180d28b8b171406945878b0e034a2c2c58501a5160e2c180d28a9f153c06945578aae034a2aac55501a515862b080d28be717cc06944f389e6034a277c4ef01a513b627680d28bd317a406945cb8b96034a2f8c5f101a517be2f780d28b9b173406945c78b8e034a2e4c5c901a517ae2f580d289cf139c069458f8b1e034a2cbc59701a516562ca80d28fc31f8406945938b26034a0f4c1e901a507b60f680d28b33166406945e78bce034a3f6c7ed01a515762ae80d28b23164406947e78fce034a3eec7dd01a51f963f280d283df07bc06947eb8fd6034a2adc55b01a528e637f8b60808b1f6c3f38044945b1b2c5964a1196d226124e9c6dd13d524965088591141616645eb8924938f007400d801310e521fe1ad89848c9b1dcc229864c8ca321fc4dd865106ca2402328c5ed138e282c26284c70ca2199c2348425142e107c0808d9315fd271e4e3869d13a619424e3c6510cce342c06985ed1a0a28b450b88cb128e1acc4e3487f8ca2199c68580d30bda3414668869d05ee251c43f8a0b1196285c516c6ab138f164451148cb846e30f243fc4c7098a11a420f84250c5e285a328cd0b01a6116c2f68a1f0ce2271c51387050fc229cc5168a191376194422a88cb0c961d7c12a8a31016919463f08651147221fc4804a2d8fc21c1456e8b4d0fa9271e50f8d0b01a6061465d89c7137626141af8901005628b24e3c5ed1a16034c0c28671098e13141f889c7142e19942348425145b164450549c78636271c7d185851d19277620f84c7098a11a24e9c6671a092686332842508d1231e2c885dd01a5222626484cb1c49202635587248e9f14e431fc74f142517b650885ed0bf2285c1a0863f143e202433a8889141628b408ec55f023922262f685f9142e18fc50f88090ea22f444ee890090ff00ac50548098bda21fc51386010e9e1d444e98097118e132426384c508ae27ec32f887b141e1dbc4048a0b068a0d1c5e88c6f08da00bc742463f8bda17e430087490ea2132c262865b0c7e26ec395872505ee12242408345068e00bc112884111121e8c361463f8cb621fc51385ed0c021d4426584c7098a1f941b289010c7e26141ee89a1128e1cac1768a69179e24924d0c9d30142231c1a28b5f043a3cb243fc5ed0e9232aa2f6c5ed142e195c50945ed8bda287c32d8a128bdb19dc509865f13f617b43d9818510fe27747a5487f8682240443f89bb1486011243fc6d10fd2268451445ed8cee0d045138a1113ba24045168a0b005621fc2f689ba9423342c06949dd8cee158408e807309da11f422c89dd144e28441b289ba942314ac50549dd89da1f8459b8a1113b9290e0158a2d141526866eb83ad1342374c4924a2d8b1e10e47b1855b16b2116428585931d45284e26384cb0c71)))) (q (q (ReplayFast.packedGroup 6 0x3462444c02f07f20fec179817b111230e41b64d19919e276c1de83bf13121fbc3b887fb1d7a1f42584ca350f1632444b58a83042a24a46ac87f10b42163452f82f713020ef44c486070d961dc431687d10cf21bbc58489fe96e328cc4d28c9112d6321451b8927146a2a0c10f894b1a321e2c7f58b709a3332444b589a514662a0c10f894b190a28dc4938a350f16196c46789db14262dc2685c4cb131107b60f680b49a0b18ac259873c97331b445cc4be78c5a1cfc1738be69733131c1ce87b0880b171c550409f90d6101404f47038ce21e2c5298aa11462171c5cc8a250e0533fe2c28595130133ee11084270c4133561ad898899a312842d24ccd8782353a663c3ef0b9a1f4a65dc5c90a852af61d88abc99571c145364ca58ee6114c1ed4c9b81da05f264bc3050e85324e0f181f3016932461ac89888d332a0434c4095812a374c5fa89290b1a28d204aca33146e30fc04a8a2f1ba62bc46ac4c2592960c8c1a380f91ab22a0c6128a70987f1e545508d5b0b8e0ef454640958646233c4ed86570bf232440ea8347068a100407780fd043637b42908cbd1206214c05f8f3d009a055c61f8094992316142c38a351a6a24a2646c6d71ebd322e33d873e98ff13b423e470389ce13cc05a89810e061b1c39f4c5b89e6034a629c5c71301311636d86c913012c8e33d8b2298531dbc2e487d2984b262434e8215184a249e57889a48a6b14d44934c258f2e355c4948f53203d2efe3cb88dc974f01c41384b998b9a1f345c1ca250e892dfe18083eb0fb206d472d4b71969624a230ac5210c2a0c9c3aa80df068d132e3ba84ca96c31dec63c4b39849e30d258dc5850b2a014a56ecc131d712b6e21c8b5915b3163c2c18e0e8a83142c3b98453193619bc2a04abf865a1dd43b541918dfe0642550c76d192d2a7e3b9850b16c129e62168a6b90c61ea2534cd3900c1289e14186cf0575288e3678fc2943f2a444b54023804612ac03f4a178dde191a50acd930c59025e04b8ad8817b025c05e496f812e25ba4c3c097130d243604b890c9427025c62d4a0f812e2c6a505c0971d05059e04b816680df025c03749fb812e36c20d2c0970349277604b8b388f7b025c3de49d5812e32924e3c0971921066604b81988397025c0e549bb812e37024d0c0971999261604b901a8d53025c3544973812e29e203cc09700f1207604b881c92cf025c7c4494f812e363a072c09701c9251e04b8cfa83b3025c0ec4925812e3772481c09714d5240604b8d1891d3025c75548c7812e3ada444c0971e291ab604b86ac85f7025c17d487f812e391243ac0971b3521ce04b8d7a90df025c6a24861812e34ea41ec0971925209e04b8abe8d7f025c35f47f9812e1fe2401c0971005208e04b8860903f025c43a4809812e209a402c09710451fbe04b881e8147025c05147a9812e21ba3a7c0971009194604b883c8c7f025c62245ff812e17fa2f6c09716e1171604b8aa08aff04041a444c78afe131a265c2571569131e26384cb0f1e1e343af801b003a010c135862a8b0316ac675895a8aff131c265875f04d612e431544c789961e3c3c686dd0036004c00e8a810c2631c42638981007222e41ad8f6c8af70d6c4ad44cb89961e3c3c6857b06b632222bdc75f0dba12e431945799bfa24a45e888ee89971d7c26384cb0f1e1e342bc8c6b12be26fc36e8633083e25f41af8b3f11f115e63af8afd098e2a043c7878d0f2214ac4c089a514661b746428c3c89970d8454084cb098e14ac11844cb89961b743af84c715021e444d28afd06c230f45198c85137d132e540878f0f1a006c00e80131919014e635801b003a004c02944c78f1a1e3c746875f098e1ea431544c78f1a1e3c746875f04d61ea431944c5810a2832244c5790af5121e2bf85810ed5120633b8d2684630d644be418580562c82095c8f1005624fa04bc87f1376025c2f6880912cd025e04b8a170996025c50b81851416131c262812b134227ea095c12b1a1613b2095c8c7025627ec4ee8231118e288c4748b7f144a1a7451887790f4104ae04b8a17030a249450540a18aaa150a04fc5cd0fa9025e04b89fb0ca2259c0c28605046219b411d84bb0c5a2e642e28a27143e1c1450a894f1e0d025e3358489090e1204050809f012e04ac466877308a622c41288d0b0aaa2e6451389730b92150c2888513083627544e3412b830a04ac5054231918e342c11887e513b908c6244809701421204243809f1a1618fc50f823119fe1d3c4fd81851416231c4dd87ef0056240409588cd10e6259c2f6890290e726ec404c18515ba282a3a7cd0b0ca2259c0c28a0b0912121c24080a1013e025c4928cff0c7e287c11d85c48c7f231c3f089dc8b8b199c53442998aa20a62265c231143d0a663b98453159e0f6c21941859a1606145cc8a270fc2287c43989670912121c24080a1013e025c26584c5046233fc5c187251a361a7454f823b15b627ea118c8c71446132c26286ab0cc21c920c2c231030a285c46382990ca62e9c3328657143e27ec27685c50dfe1d1451285cd13b9171650982308a8313b42ad85c508a62b3c2198474853308c4444874f143e08c40c28a17118e283c14c855b0a82251c4fd4299941e061450b863f13f6261414c463f8e9e287c1188185142e13b45cc8a270b9a18fc51288e88e9f231c51181851012) (ReplayFast.packedGroup 6 0xfe40e888750ffa0b1a49ecdab127224f4191834701f2167c48a4dab92ae2bc449e4da78b661642326c6730c99366e3048d1892730d6449c4d7586be23c269bc60b1c212bbe577853c8a2f13c428b41298cf2156c7198c0f0b0604a469b4abb8282153c55d4c7f843e0d22634c67d12e5293606985910ac928f6305869a86db19ec1b64a1b8dba1b2c00d4a05883e3bca1b9c8231b5d0db6039856118fd0b1e163836d0e9a0dca168c32307861e1c46387bf05a207624d7c3250fed26861928b3d0fed25be32d86f318f21d2431d48e38ae2174a02bc71500ad235e2e085ec801b35d4519800d14b216440b3cfe3001a29646ba8a3313de238c0d280f90b3e24ca00fc521179500366ba8a3313de238c0068a4d0f4630343a6877b0f0225541a28a5b135e264c10a83e7003e25bc499400d96660d143d18781135e08540068167140900363be8d9b1aea28cc4f7800d1062243a0b3c74d068e00bc076877b14b61d2c3bc821502ce24cc1fa879d1b3617d46ba8a3313de238c4d081d5121e31a44aa82171b3e20a41fc80d9077a286c51e853b1e6616ac22688d69437154c285876f16aa14c42c58a1b1da531a6634810f1f61367e14f87a693431dec52d8d9b1aea28cc4f788e307f60ef400f895513423f8a0b3cd9b13de238c0e787a308022a2c3c08ac102cd32ee2a7850b0ede32ea6cdcd751466366c2c989329b373f8469a890e83e312b4254846883c307c40f080b49b1f25bc5fc48b58a1e106a3dec8b50f7935d60158fe294cf00ac28c8a67098e377a6b8ca83199a085c3ff8c3310fd356e28c852a9a930a541db4ce783e213bc0694c3385ea0bbc3a7496f92de1e9a00fc2b7073e3bb400f808b0b3a162c673828505720e2c0b48300821f1e5c1cf810f1a9228741f483eb03ca30ca6acc4f31419353e3f68e6a9a8b143c57c4cd182e20e2a667c36513952b9647b88ef1c0e333a33fc67f0f410e966ba8b9f073711742ee4391874a0e441cd43a5874a2662562c97519ca2ff24c6c23d131912be25785de9453181431648fd8fd228a2449cac511e513161b0836311f112be06285dc888f16cc79e43d39c5216421bfc0451f910c4e66880451ead0c0e57286a5068a37646b88096856b139c22342ab867a37dc0b780b483130adc0c4849709420a147ae8893011608d4181418987260aac1e98189097e383c15a88fd098a065a15ac2ab07a60fd40ca84ae83130e4c0c48313141a0c346a2418983120f444cb418985560e4c1c582b503110aae0b6837f1c1d06261c982ab0312353a1bfc2b702d60dfc4494d4f87ea12ba6a2c2b7170a0b0c15d808b050a224c7dc8e0e85532a0415487b08a931da41998548893312640228bb08933356c54087b1076a25646ac89791ab6353c22d859f0b42351451b849914a235ee3038d778cee3d226adc6c71a89356654083b31cae35126a7ca091a8a1b1c5408ba312f21ec41d189b306460ed44ac859f146e351424c8a510cea2a746094d458b1a3c8224cca671b66351424c89b29a8b1b1c3678a5b0a96256269dc0450fe534e6290834c9a4f03e45dd496f8d6e1a943558da31bb625ba68dc35f122512be15b89cd0726065c25789791a4e383c2ce85a11a35349e2c6858b1a3729740688a369a3319e45744cd19eae1fcc2c84cab892e334264bc6b90f4d2d162c989368e3711342fc84251f3630045dc863917862d0423481a705aa2d1438d8b0e987f1aec3538c3e991b19942128d288a3719c412b8a56820b147429285010a06041428d8c3f843225ca61cc8231e69287e0198031069922d663790368e0731bc6d187a3180a1e9c599877d095a0d14486896e812b32444d280950e0622d451b8df10e0628cc648896b119e276c65e8a8316be085450f8dd3077e3094517806f1ab229c434e8c3c984b14844a38d770e9d287e648896b16be2a0c46789db06de1e041fc83fb1742297c6ac82f3128e1484517436f86460dbc1fc83fb15062a445af82c703fe251c01787fe916b28cc4d2896b0646233c4ed83c314be22d450f4703992225ac46789db0e06346c648896b119e276c4c4835f120a30fc037894b188a32aa381c703184a28dc4c4876d07ea2d4c1af875f120a38dc61f8c450bf930967938703992225ac3818a370fe216542c28cff0ce2374c646860b1472377c2768f48961328943a148898fa213cc3eb44b38cbe113431c42798e0234742e68c96812b2c244448c9112d6269419188cf13b612cc51785f9068e2a0c6d9802f0436252c04a89ff184a30e413c8a36987332444b584b3145e195c5418323068e2bc4648896b197a03bc0178a350f161fc471481d51a320fea612c929192225ac4d28323119e276c41480df0eaa1de43c08b4b146902565178df10cf632444b589a51b66252c1888719012a31143a38b2309aa2dc60ea85e4896732444b588cf13b62dc42598df11872252c36a8b23184a346e4638a36987332444b588cf13b601ba259cb7113fe197c6f88c9112d60c8c1a389ff0cee1c6446789db00de252c04a86d50fea34c439f841f09aa12cc2378981029e1c042668a3696e30c444a58c9112d6233c4ed806f1be12c2658489a49427195c5094b09992225ac54890231bf92226648896b134a0c8c46789db1466196c1a38c85150628dc0178927146a1e2c5b88a2f161203cc75988891fd6)) (q (ReplayFast.packedGroup 6 0x38c54582a305de038c0e786650542109c211840f0cc617e410282071e2606a40d185e308ba31dc31c80df17d61a9c411888f1b9d037e10c829d049201340be884501ba037c3418822840b19942fc85e50b620812103c5f90cca14dc150840f05460bbc17a874f108e0ff42118207104d0ff62fc86650a6e0a8c17a82ef1012221407181cf054231dc5dc863b08ba1be42f187b90b850a8e5d580e2852f0d7c479420588ba18e2071c66501c60bbc2fc8ddc81c70a842fc86650a6e081431c845d01c616b42f242078d4e2fac10c824881c7199415085f9040a18e422e853701c6211c2f281c503ae1d3a071c6650bf214dc150840f084a108c07182050c721174151863b040e1d541fe88230d4e1a241598beb052e36d466e8dee85470a8c41187830bca17740e288e916d50ff62b485dc840f081c12442a38ad6177213dc5af1ad1081633186650542103c2118507084e10942fc853707fa123437c81c503ae07542d68b0f10e621342d787850f7e0fdc1e18205043e37ba102c27b054608141cd8c768df3198c1fd85b18cca38a424685f90a6e16c458787b90bbd16c62d885de8b5b07140eb87ee87fb198c33282a1081e108c2fc853707fa1a9c33186650bf214dc150840f08460ff40718beb04321be40e285ad0bbd1be671485370df220243a78885108e170c2ee845d049916b60d483fa87fb208c1fe888f05ea1bf478988268a0f0a5430986b915e63ddc6918c3881c719945dc85f9089a18e416a8bdf0542109c211840f0a6e038c17a80a303fa2fac353881f0b5a23a42ef40a3889a18e416a8537049a013442485070146142629e81a710f5038e3328bb90bf2113431c82d517be0a842138423081e14dc33183fd0d4e2fac10c804d0a0e1a0c071853c87fb208c40f888f11d21bf41fe8e29129d0a862fc86650a6e188430e821f0442086414f86b90d4e1aec1508dbf039e07546f488230ff6142428e8def9fa623d47c08f790b3e26526f4c1d7038a14dc3f78ddd9b820fe2281c51d0a0614044b94dc185ae3e526dfc5f90cca1874310829f080136e61698248987f093477f881110910a8635c89f30542341c48f859f13b50a863328e290d4e17e429b8663039e17942ef82a10822103c7ce8c770c420b5414f83fd03521ee458742a18d761a9c2fc86650a6e36dc22e862104420a840c181870ada036c61f4db78bf214dc63b863905aa31d437e8b0f111e16c44114db18d761a9c33284251a0e04126d7c7710ede262a6d6ca310eda1c1439f886b1c5907b6518876d0e0a19c471b83070e7d077e0ef81ec856b13b415a4dab9db213da6bac23112bd35061ad8982991708ac6cd4c6986c208c2633c59f19aa26fa62cc4c70b421ec42c6900898a31e4426389aa88bf040422f47998f320cec6d64b37843631a221dc43b024e14c258cc57d036a174a50bc71915a6322a49dc6ab0cc2365a073c0e712751a163f08b368d071a143414959885a00c4014815892af00ac6ef49558e161f624a8c725059a0bea313c60906761daa312c69d0c4e189450b8724929b16ac43d494b8e0a1f624a2ca6b085d25063be893f8efe1ea2453c727114e1c92073c35b01cd24e62638d4286e30dc423f49158ce21d12478c7ed1645232639387250596229e06382fa912b0cdc71d488d8ebe2d4a0a8c7e30f260542430c0451e191ff62fc863b1bda0b4c1fc45eb848e316412b412b87da1bf2073c9390bd6255c1af812b12961ff449f88f101ce2544446859f1282245407c81c71bb62e841a3834d02a605642e08401064a088c65780bf10c1223644682f3059625545d080451e1a2452446c401038e07543f845eb81ce25441af88f112722504453898687db0b5c16683f8849b18e4126863c858b1fec31c863d108a093616a824881cf039c1af812b129623c449c893f1282229c50789150b3e2fd44ab40e786be04ac4a588f10ffa0cd449c8341127e25643b883e70f2e225412680e7047a12742878ec307da351c14782e31d7e02c45b781310282238c2f540e78ffa0d7c095894b12b22254126879707ce1dc4478833512720d044648b691d860b141f68d47051e3afc096814101ce25341c4888d05c6394a446c53b0a7e1d4c2268347128a03e433c84391fee2c621f6c00f070e0e3c4db816b18ce166c1dd42c5912a255449c87fd12b21e5c1af812b12962da432d8df50bee1dc419a8ec3049a0f9c4788941111a008422282c516de04c41f6828f071e06d410480b51353048c76a43ed81620fb40a38eef0b92004c2cd85f4858b1bbc389863b058a24f65af804d064a36da464c7fd06be04ac4a58959112a093419a876509fa143c2858d19111a25344a28455088a2fec319844d10f616ac29e8b6f025a0fb4628424d80321824115824f1a8237d468c824d1d7e142c22a814717f606e43898b6e912b25641af812b12961ff433b88950c1208ac6fa850d15b922561af812b12961ff419a89590ee2387c44a859b0b12319a44ac35f11e224fc49c87fd0256252c4ac877107ce232424e8797066a0d0449e87e11c4622545b9816b1d4124f649f895706be23c454681d513521002464c6770e3208f453e8445122a18d469a88c881770d146ec8d99064a0c9c50f80ba8ffb1ff44a5835f02551ff649e8d748f130efc49242c7997a0c8c1a380ef01fa2e841b7878907f6) (q (ReplayFast.packedGroup 6 0xbcc3a74035855e0d6447983230daa244c3c5839b113e23ec0e7803508020fec1a383bd05960f0408180f3150635c40a1890f0fb61f442c4859b0e023ba20a1c0e70736073c36a89130f16227c47d82f9124a242c3fb8b010c0207f431d86ef0e421f642d585e0806b1b54489878b006a243c32d86670cc2095c47f890b117e35145b440358ca61b54489878b0fb6050c48580350cae23fc5298a3117261f5a0a1c6d512261f6c3c583f50da2050a1cdcb21073512c65ef84c507350ede3ee87eb12262f7c47c439b91e616642c8831791de2f5c48241519d661e22032c7e7113e1ecc3c580650b2a16440a889050d8e1a145b18dad120e13b42f488ff1a3a1d647a4865f0e36242a13cc4e71611019633d88ff02a21c043c587e711ea1dc413c80650fa10c1620082ed0c0509be3cb8389169205c44db8713016a020c79441b18cae037c10f80ba83330cd41f3879704c20c0472d81b11d7d05462c28c5482872a5c6e5406587ba0f9c01a890b00ca24443c586d10f620d6447b88f3076e0c8c6188f8b0689019638c83e711ee0f7447c87d7016e0ef444f835911e60c8c0cc4035806a0f9c13788f6806b01944888035111a054447c80df01ce1b643c587710fa61f442d586ef175e113448385d1062e050c55c88ee84df01944888035111a054447c80df01ce1b6444f88fb0fae02dc18b814311de284c7e34143876a167c04282c3120a0854641406580ca0f9c0fa4065806a2234032869d0d72039c0a181f595e223da0a1c0350ee2223432f85f90f2e0cd471187d30dde1c24380863b175e091c2268355120e050c25885cf060a3ba427588d301120d6c137826b01aa355c0fa40658ee2197c2fc861d14e223dc3cb8e230fa61bbc2d5839b175d00d63b8888d00ca244455e86210f2e00d255ec06512220f9c01ac8f70f021e8434e80351f8d18863e88c290dde2c1c483403580ca244444f88fb181a039c6c788ef15e223dc3cb839f07ce0cd47768bbf056e3d044f48d5709e600d44684065911a17e432f87710f66227c47d878b02a223e462b8591120a109438d8abd120e23cc2e48c291a42188471c87cf077a086c377863b00ca013262bc6c70dae16147744b07889a2eba55ecabd01ce16142ca80e31dd21a1448341518ee20f740a88b0717e23ba2583c6d70b3616844778b2711e637f43c584b50dae39f46eb83ab11ee039c191831b0e8e19dc63f890a911b22345834b358da63412583c771029a23dc58389110f022a540f64b0788b62c1c22a8b3498ab16547744b078e0a33d462a86c7160d31563c581ec960f1b5c77447ad8fc2172455047118d3a1acc31982418482039a36ac8fb113e1b5447b82d11f311b565fa891117be380c3d983f5164223cc69d859f11de2a2c1de88f5066a2c1c3d6890b0daa1c42583c7910f622c1c6e54c398d8e1b5c0294bdf97be2e6a168cf1905a12f7e2c88e028e23380c26387110c0a19b45b388f516d21dd412b8bfb16d7142c28788b508aa2be46cd471196d6380c3d9890f0e221b2c5ab859f11fe147c4774b6b97361ecc1fa87f31c062dac7188dca96d7380c157890f02f22dac4798b0f1e323f3c0734b6b873a23dc64284cb11e91eb65b589128c071eb43014b6b839e227c47d84011e260fec1e283c311ee0e741d088f301ce0bd449246d5839e1b4433b8b2111e601142ddc40105da3ce43a3456d8daa039a255c9f90ed506060e48159030e06042ef85e50172008c255856d0b752c3e568800d12e92b4617b8969175623ba52dc9cd14b625a448942658502099461a42cd8e5a0b3439249459b461e8c3d38c0518ae1df42568031128920862768820852f25ac0158296955719dc7ad43d587aa3342236c46d1b8611a21c9c3150726102a549c58703ed29ae5228f6517c129063c68e568e3f39043b4850f0a1a12fc38f49a7803a004c00d841891d32a4c07348898c1a1072442c907005628aa43cc4c715a121de11b80e690e711344e041f790e616540fb487399e61664631484f8d661c9a426c84f0e4916d62da8f428d530fe417a88091b461aa43d3484988b20db2410c1e101a520764b8866512c9206e73284af0fdd203662a80e68f7f11346968f9a8df300ac4794689862a039a13cc701111209e2341c6c71e35198e1c980e684f31b2413c45c39c6a245a2ddc81b103d16e676f80e68b630fa41c342db85b61f422b5c56b0a5626222b5ca37173e290216fcb73051a0b7c32445698756039a29fc35b123114264a984d08a0f374c78b450581f23582213ca2f149e167c4974133881e29ac21840e38bf2038c2fc86650c4211343328b411772113433285f90c720b5410c80df02661abc30e4133889a17e433285370c7218742348f830d7621bc284881c814717e433281330442086414f861d0bf219945dc840f014504ce2b48507084e108c20782ef05ee11342fc86650a6e18e45f5846d0d4e15ac02f81330b7204ac587888f0b760812099c44d10f614fc2828133104d15ae3538423081e203440782051a7a141443d45698bf21994310450781be0bdc21184e310ee208443c840f05de11342fc86650a6e18e45f5881d0d4e081437e85bb0f0a0f1c3df448d992225aa22ec5f90a6e1464295871a87fb0a5c4ad42a38a9e2aaa150c00d134e264a103cfdd12fd081635386bb1045038e3328cfa81bf) (ReplayFast.packedGroup 6 0x15064fb88eb16be1484429821f08020fec16582fd017e33ec0ac44338a3227dc475845b15b6294433d84330a66150432b85f916be02ec10d82230ff6219c422844f049910ce2c18ad915b629442ad84ed13ee23ac38c84590cae17e423e847500b2107c2198ae70cfa086c111821f16be056456587ff0ff61b24188889710a62114478812b01862732682c7750a352b6656d8a5115b233ec1a6821f0db61b247074cfb81f22d1256cc4ed15b21bfc39e87410fda0bb420089cc95b719d456d4cf5911a0e7c72f860e98370fd40558c1b19d12b363d18e551281278670d833d13c205cc769403f8ada20343158e49007e2b32656c35f1315090e12188a89863183c7a485cf1ac525d62c4859b0c1d258e488802b14690dc61b880d4912323fc01589fe8ffb40e444f40c38cae17e41fc83fb1bda030c6ea412b9b9e36e431d40dd8cae37ac2fc8537181a2fac573834d068a1adc2078a1f064a03744f889dd1b1e2244414812b0ffa24f431d460f803a32b209bc39f186225d409b8b8d070e05a44b142838c1e0a0c34d4cd18b0a31aa661c2410dbe18ca660c97d131232de01588f499671b3c6654cad8036004c63fc49d11a12aae3678f3a8f7f17e43df49539a7e21fa15cc78d12a5039e15c80e6862b0c540734317862e039a137c26f01cd06660cc80e684cb099407343939556039a16fc39301cd0a5614a82de98ef3f2c07341298252039a284c50901cd063e0c780e696ff2dfc07340b38166039a0c4c18901cd288e51180e6988b3114073410f821e039a513ca2701cd31ce77580e685530aa407343138626039a1bfc37f01cd315e7e480e6977f2efc07345fd852a17f2160c2c101cd1c5e38b80e691b3236407344818902039a0d9c1b301cd1a0634080e68f6f0a543db43018602039a09bc13701cd232e46580e696cb2d94073462f8c5e039a031c06301cd2dd65ba80e687e70fcc0734b5196a2039a4a9c95301cd25264a480e6802b00540734a6d94da039a056c0ad01cd315676b80e691c30a544704b17852a2c5a618ce5101cd30be74c80e6985b0a5468a46f78dee039a607cd3101cd119614a846497ff34cc0734be39f9a039a016c02d01cd2f7e73080e697bb33040734bd598e6039a0d6c1ad01cd2f1666180e6977b32dc0734ba9981e039a3fac7f501cd2d2e5a580e694c329840734b99978a039a5c9ce4301cd2e3673380e6891f0a542474b859eae039a580cb0101cd2e067b880e696e73a1c0734b1d9702039a4d1c9a301cd2c2e58580e6960738cc0734af595ea039a15bc2b701cd2bee75680e6957b2ea40734a979c9e039a547cbff01cd21c643880e693db0a544f64a739b9a039a529cdd101cd28c614a8d469427352c07349219242039a2d1c5a301cd258e4b180e693d32f740734975985a039a496cbe301cd237661780e691a70a545b945a98b52039a446cb8d01cd221e5c280e690ff2f54073487d963a039a43ccb0301cd214657d80e6906f23740734085810a039a041c08301cd09fe13f80e6855b0ab407342b18562039a142c28501cd0a0e14180e68dd30a5437446cf8d9e039a366c6cd01cd1bae14a86ea8117022c07342818502039a1dac3b501cd0c3618680e6851f0a54147428d852a0a32148c295052120d654780e6857b0af407342bf857e039a047c08f01cd022604480e68dc31b8407346e38dc6039a15dc2bb01cd0b0e16180e687730a541dc46c98d92039a36dc6db01cd1b6636c80e68dbf1b7c07343a18742039a1ccc39901cd08d611a80e6844f089c073423f847e039a121c24301cd0c3e18780e686230c4407342338466039a1d4c3a901cd0e7e1cf80e6875f0ebc07343bb852a0eea412c76f14e50a8615088509037109460248138ca21e9a3ccc4f901a51e2635e8f6b128108b611680e68f0b0ba438946f78c1e20da2d7c101177a2f2401388128a0325d400689c883b307640d483728923059c4ba448590f2039a15cc4c71df109f613e80e6823b19e408e417b8572039a034c7731486114c03986730c9a01a457141638a0216bc3c284850f761bdc6598cad1036327c28e8d5f095e177c3a78825106a00c40bd80db0ffe12440b146c38ff2221c36147838f06343a38dc411082a18f234cc4ed0cea1d1a342c7651ace24b2310c6070fce2a04380869b17321a646c8828d1b120b643ea85e91ce110de21b8fae8c07202443e45e1866239b22e8c75706310ec63b8803487571dd401a41058cca10940828db11a3d0c6601a88f4862b1b8c1d587e9062a063a18bc9531b9508de36a88f8831b0ec4073403586321b54489835911e600d447b83e7062e243c0c6890b0cc2227407383a10b52372c485866111e6227407386d512260f9c3c583a117fe24145eb88ef165e3bb47a088d10dc63cba0c6c03511ee0cd436a891307ce1e2c11b88ef0b3e0e8c5978eed1d5224144f4818d18620a243cc8ec3016a234427e851d083e3b5211bc317121e00d447b835911e60e6c5eb81cf120a100417682f701ce08dc7438dca862f1b54489803511ee0f9c1ac88f30f161f6c3e887011862372c18b40f5842a2e9a01ac35911e60c8c36a89130f160e6c44f88fb006a24145eb834711de03d40848d711506039c10a83b5035a243c6c28143101e148402f890b160230c432d8c0f1d8e19e420f8bc111fd050e6c28ccd10fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bdc3b541d184b2246413a8917018a21dc48e8b451252006448f824f12360c4c0e886a106be23bc418812916be1a845a28929123e228c491845719762fb449580fd0f462ccc3d387490efe0d143588d0d03fa25ca189c0c5168a24a449b83131a29093e48c8275122e031400c891d168a24a448f88a315222a0c28d802f126e0dcc21c824e86e703145a2892906e6181c5788eba86e721dc62a86331d1e24d2127c877168a24a421f844519c60dcc28688b518c6093c37b4373968a24a42228ce308ae248c3b88613123e228c7618e8d0f2a22543b5889b0bee035c1b94259923209d448b80c510ee24745a289290c26006448f88a312662e642b68677182a1fd44918457072618b474684450bee1d94304841d01ae096448d8a911506146c017893706e71fdc0fe8d0d1d6a24aa12cc933168a24a41bf89e1126a04b40a0892b1e3e2bba0fdc22502e7001c085416f867a0e1c1c4827d02e605bc05a85a30602022416141d190ee2d1449489350dbe2b8458e8eba818b24640628359122d051e1b9853c818b03144998b451252051c0e8825903f63aea12cc91d0032247c4518db51b461e8c59987a70e920d1435e829f10460fe42008dc10b5907ee33b8b451252006424b84a10c0e30545ac85a7145a0854293892315060d1448d83210ea6246455b8df50eee24dc49585b310f507460a3891d168a24a400c891f1146197c491811d11de07065af81d507f610040d280fd15b1051e1a08b45018a24cc3f883bb123a247c45181fb028e0fe41de8259154e07444a3883d077e0702157caa70e9d07ee1a08b45018a24cc3f883bb123a247c45183fb080207ec6198aa704b32ec447741fb877a0f041e381c19236246449b87e10ee223820a3c91d168a1fc449a891f11460fdc48c8147038224020a3c2ef0d5103165a28c07126a1fc448e8bb115a1006648e8b451252247c4518275122e00640a381fb042a087410b821f125e30f43368605117e1a745b389231136035c3ff825905ee297c33384010e5a1c9c0ce80c505ae1d3a12cc275122e051c48e801903f6087c4978605168a24a43368b671136085461e893319c22b7449a83bb15e227b448d41fb922e09645a28929123e228c5418345069a246c1908325064e24645fc893503f624bc2a58933008a053449b85911e760bfc5e38829004222d20fdc9171506246c5fc89350f220d14193832506420d3412c8b451252247c4518d43116a00842228829148a052c5878590828f09d448b81471506246c5a2892903f624d467d828b0fe23cec38b87f283f709d448b814717f105c63c58170828f08540fd8767055e24d40a38919125e2fd479b893716a624ca157c1fb0ec6247413a8917123e228c580892f12320cd448d851b126e05c449982af02861484163cb5f12010abe5a287f085172d1455585b883f7246410a891d04ea245c48f88a303f624cc02b892f06be23bc145891b1a1e24dc5a9875f02e22bc449a428b923e228c499835f11de2d144948cfb130e24d20fdc215123a09d448b8147125e09645a28929123e228c79b893503f6246c1af82af16be32f44fe8c2484b31dd448c41fb968a24a449a89a3178e13420a3c019168a24a4302866d11962c045d48b6716061a7449a8c63116a07e43d08a71126e1de448d876d0955015e2b68a548033247413a891704b224cc00c891b15062a4401781fb123e228c48c835f11de32f439d82c7077e21d200cc91d04ea096402b89370eda24cc1288019168a24a45a8833b028e142c5f98c071269051e48e827514be0ef448c87971d7e0d7c702814715a20e245f387dd0775015e49982510c1a006448b8b451252247c45187b30a36246c5a8833b14be38641de8935123236ec3c8877516f235f4143828b00ad146e68782d084b319c44e1893712321dd428d82590dde30ac5a289291a3a1dec75d4d1d968a24a43dd8da71a2930ae48e8275122e246430688550eea270c49b8011168a24a448f88a312560d7c28588ef1a1e246c6158d1597ea24d2687c78707860dba67dc79d12923aea66dc1d511dd16fe08f8117024e12742df4c498a163122521c67300e619345218ae282e3011436c81ec80c705c44db830100c602d2655c7d90fa61c4c65587dc998f0c445914be78ee2331a5d8c35f12310dce0d38372968b246429f891d005624061af88ee91fb19dc47e4897840624043fb45af8db206343d8878d0f1e2a041b080530622063a0c4c1890b5e075444b45af83122e3c2d789cc95b70d6c4e649b38456094413845af8056071c5a28a368933049c639876715790b7e1998117157906265d8849914ba34d449b8b5f05be273475889f711d615040c48af113650b7e16f849914ba2d7c38c85af146e27dc47583f508022a344c381a50bb20bb452880fd0cee2b645cc87f510ee303c2b6843f17ce033427b4ad99ed62f2a24cc2df13ee23ac24c893701f22e3c565c1a5139915063d387890f450b7e16f8a370056225a219c70704aa2ad21e8c4e719b50b7e44b82df13ee23ac200806f05ea0bbc1fd83d111d617b21e8ccfb0b810b7e2198a0911d61c6416f89cd08022b2c1fd42df8a8229442b687ed0d12164c49b80f915220d344d98997042a0f4416f8c930cc609f415d4acb99f6219e16581590b82017448145418e32219c2a08897971e2732433ccfb0699) (ReplayFast.packedGroup 6 0x8543168a2f149e279c3de42738a563c9a0cfc33507ea02040528119033e162c3b1875d03d21f4c3ec85f50e02167400940818512164c08c80a504e607a40408335065e02741fa81e512b60c842b8859d00260b943b487630ece2d54222823d0aa618cc58c86c50bea392a144c335065e0794040895b06420a22153c8af0f790a26457897f132a24344c4427381020cd40cfcf550251020604e87630ece052c1d1858d0b42004c04086c70b3e1ec43ed81291bbe19dc5f24081813a0e8c0a582a1010204a40cf812907ea16642cf87f318b2377a040c119014a0a842c683a30b42004c3b1876703d209b43e282890102065c3d583810d3502061d18119014a07a404e81e5066a16342d08013065e0c8403b803b007a020476380b502d20e2c13982f705ca25c435782a685cb2a6c4c742898746046405281e90b1a1684009826d0f8a1d8c3b382890f561a6a04ec365013909b63b18c4d0f6107a650e837706fa38820f2c39f01160464052819707023c8c180823502f502966b5883d03ca0cd4052898f066a265419a832f03cf30344ad41bd8e0e09b2052c1e7066a0cbc0f2895b037a07a405281db976a0a82052c1db066a019c11e8d6b0eba10cc512867704e2228417280a483d326d445b89cb03d21c6433b8a7d0e0626fa0f4cc0b13950236046844283cb3bd46b586f703d20794136c75d0ece0954338864883cb07940f48d6b05121d8c3b386f70d361d7412a8ab510e907966b582890ec61d9c37b869b0d8e1b3c36581e903ca079c197875d02960a8412a86490b3e09b40948ddf12be152c4e2426d943a09b417541e99ad60a243b187670dee1a6c34e8335029607a436586cf0e2e3f420f4cd6b051207944148129143a07a43ae86f70e1a1d8c3b3869b03ce0cbc19a876490eb1b9c41ec39f011608d45ef47658d3a12843b285f4905335ac14487630ece1bdc34d869d0942079c197814b105220f443a8f071bbe212a43ac83d0d3a212c6308ddf146a28cc60386cc909707e44e5483d8d961b3c3638ddf138a257c32a89c8905312840ed81e90f6617546b582890ec61d9c37b869b065e0cd43b4875d1ace115c752869d094237e43b2c6c91e0e256c38bce9d131d1bde6b5828905d202920c9c97d131200e44c940a583260292092c12500311ac628585511c8110de23a847d086e3802354cdb11919101620281288d0f1aa409443bb8ab201cc33d8acf0ee6114c1dd868716211aa6309851912ae302234ccb5b01690d2e35c821f069518962ca858519de39cc3d845af83d2006208dc11b00310ea61d480188a7f074c6e28bc88a1f074c6e28158887b10f45ae41bf887206fc088850f1aa514a62ac83bb8ee6290a133c2670d310aa61a28b3d042a085c678850283131e9c35587028253265c68d8b8f139a0aa452e81290312075454682a10e761004165885a8553265c1ad83bb171204a448989cd005628dc0c48ba312f2296c69d859f055200641d0850687772e244898129132e2e8c4bc89f711d60eec00c80f906b62b2a1ddcba312f2265c5c48913031204a41ad8a5b077512ae5fd866d04ae18143ba8b6916ce2daa094cb89122604a44cb84ab15b5134607c8dd317422ac42e082cb0bd912ae0158591146d04a65d1897913ee23ac52e8b8912260624150812914122d7c35084ab14a20f2449d8b6d0a42108c49f44ab974625e452e8b8912262d7c4fb88eb0c2612ac51b87bd17a226845bb44ab89022e244898a5d174634d44bc41299712244c0c482a114ba265c2688adb0032244c2558a51174625e40158a370a4e301c0944527842a39fa268cb8912262e3c4e6802b0b2628da255cba312f227dc47589868903164c00c43f381f200621ddc3b5090a34ec2cc43738b3200621a9cbc10fd507be0f780188627315c2d742c780163722145c1f318b509d654187810f42185456642618cf6384a127c41f18f6189200cc53f003107463f288dc81bb0cc471d40c596be237c2a04019968a0314497824f126e037457989350fe2031449780dd11462d1448e801903620742127c0dd018a24bc00c891d168a24a44518261192e24d43c5824f0d3a1abc4998ebb0fb61c043d8826511de06c47c0426583aa0c12127c0dd018a24bc127801884c30374062892f168a325c3f88934849f3a740e8c275122d05fe51382610ded037613a817f0f4e245c0bf8da3018a24bc48e8deb003217e432b891f0d561adc40f882317ea212c42b888f01ba030c10d812a82ff2d1449489350b22245c48c8b45125224d4062801903a20e844d1828b02fe34ea0e8c91d122e07444998919018a24bc48f88a312362a445418143005e086c16387fe83a324645a28929126a247448f88a306fe011448d851b126e16443b88ebb070a0ef41af8cdb07f5031606281d101da093c34e86df126a0994233891684cb031412786df126a2d1449486e10d9a318c286869d03a224742df8a7112361e6c1cc8627151e0d4c48c424f92320744062891d168a24a400c824f126e0dcc1898917048216fc196862d04ca246c6428481126509961208264862724dc48e891f1146146c189891a86e70744076891d168a0dcc494424f83a203b4062891d168a24a412783738c0e18242df891704b32fb475d424f81da2d144948c73049e245c548891b0a5237d2127c771048216fc19683f310e2)) (q (ReplayFast.packedGroup 6 0xdba244c301171901a62af806888bf0d94485445d81f204046338018888736ac39e4433839e00621f2c76306a10e0e30184e086fb1b3463943798282142c243848901d614b42a340ff81fe20ec52c4377952a2952184c58d00310296052801885d70cd47ff42e58ef634aa16ec58b0031096e12d864885b70a941a342d984fa324c05642ad8c023cc2152c0f9090109ce4b189ca84db1c1c39f426781f603e44b541f79bca257a04fc09f12ae257c22f89b880cb0d6466040518b0a01440948065187216440fb425184a2084a0fbc06500a204a458d87e704ce1e343d8867100ca09cc02881290fce099c13682a50dfe292439f82d9055a07dc1ce828d18320e0c145c77308a909ce133806500a204a436886050cd216542c88b1b04da3d22133c051025201943f382730da2164458d828b04ce3052139c59105b61f9c13984ed00a204a403287191922255c67682dd00a204a43f38c9112ae027c2fc86570f1a1ec466c82e50f8227042aa87e709da19ec39e86ef086e112c31c42e5873621243f3856116460c2451285cb10410b6e028812900ca164404f859900320b6c17286c70fce331c13942e584e613b4028812900ca1f9c02986d705bb19ec16e42db83ee26fc4b585051bbd07de094809f12ae07dc4af427380a204a40328b1b00a204a43f386c70f1a164404f82a512ae26e416d895f0f62336413980fb09890b6e21285990032041c29242a5937e32444b588cf13b6377c50787f083ef04a4343821f16ee12c204fc9c512ae28ba032c591054a0fc404f82a507e20c6c03286530fce07dc3a38be109ce3b943328dfa854b0c6c03286530fce1c6432f865701fe07dc3a38a0309ce0a2c6fd406580a204a43f380650d8e1e342c8859900320a941cb8365096207dc14585070b221f9c0fb8a77091a2594717897084db1f9c13642a58fce2902145c6c7092e35ea136c4ed0cde28e20fbc31b164507b62fd86a70c3d07462c88cfe80cb0d842ca8c6d00ca01440948365096207441cb83ad18ca374c00c41d18fce0c6c5918dfb0f3a23f40fb859119fe38bc77240e390aa3222032c065013f396436b8013003a006c20c841d10a9019636b871918e21b6434e8b4f043e07b2028c0e30dae014404f81d100ca16142c88cff0f3a07dc69381ed86c231b20e8c36500a1038e028836500ca09b43f3805101c6324c2c28b270f16164404f879d0b2a07dc67f8c6d015e0c6c59181ed1dca37ec6418dd3043e0744005426d80a2027c27385e90b0a26b464441e58f3a16140fb8cff05ca0792071c30b07c901462ca80e3054a027c2c2826d18d6183c00d801d0026105c20c828b0b9a17a43f3878b01c60bac16d80511bf616444c085c91d2e13fc4a642db8e120b6c3a142eb851617a407185cd0fce1f24584428b813e1614145877119110a2e3c587e71542027c2c280e30b222604009801d0036106420e8417083631ac307826d0f9e150c38481e5104207846fd80d30cbe1efc39c862b1dc9038e04f80e305160bac36c86d70d3a027c1bb821f06f20df400e8013003637ec4418bc311510df62c4848d00562f0c554839a86f3027c2c2801d0026006c307841906d90dde145869d17d60bae36b86d1013e1614772428b8dae027c3c587e71542171c00e80130036107420c8c5e84db179c3c5826d0fce1f4c3b8809f0b0a1654644426d813e09b4071428986b2257a136c26d0f161f9c550809f0e320a2428c802b073615842ab8aa90b0a16540f2801d0026006c32f841d051629ec3b887bf1dca03fc6bb42e5982e31b2145c3e719110a2604f82890aba33fa144c09f0fce25d465f82a884db1f9c50e826d0b220aa2136c78b0fce2a8404f879d0e321464136802b073615842ab8aa90b0a16540fb81e5003a004c00d865f182e107445e845d1dca03fc11d8cf884db1f5c4be40e38b2a334204fc78b0fce1c04363859104da1ec407185f316c61d0c04f82890cf62aa40f4c8911371038e38087e704da1f54071828b1431038e3f386c70e021e2c13687cf0b3200643ea87b10eb21a6c1bc8e470ee2164407080d309da0aa40f482e5155225f40718c1712b5038e380878b0fce09b43e7877103d21b1c3d88aa10b221ecc1898621131e109407142e58e021f9c3c5859104da1f3c3b88cc0855302544df426d8e0209b2144c78b0fce1b1c3a1845b104a1f3c3ea87b10eb2033c04f869b149a0de4156859906c63522139cb95138907a613981e884f322144e042738b8e17343f3878b104a09b474b86d704f109b636387e70b9a17a458441e98fce1e2c6d787ce83cb16142ca8e96833f227c47d87bd1221020619e833b0102027619a88c48103020404e411992be3a2c4e540a582f22a4a040c19f0b0e165c0098335065e0794136895b0102029408c87630eba3d5409481e912aa1f4c3ec87e10dde003417b865b109e2652136c599033f067c2cf819f0b1a0e8c2d0801307ea0cbc19a814b04da04a46ef8e311a76256a136c32f014a067c2c6811907461684009867d0102079419a87630eba0c843b381e904da25543ec87db0dde1a2c24882f70cb63e746ae87270e561ad426d827312e226344b2427389b60d14457821505ca0aa425e89fe833f0fd404081e5014a046419783350ec61d744ad819f04e604a40f487d30fb217d439b873106421d9c4578a9b068a) (ReplayFast.packedGroup 6 0x2dd45df8eed130222a4370808d0196221a01bc095006e19ac302804302521db44c6823d056226040a68c1905c622a2158c095008604a43858d0a847b025401b80430252274c4f586e10bfa37c20a6c04302521db404a80370c0a26340a6823d13f215cc3b5423d808604a43b68095047a2c1438580370c0a263433588ed05c62be44548c3d0c6211c44d989891bfe30d414882b085c7053404a8605008604a43b685150ed60ce44c4423d84ae262201bc989012a19b411e89ff0c0a010c09483f516a6132c12b8bfb06be0a84377870b08aa199c01b87b7061e297c39387dd0b2a0ef434e8c30806f19b4302887716ca30f425d80370d3a3444138423d93fe010c094876d012a19b411e82a109b6199c49882f710ee2d941278c3c847b0254302804302522d4c4c4414d87ea010c094879705521f0c685809593120b8c150823d145e010c09488cf0ee20d7c48285fd00a21f6c246809503620532187cc0714690b8e11e8a2f0a961232168c27d0b6108f66f88a2f008604a411e8a3505a21f6c62b809485a328d415082d100861234467859900323fac26842d1946a0a8416881d507f6010c094866107421e2c1de8a8f15320b8c17982d7175626243938019165e1a74776848911510b8e1b48043119e1cec2f642d1946a0b44021812907ea0aa43ee81d50bca1c8c66e42d1808604a41fa82a90fba123433089a513b6233c6cc8b5f0a42050a11ec3ed145d010e5fa804282cb0cd467a839f110d010e02190230da9010e0218a3502ca01441fa87b70802071c3f840e980a2297c1504043891a0b8c00c82d1134a28d41d0816507ea010c517887701d22c6c1878bd512860b02021c341146a059402882a10086276c46786131bbe071c1338401018e08f2171ca350b32059651a82d1134a1e443d989db07ea05941d18c9112d634ec62c8ddf05fe2d2a0b2c01905c6377c0b28baa85c700644ed88cf141e123211eca0b16be34e2021c04302ca377c17682d1134a28d41fa8c91091a08f41718b1b0fe22dcc1338d9285c7010c0b28b711bbd08f60b28ddf146a276c1fa87b705fe01420b2c2ed146a0b444d287910f66276c1fa848d01d21edc02886d10cee011443082ff0e8e1cfc36a84b50b4a12842bb8165045608f446989f9071e18dc5ec8a4506be0eec20f856a82cb1e4457e8cd30ece31f431b838e81d31ecc5c2887716e634ec58d4043946a0dbc0218a2f1bbe19841508cdd00a1010e1b78a3505a226943c887b300861b4436e86cb0542260432d86670c0a27fc4c689f91312181426587750e2a121c17183e3071d010e51a836f0ca60b444d28791192225ac1bb80510542196c3338c3d1602230456b89ff00860cf44c4816506be132c3ba85330736234c6a1852701d200641d1838c86ef25ac51a82d1134a1e443d983f51a7610ca1b7ca350f660fd41b78377145e0edc2328d3b12d60d8c5b886d488cb28d416889a50f2210ce3d883a3086610021dbc69d0da21cb4150437786de184c66e8dde86df28d416889a50f220fd402882a1192225ac396872b0d3a1bbc3798d0b145e227458d828514790bae28882ea85a30f0c1688a8d07ea0da415487b3146a0b4469d837712d50b4651a836f07ea0da415483b713b6233c1688f7886df28d402883f507861e1c4ed88cf06de25ac209c35903250fb6023848c86ef0d8c36a43438fc204a2157cda30d7d096632f846e82cf0abc481404b8056276c02582a50056276c02389e70096059c4f78249139e120c2078411068e0d343a6821506ee197c5a08f9d0e3611ac23483ed168e21b427142498b06156c21c84ed0cea3cfc5ac858f134d059e00480051176011c39d81670032071c07c8ba108022ed41a685c10596089441f87ee82cf00ac4ed804b0b25013e3c083231951012e01589db008e279c0a58a8d1a4a0ef400c804b02ce25a443b8af113360adc1cf804f17522c0c5de8fb90c1d013e33c8b130cd9012e54681d508020b2c69280191176104c02589df1e4a16d4094897f15e2266c2f68797016e0bd441b404b951a349402389e70056276c02789cf00962fd4094404f887219d43588b5901da0962025c1d508020bb454683bd008e279c3ce804b0cbe2bd438284cb08c9012e2078411029611a426a867700963bbc3a086c50da6183a025c6ef1f3a1c12023c79d00560fd402584111176103c4ed893b13de011c54681d508020bb41658c0d0492013c4e7866510ce2d046ec83431ed2216a124c3bd13de104c20889df1e4a14f429c8129025a16ac4bf87710492252c3b18c1e8493122c00486571f3a1c6c6e780c181820922027c415081e1544027865715ce3e7438d861d042a1bbc123869d0cf61d0439f827109aa176423985e30ede3602027c5510a1619bc54f8453115a16ac09685e302ae1354613404b808e07540248986808f2ccc023840f127627bc0a58b91181a0d1c1a28ca901f208543c0801913360c441cf89e314e6162c3074047966637ac6068b5f07ea0d1402387a30ef21d243a5877b0efe04a43d3821b06821adc35586190ca21404025804f0126026404d85370f5a14f446644918b9204a20b2ca2b1312114c5fd40ef89222a0c0bc878111b6279c0b28aad01dd059646d89e700dd03be0b287f701de2a420b2c3bf07820c8c00381ff06ea059441c873b100912463c088db13ce))) (q (q (ReplayFast.packedGroup 6 0x239c4f981d508020fec5af81d7003e2a0a0ebc1d507f60ef40a68047035905c609a8019005600dc0b880470b2607160948019005600dc0ea83fb099a0ef42cf81ad803200ac4d88995111a134a0b8c129026a0064015803711b6279c0aa81d5118e10044d582ed073e053415b8a4f03f22f7434e8b8d1131055609a8019026f00ac2c98036826b04dc0aa89e711b6071c07c8401174204d4165834d02b2219c2e08027017e17120aac13713ce236c0aa8165838e03e42008ba100de0bd417788d682ab04dc4f388db141d04de0e38137080105360158037029600ea09bc1c701f22e841a383bd05960c843a88323069a35840ac85c102a6055411180bf124a04b42e285ed120610444bf865d183d04d60e380f908021cec5078ba1068e0bcc19188d68263160c30740e58dc21b34307403b8b1200ec2cf801901ca04a436a8dd3133622cc50740e58076167c00c859101ca03e41a38323133622cc0d240e5876223d201dc59f0b36183c2c88019039e0a1436783a108020fec17683bd00760e2c2d180a702e9030e01b802b00be0e6a04ac7dd0251023608180f312e5020624b8a4680bf023402f808901ca04d404a897f006e22bc637821f042e40d410a8bd700320fd40618cc1131e25ec11e83a301020a842d08cc514be0ef472f8c890cfa3b1c20f8502818722bc6b84095826a08540728037011a02240b28a6700be2f5c00c802b07ea25fc2ef84af0bba31bc0e288af012a04c41b48daf029a184c290813710a61d3c15083bf018605c20a6c3b5131e16342d081ad150a0a845d484db0cf2260a09bcc6f115e050c290898e826b039401b808d01120594533805f17ae0fd4541809517ae40d4637897f115e3c2c08740e581ca0222098cc6f1a0e177478e8b43074a2a945cf813502122cc4253882c821f0d1419289f10ff62064619840107f2075c2d682cf19ed022601b8089026d017e044814d006e00ac0b281db00bd039601b820902c9017e01b808d02ca1ecc533808900be2f5c1fa813104860a84072809580320ed44bd8cc11a9a020408788c505a2163404a8a23013503962a58a5f176a40d417b8c6f1b0a06a42ed8d07115e17b4400880705ae2204432872b0e52039433386b5085d090e01b805f17ae011401b8a67003225ec1d18e5c847b00644bd83a3008a085456a898f043e0dfa0b2cd5b025104c6192803700be2f5c00c8345042e086c4c7897b0b1a1684585901680bf00dc5eb801900562a0c2958c6f167a04a409887191b0a053410488af028621a4407897f1ae21ffc290805f03fa080c4c78a610b1a2c042d08c890c7a181c5ea8165083e2f0422742098056076e3b8835f006905967f48c54829b04dc01b4131806e14ac094802b054204c47f3413780563f9a098cb3d18de2f5c00c802b14ce04c468387fd1ae104c61da81ac81cb2e7c7a6851c8137029c1808083046a0b0a04cc33512b500ee15f89e9057600ec0484095816a28744ec4089806e341c578852b0f46368c3d38c0516661df425680891046216404683450c36251404a809901360f3a04acd070e06199c5d284db07ee29bc2d6408d852e256a044c02b1b461e9c602840f07f60fe43fe81c5005618fc38183fc806f00dc4c4404391420af201bc089008604a41fa808d05520d7c48281d5006e04c40a6403786be241404681370032025443b808903aa269401b88cf080233341fd83bf01ca27fc33c823d0b1a16845d48980826f0d7c482808d134a0d644b58267152104c63ed81da81cb197c07287190cee2034481841f017e389a072cba50541023680f8037011a0a840448095008604a44ed80e5026204dc51a848d0d4220c209bc87707ce0cd43cb87710dbe0e840b78137071221f41048caa8263023415089690111039604482ed19b90236044808d05da0d7c66e8904811b023404a8677008604a41f383350f2e022407286d306be24140988a35029a3d4c43b8137003104c636987db17ed0236021812907ce1e5c3b880950c0e1b14380869b070a0a143ed808c81cb0254021812907ce1e5c3b88037130204c43ed8a3502ca1f64384808d01c9053602185fd025103961f383350f2e1dc4072814d04dd06664828d3512d5059651a804302520f9c19a87970ee21f145a4808d029b0e64340896b06be006469a8904811b010c04681288263010c09483e70ee22fc2046c5fd203d022604a80430252090c3cb89890ee20f9c04486770fc20e145f387d3144a171c1e889808113010c094824313120f9c19a8771026228d42468797006e025446782a1180e21dc072808d092e1b840b282530e26388c5b78b7f0be217342f78137016a006405b808900da05320b2c131146a1234603809504862624072808d0dc221dc021812907ce3afc1af8199025a24140b280191bfa2c7a072c877066a0a0459c408d891a04c451a80370d42233c4ed8c070cb6262404680191b42368c4dd87a91046211c1718003020636e41a3835f0e9a1d4448287a10c763704072871d08010b8e4ed88cf13e20d1c1af8578811b010c094824313120f9c19a8797012a02347828cf48263010c094824302622622158c39f003104c61f387710f2e1f742ca813118521f4c3498c528487010c09483f5134a0aa43ee823d95e228d20a6c4d1120902361f382b7073e02347768242811b0f9c15b839f0d02) (ReplayFast.packedGroup 6 0x12965cb83e2820b22ac4b0896b18da25944b88683094a13042b481050759130625284c107c6313c08282150d120b0a270c66f1c250f7e43b8b03175231b42c4887716062ea4636879b07be12ac4ad43df92ee21dc5818ba918da14343cd896111560fd427082a10fea15b405c831117321114316862712ca115c20b85f709c61bbc39f83df0b05138e4bb877b09661eec2c0896c89c31dec63c83c7078a072c16e44d387ea2e14268c3e10b21123e16b8c5c8487142c2a782610922090c57b420b891e0a3c1058ba686932cec1a444cf8d3a1acc43b862c8993045409188b8898b133c4e044bd859e0ec225dc2cf0962298c1c3447b8d220b0a038c47b08ea01c427d428185620a040d9816d071912d658c83888963094c16781288373312454f81b90b120f72257c6ef0b560eea256ccb30f610e8e1da83a31b66266224bc1b907b910ce1f18432891705ac5c94489869a0d14084832512e5120e2d583b688e7365447c447180e213bc04280d488cb023c1614463816a0c045d3444f87761e141db4433861231aa1fecdeb181a2fe46ed821b10250fde5128dbc87e719c432343ef85c60ec21f6c6ef160e0b5a0bcc1791a910ee60bc83b8832f05e42d3409182f202420bac17902e900660cb8018875f0ebc00c43b5876a00621f5c59700310fa62c3801883bb077400c4085810a00620cac1950031022e04580188247048c00c4121824200620f5c1eb00310e8e1d18018872b0e5400c43b3876600621d6c3ad0031045608a80188227044c00c408f811e00621f3c59d00310f8e2d0801882db05b400c418b831600620b4c169003105ae0b5801887c31ecc3f943df8f6617621eec7b30ba90f5e3d98714879f1ecc2eb41298fb204a21ddc7cf02510ede3e9812887631f4409443a58faa04a21cfc5cd02510e4e3f28128871f1c2c094438587d204a21bec3eb02510de61f0812886ef0f7c094437587de04a21b7c5cf02510c763878128862b0f5c094430f87ba04a2182c7cb02510bfe3e3812885c71c2409442db8e0204a216bc70502510b463e68128859f0f9c09442b78fc604a2154c7db02510a963ef8128852f1db4094426f8f2a04a2132c793025109863b7812884b31dc409442538f2e04a2121c551155d08f632c8db6846b0c14028420984ca014202ac5f900a9080e19c837883ff105444b418f892e063a05ec00d017905fe113817e81470bd405141fb881e29e20f2c561104100a60148a6883bf1d742a441db8f362a220ebc31d04c1071624b831483670cec0d941c1863623c20dfc56119cd06463348190835b19dc26441a5801a36a2041c311181d00b6041802c82e3181c1be40ff8c2603fa00ac569002902e62b68392804702e401141678d8e29220b2c5691df5055e4ab803682ab14ac01b414d806e26fa09bc1371395050e2c881e4826f0144150406f8b221ec473e86cf03c9016e34281be80970c8c0068143068e0d144158841005e07ea023c1df0031007e015803702960394639400d805600dc00685930299003609b814d02f2011c02d89f311ce012c006802b006e007c17f806f025226c44ca8771066a387c2694137829a05e402d8047026e07541fd83bd035a04dc0ea8401003e011c025800d00b60fec16588e7005600dc5418ccd042a240c02b8b990fea031c05f8a07083e096209bc137029b011c02d89f311ce007c309801901f2071c0a68b5f069a0d1c0ac8027135d0536023805b11ce27cc00c8a0f02c9016e025800d005600dc028814d03aa167c200801901f2061c14e834c8097016c025802b006e2e8424041358b3e006207ec6ef15be04a202dc04b005600dc02d8087838e120202dc04b005600dc02d80871ba61202043c047003e2ed40a689f300920ef401580371362021c0948a0f003226545098837088a26a2043c08708020bcc024873b0f6617b2043c04b005600dc15285c080b72ed400f8877029a1004179804900961cec023802b006e1d7c68c8a0700b603f41e083c7010e04a207ec9f30e9e27c416d404b8e76011c00f8613005600dc0ea8cdd151a0124179804b034a2a440ac85c108220014207897f13e631442e28e3d0955012e54683bd03aa25a438c8047003e00ac01b83f501f200640e2859f0bea21dc2ef8ba50b56281c6b18d18808f012c02381d5151a368c66e8049059603f439d86a11b42253c42d40fd808e2d7c0ea80490096069407e85411a6a00640158037003e00342b681350ca6055410a863518263b820aac04703aa01240258154826b011c02581d5009204d40aaca8d19ba36745e541359116011c5af81d50092012c0d280fd0a82007c006821500ae337454682cb127a20c431d877d0cfd043e3ff8c3281df171c0944047805600dc2c983f317d9007e0aa801f01de152c0068047026a00640158db3021e27cc430899a821f007c0778a9b064a358407e81d500922d7c1fd840105ea087c09a810f17b634040d4880b00c2178c33284631e9d03be00f88db13ce07040aa401f826a006409b8171003e04d400c802b006e07545468401077a0bb407789ab073e0adc776858b113208d4045839f02f60b0c34884bf1dc903be0a6801f149e236c4f381a501fa2d7c0ea8401151a0b2c6d1813500321e046668323150603bc3fb816703fe080c05f8f3d06ea1d5429a8156803f04d40aa814d008e)) (q (ReplayFast.packedGroup 6 0x36413181f906c22f5c4bb40d983f228d2067c35b1329032e36a8037805600da060c051068600c406082e3019615c42c181e5019e2f4c4b140cf8686030406585710b0615d4028826d023205244c4899501a2256a065c0c104da1cd4345872f006213b41a184bf00a233cc6088c6d0ab615844c0860f01a103061a184bf01960b543b0826f04ca0302065c03106861a7402880cb0ae215d42c1840508b20364067814d173e107c0a284ed0ac2034c0ad847681b3014451f8a2b01b22704068828f12d9036622c836d1109033e1058030819700c42768343019603643a280cf063e21ac107839f0749033e347834303ae00c427683430e8a1a7422c836d00a213b41a183f7073e0e9406780d30ab605163d3827281b319ec01840cb80a2032c0188343097e1bac33d801d0036004c20b89a709da1d1423a86890ac20712065c03109da0d0c25f86c50cea3c1c4d3801d00361d1420b847508f2179c2b080cb074a083c0e240c18036269c24882610a8615342ab83a5036e07141878144806300c436284bf018201445e98cf28183030434e80510ae215d40d587a71329030601880510e3209b45e980ff06ae25da018c4bf018200c451780d90d1609b4772897117ae0fa206cc4bf006206f40608a2f14060d0c16a8a3b074e3e6c2d581ab131d00c61a184bf0062194c2b782d7027e075a018c051018212fc20386c90cfa0f6c1a183f107e60b5450089ff173e2a9434e83d516fa10a4018834305aa280427f88c3139e08641fe85ab0a7603647bb8972880f0f6c25f83f107e637ec2b883fd8356260a1f9c0c107b6230c4e780510d3a0f5425f868b04da0b5c6fd896517d6159c1f4822307f90fc613782651bf50f6e028869d01820f541a1869d07b61094246814d07e2187c10f8c450ae215d40a4898887e31a745bd43db8d3a365a1eaca07149e323451a42d5892209841dd40c18b060d0c25f869d01821b2454b8ee5134e004c00e801b1bf60a8c20688a50cca1e943bc87490e961df43bf861d05aa0b5c0eb40c180a21a7406087a7149d030602884bf0dd619f4347868b17a6030216ac44d0846051e0a3887a81830d0c34e80510e32281c0eb84570bf20a8c51f8bb909662fac0fe82d501821bf2151c49104c20a8a1d3c34303ad0dc612c84bc86bb1a2c10543578b060fa45eb8a3486170cb45f4428f841609b61b083630d1612fc02881c50b062f4c1394263846e00ac425420f86f20ddc05a420b8cf613b43f68ac283af19c414b83bb076217a40dd8b8281930d0c09f8405052e03220d5c343035507163078c6a837b09bc1328ee4835709641dd414984b20c3c1db413f852e1d7c13782650193269c323400f8fd2003c16b829715020eec2b887e9001e0b5c14b8a8107620de44358377016a03241f88013134e006c44483f281931b5c27587428153260c4ad8989131e403447a400f801e032433787e90f5e04fc0548104827f0c2c13640a989aa014406480a90b12109c2cd800f0ad20e5c09f828d02ce3a5c6d385dc827f02a42c4859b07e20072071c36511e502a600783a7075a0e5c1ad813e801f003c1ad80e3038a0d8409f8308801f052436c80c9001e114c07184a1038a1fa4737866f00a2098c18d83650ac602a43b381bd13f20cec03581ab041e15dc05a838b09e210241b840a98f1e12843f4866f0aee0c6c6fb838d0152082c0eb42638f1e1fa43ae86450aee30dc6fb840709c1083e51888d30c9106ae25080b1051e0f520a4c0e30f1e2ff2007c0e30fd21e3c007857706121dd43b9875d038a0324737866f00a20d942b1843709e237dc1b0813f931225ec5c5895a814f1834107400f827e038c3f485710ae607140648e6f0cde0d6c12a800f0a9a0c24028836504c6158c23e84d50bca072418c400f8636003c05381ab0169029e05383650291003e18d849507b61564007413f81c61fa43c785710ae61ec424a81c5019239bc33780510c961c1c39a8733086e0d6c1b28563164a003e704800f027e112434c40e386ba038c06487e914820d5c00d435d81921fa452083570039038e06487e901c62904009835789ca1b5c08240e3893e222420c849301c5071602887e90b12166c09a83570f621b1c00d8013003a22d4444885d081a39ec1ae8abf038a372a213cc49092e2a7a1abc1350b3616243ab878d0036004c00e885d081a39ec3f4805106ba0c641ab81c5817a1292064c7e9019207142138361094b166c2c48cdf0d061ec2213c1c5074e15ea0e2c7e9019201443ce842718ae0ae40e28ebb0b12007400d801310ba103405e8ee906ba39ea22fc7e91b321a746eb800b075a3552213c0c900a2109c2528135139e230c05e8a74884f1fa426080c90a321e7422f84268983014453586d10cd20d3c37f844288bf01441f88a6b11b6279c05e845e894b04d4309821f094a0e5c28383f10b361624644835f1dd1129630987e906ca12943d8869d137912963c885070ba10eae5eb830881930324252830917ae0eaa252c4a51a8212345f08361172a25c2252c48d01920c241fa80fb06c2224a064c3f106c20322082c671170d03265f08105019237ec25289fe81932f8408280c913020f8c1d5c8cf13b6014405e898906be0eaa064cbe101923b94252cbd707c5032602887e9094a2e5c1d686710636313c10a821f0db2214416180c909ed) (q (ReplayFast.packedGroup 6 0x840a58331066631fc19787630eba1d9c3ce85910b36162409a807b00260824159869b051a0b845e6812885670b6c122ccfd054108263b1875d0f561a2c7ac83b08133007c0a5802106620ccc63f83f5005605343b38445048a18cc04c85910b1204d45d98cd6813300840a58331066631fc122876707ea00ac0a684450c66007c043832d176a0264051899281330cc41998c7f048a1d9c222863301320b7478382a0803f0fd4015814d0042052c198833318fe0cb43b38209088a007c66182dd0b063d4c4ca420982960084198833318fe021c19683f5005605343b4876304121e742c8859b0b1204d40c6807b002619f436787b105520a841fa802b029a2e94457897f1306100421d8ba10bca0b2c2a884d90df6262a147c47b02f50826010832d065e065e1088994810f0fd4015814d03aa021a04cc767088a09143198631097e065c2508677162d0086010800d07ea0a3c4ae8099005605343b1875d0b2204d40ea8ba11932177c1de848280430c2c00683f504121404159828f12ba026445589610056053419b81c7174232647f58eb3077e025420087ef12b629943da8817067222f4010807f0b3616242f2818300261c8c39081610cfa213219bc3f5013200ac18fc13502990c2e006833712b50826006828f12ba02641fa802b029a08241548c990269082604c82b30db20034147895d07ea00ac0a6814b094a0ed4104859b0b123264168c2db03890ace006828f12ba02641fa802b029a0acc280805103aa0fec1e182a9094a05e409a42b381320fd4015814d12d21642147c3f502960cd41b3428b867a0cec45e4099801a026400684e912ed09b616b83b084c72704006896c8473181414b8a290dd20e3c13282358c8e0b5422a422985ae0adc1d84205840a2652105c27d070d08164bb835b139600347c241b7949e3f940db41df8a26263420d41d7887a14a20dbc1b7140d056e4bb800d02b506de48880cf139609cc00688bf047625da0bec36112ed059e744833d02d60e220b2c165010a022c5068a8f11aa0cf40b58df682b7033c4e54069932a014c02ac35b1395014e03d805312ee00347f3405380f6055c02a8069103a25c40ad896500a222ac4b08135039e378c0b380531e1e2572029c05107ea166c2c483d30bbe179402984d70cfa252463a894f0bf237b41ff416792ca01441fa80df12b61624682817c82b7055c09a83f50a0201a40ab816709a20fd40ad895d07862a2c2c8416787ea0bdc20081c7040a256a034c1d7036e055c1fa820b0a0201a409a83f502ae01140ad8519039e077c11482130b3616240298235118628040d8850b0ee6059c1bd8d36846b037c37f82348453162461c406982ae06dc1fa820b0a0201a410f800d046e0d7c73b4069808a0fd436c821300d20ed2109c7b10b121e340be420b87ea1c642a583e102b601a409a405582ae01542c8420586be08da0ebc3f5001a409411b40699e32002a02ac15700f601a436a800d03aa25c402a81ab899a257202ac00d115625840ea845b0a320fd40eb81ab0b36056c2c483e10bca109c0298de30e32195c2fc867d0d82187402a81ed894e07ea0d5c1d507ea166c2c481350bca109c0298de317562a2c0d5867d018e1aec4a741d7801a0754559896c80d3055c03d81d7204a2c547f8835f115e0fd409a81cf03da14642008f1315160f14034892503620be41bf850083db04d465681df839e14cc2d984011e4a3c747898a8b088e0f1449241d780f60d7c4ad897b115e25fc28d407b905e01ec09a815680f701ec4178a8b036d05f62cd805282bf13440adc59b0b721624367805281d32a2c074407b877a20bc0ab807b07660d647a881df1c2d01ee1de807b105e055c1a0835913063d444c788af12fe3f443c8839d065e385c0e3815f023e33f420082a105ea01446f1815b042a0a7464d835082b70f1c1e287ef040a19940f686230846253a08fc11f016501ee1ac882f02b606dc0ab898f0cae17e429b845b06823c4c0eb83bd078a3d4470b897f1fa21e441ce815f03aa10040ef8de3041603b42df815902fa2a3c03d898484170cbc059835105ea08543f7820517d5077e197812502d608e41a841d787ea2a340eb415b836e055c1ac83f502b6075e1b1823682b707540ad9014837b0cc411441b78b22055a0adc551194a109a08fca8f0b7d03665738beb0d76256203ec07d06a1010629780408183028c06987430ae20f3c16840a380a21c6434e84bf018203640a288e713e603fc6798a97149e047c4e581570902028c11b81c702b606ae5f583fb0802086411083c5078e0bd414e874f0306061c06d87fe8147028c0a280510d3a030406c871901fe293c08f89cb02ae19ec2ad84ed097e33cc039847f083e06ac32b8b9c835701440adcd051329047e0518051097e03640a2835d19e5028e02884bf01b2051467986910d1a1a2c347871901fe293c54b80c10d3a281c1ea866501460d846f289768147014450389cb0146091c4ca8d05056625dc5dc8a3f0a160c2c4ca40a380a2281c332867d11ce056c22b85f917d6015430e82150432107c21180a3056628fc08f8976814717e4051886f10f612cc3dc83f8823f153c28585310616047c2df81df0425056e3388c5d0516295a0a2ce9501810366060869d03f203642c180c100a2055466740d987d2160c060869d00a2) (ReplayFast.packedGroup 6 0x34e1fb8328818339f454240a980920d6c05489948043098401040b5861a02d2054c04906b60ca402480c1054202a406986b906c204c419d40d380920ca4069804906360d841b28393016a23d4283895a81a70e4c18d813b06c2034c19d86b902632fac10f895a818302a40248329018205141b080c103ce034e12983930cc60b64056838703c61d74224813081830e4c060830d060e0e7c08680d2818304ec06980b4815302a41948049062a034a054c049041e0de41838377061e0c541c980c109e60dec16d80a301521d1a005c00b12b902a605181c106c20d94201826b031e0aec1498583015103060608049062a0ca4150814594420b1a060c049062a0ca406080d386c20612060c049041e0de41838377061e0c541c983a9010a030406983fd014620d2069c04907260c541878379041e051406083a903e60c1c19482a10cc21aac06985f3010a03541f58269058605ec34886e481a7034c26a879f0e4a1de41e740c1860e0d9404281f302ea13cc28b80c1090215920bac32905421aac689414580920c3c18a8361028a05d411481bf81562f3a0bac3290092100c1b0830f05fe0c14077820f03e60de4183831502ea061635c8a71181a25720bac0850bd20fac06a8269051e2a120a2c365061e23d2086c39304a60e541b683b70eba043209dc1ef072a102a098c39304a6198c16c838707160cf40ba40b583de0ea4205407b84a60df202ec393062a02b2024c0b50b2201ec09d800d1fde061409d80b5065201ec64b814b028a3cdc150834307fe04c41ac81c700923d6404c4049838e10045d082cb009225fc4c5898312f61994538840d0d3a01740638d83086d0516006814b12b63cdc150834307fe04c44b682a1028a25920d9cc970651061624080b4828b0fb41b884e882770ca405a813b122223d47e3889f11f60234240413b86520d8c58a813b027b30347f2413b86c62c547f280b506523cdc15083430902090c09d813d040e22bc046413b86860c4422a813b086e0b5c33881f7091e12dc364813f04ae1014644413b8cae17e429b808d08220014004840f187e273a098c1310d92331a070c3af024a310205ac14500a20a8419480b500f6152c0a6802b20760e6a05ac14500f60534015839b06be051402882a100f60ca40a6802b07360254540818504c212441db83bd06e6079404a855709222a0416a8261076e0ba40f080d309aa1bbc299805105421984392869d01c206fc05a813b06c6112c5d7903281c302542ab849115020b5413083b705d2078406985950b0a308402880e109f20e841b181b3013622f20f2c8af12fe259a0c2c07b029a0514015839b1ede262c60b8372828b01ec0f2814d028a00ac0cf818511e507960a2814d1fca0ca41af836307920a841a186b912b6087c74e8e9f05ae101c27681e4880f230c4e787bc8793152c7b741f785ae24520a2c07b029a00ac0a283f10792101c0a2807b029a00ac1948f3707e10516194835f132a05340a2834305420d7c1b181f712b505161af814d1e6e0a8418881451036260a0a2c1451645101e1ac802b113e23ec38188f2879332dc0a6434b85620c2c10580b480db0ac42d7830b04160c0405a808509de01b20fbc6ab0cc23eec4578c6f1b322db46d08521128101ee194807b012a0d0c1a589ca80f707dc2c8807a86973cdc150407b92fa0a2420389cb06521ae40fb821f1bce0f246cc89b91392194c276807a83ef0ca4203897d088e05341a589cb00a20a8433086af06b207da1a5c34b0511111e2408373029a25f420389cb136a22dc3de828880f7101c2c7858300f631ac16d873c87ef198415041e583ca0fda21ec54b05410386028809515020984248855705aa0edc2ca82e901c229ec3cc4407887a272c04a840712be302447c84470a0e0e84312444981de0eda223c095076a189221ec231065222dc4da895f011a1204212443b9e6e0ca221bc2d714d910962128359084f0d8c66044258f3a0462046ce5517f2086c1118da31bd625cc0468fbe8847368c046440d8f0239541fd87a107821a946d18826881309bc132860e8263163c0984407831a18921ffc58f07fa160c0e243fd84ca0b6c16a43f3859e2a3a0f2c0b103c90fc61cd891087df30742bf418b831602d21edc38f0d350dc6129837087ab094c14043d384a60a040b588bc879f1bbc16a438584a60e141f742af839e2e946ed87a317da17943be810309ae150415787a684130adc33784e11cea08221e1c4a9138d0e9e34e81c08487051466341e5873e079209ec13d04850cee18d867106750db60f78315072a353a19dc39306d909f616785a8831709f40c5838a86530e9c4e2832912e20034810428186760a021dfc6e308c90e9e1ad898e87330c541d8437d862a0eda1bdc1450e85043612983a5070e0edc5318296800f094c1d283b104c22c62001c003000e04320b4cdf702d202d21b6c2d70e8a39d4279820886bb07ac05a43578d160eec1d8837911c50cde1de83b68617094c1be830a8417094c1c2820a865b0aa4189430b856205a41c4428d851a0ace5fa8052851b34144be4229861e256a104c29705ae083c09f82288277155c1cf813a823f24440068fee8133094c1cc811e810f0e7c183407b81461b9a010c491076d007e010832f065a007c04c807b185a265203dc099003e021c1fa802b029a))))) (q (q (q (ReplayFast.packedGroup 6 0x6c2005c0871aea00cc043800b00060ca418f88f9043e2dda043c033001604d40a6802b015100ce60483630016021c024400b80060ca40058033192e047a03bcb2103aa2a34538840105de0bd41ac88af13161e842f6874b0b69018e2858551053214c201dc8f5001a256a019c00306520d8c013c13d1629002e0018329192e272a001c0490652000c013803305420cb436c82a9086e17e401d81cf00be195c5e2800b07f6100429b8eb305963dec481403b85420aa40494033804e000c0248329013a01dc01983590466063447a8cc1003e0d442df817f1cf500a6014861c806701dc33081cf1502017c28c803b030a22ac4b0895b04b2299403183a108023fac1fd800b05e60ef41e0874f0fde2024431881701621a7c68f8ca1006610b426d8d7901fa1c92031ca8100be00ec0e78a65030a007c4b088ab0e32166c031800b15163acc2008feb05961fbc4048817016219f42c481c48163207c0b08181030603dc03f406384b20b3c13e8a8f10fa0e240e2857d090e12c425d86410c86018a03bc363039e2c5420083fb05f201dc1d0800b06be22bc4bf815080ef2c540e7840105f20bcc1fd805f0b3601dc0588a9107822a0c08180f30436162400e801b175902c6540859b077a002c5478a810b1239ec00d801304b20cd4664407780be166c58a81cf07f60ef420082f905e60bb436780b100160c8c1e08a83042a0b0c03b818306d632a481c89248163128413e8b730b462e02054c18f11e902760138003013a02a41a083591fa2330400f80e0815304d4061409d80920d8c043c13500bd00b619e848a804f000c0248329005a0a8465c832d0db2257c21b8657181223e44be8259004e141c64a8335059e0dc409686ef0bd60d52013c8f9136a22dc54083b5010e12b44cc814d034a10cc191857f004e327c6b780f1166d024e5408174805b000c54080490e32024c0a6802d029602a4058897d04b20d644af850707420fcc13e809d0b36071430882ea8163000c049831e815301240168093029a000c09a81c912fa0d644af80f902a604b42838335059e307a04ec25915020e8419a82cf096a12ea049c3290092000c0168d75136a0404049809b982e32542928b7701e2066c215821b195d024e4be814b1c3a021e1da8a8107aa0cd4167808704fa0d2c1c48e7301360712016cc0911f1009e215822315cd000e0138093001a3fbc01380930056053402481d5003e0034194809d05423d4c07088ab12c2256c05485f90cae00b44ae8cdd07f637ac6d18acd197a37b441588471caa208c413888f017e04ac0018158805b007c006825307aa0ac41a582cf010e04c413e838918da0f4c220802c81533d4c015814d029634141f382dd0c1d027601380490652024c015814d03aa007c00687190d563d4c33085f501c229c44ae825305620c2c1a5820b0602308c12c837104fa0274389896516fa095c33980f4813b136c6bc84af0e49024e7f3802700920ca421d8093013a2c8405488f2813b0d8c0548b14812702c4150831101661e9c04988fb113e02740468f98813b14647cc889f11f61adc352869d01760854111821b1b462b344b9861501ae1e0404e88f681270a843d386b70d4a042c81d81cf08022a2c1658da31fe2207c046885701260bf2085c7a70d3a0d8c58a831115e22ccc1a282151bc20ac404e82c3067a042a059c2a106221e9c0598f99113e23ec35286b7021a1a745788acd060623dc290821501ae0272059c7a70d4a1adc0868363016504360e78bab1516177c7148da3059601e60d4807881671e9c28c80b31629042e042834a81671a741508af117da1e8c5998749068a38e410a80b31fe22b32059c3111056042c06b8de1013b0f5415882c3010a022c04e834a816302241ac836311e9009e02483291396062421281d30542079c11980270ca6195c14b82d718322bc44cc8253065e254a013c23315a60a8428c814b136a02c40e48af11b0e2edc6f5899911b22ffc43f88b901da2d4411681590d3a02cc5be8027021902ce1e684dd08c208f2058c233024a03841d783e501662f8c0de875d0116294c0bd82c301620b8c13f82e10db604a40e2836f11c5079e0c489cb12be079c0f641f385ba07120f3c95f1a6a052c158825306ce09f419a808707ce31aa04dc16b0136124a0e9c23100921c642fa8329139606242128519116e257c0f681e70d563ddc3308d9716fa37ac01981fb021a13640e981c312a21cb20f3c0490652052c355866109b61c94377837106cd06f60de8e0b06a1062647c83631396257c0c489b5116e0232054c0a90f4d06260f3895f11f206240a681ed15a60a8412982b107ce0b7463589210d920b6c15f869b010a1d9c1a541ed939626d445b82751331079e79b89ca83130d8c4af89cb136a22dc0c441e5839e2eac17782f50d5234a40748429157217940d4838283c71ec42c48cec83c30a5c136418f84b200d20c2c03b11e5021e167808682eb0ed43d88309041905160bc8ccb05b60dc209dccd91502272465c8e630f6104c608a8123093904367bb85e51bd607b46cb40a98c322fe2043c16d071101be1c9810d010e04ea024c04906c202a4037835b00a20a84194854b12b501be054804907262a040378021062a09841ad83610b0a04c2037ca81072615a41b0806e8263165409841438b2a050a098c2b91509) (ReplayFast.packedGroup 6 0xd644af81011ade22dc0b18719076a03cc29f83ef013e2cac086821b0446185c4cc80e9021e1bc445385eb0e4e37b407b411597220d644b0410d80060ca403486610796329c0b1851902ae006417d8c9d104d03a6194800300d235bc0b180f1038603a207ec35b0137000c38c8519032603f4457809a81fb03c40a5851917220d844b0409b86c2256c078832900d2040404d8019065203c4034830d000619840808d6f01fa058c079853f07de2cac10a8617021a25ec3c38ca707960cac4fd410d8ad20efc5b98309191103f6024899481e3000c28c815701e2302411b40f186b6000c38c85191896064a060c30901810126001877b0a3201a41948b6d009101a60788069004d037e11f812106a1023e04780de81e3000c07880fd00d2055c08680d112bd03c6086800300d2055c0788373139503ce0798328821f1e4443e410d86b6000c0788019075201a40ab8ce908760d6c078810b86e6265207ec35906c201a421340f181fa01a466a80f081fb03c41b080f101fa042c21d82a1000604341d381f8821b0ca45eb88f31c5e2592085c0f101fa0fc4085835b003203c44ad85850b2a2ddc283830d191208545b9410b819e03c207ec36501e103de45b89b518de2a9464f8973138219f41eb864e81e301a40a6800302ae03c407acbd712bd03ce35687531b1501363a68325064e31e4169804c81e301a40018157005604dc38c841281d31704097878312e502366a688c480d3023403440df93a2059205fc11502462352034c0030b2201a2046c43b011902ee0d5895e816316fc45c408d80560232024c02b002b0054013ccd5029900560018157002a0a84563802702fa00643f483130af5009e00c8ad30542000c4e5895f046e063436c8233058602ec045819503790056001832902ae00545cb80270092000c194900d046d009e1948b9718120d7c01340158006055c15080bf0162005405d80488163006456982a10006272c4dc82370db2011408080bb142e0d341da80b0817f0d9460440158032244400a8318816310cc10a86970575024e1f180b0803306cc04980bf0031024e1b080198032024a06cc995131206e44c540198652152c0d9801906c2006405fc00300a608c205dc0fb03923e9a00cc1b3003202360018053026e0a8402880ce8033000c1948af301260064015cbf500050066001805300560ca410f8bd70542006405980bb001e195c2828a83011902ee47389f3017a2442059c9b5116e02f411b402b865200ac35c81f9000500ae01580938006014c2bd895e805706cc015408d88be2412015c02b0542000c02980490006014c4e5828d086500ae19480190542000c029821f005601261ad80268057000c1948053139608dc5f580450d3a2ddc0a683a3042500661b28018804f26541d68ce88033000c0298c0880170984137836f076d000e04980030af6012400c8d3500150066001802b00320ca479b804880330d6c1d488e480170124005800306520d9447988fb113e0232005c049000600ac05983a9065202ec005890511e623ec44f830d017e09d447b8253062a0f5401382a10d5603641f380df067a2df44688215011600641c0817a81bf0e241c3816d050a3ba206cc315075207740f5818a804f0c541d482b7004e02b43ae81eb069502fe0768a9115c902ee01580030652195c33280d3017629d2059c04900060d9452588f28093024c0598049017d035e14b860b071e1922024c02b000601241528a810572142400583171b0e16ac0a48e7a817f033c00140b38166002c0018cd500060d6c4ad8dfd177502ce00180b3019d02ee16b8689041102ce001802b06b60a9454083a90f620c2451140b186122602015c093005615ec001409d84a60e62015c02b0652000c60680ce80570ca40158003001e10f2049c361000500ae00183610016000c0248329005615ec32a8c0d122236cc4d8850514b2001e18d82b7062a094c1ca802708161d744f281eb070e001c0b4828711a500ae001835b00160ca4001802b0126256a043c73f0b12021a049c505015100ae015857a810f0b6c636402b87ea087c015806388ba0d32015c655075a0fd40c78ce8804f0adc1298315072a0e1420583b7035e0d72005c3650007009c1948003001600ac6ba850511f100ce198841680573024013c00b000601245d9802b0092009c0058003039e0ca41508033010e024c06f867105ae018c34e8bab05da3ce43a04093940e3d4c47f4087806600ac02483290016000c0e7809301be021c461889111fe10041fd8519053e03644318bca81270a841548a810016000c0f083bd01d100ae024800b00062ecc0248329004e002c001802b00c61ae441740638f4e20ba015c2a10cf6073c154836300560534031808708021a7417685890e7e166c168406385522a0433d829705ae078460c83bb0b7e06ec03185890ba5021e0e784010cae17e40e783fb17d60864110829d0306061c29b8fbb0346036c087402b85522a040e7802b113e0fec20085e5077a0bb426a81e10e8e195c34e81e480670d8c013c00b000601241948bb30066009c64b8911001a25da019c04900be002c00181cf05420aa4019808711e622ac2528ab102f20bbc17a836901d22b042f64087801a063c01d40338542012402f85190652002c0018b1505522a040748a9b077a1d440f086570a6e)) (q (ReplayFast.packedGroup 6 0x5e406e8163116a22f4135828b04260a5407f8241043616241ed801a849f082c04f826901ff16240c5402b805603fc15082a9060903fe134858901fd015e163829900ae0b62079c02b13290376112821b061d018e06e80f311ea027c10a895b0076018a079c0dd040e089410d812302d216240dc4057831a0b7c20b852f10f100ae4bf879d00320d047aa8057005600ec47a897d042a0d3473b80f9004503a607482a0805700641a0836701e6015c7aa83930416089419d802a81e7015c10d82250b060c4a02bc0191eaa22bc47a80c505a6082c4c1829700ae264c33384db053a093c14240dd803203740798236826f089410d821f02ca1a2c09b86e8862705940f381b881bb0d9406e8994861f087c127816481bb037400c8275042a0c3c73f88f4861f0c3c70c8992861f1c6460d834484eb07e434e821e81bb03744ca41278f3609d206ece95053900ce06e8416803300cc1ac80188163049c0584117837207140a8811e8163045c05840019b4a0002183c4cf00010c16260800083bf359400041d783be00020dbc1d70001000e00181b6855f000c157430387be000217fc4d300010206040800082e305c4000424984920002072c0e5000103fe07f80008097000c02540af815e0002127c24f00010bf660a800080af015c00042f98932000216fc2df00010bce255800080b7016c00042eb91fa000201fc03f00010ba61e8800085c31ac400040dd81ba000216cccc300010b565ea800085a721dc00042d193220002163c6df00010b065808000857f121400040e781ce000215cc00308d90ace3178000817302e4000429d9196000214ccc7300010a3e5818000851b2e14000428980061b0a143c71f00010a165b2800084ff31dc000427d9436000213ac627000109b6645800084d724e40004269969a0002099c0030265090e71880008483131c000423f966a000211ec4cb000108ee0018ac484732b740004191832200020d6c1ad000108ce50a8000845f0b04000422d931a000208ec11d000108ae5ac8000845329fc00042258cda0002111cab5000108865fd8000843f30f4000421b8c0a000210ccad70001084e1a78000841b2c14000420b917e0002104c8b10001081e57f800083f730bc0004083810600020fbced3000107b626f800083cf2ea400041e58fea00020f0d003000107767a4800083a738ac00041cd9d8e00020decb55000106ee623800083733a3400041b596ae00020d9c871000106c65768000835f2ba400041ab95f200020d2c22f0001066e6bf8000832b2cb4000418f80061afa0c5cc8f0001062666b8000830f000c6724181901a00020bfcc43000105f6575800082f32d9c00041758d9a00020b4c6cb00010596318800082c708ac00041618cea00020acc0030449055e001842e82a7000c21841518dc2000209ec6dd000104de21f8000826318a4000412f888a0002095c62b0001048e3168000823f18cc00041158c6a0002087c60900010436303800081fb23a400040f78ada0002074c677000103663688000813f08ec0004077886a0002037c4390001014e33c8000803300cc4bb805306be0062020c1b507b90066000801917ea010428086b30f421de4255404180020b5c26540198002257c3ba80190b060394465401992be23cc7a980410031014e1ad8032808300045a682dd18ed00ce020895b1cd20d8c11b88f900de0004302866d16ce08ec0298631066600ca037c23701ed00660008af500321402020c0411329014e00086050cda08ec0748631117e115421f80d880570004302802a808339a44ad809f00ee03f40008a110c0a19b411d80e90c62115421f80530772010403740fd829603de0008241052e18143368b6716ca2c0c5d481c504de143468b80dd082d034e7a981c9174a26e203bc0d300ee1202074c001052e1814336823b187a18c4323843f05ae0e3c37440778002052c302866d16ce08ec61e86310d3a10fc4be8d0900ee03662048d7c81a704941d7806e813f256c000877b04762a5461e406f800218143368b67047606f400f835080d30ebc00081250bc2090416f8abd00d21e0448484170e221e7a034c001024a2bec16f85e1133a05c41f380e880a70004302832f04a635f2015c631087e08e2014c95d00470c540374019800225944658b650cce136c127401595ea0002001c6130003000c00089b506b6000c4bf800080070acc0014001802a0d7c000401592fa0d94000c053005601a4001800106b602ca000c8f500a6027c00c802b00d2141c1bf80d3039203e40ac81531ba60ca400a82a114ca036400080230a1e17e401440d980d200ac030c1c91749008e034802b03921e7406c400180d2000c0158a651bc60ca400c869f13aa200c3fc880f107220540e685e50336018401180011b8d027e0018b9b005634d44ca405380a60a241ad80539cd225f2015c015013e053409a809f0056000c02989ca81e700344be409f86b6027a078c1250b85027e00a8989026a027a06cc069000600544c18ab301b103a616e8c64813f0d6c4ca80030ef60ca400c83a907ea2db4674409b8d3a0b0a024c3e705ba3ba200ac0690a32012400a8069000614640ab832901e2026c07e835912be040404f8c870a4a32545bb842b033632c204fc329000601a433080f100321464024814b0136045407e81571396) (q (ReplayFast.packedGroup 6 0x2fb200cc05305a606bc14781e70eb21d7c3b382dd0945000e001835900060d7c00c801b0056030c4af80030eea00ac01a8019029a040401580030eea2a444cc833504d613f46c5405593b602f44b5402b80560d64001402b80060d7c00d802b0006028407f8019029a011c13981e900da0a845c886670442112c06e819f1b421a846d18b3d0f52203c77f841f00aa1e9a06ec019006e037207fc01900360534023827300be11ca050c0190036053402382730056000c08880190ce603fc0a687750436095c11080a1089609e47888c0117221ef409682d3027a0d541ba8462827b08b46ff4111803600640a680470006017c47c82570412363207fc77504360c7412d40f397ae003a015c0190196046400dc35b0005003e0cc8a348007003c00180ff04360b0404f80f3040e04f40b48111052e00ac00d8291027e050420b8585002505061208d1704f904fe04f821b0662094200dc32f0b0a006a088c00f000603fc1b08110814319340504111803201440c940e786e61fac1cb80e704862f5c0e840ff801e000c1b980ff020b2f5c4ad40e78fd6375c2c2818a81931fac07340818666044c620400380060d8c00c800306c23302036c21b05ae19c41a1810509da07b40c880c88007256c0018995003216f44c440558d3a0aca014c0f7010100563b085130502106a001c00f000601b4014805512b600540ed8994820b041410d82d7068608fc09f4105852e086c16b8343046900564ca8c3b12b6006400a82a106d2052c0a68297044a086c4c1866701360d1c1a280ed021236846d186a1020a1ea4434880f02221154323838f07d20fac644411185a6052c14b85330aae12442288c211dfe023420f808b098504162088009081e056477f88111085037600c811881370ac416983210e9a0c2c1a587a10602021404d4055803200a466040478df2257a014c365001e01b419d82a10046000c00c8047005202ac02a8a3507e232d44d8405580460412014c977106600a2023c00f00460e4c0158047061a0b4c1d480ad00aa083c0a88175010a05ec1f4829280db01b400c816680db0d94036800312b6265405580190ef60374082c1b7124d03761d48a9500a901b6007800300da256c067839503de037470c8c1b1ed20a9a06ec0191c3207e4519869d0fda353c6ac810480db0e541fa801900aa05440ba83e904fe03740a04003801e116c0c0811100da0844001406d92b6116c112821b03ae01b400181db80320534457897f0f7901b6039856107aa01b419e822d15c5075e00c8cc081430a5c10d849108a6075c05041b797a223ec44f890c835729c44ae41a587260c3405a8471041d060600c811102cf05544be4111801e116c00c8111131222bc4bf89950f7a256a088c3f500320a740a8817500060fa413f80dd81a22602007c0dd001e0d0400c8f6f198103760078019026d03060b28123083e1a7460187a0801f0d840888181001e264c4ad801913120a5c10d8225042603044c181dd0cce136c0b480dd02ce085481740c1843608b45eb80c082cf089410980c10612004a060c2a504820894109802b001e0a5c1d6824301820c2418a809d02ce269c00e820d082e097c103419b84820eb473e83ad04860c24636407780ee04520c0c0191312053e4ca8a4b12b500ae14b831d005504467aa8111029e006410d81a50325053e00c8111026f017c4be411186c20442098c525029e0d4a088cf55022205a409e80ff12b60eac644411181fe006410d8225043e086410a841f022212e45cf81dd036e262a088c8f512b604041a440ff80322622079c09f043d015600c82d3061a015415940eb8f7a031448240d791ea256c79280a7915e03144ca4081830201567d582c28033015400c401b8482035a00cc0190b22006c1b180a70032256c075801b00b6020409a8501176625f2053c2c10031020602283048033015400c402b84aa088a00cc0ff005603ac4ca8019068203cc0cd80810a021acc08b4081852e006c10d82d70ce202043238649027e11542a9850b1afa029c14a833f02223084298836f04722a14098869a81e706ac1298297043608940bc80f3026e0e3c0b188b50ed627e419e81b909261ba409541ab84a60a5c16b867101e7086c323801b00b605e460c80f308a9066e5e98268828305440ba8cf281ff265400c8341005603ac00a850101fe086c1128307022f29c44bd40ff852e086c112817905a60a145a8831303b6105a027c04f133503ce8028d7c81d70d9400d405586be006a015cf7d0037006c02a802a81af04f40b484a2805703ac06b89110056006c11e82f305ae094c487883311ed03ae00c802b0036003406b80eb139608f417982d704a60a84419899881af03ac015801b0436095c11282f305a6035c031c26f022d00ae00d802b00ab0904179402b803600ac00c801b001a01543ba8257047a089413a822105e606ac34a8e950eea086c134812b00c61152075c35b0035010619c850b05ba0504675804101d5018e10181b880670ce46718335023e3abc0cd402b86b608da00dc06301e6164447a802b00360a5c01980ff069a260c10a84db0cce037207fc00d08b900ce10d822502f2082c1368215116a0d14190826a80370a5c00d8241043608940bc809f043e081c0b481b90a1a345c019401b849e00ac160896509b6199c14b821b044a) (ReplayFast.packedGroup 6 0x1444af80b3026900c600080030e3203a4124800f0cbe115c07b81e501720b4c188806d083e04bc09184170bee2aec1318f2b1ec2343200ec7770a16078402081b3024e0072011c001136a22dc062895e804300044be401180020d9a007c00112ca00344dc400186c20002005cd6d000500061b2835b0002002c1f880110726003c4ad8dd312f6265418a8253072e0084121814280330a840288994801f0004085800b86b6256c01a800b0022003c419897b0002008a007c00103de00441c983a900ba02b418682d3041e0214161869d022d002e1ad800300020044007857b0032115c05e800b17ae00c415189888063000c32f88af11ea25fc4c58b5f01f211341a3834d0ea20c9410e82c480170a840058393003200c2005c00318360d1410b821d042a22bc150836d009e197c18d839301d20ba43ce80190016262c47a8d51089a2d7c3fd88450f4a0274126400b8006115c151802107fa002c3af8f4702c900c610784f3006202ba008c3650006004432d86f30af6000402c80611c320fc407c83470e9a1d4463c81a11b823e741a6821d127901861b984811c3224445f78a3480b300040648bf5019d0046150835b000201447aa400f8006003c00082a100c2197c001868901ee1fb407481e501060b4c39f82e9083e1354279846f00b209c41ad88a105ce097415e80110121018600c8d40801f0a84000800e802f058c11c400f8fda020c27980e906ca02d41d483d900e100061ad8365002e003c00080190126260c03088f4801f0d944ad8001002e01d400788f50006006458980a680eb00d4102400f861a0b4c1d480bd00ea244404782c3001e0214107408f82ea292c0248904801f023c47b8253001d023e578891080eb000c26d83a9061a0b4c32d88af0e3200641fa8075041e02dc0f5808505861a740a8872d059a357c27a82fb01aa070c0d38aa280eb265410883f504a60344007898902a205d416e8c88801f0ea4547830d05a60b0c0b7808b03be105c08f400186ca0d6c00080170542256c15280d91bae02a40df88f4800f06e408a400186ca0d6c000800712b622bc4ca8d351bb62fb447d81030a81001e150895b0002005c4ca88af18360d141a3821d000e013c062854111ee036c14d400186b6000428c808f00e900061ad8019002e01d400782a1056e1a2407b80e905a6020c147873f024613dc1718001019901d615083a901d201c603a80a0802f0d9400b405585f6000c16482cb12dd005e02a80bf00e2005c00c80a306b6000c379827b0cb63e74457898309b62ca439586b50d4631bc14f848881470d6c05f805500e2005c05e8ba511ea0724051401780061bcc13d865b1f3a00644b284db16521cac07180030032259426d88ab0cb61e745db819b07c60c246af85e5002e31b42db81310cfa108441382f1051101c602a80bf01ae2f5c03840d784820a8411d81870fd20eb40718bb709aa02ba05fc35b017d005e26e8016817f053c02a40bd8032260a050c01905420c6c01440418006115c07883e705ba31b40b88041093d01b60878227024501561ad836501ae037c4ad88af00da0154482406d800622bc00c806d162602f2036c2a1014203a42c4839700da39dc05f81b881bf1bb406b402985a60a84074802881bb113415c40d797ea081205fc21505f901d6001831b00320ea407b81e505a60b0c09782bb010a228403a827080330d9400c40a984820eb43d88309031101c61d680a080330d841ad801900e20e6c054837304ce039c4ad80ab068d02a62c8801880e30d840384057858e015c16f82f903bd01c600c8071015200640388093054a09040e480bf179a052205fc01900e2024c05f8105131102fe1ad801905a239ea049c2a504820eb409a819b1cfa090c184809317de3ba2038c35b00e1028617582a080e301c405040bd817a23d2051c101058e0c241f18b770a4a085420f811f02fe00aa050c95b11ea2fbc4c4407180de0064029806d00e20d6c47a895b115e3c9405e813480e30b44029806f0aa216242cd89a700e101b606c859b02561624036403f8abe01bc0b0803e80330d941b08018813b17dc34e812280330064067408f81e6256a00cc01906b623d469a895a806b34d447a401986c2033c00c857b06b6023c01a80a30381023e5258003115e07bc04782a10cb60fd40d2877b0de62d843dd81a9013a1a74464409d85a6014c08a806f1311023e07b81c080330d9400c408182c201bc2af811b03a608ac4eb875b050d00661b0801880f70d4406081130242077a035c0810ece043c06f841c80330d6c0cb835b00d600644ca85191a0e256c45780ea80d70d6c1ca807b011e000c029830d05a601dc4968bdf13a209741388ba700d60aac46a407b80320c3416980770006014c1ca80c10eb21d7c3b3802b02da01ea00cc01919a901ee1c68df711422e9a03bc2d300a6054403b401986c20062036c75900571d7c3b3810d094500661ad8995003200ac3ac805302f206543ae8bf500da028447a406d8d3a09b445e81ab072a001c0b58fa9162d00ae00c826d00da00ac05f82e101ae3aec0da868f06ad00ae001806d00322fd404e8af10056028447b839504a601ec1cc8007062a2c64531838a814322bc4bf80c4813b0f9c16e8c6d036a1a74345809d035501b64ca801917ea0adc01acc07054100ae170801b81da)))) (q (q (ReplayFast.packedGroup 6 0x802006c01d068603dc27681610e7a0fa41f582db1dd1002e00780250056002c47d889f11e6376c3d18bed0f4e040c3c4400b8002000c012802b0022003c011801d001a071c558895b176a0bb412c850101d209241a18ba112ca0ffc17483bd0cbe25b420483b1076e113437785ab001500960118024805700040018023001e1464008801d0056003447d889f180e1404124845711fe0a8c483844d16662fb41a28f331ee500ae0008003001e008c00e8961180e14041248db508ae2594151896d089a1e8c3d3874b0efe1af40a34023801e00440158023005e073c01a8bb50002007428080e9055203642cd8dcb05b60b4422140358002004400e800d15620bb417b8501030e03a4154859b010d00be0158135004500ae008800f0056073c7a988fb113e23cc60382af0f46368c20085e50f4e1df417a83c280570004015800f180e1404479804916662a7417e402b801e004400e81d500432a3420082ef05ea216a007c00f004200962c880228043000c0078021003a009447d889f11e600ac32d8da30d4236843d48847093600bc22b88ff0546241c22682ad084600ce765824c805f00442c180e5009900ae0008003004a003c00e850104920d0c47f83ff0cbe241c226802e804b0044010800d038e258445584011742368c165802b0e761a846d081cb0ff234042e081a3102a009403f818280570004015800f804200440198023058e061401a8041001e013616980308083147c008403180de00c201ac001002209040c2801f058e14042c482d303ca02e40dd81f6806700440108f5311f6227c47982af11fe01bc3d3869d05a600c60298114804304d40118021090100be0f28a05010500ae280800100620d9a011c15b1221008628c8021004623cc0088da111f61a8404b88411056227c00e804b11ee026c1a38345005e05cc0ac4023800200440ea8021026a1c642fa801d05a6008c0078d790b5600ec12c804104ca0cdc546402380020b4c03b805303ce07ca010c00100561402008c001046200040118011004223e44af80f9006600d44e585911a4e053201ac6b308cd00ce000895f0046004447c801d006605342de8dd313962664564828c8067000400885911396000447c80231a6a257a011cc69000200444af8481029a00041b980d1139500460008011029a23e4118800117de257a008c00111f2008400e80110002008c6ba80010006196c60389cb048203e46e98c95068e26644be812d06421d4412c82cf06aa091c31d86ef025216ac6c3402380020b4c011895f00ae272c02680d315e209b44cc88d91171008e00081c91a6a272c6658ba505a226e2008c00111f20044118802300a900460008021026a272c00880690ece0382008c001004200d44dc84db026a1c642fa82d3003a257c0088259006601042d585dc806709641328175000600040b8810d0066047c0be841f0a161312020c00300020074227875f00c500d600082d300de014c08a82dd03f5008600089c9003a23e401a8021029a010468189cb01b203ec0748059013e045420f852480b30004010814d003a23e401a80f50083000407480410276027c4e580c115e21d9c1c8807a808300044e4895f0046056c08080d90866043411940218002007401a88f900ba00044e480591396090465c804103c6051401040598002016202ec001006a04d44e5800111f201661188022806b000401a89c911f2079420f8059029a03ec2924059800227240f282d301d200d407b88f9051e04bc0f3806d117207142c489cb009b00045788d3513322ffc4af4035800223e401a814d139203a40f28061083e2cfc4af403580022724015c0e905a607940f382dd0371007600082370056007401a8245000200ac01a8237003a08c4000850119fa000400186f3136a257c07c83470ea206841a6821d009900d6000801d046e00d401582a100b2017401b8057105d0176001865b0de62d841e283c71f3a09dc0e540598002000c00e8237006a071c01b800d005625844558c851ae6257417f815b03960f1c5b0403598d20004015801d046e257c07c8dd3133200d40a685bd02b60a341f08b1b0a4a107c16a40358002257c11b801d0056374c4cc803502be056a01ac001046e257c69a801d8002000c00e802b046e0a8401a809f00b200dc00f82f7024a01741ac83511ea20ecc5b08c81136101666348035800208dc01a800100560a8400e82371c32015609a815a803b000400e80cb00aa01644af405580020074015806b00aa09ca035c00106e60ed41f082be80ab000400e814d0196034200ec001046e00740708359003e25f200ec4810006000411b813502b600ac28086f305ca098c02a800d03aa007c05d895b0606014c00e40558002000c09a815b0de60b94131850b0ef6196c3dd85b70b5622dc4be877700d6115c007854d09b604b43958e9100a901ae000826d09920b8202cc0cb046100ae000802b00b20192030c0fd075e01aa02cc05900a2328c015405d824a01f202cc001005608dc5fa80590002007c04f882f026a08a4058835906a20e747a88a8a80b300045fa802b0082272a02bc18d00ad010600081ad199500ae0008237005600d60a68bef008d00ae000823717ea056c028803503aa00440158ab304c500ae0008237003e09043bb850b0ed616242cd802a806b000411b8bf502b6) (ReplayFast.packedGroup 5 0x3a42dd4017826a00160038fe5000a00461b18006800b00146038005001e002400881cf0f4e2eac39185e48023001c0018da31b421a8432d8519002e004458987f910be2aa400184db01b9005e003851906be22bc025897b13160ac42858553037a0b741f3808d005a3222008c05b000d00160008007000a046c0088009002e3022008c0010a02007c0084005801e00640028009002f1e8c5d5874d1b3e0d12004cb15000d001600c8bf5000e002c0018db50542020428c8b1501d2005c010865f049600742268025012e0014004840f082a30fa012c863101e009450f8152804b002c2358eff043a2c32010caa9000d005e00180070102115c130850b0aa606f409c82dd0a62077c00b84168033003c00c801f839e368c3d18a8b080217943be80c705961e9c2ef84a900f100665fa82a10032007400f8003089a197c07b80e906220794169841f024611a42fb84d51f2212ca00fc007054200fc554401d995a001a00cc003000e00fc22b80f704c2142c2a981bd02720b74298841703720b6c13282828023001c0008003023a26e432f80e9136a03dc0f282d3051e079c036812f024631ac45c87670ace2bc43d187a713321df44db818f13ea21cc0f8400f8002003660480068017052c003c001000e01940054007803e0044006800f003a001c0058359038e2ed400c401d8002000c003800d0022071c0078bb50542092400e834307fe00845d083bd08020bb4005809f06b203a40d682e90812071407783b7074a06c4377869d0f421d24259898a80432a1c005400f8016015c4178011001a00740058ba1077a0d6404c8c3a801b1204003c00700422444008800d001e002c5d582f7121e06b46e54021802200340078007113e23ec0e7802111fe1e8c6d184010bca2a2c3be82ef05ea135c56088268043002c04f8bd30061003e003800b00ae24440068011003a2bc454588f7077a0262003c00d001600440108bb30542027c07481ad001e03642c480068043002c02b800f801a00447a9800e801b003400fcb210015003609a800d001f20bc005400d80220754006801d00410036005812500220ebc620801f1641002e00080110016053401b80c30112011c1f885bd0002000c008800b0186022401b83f1029a011c44f88fb003a003432d8c6f1b461a846d084890046003c2268b3d04f217fc4ee8261092207f431d86ef007612c40fa40238006368c3d4884718de122415689dd021200ca007c3f11b42368c47d86a10f52218c59e81571809003600080110016030c0448037029a011c0cf801d0a0200341a180f705a6079418880e901063eac014873f056a0af415882db05c6)) (q (ReplayFast.packedGroup 4 0x14001800b000e005c00780010cb62cf42998f1100be16bc6378039009e36846d186a113ba17fc0118489064a07f422683470342007407686f50ac201cc0ec817702b900360038cad002e0014003835f001e017c16980010072155c2488261184200541ea83eb07d20034009c2b1011608bc0094015932a001c0028003002e002400780010cb602ac1a381091cee00e4130805f0922155c4578c6f009e36846d186a103fe008c22585431aa21512006c0150832150a000c00500020a8400c805100be003200cc00706be00644ad8995115e25fc3de80168033006c00c401d802e28044cf84ff06461e043aa401b86be001a00cc00500020a8400c813700a100660008005054203dc074831103ca006400d82b501060d0c0aa81188037001c00182d300ce00f402182708033005c000800500be26d445b895f0e06272a00bc027000b00440028591000e3f9400b801b0011005e00b80050b21005e00380171fca001c0058003000a1204004811d0042115c32d85190d422fd45f68b330f46368c0818da105460d143a48133195a343422681fd187d005e0038017042a00245fc8fe4802f000428080e9000e00142c1855d05fa08e40dc8d2e800b0044002800f002e001c001811d039e2e9401040058002005c280800f000a03640048045039e) (q (ReplayFast.packedGroup 3 0x3c0028001004e02542ca8373051a1614004801500562a441a3821518ca1d4c0e6841f003d001e0048031001e000400e800714be0bdc2008005033a0bdc00d88af00161acc4ca4007801200c41698009001e00040138005001a001c15883d507d60fa401980210026005c052802d11a9005e000801d005e14cc0128da11b461a843d4801710c600640ab40178046005a019cb9f002d00c65eb8016800b001402f40039b82000a017cb3d002d002e0058df3000500ae8178016805314dc00140278072005a012cf11002d00866838016803f148c00b401d8cb6000a00cc44d000500560838016800f001c004800d1fca) (ReplayFast.packedGroup 1 0x88001003a003c013800b05ee00147f583f908020674004801515220d1c3a88029000617b2002c00f000a0dcc003400b800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479641 : (runProg 6 (evenMask 217) (s2479641,get4 s2479641 0) p2479641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h30 h44 h58 h59 h60 h64 h84 h92 h110 h122
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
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
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479641 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z819 1),Z4106,(R u1 Z819 1),(R u1 Z819 1)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z2503 57)⟩,⟨⟨Z284,Z3754,Z284,Z284⟩,Z1054,(R u37 Z1873 37),(R u37 Z2710 37)⟩,⟨⟨Z456,Z3949,Z456,Z456⟩,(R u84 Z1209 84),(R u57 Z2070 57),Z2834⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4037 u27 27),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,Z1490,(R u101 Z2322 101),(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z35,Z3385,Z35,Z35⟩,⟨Z883,Z4125,Z883,Z883⟩,Z1723,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u7 Z316 7),Z3896,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1095,(R u101 Z1901 101),Z2755⟩,⟨⟨Z483,Z3967,Z483,Z483⟩,Z1235,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2869⟩,⟨⟨(R u7 Z716 7),Z4054,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1535,(R u110 Z2375 110),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3491,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z908,Z4146,Z908,Z908⟩,Z1756,Z2621⟩,⟨⟨(R u7 Z341 7),Z3914,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1127,(R u110 (R u101 Z1940 101) 110),Z2777⟩,⟨⟨Z535,Z4003,Z535,Z535⟩,Z1288,Z2201,Z2908⟩,⟨⟨Z764,Z4071,Z764,Z764⟩,Z1556,Z2406,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3633,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u92 (R u84 Z1001 84) 92),Z1825,(R u60 Z2658 60)⟩,⟨⟨(R u1 Z398 1),Z3930,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1169 71),Z2034,Z2798⟩,⟨⟨Z609,Z4020,Z609,Z609⟩,(R u92 (R u84 Z1431 84) 92),Z2267,(R u121 Z2940 121)⟩,⟨⟨Z791,Z4088,Z791,Z791⟩,Z1589,(R (R (R Z2459 u46 46) u64 64) u176 176),Z3298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3328,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z833 u145 145),Z4113,(R Z833 u145 145),(R Z833 u145 145)⟩,(R u92 Z1638 92),(R u121 Z2523 121)⟩,⟨⟨Z289,Z3813,Z289,Z289⟩,Z1064,(R u37 Z1880 37),(R Z2722 u181 181)⟩,⟨⟨Z460,Z3953,Z460,Z460⟩,(R u84 Z1215 84),(R u57 Z2083 57),Z2841⟩,⟨⟨Z680,(R Z4041 u27 27),Z680,Z680⟩,Z1496,(R u110 Z2361 110),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3412,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z892 84),Z4131,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1729,Z2586⟩,⟨⟨(R u71 Z321 71),Z3902,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1102 u30 30) u150 150),(R u37 Z1908 37),Z2762⟩,⟨⟨Z487,Z3971,Z487,Z487⟩,(R u57 Z1253 57),(R u110 Z2150 110),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u7 Z725 7),Z4058,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1540,(R u110 Z2380 110),(R u110 Z3192 110)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3505,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z938 u20 20) u27 27),Z4151,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,Z1763,Z2642⟩,⟨⟨(R u71 Z364 71),Z3918,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1135 7),(R u37 (R u7 Z1973 7) 37),Z2783⟩,⟨⟨Z544,Z4007,Z544,Z544⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2220,(R u57 Z2923 57)⟩,⟨⟨Z771,Z4075,Z771,Z771⟩,Z1568,Z2414,Z3254⟩⟩,⟨⟨⟨Z182,Z3645,Z182,Z182⟩,(R u92 (R u84 Z1010 84) 92),(R (R Z1839 u44 44) u164 164),Z2674⟩,⟨⟨(R u65 Z431 65),Z3936,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1175 71),Z2052,Z2803⟩,⟨⟨Z628,Z4024,Z628,Z628⟩,Z1447,(R u37 Z2287 37),(R u121 Z2944 121)⟩,⟨⟨Z797,Z4092,Z797,Z797⟩,Z1594,(R u110 Z2463 110),Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3357,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),Z4117,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u37 (R u1 Z1672 1) 37),Z2537⟩,⟨⟨(R Z295 u69 69),Z3821,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1073 u69 69),(R u101 Z1889 101),(R u101 Z2736 101)⟩,⟨⟨Z470,Z3958,Z470,Z470⟩,(R u84 Z1221 84),(R u121 Z2102 121),Z2853⟩,⟨⟨(R u110 Z693 110),(R Z4045 u27 27),(R u110 Z693 110),(R u110 Z693 110)⟩,Z1527,(R u110 Z2367 110),(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3427,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z899,Z4135,Z899,Z899⟩,Z1737,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z330 71),(R Z3906 u27 27),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1106,(R u37 Z1915 37),Z2767⟩,⟨⟨Z497,Z3975,Z497,Z497⟩,(R u121 Z1270 121),(R Z2167 u122 122),Z2887⟩,⟨⟨(R u71 Z742 71),Z4063,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1544,Z2386,(R Z3206 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3545,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z947 84),Z4157,(R u84 Z947 84),(R u84 Z947 84)⟩,Z1791,Z2646⟩,⟨⟨(R u71 Z369 71),Z3922,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1145 7),(R u101 (R u71 Z1999 71) 101),Z2790⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z4011,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,(R Z1339 u122 122),Z2251,(R u57 Z2927 57)⟩,⟨⟨Z775,Z4080,Z775,Z775⟩,Z1580,Z2427,Z3259⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3666,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z1019 84),Z1848,(R u84 Z2680 84)⟩,⟨⟨Z444,Z3941,Z444,Z444⟩,Z1186,Z2056,Z2808⟩,⟨⟨Z641,Z4028,Z641,Z641⟩,(R (R Z1470 u30 30) u157 157),(R u110 (R u101 Z2304 101) 110),(R u121 Z3038 121)⟩,⟨⟨Z802,Z4096,Z802,Z802⟩,Z1600,Z2471,(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3375,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z871,Z4121,Z871,Z871⟩,(R u101 (R u65 Z1698 65) 101),Z2554⟩,⟨⟨(R u7 Z311 7),Z3854,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1080,(R u101 Z1895 101),(R u101 Z2745 101)⟩,⟨⟨Z477,(R Z3963 u27 27),Z477,Z477⟩,(R u84 Z1225 84),Z2117,Z2859⟩,⟨⟨(R u7 Z707 7),Z4050,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1531,(R u110 Z2371 110),(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3446,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z904 84),Z4140,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1752,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u7 Z335 7),Z3910,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1123,(R u110 (R u101 Z1936 101) 110),Z2771⟩,⟨⟨Z523,Z3999,Z523,Z523⟩,(R u121 Z1277 121),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2891⟩,⟨⟨(R u71 Z749 71),Z4067,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1550,Z2394,Z3231⟩⟩,⟨⟨⟨Z141,Z3608,Z141,Z141⟩,⟨Z958,Z4163,Z958,Z958⟩,Z1817,Z2650⟩,⟨⟨(R u1 Z389 1),Z3926,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1158 71),Z2025,Z2794⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4016,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u92 (R u84 Z1422 84) 92),Z2258,(R u121 Z2936 121)⟩,⟨⟨Z780,Z4084,Z780,Z780⟩,Z1584,Z2435,Z3263⟩⟩,⟨⟨⟨Z261,Z3690,Z261,Z261⟩,(R Z1046 u5 5),Z1867,(R u84 Z2689 84)⟩,⟨⟨Z452,Z3945,Z452,Z452⟩,Z1202,Z2060,Z2817⟩,⟨⟨Z652,Z4033,Z652,Z652⟩,Z1475,(R u101 Z2313 101),Z3105⟩,⟨⟨Z810,Z4102,Z810,Z810⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z2490 57),Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3324,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z821 1),Z4108,(R u1 Z821 1),(R u1 Z821 1)⟩,(R u92 Z1633 92),(R u57 Z2506 57)⟩,⟨⟨Z285,Z3756,Z285,Z285⟩,Z1056,(R u37 Z1874 37),(R u37 Z2712 37)⟩,⟨⟨Z457,Z3950,Z457,Z457⟩,Z1210,(R u57 Z2074 57),Z2836⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z4038 u27 27),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,Z1493,(R u110 Z2356 110),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3386,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z884,Z4128,Z884,Z884⟩,Z1724,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3897,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1097 u30 30) u150 150),(R u101 (R Z1904 u69 69) 101),Z2757⟩,⟨⟨Z484,Z3968,Z484,Z484⟩,(R u57 Z1242 57),(R (R (R Z2142 u46 46) u58 58) u170 170),Z2875⟩,⟨⟨(R u7 Z719 7),Z4055,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1536,(R u110 Z2376 110),(R (R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z909,Z4147,Z909,Z909⟩,Z1757,Z2633⟩,⟨⟨(R u7 Z342 7),Z3915,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1128,Z1958,Z2778⟩,⟨⟨Z538,Z4004,Z538,Z538⟩,Z1296,Z2217,Z2909⟩,⟨⟨Z765,Z4072,Z765,Z765⟩,Z1557,Z2408,Z3239⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3635,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u92 (R u84 Z1004 84) 92),Z1831,Z2659⟩,⟨⟨(R u1 Z401 1),Z3931,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u71 Z1171 71),Z2035,Z2799⟩,⟨⟨(R Z620 u5 5),Z4021,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u92 (R u84 Z1434 84) 92),(R Z2272 u124 124),(R u121 Z2941 121)⟩,⟨⟨Z794,Z4089,Z794,Z794⟩,Z1590,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3299⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3351,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z843 65),Z4114,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1656,(R u121 Z2525 121)⟩,⟨⟨Z290,Z3816,Z290,Z290⟩,Z1067,(R u37 Z1883 37),(R u101 Z2729 101)⟩,⟨⟨Z462,Z3954,Z462,Z462⟩,Z1217,(R u121 Z2093 121),Z2843⟩,⟨⟨(R u110 Z682 110),(R Z4042 u27 27),(R u110 Z682 110),(R u110 Z682 110)⟩,Z1497,(R u110 Z2362 110),(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3415,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z894 84),Z4132,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1732,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z322 71),Z3903,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1103,(R u37 Z1909 37),Z2764⟩,⟨⟨Z488,Z3972,Z488,Z488⟩,(R u57 Z1254 57),Z2152,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u71 Z736 71),Z4059,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1541,Z2382,(R u110 Z3198 110)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3506,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z942 u20 20) u27 27),Z4152,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,Z1765,Z2643⟩,⟨⟨(R u71 Z366 71),Z3919,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1137 7),(R u37 (R u7 Z1974 7) 37),Z2784⟩,⟨⟨Z546,Z4008,Z546,Z546⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2221,(R u57 Z2924 57)⟩,⟨⟨Z772,Z4077,Z772,Z772⟩,Z1569,Z2415,Z3256⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3661,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u92 (R u84 Z1011 84) 92),(R (R Z1842 u44 44) u164 164),Z2676⟩,⟨⟨Z436,Z3937,Z436,Z436⟩,Z1177,Z2053,Z2804⟩,⟨⟨Z631,Z4025,Z631,Z631⟩,Z1463,(R u37 Z2290 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z798,Z4093,Z798,Z798⟩,Z1595,(R u110 Z2464 110),Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3359,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,Z4118,Z859,Z859⟩,(R u37 (R u1 Z1677 1) 37),Z2541⟩,⟨⟨(R u7 Z303 7),Z3823,(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z1075 u69 69),(R u101 Z1890 101),(R u101 Z2738 101)⟩,⟨⟨Z472,Z3959,Z472,Z472⟩,Z1222,(R u121 Z2106 121),Z2855⟩,⟨⟨(R u110 Z694 110),(R Z4046 u27 27),(R u110 Z694 110),(R u110 Z694 110)⟩,Z1528,(R u110 Z2368 110),(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3430,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z901 84),Z4136,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1749,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z331 71),Z3907,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1107,(R u101 Z1932 101),Z2768⟩,⟨⟨Z500,Z3976,Z500,Z500⟩,(R u121 Z1271 121),Z2170,Z2888⟩,⟨⟨(R u71 Z745 71),Z4064,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1545,Z2388,Z3211⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3547,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z948 84),Z4158,(R u84 Z948 84),(R u84 Z948 84)⟩,Z1799,Z2647⟩,⟨⟨(R u71 Z370 71),Z3923,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1146 7),(R u101 (R u71 Z2000 71) 101),Z2791⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4012,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u92 Z1374 92),Z2253,(R u57 Z2928 57)⟩,⟨⟨Z776,Z4081,Z776,Z776⟩,Z1581,Z2430,Z3260⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3668,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1023,Z1851,(R u84 Z2683 84)⟩,⟨⟨Z446,Z3942,Z446,Z446⟩,Z1191,Z2057,Z2811⟩,⟨⟨Z644,Z4029,Z644,Z644⟩,(R (R Z1471 u30 30) u157 157),(R u110 (R u101 Z2307 101) 110),(R u121 Z3039 121)⟩,⟨⟨Z804,Z4099,Z804,Z804⟩,Z1604,(R u110 Z2472 110),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3380,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,Z4122,Z873,Z873⟩,(R u101 (R u65 Z1703 65) 101),Z2560⟩,⟨⟨(R u7 Z312 7),Z3866,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1083,(R u101 Z1896 101),Z2748⟩,⟨⟨Z479,Z3964,Z479,Z479⟩,(R u84 Z1226 84),Z2126,Z2862⟩,⟨⟨(R u7 Z710 7),Z4051,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1532,(R u110 Z2372 110),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3469,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z905 84),Z4141,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1753,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u7 Z337 7),Z3911,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1124,(R u101 Z1937 101),Z2772⟩,⟨⟨Z526,(R Z4000 u27 27),Z526,Z526⟩,(R u121 Z1279 121),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2903⟩,⟨⟨(R u71 Z751 71),Z4068,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1552,Z2395,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z156,Z3610,Z156,Z156⟩,⟨Z961,Z4164,Z961,Z961⟩,Z1818,(R u60 Z2652 60)⟩,⟨⟨(R u1 Z392 1),Z3927,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1163 71),Z2028,Z2795⟩,⟨⟨(R u92 Z589 92),(R Z4017 u27 27),(R u92 Z589 92),(R u92 Z589 92)⟩,(R u92 (R u84 Z1425 84) 92),Z2260,(R u121 Z2937 121)⟩,⟨⟨Z785,Z4085,Z785,Z785⟩,Z1585,Z2444,Z3292⟩⟩,⟨⟨⟨Z264,Z3694,Z264,Z264⟩,(R Z1049 u5 5),Z1868,(R u84 Z2692 84)⟩,⟨⟨Z453,Z3946,Z453,Z453⟩,(R Z1203 u20 20),Z2061,Z2824⟩,⟨⟨Z653,(R Z4034 u27 27),Z653,Z653⟩,Z1478,(R u101 Z2316 101),(R u57 Z3106 57)⟩,⟨⟨Z811,Z4103,Z811,Z811⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z2493 57),Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3325,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),Z4110,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1634,(R u121 Z2516 121)⟩,⟨⟨Z287,Z3757,Z287,Z287⟩,Z1058,(R u37 Z1875 37),(R u37 Z2714 37)⟩,⟨⟨Z458,Z3951,Z458,Z458⟩,Z1212,(R u57 Z2076 57),Z2837⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4039 u27 27),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,Z1494,(R u110 Z2358 110),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3388,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z887 u20 20),Z4129,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1726,Z2573⟩,⟨⟨(R u71 Z319 71),Z3898,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1098 u30 30) u150 150),Z1905,Z2758⟩,⟨⟨Z485,Z3969,Z485,Z485⟩,(R u57 Z1244 57),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u7 Z722 7),Z4056,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1538,(R u110 Z2377 110),(R (R (R (R Z3183 u30 30) u46 46) u58 58) u190 190)⟩⟩,⟨⟨⟨Z87,Z3500,Z87,Z87⟩,⟨Z910,Z4148,Z910,Z910⟩,Z1758,Z2637⟩,⟨⟨(R u7 Z343 7),Z3916,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1129,(R u37 (R u7 Z1962 7) 37),Z2780⟩,⟨⟨Z540,Z4005,Z540,Z540⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2218,Z2910⟩,⟨⟨Z768,Z4073,Z768,Z768⟩,Z1562,Z2409,Z3245⟩⟩,⟨⟨⟨Z180,Z3641,Z180,Z180⟩,(R u92 (R u84 Z1005 84) 92),Z1834,(R u60 Z2661 60)⟩,⟨⟨(R u65 Z418 65),Z3932,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1172 71),Z2049,Z2800⟩,⟨⟨(R Z621 u5 5),Z4022,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u92 (R u84 Z1437 84) 92),(R Z2273 u124 124),(R u121 Z2942 121)⟩,⟨⟨Z795,Z4090,Z795,Z795⟩,Z1591,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),Z4115,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1659,(R u121 Z2529 121)⟩,⟨⟨Z291,Z3818,Z291,Z291⟩,(R Z1070 u69 69),(R u37 Z1885 37),(R u101 Z2732 101)⟩,⟨⟨Z465,Z3955,Z465,Z465⟩,(R u84 Z1219 84),(R u121 Z2096 121),Z2847⟩,⟨⟨(R u110 Z685 110),(R Z4043 u27 27),(R u110 Z685 110),(R u110 Z685 110)⟩,Z1498,(R u110 Z2365 110),(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3424,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z895,Z4133,Z895,Z895⟩,Z1734,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z327 71),Z3904,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1104,(R u37 Z1911 37),Z2765⟩,⟨⟨Z493,Z3973,Z493,Z493⟩,(R u121 Z1265 121),Z2158,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u71 Z739 71),Z4060,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1542,Z2383,(R u110 Z3200 110)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3519,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z944 84),Z4154,(R u84 Z944 84),(R u84 Z944 84)⟩,Z1773,Z2644⟩,⟨⟨(R u71 Z367 71),Z3920,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1139 7),(R u101 (R u71 Z1988 71) 101),Z2786⟩,⟨⟨Z547,Z4009,Z547,Z547⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2222,(R u57 Z2925 57)⟩,⟨⟨Z773,Z4078,Z773,Z773⟩,(R Z1574 u27 27),Z2418,Z3257⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3663,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u92 (R u84 Z1014 84) 92),(R (R Z1843 u44 44) u164 164),(R u84 Z2677 84)⟩,⟨⟨Z440,Z3938,Z440,Z440⟩,Z1182,Z2054,Z2805⟩,⟨⟨Z635,Z4026,Z635,Z635⟩,(R (R Z1468 u30 30) u157 157),(R u37 Z2291 37),(R u121 Z3036 121)⟩,⟨⟨Z799,Z4094,Z799,Z799⟩,Z1597,(R u110 Z2465 110),Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,Z4119,Z864,Z864⟩,(R u37 (R u1 Z1678 1) 37),Z2548⟩,⟨⟨(R u7 Z304 7),Z3824,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1076,(R u101 Z1891 101),(R u101 Z2740 101)⟩,⟨⟨Z473,Z3961,Z473,Z473⟩,Z1223,(R u121 Z2109 121),Z2856⟩,⟨⟨(R u110 Z696 110),(R Z4048 u27 27),(R u110 Z696 110),(R u110 Z696 110)⟩,Z1529,(R u110 Z2369 110),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3443,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z902 84),Z4138,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1750,(R Z2593 u122 122)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3908,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1108,(R u110 (R u101 Z1933 101) 110),Z2769⟩,⟨⟨(R Z514 u27 27),Z3978,(R Z514 u27 27),(R Z514 u27 27)⟩,(R u121 Z1274 121),Z2183,Z2889⟩,⟨⟨(R u71 Z746 71),Z4065,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1546,Z2389,Z3225⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3550,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z950 84),Z4160,(R u84 Z950 84),(R u84 Z950 84)⟩,Z1813,Z2648⟩,⟨⟨Z386,Z3924,Z386,Z386⟩,(R u7 Z1148 7),Z2011,Z2792⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4013,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1393,Z2254,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z777,Z4082,Z777,Z777⟩,Z1582,Z2432,Z3261⟩⟩,⟨⟨⟨Z189,Z3670,Z189,Z189⟩,Z1028,Z1865,Z2685⟩,⟨⟨Z450,(R Z3943 u27 27),Z450,Z450⟩,Z1196,Z2058,Z2813⟩,⟨⟨(R Z647 u69 69),Z4030,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1472 u30 30) u157 157),(R u110 (R u101 Z2310 101) 110),(R u121 Z3040 121)⟩,⟨⟨Z807,Z4100,Z807,Z807⟩,Z1606,Z2486,(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3382,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z881,Z4123,Z881,Z881⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u7 Z314 7),Z3868,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1088,(R u101 Z1898 101),Z2753⟩,⟨⟨Z481,Z3965,Z481,Z481⟩,(R u84 Z1227 84),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z2863⟩,⟨⟨(R u7 Z713 7),Z4052,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1533,(R u110 Z2373 110),Z3158⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3488,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z906 84),Z4143,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1754,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u7 Z339 7),Z3912,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1125,(R u101 Z1938 101),Z2773⟩,⟨⟨Z529,Z4001,Z529,Z529⟩,(R u121 Z1280 121),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2906⟩,⟨⟨Z758,Z4069,Z758,Z758⟩,Z1553,Z2401,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z159,Z3613,Z159,Z159⟩,⟨Z969,Z4167,Z969,Z969⟩,Z1819,Z2653⟩,⟨⟨(R u1 Z395 1),Z3928,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u71 Z1165 71),Z2029,Z2796⟩,⟨⟨Z594,Z4018,Z594,Z594⟩,(R u92 Z1426 92),Z2262,(R u121 Z2938 121)⟩,⟨⟨Z787,Z4086,Z787,Z787⟩,Z1586,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3293⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3696,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1051,Z1869,Z2700⟩,⟨⟨Z454,Z3947,Z454,Z454⟩,(R Z1205 u20 20),Z2064,Z2830⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z4035 u27 27),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,Z1485,(R u101 Z2317 101),(R u57 Z3110 57)⟩,⟨⟨(R u1 Z814 1),Z4104,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u57 Z2497 57),Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3327,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z825 1),Z4112,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u92 Z1637 92),(R u121 Z2519 121)⟩,⟨⟨Z288,Z3810,Z288,Z288⟩,Z1060,(R u37 Z1879 37),(R u37 Z2716 37)⟩,⟨⟨Z459,Z3952,Z459,Z459⟩,(R u84 Z1213 84),(R u57 Z2080 57),Z2839⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z4040 u27 27),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,Z1495,(R u110 Z2359 110),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3390,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z891 84),Z4130,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1728,Z2579⟩,⟨⟨(R u71 Z320 71),Z3901,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1100 u30 30) u150 150),(R u37 Z1906 37),Z2760⟩,⟨⟨Z486,Z3970,Z486,Z486⟩,(R u57 Z1245 57),(R u110 Z2148 110),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u7 Z723 7),Z4057,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1539,(R u110 Z2379 110),(R (R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z88,Z3501,Z88,Z88⟩,⟨Z917,Z4149,Z917,Z917⟩,Z1760,Z2641⟩,⟨⟨(R u7 Z344 7),Z3917,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1132 7),(R u37 (R u7 Z1971 7) 37),Z2781⟩,⟨⟨Z541,Z4006,Z541,Z541⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2219,Z2911⟩,⟨⟨Z770,Z4074,Z770,Z770⟩,Z1563,Z2411,Z3253⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3644,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u92 (R u84 Z1007 84) 92),Z1837,(R u60 Z2664 60)⟩,⟨⟨(R u65 Z424 65),Z3935,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1174 71),Z2051,Z2801⟩,⟨⟨(R Z625 u5 5),Z4023,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R u92 Z1443 92) u124 124),Z2276,(R u121 Z2943 121)⟩,⟨⟨Z796,Z4091,Z796,Z796⟩,Z1592,(R u110 Z2462 110),Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),Z4116,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2532 121)⟩,⟨⟨Z293,Z3820,Z293,Z293⟩,(R Z1072 u69 69),(R u37 (R Z1888 u5 5) 37),(R u101 Z2734 101)⟩,⟨⟨Z467,Z3956,Z467,Z467⟩,(R u84 Z1220 84),(R u121 Z2100 121),Z2850⟩,⟨⟨(R u110 Z687 110),(R Z4044 u27 27),(R u110 Z687 110),(R u110 Z687 110)⟩,Z1499,(R u110 Z2366 110),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3425,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z897,Z4134,Z897,Z897⟩,Z1735,Z2590⟩,⟨⟨(R u71 Z328 71),(R Z3905 u27 27),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1105,(R u37 Z1912 37),Z2766⟩,⟨⟨Z494,Z3974,Z494,Z494⟩,(R u121 Z1268 121),(R u110 Z2161 110),Z2886⟩,⟨⟨(R u71 Z740 71),Z4061,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1543,Z2385,(R u110 Z3204 110)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3524,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z945 84),Z4156,(R u84 Z945 84),(R u84 Z945 84)⟩,Z1787,Z2645⟩,⟨⟨(R u71 Z368 71),Z3921,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1143 7),(R u101 (R u71 Z1997 71) 101),Z2788⟩,⟨⟨Z557,Z4010,Z557,Z557⟩,(R u92 Z1317 92),Z2250,(R u57 Z2926 57)⟩,⟨⟨Z774,Z4079,Z774,Z774⟩,(R Z1579 u27 27),Z2420,Z3258⟩⟩,⟨⟨⟨Z185,Z3665,Z185,Z185⟩,(R u92 (R u84 Z1016 84) 92),(R (R Z1844 u44 44) u164 164),Z2679⟩,⟨⟨Z443,Z3939,Z443,Z443⟩,Z1184,Z2055,Z2806⟩,⟨⟨Z637,Z4027,Z637,Z637⟩,(R (R Z1469 u30 30) u157 157),(R (R Z2299 u46 46) u173 173),(R u121 Z3037 121)⟩,⟨⟨Z800,Z4095,Z800,Z800⟩,Z1598,Z2469,(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3373,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z869,Z4120,Z869,Z869⟩,(R u101 (R u65 Z1692 65) 101),Z2551⟩,⟨⟨(R u7 Z306 7),Z3825,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1077,(R u101 Z1892 101),(R u101 Z2742 101)⟩,⟨⟨Z476,Z3962,Z476,Z476⟩,Z1224,Z2112,Z2858⟩,⟨⟨Z699,(R Z4049 u27 27),Z699,Z699⟩,Z1530,(R u110 Z2370 110),(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3445,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z903 84),Z4139,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1751,Z2594⟩,⟨⟨Z334,Z3909,Z334,Z334⟩,Z1121,(R u101 Z1934 101),Z2770⟩,⟨⟨(R Z519 u27 27),Z3979,(R Z519 u27 27),(R Z519 u27 27)⟩,(R u121 Z1276 121),Z2188,Z2890⟩,⟨⟨(R u71 Z748 71),Z4066,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1547,Z2392,Z3227⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3551,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z952 84),Z4161,(R u84 Z952 84),(R u84 Z952 84)⟩,Z1814,(R u60 Z2649 60)⟩,⟨⟨Z387,Z3925,Z387,Z387⟩,(R u7 Z1149 7),Z2022,Z2793⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4015,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u92 Z1421 92),Z2256,(R u121 Z2935 121)⟩,⟨⟨Z778,Z4083,Z778,Z778⟩,Z1583,Z2434,Z3262⟩⟩,⟨⟨⟨Z247,Z3689,Z247,Z247⟩,Z1030,Z1866,(R u84 Z2686 84)⟩,⟨⟨Z451,Z3944,Z451,Z451⟩,Z1197,Z2059,Z2815⟩,⟨⟨(R Z651 u69 69),Z4032,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1474,(R u110 (R u101 Z2311 101) 110),(R u121 Z3041 121)⟩,⟨⟨Z809,Z4101,Z809,Z809⟩,Z1614,Z2488,Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3384,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z882,Z4124,Z882,Z882⟩,Z1712,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u7 Z315 7),Z3895,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1089,(R u101 Z1899 101),Z2754⟩,⟨⟨Z482,Z3966,Z482,Z482⟩,Z1228,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z2866⟩,⟨⟨(R u7 Z714 7),Z4053,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1534,(R u110 Z2374 110),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3489,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z907,Z4145,Z907,Z907⟩,Z1755,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u7 Z340 7),Z3913,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1126,(R u110 (R u101 Z1939 101) 110),Z2776⟩,⟨⟨Z532,Z4002,Z532,Z532⟩,Z1282,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2907⟩,⟨⟨Z761,Z4070,Z761,Z761⟩,Z1555,Z2404,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3632,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u92 (R u84 Z998 84) 92),Z1822,(R u60 Z2655 60)⟩,⟨⟨(R u1 Z396 1),Z3929,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1167 71),Z2031,Z2797⟩,⟨⟨Z599,Z4019,Z599,Z599⟩,(R u92 (R u84 Z1428 84) 92),Z2264,(R u121 Z2939 121)⟩,⟨⟨Z788,Z4087,Z788,Z788⟩,Z1588,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3294⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3752,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1053,Z1870,(R u37 Z2703 37)⟩,⟨⟨Z455,Z3948,Z455,Z455⟩,Z1206,(R u57 Z2067 57),Z2833⟩,⟨⟨(R (R Z674 u46 46) u142 142),(R Z4036 u27 27),(R (R Z674 u46 46) u142 142),(R (R Z674 u46 46) u142 142)⟩,Z1487,(R u101 Z2320 101),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z817 1),Z4105,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2499 57),Z3322⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479641 ok2479641)
