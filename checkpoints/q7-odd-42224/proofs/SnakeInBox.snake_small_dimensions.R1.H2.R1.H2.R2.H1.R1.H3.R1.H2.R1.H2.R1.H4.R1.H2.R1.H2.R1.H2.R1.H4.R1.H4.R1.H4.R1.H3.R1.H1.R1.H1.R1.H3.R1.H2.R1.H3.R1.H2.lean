import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2483391 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16107724912) (lf 286739) (lf 286739)) (lf 130304812884139) (lf 120960574849172) (lf 141304224653533)) (node (lf 7674638256168252833928) (lf 1387137825643986964) (lf 140202833862815) (lf 3309867)) (node (lf 981871590655615122) (lf 69823216705591) (lf 15906726115) (lf 3506557)) (node (lf 125905692565667) (lf 745549) (lf 132507192107217) (lf 12080144436))) (node (node (node (lf 10000375941) (lf 14362992726) (lf 10000375941) (lf 10000375941)) (lf 11879702695) (lf 712777) (lf 141304358756543)) (node (lf 99516339626131) (lf 135801968320663) (lf 1153045214564941984) (lf 3195211)) (node (lf 8117414157133615890572) (lf 105015911309471) (lf 139104396091627) (lf 12885426183)) (node (lf 10847144907794593103878) (lf 14027432133) (lf 1007715) (lf 13087719478))) (node (node (node (lf 24740957888517) (lf 126458065109076) (lf 24740957888517) (lf 24740957888517)) (lf 106114751783085) (lf 1810525) (lf 141304224686305)) (node (lf 12282159251) (lf 105015911211163) (lf 1876069) (lf 3514795)) (node (lf 15100813471) (lf 141300197630113) (lf 9298240007368016167084) (lf 15436144742)) (node (lf 15637815461) (lf 1827023) (lf 17114783975) (lf 13893058618))) (node (node (node (lf 1302663) (lf 138553766936676) (lf 1302663) (lf 1302663)) (lf 3691421747) (lf 139103322218653) (lf 3162383)) (node (lf 10067542152) (lf 106115557138605) (lf 1612345298024710182) (lf 3375473)) (node (lf 12013838499) (lf 55531042054213) (lf 140203907735727) (lf 100067101294636)) (node (lf 102815948431523) (lf 14430150867) (lf 16980599003) (lf 138551351017536)))) (node (node (node (node (lf 1335429) (lf 1695816) (lf 1335429) (lf 1335429)) (lf 130303739076749) (lf 122609976533143) (lf 1153060609606910172)) (node (lf 12013707411) (lf 103366241173652) (lf 9371954918371161129118) (lf 3375413)) (node (lf 10478164982626875818004) (lf 69823216672799) (lf 16846282987) (lf 3408255)) (node (lf 15369347237) (lf 1695949) (lf 132507191877809) (lf 13893009460))) (node (node (node (lf 13221666949) (lf 15302516836) (lf 13221666949) (lf 13221666949)) (lf 12819226795) (lf 794697) (lf 9445881521099734106334)) (node (lf 12147990677) (lf 1107986125593821334) (lf 1859683) (lf 3342667)) (node (lf 10805829783) (lf 140200551833775) (lf 139104127639725) (lf 1105992)) (node (lf 12282355879) (lf 14832738501) (lf 1666398938913718322) (lf 116560447045686))) (node (node (node (lf 95118293049477) (lf 123159664394326) (lf 95118293049477) (lf 95118293049477)) (lf 132504104607919) (lf 68725718556701) (lf 1157564759124345056)) (node (lf 14429905047) (lf 9224227824150619963546) (lf 1603340847750348836) (lf 3424613)) (node (lf 15100813469) (lf 9445602264933595480224) (lf 9298240007367613317292) (lf 98966515908636)) (node (lf 127555161342116) (lf 62127843418129) (lf 16577781943) (lf 125356808634426))) (node (node (lf 1695919) (lf 3959840803) (lf 9298167940976811344028) (lf 3293455)) (node (lf 32437673631771) (lf 139101174472877) (lf 9076870068535266394278) (lf 3359091)) (node (lf 15235113123) (lf 125908377247941) (lf 140203773452463) (lf 11543314476)) (node (lf 129204361715875) (lf 14430134419) (lf 17114816699) (lf 647235)))) (node (node (node (node (lf 1335443) (lf 15301640264) (lf 1335443) (lf 1335443)) (lf 8707655931444491223180) (lf 1108003719927611542) (lf 1153060608667254972)) (node (lf 7748434236364146507923) (lf 1499191) (lf 123710025212113) (lf 3359031)) (node (lf 121508719763613) (lf 106115691405471) (lf 68727060930667) (lf 10470088732)) (node (lf 99517413499013) (lf 1794255) (lf 141303419347153) (lf 125356405981236))) (node (node (node (lf 1122439) (lf 16107823216) (lf 1122439) (lf 1122439)) (lf 16040583343) (lf 14967087323) (lf 9445881518900173848766)) (node (lf 14295670933) (lf 450613) (lf 106993846205060452603936802) (lf 3195219)) (node (lf 12819095707) (lf 9371810785588483047582) (lf 139104396091597) (lf 14227767303)) (node (lf 127005875364007) (lf 14832738445) (lf 2023603) (lf 126456051843126))) (node (node (node (lf 647185) (lf 138552827412566) (lf 647185) (lf 647185)) (lf 106114751766673) (lf 123709890977949) (lf 3227907)) (node (lf 7896026205551422750854) (lf 106115557187757) (lf 1062977070778040516) (lf 3408231)) (node (lf 15100813457) (lf 680003) (lf 69826572574823) (lf 10469572636)) (node (lf 1400875) (lf 132506252353681) (lf 8389615723) (lf 12885549120))) (node (node (lf 9731940489) (lf 12148170899) (lf 1826911) (lf 3195163)) (node (lf 10404368998033204142098) (lf 139100905971869) (lf 9076870067985174806694) (lf 3449251)) (node (lf 55528894275619) (lf 1026932878448541828) (lf 9372022478413690945710) (lf 117659287601196)) (node (lf 1053944579064430763) (lf 5704933445) (lf 208915598884972) (lf 14228676692)))) (node (node (node (node (lf 4630814725) (lf 17046683720) (lf 4630814725) (lf 4630814725)) (lf 3288719403) (lf 5839167561) (lf 1720444884832075838)) (node (lf 46732801187861) (lf 105015642841239) (lf 123709890896033) (lf 3277119)) (node (lf 6936696433977169445004) (lf 140200686117047) (lf 68727060930605) (lf 12080701492)) (node (lf 8412526040113556504708) (lf 1925339) (lf 9445818464107210014896) (lf 139650057355316))) (node (node (node (lf 9731907717) (lf 17047347326) (lf 9731907717) (lf 9731907717)) (lf 62126769446957) (lf 14967070931) (lf 141304359002305)) (node (lf 7822230220957683957892) (lf 11585104751532957909034) (lf 15772475619) (lf 3277151)) (node (lf 14966841503) (lf 106115691421857) (lf 139104127590573) (lf 15033491552)) (node (lf 15637733541) (lf 778319) (lf 1859795) (lf 105565599039546))) (node (node (node (lf 1187975) (lf 131956428636256) (lf 1187975) (lf 1187975)) (lf 16174686353) (lf 139103322218709) (lf 3350935)) (node (lf 10805747849) (lf 103916399665309) (lf 1062977070777794724) (lf 3244399)) (node (lf 1335331) (lf 1728707) (lf 140203907735787) (lf 123155772080156)) (node (lf 10994736874783114616866) (lf 1728595) (lf 8523833435) (lf 123158187999296))) (node (node (lf 14026940553) (lf 12550824099) (lf 123710025195735) (lf 3211559)) (node (lf 120409073885339) (lf 9298010295745849426076) (lf 16175145189) (lf 3391869)) (node (lf 11611185315) (lf 4899528773) (lf 1657386792661942320) (lf 139649520484396)) (node (lf 11068532859376786243596) (lf 120960574963908) (lf 141304224768237) (lf 15301640259))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16913031292) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 130304812916909) (lf 1761367) (lf 141304224653501)) (node (lf 1812127763) (lf 103915996995749) (lf 140202699612375) (lf 3326251)) (node (lf 981886983952629915) (lf 69823216705583) (lf 16846266603) (lf 3539325)) (node (lf 125906229436579) (lf 745551) (lf 132507192107185) (lf 13087703092))) (node (node (node (lf 11074117765) (lf 15033172047) (lf 11074117765) (lf 11074117765)) (lf 12819243183) (lf 6510256201) (lf 140204578824383)) (node (lf 117108525670547) (lf 855784546461073558) (lf 9445746397716005126304) (lf 3244363)) (node (lf 6375596059) (lf 140200551866551) (lf 132507057873069) (lf 12886007872)) (node (lf 11745419427) (lf 14832771277) (lf 1007667) (lf 12214403126))) (node (node (node (lf 95117487743109) (lf 131955623329876) (lf 95117487743109) (lf 95117487743109)) (lf 132503030849709) (lf 68725718605853) (lf 141304224686273)) (node (lf 14429642899) (lf 7010609527555859234970) (lf 1603340847750594628) (lf 3309923)) (node (lf 123708011454623) (lf 869299194305052832) (lf 8855504637150434525356) (lf 16107233392)) (node (lf 15637717129) (lf 1958095) (lf 17114783959) (lf 116560715481146))) (node (node (node (lf 1433735) (lf 131956831289446) (lf 1433735) (lf 1433735)) (lf 3959857203) (lf 139103053717709) (lf 3211535)) (node (lf 10738647176) (lf 106115557138589) (lf 1612349146650951718) (lf 3408241)) (node (lf 15235063971) (lf 55530236715013) (lf 140203773485287) (lf 102266124582956)) (node (lf 129204227498147) (lf 14698586323) (lf 16980598971) (lf 139650862661696)))) (node (node (node (node (lf 1597573) (lf 14227767368) (lf 1597573) (lf 1597573)) (lf 130304812884109) (lf 1108007568553951430) (lf 1153060609606910140)) (node (lf 14161191059) (lf 99517749035156) (lf 9371950412022486253726) (lf 3424565)) (node (lf 10478164982626875768844) (lf 96111964126363120197550110) (lf 16040943787) (lf 3441023)) (node (lf 12148056197) (lf 1679555) (lf 141303419347177) (lf 116560312827956))) (node (node (node (lf 13221798021) (lf 15435874383) (lf 13221798021) (lf 13221798021)) (lf 16040452267) (lf 1794139) (lf 9445881521099734106302)) (node (lf 14295474325) (lf 1107989974220062870) (lf 6913040483) (lf 3490125)) (node (lf 12819112095) (lf 140200551833759) (lf 139104396091621) (lf 647175)) (node (lf 15503581351) (lf 15906480325) (lf 2056439) (lf 117659958689846))) (node (node (node (lf 112711552966797) (lf 125358687682646) (lf 112711552966797) (lf 112711552966797)) (lf 12953460909) (lf 68725718491165) (lf 1157564758318907584)) (node (lf 100615985488019) (lf 9224218816401005428890) (lf 130307766132963) (lf 3457381)) (node (lf 106113677893777) (lf 1153027620231053472) (lf 1957999) (lf 100066027552796)) (node (lf 127554490237064) (lf 62127843385361) (lf 16577650871) (lf 126456320278586))) (node (node (lf 927837191354318982) (lf 12282405043) (lf 9298167940976811278492) (lf 3326223)) (node (lf 32437539397651) (lf 139101174472861) (lf 8781695141208057757862) (lf 3424627)) (node (lf 8338730055520019054755) (lf 117111747289221) (lf 8855513644349823500462) (lf 11543371820)) (node (lf 129205167055019) (lf 14698569875) (lf 16846250171) (lf 1597519)))) (node (node (node (node (lf 1597587) (lf 15435874376) (lf 1597587) (lf 1597587)) (lf 8707709976289488486540) (lf 1108007568553853078) (lf 2089087)) (node (lf 1220629) (lf 4228309031) (lf 141302345490653) (lf 3522871)) (node (lf 121506572181645) (lf 140200686117051) (lf 68727060930661) (lf 11543085063)) (node (lf 125906229502117) (lf 1925327) (lf 141303419347121) (lf 126455917625396))) (node (node (node (lf 1237127) (lf 16912449615) (lf 1237127) (lf 1237127)) (lf 8781505959783715651750) (lf 14832853203) (lf 9408965512754617893054)) (node (lf 99516339626117) (lf 532535) (lf 15504023779) (lf 3342675)) (node (lf 14966579355) (lf 9371806279240076607646) (lf 139104396091565) (lf 14228185172)) (node (lf 8486322024707295297670) (lf 15906480269) (lf 2056419) (lf 131953610063926))) (node (node (node (lf 647199) (lf 139652339056726) (lf 647199) (lf 647199)) (lf 132504104607917) (lf 139103053766869) (lf 3285391)) (node (lf 10805764245) (lf 106115557187741) (lf 1062977070778040484) (lf 3424615)) (node (lf 15101075617) (lf 811075) (lf 69826572574767) (lf 10469629980)) (node (lf 32438747504683) (lf 1080987069898670284) (lf 8389615707) (lf 13893107776))) (node (node (lf 10805715085) (lf 12550856883) (lf 69825498701911) (lf 3522845)) (node (lf 87421711769747) (lf 139100905906333) (lf 132506789404901) (lf 3187075)) (node (lf 55528894341157) (lf 56630687899719) (lf 1974385) (lf 123156845821996)) (node (lf 1053944579064422562) (lf 121510330785941) (lf 208915598884956) (lf 14362001475)))) (node (node (node (node (lf 10000343173) (lf 14227767375) (lf 10000343173) (lf 10000343173)) (lf 3154468903) (lf 712789) (lf 1720444884831944766)) (node (lf 10537312403) (lf 100617327796375) (lf 141302345474209) (lf 3350935)) (node (lf 8117288054694580748428) (lf 140200686117039) (lf 68726792429613) (lf 12214255623)) (node (lf 1368103) (lf 1053962173398220994) (lf 9445818464107209818288) (lf 102266795671606))) (node (node (node (lf 9731907717) (lf 117661971955796) (lf 9731907717) (lf 9731907717)) (lf 62125695672337) (lf 14967070875) (lf 141304358904033)) (node (lf 1237015) (lf 11585104751532957909018) (lf 15504007331) (lf 3293535)) (node (lf 10625756967207516225552) (lf 141300197744829) (lf 130307497500845) (lf 15301640199)) (node (lf 11879637129) (lf 909391) (lf 1859763) (lf 13087752250))) (node (node (node (lf 1302673) (lf 138553498501216) (lf 1302673) (lf 1302673)) (lf 132504104607889) (lf 123709890928797) (lf 3449251)) (node (lf 87970997764232) (lf 139100906021045) (lf 1892455) (lf 3260783)) (node (lf 2886000675) (lf 1859779) (lf 132507192090799) (lf 126454307012636)) (node (lf 96218878664867) (lf 5704933395) (lf 8523833403) (lf 125357211287616))) (node (node (lf 11879587985) (lf 12550824083) (lf 140202833862875) (lf 3227943)) (node (lf 102815008776339) (lf 9298023808193998979228) (lf 131957033582820) (lf 3416479)) (node (lf 12148056227) (lf 5436416071) (lf 1657386792527724592) (lf 100067638165556)) (node (lf 97318390292645) (lf 120960574963860) (lf 141304224768189) (lf 15302418532))))) (node (node (node (node (node (lf 1106053) (lf 17047249022) (lf 1106053) (lf 1106053)) (lf 103915460010125) (lf 5839151175) (lf 141304224522429)) (node (lf 10134659219) (lf 103915996881045) (lf 140202699612319) (lf 3522861)) (node (lf 981886983952621714) (lf 69823216705567) (lf 15906726059) (lf 3359103)) (node (lf 12148121765) (lf 876623) (lf 141303419363561) (lf 12080185396))) (node (node (node (lf 13221601413) (lf 15034081376) (lf 13221601413) (lf 13221601413)) (lf 16040468655) (lf 794709) (lf 140204310388927)) (node (lf 117110136283283) (lf 1107989974220161190) (lf 1153045214564843680) (lf 3260747)) (node (lf 6375858207) (lf 140200551866543) (lf 139104127639781) (lf 1597575)) (node (lf 12282290339) (lf 15906513101) (lf 811091) (lf 12214460470))) (node (node (node (lf 95118293082253) (lf 138552693194836) (lf 95118293082253) (lf 95118293082253)) (lf 12953460911) (lf 68725987057749) (lf 141304224555201)) (node (lf 12282224791) (lf 9224227824150620029098) (lf 1603340847750594596) (lf 3375461)) (node (lf 10805813393) (lf 1153027620231151792) (lf 9298240007368015970476) (lf 16912539772)) (node (lf 15637815433) (lf 1712209) (lf 17114783927) (lf 117660227125306))) (node (node (node (lf 1433759) (lf 138553901154406) (lf 1433759) (lf 1433759)) (lf 3959873587) (lf 139103053717661) (lf 3244303)) (node (lf 10738630792) (lf 139101174472885) (lf 128108608413863) (lf 3457393)) (node (lf 11476983971) (lf 55530505150469) (lf 131407411994799) (lf 105564659515436)) (node (lf 129205167038635) (lf 14295916691) (lf 17114816747) (lf 589891)))) (node (node (node (node (lf 1204359) (lf 14362001480) (lf 1204359) (lf 1204359)) (lf 6936768500368374268044) (lf 999917328870719638) (lf 1153060609606779068)) (node (lf 10403111059) (lf 846776247694688404) (lf 1843297) (lf 3473717)) (node (lf 121506572230805) (lf 106115691405495) (lf 9224444023324234498218) (lf 3473791)) (node (lf 15369412773) (lf 1794253) (lf 132507057856721) (lf 117659824472116))) (node (node (node (lf 188423) (lf 15436734566) (lf 188423) (lf 188423)) (lf 12819226791) (lf 6376087579) (lf 9445881521099733975230)) (node (lf 12147925125) (lf 9076653868811560468630) (lf 6778806307) (lf 3244369)) (node (lf 14966595743) (lf 7084410014100092207262) (lf 132507057823949) (lf 1105999)) (node (lf 15503646887) (lf 13758931085) (lf 2023651) (lf 123157516910646))) (node (node (node (lf 918820095555379332) (lf 126458199326806) (lf 918820095555379332) (lf 918820095555379332)) (lf 11879686289) (lf 123709890978005) (lf 1157563658807279808)) (node (lf 118209782145171) (lf 9224227823600260169882) (lf 130307766132933) (lf 3539301)) (node (lf 123708011454621) (lf 1153027620096835744) (lf 62129856929895) (lf 105563585773596)) (node (lf 127555161342088) (lf 101553310987325458780586000) (lf 2056315) (lf 13087801408))) (node (node (lf 1187857) (lf 12550840499) (lf 9298154428528259072156) (lf 3227927)) (node (lf 50029725442067) (lf 103915996946589) (lf 9076843046387410583718) (lf 3473779)) (node (lf 1351717) (lf 125908377182341) (lf 9372026984762365821102) (lf 13892943916)) (node (lf 837765199746654370) (lf 8043744303020015894674) (lf 16846119099) (lf 1695939)))) (node (node (node (node (lf 1597603) (lf 16107044936) (lf 1597603) (lf 1597603)) (lf 8707709974640019669132) (lf 9076798001593970114710) (lf 69826438225983)) (node (lf 29139004465171) (lf 11437260579116744491030) (lf 123710025212065) (lf 3359035)) (node (lf 121508719730837) (lf 106115691372719) (lf 62129722662957) (lf 11543830572)) (node (lf 125905692565637) (lf 1794243) (lf 132507057660081) (lf 131953475846196))) (node (node (node (lf 1368199) (lf 16913129596) (lf 1368199) (lf 1368199)) (lf 1450033) (lf 16846135515) (lf 141304359002353)) (node (lf 117110136348821) (lf 532533) (lf 15772459235) (lf 3359067)) (node (lf 12819095703) (lf 1581121) (lf 132507057627309) (lf 14362001415)) (node (lf 11879637157) (lf 663631) (lf 2056403) (lf 138550679928886))) (node (node (node (lf 647215) (lf 125359358771296) (lf 647215) (lf 647215)) (lf 12953460881) (lf 121510733455517) (lf 3293443)) (node (lf 10134659209) (lf 139101174472891) (lf 1044961022799544484) (lf 3457383)) (node (lf 123708011454609) (lf 1614019) (lf 110620845065368920025317422) (lf 13892812828)) (node (lf 32438613270563) (lf 1008921229322190992) (lf 8389615675) (lf 116561118134336))) (node (node (lf 10805715081) (lf 12282388643) (lf 69825364451359) (lf 3277089)) (node (lf 102815008792731) (lf 7084401006900703232156) (lf 15638257893) (lf 3219847)) (node (lf 55528357404677) (lf 963883583311200390) (lf 1657386792662171728) (lf 125355869110316)) (node (lf 1417261) (lf 117112149942421) (lf 1711436586065690716) (lf 14362894422)))) (node (node (node (node (lf 11074084997) (lf 14228774996) (lf 11074084997) (lf 11074084997)) (lf 7449468971) (lf 6510272585) (lf 1720444884026638398)) (node (lf 12147925139) (lf 105015642742935) (lf 1153045214564942032) (lf 3547567)) (node (lf 8117414157133615939732) (lf 140200686117023) (lf 110016824868412175078228012) (lf 12214919222)) (node (lf 56628540203047) (lf 5436448837) (lf 9445818464106941382832) (lf 105565330604086))) (node (node (node (lf 1122437) (lf 123159530176596) (lf 1122437) (lf 1122437)) (lf 11215908654132681342992) (lf 14698569883) (lf 141304358904001)) (node (lf 10256777031044682629126) (lf 105016045559979) (lf 15772442787) (lf 3318163)) (node (lf 106113677910173) (lf 141300197744817) (lf 139104127393965) (lf 15301927012)) (node (lf 15637815463) (lf 1712335) (lf 1728691) (lf 12482838586))) (node (node (node (lf 1433745) (lf 139653010145376) (lf 1433745) (lf 1433745)) (lf 8855301943827497320592) (lf 139103322218701) (lf 3547567)) (node (lf 87970997764232) (lf 103916399599773) (lf 1612349146651181126) (lf 3285391)) (node (lf 11208532131) (lf 1613893) (lf 140203907735783) (lf 138548935098396)) (node (lf 102816082665643) (lf 6107619411) (lf 17114833147) (lf 126456722931776))) (node (node (lf 14027071633) (lf 6863008549520194945170) (lf 140202833862871) (lf 3309863)) (node (lf 120409073868947) (lf 1564735) (lf 7449960491) (lf 3441021)) (node (lf 15369281699) (lf 5436416069) (lf 132507192107241) (lf 102266661453876)) (node (lf 130304007577771) (lf 117112082825364) (lf 139105067180253) (lf 15435874371))))) (node (node (node (node (node (lf 1204357) (lf 647240) (lf 1204357) (lf 1204357)) (lf 130304812884133) (lf 6376054855) (lf 139104127525053)) (node (lf 10403094675) (lf 103366241173668) (lf 8265145767599913156766) (lf 3178801)) (node (lf 1286173) (lf 69823216672815) (lf 16040943843) (lf 3383707)) (node (lf 11611185285) (lf 12175328519692063703106) (lf 141303419363505) (lf 12080242740))) (node (node (node (lf 11074183301) (lf 15301640271) (lf 11074183301) (lf 11074183301)) (lf 11745452199) (lf 696393) (lf 140203773386943)) (node (lf 10537312389) (lf 1107989974220161174) (lf 1153045214430625952) (lf 3293515)) (node (lf 10805829787) (lf 140200551866527) (lf 130307900350637) (lf 589831)) (node (lf 15503515811) (lf 14027432077) (lf 811059) (lf 13893025846))) (node (node (node (lf 112711552868493) (lf 139652204838996) (lf 112711552868493) (lf 112711552868493)) (lf 16174686383) (lf 68725987057693) (lf 141303419248833)) (node (lf 14429708439) (lf 9224227824150620029082) (lf 1603336999258325028) (lf 3391845)) (node (lf 12953329821) (lf 1153027620231151776) (lf 9298226494919463764140) (lf 17046757502)) (node (lf 96768164659336) (lf 62127843418185) (lf 16577781975) (lf 123157785346106))) (node (node (node (lf 1695903) (lf 139653412798566) (lf 1695903) (lf 1695903)) (lf 3691405331) (lf 8265136760400524181660) (lf 3260687)) (node (lf 1269787) (lf 106115557073053) (lf 9076870068535266394310) (lf 3482023)) (node (lf 12013887651) (lf 97926090784102505085681668) (lf 140203773485231) (lf 13087637548)) (node (lf 102816082649251) (lf 14698602707) (lf 17114816731) (lf 1597512)))) (node (node (node (node (lf 1335431) (lf 15033172040) (lf 1335431) (lf 1335431)) (lf 8707709976289488486564) (lf 1108007568553951382) (lf 1139548160517701820)) (node (lf 14161240211) (lf 103366241058964) (lf 6510338129) (lf 3522869)) (node (lf 88521223348365) (lf 106115691405487) (lf 1941613) (lf 3539327)) (node (lf 15369281669) (lf 1925325) (lf 132507057856689) (lf 123157382692916))) (node (node (node (lf 319495) (lf 16107044943) (lf 319495) (lf 319495)) (lf 16040452263) (lf 104576584825608357357961242) (lf 9445881521099197104318)) (node (lf 14295408773) (lf 4362526773) (lf 6913024035) (lf 3342673)) (node (lf 10671579287) (lf 9371810785588751483038) (lf 132507057823917) (lf 1695879)) (node (lf 127005875298467) (lf 15906611405) (lf 2023635) (lf 125356540198966))) (node (node (node (lf 918828892453707908) (lf 131955757547606) (lf 918828892453707908) (lf 918828892453707908)) (lf 16174686381) (lf 139103322218715) (lf 3195139)) (node (lf 118209782210711) (lf 106115557187765) (lf 130307497435301) (lf 3359079)) (node (lf 12953329809) (lf 565315) (lf 69826572574827) (lf 13087506460)) (node (lf 127555161325704) (lf 132506252353741) (lf 8523849851) (lf 12885491776))) (node (node (lf 5436219409) (lf 12148170915) (lf 9298167940976408625308) (lf 3326231)) (node (lf 50031738724379) (lf 139100905971885) (lf 9076870068535266164902) (lf 3252619)) (node (lf 55528357404707) (lf 954875284410613892) (lf 9372026984762097385646) (lf 116559775957036)) (node (lf 1053937981860438178) (lf 1744981) (lf 2072701) (lf 14227767363)))) (node (node (node (node (lf 873787397950718084) (lf 16912449608) (lf 873787397950718084) (lf 873787397950718084)) (lf 8707709976289488437388) (lf 6510272597) (lf 1720444884832075870)) (node (lf 29139004465157) (lf 105015642841255) (lf 141302345474257) (lf 3522875)) (node (lf 121508719730829) (lf 106115691372703) (lf 68727060930637) (lf 12080021511)) (node (lf 125906229436549) (lf 1925315) (lf 9445818464107210014928) (lf 138550545711156))) (node (node (node (lf 1630343) (lf 17046683727) (lf 1630343) (lf 1630343)) (lf 62125695688749) (lf 14832853147) (lf 141304359002337)) (node (lf 117110136283269) (lf 1531963) (lf 15369789603) (lf 3211615)) (node (lf 14966579351) (lf 106115691421873) (lf 139104127590605) (lf 14362402902)) (node (lf 11208532105) (lf 647239) (lf 2056371) (lf 139650191573046))) (node (node (node (lf 9961593105864873607174) (lf 126458870415456) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16174817457) (lf 123709890928845) (lf 3326211)) (node (lf 10805764233) (lf 103916399665325) (lf 1062975421309026468) (lf 3195245)) (node (lf 8265006124671624773776) (lf 1630403) (lf 132507192090855) (lf 116558702215196)) (node (lf 58827831877675) (lf 1080978823360118928) (lf 8523833451) (lf 117660629778496))) (node (node (lf 11879456905) (lf 12282388627) (lf 105784551419033653416149022) (lf 3162407)) (node (lf 102814874558611) (lf 9298023808194401632412) (lf 16175145191) (lf 3375485)) (node (lf 55528894275589) (lf 1035941177349128326) (lf 1657386792662171696) (lf 126455380754476)) (node (lf 59926672416805) (lf 121510330671253) (lf 208915598770268) (lf 15033983072)))) (node (node (node (node (lf 13221568645) (lf 14362001487) (lf 13221568645) (lf 13221568645)) (lf 11879702699) (lf 794711) (lf 141304358887615)) (node (lf 14295408787) (lf 135802505322647) (lf 1013431976714698912) (lf 3227973)) (node (lf 8117414157133615939724) (lf 105015911309487) (lf 132507057873125) (lf 12483354682)) (node (lf 10846928735012479320070) (lf 100344827939109294114897932) (lf 9445818463007429755056) (lf 12214362166))) (node (node (node (lf 1187977) (lf 125358553464916) (lf 1187977) (lf 1187977)) (lf 11879702701) (lf 9224371956933029675162) (lf 141304358772929)) (node (lf 10671546515) (lf 138001394393259) (lf 8634112179769926238370) (lf 3342687)) (node (lf 12953329823) (lf 141300197728433) (lf 9298240007368016167116) (lf 15435874311)) (node (lf 11879620745) (lf 1695943) (lf 1126035161941164210) (lf 12482895930))) (node (node (node (lf 1695889) (lf 131956697071716) (lf 1695889) (lf 1695889)) (lf 1466419) (lf 123709890863261) (lf 3383707)) (node (lf 10738647188) (lf 139100906021037) (lf 1612349146651181094) (lf 3309935)) (node (lf 11476967587) (lf 55530505183301) (lf 132507192058031) (lf 98967589650476)) (node (lf 129204361732267) (lf 102157552558725185994768402) (lf 16980599019) (lf 131954281152576))) (node (node (lf 14027202705) (lf 1482805) (lf 123710025162911) (lf 3195179)) (node (lf 837756402579759250) (lf 69823350956091) (lf 16040960235) (lf 3473789)) (node (lf 99517413499043) (lf 647245) (lf 141303419363565) (lf 105565196386356)) (node (lf 130303739125925) (lf 990909030104334484) (lf 139105067180221) (lf 15436636262))))))
set_option maxRecDepth 524288 in
private def p2483391 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x63414349bb875a135a4dcc4f309a526de06682a88d471a8c1c349b58956130a4d9c0c9082126c60c484d2935f032415349ad8bba20e43a385b70b560ac415a87b70fc6032448282a7062e01ac0a789ab807e038a4d4c5dd134f109c40c49a585fa08d41a149a381ae071a352c1a50549194e1c386530d492686113816503e525fe25984f512fd267e4c2818f0396134c26a83ab003e0dba32fc1410cbd267606482a901be038c4cdc01b116d266606482a89293175418089490be1265e27a81c8932b0fd41b742cd898a16842f8412f8b7e0b341f1812f0201262e229898a932709cc18682c6886f021c21b81009323053c12a834a91d70b3c47546998cce1b7434c498f80f601aa0cac1950302005a4c3c5b5130d26361b483f893170f8c1ff48cd85ca23324c4c2e50c19261e1fc85df0bc20da41cd4985831e0db426a4983818a01aa44bc8970d2926061f183f892ff05f4269497d848e01aa4bdc0af07f924be2ee892e92f3096c124806a92ef109c3a8497580f60894035497388521d424b8c4ab098925be2e785f08cb3098c14086590be125b609880fe92d7176c15c49699086190441e4967828e05243ec49598496256248ec153123925964ae806b01ea0c84163495d83ba25724b1c087051125862a88574919b18e4466495f896e134a350c6a1070d257618f82c491bf237c39c495b8b8a0a9a192c325064e01aa45bc275116d25660bc81c692af07841654955815611944a9c3e107f52446187891092a31094412447388e6186a49fc127058e0b2c095893e929f08fc035494d86460a9a4a5c5df0bc20e6a4a4c61b128f22fc37b494586360c7403548d3839a05740e746cf91a61b3a4a1c30d054d25060d4806a927f08a4035493d8966134249dc53909a524e629584d2926f061412781ce926b0eac1d48608926706b40e549318bba1822497c55d0c5524b62f482cc9257106c3c649298b9e146c2f849278baa17ca492c5ad09a5248e15385ab058d24861708286923f1b9c37f491d8c8a0d3248dc41b0fad24660d282750551131e25584c6922f0c642e2862a922b226c2634913841a083c1d9804c92230c4403549058352241418a890f8b620aaa486c0171217069413a82a29213088c483c12b00d5241618a82a28ce709140d481cc8cbb19743394903848a01aa480c6e30d8f1bec36348ff839e07340ae819891fb05ec14348fb86260b1a47cc26f050d23de172828691eb0f8c1fd48e98b7212dc47483fc91e709c404e828891e3092c0c281c691df027c07048ed8dea19fa475c26d050d1fc63f8801691d3027c00b48e787ca024243cc7e70e5221e2364c6f10d911eee3dd871f002d239631b87d891c7063414748e18fb6054c42a48df82a6038a46ec2570b31236e2e1862891b3095c2ce48d78266040246ac0b10b620a22469c7070dc12346180861a919f015c1c386630dea1a82466c5dd0c15232e22c83fa91930f8420848c7913a1b8a462c8bf0dc1230e13880a505111b4e37886d29183030415346938cba1a4a45fc7070e0922f61438289014a21e245dc5e30b7d22e625984f509d122de13b801691671194307468f8cba1a3a452c3e10815225e38386f69123027c1f283fa910b106c406468b8e521f9c05880ad013a005c25b84d50d16134a441c4490be51a2e1d5836e8cbf054403546259122205c345855d10261ca440487e706ee15642b088970f46229415987cf04ae22cc312831d0626220c03587bd09f2053c2ea826510220d3425582e10ed2146c2f888850dee102c32f83d90dd31ba42d448b391660d2a45ac0b1051d229644b88a50f4522ce09f814f00d522c60cd81c6915f05940d948ad84ae0722442c80d0e5220243f3888510e2106c035880b0286129425083cf089a0e6a441c31d04ae01ac01f8882912f1a2c2ae872910121f9c1bb85610b8a225c31646598cb21bf2454c2170426057c0f9489d8df61be244bc8090e520cac03585c5113a225a450c18d0515227639487e704b200fc44e829d01c6104c0a88870913b09ac15488a1038d22463458559113a171431287a3112222961588784912322442c188a4912320243f388910c11229645282b30f9d22961728344913b1a2c2ae872910121f9c2ac85610c5a227445286090c1a15f42c085830a5614c417282db073622a43d1832b00d609ac39487e7007e073c25f887911570fac2df48a985220cb40958131094610fc40783e31125229e38386ce914b1f9c404855911211a463838690914713e412c81cf00f2167a25fc163097d228606088788217032440641098216042402080eb01d2227e00180570c9e1bd4331489d8c5a225e44b878491371a3444cc6e70d95224644888951126203a44bc2b505621f3c18c87a2912b114c231839a912710944054891889e11741cd488f80b60174196465180060e1c32886ef0d45223620d880a91171164304488985ca182a443c39908d91a2e314862f0b861ca4404868b0f9e0c7418d806b110b21c41e881550949220e0e681cf02ba06ca345c6290b8a196e15987a28cb3196c34546578006196432b48818baa17c243fc24f0b31198633086f30d0d21f60c2821690f70614143487982f6062c00b487789ee06b40e64875872e005a439c83b083e20f2438c86d10df2124210880e90db107c435c429101921a638e82b30e45) (ReplayFast.packedGroup 6 0x19fe2a884df8956137a333c5cb0192038c06f899b054d193e18c863f069514fe23e84a085930b2402b43978b8a17a4319430b8cce0c2a0cac1ab0465045e3278002820b00ec0e340e7940e000429f82e706860d342f780e71456284418a8317008a279c08f809b014e04141c68399072a22a400b8195008a0c6433f40e785ce0d0c158830d12221e8402289e7022e039c04d80a7072d1a5e24f88248a7f0f041de849f12a10656323853f032a08340b28695807e256233fc5ef0c921644318467183c6083a331c69d0d2d16263838694872f18c44f78189069a16441d28017072e14fa27ec07b1211125e126894e892712dc0b544698b4e13121d8c5890c5d0b0638386e8822f0b7402289e70426026c0538a3281e317ac16240e785ba047c160820c80030fbc2f781171456039c3b287670e2a1db400080f10df2095412283b100d622dc062842d807a038a1d8c7650eda1c5412a83b1128103c63b6871504aa2842000c0010bde0fbc234876d0e2a09fc078849709360ec41a08a1112820d0c13982f88763172c50b4341807e18c407283b10042013a078c00107de17bc13f86f906961bec1a64001885a124c1a08441020e00043b687150ece095412280f100d6026c05380c51219124e220810700020fbc2f786f90686045406f80c9142d10b6220810700020fbc2f786f906960d1c08a87670e2a1db42f783ef0df203c612a824500d6031406d803d037622dc15140018eda1c543b5871305fa0c641868a110ef21d8c03685cf04c6249c37b87070d2a1c144b582bb0c3227a427e821d024610b402b86630dea19c433f80f100020762073ca2b01ce281c1258492946b172c06782a6943716dc3164a0b886a10c431646af941618b40d485b70549124e2f783ef0d3211a437c8a350696124c13f83ef1436109c20d84138fce20342e586af01920ddc2094a3584fe0fbc2f786f914361a6450885ef07de1be401f84270836042e08580e293eb15842cd40e7945627e4503824b01cd0e06064840c82331f044fa40e785ce05341a182e7029a110417e834d092e0e0413185d5124e1bdc383869505760ae407381d1023201140898a348233175408c8213041a024c287816d0cb10e0618687c10e3e0e045084a3581ca037c01880c91422106c4104a3383c2005a518c03f01b528be27c859e945b109c3de4a2b856228a621387a2944f18f42ae8598944b171c45c4a238a5e062426c4a2180ba016c1994a1f8ac618aa50ec3c1077a1292206c40d0b5e104a50dc00d0066001401880b901b928662e785f28d330e241c8846c8ccf1a6402b42c98dba199a161c2c90b6e0b0a237c42508dd285e20d8770942b041c2364a13817e037a501c0c3081d0e060228630822f0e0450381f507de17bc13f8257084e10944048729101e1be4323834d0696045c4ce4941854e0a940628940822f095c0a9830d062a0c5c17c806b022e0f4431846fb861a0be237cc14702a611a21c0c381084e20521c0ca03088214642fb86f70df21c1c37d87050dc6284c20d8519084e109440c8727100e0e044094a138836109c21287cf0e521f9c406880f02a61abc4cec2b10f451abe2e3899c8cd710cc218840a8703173c2a886170c3215d42bb812500de08dc02b866b0d361afc357847707020f32508c317062a01aa507c5b50c51283612a890294171714317862d078616dc28482a5035a15aa195c329065601aa502c0c901c526760d6899c940727e4501863f140d280e50289f91406109c0fa85ef04fe1f3c24c8a0904aa00fc4c8834d01ca0c4c08a82f894130e8c1ebc3bd07ad28164fc81f5140e054c5028255048a106c25283c108fa120439b806a940b17bc13f815306960d3418982f9022e18c450283c10949280e4fc81f50bde09fc31d8a0704ae28240a9834b069a0c4c17c845f022e18c450283c30726166c50185468c6300fc040462f8c6216ac3174a0984ae18ec2f7827f077a0f4424c8a0586960d34189831b063a0be403581151409281e21387ce910f0e3c44349f9884a27e2501c63d04ae0d3408a8a03140b00cc01880da940718f412b84f913fe0d2c18e831b00d6280601f80e493ff0f0c1de859c93fb146c28c885e93f7007c0e3446f88362122234c46f071a11a24fcc427101d27de12b834a93eb1c7c03549f3896612d42b849f18a1607ba4f7c17903c208324f6c1e102d527ae14e81cc93d3173c30d49e7808a0514090469f8dde1a7a4f2c2b10f39278e2e084bb0b7d27862d585310c11277e208841307ce12224eec3b10099276e2ea89d9888e17ca354c6a9070d275e2d783f893ab114c21f490785520a9c116890693a70a8c0db828a939f0a2c2de83fc936b0b8c14749ad8d9613121b0c361136915ee2f888c70af5247e128824100d5198611e866100ad1b2e48f86ca9353144c2f848bd8b6e1d1c402894b135226b42fd88bd108d26b62ee8799103226b44c3c42110a522562ee88390bbe20144d48847112a261a4e3c66300ad270e1d0859e929717744028839129626a442389cf0fc620642ef88951386271a4e8c4ab09b9270e0a989c2939f17744e782b50f31273e2ee89a9108e16d441c85df100a22544e6c0b107f5272e17280b10511226e44d8280939316d41fd49c7885221724e2c5b507f1270e2da84a707420fe24e0c133020926fe10f81f0937b)) (q (ReplayFast.packedGroup 6 0x282c0a58628952f10a43de4a958aba170431481390c552a4e06c828a9523144c4b747638ec6146c3e4493f927e186252ec51314b92a3e4028551127d2a3605584009517251c4f44a898ba617ca50dc129025a286a543c5110ba217c2542c5530a9e233a541c01b004e072a30fc61f04620cba540c18d09a529fe289857a93a315444e84a7d8d9617da53dc0b1139d29e6170889e9437286c1534a77900a168426e49df881a10444ef85bd027228d2535ca6b09a127361f089cc94e7175c5394a7587c20fe2539c5d9119d29c6370857894df12e42df4a6d88a60fea535c02b06dd2916367857892071784229860c8d9f1b3c26e414b863615aa09ec14b148a284409e89030689052e0a58a6984aa0d32533c12d0915299617289bc94c30a2c4e7827104de2982531c4b309d924e627c893894c30db41aa4a5f844e05940f7497d84b225f252ec8bd09850b5e0c2826d05ae0a1a4a1c2731285260e01483708363284415282a70362260a52dc26b055129662e580c91191295e13a827706a929562e18a5388fa2292528c617118a15d2527c96f118f231c2bb4a4d91321bfc2f84a4b8be2231c2ba4a4984a60b841a64a4185c2290235ec1970d79291e135828a948b28441a34a4387d609c42df4a41868e0d3412889448d630f3423b86b10d71028605980a10ddd220e2ea8882947f15642f28628947b0eec1db84a9096613744154a3b8b9212ec0d784e89243064c4904a39860218624adc54f0c311fe618c895a8e77209c3fc873b119d28de1f385be92bb0d344ae8346946712dc26b4a2b906a005400580130dd51c1e40e870690bf14ac30446c390be1b0a50bc7f70a621f7a00bc5330a7a005a42fc52b0a6e005e41880150016004c00b46c390be20a4298801500161b0a4f9c5df0bc21fea183c309060e271a4f8c26b0511279e31c864510b9239647287e293ab0ed41dd8578933f0d641ad85be933719143218858932b0bf440248239046190441745398a72183a4bac3bb0772185a4b2c5db0606154c30c419183220a3a17fc2ff116d257618b897892a311c44a7c5510c2d23a64748708927f23142bb492d8bbe1494307470780161c1a491c34d068e0c5c48f47f78fa61fda3fac00b0fe9243629b85250ff511ce2ed82ff08e51fee3c487fa921313fc2b548fb8f4e005400580130dcd23a636384c4917b24042bb48b78bb6201244fc26b050d21ce112856a900b154430c4803895613823ddc00b0f75200617485330c211b0e00986c28fff1e24308860d0a4214c42f087fb802a004c00586dc8fef0054009800b0dc905fe137817f050d000e001868103b11eee00a80130f751fd600a80130da91c1e00a87068fe31ae41e647ed83a6227a3f5c4d509a60eac1b747e78b82158c27347cd861a0b443d0c24b068503c60f080f100291e0e3a788248ef3202421488248ecf17b421f474f883e20823a3c40d081e171c1bb4745896a16fa3a1c273064624b239ec27b04f20e52388c5ed0e220b1a39cc273064617a4162473380760202396c5e911f51c9613c82ca8e2b16d41fe44ef8b7a0ffa275c4eb0b5a13ba388c0fd07291c1e00986ee8deb0d541ff41dd83ba078435a806a8de70b7443946598baa1962378c0610ef1005e3a180168ddb1ce437646eb8e8a1baa373c71d0dcd1b9639186e48dbb1c6436e46ef8e661fc236dc7370db51b5e3a086d68dab1c4436a46c38e7a1b0a360c7470d811af638a86bc8d771ca435d45558bc215521efc02907bd0e6e397839a8d371cb434d4357806e0d5a34bc0350d2d0dd61df837486ef0efc1bb46b58e5e1ad21cdc7250735005600a839a8017002c1cd401380260e6a00bc801002d1bb63fb80168dd7200c00b46e78f42005a372c7cd002d1b763c180168db71fd400b46d78ffe005a36ac74f002d1b0e3fd80168d83201400b46bd8ece005a35dc7e7002d1ad63f680168d371fac00b4395872a005a1abc357002d0d661ac801687170e2c00b435586aa005a1adc35b002d1a0e34d86828cdf1a6c33743878d7a0e1a02bc6bd00ad000e35e80028d671af435d46b18dba1b6a33dc6ef0cf519b6377866c8ccb1bd433246a18dea1a8208bc6f5022d1a7637a86d68cef1bcc33b46858d3a1a12334c6f10cd10e7e360839e8d571b9c37246a78dce1b52217c707085d16a637685a88cd31bac2d444b18d8612c2217c6b5085d0d4635983508ccb1ac41a8439f8d560e7a1c3c6a7070d015e33480568cab199402b40038caa000a457c00b133d21ce13989648ef3019c49f471386b623a2382c273124515561f189d487bf0d544ca419f84e62572017c02f033d068601781a086a30d441ef44b186a612c223bc3bb0aa90f361dc847686cf0d3c1b340bd876a0f32016c02d01791bee1e189f2872f0c8c1cb46f9878625d21b7c35506dd0f561de83d487a70ef41e940d18066034234bc227115d15ae1e1856a836700d40d9446f88de21ca244c3c109110fb61ac83ec86e30d541b8456d878615b22b7c3c30add12fe1ad84be89170f0424544878782121a1bac35706e915c61e1857086ef0d5c1bb4667845627c221bc5dd11790436086843688270f041de869681cf281c00080e7084e26743a884490836109c4fc864f1032173c2f986f70e0e1c1420987e70cce2032209c2fd13d211c424f83bd08251ba618c863d0695) (q (ReplayFast.packedGroup 6 0xefc1c883930712095c404810d05d60b943aa878904c605cc26286cd0d1e0a0415880990f4e207452c8169884220820b3c0850d69043648e877880bf019c2f1816702d21e2413682cb00be190c4c4810d0511017e0b4878904da0a1c0bd805e82d30ad43e9825703fd059e16a82db11e21f4a02fc7d30bc60ad43c4826d05960a1c0c589630d69012e418839100d20e4c025801703e207bc0b3815f00be163c0b481ff8ef20ad43e982d51239017e1de83c311b2017c3e941698f120b6c143405f856a2b843c4404b906201a41c9838900be07bc2a3800902ce057c0b481fd0fa613e415a8789051602c402541fd83ba059627c825713fd017e41881fd00be27fc0b281dd8c8e1de20b2c20103fe05940f087d3042a0774478c2b50f11077613688f080bf20c40b2805f09b60772478c28d014a1c9605b86b483bb162c10081fd03fe07840ee8ab30fa60ad43c4828f0a930274198c0ad0d69077610081ff0f4e1a5c15982b10e4a1f4a02fc83102ca0e4c1c4882d0662151c0ff81fd040213dc2a4872f00ce017c0d681cf0f4e0ac43c4828f007a02740ee4331872614bc2798a5f0a9102ce05986b4842b2074213880882cb01a41c981f303e200240af816503fa080410a87d3066220b445ec4f70a910cc629783308e4b1e2424bc8ad051e23c42c580d914910cc641488350a1e0e441c481c70392162c4048371069a286c0a980d9104a11ac2008a7d1039085615a81c703921e242c5828f0ef2036450e40f58a2a22f4575404b86de1352022c72505ba003c0f08045092e27bc27e81790662085407a804a892f0b740f08045092e0b0a392c2dd001e00244ab81e1008a005424b8724823f00043ea40f18b9206bc152404b875e047a022c00f0012255c16e804b008a03c2379c1a713d9125e07a8331801e125c4f742098a4e2c9a022c1e1001e00244ab82dd04f2012c022801512220c9425e87250bd604c43798331146e08c4104850c964f14ec00a4b258f2a20143c94b238a261322590c60b075e18324abc2dd01f217b439e8956956316dc5584b1f8b3a0e942cc4b1d84c62b5a1a4c25706912c6e290861096331b244b84b17861e07ac1624b1583161b9a589c34d068e096c4a24b1188521e8a587c25706991c962f58724961b147c2694b0b8a42182a501c3e914052c2634c8412960f2b7c152816b04520cba4f6c279097605e44f64ae78a6a148c515414b8bce052a07ec00d01f9232e1f088ca8a930efc1e184ea8a8315041c785488ca30d3c328414b8732052a542c3bb150927662f589d8936313cc4d840f184f203c2483cacb120d1fd627a87f48ce3149c33840fd8bda03f2082c24d020925862d889609593160c5734ab18c7a2ac254cc5c5159126ce2e589b2937312cc4dc46f180b61bc2487c5cb121d03362e580cc93cf14ac54c40a1816a028200bc529002d23964f388e49003190c40047e789721f9a3ddc7c10f750dde01b83768ce306043384b058b5616b411482310a192c0e2d687ea960302b40c5828a95ff2a7c0684afd83ca0b2a57dc5b105152be6294860a956b016c01f80d101c51c461d083d681fb03f413d8011000e0e643888ab505952bde0d685c914c52bd61868273054904160c3810495e70cec3044af18a2a08dc2bb4a6389ea298a577c5250c1525862de829b0829240628a8aeb120225821bac03706e928d65088a3500d52bb62de840a95d705cc28a89708077095401d81ce95d3254c4c183f895cf080c27f854495cb002400d8a830052073c26a8221096606ca4a3c947116d2b8e25d81a709d12b8616d88fc819b0fa406684148ca30d7c1b1865095bf0aa409a82a495bb00a41b74adb8b3216741d2807d07a92b662f483230c55226e28a8173113625c256bc17305011b3e367857494fb111453e836095ab0f9456985bd05152b4e0bd818b06b12b460b68a4c959f0ff41fd835d088229f42614acd87fa0fec1d48370959700cc01a82a884bb072403b825c959306a419482a4958f05b41454a4d8a2629345574ac5839200740e64ac3849a00ec560c187039d1a9613a86a4957f06b41544a8f8a3225ba370c5510a262a3c2bb82fd0dc20a94453819b09bd2af60c781ce951f173c2898a8e91fb09bc47e4abb8a26293a55cc7d504721dba55bc3fb07f202941aa4ab5845207ba559c30d06892ac618d85610c552abe2898970955b0a4c4024aab87860f043144aa984ca0c0414a448f8dfe1aac37b88bf0aa225842478616954f09d40d782a8954b09d41ab4077839201dc0e549d98732142c165808d020126de2e789d8921f09dc4db47f58966063c0be835709d91d563aa87f48547243c15148d98c8623624c7c127131d28de114822d02d5283e2f385c3146d26ee1df83c10786170c507841487670ecc4dd4aa3830623e254bc015152d0fae1f58087087d2a5e009800b073609f44cf471f8e3e2a5c3e349ad8b6a0ffa155c255048a284403580c505551c7e15a87b905621c7c3cd47c5935a24a238fc1530e3e1ef421387c308421f1406483e10e8e2414071847f007e0462544c443151106c62e481b0935f172c4d74aa1818a038a54fc0e50252038254ec5c308152a6e0d685c9054924be31a85c1125d2a66279893c841b085c106852303e526c6259852f1361286e0a3834c94170c642e28347068a286c37c414b8862) (ReplayFast.packedGroup 6 0x241a10ac01712f1080600b865e83ff005c488406b802e01aa0dac7f5132d059e00f837082cb0fe401483fa821b0fe41fd8935130502ce1fd802914ad019e13982a8802f08544048017106a1de422c83bd0782108424f882100ce034c4654067877e0f04206404b83160d8200bc0171072019c3e982010c7e012a00bc01700ce1f4c2f78573077a0f0430981650c92054c05987890472059c059c1b50e5e063408680670fa606d40c680b3002e15cc30985ef02ca19240a9848d07de2c220dac1b50f12005c2b986130bde059432480670fa60ef41e0815303fe08e640e8001093d039e12580e683ff06d40b3c78905621e9c0b38821084220220dac72f071206d410a80b101ca00f41b88acd139e0f940bd8358836b019c3e980170ae6184c2f7816502a619220b2c0670fa60594212804b1049059640e8165105206d40ff8788836b1cbc0c6805e82cb059441083e10b9e005c03387d3077e0f040ff8789036a1bdc45388bf0816171c2e5882d0f4e154455684de83ff059441082b102ce1e9a0b2c40300ce05943e9406780ce07fa034c26d1141019e478801707220e4c1e08389078609ac03387bb072e20e403482d706621db414582390a32063441489290dc21bf441686c90c050cc6478806904d60efc1e18413105a06b427882a909760cc2209c01711e20e4c1c8838900ce1eec16b876d0a3208e41e183c1072e20e40fec551149d01a61e183c107260e441c480670f760e5c41c88f1002e172416b882d0eda154411c8519149d019e478826b066a0adc0348829031a019c1454069856e07f44788017066a144c2f886fd0d92019c0348603105a12ac52684c302da0d744e784150a9101a6478826b03fa005c2e4828b15a220b2033c5ef00d2019c05680a9013a02c434c86b5034a104c52d82a30b8a0cba209c0d301921d3c209460384d60efc1e181ad09e212a456384c48b53145c22585f68a93208420d881c892f14642f842018f06170c1004415877e0f041c043d987ca0d621b0c0ad051d02ce05489b4802f02cc3bc821507860ef400b88310b2e191c3e98809084220840b381fe840320941df83c10f061094452881c83bb030415440b3802e20c4034806707260ef41e181dd066a02cc41a87790c82166c15982b50f4e1e2412781c1037a0804135828b050e027405682db0d6a0cbc0f886a50b5a05aa100c5c512ad02ce0ee80b311e1059e1df83c102cd02ce0ee81ff040207741358831104a17bc19a84f909ee20a44168809016620e41b0876d030a0a2c213860286c312ac28d89290dfa1b241b08971098620741b9c16d06ba29ea059c26b002e20c40348393077a0f041e1863b0b8a0e5c2cd88d90382093c0de85b303e20aa4145828702d6021405982f6840312343bc41dd802e20c41de83c30fa6095c0ee859a836b08040da88c311fa1c92100c2e112521db20dac8c3051e23f40c586b482d3061414741658f06012e0a98a1c802f20c40258391002e2b9c0b281690f4e06d410082b10f1108061708200836b05a43d382b105661e243e98185092d05a629788290a1e05a42c588bd105a093c0da81c883fb0e441c983c107120f0c2ea85cf0f760e5c41c41b582da06144b887890d920ad437e87d312de18f441c4169917a20b412783bf07820dcc40485f10dfa1b244b8877902da10840e38a1d1042035c20641659062012c29788290722005c573824f0a1e0ef41e1819b02ca167427b882d101205a43c481fd06e617c425586f70dfa229c36481b486e717342e788d9107107f615887a6836b130c1bc880282d320241df83c102d210842138821103a059e2e588a482cb20c4025858b02ca1e240b381698f4e08540c282b30fa60b8445a4167830a09ac0d28937042a0a2c00d80a50d69059641882b51239012e418804b03ba1f4c4788831009605940b4883482cb0e4c1c485ef0a8e20240c6872f084e043640e805f81622982025c16703361db4025850f10620efc1c983bd07820e241e181b50fa6095c0b2859d1052151c27b882d101212ac02f87c1021a1e240b9826312e21b1444c88a709c20dcc15888210f4e03242e589bb082a20e41ec85db0b510436172810c836b20c40b381fd105213e44ff81b5056a0acc3c487a704d606942a4828a83fb0e4c1c484c10a8e23c40fe8335077e0f040dc880904021e9c13581a5051602b435a80a5019a207420c882083fb27fc0da81fd12ae22b41df8069078616ec135826f09ce06ca456c33500d2019c143828b05b60cbc15987a7034a0a9c198c085066107f60da85b1051607f40ffc2b30f4d07f60d2854882cf1db441883930712059c2a381fd0fa607fc0c688f083ff0e4c1c4854703fa1f4c0ff84f9115a1e240e582b30f4e09ac15480d5051522b61c983890a8e07f415a87d28d8713e40c688ac83ff1b0c0ff891d83ba1f4a0ffc4f903fd1b0e27c81650fa607fe2d885ad056a22bc3c4818d051602c458141679062012c1c883930d86017c0ff816704021e9a0b4c6410ef1059e0b481ff0fa624740b388f092af177431a8aaa82cf09ac14488fd050e0aa40138166923b16c42e58821056a1e2420d82890c0702c440e416983fe1f4c30185ff056a1e2410087a704d6236441c8169101123662e28aaa82d301a40338613065e0a942e5816884030acc3e941ff8f8222f441684ab0a1e)))) (q (q (ReplayFast.packedGroup 6 0x214221ec5c9157d023e047843c933f002c00a899e92f725ec3f5491d89ea247215ec17d057902ce2e580b291971724465441d8b8a1072491c5cb1245187630e8a72857b09d415e4acb95962cba456c005115920962e48824919713d44654ae5831e2b92209c5cb082528d60078a3492c717244b1482d8b6220b22a4c63d0a91024613b809085bf0b7c57641578966055a410c5dd104120262d888088e4b1714392465f89ea197a078c27501e128c60a78a30903b116440e491f8b86247a156c5c505591d3e2e2874e92bb17044ae41af8b9206ba5a5c2e511f905a61708168804b0eb4012491d896624725a4c03f038d033e01980cf00d52d1e06080e29687109c40b49d589ea12cc269499988360f32462c3a308d91cbe2e5899886a7004c005872e82b7056c0d040f3869e0d4c26140cb92ea23144ea4091819603cc0484885910a2d0a5a2c0c701c52d0e213865a96830acc3da4885910a0ad459fc4270f0922162138613066a293c4424b3d91fa1aea541c17b0dd5293e13585cb019229045418919149d2a0e13585cb019229044d98a83123202b404e835896770ddc1c0880c9673154455d4b379252146c59ac6cb12e1257e0c1895e966714bc2cf4b31845622a2597cadf077e071a595c22b0ae12c9e298861087b70f6c16049b990be26e44f34aed8a5207941074ac3896a134a499c0ad032e0a3a01bc933006e2a963d682b30fb129de2a888a7117e29da536c8f31073287c14748318dda1396138809d05150d4647986ec855f12d4418428987c629b20abc4f509a9044632b8350806f00dc06bc4290f9d00de4be80d7055e00dc438410590721c2201bc0b107c20ff41fd8aed075200dc088846b08622c2459685b104da09bc556840f05ee0d5c063815706ee04142728ac2806f0f841fe828f0512230c47e818b0b6200dc1aa495581620f6455283e51375035e157897d10e202c41f0895507fa0fec2298aed16562c2459685b104de2ab4207803706aa035c0c58b27038e0ddc27281ce965b0f645524b09801a2c22595c12d091126ee145818d13752bb605880e501be00c401e83d901862bb2157c2af165310a43c242af855e24cc5884b2781ca2a7c03d8156962b00f4070436191fa23cc3778a0d06c12c4e47e88f300961b9230ec3bb07721872580c18f16012c261f480c30e8d2c1e0bd8b14960305f43734101858a04041654aed84de0d52573c4bb15c309e445d4ad188a61de2539ca8514e618622ecc61d0c3617645424101826204020c8c0ad032122ae13d88aa958f14843834aad8b622bb240ec45310390096012837095572b3401583fc954f09ac1ec8a8d15490f6601e803101620a2c0bd818d07b22b32552c0b101c20a2c580803302f62b4c1aa83fc943b246450e42bd834a1a9425b8b07057a05aa546c09d01820382537c9f9107924ce5378a8c8feb06b42e484f50fea24ca537c5c9150621c40d685c9019229bc487894d123222b41ab4a8d951a172c4384a9780620382546c37714de21c2541c033006a0184031869900ce0cba53ec47105fa186a537c0c90825296e06088e6949f02740568356887b10f41f64a418b96032407080df00ea08e251bc5bd0f4f1e9c4d94a3582f2071c11f824d00d5287e0bd818b0dd9287605686ec942f045c33c802e942305ec0c586e4941b05ec0c586ee941705ec0c586da93ff02b414546f586b21bd206ec03f01b91f4e34c87d3054527be29887fa93db027405686e493730ea44dc40a78156029a4efc5c9154d26e64f3852b06de00ac4dc40a78136029c37749bb8516062c56649b58bbe29ba0d7c4bb035d263e1bb8a589307109c41d497d884a22f6214880a901316ec0d688bd101125ee01484d4828b17942f3801481bb051406e48cb835a232c53187a7055125e61b6897a92c706b4155495d8bca287a4abc03d01c925360d682a2928b053c09f806a92830ff449dc01f1599248e064894290ff13dc43f491f8bce120c314491d831224ea488c0df01ca031c01f806a920f11543bc48f188ca2a32211c59700ff01fc2cc41af835e13b220ecacb06560cc220bc41d082e108c406441d9076107440540398072039246cc4870c65231e46385f0919700f40d682a3055220b4541839101b522f627a88ae915b00f421680e10722009c0e34839913a2862278c37509e120d627b855d09d51ad631c85dd0d6904f6175813c9063149426b482d8b7606b42768ac50f4d20a62f28744904b13d42598985101216fa410c6350c1920762318782855b0c8c13982ac901306b43d38a628fa706a403547c18ef213523ddc3e90b7d1e9e13b8aa48f13002c00980150db502ce22c83e10b7e02cc53a47838026002c00a86ec8ef30db41b4839b002600541aa476d896e16fa3a7c27312991c962f487248e5f005435d472584e616fa370c7df0a42285a01bc033006e104235aca0b122d1a6601980350545197e259818909a9011613d86ec802f005c0224603802e2832104c0170411152600b8b1289fb005c4c742ab802e0aaa26fc017152d105600b8a34827b005c09e4413802e277a1e1c01712450f0600b8a408363005c0d843bf802e25f21dec01712b9002e00b800a8027005c0094397802e247a00ac01700290e4e00b8a108723005c27e432b802e0caa192c01706490e2600b89448663005c4a04239802e) (q (ReplayFast.packedGroup 6 0x1ae61fb80e48d630ba457c42f385e622ca342c34d068e09440ff425b868e0d3412d81fe840b081401181988caf095c31e86e90b8a26444a28ab1083917ce27c82570e720be42978a23166606241d088a307a914fe01e8abc88db06944cf43c98c86095c29584f90b32030448289450dd20d2c2b886fb07260e3c518809f14d50ec61368954873f18d449841f981621c8a00cc0190fba2b6c15987b082971b841fd40418bb6234200cc813109a006443385c30dae0b941d882e31376215c31f847d02a614fc252814b06ee0e8c52a846c80331b5c170877705ca21941d88863059e1f2c56d87b105c61d6c4dd882b0ffa1cfc18085190baa09944b78949112e1bdc381870101d203ac0778589117e1a141e6896b04d2087435b86b90d7e075c32b86a105920104225823b07920e7c00c81f887631b5c16787cb05ca21942ea8adb0f620994170877705c61d6c3a085731376215c0a98813109a0ec443383010d621bdc44185f3108211044e646b18baa162445f896b0246087415d89e90c32075c07786b0876311f432384a507a20e241d8834a92f70a3c14385bb12f51b5e47988fd00961b5a0fdc245068902de05b828e83df07ec10f81ee95bf0d341a383170c052b6e56d884d08362a9c4204adb84d6270442080b1148128ee5538b60947302c414549e384ea06944efcb4908392766060827701ba1072409c421102527062138812912f0aec44b85f0937710a440949958a26130a49fc43b138124d613185db058100ee0c7803a922b13dc4168a9a91d30fa4061841091430c645ac488b869a0d140a781fe8fdb176c15d896b01d203ac3f647b9829e0d32156cacd07fa001c1564739868a0d344a2823115b5029613880a513751c8e1fd83e50dc316f459646c582ba13c21cdc39b002a002c009835506b20fe2356c5af0e49188e2ed8a388b4708a428644c78baa0b02262c91505010bee2f58b0c855b007c54b42018a3217da0b1c69f0d59057e2f482c50a1618aa097c5c51269048e18282bb0246186a078c26b114102ce100888b02da188c0be815d02f2057c0b18161098a0ab43bf87db0eca0044049872301560bec17a84590bc604bc3f184c705620a043ce85a30b4e02cc3eb80f10fba1b142038aea8d8b11643ef86410c1204341f186e0880f1b1445f88a713a2101c4a740f189ee172407884f10fbe0bf42a5851511d21862263c68d1132131c3ef85150e71131e26384f70fb904be2f1812f13c91ce6264835d14ea1ce2156c88b0c46058c0bc8201055a1f62262c88b0c46058c0bc8201098a0ab6055848d05f60bd401b841f0fae0f842e18ae0825f0ab42e28323025d1316445877f0c4605f40b181790402024c0b687230fb21314366868f05620a043ce82630f7202ac17d85e301661ce2262c7d90efe1f6c3b2872301560bec17a84590bc60ac43ce80b3132a182432088e50fbe145457584c50fba168451d89df01e2152c17e893f01aa08d446949958a1e25c43ee8375035d188e0138622840308043f1888b0efe009c04f86e505621e742e2891901921ce63e7861f88421f5a100c7390fb6187c3ef888b0efe009c0b68613013e00dc37281790eca0ac43ce8b770c2600dc04987230fc2146c32c87b9040224a459a87dc840313dc10080f0843b0c0c15c821d0c311ce601387388c3f009c30f81790c45187e013861f0e7305f4311c09f0dc9187e3b280ab11161dfc013816d033205740af816302c21f6c28a857301260ac43ce89950fba2a6c2e489df15be032427882310e721ee430f832f0cb2188c4f187e107e6183239cc73913b215b24cac2b10f3a25c436286cd0d9222fc34786fd0502168c13185f10f721f8439c85e30fc626541624087810e022457e4b7b871a0e642a14b798bc618325bbc7df0c821164308860d0bc21b82445c0a51421131e263897106ba143c28d87e10c82222a4e2c4210f9d222e22c89c5111528d60d28a34966713e45994aff8a360b3254bcaff01c11d8e0198a968d9717cc2fb85d50ec50246030809106a9187636584c8879705444a28036878f0f1c1e5861c96eb14b42cf490787fa241c1fd4ac38a4e2b0a5b9c513107d20d60d68834933f05f40e4426184c2098c3cd493d82560cb249ac323054921ee135887a8ebb24d429b893c8a17142c115856a8e4b0e6c009899e88bf1d7422f885a8a0f04cc21d8486811f142c2838743011e1c9239ac81f0e692dc60c9820e96df062c52348d78876235a3f9c41b0db51cd63f98735119d2db62858a5e96d725d42e7883284d309a40ea896a96d3068c0b54afd8bd62bf2535ca6b09a52d9e20d8b65884e20325b1c2b50f152d864428b6085df0bbc1b04b618c26293e19a82b3056a1ea43c58a4f16ad2d7e213881096ab109c5aa4b5d9022109c41f4b5b884220ea5acc26b135d2d5e41d8ae78842202a45dcae711752d56442880a969b16d42ef85e116992d4e2ef881c917722ec13d83568e8b17ac3a24b5182e61f12586c5ed0ef119961e686650d6d2ade03c83d68147028c1fd49eb82ca2ada051c3f902ca028c1aa40a1851e0a1c13780a08f8b146c3e24321896a2c3218fc36d16a10806190831f077e0804035803f13d6038a5a8c0af08012d3e0158354969b1de41fc4b2f81260a22576c025023500e60578038957f02b40cb828a9507062c5414a738192) (ReplayFast.packedGroup 6 0x1e0c1b583ad0742077c43a829f0e8206c40a78630808b040c1ae87d90ee6177c16f8067080a216415887ad0e8206b42758af50f8e098c203885502e6145426486cd0d1e0a0404982f3008a1d6c13b8875117227ea179c5bd05e628040d8440789d606b438c83e503690b7e0ef829f882a21c2081c7d905be040c14f81de880b13cc32182570a42155c2cc429f87e620741fe809f015e1bb425e82750b7e101418a8393053e2472202c90b018a034c30183430c0a0d2a1f9c5bd0b5e0fcc17980e5007e0cb61c9833085e716bc2de8883029e0c5419842df87f20f844384071834a1a9415583150726234c441807100f218c20f2c88301c5040e2da85df103a0fe2021c2b50fb2216c53782e90086207408185b50bc21e0c29e83f904960eb410b8179112222e2081c7d900862074174860d0c1e239429e87830206061c0bc88910dd9040e08181df85621eb2081c3e305d2183c29e850f0a72092c1968859033e1f1c2ed83f910aa0d7408181ad02ce071a081c4150956212420384c2810f12ec022c4eb04ea16fa021c7d904960ba41c785df0a520bcc35888e50086079416f8213030e05e402286ed009a0b2c04388ba808714a42ef82f305d2183c1cc824b0f8e098c15887ad080a077c3d08393062e00fc0818a350846085c0e38043053a23bc376442382da061c14086ed012609dc52d41df8496220c0a781df041e084c0c389dc882b00d452c4405865a216415887ad0d1222fc20287b111a221c2202c689117e229c196885905621eb442a841511a212ac4e88849080a24d220ac52905d213ac20a818702f21bb41f282770eb510560d6824b041e071c0ef8871007e00f451b8414865b0ba4321853310022d4c30542c78b8a2b62111c32f09e618ac3148599084604e4192822306560cb212fc1ff058d087e12f82630f8e178c16a830d058a264c0028ab3043e13f248ec883135523fe12b8393007e00cc0e781cd11a60a74518802711fe0f243764915877a0d1418a888292230b544454909902600fc1c948f787260d2a32bc3190cad0cf619e860311bf031415148d1924603243e380350bb622dc4a782fd08e226bc4b082a2808b09e4022486f819221ba1cbc0c500d501ee03d806a83cf1a14445813f072d040613c81e716d1005e12a8630802300440f08017020115060fa854091970f8427a85be917702345184005800a2b7a09ec00502791ba600286e8833f00140cf4685800a1a1212dc00504b5195e00286568be700142f943c9800a0f221e5c005079522e60028b4e9117001444540e7800a039a051c005014522ce00289ea9147001456a46f5800a1bd235ac0050d691d060028740910700144a2487f800a2442380c0050e01017e002805e8a9300142a444fd800a13f2155c005055521de0028ad2882b001420a4875800a295a1e1c00507850f0600283c0836300140d843bf800a0efa439c00514c10ef600283bc8e7b001439e4397800a0e5a1aac00506a90d6e002835a872b00141ca4869800a21d21acc00506b10e2e002838a8e8f00143a34393800a0e4a1c8c00507210cae002832a864b00141924389800a0e22198c00506611be600286f8842b001410a41ff800a07fa389c0050e2501ae002806a8c07001430148678a1613da432c4291029218e42784211029215e51b80c9085921360d384be90832dcc421482d8b6e1b8447b86e48dc3001419a8613006e0e2c1ca8875105a1b8241ac2db16f120b6246839b903a0e6a35fc561063618ba26dc4db0d7d0f2626d83c89057136c43946c589b62caa285c4db0a1500663628018904b275400c415f89b6057a409c9150031202626d89088ffb20d400c475d8eba00623fac8bb00311f9e51280188fbb2b8c00c443d887a00623e6ca9b00311f2e57b80188f63247400c479389b62cea0abc15700311dde4dc80188ec71fd400c475b936a00623a0c96300311cfe45c80188e73202400c4737905a0062396c87f00311ca64a680188e3b257400c4719904a006232fc65f003106be0d780188e03232c00c44f189e200620dac1b500311bce26d8b248d331bcc00c469794c600622e4c9b10031171e49780188b83279c00c4571952a00620d8c1b1003115be51380188ad71f9c00c4195832a00622b4c97f003115964cb8018835706ac00c41a7834e00622afc55f0031158e2b480188abb158c00c45578aae006227dc565003112ee25d8018835b06b400c44f78b82006227ac5c7003113ce27b801889db13d400c44eb8b920062274c4db0d2d139e26d856a8367136c0d944bf89d6006225cc4e9003112ce276801886ef139c00c432f8aba0062148c4db0add046626d84be80cf12e400c406389660062030c4db0ae1016626d84fa806b136c1bb403390ee0062018c4f30031003e13682cf0e59003612b8a2e800b00d41488031001e0014019800d056221a438c80e300b2054c37784250dd901660588762806b1c740318059056e00d42e2806100ce0cbc34c40678e3a00d42e58737006200cc20f88de806b1c04002871d006a00cc51b82a880b31c74031806100b204643948033006a019a394c71d0b961c0639b84210e511b865aa86ee803300643c982b10f622704420898f0dc11ba616a888b068e09540ff46e19026213236bc3e30219125e2ea84968d7f08c42b8419f85d2178c3e6819f1289))) (q (ReplayFast.packedGroup 6 0xf4e24683d2891312342444487891a121a021c4a50085127e24f80428947128c02144a18942010a24ec49d0085129e253804282a30544021415582aa010a0a0c1410085050e0a1804288f311e4021445188a2010a227c44f0085126e24d8042889b1134021415382a6010a24cc49900850f461e88042892b125402144918922010a23fc47f00851206240804288f711ec021447d88fa010a1e7c3cf0085115e22b804288bb117402144dd8c76010a22dc45b008505260a4804288c3118402144c78c8e010a22cc459008512be320804288df18dc02144458c7e010a0a6c14d00850f263228042806f18d43208036847b037440341f796aa206a0dec0150026002c34d419f85aa190c28340dd856a1f442148043005e0ac421087a5103e054c0d688570e5d032e210881e814f0ee41dd83b50b9e2942017c0a7005e20dc01a88070842207c2e18a53012b109c40d4091903e1084403402f833e12ac41384af0b4212a404a89750e1a1a9c15882b50f4a1f44048882f005e20cc32280a78086025e2148806812325d4384889d0c8613e412b8647106614fc23680430d360304482888301220d0c18683170f7e03744ed8752812313e412b853f08da1a6c13b80c10c8e010c321883312ea1c2444e833b143217c44db82a7088a143c3a985af09a2029c04880dc812b067c2558827095e168413f82b1056a1e943e8809510662dac384870d113a1a9c017882f09f2095c29f846d0d3603042f889050a1e220c2cf834b061a0c5c1c983d101ba17ca017c05500a20ee41dd83b7076a294406584e30a3200bc11e86770d0d025615a87d105621e940cf84ab104e12bc2d085a709521fa41c2837f00aa1cac1dc83bb076e0ed42f7813d0ea606f44178a5112ea032c387870d0d1e1a9c271802f0cf21a7428e81f70502025c04a8a16837b24e427c83c90a5605f445c84d0833f0ee41dd84130da61c2c0cf882f05620ad43d287d104ae195c41b8b6b0c2e190c48884dc833f06f441384130da21b1c575876b0da61c2c1dc83bb076e0ed436782b1056a144c3d287d11066067c17487bf0d6a20dc2ed894e837b06f415a87d0837b11bc41784130da61c2c1dc84c7100e10a40218153037a20dc5b5894f0c8a1ba426ec5db0f7d06f626e81530b8a193c0de82aa898f11bc41784c709bb0ac43d244c788261b4c38583bb076e0ed426382351489131e3f4837f00a6014439583b908da14fc34d80c104ee24143fc8883106e2dac4a785d90bb60bf43df82d5068511be27c82b1056a1e943e882570cae11b441b853f0d360f245b5870d0d4e104e1db83bb09b90eb655c884283cf0b440f341198232283a179c63d0a790376060809b01ba276403587d3062a00da11fc24d047e01aa14fc8830352268c4824045921200ca021c29f0f1e010c179804515490bce1798a8d04d62a9c23785cb01922874520429f93f220f415887ad053e0eb2204c13f15410eb643881ad09d603244878919054622b4376420d80e608321cec24b05c20d12022c2e104e60114537427385c205fa094c129024e1c120afc273064617140af41dd84ee07721a8c4eb15e90b7e137816382f60a2a05ec39d06ce058c05e404388121e3c16f877300860eb442a851b06a10eb6204878f031a27e4439883c86a310243c780430b0a0cd41a884e108820bcc07289670eb21124391883c86a310243c7858508261eb437e86c90dee010c17980e101ca2a7c441860306a212ac4b884c302da0d7414789cf059e20f43e383f104ca131a1a8c1ab05e6071c1a88a1e85e70bcc01e83ac8b0f053c500458588262a9229ec549068a053c1c44539859e222a283c257111513862fb80428827104c01b84090f1e171413584e105520324553846e89c3141c204878f00861dcc0cd81ad034a14e442a851b0be21bdc37e88a70d9212ac27084c306f2203a29cc21f031a20c2299c0a905ed141e20984090f1e09ac02185ef0b9a175401b87c70b8a0c8c3a7812f16b2030406285330e86141c31686330c9a16142c3856100d6287c01f81ce8a67297c5b6839911b1104e204878f0a6603041358413143e0a2a299c4090f1e104c294c26b120a28c4441839313a6036a209c40905be1e3a204c77300860ac43d6840910ba00dc437841310aa24a4211870309d61ca4347894307261f1c51880931639104e15884090f5a21bc38087ad10de00d42098870884712ac5a8440985621eb4204842310e113f61ba87fc8847032439482b506321f62204c2b10f5a203c01a887114b2109c41e4407896e0d6a1ecc8b907f90eb613782710dd90dae48a8283827e085210fc26b157d02de19786288087010c3c7821f016e0a0c50f828505e603841a8c0c310e10bce1ec8a6e816f010c3c780b705160b7e0588a6e816f010c3c780b704d62a9210fc0430f1e23f4479821f107102de42d80430f1e0b945a580b7043f010c3c780ad06a102de021878f10b60b94536404591861bb450f80b68087216c53782b50fb2010c3b98045071a0e642f0845307c60ac43d682df10aa05cc10f85730a2a0fe42a1835d0c1e132416a87c704c60bca10fc77302e6114c2f0827f10b2266c304821f0a1e0dac179897086d7095c27988ff10250bce366868f165e0a0216fc29f0e31077e4b6862c808b010c15a885b008a29ba081c40901c501163ec8103008a) (q (ReplayFast.packedGroup 6 0x148431d469d85661ea234dc84505ca0d82343c063031a13b445787ea8d0b13ac0d682ab0faa0ad43c5826b0cef1cbc5ab455b879e0f4403587070ab614842cc45498b86202c214815308fa152420584a100860b8c1f388c48cc30f4402145358a6a148c383465587a2010c329c47d16ad194615982b10faa1e2c17082f28c9f08a4035464d8b8611f4316464b8b8a278c0e7803d007e1bbc1958277066119260a880428c8f12043138645877e1672296c51f0a5a1c1a320c2d10d0a0d140aa81fe87eb13ac1fa463f889e117404a463b889e1c1a31bc393135d0e1605880de86d702c455580e51276273a1b3c3210f81065e0cb89ff12f609b417b40b789ee02da11ec3670d3e0e1204bc457089a23ea048c36b047a225404b8091056a06345aa878a805f00bc3f6430b805e0c2a31ac02f0cc1185e0178650860f00bc18345ff805e233a1c3c02f070d17f601786528bf700bc35045f9805e1aa2164c02f05910ee601789c680af00bc02b4385805e1a8a1c1c02f0ca90426017810886db0f3c253436b87060ee41c285fb06da02441b58439967e1e2a1b6c36d0b6613e412b89c309a10dae048836b133a109c0a2436b812e063c0be838b01220dac1ddc815084e210a1b5c895012e05b404885dd0bbe178c2e685ab0b6e0dac46082fd07260c542b683bb07eb06b439f43bb900a1c3c34782810126161a1dcc0910bc2177c38383b58026005400583b3884e1aea1c2c36d06fe024445e836d084a0dfa1c1c18d012d0dfe1e4864886db025c2f0836d031a24321b6c5ff012e17842ef85370026002c00a889501221c1c44286e50bf20dfc1588b00857b0b9444f4097812e0af43c28091084e1e2a15ec2bd0bc2177c2d9836d00260054005835509ae17fc2fc837f056223ea1bfc32d029e00121b6c2bd0b660ecc29b84d707420ac41bf8091084e0db43d4437f8f460db600b832c86d7098c19dca2d0f850cb62d585b70659026604c87a8857b025c0488895047a2d545b1423d812203720dec78b028b0ac43d440978b6e025c14540dd940e1f5204bc5b3012e14dc26b8029012217742d585b7050e0b9406e87d505661ea404e82bd06a903762db828705ca024444a80cb96aa281a04bc8950bc2177c0098015001620b204ac7f70026005400586e08123024431f8b4c8123177c2f087790b6a02441ff846306a502462d985df0bc21de404884d7012e05f404a40978bbe17840098463169902562d985df0bc21de404884d7004e1aea048c5fd169901de1b583bc80eb11f4205403b831a0e2412a831b063200ec03b81cf036601d403c826f05be23f425b895f067613543f583ab07ee0fd40a284a70b7e170c436405581a60a2a029c4810c5d01460c684e4805f025404b802f10660e141c1837f00aa014c02883b907760ed404880cb088a131c41b882f0b9e2dac11e8a510e1a1e1c28785190a261a9c3b5873b147a24840c9827104de135c1b6869a819708f43c3863b0fa1024604880ca814f16740dd84be812306f406e8827005e20cc053882f012211f441b8b6b0e1218ec44e87d10c8a0b84494876a8827054c06f40a7837a00bc41980dd104e144c053883708fa024206ec0dd100d07de218843907f1037606e8787031a017a0dec1bd100e03743c3838507060dfc02a805300a2108439a83e10e8e25e402f80c303061a6a0dec827037a12ac017838507060dfc02a805300a2104c369870b16d620dc4038421006a1cd41f08a9c837b201c0fb8585070a0e0c1bf805500a60144210873509ea06f4302c3e115d106f60fb8585005e20cc220844d037a28fc41b810516d516161e7845709390ede1e8838883ef07dc3e8823d0f0e054c05884a10086039422b8ab683ef18ec065c23d0f0d01f6250807d093900be1db87d10b0a190430b882f104600bc22c860503ee20dc2e1847d147d00be32080cb005e1e1c4e680948c0b161422e86048c2f032c2c286410ae618dc41b85dd0b8611bc23e862d0c5208c4404893108b202521dbc585019600bc3c382e50792191c30b882f02a60eec1db83b5068e0d3417e823514ee29c230bc5850792032c017878705ca185c2ef86348c93117430846178b0a0f24065802f0f0e0b9458586168c8f16141e480cb005e1e1c1728641106e252c466847d0c2e13fc46d4585819600bc3c386470b0a1f42323c0cb005e1e1c212863b1035190640f841f0c82207a086c459093a14ac2c0810d0b5e18a2320c0cb005e1e1c20d881b051b11640fc40cb900e03743c3828d05ca1f4415987a501ba1e1c13581ad0e5e032a31fc42908b1025604a88068c6f201c06e8787051a0b943e8863b03ed0a36403828d01ba1e1c137863e851b201c32080dd0f0e0a3421386368c8b054c5874641900e03743c3817b0c7f03743c3838507060dfc02a805300a2109c210881b08521cd41f08459116518ee1598aa70f4918de058881a8c6b17840de845d164d185e3068b210c0b113c0de45f388fa18a22ecc4590c191616172838507060dfc02a805300a2107c2128735103602c44e588f307c20a3c1fe8161117114f60a984a68a3b175444b421d8bb60872091c5db0245039e19a80e6825304ac0944017829e005a283c63d0d7d0f2e02e83ca89c313e451140378c8600da246c48d0c9111ae246846a88cf123423344a5891a192a1eac48d07a9) (ReplayFast.packedGroup 6 0x2b9c016411985662d843d4884704d610f406484fc82232114088811912950446088884702332d8434d87d4822304644228055001e13dc05b811105ca107c41d84830d3e088a08cc84500aa003c2b981290c760b943ea8b610232211a094c00f1296177c2f08b610d3e1c1c3ea82e506fd046627985dd0b8e02dc2b8847b0c8e0efc2ad41118bba208405b860b08621a7a045c44f08ba1c1a02ac80b107e12ac007801b0ede1cc43f78035084220ec04587a900aa1f5412b869b0a7217bc28d87c304ca1754214815306960d3417e82e30eae152442387c50be214740ba816f0dee03ac077811105810156210883b006a003c2148b61108e170c23e88e9147e2ab4205840d141a0f9c02a8707019b12841d18042811709ac210883b107e006c3b7808b0a36033449485f10bee211c2e685d50f860c8c163812f0c9a2db422382c505b21d5a066c4ab0dee1bf445386c909860de4401819b0e5d022e210883b0b9609ac01a800f108a022c423894b02320bc416d80cd0c1204a409d8a3f0e0e10a422e413b885211f2094c5cb0cd503362e5869f0c0e120c1f3843f019a077a08cc00f050e182c34f85210231022e36684211076172c01a88a1108e04a442282e5057a27c4506808501161042094c421107600d441f801b0ede173c094870916b229f41c041298a3622742f840bd88ba1822007c0bd0f8604a43d4813b001e211c3668133824e0c44301888a824f09b41a283470c061bc409385eb058623ac47e81ee801f1ea409d826d0d3a1f5400783130d520d14099860282770b3c1e04129817a1f0c09d815f061a2acc1a381290c05057e3ea813b017a1f0c527826d0646057c3e6413b817a1f0c41f801b05b60b6416788450faa0eb409d8323149d04ee13688430f9a2ce442382c70b8a1d3c357850b0e86023446b40bd917a02f2084c2fd06720cdc07180e501760a144588294817b0d84421883f00361dbc28a810902760b9442285d5092e1bdc37e88bf0d92064c3d4826b0f9a12ac55784c302da05d405e8235053e0d2a05ec57b118e2ce41be854b108e02f448b806d0659064e2ea8153069608d4301857b078a010c23884810082211a09dc1090faa0acc3d48b6104d6211c2e2841d054e1a940a8803f01821bbc05680e482130d8441f801b02121f545b0884705661ea4195832902a200fc09d80e3151a0a74506805904b904ee15987a904d610f40d680c1141a1a140e3410985fa0adc421801b0ede0b8c17283390eae21142ea84970dee22fc0848847116e186c238804309420e8c1eb8337144200fc2c381ad050a071a084c4970e06197437b85890baa0cd417e85150e621fbc18c83890f5201b4132851d057203a407781d503ae074c2c382c9077217ec0498675089604ec0844073868a0d1c0a1860280430c74301401b8482006c16b807304d60084490820d1081008601087d4821f0dd41bb4021821e210c0108072821f01cc135801b0ae621040c9828b015a027437781a50ced01ce3d482b30faa0b8400d850f030a0e7412580730699006e16b87c305de21142ea801b0faa17c437b88bf021e210c15987a904d60b5c3e18185091e0bfc423841d049a00fc4f18a8d13fe1bba087c01b008f1f5415987a9004309ac4058a4f083a10a40a886548037011c00d81f30042210a039c217041e01cc139402184a60b840c28169042e29240108073021e01320f9c24b05c20d141a682fd00360bbc42282e105ae1f0c2ea85f10dee1bf42c486c903e601cc1c4827307861ac20f9c217042605b40c981d1107e11a415c404785de211416b87c30baa006c1c78315008e0f141d3857b046a07cc3ea82e11152084c114834483e71f0c2ea85f10dee22fc11a82b30f520614247826b04220bfc4d089df108d011e00d838f05ae011c0f987d484e704ac32741f385c206141ce824b041e08a413981f2808f0b5c3e182ef108a175418a85f10dee22fc15987a904d6123c17f8847077a107441d8047049a18c420f8150891f09ac0d6867688db1084397883a862b210c18a846d05c21f5424787a904d62d844058847084210a420e883b08fa1922236c8bd079d0c56421801b09960c54236859b074e21f2236c38f05ae0bbc422801b08da011c2938185041e07cc13784f30d8a194420e87a88a4f1584115855f108e083c4b7816d03261bf458c883e8997210c1c7801b05ae0c542cc859f074e11b65988212862b093c421401b80360906177884480370b5c3e18241032614bc29d852710861c1c18a87a904d629e43ea84cb032603c443d8203039e11b400d809d0ddd132e2ea85f10dee22fc26584ed10160bfc2108847141e20ea247c2e107830acc3ea431585661ad2120c5350faa0b8418a83c111060c6c1208344862b20fc18a88430a6a1f541e1c84705c20b5c3e185d515221bdc2c4819107861ea41328301057207440c2839d0496286c510891287870b8413583c302a6053c24781b08a6b0acc3d48b57077b09ac3978a41013a02b40d286ee862b1afc3d48315108e14d40c2824f0c9615f4405891f16b50c5616b86cd041b093c0c282e1077a0e7447c8393062a0832366cb610fa91afe35f8847049e194235fcb610d6b0d8417087d48d632dc441f46a98bd218b416288670c5d1a8e0a1815500d51a86048885e8d3f14c4563463b908625a4305860d1642))))) (q (q (q (ReplayFast.packedGroup 6 0x24d44b582bb005e0f740eb81d301d2040a03bc0050372006402c86571032204401381870ed2108c40b864300ee06c41528393067200e20d8c0050b7a2aaa085c0c9020324140f240db920a220c06d405d84c60a02022c005036e00fc1c982a2800b017408080e3000a0174022803f037623da080c005035201140804005808a017400282bd0c060cdc46f4101818a0a744c8806a80bb084c14f4045808a108402e81a90202021c06081a50d7602bc44680448203011402e81a9010e220c0d2842d02021aec04f888c82031084022c10100ba06a44418045021604ee01f86371019040602e81a9010e220c0d280450202038c216803f0c6e1b6c04f8982820301740d48087034a030406486db015e260a043c8830b0e0e5c06f405d808a006419e872f053e071c01e803f083a0e4c19882a3068616b42d780c1018a0354145806b00ba17bc09d8087101a1e3436d810102d6076c0f4877105f2108c42589071305021e00c80450e5e0cf40e3803d007e10741c983310b5a0a8c060829f0686035414580c500d6017409d85ef0b5e108435d8785020205ac0ed81e905f21da42118811120e223203dc421103101760238a73101a10a41e440478842205c20f83c8808b011402381c7053e0a6c0714047808a102430140458b6201140dd82aa808b0a7c13b8275007a1aec21088570db500660d687410032071c01e803f03620e4c13b82750e5221a435d839507160324210878880331d0400c803f03861cdc0d840198e8201140d684eb0586017400c826b0f9a01ec0bd818b0e5e0c6414c40198586053c02e804702da1d0402281d5035a13ac10287cd0e5e0aa418c80c105b600240bc84bb0032152c2b6838f073213fc284808705e6039404980ab009e18c41e282c705ea0b345398421102d0b3628985750dc61b1c44e82cc85eb1e4443087c90eea27f432c42f38f9a13ac3ad83f315e6183a043c3ed010d0b6e0d682050e5e1f3418c84eb05520304161814f00ba1d0402282ef053321a41ad856d09e10816161814f0b7a081406480db004e1e9a102c27504ee16ec161814f00ba1d0402281ad09d613c41028319053215b406d802710d1081627585bb035a13c413b82750586053c02e80470e8201144c88343040a18c4072802710d20e2c2b683d308890b0e0d883930b7a09dc13a87291172032416182da85df009c07242db81ca0b5e01382c98d76108436d42c78e82011443142c38192054c06983fd082d0af60e3829f007e23da067c7cb008e0fd438087390f9a0dd401f8231019d01e6200871100f20392153c151028201aa143c3e506b1097e2e1864d0c5201f412f84a0850b07d417a427382a201aa12fc32b064a08c449e425d87a207fa12cc4c70691090622c88908447054c05888a301ca0b7c052803d0da9088612484f30356072210bc26d059e26f202ac0550fa9084e1228882841b018c2768985109a0e520fec06309a507ce263811883df17f43f841df898e23720eac1ad06a1066e1e7836e832f13b40aa814300d6157c0d584bf0fce0dd20c9c2710f7503ee13d825f01f601aa0afc4f914d504ee4c388188253131c52440a18142269c42340f1940a03241e582388143028407880b10213228c55540f181621394145826f0d82206401e8a470f6e10a415980e502a61f8a050c18d134e017c423408f831a002401e853f043e072c12381b280f70274060852880a7116430440478e0203043b1403b877e166a00dcb63001f006c00780530faa011c159803b0f5203c42998360807709b401d801b00a60eb43ea876f008e2114421851900f607f442382b30f521d3c54c82c70192023c273404780a61f5400d800f0d3a0634272804705b609ac078821f0dde069424980a1071e0dbc15740a1937e07c40e3805d00ca08a406a87d280a7003c029884505ca011a029c8bd0076210c03d801b0ede003c0c688eb0f86125c37f86ab0dee22fc2ea851900a60284423853d078a15d42a5865300fa0e2431740a18aa2253c2ba8471078a1272029c00f0076210c03d801b0ede063447587c3092e1bdc45f851900a6211c0fe88b7046a0bf408c40538076210c00d876f001e063447587c3092e1bdc348805306320e243d4836104ca00fc08440538bde00ec007807b0142221c029811982a60d2a029c82b00a6180a050c2e3031a028203dc00f00c6063427687eb00c613b40c684d5003e00a429f868701ca2a7c110807a808f2a8c47989330ddd00ee01d87a904d6011c423800f031a13e420e82590c9500ee01d83c080ab0b3c3e1403b801e01540238847023213e412b803b0695046600784f90d86095c0c6853f110613940d186ee822307fc1624047808e003c02a8613031a13e43618257022214b44058035084210a441d853f07ce11e4581840a8223134c2cc822f0df502de0d386ee80ab015400780630062006c540880b00c600c4295818d0fd610a410f8ae5007a065c0a480e480ab003c031803100aa095c29f87ea810711ec05b4055831a003e02a80830faa0464007410386ca17fa041c01b0ede20fc0078055022217bc2798257008a14e43d487c30106211c27b832f05e615bc58f8547147e15ac38e8389067200fc081837481071754132851b0ae60c04494851d0dee1a442c488bf043a09a415c86230246075c23b86d90cda19ec0d08aa90106) (q (ReplayFast.packedGroup 6 0xba6022879c85b7175c4ad408581c6021407242d782a604a6094813a85a3003c3c542cd889a1fda164c47909410b1e290853101290b0e297813a857b1164307425f88fa097a155c2b3054b03043bd42a382a60f841b542a18862010a135c5c10d422b441354181830204ea14fc0150016004c1ab429d89760d6a0c4c18902750a6e46981b285330a6422e845e853328ac2308754852f14642bb428182760b443be427785661dfa13ac265060225aa10cc21903b109ce320813a84d702443bb425384a604ea133c52113dd098e168813a844f110425041fb822e0c1a010c02111060c6c0fd41ed8cce07b411384b8849b0ba409d40f1860203c211cc2b1000a1d2a010c34700420d3210fc0530bbe178404a894a8427021c3cf407f80fe0f52102c18d10e507964e2804483bb0ac40eac0050f45072e02287aa8387177c577410b815611940858149048224fc57688f0838306ac0e341b182e6132209dc769027606c20dcc2130dd106c6213876e824f0b3c093413b82761da20d4c03f03fd069633d8382833f12dc13c85be8317018c26a84d7006215120a8c371003e039209dc4210ee210a41f081510ec2062c15882b30ebe1d94052815302a21d84158875f06d604ec439418b82a21d8405882b10ebd058e2bb81630ae9061e13383da8307131c1a38345028608520b1c06f0c6905861e485d882bb18f428386a30945054602284210ed104ee0c186bc825f1374326412d8ba21534463412b88a6178436b411388a62602085c14908b61282080c4c70d460d2a078c947092d00ae01589fa81b714dc292801281b311ec22784a28033011421080188103054401f808101ca06c408984a6818b106c02240c180ba0112038c41f008901762108784808b011406d872f035a031403880c1008a036c52080d90e5e06b420a808700ba172c0788621084a006a06dc071008a032414b88ad146d030603880450192038c216803f146e1cbc0d480db0359021e03880450192021c51b872f035206b406080db80d604e4062c0350701030601f815101c5021e02280710b96032421688ad02a20a5c11c4071808a172c06489af0b7a01c451b840f085a11fc0a887d280e3011406487290852006202ec005008a172c064891900e21b9401e8a0500ba001405787d50b96032406089af054616f40d4840f025a021a060c8ad025606a4043c06b084a0542038c045121e06b41f48035136501762e580c91232001402e86e504ee290202ec0c91629011e04f88e6808b203400287d7084e0ad43c68aa71075006600c8277000a1f3c023803f083a20640228a3b0f09011e00c80050f9e0ad45468784803301c440c805d000a1f3c00c804680bb00f401f86bb04ea107200cc05d0d7605ec00c405d83160062023c0711032011c0d481a500ba1aea023c0711032171402381c70396016404386bb04ea1a94249841d025e0e4412689bf071e14144148a3307be0392043c0470396016400287cf043e0062038c0050f9e221440580710d7602bc5b7801880e300143e78885101609d402287850162058a023c0050f9e011c00c405d807a01744068793082a224c23e405d8836107c40580af153e09cc072404790f2011c02e826b000a1f3c52380b1015a2d8435d80a1034a1714565405d84d600143e7803f0386107402e4047800a1f3c022878504d6011c01e803f0d7610740bd805d903228e45b04047808e1aec0568b6e808f06940bd81ca808b0014017c2b50f9d007601e8ac080330ad43c240058032011406480d5000a00740b0817d038601c42d78aab16ae106c213813a803b001400c80450192030400e82c88033042c0178425008e06e430181cd000a00640a9805d02fa016432b81d503e6131c245843107260f44253405d800a054c0728027020203043f9802e808f00140d480470192069406082d7010d008e0118732808f06a40f2402f805e19cc441815d008e01745a386ee80bb00bc3398005004e021a023c15d0ce6220c002816d0032105402e88b9033e062c0c780270046061c06d8077018a180c03581cd0e660a7415083c51322011c32b83d3071a0e3c1d1848709ce26b43194047808e1e34429884b0ee212ac3e2890110a2190c427404788421e143b488111032108c023415d800a0574469860303730c5c46f419f80ba006420a867311062a8430188d3059104f6131889a805f00140dc802f027a067c0e0802701b603245ad41c1800a06e4377816108d9067e4878b5a827b00bc00c803514b201740cf813d0842001400c86db10a605f432b8058827b067c02e8019006a2964017800508421b6c505878d02f205f43b880591096108c4288643027a10a40e041d582a607cc2638661072507060a98005038200640bc817d00b207cc263839307a206c61a084a6833f00bc0028027085201da081c4210f1901de0a980e4805f0014405805d00ee1aec0c5818f005d01de002817d02f600be017878480bb030404f80da805f006401a8a59101a001440880590cae206401785af0b562aac0b68093004e027c35d81790ed2108c40b819f0c861ef402e868d113225c4287841f00a500be00c80590cae206440884ab006a296440687e50e4e00140dc816d15ea1ef413185db03ba01dc35d815902f21a943b482fd0726108c03688170c8604f43a885870126131414086890b12) (ReplayFast.packedGroup 6 0x1ea18cc31900f50cbe197807a87cb189c03d43cf8c7a01ea1e1c63900f50ef627b807a876f179c03d43b58bca01ea1a7c5c300f506062f4807a800705cc001412d8a2204b2053c4f3014d014e048805282230604088423d869e08f20d8c5150361023e27c808e873f173c30c40a587ca02921bfc2ab06fd0e3e2f688aa802309e4008438d8d360e2216ec44f05b9015612f805483230b840c8415b8436056a1c4c25f0fa90c5618a87e086ff1dfc15882e886af1eac21087a2862b006c0f4431188f601ea17dc46f00f50b761e485e113110aae15a82aa85b30b7411142c785b2088a00ec24f09e6007212fc69d15ce0112128c4dd00f5092623e807a848723841888b5c843f0ac43c8408b84ae131c04541bd885220420c1c0050f5d01fe03f85968243048411140fb962e03ea0afc45504450576167818280a7014c29b8525073504ae0ee8784821b115c4c6410b8aae0dfa065c2b90576076407782fa8143113447a403b835612fa00dc4af0036032c01d815301422d9c5ab40d992560b4201dc4af0076006a065c01b095e036401dc44f0d4204aa010c1a702d5006e0ae803b003601ec01082c7095e043402985e308b21844065810b054e272412180b10509057600d807b00420b1c257810d08b20db410f403b895e006c03d8021058e043410f83cf007613cc2cf410d8042036600d807b07861b32069c7dd109a13d41ba40cb807612bc350852b00c600c422e845914d500ee00d807b004212bc06586a108b200ec31f40cb803601ec01084af006a032c04a863f0a62278406c86cd00a616d41c689531192034c1b640d98042006c1e140cb803601ec257838f0a42087c064c0cb0d9901d6153887e804300842028153004201d429085df041e12bc06c85210bbe222401a80c9021a14842ef8889025f109c1e58784821b14842ef8889037903262e580c911d2037c21680b881b300845b385210bbe083c5ab408b82a60d3203ac4af08c20bac58d403b8a420e3c25a815e804300ec01083cf095e006c12b859f0b3613cc26d81f280770d4c1cd84270e0d0086298839b076a1a7a00dc01b011614c4128802100ea12bc0ae83b7007500860458607004201d2045c075003617741de80d907a20e7c1c4808b025e092206cc07502a617741de801b095e0364086845d04bd04362578075021a0574240821500d6166c31389908493106c1ab410d849227d203ac10d00ea11741cf407580360c542ee810d077a0f9c03a85c306ae106c38340758bba006c18a810d077a1c1c0058015002601d21f3c10d073d0c56086844f073d097e04580150016004c20d80750b861b6a086c53100360434128c47d08f61e242108352821b006c2ee84af021a189421084270116097c41d403b8c5e1604498401b8ab212bc01d862f003609441c4401b8bba12bc01d85590a420ef400d83150832189200dc01b0fa900ee2908559095e120401d852109220e7a18ac4af0bba0c545b24357889e11743c4407586b20d5c20d80750db50f7e1228342823f1dfc08f87e087bb09dc3bd43db86ba05b459140b5816a088a1eac6df0d662662041c08300f50f2e21381dc878701ec1e0c3ef01950bee1c386808293052411142e7807e021455a424d849609341a640ab8156088a051c223050e028a12dc2e70445028622782c880f701ec05082b10f3101ee03d80710f6d021e22d822280f71edc03d8086829b0534111425182aa1982107c3c900a5060e263825b030504461318a3303c209e417d811104a2083a11cc26f0ed9088e4b989770eae0f0411c82230e910f063a682b50e920acc3a58977154e1d5a1dec46f00a50eee05689568203173c2a5855f0c320bf408043b983a2083a1d6c3cf16e90e9e2268604871b0fe40b28371071a0f3c2c28a67094d096e0ff815504b50e8e116834a85370d5426a41cd853607321cec71b000a1c821cbc4bd03c61432190c4f9064107d61438acc82d30a1c1fe413b82d204ea00ec01d027507b60fa81ec872707d45bd408183ea02020c5c1f50315079e0f3813a8323064409d4011802204ea11fc23f02750e0e32f813a82ff05fc09d43818d3204ea1bfc72d02750d960fa86ca86b72b0c09d435189c204ea1a4c7b102750d062e4813a8413082409d433d8ce204ea07ec1f501f90ce63d0813a86631a5409d432d92b204ea195c9370275076e0ed813a8487090c09d404f83ea013a0f1c1e302750ca60fa85448417082c09d4203840604ea192c1f50a8d0c8e0fa85428093012409d41e183c204ea125c24b027507c60fa81f08423084409d419983ea0662107c20f02750bde0fa82f685f307d417c43178a4604ea103c207027505e60bc813a849f093c09d4185830a04ea128c25102750b9e173813a85bb0b7409d42ed85da04ea170c2e102750c562e185f282670b3c09941e990ca07a418a80050f650c560f483bb05621e5418a881508420a8c427431585621e541dd820505621e5405883ba862302c4102830d91460daa087cac9021d0bfe11884e683d307a442187df056603143d941e98fbe0ad43ca8aa705661eca073c0e7027506e60218a090941068e06180de827f12f40d181e902d50196032813f10fd05de1f08a75112205941aa4171837224420b4c09d02d1000e0b881770005008631c802085eb107c21482b1008a1e8a179c35507f9))) (q (ReplayFast.packedGroup 6 0x54009806186b20bca003c3af00360314003857d0afe13fc2c1858100c2091c0e4822f026e0c940418169054e041405980a8820b001c2be858300360ebc27f8061048e072411780c50afe160409b832501060a9c0b4828f05da02ce1508a1481071a8c0944061800e16042c184ff0afa03141d7801b0166022c0f9811f08a2018400b803f0416073c192818f009d018611881530b0215fc0414047853204141cf4023846201840e6803f0375001e062802300360ebc00380b3066a011c0cb411f859a23ea023c01b098e02ca011c007018a008c263811f04a1008e00d83af000e091c011804705ae0c9427c813780be14fc0288136808f0ebc00380c5008e047c20a843108d5047e1d7818a8047006c1d78007048e008c127858f064a023c028840709aa017c1b74047808e047c1df85950272010a09bc4070fd5047e08f802300360ebc0038247006a03142ce81c909220f44116806b036604d400a840d089a04da123c18d064a061208fc047000e03141d7858d054211aa023c007018a0ebc00d84950292054c02382a70b1e13e4192818502d2032450a8415086a08b403d81c70b622a4a053c14d05c60d32041c043027201aa003c51f075e001c1b883170732006c053858b0b1e1634041811f02920bbc50a411f875e0e6428f8317014e162c2c7858d0106047c00383710086091c177c0b111462aac53d4247871203241248b6683332d043f0411f8036022c0a9811e81070314220801b010606640f941bb863a0c6c035419985fa054c021808108e204e4035831b08ca0a62053c0c50a3e0c5c1cc8023075e006c05384c704ae022c0f981530b3a0f440ff811f0446021c08a80df026a01ac18d822d039205b414c8b3716b9047e1718a1501c702c418640a7818a147c0038083014e164c128849b01c6032405fc0b1017d029e0628083075e001c1cc801b014e124408f8869014a2c2409bc38912360acc1ab411f84de05ec08f828a82630aac4f2411f92aa285405440e3810a234c43440a7808e001c2828501018a006c2ce83bf008604dc06f80e3026206ec0df886902d609bc041c2ab007727941ee40078732008c06283af003600d4041803b007a001c24a8149142a02bc54b8403155a2cb41bf40838046020c2c7858b02a60024062834b014e06cc04d40a7845a026e01e82ef038d020e0048023018a020c26382570b3a2b1424c83a30365011e0a080468107006c01d81410936011e24c8644807700f41dd80e5015e047a011c01b09e6020c02384c70b22164c24d803b013600fc01181ce8137034c01d8869007e0212023c083062e0e6402384f3075e006c053859509320f44069803b069a0d2c0ff824710d20d4c0cc82230442026c509806a86a70b8c0528a14848f2b140d5806b026a10b205fc8a3128100ee069803b10d200f41a9403b8262037c05f80c300d60dd401d4131813a027c08f40a789e6167412383bf054e010c09b847f01c60dd4053408389e60ebc098825108ba020c21e800b00260a72098c04700360ebc192824f09e6031409881c90356062c19a84c70d4604a41d781978532065c219c44d012e0b3615887fa85331ed41588796832f09ac15880010f51062e0648169889a11a404b4131875e006c1038185011602ce08f82ab0599011e27983af00360b0c28f8047031a063c267817d01660cd42638257032e0d341a5859d07a207fc1118451010e0a6400987fb00021bba059c11f055602cc0b44047875e13cc28f82c3018a006c23681cf0392069c02384c70316007c1aa8013089a139408f404789e607240d381ab039e018c21e801b0b3a119c248849907a20d2c0358135026210cc1bb85b10316007c3f5804706a910ce14f837508661d1a21ec25108ba020c1de843c88db147c16184f3018a0ebc12b83bf0b26119c20483bd08ba01ea233c46708d723ec234c2b30fed119e00d844d08a20e2408f88851626062c17b836f04da27fa232ca8b143103160628005154e0aac0f240c5800a03141c4411f8556047a22ec3bd0b660edc1da843d853e0dda1a9c2ef039d09ae59f82d084cf107c3c4407f8c8611741358903003601fc298852106a501fe321845d00fe09ac133801b111218442ef846306a5099e3ff846308a627cc133860a84d7006c03f82e5165101fe21e81dc8063006c048826b0a5600c43ae855700fd118612b845f828e0d321a9c42906a5117600d8893087b10a400d42e988420ba216cc0ab010e0fea165c0ab12a5078605580870801004616c81e1002203e41654289851210f2208c411026e10f217fc3f300f50a1603d82ff0831041e083828485ef041c17b445b820e119a17cc10708d5088e08382f88173041c05c404f820e013a026c107009903fe08380fe8237046c111411d823a088a176c2ed044511462288222809301241114115822a088a0a3c14704451156232822285a70b4c11142f185e2088a175c2eb04450b8e17182228137026c11140a98152088a07cc0f9044503de07b8222888f184c25244458c261232199c613066510f630984888523184c14840618c26018220ec6130ad901ee314807a883318b403d44178c5601ea20ac62f00f51026240807a880b111403d43f98aba01ea1fac48500f50fce2b3807a864f0c9c03d431d863a01ea18dc31b00f50fb6241807a87cf158c03d43138626) (q (ReplayFast.packedGroup 6 0x240c1892908521bdc45f82c70f9e196c3de84730089040606e8101024e0b8c054828f028e107c42881a31505049e171864308c10406004813501ba049c3f040dd81ba0694080879505561dfc040c4c700360202080c0dd0306069400481510bde108c49486f703d222fc0c084c70116095c2798223020207cc12e859c838310841bf4151834a002409a831503d2006c0aa40dd81ba1e540e082ab0efe131c0a681510871070606e8b2880e301c41ee40dd83d20bd41588181098e0f2c06e810883030aac0f2415f801204d406b4151810e02ac06881510801010e0af843b0239004e1a783b707da1062004c0130302010c170809912fa00220dec09f015e1b72033c3bd00ce0fe425c41b984b6092c22f40138086004c0c08009083e109445e80b1114621ac0d9caab1282019407286030382220a0adc26502b60a520aac0050531042600287a8802700242148012814b0b8c10540138012010c0028013030200d40848425101602c44518155014a250454b41098086002417180a904161094084880a82ab00241a789cd114a0fb417783a905f1004e0c0804305ca0f0c0aa8013025905560aa834505060d1a0d2c2f516510606021800902e710a40954155863a08540dd4013808600241e18437111226241728b4b075e012c00988c310d20c8a0a7c005029e0b9a09ec6dd018623ba096c14707860bac1a3829f08bd04a61d882f6824f0bc458940f581820f7206cc98b09de1ab41ff4099830a22d2021c04300120acc20f80451621010e06b800880272c8430582510c190026021801b086e004c202800502a600241078459094e0e94250824905ce0f5a004c0130086001409682e50306006c202817105d601ec0f48153049a10dc00480f50696180c2048419077a036415880990279002602181830026054c002812d05d60b9421b840506360cdc09381fd043e0d3c1248a0300ea04a406680b90ff6002404d81b307f1049e18d81bb080a05c409682e500f6054c1268005003607a421b8143043e0d3c124807502520334049812709bd050e0a9800505cd04de17381ba825b101415081bb086e10141a38143082a12543064127827a0fe2021c013000a004c0218119880a054c1a5825704aa016e30184090371010e009804303760464093834f0492280c02d8082824f059c0dd411980860a6207ac34f03f1010e021801301ea07a412b81f281eb010c0098405030604dc07a811902a6010c009840506960d1c11a86030446102420a854b052e1b8c44e822703790466125811881eb04dc20281550232060420281270a2608d412a86030462102420a84190a960ef414b88c7061a04b407a86e30ba61e34363889d08422abc10085a902ea112411e4155849609ca09bc513080a053409b82350496180c2048415034a152c14b83470dc60b8c363889d11022bfc0b9877c826f05341a54043840e004c0dd8155080a1984021407b8e3e1df2021c207002606ec0aa8319080a060c0f4851302ce0d3c03e80cd008611041e285f70dfe1aac2ba854b026e01ea0fec01303fa06ea103c013037609240fec31902cd074e1db844d07c602841f580ff087d050e1a3834502861be20d2c40503020b4c12184190b620b320adc2b90576074c0ad80e90349059e0aa82e682970ef41da83f9082d034622b836c80b7054c1c2805b0546034206ec087029a02ac0f084a700ee0e840b3401381ba0bfc00982b508b2090415982a50162052a009c0dd05560bfc05888a312820fec0728013054e126c24a83b507e6105403d8391045a2c1446a81c703fa081a186c8c70b42297217fc0dd05fe0e242138403008a196a17fcb67071103763e784210fae0d3c1248a0306fe037450882fe846309241a78181025208c420c42ff816213945538afb11460a2c4a083fb0b6e2a5c0728013049201d424d82fe83cb1dfc0f28130859f109c1c4425987e2130a009c457002508c6118832700d5065e12b84f3032d090e0a6831305a609620cbc405032d063e0a6818e811b023449f849e831f096c0c5c0870156062a0c1c1830fb6063c155401184f2004210fc44f02a60b220c1c183031e087a10ac2150f7106f617082cf06c9063e0de818f04850bb61f284a2859b060420a82c50832142c1de4197865e167458f83d1032d0a860aa8a68853f09540dd42518726116a0c7c18f04a1097e17b828e831f0acc0c7425196be097a123c9d7114906fe2028153007e06ec1a582570c0609140e281bf0812105440484e7124a0ed420c4197877a0cbc0dd845d032d082e054828e83fb001c2a041f9849210620e6c27b04f21b720cdc063077a07f419483f9076a0ddc0948374832f0cbc1e78416826b04d4155418b8316078209ac13516c2065c22c8aa7033310a432d419783f22d820c7caa70f5d04d609a8b60831700940904135866a2a9c0cc411587ee2b72082c153098e001c00d8257011600141a58105001a13e41e881df0a7e06ec0ff8231066604d406f81150316066c26c8351031a088a0c5c3f70e261342082c01b000a205c0828427108a0a8c14c41058036041440b408184ae022c0f9822303fe0f4404041698446013c0ff83d1002d04de2da83b7076a0a7c124834f0815020e0418816825309241a7807a820b108442840b384920d3c4524083884e211200ac15306d5004e22680b10016) (ReplayFast.packedGroup 6 0x100c00781e9049e0dd400c84f309d600cc0d6801d035e1cdc15480d503e901762e7830104ca015a02ac1e900aa131c00782d702a60344002805d00f600741b882b1001e024c0688097023e07dc250407b80ba0ac40c184ab098e003c0f3800500ba09841278153069606e416b807b0f4605bc00482fd098e03442e783ef0806023202ec00f05ae131c0a980d10f0a0174210878d074e1fec049c317021501760c184c7001e06e416b81e700f600143bd82650012093c0a9834b05fa03442e783ef095601743c6808d80ae1bdc50c84410c09015e2c488bf0582048c15d861b01d603bc332405583d2006c0078009026a0c5412984c702a604140dc80d109420d2c253813907a201ac1168229013601341b88401013e1bac0bc81c90b1a0842017c411081500560d3832c801f015c007802f002a10a4025c00512aa0a8c05885bd0559003e0178057002a109c210883b0012029c2b981830096003c0a9808d0776042439885cf1352024c04e805506c102760c180090096173c05389a90dee162402b8275017607442dc85bd07d221dc010835881271bf436486f7114e012c0538009030612ac4e883791329023605480a501be030c5064057802a10a40178153000a108404e80a70ae6012c2f785410012173c0c189a90e061bf434786c9015a03742a580570ef61eac5a881b10952169c1ae837d15ae29fc049823500ea100438a83430b46025a02bc0ad005e001407180a70ae6005404e8429011a054c21082b10e2e1e341f080bb0efa015c2c3807503fe0f7a02bc02f000a038c00a8421014e15cc158878d09ea02741f087170852054c05680dd0a9602340de8159034e1f7402b82fd0686180c0e28b448177060c004804b0b9e029c4d486ff0d56057428a86fd0d9203cc37b88bf0b121a4400a894906020994238851d02461d1c07783c7017629fc11d815a815b00bc00280e30306002402585cf014e26a437e86c90e061a3c2b98015013a10a404684210bde088c056877b0f562d440d885a706ba2b5c049858700ea10040ff80e108ae10ca056c02f002a027400280e308420ac43c683e10366027400a8421014e15cc02582b10f1a0f8438b85ef005e10a40468223000a038c04f80af037a0a740e68159034e015c056816d02d60afc46540ad80120c240c180a70a2a012c2e789a90dfa1b2407986f70f8a02b459185a506c60df453f8a4b047618541838a85022e110c076842e80af060c004804b0b9e029c4d486ff0d56057428a86fd0d9203cc37b88bf0d2200bc00a82db0c3611c43a380bb018e035430181c702da1f140568b230b4e0df414a8a7f034208ec33c867d0bf611d402b408d82a6021c05581e10316161c20980250e220b4c046811a81c7060c004804b0b9e029c4d486f7117e229c2b984230de619fc149877a813b0054017842700e1005601780e3013a02c44518015000a029c2b98009009602c43d185ef088a04cc3de841f01e2057a06ec1830012012c2e780a713521bdc45f8abb134a0e7a04ec02f0012029c2b9804b01c6003c405800502a61e8c3f287270012012c2e780a7030626a406e86f70836162404e826f02f6069c25d816b03a209d447587bc813b20341dd809d03461aea007c5ef084a111400740e3825600ba038c78b05620422017c02f059e01c402585ef038202c4451895515560b64136825e805f00bc0718aa70cb61f3a071c0c9001100be01780f480e30bd40388425071202c40a88183014e012c00485cf084a0e242f782f500e202c4451812713520bdc37e826d0d920ff41ed828a8097061c081810102ea054c025842701c62112025c18702ea040417288f305ba040c5a5804b071621a41cd842706c1061e0818101001204d43f08175030d0576053800902ba060a0c3c427051a0e220bac4290207040c40b415d8aa62bc2081c101020604a617288f31696012c35d4103801204d43e74101820204a43cb8009026a1dfc21484270f1611641e48153094e05740814129856204a400284290562109c094810902a61ed41e48459094e05740b7c4210395057653a83a10c0904a6004813505d104063c282b1001204d40ea87ce81c309140d581eb09f608ca06ec0090b9e029c0c189a90dee22fc2558a4d167220140c3816f02ea08ec0fd40b584561072053c0a703d102b6225835f0c3a17d2053c0e1015a03742638257014e057413f8153000a07cc17e80b501c60b4205ac009030602d449486f7117e27a41cf86fd0d9216242e7851b015a109c3de87a304ca09d415d8123043a075c07783d508ee12ac12c866881c302d42f780ad01ba03841c480b112aa228c0a8826d05ee0b62070c3c1001102d60f480ad001204d418a80dd02a602d407180e0816b02b400d8b42815b07a406e80b5084a02b40808429101604a4058841f02bf228c0d9880c8253060c00489b70dfa1b2428d84ab12e20dcc2614101871217bc058812902a103860078643108902b606e8425016a0e340af8061015a02c4451841f03662142030c2e51696012c46180b100c102b605888a3083e21444e683fd12820ea407082f9018610c4596803515590276056809d0d7502d606e80b5084a02a4171828f02f6040445188c307b1040617180a9051e28340a3841f034620ea05ac425020203741c48127016a05464f88b1311860a3c1598b06824f)))) (q (q (ReplayFast.packedGroup 6 0x10e06a8399072a03840d3804b014d00c6007824108b200dc048806309ea0f8446589cd059605dc13c8107057a006423c843f005f103c06380fe8033011402c8094802f21b4007802f002600dc048801901aa00c422380ad002e025402c80e30c12041c22a401788a6240c08382ca8027003c02183c30026054c04280528027010c009800f07860ef403f80370122018c00c80d500ba05c40968375015a12cc027837707a608bc00b83f9037601ac26f83f50831004e02183e1012e003c03083c3077a01fc01b809101aa05c409680ad07a6013c00b81bb0026052c26f4043801e01fc02184590792054c02984a70592044c17387108087010c007809f00b221b406a801900fe024403184f51196019413e804b0169027e06a8063017e02bc02088b910da019604f84f500c902d63ee81a7014f107411281c880cb280c03282888087003c04882d502c200bc03f803700c6035402e817106ea029c02280590c020f4c021804f002e07fc133806301aa017401b800f012203f439e80e1016a0b12021c0910156051c06c80430125029e03180d500ba0b5404880af0c1e010422983550126053c13d80fa805f018c27a83e10112025c017403781de003a018c037006100be03184f50fea00ba04ec1ab018102261f1838f01ca025c1ca408586221134250400f819e003a019c04500b21c9200ac03303d1003e007827f0262005400782b10f462c440a984210f56021404e809f034502161f0810d02a6018c06a805d017e021419484ff0a06034c06888cb0dce06ac044887e810b018c06a824b010a072422681a702ed021602b80a701250056279800f04fe018c158805d002a03e402582870236021416c411b801e0ac4588411784460adc18540f984ae018c279805d00ae07240e78221034e00fc441835500d6027c509408582a6095c04e808b03e602140d4822280870f8c16980f900861d9a072c5ed01c9003e00c800e800706fc00140318062000a088c40700050436086800280a7014c001410b8222000a006c00d0005041619080028207085c0014101875a000a07bc239000503d6102800281e7062400140ef8692000a076c209000501a60348002819f033c00140db81b6000a072c19f0005038e0e1800281230244001408f811e000a070c20d0005037e1b3800280a3014400140dd8d0e000a06bc53f00050356276800281a31f9c00140c18e7e000a05fc8250005018e0318002817725ec00140af8ad2000a056c75d000502a60ab8002814f0d6c00140a1863e000a04ecb010005026e3f5800281330abc001409792f2000a049c7790005017e02f8002811b0cf4001408195ca000a03dc8e3000501e6532800280e324b40014067937a000a02ec98500050166292800280af13540014055899a000a025c17d000501263458002808b14dc001404189a2000a01ec4b7000500e61618002806713e4001402b831a000a007c0c1001d00962208926801f003c00c8796801f003c00cc0030162018c2768985031a014416f829a801f1dec13b802b001e2ca4001840500c613b44c28197004a05f40de8287014201dc08687fb036e019a007c02b0ef6000c00785cf00c60fbc2768785165200cc0408795151e1bdc2c488bf08421e341f084f5021a00643be826506020aec13481230082017416d80ef079a1acc25840338006018c276898505b200cc2d7828706ea069c34b4033800613d4055814700ca037c43f8603018606ac0da401182a602ac12d8087023a2244008893f00f2127a015c00300c613b44c2818904960e0c2b281cf0356069c01f888300d606f45098354804b000c03184d506d2066a00cc003130a085c0e687450b7e17b43fd40158682000a007c4c10007003c01280450332000a007c019001e0bd4001400f801e035c001400f8006003c00a8b28804b107c001401992fa000a004c3d70945000e00c8009000601c400c80030012003c1708360803300640048427001e0644170813b167900760a98032803300240a98019167e003c07340198092002600480030191005617080988023272400880248007006400781830006061c289818101620bbc05f88a301ca2a7c5668acf054e08fc01584ab0355000e0048005009600740a980190ae60fbc00781830092144c001877b0f0a00543be88810602099437b89490a3a162445f842101de03a413a82db12ca01741e684ad0d6e23b40ec4015801e092c131833903fe00fc2c381bd0702016446940038032060c00e804b0092144c00485cf000a003c125833507de0ac40ee89a90f3e1c6c37b86ff0842162445f86ab039600e4130871f024608740b1854b0aa2153c00182fd002a01dc2098075007a030c0ca81db0dcd00561f080050496027c05786e7034e005419880d50e8e11fc03581db0329000e0c180090b9e26a437b88bf0b12087437e86c90842144c28e805712d603ac07784ad0006185c5914039800a054c007800904c60ce417e830f03fe201403a80390702027c3734049801e054c01dc15500670f2412640258242047402480f70de90076007818e8033006400781e9049e007415580b1030a0bbc05f88a307f6009419581c7000e084427484f2803b006402a800f03d2093c00e84f30076061405f81ce803b01543e780350c3e0154201837f12aa273417780bf155a125435c4019808a) (q (ReplayFast.packedGroup 5 0x4600e85730022020c2b9801102a6007e00280e70289006600485510b9e1464007896f078a1bdc24f88bf12a1004e00b81730026006400dc2b1039500660f4801900360054030401983d2054c2638015000a00640214013801205cc009401782e61e143c68017003e00143bd80210792087c029826a804300242a887970b9e2a3c28c86f71496229c45f837b100a0a4c271401f801205cc00f878d002e15cc3c2801d01e6092c3cb85cf02a600143bd80210de61c3c38484270cc622743c58023004e1df413288810572143c1dc40278012054c125834307c2025c086800501e600d40ff803f027a073c085808d01da01542198479048d008e00487850b9e109c3c585730de61c2444e870f0cc61a4c3c6878104c6286454385a915121df422085f904ea099415d81770cde1a0c07580e902b200b40ec819d15510086002877b05fa0c041408338803f1e343c284270f16021c165401783d2005400d801700c2131c0a6826b00330f8404381650942028c23c803d0096037a00bc009002707a412b8015007203cc0ef800503e60414011400f8a32292a005c02701710026067802f003e010400c801b0122018c077802b002e02a40228059001e0ef417d8031002607c4010803306aa002c22783110832223c49e80088067024452180da804300ac031826f0041004e1368835089e004a007c01f0082003c00c80c88053024402280bc803f007c1de8041005e003c03180d50056005c01880570756037402881a706aa00a406b80bb00ea043a00fc041005e013c0078b61002e035400f80dd00a22c4c0d389ed0dca01a401b80d6803f00cc015806301aa015c00784270136012400f8076806700ac03180d500ae09fc007838905a200cc19f80dd00a2035c05b404f808200ac03180d500ae013c171803280c3131c12b8101011607cc06b816880830104098800f167e0e2202ec3cb0289013e00780c88083003c0208043825e0512020c00f087100de17b82028067019c03d88fd04e202041aa402f884a00ba018c3bd07ce0272017c00f1179006617280d500f22d2c03d802b04e202041aa80a8802f00ac05f400f819e003a009c0910065003e0078063002e0ef400982fb00a6021418880890282074c0a4401390da005c1de800f0122018c1f08097002602c40c980f705e5004e007803100c6005c1de801907c2025c04888cb002600dc01781070082118c26f805907f2143403180d5015e07b2020ca7500e2024a018c455059500be13c827b08521aea00cc3e108a60fb404482cb112200bc2aa40178026003c00b803106ea1164050801b0482018c06a8043003202fc05788b90081) (ReplayFast.packedGroup 4 0xd40598249069e21fc03e828511d2002c08a8098800705cc0008003000e002401a80190376004402e400782a6101400a81e9000e27da001c00d001217bc20280030026005c00c83130376088c15040198ae6054c202899100b60d2a00bc439015601da009c00902a6101401a824b069606ec13580118166059a006c79502a6005412b81f3000f095c20281bb07a200342ce800705d900060008421025500060b980170026006c008800103ba0ac42138108801f28a408440018012000401a8a5905320f2410f8052800300240a98551066a17bc2e78519001e2a3c00c88c700de1bdc0008235046e0ac445f8109073a0e7c4a7808705fa049408b83428023054c01d8153003e002412580f3000a00442e7801d02a615cc19a83e1021a025c1588213073a008417e833904c61e6c18183050046253c384889d15122a1c4b785a9004a17fc287817700da0f5c026849f042211e40f188fa8047002419a839d04260f8404b810d01e600142a88573006a11c42068aad114a030c2d586e700461bfc35581630a1e144428b81ef085623ec1cb813f0521008e5448a870b5207ba010c009056204ac2e78551100a011c38787090e1a1104221844b0cc6227435386ab02ee2a1c4b78159070e143c340810b0f36098415c80cb0432086c2bc837b09c5))) (q (ReplayFast.packedGroup 2 0xac02f838d1686109c094400d800200ac02f800f00120004081800b001a03c419d400d80020144170819102fe0ecc1b0400b80120004028802b03d2005404781110136001e05880f4800709241a784a1019a19ac50a4001800a05cc0008003000e15cc0a98405023206ec18d8299025a050c00480290122) (q (ReplayFast.packedGroup 1 0x600280110012003420280010056017c01a80a5001e0b940a98003001604dc00c4011800200ac212805f1179003e2028073054206ea006c00d0002) (ReplayFast.packedGroup 0 0x314000865b084e000a000c001140e000e00180010711000e00382ab03ca))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h30 h44 h58 h60 h64 h76 h84 h92 h100 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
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
  have good : Claims4 f s2483391 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4096,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1111,(R (R Z2169 u108 108) u122 122),Z3198⟩,⟨Z386,(R (R Z1313 u30 30) u58 58),Z2418,Z3524⟩,⟨(R Z647 u69 69),Z1566,(R u101 Z2732 101),Z3878⟩,⟨Z897,(R u37 Z1875 37),Z2888,Z4020⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4117,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1161 71),(R u60 (R u44 Z2231 44) 60),Z3247⟩,⟨Z472,Z1387,(R Z2484 u108 108),Z3663⟩,⟨Z704,Z1591,Z2781,Z3909⟩,⟨(R Z940 u20 20),(R u101 Z1932 101),(R u57 Z2923 57),Z4037⟩⟩,⟨⟨⟨Z264,Z4135,Z264,Z264⟩,Z1210,Z2329,Z3304⟩,⟨(R u76 Z522 76),Z1487,Z2541,Z3763⟩,⟨(R u76 Z791 76),Z1652,Z2801,Z3930⟩,⟨(R u84 Z1009 84),(R u101 (R u71 Z1999 71) 101),(R u121 Z3036 121),Z4055⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4156,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1239 57),Z2371,Z3382⟩,⟨(R (R (R u76 Z596 76) u92 92) u108 108),Z1537,(R (R Z2618 u52 52) u59 59),Z3826⟩,⟨(R u65 Z845 65),Z1726,Z2841,Z4000⟩,⟨Z1054,(R u121 Z2093 121),(R u121 Z3137 121),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4104 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1121,Z2214,(R Z3205 u122 122)⟩,⟨(R u65 Z421 65),(R (R Z1337 u92 92) u122 122),Z2432,Z3563⟩,⟨(R Z675 u30 30),Z1572,(R u101 Z2740 101),Z3882⟩,⟨(R u84 Z903 84),(R u101 Z1889 101),Z2895,Z4024⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4121,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1169 71),(R u60 (R u44 Z2240 44) 60),Z3258⟩,⟨(R u76 Z478 76),(R Z1391 u92 92),Z2488,Z3670⟩,⟨(R u71 Z736 71),Z1597,Z2788,(R Z3916 u100 100)⟩,⟨(R u84 Z948 84),(R u101 Z1936 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4041⟩⟩,⟨⟨⟨Z290,Z4140,Z290,Z290⟩,Z1217,Z2348,(R Z3311 u124 124)⟩,⟨(R u76 Z529 76),Z1497,(R (R Z2567 u52 52) u58 58),Z3778⟩,⟨(R u76 Z797 76),Z1656,Z2805,Z3962⟩,⟨(R (R u84 Z1018 84) u92 92),Z2027,(R u121 Z3040 121),Z4059⟩⟩,⟨⟨(R u71 Z332 71),(R u57 Z1253 57),Z2378,Z3388⟩,⟨Z602,Z1541,Z2642,Z3833⟩,⟨(R u65 Z856 65),Z1755,Z2850,(R Z4005 u100 100)⟩,⟨Z1062,(R u121 Z2106 121),(R u121 Z3144 121),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4108 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1125,(R Z2220 u108 108),(R Z3210 u122 122)⟩,⟨Z436,Z1341,Z2463,Z3572⟩,⟨Z694,Z1582,Z2755,Z3898⟩,⟨Z907,(R u101 Z1895 101),Z2899,Z4028⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4125,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1175 71),(R u101 Z2304 101),Z3262⟩,⟨(R u76 Z482 76),(R u60 (R u28 Z1398 28) 60),Z2511,Z3699⟩,⟨(R u71 Z745 71),Z1604,Z2793,Z3921⟩,⟨Z961,(R u101 Z1940 101),(R u121 Z2938 121),Z4045⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4145,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1222,Z2359,Z3321⟩,⟨Z545,Z1528,(R Z2588 u122 122),Z3786⟩,⟨(R u76 Z802 76),(R u37 (R u1 Z1677 1) 37),Z2811,(R Z3968 u100 100)⟩,⟨Z1023,Z2057,(R u57 Z3110 57),Z4068⟩⟩,⟨⟨(R u71 Z361 71),(R u121 Z1271 121),Z2382,Z3443⟩,⟨(R Z621 u5 5),Z1545,Z2646,Z3861⟩,⟨Z873,(R Z1761 u100 100),Z2858,Z4009⟩,⟨(R Z1073 u69 69),(R u44 Z2119 44),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4113 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1132 7),(R u44 Z2225 44),(R (R Z3233 u59 59) u64 64)⟩,⟨Z459,Z1379,Z2476,Z3610⟩,⟨Z699,Z1586,Z2768,Z3904⟩,⟨Z915,(R u101 Z1901 101),Z2907,Z4033⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4131,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1197,(R u101 Z2313 101),Z3294⟩,⟨Z491,(R Z1469 u30 30),(R u121 Z2525 121),Z3754⟩,⟨(R u71 Z751 71),Z1635,Z2797,Z3926⟩,⟨(R u84 Z1000 84),(R u37 (R u7 Z1973 7) 37),(R u121 Z2942 121),Z4050⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4149,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u84 Z1227 84),Z2367,Z3328⟩,⟨(R u76 Z583 76),Z1532,(R Z2593 u122 122),Z3821⟩,⟨Z811,(R u101 (R u65 Z1703 65) 101),Z2834,Z3973⟩,⟨(R Z1046 u5 5),Z2064,(R u57 Z3117 57),Z4072⟩⟩,⟨⟨(R u71 Z367 71),(R u121 Z1279 121),Z2409,Z3500⟩,⟨Z635,Z1551,(R u84 Z2686 84),Z3874⟩,⟨(R u84 Z891 84),(R u44 Z1820 44),(R (R Z2884 u52 52) u64 64),Z4016⟩,⟨(R Z1102 u30 30),(R (R Z2164 u108 108) u122 122),Z3186,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4100,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1117,Z2170,Z3199⟩,⟨(R u1 Z398 1),Z1319,Z2420,Z3525⟩,⟨(R Z649 u69 69),Z1568,(R u101 Z2734 101),Z3879⟩,⟨Z899,(R u37 Z1879 37),Z2889,Z4021⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4118,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1163 71),(R u44 Z2234 44),Z3252⟩,⟨Z473,(R Z1388 u92 92),Z2485,Z3665⟩,⟨(R u7 Z720 7),Z1592,Z2783,Z3910⟩,⟨(R u84 Z944 84),(R u101 Z1933 101),(R u57 Z2925 57),(R Z4038 u100 100)⟩⟩,⟨⟨⟨Z285,Z4136,Z285,Z285⟩,Z1212,Z2339,Z3305⟩,⟨(R u76 Z523 76),Z1494,(R (R Z2562 u52 52) u58 58),Z3773⟩,⟨Z794,(R Z1653 u92 92),Z2802,Z3932⟩,⟨(R u84 Z1012 84),(R u101 (R u71 Z2000 71) 101),(R u121 Z3037 121),Z4056⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4158,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1242 57),Z2372,Z3384⟩,⟨(R (R (R u76 Z597 76) u92 92) u108 108),Z1538,(R (R Z2619 u52 52) u59 59),Z3827⟩,⟨(R u65 Z847 65),Z1728,Z2843,Z4001⟩,⟨Z1056,(R u121 Z2096 121),(R u121 Z3138 121),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4105 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1122,(R Z2217 u108 108),(R Z3206 u122 122)⟩,⟨(R u65 Z422 65),(R (R Z1338 u92 92) u122 122),Z2434,Z3566⟩,⟨(R Z678 u30 30),Z1574,(R u101 Z2742 101),Z3883⟩,⟨(R u84 Z904 84),(R u101 Z1890 101),Z2896,Z4025⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4122,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1171 71),Z2276,Z3259⟩,⟨(R u76 Z479 76),(R Z1392 u92 92),(R u57 Z2490 57),Z3677⟩,⟨(R u71 Z739 71),Z1598,Z2790,Z3917⟩,⟨(R u84 Z950 84),(R u101 Z1937 101),(R u121 Z2935 121),Z4042⟩⟩,⟨⟨⟨Z293,Z4141,Z293,Z293⟩,(R u84 Z1219 84),Z2349,(R Z3315 u124 124)⟩,⟨Z531,Z1498,Z2568,Z3780⟩,⟨Z798,(R Z1657 u92 92),Z2806,Z3963⟩,⟨(R (R u84 Z1020 84) u92 92),Z2030,(R u121 Z3041 121),Z4060⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u121 Z1265 121),Z2379,Z3390⟩,⟨Z605,Z1542,Z2643,Z3837⟩,⟨Z859,Z1756,Z2855,Z4006⟩,⟨Z1064,(R u121 Z2109 121),(R u121 Z3149 121),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4109 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1126,(R Z2221 u108 108),Z3211⟩,⟨Z440,(R u28 Z1346 28),Z2464,Z3579⟩,⟨Z696,Z1583,Z2764,Z3901⟩,⟨Z908,(R u101 Z1896 101),Z2900,Z4029⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4128,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1177,(R u101 Z2307 101),Z3263⟩,⟨Z483,(R u60 (R u28 Z1401 28) 60),(R u121 Z2516 121),Z3706⟩,⟨(R u71 Z746 71),Z1605,Z2794,Z3922⟩,⟨Z969,(R u101 Z1941 101),(R u121 Z2939 121),Z4046⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4146,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1223,Z2361,Z3324⟩,⟨(R u76 Z573 76),Z1529,(R Z2589 u122 122),Z3787⟩,⟨(R u76 Z803 76),(R u37 (R u1 Z1678 1) 37),Z2815,Z3969⟩,⟨Z1025,(R Z2058 u100 100),(R u57 Z3111 57),Z4069⟩⟩,⟨⟨(R u71 Z362 71),(R u121 Z1274 121),Z2388,Z3458⟩,⟨Z626,Z1546,Z2674,Z3866⟩,⟨Z882,Z1773,Z2859,Z4010⟩,⟨(R Z1075 u69 69),Z2150,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4114,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1141 7),(R u60 (R u44 Z2226 44) 60),(R (R Z3234 u59 59) u64 64)⟩,⟨(R u76 Z467 76),Z1381,Z2477,Z3613⟩,⟨Z700,Z1588,Z2771,Z3905⟩,⟨Z917,(R u101 (R Z1904 u69 69) 101),Z2909,Z4034⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4132,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1198,(R u101 Z2317 101),Z3298⟩,⟨Z493,(R Z1470 u30 30),(R u121 Z2529 121),Z3755⟩,⟨(R Z783 u12 12),Z1636,Z2798,Z3927⟩,⟨(R u84 Z1002 84),(R u37 (R u7 Z1974 7) 37),(R u121 Z2943 121),Z4052⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4151,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1228,Z2368,Z3333⟩,⟨(R (R u76 Z593 76) u92 92),Z1533,Z2594,Z3822⟩,⟨(R u1 Z823 1),(R u101 (R u65 Z1704 65) 101),Z2836,Z3975⟩,⟨Z1050,(R u57 Z2074 57),(R u57 Z3118 57),Z4073⟩⟩,⟨⟨(R u71 Z368 71),(R u121 Z1280 121),Z2411,Z3501⟩,⟨Z637,Z1552,(R (R Z2694 u100 100) u124 124),Z3875⟩,⟨(R u84 Z892 84),(R u44 Z1823 44),(R (R Z2885 u52 52) u64 64),Z4017⟩,⟨Z1103,(R (R Z2166 u108 108) u122 122),Z3188,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4102,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1119,(R u44 Z2172 44),Z3200⟩,⟨(R u65 Z415 65),Z1331,Z2424,Z3534⟩,⟨(R Z651 u69 69),Z1569,(R u101 Z2736 101),Z3880⟩,⟨(R u84 Z901 84),(R u37 Z1880 37),Z2890,(R Z4022 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4119,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1165 71),(R u60 (R u44 Z2235 44) 60),Z3255⟩,⟨Z476,(R Z1389 u92 92),(R Z2486 u108 108),Z3666⟩,⟨(R u7 Z725 7),Z1594,Z2784,Z3914⟩,⟨(R u84 Z945 84),(R u101 Z1934 101),(R u57 Z2926 57),Z4039⟩⟩,⟨⟨⟨Z287,Z4138,Z287,Z287⟩,(R u84 Z1213 84),Z2341,Z3306⟩,⟨(R u76 Z525 76),Z1495,(R (R Z2563 u52 52) u58 58),Z3775⟩,⟨(R u76 Z795 76),(R Z1654 u92 92),Z2803,Z3936⟩,⟨(R u84 Z1015 84),Z2011,(R u121 Z3038 121),Z4057⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4160,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1248 57),Z2374,Z3385⟩,⟨(R (R (R u76 Z598 76) u92 92) u108 108),Z1539,Z2630,Z3829⟩,⟨(R u65 Z849 65),Z1731,Z2845,Z4002⟩,⟨Z1058,(R u121 Z2100 121),(R u121 Z3142 121),(R Z4079 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4106 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1123,(R Z2218 u108 108),(R Z3207 u122 122)⟩,⟨(R u65 Z424 65),(R Z1339 u122 122),Z2435,Z3568⟩,⟨Z685,Z1580,Z2748,Z3884⟩,⟨(R u84 Z905 84),(R u101 Z1891 101),Z2897,Z4026⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4123,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1172 71),(R u37 Z2291 37),Z3260⟩,⟨(R u76 Z480 76),Z1393,(R u57 Z2497 57),Z3691⟩,⟨(R u71 Z740 71),Z1600,Z2791,Z3919⟩,⟨(R u84 Z952 84),(R u101 Z1938 101),(R u121 Z2936 121),Z4043⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4142,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z1220 84),Z2356,(R Z3316 u124 124)⟩,⟨Z535,Z1499,Z2579,Z3783⟩,⟨Z800,(R Z1658 u92 92),Z2807,Z3965⟩,⟨(R (R u84 Z1021 84) u92 92),Z2033,Z3105,Z4066⟩⟩,⟨⟨Z334,(R u121 Z1268 121),Z2380,Z3425⟩,⟨Z606,Z1543,Z2644,Z3839⟩,⟨Z864,Z1758,Z2856,Z4007⟩,⟨(R Z1070 u69 69),Z2112,(R u121 Z3150 121),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4110 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1127,Z2222,Z3231⟩,⟨Z446,(R Z1367 u59 59),Z2465,Z3589⟩,⟨Z697,Z1584,Z2766,Z3902⟩,⟨Z909,(R u101 Z1898 101),Z2901,Z4030⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4129,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1182,(R u101 Z2310 101),Z3292⟩,⟨Z485,(R u60 (R u28 Z1407 28) 60),(R u121 Z2519 121),Z3733⟩,⟨(R u71 Z748 71),Z1606,Z2795,Z3923⟩,⟨(R u84 Z997 84),(R u37 (R u7 Z1962 7) 37),(R u121 Z2940 121),Z4048⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4147,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u84 Z1225 84),Z2362,Z3325⟩,⟨(R u76 Z574 76),Z1530,(R Z2591 u122 122),Z3789⟩,⟨Z804,(R u101 (R u65 Z1692 65) 101),Z2829,Z3970⟩,⟨Z1028,(R Z2059 u100 100),(R u57 Z3112 57),Z4070⟩⟩,⟨⟨(R u71 Z365 71),(R u121 Z1276 121),Z2398,Z3472⟩,⟨Z628,Z1547,(R u84 Z2677 84),Z3868⟩,⟨Z883,(R Z1813 u100 100),(R (R Z2880 u52 52) u64 64),Z4011⟩,⟨Z1076,Z2152,(R (R Z3183 u30 30) u58 58),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4115,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1145 7),(R u44 Z2228 44),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u76 Z469 76),Z1384,(R Z2482 u108 108),Z3620⟩,⟨Z701,Z1589,Z2778,Z3906⟩,⟨Z935,(R u37 Z1906 37),Z2910,Z4035⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4133,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,(R Z1203 u20 20),(R u101 Z2320 101),Z3299⟩,⟨(R Z515 u12 12),Z1475,(R u121 Z2532 121),Z3756⟩,⟨Z787,Z1641,Z2799,Z3928⟩,⟨(R u84 Z1003 84),(R u101 (R u71 Z1988 71) 101),(R u121 Z2944 121),(R Z4053 u100 100)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4152,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1232,Z2369,Z3339⟩,⟨(R (R u76 Z594 76) u108 108),Z1534,(R (R Z2615 u52 52) u59 59),Z3823⟩,⟨(R u65 Z840 65),Z1712,Z2837,Z3978⟩,⟨Z1051,(R u57 Z2076 57),(R u121 Z3132 121),Z4074⟩⟩,⟨⟨(R u71 Z369 71),Z1282,Z2414,Z3505⟩,⟨Z644,Z1553,(R u37 Z2716 37),Z3876⟩,⟨(R u84 Z894 84),(R u44 Z1829 44),Z2886,Z4018⟩,⟨Z1106,(R (R Z2167 u108 108) u122 122),Z3192,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4103 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1120,(R u44 Z2175 44),Z3204⟩,⟨(R u65 Z418 65),(R (R Z1336 u92 92) u122 122),Z2430,Z3545⟩,⟨Z652,Z1571,(R u101 Z2738 101),Z3881⟩,⟨(R u84 Z902 84),(R u37 (R Z1888 u5 5) 37),Z2894,Z4023⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4120,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1167 71),(R u60 (R u44 Z2237 44) 60),Z3257⟩,⟨(R u76 Z477 76),(R Z1390 u92 92),(R Z2487 u108 108),Z3668⟩,⟨(R u71 Z733 71),Z1595,Z2786,(R Z3915 u100 100)⟩,⟨(R u84 Z947 84),(R u101 Z1935 101),(R u57 Z2927 57),Z4040⟩⟩,⟨⟨⟨Z289,Z4139,Z289,Z289⟩,(R u84 Z1215 84),Z2345,Z3310⟩,⟨(R u76 Z526 76),Z1496,(R (R Z2565 u52 52) u58 58),Z3776⟩,⟨(R u76 Z796 76),(R Z1655 u92 92),Z2804,Z3938⟩,⟨(R (R u84 Z1017 84) u92 92),Z2023,(R u121 Z3039 121),Z4058⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4161,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 Z1251 57),Z2377,Z3386⟩,⟨Z599,Z1540,Z2641,Z3830⟩,⟨(R u65 Z854 65),Z1734,Z2847,Z4004⟩,⟨Z1060,(R u121 Z2102 121),(R u121 Z3143 121),(R Z4080 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4107 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1124,(R Z2219 u108 108),(R Z3209 u122 122)⟩,⟨(R u65 Z431 65),(R (R Z1340 u92 92) u122 122),(R u44 Z2440 44),Z3570⟩,⟨Z689,Z1581,Z2753,Z3886⟩,⟨(R u84 Z906 84),(R u101 Z1892 101),Z2898,Z4027⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4124,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1174 71),Z2299,Z3261⟩,⟨(R u76 Z481 76),(R u28 Z1395 28),(R u57 Z2503 57),Z3696⟩,⟨(R u71 Z742 71),Z1603,Z2792,Z3920⟩,⟨Z958,(R u101 Z1939 101),(R u121 Z2937 121),Z4044⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4143,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u84 Z1221 84),Z2358,Z3319⟩,⟨Z538,Z1527,Z2586,Z3784⟩,⟨(R u76 Z801 76),(R u37 (R u1 Z1666 1) 37),Z2808,Z3967⟩,⟨(R (R u84 Z1022 84) u92 92),Z2051,(R u57 Z3106 57),(R Z4067 u100 100)⟩⟩,⟨⟨(R u7 Z344 7),(R u121 Z1270 121),Z2381,Z3430⟩,⟨Z609,Z1544,Z2645,Z3854⟩,⟨Z871,(R Z1760 u100 100),Z2857,Z4008⟩,⟨(R Z1072 u69 69),Z2117,Z3158,Z4085⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4112 u100 100),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1128,(R u44 Z2224 44),(R (R Z3232 u59 59) u64 64)⟩,⟨Z457,Z1378,Z2475,Z3596⟩,⟨Z698,Z1585,Z2767,Z3903⟩,⟨Z910,(R u101 Z1899 101),Z2906,Z4032⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4130,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1186,(R u101 Z2311 101),Z3293⟩,⟨Z486,Z1447,(R u121 Z2523 121),Z3752⟩,⟨(R u71 Z749 71),Z1634,Z2796,Z3924⟩,⟨(R u84 Z999 84),(R u37 (R u7 Z1971 7) 37),(R u121 Z2941 121),Z4049⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4148,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u84 Z1226 84),Z2366,Z3327⟩,⟨(R u76 Z577 76),Z1531,(R Z2592 u122 122),Z3811⟩,⟨Z808,(R u101 (R u65 Z1698 65) 101),Z2833,Z3971⟩,⟨Z1032,(R Z2060 u100 100),(R u57 Z3116 57),Z4071⟩⟩,⟨⟨(R u71 Z366 71),(R u121 Z1277 121),Z2404,Z3498⟩,⟨Z631,Z1550,(R u84 Z2680 84),Z3873⟩,⟨Z884,(R Z1814 u100 100),(R (R Z2881 u52 52) u64 64),Z4012⟩,⟨Z1089,Z2161,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4116,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1158 71),(R u60 (R u44 Z2229 44) 60),Z3246⟩,⟨(R u76 Z470 76),Z1386,(R Z2483 u108 108),Z3635⟩,⟨Z702,Z1590,Z2780,Z3908⟩,⟨(R Z938 u20 20),Z1931,Z2911,Z4036⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4134,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,(R u84 Z1209 84),Z2325,Z3300⟩,⟨(R u76 Z520 76),Z1482,Z2537,Z3757⟩,⟨(R u76 Z790 76),Z1647,Z2800,Z3929⟩,⟨(R u84 Z1008 84),(R u101 (R u71 Z1997 71) 101),(R (R u121 Z2945 121) u122 122),Z4054⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4154,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1235,Z2370,Z3341⟩,⟨(R (R (R u76 Z595 76) u92 92) u108 108),Z1535,(R (R Z2616 u52 52) u59 59),Z3824⟩,⟨(R u65 Z843 65),Z1724,Z2839,Z3999⟩,⟨Z1053,Z2086,(R u121 Z3136 121),Z4075⟩⟩,⟨⟨(R u71 Z370 71),Z1288,Z2415,Z3519⟩,⟨(R Z646 u69 69),Z1557,(R u101 Z2729 101),Z3877⟩,⟨Z895,(R u37 Z1873 37),Z2887,Z4019⟩,⟨Z1109,(R Z2168 u122 122),Z3193,Z4094⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2483391 ok2483391)
