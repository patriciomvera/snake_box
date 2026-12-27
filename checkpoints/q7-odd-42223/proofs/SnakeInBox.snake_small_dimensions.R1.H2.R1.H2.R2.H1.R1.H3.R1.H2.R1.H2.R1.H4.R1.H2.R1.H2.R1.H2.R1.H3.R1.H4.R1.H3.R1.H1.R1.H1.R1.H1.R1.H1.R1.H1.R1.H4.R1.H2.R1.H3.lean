import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2480437 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342685) (lf 155653) (lf 155653)) (lf 6644097059) (lf 127008023060679) (lf 1876069)) (node (node (lf 647185) (lf 105563585773596) (lf 647185) (lf 647185)) (lf 15772016811) (lf 1695943) (lf 7315742821)) (node (node (lf 17044108140563) (lf 13422420040) (lf 17044108140563) (lf 17044108140563)) (lf 1499191) (lf 123709622509781) (lf 1126035161941164210)) (node (lf 87971467575436) (lf 106115691372703) (lf 9298167940976811344076) (lf 3219847))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (lf 6778298373) (lf 114912455614661) (lf 57731273252903)) (node (node (lf 2214731789) (lf 13087703092) (lf 2214731789) (lf 2214731789)) (lf 7449468967) (lf 15101206673) (lf 69826438324327)) (node (node (lf 100615985488019) (lf 15436734566) (lf 100615985488019) (lf 100615985488019)) (lf 9076653869361651925158) (lf 6376104027) (lf 16980599003)) (node (lf 10805829787) (lf 106115691389105) (lf 140202833862875) (lf 3260687))) (node (node (node (lf 188423) (lf 13422878792) (lf 188423) (lf 188423)) (lf 10847144912193109417990) (lf 876635) (lf 9076870067985174806694)) (node (node (lf 11879587985) (lf 116560447045686) (lf 11879587985) (lf 11879587985)) (lf 1369129474381430800) (lf 1744981) (lf 17248936173)) (node (node (lf 101715631349911) (lf 126458870415456) (lf 101715631349911) (lf 101715631349911)) (lf 12819194011) (lf 68725987057755) (lf 140754468831452)) (node (lf 53328528777241) (lf 811075) (lf 53332622835744) (lf 3227943))) (node (node (node (lf 13490004101) (lf 100065759117336) (lf 13490004101) (lf 13490004101)) (lf 15637880999) (lf 7315628109) (lf 1908937)) (node (node (lf 46730922074131) (lf 139650862661696) (lf 46730922074131) (lf 46730922074131)) (lf 1482931) (lf 52232641470535) (lf 1007699)) (node (lf 10671595675) (lf 1423205656265392156) (lf 123709890978005) (lf 9445881518900173848766)) (node (lf 106113677893785) (lf 125907840344261) (lf 9445746396616225063072) (lf 3260743)))) (node (node (node (node (lf 9518817198302440767492) (lf 3318163) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11476967587) (lf 1646665) (lf 486444291670442020)) (node (node (lf 9961593105864873607174) (lf 10469629980) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 352293) (lf 53331750395977) (lf 7315693645)) (node (node (lf 47832447000599) (lf 123158724870216) (lf 47832447000599) (lf 47832447000599)) (lf 34638307581975) (lf 123709622509721) (lf 16577781975)) (node (lf 120957017759884) (lf 12819292335) (lf 53332690034775) (lf 3285391))) (node (node (node (lf 4630618117) (lf 10469212167) (lf 4630618117) (lf 4630618117)) (lf 125906229436579) (lf 128107668906183) (lf 495453140528414790)) (node (node (lf 5435957257) (lf 116560312827956) (lf 5435957257) (lf 5435957257)) (lf 12819243183) (lf 6107603027) (lf 13503516619794991923246)) (node (node (lf 6715326495144419672198) (lf 17047347326) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9076653868811560468630) (lf 8255168603) (lf 2089211)) (node (lf 10671579287) (lf 141300197744801) (lf 140202833862815) (lf 3227925))) (node (node (node (lf 1237127) (lf 14362001415) (lf 1237127) (lf 1237127)) (lf 12282355879) (lf 1794253) (lf 7047274569)) (node (node (lf 1204243) (lf 139650191573046) (lf 1204243) (lf 1204243)) (lf 12953460881) (lf 50583239802948) (lf 16040927441)) (node (node (lf 119309428072601) (lf 138553766936676) (lf 119309428072601) (lf 119309428072601)) (lf 137451705548954) (lf 53332555767885) (lf 69827243532351)) (node (lf 53328528744465) (lf 1859779) (lf 123710025212065) (lf 3178801))) (node (node (node (lf 13490135177) (lf 109961363914776) (lf 13490135177) (lf 13490135177)) (lf 15637880997) (lf 15906513101) (lf 8255299691)) (node (node (lf 29139004497941) (lf 1695939) (lf 29139004497941) (lf 29139004497941)) (lf 12282388643) (lf 47834259308566) (lf 679987)) (node (lf 10671579283) (lf 69823350956087) (lf 121510733455517) (lf 141304359002305)) (node (lf 123708011454621) (lf 125907571875973) (lf 6778806307) (lf 3195211)))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 1597573) (lf 1597573)) (lf 15235113123) (lf 44535120453641) (lf 1062977070778040516)) (node (node (lf 1302663) (lf 123155772080156) (lf 1302663) (lf 1302663)) (lf 303117) (lf 12396644407632502292496) (lf 16980484331)) (node (node (lf 84022336846697872777953286) (lf 139651399532616) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 34088551759894) (lf 119311307448473) (lf 2056315)) (node (lf 4228128799) (lf 17114325151) (lf 53332690001951) (lf 3178761))) (node (node (node (lf 11074084997) (lf 12214255623) (lf 11074084997) (lf 11074084997)) (lf 125906229436549) (lf 8560226109437932765320) (lf 495452590436827174)) (node (node (lf 2951695242168969035784) (lf 126455917625396) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 16040452267) (lf 102157552558725185994768402) (lf 16040943791)) (node (node (lf 18143619768341) (lf 126458065109076) (lf 18143619768341) (lf 18143619768341)) (lf 12953526455) (lf 16846135515) (lf 68727732019293)) (node (lf 14966579351) (lf 1153027620231119008) (lf 9371954918370892693662) (lf 3277079))) (node (node (node (lf 40133852209157) (lf 15301927012) (lf 40133852209157) (lf 40133852209157)) (lf 8486322024707295297670) (lf 1794243) (lf 128108608659657)) (node (node (lf 1812127763) (lf 12885549120) (lf 1812127763) (lf 1812127763)) (lf 1466419) (lf 119311307530437) (lf 15906513073)) (node (lf 972878684850667656) (lf 8389140533) (lf 53332555702301) (lf 69827176415294)) (node (lf 87046201075363972919820304) (lf 55531042054213) (lf 141302345474209) (lf 3244351))) (node (node (node (lf 5167620109) (lf 117657945423896) (lf 5167620109) (lf 5167620109)) (lf 1044931881714614408) (lf 15906611405) (lf 15906726115)) (node (node (lf 46732801155093) (lf 14362894422) (lf 46732801155093) (lf 46732801155093)) (lf 1482805) (lf 122609976631447) (lf 2023635)) (node (lf 1286173) (lf 69823216672799) (lf 123709890928797) (lf 17249050849)) (node (lf 123708011454609) (lf 7822338331541218279556) (lf 106993846205060452603936802) (lf 3178833)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (lf 6778298403) (lf 360328107062231048) (lf 1062977070777794724)) (node (node (lf 1695919) (lf 139648446742556) (lf 1695919) (lf 1695919)) (lf 1433647) (lf 14027432081) (lf 16980484301)) (node (node (lf 118207768879251) (lf 15033172047) (lf 118207768879251) (lf 118207768879251)) (lf 135802505322663) (lf 977398781112287384) (lf 8523833451)) (node (lf 4228112407) (lf 1581121) (lf 105784551419033653416149022) (lf 3178765))) (node (node (node (lf 13221798021) (lf 1597447) (lf 13221798021) (lf 13221798021)) (lf 56628540137507) (lf 647245) (lf 9076870068535266394278)) (node (node (lf 14026940557) (lf 13087719478) (lf 14026940557) (lf 14026940557)) (lf 8781505959783715651750) (lf 14698602707) (lf 140203773485287)) (node (node (lf 13745371906056) (lf 125358687682646) (lf 13745371906056) (lf 13745371906056)) (lf 106115288703129) (lf 14698569883) (lf 1153060609606910172)) (node (lf 35736342749209) (lf 1597507) (lf 53332689952801) (lf 3178785))) (node (node (node (lf 84122371432581) (lf 16912539772) (lf 84122371432581) (lf 84122371432581)) (lf 15637733541) (lf 1679437) (lf 15638257865)) (node (node (lf 10403111059) (lf 123158187999296) (lf 10403111059) (lf 10403111059)) (lf 3691405347) (lf 118761551708356) (lf 1153052362329948336)) (node (lf 1270031589472165906) (lf 434205) (lf 68725718556701) (lf 9445881521099734106334)) (node (lf 106113677910169) (lf 55531042021381) (lf 8302034753247350751392) (lf 3195205))) (node (node (node (lf 112710479093893) (lf 138548666662936) (lf 112710479093893) (lf 112710479093893)) (lf 1400875) (lf 647239) (lf 15772442795)) (node (node (lf 46732801122309) (lf 15436636262) (lf 46732801122309) (lf 46732801122309)) (lf 12349513906) (lf 9076798002144061571222) (lf 2056371)) (node (lf 6241361941) (lf 12953575599) (lf 139103053717709) (lf 1157564759124213952)) (node (lf 8265006124671624741008) (lf 56630687899719) (lf 15772475619) (lf 3277139))))) (node (node (node (node (node (lf 286725) (lf 3162463) (lf 286725) (lf 286725)) (lf 6644129827) (lf 7896134315035445444742) (lf 486445941139456068)) (node (node (lf 385055) (lf 10469531676) (lf 385055) (lf 385055)) (lf 15771984035) (lf 1827023) (lf 8389501035)) (node (node (lf 30238247673875) (lf 13893173320) (lf 30238247673875) (lf 30238247673875)) (lf 34638307680295) (lf 119311441764553) (lf 17114783975)) (node (lf 120957017759898) (lf 140200686117047) (lf 8265136760400524181660) (lf 3227907))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (lf 55528894275589) (lf 119310502125765) (lf 61029808365639)) (node (node (lf 5435957261) (lf 109963242962996) (lf 5435957261) (lf 5435957261)) (lf 7449600047) (lf 8265082710607389065360) (lf 61030076833839)) (node (node (lf 118208171532435) (lf 16912449615) (lf 118208171532435) (lf 118208171532435)) (lf 9076653869361651925142) (lf 6241869907) (lf 2072827)) (node (lf 10805829783) (lf 106115691389089) (lf 123710025195679) (lf 3293455))) (node (node (node (lf 319495) (lf 1105999) (lf 319495) (lf 319495)) (lf 11745419427) (lf 12175328519692063703106) (lf 1908841)) (node (node (lf 14027071633) (lf 123157516910646) (lf 14027071633) (lf 14027071633)) (lf 12953460911) (lf 51132995624981) (lf 16040960209)) (node (node (lf 119307817394327) (lf 138553498501216) (lf 119307817394327) (lf 119307817394327)) (lf 104465551409306) (lf 53332555816989) (lf 2089087)) (node (lf 53328528777233) (lf 1614019) (lf 53332488618016) (lf 3260711))) (node (node (node (lf 10268844169) (lf 105563317338136) (lf 10268844169) (lf 10268844169)) (lf 12416589989) (lf 3984911095072614285324) (lf 1925227)) (node (node (lf 29139004465171) (lf 13422362691) (lf 29139004465171) (lf 29139004465171)) (lf 12148170915) (lf 47834326425623) (lf 1007667)) (node (lf 10537361555) (lf 1564735) (lf 139103322218715) (lf 9408965512754617893054)) (node (lf 123705863938201) (lf 112713432342661) (lf 1859683) (lf 3293511)))) (node (node (node (node (lf 1106053) (lf 3342687) (lf 1106053) (lf 1106053)) (lf 12013838499) (lf 44535120453701) (lf 486445941139210276)) (node (node (lf 1187975) (lf 13892812828) (lf 1187975) (lf 1187975)) (lf 892971) (lf 53331750395921) (lf 8389501005)) (node (node (lf 30238650327059) (lf 125357748158536) (lf 30238650327059) (lf 30238650327059)) (lf 34088551858214) (lf 119311441666201) (lf 16577781943)) (node (lf 1302559) (lf 12819292319) (lf 69825498701915) (lf 3293443))) (node (node (node (lf 2483200005) (lf 10470088732) (lf 2483200005) (lf 2483200005)) (lf 12148056197) (lf 128107668906181) (lf 495453140528414758)) (node (node (lf 3288604689) (lf 117659824472116) (lf 3288604689) (lf 3288604689)) (lf 16040468655) (lf 5704933395) (lf 13503584176538449985582)) (node (node (lf 7895918115861830975622) (lf 117661971955796) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115288719541) (lf 4501428942933745877018) (lf 2056427)) (node (lf 12819095707) (lf 141300197695649) (lf 140202699612375) (lf 3277077))) (node (node (node (lf 1368199) (lf 14362402902) (lf 1368199) (lf 1368199)) (lf 15503581351) (lf 1925325) (lf 7047258185)) (node (node (lf 1543675923) (lf 12885450816) (lf 1543675923) (lf 1543675923)) (lf 1581233) (lf 50583239802900) (lf 17248936145)) (node (node (lf 828750302635278472) (lf 139653278580836) (lf 828750302635278472) (lf 828750302635278472)) (lf 137450900242586) (lf 68725987057749) (lf 69826438225983)) (node (lf 53330676293657) (lf 1613893) (lf 123710025179297) (lf 3309875))) (node (node (node (lf 7379382255801213173892) (lf 10201194520) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12416589961) (lf 14832738501) (lf 7449960491)) (node (node (lf 46731190542357) (lf 14227767363) (lf 46731190542357) (lf 46731190542357)) (lf 12282388627) (lf 51682885550102) (lf 67076786634802)) (node (lf 14698143899) (lf 69823350956079) (lf 139103053766813) (lf 17249067233)) (node (lf 106113677861009) (lf 125908377247941) (lf 7181492323) (lf 3244363)))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 1204359) (lf 1204359)) (lf 8338730055520019054755) (lf 44535120437257) (lf 1062977070778040484)) (node (node (lf 1433735) (lf 125354795368476) (lf 1433735) (lf 1433735)) (lf 892965) (lf 123709085556937) (lf 139104127639781)) (node (node (lf 84023517438318590189256710) (lf 14227767375) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 135802505339063) (lf 123709622395033) (lf 8523849851)) (node (lf 6375612447) (lf 140200551833775) (lf 69825498701855) (lf 3211529))) (node (node (node (lf 13221568645) (lf 12214919222) (lf 13221568645) (lf 13221568645)) (lf 1026919682161262724) (lf 8560262138234951729288) (lf 135805726941383)) (node (node (lf 9731940489) (lf 138550545711156) (lf 9731940489) (lf 9731940489)) (lf 12819226791) (lf 14430150867) (lf 17114718439)) (node (node (lf 13745439023113) (lf 138552693194836) (lf 13745439023113) (lf 13745439023113)) (lf 106115288719513) (lf 14832853147) (lf 68727664902236)) (node (lf 14966841503) (lf 1153027620231053472) (lf 9371950412022486253726) (lf 3195163))) (node (node (node (lf 40133852274697) (lf 15435874311) (lf 40133852274697) (lf 40133852274697)) (lf 11879637157) (lf 1925315) (lf 15638257893)) (node (node (lf 3422740499) (lf 13893107776) (lf 3422740499) (lf 3422740499)) (lf 3691421747) (lf 121510330785989) (lf 1153052362330144976)) (node (lf 7969822190145161576584) (lf 532509) (lf 68725987057693) (lf 69826371108926)) (node (lf 88521357631641) (lf 46734143692805) (lf 123709622460577) (lf 3277119))) (node (node (node (lf 9887797112474236461060) (lf 123155503644696) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1044936279761125512) (lf 14832738445) (lf 16846266603)) (node (node (lf 29139004465157) (lf 15033983072) (lf 29139004465157) (lf 29139004465157)) (lf 29140413874196) (lf 122609976533143) (lf 2023603)) (node (lf 2214830107) (lf 11732696719620923834398) (lf 139103322218701) (lf 17249050817)) (node (lf 7084274890716363292816) (lf 8412634141899923931268) (lf 15504023779) (lf 3211601)))) (node (node (node (node (lf 1597603) (lf 3309935) (lf 1597603) (lf 1597603)) (lf 55528894275619) (lf 468414498119122952) (lf 1892455)) (node (node (lf 927837191354318982) (lf 100067638165556) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719399) (lf 15101206729) (lf 139104127590605)) (node (node (lf 100615985504407) (lf 15301640271) (lf 100615985504407) (lf 100615985504407)) (lf 135802505322647) (lf 1008925627905540248) (lf 8523833435)) (node (lf 6375596055) (lf 4362592305) (lf 105785658228184424664121374) (lf 3162383))) (node (node (node (lf 882795696314450053) (lf 1105987) (lf 882795696314450053) (lf 882795696314450053)) (lf 56628540203047) (lf 876621) (lf 8781695141208057757862)) (node (node (lf 10805715081) (lf 109963377180726) (lf 10805715081) (lf 10805715081)) (lf 1450033) (lf 14430134419) (lf 140203773485231)) (node (node (lf 17593863946248) (lf 126458199326806) (lf 17593863946248) (lf 17593863946248)) (lf 12416622745) (lf 9224371956933029675162) (lf 140754468946156)) (node (lf 53328528793625) (lf 565315) (lf 53332622934096) (lf 3277089))) (node (node (node (lf 9731907717) (lf 17046757502) (lf 9731907717) (lf 9731907717)) (lf 12416589991) (lf 5436448837) (lf 15638241481)) (node (node (lf 14161240211) (lf 125357211287616) (lf 14161240211) (lf 14161240211)) (lf 3691405331) (lf 120960574963908) (lf 1153052362061512880)) (node (lf 1270064574955225115) (lf 1024053) (lf 105180088500219139439820828) (lf 9445881521099734106302)) (node (lf 123705863954585) (lf 97926090784102505085681668) (lf 9445746397716005191840) (lf 3227973))) (node (node (node (lf 112159850864772) (lf 139648178307096) (lf 112159850864772) (lf 112159850864772)) (lf 7181000739) (lf 778319) (lf 9224444023324234498218)) (node (node (lf 83417800140907063963435012) (lf 16912449603) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 101167217918116) (lf 9076770979996205891734) (lf 1859795)) (node (lf 6241361933) (lf 12953575583) (lf 121510330736797) (lf 3162371)) (node (lf 1335331) (lf 98530627489893313900199942) (lf 15504007331) (lf 3195229))))) (node (node (node (node (node (lf 286727) (lf 3211615) (lf 286727) (lf 286727)) (lf 3615787041520735256611) (lf 8486430125394151096454) (lf 486445941139456036)) (node (node (lf 647199) (lf 13087506460) (lf 647199) (lf 647199)) (lf 128654538793122) (lf 1958095) (lf 68726792429645)) (node (node (lf 30238650343447) (lf 116561655005256) (lf 30238650343447) (lf 30238650343447)) (lf 34638307680279) (lf 119311441764505) (lf 17114783959)) (node (lf 990879889489084556) (lf 140200686117039) (lf 9298154428528259072156) (lf 3252619))) (node (node (node (lf 2483101701) (lf 10200743943) (lf 2483101701) (lf 2483101701)) (lf 12148056227) (lf 110514274869385) (lf 56631493189671)) (node (node (lf 2214731785) (lf 12080242740) (lf 2214731785) (lf 2214731785)) (lf 11879702699) (lf 1728595) (lf 69826438324271)) (node (node (lf 118209782145171) (lf 16913129596) (lf 118209782145171) (lf 118209782145171)) (lf 9076626847213796245654) (lf 8255152219) (lf 17114816747)) (node (lf 12819112095) (lf 141300197744825) (lf 140202833862871) (lf 3326223))) (node (node (node (lf 581639) (lf 1695879) (lf 581639) (lf 581639)) (lf 12282290339) (lf 1695949) (lf 7047274597)) (node (node (lf 14027202705) (lf 125356540198966) (lf 14027202705) (lf 14027202705)) (lf 1450159) (lf 46734814781461) (lf 16040960177)) (node (node (lf 101715094462601) (lf 139653010145376) (lf 101715094462601) (lf 101715094462601)) (lf 137451705614506) (lf 68725718605909) (lf 69827243663455)) (node (lf 53330676293661) (lf 1630403) (lf 123710025212121) (lf 3309863))) (node (node (node (lf 110511187435657) (lf 10201096216) (lf 110511187435657) (lf 110511187435657)) (lf 11879620745) (lf 14027432133) (lf 7449976939)) (node (node (lf 46731190509587) (lf 13423370312) (lf 46731190509587) (lf 46731190509587)) (lf 12148170899) (lf 51682885648454) (lf 811091)) (node (lf 120407060603027) (lf 35738356211759) (lf 123709890977949) (lf 17249067261)) (node (lf 106113677893777) (lf 125908377215173) (lf 6913040483) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3195235) (lf 1204357) (lf 1204357)) (lf 11476983971) (lf 40136939708425) (lf 130307497681093)) (node (node (lf 1302673) (lf 116558702215196) (lf 1302673) (lf 1302673)) (lf 401445) (lf 53331750363153) (lf 13429788191944845590604)) (node (node (lf 47832446984211) (lf 126457259802696) (lf 47832446984211) (lf 47832446984211)) (lf 34088551858198) (lf 123709622493385) (lf 16577650871)) (node (lf 2214846491) (lf 17114325175) (lf 53332690034719) (lf 3326211))) (node (node (node (lf 4630683653) (lf 12080021511) (lf 4630683653) (lf 4630683653)) (lf 15369412773) (lf 8560262142083443769540) (lf 468430992672604198)) (node (node (lf 5436088337) (lf 123157382692916) (lf 5436088337) (lf 5436088337)) (lf 11745452199) (lf 6107619411) (lf 16040943847)) (node (node (lf 7896026205551489900678) (lf 123159530176596) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12416639157) (lf 14967087323) (lf 2056411)) (node (lf 14966579355) (lf 869299194036617376) (lf 8265145767599913156766) (lf 3211543))) (node (node (node (lf 1630343) (lf 15033491552) (lf 1630343) (lf 1630343)) (lf 15503646887) (lf 1794255) (lf 1621353597059760200)) (node (node (lf 3422724115) (lf 13087801408) (lf 3422724115) (lf 3422724115)) (lf 1450129) (lf 46734747664404) (lf 17248919785)) (node (node (lf 972865490711134344) (lf 138553901154406) (lf 972865490711134344) (lf 972865490711134344)) (lf 532533) (lf 53332555767837) (lf 69827176546398)) (node (lf 53330676293649) (lf 46734412161093) (lf 123709890961617) (lf 3277117))) (node (node (node (lf 1155085) (lf 13892780056) (lf 1155085) (lf 1155085)) (lf 828759099600830600) (lf 15906480325) (lf 4501501009324950700074)) (node (node (lf 29138736029701) (lf 14228676692) (lf 29138736029701) (lf 29138736029701)) (lf 1466531) (lf 122610110882003) (lf 2056439)) (node (lf 14698111123) (lf 69823350956063) (lf 123709890928845) (lf 17249067201)) (node (lf 123705863905425) (lf 117111747289221) (lf 6913024035) (lf 3260747)))) (node (node (node (node (lf 1335431) (lf 3211631) (lf 1335431) (lf 1335431)) (lf 1351717) (lf 57729796874249) (lf 1044961022799544484)) (node (node (lf 1433759) (lf 126454307012636) (lf 1433759) (lf 1433759)) (lf 892941) (lf 14027432137) (lf 16980484325)) (node (node (lf 84023517546408279781031942) (lf 14228774996) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 105015642841239) (lf 1008925627905638600) (lf 8389615723)) (node (lf 2080595991) (lf 140200551833759) (lf 69825364451415) (lf 3227913))) (node (node (node (lf 11074117765) (lf 12885426183) (lf 11074117765) (lf 11074117765)) (lf 1368103) (lf 8560262142083443769480) (lf 131407143297191)) (node (node (lf 10805715085) (lf 139650057355316) (lf 10805715085) (lf 10805715085)) (lf 16040452263) (lf 14698586323) (lf 16040911023)) (node (node (lf 18143619768329) (lf 139652204838996) (lf 18143619768329) (lf 18143619768329)) (lf 12416639129) (lf 14967070931) (lf 141304224768237)) (node (lf 1318945) (lf 9445602264933327044768) (lf 1843297) (lf 3277083))) (node (node (node (lf 9739988966106397196292) (lf 15436144742) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12416508069) (lf 1925339) (lf 15638257865)) (node (node (lf 5570224147) (lf 116561118134336) (lf 5570224147) (lf 5570224147)) (lf 3557187619) (lf 990910679573217476) (lf 1153052362330144944)) (node (lf 972878685320454280) (lf 1024065) (lf 68725718556749) (lf 140204310388959)) (node (lf 106113677910173) (lf 55530236715013) (lf 141302345441441) (lf 3350935))) (node (node (node (lf 86321394720901) (lf 125354526933016) (lf 86321394720901) (lf 86321394720901)) (lf 1044936280432230536) (lf 15906480269) (lf 15906726059)) (node (node (lf 46731190509573) (lf 15301640259) (lf 46731190509573) (lf 46731190509573)) (lf 101716973740197) (lf 9076798002144061571270) (lf 2056419)) (node (lf 2214830101) (lf 11732696719070564040734) (lf 123709890863261) (lf 141304224555201)) (node (lf 8264866511433774596240) (lf 8412670172895966150788) (lf 15772459235) (lf 3342673)))) (node (node (node (node (lf 873787397950718084) (lf 3342703) (lf 873787397950718084) (lf 873787397950718084)) (lf 3557072901) (lf 468418346611163144) (lf 61029942616135)) (node (node (lf 1187857) (lf 105565196386356) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 123709085524113) (lf 1135037413930598604)) (node (node (lf 118208171548823) (lf 15302516836) (lf 118208171548823) (lf 118208171548823)) (lf 135801968320663) (lf 1008925627771322520) (lf 17114833147)) (node (lf 6375858207) (lf 4362592289) (lf 105785658223678075989245982) (lf 3211535))) (node (node (node (lf 1105927) (lf 1597575) (lf 1105927) (lf 1105927)) (lf 10846928735012479320070) (lf 745551) (lf 9076843046387410583718)) (node (node (lf 11879456905) (lf 12214460470) (lf 11879456905) (lf 11879456905)) (lf 4362477615) (lf 14698569875) (lf 9372022478413690945710)) (node (node (lf 17593863929864) (lf 138552827412566) (lf 17593863929864) (lf 17593863929864)) (lf 12953526425) (lf 1810525) (lf 140754468946140)) (node (lf 53330676293663) (lf 581699) (lf 436900847076114464) (lf 3326241))) (node (node (node (lf 10268778629) (lf 85772107743256) (lf 10268778629) (lf 10268778629)) (lf 11879637129) (lf 6241787981) (lf 1908965)) (node (node (lf 945853788618670227) (lf 126456722931776) (lf 945853788618670227) (lf 945853788618670227)) (lf 11289650596080848748562) (lf 120960776315076) (lf 1153051262549885104)) (node (lf 1270064574820999186) (lf 8389042205) (lf 105181121531399715726917660) (lf 9445881521099733975230)) (node (lf 123708011454623) (lf 97926681079912863791333380) (lf 9445746397716005126304) (lf 3211591))) (node (node (node (lf 112160656171140) (lf 98966515908636) (lf 112160656171140) (lf 112160656171140)) (lf 11745452195) (lf 909391) (lf 1941613)) (node (node (lf 83418980840616371454885892) (lf 16913031292) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12148162724) (lf 9076798002144061472918) (lf 1859763)) (node (lf 3394345040695296950284) (lf 17114341567) (lf 139103053717661) (lf 3187075)) (node (lf 2617548835) (lf 98531217785703672605851654) (lf 15772442787) (lf 3244381))))) (node (node (node (node (node (lf 286739) (lf 3277151) (lf 286739) (lf 286739)) (lf 11208532131) (lf 8486466157489704943750) (lf 468429893160960036)) (node (node (lf 647215) (lf 109961632350236) (lf 647215) (lf 647215)) (lf 401451) (lf 1712209) (lf 8389501029)) (node (node (lf 47830836387863) (lf 117661166649416) (lf 47830836387863) (lf 47830836387863)) (lf 30239992635415) (lf 123709622509769) (lf 17114783927)) (node (lf 120956816408716) (lf 140200686117023) (lf 1826911) (lf 3260675))) (node (node (node (lf 4630585349) (lf 10201653272) (lf 4630585349) (lf 4630585349)) (lf 15369281699) (lf 114912455614601) (lf 61029808136231)) (node (node (lf 3288473609) (lf 13893009460) (lf 3288473609) (lf 3288473609)) (lf 11879702695) (lf 5839167571) (lf 69826438291503)) (node (node (lf 118209782210711) (lf 17046683727) (lf 118209782210711) (lf 118209782210711)) (lf 9076653869361651826838) (lf 6376087635) (lf 17114816731)) (node (lf 14966595743) (lf 141300197744817) (lf 123710025162911) (lf 3195157))) (node (node (node (lf 1122439) (lf 14228185172) (lf 1122439) (lf 1122439)) (lf 15503515811) (lf 1679555) (lf 57731273498697)) (node (node (lf 7674638256168252833928) (lf 138550679928886) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460911) (lf 51132995510293) (lf 17248936169)) (node (node (lf 119307280507017) (lf 126459138850916) (lf 119307280507017) (lf 119307280507017)) (lf 137451705614490) (lf 51133398294557) (lf 69827243663423)) (node (lf 35736342700049) (lf 1728707) (lf 123710025212113) (lf 3326247))) (node (node (node (lf 13490069641) (lf 13087473688) (lf 13490069641) (lf 13490069641)) (lf 15637815461) (lf 14832771277) (lf 7449960547)) (node (node (lf 46732801122323) (lf 1597519) (lf 46732801122323) (lf 46732801122323)) (lf 1499315) (lf 51682885648406) (lf 811059)) (node (lf 14698127515) (lf 35738356211743) (lf 139103053766869) (lf 141304359002337)) (node (lf 123705863938193) (lf 117111478853765) (lf 7181475939) (lf 3162443)))) (node (node (node (node (lf 1335429) (lf 3228009) (lf 1335429) (lf 1335429)) (lf 12013887651) (lf 57729796874311) (lf 130307497435301)) (node (node (lf 1433745) (lf 117658213859356) (lf 1433745) (lf 1433745)) (lf 892977) (lf 12396576851988690042896) (lf 15906726117)) (node (node (lf 47832447049751) (lf 138551887888456) (lf 47832447049751) (lf 47832447049751)) (lf 30239925518358) (lf 123709622493337) (lf 1144050110474928310)) (node (lf 2214846487) (lf 17114325167) (lf 69825498701911) (lf 3350935))) (node (node (node (lf 4630814725) (lf 12080701492) (lf 4630814725) (lf 4630814725)) (lf 15369281669) (lf 7969930299079227113608) (lf 495453140528185382)) (node (node (lf 5436219409) (lf 125356405981236) (lf 5436219409) (lf 5436219409)) (lf 12819226795) (lf 5839151123) (lf 17114718443)) (node (node (lf 1253401) (lf 125358553464916) (lf 1253401) (lf 1253401)) (lf 101717107974297) (lf 14832853203) (lf 2072701)) (node (lf 12819095703) (lf 1153027620231119024) (lf 9371954918371161129118) (lf 3227927))) (node (node (node (lf 1122313) (lf 15301640199) (lf 1122313) (lf 1122313)) (lf 127005875298467) (lf 1925327) (lf 15638257893)) (node (node (lf 5570207763) (lf 109964048269376) (lf 5570207763) (lf 5570207763)) (lf 12953460881) (lf 50583239688212) (lf 17248919729)) (node (node (lf 972878685320454294) (lf 139654889193596) (lf 972878685320454294) (lf 972878685320454294)) (lf 4362510365) (lf 68725987057741) (lf 69827176546366)) (node (lf 87045020344130017658339344) (lf 55530505183301) (lf 123709890961569) (lf 3211583))) (node (node (node (lf 1140957189) (lf 116558433779736) (lf 1140957189) (lf 1140957189)) (lf 1044936280432230564) (lf 13758931085) (lf 16040960235)) (node (node (lf 46730922074117) (lf 14362001475) (lf 46730922074117) (lf 46730922074117)) (lf 1466515) (lf 122610110881991) (lf 2023651)) (node (lf 981871590655615122) (lf 69823216672815) (lf 139103322218709) (lf 141304358772929)) (node (lf 123708011454617) (lf 125908377182341) (lf 7181459491) (lf 3342667)))) (node (node (node (node (lf 1335443) (lf 3244399) (lf 1335443) (lf 1335443)) (lf 3557072931) (lf 468418346611163204) (lf 1062975421309026468)) (node (node (lf 1695903) (lf 138548935098396) (lf 1695903) (lf 1695903)) (lf 486415150853947404) (lf 15101206733) (lf 15906676941)) (node (node (lf 100615582834835) (lf 14362001487) (lf 100615582834835) (lf 100615582834835)) (lf 105015642742935) (lf 1008925627905638552) (lf 8389615707)) (node (lf 6375596059) (lf 9371810785588483047582) (lf 69825364418591) (lf 3326217))) (node (node (node (lf 13221601413) (lf 12886007872) (lf 13221601413) (lf 13221601413)) (lf 30239724199971) (lf 8560262142083443753096) (lf 9076870068535266394310)) (node (node (lf 11879456909) (lf 105565330604086) (lf 11879456909) (lf 11879456909)) (lf 16040583343) (lf 14295916691) (lf 17114718383)) (node (node (lf 17593863946260) (lf 123159664394326) (lf 17593863946260) (lf 17593863946260)) (lf 12953526453) (lf 14967070875) (lf 139105067180253)) (node (lf 18144022470681) (lf 1153027619828400288) (lf 53332690051105) (lf 3326235))) (node (node (node (lf 9740205138888510980100) (lf 16912449543) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11208532105) (lf 1053962173398220994) (lf 1908967)) (node (node (lf 3025491222364862709779) (lf 117660629778496) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3557187603) (lf 120960776315090) (lf 1071986469257216176)) (node (lf 1269787) (lf 8389140509) (lf 51132995575837) (lf 140203773386943)) (node (lf 123705863954589) (lf 55531042086981) (lf 9445746397716005191888) (lf 3178821))) (node (node (node (lf 112710479126669) (lf 126454038577176) (lf 112710479126669) (lf 112710479126669)) (lf 1044936280432214152) (lf 663631) (lf 16040943787)) (node (node (lf 46732801187861) (lf 15302418532) (lf 46732801187861) (lf 46732801187861)) (lf 101167217918116) (lf 8191327264458147414166) (lf 2056403)) (node (lf 6241394717) (lf 12953575607) (lf 139103322218653) (lf 17248821441)) (node (lf 8265006124671624773776) (lf 1630279) (lf 15369789603) (lf 3227987)))) (node (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (lf 6778429477) (lf 468418346611146760) (lf 61029942616103)) (node (node (lf 1140957193) (lf 12080144436) (lf 1140957193) (lf 1140957193)) (lf 4228243495) (lf 14027399313) (lf 1957999)) (node (node (lf 118209782161559) (lf 15435874383) (lf 118209782161559) (lf 118209782161559)) (lf 7010591510958326464662) (lf 1794139) (lf 16980599019)) (node (lf 3468267126628559306774) (lf 35738289045536) (lf 123710025195735) (lf 3244303))) (node (node (node (lf 73735) (lf 13422362631) (lf 73735) (lf 73735)) (lf 10847144907794593103878) (lf 876623) (lf 9076870068535266164902)) (node (node (lf 14026940553) (lf 13893025846) (lf 14026940553) (lf 14026940553)) (lf 4362477585) (lf 8043744303020015894674) (lf 16040960233)) (node (node (lf 88520954929289) (lf 125359358771296) (lf 88520954929289) (lf 88520954929289)) (lf 12819259547) (lf 53332555817045) (lf 139105000063196)) (node (lf 35736342732825) (lf 680003) (lf 53332622934048) (lf 3211559))) (node (node (node (lf 110511187370117) (lf 98966247473176) (lf 110511187370117) (lf 110511187370117)) (lf 12416508041) (lf 6241755205) (lf 15638241481)) (node (node (lf 29138736029715) (lf 138551351017536) (lf 29138736029715) (lf 29138736029715)) (lf 12282405043) (lf 1761367) (lf 1007715)) (node (lf 87421711769747) (lf 1024029) (lf 105181121517887267174711324) (lf 9445881521099197104318)) (node (lf 88521223381137) (lf 117111747322053) (lf 9445746397715736690848) (lf 3227975))) (node (node (node (lf 253969) (lf 100066027552796) (lf 253969) (lf 253969)) (lf 129204361715875) (lf 1712335) (lf 68726792478821)) (node (node (lf 1237015) (lf 17047249022) (lf 1237015) (lf 1237015)) (lf 12349513892) (lf 9076798001593970114710) (lf 1728691)) (node (lf 121506840682651) (lf 106115691372719) (lf 139103053652125) (lf 3195139)) (node (lf 3422871587) (lf 98531217821735768159698950) (lf 8634112179769926238370) (lf 3277149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13524a8c6f305f1 0x16242df495387ca 0x1ba418649558a86 0x16441b3895789ce) (w 0x15fc22b4959821e 0x424274495b8ad6 0x114e229801c92bb 0x257e32b824d04e9)) (q (w 0x2586112822b0039 0x258e0f381d70135 0x26a4b2c53d09b5 0xbf445149678722) (w 0x25ae1be88ce92d3 0x1e36004878f0f19 0x25b625082cd0db5 0x9d413b820704a1))) (q (q (w 0x25c61aa896a92df 0x7ac1db49738ebe 0x1e0c40f87ea92eb 0xf5c4bbc0090886) (w 0x85410f896892f3 0x1a5448585e50c0a 0x2434379873b0cfa 0x25cc48787590e06)) (q (w 0xfc42b784a292d3 0x1b4c1178465059a 0x184c30887390daa 0x190c322890b0d2a) (w 0x24344b9890f12d2 0x23943ac86ef0e06 0x15cc22b49699206 0xb4c17949738ac6)))) (q (q (q (w 0x242c34a873a92f7 0x25a4359890d0c8a 0x159c2bc845692fb 0x1a5410f890a92ff) (w 0x241407b82f30e76 0x23944ad897f110e 0x25fe169873d1206 0x1e0e00487850f05)) (q (w 0x2243bf88230f39 0xd4c4b547858012 0x240c472895b110e 0x12f4380495b8d5e) (w 0x1d744ad873c897b 0x85417e495b92d2 0x26062f2896b8c0a 0x242a4c1c337075d))) (q (q (w 0x1cec33e86951302 0x26044bf88a29303 0x256c37987071176 0x1acc48686af12fa) (w 0x12842ee495b92d2 0x25fe11682fa92fb 0x26062b0856d08ad 0x1d724c2c6870c09)) (q (w 0x9d24c3c707071a 0x25ba4c4c2cd00c6 0xe1c165809b00c6 0x7c404d496f867a) (w 0xd6c451498b83ba 0x263e11a8270931b 0x243a4c8c20d04a1 0x16fa4c9c95b131a))))) (q (q (q (q (w 0x7ac04d49958aa6 0x266632e890a932f 0x1e3e044878f0f49 0xcec17f47a58fca) (w 0x242c2f289849337 0x6024c2c215045a 0x2614136499d8682 0x266413b4985921a)) (q (w 0x94431582250bca 0x24344208985046a 0x18ac373830e930b 0xd9c066830c9333) (w 0x8ec11c80890012 0x1df43bd879b1332 0x4dc01180570f22 0xcec43481090276))) (q (q (w 0x20fc0da80bb130a 0x243445d890111c6 0xbf24cfc2cd013a 0x20fc00480c912c2) (w 0x268642088e511c6 0x72c484898112f9 0x8c077813b120a 0x14624d1c90311ca)) (q (w 0x25f425085df1302 0x268c09b81cb1212 0x1e743c0877f1342 0x42418683670112) (w 0x2394480883f025e 0x268604e89071206 0xb34031833b1309 0x2240c9813a930b)))) (q (q (q (w 0x1e043c8879d00ae 0x243bd877f0efa 0x25f44c089048f03 0x72c0138909099a) (w 0x1e044d181370272 0x268437482db09ce 0x238c41f823b0472 0x27448188e51202)) (q (w 0x4244cc89070212 0x233c4cf898510d2 0x22ec48382cd1306 0x5a44b04781921a) (w 0x1e424c0c34705fa 0x22402b879b1042 0x210447289809307 0xb2c0ec83b49303))) (q (q (w 0x129c2ac84ca930b 0x1e044c0809a933f 0x1c1437988411206 0x1adc34f89710eba) (w 0x25a435989870d5e 0x1e064c9895b121e 0xed24b7c38312dd 0xcf44b78985132e)) (q (w 0x190c42089030596 0x25be0f6809a9207 0x243c19d83511145 0x1e0448188cf12b6) (w 0x25c64b486b70d66 0x8b44c0c2e105ed 0x233c4b883511146 0x256c48786b71206)))))) (q (q (q (q (q (w 0x1acc48686451216 0x135a3c0c78112d2 0x12cc27a4903896e 0x25a61aa88ce92b7) (w 0x13e24b8c57d0e7d 0x163c2df49858966 0x6a406c8128930f 0x17cc32986389327)) (q (w 0x26863918700932f 0x268e2a681c50b7d 0x13ea4d2c2e505f1 0x15bc26b49a78966) (w 0x26ae38e873a9353 0x18524d6c57d0e79 0x1362268c6fb09a2 0x26c625989af8796))) (q (q (w 0x1e744d9c8230fd1 0x5ba4dac0890886 0x20643e149b7835a 0x26e616586da8f87) (w 0x197c19d822d04e5 0x26f63ba85e09377 0x2586472884112c1 0x26a4dfc4b701b9)) (q (w 0x13524e0c847122a 0x191430349c38df6 0x23b400e49c58bca 0xcec19e889c91db) (w 0x272637c873e938f 0x1eca4e5c54d099d 0x1c1427c47b39046 0x126c3bb86dc939b)))) (q (q (q (w 0x274637d84d8939f 0xbda4e9c4b509ad 0xcec17b49d585c6 0x27661be834693af) (w 0xbe24edc22505ed 0x81c11949dd8676 0x26a119c27704ea 0x277445149df8586)) (q (w 0xb0c124827493c3 0x27961bf831e93c7 0xaa44f3c1a50135 0x914174831e93d3) (w 0xc9e379832693d7 0x279612489e506fe 0xbda4f6c37b0135 0xb4c18549ef85be))) (q (q (w 0xf0c1e2843293e3 0x1c8c1a349f3803a 0x914174832493eb 0x27e61f2861493ef) (w 0xeba4fdc9c511b5 0xbe24fec3b7034a 0x1bb41a349ff866e 0x13ea501c3231403)) (q (w 0x181a502c4010e12 0x20643f04a078bc6 0x282633088a28fc3 0x1ce2505c6b30eb5) (w 0x9341394a0d8e3a 0x11b42358738941f 0x284e34a86129423 0x9ca50ac5f30c21))))) (q (q (q (q (w 0xabc04d4a17844e 0x286e16282749433 0x9da50ec2490135 0x26a103c275040e) (w 0x178250fc385070e 0x15dc0f1849b0a26 0x288e39084569443 0x1bec26b4a258e3e)) (q (w 0x9241c4831e944f 0x28ae1c683229453 0xd1c1a581a51431 0x1d42516c1a11433) (w 0x272c4994a2f8b1e 0x27b61bc89ec9463 0x280a519c66104e9 0x28d617381610716))) (q (q (w 0x28de3918729129d 0x15f451cc4b309ad 0xda451b83469477 0x1c143ae4a3d86c6) (w 0x29063b38a3f8b4a 0x259a521c69511b5 0x1c1c1914967871e 0x291e32c88dc948b)) (q (w 0x110a524c22d05f9 0x100427f4a4b8fd2 0x293e3b489aa949b 0x1842528c70d0645) (w 0xacc13a4a5387ca 0x295e165827694ab 0x29660b0838b068d 0xaae15a82ab04e9)))) (q (q (q (w 0x105a52dc6e30ea1 0x139a52ec41b0152 0x14dc2d74a5f894e 0x199c3014a61835a) (w 0x2941cf4a638cca 0x1a6451140a7814e 0x288e3a0873d0d22 0x29961a385370ec5)) (q (w 0x299e20386590805 0x1812534c8230efd 0x1f9c2214a6b8bca 0x127c04d477d8efa) (w 0x29b619e83b48fcf 0x1b724efc2cf13bd 0x1c745054a6f8cc2 0x29c637a875a9417))) (q (q (w 0x29ce359824d0c71 0x29d602f83e70865 0x1a3c53bc5f50c21 0x29ee162809a94f3) (w 0x135253ec2270c25 0x12e427a4a7f896a 0x17e431b4a818b3e 0x1a443694a838d5a)) (q (w 0x1d6a543c6af150b 0x47427c4a8986fa 0x8bc1f786149517 0xf943288614951b) (w 0x12d426d4a8f8be6 0x2a4e1f584d49523 0x69c54ac0c10135 0x2a661178272952f))))))) (q (q (q (q (q (q (w 0x2a6e3d088190fa5 0x29b60f582c914d9 0xd1a54ec53302dd 0x2a4254fc2e706ee) (w 0x11ac5124a918ace 0xc3a511ca230e76 0x9ba512c0410086 0x194431e4aa18ca6)) (q (w 0x2a8e2f987090802 0x25ba552c11f0649 0xcc1f8496f83b6 0x9cc309861508da) (w 0x29f2553ca8d045e 0x181253ec5f30ca6 0x3fc09b4aa98dbe 0x2ab61f486149557))) (q (q (w 0x1bd42fa89730e71 0x110c3c487ec92e7 0x25123f6c7ff0f13 0x9141904aaf8ee2) (w 0x2ace09f826c9563 0xbca55ac2cb0db9 0xcd41914ab781e2 0x3c42664ab9823e)) (q (w 0x2af632986129577 0x133255fc3d1099d 0x2afa560c6070dca 0x2b1607b8ac38a9a) (w 0x4da563c1cb026d 0x17943014ac98b6e 0x2b3625384c89597 0xc923f5c7eb0885)))) (q (q (q (w 0xcdc17b4acf824a 0x129c2654ad1845a 0x2b56126832095a7 0x18a256bc21f1389) (w 0x1e740444ad98bca 0x2b6e0e085c28f3b 0xc3256ec3f90c59 0x1ba42654adf8212)) (q (w 0xf445654ae185e6 0x41408187849597 0x2b9637084ca95c7 0x25da573c54b0995) (w 0x10ca2f6c5eb0bda 0x1bcc17b4ae980d2 0x2bb6376832095d7 0x1362577c0f10279))) (q (q (w 0xbf2578c2fb0dfe 0x19dc36b4af385c2 0xc8c15989e695eb 0x123420e49e7864a) (w 0x2be62b3853a95ef 0x2bee259850309ad 0x28ea57ec57d09ad 0xb4c1874aff8a06)) (q (w 0x2c0e33e873e9603 0x110a582c66f0db5 0xcdc17f47ef8fde 0x1374259851a960f) (w 0x12e42d74b0989b6 0x2792585c4fb09fa 0x1a6439c49e58662 0x1c02587c6ed161b))))) (q (q (q (q (w 0x18da588c7030bf6 0x1e52589c7030d66 0x40c09c4795903e 0x2c5e07f84e8962b) (w 0x73a58cc06904e9 0x1f6a58dc0f101ee 0x1dec00447db903e 0x1c4c3a8477b9042)) (q (w 0x12b42c484e4963b 0xb340338274963f 0x2c8e11786129643 0x13e2592c6770509) (w 0xed2593c0ff0b0e 0x17cc5894b298596 0x2a660308a989657 0x1602596c65b0c21))) (q (q (w 0x129c2744b2f88aa 0x2cce37084c89663 0x2cd6242847f0db5 0x2cde34785f50c25) (w 0xcf41db4b398cba 0x2cf607b8ad29677 0x1d7e3b086ed0ebd 0x13a23b0c063018d)) (q (w 0xeda59fc4a707f2 0x2b4c46b4b418592 0xe4c1ca809a9687 0xf0c1e2842c968b) (w 0xe041bf809a968f 0x2d2e07f84e69693 0x2d36297852d09e9 0x115a5a7c69f0e9d)))) (q (q (q (w 0x1b6c36e84710cde 0x2d4e124832096a3 0xc8c190811b1439 0x2d561bb83ac943b) (w 0x13e25abc69f0db5 0x13143034b598232 0x13c21a44c58dca 0x287c35b875e96b7)) (q (w 0x262e2e481f11316 0xeca5aec1710b09 0x1acc36d4b5f836a 0xdf41d94b618caa) (w 0x2d961b183b296c7 0x2d421fac3c307e9 0x14cc1a34b47968e 0x1be41a14b518a62))) (q (q (w 0x29c458943438692 0x20643d043498d66 0xdcc54d80888f43 0x1c2420084fc94e3) (w 0x13dc37884fc9537 0x1e6c41087b889ef 0x1ee604481cf09fb 0x2d9e2dd840b09c9)) (q (w 0x1d6a27ec4fd0111 0xd1c37982ed164a 0x1db44ef81610686 0x2da6394837d058e) (w 0x1b725b5c4c50991 0x5bc1a34b6d8cba 0x2dc6379834496df 0x2d8a5b9c0630295)))))) (q (q (q (q (q (w 0x2dc43ad4b6396d2 0x2dc6395866f0cea 0x1b625bac0f115c1 0x5525bbc46708e2) (w 0x12c18f4b7980d2 0x26c5bdc2e70092 0x14c4296875c96fb 0x1c34093832296ff)) (q (w 0xddc19883ae824f 0x2e0e19983ac9703 0x1aa43f488231029 0xf2c26447e98886) (w 0x2e1e3958344970b 0x169424d85070bad 0x2e2e09283229713 0x18125c6c7130e65))) (q (q (w 0x1bd431c4b8f8dce 0x30606089e89723 0x1cca4f4c3d1082d 0x2e563898b938a96) (w 0x225cbc67d1725 0x26cc402477f8efe 0x1bbc30b44438886 0x1c1c39487629367)) (q (w 0x2453487ac9733 0x1e863d0808894d3 0x139a574c40115d1 0x2e762538b9b8212) (w 0x2e7e38484010c6d 0x18aa5d0c5a50bb5 0x1db41da4ba38bca 0x1244c94ba58706)))) (q (q (q (w 0x29862418a609327 0x1012592c2b11649 0x121435e4405878a 0x100e1e284028d7b) (w 0x16c2203c3c5080d 0x120c2d645b18906 0x16ce24185b28b5b 0xfca2ffc3c90bfd)) (q (w 0xf1c25f43f38786 0x16be24185ae897f 0x2642128c04b04a1 0x1240964991855a) (w 0x4a60248128825b 0x128a095c0490255 0x11c03544a388fe 0xfc61e183f080d7))) (q (q (w 0x2e62241c483152d 0x1040894a97871a 0x45602081148227 0xfea248c4770921) (w 0x1141fe43fb808a 0xffe02283fe87fb 0x15a02ac03f00a9 0xeec1ed4057807e)) (q (w 0x166e23d859a87b7 0x16722ccc47b0b31 0x11f4354459d88f6 0xf761dd83dc8d53) (w 0x1aaa247c477091d 0xf042f846ab88fa 0x12c61df84b08be3 0x8fa120c0430481))))) (q (q (q (q (w 0x104088423f8086 0x8f6021823c8223 0x278a4ddc0691375 0xb9c51449e38662) (w 0x299e1e28a669453 0x2a1a5ccc64514d5 0x144453a4a878eca 0x2be625a8af894eb)) (q (w 0x280a590c6611641 0xf244b94a0385ce 0x260e01f898292e7 0x2992516c0971459) (w 0xf0c5114a658e5a 0x17b61e085ec9447 0x262a3f4c47d0fd1 0x44553498b8eee))) (q (q (w 0x2b8e0208ae2954f 0x28725a3cb35168d 0x1e1c0044a1d866a 0x263c580088f0f) (w 0x2223c5c79f0111 0x1e8c044479b8f36 0xb763e582dc8113 0x12c23cfc7f90961)) (q (w 0x20342f844b18fee 0x1e8e41088028be3 0x1e9a3cdc8210f35 0x208c3ec47a79046) (w 0x1f6641187fa8f97 0x1dfa3fbc8231025 0x208c525477f9046 0x17c641185f08ff3)))) (q (q (q (w 0x1ea23efc81f0fbd 0x207c3d747a9903e 0x1f0640f87c08f5f 0x12c23fdc81f101d) (w 0x20643c344b1903e 0x1f8e40487e28f0f 0x222004c8090011 0x1f543cb40899012)) (q (w 0x1ede3ea87b68f2f 0x1f1a3dec7d50f79 0xf2400e47c78faa 0xf0e1e1801c8793) (w 0x72223c4470039 0xee400e43c7878e 0xf161e2801c8773 0x72228c4510039))) (q (q (w 0x239c00e47d59072 0x2026474801c9007 0x72406c8e50039 0x23dc00e480f91fe) (w 0x2066442801c9027 0x7240fc8f90039 0x228400e482191e2 0x20e6466801c9047)) (q (w 0x72442c8b90039 0x23f400e486790ce 0x76479801c9143 0x115a00cc01908ad) (w 0x6c22b40118022 0x115e41e84568037 0xff21fdc3bd07f5 0xef41ff43fd877a)))))))) (q (q (q (q (q (q (q (w 0xfee23c83fa87ff 0xffa1fec47907f9 0x211440443ff88f2 0x101624084049013) (w 0x101a201c4810805 0x12c4c844078902 0xee641d83b8907b 0x1f521e2c04d0789)) (q (w 0x210c40147d5807a 0x115e42284569007 0x2be2422c48114cd 0x210440648b98e42) (w 0x203e42d880e901b 0x2062409c8511025 0x215440f48199056 0x20864258820903f))) (q (q (w 0x208a415c84711d9 0x20dc41c4823905e 0x211e41988849073 0x2282433c82710cd) (w 0x213400e488590b2 0x21360488a2c803b 0x136a450c76d16c5 0x1bfc17688cd8786)) (q (w 0x239e00c882a91cb 0x18fa474c16d08a1 0xc3231dc63b0dde 0x1bfc26d48ed85a6) (w 0x23ce37b84d891e3 0x1baa47bc2ef137d 0x1e243cf878d0bd2 0x23e62c5858f0fde)))) (q (q (q (w 0x276247ec6f31401 0x1ca41a248ff8e52 0x2766173838d1323 0x280639688e9068d) (w 0x28b6238846d09b5 0x292e16a82d70f05 0x299e032849f018d 0x2be617782ed08a1)) (q (w 0x10125b1c5f50e01 0x2e9e27b84f90e12 0x1e125d4c72d0a75 0x202a3c2c3b91006) (w 0x97c0a74bab8f1e 0x8d418780ff029a 0x12843b585e084bf 0x2ebe37b84d6975b))) (q (q (w 0x1ae638186b90c6d 0x1854309846d07e1 0x11e43d283fe9763 0x2ece1e984ce8f4b) (w 0x2e741b185870eb9 0x6c4734bb595be 0x6c00c881891cf 0x6c00c8866976f)) (q (w 0x2eee37d84f49773 0x1aa25dec2e31109 0x20e25dfc0891036 0x2f0600d80190022) (w 0x6c00c80111045 0x1a4434c87211787 0x2f1645387410e7a 0x204a5e3c4ab0995))))) (q (q (q (q (w 0x40c06b4bc98032 0x164c4da4bcb8956 0xf445604bcd8b16 0x2f462f2862c979f) (w 0x1e2c5e9c7df07f9 0x12342448bcc97ab 0x14fc2a487ee97af 0x2ab25edc78d17b3)) (q (w 0x15342654bdd8462 0x644234bdf81d6 0x2f8645f801b0022 0x2f8e0e581bf1121) (w 0x1a4c5e1c8a71785 0xdb43c54be58d36 0xfc09c4be786d6 0x125c36e4be98082))) (q (q (w 0x2ede0088bb697d7 0x2f025efc4a717bd 0x444734bc191a6 0x1c7c349873e91cf) (w 0xf84328861097db 0x2cb61f08b2c97df 0x2fc6254853f0995 0x2fce1df83c10dd5)) (q (w 0x2fd623e847b0e99 0x1d420e8c4fd03a1 0x45227ec1910326 0x129c2558a6994d2) (w 0x14fc2c5852a97ef 0x14842654bf98952 0x1d944704bfb8952 0x1dc448c4bfd8ee6)))) (q (q (q (w 0x16665fd85989233 0x15725fdc1770995 0x13322aec7890ffe 0x17025ffc4cb08be) (w 0x1c02600c47708f6 0x133a601c3c70792 0x2aba602c45d08b6 0xfc09d4aaf8eca)) (q (w 0x14fc2df403f8082 0x15765ff855c980f 0x21b438f87211771 0x30260cc81369773) (w 0x302e16f832b05ed 0x30361b8836f0f39 0x1e742c981bb033d 0xc8a607cc0d15c6))) (q (q (w 0x1c845e14c1181fe 0x1a544494c138e3e 0x305e24d85dc982b 0x2f2260cc695115d) (w 0x247434c801b0022 0x306e24b85dc9793 0x2f2260ec6991781 0x1c845e04bc98d2a)) (q (w 0x1a5439c4c1f8e3e 0x21b40088bb89843 0x239a436c7210e3e 0x161c3a848e7922a) (w 0x4400c8884922b 0x19ea5dcc9250036 0xe0c1914c238d3e 0x309638382df0656)))))) (q (q (q (q (q (w 0x4060708101026d 0x1c02526c7091499 0x213c4da4c278972 0x184a614c91b11ea) (w 0x20c2615c5f30ca2 0xeec2644a25944a 0xb944234c2d877e 0x11dc23d85ba985f)) (q (w 0x29161c18a449863 0x1d3a3f6c7ed0ab5 0x12a42644c338d4a 0x1fac2f48782986b) (w 0x1abc3928758986f 0x30ee372862c9873 0x1baa61ec5e70c05 0x66c2df4c3f8956))) (q (q (w 0x161c58e418f831e 0x310e16d86ea9883 0x1baa622c69f0e99 0x12ec5024c478cce) (w 0x1b942644c49824a 0x163c3a64c4b8c06 0x313e34f8628989b 0x1d6a628c3690ea1)) (q (w 0x16944ad4c538d76 0xf944e8861498ab 0xf6c3e5879298af 0xb6416d877e98b3) (w 0xba417583c298b7 0x317e141821298bb 0x318625684af12ed 0x318e16f832f0649)))) (q (q (q (w 0x2eba632c6e30e9d 0x10da479c8f308d6 0x1f7c3f54c678936 0xc32635c3fb18d3) (w 0x29ea636c2d306d2 0x8341424a7b859a 0xbbc0b18346841b 0x31c611182f298df)) (q (w 0xf0a106c2ad0419 0xb8c30b8c7387de 0x31d617e86fd05ca 0x284a63bc51109b1) (w 0x8b45834c798cba 0x31f63918c2098f7 0x18f263fc6ff09ad 0xb8c6394c818be6))) (q (q (w 0x2bc617d8af105ca 0x1842627cc4f0eb1 0x1a5439d8a230dea 0x320e0e0813698e7) (w 0x2d02642c71f0e75 0x163c2dd4b4183ca 0x1c842b3873c990f 0x322e1fc86289913)) (q (w 0x139a646c3f709d5 0x323e0848adf0dd2 0x1d32648c3e709b1 0x159c26b4c938e36) (w 0x325e2fc8700992b 0x26d264cc6e50c51 0x12cc26a4c9b8e36 0x327e52d830a993b))))) (q (q (q (q (w 0x326a650c4a709c9 0x1e640394c9b8e32 0x6cc0934ca38f36 0x13dc27d8b0b0dfe) (w 0x1cfc37a8612994b 0x1cf4366873e994f 0x32ae1e586029953 0x2c7a656c6df0e65)) (q (w 0x32c0884caf87fa 0x32c611a862e8223 0x9ca659c1c11329 0x136a65ac0330072) (w 0xdb44da4cb78796 0x135a65dc36b1973 0x161c6274cbd8a7a 0x384077877e989f))) (q (q (w 0x33060848b3e997f 0x4a2661c6e909d1 0x14f465b4cc58362 0x166e402859a996f) (w 0x10c2663c3f909d5 0x198436d4cc980ce 0x2a405285c09997 0x1d640d9875a999b)) (q (w 0x1d62667c6b30e06 0x2caa668c5a50ed6 0x78459d4b2b8c9e 0x2d8466787e699a7) (w 0x604239807a8fcf 0x75404d4cd58306 0x336612b843099af 0x336e35685f90c71)))) (q (q (q (w 0x3376165833704dd 0x337e35685f9173d 0x1cfa66bc1e519ad 0x338e2bf8ce18d32) (w 0x1cf2672c64f1429 0x282a673c71d0eca 0x2c4a674c7650e06 0x68c0a84ceb8cae)) (q (w 0xcd45074ced82aa 0x1dec3eb83da941f 0x277c1c287e68ef7 0x1c7466787031416) (w 0x5d40bc85c28fcf 0x33be29e87409417 0x47c3868505134d 0x33ce37b84da99e3))) (q (q (w 0x1baa61bc5e7186d 0x1e7e3f5879f0e32 0x150e2a1858b0b7d 0x33d626686e50c05) (w 0xbe267bcae50e65 0x33ee1728cf98672 0x309a67ec22913a9 0x2ee2613c7270e0a)) (q (w 0x18fa67fc7230e5a 0x18fe38486590802 0x26e254ac1a11529 0x1b7c3a64d018ee6) (w 0x340e1fc858f0c52 0x2eda18fc327063d 0xb841a343279116 0x89c1e2863c9117))))))) (q (q (q (q (q (q (w 0x2b3a5dbc5f3045e 0xd3c46f4acf85d6 0x3a44374d0586ba 0x2f41394d0781ee) (w 0xba41e240bd84de 0x342e01983f49a13 0x3436174824f0649 0x13724d4c5011351)) (q (w 0x10a43204d0f8a22 0x6a409544298c72 0x1cec37a86169a23 0x9da511c6951446) (w 0x1a413b4d1380ce 0x345e33786bc9a2b 0x1d4268cc2e51071 0x346e606879d0b26))) (q (q (w 0xe1468ec6b70eb5 0x34861bb83ae9a3f 0x348e023804b04e9 0x10ca692c2af0509) (w 0x1a7c31d4d278802 0x34ae23683f49a53 0x284a696c53d0e79 0x1c8c4454a13845a)) (q (w 0x276e17189da9117 0x34be112822b101d 0x9da698c46d0db9 0x34d60308d33845e) (w 0x34de1b586a70e9d 0x10c206cc0d91a21 0x13a2688c06107d2 0x12dc26d4d399876)))) (q (q (q (w 0x2ac61748ab09a77 0x34f6137803104e9 0x34fe024804b0649 0x136426b846b07e5) (w 0x15ec2b480109a83 0x89411583c69a87 0x351437f82fa9a8b 0x1d40c04d47896e)) (q (w 0x352e175812a9a93 0x13fa6a6c7130e99 0x6cc27f4d4f94c2 0xc940d783209aa3) (w 0x28bc37084e49aa7 0xf544bb4d558b1e 0x123420f4d57879e 0x191c2f28adc9ab3))) (q (q (w 0x356e24685c095bb 0x357624681cd0b85 0x357e25d812509fd 0x18e25e8c64717a1) (w 0x2b0a6b0c5fb048e 0xb0c66b4ac381d6 0x9da6b1c3af0762 0x13d202dc2c900b6)) (q (w 0xe241904d658dfe 0x9ca6b3c2e70492 0x26a05ec0bd00d6 0x278a6b4cb49024e) (w 0x100a6b5c08f00d6 0xc41374403809a 0x278c12482c31ad6 0x32063298c808063))))) (q (q (q (q (w 0x35ae6b18b411691 0xf9453bc65f14ed 0x35be388873e9adb 0x31aa54cc65f1531) (w 0x362635c58f0b16 0xb9c1904d718e1a 0x1c2c6404d7386ee 0x1bbc3094d75849a)) (q (w 0x326664c84e89aef 0x23f41a583790509 0x2804692834a9af3 0xbbc00b800d08aa) (w 0x824142401782da 0x16ba0b6c3790696 0x1812500c1b30a6a 0x203a692c5e50c8e))) (q (q (w 0x35ee494801b0032 0x35f61ea82230c0d 0x35fe2b0856d0035 0x1362641c1091905) (w 0x8ac17d4d8187ca 0x191c1e886069b07 0x446bd4d858bca 0xadc33d4d7b9252)) (q (w 0x361e37686ef055e 0x101a202c04d0809 0x1344224407809a 0x33fe3958cfe908b) (w 0x339235cc5f90d71 0x195466f4ce58d2a 0x357e3868d5e99bf 0x2132567c70d159d)))) (q (q (q (w 0x1143d2484d811a 0x362634b8b2c8f4b 0x2fe25f7c5f317dd 0xbb462f4bf98e36) (w 0x2af62f98abc98bf 0x347a668c70519a1 0x197c69a4d1f8eda 0x344632f8d109a6b)) (q (w 0x5a565c6471595 0xbbc47240178e5a 0x2f2e16d8bca91cb 0xc21a4c7030691) (w 0x194c5db40318662 0x2a6654c8aa6976f 0x2fda4f3cd3f13cd 0xefc6304aa78082))) (q (q (w 0x1f9e3b287e697ef 0x35aa3bdc3bb0ef5 0x11ec6354c618662 0x2f3623d8bcc98d7) (w 0x2f5a3c2c7d50f09 0xeec6ab4bd788f6 0x35ae3798d789aaf 0x18ea47cc47b11f1)) (q (w 0x18ea6bcc481090a 0x317a6c5c04b009a 0x12cc4d44c5f8bfa 0x5e00980169353) (w 0x2a9a5e5c0e11795 0xef46354aa7877e 0x35ae3768d6a98d7 0x181247ccbf311f1)))))) (q (q (q (q (q (w 0x159c39c4d8d843e 0x14444e84d8f8e46 0x1bec30849d187ca 0x364e0b38ba89b23) (w 0x35026cac167030d 0x2ee26a1c4d71a86 0x226a6cbc6970d1e 0x12ec5ac4d9986a2)) (q (w 0x366e348873a96b3 0x15ac6cec69117c1 0x2f842b5873c9b3f 0x1c8c3b986990d22) (w 0x36863b987230e76 0x368e0f280750311 0xbfa5c3c675170d 0x369e19b8da58456))) (q (q (w 0x36a63968167068d 0x2f826cfc4711b3d 0x2f826d5c57b0ad2 0x15ac2bf8d9f190a) (w 0xb2c1db4d9f8ee6 0xd1414188469b5b 0x367c4634daf98de 0x27b414083429b3f)) (q (w 0x36ce1ad8d9e9b63 0xeda6dac6f50eb9 0xd403d4db7866e 0xe840d582ff0302) (w 0x22fc6db89df059e 0x15ec6d9889b1066 0x36bc1188c749b73 0x1a1c46282e10e56)))) (q (q (q (w 0x20cc6dc8b8d0cfa 0x36cc44d8d9f0a7a 0x287a63ac8c91b56 0xcdc1db83b1059e) (w 0x226c41988bf18ea 0x8ac4234c759b66 0x7940bf8db09b73 0x20cc45f8c7519ae)) (q (w 0xa041a24c759b56 0x23126d8c72b06f2 0x2e341188dbb8d0e 0xbe417e83a51b5e) (w 0x206a6d7c2e10e56 0x36bc4644dbd8112 0x14f46d58c750eda 0x31d66d9889b1b3e))) (q (q (w 0x36ae3a882a30e99 0x36ea617c2e3185d 0x2bca6d7cb8d15a2 0x36cc44d8dbb8456) (w 0x8ac6178dae9b7f 0x226c6cf853d160e 0x22fc5b44daf9b66 0x2ddc2c04b699066)) (q (w 0x335c35b875f0a5a 0x2da41be876d0766 0x20cc45f8daf1192 0x232663a8d9f0e5e) (w 0x1ddc6d98db71135 0x6025b4c8c903d2 0xb3c6df807b02c2 0x2da445f883313be))))) (q (q (q (q (w 0x232646481e90aea 0x1d025b4c8f105f9 0xb2c1d94b778d22 0x367e16583ac98eb) (w 0x36be41988bf13da 0x36ce1ad83371135 0x226a0c2c1670309 0x36cc4634dbf86b6)) (q (w 0x36866d78da11b83 0x192c67ac3d119e9 0x370e35786d89b5f 0x161c6e2c3631639) (w 0x211c4ed8dbe9b8f 0x368c0c18db302c6 0x2f826d1cda11192 0x231c3b98b7702ce))) (q (q (w 0x62403b81831b46 0x231a6d0cda11192 0x1a441708da39b7e 0x276c4234dc9970e) (w 0x231c0b18db31b4e 0x59c6e48be10d32 0x2f8434c88c71b7e 0x3642423c1671b92)) (q (w 0x364626d8b090cb6 0x226c17f89db1b71 0xebc3b988c706b6 0x20cc45f81d513be) (w 0x37026d9c1631b42 0x36846d983ab0e82 0x1b52423c8c9108e 0x368a234c6db08d2)))) (q (q (q (w 0x22fc50c82e10e7a 0x1c8c6e04da39066 0x79446483ab1b46 0xbe2423cda1108e) (w 0x231c6df88c985c2 0x277c42383af0ee6 0x368445f883303aa 0x368e3438b92908f)) (q (w 0x1be468f4db3918a 0x36fe63586289a3f 0x36840f289ed108d 0x1cf2423c833117e) (w 0x37062bb8da18e46 0x26426e4c3790685 0x33cc39f499186fa 0x372e0708bc699e7))) (q (q (w 0x2f826e6c0f10995 0x2cba6e7c5670af2 0x2d403d4b2f8896 0x374e0c181871ba3) (w 0x1cf24e4c9c905f9 0x2b7a6eac73b08e2 0x1c8c4d64dd785a6 0x2c9e59387509bb3)) (q (w 0x25726edc6e70615 0x16942014ddd894e 0x354c6b3809a9bbf 0x2d044f68d629bc3) (w 0x358e19b89da9683 0x378e2bf856b0035 0x24846bcc6571af1 0x379e17e88a69bcb))))))))) (q (q (q (q (q (q (q (q (w 0x37a616d8103061d 0x2cd26f5c35b1bcd 0x234a6f6c65d0596 0x8246f54def86aa) (w 0x113c4928285041e 0x87c6f34deb8132 0x2e626f3c67d1732 0x379c6f24df1843e)) (q (w 0xa14106820f0412 0x2642278deb1792 0x1d0c1cb420f889a 0x229c170896a9bcb) (w 0x19f42f286451b1a 0x363610a8b9892d7 0x229c4f7c32d13dd 0xbe26f3c215043e))) (q (q (w 0x2f226f5c32d05be 0x2484226844f12d6 0xd6c4534d799af2 0x19741168cdc9be7) (w 0x24946f78df31beb 0x35e422784450d3a 0x2bae1298aea9af3 0xb7c171863704a1)) (q (w 0x120404c84850dfa 0x2cd41298aeb05ee 0x195c4b589208903 0x2cd2240c48112d7) (w 0x229a12dc26104b6 0x96e12d8481069a 0x24745e483551b2d 0x35e4226844f04b6)))) (q (q (q (w 0x1b6c4b5891c84b7 0x96c46982cb1bda 0x249212dc47f090a 0x229a130c77306b6) (w 0x1dcc34e826118f6 0xd12130c44f088a 0xe5c1b4830b05a2 0x234c04c8097117e)) (q (w 0x2e6449044459252 0x8d4222824d1bce 0x24945e487650e6a 0x19f4226844f1bde) (w 0x35e412d8261041e 0x96e25284da841f 0x256a130c3d10c15 0x138c31644458a0a))) (q (q (w 0x276c1158808889b 0x37cc19b89a5160e 0x854583448191a6 0x1dcc24089248e6b) (w 0x121446982cb0db2 0x1e3a23fc20f08fe 0xd5423f4481839a 0x202619782f8890b)) (q (w 0xbf245fcbbb0c81 0x113c1a282850412 0xe5a227c2e10132 0x1cec3b2844f1bd6) (w 0x25c1a688a70e46 0x24941cc820f0132 0x1d4204bc47f090a 0x1d9439d4099873a))))) (q (q (q (q (w 0x113e391873a841f 0xbea23fc2df1011 0x31e2242c2df065e 0x3fc2754809845a) (w 0x234e25b83c6914f 0x2fea48ec7230e7d 0x163c52f492182ea 0x24a633e8296924b)) (q (w 0xc7a4b5c1e10759 0x16fa575c3211ae2 0xd1a59ac17902ea 0xfe4272416d82da) (w 0x2fee07b84ca9777 0x2ae26b8c03907e5 0x10c255cc70d05ce 0xb9c1924d798796))) (q (q (w 0x159c2bc83269bcf 0x15a45dc4ded8afa 0x37be49988970af6 0x11762df845d0b81) (w 0x254a6f9c4b91b25 0x31413a4df78a06 0x2a6405e4df9817e 0x2a6632985f3176e)) (q (w 0x300a550cbb71541 0x2d4400c801108ae 0xd444404dfb812e 0x237a682cd05112e) (w 0x37fe1a68dfd86b6 0x349a700c35b129d 0x2372693c06107c6 0x258a701c94d06a2)))) (q (q (q (w 0x25c04d4963812e 0x27b604b89ec8137 0x25ba50cc0971431 0x25c4b9496f812e) (w 0x277e04b89de92e7 0x279a585c0971615 0x25c5be49e7812e 0x287604b8a1c96fb)) (q (w 0x262a450c0971141 0x25c50f498b812e 0x259e04b8966943f 0x3025a2c0971689) (w 0x25c5a440c1812e 0x6e04b801a9693 0x4200cc0970031 0x25c53d4011812e))) (q (q (w 0x31ce04b8c7294f7 0x335a3f3c0970fcd 0x25c6524cd7812e 0x318604b8c60994b) (w 0x288a6b4c0971ad1 0x25c54a4a23812e 0x35fe04b8d7e952b 0x37826a1c0971a85)) (q (w 0x25c5a04de1812e 0x25e04b8de29683 0x13d26f1c4b31bed 0x202c2ce4cc5998a) (w 0x38162bc8bc09bef 0xd1a703c6b30c71 0xd8c18f40d981b2 0x66409d4e09846a)))))) (q (q (q (q (q (w 0x24b42bb888c8333 0x12402684fa9c17 0x383e3b28c209c1b 0x1c0260ec6911839) (w 0x1e9420d4e1185ce 0x384e00d880c8f4b 0x1372708c7291c21 0x19545894e1587ce)) (q (w 0x1acc32a86d29c2f 0x28aa70dc49b1c33 0x1acc6684a2b85ce 0x387e3b489ac9c3b) (w 0x6400d8011103d 0x6400d83c29c43 0xfbc1f584571c47 0x389e24785ba9c4b))) (q (q (w 0x64008801b0039 0x6400d88209c53 0x141c2ef4e2b8022 0x641e2895a9c5b) (w 0x15b42808d7f0022 0x34261758d089aff 0x35ea717c4bb0e01 0x7e2718c5790ace)) (q (w 0x60c0c381a3016a 0x38d671286149c67 0x37ba71bc2490135 0x320271cc4c11bda) (w 0xca271dc24d1a12 0x38a271ec38d05ce 0x38ec3804e3f8af2 0x38ee32985f3151a)))) (q (q (q (w 0x390626b842309b5 0x93431e8d3d1a11 0x1a4c30b4d3d8dfa 0x23541a889328c2f) (w 0x211e423887e9c87 0x18ea5c8cb9119a1 0x391e32b8e458d66 0x18e26bfc5611afd)) (q (w 0x2e42422c641108a 0x1d625c8c6b30cae 0x2382724c71d0ece 0xfdc6944e4b869a) (w 0x1740a84d29846a 0x34f4060814a9c9b 0xcd4126831f064a 0x77c0aa4e4f80ba))) (q (q (w 0x394e032809a9ca3 0x3892032c0651ca1 0x91450b4e5596c6 0x34fc5a28a1c942f) (w 0x93e127863c9caf 0x339420184211c31 0x1b5270ccb2b0d2a 0x396e3698e59818a)) (q (w 0x204a4afca7b12bd 0x397600880190036 0x26a72fc1df0135 0x53c0aa811d00c6) (w 0x398e00c88669cc3 0x26a732c5051475 0x4640a84e678496 0x284406284a29cd3))))) (q (q (q (q (w 0x33945cf86d30daa 0x1d62735c5f30c9e 0x3502736c7270b56 0x26a737c4d90066) (w 0x16ba738c1eb03b2 0x31ba739c4ff0e42 0x127c5b04e758e52 0x39e61f784d89cef)) (q (w 0x39ee19a824d063d 0x393c6408d090649 0x39aa727c335049a 0x1d9470c4e6b8d2a) (w 0x1640ef814c9c33 0x39fe2bf80109cfb 0x398a740c53d0b7d 0x15e4731c0110036))) (q (q (w 0x3a160b180dc9d07 0x1bdc1598a8b0135 0x38745c8896d0ebe 0x169435986570ed6) (w 0x17ec1274a8b8a12 0x3a1e38f8c96849f 0x3a2617d822b1a81 0x49406e8a611abd)) (q (w 0x77c4f34e8b8976 0x60a0a4c1491d1b 0x12d46c94e8f812e 0x3a360a18e8c9b27) (w 0x3a466d587e90e99 0x3a4e6a9814712bd 0x1a541f880391579 0x6f42df4e9599ca)))) (q (q (q (w 0xf4e1e984c89d2f 0x2dae1e88b6b157d 0x3a662bf80790311 0xd3474dc3551165) (w 0x34363858d0c9d3b 0x1faa235c46b1d29 0x116c6344e958e32 0x16ec38c871b07fa)) (q (w 0x163c5178d55159a 0xef46aa88ee9d3f 0x2f5623c8bd49d43 0x1fe2751c58f1941) (w 0x3a962df845d0a7e 0x35a3f1c7e30f89 0x59c60e40d782b6 0x15f439181830e7e))) (q (q (w 0x157c22086a89d4f 0x356a400c801103a 0x34fc7494d5b8386 0x93438582e71bce) (w 0x1bf44224e93866a 0x1d341b1869f0642 0x163c126870b145e 0x1b845a58de6908b)) (q (w 0x163c126870b108a 0x153459e4b4b91ae 0x24f449289329d53 0x3ab62b581829d57) (w 0x208a757c35310f9 0x2f0a758c819069e 0x11c7294eb38d32 0xc7c15683449ca7))))))) (q (q (q (q (q (q (w 0x1ec40884eb58712 0x44664d87a117fe 0x59c1418ce30035 0x3ade3918347068a) (w 0x22ac75cc34f111d 0x10402284ea9d77 0x3afe1fc88869d7b 0x15fc6bd4ec1912a)) (q (w 0x39fe2b58e7e9d87 0x602762c6950e7d 0x188c3754ec783a6 0x326c3754ec9989a) (w 0x23bc2c784e49d97 0x1ee21dec3bd077e 0x16ec27e8ecd815a 0x225a767cdab0b7e))) (q (q (w 0x24847674ed18a9a 0x28d404d49218b7e 0x3a34159814b00c6 0xcd469f8323064a) (w 0x3b3e173811f0e1a 0x18c1e38d510135 0x914159814b00ba 0xc8c1928e8d1d16)) (q (w 0x47c38683351a7e 0x130476785149aa3 0x17ac3538c289d1b 0xec316862f045e) (w 0x13241e5840b07a2 0x164c24484ff094a 0x16fc2e185870b16 0x3b3e1a6887c8bd7)))) (q (q (q (w 0x19242f58ed38a9a 0x3b561a788948bd7 0xd3c4434ed79162 0x2d476b85eb1146) (w 0x52c0da89e7013a 0x3a2c7468eb100ba 0x91411a8e93080a 0x145408f870d064a)) (q (w 0x18aa2f5c3350982 0x2f32745c6df0e8a 0x34de3a78d370d42 0x13fa2f5c2e70bd5) (w 0x245625286e1122a 0x16fa746c7231d89 0x38dc18f4eb19da6 0xd344114e3796f6))) (q (q (w 0x3b4e009800b002a 0x74c76cca290136 0x1a40a5833503be 0x52a76dc3350bd6) (w 0x163c7584edd83be 0x1d4c35381109d63 0x20a444484e70ea2 0x6f40e681c51106)) (q (w 0x446253858f1d62 0x4441ce8eb11d75 0x4bc76d8ebb1dae 0x17ac2858e930602) (w 0x9dc01a88208223 0x198453d8a67040e 0x3b6e52f8eb180d2 0x3b6c76fcd670135))))) (q (q (q (q (w 0x3ac404d4ee1866a 0x3b842c783351ace 0x3b8e492893a9dc3 0xa047158e991041) (w 0xd1c1a2816704fa 0x3b6c52f809b1dcb 0x3b947588b7c9db7 0x1bcc76d858f066a)) (q (w 0x50c770831b0dda 0x45c08d850b01fe 0xcd42f581110092 0x2df44928eba96fb) (w 0x44407f85eb0a16 0x34fc5b9809a8223 0xb9c5148ab90716 0x17ae08f870d066a))) (q (q (w 0x52458e8ed10b7d 0x2ae42f58363036a 0x44408f870d05ce 0x22ca0a4c4c10a2a) (w 0x341443e85eb86ae 0x13fc37f8d5116e7 0x1c3408f81490b0e 0x130474984050a2a)) (q (w 0xd4441141498222 0x2df6005801510b2 0x52c72fc1d31cbd 0xcd4768ca291d63) (w 0x3b425becb7d00d2 0x1a419a8b7d0026 0x21f41a8889696fb 0x3b441a785ea9da3)))) (q (q (q (w 0x3b461a8893c8bd7 0x3fc52f4edb9156 0x17ac76d858f16fa 0x44608881490a16) (w 0x3b720a4c2e71aa1 0x1b3469145eb80c6 0x28d439f809b0d9e 0x15f45148723135a)) (q (w 0x23361e388cc96fb 0x14545bec5eb16f9 0x3a4c20283350292 0x3b761a7888c9a47) (w 0x32e2770c5051152 0x355458f8d5b08ba 0x71468186a10d4e 0x21f445583f90c92))) (q (q (w 0x20b444f88a51146 0x3b9e1a78ece9973 0x348c770834d1971 0xcd45be4ee98222) (w 0x3ba445889311daa 0x3aea5bec1111d26 0x2df4691858f1dc2 0x17ac4e04b7d8222)) (q (w 0x3b7419a8a29146a 0x4445be85111152 0x59c008823296fb 0x1a6434886cf0d9a) (w 0x26b4762873f0306 0x3b02367c57d0e46 0x3ae42758d23869e 0x3aea75cced71972)))))) (q (q (q (q (q (w 0x14543678eb90b1e 0x287401a8a668d9f 0x9d4103831d1056 0xd8c3308a7b04ee) (w 0x139c370875105ce 0x1b3c288892b0b1e 0x45c08d8143028e 0x2df407f8049023e)) (q (w 0x51e08883351d26 0x38da0a4c1491dc1 0x1b3e19a85eb146a 0xe2c04d8b1d10b1) (w 0x17ac51486cf06c6 0x341465c4a1d866a 0x22c41a8894c94cf 0x3b6a50eca1d14ce))) (q (q (w 0x52450e8a678b1e 0x51c0888e93080a 0x144472188a88293 0x2df61a8890e943b) (w 0x380c76884eb07f2 0x228c66388aa9d83 0x299e5338ec11162 0x28740a480ff023e)) (q (w 0x4460888e93028e 0x28a4367838b0135 0x26a0a3c3350bd6 0x28a455c838b0bd6) (w 0xcd438682e71a7e 0x22042a68bfa8293 0x1c3448a81490d9f 0x526749850b080a)))) (q (q (q (w 0x2ae248ac05d1d61 0x1b5a0a4c14906c6 0x26c119849f0d2a 0x198448a8a3514f6) (w 0x2c7434f88df1452 0x1a441b83350ea6 0x44441b81468467 0x14140a488d4943b)) (q (w 0x2fee75488d68293 0x1b943a88e090c59 0xfe4704c4e50dc2 0x235428888cf0c92) (w 0x22040a488d717f6 0x3a4c46e8335143a 0x235a0a4c111113a 0x331c4674a1d94be))) (q (q (w 0x235c50e88d50a22 0x23740a480ff023e 0x1b3a0a4c1111d26 0x13fc37f84a51aa2) (w 0x141428588d5080a 0x163c46b870d023e 0x44444e81490b0e 0x2082088c47f1d26)) (q (w 0xbfc0a4c2250456 0x894115882a8d9f 0x8ac41c4a1d85fe 0x1efc11e4bfb844a) (w 0xd3446c4cc78efe 0x444749c8ad1aa3 0x894115801c8223 0x44623f81109d63))))) (q (q (q (q (w 0x3b063308a7b04e9 0x13a2768c1111c95 0x22d276ac4af0196 0x4447688edd88fe) (w 0x3b4667f8a188223 0x170a603c58b180d 0x1702770c6d7090e 0x2ec4f34ee9815e)) (q (w 0x1c3408f8151029e 0x3ad405d809a9dd7 0x3ad61738151029e 0x10b2684c05f1a11) (w 0x1012776c3e50cb6 0x329477581511a12 0x3b1a684c70d023e 0x28041a34ec782c2))) (q (q (w 0x129c5b38acc9403 0x14f476288ae9ddf 0x3bc626684cb07a2 0x3baa29cc539097d) (w 0x3812775c32f05be 0x47c6524e058ace 0x3bce24f8434994b 0x382277ac4a509c9)) (q (w 0x45c6014e09914e 0x81c13b8153045e 0x26c53d806303be 0x359c3918d3f14b2) (w 0x44432e833505ce 0x19241fc8e089def 0x242c77dc58f1df3 0x329477b8939128e)))) (q (q (q (w 0x3bde19a8111080a 0x379a77ec11702a1 0x342277fc0490096 0x19404d4f01866a) (w 0xb9c6b3872314b2 0x3bfc0888ef71e07 0x348c6aa4ef7866a 0x3ae407f832306c6)) (q (w 0x348e19a82e70b1e 0x32e62c78cb91161 0x10146528ebb1a46 0x22ba75cc3350222) (w 0x3422782c893069e 0x279a684c3350222 0x317408b81530186 0x10d421983e913e6))) (q (q (w 0x1a419a865f142e 0x3ae468484071e0a 0xcd477f81111dee 0x26c0318e509d73) (w 0xb9c6b3872314b2 0x163c7044e51866a 0x228c455864507f2 0x2b5c49d4e099162)) (q (w 0x3bde25284d695af 0xcd40888eff1ca1 0x39446918eba9ca3 0x4442028ca51c12) (w 0x3c0a691ceb9066a 0xf2c3054e51866a 0x1946768ede9e07 0x3bfc0888e509e0b)))))))) (q (q (q (q (q (q (q (w 0x18b2728cd23066a 0xfdc76b85e50c8a 0x379c11a8eb9194a 0xcd4728811f0222) (w 0x3b5e10389f29d73 0x3b9a779c6611de5 0x198421a4ee79ca2 0x714783c5c1090e)) (q (w 0x3b9c455887d0b1e 0x1a47288eb9080e 0x2082691c1111a46 0x1a4c32e8b23142e) (w 0x3b142b5857f1c56 0xfe44824e519272 0x3b6275cca5f09d6 0x77c37686f314b2))) (q (q (w 0x3b6619a811102a6 0x39442c78eb901fe 0x1bbc19a81111dfa 0x3ae2773c70d0dda) (w 0x45c09f8ee50b1e 0x26c514838901fe 0x1bb4379833514b2 0x3b9603180470e1a)) (q (w 0x14f47624ee79dce 0x24ec486858f1dde 0x1bb47738931128e 0x184249dcd230e1a) (w 0x24ea773cb2307e2 0x44469186f115fa 0x2c8c50b89f29277 0x297c497865f0d2a)))) (q (q (q (w 0x1bbc76c80ff0092 0x44419a80691dfa 0x1bb43778e510b1e 0x3bf43788afd0e1a) (w 0x24ec088833500d2 0xf4456b493b9a46 0xcd470489071256 0x3b9476c4ad78e1a)) (q (w 0x2b5c2c78eb901fe 0x3826023815095af 0x3b8c07f8a351d6a 0x1bb40888ad71262) (w 0x3b0251ac70d066a 0x3b6452c8049063a 0x1a437686f3066a 0x44457e893b146a))) (q (q (w 0x3aea49dcd230de2 0x197c2194a358e1a 0x39460348ad787ca 0x28d649d8a351a45) (w 0x198453d8a751dad 0x7140348f069d6b 0x163c1a6887d1972 0x1c342038111146a)) (q (w 0x3ad249dc93b1a46 0x39341e24a3580d2 0x47c6528acf13ee 0x27de126870b066a) (w 0x37846a9806312bd 0x934385833505ce 0x24ec19a870b1dfe 0x194c5db8a0e9277))))) (q (q (q (q (w 0x2112507c24d0e16 0x21162c784e70dc2 0x2bf2652c33502a1 0x297c27388d5094a) (w 0x32e60348ca501fe 0x74c71b83630465 0x233c034815303be 0x8ce19a858f1df2)) (q (w 0x163c77c8cb9119d 0x1a46524cb9866a 0x45c08d8a349a47 0x20dc75488d51a46) (w 0xcd42c78ef9119e 0x101c46b8cb91102 0x227408888dd1a12 0x2d2e4fb8b4a9973))) (q (q (w 0xcd4088893b1972 0x3fc1a88eaa9277 0x3be45be8069194a 0x3b6c2c783351c06) (w 0x228c0348f0496fb 0x163c5be88b11df2 0x13625bec3351db6 0x1744f386ff18ba)) (q (w 0xcd40a8814f0bd6 0x5540ef8ede93cf 0x32964f3811b066a 0x46c65280631dbd) (w 0x44477f8b7d13ce 0x279e49d8d09066a 0x2df619a811102a1 0x32962c78a5f1c85)))) (q (q (q (w 0x3fc6528a5f1151 0x342476d858f16fa 0x74c0a74b7d9276 0x299c07f8a290136) (w 0x2df4023806300d2 0x24ec68483350222 0xc6c0bf88fc94cf 0x135c19a815102aa)) (q (w 0x89c62f417f8de2 0x51c08b831d0786 0x1740348d411c4a 0x13642b4817f008e) (w 0x279c3788a6709ae 0x51e49d8b730222 0xbac41183511109 0xcd468683251c9a))) (q (q (w 0x21120bfc24d0e16 0xcd476d817f01fe 0x24ec088814713ee 0x129c2a58920828f) (w 0x23520bfc58f0e26 0x46c467817f146a 0x163c1198ef9022e 0x4bc780840711ae)) (q (w 0x20d446883350222 0x227468288dd106e 0x24ec0a38b4b11be 0x44674983350222) (w 0x51e303821505f5 0x5fe2c783351df1 0x1362088c47f0221 0x1241128d450786)))))) (q (q (q (q (q (w 0x8ce0a882fb1b06 0x89411688d31a81 0x1a402e804705f6 0xc960888e4a863b) (w 0x3b7223fc7a70f59 0x252a088c111064a 0xe426c43259b0a 0x12ec74248459a82)) (q (w 0x12ec6a780dc91a7 0x24ee31387529243 0x279e37587470c55 0x12ac18680cb0995) (w 0x27de616877f18b6 0x1c64512847d177d 0x28d66288a5b0ea6 0x3a7c3ee85490ff1))) (q (q (w 0x11e41fe87190e36 0x137c7508ea3145e 0x1a7c11a863a94cf 0xa843e0823e9697) (w 0x17a46ed87eb0e9e 0x118429f86df0bce 0xf443058b6b0c0e 0x2ae0558ee896e7)) (q (w 0x181a5bec2e11341 0x2df417e85e3042a 0x59c7564bbf85c2 0x1ebc0008112994b) (w 0x63c3ce878b13ee 0x1c443a740019aba 0x1e1c3d580fa93ef 0x34260d283969973)))) (q (q (q (w 0x234e177811911a5 0x34362df8ecd0b75 0x2dca691ce8d11bd 0xdc1f94d4f938a) (w 0x376e71284da9aa7 0x3b145f686f70e42 0x10402183109c07 0x3936599874e9c87)) (q (w 0x38fa240c1bd0901 0x1bcc6b24e3f8ace 0x298437f8a009acb 0x22fa500ca9b140a) (w 0x296c3a785870d3e 0xc4418682350dc6 0x1eb408948bf8e12 0x316c37483d29d0b))) (q (q (w 0x3574000879d061a 0x3fc45f40019c86 0x355a1e9c4011536 0x2e3c3a786070cca) (w 0x1b8c37382d905b6 0x14f424085be917f 0x19f4344873f0fde 0x1d146df4e939732)) (q (w 0xafc1cf47458e32 0x1d1469b8dbf839a 0x19144e283d107ae 0x1ec0c047458bca) (w 0x34261cb8d09011a 0xa6c14e8c650615 0x14f42a58d229d3f 0x3a8c69487529a47))))) (q (q (q (q (w 0x1a445e14d2993e2 0x3ab634888e69d57 0x1cf46ea873b0ad6 0x12f617784bc9d6b) (w 0x2f1a75cc1ab02dd 0x12ac0894bc781ce 0x326c3a74ebb894e 0xfa61f486189d83)) (q (w 0x380a766c5671c49 0x122c3c74e038afa 0x3b5e35487e9103a 0x1d4c2e082a10c4e) (w 0x1c6c185895909ca 0x314437186e10e32 0x268276cc58f06d2 0xd2a76dc5fb05da))) (q (q (w 0x2fca75cc3451d72 0x1cfa5f9c8fb0e26 0x14aa76ec57d183a 0x2c9c4764edf895a) (w 0x3b8e1a688b6964f 0x23226dcc2251b71 0x4447714ee58676 0x3ba6772889a9dc7)) (q (w 0x353a771c1111dc6 0x89c41c4d4f8c96 0x1a4c32e8c791646 0x15ac2bf8bc10bea) (w 0x220439188d31d8a 0xf446a74b2386b2 0x2c8c46d821f1ddf 0x30da77cc8cb11a2)))) (q (q (q (w 0x3e407386890a7e 0x25ec130860716d6 0x236c10f864b07a2 0x234428588cf1646) (w 0x237277ec8351196 0x27c43a98d290c4e 0x348c6864d298b1e 0x234432f8d2906de)) (q (w 0x43c7548ea3106a 0x291a77fc58f14be 0x27c43a98d290c4e 0x1a046344a478b1e) (w 0x30dc4e2860907fa 0x34342a4853f098e 0xbcc07c8a4706de 0x43477f88db043e))) (q (q (w 0x3aa47518a5f021e 0x145446b84090b1e 0x234446588351dfa 0x3b8c169812f069a) (w 0x31a41a688d498d3 0x329e32e8ca698d3 0x3bf623e847b0ea5 0x63c68d871917b1)) (q (w 0x1ec4089808300fe 0x346e3c687870efe 0x8bc11388d31045 0x44f048d3845a) (w 0x1c8c762853d185a 0x1d3c2c982a1025e 0xb4437182d914b6 0x3bf426f8311061a))))))) (q (q (q (q (q (q (w 0xb4726400186d2 0x1e9c3d080fb0542 0x32c08987ad0f62 0xa843d049e19dfa) (w 0x1b8475d874f0f62 0x278677e89e10996 0x1324265802d1a35 0xc2c37482d905b6)) (q (w 0x30b40c78dbf13c2 0x39361b48efd1c86 0x1be439089d717c9 0x393429e8ec5194e) (w 0x4bc0b8800111a6 0xcec4bf400189be 0x475782e112ff 0x22bc32588be8003))) (q (q (w 0xa4c30148bf9146 0x22fc32583d113af 0x3bf472188a3115e 0xc3452d858b0dce) (w 0xc3416889dd06d2 0x32c26648bf86d2 0x8641108d1b0956 0x228c45783d11a9e)) (q (w 0x3b9477e8e43113e 0x137c1b4812f117e 0x277616882f8917f 0x142c000c001117d) (w 0xc2a45fcee318d2 0x3a8c3a98a5b0c4e 0x2f961b4858f14ce 0x22ac19d89a50d9d)))) (q (q (q (w 0x14542048be50d9f 0x22fe7718c69117e 0x276c4d28da51071 0x39364e3889d1a9f) (w 0x287245fcc69117e 0x22a450ec33b134a 0x31c245fcc69117e 0x2bc2e14c6981f2)) (q (w 0x1d4a057c1cd073e 0x28d275dc5490fd2 0x1d4c0e683f90542 0x3b645f289591d46) (w 0xda477e8e430b1e 0x3a5e2c98e96946b 0x338c2b585f51785 0x1c8c4698ec518f2))) (q (q (w 0xf6465c48d39d5e 0x1ba416c84cb0992 0xc2c4f0830c9973 0x32e446988ae93c3) (w 0x4bc74b89e105b6 0x36fc1a9889f105a 0x3a32469c4df06d2 0xf4c4584eff8a7a)) (q (w 0x1b8c52d8d370b0e 0xf4e44f882d06d2 0xf64780c2211389 0x280445882391a36) (w 0x229444f882d0e46 0x3b2a782c0ff09be 0x2ba2765c5e50476 0xf2c76588b10cb2))))) (q (q (q (q (w 0x32c255810b099a 0xf4c185830d1e0a 0x234c2a48eff115e 0x227c416812f0002) (w 0x61b48dbf114a 0xda42c78a35193d 0x42c00088aa8217 0x22fc088834d113e)) (q (w 0xeec56640019dc6 0xd4c4f043d38216 0x390c1e98e97015e 0x3b9400043d386d2) (w 0x1c8c50088dc8003 0x25ec0738d1b0472 0x233c46d821f18d2 0x23440978ef91646))) (q (q (w 0x27c416988351196 0x234e46b88ed01fe 0x1f1c5b981fd047d 0x34343298bd911b6) (w 0xa84467864311ba 0x291c69486270e32 0x3a8c517810f0ea6 0x23b4469858f1d52)) (q (w 0x232c468812f13e2 0x192c5b548d3906a 0x28063228ad893c3 0x13dc54d83f711ba) (w 0x100425284f4946b 0x80446e86eb0e12 0x280411f42018472 0x1dfc3f287bf07f6)))) (q (q (q (w 0x278446782010f1a 0x20d44658c69043e 0x8065e388d705a6 0xc3c46780ff1469) (w 0x1d2c3a4820113c2 0x20d44688d0d0b0e 0x235c1b7837105a6 0x2c0c3044201843e)) (q (w 0x14f42a4853f186e 0x25ec10080e7098e 0x2c8c46d8c69043e 0x20d446588d1025e) (w 0x235c469872305a6 0x1a84336420186b2 0x3b8c45f82008fcb 0x192c5e942018002))) (q (q (w 0x1c644e286070fd6 0x30dc4bd86eb098e 0x348c46d8c69043e 0x43468685490a7e) (w 0x129c7548a5f1d46 0xdc41b782010b1e 0x234445f812f11a6 0x3b8c16988351196)) (q (w 0x17cc50942018002 0x41008e4c917f 0x8061a688a88003 0x600088d5143a) (w 0x36ca469c33b1b31 0xd4444d82ff045a 0x22dc463871311a6 0x284e19d8e9c91a7)))))) (q (q (q (q (q (w 0x23ec4878eef1291 0x8541b483551dfa 0x284c17f8e9d045a 0xd5444b4a359d3a) (w 0x2a6e2858a34948f 0x2f9456cc3551279 0x234c54d85150812 0x2a6e6ff8e4c91a7)) (q (w 0xd5446348d391a6 0x4644424ae9916e 0xbfc0a882250456 0x152c4ee83d29647) (w 0x3a7450980691646 0x2ba4097834d146a 0x3a840858ad893bb 0x234c57489dd06d2))) (q (q (w 0x234e00081111536 0x1960328ced0135 0x23544eec3551265 0x22fa000c00111a6) (w 0x32945e148bf8cae 0x1c4439f8ce30d22 0x229476c8c51036a 0x234e2c7882d113e)) (q (w 0x1be44788ce307e5 0x15f44694a138456 0x14140888ee90d9e 0xbe2469c001069a) (w 0xcec70182ff1426 0x428888d30afa 0x284e772887c91a7 0x3b62469c34d11a6)))) (q (q (q (w 0x714416889f114a 0x44477486cf1dca 0x234c000834d0a0a 0x1cfc6718eaa8d9f) (w 0x2bf42be86f7096a 0xd343678ee51d5e 0x8b474446cf8002 0xc7411948d385f6)) (q (w 0x1b3c6ff42338676 0xc7677286cf1d36 0x28ec367c3591101 0x28d618e80010a0a) (w 0x12d451dcedd0d9d 0x2b66000831d0dee 0x30ea574cea70d9d 0xfe427584e50612))) (q (q (w 0x2ba40004afd8c92 0xa8464d4ae9863a 0x23b45178753021e 0x298a591c58f13e2) (w 0x120c29d4b738c96 0x92c1f786d711d2 0x236c5218e25048e 0x1a7c5b986630c76)) (q (w 0x207462686570d52 0x1e3c64d88dd0e46 0x2c8c1b8836f15fa 0x121c24684db0796) (w 0x16fc22e85c10a7a 0x232c4688ae9036a 0x235c2c78837106a 0xc744678111116e))))) (q (q (q (q (w 0x28d400085110806 0x12d464a411195b2 0x4443918a3b11d3 0x22746ff831d0002) (w 0xcec6a74001863a 0x618e80010223 0x276c4d28d830039 0x17d430b431d85c2)) (q (w 0x28d617282fa8c2f 0xc7251dc0011aa1 0x28ec56cc8ad0676 0x1f741fe40018002) (w 0x2ba60008e4a9477 0xbfa51dca3b1661 0xcec57ec9a51a5e 0x457488b51647))) (q (q (w 0x1cb43958dda8003 0x2aec4324ae98dee 0xefe1df83bb11d6 0x23ae38d858b0ea1) (w 0x2f1e3bf879300ad 0x160a5e9c6911cc5 0x15ac0c2458396a2 0x1cf46ea8582830b)) (q (w 0x30842358ce48b07 0x2f963918eb488d7 0x30ee11a804f04e1 0x325652584b10dd5) (w 0x29a264fcccd0275 0x16dc5778137004e 0x296c5178abb0b26 0x1b8c37482d505ae)))) (q (q (q (w 0x232c5ba82f312f6 0x218c46c80f1106a 0xb561a688d50002 0xb5e2bf856b1781) (w 0x185c46d821b12f1 0x20d446588d10cc6 0x86e01783cb042a 0xb5a30bc21f11b5)) (q (w 0x3b1430b421b8436 0x1fd210dc7230436 0x104c24780570f2e 0x170c09e80a9180a) (w 0x86c44042d7899e 0x372c01782d70382 0x23640788bf1099e 0x25e600088630437))) (q (q (w 0x236430bcd230c2d 0xd3446a82d512f2 0x25e634f86d685ab 0x1a045e0866d092a) (w 0x233c3f586610cc6 0xf641e88c1d1496 0x236c13c816714f6 0x348c1a2834714b2)) (q (w 0x1ba445b8abb0e46 0x25ec16886e30dce 0x152429f888105e6 0x232c4688b750a9a) (w 0x218c0788837106a 0xd3446a800111b2 0x18aa16ac2d506c6 0x185c10d4a4b853e)))))))))) (q (q (q (q (q (w 0x235400082d510c6 0x389a10dc34d11b2 0xb563c78bcd0fea 0x86e1a6821b1bf9) (w 0xcb416883d310c1 0x185e42f82ff05fa 0xf4a534c85f045a 0xbe419688611972)) (q (w 0x219c1a980c905ca 0x185c43a82250456 0x2094432885f14d2 0x1a541168ca687a7) (w 0x19f46b787508c2f 0x38ca534cb990e8a 0x1c2420089211326 0x42c777887110d2))) (q (q (w 0xb944d2832d10c2 0x4439886510d6 0x89411588669243 0x21c431f88689327) (w 0x42c77782350d82 0x1be4430830b0e7a 0xbf44e4832d05a2 0x21dc490899305fe)) (q (w 0x217430b887514d2 0x21ac1e9853d0a9a 0x21cc42f882510ca 0x37ac430410b8002) (w 0x442f810b06d2 0x1a643a0410b8436 0x1a7c15e8ec087a7 0x22bc60c865d0dae)))) (q (q (q (w 0x27846ae84870912 0x227c4168e970b86 0x209615d88ad114a 0x179c07780e117b5) (w 0x192c3038ac10bd2 0x3a34432c8af07a2 0x20b41cf88250a7a 0x22b40e588a5113e)) (q (w 0x25c6718dfa904b 0x22ac3318ec50e1a 0x27842c78bd7115e 0x20b445685bf0b86) (w 0x24861738723113e 0x248429e8ec510c9 0xda41b5889b0e46 0x227c416882506c6))) (q (q (w 0x209645681cb114a 0x1d3c53b86e11709 0x15fc2b5869f1786 0x198434a8e8d0dae) (w 0x24862b58df290cb 0x1c8c4908ce31785 0x1d144588cdf14ef 0x121c4558865115e)) (q (w 0x16fc2e185870b1e 0xe7c15d889f105a 0x1bf41a54745915a 0x18fc5cf8167041a) (w 0x22c434886c11786 0x29a45e2873f19c6 0x198444f882d115a 0xa3c5cc48658e46))))) (q (q (q (q (w 0x299c43288aa95df 0x14f474688af15de 0x228c456839f0e8a 0x21963488af48e8b) (w 0x163c24388ab14ee 0x29ec33085bf0b86 0x20bc173872314b2 0x29dc348873e94cf)) (q (w 0x10d257ac53d0e46 0xfdc411848700c2 0x163c7518eb70b82 0x299c57a88ab0a2e) (w 0x31bc1a2834714c2 0xda444d82e70e46 0x228c330874506c6 0x42c0e58001104a))) (q (q (w 0xb5a3a2c21b115a 0x15344e5813d004e 0x1d1443e80eb104b 0x86c456810b0396) (w 0x1e6c38c8c328e8b 0x123c3f987f10ff2 0x1c6475287f295eb 0x30042e08751091e)) (q (w 0x1a5432e86d68fe7 0x24846718e5c970b 0x2e145edc9390e46 0x326c331874f0d3e) (w 0x30b415d82bd17ae 0x3a5c77e89e1073e 0x16fc2c785871aba 0xfc2e18489090e)))) (q (q (q (w 0x4525c2c10b0396 0x1e0c09d82050472 0x3b5c4c182870f5e 0x1b943a7829d0f16) (w 0x132407786e90dc2 0x2bd421d845b180a 0x301c77e8dcb185a 0x16fc2c785c31d2e)) (q (w 0x2be05781cb073e 0x42c5c281cb007e 0xcb43868de6850f 0xabc1cb820d1272) (w 0x222c1a580ff020e 0x4040ae8167033e 0x3a4c0c587b71cba 0x72c3f489b517b2))) (w 0x3bf429f854902e2 0x1d4438c87110ea6 0x10185c2 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139653010686105),(4,14942159955973048942596),(8,128657491853445),(11,1794195),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(24,8560190076241860485272),(31,2147688455),(42,1188963496839159812),(43,1188989885118226436),(45,8560158546095391252613),(50,534850852282905445654659661958),(53,900803498022609028),(68,14942214005766452543494),(75,1139539363417579677),(76,572024229194113057),(77,95668115996806),(83,35738288791561),(85,53332622581777),(87,21103462054623753253179756093957677062),(94,70125077064031577861980292),(96,105015240040582),(107,5719862362221666539633259202117651),(108,9224335911640584355991),(128,470636274696601824405878368145977841036562910281782073238590835853117991151599622),(133,42208120870462020589724799510293807128),(136,105565264224320),(137,10256777031044749778962),(138,10256777044239291965458),(147,7932955736791659724959),(148,819742003801809042),(149,963857191877664914),(150,963870386419859607),(163,55617266225325539949559876),(164,963869837133758550),(182,9224425985282399314074),(191,55314001523069623900758089),(194,1139531112986681484),(199,53332488216599),(204,283744370790965256),(232,1947304459941199242945950717706246),(256,116560312827969),(259,1044936280432205960),(262,15704875175),(263,140204713132268),(269,9371954912322101698613),(281,7969952806080905158802),(286,1324087980348203042),(287,1324114368627269666),(288,1324114369164197927),(295,9076843046385531412643),(296,1035927981531652258),(301,120960574849107),(303,7969745628951495499826),(304,3984965149813551734820),(323,23204159841823927147971459981978268397596028944420),(341,1076487866639835272),(362,1416241615949024671113285869504796097314422790),(363,29319845709387882234544132),(366,14905212434527920865298),(398,123157651824736),(399,855785096552431766),(402,76775201828336747751743524),(403,1053962173263609884),(417,12752076954),(420,9445881511203122495678),(476,89070240825411),(478,117656267792451),(479,116558433640501),(481,887298196832829572),(482,109412279795844),(483,950348591616016516),(484,1022406185653944452),(489,140754468700365),(493,11953868503918762827780),(494,11953940561512800755716),(500,8707908163812029923461),(504,954875284611965060),(505,1026932878649892996),(506,1026937276964839556),(509,179226167279687),(510,179227241021511),(511,179227241136199),(513,14362935495),(514,15436677319),(515,15436792007),(532,74357719596934553291792550),(545,12950091770787864870978),(546,9076798001594171441305),(547,923326993851793540),(550,31435871780660140518457367),(551,17181941996),(552,986377388634980484),(553,1058434982672908420),(555,128657491853447),(558,53332622811168),(564,1153052362061488304),(565,77380587633864480019611848),(575,2285845),(576,123616244075262640916799494),(577,1004400035360940166),(578,100617461989529),(583,1513254010118275088),(584,1513262256791060496),(593,1008921229187940496),(600,14647120165776485146642),(606,1126035161941237907),(607,981902380739747986),(610,3837377677628765667349),(616,8560320693827207323812),(635,999917878962077846),(638,69827175915551),(668,963886882651070610),(673,572010485097168925),(686,168797668211071234014984479319514989953044),(705,633901773896586285775943254172),(716,105784551419031454325391380),(717,14462814860124271362078),(718,12913288357382577635358),(726,1008928926708973726),(727,1144037465621479582),(728,1144037465621446814),(729,1144036915530088606),(757,828748653367836817),(758,255045572327589054522597621764),(760,14499618279578013556770),(767,1053968771944571042),(779,139103590645941),(797,1071984270166769830),(799,1071983719337238694),(852,1648378493627318318),(853,1648386740300103726),(860,1148547113166889158),(862,1144045712696983726),(871,105563585773621),(922,12953493541),(930,42208120870462020589963513381631041572),(943,1153061708313116862),(944,7674638256168789745804),(957,207996898847158477818741964804),(958,14352044320389790793794),(959,14499438098204019703812),(960,77380661420835825108852808),(961,14647012050793696116740),(962,3286111874179291240596150509764612),(963,14794586003383372529668),(964,14794766178158820032578),(965,14610172612439680614406),(966,15089733908562725355524),(967,15089787958356128956422),(970,3252489),(971,3350793),(973,14351918195407746891782),(974,14462598659850004201478),(975,4460688068078809726915169061851819083729092626),(976,14794640053176776130566),(977,3187039),(978,2109623164542386594285947847835656),(979,3219733),(980,3252501),(983,3252503),(985,3219739),(987,3350811),(988,1582186419313723367543556622385158),(990,3350817),(992,3252519),(993,3285287),(995,3350823),(997,3219781),(1002,89070240825351),(1004,3219805),(1005,3252549),(1007,3252551),(1008,3285319),(1009,2679079),(1010,38387896264766051968630826),(1011,9408979015304679530630),(1012,33551602663466231138893870),(1013,14610298737421724516418),(1014,2150173130585465956269840052797468),(1015,15053020595190753755202),(1017,21103462059575513557926757181390323728),(1019,3219821),(1020,14499618272979467206722),(1021,3252585),(1024,8275530160971079356256599788601372),(1025,89070240825423),(1028,139103590695093),(1030,900808995714924616),(1031,1144003375592931454),(1033,1026909785281298532),(1036,729668911339962396),(1039,1035916984536039526),(1040,963859390498111574),(1041,810737003167514676),(1042,3579051173862111911956),(1045,954852191243370580),(1052,864780198695960640),(1054,126456052408487),(1058,8412688192243150422181),(1059,106115086336028),(1062,137450900168863),(1074,9335110974766774091947),(1075,729666712316706840),(1078,1139548708125474840),(1090,1134996176338190460),(1093,139100973080730),(1104,1148524018590261382),(1107,83019436843078),(1116,1139532766214004890),(1119,139103724937397),(1124,1507509),(1126,8117526748223073468548),(1129,65289853518031260963217586),(1138,990909028023451780),(1139,1053962173800874068),(1140,139102919524565),(1141,69825498669118),(1142,34088551882774),(1144,120960574849203),(1145,138003206545613),(1147,117108324352147),(1148,1416263395516071695166875080784786096824303620),(1150,16577446042),(1151,140200686010522),(1153,120960776315027),(1162,55617007876359857164566661),(1164,141304223498319),(1166,16980476124),(1168,1139532766214021277),(1170,572010484829167638),(1172,1067379502784741388),(1181,4685936917165657014311),(1192,16577396917),(1193,8449599696438547857609),(1194,436899197472735261),(1195,423386197889835030),(1196,436896996973273119),(1197,9076798002144061595846),(1198,391858252256043033),(1199,8523224525001167274118),(1200,900819442350571592),(1201,1013405584475791494),(1202,117112082825309),(1203,140200551514246),(1204,109964048703560),(1205,7121298997547969519769),(1206,1153052362061652113),(1207,1013405584475758726),(1208,1139548160517644445),(1209,9445872506202757030113),(1210,9445602261634255102097),(1211,2150158270771006118228631549427716),(1212,1062977069368344687),(1213,30240126828564),(1214,9445746397716004733073),(1215,125906229543065),(1216,12349513892),(1217,23576710020813959689478148),(1218,9076798002144061595798),(1219,572010485164728352),(1220,1044936279761035409),(1221,9408852909017017884806),(1222,109963243397192),(1223,1044931881580167207),(1224,140200686010538),(1225,815242252465094680),(1226,563003286043754525),(1227,1108016365720871078),(1228,4058752127205888016406),(1229,12148048025),(1230,860281547810644108),(1231,562997787881611284),(1232,1139545960823275698),(1233,436900846606229533),(1234,12349513875),(1235,9076770979996407218326),(1236,139103322169557),(1237,140754603188460),(1238,1153060609606721693),(1239,118761551708229),(1240,118761685950533),(1241,1112518865702125732),(1242,2150158270771006118235229424582662),(1243,1004422574141300882),(1244,1153052362061512897),(1245,1031434827734499481),(1246,76472860116369143835926688),(1247,959364587500781715),(1248,954858789118541908),(1249,1022438076189417668),(1250,56631627382820),(1251,101715093749812),(1252,1139540462862246052),(1253,436895897662758932),(1254,9408839395470833500310),(1255,8707908161613006905520),(1256,1031449123533430937),(1257,120960977666261),(1258,101167217803427),(1259,468429893160960037),(1260,17114259626),(1261,12349513891),(1262,138552692867137),(1263,106114751643782),(1264,454914145604149284),(1265,1044941228704391304),(1266,106115154436246),(1267,314468205850267247214774861862),(1268,3837377677628564643910),(1269,855785096552407190),(1270,106115691053190),(1271,12282405028),(1272,34088551882790),(1273,574469467638996418572978274436),(1274,139100973056154),(1275,137997233012798),(1276,8560320698775009566884),(1277,8412580045369423429668),(1278,1153027619828400287),(1279,12953493682),(1280,60480052568134),(1281,855785096552333462),(1282,8523368657784919367830),(1283,1022374296796299300),(1284,128105184821300),(1285,53331682893845),(1286,1153061709319864540),(1287,8523427186984063484040),(1288,1153060609606656197),(1289,85772175048732),(1290,1062977070912282820),(1291,8560320675683251806344),(1292,9224173766109469737094),(1293,1044936280365121672),(1294,116560380502100),(1295,1148524020670529670),(1296,9445872500153563455641),(1297,140754468774052),(1298,12214222855),(1299,124809335472341),(1300,101167352111254),(1301,1148553157259223190),(1302,130306423800013),(1303,572024229395619902),(1304,76170148613708575527903252),(1305,905324691983745160),(1306,101167217803411),(1307,16845357180),(1308,120960776331477),(1309,14462706768784740909078),(1310,6567734512757298946103),(1311,9445881521098324631742),(1312,9408979025751650787518),(1313,1139541010738348096),(1314,9408708773487305965718),(1315,138548934615068),(1316,15369412786),(1317,4058752127208773902383),(1318,8523395679382683590806),(1319,140204713017537),(1320,7932955736791659724950),(1321,8707908163813708046537),(1322,8560149538896942063752),(1323,1044941228771410056),(1324,1126000524103245981),(1325,69825297104947),(1326,468414498119122961),(1327,51682885672982),(1328,139653010940059),(1329,499958389490360388),(1330,9408947493956786569394),(1331,2821346471756515141523404914912225868074352672),(1332,2821343737200598024620039258562397466794426374),(1333,486445941273698340),(1334,1153027620230865041),(1335,1153051260939215024),(1336,311984466314865308045613858822),(1337,9408947490659057287351),(1338,8560248627436069265541),(1339,76473192166769118227439668),(1340,129208187396292),(1341,11879563398),(1342,129757876101283),(1343,990912329042010308),(1344,9076811514592278274246),(1345,1108014716520554694),(1346,9445872507302671352016),(1347,1148557008972873936),(1348,9445881521099734106305),(1349,77078097838972098397282438),(1350,1044961022799683717),(1351,1040457422299799716),(1352,139102919499972),(1353,8449599696438547857613),(1354,797232802361991302),(1355,140203706269879),(1356,609136323243999446935868211346),(1357,138551351255104),(1358,995382389537726610),(1359,137451906982042),(1360,74357461333487229607395474),(1361,1040457422434017446),(1362,74356870835014338048475289),(1363,25692736069540179337207812),(1364,554002134774620196),(1365,83015275585556),(1366,8560320698774203957381),(1367,141304223744096),(1368,1107989974287311011),(1369,55617081703874596701413527),(1370,1153051262549885121),(1371,382835108740366361),(1372,118210252169369),(1373,382851052867067929),(1374,129757876101284),(1375,454914145604149268),(1376,3837377677627759034388),(1377,3726679198787327729689),(1378,3726679198787327926301),(1379,436884899660742676),(1380,3579096243393221804052),(1381,486445391383535689),(1382,50583374045252),(1383,968375087236694163),(1384,125907034874034),(1385,50583374045204),(1386,9076838520244976148658),(1387,8449581680389965529224),(1388,123155570753588),(1389,436899746758762521),(1390,463926292795432998),(1391,391847256133091353),(1392,414377898519330836),(1393,1582191373794443236556237485244420),(1394,67626139820052),(1395,563003285440184340),(1396,138004079018197),(1397,57430765657770610398552216),(1398,9261121310098747441318),(1399,56631627227172),(1400,69218973125745250625945734),(1401,1482916),(1403,3837359656632313847816),(1404,120408536825988),(1405,120960709206217),(1406,139650326241406),(1407,1139528917520556189),(1408,30240126844950),(1409,139104999932013),(1410,9445800448059164459184),(1411,12953493668),(1412,8265132254051312369816),(1413,628947897159993720095179522198),(1414,1153060609606779085),(1415,1153060609405452493),(1416,9408965504506401276067),(1417,1148545463832297670),(1418,247711724743057416),(1419,83018967040070),(1420,8560194574893215695001),(1421,713079154663467799570886598672),(1422,69827377741886),(1423,53332421566534),(1424,110513267982481),(1425,139650124685438),(1426,16040419490),(1427,4990007617582793217391283436707893),(1428,1153027620231119008),(1429,140203236565190),(1430,1062975421309100233),(1431,1135036313747824852),(1432,47834460635158),(1433,67626139820100),(1434,53332622417941),(1435,129208187396260),(1436,15772459172),(1437,1153027619291398297),(1438,414379000178581533),(1439,463918596079820822),(1440,1153027619828244614),(1441,7896071205259382882324),(1442,1148522920622030982),(1443,633895425966095133300089233584),(1444,869299743725060230),(1445,1044962120431427623),(1446,9076793500193768792262),(1447,131400163344446),(1448,121510733267122),(1449,9076653869361651925167),(1450,869295895434625184),(1451,1153049061915754607),(1452,9076798002144061104275),(1453,8560262142083443769353),(1454,9298154428528259072029),(1455,1153027620231053345),(1456,9445881510651823202480),(1457,9224480051571094864050),(1458,1153027619291398207),(1459,29319919527919614859747397),(1460,990909029164687524),(1461,3837377681477190885412),(1462,1153051262348558512),(1463,75565907362112257123385490),(1464,1153061708246114494),(1465,499958389288804420),(1466,414377898519330841),(1467,140754468823260),(1468,972888032779960473),(1469,104465954168967),(1470,1139545960823275701),(1471,9445881518899032973502),(1472,140750441865392),(1473,7121298996998213730457),(1475,130307900031154),(1476,9445881507354093740233),(1477,74356870862036485904154771),(1478,69827377856604),(1479,486445941139071012),(1480,9408947490108898730150),(1481,563017030879158357),(1482,572025879401341013),(1483,1067421839351619669),(1484,59380540940324),(1485,423386199232012313),(1486,423386199433338905),(1487,8781695141208057897161),(1488,77380661308244735987212448),(1489,495453140528439334),(1490,9408708773487305949344),(1491,67103352950441143751065734),(1492,999920078253867162),(1493,12949965645805820968966),(1494,9408852908468805566609),(1495,138003475005653),(1496,70126147164364328548991108),(1497,414377899861377029),(1498,5192928283521803088329183917916185),(1499,9076838541684244783250),(1500,1135035763589218428),(1501,463922444504809545),(1502,9297974263098257735804),(1503,76473634834564994929827908),(1504,1053962173263904832),(1505,1053962173263806516),(1506,1153060607593185332),(1507,178283314187578071569095770116),(1508,1139541013557887076),(1509,382836206641291283),(1510,2576128492272046993798200480104454),(1511,3837377677628094578708),(1512,463926291855884326),(1513,9335119974269178806296),(1514,30830265051100522454581254),(1515,2576128492272047016320048250077190),(1516,123314344747336099095494722),(1517,76473192193794562738389078),(1518,8560320698774204096645),(1519,436896998315237401),(1520,1053962173263822902),(1521,1008892082800304153),(1522,1153060607056126036),(1523,119688341966159519812812806),(1524,1677885447),(1525,9445795942809799860400),(1526,139103993372892),(1527,1062976521022054601),(1528,53332421550100),(1529,138546988474418),(1530,8523825231),(1531,262469585527588075253608267780),(1532,572010485097603098),(1533,864790645331607616),(1534,141304223744064),(1535,46734747738132),(1536,6510207008),(1537,75566940325728392431321220),(1539,572010485097603104),(1540,283744370790965268),(1541,106115154485412),(1542,118479416146543790589607942),(1543,35808206343969747867618013822442468038230304407556),(1544,9076653869361651925015),(1545,1139548708125704244),(1546,1139541008322428956),(1547,9445746397716005068960),(1548,1139541009933041716),(1549,9445746397716005101728),(1550,1139541012483932224),(1551,1139548708125802560),(1552,1153060609606852828),(1553,9224435015574619504751),(1554,1148524020133961878),(1555,1148542164492017842),(1556,564532698138107373520033136656),(1557,1062976521022021796),(1558,6174711875),(1559,819754649997312054),(1560,6510313551),(1561,572024230066503727),(1562,50583642480708),(1563,2048768509300306193827614299308036),(1564,1153061708850094302),(1565,1044931881579372553),(1566,486447590608248900),(1567,549493036313624595),(1568,122604070346814),(1569,549493036112338963),(1570,131400163344478),(1571,549500184615862322),(1572,8523368657784315240595),(1573,3984965149814021595204),(1574,572024230268117079),(1575,5192928283521803164900276073914438),(1576,572024229194113079),(1577,77380661420849021597499567),(1578,77078097811945552831226054),(1579,8560320693277451428004),(1580,9777152703221035737092),(1581,14499438109751106387972),(1582,887309743919513732),(1583,129203757678755),(1584,1153027619761135750),(1585,9076622342513851834518),(1586,69826370846771),(1587,8560302678878136598664),(1588,454910295165779973),(1589,38387305919409498479984711),(1590,571992890495377430),(1591,137451705442451),(1592,454892702778163205),(1593,140754468798693),(1594,140750441922720),(1595,959382182841319577),(1596,139103590695076),(1597,15369511093),(1598,140754468774108),(1599,120960776315059),(1600,1108012517295702182),(1601,3579060193705750372372),(1602,140754468831467),(1603,572010485164728400),(1604,140754468692181),(1605,4058752127208774099017),(1606,109407715909654),(1607,423386197889835033),(1608,972894631594893445),(1609,69826371108955),(1610,540388671385284996306840201641253796888580),(1611,9224480051571229081778),(1612,4058752127208035762198),(1613,2576170576490284032236265043787782),(1614,990910679707459780),(1615,3579091706258489786385),(1616,51682885673030),(1617,1582216129874555527191914881269764),(1618,139102919065757),(1620,139105000038620),(1621,887268507200036962),(1622,68726725304412),(1623,12027736556553041010760),(1624,752161617890566214),(1625,563003286043729945),(1626,1044943427794681989),(1627,117112081981509),(1629,21103644591356310488466182758950109190),(1630,118761551708253),(1631,118780098020886115820675078),(1632,3800421139085892444185),(1633,47833453846550),(1634,4990007617582793537179848369430674),(1635,163424407381511107640194809860),(1636,8560226109437932765329),(1637,1153052360450842800),(1638,53332622319625),(1639,1153061709118496927),(1640,1148555359906701527),(1641,1153027619291373721),(1642,720662262378004612),(1643,869290396399935622),(1644,70125372288515545213755557),(1645,1108014716520554662),(1646,1044941228570099876),(1647,129208120172745),(1648,139104999932109),(1649,139104999809181),(1650,139103724937412),(1651,17114833116),(1652,140204712976574),(1653,140203236540614),(1654,972878685253345416),(1655,140754468831325),(1656,968391031162069145),(1657,1139540462862508228),(1658,3984965149813551734804),(1659,563009333223923732),(1660,106115020243097),(1661,106115020038291),(1662,125906430894243),(1663,16845996156),(1664,1139541563179401409),(1665,38387453524891685003911241),(1666,138551351279669),(1667,954846687443263509),(1668,5152237176899039540323918334345348),(1669,1026937276964839561),(1671,990909029500354713),(1672,1031438677367636101),(1673,8560194574893215678609),(1674,8560194574893215678617),(1675,1144045712898310318),(1676,7084364974254185283648),(1678,9445881521099733713071),(1679,1148553157863170223),(1680,1153027619828457648),(1682,486445391383437348),(1683,70126220906306276716781701),(1685,1067478470241067140),(1686,140754468946013),(1687,1144013822228578430),(1688,9445777915215808602288),(1689,8560320675682781823109),(1690,1031434827935907973),(1691,172883715212100837664991919292865285586950),(1692,3837386685926659637270),(1693,120960574849171),(1694,74357498235982576751108272),(1695,1107986675685277831),(1696,8412688192243150422148),(1697,70730573135648049870733469),(1698,950359038251647110),(1699,959382731456159878),(1700,720662262378012805),(1701,7896030720696392024215),(1702,69827377872990),(1704,123158187999285),(1705,1026932878649893005),(1706,572010484829044798),(1707,2150185509078721673959301611405318),(1708,3837359656632179630088),(1709,436900845800628241),(1710,436899746289295377),(1711,999917328065290387),(1712,1108016365787996323),(1713,12953493667),(1714,999917878962077875),(1715,135252279746735),(1716,532372554352735999789439778950),(1717,1112517763774300314),(1718,1062978720045375689),(1720,1026932878649893029),(1721,1107991623554752678),(1722,127008962560183),(1723,1112518865903722660),(1724,8560226109437932273733),(1725,1144042962843959422),(1726,3837377684774920298501),(1727,74357571995958167096451285),(1728,1031443076219551945),(1729,101167217918085),(1730,463926292661215268),(1731,1112518866104737967),(1732,125909249663177),(1733,130857454854279),(1734,90716957892709),(1735,1153060608667246805),(1736,71335072974976157388144792),(1737,999920078253891741),(1738,120960977182860),(1739,1135037413594972284),(1741,140754468946155),(1742,9335119974269179052086),(1743,106115624272032),(1744,17181941980),(1745,563017030409396309),(1746,12349513861),(1747,12953493637),(1748,120409275383965),(1749,69827176415279),(1750,140750441873568),(1751,486444290798067732),(1752,129205569732783),(1754,9445881518899435651262),(1755,1153027619627073696),(1756,819754649057902646),(1757,1482885),(1758,13540261456164526620678),(1759,53330676531217),(1760,140754468741277),(1761,9445881513402414268592),(1762,105011884302430),(1763,122608365330557),(1764,106114617524378),(1765,50583239335955),(1766,414377900465627161),(1767,9335106465120168362038),(1768,112160991715460),(1769,990904078744895620),(1770,140754468946125),(1771,391847256133115929),(1772,140754468642973),(1774,391859901523484697),(1775,1148541615004516551),(1776,74355727132375418844348550),(1777,1031445275377049801),(1778,7084410011900531949695),(1779,1107986675685179542),(1780,30239120105491),(1781,1499317),(1782,1139539363417989148),(1783,9298212976966775767068),(1784,59380540940341),(1786,125907034874022),(1787,15053110669932885622814),(1788,1044950024864448657),(1789,619044377214668071320463753378),(1790,138551350526005),(1791,16913006645),(1792,139654889193525),(1794,9335106465120168443968),(1795,9408947490659057287334),(1796,972878684850667655),(1797,9335047913369357680668),(1798,1108004270019068039),(1799,1148557009979482332),(1800,1148553160078016695),(1801,70730204146716229030150216),(1802,990910679573143685),(1803,1148544913740734662),(1804,1148557008704413910),(1805,9445881513402145972425),(1806,1148555359436939479),(1807,9408979025750845300893),(1808,1053968771273293926),(1809,8634058123378244501636),(1810,1053968221517553861),(1812,1053965472738410592),(1813,1053962173935091798),(1814,77379554490086765215948960),(1815,9224480046622352752787),(1816,9372085528807870210174),(1818,70730720768154582065520804),(1819,7010591510956984156304),(1820,1053963823134769180),(1821,75566940564456010818404535),(1822,1148553157191975062),(1823,9335106466769972928608),(1824,990909030104375495),(1825,4161200135),(1826,1148545463832068262),(1827,140203236311206),(1828,9408979023553500029150),(1830,105563384447028),(1831,609136625549371930726565593222),(1832,8449581680389965529241),(1833,905319193217540233),(1834,619044377030187124733630783666),(1835,77078097627279823683657872),(1836,9445804952208547651729),(1837,1153052362330144913),(1838,1053967671761666148),(1839,783714856385847430),(1840,65289927187899670227787910),(1841,1053962173263577112),(1842,1139528917520195737),(1843,1040423333747884166),(1844,7969961814927749570696),(1845,633901773896649346618704527575),(1846,9445881518900173824215),(1847,8412688192243150422153),(1848,869290396399902854),(1849,42208120937321059761590064915854639254),(1850,140200484511891),(1851,9445881510651353235601),(1852,1031443076219551877),(1853,1040435979809398934),(1854,7969700589106730508421),(1855,1139539363417530501),(1856,121502545199136),(1857,76473192162267170082062360),(1858,14462634679850527547410),(1859,9335160516013486391474),(1861,4686026994657910317094),(1863,9335106433230774182042),(1864,314473646127153998485709750338),(1866,119688342168835247946956866),(1867,572010485164548127),(1868,1139523416405287045),(1870,16912908353),(1871,571991241227903023),(1873,572010484829167686),(1876,436896998315434013),(1878,9335119974269716103252),(1879,98966516015156),(1880,1008905833407463520),(1881,9335119983066211582004),(1884,9224353919441487233170),(1885,172881056735826857927990283747032746672174),(1886,6308945927),(1887,7379400247656378327068),(1889,76776124651994073097543806),(1890,139105000005852),(1891,87421711753356),(1892,314473646016451012196487979058),(1894,9335106469518751998149),(1895,98966516015132),(1896,61661784566400540577153148),(1897,12080701505),(1898,47833453600787),(1899,151102985252886795056965713345359145844742),(1901,1139545961158820003),(1902,76473782444563979717288000),(1903,4501428942933745917978),(1904,71939794175205103886893088),(1906,1482905),(1907,71335183677961896250147016),(1908,100065826226228),(1909,972895729294418073),(1910,8449581680390435315910),(1912,626473224383339051011017179156),(1913,972888033719361672),(1914,116004785676358),(1915,120960776314963),(1917,55617339782617703767531593),(1918,8523472958),(1920,56631627382789),(1921,887268507200036900)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480437,get4 s2480437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41e1dd860911e9 0x338c39f86910202 0x185c3a887110dbe 0x41c64d41018a7a) (w 0x192c301415d8dbe 0x198c3338bdb07a2 0x164c2c38efd136a 0x41a14ec74f0b1e)) (q (w 0x57414e8af58782 0xa3c15e81010b26 0x14fc2a4803f1b7e 0x1d14143853d0c2e) (w 0x42c0e5839f1dfa 0x1fcc36f81068203 0x260c09e41078ea2 0xa7630484c707b2))) (q (q (w 0x1fce331866717b6 0x1d3c3f98af51799 0x161c2c9858f02ba 0x36fc14782bd020e) (w 0xfc77e839f0202 0x185c2a4810b0396 0x4063a282870a7a 0x326c45f8d371129)) (q (w 0x2bc4f084891126 0x72c74b85bf0b86 0x3aea083c8831dfa 0xa720aec549179a) (w 0x1d4430285930c96 0x5760ae87190bce 0x14f430b889314d2 0xaf415f8883020e)))) (q (q (q (w 0x4043a28353051e 0x301c1cf8efd007e 0x812080c10b0396 0x132431486e90482) (w 0x123c2098411082a 0x30b45e6827b0bde 0x41c2448982820f 0x1fd43e0874b0b86)) (q (w 0x32fc077813b0f1e 0x2f9c3d78115158e 0x372c2df858f06d2 0xdb41b5879d185a) (w 0x1b5a083c1cb1802 0xd145928285054a 0xa1e321872305c2 0x81414386290481))) (q (q (w 0x1a041ee84c90dd2 0x7ec1fd82970cfa 0x1f84331827b0bde 0x1f2c3fc8cbf0f86) (w 0x3bc08a87ad0f62 0x2a4051813d0276 0x41c6ae848b057e 0x170c2c7874b090e)) (q (w 0x372c6008c070b7e 0xdb41b48363185a 0x1d140e5803f06d6 0x24a2083c10b0202) (w 0xb841a2873f04f2 0x3bc03981158e46 0x1e6c3cc853d06c6 0x328a039c36d06d6))))) (q (q (q (q (w 0x1cc09e81150042 0x14f41b5836d06c6 0x72c60085490a9a 0x223c38683288043) (w 0x2540fc818910fe 0x834142858f01fe 0x2e1c10485c10276 0xbf403680a3013e)) (q (w 0xb8408a83450e7e 0xd8c0e5809d0e46 0x153429e802106d2 0x401f81070736) (w 0x40408581cb0e8a 0x4dc1968c108043 0x1574572406d8e1a 0xd2c1578d0880e7))) (q (q (w 0x27e115816318de 0x338c17082fd1d62 0x1d146f588910e46 0x1cca010c3530042) (w 0x19fc39941018d0a 0x42e1aa8878820f 0x2bc4f08a491291 0x2524577815c815f)) (q (w 0xaf414780af1492 0x36fc1cf8c0705c2 0xd5401f88fb1246 0x231a057c10b0396) (w 0xda41aa81159bd6 0x40108e9d015e 0x2be3a183990982 0x2bc0aec21515e5)))) (q (q (q (w 0x90601b83f083f7 0xb5a143c32d118d 0xa341cf429d8396 0xa414e43f18396) (w 0x3ac2a6817d1396 0x198c53b40298396 0x299c45588a317ae 0x20b42df85c30b1e)) (q (w 0xd141b581cb113e 0xda444d872305ce 0x3a54375417d86c6 0x30dc3c1800905ba) (w 0x130c76288af0432 0x3bc0be853d0a92 0x72c603889f01c2 0x55c014887d14c2))) (q (q (w 0x229439182e7068e 0x226c000885f105a 0xd54459836306d2 0xe64260821b015e) (w 0x9c2004c1fb0e86 0x26c16282ad0cc2 0x3bc44518983013a 0x3b144578219154e)) (q (w 0x13c012829d0a7a 0x29640048137027a 0xd140ab802910fa 0x226c39182e7068e) (w 0xd8c1b4836b06da 0xd5445980af042a 0x217c0e588a5105e 0xe64260821b0002)))))) (q (q (q (q (q (w 0x217c1f881fb0e86 0x86c00080af03f6 0x263a183990982 0x82014c1c70f39) (w 0x22b41aa894302ba 0xe643a184c10436 0x1c2c56a40098012 0x2be11588188043)) (q (w 0x55e22a872b16dd 0x180a0bec74b1931 0x129c5dd41fb9af2 0xab61128884853b) (w 0x184216ec67d1731 0x1dc432e869512e6 0x1056031815487e3 0x26a245c24504dd))) (q (q (w 0x130e3308a7b1a26 0x486090815f01b9 0x29ec261824904dd 0x28441fa415f8cc2) (w 0x60c2378dd08abb 0xd4c19345ef830e 0x1cf46ea86930ac6 0x158c193467f8e76)) (q (w 0x1a442b18e628e8b 0x1c8c39d873d1baa 0x1eb66e08eae8f33 0x1ebe38f8721064d) (w 0x1ec600c80111c25 0x19fe3918dc10cfd 0x2b2a014c1b90051 0x19c42ff41b98cfa)))) (q (q (q (w 0x1f2e3868aa48f87 0x1ca080c5550201 0x1ce38c871b0dc2 0x1f860df80eb026d) (w 0x30ba3f9cc5b0619 0x11bc6a947f585be 0x292634a8d969253 0x28aa127c70b049d)) (q (w 0x1c1c71e4a2b8e0e 0x299e3828e6c94b3 0x3842534c56f1c7d 0x1dac70d4a778e0e) (w 0x2a9e0338ef2954b 0x2f52563c5111921 0xbac0904ad5808a 0x2bbe32c8d268243))) (q (q (w 0x34f257ac7051721 0xcd472b4b6f8de6 0x24560058914970b 0x37825c8cdd917c9) (w 0x194c7274bd59a7e 0x2a2e3828a8a8ca7 0x30da5edc70b1c75 0x1dc43cc43c18782)) (q (w 0x301623e8ed68f33 0xb52039c71300e5 0x1c7470f42d59862 0x30be3b98c729823) (w 0x2f525c2c7071709 0x1c2c3294bd585ce 0x98632582608ca7 0x14aa057c9db015d))))) (q (q (q (q (w 0x296c186452b8952 0x27220cbc197032a 0x10ba4e4c67d042a 0x6c601442f9ca6) (w 0x36c29c4c038022 0x30de6328ade8a73 0x17fa528c32d14a1 0x822ffc6790422)) (q (w 0x9341944c65865a 0x47c43c4ca38e16 0x10c3164ca7927a 0x8ac1564045808a) (w 0x1924322890a855b 0x1a402e8d409973 0x343634c886c9a13 0xf0a689c6991b39))) (q (q (w 0x1dc46104d1b8072 0x349e32f8c569a47 0x42461b8b4b0621 0x34a625684e69697) (w 0x1372661ccc315bd 0x4246614d379252 0x34f63968e249987 0x18426a0c72d0e01)) (q (w 0x1fc42484d4f8d2e 0x1cac5b144918f36 0x1a2c34187ee96c7 0x35be34b86189aa7) (w 0x26864d082ef0789 0x26826bcc6750695 0x34409b49a19db6 0x161c74040d181be)))) (q (q (q (w 0x36662c78c8e9b2f 0x34b63918d2d0b7d 0xc3411d823915c5 0x244374d9d8616) (w 0x36ce3a183990002 0x219a510c7711441 0x3a726e8c0130016 0x1a443a24ddb85e2)) (q (w 0x1cec6ea873d0e8b 0x36cc3cc810a9bc3 0x1cf468687408217 0x30d62a28c348f33) (w 0x34360858ee51d39 0x1eb26f9c563168d 0x42c1a687711dca 0x1b5a686cdb31a1a))) (q (q (w 0x35ba6d9c49b0cc2 0x25e43a64d6f87c2 0x1c842b18d2292f3 0x380e32d8c729a47) (w 0x9025f5cbeb1dcd 0x1dc433f424188de 0x38461168af28cff 0x3a7233fc67f0011)) (q (w 0x1eb233fc67f1c22 0x3a741a680090ee2 0x35e63958d788f5b 0x243c32b8d851299) (w 0xd2c33b8db30dae 0x33fc5dc84a1016e 0x2d3c36b4e1380f6 0xbe4463826906d2))))))) (q (q (q (q (q (q (w 0x75c3888a7b1bd6 0x125c03b81831432 0x21641708e130aea 0x8944428017042a) (w 0x1a725a7c00915e6 0x2522709cd7908ea 0x1eb41708e13169e 0x110a5a7c3550cfe)) (q (w 0x31442cc84a907ae 0x1cc56984cb099e 0x243a221c0090b6a 0xa3c1468db304c2) (w 0xa843a745998576 0xc4462d80290dc6 0x16641cf8131061a 0x14f40c586630886))) (q (q (w 0x2c940c1809b050a 0xd2c50c8369055e 0xbfc67f8287068e 0x7c01a807500f2) (w 0x247098b4f001e 0x23ec49187ad05c2 0x216433f894910ae 0x79c768444386aa)) (q (w 0x110c0c381810aea 0xb84004835510b2 0x89417e41818f5a 0xab4579444385c2) (w 0x1eb40c0816306aa 0x1dc46e04181948e 0x37822ccc1810012 0x60439185990ee2)))) (q (q (q (w 0x90c10941818012 0x6061a981808b33 0x1cf46ea8dc10e89 0x19fe3b887230e76) (w 0x248a3a2c3c10c0d 0x21fa3d6cbf50e26 0x161c5ce4b4f865a 0x1c5c2a2852a98a3)) (q (w 0x19de33b820c8a57 0x12fc59282110e01 0x36a4637875b068a 0x21244da44bf8e52) (w 0x2aac515484991de 0x26de29b89b691df 0x2942555c1cb1801 0x328448b4125824a))) (q (q (w 0x21226d9c47914a3 0x6446044849922e 0x36ce23d8db29813 0x1a446f0c5631c55) (w 0x24f46ea873b19ce 0x384e394876b147e 0x1cec5a886911c55 0x1d941708ce71baa)) (q (w 0x386e394893d1156 0x39d470fc2ad05f9 0xd1433a8de09c4f 0x1d9c6ea873b0e7a) (w 0x2f0a6f0c2e1127a 0x250a5b8c73b16e2 0x300a719c8970aea 0x1d9c6e04e3b8032))))) (q (q (q (q (w 0x38fe14383229c7b 0x2f8271dc4571c75 0x375439d867516a2 0x19d6379834519ce) (w 0x392e08487e10cfd 0x25c2d68b250ebd 0x222c1a28b8702c2 0x393e39e856b0e76)) (q (w 0x395e39184c10b05 0x15ac736c66f1c75 0x1d6c39e8dd50e76 0x3754736873a9d03) (w 0x2dfe3ad873d16fe 0x39b634c857f1419 0xd541b182e11c4d 0x3a261aa88b31c4f))) (q (q (w 0x170c2ce80a91755 0x384a4d1cbf11346 0x4f25d5c35506c6 0x6041b283671346) (w 0x3ac1aa892310ae 0x1b446349a38a9a 0xb845d589431346 0xd8c744889701d6)) (q (w 0xd5449e88b3073a 0x231c3838e3e80db 0x1f8407f810905c2 0xd541b18e27112e) (w 0x1b603683551166 0x268e3918a411bc1 0x1c8c17087651d01 0x386a5d5c36300da)))) (q (q (q (w 0xd8c1aa8bab0e0a 0x1c8c3b285829757 0x268c5d584c106c6 0xb84036836306aa) (w 0x339c6cb875c8b07 0x1c141ce89a38eca 0x1c8c4558a41115a 0x160e2c1836300da)) (q (w 0x1c8c1b187651c9d 0x1b42c18e3d09be 0x395c72586749483 0xd8c3b28b7f0e0e) (w 0x1b42c18a410e46 0x39b45b8458385c2 0x160c3918da90eca 0x268a33ac36300da))) (q (q (w 0x19d471e88ad0de6 0xd8c1ce806d0e46 0xd342c18eaf0b06 0x11e423d8ca080db) (w 0x19d634c83268b07 0x268e508869b1429 0xbf2508c34d1169 0x29061708c6f1a5e)) (q (w 0x29045b8c3531131 0xd544a7872306c6 0x604508806d0302 0x3ac569406d80da) (w 0x38ec2ba8c1a9483 0x176a5bfc7590d5e 0x25b25d5cc170a32 0xcb469f4c178cc2)))))) (q (q (q (q (q (w 0x15944be4c1b85be 0x6e449c497d96fe 0x259c4b1897c8373 0xb843ac875d0d6e) (w 0x1446ce497d8e52 0x16947164b7f80a6 0x2e2269fc76b0936 0x19ac1024b898ed6)) (q (w 0x2f226cbc5ed0c56 0x1a447144de18d22 0x34ac00787c29c27 0x2dfc09e460d8c1a) (w 0x273425c8b4696ff 0x243c5c485070cc2 0x1b43f080ff16fe 0x248c2d280eb037e))) (q (q (w 0xc1c3f04b7f91f6 0x386e37386490c56 0x2d1c21b860d184d 0x141c33080670dba) (w 0xb4470d890f1712 0xe442608a7b16fe 0x38744a68cd10d3e 0x28fc42c89670942)) (q (w 0x1984543460d8e52 0x29be24f8a6e947f 0x34724cfc0eb133d 0x305a543c09b12ce) (w 0xe440964b7f8eae 0x305e0b18c6f01ba 0x25f4668c35510b1 0x2eb44b34d1d8b4a)))) (q (q (q (w 0x12fc1c78cd112c6 0x258e68e82e10982 0x19c46bc85390e01 0x1b646688a7a8a73) (w 0x1abc2d485c70a72 0x15d42b28e3b1872 0x259c5bf897c8a73 0x347417084bf19a2)) (q (w 0x347429c89630a32 0x1dac17084c1025e 0x14e61aa82ac897f 0x1c1438382fd182e) (w 0xb8409784bf0de2 0x61c05a8182897f 0x19c459782848ce3 0x31bc1a5838f12ce))) (q (q (w 0xbf4112853902c6 0x12fc66882e10982 0x159422b44bf9d3a 0xa3c30249638aea) (w 0x131c3a2497d851a 0x24f2597c5490a7e 0x1dac44b81090c1a 0x225c3f084bf06aa)) (q (w 0x183625f8355118e 0x6fc30688251285 0x12fc1aa889701d6 0x22cc19688ee8c1b) (w 0x225c0df80eb0c1a 0xe6425f8d0506aa 0x1c0c40f44bf8e52 0x2f2471d80191732))))) (q (q (q (q (w 0x15ac39d867d0d22 0x89467387651cda 0x1c8c17e82150456 0x2f0a306c2e1097e) (w 0x15ac39d8691069a 0x1c8c67387651cda 0xb5a306c60d097e 0x9402b47e198d2)) (q (w 0x12fc1a9867e91df 0x22545b0888696ff 0x170c5cc89e1090e 0x339c39d853d182a) (w 0xa3414788910eca 0x1b41cf82bb06a6 0x2dfc30684bf0e46 0x2dfe1a98ece80db))) (q (q (w 0x1b40df867f17c5 0x34ba036c4bf0c1a 0xe6467182fd013e 0xd544a78a3705c2) (w 0x2dc46f5806d0302 0x1b4508818100da 0x140462a406d8302 0x1a1c10f8d24813f)) (q (w 0x12fe142834a8303 0x15a306c71d1c1d 0x1bc426d44118822 0x2846113826e8cff) (w 0x353a5d6c24d1c8d 0x14045d04be39c4a 0x2e2e1758b8a9743 0x365260bc6f90ec5)))) (q (q (q (w 0x14c0584c558ad2 0x31be34b86dc98d3 0x2bd24eec06d13b9 0x68c20284a11cce) (w 0x35fc5d08b890bae 0x1c14706809f1872 0x14042d284b3139a 0x1c1433c8700813f)) (q (w 0xe441c7812d050a 0x58c73a88f70696 0x2bcc1128539096e 0xd4c39482e1112e) (w 0x277409783551d3a 0x11f46de86aa91ef 0x6460c88198939b 0x66616f832b0641))) (q (q (w 0xcae1fc86490c59 0x27760f68e710001 0x325a57ac7270a75 0x14b426d4ba18e4a) (w 0x207c3228812992f 0xb7c1968d829a0b 0x349638e873e9a3b 0x4926a7c0491c11)) (q (w 0x2cbc5b5412585be 0x192c56080e701f2 0x10444ae4b6b87a2 0x4ec01180fd095e) (w 0xd441ba8109026e 0x170c1ab806d0b3a 0x201c3c587a90f2a 0x300401f87a10fa6)))))))) (q (q (q (q (q (q (q (w 0xfe0e585bf033a 0x3f406780cd0dd5 0x33609b813b0046 0x33e383865714e5) (w 0x139c272810f15a9 0x112422a869c86eb 0x1e562808c9c8823 0x381a0bec17d09d5)) (q (w 0x1f4e32b87a98e06 0xd12403c64b119d 0x3ac6414a738506 0xc845908b449aff) (w 0x58c2f74d958e0e 0x39222f7c4b709b6 0x1dcc5114dbd8b42 0x38262b38e829c0f))) (q (q (w 0x1c02707c58f09d5 0x127c36d4e1b8e56 0x41e38a81069c3b 0x2e7269ec72b1a79) (w 0x86c4704e278b1e 0x2ece0778bb28437 0x100a714c0f112f5 0x3a464144ef89de)) (q (w 0x14c0e4813a9907 0x38f62ac87329c5b 0x641e183c709a9 0x38fe22b801b0022) (w 0x16d4557856f1b41 0x2a3411383c49c8f 0x349e693865f1ca2 0x20dc417835110b1)))) (q (q (q (w 0x314e3928c529c93 0x388e1f383df1c45 0x27b2725c7691b41 0x393e1db83af03d6) (w 0x395e25d811909f5 0x2dbe32b8b6f0041 0xfd202dc22f00b5 0xfa2733c03708de)) (q (w 0x16ac00043e98cbe 0x39b625c84f51502 0x2e82656ccad0c09 0x32dc5c64e818e06) (w 0x1dc45c84cb78c16 0x1a3c34b80109d07 0x3a361ad894c9d13 0x3c0a119c4b70465))) (q (q (w 0x310427f4e938cfa 0xec41c089de9883 0xa941424e95876e 0x2b6e2a68ada854b) (w 0x26944ed8da5103d 0x3a5e382875a903f 0x1df42ce836f1865 0xf743eb87a30f36)) (q (w 0x2a4082802708b6 0x2b942df8adb0826 0x4f409b89cb17e2 0x366a1eec54d01d6) (w 0x158c71084138e3e 0x1a6471047a38ae6 0x1cf43a087210e3e 0x38823d1c7750f46))))) (q (q (q (q (w 0x262c5c447d78d22 0x1bbc6da498b9a7e 0x4140db813695b7 0x2b9633e8b8c836f) (w 0x2e2624d850d1dd9 0x7d24c8c2e11321 0x207a0fac08f012a 0x8b430c481f866e)) (q (w 0x30ce32d8a528c33 0x34fe40f835511b9 0x24c40368ee510ed 0x23726dac81f11ba) (w 0x374a710c81f06a6 0x112462a8167006a 0x247457987d71d37 0x25346da8e21112a))) (q (q (w 0x12dc6a24e219a7e 0x24745798e21145a 0x36d469f894d10aa 0x15f41a988949c43) (w 0x207c46e8db51c42 0x22c240fcd3f129a 0x1cea69fc81f069a 0x1f5e2b5857f0fae)) (q (w 0x36d6259850509ad 0x388640f835b1161 0x1a54750c773089d 0x2374710894d1d4b) (w 0x9145084ea79a7e 0x34ce02e8d329423 0x2e124a3cea7128d 0x1c1c5368e711a3e)))) (q (q (q (w 0xcc4165876d174a 0x1b6c68b8a6e94db 0x2e9624f808f0cc2 0x1dcc4a6ce211299) (w 0x225268bcd3f11ba 0x22c466b889586b2 0x215469f88dd103e 0x1c8c3eb8da099af)) (q (w 0x207c4588d171d1a 0xcf42da8cd703ea 0x22520facd3f11ba 0x1f5e40f88b11bb2) (w 0x3a3266bc33d1c9d 0x1f5e40f88b10fae 0x3c45b5829319e9 0x335c43b87d71262))) (q (q (w 0x192c165891f10a6 0x34fc46e8d17128e 0xa4e40f88b110aa 0xecc4508ba513d9) (w 0xa4c4868b4103ea 0x34fc46e8d170596 0x207c458889510aa 0xa4e16789ec83eb)) (q (w 0x1f5e034833d04ed 0x394240fc1671ba5 0x50c4f248538a22 0x273c5f541439ce2) (w 0x177243bc69512e6 0x36f435b86c312de 0xec244ac5630b42 0xa4e19e8e4f0526)))))) (q (q (q (q (q (w 0x250469f87a311b9 0x35a0fac94d03ea 0x1e0c3d980df0206 0xf41b987d10f9e) (w 0x203c52c88331076 0x12c00a800b0026 0xcd441340d78092 0x2e1c14247a396f6)) (q (w 0x24c00a8971068a 0x1b44e08e490f67 0x20e404580930122 0x1f3e00a80130016) (w 0x20bc3e7834f1031 0x54009800b1072 0x2dec37682e7065a 0x20cc5bd83310f46))) (q (q (w 0x1f3e0368d0c8f47 0x5400580131056 0x20e417c8ed29163 0xc4c00a80130016) (w 0x20cc17387a306ee 0x1cbc60d8e488627 0x124025832906ee 0xcd46f347a385ce)) (q (w 0x3a0a46ec0490096 0x20e446e8dd100da 0x124025832906ee 0x54009800b05ce) (w 0x1812486c7a310b2 0x362c69f8645051a 0x1b3442886df073e 0x747628a2f0396)))) (q (q (q (w 0x216c4258363121a 0x1cfc360867d14b2 0x27046ec87230afa 0x20e446e8dd100da) (w 0x124025832906ee 0x54009800b05ce 0x216404580930122 0x306c41747a38f46)) (q (w 0x20e43d18819069e 0x2c173832906ee 0x12402580150026 0x16bc22a84be8f47) (w 0x12cc28084ff14c2 0x374403689c1134e 0x22c026872311ba 0xddc41c80930122))) (q (q (w 0x4c00582e70652 0x1240258a59002a 0x12cc62044bf8f46 0x318c6e8806d1382) (w 0x1e8c25f88591c92 0xca41b183771072 0xb9c52c885b0626 0x5400580490026)) (q (w 0x244045804d0096 0x115a189c8330126 0xb7439d4329896a 0x1e8e3488456897f) (w 0x186632186950c31 0x2162419c33b1a9d 0x20e246ec8371c96 0x5340f0890d869a))))) (q (q (q (q (w 0x5400580490026 0x20620a6c82f008e 0x4c0a6891f86b2 0x20cc41780150016) (w 0x2e740848ac8829b 0x24c63b4873c9067 0x12437886f71616 0x139a4a0c091009a)) (q (w 0x4dc4e085b71dee 0x24404581091066 0x20ce29e83130126 0x21424a3c36311f9) (w 0x187c33e86950c06 0x216418586df123a 0x2c7452d87510ea6 0x7d442d8a61128e))) (q (q (w 0x327438487050796 0x13dc2c38313134e 0x1cf230fc04d0092 0x383437689478ee6) (w 0x152c41b88591282 0x7430f882b00da 0x14f400a800b0026 0x25063b6875c8c3f)) (q (w 0x1294273858f101e 0x4c2a589c109ae 0x24404580150016 0x36824a6c53d0126) (w 0x253442c896f8ee6 0x540058013003a 0x16b41b1884b0a7a 0x42404581f90122)))) (q (q (q (w 0x374430f80911096 0x25ce1898015029a 0x1abc0c4846f08ad 0x13741b4880f0ec6) (w 0x253440c89c11072 0x22c42c85530a96 0x16b44b983630126 0x187c42581090122)) (q (w 0xc4c0a68dd10a7a 0x540058013003a 0x3a4445882e929b 0x2c009881902de) (w 0x1ea564c091002a 0x62439f847588ea 0x22c4b9894d1592 0x187c42588330a7a))) (q (q (w 0x4c00e814d1ba2 0x25361b180150016 0x163c39e8769101d 0x152c5ce883710b2) (w 0x274c3b4c82b00da 0x187c425853d129a 0x740a68dd10626 0x253600a800b0026)) (q (w 0x20ac2a5872310b1 0x540058013175e 0x152c46e49738a7a 0x2c009801d00da) (w 0x3f246ec53d002a 0x1e1c3d588dd02f2 0x16dc407813b0046 0x36646eb82d905b6))))))) (q (q (q (q (q (q (w 0x20ec01e8adf191e 0x7442583130212 0x16de00a800b0026 0x253437884d70ed1) (w 0x212c41989730b6e 0x4c00e853d0c3e 0x540a68dd10016 0x1db440745b78626)) (q (w 0x2c0098b9d0b1e 0x1b441b8313002a 0x1ccc3c68d528c3f 0x210c01e86e305b2) (w 0x27fa3b4c3131076 0x1da45da88338de6 0x3bc49888590c3e 0x1b441b858901c2))) (q (q (w 0x203c56980f1105e 0x4c1898b9d0b1e 0x250230fc0150016 0x1da418683631066) (w 0x20dc07080ef0626 0x203c078882f00da 0x1da600a800b0026 0x293c2bf856b0f45)) (q (w 0x203c30f876910b2 0x20dc2c3858f0b12 0x1b45698b9d1032 0x2c009801d1afe) (w 0x374418981090b6e 0x27fa30fc015029a 0x193c428476985c2 0x362c2058b7311bb)))) (q (q (q (w 0x189c42a8c0515aa 0x1b842568c4d0d3e 0x261c2dd84e70392 0xf42c78e0f06e2) (w 0xb4c187829f1076 0x12b61898dd70212 0x19042d6852d144d 0x244026804b0ec6)) (q (w 0x270426f86b30e06 0x22c04980910c3e 0x203c1898dd706c6 0x20dc3b4882f095a) (w 0x740a68dd10b6e 0x250600a800b0026 0x21444a6c0ed18e1 0x162442080d715ae))) (q (q (w 0x257427383f90b22 0x375c14f804d008e 0x424169830f0472 0x8c3c140d78626) (w 0x7243e881370276 0x210c01e8a7106e6 0x6ec2df43739076 0x35c2578373033a)) (q (w 0x25040fa82391906 0x375c187829f095a 0x20dc3b4882f05a6 0x16dc0058013003a) (w 0x5346e883130212 0x24430f89c1002a 0x339a06bc08b0126 0x206401f88590afa))))) (q (q (q (q (w 0x203c6eb8c8306ca 0xc4c00a800b0026 0x23a43d98ac8895b 0xd94170803f10b2) (w 0x1e7201fc31306c6 0xc443f9839f0536 0x2a4256882f007e 0x16fc2e180230b12)) (q (w 0x25644c381370276 0x187c4e080d70396 0x20ec421803d0212 0x7404980910116) (w 0x5346e8800b0026 0xfe2db8313002a 0x29842d7852d0305 0x13ec37f89fe81af))) (q (q (w 0x6d404880d70e0a 0x70440c81cb106e 0x12427b85870b7e 0x5346e885b7009a) (w 0x2c0098015003a 0x20ac2528dcc8537 0x12400989a709f6 0xd9602680150016)) (q (w 0x20bc1b2870501ad 0x6d40e088190536 0x212c27b85870b7e 0x2440268049007e) (w 0x37440058013003a 0xfe2db8015029a 0x115a14dc1cb14e1 0x2e744e0872d11e6)))) (q (q (q (w 0x24c048808b0b1e 0x13ec425872b0626 0x13437b80490dda 0xd94394880e86cb) (w 0x740a68dd1007e 0xfe00a800b0026 0x7d40a6c627061d 0x1a7c27384290dd2)) (q (w 0x216c626858f1c1e 0x1bd437687110e52 0xd9618981090096 0x1a7c42a86591b15) (w 0x1b841878c4d0c4e 0x163c70784e70dd2 0x325a214c3130212 0x1d8c6c585ad0856))) (q (q (w 0x10ae35987030122 0x12b61b1803f10aa 0x16de5cc802f0c05 0x2f1a30fc1c9193d) (w 0xf460481910046 0x31ec41b41919076 0x181c0e5882f10a2 0x9c09b897b0fa3)) (q (w 0x961898023004a 0x3b4015802d0fa1 0x1e1401281390276 0x188411c861f0322) (w 0x102426f84eb095a 0xfc1b28429101e 0x540058013003a 0xa7c25786e5094a)))))) (q (q (q (q (q (w 0x1ba456f8109061e 0xf414d41918626 0x15a14dc843053e 0xa6c09b813b0046) (w 0x210c01e879b0f22 0x10ac01f44ad853e 0x180c2308bf68857 0xf2c1f2885114c6)) (q (w 0x210c01e8c9909b6 0x1f4629e86e5094a 0x1f4468283e509b5 0x14f421581f50472) (w 0x4ec01180a90b86 0x138425681c9026e 0xc3c1b181910b22 0x137c25286e915be))) (q (q (w 0x10a440784090212 0x4c00e803f06ca 0x64618980150016 0x37d430c88f71071) (w 0xf9418782d3105e 0x2c0098d050c42 0xc4c180804b002a 0x1b344fc442b8c36)) (q (w 0x1d7c11686ef1366 0xb4c34f882f0ec6 0x203c189830f1332 0xd8c00a800b0026) (w 0x125419444ad87ca 0x14f46c884db0d1e 0x10c40e480a90b86 0x1894012865f1306)))) (q (q (q (w 0x210c1f284ad053e 0xd94204804d008e 0x10ac27385910b0e 0x10a4407819112ba) (w 0x145c0058013003a 0x42401f84df0a36 0xca600a8dd10626 0x19fc3ae86cb0ec5)) (q (w 0x12b602680470862 0x19f43988d2510b1 0x198425683cb0c06 0x72405485c30a7a) (w 0xa7c18189830dd6 0xd8c20483131086 0x5e406644ad8bca 0x2a43d581370b86))) (q (q (w 0x1e143c383730052 0xb6416d8c5b0546 0xc3c4cc86e305a6 0x21442f28025095a) (w 0x210c01e842b0652 0x10a440784c11076 0x16442c3895d06ca 0x146c28b819109ce)) (q (w 0x3744084803f09be 0x2c009801d0626 0x1acc3b14029802a 0xd8c01488550e06) (w 0x161c1b28429101e 0x146c28b819109ce 0x3744084803f09be 0x2c009801d0626))))) (q (q (q (q (w 0x19647224029802a 0x134025823b10aa 0x1f8c11f41798626 0x24c442c432987fa) (w 0x33441b853d0aa6 0x29c05487ab0b86 0x943c287870392 0xb6c0bc83290856)) (q (w 0xc4437186e705b2 0xf40148adf1bae 0x203c26084091076 0x16444ae83650852) (w 0x146c28b819109ce 0x3744084803f09be 0x2c009801d0626 0x1da44174025802a))) (q (q (w 0x29e1898dd70053 0xa618982d30051 0x29c014829b061d 0x7242c883130212) (w 0x9409d81cb106e 0x145c084819109ce 0xfc26f851b0852 0x4c189801d1ba2)) (q (w 0x354a012c0150016 0x29c40ac8b8d17f2 0x1e3c0e081cb1076 0xf414f87a10f6a) (w 0x372c0dd88430392 0x23bc4bd40298a96 0x1eec1898b1b0272 0xf43cd87910f42)))) (q (q (q (w 0x20ac01483611086 0x212c01f84090a06 0x1f340e081cb004a 0xf40dd829f0f42) (w 0x4c00e8dd10392 0xa642180150016 0x72c053c769106d 0x540c8c01d02f3)) (q (w 0x29c214dc00b0026 0xd86421803d0e86 0x1ecc1b2c35b10b1 0x13fa1b9c6f30dda) (w 0x20bc1b0837301ae 0xa428e84b30536 0xc341878363053e 0xfc048804d0092))) (q (q (w 0x6d4012884b0626 0x20640e581bb0392 0x5400e8dd10382 0x35a014c00b0026) (w 0xd9206bc09106c2 0x35c1b7880f1822 0x5441b800b0026 0x195c42a40d78626)) (q (w 0x19744288c711b3a 0xa6e189883b1086 0xa6c14fc2cb04e1 0x6d4025804701ae) (w 0x72c41b81bb0392 0x4c00e81c11032 0x4c44bd82150016 0xc4c00a8dd10052))))))))) (q (q (q (q (q (q (q (q (w 0x106c2dc893a81af 0x27c46ce802f083e 0x724189883b1086 0xa6c1b183728537) (w 0x1c140fa885b0c92 0x210406b84ff0e12 0x13402484b30a06 0x2064012884b007e)) (q (w 0x2c009801d0382 0xa4098897b026a 0x35e18980151ba2 0x12c0238661053d) (w 0x85406b851d026b 0x20dc189803f12f6 0x2c009801d0396 0x546e880290262))) (q (q (w 0xcdc1658a328053 0x35e41b804b008e 0x15ec0c4846f1611 0x2c00981908263) (w 0xa441780151ba2 0x2c2463d83f28053 0x212c01f85030016 0x21420c8c449004a)) (q (w 0xa7e325829b845a 0xd4c03d81851031 0x5400580130a72 0x7e457984490116) (w 0x24404581911072 0x64600a800b0026 0x13fc1ab8d6b106d 0x159c296881910b2)))) (q (q (q (w 0x11540c88569153a 0x4c048804d0092 0x212c25980150016 0x20cc27f4191804a) (w 0x12429e85bf0b0e 0x9442584b3009a 0x540058013003a 0x1a1c39f885886c3)) (q (w 0x8b44288b990cfa 0x854376870903ea 0x8544e2829a86e7 0x190450388508537) (w 0xa6c42a86b31656 0x13fc2d78b090796 0x12410a829f06e6 0x12cc048804d0096))) (q (q (w 0x212c01f85031082 0x2c1c1b0c361004a 0xbf2214c1910052 0x15f440c442b8de6) (w 0x2c41c853906a6 0x1ea256c0150026 0x20640c48b0908de 0x16bc67388591966)) (q (w 0x12b41b984ff0b0e 0x4c00e804d0092 0x12cc00a8dd10016 0x94425803f0a06) (w 0x1ee048808b03f2 0x6460c8842915e6 0x6460c88365105d 0x349439f86ed1ce5))))) (q (q (q (q (w 0xd96048804d0092 0x1c1447e8773072d 0x161c38f84ff0e76 0x15e42df816f08ae) (w 0xd9429e85670afa 0x24c048804d0092 0x2c009801d0602 0x212c2598313002a)) (q (w 0xfcc548416f804a 0x1a4434c869508ae 0xa4005819102de 0x94425803f0a06) (w 0x20ac03680a68053 0x2c0098dd10052 0x392c407416f802a 0x64600a800b0026))) (q (q (w 0x1b441b82150269 0x20bc18980f112f6 0xa4415851d02de 0x374401f800b0026) (w 0x1b406b4029802a 0x374401f84c10a3a 0xc4c01482d3105e 0x1a8c3a740d7802a)) (q (w 0x12243c28c0d12ee 0x3f40e085c3091a 0x4c62d87870f56 0x210c01e80150016) (w 0xb6416986e31076 0x2bca09ac31305b6 0xbf20b7c02d0536 0x14f458483cb0536)))) (q (q (q (w 0xb446e8816f026a 0xc4c01482d3105e 0x4c00e85930b16 0x1c240fa80150016) (w 0x161c02484b309fe 0x27042818841009a 0x22c049809101ae 0x4d6012884b007e)) (q (w 0x14c3a786a70f09 0x4dc09e830500a2 0x1b8c00a800b0026 0x5e418982db05b2) (w 0x210438481f5026a 0x2704259850309fe 0x1242c3859301ae 0x2c009801d009a))) (q (q (w 0x212c00a8dd1007e 0xa4169882f004a 0x24404580930626 0x133428189c081af) (w 0x4e402880271082 0x9e04980910116 0x210414f829b0f49 0xb44e0850315e6)) (q (w 0x1e1401380ef0046 0x1d441b883050c3e 0x4c00e80d71b56 0x546e8803f0016) (w 0x1ba437180251096 0xb4c41782db05b2 0x22c04983130052 0x181c42840238122)))))) (q (q (q (q (q (w 0x215457985f3053e 0x9e015802d02de 0x216406bc53d19cd 0x3f40e089950b7e) (w 0x161c01387870f56 0x130425984ff0e02 0xf402488410a3a 0xfc00e804d1076)) (q (w 0xb6437382d11ba2 0x1c14169882f05b6 0x203c39480251096 0x5400580130046) (w 0xa12013c3130052 0x24c380803d8cf2 0x1d8a07ec2d1002a 0xdf407e84ed164a))) (q (q (w 0x20ac03688371322 0x374401f80270a06 0x212c38282d3105e 0x8c4078729004a) (w 0xa400a800b0026 0x64442c40278626 0x132c57388370a7a 0x30444db40fd80da)) (q (w 0x35c2df413591fe 0x4c09a88390396 0x35e2c380150016 0x13fc57985ab00f5) (w 0x203c38280490966 0x270402680251096 0x1ba4011802701fa 0x2c009801d1ba2)))) (q (q (q (w 0xa4169882f002a 0x24404580930626 0x6d4098845680f7 0x1ec4c883610cf2) (w 0x2164659881915e6 0x1c042c385ab01ae 0x2704259850309fe 0x1c14394802701fa)) (q (w 0xb4c4178023101e 0x212c01482d10dd2 0x1340248dd1004a 0xc4c04980910116) (w 0x540058013003a 0x8e772801d807e 0x20bc012c3390295 0x9e0f080470092))) (q (q (w 0x78402380490295 0x206400e833d003a 0xa60058013002a 0x741a68ee5105d) (w 0x5400580131072 0xcec0a5401d8052 0x8c1ac882e8053 0x1dd46d0401d803a)) (q (w 0x267c26588590a7a 0x8e253801d01d6 0x7bc02380490049 0x8e0118827003a) (w 0x10c2012c6ad0c75 0xfe02680470936 0x2104660802510a9 0xc4c026804b007e))))) (q (q (q (q (w 0xf4446e8854804b 0x210201fc3131982 0xf2c012803f0cc2 0x374429e8963159a) (w 0x2c0098819004e 0x741788023002a 0x13045d5801c804b 0x37445ce858709be)) (q (w 0x7a43bb8313002a 0x20641788027004a 0x2c00980150046 0x78c0144023803a) (w 0x11c02483571032 0x20e40368827003a 0x54009800b0046 0x37542b187a2804b))) (q (q (w 0x1c8c3b3873b0e7a 0x4c005801d101e 0x22c40128859002a 0x2c00980231072) (w 0x216a011c4c1002a 0x142427b85a51162 0x212c053806d104e 0x13402484c10046)) (q (w 0xa141a24023803a 0x1d9c1cb87b302ae 0x4c2b787231b42 0xc040498091002a) (w 0xb8466883990626 0x24401189c1014e 0x8e00e808b0126 0x15dc3a084750311)))) (q (q (q (w 0x7a4045800b10b2 0x20bc00e835b106e 0x7441b87770046 0x540058013123e) (w 0x8c7698023105e 0x4e1658b6c8017 0x3c400ac21f12f5 0x8e30d870e803b)) (q (w 0x1012012c64f03e9 0x186c35e40278c36 0xfe30d84068053 0x7d2023c5f303e9) (w 0x18cc0fa40498bf2 0x13635981f48097 0x7d203dc63703e9 0x18e40fa408b8c7a))) (q (q (w 0x24e31d81f48123 0x20f2053c61b04a1 0x19540fa40d78c36 0x4c632881f481fb) (w 0x7d209ac70b03e9 0x1c240fa41578cae 0x5e638181f482df 0x7d20c8c24d03e9)) (q (w 0x1ab40fa424d8bf6 0xa6e35a81f484a3 0x7d214fc40103e9 0x18d40fa4247848e) (w 0x92e12581f48627 0x7d21b0ca0503e9 0x2a3c0fa43659546 0x100653e81f486e7))))))) (q (q (q (q (q (q (w 0x7d2202cb1303e9 0x2d840fa44079622 0x115e35c81f48853 0x7d2237cc2b03e9) (w 0x31240fa447597de 0x138659581f4895b 0x7d22f9c7e703e9 0x33940fa45f9999e)) (q (w 0x186667481f48bf7 0x7d2310cabd03e9 0x337c0fa462599b6 0x18d650a81f48c67) (w 0x7d21a4c34903e9 0x2edc0fa4637973e 0x18ee64081f48c73 0x7d231ec63f03e9))) (q (q (w 0x2a640fa463f949a 0x193e55081f48c83 0x7d2328caef03e9 0x93c0fa46538ca6) (w 0x195654581f4849f 0x7d232bce1903e9 0x2f6c0fa46599c2e 0x1a8e55281f48cff)) (q (w 0x7d2356ce7b03e9 0x39dc0fa46b392be 0x1ae673581f48d6b 0x7d235ec99703e9) (w 0x283c0fa46cb9d0e 0x1bb645f81f48d9b 0x7d2235c46b03e9 0x840fa47039aea)))) (q (q (q (w 0x1c2663281f48043 0x7d2385c61b0f85 0x328c0fa470f9ac2 0x1e165a581f48e63) (w 0x7d23d0ca8303e9 0x268c0fa47a39342 0x1eae5d681f48f4b 0x7d23d4c7a903e9)) (q (w 0x1f4c0fa47b39742 0x33e06781f48f77 0x7d23e1cb6f03e9 0x33ac0fa47cd9d02) (w 0x17fe30d85fe83eb 0x186e35b83850ebd 0x22a3e8ccc509f5 0x1f4e0ab81350322))) (q (q (w 0x1f8e330849f1991 0x16d42878a691c7d 0x209e1aa88848fcf 0x20ac22983531bd9) (w 0x20aa417c00b00da 0x20bc005806d119a 0x1f9c6864827904e 0x4223845108a6)) (q (w 0xe6441388670e86 0x38e446647e78016 0x1cbc1a7800b08a6 0x20bc7728822905f) (w 0x13d2417c82710ce 0x13f42df48338a06 0x211c45b44fd8b26 0x1e562b78794906f))))) (q (q (q (q (w 0x26a41dc00b13bd 0x2c4f6409b8016 0x21060058a18907b 0x2282241c00b0905) (w 0x2c50f48438016 0x214600589669097 0x30242ac00b1689 0x2c5a440c18016)) (q (w 0x216e0058ba690b3 0xf1a223c00b088d 0x2c22943c78016 0x228600589f288a7) (w 0xf22228c00b08a1 0x2c1e143c98016 0x22c600588e48787 0x2bc245fc00b15f1))) (q (q (w 0x2c53d48cd8016 0x23960058c5c91bb 0x31822f9c00b0be5 0x2c6b448ef8016) (w 0x23fe0058d4491e7 0x2d0248fc00b1529 0x2c32949318016 0x195600586548ca7)) (q (w 0x3982359c00b0d65 0x2c738493b8016 0x25760058d469283 0x57a032c00b00c9) (w 0x2c261415f8016 0x257e0058c028987 0x393a4b1c00b150d 0x2c68d49678016)))) (q (q (q (w 0x26460058d9492e7 0x388a4cbc00b1cbd 0x2c4ee49998016 0x262e005898a933f) (w 0x50a4d0c00b14d9 0x2c44a41438016 0xa4e0058292912b 0x1c02005c00b1d29)) (q (w 0x139a4d1c4b302de 0x1d8212dc10904b6 0x9f42cc49a78592 0x14c57b459985da) (w 0x13b62768e7c9367 0x2aba4dbc3350041 0x2649689430012 0x20ec4e0c11b063d))) (q (q (w 0x23621d3c33d074e 0x264a180090ee6 0x113a199c3330015 0xe0c4d049dd8cfa) (w 0x259e16589669343 0x21641da49df867a 0xebc1bf894093db 0xcce19e82cb0666)) (q (w 0xdfe00489df10e5 0x854511821f127d 0x20f41a349f392f6 0x6bc0d183b2940b) (w 0x27ca507c129140f 0x2e0446149f381e2 0x244a182cb13e6 0x2b82004c37f125a)))))) (q (q (q (q (q (w 0x1ae432b437f99de 0x396c4284657809a 0x1ae602681570eb6 0x1ae2004c0091aa1) (w 0x1ae63b2871d02f2 0x54a4f9c7731619 0x1c8c4f94a159282 0x14446934a1991b2)) (q (w 0x1dcc7098738943f 0x286646c87231432 0xb2c34882510da9 0xd644484a238ee6) (w 0x55c5114a338afa 0x28665198a189447 0x1c7c02482510cf5 0x250c50c80089467))) (q (q (w 0xb0c48f4a19869a 0x34841bb8a9f0762 0x18d2161c3310e46 0x327231ac693004a) (w 0x1c844a3491f8a06 0x286446c8567149b 0x264a18009069a 0x286645683370639)) (q (w 0xc744564a618012 0xa3c305431d8012 0x2445682fd042a 0xc2c654898e94d3) (w 0x29a416886f905ea 0x7e446e80bb073e 0x61c0c481a1036a 0x24a449f864b06d2)))) (q (q (q (w 0x185c48489450796 0x15f457f8ce709b6 0xc7419688c31286 0x21cc036892d0966) (w 0x244568a6111b2 0x37542b38e1283f3 0x25145578ce70e76 0x2362168c7231286)) (q (w 0x7e44488a6106a6 0xbd6281836083f3 0x189c30bc1570125 0xc441fb869f046a) (w 0x4241b48cc3186e 0x1b4496894305a2 0x7e449b8a6111b2 0x22b418e832d1186))) (q (q (w 0x2b620fcc8730012 0x1d62004c1f90012 0x1a5431041f9809a 0x1c743b2865685a3) (w 0x195e14f8e56863b 0x1c02439c1d91075 0x134426d4891808e 0x2c62268c3e518ae)) (q (w 0x17dc1e448ad867a 0x24266138e249187 0xfc496c4b309b1 0x24fe140809a926f) (w 0xb2c59088590f85 0x100a3e1c1910662 0xcd43d586b300d2 0x25161ad80089287))))) (q (q (q (q (w 0x10524c7ca670805 0x197c556441583d6 0x93412387ba94c3 0x91c0ab8cdc8f77) (w 0x251450c4a67844a 0x286609a8d72928b 0x251446c83550011 0x23663308d148013)) (q (w 0x19c633888410305 0x25160d181a11405 0x25041248ab313c9 0x29a63a585be9407) (w 0x3152536c48d18d1 0x3074548881f006e 0x1cfc1ac86991102 0xd341ad88df0436))) (q (q (w 0xd341ad88df0e46 0xdc2be86ce806f 0xd6c1a688df0436 0x11e423e8628806f) (w 0x2e2428689368437 0x1b4489881f87ca 0x29c61b48efc926f 0xd3c4918a211111)) (q (w 0x183c3eb435186a2 0xd4446882cb139e 0x1974289806918ce 0x183e16588ac86a3) (w 0x183c3ebc34d11a1 0x210c44448ad8cba 0x11dc2e081b50382 0x21ac00489cf88f6)))) (q (q (q (w 0x21ac55588d1124e 0x2342456c009115a 0x244c0368db31316 0x22b41a8886b103e) (w 0x24dc01b481f924e 0x22b64358c2f11a2 0x22b41a8860f0001 0x240440f87430f5a)) (q (w 0x86c3188649046a 0x632e847d08f2 0x448d86450435 0x246c32e8c728003) (w 0x2fd21a8c0010bca 0x1392318c0010dbe 0x222240fc47b08f2 0xd6c1ac89231b82))) (q (q (w 0x22b631889270ed6 0x248a49bc06d1225 0x30cc34a898b86b6 0x42f2891b0bc6) (w 0x249c3b283509443 0x152c2dd43518c62 0x288448983511246 0x22b4004847b08ee)) (q (w 0x244c25984da86a3 0x11dc2dd853d0a96 0x1832510c3cb08f6 0x288449185bb0a7a) (w 0x19245dd8917082e 0x22b400483511202 0x179448d8631124e 0x11e423b80010dca)))))))) (q (q (q (q (q (q (q (w 0x1b9410d400188f6 0x27a2306c4e506a3 0x18c623c84770c8e 0x15bc48b8ef509a9) (w 0x11ec23c850f0f2a 0x22247328916915b 0x3004370817709ca 0x22b40048bf50b76)) (q (w 0x11ec23c84770f5a 0x16ec29e84dc915b 0x288623d84770a0a 0x11ec23b89650b75) (w 0x29ee2a58c3092cb 0x453d85fb1245 0x27a632589e894fb 0x11e423b8a7d1236))) (q (q (w 0x1394252896494fb 0x2aac4358a21122e 0x5dc444884311a2 0x249c53e891308f2) (w 0x6d423d84770b76 0x13cc52c41779802 0x245c0c887ab152e 0x1ba416984e5117a)) (q (w 0x4026847b08f2 0x11e423b841689e7 0x262a0bbc1770796 0x5dc325891b063a) (w 0x5de49385b50002 0x30043b9836316bd 0xb2c18ec7ad1dfa 0x16d40bb8743006e)))) (q (q (q (w 0xfc46918e2482ef 0xbca1f8c2cb10ee 0x13ac10f86e90266 0x1e54435891709ca) (w 0xf2c1e88913115a 0x246c325841d082e 0x11e423b8a2307e2 0x243d6815708f6)) (q (w 0x244a099c00102ee 0x2ae4435806d1352 0x1b841b184e5122e 0x29c445e8bf51dfa) (w 0x1eb448c813311a2 0x5dc004847b08f2 0xd246ef875e8267 0x21aa1a4c76b009a))) (q (q (w 0x1dac32a809f126e 0x92c2fc809a813f 0x100c20280930dea 0xd2442588d1013e) (w 0x249c026876b12da 0x102400081570266 0x17ca04fc1770012 0x27c48089270002)) (q (w 0x1a640088d2a8267 0x1a8c6338691112a 0x1b4435851300d2 0x5e407e813311a2) (w 0x244c49387670002 0x4ce04f89011c8e 0x22e0b7829f0115 0x5de3ba81ef0525))))) (q (q (q (q (w 0xd260f483591111 0x126c1658df31379 0x27c48080fd0692 0x1f0a1a4c7750002) (w 0xfc604f89010002 0x143448b8b9d1225 0xfc445e83490a0e 0x240423d817710d6)) (q (w 0x19444af4349813e 0x2a0412780491006 0xa7c283808b095a 0x644272891705ce) (w 0x22f438886e1026a 0xd244688a7117ea 0x3f423d84790266 0x4ce000809f1202))) (q (q (w 0xc762f9831d124d 0xc721a4c77313bd 0x2404f89010002 0x237218ec2cb0266) (w 0x21421f8c6190722 0xfc430c87650d6a 0x4cc18e8001006e 0x244a099c09f1202)) (q (w 0x44401431d9942 0x30c21f8c01b0032 0x64401441d8a7a 0x15e42b382270c6a) (w 0x3f41b983e5151a 0x1a6c23a44ad808e 0x17ce618800888eb 0x17ca2fcc53d0ac6)))) (q (q (q (w 0x8545ba886b02ee 0x17e41f8869308de 0x1f5c29e84ad1226 0x27c480813308ea) (w 0x29341f841778002 0x4cc23a817717da 0x1f5c000809f1202 0x1c743a689268267)) (q (w 0x5de23d847d0e22 0xde3b28771006d 0x22237c2511509 0x7a400444758a1a) (w 0x12b63b7800883d3 0x22286c7710011 0x143c004456f8ade 0x17ce3bb80088a1f))) (q (q (w 0x222e2c5c50011 0x79c00445778aee 0x78e0f1800883cf 0x222b8c5710011) (w 0x124c00445f98ed6 0x15ce2b980088927 0x222bac5750011 0x125c004456d8ada)) (q (w 0x16962d28008892f 0x222d0c5a10011 0x16a400445a38b46 0x169e2d380088b53) (w 0x222e3c5c70011 0x126c00445c98b92 0x127624e80088937 0x22250c4a10011)))))) (q (q (q (q (q (w 0x173400445d38ba6 0x144e28980088b9b 0x22283c5070011 0x175400445098a12) (w 0x140628080088bab 0x222e5c5cb0011 0x173c00441ef83de 0x15862b080088b9f)) (q (w 0x222e8c5d10011 0x159400445638ac6 0x167e2cf80088acb 0x220eec1dd0011) (w 0x75c00441db83b6 0x7c60f8800883af 0x220f6c1ed0011 0x175c00445e18bc2))) (q (q (w 0x176e2ed80088baf 0x222eec5dd0011 0x177c00445d98bb2 0x16c62da85b08013) (w 0x16ba2d6c5b50b59 0x16d425145af8b6a 0x146e2da851a8947 0x7da2c0c5b50b01)) (q (w 0x16d428b41f78b6a 0x14762da851c8a2f 0x1de228ac5b50a29 0x1dcc01b45b58b6a) (w 0x177e2b78e0a806f 0x267a30cc5111c29 0x15a46c94635811e 0x186e3b6861a8cab)))) (q (q (q (w 0x269a005c3310015 0x142c32b41eb83d6 0x105619e84148caf 0x183a349c1a51289) (w 0xcf4501460f8cc2 0x1ad62248be28d47 0x3a6a3a6c043198d 0x27c5b547678ad2)) (q (w 0xf760e083dc8ed7 0x1b6a003c0071b2d 0x1dbe04d883b0536 0x175c2f081a703e2) (w 0x1dd62b7873c8ee3 0x104a3bbc5a50eb1 0x158c1f847798ee6 0x1f5e39e8dd50f2b))) (q (q (w 0x1c841f8857307a5 0x1de63b987790fae 0xfc42dd853d07a5 0x11ec23b871f0e42) (w 0x1cf429e85ba8faf 0x1de423b87730fae 0x2aac435477988f6 0x13623ebc51108ea)) (q (w 0x2aac46848439332 0x16ec2b748778ef2 0x139425284d70a7a 0x1f5c23d847908ee) (w 0x210a44ac77911a2 0x210e14f84b308ae 0x23a44218895122d 0x249c3bc88d10fae))))) (q (q (q (q (w 0x212414f86589087 0x21404086fb0b06 0x10fc21e8439010e 0x10cc2328010912b) (w 0xf242d588ad886a 0xd8432b84f5028a 0xbe42c18849053e 0x2043d98701080e)) (q (w 0x10f421c8087010a 0x1b4435871d087e 0x244c44a877911a2 0xfc20a2c9271086) (w 0x115c21985ab07c6 0x160c424829f09ea 0xb94171880300be 0x2140408895028a))) (q (q (w 0x10fc21e8439010e 0x244c036886b124e 0x17e3bc88d11086 0x22e12682470115) (w 0x21ac02f850b1b65 0x2344421891300da 0x13043e7405f8ef2 0x15ba0a2c77911a2)) (q (w 0x6c447484d70b5e 0xa7c25984fb12b6 0x51448987d70e86 0x101e3bc88d100be) (w 0x2aac2b78ef509ad 0x8ca219c47b08f2 0xb8436542338dfe 0x23a411984d91332)))) (q (q (q (w 0x244c3eb843310d6 0x245c3bc88d1028a 0x22f202fc05f080e 0x5e409a892714e2) (w 0x17a0a2c77911a2 0x229202fc14501fa 0x229202fc05f0266 0x17c480809f0dda)) (q (w 0x21c04280811852 0x4ce21f843d0872 0x1cec1b4877311a1 0x1814384867d117a) (w 0x2fd477e86df06c6 0x89440182e502ee 0x85404f88a50456 0x17c48081330c96))) (q (q (w 0x27c17e88a48267 0x4ce02f89010266 0x4cc04f82e11149 0xfc2099c05f1202) (w 0x27a20a2c5670d22 0x11aa0bbc47908ee 0x30a409989270e3a 0x17c480891302ee)) (q (w 0x21c21c843d010a 0x249c3b2843f0102 0x1d94493405f8266 0x51439e42338266) (w 0x17c1198dd50e76 0x17e09989270e3a 0xcbc468806d10d5 0x4ce16f82f71816))))))) (q (q (w 0x51623d83511775 0x1b72119c649122e 0x11e4306432f8936 0x19240a2435188f6) (w 0xbfc01a8802828b 0xcec4d2818913b6 0x6d40e2886b1112 0x229420e8c011556)) (w 0x203c05f0002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6912860213),(3,1193231442701663504209699769335614898807291908),(4,9445732883617782431840),(5,140750441865376),(8,128657491853445),(9,1153051262348558529),(10,55529028624404),(11,1794195),(12,128657491853459),(13,128657491853475),(14,454910295300022297),(16,855785096552530022),(17,1144050109400924263),(18,15638241382),(19,13423403111),(20,1144045712696524903),(24,8560190076241860485272),(27,17249050677),(30,124806248095906),(31,14362927207),(34,57181517660167),(35,15369789542),(36,15772442726),(37,135805726679142),(38,17114718310),(42,1188963496839159812),(43,1188989885118226436),(45,8560320680631121092741),(47,16979378255),(50,65289410679065606159016072),(53,900803498022609028),(54,5704785945),(57,314473947989597450677443067924),(61,9076870068534930620518),(68,14942214005766452543494),(69,1044953324540158054),(72,9076870068534930358374),(73,1071984267951915110),(75,1139539363417579677),(76,572024229194113057),(77,11678236816),(79,5302198325),(83,819750800901554279),(85,53332622581777),(87,6789217061377848524828),(94,70125077064031577861980292),(96,12819243169),(102,5598247137599228537564089414787094),(103,140202900643942),(104,238708374248824851),(107,100067035111527),(108,9224335911640584355991),(126,15638012006),(128,563017030409297997),(131,68726658211932),(133,954846692409614360),(136,105565264224320),(137,10256777031044749778962),(138,138550612820022),(144,945856537733341331),(146,968378385771700371),(147,7932955736791659724959),(148,819742003801809042),(149,963857191877664914),(150,963870386419859607),(152,128108474212454),(153,824258248617664591),(154,16577388646),(161,977387234293719193),(162,56630687948873),(163,55617266225325539949559876),(164,963869837133758550),(166,4095641094161493803030),(171,1908838),(174,1482789),(175,905324692453490846),(182,9224425985282399314074),(183,16577650790),(187,55531042103369),(188,17114783846),(190,38387232159450402956763158),(191,55314001523069623900758089),(192,563006585048735797),(194,1139531112986681484),(199,53332488216599),(200,12282290278),(203,571991241227755547),(204,9076667383459068944550),(219,247715023881969684),(220,71637267491291341035053129),(232,1947304459941199242945950717706246),(235,88521357631584),(237,88521357598816),(238,106113677910112),(241,88521223381088),(243,88521223315552),(244,106113677893728),(245,936854835633987724),(246,88520954880096),(247,106113677860960),(248,106113677795424),(250,140202900766822),(251,7084274890716363227233),(252,9445881521099733975142),(253,4706034071859358215387355275894882),(256,116560312827969),(259,1044936280432205960),(262,15704875175),(263,140204713132268),(269,57181517660239),(281,117654657032265),(286,1324087980348203042),(287,1324114368627269666),(288,116561655931021),(291,11208515686),(293,11745419366),(294,15235047526),(295,1044943977483362406),(296,16040943718),(301,66498779274537214727872537),(303,7969745628951495499826),(304,486444290798067748),(323,1135008823070654518),(329,140750441676953),(333,16040452198),(334,463922444504834121),(335,118210990497894),(338,128654740119714),(341,1076487866639835272),(342,1135006622973837436),(353,140754468479159),(360,139103590187110),(362,172881056634402425068398018199786461724678),(363,29319845709387882234544132),(366,130299040931876),(378,7933059333877948137574),(393,131404995551334),(398,954814803888169030),(399,855785096552431766),(402,76775201828336747751743524),(403,1053962173263609884),(404,3763460089245669318690),(405,463924643527991334),(407,9445795942808189010016),(409,140750441865369),(417,12752076954),(420,16980123801),(424,57181517570127),(432,7969961829224621981798),(434,1031442525658071142),(441,1031441426146426982),(442,252568180981081323446043262992),(447,77380587570733809074995220),(467,9482495749231985606809),(476,89070240825411),(478,117656267792451),(479,116558433640501),(480,250093812170447533423001124868),(481,108312768168068),(482,109412279795844),(483,116009349562500),(484,124805442584708),(489,140754468700365),(493,11953868503918762827780),(494,16617317553994381932070272602103554054),(500,1062975419631042693),(504,128657491853391),(505,1026932878649892996),(506,1026937276964839556),(509,179226167279687),(510,179227241021511),(511,179227241136199),(512,129757741342822),(513,14362935495),(514,1148545463496523878),(515,139094731120705),(520,138554371768539),(521,17181941995),(522,118760209064081),(526,14831853647),(532,9445881498006969516134),(533,16577372324),(535,534852968530387177594783252633),(545,1482915),(546,9076798001594171441305),(547,112710814679172),(550,31435871780660140518457367),(551,17181941996),(552,120407396073604),(553,129203489095812),(555,1148547113166618726),(558,53332622811168),(564,1153052362061488304),(565,77380587633863379367034982),(567,9445872505653202387046),(570,119311307448416),(575,2285845),(576,123616244075262640916799494),(577,122607426191521),(578,100617461989529),(581,8560118013149794566307),(583,1513254010118275088),(584,237708971168674583382570696710),(585,114912724066400),(587,14027432032),(589,14027399264),(590,114912455172192),(592,14026940512),(593,941364485729419361),(598,141304358510688),(600,14647120165776485146642),(606,1126035161941237907),(607,9445872513890881675300),(609,905324691849511070),(610,3837377677628765667349),(616,8560320695476474683556),(624,140203102093414),(630,552186245069317037292784853125),(631,122610110759111),(633,140193034575923),(635,999917878962077846),(638,572024229395660831),(640,119311441764448),(643,119311441666144),(644,119311441272928),(646,17249050720),(647,119311307055200),(649,119310501748832),(650,977398781112287329),(651,977398781111894113),(653,977398780306587745),(654,977397680794959969),(661,563001636575420442),(668,1135006622973837377),(673,572010485097168925),(686,77380587633862829611196548),(688,121510733455456),(689,139103053766752),(690,121510732996704),(694,121510330736736),(695,139103053717600),(696,121510330343520),(697,139103053652064),(698,121509793472608),(699,139103053258848),(704,9298154428528259072097),(716,124256559333539),(717,14462814860124271362078),(718,12913288357382577635358),(719,122610245099616),(720,140202699612256),(721,122610244640864),(722,140202699579488),(723,122609976205408),(724,140202699120736),(726,1004422578033639521),(727,1144036915529629793),(728,1144036915261194337),(729,1144036915530088606),(730,1157564759123951713),(731,3984965150914137309189),(738,122610379333728),(739,122610379268192),(740,122610378874976),(741,122610110439520),(742,121510599204960),(743,121510598811744),(744,141302076547168),(745,119311038685280),(746,141301808111712),(747,9445732885817342951520),(748,8191345279406278180960),(749,9445732885817342558304),(750,9445732885816805687392),(751,1139532208202743836),(752,9445723876418527690848),(757,828748653367836817),(758,255045572327589054522597621764),(759,990909026547163268),(760,14499618279578013556770),(761,17248559200),(764,17249067104),(765,139103590449254),(767,125359560679527),(775,110513871962265),(779,130855172620390),(780,990909029500002437),(781,140202632290479),(783,436900842579345425),(784,129757741351014),(786,1108014716520022118),(792,463926292661264457),(793,129207046316134),(794,139648782508177),(795,8781695138458540515430),(796,9076829499850306502758),(797,1108011415703437414),(798,1071974922304405606),(799,8191322758109136601190),(800,609135717711106415855544713318),(807,74357387343844552819753062),(808,7969961826475842773094),(809,1031424930250670182),(810,122060489269405),(811,9076766468696171503718),(812,1148542163283918950),(824,1126020865068343450),(826,9335119983066211385372),(827,16040419495),(831,9224403478281526370406),(841,101167351996575),(849,7121267467951726141593),(852,1648378493627318318),(853,1648386740300103726),(854,855784544783220838),(857,828762947354427494),(858,8634121187518869840077),(860,140204713017446),(862,1108016365586137190),(870,8449433028613221974118),(871,105563585773621),(897,125907370434662),(900,855784546662498406),(901,1067478471247413351),(903,1108016365787439206),(920,855784546460942438),(922,12953493541),(930,17282012691426659095524608977703845892),(934,19949268479188367631859716),(943,1153061708313116862),(944,7674638256168789745804),(947,120410818781341),(948,1581237),(949,30528955996465790372315142),(951,77379812681441304382668902),(952,633895425929192633554361434208),(954,1153060609606721632),(955,77380661420849021799030880),(957,207996898847158477818741964804),(958,14352044320389790793794),(959,14499438098204019703812),(960,77380661420835825108852808),(961,14647012050793696116740),(962,574464024742419781414476505113),(963,14794586003383372529668),(964,14794766178158820032578),(965,14610172612439680614406),(966,15089733908562725355524),(967,15089787958356128956422),(970,9335106465119563677775),(971,3350793),(972,1153060607592955928),(973,14351918195407746891782),(974,14462598659850004201478),(975,4460688068078809726915169061851819083729092626),(976,1108014716520284262),(977,76473634906638538261954662),(978,77380587633865029775368294),(979,3219733),(980,1148545463496261734),(981,140201021595750),(982,16912474191),(983,1139548708125507612),(984,1053962173263970376),(987,3350811),(988,1582186419313723367543556622385158),(989,17114095718),(990,3350817),(992,3252519),(993,110513872101478),(995,3350823),(997,7932928714643804045465),(998,1148547111690059878),(999,116556756066369),(1000,609131789255712101706524459154),(1001,124258102992998),(1002,89070240825351),(1003,977398230617284673),(1004,3219805),(1005,3252549),(1007,3252551),(1008,2048763558144870112939274641022996),(1009,110514207752337),(1010,38387896264766051968630826),(1011,9334782164709875376193),(1012,33551602663466231138893870),(1013,14610298737421724516418),(1014,2150173130585465956269840052797468),(1015,15053020595190753755202),(1017,118779397026608461018873860),(1018,99517815881782),(1019,3219821),(1020,14499618272979467206722),(1021,3252585),(1024,8275530160971079356256599788601372),(1025,89070240825423),(1027,900825485637623872),(1028,139103590695093),(1030,900808995714924616),(1031,1144003375592931454),(1033,1026909785281298532),(1036,729668911339962396),(1039,5839142991),(1040,963859390498111574),(1041,810737003167514676),(1042,3579051173862111911956),(1043,729663412841750553),(1045,954852191243370580),(1047,9335011857087903858753),(1049,74357129229059453252870342),(1051,100059853537308),(1052,864780198695960640),(1053,12953460894),(1054,12953575568),(1056,1125997774183284880),(1058,8412688192243150422181),(1059,106115086336028),(1060,529870376669163829950157144080),(1061,140200686117008),(1062,137450900168863),(1064,17114325136),(1065,1031441426146705561),(1066,140200551833744),(1068,106115691372688),(1069,8191327264458147430550),(1074,9335110974766774091947),(1075,729666712316706840),(1078,1139548708125474840),(1081,106114751668377),(1083,139094731120665),(1090,1134996176338190460),(1093,139100973080730),(1096,9224480048271284650086),(1104,70125667436400930001584260),(1107,83019436843078),(1110,579426064126848921316006887557),(1112,120960574709892),(1116,1139532766214004890),(1119,14698307716),(1121,125909316288644),(1124,1507509),(1126,8449581680388824539300),(1129,65289853518031260963217586),(1132,905324691983728793),(1134,1450142),(1138,108314177724548),(1139,1053962173800874068),(1140,139102919524565),(1141,69825498669118),(1142,34088551882774),(1143,140750441865373),(1144,120960574849203),(1145,64986884076261718724296848),(1147,1148556455658922009),(1148,1416263395516071695166875080784786096824303620),(1150,16577446042),(1151,116010624786578),(1153,120960776315027),(1156,631420150645618113491829825714),(1158,864780198695960629),(1162,6789185531782209126533),(1164,141304223498319),(1166,16980476124),(1167,990910129817329860),(1168,1139532766214021277),(1170,572010484829167638),(1172,125357748953229),(1174,118761685950660),(1176,140750441873565),(1181,7969961814929158963353),(1183,129204093173904),(1184,106114550341785),(1185,9408803348528047005798),(1187,139104999932097),(1190,454892702778204165),(1192,16577396917),(1193,8449599696438547857609),(1194,436899197472735261),(1195,423386197889835030),(1196,436896996973273119),(1197,9076798002144061595846),(1198,117112149835957),(1200,900819442350571592),(1201,9445881521099733450896),(1203,140750441873561),(1204,109964048703560),(1205,7121298997547969519769),(1207,16980345025),(1208,1139548160517644445),(1209,108312969625746),(1210,9445602261634255102097),(1211,2150158270771006118228631549427716),(1212,71335183583358810579746910),(1213,30240126828564),(1214,57181383442481),(1215,125906229543065),(1216,12349513892),(1217,23576710020813959689478148),(1218,9076798002144061595798),(1219,572010485164728352),(1220,1044936279761035409),(1222,109963243397192),(1223,9445881514500852089031),(1224,9408744802284324929702),(1225,815242252465094680),(1226,563003286043754525),(1227,95668317429913),(1228,1053962173867958469),(1229,12148048025),(1230,860281547810644108),(1232,140200686051481),(1233,9224389968582357172326),(1234,12349513875),(1237,140754603188460),(1238,1153060609606721693),(1239,118761551708229),(1240,118761685950533),(1241,3837359656632313913361),(1242,2150158270771006118235229424582662),(1243,855784546460967014),(1244,1153052362061512897),(1245,1031434827734499481),(1247,959364587500781715),(1248,7010591510957521100953),(1249,1022438076189417668),(1250,56631627382820),(1251,101715093749812),(1252,1139531664151388197),(1253,436895897662758932),(1254,38085258972452033805811718),(1255,1148524014361763865),(1256,1031449123533430937),(1257,120960977666261),(1258,101167217803427),(1259,468429893160960037),(1260,17114259626),(1261,12349513891),(1262,17181941869),(1263,17181450393),(1264,454914145604149284),(1265,1044941228704391304),(1266,106115154436246),(1267,314468205850267247214774861862),(1268,454910296977907782),(1269,855785096552407190),(1270,77378373727311667630702736),(1271,12282405028),(1272,34088551882790),(1273,1139548159443837121),(1274,139100973056154),(1275,137997233012798),(1276,8560320698775009566884),(1277,8412580045369423429668),(1278,1153027619828400287),(1279,12953493682),(1280,60480052568134),(1282,1126006021661343888),(1283,1153027619291390103),(1284,128105184821300),(1285,53331682893845),(1286,1153061709319864540),(1287,77378373718300618474578066),(1288,8560320675683251912867),(1289,85772175048732),(1290,65289115531160426537730184),(1291,8560320675683251806344),(1292,869295895434543206),(1293,1044936280365121672),(1294,116560380502100),(1295,8449626716386238865554),(1297,139103993077862),(1298,12214222855),(1299,124809335472341),(1300,101167352111254),(1301,140200082071702),(1302,130306423800013),(1303,572024229395619902),(1304,76170148613708575527903252),(1305,1139540463868788838),(1306,101167217803411),(1307,16845357180),(1308,120960776331477),(1309,14462706768784740909078),(1310,6567734512757298946103),(1311,1148557008972677321),(1312,414379000178384921),(1313,1139541010738348096),(1314,9408708773487305965718),(1315,138548934615068),(1316,130307497607292),(1317,4058752127208773902383),(1319,140204713017537),(1320,963822003008692294),(1321,8707908163813708046537),(1322,8560149538896942063752),(1323,1044941228771410056),(1325,69825297104947),(1326,468414498119122961),(1327,51682885672982),(1328,1031448572972007557),(1329,499958389490360388),(1330,9408947493956786569394),(1331,106115020120166),(1332,4685972947613352714272),(1333,486445941273698340),(1334,29319144566479895058849804),(1335,1153051260469248145),(1337,1126029112211030179),(1338,8560248627436069265541),(1339,140202900865207),(1340,129208187396292),(1341,68725986992207),(1343,990912329042010308),(1348,9445881521099734106305),(1350,1044961022799683717),(1352,139102919499972),(1353,8449599696438547857613),(1357,138551351255104),(1358,995382389537726610),(1363,118760746303633),(1364,554002134774620196),(1365,53331616079897),(1368,1107989974287311011),(1370,1153051262549885121),(1371,382835108740366361),(1372,118210252169369),(1373,382851052867067929),(1375,454914145604149268),(1376,3837377677627759034388),(1377,3726679198787327729689),(1378,3726679198787327926301),(1379,959382182840967301),(1381,486445391383535689),(1382,50583374045252),(1383,968375087236694163),(1384,125907034874034),(1385,50583374045204),(1386,3763460089245669244944),(1389,1153061707574919358),(1390,463926292795432998),(1391,391847256133091353),(1393,1582191373794443236556237485244420),(1394,130300651741276),(1396,138004079018197),(1397,57430765657770610398552216),(1398,9261121310098747441318),(1401,1482916),(1402,9408839397670125191322),(1405,120960709206217),(1406,139650326241406),(1408,30240126844950),(1409,139104999932013),(1410,9445800448059164459184),(1411,12953493668),(1415,1153060609405452493),(1418,247711724743057416),(1419,83018967040070),(1422,69827377741886),(1423,53332421566534),(1424,110513267982481),(1425,139650124685438),(1426,16040419490),(1427,4990007617582793217391283436707893),(1428,1153027620231119008),(1430,1062975421309100233),(1431,141574248110181199457729880137267545161732),(1432,47834460635158),(1433,67626139820100),(1434,53332622417941),(1435,129208187396260),(1436,15772459172),(1437,1153027619291398297),(1438,414379000178581533),(1439,463918596079820822),(1441,7896071205259382882324),(1443,633895425966095133300089233584),(1446,9076793500193768792262),(1447,833265447335280668),(1448,121510733267122),(1449,9076653869361651925167),(1450,869295895434625184),(1451,1153049061915754607),(1452,9076798002144061104275),(1453,8560262142083443769353),(1454,9298154428528259072029),(1457,1108014716319056050),(1458,1153027619291398207),(1459,29319919527919614859747397),(1460,990909029164687524),(1464,139648446742593),(1465,499958389288804420),(1466,414377898519330841),(1467,140754468823260),(1468,972888032779960473),(1470,1139545960823275701),(1471,12080873537),(1473,7121298996998213730457),(1474,1148518522240049296),(1477,9076766462650938220691),(1478,69827377856604),(1479,486445941139071012),(1480,140754468184148),(1481,563017030879158357),(1482,572025879401341013),(1483,1067421839351619669),(1484,59380540940324),(1485,423386199232012313),(1486,423386199433338905),(1489,495453140528439334),(1492,999920078253867162),(1496,70126147164364328548991108),(1497,414377899861417989),(1500,1135035763589218428),(1501,463922444504809545),(1502,9297974263098257735804),(1503,76473634834564994929827908),(1504,1053962173263904832),(1505,1053962173263806516),(1506,1153060607593185332),(1508,1139541013557887076),(1509,382836206641291283),(1510,2576128492272046993798200480104454),(1511,3837377677628094578708),(1512,463926291855884326),(1513,9335119974269178806296),(1514,1107986675685179536),(1515,2576128492272047016320048250077190),(1516,123314344747336099095494722),(1518,8560320698774204096645),(1519,436896998315237401),(1520,1053962173263822902),(1522,1153060607056126036),(1523,119688341966159519812812806),(1524,1677885447),(1528,53332421550100),(1529,138546988474418),(1531,262469585527588075253608267780),(1533,864790645331607616),(1534,141304223744064),(1535,46734747738132),(1536,6510207008),(1538,18445188629502782599727253331441336326),(1539,572010485097603104),(1542,118479416146543790589607942),(1543,35808206343969747867618013822442468038230304407556),(1545,1139548708125704244),(1546,1139541008322428956),(1547,9408947493956987895987),(1548,1139541009933041716),(1550,1139541012483932224),(1551,1139548708125802560),(1552,1153060609606852828),(1553,9224435015574619504751),(1554,1148524020133961878),(1555,1148542164492017842),(1556,564532698138107373520033136656),(1558,6174711875),(1560,6510313551),(1562,68725584339012),(1564,1153061708850094302),(1565,1044931881579372553),(1566,486447590608248900),(1567,549493036313624595),(1569,549493036112338963),(1570,131400163344478),(1571,549500184615862322),(1573,3984965149814021595204),(1574,572024230268117079),(1575,5192928283521803164900276073914438),(1576,1004350551364132889),(1577,9445881518899972260015),(1580,9777152703221035737092),(1581,14499438109751106387972),(1583,129203757678755),(1589,38387305919409498479984711),(1590,571992890495377430),(1591,9445777926760882086064),(1593,140754468798693),(1594,140750441922720),(1595,959382182841319577),(1596,139103590695076),(1597,15369511093),(1598,140754468774108),(1599,120960776315059),(1601,3579060193707361017881),(1602,140754468831467),(1603,572010485164728400),(1604,140754468692181),(1605,4058752127208774099017),(1606,109407715909654),(1608,972894631594893445),(1609,69826371108955),(1610,540388671385284996306840201641253796888580),(1612,4058752127208035762198),(1613,2576170576490284032236265043787782),(1614,990910679707459780),(1616,51682885673030),(1618,139102919065757),(1619,9297983254902872915992),(1621,887268507200036962),(1622,4612172464368527310884),(1623,12027736556553041010760),(1624,752161617890566214),(1626,1044943427794681989),(1627,527425930027137769194954465316),(1628,125357748199527),(1629,21103644591356310488466182758950109190),(1630,118761551708253),(1631,118780098020886115820675078),(1633,391851654649405465),(1637,1153052360450842800),(1638,53332622319625),(1641,1153027619291373721),(1642,720662262378004612),(1644,70125372288515545213755557),(1648,139104999932109),(1649,139104999809181),(1651,17114833116),(1654,972878685253345416),(1655,140754468831325),(1656,968391031162069145),(1657,1139540462862508228),(1658,3984965149813551734804),(1659,563009333223923732),(1660,106115020243097),(1661,106115020038291),(1662,125906430894243),(1663,16845996156),(1664,1139541563179401409),(1665,38387453524891685003911241),(1667,954846687443263509),(1668,8412688192243150037129),(1669,1026937276964839561),(1670,116556755902488),(1671,990909029500354713),(1672,1031438677367636101),(1673,1139541012483850294),(1676,7084364974254185283648),(1678,12282404997),(1682,140204713017564),(1684,51683154124822),(1685,1067478470241067140),(1686,1153060599338090528),(1687,1144013822228578430),(1688,9445777915215808602288),(1689,8560320675682781962373),(1690,1031434827935907973),(1691,8412706208291128672397),(1692,3837386685926659637270),(1693,120960574849171),(1694,138004078960837),(1696,1108009767845642418),(1697,70730573135648049870733469),(1700,720662262378012805),(1701,7896030720696392024215),(1702,69827377872990),(1705,15053106174029839581250),(1706,572010484829044798),(1707,2150185509078721673959301611405318),(1708,3837359656632179630088),(1709,436900845800628241),(1710,436899746289295377),(1711,999917328065290387),(1713,12953493667),(1714,999917878962077875),(1715,135252279746735),(1718,1062978720045375689),(1719,1044961021390299300),(1720,1026932878649893029),(1721,1107991623554752678),(1723,1112518865903722660),(1724,130307899932826),(1725,1144042962843959422),(1726,3837377684774920298501),(1727,3579060210200169652249),(1728,1031443076219551945),(1729,101167217918085),(1730,463926292661215268),(1731,1112518866104737967),(1732,125909249663177),(1734,90716957892709),(1735,1153060608667246805),(1740,4685909891718998056985),(1741,140754468946155),(1742,2089281327771814240621441486815236),(1743,106115624272032),(1744,17181941980),(1745,563017030409396309),(1746,12349513861),(1747,12953493637),(1748,120409275383965),(1749,69827176415279),(1750,140750441873568),(1751,486444290798067732),(1752,129205569732783),(1754,120960709206169),(1755,1153027619627073696),(1756,819754649057902646),(1757,1482885),(1759,53330676531217),(1761,9445881513402414268592),(1762,105011884302430),(1763,122608365330557),(1764,106114617524378),(1765,50583239335955),(1766,414377900465627161),(1767,9335106465120168362038),(1770,140754468946125),(1771,391847256133115929),(1772,140754468642973),(1773,16911966261),(1774,391859901523484697),(1776,139104127500388),(1777,1031445275377049801),(1778,7084410011900531949695),(1780,30239120105491),(1781,1499317),(1782,1139539363417989148),(1783,9298212976966775767068),(1784,59380540940341),(1786,125907034874022),(1787,15053110669932885622814),(1788,1044950024864448657),(1789,619044377214668071320463753378),(1790,138551350526005),(1791,16913006645),(1792,139654889193525),(1793,140754468774089),(1794,9335106465120168443968),(1795,139103590424740),(1796,9335106465120168116248),(1799,572010484829044758),(1800,1876149),(1805,1108014716117729458),(1806,9445804950007443751057),(1807,1135006623846252668),(1811,4685909891720541560857),(1812,382836208453320729),(1813,1053962173935091798),(1814,436889297707253777),(1815,9224480046622352752787),(1816,9372085528807870210174),(1817,9298154421375527026716),(1818,70730720768154582065520804),(1819,7010591510956984156304),(1820,1053963823134769180),(1821,9224480051020600803506),(1822,563017030879059997),(1823,8634067138275356352716),(1824,990909030104375495),(1825,4161200135),(1830,105563384447028),(1833,905319193217540233),(1834,619044377030187124733630783666),(1836,9445804952208547651729),(1838,1053967671761666148),(1841,1053962173263577112),(1843,125358554259597),(1844,7969961814927749570696),(1846,74357018553099709329178777),(1847,8412688192243150422153),(1850,140200484511891),(1852,1031443076219551877),(1855,1139539363417530501),(1858,14462634679850527547410),(1860,130307497607301),(1861,4686026994657910317094),(1863,9335106433230774182042),(1864,314473646127153998485709750338),(1865,1067461420562292772),(1867,9445881521099197046974),(1868,1139523416405287045),(1870,16912908353),(1871,571991241227903023),(1872,16980476097),(1873,572010484829167686),(1874,16980418753),(1876,436896998315434013),(1878,9335119974269716103252),(1881,9335119983066211582004),(1884,9224353919441487233170),(1886,6308945927),(1887,7379400247656378327068),(1889,76776124651994073097543806),(1890,139105000005852),(1891,87421711753356),(1892,314473646016451012196487979058),(1894,9335106469518751998149),(1898,47833453600787),(1902,76473782444563979717288000),(1903,4501428942933745917978),(1904,71939794175205103886893088),(1906,1482905),(1907,71335183677961896250147016),(1908,100065826226228),(1909,972895729294418073),(1910,8449581680390435315910),(1913,972888033719361672),(1915,120960776314963),(1917,55617339782617703767531593),(1920,56631627382789)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480437 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x358c67d8da71005 0x4452840711a2 0x21dc435405f80be 0x15cc3a0405f80be) (w 0x17c2b98794880f 0x17c48c8da08867 0x160c20984328b07 0x175a02fc05f1232)) (q (w 0x20ca219c5db0186 0x11c5294583853e 0x8b41b9460d8262 0x1bb63d689268d97) (w 0x5160a2805f09c2 0x22f21a8c64b06a1 0x1eb408489270f56 0x246c1a8c35109d6))) (q (q (w 0x21ac4808403028a 0x14042878475122e 0x1de602f847b08f2 0x139420b84a5135d) (w 0x1e5623d847908ee 0x175a3d5c7790c96 0x1bb23d9c4970ada 0x28e42b083f11872)) (q (w 0x2043d5884902de 0x10f421c8087010a 0x1de402f87b3087e 0x1bb23d5c9011236) (w 0x2d1c12880c10ebe 0x175c004856107e2 0x1ecc3d580fd0936 0x86a060c05f0ef2)))) (q (q (q (w 0x1eae322821b8bca 0x1eb2060c91b0182 0x15841f8483380be 0xf9432d85d714f2) (w 0x3043bc87b30936 0x210e2b084d68183 0x1c141194877896a 0x21dc1f88c3902f2)) (q (w 0x1de43d98833124e 0x2332060c0c11202 0x8ce04f88a5045a 0x21ac3d688f7124d) (w 0xcb419b833b11a2 0x1de604f88a500be 0x14042778145122d 0x1de411941458812))) (q (q (w 0x13520a2c0c1028a 0x3622119c52d0a6a 0x8cc1f8856d1386 0x11d41f2865b14f2) (w 0x14d40a289008a6b 0x309445e41458182 0x1eb407f8109124e 0x17c23d847909d6)) (q (w 0x86c46e84288a6b 0x126c41989270b52 0x86e06081451236 0x245c10d87951201) (w 0x21ac1a889008437 0x86c287847509de 0x17c23d8479122e 0x86e06081451236))))) (q (q (q (q (w 0x86c2d28833124d 0x974049421b8182 0x168c1f843518db6 0xd4414d82510136) (w 0x2a9c216843507be 0xd4624d84750182 0x69c1f8856d0bc1 0x19c212809b0466)) (q (w 0x274a119c4750182 0x8cc21b89990a5a 0x126c23a80c10536 0x266421b43df86a2) (w 0x237416285a30466 0x11d406083df0db6 0x1bb2119c3510936 0x94436d88dd0b52))) (q (q (w 0x1914480849b0466 0x17c10d86430c96 0x30606081451236 0x12cc3e680471211) (w 0x20cc2fc8926828b 0x200a060c0c10437 0x1382119c2e505c6 0x240432481450806)) (q (w 0x249c119841707ca 0xf941f789011066 0x51623c84770796 0x129425984e5122d) (w 0x11dc2dd853d09b6 0xd46060847b08f2 0x30c40604145828a 0x22f42528a7687bf)))) (q (q (q (w 0x343c435825b09ca 0xf7c29e8de3122e 0xf94023847b08f2 0x229404f89010002) (w 0x35344934145828a 0x248c23d847d028a 0x14f4687414580be 0x2aac4e788d084b7)) (q (w 0x109641989270182 0x1094435825b07bd 0x135c252881e84b7 0x196431b8423122e) (w 0x240429e804d01fa 0x353420b85bb124e 0x11f423c84770f56 0x17c49180c108f6))) (q (q (w 0xd441e581451236 0x2664128870e87bf 0x1bc425b84b5078e 0x1f5c468442587ce) (w 0x30c429e89ff09ae 0x24041f38233084a 0xf7c321864b0c8a 0xd440a2891b0182)) (q (w 0x42412f886a8467 0x8d445e830f122e 0x33c27986370846 0x6d402684050f52) (w 0x11f46a68c01124e 0x30402f892308f6 0x404f890101fa 0x33e1a88233114a)))))) (q (q (q (q (q (w 0xa7c3198b4d1331 0x1eac2818a2702de 0xd4406781451236 0x144420e89028467) (w 0x229c4df425f8182 0x26641ae888902ca 0x412680491006 0x17c491847b08f2)) (q (w 0x8cc48b80cf0dfa 0x23420b2c25b07ce 0x97c4358aab0a6a 0x22943d5824d1006) (w 0x245c12d83e702ca 0x51448d80c10466 0xf2c20b40c1819e 0x304480864b06a2))) (q (q (w 0x11e423b81451236 0x30453d89128183 0x86c067c05f1246 0x5961168a34828b) (w 0x11e423d80c10639 0xf1c32883f08437 0x169427a84b90976 0x141c419892708ae)) (q (w 0xa7c1b28247019e 0x20410d884902de 0x10f421c8087010a 0x3a2210dc131087e) (w 0x249c02684e1131e 0x8b45d886131066 0x3040238145004a 0x86c480809f114a)))) (q (q (q (w 0xa7c283842c813f 0x3040bb89128437 0x23420bbc09f1236 0x248c21482cb06aa) (w 0x2404376814500be 0x126a0bbc05f02ee 0x24020bbc177019e 0x11e423b817713d2)) (q (w 0x27c48d80c11226 0x5060a082fa813f 0x229406081331225 0x4a2099c09f0002) (w 0x220a0c1a30282 0x51425d81410936 0x13dc04f8001114a 0x4ce09985071aca))) (q (q (w 0x4cc27a87050dd9 0x23fa099c50700be 0x249c38284f50976 0x4452805f0f5a) (w 0x4ce2838133013e 0x27c0008eeb1149 0x12740f880088283 0x2164124819882ef)) (q (w 0x1b4468817711e6 0x1c34196814110d6 0x514060891305be 0x141c04f8001114a) (w 0x124c0ee80088283 0x1c9c27c83f10252 0x249c3ae86f70e4a 0x50428381451066))))) (q (q (q (q (w 0xed408e883a8333 0x141c03481ef02a6 0x8ce35b809a8347 0x66437b84f90246) (w 0x249c382875d0ebe 0x229419b81a31066 0x141c0bb809f0002 0x212c3764199828a)) (q (w 0x51402f81770332 0x1f3c48941778a0e 0x16142eb41998182 0x309c30a83e10842) (w 0x29c03282e30bee 0x197c4dd8277054e 0x141c0a2805f045a 0xcec03481410266))) (q (q (w 0x304489806d10d6 0x249c04f8001114a 0x1960bb88d10332 0x30a2099c7ab013d) (w 0x214040813300ca 0x10fc21e8439010e 0x14246b2897e80cb 0x30a4013806d10d6)) (q (w 0x244c03289010c62 0x10e421e80850182 0x229421f8081010e 0x37d2099c09f0002) (w 0x229423e84791962 0x18c461486490002 0x2140608913013e 0x2040438439087a)))) (q (q (q (w 0x240409988d1087e 0x1694376400180ca 0x244c528805f0002 0x33c23c847b0182) (w 0x1db416583ae8003 0xcaa02fc37d066e 0x1f9a032c6e7060e 0x2f0400c801b0022)) (q (w 0x2163b984068103 0x100a043c1910d79 0x27e3818191159e 0x260a060c4970bc1) (w 0x457140cf8002 0x50600085ec8267 0x1faa0a2c0010f15 0x43cd41778002))) (q (q (w 0x22600080888333 0x1e3a0d1c0010f39 0x43f7425b8002 0xa9e00087f884bf) (w 0x1df218ec0010f11 0x43f643518002 0xfc600089b487bf 0x2f9a202c0011819)) (q (w 0x460744078002 0x74600081d0883b 0x2f62210c00117ed 0x46ab44238002) (w 0x10e6000879e884b 0x120221ec0010f71 0x41e0443f8002 0x115e0008c9a8783))))))) (q (q (q (q (q (q (w 0x32ea039c00100e5 0x46ce44778002 0x11ee000874488f3 0x25da23ec0010921) (w 0x46a944818002 0x124e0008b2e8923 0xf72003c001000d 0x2940e840018002)) (q (w 0xf763c1814483a3 0x15a24ece111151 0x1f6c0bb44e198b2 0x12cc2c144ef87b6) (w 0x5e40fc44f382de 0x7c416783b283f3 0xb7c09a870089ef 0x38c46708d7a89f3))) (q (q (w 0x12d42b089528a6b 0x161659b8e348b07 0x17cc0f881dd0edd 0x11aa2f6c49b0b47) (w 0x202318c7230a1a 0x19c2328c5630ae6 0x1cf232cc72d02ce 0x205c35446718bbe)) (q (w 0x21e09a80868d7b 0x9c2373c8dd0db5 0x16943ae46ed80ce 0x198419747458e0a) (w 0x12842e989ec865f 0x1dbe24d84348ba7 0x19c23bcc6871731 0x1d94499477d8eca)))) (q (q (q (w 0x1e2e3b28b908f13 0xd2c1578e8f0509 0x1c8c1a688a905c2 0xe5a3c7c3551266) (w 0x2343c4cdeb0f12 0x1cec17e803519aa 0xabc1cc878f1af2 0xd3445482e10696)) (q (w 0xabe1aa89330e46 0x1c8c15780b51081 0x22a417083551266 0x1e2439d42af869a) (w 0x24cc04683991af2 0xe5a3c4c08f1152 0x82417b832d0f16 0x23c1cc8789050a))) (q (q (w 0x22a4499834b011a 0x6121cbc355069a 0x1cb415783971082 0x3ab2157c1671b52) (w 0x7c404d43978d32 0x77441d478983ba 0xcdc3c5c3af0762 0x21640f8800a8f1f)) (q (w 0x20ec0f883b68f2b 0x16b23cdc3871096 0x276c152479d9d2e 0x21340d0872b0686) (w 0xb841d783b11076 0x43427442a5866e 0x1ea650e886e8f3f 0x22323d5c09d08f1))))) (q (q (q (q (w 0x1eb649983531722 0x1ee62b1857311cd 0x1eb63b487ad11a9 0xcdc1af89311119) (w 0xd5446a47cd8f5a 0x7e23d6c7ad0f9a 0x20f41a247cd8b42 0x184423286d28faf)) (q (w 0x1fae0f3809a88cb 0x1b623f6c6491915 0x45c36647ef91ba 0x15bc39c46538ca6) (w 0x59619d81648d9b 0x13143fcc2190901 0x133c25484ab01ea 0xa844e640f58992))) (q (q (w 0x55c0c886249007 0x1cd639a860a903f 0x1e342a3855704bd 0x17a401580e50992) (w 0x33d43058c3d0dca 0xae32583d10c06 0x151e34486810ff1 0x10da2abc24b1435)) (q (w 0x27323fcc6610936 0x29740cd82a114c6 0xa745988add0c52 0x20ce1fc85e507a2) (w 0x2384420c33715f9 0x2c8c43d806d1093 0x28dc6cd8e309097 0x212c49a8355129e)))) (q (q (q (w 0xd5c470484d91c2 0x8ac2f78d2e90d7 0x24d4435889915e6 0x36844a7886b9096) (w 0x2dc2426c841109a 0x24d442088e112e2 0x5c29a86911096 0xb8451b82fd1a5e)) (q (w 0x14d64258935129e 0x212c49a857110d5 0xe6429a872f0b6a 0x14d64248b71109a) (w 0x23ca2e9c5f30ba5 0x2106386885916a6 0x135c26d847507e5 0x197c4fc4849801a))) (q (q (w 0x36842b58ec29097 0x104c29a88b5006e 0x21ae32e8ee6909b 0xdc29ac5351169) (w 0xb94717484d909a 0x22263978e0090f7 0x225619881911431 0x74609b81d10271)) (q (w 0xeba3cac5f30f29 0xcc416587950be6 0x2ae2c780aa8f2b 0x22962f981ef0769) (w 0x13941fe87df0d79 0x28bc3a986e10e32 0x2b42dd48a78b1e 0x28405185c0917b)))))) (q (q (q (q (q (w 0x107c22f87e88143 0x24c32188a7199a 0x16ec11a869f07ee 0x1b842728627180a) (w 0x43c52d830b0542 0xef43a9871912ae 0x28bc38d8e4309be 0xc11f40a38b1e)) (q (w 0x1f1422f841f00aa 0x2241ba84570f22 0x190c2dd80a30332 0xfdc3138093180a) (w 0xc2c27282350542 0x1b8438d87190d3e 0x28bc3a98a5b021e 0x137c72183bd12ae))) (q (q (w 0x204a001cd990b1e 0x31ec4ed89a51b4e 0x2a344ea883880ab 0x11c0128165045a) (w 0x15446d886311aa 0x28e156898080ab 0x43e034851102a9 0x1e464348cd3110d)) (q (w 0x217c4518853115d 0xcec43148539152 0x234646488a7866e 0x23ce42f83491139) (w 0x23fc17e48d191a2 0x17fc38080db11ef 0x1c8c170888b068a 0xc1b488d081b7)))) (q (q (q (w 0x23546ec86ce91a3 0x1a4470446cf806e 0x21bc3b9844f1b42 0xda446886cf0692) (w 0x188c62646cf8006 0x31cc46d46238dbe 0x31cc43a48d1806e 0x2344480c7730692)) (q (w 0x25fc56888629213 0x242447982e101b6 0x188c4f386430c8a 0x297c75183050612) (w 0xc1b483630b1e 0x1d0c18084df0046 0x279a011c6cf094e 0x188c27240db889a))) (q (q (w 0xc3a226c58f0dca 0xc1427340db81b6 0x189c62643058dd2 0x139c275830f0dc2) (w 0x163c0118109060a 0x1a7c30b40238006 0x8c27386e1189a 0xc182830f046a)) (q (w 0x163c08484eb07ee 0x17040e1855e8c47 0x154421e41c38b76 0x24a367c45d0b76) (w 0x242611a8309191a 0xb02489cb3512f5 0xb0605581990f92 0x200412d806f0f19))))) (q (q (q (q (w 0xef4397829702f6 0x10ec187810d09be 0x1a7c48482050cca 0x129c33580230c86) (w 0x1d1c18286670dd6 0xdbc2c78ebd0582 0x1be001836906e2 0x23cc32588a700a9)) (q (w 0x10f43f88913091e 0x16fc2dd80ad0332 0x199c37584a700de 0xdbc1b883690876) (w 0xc1475e86230046 0x15600187470b1e 0x32ba037c8bd0b7d 0x205c3ef8c05091a))) (q (q (w 0x1822056c81d04b6 0x70c372846108be 0xff465084e5163e 0x70a086c06f0c9a) (w 0x328458f841908be 0x1a320bdc06f199a 0x17c4101829708c2 0x192c0bd84e30dd6)) (q (w 0x28403780ad021a 0x1fec3fb87d904b6 0x205c40a881d0fbe 0xef439782c10d52) (w 0x2b62c78ebd09be 0x2b2086c22f14c1 0x1d1c484830f00aa 0xdbc1b883690d3e)))) (q (q (q (w 0xc18286430046 0x103c36740558b1e 0x3782056cad508ae 0x1cfc1a18c1502ce) (w 0x11840bdc29704f2 0x1a340bd41998a7a 0x192c0cc83511022 0x14f4050872f1ab6)) (q (w 0x18240cc417b80de 0xa9c22f84610aa2 0x1bc0bd83fd0fba 0x139405680ab0142) (w 0x1b7c370871b0e32 0x3af402a8c4d0e22 0xd8c2c784df077a 0xc1b7837106d2))) (q (q (w 0x260202ac6230046 0x87c48040a1914e 0x2ae321886310be 0x2b646d8a430c41) (w 0x2aa0bdc24708a1 0x188c10a80a10692 0x2ae001836900aa 0x2ac44e821f0159)) (q (w 0x15410a80a10046 0x156001862306d2 0xb2c1d981b51a59 0xdd2050c8630ee6) (w 0x1bc25384c916ce 0x188c1a480a08157 0x163c001836306d2 0x39c24980aa815b)))))))) (q (q (q (q (q (q (q (w 0x22046ec88d501f2 0x234410f897b1226 0x39340ab8ebd006e 0x154050836f015a) (w 0xd8c1b480230c46 0x208a011c58f0006 0xf9454682271a76 0x1561b98131008e)) (q (w 0xc14275814d1899 0x137c01f88530212 0x22cc38980030b1e 0x14f457240a18046) (w 0x4c402a8a530157 0x22cc26080a1008e 0x15630084090046 0x2b52050c9c71b3d))) (q (q (w 0x3a8c7648ca100de 0x163c253854b060a 0x1c4c001836f06e2 0x1bc34282d4815b) (w 0x196207cc107171a 0x186468789991162 0x2424187810910be 0xc1433186a101fa)) (q (w 0x189c27541318d3e 0x113432280db0612 0x5362c78003060a 0x227c1b781310fd1) (w 0x15042a7887d029a 0x313407c853d0aa6 0xc1b783710b1e 0x22a402a88af0e26)))) (q (q (q (w 0x8c4598409015a 0xfc202ac89f105a 0x5cc33284891dbe 0x26546ad8b8d0b76) (w 0x2b6389858f0aa6 0x12240848d2907e1 0x1bc2dd8665087a 0xda42c78b8d0b7e)) (q (w 0x3e6001836f06e2 0x1a8418781571211 0xda421e83f10212 0x20b444f836f06e2) (w 0x217a098c69f060a 0x6d409881c90142 0x163c1b4889d06c6 0x2b407c854f0a82))) (q (q (w 0x3134001837106de 0x20b402a88a30e26 0x4c601188b3113e 0x28644e81e10141) (w 0x28442f81090199 0x10141f887a70cce 0x163c09885c1091a 0x150443e836906c6)) (q (w 0x2b407c854b0a9e 0x3134001837106de 0x20b402a88a30e26 0x15601188b3113e) (w 0x21e2050c33912d5 0x58441d80a11736 0x237c44b82e1068e 0x31346a687110dc2))))) (q (q (q (q (w 0xda401183630b1e 0x129465e40a18006 0x389c3d684e701f2 0xcec431851b0212) (w 0x232c46f85b51192 0x163c26f8743106a 0x284204802306d2 0x28646483370006)) (q (w 0x2be4d280af1301 0x3364d2835f0145 0x332056c0ad1a99 0x2b2066c0a10046) (w 0x163c75e84df077a 0x2b419b88de815b 0xc1b7837106d2 0x28606680a10046))) (q (q (w 0x113430e862701b5 0xc141b7837115aa 0x1da446f40ad8b1e 0x187c05684ea819b) (w 0x229c056c58f0212 0x15405080cd1a9a 0x163c00183690046 0x1aa202ac0551192)) (q (w 0x146c26b8def0cc6 0x313405686270812 0x22425286e11036 0x2c0427384eb1266) (w 0x4245ce8c830c3e 0xdc42c784df10f2 0x2894011800306de 0xd6c02a830105a6)))) (q (q (q (w 0xd6c02a40a180aa 0x33619e8d9e815b 0x225c0f080db86c6 0x237c02a89331d52) (w 0x8c0018369015a 0x10f42df40ad8142 0x36c46f40f980de 0x28400183690046)) (q (w 0x55c125826e81b7 0x4c610a82c7067a 0xfe419583091c1d 0x113419e88d9121e) (w 0x244c10a82c70262 0x163c0f08941112e 0xda446f80a100aa 0xd6c06d80230006))) (q (q (w 0x126c369400380aa 0x2860b583428047 0xa4a06dc34d1101 0xc01b80db03de) (w 0x53620a883c8263 0x4c40b5c35b112d 0x144c5bc41319426 0x143c2b7890282e7)) (q (w 0x177c2868da08333 0x4c442e800300da 0x80e3b488808387 0xd5410141c38386) (w 0x33a0e1c1c3112e 0x4dc017840d014a 0x3c4598897b0272 0x29608484a71576)))))) (q (q (q (q (q (w 0x19c2067c5f318e9 0x2942f9816b0e46 0x23b4440837106de 0x4240e1887d18da) (w 0x296001813110ba 0x125c2ee81b30b65 0x126c2f041318892 0x20f2101c4750387)) (q (w 0x126c28c42798942 0xf1a14bc5dd0bb6 0x1ce2160c4b707ce 0x13c427643059d26) (w 0xcae25b83c6861f 0xd460f681db0135 0x16b21bac65f09a1 0x3bec40743bd8a5a))) (q (q (w 0x52a207c821101a 0x2164031826d062e 0x10560a18335075a 0xe9c08d825d0295) (w 0x50c19a84151076 0x106642c83ac882b 0x1a8c136843b80c6 0x10621d3c335074e)) (q (w 0x10540a9806304ba 0xe9c1248941066a 0x97618b83ac82a7 0xcd408d883b1282) (w 0x54e1d3824902a6 0x54c00588730d45 0xe9e32e88ae82a7 0x1f603e84730261)))) (q (q (q (w 0x95c0318859063d 0x52a098c153066a 0x95e19a89e51282 0x35ca20ac9e51429) (w 0x10660a98259066a 0x211418d81430759 0xcd420c86f104ae 0x95a18dc15304ce)) (q (w 0x89c18d4419822e 0x8bc18d444d82a6 0x241420c844d101a 0x143c0aa431b82a6) (w 0xd24653444d83de 0xcd40978efb06b6 0x200c64c4461912a 0x6044a744739a72))) (q (q (w 0x252c0c0c3330ee6 0x54c11789a108c2 0x3bec45a4461912a 0x268422684611156) (w 0x54c19a822b04ae 0x22540138cf10636 0x11340bf889488c3 0xd2449e417f866a)) (q (w 0x5fc0a488ab06b6 0x9c678831b02a6 0x22d20bfc419112a 0x8944d0894b0302) (w 0x60644a8153044e 0x5fc0c089a1101d 0x5fe18d841908c2 0x24ac49a8efb0f29))))) (q (q (q (q (w 0xbac08b8acf148a 0x7aa0c0c895066a 0x216447784a100fa 0x3bec0f788a50be6) (w 0x1f2c49589a1126a 0x225419a882b0416 0x1f60a9825904ce 0x55442c85d30ec1)) (q (w 0x24ac77d81ef114a 0x95c4d0811f126a 0x5fc0c0807d006a 0x99c44a83350636) (w 0x105203ec15304b2 0x198403e417f866a 0x6061c089c080fb 0x46c41d825d04e9))) (q (q (w 0x278c4a0833504ae 0x94c5c1407d80fa 0xddc0a982491282 0x60441d8b5483d7) (w 0x50e0a181eb066a 0xcd4105c1ef02a9 0x249448842538286 0x96477d832484b3)) (q (w 0x25041d482b884b3 0x9d419986c702aa 0x7ac19a81811076 0x6060a982090286) (w 0x9644558359111d 0x183c4d0840f0456 0x7ac44a8153042a 0x94c0bf811701fe)))) (q (q (q (w 0x5540f0818100fa 0x20620f5c143066a 0x8bc41188211d52 0x5540f081eb045a) (w 0x5fc08b833502a6 0x60403e82530286 0x1f408f825680fb 0x4c409f843a80fb)) (q (w 0x54c03e8265066a 0x46c1c5831e80fb 0xcd41228a1111ba 0x4fe124809a8263) (w 0x228a0a1c9610909 0x1f44678143069a 0x5a4514809a8287 0xe2c378832282a7))) (q (q (w 0x28a40a9809b01ba 0x89c684415385d6 0x9f437786f10426 0x91417483351ace) (w 0x18d43498e3682d3 0x314688417f9456 0x232445540c59a6a 0x1f419a88d7069a)) (q (w 0x7ae2f5887c8303 0x28ac129c6350295 0xe2c6b3809b00c6 0x1c3419a811f1572) (w 0x95e0b88b7e823f 0x602129c06304a5 0x28a448a411f823e 0x26a0c0c33516fe))))))) (q (q (q (q (q (q (w 0x2dfc514838b0bd6 0x1a428a4259866a 0x48212ec14f0296 0x245404d8823096e) (w 0x48619a887d03d6 0xfc20bfc33502fd 0x356c35386a10316 0x163c6818e3708ba)) (q (w 0x227c19a88b50c6a 0x47c4aa86ad105a 0x1d8c34f862e8317 0x192408f83f9034e) (w 0x8bc01d42658e0e 0x2b74457426787de 0x99471b80b504ce 0x62c38383230df2))) (q (q (w 0x54428888a30c92 0xc7c11a805d0296 0x47c12c86ad066a 0x94c0a940b5838a) (w 0x208c17583230e0e 0x96419a89eb016a 0x47c26f825c816b 0x2d40bf818b866a)) (q (w 0x265c0c540b584b2 0x92405a887d0242 0xcd412c89eb063e 0x22d43838d66816b) (w 0x48619a812f1a1a 0x22a438389251169 0x228c59f870282ff 0x9ca0c5c4df0806)))) (q (q (q (w 0x208c11780c5027e 0x197c3298a17007e 0x137c19a818b00d2 0x46c08b80ff023e) (w 0x46c090809a818b 0x191c4194121816a 0xc544c889430286 0x45c41684df066a)) (q (w 0x47c06288af0236 0x130a09fc8b5016a 0x228c01cc7e30072 0x250c01f86451066) (w 0x46c41684df066a 0x31468688b5115e 0x4bc05a88a9023e 0x2ac44118121011e))) (q (q (w 0x3fc0bf8117066a 0x4fa062c0b5023e 0x4bc68680c5062e 0x2e12062c8a9016a) (w 0x4863838855182e 0x11cc13686651b19 0x1644090809d00c6 0x3264275869f0b0e)) (q (w 0x237456e83f9046a 0x137c19a88a31286 0x2d408d80ff105a 0x47c3218743115e) (w 0x9146fc413f8cc2 0x144453a84351046 0x9d20a1c063066a 0x228c56e8235059a))))) (q (q (q (q (w 0x137c19a803f0286 0x47c06280b5022e 0x250c0a1c063115e 0x47c05a811b09be) (w 0xef4090417f827e 0x17465a82ab09b6 0x92455886ff1046 0x5fc04d8855170a)) (q (w 0x137c19a8707027e 0x2d408d8117023e 0x237413a40c5818a 0x93a090c249066a) (w 0x100c45188231df6 0xcd4090806900ba 0x2822090c11f09be 0xe2409fc9b71df6))) (q (q (w 0x45c19a812105ce 0x31445a80b50236 0xd8c09f4121823e 0x139c370875105ce) (w 0x163c05a80ff066a 0x31608f80c5116a 0x18c06281430d65 0x46c19a81210136)) (q (w 0x34cc41140c5816a 0x48619a88dd0262 0x45c08d80c50cba 0x95c0f540b5816a) (w 0x144c3b740c5866a 0x54c411413f80d2 0x180419a83a70262 0xe9c09040c5818a)))) (q (q (q (w 0x180406281170236 0x48408d8180818b 0x3140068601074e 0x486153859a818b) (w 0x143c0aa81e316fd 0xf0a098c335016a 0x53c26e811702d2 0x143c19a81e30ae2)) (q (w 0x4c405a8b7f00ba 0x46c0ed814e822f 0x4c403181170136 0x45e05a850f066a) (w 0x343445a80b50bf1 0x8ca08dc12f022e 0x1be43ad875d0b52 0x1c1c05a8b8510aa))) (q (q (w 0x4bc08b8d0d116a 0x2c5c0a5411b8236 0x399c3f188a307f2 0x2374250803f018e) (w 0x129c26f83351286 0x343445a811f1152 0x234062812f022e 0x2d408d81ed00c6)) (q (w 0x2d631a81f680c7 0x1772062c3cb1389 0x4fa08bc5a10ac6 0x2a44208411b8cc2) (w 0x4fe2808a388263 0x23f20a1c1a90a75 0x1e241da414b95d6 0x1dcc6db41538be6)))))) (q (q (q (q (q (w 0x5fe2b38a7e82d3 0x23fa0c0c1b30779 0x12470d418b896e 0x1bc27e843c8093) (w 0x162c38d8c071b56 0x7162fc87448353 0x22a0edc5f71095 0xb0426e408b81fa)) (q (w 0xcb447f82fa83d7 0x8f20fbc4b705be 0x8ce314862d0542 0x3272122c5f90851) (w 0x2e8c0c8424f8a02 0x1e242ee4253846a 0xcba12bc76d0c36 0x17cc3c542598be6))) (q (q (w 0x996733843684bb 0x30fa133c7231121 0x144c004426d85b6 0x20ec5b242738936) (w 0x161c13c85dc8557 0x11ea13cc363163a 0x1c5c0bb42b981c2 0xdc63e42c18e2a)) (q (w 0xc562c38bba85d3 0x185218bc8bf0e01 0x1c0218dc047004a 0xbf2192c5f705da) (w 0xcce26d8a2d1ae2 0x106a1c0c7c10289 0xb643c1842500a2 0x1f7c6f4830b07fe)))) (q (q (q (w 0x1d3c0bb82a10d4e 0xc5e6836f0b16 0x31426c43898c96 0xea619d810e818b) (w 0x4140cb8593033d 0x65e01b873a820b 0xc320cfc67d0e75 0x36820c7c18f06ce)) (q (w 0x19a462343bd8ac6 0x104623a8582881f 0x1dcc2b785ed0405 0x6b60d685ac882b) (w 0x144c10544198a6e 0x6ec1b881048417 0x3440c6815a820b 0x120412f8bcb0f6e))) (q (q (w 0xb4c3f0800081a3 0x6360e0854d01e2 0x6ee39582ed14e5 0x23da1b8c4b30a35) (w 0x136c478841b896e 0x2fec11585ee8853 0x10ee2be82e105fa 0x2a4426d86f71db9)) (q (w 0xdc3a0443d8afa 0x182a226cc1f08da 0xdc4d6445d843e 0x22742be843d089a) (w 0x1dcc4d6443b8876 0x137221dc43b0e46 0x22aa1b8c4db06e2 0x230202ac89b00aa))))) (q (q (q (q (w 0x2f92056c92b015a 0x227221ec8d50ee6 0x37ac45b444d806e 0x11ce11381da88c3) (w 0x1c7c390899909b5 0x10ec21e44858dee 0x10f672c84a28877 0x1d7a247c1d70fd5)) (q (w 0x30b407a44938f3a 0x1a24340864b07a2 0x13461518a4a894b 0x132425584a90901) (w 0x192c4eb860689c7 0x357423b44e58bca 0x13a40cd8bba88ef 0x1f14257808909db))) (q (q (w 0xa8402282330e9a 0x103a044c3f90c52 0xa345cc44f1895e 0x29a46aa4515851e) (w 0x1ffc21f86ab0abe 0xa9c18e825f102a 0xc246df81a28a33 0x12bc3bf874d12b2)) (q (w 0xc261fc8bbb09d6 0x1ff418184f10f05 0x35740e6855f073e 0xa843df81a3047a) (w 0x103c16d80888607 0x1dfc2af84af1aba 0xc242c883030fb2 0x2e6410c83d50a2a)))) (q (q (q (w 0x2b7415085190d02 0xf3c1fc8629163e 0x11427283bb07a2 0x2261aa864b0bca) (w 0xb6e2468ccd0161 0x316c3f980d5081d 0x37da06ac40b0466 0x16fc1cf819d04b6)) (q (w 0x167406a85ba8607 0x10fc0a2880b0f82 0x3574181839d037a 0x1143ec877f0abe) (w 0x68a06ac6a10776 0x8ca181c1bd039a 0x6741b385c10816 0x68c2ce82da833b))) (q (q (w 0x2014181839f033a 0x86414880d50f7e 0x11434086a11732 0xd5428a83d50bca) (w 0xf44044864b079e 0x157c23b40d589ca 0xc0c3ff86ab073e 0x354153831d102a)) (q (w 0xf442f280450a2a 0x13941dd83cf06aa 0x14842e040d58c96 0xc266ae848d05b7) (w 0xd9e40b84070d55 0x102c37581ff17a1 0x16fc2e085250a46 0x192c2f2858d033a))))))))) (q (q (q (q (q (q (q (q (w 0x2f440ff8232873b 0x1704291840b0dd6 0x1d2c3a383690b7e 0xd9c3e0839d139a) (w 0xc2422085e5008a 0x14541cf43098c96 0x262184c4e50612 0x7344e6858b0e36)) (q (w 0x3542208309037a 0x26632585e5008a 0x16ea06ac58b1925 0x8f2184c5290a4a) (w 0x16ea1b3c1ff18b6 0x37da1cec5270a46 0x170c2dd81bd087e 0xa9c38a87190abe))) (q (q (w 0x2e62184c7d90612 0x101e340866d0512 0xd9c375839d054e 0x102c184862b07aa) (w 0xf3c04480990c52 0x11427283bb07a2 0x101a1b3c64b0bca 0xb6c2e144078bca)) (q (w 0x6f40e6814485b7 0x1f1c203825f05b6 0x11418483670f82 0x2241e783d10776) (w 0x179404c86290816 0x68a0dec64b09ca 0xa441cf80b1033a 0x1a045cc82190a2a)))) (q (q (q (w 0xd542af87ff063a 0x1efc18185c305b6 0x18a4205840d037a 0x179432580450132) (w 0x13941e783d10776 0x2c677488608133 0x217c42e857d0851 0x3a120cec87910de)) (q (w 0xc4418580d318b6 0x67408f80b10476 0xeec0228355069a 0xe7c0e5808307aa) (w 0x26415e85e509a2 0x13941e583d10112 0x1672041c3530c96 0x8f456e862b0d42))) (q (q (w 0xfc43408b990432 0x5143e0825b1016 0x2262f2864b008a 0x2663408689054d) (w 0x11f2058c50112b5 0x2dcc344842109da 0x1143148603082e 0x20c1fc85e50c96)) (q (w 0x179431482a10432 0x297456e83f90c96 0x3c044e283f90c96 0x51647988b281a7) (w 0x33ca0cec7730585 0x86a0dec67d0796 0x23820e6c49b01fa 0x86e45b88d70006))))) (q (q (q (q (w 0xb5212dc3c30c29 0x1d6a037c06f1b56 0x15e44f9425f8552 0xaf63488eb28553) (w 0x2a22161c06d10bd 0x15541e042d58e52 0x313c14e430381c2 0x644320430987f2)) (q (w 0x1c8c235409f813e 0x22bc32588a286cf 0x102e1a88008880f 0x103624d85f90bad) (w 0xc9a20bc3551139 0x38ca193cbb90aee 0x1602193c3270ae6 0x29a210c44708a2))) (q (q (w 0x23c05f843f840e 0x24aa05fc4a31bf2 0xf22235c87100da 0x1b443a4477849a) (w 0x4400c83c488fb 0x100c04944d18036 0x1396312825102de 0xd9a276c2cf0dad)) (q (w 0x13c62fd8c7d1d9a 0x28ea28cc565064d 0x282290c109197e 0x15e469240a186f6) (w 0x102e24d840a8a47 0xcac201863903b5 0x30820edc4b3096e 0x1a6404045258a1a)))) (q (q (q (w 0x1d9c4b885278d22 0x217c42e8af30e46 0x42c1cc834d06a6 0x402085c35510f2) (w 0x18da080c3d71666 0x15cc731452981fa 0x119634b84648aa7 0xfe45004581804a)) (q (w 0x154e2b185528b07 0x163621b8507007d 0x14342a986911355 0x164e24b87ee8b23) (w 0x1cea2c8c59119cd 0x1a442b9886d0a1a 0x154e28687990aa6 0x166e24d80fd0b45))) (q (q (w 0x218a2d1c79b0f1d 0x129461e45ad8216 0x3d632583d101ea 0xcdc4d28993160d) (w 0x29940d687628b67 0x168e25685a2835b 0xb845be85ff0695 0x37546cd8e628b6b)) (q (w 0xa122e9c7730e46 0x2df41a583790422 0x115439182e116a2 0x1c8c4a385330a5e) (w 0xf8c2ae42118ba6 0x15763d688a887c7 0x174e2b185a10819 0x17ae42e8109111d)))))) (q (q (q (q (q (w 0x161c2d382ab0ea1 0x47c45b42ab8be6 0x17b61e184d88b4f 0xa8e15082a313e1) (w 0xcf404a81d91275 0x90c13f821283b3 0xbc06842138bfa 0x1b8438c84cd17fe)) (q (w 0xcdc2d1402f81e2 0x636001818c81a3 0x90e1b187ab1079 0x9fe66183f70f09) (w 0xd12070c0e11629 0x1c143bb44cd8e46 0x17be2b586588b47 0xc2223ec47d11b5))) (q (q (w 0x7ac26b43098bca 0x44413886683d7 0x3bc56045f18032 0x11f449740ef87b2) (w 0x2304036886088fb 0x39426545fb916e 0x158c5e045ff8956 0x1a6c2b98a0c8c0f)) (q (w 0x17c600d85f08c13 0x29bc3f180391a55 0x127c5ab4039811a 0x10fe21f82748c33) (w 0x24ca063c265018d 0x17c2132c87900da 0x36b2291cd8f0a46 0x187641e861b83e2)))) (q (q (q (w 0x187e1cc82d3106d 0x54a311c135103d 0xb2c32e83310062 0x189e24b8c6e8063) (w 0x253c42683591131 0x2ada29ac5351112 0x67442e861f043e 0x1dcc3b4887d13be)) (q (w 0x5ac0cecea51126 0x5ac02f887c82d7 0x1a1c44b405f9132 0xb9440c4629833a) (w 0x33f417f82f90462 0x21f4314c6291126 0x2e4c12e462d82d6 0x67444b805f0e26))) (q (q (w 0x130c443405f8c5a 0x2b2c1bc837b042a 0x2b44449805f1732 0x18b40b5887d05c2) (w 0x17e0b5887d066e 0x1b442e8ee516fd 0x17c0cec88102d7 0x381c10f889280bf)) (q (w 0x217407882f3042a 0x22043b4887d05a6 0xde60b588810692 0x5bc44c80a5111d) (w 0x2254440437b82f2 0x17c1bc887f02d6 0x128441e825c82d7 0x54a1bcc5f30db6))))) (q (q (q (q (w 0x1a7c14d874f06c6 0x17c0ab83790e26 0x54e0b588970596 0x54c19b835b10f9) (w 0x18a20a9c16b112e 0x2e4c1ad887d066e 0x5ac44b871302a6 0x1343b682d482a7)) (q (w 0x17c0a9889902f2 0x195c450405f833a 0x54e07e80690116 0x24720b5c4b305e9) (w 0x2944478afb0666 0x8b46f68ce71132 0x291c02f888d05fa 0x95411586250656))) (q (q (w 0x55c02f888d05fa 0xb84196887f06f6 0x268a0cec881015e 0x1c3c447869f13ee) (w 0x22641bd8369014a 0xcb40ab87bb10fe 0x2bc0ce824d05c6 0x676440805f111a)) (q (w 0x6760ce8b7f1101 0x2022126c7650d99 0xd5444b82fd0dfa 0x220406d887d045a) (w 0x2834348867481b7 0x1a1c692889685ab 0xbd606d88930cfa 0x291c16ac76505a9)))) (q (q (q (w 0xde628f853d1102 0x1f6c3fe83550abd 0x8841bdc45f07b6 0x17c04186050c06) (w 0x6742f286451102 0x310a1edc0db1126 0x1e0c1198669095e 0x1ff475f87ed0f82)) (q (w 0xf7c2ad8409111e 0xf2c22f837b049e 0x181430185b70432 0x17c44688831052) (w 0x6742f286451102 0xf6c29e80db1126 0x8ce29e837905ea 0xd5444b871d0ef9))) (q (q (w 0xb52127c88100be 0x225c02f888d02fe 0x191430183cb06aa 0x36c449819d0bca) (w 0x2a427042d59102 0x72c09d85c308b6 0xb54288885d0bd6 0x180c119805f111a)) (q (w 0x179432286050442 0x224c0ce8083110e 0xb56127888101b6 0x85416a89ef10fd) (w 0x21f42f286450c0a 0x36c449819d1be2 0x22340418887123e 0x93c30183cb00be))))))) (q (q (q (q (q (q (w 0x6742f286451102 0x223216ac0db1126 0x13ba17ac05f125a 0x170c2df845b0b12) (w 0x72c1d4885c86f3 0xdee02f888d036a 0xde4447850305e9 0xb5471c866306f6)) (q (w 0x180c43e82210796 0x19144418df10c0a 0x67404188870bca 0x224c119824f06aa) (w 0x17c446888101b6 0x8cc33e820e8467 0x22041aa88970e3a 0x1a467680b4841f))) (q (q (w 0x83c288833b0752 0x221c1a6887d111a 0x674440805f0106 0x2ba05ac0db1126) (w 0x21f41cf8369169e 0x2d442e81cb069a 0x1454440820f1132 0x2d606d8893033a)) (q (w 0x36c44985150339 0x21fc6f58b7e8467 0x83c44c888106d2 0x2204119839f049f) (w 0x223c28085da8467 0x17943a987ed0b0e 0x22341018887049e 0x674286805f0bbe)))) (q (q (q (w 0x83c44c8355112e 0x6d444080db1126 0x22216ac0b50466 0x34c2ca81c7079e) (w 0x143c447885d014a 0x161c0c985db0a02 0x223410188871106 0x225c286805f0bbe)) (q (w 0x220406d889306aa 0x1a9c05a8233036a 0x674107889905aa 0x1d4438887748113) (w 0x93c02f888d0112 0xd5444b80b50a1a 0x226440820f1132 0x2962f9861d04b9))) (q (q (w 0x3872057c337015d 0x2bc04440b58cc2 0x1ebc71c83d2815f 0x1dcc02f888d0e3e) (w 0x38e206dc089112e 0x36c39d873d0d22 0x225c3b9805f111a 0x2bc43e405f8112)) (q (w 0x7a402fc05f06b6 0x11d42cd81c28113 0x36e2b8805e815f 0x4d433f8a8d03b5) (w 0x1c0c0128191008e 0xd6421d805e8327 0x54e0b78152833b 0x12dc63b41c38a16))))) (q (q (q (q (w 0x6720e3c3e5143e 0xcac26b419d869a 0x7a60f1805e83b7 0x26a107cdab0d79) (w 0x39b445642338fc6 0x18cc0b7829f02a6 0x54e28580690cc2 0x912127c7cd0a69)) (q (w 0x129401542458936 0x342a12ec54d0057 0xb56216843507c6 0xbd625985031b01) (w 0x86a1bcc6b1132d 0x111434887431d3a 0x1bfc3798ac7004e 0x19ec0f082e105ce))) (q (q (w 0xa0437c86fd06f2 0x78c3a185af132e 0x235210dc45503a6 0x1a4468688df172a) (w 0x78c0f0812f0436 0x1bf41bc867b0cfa 0x86e4cb82810df2 0x3a741bdcdfd1139)) (q (w 0xf7e0f082e107b7 0x14d44288c530eca 0x265c0ef86f30436 0x92c0ab80908437) (w 0x86c1f1c6f30dfa 0x23c210dc99706f2 0x195400883ed0af6 0x2b1c6a185050b62)))) (q (q (q (w 0x1bfc09785351a1a 0x78e10d81e303a6 0x258a1bcc4171165 0x78c37c86f30eca) (w 0xd463c81df03a6 0x1bf40088167030e 0x1be4671821b1cfe 0xb8473f8da1089a)) (q (w 0xd61ef821b03c2 0x35220e9c29b07c5 0x14d20f1c83d067e 0x25c439d87651a1a) (w 0x329474c80110d22 0xde210dc6f9025e 0xd6c487433f9bb6 0xe64170833e87bf))) (q (q (w 0x22a210dc0350436 0x5c428c43e386b6 0x10ee170837a87db 0xd421d81e30199) (w 0xb8422641e38436 0x10ec60e873a8877 0x78c01a8ca50df2 0xd4149821b8436)) (q (w 0xd60f1821b0ee6 0xd6c44283491219 0xbbc17680351046 0x97c241403585c2) (w 0x15cc36c80c1161e 0x366a060c50d0d32 0x38aa0f1c71d0a1a 0x349210dc5630ae6)))))) (q (q (q (q (q (w 0x6e638e8c210372 0x7e40dc81e30435 0x6e6286871d0b46 0x14342d485c70fdd) (w 0xa4e3488d250d22 0xa4c71586990b25 0x16a4286871d0b46 0x11ac46b42938b42)) (q (w 0x30436c85131076 0x16a42d08e2b0d32 0x126c286871d0b46 0x235c289846a8183) (w 0x86c0608257081a 0x126c286871d0b46 0x306260849b147e 0x30448382930371))) (q (q (w 0x306286871d0b46 0x181a0dcc3d101a5 0x1c7428685250c12 0x15cc5e0425783c6) (w 0xd2667382938ac6 0x123c206c35300bd 0x78c34c85f1022e 0x10ee428808f0a1a)) (q (w 0x10ec29187b90e81 0x177221dc1e30a1a 0x10ec28781ed0f72 0x10ee42881e30a1a) (w 0x2f0c17082851d71 0x6400d871d069e 0x45c2bb8573064e 0x1b42a981ed0bba)))) (q (q (q (w 0x14340f1872f0876 0x11e221dc851011e 0x18ac467830700a2 0x30446b869f0a0e) (w 0x17ec09b813d0212 0xd8c26080eb071a 0x19142f288cb013a 0x14340fc825711b6)) (q (w 0x14602f85910e3a 0x123c028877511a9 0xa4c2ee81b503da 0x78c428808f0876) (w 0x7ea028c71d0a1a 0x1fb404d88cf0176 0x19f435f8af50342 0x28342f286451782))) (q (q (w 0x236c46b85dd161e 0xfc0f182570526 0x1bc438e850d03f2 0x339a05dc6b70d3e) (w 0x222c5e140c18b9e 0xc9c00c8a9d069e 0x177408b85770ae6 0x78c397808d0182)) (q (w 0x14343ae875f0176 0x30638e8051038a 0x1fb440485e51cb9 0x144c1a787811786) (w 0x15cc193821b0be2 0x78c39785dd022e 0x45e38e850d03f2 0x684587853b0be1))))) (q (q (q (q (w 0x26c08b85cf06a2 0x1a7c35b80bb0182 0x1d743af8adb0de2 0x1c742868051038a) (w 0x6e472e405183c6 0x1442e68ce68177 0x1442e2874080a3 0x2ec0fa40c18a1a)) (q (w 0x144c28787b1072e 0x38ac2f883c9078a 0x307400d80110032 0x171461080c10d32) (w 0x143402885a50b42 0x7d2028c1e30e3a 0x4400c83c9078a 0x14340fc85a10036))) (q (q (w 0x30634c81e30e3a 0x78c72e856319cd 0x2e6408bc6990d2a 0x46a0d0c0c10cfa) (w 0x4400c85f1078a 0x78c2e981b98036 0x2b2c3c08552838b 0x1684474855d00da)) (q (w 0x20aa0f6c71d0a1a 0x643d8882f1596 0x7140f6801b0022 0x1440f181a1043e) (w 0x30408b86990cfa 0x3492060c1e30692 0x349208bc0c10ac6 0x184472e41a18182)))) (q (q (q (w 0x2432483090d92 0x86c20583510f62 0x1443ac84f50d6e 0xf0c1e38bc10be2) (w 0x6c00c83c50792 0x30412688e70022 0x14340fc81e3022e 0x2ea0e2c1a10e3a)) (q (w 0x4400c83c91012 0xc9c1a78bc30036 0x1ec205dc8e70e5e 0x1c1410d80bb0372) (w 0x14340fc81a1038a 0x1c74060824d1782 0x1fba05dc1e3022e 0x3042d4850d0eaa))) (q (q (w 0x1b620dcc0bb0b8e 0xc520e2c6b704be 0x239c2d28e2b094e 0x71421787b1049a) (w 0x143438e80c10372 0xf1405d85a90b8e 0x6400d80110786 0x45c0288bc10be2)) (q (w 0x349406086b903c6 0x15cc0d040518182 0x2ee527805180a2 0xc9c1ac80d11785) (w 0x1440f185630e5e 0x672028c0bb0d32 0x14439e40bb956e 0x38fa028c50d0e3a)))))))) (q (q (q (q (q (q (w 0x10b2060c56f0a1e 0x1ec424d80fd0a26 0x19f410f826114d6 0x641e183c51792) (w 0x3041cb801b0022 0xce46d640c18d32 0x1a6428680c11786 0x2c1c5e140c183de)) (q (w 0x19f45358215043e 0x1f4a068c6991792 0x6c00c83c50792 0x155a08bc6990022) (w 0x166c3c481f100d6 0x55c165833702d2 0x87c16980ba82d3 0x344c0b482bd0177))) (q (q (w 0x3042a980d1022e 0x30634c8bc90022 0x2afa068c1ef1675 0x15bc3dc8e5d01d6) (w 0x1d04752853d064e 0xb2c19787b10e5e 0x30406885530a1a 0x304042850d0596)) (q (w 0x306078837e810b 0x45e2f386810c09 0x21aa0d0c2cb065d 0x6e6348844b0bea) (w 0x2140e2c50d0825 0x125c0dc87b0810b 0x37840d086dd1216 0x190c28686490c8a)))) (q (q (q (w 0x1ec20dcc2cb010a 0x125c72e81e38c96 0x14340d086dd0c62 0x288c16580850c86) (w 0x5a441141ed8372 0x46c6898553003a 0xf14325880d0fa6 0x6c008801908ee)) (q (w 0x7b434c8bc9072e 0x46e04281b91446 0x1d0434c81e31791 0x2143218a23082a) (w 0x5a6286811b0ade 0x19146f081a11215 0x15bc63e81690c92 0x216042850d0236))) (q (q (w 0x714040865107a5 0x14429a80850a1a 0x216110854680a3 0x1b4a08dcc450a69) (w 0xef4028416982ae 0x3a445440518a1a 0xb3c36c41a181d6 0x99446f41b98942)) (q (w 0x78e06d813e838b 0x15b454941ed81d2 0x7e6198884083eb 0x243a0fdc56900bd) (w 0xb9c6a0421b80a2 0x95e1f6805e849b 0x13b212fc56b00bd 0xc4634293893e))))) (q (q (q (q (w 0x17cc05742cf927a 0xc1e2b382e8815f 0x8a62fb822913f1 0xc26283859f0011) (w 0xddc6d08dd51bf5 0x1d3a18ac72305ce 0xd8c41e83a10c32 0xa6c1598092864f)) (q (w 0x259a163c2c7075e 0x62402f43498672 0xdfe37c82fc869f 0xef625a850f1085) (w 0x3421e9c43d0da5 0x6e2068c2cb0be6 0x14f434f8b8d0cfa 0xaac1b185dd0e9e))) (q (q (w 0x17cc25081f109ee 0x1a2c39941b98e26 0x1be457641f18aaa 0xfb62d285348557) (w 0x126c122811b0dad 0x4ec2438b5a8237 0xd842c380ff0b82 0x12cc07e84f3053e)) (q (w 0x1bec0fa413b8a06 0x3bb453c84d10d6a 0x11d41f2849b0cb6 0x17e429a41f58822) (w 0x149c490840c848b 0x161c2c7891d1256 0x72c2e185c10a7a 0x24cc1cc8d0d00a2)))) (q (q (q (w 0xda46f588c08823 0x10be178849c882b 0x1454519815710c9 0xaec15785270102) (w 0x72c217892f073e 0x105450e810b19c6 0x121c391839905c2 0x804499840d0822)) (q (w 0x8061aa893300a2 0x24cc3b2834d0ab9 0x806100853506aa 0x29ba157c35d1151) (w 0x228c3b282bd11ba 0x85411788af13c2 0xaee10083551166 0xc3407d847f0225))) (q (q (w 0x132437484ab031e 0xec1e584cf159a 0xd8c42880590576 0xd42f7801f02e2) (w 0x804036885f1d8e 0x226c1aa88b30a7a 0x1d8c1878700803f 0x1d94249403b8e0a)) (q (w 0x7c02cc4cd164a 0xd42f7800f0e46 0x804036885f1d8e 0x26a00fc3551166) (w 0x19e414081ad0076 0xe344ec89f5164a 0x1c8c73f801f0e0e 0x22cc763800f006a)))))) (q (q (q (q (q (w 0x804036885f06aa 0x77c4288058803f 0x3c391801f0312 0x22cc76380350bde) (w 0x804036885f06aa 0x3c3e78534801f 0x58449f400f8402 0x14d442889f5099a)) (q (w 0x1e403a8bc31a1a 0xd5445985ef001e 0x804036885f006a 0x1d9415e8dc2801f) (w 0x17f41e4401f88aa 0xee1a5867b02c6 0x2dc1aa801f1165 0x343429a809b0172))) (q (q (w 0x2f0a00fc20100da 0xd54459801f0bde 0x804036885f006a 0x208a00fc09b00ee) (w 0x1662668e7504fa 0x23c686853510a2 0x804036885f006a 0x3434428853480eb)) (q (w 0x7c046816113ea 0xd41aa88b300ea 0x3c100806d10be 0xa0c0c28eb2803f) (w 0x343429a8e751046 0x7c01a84cd001e 0x22cc036885f132e 0x22ca03ac20106aa)))) (q (q (q (w 0x343429a83551a4a 0x1d403bc20100da 0x39d44118283012e 0x343429a800f099a) (w 0x804036885f006a 0x1da03ac3551166 0xd54459857f0d32 0xd5434888b280ef)) (q (w 0x14d4357803a80f3 0x1e4100806d1a1a 0x1c8c03b8bc3133a 0x7c4cb8185001e) (w 0xd54459885f006a 0x7e100806d00ea 0x14d400f838f00b1 0xd41aa88b31a1a))) (q (q (w 0x3c100806d10be 0x20c2007c34d081a 0x7e02080431602 0x34c201ac44b0d69) (w 0x3c2a9403b892e 0x14d2020c20100da 0x123c02f40438b42 0x1c0c26f840280b3)) (q (w 0x27440e34075823e 0x1e602888de80ef 0x80204bc20111a9 0xb7c38440b78f9e) (w 0x3ee3868b8a8173 0x35ba089c22f07d1 0xb34537411f8cb6 0x6260ab8556830b))))) (q (q (q (q (w 0x2d20c7c2cb04b1 0x1cb425e40b5859a 0x71e389874e835b 0x102a0efc4b71091) (w 0x11c2c042598a26 0xa0e1dd84ee8503 0x27a15dc95d11a5 0x1554080409f80ea)) (q (w 0xc603e80308203 0x16d2187c36f1d3d 0x17942db43e98e46 0xe616680388817) (w 0x138a0e8cbe903a1 0x3f408d42cd985a 0x1600280068237 0x2612003c71d0a69))) (q (q (w 0x1ca429a440d8a06 0x105638385348823 0x14d2217c7050a69 0x1c9c29a443b8e4a) (w 0x5e60bc8534887b 0x14d2222c7650a69 0xe3429a444d8eda 0x116e3ab8534871b)) (q (w 0x14d2026c04d0a69 0x1adc29a445f8d5e 0xe0e1c1853488d7 0x14d21bec37d0a69) (w 0xe5429a447f8b56 0xe4e1c98534872b 0x14d21c2c3850a69 0xe4429a4387870e)))) (q (q (w 0xe3e1c785348723 0x14d2241c6bb0a69 0x16a429a448f895a 0x12763af85348927) (w 0x14d2252c75b0a69 0x1d6429a44ad8eba 0xa63a18028897b 0x16ba261c7430b61)) (w 0x58c02f44cd8e86 0x5860b0805e82c7 0xb3c16700bd 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2028481146727829771642927361236998),(1,69825498636343),(2,17780534069264881301672475809391337476),(3,16980598910),(4,9445732883617782431840),(5,140750441865376),(7,116560312934465),(8,128657491853445),(9,1153051262348558529),(10,55529028624404),(11,1794195),(12,128657491853459),(13,128657491853475),(14,454910295300022297),(15,12214247431),(16,855785096552530022),(17,9445804952208547586144),(18,15638241382),(19,13423403111),(20,1076488965479981159),(21,30528771529025054149156870),(23,1416264753986758792032865923985313460941692934),(24,8449509611800073003104),(26,1044961022799683789),(27,17249050677),(28,633894216708157554253261815953),(29,9445777913566004117600),(30,124806248095906),(31,14362927207),(32,1139527266038120513),(33,122610244370528),(34,57181517660167),(35,15369789542),(36,1108014715043725414),(37,135805726679142),(38,16040050790),(40,2072672),(42,7896026217644439642164),(43,1188989885118226436),(44,95668316930076),(45,8560320680631121092741),(47,1277980),(49,824257698123489332),(50,3800421132487614685207),(53,900803498022609028),(54,5704785945),(55,172883715272948066174305816511253284372486),(57,38387933104198906747781140),(58,1031434278112796774),(59,125908377215129),(60,105561438552128),(61,9076870068534930620518),(62,12953510041),(64,9335106463470297022591),(65,463926293466521665),(66,32946955232161787170406406),(67,130857253134438),(68,106113677393948),(69,118210990202982),(72,9076870068534930358374),(73,1071984267951915110),(75,14228652116),(76,1769974583719051330),(77,11678236816),(79,9076829518543279546470),(80,120409476645023),(81,1135008273315020924),(82,12953518176),(83,819750800901554279),(85,130306959990909),(86,7896161326732772384852),(87,8117526769666704064608),(88,9076798001594171441248),(90,140753461911697),(91,14228119617),(92,104465887043686),(93,1139466234753359897),(94,70125077064031577861980292),(95,4706036548646205154048640669245537),(96,77380587570733809074995225),(98,7969952822018790170660),(99,38552236802006370609541773780141088904),(102,106115624075417),(103,106115624075360),(104,12953264224),(105,3800484190580187365441),(106,69826371133531),(107,100067035111527),(108,9224335911640584355991),(109,121510329843740),(112,382836206574133256),(119,3837377677625611460613),(122,250091696365786758239549104134),(124,1967626492089252924174547663650822),(125,968378385838825619),(126,15638012006),(128,68726255427661),(130,572010482681241625),(131,68726658211932),(133,83571407069208),(134,125909249630341),(135,959377233897848985),(136,105565264224320),(137,129757741654149),(138,138550612820022),(139,58830852235300),(141,71334039741081364019806302),(143,125907840344228),(144,311992929976338370547667189790),(146,968378385771700371),(147,7932955736791659724959),(148,819742003801809042),(149,963857191877664914),(150,963870386419859607),(152,1067478470710960324),(153,163424709612943488351884935172),(154,16577388646),(157,64987622022541325113753625),(159,120960709206112),(160,31133492715769044853112836),(161,75566055071195379098968215),(162,810716106943004696),(163,55617266225325539949559876),(164,963869837133758550),(165,74658179952714309864571032),(166,118760209375385),(169,968384433689403494),(171,1908838),(174,1482789),(175,905324692453490846),(176,10671579164),(177,10403078172),(178,125906229338259),(179,14698111004),(180,1153052362329948262),(181,968391031363125350),(182,9224425985282399314074),(183,16577650790),(185,905324690909896800),(187,1783483732595408962),(188,16576921702),(189,986380137414033510),(190,38387232159450402956763158),(191,1139531116745236676),(192,1004424227301351521),(194,140753327693969),(196,101166814920806),(197,117112149811365),(198,2576106205723492392370349476618246),(199,129755862540384),(200,12282290278),(201,1126025815219691622),(203,139105000063029),(204,1139527813981954144),(206,16979230773),(207,140754468946029),(208,954862078995406869),(209,1765436344710070278),(212,2576106207840035049013672077885446),(214,135255098613907),(219,247715023881969684),(220,7932969226146306564192),(221,15772139683),(222,1139531666298871877),(225,968384431071985766),(226,1135023667216056444),(227,69827377872958),(230,968384433957421152),(232,237703832053142425012367704084),(233,12013920358),(235,88521357631584),(236,972895729965326489),(237,990910679572824196),(238,106113677910112),(239,8412706206641256816736),(241,118211794960412),(243,88521223315552),(244,88520954478620),(245,990910679573143714),(246,7933059271195852218389),(247,106113677860960),(248,68727664713805),(250,125908377215072),(251,117112149827765),(252,968380035039117456),(253,121510733455388),(256,14227767361),(257,9445723874768790487136),(259,1044936280432205960),(261,7416460413524660781152),(262,15704875175),(263,119688342164343195070939230),(264,9335160492920386289688),(265,1058443780712333475),(269,109959485063240),(276,8560320691627378516131),(281,905332389907382430),(286,1324087980348203042),(287,1324114368627269666),(288,116561655931021),(289,477902585172369931653653667844),(290,17248010336),(291,11208515686),(293,11745419366),(294,1108009767845642423),(295,9445858986051112845408),(296,16040943718),(297,824250548412547173),(299,1053963817161850908),(300,9445732875369163464800),(301,70126147164337937719640196),(302,30528955996465791244673030),(303,139103053766684),(304,486444290798067748),(306,1135023664531472449),(307,9335160512713541959782),(310,549493036313665555),(313,9445732875368223940704),(316,633891798155496993303129202784),(319,70122383470058209267867673),(320,1153052361860161638),(321,32039855012065095822385156),(323,1135008823070654518),(329,8781713156154645291153),(331,633892403614634591978979000416),(333,16040452198),(334,463922444504834121),(335,118210990497894),(337,61026586763311),(338,140750441922741),(339,1769972933713297474),(340,1139548158974075073),(341,1130507972424163494),(342,1135006622973837436),(343,954862085438341149),(348,141574247968184522471087592073047790632964),(349,7969952816526668505266),(350,1139541012483833908),(352,1783494180170465346),(353,810731501515186228),(355,77379812636405309854048358),(358,262471096758640558237613604868),(359,9298122883533953269857),(360,139103590187110),(362,42540427933787177558455062218501857478),(363,29319845709387882234544132),(365,53332421509152),(366,130299040931876),(372,139103590645813),(378,125908511531209),(385,20771236202649517957442891528949252100),(386,633901773896568263125324570660),(387,1139536614504702005),(388,77379333097628834548940896),(391,69822679752751),(393,131404995551334),(394,77380587615851728361414818),(395,9224480046622621450372),(397,125907236061286),(398,1806001730732261442),(399,855785096552431766),(402,1126035162142490787),(403,633895425228112766615583449210),(404,3763460089245669318690),(405,117112149655684),(407,1153051260469248096),(409,586852495510515058780119933106),(415,138551351476289),(417,12752076954),(420,140750441848985),(423,120957017620508),(424,95668317397088),(432,7969961829224621981798),(434,1031442525658071142),(435,9445872502353325260902),(440,8117526769117149986913),(441,1031441426146426982),(442,1031445275242733732),(444,138551351476276),(445,138551351476288),(446,12953575550),(447,16845807780),(448,1328587180855132166),(449,106115691372670),(450,106115691307134),(451,106115691176062),(452,11602029736067659326807038243826720089420366741510),(454,12819292286),(455,12819226750),(456,12819095678),(457,105015642808446),(458,105015642677374),(459,1139541012484096084),(462,53332421533776),(467,128105185050676),(468,959377233696522393),(476,89070240825411),(478,120410818682976),(479,116558433640501),(480,30529029805961730265759748),(481,108312768168068),(482,109412279795844),(483,116009349562500),(484,124805442584708),(489,77380034168492422027870305),(493,16913006772),(494,163421989087109479419942584324),(495,138551887462453),(497,116560313163860),(500,76473634915645736308916327),(502,122609975935072),(504,262470491963644309505084358662),(505,1026932878649892996),(506,1026937276964839556),(509,179226167279687),(510,179227241021511),(511,179227241136199),(512,129757741342822),(513,14362935495),(514,14462819345579271913478),(515,1026930678283706420),(517,486445941273698309),(518,9076798001594171465878),(519,61030076661810),(520,2056318),(521,17181941995),(522,16577388670),(523,105565196886068),(524,122609909063777),(525,117112149811378),(526,4371118938472626196593694367759398139850702852),(528,76170481051454408871673953),(529,15053020599040051159106),(530,262473817026188621641226010630),(532,120960574849205),(533,16577372324),(535,16577650814),(537,9445732885817342435424),(540,544517586435401577992574348369483201396754),(541,16846250110),(542,16846119038),(543,70124486759219518130684007),(545,1482915),(546,17249050750),(547,112710814679172),(550,17248559230),(551,17181941996),(552,120407396073604),(553,129203489095812),(555,314473947251642101741538902022),(557,131406606360702),(558,486445941139210293),(559,16040943742),(560,105565263495222),(562,9445804950009323208909),(564,1153052362061488304),(565,16040452222),(567,9445872505653202387046),(569,125908377215139),(570,119311307448416),(571,124804368728166),(572,255035597656455968619560566788),(573,2109620689871344523598971118075908),(574,1026937276159164516),(575,122610245099646),(576,262470491963644302907209203716),(577,131407411535998),(578,1139548709199716553),(581,8560118013149794566307),(583,141300197212256),(584,1837537374759501890),(585,122606217838688),(587,14027432032),(589,14027399264),(590,1153052361390276734),(592,14026940512),(593,941364485729419361),(594,9445859000902036734078),(598,9445859000900962992254),(600,14647120165776485146642),(606,9445859000902036996222),(607,9445872513890881675300),(609,1004420375252033633),(610,3837377677628765667349),(614,1004422574275289185),(616,128657491853511),(626,1058473469204021350),(632,9445872505103245181030),(633,999917329072070758),(636,9224389965831564861542),(638,572024229395660831),(640,119311441764448),(643,119311441666144),(644,119311441272928),(647,119311307055200),(649,119310501748832),(650,6913040433),(651,977398781111894113),(653,977398780306587745),(654,977397680794959969),(656,16949421726364764853336067889973862406),(659,1139541012483932287),(660,1071980970558169190),(661,563001636575420442),(668,1135006622973837377),(673,572010485097168925),(681,139098422247448),(686,140751716122676),(688,121510733455456),(690,121510732996704),(694,121510330736736),(698,121509793472608),(705,495452590638293065),(706,8560320698775345209508),(710,574467049787523849988632010848),(716,124256559333539),(718,12913288357382577635358),(723,864775246866546742),(726,105563317854232),(729,106115020029976),(739,122610379268192),(740,122610378874976),(741,122610110439520),(742,121510599204960),(744,141302076547168),(746,141301808111712),(747,9445732885817342951520),(748,8191345279406278180960),(749,9445732885817342558304),(750,9445732885816805687392),(752,9445723876418527690848),(758,7969952822022749962372),(760,1053962173263577153),(761,17248559200),(765,954868686333870134),(767,50583239368723),(774,1062975420436652134),(775,110513871962265),(779,130855172620390),(781,1153027619828146272),(783,869294787197820956),(784,129757741351014),(785,15772082278),(787,9445777926760680521824),(793,129207046316134),(795,8781695138458540515430),(797,1108011415703437414),(798,1071974922304405606),(799,8191322758109136601190),(807,74357387343844552819753062),(809,1031424930250555494),(827,16040419495),(853,1648386740300103726),(869,1031441426146566246),(883,1153052362061512862),(886,8560194570494498078865),(901,1067478471247413351),(920,855784546460942438),(922,7121258423365049032772),(948,1581237),(949,30528955996465790372315142),(952,633895425929192633554361434208),(956,68726389776420),(957,207996898847158477818741964804),(959,14499438098204019703812),(961,14647012050793696116740),(962,574464024742419781414476505113),(963,14794586003383372529668),(964,106114550341728),(968,77378632022257240939659288),(970,12953509984),(971,3350793),(975,391858252256043027),(976,1108014716520284262),(977,76473634906638538261954662),(978,77380587633865029775368294),(980,116560379936792),(982,140751716917332),(984,1053962173263970376),(985,9445732883618118344800),(990,3350817),(992,3252519),(993,110513872101478),(1000,609131789255712101706524459154),(1001,124258102992998),(1002,89070240825351),(1003,1126006021661474960),(1009,110514207752337),(1010,38387896264766051968630826),(1011,9334782164709875376193),(1014,495452590436966473),(1018,99517815881782),(1020,972888033585070176),(1027,900825485637623872),(1028,139103590695093),(1033,1026909785281298532),(1040,963859390498111574),(1041,810737003167514676),(1042,3579051173862111911956),(1049,311992325771710000214114377734),(1051,100059853537308),(1052,864780198695960640),(1053,12953460894),(1054,12953575568),(1058,8412688192243150422181),(1059,106115086336028),(1069,8191327264458147430550),(1075,729666712316706840),(1081,106114751668377),(1083,120411020501088),(1085,9224480046622352777363),(1090,1134996176338190460),(1093,139100973080730),(1098,12953509990),(1104,70125667436400930001584260),(1107,101716972797976),(1112,120960574709892),(1116,1139532766214004890),(1119,14698307716),(1121,125909316288644),(1124,1507509),(1126,8449581680388824539300),(1132,905324691983728793),(1134,1450142),(1138,108314177724548),(1139,1053962173800874068),(1141,69825498669118),(1142,34088551882774),(1148,1416263395516071695166875080784786096824303620),(1150,16577446042),(1151,116010624786578),(1166,16980476124),(1172,125357748953229),(1181,7969961814929158963353),(1184,106114550341785),(1190,454892702778204165),(1192,16577396917),(1198,117112149835957),(1204,109964048703560),(1207,16980345025),(1209,108312969625746),(1210,9445602261634255102097),(1212,71335183583358810579746910),(1213,30240126828564),(1214,57181383442481),(1219,572010485164728352),(1220,1044936279761035409),(1222,109963243397192),(1228,1053962173867958469),(1229,12148048025),(1233,9224389968582357172326),(1234,12349513875),(1240,118761685950533),(1241,3837359656632313913361),(1244,1153052362061512897),(1250,56631627382820),(1252,1139531664151388197),(1253,436895897662758932),(1257,120960977666261),(1261,12349513891),(1262,17181941869),(1264,454914145604149284),(1266,106115154436246),(1271,12282405028),(1272,34088551882790),(1277,8412580045369423429668),(1278,1153027619828400287),(1279,12953493682),(1280,60480052568134),(1282,1126006021661343888),(1283,1153027619291390103),(1285,53331682893845),(1287,77378373718300618474578066),(1288,8560320675683251912867),(1297,139103993077862),(1299,124809335472341),(1304,76170148613708575527903252),(1306,101167217803411),(1310,6567734512757298946103),(1312,414379000178384921),(1316,130307497607292),(1322,8560149538896942063752),(1323,1044941228771410056),(1325,69825297104947),(1327,51682885672982),(1331,106115020120166),(1334,29319144566479895058849804),(1340,129208187396292),(1350,1044961022799683717),(1352,139102919499972),(1357,138551351255104),(1363,118760746303633),(1364,554002134774620196),(1370,1153051262549885121),(1371,382835108740366361),(1377,3726679198787327729689),(1378,3726679198787327926301),(1381,486445391383535689),(1382,50583374045252),(1385,50583374045204),(1390,463926292795432998),(1391,391847256133091353),(1396,138004079018197),(1401,1482916),(1405,120960709206217),(1408,30240126844950),(1409,139104999932013),(1410,9445800448059164459184),(1411,12953493668),(1424,110513267982481),(1426,16040419490),(1427,4990007617582793217391283436707893),(1428,1153027620231119008),(1430,1062975421309100233),(1432,47834460635158),(1433,67626139820100),(1435,129208187396260),(1436,15772459172),(1438,414379000178581533),(1441,7896071205259382882324),(1443,633895425966095133300089233584),(1446,9076793500193768792262),(1448,121510733267122),(1452,9076798002144061104275),(1454,9298154428528259072029),(1457,1108014716319056050),(1460,990909029164687524),(1466,414377898519330841),(1467,140754468823260),(1478,69827377856604),(1479,486445941139071012),(1481,563017030879158357),(1482,572025879401341013),(1483,1067421839351619669),(1484,59380540940324),(1486,423386199433338905),(1492,999920078253867162),(1496,70126147164364328548991108),(1497,414377899861417989),(1500,1135035763589218428),(1501,463922444504809545),(1502,9297974263098257735804),(1503,76473634834564994929827908),(1504,1053962173263904832),(1505,1053962173263806516),(1506,1153060607593185332),(1509,382836206641291283),(1511,3837377677628094578708),(1513,9335119974269178806296),(1514,1107986675685179536),(1515,2576128492272047016320048250077190),(1518,8560320698774204096645),(1519,436896998315237401),(1520,1053962173263822902),(1528,53332421550100),(1529,138546988474418),(1533,864790645331607616),(1534,141304223744064),(1539,572010485097603104),(1545,1139548708125704244),(1548,1139541009933041716),(1550,1139541012483932224),(1553,9224435015574619504751),(1558,6174711875),(1562,68725584339012),(1565,1044931881579372553),(1573,3984965149814021595204),(1576,1004350551364132889),(1583,129203757678755),(1589,38387305919409498479984711),(1593,140754468798693),(1597,15369511093),(1599,120960776315059),(1602,140754468831467),(1603,572010485164728400),(1604,140754468692181),(1608,972894631594893445),(1610,540388671385284996306840201641253796888580),(1612,4058752127208035762198),(1621,887268507200036962),(1622,4612172464368527310884),(1627,527425930027137769194954465316),(1628,125357748199527),(1633,391851654649405465),(1637,1153052360450842800),(1644,70125372288515545213755557),(1654,972878685253345416),(1655,140754468831325),(1659,563009333223923732),(1660,106115020243097),(1661,106115020038291),(1663,16845996156),(1664,1139541563179401409),(1665,38387453524891685003911241),(1667,954846687443263509),(1668,8412688192243150037129),(1669,1026937276964839561),(1676,7084364974254185283648),(1678,12282404997),(1689,8560320675682781962373),(1691,8412706208291128672397),(1693,120960574849171),(1694,138004078960837),(1701,7896030720696392024215),(1708,3837359656632179630088),(1711,999917328065290387),(1713,12953493667),(1715,135252279746735),(1718,1062978720045375689),(1723,1112518865903722660),(1724,130307899932826),(1726,3837377684774920298501),(1727,3579060210200169652249),(1729,101167217918085),(1730,463926292661215268),(1731,1112518866104737967),(1735,1153060608667246805),(1743,106115624272032),(1744,17181941980),(1745,563017030409396309),(1746,12349513861),(1747,12953493637),(1750,140750441873568),(1751,486444290798067732),(1752,129205569732783),(1754,120960709206169),(1755,1153027619627073696),(1756,819754649057902646),(1757,1482885),(1762,105011884302430),(1763,122608365330557),(1764,106114617524378),(1765,50583239335955),(1766,414377900465627161),(1767,9335106465120168362038),(1770,140754468946125),(1771,391847256133115929),(1774,391859901523484697),(1776,139104127500388),(1777,1031445275377049801),(1778,7084410011900531949695),(1780,30239120105491),(1781,1499317),(1783,9298212976966775767068),(1784,59380540940341),(1788,1044950024864448657),(1790,138551350526005),(1791,16913006645),(1793,140754468774089),(1794,9335106465120168443968),(1806,9445804950007443751057),(1807,1135006623846252668),(1812,382836208453320729),(1813,1053962173935091798),(1814,436889297707253777),(1820,1053963823134769180),(1821,9224480051020600803506),(1822,563017030879059997),(1824,990909030104375495),(1830,105563384447028),(1833,905319193217540233),(1834,619044377030187124733630783666),(1838,1053967671761666148),(1843,125358554259597),(1844,7969961814927749570696),(1847,8412688192243150422153),(1852,1031443076219551877),(1860,130307497607301),(1861,4686026994657910317094),(1864,314473646127153998485709750338),(1870,16912908353),(1872,16980476097),(1874,16980418753),(1890,139105000005852),(1898,47833453600787),(1904,71939794175205103886893088),(1906,1482905),(1907,71335183677961896250147016),(1913,972888033719361672),(1915,120960776314963),(1917,55617339782617703767531593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480437 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17a270c57f00bd 0x15f402f44e38af6 0x7860f0805e89db 0x17a0f2c1e500bd) (w 0x159402f41d583aa 0x13de2ba805e89df 0x17a0f3c1e700bd 0x60c02f41d783ae)) (q (w 0x17e0c3805e8307 0x2f520b8c17103e5 0x13436941879642 0x2c144cc41f3848a) (w 0x175c0d3804311ba 0x143624d82030cc2 0x13228cc46b0135 0x1292291c69f0b06))) (q (q (w 0x23745a3452588d6 0x14ee46e8cca8a6b 0x1f8a2a3c15700f5 0x155e46e86610076) (w 0x155c033803b0b19 0x198424d809b11ba 0xa7c6ee88d68077 0x97c5e043f787ee)) (q (w 0x156e34f849c8aaf 0x13322abc4e10aad 0x13ee27d84cd8362 0x13721c5c38b0985) (w 0xe3425244c381b6 0x158e0fd89d28abf 0x143c2b2c0db09ad 0x15ae2ac8b3c8ad3)))) (q (q (q (w 0x17a011c0fd0045 0x824376456f9252 0xfa104c677050a 0x103442d403f8a16) (w 0x12cc280842f07da 0x15c60268616881b 0x3b122b9c0511bf9 0x1c8c028800f0ace)) (q (w 0x93609a824c8aeb 0x1440018afb1155 0x159c25a824d1136 0x15de2818567144e) (w 0x17943228b030c05 0x140c0bf83cb0aee 0x14400188ab0ace 0x2a420bfc723115e))) (q (q (w 0x5fc1a981670ade 0x25f41cf417f8ace 0x264655456f8396 0x3fc71681a309b6) (w 0xd8c1b6836b0e62 0x1404282885f0ade 0x146a0d1c89f105a 0x9342f181a300c6)) (q (w 0x226c17380510106 0x22bc0bf840709ae 0x12d428f88a30aea 0x3f470e40638ace) (w 0x14f407a84e08107 0xaf422c87730e82 0x22a45e188a3115e 0x1d0207ac82d113e))))) (q (q (q (q (w 0x1a64562817f89c2 0x1daa0d1c0510ee6 0x6400887d5043e 0x68e02881a30036) (w 0x3974126c35902fd 0x1dcc1b381a31bc2 0x239c1cb824c8347 0x1dcc1b380f50346)) (q (w 0x1ec434c824c8347 0x1dcc1b380f50346 0x1dcc34c844e81eb 0x9360ab8ab48347) (w 0x33bc4f0821506fd 0x19f439a436b8e76 0x1ec41e8864b06d6 0x3d43d681a31cba))) (q (q (w 0x3d6511877306ce 0x68e19e81e1076d 0x228c07b80f10f21 0x24143b982cb0ed2) (w 0x25ec0fe802e86d7 0x12e40b78b2713e2 0x21a428e8907031a 0x22ec1b1833d0006)) (q (w 0x147c00583b3076e 0xbe48288e3107e 0x5619880151175 0x1dcc0c6c25f0e79) (w 0x87c5ba436d8e42 0x34021bfc94110d2 0xdfc04782b70946 0xbc1d7836d0a9a)))) (q (q (q (w 0xb2c0ab80510892 0x242c482836b002a 0x563b9836701ea 0x5600a87691145) (w 0x1da4416802b115d 0x634028854d185a 0x3d41b387210ee6 0x563b9855d002a)) (q (w 0x59c50281e50305 0x1dcc1ac818c805f 0x5607a80150e42 0x2a4207ac2cb0345) (w 0xf4a0c6c567060a 0x1a5401287a504a2 0xc16028872309e2 0xd9e00a84c10339))) (q (q (w 0x154403883cf08c5 0xaf439d40718d12 0x2f142bc85671826 0x208417089a286d7) (w 0x1cdc27c8dcf0006 0x6c6d084770656 0x1a6434880190022 0xd9c1b580511d42)) (q (w 0x546448773002a 0x1f4c5f040158ee6 0x140c1b3ce2b0006 0x1bd437b84d509a2) (w 0x1d0439e89990d32 0xdb6644805116ee 0x5ae0b584cd09e5 0xc6e781350629)))))) (q (q (q (q (q (w 0x1a4400d816b1c56 0xdb42bc87230e76 0x5402887731912 0xd9e1b38050862b) (w 0x13fc0d981a70765 0xb2c0e1809b141e 0x14a414d87d30fc6 0xf0c223836702de)) (q (w 0xf1c2298477078a 0x9320e1c0150ee6 0xd9e24a824d8d32 0x1dcc237824d0021) (w 0x104c008424d81fa 0x1dcc0e1824d092a 0xd9c00d41c3802a 0x93600a87730826))) (q (q (w 0x1dcc20983670031 0x70e12681c3002a 0x3409183f50465 0x145c31f800d941e) (w 0x1b0c16a87c30c1e 0x144049829b0d8a 0xc5400a8e0301fa 0x14b4297873b0892)) (q (w 0x70c3b987210e7a 0x2d34285800c8247 0x4b2006c2cb0892 0x2360468039067a) (w 0x340468a070135 0x834050400d8596 0xcf428b408d88aa 0x23404d8039154e)))) (q (q (q (w 0x1f0c125800d09fe 0xc5400a8e0300a2 0x1c8439e852d0a5e 0x3609181c30ee6) (w 0xe62168d0b0869 0x145c16a849f1409 0x380c07e8051067a 0x5bc3798315002a)) (q (w 0x1c84006873d0a66 0x26a046c1c30ee6 0x48e24f86d113fa 0xb5428b89411b59) (w 0x1cec04682c70246 0x3f4028800d02de 0xc5400a87731c06 0x26a006c1c30e42))) (q (q (w 0x23614d83131642 0x1b6c21381890245 0xebc0d280fd011a 0x543b982cb076e) (w 0x1c843b9873b001a 0xa14050408d8386 0x24204ac455012a 0x20a048c20d164a)) (q (w 0x14cc5a88a050742 0x1dcc379804b0e7a 0x82405a404b8e42 0xb2c502834b011e) (w 0x23c299873c811f 0x1c8422a877301fa 0x127c1d180c6811f 0x244299809b0686))))) (q (q (q (q (w 0xbb439e8061012a 0x23c37e81d3117e 0x12c165833d0a2e 0x1dcc70180fd00a2) (w 0x70c3908455062a 0x23400a800d053e 0x560d88142801b 0x12e34c84990db1)) (q (w 0x134400c84770a8d 0x26c0258a230022 0x12941c3883b070a 0x340268179000e) (w 0x14b439e404b8ee6 0x5e400384bd0096 0x12e3b9800d009a 0x10ec046c4d100f5))) (q (q (w 0x23e0bc86f5087a 0x292048cb8d1771 0xe0c25640a1866e 0x11c27c40c7882a) (w 0x4b620a84bc8247 0x50e21e843b1cb9 0x12720c4c5f11781 0x128403541a588d6)) (q (w 0x4b20d8c6db04ee 0x5e4046412d848a 0x236122808f049e 0x12942e381b30dcd) (w 0x70e0ab8179097a 0x198424d85f31371 0xe1c1c2809a83a7 0x8ce04483b68413)))) (q (q (q (w 0x2ec2126c22d0d39 0x143c46642859186 0x236451a805d050a 0x93417f405d84ee) (w 0xa16337847100a2 0x2dc163cb8d11bd 0xc4e1ab826485ab 0xc562d6806d058d)) (q (w 0xd5c43180eb19ed 0x158427787ad038a 0x19f429e80510312 0xd0e33786c108e2) (w 0x6c00c83c70bd9 0xd9e2b0850f0022 0xcdc142833b0685 0x55c0464285850a))) (q (q (w 0x19f429e80510122 0x4400c83c9050a 0x4623885610036 0x24600881570f41) (w 0x39bc422833714ad 0x74c20185010966 0x1a3c142809102ae 0x360c22940918022)) (q (w 0x244379833714ce 0x173436d40118022 0xcdc16581d30576 0xa1400882e502ae) (w 0xcc0d840118be6 0x1a7402e82770636 0x8cc5ae8455049a 0x14419b82cb03a6))))))) (q (q (q (q (q (q (w 0x442f9828508e2 0x6943c4401182ae 0x157a019c5f30b92 0x9140e1405d882a) (w 0xfb421780b08123 0x8f4257879e8163 0x88440b87c10f06 0x2e640fe82a10d56)) (q (w 0x24f456e83f90fda 0x70c01385e50162 0x14442b88fb121e 0x19bc1af82450cfa) (w 0x11c434e86630ce6 0x1272058c0db00a2 0xd7c4a441a586fa 0x2c606d80510162))) (q (q (w 0x6c61f6842f0979 0x24cc32583d11895 0x13ba0fec90f1292 0x87c2ae423d86ba) (w 0x19f429e8c4b0c16 0xf441ad855c849b 0x2c40fe8245049a 0x936028853d0cfa)) (q (w 0xaee21e843b0f61 0xa143d8823d1145 0x19f40fe84710cde 0x2c412680510a7a) (w 0x2e640ae88a28687 0x1ec4277824f0ad6 0x241429e867d03fa 0xaec1a181b1120e)))) (q (q (q (w 0x2c4126824508e2 0x10ac25e437f80a2 0x6540ac4397848a 0x12043c3852b0f6a) (w 0xe5c2c384e70196 0x20fc47182150432 0x9140d88907094e 0x25a2065c3d7005a)) (q (w 0x7f40658b990022 0x24145668ad30cfa 0xd0c0d889070a7a 0x198c12682450576) (w 0x11c41bf845516ba 0x9344c680510162 0x14f433e80b103fa 0x23c0e1401180a2))) (q (q (w 0x443218cb9009a 0x1cca008c24508e2 0xc2c11c87830582 0x4b41b188c500ca) (w 0x161c2748ed5093a 0xf34048829d07f2 0x2b4c2538acd005a 0x19f429e81b11272)) (q (w 0x7f447a884f048a 0x242c028853d0cfa 0x440a180b1125e 0x8f4457409188e2) (w 0x24433782851cba 0x14405881fd0022 0x46238867d0a7a 0x2f0a048c35f09dd))))) (q (q (q (q (w 0x11c404880b186b6 0x24614280110d1e 0x2924459835909dd 0x14414280910197) (w 0xdf404b40918022 0x9142968561093a 0x9404641438122 0x239c1af80da811b)) (q (w 0x11c4008868f0286 0x29242b089328287 0x50e00880510286 0x66c032840f0241) (w 0xf340a08b310fda 0xfe401680e51776 0x24f456984a7159a 0x215c47d890f118e))) (q (q (w 0x93c09681b106be 0x147c296853109de 0x244122853d00a2 0x6945e040658286) (w 0x129c5dd83550b0e 0x2ee40a18091048a 0x11c403287b100a2 0x4a2072c0110d1e)) (q (w 0x12740d781890706 0x10bc27a84ff0a12 0x48600c84d107da 0x48471580e50119) (w 0x6c00c83c9078e 0x1a3c04880651d12 0x4612284710022 0x663c483850065)))) (q (q (q (w 0x14ec24983910939 0x6e008849b048a 0x11c402880b11771 0xce00d82850cde) (w 0xd6c4558a4110bd 0x129c6e640658a7a 0x19449e88b310f2 0xd7449940658a7a)) (q (w 0x6418480650aba 0x144142849b06f6 0x14b412c84ef0ac2 0x6c23580110066) (w 0x13bc12c8313048a 0x11ac019852d0ac2 0x14412280110036 0x42c03682008033))) (q (q (w 0xce5c689328037 0x284032c3591165 0xcc18a8b8d011b 0x6433e853d00a2) (w 0x32a019c4ef0ac2 0x7f41a988df0142 0x158433e853d00a2 0x19f429e8b8d09de)) (q (w 0x7bc13940918032 0x14b402888df0122 0xcc00c8561016e 0x6433e853d171a) (w 0xcc2f982c68067 0x14f40288561016e 0x62019c0190cfa 0xd4c46f40918156)))))) (q (q (q (q (q (w 0x23606d808d00a2 0x292433e853d03fa 0x2ae02880330122 0x2445dc866f03a5) (w 0x2ac02884710066 0x2dc1a980da8067 0x64048803311be 0x144046401980a2)) (q (w 0x48423381688067 0x6c437b843d0876 0x243c1e88acd127a 0x6429e82450046) (w 0x23602880331266 0x12a425580850989 0x192c1e884c9099e 0x17cc011890f03fa))) (q (q (w 0x14f404680b711be 0x180447d88570032 0x21602880331266 0x95c015818f121d) (w 0x13412880b711be 0x14f40198933010a 0x14447d88570032 0xda405c88c68057)) (q (w 0xea443c403386c6 0x330a042c1b5037e 0x13cc49e82a10652 0x7fc52d874f0b0e) (w 0x3fc18683110dc6 0x14e4195816301ba 0xb8417e82250456 0x232419d828710f2)))) (q (q (q (w 0xce48783530066 0x252405b86450c96 0x1bfc25b8e1e811b 0x2ae112848a8123) (w 0x72c04884750ac9 0xca042c879010a 0x2141cf84090a2a 0x232419d828706d2)) (q (w 0xc32019c949016e 0x2e3c1ea85e90266 0xafc147860b0c0a 0xa1c43c830f051a) (w 0x243c47d88c90676 0x2c6494834e810b 0x6fc06d809109b6 0x23404289488123))) (q (q (w 0x242042c39b0066 0x6d419d88790396 0x4541b4839f1192 0xce05b8033010a) (w 0x21628180c50275 0x276c4d28da50fcd 0x1cfc3608092811b 0x13b42428e4106da)) (q (w 0xb9417e835304aa 0x36ec22187e70656 0x24605b808d01fa 0xd4c049c4ed15f5) (w 0x231400189390173 0xbf2062c051016e 0xd4c17081631b72 0x15bc1b183691116))))) (q (q (q (q (w 0x1914046833b0216 0x24402880c50bca 0xcb404640918066 0x1cfa046c0330122) (w 0x106c19940918666 0x2dc27682e1123a 0xce019808d06a6 0x13b42b185270e7d)) (q (w 0xe6428883530e46 0xe2c1a3408d816e 0x1cfc29381671172 0x14f444d82e706a6) (w 0xe6445589870006 0x316391834d0396 0x312065c35309d9 0xcc046810b0172))) (q (q (w 0x202046c051016e 0x1d04644871f0af2 0x2c426140818e76 0xd4c276891c8163) (w 0x2e403185268173 0x2dc1cc808d069a 0xd3445940638066 0xce0198063011b)) (q (w 0x3564031c3cf0871 0x11e402981ed11d6 0x137c16985e51afa 0x22469b834e818b) (w 0x18a072c0db0a02 0x7242468d5905b6 0x314202805301ca 0xb4c2f2840909be)))) (q (q (q (w 0x2254463405381d2 0x8d4307406385a6 0x142c0a880ff1602 0x1a41058003127a) (w 0x31603e88c7067a 0x122423d85051361 0xc5058543127a 0x5d403e88c710ae)) (q (w 0x3cc07b893301a2 0x1f4463897b01c6 0x24f2071c0c5121e 0x1dac00189330a0a) (w 0xc3407f814f01a2 0xb4c19e885706c6 0x314487807d118e 0x38e07181e1019a))) (q (q (w 0xd8c1bb8dd7118d 0x9240a58d6681d3 0x58c1a340f385ce 0x123c1da40f785de) (w 0x1134252410b8706 0x6c42014121809a 0xd34455412980f6 0x11146d0412d91ae)) (q (w 0xe6403680970196 0x1b406580968283 0x5040198ec50732 0x1292065c72f0df2) (w 0xbb44114141809a 0xfec500414385de 0xb840658e9c8297 0x546249883a8197)))))))) (q (q (q (q (q (q (q (w 0x2ef2038c48900e1 0x1bf45ee815985ca 0x824047812082d3 0x39520bac179009a) (w 0x65626983ef11ca 0x66e1c184150949 0x25e20d2cd031155 0x1ba0dac4870b72)) (q (w 0x224067406f89fa 0x13aa0dfc08904f2 0x70e44d885f0212 0x22bc1b180311135) (w 0x326450081c70212 0x144459864907f2 0x55c1e940319146 0x237c0288691006e))) (q (q (w 0xd34128844b06b6 0x188c45b41ed8c66 0x235c46f80510006 0x7b61a681ed06b6) (w 0xb8c1728da51025 0x7f606588750676 0xbe20ffc3930641 0x1cf20fec33b03fa)) (q (w 0x80600384ed088a 0x11f41aa89490066 0x7ca0fec39903fa 0xe3419141f382ae) (w 0xd4c0fe420b882a 0x896164820883fb 0x156a11ec1e50135 0x12840ba424d8b0e)))) (q (q (q (w 0x93e02686db08d2 0x95e50281610135 0x1274252842f0831 0x1da446d42598822) (w 0x11341a441fd83fa 0xa1622d85dc84e7 0x25d2143c2cb0465 0x1c8439d429d9076)) (q (w 0x7f41ac88ae8543 0x32141508e5d02fe 0xa861be84ac82ff 0x368215dc37d0949) (w 0xd640bf8de104be 0x22bc01b81fd115e 0x143c058417f83fa 0xd6c4a440b181b6))) (q (q (w 0x5fe0fe88af02fe 0xb2c0ab848f049d 0x79416483ac83fb 0x93e1738d6704ae) (w 0x4aa15fc50d0ff1 0xaac17580c707da 0x1e2412489e50642 0xcc403e841503ba)) (q (w 0x2c095c383091e 0x20c234817483bb 0x1492041c44d01fa 0x1720bac411071e) (w 0x80c058405d8822 0x2c606d81e9048a 0xd8c45b8dd70259 0x1044252805d0362))))) (q (q (q (q (w 0x218c5cc8179009a 0x21e202ec2f1048a 0x117c0d8412d8aa6 0x10cc0b841b18876) (w 0x10f42b080150bb6 0x14043d981b10312 0x561f6840d0966 0x13720d8c56d06cd)) (q (w 0x21dc2f889990ada 0x10ec2f841e988ea 0x9240ff42ab887a 0x148c0c8861683ff) (w 0x233c201864b1066 0x92626f817f106a 0x1343d084691781 0x3932160c17902ae))) (q (q (w 0x88418142c78ae6 0x9846d78c4b0c06 0xf443258687186a 0xb6e41a807904c3) (w 0x175c0eb84ef0a69 0x141c330849b0012 0x117c369400987da 0x13dc175c0191782)) (q (w 0x146429d42f189de 0xbc414b81d703ce 0x235c330849b18a2 0x25c16d88cf0012) (w 0x5fc1638863116e 0x86438b84808013 0x32b4083873307b2 0x4043438dcb1896)))) (q (q (q (w 0x2612280088203 0x24075855919ed 0x218c04b88df0d0e 0x26028817f058e) (w 0x13ac46e83f90581 0x41e2c384930086 0xc441fc82350c2d 0x41c24e83631986)) (q (w 0x42446784030a46 0x84c0ed410791ae 0x23fc1f389990136 0x31fc0eb81e7096e) (w 0x80c4e984d709ba 0x227409f810708ea 0x22dc431817f1bfa 0x14400480db058e))) (q (q (w 0x158417541db848a 0xafc0c241e78ada 0x175c249817100ce 0x198424d81e70406) (w 0x5fc00a810708ea 0x2416388b710c6 0xa5a004c24503b6 0x1a7200ac1d70926)) (q (w 0x117c235804d0076 0x5446e853b065e 0x924330849b05e2 0x25c00482c711ae) (w 0x25c41a8260802b 0x141c17885d68077 0xec46786610936 0x218c0bf801507da)))))) (q (q (q (q (q (w 0x7fa00ac8df058e 0xe54093403b882a 0xcb406c820a80cf 0x366173838d0822) (w 0x5602882450029 0x237c343821f00b9 0x125c23681f280bb 0x85423a83f31732)) (q (w 0x7dc4f784d709b6 0xb1c02e889d1a3a 0x1a1c00a80db0012 0x26028817f11be) (w 0x26004835f00f1 0x2200ac35f11bd 0x1bf40a3405d86aa 0x148c0ab807b0bc6))) (q (q (w 0xf4420180d302f2 0x34e49e84090c96 0x91424d846b0a75 0x1a40b98ced06a2) (w 0xcec069890f0a26 0x5fc004805d1d3a 0x3a7419d80a281a7 0x10bc28483ed16b2)) (q (w 0x25c00480d300ba 0x1b41aa812c8147 0x28e00480a3012e 0x28a069c2390901) (w 0xd5c05880a380a2 0x236004808d0012 0x10ec24189510979 0x6c41a885d10b92)))) (q (q (q (w 0x257468484d702aa 0x234051850f0676 0x23402e8878811b 0x9a423481de811b) (w 0x232417e82ad04c6 0x4fc122893d0a46 0x1741a688b301b6 0x24051808d0196)) (q (w 0x143436940b182fe 0x198424d84dd08be 0x2c4487847503d2 0x17409780db048a) (w 0xd4c0518009011a 0xa82004c0510012 0x2241d9405d8822 0x28e1be8008811b))) (q (q (w 0x28c067835f0111 0x123c04640b18012 0x28c1ac81078596 0x2c400483371166) (w 0x123c30d82088147 0x2ca2093c0a30012 0x24ca09fc48f03de 0x172c52f84e71dee)) (q (w 0x124c41d83b50b92 0x2ca20a3c48f0b0e 0x11ac3c44171891e 0x51c0b8c49d02e2) (w 0x5c20a3c48f0212 0x21e40a3893d07da 0x231c0518127027e 0x77400480b1091e))))) (q (q (q (q (w 0x260288009091e 0x28e1908d4b063d 0x123c06381510215 0x104417083448163) (w 0x49e02685288217 0x12f209fc1790281 0x506026813f0302 0x51e39d8c891839)) (q (w 0x5462218d1905f9 0x27120b8c3d71895 0xf20b9c3d90446 0x1c041a3834b071e) (w 0xd2a01ec41102c6 0x83404d810b0356 0x15c43d087e30496 0x19141e5817907ee))) (q (q (w 0x233c08086610992 0x20d45c982610dc2 0x10442a586871196 0x2fec17f410185c2) (w 0xcb406c838d024a 0x37fc44e8101116e 0x36604b88df10c6 0x2e6425b81790079)) (q (w 0x110c17e821517f6 0x227406c868705c2 0x5fc46f8a9b1bfe 0x4061aa80d98012) (w 0xcec4cd89a50559 0x40608080d9067e 0xbf451e81630559 0xab4195803c8217)))) (q (q (q (w 0x110c17e81790456 0x32c085839f0a2a 0x4541a688b30396 0x21e4132834d1166) (w 0x5fc06c810106aa 0x158c4cc403d8012 0x80400740d98a22 0x406772803d0012)) (q (w 0x111410f8007097d 0x6cc1c7809a8217 0x2d609f80b5097a 0x233c0858179009a) (w 0x87c41a80070ed6 0x227401e8009088a 0x42e04b817f0202 0x364467864b0319))) (q (q (w 0x1ce460e86910262 0x5fc10f8007088a 0xf408584ed113a 0x36608081110202) (w 0x1cec12f86910311 0x1c222873d1baa 0x30201ec0d9007a 0x2da2060cb990cfa)) (q (w 0x2e6430182150796 0xd4c01e40d98bca 0x42e52a843e8203 0xfe21b803f0861) (w 0x227208ac2390409 0x496080803d06b2 0x49609281010221 0x15c2ce80a90b79))))))) (q (q (q (q (q (q (w 0x12054c793100a 0x1dfc15382190472 0x132c5f886e90152 0xf6409e81b70bfe) (w 0x2f7c4e588b707ae 0x704465832d000b 0x20d41ac889d0c8a 0x12098c0eb0a9a)) (q (w 0x19140e088cb106a 0x1643180eb0a9a 0x2fec0c2870b10f5 0x23740af809b0156) (w 0x1c330810100ce 0xb7c01d8415088a 0x3ac09880051686 0x241ac889d0a9a))) (q (q (w 0xf4204812510c6 0x25a002c10102fe 0x1114002803b828e 0xf400a8101000e) (w 0x111405a40058202 0x540268179000e 0x16080803d000a 0x5fa00ac2e30785)) (q (w 0x20d401e800904ba 0x40400288cf1196 0x40400384450076 0x40401e835f11be) (w 0xec411281a2800b 0xee0f0833d0ee6 0x85423582dd0da9 0x113433088d9087e)))) (q (q (q (w 0x1a419e807d0596 0x82201ec17f000a 0x9da033c387053a 0x228a055cd09108a) (w 0x37c40bf40b586b2 0x140038773033e 0x4961b588a88203 0x404416889f04ba)) (q (w 0xf4004803b016a 0xee002877302fe 0xf6226835901e9 0xf4459835f01e9) (w 0xee002803b089a 0x19c1d788730761 0x14139803a807b 0x12b40d3823c8077))) (q (q (w 0x10441be81750766 0x27745cc4067889a 0x40610f8773016b 0x2f1439d825f0579) (w 0x40400387730263 0x6dc3bf80a88203 0x35fc2ff8bf1027a 0x15740d0854d1586)) (q (w 0x2e6410c822106d6 0x70444f882d0ee6 0x4041ac889b10be 0x5fc00480050076) (w 0x2a6002877313ba 0x2f0c09b82a90341 0x28c18f847f01fe 0x1a7c22f81a704a6))))) (q (q (q (q (w 0xcc40cd80c7076a 0x191405484150706 0x217c0e080070ee6 0xec08083590596) (w 0x1e002817f0012 0x96412b827d1649 0x1bcc47e81e5068a 0xdf420880670766)) (q (w 0xd6401dc2cb089a 0x1054198824e80cf 0xea051c37d0822 0x1c03388b306be) (w 0xa92003c0050012 0x19e002844d06fa 0xb2c0414007800e 0x20c1ef40a9809a))) (q (q (w 0x5e409083871076 0xec0044083809a 0x104415d4009800a 0x3fe1ac8008818f) (w 0x16003804b0009 0x22ca003c1d50479 0x3fc002810186be 0x15a002c0670012)) (q (w 0x30ec580400980fe 0x33e202bc1330272 0x113401e40678fea 0x7ec29b8182807b) (w 0xd1c0b0883a80ff 0x83c06a40ff8766 0x17a41e088f90f06 0x486002817f0bce)))) (q (q (q (w 0x16ec0d480d31d15 0x39c26284c70dd6 0x5cc2f282d312f6 0x34e0bf80050c8a) (w 0x34c2d38cef190d 0x1984034803f090e 0x27ec6c283cb119e 0x2e6433e86890d02)) (q (w 0x20d40bf812f043e 0x1402880371196 0x1ce424288ce807f 0x2e6419a867d1df6) (w 0x36d446b8003116e 0xdc01f809709da 0x5fc10f88df00a2 0x120201fc0050066))) (q (q (w 0x131c14581a9022a 0x1a24169897b01ce 0x17940228b990d02 0x19144e283bb02e6) (w 0x1160bf821f000a 0x87c022819d01c5 0x191409780050066 0x17cc07a40d382fe)) (q (w 0x1f441b80d301c7 0xfe0028033007e 0x54c467876b0339 0x87c002800311ae) (w 0x2f52069c83502fe 0x64409a83351312 0x237c0ab80d3116e 0x243a069c0050066)))))) (q (q (q (q (q (w 0x140bf876b018a 0x141405540c590ae 0x314499810f0966 0xb2c19e8157127a) (w 0x1f400688370006 0x5fc10f80d303c2 0xfe01f80050066 0xfc02880e311bd)) (q (w 0x25a01fc0050066 0xdc33e80c10102 0xcc46f85ad1732 0x112040c00502fe) (w 0xb4c0bf821f156e 0x1e1c3c18052808b 0x37c08a877b0efe 0x67443c893d1266))) (q (q (w 0xeec00f828b008a 0x25ec4e28689005a 0xc0416980031732 0x19142f28033043e) (w 0x367a00fc00502fe 0xcc41bb80f3000e 0x20400f8837005b 0xfc0028033043e)) (q (w 0x90c067401f82fe 0x80c48789c507aa 0xb4c55b893301b6 0x22402888fb043e) (w 0x1e5441b40458be6 0x14409688df008a 0x14019817f003e 0x2ec2d6401f807e)))) (q (q (q (w 0x14019817f11be 0x5ac00b87d0808b 0x12cc0b7829f0a06 0x11741e7812080a7) (w 0x192c10f8aa90c0a 0x26cc22b408182fe 0x325410283ff046e 0x5dc24083c10fba)) (q (w 0xb4c10f80050132 0xe7204cc17f0d12 0x1a7c37586d7090e 0x26438d80d50242) (w 0x20433e86890516 0x14c487864b022e 0x25ec4a6893301be 0xb2c0ab8105003a))) (q (q (w 0x215c47d8879127a 0xb4c0018045001a 0x140bf821f0602 0xdc2ab8da0801b) (w 0x1401988df03da 0x11444a8836808b 0xfc0028033001a 0x740bf400d803e)) (q (w 0x2b7c072893c803b 0x24cc05780cf06c6 0x237c0318089003a 0xac02880050066) (w 0x1e54463401d82fe 0x14409688df003a 0xcc01f801f001a 0x2802006c35b000a))))) (q (q (q (q (w 0x121c34f85bb18d6 0x33bc33086dd0daa 0x45c33e86891146 0x1443b98b991b0a) (w 0x140bf804b0c8a 0x1c44098401d8596 0x1a840a5401f8ee6 0x9b43bf84810fba)) (q (w 0x179444f882d003e 0x12c3b9836b1152 0xc0bf8033113a 0x7e00288b300a2) (w 0x1c6c2c5853f00dd 0x227c416801f0882 0x1443b9836b1152 0x14019889d1166))) (q (q (w 0x15243448170803f 0x1a0467782cc8057 0x8641e88acb0cfa 0x7540af403f8442) (w 0x7c44d800b0662 0x864110803f1146 0xac416801d042a 0x12c322836b1152)) (q (w 0x22cc3b9817f00a2 0x340028033113a 0x14140a680cc8017 0x1f444d80031156) (w 0x1c4c5c988a903c2 0x105c002817f0d0e 0x101a00ec00d0016 0x22ac0bf864500a6)))) (q (q (q (w 0x7e002889b0006 0x56c11d8e2d0839 0x12043da8de90206 0x1f9418e82a70506) (w 0x102c30182190512 0x1c4c5c985e50ef2 0x145c6854f0a82 0x38b201fc17f0d0e)) (q (w 0x1094022c3890206 0x45c30585e91d22 0x1be002817f0c0a 0x5fc74880450901) (w 0x38b41c04045800a 0x2066f48103047e 0xf7204cc1c914d9 0x179c33686a50102))) (q (q (w 0xa4414480450132 0x1bc10c8221051a 0x7c01f80531146 0x226c00181051156) (w 0x2e4c454889f105a 0x2e342a785410e26 0x14006801d10be 0xb40bf800b0d0e)) (q (w 0x340058417003a 0x17cc29e8278803b 0xd5444e8089019e 0x5fc343800d171a) (w 0x2e00e80050016 0xcc0a2400d86b2 0x760068005025e 0x7042a680eb05ad))))))))) (q (q (q (q (q (q (q (q (w 0x217c3b98221024a 0x2274459800b003a 0x140bf800d0066 0x22cc0258773016a) (w 0x340028033113a 0x76005835f02fe 0x7400680510201 0x4442d6400b8016)) (q (w 0x14019800b001b 0x7e67d82ac803b 0xbfa01fc77301e9 0x7401f8339003e) (w 0x97c5e9401f8016 0x1c8c39e8dd50e76 0x7400f88790ee6 0x1ed40ad8bca803f))) (q (q (w 0x379201fc31d0902 0x3741f48d87035e 0x2fec25d81631116 0xb8448e82fd0aae) (w 0x235c1808b990cfa 0x5740bf80050006 0x954360863c808b 0x232448e8da105fa)) (q (w 0x14e319855705c2 0x3bc5e7853f0571 0x192c4f083d10056 0x235c41a8053119e) (w 0x114002817f0006 0x27244fd402b82ba 0x2efa022c17f01b2 0xf2c325804502de)))) (q (q (q (w 0x24c2598429119e 0x235c015809709da 0xae002817f0006 0x20da029c21513dd) (w 0x237c00f802b1bd6 0x7e00580050066 0x5fc5cc81bd0089 0x2c3b4801e8057)) (q (w 0x1c4c6d1817e803f 0x442022c005003e 0x201c305406f86aa 0xbf446b821515f6) (w 0xf2c41b82e10006 0x2e3429e842906aa 0x2c0bf86871bd6 0x11400f8097000a))) (q (q (w 0x3200fc00b0ed2 0x2c00284c1016e 0x3ac0e08824801b 0x3600f800d008b) (w 0x9743d882b30c1d 0x114c22884471282 0x36dc1d787d50772 0xce43b98d63134a)) (q (w 0x2282040cda70596 0x1a428582071cd2 0xc487893d0cc2 0x215c47d88c704ba) (w 0xb2c03e8da70102 0x2c19c800502fe 0xbda040c00d003e 0x19f45cc8215114e))))) (q (q (q (q (w 0x1dcc025873b0de6 0x20443c87230422 0x130405b800b02fe 0x7c1af800d000a) (w 0x522006c01f008a 0x2c1c00184d90a0a 0x269419580670786 0x746b185b31b4e)) (q (w 0x1401987a9114e 0x54200ec00b001a 0x140c0428c91042a 0x1d2418540678966) (w 0x8e425885bf0dd6 0x10940bb853d05b2 0x27ec08b802b0192 0xb8417e821517f6))) (q (q (w 0x191403388cf00e2 0x20d446580970bca 0x5fc2a1800311ae 0x242015c0050382) (w 0xb8439180491c0a 0x12cc015816f0276 0x704005800311ae 0x3404b801f003a)) (q (w 0x1184002803311be 0x1da400580050066 0x3600f835f0016 0x1401980a100f1) (w 0x2a00ec00d0016 0x142d6801d00de 0xb2c1af8232803f 0x3400583370be6)))) (q (q (q (w 0x22da00fc01d003e 0x1f94240826d00a6 0x86411085450aaa 0x17945cc8b8d0512) (w 0x7438986870016 0x5fc03688351196 0x14ea015c01f000a 0x126c02c81d70536)) (q (w 0x8c1288bc08067 0x3400c84f709de 0x8e015801f00da 0xcb409a8191030d) (w 0x235c5ce88b70093 0x17842ee85070b0e 0x126c00580330046 0xac00f800d00da))) (q (q (w 0x161c02c85d88047 0x9ac36b811b0536 0xe4216843508da 0xb542fd853d07ee) (w 0x130424d812f065a 0xce330806d000a 0x235c0e68e67069d 0x130409785fb173a)) (q (w 0x3714010403980da 0x17642c3803905be 0x7c01580330936 0x5fc34380050e26) (w 0x2c006801d0e5e 0x9bc4d28bfa8043 0x198402c82c50496 0x7c036802b0066)))))) (q (q (q (q (q (w 0x5fc34380050e26 0x2c006801d0e5e 0x4bc29e83148067 0x14c019802080a7) (w 0x1cbc0bf8687003e 0x19b2010c005003a 0xa9c29085e704f6 0xdbc3a587dd03a2)) (q (w 0xfdc274878507fa 0x4242ca85970aaa 0x1c4c2fd803905aa 0x20d44658409025e) (w 0x130401580530cc2 0x74397817f0d0e 0x129c01185d5000a 0x34010850711ae))) (q (q (w 0x2c024801f00da 0x5fc3438e3d0056 0x8600e80050e26 0x2c06d844303d5) (w 0x34010809708ea 0x233a010c01d06be 0x5fc036883504c2 0x7e010801f003a)) (q (w 0xbf410a818b196d 0x192c005809705c2 0x5fc00e8687000a 0x8400f8355119e) (w 0xcdc1434005803a 0x34002800b0be6 0x13d2002c01d06be 0x365a6800b89f6)))) (q (q (q (w 0x7607d8dc71abd 0x20f200fc0511165 0x180400240218372 0x5ac0fd8de28047) (w 0x1cb45e1402b800a 0x31ec0a18b630e02 0x5bc019c005151a 0xc3b488ab0966)) (q (w 0x140238025006a 0x17cc06d81be8073 0x113406340398072 0xe4024c179009a) (w 0x41a01cc35f108e 0x32c17e405386fa 0x94546822d02a2 0xde402cc005008e))) (q (q (w 0x13403d40398072 0x140bc8047004a 0xcdc0ac82fa80cf 0x11c0128a8d045a) (w 0x9459b406d800a 0x1b4459406f800a 0xfac15589a280db 0x19c30a83730806)) (q (w 0x140238025045a 0x22cc036805880cf 0x10ec5e140398072 0x92c3274059887a) (w 0x53c49d883b0232 0x141419e81e103b2 0xca036c00502de 0x22ac259816f006a))))) (q (q (q (q (w 0x1401280470006 0x100c123863a80e3 0x15a403686f10656 0x1dc0238025151a) (w 0x1c40684079800a 0xcf401e40719136 0x217c1bc8071007b 0x28d443340718072)) (q (w 0x8b419b80bd048e 0x140238025151a 0x96a040c0050d96 0x2a3411681651ac6) (w 0x2040028047004a 0x52040c0710072 0x8b4033861505ca 0x140238025151a))) (q (q (w 0xbea033c5ad10c6 0x8b40b28615002a 0x11c0128a8d0676 0x2040338015800a) (w 0x2254012c03900e2 0x19e45984170073 0x12038c65f0009 0xf84002408187ca)) (q (w 0x2461168004810b 0x12049c6950009 0x17d400240a18cba 0x2be2fb80048157) (w 0x1205ac6130009 0xfbc00240bb8c22 0x3061f58004817b 0x12062c6970009)))) (q (q (q (w 0x8bc00240c78462 0x34e11380048193 0x1206ac6150009 0x2a3400240d98d1e) (w 0x3760118c1881b7 0x1206fcc730009 0x35dc00240e39012 0x39e524800481cb)) (q (w 0x12075cd6d0009 0x39e400240ef8c9e 0x3d6773800481e7 0x1202dc05b0009) (w 0x44c00240fb9a7a 0x41e57480048207 0x12087c6210009 0xd9400241119422))) (q (q (w 0x601180008227 0x1208ac4010009 0xb440024047808e 0x46e5968004822f) (w 0x12090ce030009 0x34cc002412594f2 0x43608680048263 0xe9a09bc6530009)) (q (w 0xdd400240238046 0x4ee2c280048273 0x12043c0870009 0x1194002413d9d4a) (w 0x5163068004827f 0x120a4c2670009 0xc6c002414b88e6 0x5461928004829b))))))) (q (q (q (q (q (q (w 0x120a9c2e90009 0xa04002409f813e 0x56e17a800482b3 0x120aec6270009) (w 0x64c002407780ee 0x58659c800482bf 0x12009c0130009 0x1d400241658452)) (q (w 0x5ae0fa800480eb 0x120b8c3070009 0x47c0024035806a 0x48e0918004823f) (w 0x120b4c1690009 0x6540024173860a 0x2f406380d4800b 0x11442988d3a818f))) (q (q (w 0x49419581890246 0x31c01a808102ca 0x27a063c04702ae 0x540638135065a) (w 0x9601280670072 0x9201cc72d02a1 0x3ec18b406786b6 0x11c001893d02de)) (q (w 0x2ea204fc0bd096a 0x1fe25a816700fe 0x13046f7809f0112 0x35409d806f118e) (w 0x19c1ac8157008e 0x37bc1b8406f804a 0x5441778973024a 0x5bc0158cff1346)))) (q (q (q (w 0x1304001893d0966 0xae0ab8047006a 0x139444280171771 0x29412a80db01a6) (w 0xd4463802b02d6 0x1bc1ac8157008e 0x16ea015c02500ce 0x58c47e4035836a)) (q (w 0x24f41ac806c80df 0x1e2036c0250006 0x19c463806d06b2 0x92015c0250056) (w 0xae015806d9bfe 0x19a03cc34d11bd 0x45c01540678e5e 0x32c025889c813f))) (q (q (w 0x11c39188ab1346 0x1304001819d0122 0x31c0ce889a818f 0x16b2063c0910982) (w 0xac04f80c70096 0x20a04fc02b00a2 0xd3446f80e7087a 0x100a041c409028a)) (q (w 0x12f403d80e708fe 0x55c0ac808f07a6 0x5e4023844d009a 0xd3446f809f0106) (w 0x237c0fe8067004a 0x27c0338025069a 0x51454880e680f7 0x11140b940838102))))) (q (q (q (q (w 0x1ec033c0670106 0x2f41b8407b813e 0xd6c44a88de8107 0x96012807b069a) (w 0x1ec012872302bd 0x1ee048810e804b 0x1d2043c04d010d 0xac04fc02500ee)) (q (w 0xe407984508057 0x9201cc4b5035a 0xae036802b007a 0x14140b787a30015) (w 0x5ca005c025008e 0x3cc005403d806e 0x14140b784b30072 0xaa005c025008e))) (q (q (w 0x2c01540398096 0x9403b803c8017 0x54015800b00aa 0xef4012400b804a) (w 0x4544b980ba802b 0x55c00a8527021e 0x2c0128199008e 0xac03380390056)) (q (w 0xd74518400b813e 0x32445f40159a0e 0x11c25c8701021e 0x5402f402582de) (w 0x9200ac3cb0482 0xd6c16740258e5a 0x96012802b80aa 0xe64548b951165)))) (q (q (q (w 0x22fc0a6810d0029 0x11c396802f02ce 0x11417982150016 0x24cc43c806301e2) (w 0x9433e803906b6 0x22c21040158016 0x3d2012c00b0206 0x55c012800b008e)) (q (w 0x5422480170056 0x8541e5814c804b 0x21e40788b75099e 0x19f401c8b8d1266) (w 0x2c00a853d004a 0x394c779809a802b 0x44c1b082b5023a 0x142c07e8637053e))) (q (q (w 0x55c07a4025808e 0xbe224800b008e 0x55c098817b01dd 0x12e4012802e808b) (w 0xb3a012c0150056 0x112017c0ad172a 0x5bc00b833d0596 0x54012867d005e)) (q (w 0x336408f40158016 0x18cc5e18085092a 0x960ab829f0226 0x101416c82370615) (w 0xbe15383f1007e 0xbc2c58035180d 0x2645d982cb005f 0x20b40ab80251146)))))) (q (q (q (q (q (w 0x1a0c14a885f1136 0x30b427e835b051e 0xf8c2a581f11726 0x96005871306be) (w 0x3c44bd8215021d 0x24cc43c88c71166 0x960058015004a 0x27434f81cf1dc1)) (q (w 0xb2c1b1883d038e 0x7840978399019a 0x12443de871309fa 0xd7c0d48157006b) (w 0x227c416854b1726 0x4bc1cc800b1152 0x2622022c35b0e26 0xd8c41e89f1046a))) (q (q (w 0x55c02fc33d019a 0x231c459835903c2 0xd2012c025008a 0x4bc1cc8b930352) (w 0x39a01ac54b0e26 0x19f4005803906b6 0x560158015004a 0x5a44ff402580f6)) (q (w 0x1cb41708700808b 0x36447380638972 0x11c3898b93018a 0x19f40b780150016) (w 0x18c0734067804a 0x94033816f008e 0x19f403d4025802a 0xb3c031c54b171a)))) (q (q (q (w 0x54012800b015a 0x2c007837a802b 0x2c0318096804b 0x2dc46f4063804a) (w 0x56005801500c6 0xbbc0a4404b8096 0x34c06488390976 0xc46b816f022e)) (q (w 0x55c01b80de8007 0x3c00188b680c7 0xe005804b002a 0xc025c04701c5) (w 0x560248003802a 0x2e4a000cd7f0001 0xf2c33e854b1666 0x92024c0d5016a))) (q (q (w 0x49c0a04025802a 0x5e40238bfd02a6 0x2c007889d0e46 0x2c007889d007a) (w 0xe00a8003004a 0x25c02380490389 0x55c0488ee50016 0xa00ac003002a)) (q (w 0x63c001c0150096 0x33c2f98326802b 0x55c4598713014a 0x4b2012c0030112) (w 0x141c1ad893d01d2 0x17cc00c849b0ee2 0x940688157019e 0xf6c0018089002a))))) (q (q (q (q (w 0x22aa00ac3db0152 0xd8c41e827f0372 0x22cc42f8157019e 0x9600180891136) (w 0x1d3c04e82a30265 0x33c1b1883d11da 0x25ec039821d042e 0x231c01ec0f10112)) (q (w 0xd6c49988fb025a 0x344001800b004a 0x2272012c3db0006 0x914094404b8586) (w 0x19e0bc8047009a 0x134122813f011d 0x540128067008e 0x40400ac00302ae))) (q (q (w 0x941ac8014804b 0x960488af2802b 0xe0018051002a 0xa00ac2af1265) (w 0x6c1bd8047912a 0x21c001401b8016 0x1a409b401b8036 0xc00d804d80ea)) (q (w 0x6c6f580028037 0x19e0ce88a88037 0x10444e80630035 0x13400580470036) (w 0xe0018deb0006 0x4e426d80c90655 0x6e0ad802a8017 0x2e0a580810015)))) (q (q (q (w 0x28a00dc01b0075 0x2f0c075867d171a 0x2c29e84e303f6 0x39c075402b86b6) (w 0xac0058e3903f6 0x2ac71d400b8036 0x6e37786f50dfa 0x24ca005c7690015)) (q (w 0x2c015c8a906b6 0x8341a5400b8ed2 0xbb412b82c90dda 0x115403880af0b32) (w 0x3722020c1670e5a 0x18413880a7041a 0x10404a84511076 0x59c00b845500e2))) (q (q (w 0x32422840418006 0x5e00b804101a6 0x1c45e180ab0091 0x1061ad8017023e) (w 0xfc3cb800901c1 0x262a484230902 0x2426783cb01a9 0x25ec5f88217043a)) (q (w 0x2633180ab01e2 0x231c004811f1771 0x215c47d88791166 0x5c03884090082) (w 0xd2c59282928013 0x1cac6d88d7904ae 0x1c445cb811a807f 0xfc5e1816d0dea)))))))) (q (q (q (q (q (q (w 0xd6c411814302c6 0x324069801700e2 0x22cc71488c6807f 0x2410a803f10f2) (w 0x122004c02d0016 0x1c404889ff0dfa 0xfc0388044807f 0x42a004c00b0012)) (q (w 0xcf403480cd0596 0x1f40f0800300e2 0x5c5e140098012 0x240c780d9018a) (w 0x2e1ad80090f2a 0x10c01482b7019d 0x6407380d90bba 0x126c2f9818f03a6))) (q (q (w 0x2400580890006 0x2e1af80098ed2 0x226a004c0650011 0x227c416885f0002) (w 0x22000c01506ba 0x2c2004c7690016 0x6a005c12b0662 0x24c15480bb1b1e)) (q (w 0x48200ac7230ee6 0x114a004c0090ee6 0x3045e181630376 0xdc4041807f0306) (w 0x1bc4b940178012 0x2ac0b081bb0066 0x138c0fd8bc3024a 0x8c1d283ab002e)))) (q (q (q (w 0x42c059883c802f 0xc1658d9f069e 0x1f5c06b82748033 0x41c00c81e500d6) (w 0xb2c00480831162 0x58c1a540198006 0x34c4b98b250286 0x1cac36b801b81b6)) (q (w 0x19f40558161024a 0x7ec5c680bf1786 0x5c00c853d09c6 0x8c16580550966) (w 0x308a00bc0030012 0xd040e380ab01b2 0x1fc0c183631786 0x1b6a00cc10701fe))) (q (q (w 0x1c25187d70562 0x41c060801903ca 0x241b880831162 0x1cac00d83d2800f) (w 0x19f40558161024a 0x138c0fd8b8d1786 0x5c00380230a7a 0xd7c16580230012)) (q (w 0x107c5eb80f8800f 0x13c14c84fd0cc6 0x14f42718bc30796 0x158c26c81551276) (w 0x227c1cc81e11b6a 0x244518649105a 0x141419e812f0966 0x154003835f0006))))) (q (q (q (q (w 0x317a003c8b30e26 0x59c4428bb901a6 0xd141a380d702c6 0x22c408382430182) (w 0x2404180ed06e2 0xdbc02b40178006 0xa44146809908f2 0x25ec10a821d042e)) (q (w 0x3dc4b940198006 0x584092872b0376 0x3b400b82431bde 0xb2c1ad890f0032) (w 0x2430f8bf30142 0x5e0018399106e 0x1c00b835b10f1 0x25ca00bc00706b2))) (q (q (w 0x39c072811901a6 0x158c26c800d029e 0xb3c25985051b6a 0x24013835b0142) (w 0x1c00181e1067a 0xd64003400d802e 0x1e09e802b001a 0x16c06d86fd03f1)) (q (w 0x3bec455801d1046 0x2401388b31146 0x28419882cb0222 0x1f4016400d8006) (w 0x1c0068359000e 0x1c340d2400d8056 0x1b546c780050d3e 0x1dcc4b782cb002a)))) (q (q (q (w 0x228c39180a101ba 0x228c32480030012 0xeb200bc0030012 0x128c0618df90632) (w 0xaa400a86dd000a 0x24c4b782cb02e2 0x1c8c00480a10ee6 0x3400380170662)) (q (w 0x14033800c800b 0xa5404c802e800b 0xb2c0f8828f0d06 0x4145d9867d0142) (w 0xe4389854b0002 0x22cc44d88a310be 0x1304004889f105a 0x3c400c4001800a))) (q (q (w 0x21e430f80a10596 0xd6c1ac83df118e 0x13040048001077e 0xd7c0164001800a) (w 0xb2003c0011166 0x6000800706b2 0x19f41af80a10069 0x20b4459854b171a)) (q (w 0x28402f4007913e 0xd6c463835903c2 0x4002807d000e 0x402000c03b027a) (w 0x609e800106b2 0x22cc2f980210119 0x22cc1af82cb00a2 0x1600088ab00a2)))))) (q (q (q (w 0x24cc3ca803d106d 0xe641df835b10f2 0x400281e300a2 0x24f2003c00506b2) (w 0x144002800706b6 0x1600080d10002 0x330c0e1874b0061 0x228c42f889b07f2)) (q (w 0x1e1ad80030012 0xfe4169817d15bd 0x86c46381090c92 0x1e5400388b3025a) (w 0xc00080510012 0x1600080d1000a 0x123c1f6842f00b9 0x32641b1824c800f))) (q (w 0xfe40848cc30386 0x2c44d80071156 0x284165815d00b2 0x24451885f0c92) (w 0xc0008005091e 0x7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12953485409),(1,106114952921140),(2,12953485439),(4,1646785),(7,116560312934465),(8,1067474621144481888),(9,140753327751361),(15,98964368785460),(18,181),(27,17249050677),(37,864790094702878772),(40,2072672),(41,106111328583708),(60,138551351017525),(73,2072813),(75,14228652116),(80,233),(92,139104060350529),(163,9445872513898264395840),(203,139105000063029),(247,106113677860960),(260,106115691053182),(322,633897541549340921010334974048),(444,138551351476276),(493,16913006772),(583,141300197212256),(592,14026940512),(948,1581237),(1428,1153027620231119008),(1906,1482905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2480437 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x4c36d80110509 0x123c00482090942 0xd6c00140078596 0x1400080528007) (w 0xc1ac801e8013 0x2ca2001c0090002 0x123c050833d000e 0x4001800503de)) (q (w 0xd6c1bc40018ed2 0x22ca001c0010e5e 0x51a002c00100f2 0x4391889d006e) (w 0x1c04980b8800f 0x12a001c003000a 0x4001809706b6 0x1c8c0498196800f))) (q (q (w 0x12c00380050013 0x940008003012e 0x1e00083da800b 0xe0028ee50005) (w 0x14400780091139 0x940018001000e 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h28 h30 h44 h56 h58 h59 h60 h64 h74 h84 h93 h94 h120 h122
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u86 := (R u22 Z1076 22)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3749,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z827 1),Z1799,Z2541⟩,⟨⟨(R u7 Z306 7),Z3965,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u93 Z1064 93),(R u101 (R u71 Z1997 71) 101),(R u22 Z2760 22)⟩,⟨⟨Z494,Z4103,Z494,Z494⟩,Z1341,Z2250,(R (R u121 Z2945 121) u122 122)⟩,⟨(R (R Z699 u74 74) u94 94),Z1585,Z2376,Z3320⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u22 Z883 22),Z1845,Z2604⟩,⟨⟨(R u7 Z336 7),Z4021,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1148 7),(R u120 Z2057 120),Z2817⟩,⟨⟨Z531,Z4123,Z531,Z531⟩,Z1389,(R u37 Z2278 37),(R u121 Z3137 121)⟩,⟨(R u71 Z733 71),Z1637,Z2411,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3916,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z942 u20 20),(R u37 Z1885 37),Z2646⟩,⟨⟨(R u71 Z368 71),Z4041,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1207 u20 20) u56 56),Z2117,(R u120 Z2887 120)⟩,⟨⟨Z578,Z4148,Z578,Z578⟩,(R u93 Z1487 93),Z2332,(R (R Z3210 u94 94) u122 122)⟩,⟨Z771,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3501⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3943,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z1005 84),(R u37 Z1913 37),(R u120 (R u84 Z2692 84) 120)⟩,⟨⟨Z444,Z4078,Z444,Z444⟩,(R u121 (R u93 Z1268 93) 121),Z2181,(R u57 Z2924 57)⟩,⟨(R u93 Z628 93),(R u30 (R Z1523 u29 29) 30),Z2356,Z3262⟩,⟨Z796,Z1750,Z2487,Z3647⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3756,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z843 65),Z1818,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3969,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u30 (R u22 Z1081 22) 30),Z2022,(R u22 Z2772 22)⟩,⟨⟨Z503,Z4107,Z503,Z503⟩,Z1358,Z2256,(R u121 Z3039 121)⟩,⟨(R (R Z704 u74 74) u94 94),(R u93 Z1590 93),Z2383,Z3324⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3897,(R u1 Z42 1),(R u1 Z42 1)⟩,Z899,Z1852,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u7 Z341 7),Z4025,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1163 71),(R u57 Z2070 57),(R Z2829 u56 56)⟩,⟨⟨Z540,Z4131,Z540,Z540⟩,Z1393,(R u37 Z2290 37),(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u71 Z742 71),Z1642,Z2418,Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3923,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z948 84),(R u101 Z1891 101),(R u60 Z2655 60)⟩,⟨⟨Z387,Z4049,Z387,Z387⟩,(R u84 Z1225 84),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z2891 120)⟩,⟨⟨Z591,Z4156,Z591,Z591⟩,(R (R u93 Z1497 93) u94 94),Z2340,Z3227⟩,⟨Z776,(R u101 (R u65 Z1704 65) 101),Z2465,Z3545⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3948,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1011 84),(R u101 Z1934 101),(R u37 Z2714 37)⟩,⟨⟨Z452,Z4084,Z452,Z452⟩,(R u121 Z1276 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z2928 57)⟩,⟨(R u93 Z637 93),Z1560,Z2362,Z3294⟩,⟨Z800,Z1754,(R u57 Z2497 57),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z856 65),Z1825,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z327 71),Z3973,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u30 (R u22 Z1093 22) 30),(R Z2035 u56 56),(R u120 Z2781 120)⟩,⟨⟨Z514,Z4113,Z514,Z514⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2264,Z3105⟩,⟨(R u7 Z713 7),(R u93 Z1595 93),Z2389,Z3351⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3905,(R u65 Z64 65),(R u65 Z64 65)⟩,Z910,Z1867,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R Z360 u136 136),Z4029,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u71 Z1171 71),Z2086,(R u120 Z2836 120)⟩,⟨⟨Z547,Z4135,Z547,Z547⟩,(R u84 Z1425 84),(R u101 Z2310 101),Z3166⟩,⟨(R u71 Z749 71),(R Z1655 u94 94),Z2433,Z3427⟩⟩,⟨⟨⟨Z156,Z3928,Z156,Z156⟩,Z969,(R u101 Z1898 101),Z2676⟩,⟨⟨(R u1 Z398 1),Z4068,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1235,Z2145,(R u120 Z2901 120)⟩,⟨(R Z596 u74 74),(R u30 Z1513 30),Z2344,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z782,Z1726,Z2477,Z3609⟩⟩,⟨⟨⟨(R u22 Z267 22),Z3952,(R u22 Z267 22),(R u22 Z267 22)⟩,(R u84 Z1019 84),(R u101 Z1939 101),(R u101 Z2732 101)⟩,⟨⟨Z456,Z4088,Z456,Z456⟩,Z1288,Z2209,(R u121 Z2937 121)⟩,⟨Z652,Z1572,Z2368,(R u120 Z3304 120)⟩,⟨Z804,Z1760,Z2511,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u22 Z871 22),(R (R Z1840 u44 44) u164 164),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z332 71),Z3979,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1129,(R u120 Z2053 120),(R u120 Z2793 120)⟩,⟨⟨Z523,Z4118,Z523,Z523⟩,Z1385,(R Z2273 u124 124),(R u57 Z3116 57)⟩,⟨(R u7 Z722 7),Z1606,Z2404,Z3372⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3912,(R u65 Z71 65),(R u65 Z71 65)⟩,Z932,(R u37 Z1873 37),Z2642⟩,⟨⟨(R u71 Z364 71),Z4037,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1177,(R u121 Z2102 121),Z2843⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4141,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1432,(R u101 Z2320 101),(R Z3205 u122 122)⟩,⟨Z764,Z1659,Z2444,Z3469⟩⟩,⟨⟨⟨Z178,Z3936,Z178,Z178⟩,(R u84 Z1000 84),Z1905,(R u84 Z2683 84)⟩,⟨⟨(R u65 Z424 65),Z4072,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1250 57),(R (R Z2167 u74 74) u122 122),(R u120 Z2909 120)⟩,⟨(R (R Z620 u5 5) u29 29),(R u30 (R u22 Z1517 22) 30),Z2348,Z3258⟩,⟨Z790,Z1732,Z2483,Z3633⟩⟩,⟨⟨⟨Z291,Z3958,Z291,Z291⟩,Z1023,(R u37 (R u7 Z1971 7) 37),(R u101 Z2745 101)⟩,⟨⟨Z460,Z4094,Z460,Z460⟩,(R (R (R Z1337 u74 74) u94 94) u122 122),Z2219,(R u121 Z2941 121)⟩,⟨(R u30 Z671 30),(R u93 Z1581 93),Z2372,(R Z3313 u124 124)⟩,⟨Z809,Z1773,(R u121 Z2525 121),Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3750,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z830 1),Z1813,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u7 Z314 7),Z3966,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u93 Z1067 93),(R u101 (R u71 Z1999 71) 101),(R u22 Z2762 22)⟩,⟨⟨Z496,Z4104,Z496,Z496⟩,Z1352,Z2251,(R u121 Z3036 121)⟩,⟨(R (R Z701 u74 74) u94 94),Z1586,Z2377,Z3321⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,Z884,Z1846,Z2606⟩,⟨⟨(R u7 Z338 7),Z4022,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1149 7),Z2059,Z2819⟩,⟨⟨Z532,Z4128,Z532,Z532⟩,Z1390,(R u37 Z2281 37),(R u121 (R u93 Z3138 93) 121)⟩,⟨(R u71 Z736 71),Z1638,Z2412,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3919,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z944 84),(R u37 (R Z1888 u5 5) 37),Z2647⟩,⟨⟨(R u71 Z369 71),Z4043,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1213 84),Z2124,(R u120 Z2888 120)⟩,⟨⟨Z579,Z4151,Z579,Z579⟩,(R (R u93 Z1494 93) u94 94),Z2333,Z3211⟩,⟨Z773,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3503⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3945,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1007 84),(R Z1931 u166 166),Z2700⟩,⟨⟨Z446,Z4079,Z446,Z446⟩,(R u121 Z1270 121),Z2185,(R u57 Z2925 57)⟩,⟨(R u93 Z631 93),Z1553,Z2358,Z3263⟩,⟨Z797,Z1751,Z2488,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3757,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z845 65),Z1819,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 Z319 71),Z3970,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u30 (R u22 Z1085 22) 30),Z2026,(R u22 Z2773 22)⟩,⟨⟨Z505,Z4108,Z505,Z505⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2258,(R u121 Z3040 121)⟩,⟨Z705,(R u93 Z1591 93),Z2385,Z3325⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3898,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z904 84),Z1858,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u7 Z342 7),Z4026,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1165 71),(R u57 Z2074 57),(R Z2830 u56 56)⟩,⟨⟨Z541,Z4132,Z541,Z541⟩,Z1421,(R Z2299 u173 173),(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u71 Z745 71),Z1651,Z2420,Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3924,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z950 84),(R u101 Z1892 101),(R u60 Z2661 60)⟩,⟨⟨(R u1 Z389 1),Z4065,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u120 (R u84 Z1226 84) 120),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z2893 120)⟩,⟨⟨(R Z593 u74 74),Z4157,(R Z593 u74 74),(R Z593 u74 74)⟩,(R (R u93 Z1498 93) u94 94),Z2341,Z3231⟩,⟨Z777,Z1712,Z2468,Z3560⟩⟩,⟨⟨⟨Z189,Z3949,Z189,Z189⟩,(R u84 Z1013 84),(R u101 Z1936 101),(R u37 Z2716 37)⟩,⟨⟨Z453,Z4085,Z453,Z453⟩,(R u121 Z1277 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u93 Z641 93),Z1562,Z2365,(R u120 Z3298 120)⟩,⟨Z801,Z1755,(R u57 Z2499 57),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R u65 Z25 65),(R u65 Z25 65)⟩,Z859,Z1831,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z328 71),Z3974,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u30 (R u22 Z1094 22) 30),Z2048,Z2784⟩,⟨⟨Z515,Z4114,Z515,Z515⟩,Z1374,Z2267,(R u57 Z3106 57)⟩,⟨(R u7 Z714 7),Z1597,Z2392,Z3352⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3906,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z915 u86 86),Z1868,Z2637⟩,⟨⟨(R u71 Z361 71),Z4032,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1172 71),(R u121 Z2093 121),(R u120 Z2837 120)⟩,⟨⟨Z548,Z4138,Z548,Z548⟩,Z1426,(R u101 Z2311 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z751 71),(R Z1656 u94 94),Z2434,Z3443⟩⟩,⟨⟨⟨Z159,Z3929,Z159,Z159⟩,(R u84 Z997 84),(R u101 Z1899 101),(R u84 Z2677 84)⟩,⟨⟨(R u1 Z401 1),Z4069,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u57 Z1239 57),Z2148,(R u120 Z2906 120)⟩,⟨Z597,(R u30 (R u22 Z1514 22) 30),Z2345,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z785,Z1727,Z2479,Z3610⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3953,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z1020 84),(R u101 Z1940 101),(R u101 Z2734 101)⟩,⟨⟨Z457,Z4090,Z457,Z457⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2214,(R u121 Z2938 121)⟩,⟨(R u30 Z655 30),(R Z1577 u29 29),Z2369,(R u120 Z3305 120)⟩,⟨Z805,Z1761,(R u121 Z2516 121),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3824,(R u65 Z33 65),(R u65 Z33 65)⟩,Z873,(R (R Z1842 u44 44) u164 164),Z2594⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4017,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1135 7),(R u120 Z2054 120),Z2796⟩,⟨⟨Z525,Z4120,Z525,Z525⟩,Z1386,(R Z2274 u124 124),(R u57 Z3117 57)⟩,⟨(R u7 Z723 7),(R u30 Z1608 30),Z2406,Z3382⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3913,(R Z87 u74 74),(R Z87 u74 74)⟩,Z935,(R u37 Z1876 37),Z2643⟩,⟨⟨(R u71 Z365 71),Z4038,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1182,(R u121 Z2106 121),Z2847⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4142,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u84 Z1434 84),Z2325,(R (R Z3206 u94 94) u122 122)⟩,⟨Z765,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3472⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3938,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z1001 84),(R u37 Z1906 37),(R u120 Z2685 120)⟩,⟨⟨(R u65 Z431 65),Z4073,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u57 Z1251 57),(R (R Z2168 u74 74) u122 122),(R u120 Z2910 120)⟩,⟨(R (R Z623 u5 5) u29 29),(R u30 (R u22 Z1518 22) 30),Z2351,Z3259⟩,⟨Z791,Z1734,Z2484,Z3635⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),Z3959,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,(R u22 Z1030 22),(R u37 (R u7 Z1973 7) 37),Z2748⟩,⟨⟨Z461,Z4099,Z461,Z461⟩,(R (R Z1338 u74 74) u122 122),Z2220,(R u121 Z2942 121)⟩,⟨(R u30 Z672 30),(R u93 Z1582 93),Z2373,Z3317⟩,⟨Z811,Z1787,(R u121 Z2529 121),Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3752,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z833 u145 145),Z1814,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u7 Z315 7),Z3967,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1072 u69 69) u86 86),(R u101 (R u71 Z2000 71) 101),Z2770⟩,⟨⟨Z499,Z4105,Z499,Z499⟩,Z1353,Z2253,(R u121 Z3037 121)⟩,⟨(R Z702 u94 94),Z1588,Z2380,Z3322⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3895,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z892 84),Z1848,Z2610⟩,⟨⟨(R u7 Z339 7),Z4023,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1158 71),Z2064,Z2821⟩,⟨⟨Z535,Z4129,Z535,Z535⟩,Z1391,(R u37 Z2284 37),(R u121 Z3142 121)⟩,⟨(R u71 Z739 71),Z1639,Z2414,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3920,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z945 84),(R u101 Z1889 101),(R u60 Z2649 60)⟩,⟨⟨(R u71 Z370 71),Z4044,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u120 (R u84 Z1215 84) 120),Z2126,(R u120 Z2889 120)⟩,⟨⟨Z580,Z4152,Z580,Z580⟩,(R (R u93 Z1495 93) u94 94),Z2335,Z3225⟩,⟨Z774,(R u101 (R u65 Z1698 65) 101),Z2462,Z3505⟩⟩,⟨⟨⟨Z185,Z3946,Z185,Z185⟩,(R u84 Z1008 84),(R u101 Z1932 101),(R u37 Z2703 37)⟩,⟨⟨Z447,Z4080,Z447,Z447⟩,(R u121 Z1271 121),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z2926 57)⟩,⟨Z632,Z1558,Z2359,(R u120 Z3292 120)⟩,⟨Z798,Z1752,(R u57 Z2490 57),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3767,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z849 65),Z1822,Z2573⟩,⟨⟨(R u71 Z320 71),Z3971,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u30 (R u22 Z1087 22) 30),Z2029,(R Z2774 u56 56)⟩,⟨⟨Z509,Z4109,Z509,Z509⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2260,(R u121 Z3041 121)⟩,⟨(R u7 Z707 7),(R u93 Z1592 93),Z2386,Z3327⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3903,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z905 84),Z1865,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u7 Z343 7),Z4027,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1167 71),(R u57 Z2076 57),(R u120 Z2833 120)⟩,⟨⟨Z544,Z4133,Z544,Z544⟩,(R u84 Z1422 84),(R u101 Z2304 101),(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u71 Z746 71),(R Z1653 u94 94),Z2430,Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3926,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z952 84),(R u101 Z1895 101),(R (R Z2670 u20 20) u56 56)⟩,⟨⟨(R u1 Z395 1),Z4066,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u120 (R u84 Z1227 84) 120),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z2896 120)⟩,⟨⟨(R Z594 u74 74),Z4160,(R Z594 u74 74),(R Z594 u74 74)⟩,(R u30 (R u22 Z1511 22) 30),Z2342,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z778,Z1723,Z2472,Z3602⟩⟩,⟨⟨⟨Z247,Z3950,Z247,Z247⟩,(R u84 Z1017 84),(R u101 Z1937 101),(R Z2722 u181 181)⟩,⟨⟨Z454,Z4086,Z454,Z454⟩,(R u121 (R u93 Z1279 93) 121),Z2197,(R u121 Z2935 121)⟩,⟨(R u93 Z644 93),Z1563,Z2366,(R u120 Z3299 120)⟩,⟨Z802,Z1756,(R u57 Z2503 57),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3820,(R u65 Z26 65),(R u65 Z26 65)⟩,Z864,Z1837,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z330 71),Z3975,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u30 (R u22 Z1096 22) 30),(R u120 Z2049 120),(R u120 Z2790 120)⟩,⟨⟨Z519,Z4115,Z519,Z519⟩,Z1379,(R Z2270 u124 124),(R u57 Z3110 57)⟩,⟨(R u7 Z716 7),Z1598,Z2394,Z3353⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3909,(R u65 Z67 65),(R u65 Z67 65)⟩,Z917,Z1869,Z2639⟩,⟨⟨(R u71 Z362 71),Z4033,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1174 71),(R u121 Z2096 121),(R u120 Z2839 120)⟩,⟨⟨Z551,Z4139,Z551,Z551⟩,(R u84 Z1428 84),(R u101 Z2313 101),Z3186⟩,⟨Z758,Z1657,Z2435,Z3446⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3930,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z998 84),(R u101 Z1901 101),(R u120 Z2679 120)⟩,⟨⟨(R u1 Z402 1),Z4070,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u57 Z1244 57),(R Z2164 u122 122),(R u120 Z2907 120)⟩,⟨(R Z598 u74 74),(R u30 (R u22 Z1515 22) 30),Z2346,Z3254⟩,⟨Z787,Z1728,Z2480,Z3613⟩⟩,⟨⟨⟨Z284,Z3954,Z284,Z284⟩,(R u84 Z1021 84),(R u101 Z1941 101),(R u101 Z2736 101)⟩,⟨⟨Z458,Z4091,Z458,Z458⟩,Z1316,Z2217,(R u121 Z2939 121)⟩,⟨(R u30 Z664 30),(R Z1579 u29 29),Z2370,Z3306⟩,⟨Z806,Z1763,(R u121 Z2519 121),Z3696⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3825,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u22 Z881 22),(R (R Z1843 u44 44) u164 164),Z2600⟩,⟨⟨Z334,Z4019,Z334,Z334⟩,(R u7 Z1139 7),Z2055,(R Z2804 u86 86)⟩,⟨⟨Z526,Z4121,Z526,Z526⟩,Z1387,(R Z2275 u124 124),(R u121 Z3132 121)⟩,⟨(R u7 Z725 7),(R u30 Z1609 30),Z2408,Z3384⟩⟩,⟨⟨⟨Z88,Z3914,Z88,Z88⟩,(R Z938 u20 20),(R u37 Z1879 37),Z2644⟩,⟨⟨(R u71 Z366 71),Z4039,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u22 Z1184 22),(R u121 Z2109 121),Z2858⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4145,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u84 Z1437 84),Z2329,(R (R Z3207 u94 94) u122 122)⟩,⟨Z768,(R u37 (R u1 Z1672 1) 37),(R (R Z2457 u44 44) u176 176),Z3475⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3939,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1002 84),(R u37 Z1907 37),(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨(R Z436 u74 74),Z4074,(R Z436 u74 74),(R Z436 u74 74)⟩,(R Z1256 u29 29),(R (R Z2169 u74 74) u122 122),(R u120 Z2911 120)⟩,⟨(R (R Z624 u5 5) u29 29),(R u30 Z1519 30),Z2353,Z3260⟩,⟨Z794,Z1735,Z2485,Z3644⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u86 86),Z3962,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,(R u93 Z1060 93),(R u37 (R u7 Z1974 7) 37),Z2753⟩,⟨⟨Z465,Z4100,Z465,Z465⟩,(R (R (R Z1339 u74 74) u94 94) u122 122),Z2221,(R u121 Z2943 121)⟩,⟨(R Z674 u142 142),(R u93 Z1583 93),Z2374,Z3318⟩,⟨(R u1 Z814 1),Z1788,(R u121 Z2532 121),Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3754,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z840 65),Z1817,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u7 Z316 7),Z3968,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u30 (R u22 Z1078 22) 30),Z2011,(R u22 Z2771 22)⟩,⟨⟨Z500,Z4106,Z500,Z500⟩,Z1355,Z2254,(R u121 Z3038 121)⟩,⟨(R (R Z703 u74 74) u94 94),Z1589,Z2382,Z3323⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3896,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z894 84),Z1851,Z2613⟩,⟨⟨(R u7 Z340 7),Z4024,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1161 71),(R u57 Z2067 57),Z2824⟩,⟨⟨Z538,Z4130,Z538,Z538⟩,Z1392,(R u37 Z2287 37),(R u121 Z3143 121)⟩,⟨(R u71 Z740 71),Z1641,Z2415,Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3922,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z947 84),(R u101 Z1890 101),Z2650⟩,⟨⟨Z386,Z4048,Z386,Z386⟩,(R u120 Z1217 120),Z2135,(R u120 Z2890 120)⟩,⟨⟨Z581,Z4153,Z581,Z581⟩,(R (R u93 Z1496 93) u94 94),Z2336,Z3226⟩,⟨Z775,(R u101 (R u65 Z1703 65) 101),Z2463,Z3506⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3947,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z1009 84),(R u101 Z1933 101),(R u37 Z2712 37)⟩,⟨⟨Z450,Z4083,Z450,Z450⟩,(R u121 (R u93 Z1274 93) 121),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z2927 57)⟩,⟨(R u93 Z635 93),Z1559,Z2361,Z3293⟩,⟨Z799,Z1753,(R u57 Z2493 57),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3795,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z854 65),Z1824,Z2586⟩,⟨⟨(R u71 Z321 71),Z3972,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u30 (R u22 Z1091 22) 30),(R Z2034 u56 56),(R u120 Z2780 120)⟩,⟨⟨Z512,Z4112,Z512,Z512⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2262,(R Z3050 u124 124)⟩,⟨(R u7 Z710 7),(R u93 Z1594 93),Z2388,Z3328⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3904,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z906 84),Z1866,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u7 Z344 7),Z4028,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1169 71),(R u57 Z2080 57),(R u120 Z2834 120)⟩,⟨⟨Z546,Z4134,Z546,Z546⟩,Z1423,(R u101 Z2307 101),Z3158⟩,⟨(R u71 Z748 71),(R Z1654 u94 94),Z2432,Z3425⟩⟩,⟨⟨⟨Z141,Z3927,Z141,Z141⟩,Z958,(R u101 Z1896 101),(R u120 Z2674 120)⟩,⟨⟨(R u1 Z396 1),Z4067,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u120 Z1228 120),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z2900 120)⟩,⟨⟨(R Z595 u74 74),Z4167,(R Z595 u74 74),(R Z595 u74 74)⟩,(R u30 Z1512 30),Z2343,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z779,Z1724,Z2474,Z3608⟩⟩,⟨⟨⟨(R u22 Z259 22),Z3951,(R u22 Z259 22),(R u22 Z259 22)⟩,(R u84 Z1018 84),(R u101 Z1938 101),(R u101 Z2729 101)⟩,⟨⟨Z455,Z4087,Z455,Z455⟩,(R u121 (R u93 Z1280 93) 121),Z2201,(R u121 Z2936 121)⟩,⟨(R Z647 u69 69),Z1571,Z2367,Z3300⟩,⟨Z803,Z1758,(R u57 Z2506 57),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3821,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u22 Z869 22),(R (R Z1839 u44 44) u164 164),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z331 71),Z3978,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R u22 Z1099 22) u150 150),(R u120 Z2051 120),(R u120 Z2791 120)⟩,⟨⟨Z522,Z4116,Z522,Z522⟩,Z1384,(R Z2272 u124 124),(R u57 Z3111 57)⟩,⟨(R u7 Z720 7),Z1604,Z2401,Z3359⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3910,(R u65 Z68 65),(R u65 Z68 65)⟩,Z928,Z1870,Z2641⟩,⟨⟨(R u71 Z363 71),Z4035,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1175 71),(R u121 Z2100 121),(R u120 Z2841 120)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4140,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u84 Z1431 84),(R u101 Z2317 101),Z3192⟩,⟨Z759,(R Z1658 u94 94),Z2439,Z3449⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3935,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u84 Z999 84),(R u101 (R Z1904 u69 69) 101),(R u120 (R u84 Z2680 84) 120)⟩,⟨⟨(R Z410 u137 137),Z4071,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u57 Z1245 57),(R (R Z2166 u74 74) u122 122),(R u120 Z2908 120)⟩,⟨Z599,(R u30 Z1516 30),Z2347,Z3257⟩,⟨Z788,Z1729,Z2482,Z3632⟩⟩,⟨⟨⟨Z288,Z3955,Z288,Z288⟩,(R u84 Z1022 84),(R u37 (R u7 Z1962 7) 37),(R u101 Z2742 101)⟩,⟨⟨Z459,Z4092,Z459,Z459⟩,(R (R Z1336 u94 94) u122 122),Z2218,(R u121 Z2940 121)⟩,⟨(R u30 Z668 30),(R u93 Z1580 93),Z2371,(R u120 Z3310 120)⟩,⟨Z808,Z1765,(R u121 Z2523 121),Z3701⟩⟩⟩,⟨⟨⟨⟨Z35,Z3854,Z35,Z35⟩,(R u22 Z882 22),(R (R Z1844 u44 44) u164 164),Z2601⟩,⟨⟨(R u7 Z335 7),Z4020,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1146 7),(R u120 Z2056 120),Z2806⟩,⟨⟨Z529,Z4122,Z529,Z529⟩,Z1388,Z2276,(R u121 Z3136 121)⟩,⟨(R Z728 u143 143),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2409,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3915,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z940 u20 20),(R u37 Z1880 37),Z2645⟩,⟨⟨(R u71 Z367 71),Z4040,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u22 Z1196 22),Z2112,(R u120 Z2886 120)⟩,⟨⟨Z577,Z4147,Z577,Z577⟩,(R u93 Z1485 93),Z2330,(R (R Z3209 u94 94) u122 122)⟩,⟨Z770,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3500⟩⟩,⟨⟨⟨Z182,Z3942,Z182,Z182⟩,(R u84 Z1004 84),(R u37 Z1910 37),(R u84 Z2689 84)⟩,⟨⟨Z443,Z4077,Z443,Z443⟩,(R u121 Z1265 121),Z2170,(R u57 Z2923 57)⟩,⟨Z626,(R u30 (R u22 Z1520 22) 30),Z2354,Z3261⟩,⟨Z795,Z1749,Z2486,Z3645⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3963,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1062,(R u101 (R u71 Z1988 71) 101),Z2758⟩,⟨⟨Z493,Z4102,Z493,Z493⟩,(R (R (R Z1340 u74 74) u94 94) u122 122),Z2222,(R u121 Z2944 121)⟩,⟨Z682,Z1584,Z2375,Z3319⟩,⟨(R u1 Z825 1),Z1791,Z2537,Z3746⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
