import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2296213 : Store4 := (node (node (node (node (node (lf 286739) (lf 3154485291) (lf 122060287959190) (lf 11543830572)) (node (lf 1302663) (lf 1499191) (lf 53332690051105) (lf 116559507521576)) (node (lf 6715326495144419672198) (lf 35738289045536) (lf 131957301805228) (lf 126457259802696)) (node (lf 53330676293657) (lf 6241755205) (lf 3178765) (lf 53330676293657))) (node (node (lf 13221568645) (lf 8707709976289488486540) (lf 136903762026697) (lf 15435874311)) (node (lf 1543675923) (lf 16711688361) (lf 7315677221) (lf 131952938975276)) (node (lf 2080612379) (lf 46734412161093) (lf 62129789829200) (lf 1032271)) (node (lf 2886000675) (lf 909391) (lf 3326235) (lf 2886000675))) (node (node (lf 40133315338245) (lf 11879702695) (lf 53332555817045) (lf 13892780056)) (node (lf 46731190542357) (lf 499741) (lf 127558852591782) (lf 12885450816)) (node (lf 1302559) (lf 56630687899719) (lf 2105565) (lf 15033417824)) (node (lf 368677) (lf 132506252353741) (lf 3293515) (lf 368677))) (node (node (lf 24740957888517) (lf 62125695672337) (lf 14832738461) (lf 13892812828)) (node (lf 1237015) (lf 35738356211743) (lf 7449960547) (lf 14362001475)) (node (lf 14966841503) (lf 128106595147973) (lf 17248821441) (lf 14966841503)) (node (lf 88859811120685952352403462) (lf 46734747664404) (lf 3342701) (lf 88859811120685952352403462)))) (node (node (node (lf 1335429) (lf 10994736874783114616866) (lf 119311441764553) (lf 12886007872)) (node (lf 927837191354318982) (lf 3691298838) (lf 53332622934048) (lf 131952670539816)) (node (lf 18143619768329) (lf 12953559201) (lf 69826572574823) (lf 14227767375)) (node (lf 123705863954585) (lf 14832771277) (lf 3244303) (lf 123705863954585))) (node (node (lf 11074183301) (lf 3288719403) (lf 136904298930329) (lf 2031623)) (node (lf 5570256915) (lf 136352328237224) (lf 7248560164) (lf 12214362166)) (node (lf 10404368998033204142098) (lf 4899512325) (lf 9445818464107210014928) (lf 126458065109076)) (node (lf 11208532131) (lf 1958095) (lf 3309863) (lf 11208532131))) (node (node (lf 22541666230281) (lf 12819226795) (lf 53332555767837) (lf 126454038577176)) (node (lf 46731190509573) (lf 4094009373) (lf 132506789404873) (lf 13893107776)) (node (lf 6375612447) (lf 127008023060679) (lf 1810621) (lf 16644964464)) (node (lf 92370051022980) (lf 8855446076609906966672) (lf 3342673) (lf 92370051022980))) (node (node (lf 9887652997286160605188) (lf 62126769446929) (lf 69825498701911) (lf 126454307012636)) (node (lf 30238650343447) (lf 4228309039) (lf 1941613) (lf 15435874371)) (node (lf 53328528793629) (lf 7969930299079227113608) (lf 1157561459784024256) (lf 53328528793629)) (node (lf 127005875364007) (lf 990910679573102740) (lf 3309935) (lf 127005875364007)))) (node (node (node (lf 1335443) (lf 59926672416811) (lf 136904298930391) (lf 13422878792)) (node (lf 5435957257) (lf 104465886920854) (lf 9445746397716005191840) (lf 105564659515436)) (node (lf 17593863929864) (lf 1597507) (lf 110620845065368920025317422) (lf 15033172047)) (node (lf 123705863905425) (lf 13758931085) (lf 3211543) (lf 123705863905425))) (node (node (lf 188423) (lf 3154468903) (lf 6376104027) (lf 92369177608216)) (node (lf 10403111059) (lf 4161241114) (lf 1892455) (lf 13893025846)) (node (lf 51129505521691) (lf 5704818693) (lf 9445818463007429755056) (lf 123159664394326)) (node (lf 1351717) (lf 62128917192777) (lf 3309867) (lf 1351717))) (node (node (lf 79791760533807327459983364) (lf 26941189365801) (lf 12839366271999406604316) (lf 92369446043676)) (node (lf 117108525670547) (lf 12684992669) (lf 128108608430249) (lf 126456722931776)) (node (lf 6375596055) (lf 1646665) (lf 8523595838) (lf 6375596055)) (node (lf 30239321546787) (lf 6107619411) (lf 3211615) (lf 30239321546787))) (node (node (lf 112710479093893) (lf 132503030833321) (lf 52232909938719) (lf 94569274638376)) (node (lf 47832447049751) (lf 8523341855) (lf 7584194637) (lf 2031683)) (node (lf 18143888220177) (lf 8560262142083443753096) (lf 3252619) (lf 18143888220177)) (node (lf 26940786663433) (lf 1761367) (lf 3219847) (lf 26940786663433)))) (node (node (node (lf 872488965) (lf 103915728511141) (lf 136903762043033) (lf 14362001415)) (node (lf 10805715081) (lf 12282306713) (lf 876643) (lf 116559775957036)) (node (lf 14563942553) (lf 811075) (lf 1974385) (lf 16107044943)) (node (lf 8264866511433774596240) (lf 8707854109071898083468) (lf 3326231) (lf 8264866511433774596240))) (node (node (lf 1237127) (lf 7449468967) (lf 6376087579) (lf 10201096216)) (node (lf 46730922074131) (lf 532541) (lf 131407143297191) (lf 126456051843126)) (node (lf 8117414157133615939732) (lf 117111747289221) (lf 17249018073) (lf 14362329174)) (node (lf 3020234789) (lf 101553901283135817486237712) (lf 3342663) (lf 3020234789))) (node (node (lf 6198790635083801870468) (lf 35737416605737) (lf 15101305037) (lf 10469531676)) (node (lf 702645114753925252) (lf 4362592303) (lf 136904835670185) (lf 13422362691)) (node (lf 10671579287) (lf 360328107062231048) (lf 17249018081) (lf 10671579287)) (node (lf 56628540153895) (lf 51132995625029) (lf 3342687) (lf 56628540153895))) (node (node (lf 1187975) (lf 132503030800529) (lf 123160269275294) (lf 13087604776)) (node (lf 118208171548823) (lf 1581121) (lf 13429734148749316948012) (lf 13893173320)) (node (lf 53328528777233) (lf 1679437) (lf 3326211) (lf 53328528777233)) (node (lf 11879653543) (lf 47834259308566) (lf 10470088732) (lf 11879653543))))) (node (node (node (node (lf 9518817198302440767492) (lf 3020251171) (lf 118761685827734) (lf 12214255623)) (node (lf 1433735) (lf 34638307581975) (lf 53332689952801) (lf 117659019165736)) (node (lf 1253401) (lf 35738154827808) (lf 1957999) (lf 131954818023496)) (node (lf 53330676293649) (lf 7315628109) (lf 3195149) (lf 53330676293649))) (node (node (lf 10000375941) (lf 8707709974640019669132) (lf 136903762026649) (lf 15436144742)) (node (lf 1812111379) (lf 16711688345) (lf 6644342821) (lf 16644407340)) (node (lf 1946378259) (lf 5167980613) (lf 62129789829168) (lf 1695870)) (node (lf 6644097059) (lf 1712335) (lf 3178785) (lf 6644097059))) (node (node (lf 22541666164741) (lf 12819243183) (lf 53332555816989) (lf 116558433779736)) (node (lf 1677893637) (lf 4094009373) (lf 1071984270166769830) (lf 13087801408)) (node (lf 2214846491) (lf 98530627489893313900199942) (lf 2105533) (lf 131956831289446)) (node (lf 303109) (lf 132506252353737) (lf 3342667) (lf 303109))) (node (node (lf 42333143932933) (lf 35737416572945) (lf 1826911) (lf 116558702215196)) (node (lf 17044108140563) (lf 69823350956087) (lf 7449960491) (lf 14362894422)) (node (lf 1318945) (lf 119311039013063) (lf 141303956250849) (lf 1318945)) (node (lf 127004935774371) (lf 414377900465750036) (lf 3211631) (lf 127004935774371)))) (node (node (node (lf 1597573) (lf 96218878664867) (lf 136903762043093) (lf 1105987)) (node (lf 1140957193) (lf 34088551759894) (lf 53332622835744) (lf 16644374568)) (node (lf 17593863946260) (lf 17248559281) (lf 62129856897071) (lf 14228774996)) (node (lf 123708011454623) (lf 15906513101) (lf 3260687) (lf 123708011454623))) (node (node (lf 13221666949) (lf 3288719399) (lf 136903761928345) (lf 2031751)) (node (lf 369309464572100627) (lf 136351657033880) (lf 6577225764) (lf 13087719478)) (node (lf 10604470418) (lf 5704884293) (lf 9445818464107210014896) (lf 131955623329876)) (node (lf 11476967587) (lf 1712209) (lf 3326247) (lf 11476967587))) (node (node (lf 40133852274697) (lf 16040452267) (lf 53332555702301) (lf 131951596797976)) (node (lf 5704491029) (lf 106115557073053) (lf 132506789404841) (lf 116561118134336)) (node (lf 2080595991) (lf 7896134315035445444742) (lf 140753327849660) (lf 16107159664)) (node (lf 94569074278532) (lf 5839167571) (lf 3227987) (lf 94569074278532))) (node (node (lf 9887797112474236461060) (lf 106114751783085) (lf 53332690001951) (lf 131951865233436)) (node (lf 47830836387863) (lf 4228309023) (lf 7584194667) (lf 15436636262)) (node (lf 35736342749209) (lf 8560226109437932765320) (lf 3187075) (lf 35736342749209)) (node (lf 6715398561535624495238) (lf 120960776315028) (lf 3342703) (lf 6715398561535624495238)))) (node (node (node (lf 1597587) (lf 3984766962290204688420) (lf 123709622509721) (lf 1695879)) (node (lf 3288604689) (lf 12953510057) (lf 9445746397716005126304) (lf 13087637548)) (node (lf 10805780629) (lf 565315) (lf 132507192058031) (lf 15034081376)) (node (lf 123708011454617) (lf 15906611405) (lf 3227927) (lf 123708011454617))) (node (node (lf 319495) (lf 4228243499) (lf 6241869907) (lf 94568200896536)) (node (lf 84672462880915) (lf 4026875930) (lf 60480052543558) (lf 116560447045686)) (node (lf 3394471143134332141588) (lf 117111747322053) (lf 811091) (lf 126458199326806)) (node (lf 24741763391523) (lf 53331750363153) (lf 3350935) (lf 24741763391523))) (node (node (lf 79791760605864921497911300) (lf 35737416622121) (lf 123709890928845) (lf 94568469331996)) (node (lf 117108525703317) (lf 105565801250972) (lf 136905372803273) (lf 131954281152576)) (node (lf 10805829783) (lf 40136939708425) (lf 69826371108926) (lf 10805829783)) (node (lf 56627600613411) (lf 5839151123) (lf 3244383) (lf 56627600613411))) (node (node (lf 112711552966797) (lf 106114751766673) (lf 69825364418591) (lf 100066832859176)) (node (lf 84022336846697872777953286) (lf 69823216672815) (lf 7584194605) (lf 2031811)) (node (lf 35736342732825) (lf 12175328519692063703106) (lf 3260675) (lf 35736342732825)) (node (lf 26391030841380) (lf 47834326425623) (lf 10200743943) (lf 26391030841380)))) (node (node (node (lf 4630585349) (lf 130304812884133) (lf 123709622493385) (lf 14362402902)) (node (lf 11879456905) (lf 16711606441) (lf 811043) (lf 117659287601196)) (node (lf 14563877001) (lf 1614019) (lf 62129856946225) (lf 16107823216)) (node (lf 1335331) (lf 663631) (lf 3195163) (lf 1335331))) (node (node (lf 1368199) (lf 7449600047) (lf 6107586587) (lf 13087473688)) (node (lf 5704425491) (lf 4362575917) (lf 130857454854342) (lf 131953610063926)) (node (lf 8117414157133615939724) (lf 918844288368394372) (lf 16712016089) (lf 126458870415456)) (node (lf 3020234789) (lf 101553901350691461298487312) (lf 3162443) (lf 3020234789))) (node (node (lf 7379454317793767399558) (lf 26941055115281) (lf 15101304989) (lf 13087506460)) (node (lf 954848893111279762) (lf 4362592287) (lf 1117024664621220008) (lf 13423370312)) (node (lf 12819095707) (lf 40136872591368) (lf 17249018049) (lf 12819095707)) (node (lf 56628540137507) (lf 46734814781461) (lf 3178861) (lf 56628540137507))) (node (node (lf 1302673) (lf 132504104607889) (lf 122609909481630) (lf 109962437656616)) (node (lf 118209782161559) (lf 292768064666468384) (lf 16175177933) (lf 116561655005256)) (node (lf 53330676293661) (lf 5436448837) (lf 3350935) (lf 53330676293661)) (node (lf 15637749927) (lf 51682885550102) (lf 11274616839) (lf 15637749927))))) (node (node (node (node (lf 1106053) (lf 7181017131) (lf 122060220711062) (lf 12214919222)) (node (lf 1433759) (lf 4161200166) (lf 53332622934096) (lf 123156577386536)) (node (lf 18143619768341) (lf 17248559295) (lf 62129856929895) (lf 16644636744)) (node (lf 87045020344130017658339344) (lf 3984911095072614285324) (lf 3162383) (lf 87045020344130017658339344))) (node (node (lf 11074117765) (lf 8707709976289488437388) (lf 136904298930377) (lf 16107044871)) (node (lf 1812127763) (lf 16711491737) (lf 7315431461) (lf 11543756844)) (node (lf 6107144219) (lf 5704851525) (lf 62129789599792) (lf 117661971955796)) (node (lf 6644129827) (lf 1695943) (lf 3211559) (lf 6644129827))) (node (node (lf 40133852209157) (lf 16040468655) (lf 51133398294557) (lf 117657945423896)) (node (lf 46730922074117) (lf 4362575917) (lf 130857387475110) (lf 109964048269376)) (node (lf 2214846487) (lf 98531217785703672605851654) (lf 1941725) (lf 16644882534)) (node (lf 95119098552483) (lf 132505178546321) (lf 3178833) (lf 95119098552483))) (node (node (lf 42334217674757) (lf 62126769446953) (lf 53332690034775) (lf 117658213859356)) (node (lf 30238247673875) (lf 69823350956079) (lf 7181459499) (lf 15033172035)) (node (lf 18144022470681) (lf 128107668971721) (lf 141303956250817) (lf 18144022470681)) (node (lf 127005875314855) (lf 50583239688212) (lf 3260783) (lf 127005875314855)))) (node (node (node (lf 1204359) (lf 11678343330) (lf 119311441764505) (lf 1597575)) (node (lf 2214731785) (lf 12819292311) (lf 53332488618016) (lf 11275321384)) (node (lf 13745371906056) (lf 17248559265) (lf 69826572574767) (lf 14362001487)) (node (lf 123705863938201) (lf 14832738501) (lf 3293455) (lf 123705863938201))) (node (node (lf 7231862348606289805445) (lf 4228259887) (lf 9150593986187843240136) (lf 1106046)) (node (lf 10134659219) (lf 136352328122520) (lf 59380205125668) (lf 109963377180726)) (node (lf 1286173) (lf 46734412128261) (lf 9445818464107209818288) (lf 16644735060)) (node (lf 11476983971) (lf 53331750395977) (lf 3195179) (lf 11476983971))) (node (node (lf 40134926016521) (lf 16040452263) (lf 51132995575837) (lf 16644243480)) (node (lf 5704425477) (lf 12953559213) (lf 136904835915977) (lf 117660629778496)) (node (lf 6375596059) (lf 8486430125394151096454) (lf 8523726942) (lf 2031742)) (node (lf 94569275629700) (lf 6107603027) (lf 3195229) (lf 94569275629700))) (node (node (lf 112711552868493) (lf 132503030849705) (lf 69825498701855) (lf 16644276252)) (node (lf 47832447000599) (lf 8523341879) (lf 62129722712109) (lf 16107044931)) (node (lf 53328528793625) (lf 8560262138234951729288) (lf 3195139) (lf 53328528793625)) (node (lf 1384489) (lf 118761551593620) (lf 3252619) (lf 1384489)))) (node (node (node (lf 1597603) (lf 3984766960640735870988) (lf 136903762043081) (lf 14227767303)) (node (lf 5436088337) (lf 12953510041) (lf 9445746396616225063072) (lf 109962706092076)) (node (lf 14563877013) (lf 581699) (lf 131957436039342) (lf 15435874383)) (node (lf 123708011454609) (lf 14832738445) (lf 3277079) (lf 123708011454609))) (node (node (lf 581639) (lf 7449468971) (lf 6241869851) (lf 100065759117336)) (node (lf 1220629) (lf 4161093658) (lf 60480052543526) (lf 117659958689846)) (node (lf 3394471143134332092428) (lf 112713432342661) (lf 802898) (lf 131955757547606)) (node (lf 2751766563) (lf 62128917192721) (lf 3227975) (lf 2751766563))) (node (node (lf 110511187370117) (lf 62125695688745) (lf 15101305045) (lf 100066027552796)) (node (lf 117108257235077) (lf 1564735) (lf 136905372803241) (lf 16644571200)) (node (lf 12819112095) (lf 44535120453641) (lf 69826371108926) (lf 12819112095)) (node (lf 30239724216359) (lf 102157552558725185994768402) (lf 3277151) (lf 30239724216359))) (node (node (lf 918820095555379332) (lf 132504104607917) (lf 105784551419033653416149022) (lf 105564391079976)) (node (lf 84023517438318590189256710) (lf 69823216672799) (lf 62129722466349) (lf 1597566)) (node (lf 53328528777241) (lf 1679555) (lf 3293443) (lf 53328528777241)) (node (lf 22542538801160) (lf 51682885648454) (lf 10201653272) (lf 22542538801160)))) (node (node (node (lf 4630618117) (lf 8707709976289488486564) (lf 136904298930389) (lf 15033171975)) (node (lf 14026940553) (lf 16711606425) (lf 6913024035) (lf 123156845821996)) (node (lf 7969714099905612644488) (lf 1630403) (lf 62129856716849) (lf 2031695)) (node (lf 2617548835) (lf 647239) (lf 3244315) (lf 2617548835))) (node (node (lf 1630343) (lf 4058562945784431853606) (lf 423388948615282714) (lf 109961363914776)) (node (lf 15944596496389) (lf 4362575901) (lf 130857454854310) (lf 16644489270)) (node (lf 8117414155484147122316) (lf 954875284410613892) (lf 140754200363224) (lf 131956428636256)) (node (lf 335909) (lf 123709085556937) (lf 3195211) (lf 335909))) (node (node (lf 1155085) (lf 62125695672361) (lf 14832804045) (lf 109961632350236)) (node (lf 954846693886673028) (lf 8523358271) (lf 7449976939) (lf 14227767363)) (node (lf 14966579355) (lf 43985364631560) (lf 17248952545) (lf 14966579355)) (node (lf 56628540203047) (lf 50583239802948) (lf 3244397) (lf 56628540203047))) (node (node (lf 1433745) (lf 7084346957107568115856) (lf 1843297) (lf 11274936360)) (node (lf 118209782145171) (lf 35738289143856) (lf 16175177901) (lf 117661166649416)) (node (lf 35736342700049) (lf 6241787981) (lf 3178761) (lf 35736342700049)) (node (lf 15637749925) (lf 122060287959238) (lf 11275395112) (lf 15637749925))))) (node (node (node (node (lf 1204357) (lf 7181000739) (lf 123709622509781) (lf 12885426183)) (node (lf 1695919) (lf 4161200150) (lf 436900847076114464) (lf 126455112319016)) (node (lf 13745439023113) (lf 12953559217) (lf 69826572574827) (lf 13422805064)) (node (lf 87046200935750735069642768) (lf 14027432133) (lf 3211535) (lf 87046200935750735069642768))) (node (node (lf 13221601413) (lf 1433647) (lf 123709622395033) (lf 16107233392)) (node (lf 5570224147) (lf 105565331456152) (lf 7248560196) (lf 105565330604086)) (node (lf 6107127827) (lf 46734143692805) (lf 62129655382064) (lf 123159530176596)) (node (lf 441375855776923683) (lf 1827023) (lf 3227943) (lf 441375855776923683))) (node (node (lf 40134925950981) (lf 11745452199) (lf 53332555767885) (lf 123155503644696)) (node (lf 5704458261) (lf 4362575901) (lf 136905372803303) (lf 12885549120)) (node (lf 4228128799) (lf 98531217821735768159698950) (lf 1941693) (lf 15436071014)) (node (lf 94569275629730) (lf 132506252353681) (lf 3293521) (lf 94569275629730))) (node (node (lf 42334217805837) (lf 62125695639569) (lf 69825498701915) (lf 123155772080156)) (node (lf 47830433718291) (lf 69823350956063) (lf 495455339820105770) (lf 15033983072)) (node (lf 35736342749213) (lf 8560262142083443769540) (lf 141303956119745) (lf 35736342749213)) (node (lf 127005875298467) (lf 120960776315076) (lf 3285391) (lf 127005875298467)))) (node (node (node (lf 1335431) (lf 1417261) (lf 123709622509769) (lf 13422362631)) (node (lf 3288473609) (lf 12282290327) (lf 9445746397716005191888) (lf 100067101294636)) (node (lf 17593863946248) (lf 9445602264933595480224) (lf 69826438324327) (lf 14362992726)) (node (lf 123708011454621) (lf 15906480325) (lf 3326223) (lf 123708011454621))) (node (node (lf 73735) (lf 7449485359) (lf 9150593986187843240088) (lf 85772107743256)) (node (lf 10403094675) (lf 4161241130) (lf 7248314404) (lf 12214460470)) (node (lf 18143888236557) (lf 5167947781) (lf 9445818464106941382832) (lf 14228111444)) (node (lf 93469629776035) (lf 62128917192781) (lf 3244331) (lf 93469629776035))) (node (node (lf 40134926082057) (lf 1450033) (lf 12839366271999406669852) (lf 10201579544)) (node (lf 117108257235091) (lf 12953559197) (lf 136904835915945) (lf 123158187999296)) (node (lf 4228112407) (lf 8486466157489704943750) (lf 8523726910) (lf 4228112407)) (node (lf 1368103) (lf 5704933395) (lf 3342685) (lf 1368103))) (node (node (lf 95118293049477) (lf 106114751766697) (lf 69825364451415) (lf 10470015004)) (node (lf 47832446984211) (lf 8523341871) (lf 7315742765) (lf 16107724912)) (node (lf 53330676293663) (lf 8560262142083443769480) (lf 3227907) (lf 53330676293663)) (node (lf 22542605918217) (lf 120960574849172) (lf 3187075) (lf 22542605918217)))) (node (node (node (lf 873787397950718084) (lf 3984766962290204639244) (lf 119311441666201) (lf 14228185172)) (node (lf 2951695242168969035784) (lf 16711688375) (lf 843875) (lf 13892943916)) (node (lf 10805780617) (lf 680003) (lf 131407076245678) (lf 15436734566)) (node (lf 7084274890716363292816) (lf 15906480269) (lf 3293463) (lf 7084274890716363292816))) (node (node (lf 1122439) (lf 4228243495) (lf 6376087635) (lf 105563317338136)) (node (lf 1677893651) (lf 1548349) (lf 56631426072614) (lf 123157516910646)) (node (lf 103914654638229) (lf 117111478853765) (lf 17249018089) (lf 16644751446)) (node (lf 303139) (lf 101553310987325458780586000) (lf 3260743) (lf 303139))) (node (node (lf 110512261243017) (lf 62126769446959) (lf 123709890928797) (lf 105563585773596)) (node (lf 117108525670533) (lf 4362592311) (lf 132506789159081) (lf 12885934144)) (node (lf 14966595743) (lf 43985364631620) (lf 17249018097) (lf 14966595743)) (node (lf 56628003282983) (lf 1744981) (lf 3318163) (lf 56628003282983))) (node (node (lf 9961593105864873607174) (lf 132504104607913) (lf 123710025162911) (lf 11274838056)) (node (lf 84023517546408279781031942) (lf 105565935485086) (lf 7315497005) (lf 13422420040)) (node (lf 35736342732817) (lf 13826097346) (lf 3318163) (lf 35736342732817)) (node (lf 26391030824968) (lf 51682885648406) (lf 10469212167) (lf 26391030824968)))) (node (node (node (lf 10000343173) (lf 8707655931444491223180) (lf 123709622493337) (lf 15033491552)) (node (lf 11879587985) (lf 12953395353) (lf 7315677253) (lf 126455380754476)) (node (lf 1269787) (lf 1613893) (lf 62129722499121) (lf 2031823)) (node (lf 2885984291) (lf 778319) (lf 3277083) (lf 2885984291))) (node (node (lf 1122313) (lf 11879702699) (lf 1810525) (lf 10201194520)) (node (lf 1946361877) (lf 499757) (lf 1071984270166769830) (lf 12214845494)) (node (lf 8117414157133615890572) (lf 1630279) (lf 2105581) (lf 16644833376)) (node (lf 2751766533) (lf 132505178579145) (lf 3244363) (lf 2751766533))) (node (node (lf 24740957921293) (lf 62126769446957) (lf 14832803997) (lf 10469629980)) (node (lf 954848893111279748) (lf 35738356211759) (lf 7315742763) (lf 14228676692)) (node (lf 14966579351) (lf 43985364615176) (lf 17248952513) (lf 14966579351)) (node (lf 88859811084653856798556166) (lf 50583239802900) (lf 3309933) (lf 88859811084653856798556166))) (node (node (lf 1695889) (lf 8855234388183685070992) (lf 53332690051153) (lf 13892911144)) (node (lf 118209782210711) (lf 35738289143840) (lf 15906480301) (lf 123158724870216)) (node (lf 53328528744465) (lf 7315529805) (lf 3227913) (lf 53328528744465)) (node (lf 1400875) (lf 999917878962077846) (lf 11543085063) (lf 1400875))))))
set_option maxRecDepth 524288 in
private def p2296213 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c8c37a806d0e5e1d6c1bb828100f6193c0b08741104619bc0bd88258dae0a8c3a648238dea1c8c036872f06ee1d6c155838f01a620041f5882188460aa2155c3e7022a0fba0b0c41f04fd01ee0b187230dea01b4397875b06ee040c03d854702c219bc0ba874105561f0620e827f892a0e1c1f3416190020a9a03dc10302c61c8c37a806d0e5e1d6c1bb879710321f041cb84ff071e0f9c1f781610cde034409d82a7025601ec042815b04fd05860b1872302e605d436b8741080e124c23d807b010a058413fc27f061d05760ae812a903f133429e422380e6088a40ec0770b8a17bc2c2481b877e14c228fc1750182112424683df0a3e14cc254481987160e242a5481784b207da40ac0c10fe9204e2ac87409023013c0fb480f87621232404c2bd0ff116fe2df83728ff305cc17f4753892e129a243c0fb080501b63a686f50e460ddc03684e90a7e13fc35281c1090e1b5c2a287070ea614f420a842508560a5c39c87410c9e1afc3f8c3cb018e03b41ef83f70fd312040854753899a1d4c2544545864a12ba243c06d0dea1c8c1bb84ff0d4a070427d874b072e0e2c2a2853f0a8e13a43a687ff04be085c3fc848701620c0c0b187e90fe11fe615882fb023e04bc0b187f1827619ba243c2d505ae1fe435f868d0522073c0f9406d8dea1c8c1bb874d0ffe121c36b806d0a86155c2ac874b0e821fec18187f105f91fee127826504be1a3435287f9055e0bfc0ff817b044201cc33741598302042a058c0b102b11fbe06588048ea7125c3a3406d890e1b5c37a872306ee1d343ff806d0196031c337864f0ea6152c16886a5054a0a7434686bf04b20b5c17e47d38e96131c3a3406d890e1b5c37a872306ee1d343ff806d0cde1d4c2a582d10d4a07043e9853d0fde1c1c26684d30e8e1d2c3fbc49709e612a23f7c6a503821fb6192878c8fa7070440487410fa61c1c19287f707c21a3429982a5053612b432786bf03020b5c3d18211055d1f4e21584150c9e1ce40c0810b01da1afc14d868d0eb30964181406d8dea1c8c1bb874d0ffe121c36b812d0fda1d043ac87d305a61b5c3f687410fde01b438383250ff605cc32782a5053a1a3435f81bd05ae12ac158853302620f8a3fdc80f0d1a0a6c3fd480f864a20360de878d8f1a12aa036c53d025a1b5c1de84cd09a613643f487470e961a3424b8265037a12ac3d1831f0d7e0e6414e806d032d1fb6224817b10061c1c406853d082a1fb41ef480d89a613643a587f38fe61a32243c6f50e460ddc3a6855b100219bc06582a30c9e121c21f84590e8205d41f283df02160c9429983cb01c21c1c39c84150f42100c15082970e8e0cfc34682470d7d121e3a686f50e460ddc3ff855b100219bc06582a30c9e1f942a582a106121a344068741089205d43fa83e507be04d40858707063e0f2c02e80e107321ce41d584150802118c243480d8d4a1fbc24a87b30a7a0f04383874b064a202e27987d08fdf14ec21287ef0e0d202621284110e0e1ce4403c3250f2920162248803864a0f92400c753059e152a3ffc2b90fbe1ff62ad86d68ff71afc16b82fe8fe30b5c0c087f08ff30b5c14d86be8fef0c941f083cb0e72106432781810fd51fd60ba87ea8fe7099418147f18c9e0a7435f47ef8a7a0c9420883e10fdb0f2c39c47eb809e04423f4c16302e605ec3278741085212523f3c559060605ec3a047e5859a156c2a547e3818e0f8213bc2770a611f8626b85308fbf1c8c37a82b705820afc33786a50ea61f7627f854a85770aec17e47db81c21e823ecc07304491f5e0ea82e90509091e0ec84b6835b0ccc20483e68323091c0d6820c82b305640954189831206423eac3b106b91f4e3ac854a8fa3129c2578497038206f434f84cf0ce11f3e018803305111f360ec81f2839b07640fa41c7838e00240e647cb85c60bf23e4c6610b77196c1bb426d84da02222b5c56b0b760dca3e3c49709511f162f8856c8f870ed429347c18a9613ec1bb47bf87960fda3dec2ed050d1eee2de83728f470ae43d1457b8b320dcc2bd85c28f73142429247b788d215423dac4d30a791ece1de84948f63116c0c683c3084e12523d7c7830c6e1eb6150864c8f57117c1f347a981a6117c1f547a789fa152a3c9c2710f25065e247849502ae065a3d2c4250ab214f22dbc5e70b6d1e8e16b82fa8f430d24201479f892e12aa121c31b063a0db20aac24302aa02223cec4bd0da11e6e2ac86ce8b2f112409a45778aee165a3ccc36f06da0e1c19e47978eb6152a3cac3cb07c11e4e27e85308f2316443c7c5f10b351e3629983e08f170a8c3454789858e0bea3c3c5f10b591b7e36f80168f0b1e0c34582a30ce91e0e152829f0da91e0630b870b01111dfe1e184948efb10ac20b87368ef70bb42a8477980ee0dcc2c385f10b791dde18f83ec8eeb10743b9c45507d51dc61c983768edf0b1c0bd82fe8edb1424291476b88d212223b4c181060115f606783ea83230644044405380ee014c2c285ef0af91d9e2dc858f80ee15ec2c7476588321bf23b1c18105fd1d8620883df07961bf20d5c225044206ac106475f826a04cc030812302421d7600180770ada17c42c34571800615be2b8856e8eb711741bb475988b20dda3abc00306e615bc2f685be8eab0764142475388c20dda285c1dd0a1612d23a8c3af089612323a7c25f05f9) (ReplayFast.packedGroup 6 0x10941a58285039e21743274169837218fc2f9863904ba1b7c20884250c8a18f41e58287050a0f840fb8145027303bc0e88327009a1d7206ec55b10da18cc349863f0be605e40b4858b0b2a193c3de8551056211a409180f480470b3c2a582b1023e04e409d8023072e004c06e486d8c820b344364885857618ca441c4f30a892206266887f882a14f243ec54f056a08d427180770bd317a4288486d90f221b243dc3af0ef1000e00185b1041121e62a584ff0015216632c88588b67004c00a85b290ef004c00a831c90eb1a8426384bc8f2304a43c880f490e70be4438c281054d0aee12c82ba90df152c27f885690cf0bb443387bc90db152c27f886b802a004c3054869818204440858043009221a4224848d07ca0e6c189886690d31b9438888678f760a12432c82f0911218e17c82a690c3013c3ea485f8a9613fc30bc0150c2d2176421854e8f7707543dd485b82221f040854859855e0ac42a88203087215ba42bc015002617e23cdc55b0f352156100875c8f83012402182850d261eee0e887988deb06ec3e346f384ba149a18ac39d0ece0c52377c0c1089212341f2839b06261e62375c203055d1b9e2ab86e3898e14f236fc559092a14f41d584c70c961b6e27985268767017c1d980968d87038442946ab837607da349c201055d19e637287110c3a1d7232dc393071e0fba31dc49b0a69187e0de86508c2f004c2f64613802617ba00bc627002d183630f86788c1717d431d45f98c56196a2f8c6050be117be30485ee8bdb185c36f45e78c3617b22f2c6230bcd175e2fc85e48b9b18b42eb45cb8bfa17322d9c6010b950dde30885b2869f184c1bb431d807a0c72188c60b06210d361d2834e86970e941a54347874a0d3218ac39d06290d161ce834486870e741a14315862a0d1a1a2c31506890d0e18a834286ef18341bb4015802a0dda005c00b06ed004e0098376802f1bbc00b46798dce005a31dc63b002d196e37980168be31aac00b45ef8d86005a2f6c6e3002d179e37580168bcb196c00b45d78dea005a2e6c679002d172e34980168b671b6c00b431d863a005a188c311002d0dd61ba801686370c6c00b45798b6615e22d5c5b30b5516862d985a08b3316cc2cc43738bae0dca03bc5d700ed000e2eb80028b8f175c2e345738bce15ca2e0c5e70bc90f562f683d48b4f17b42d345938bda164a2dac5ed0b6916362f887ba8adb17c42b645898be217322c1c5f10b0516162f7858487ab172c1ea43738b820dca03bc58d00ed16162c280768aeb162403b40038aea000a2b9c573000515e62bc80028ebf0b0c3af477190661dc23ccc0310f81165e06585968ec310943b045ad874216b2121c2430f31014e017805284ff114c13f4853882a1e820f0c03303c103ce01880f283bf00cc0ef43d5862e0f521dcc39b077114461d0851088eb0e7c23a4051805e01421a3c035068d0d1601a8344868700d41a143b787360eda1ddc39b077503de01880f681eb00c407a4059806e016202dc03700b50f261d183c8820300e408041eb807607aa23cc3a708f10cee18d833a8a2b0ea428a447b874e11ea1a7c31d069d0d2e18e834a8a2f0ea428b434d863a0d32428c509109f125c25a484d879603b41fb458b8b1601da3e2c0f50b23000c3e285908adb15b400145bd81c2100a0aac09f02a915be09480030ade16722d6c3730a2216f42f885e28b37118c1fe40018be2166c2d6812900020822425c393072a0882424c1bd0c61211e1c483930a592116239846f0ef1168e2d180769087140c262418580ee06142d1c5850bde168a07cc0f908ee0ffa420c1cf0509162e2f3858a906b0cfc1b54771906a1dc219ec31b067920fe1a483fc87b714cc1ed84aa907b0f2c1ef483b87520e9426147718ee214c241cc5030a9d20de1c6838906cd20d618d831d06cd20ce1d483a30a5d20c61e583f8905f03842318400905b03b4086457f8bda15fa415c411080120a62058400904f0fac397420d841a087a2e1c5c306e520960638110902f06f40fb480180da1cba3ffc40907d51fee1d9835c8fcf117c1f747df864a0f823e0c0e901ca1d723a9c3250ea51d6e2318404867303b41434273868212da135c27304d6022216bc1750919097e3a6807b0aae1d2c2ac87410ab61b5c37a872306ee1ffc16b839100da1cbc19c85430a7e18b43ad864f01a6033c33780170fce093c12f82650d4a1a340e282248eb706043fd830285af01ec39186f500da1cbc3ad83e70a721d3203dc07b05ae1a322c3c58700ed1e5e0e084a880f71d343e0864f00f61c8c37a806d0e5e1d6c1bb8797071e1f7a3cbc7c10c9e01ec036872f0dea1c8c1bb882506661c1c02787eb0dea1c8c036872f0f2e1f0432781bd017e19bc40082d10dae205c35248258dea1c8c036872f0e9a1f04327807b0eb61f7e1f383ef08421c1c02780b502210b5e3a6807b0e461bd41bb829b05421afc36b82d70fbe0bfa3e0c7c11049208e1a087d3892e12ca3e0c07b00da1cbc3e0868d0e9a108c14e853d0d7e0b5c3d1875504ca1f4a3e0c2a50e9901ee0b187230dea01b4397875b06ee01ec346874d054a0a8432786d703021f043a0416183021d0203dc07b0d7e058414b874c82c31bd4391837700da1cbc3ad816300f61afc0b0864f03da1b5c0c0874104fe10741564161853a1d3203dc1ed02c6)) (q (ReplayFast.packedGroup 6 0x163c1e7812301c602aa464c691052e1a3a461c6c511830a5c35648bb8be20a5c349c6c90d251ece0b080c7117e22ec16882cd0d92195c0de86790a3e1b3c3f686c5084a1ecc3494679837a1b1c360860703e6205c021804f00921b1426686d1092e075c0e984a909e213ac03d850910de14942a6853505e20eac2318853079e124c33c48bf818e22ec16882cd0cae06f429e87ed0d8a109420a86cf118a1b3245dc54b0c2613fc450c2970be116ee0b080c7117616ec45f81bd1142096435084d30fda1a5245fc8bf11860b1c46048bf818e05cc45f854b05a219ac30f84d30fda1972463c2dd05f916ee0b080c71142093c12c85bb037a14f43f68695084a105434e869b111b229403645bb8b76230c163888d05fd23161e58894918722fc2a582b7118301ec330c2dd05fd16ee0b988bf0a960b4444f866b0cc214c41e085ba917f22fc27e84ff0e3621e40098015002d22fe16884fd0cd522f6018802f021922ee13288a18572228245cc1b9102122de15c830282c3156c2ac855702c21d2c36988b58e7a1ee616e836d85721d8a0b0c55b018e05843cd87fd0d4e181c36086c706da095413388b5037a1e34192832b0d8a133436884970a121ee244dc89b080522d62ad836d04ce09543fe879b0d8e1b0430380c7037a1e341988325116a1b341e584690f6e0fdc29a82f101ce126c3ae48b58ab61b143fe86c70c0e0fc420a828f0da221bc45a82f10ae922d624b8509115d0db629b836c8f7312a42a684eb10a50db63fe879b0ab61b1c3608607018e06f419688170f1a00fc027831f06561b141b686cd07961edc29a83df05de0bc424c84410ef10db620a836d06e20d241d587b90da122ce1fa854d067e22c628184ba90cb219408541618ab209940b048af8b6a0d0c25942e785ca0b9c2ba416185720bf418182dd02c122b61dc856b0b8922ae2a584fb0be122a6231807b114f0b742a848a585ba1eda451c1bb0951228644682fc913f06040b986668be31ac400a800b002617c244ec4490911226e07f847907f92256060844907bd223e02786c4911b0b74036428f869213041478402911312ec12684c0910b073c260424d849a145241cc63511122254322888f0c96226c1e588390c92125c29a48398572131c446888505fa13f4127852b107201ea447c88f1135225644a889b852e18da44cc4f3095d2256444888f0c96212444a86e70a7a192426984970c7a225e19284aa912b18fc2f9863908221054323863d064a12ac3c685330932126c05d80cd11270f742bc88918882111c2e1488f8572099417e888d85ba193a445c5030a4522262ad85570c6e193c43bc64b10eb0ae4439c2dd10e3099417e486f8a12153a174c0ed06720a241fc810d05d60ba40ec804f00921fa62ba85b5068913d607683cb09e9170624b84b689eb21343f483de81bb133425e406590e6037403282ed0e99019636a80650e9a193439684f50e921f0435185510b82153a436c71f0a96217627d88568f830b343d344f58c9a1c7437884f50d46097415f81b9050e1f040fb48578016215a27ac2cd020f1c7c08341398e3e1a8c166810790f221ba032c64d0e3a18a439686f10daa15842af874d0e7e1d2409c80c710ba041c33682cf00ca13b427a8551065a214a42ec0c702721c7431486f10aa2153c283832d08ce0a140e887bd01d20394433885310b6018c160859782ea165a42dc0770b1616c42cf820902520ad2429c46708da1de2083c2c3018205d442d406584ba04e438e86290de21ef42a8854f08ce141c03280b5018a0414083813f10ce01741da809680cb0194196c04902fe0442032c7bd01d2219c2c785c3075e111c032832d07091746088810b00921e6206ec87301ba21742e8482b840612740d346c3879e039405545d18d8621c42e8807a8fab096c02f82168ba3174419c87550f7a0a142a8854f0e4a1ca407081cf08c6140c42986fb009e214c37d882b080a12f4393833f098e1f5439548698e160b3442fc87910bd174643b8755050a15442a781cf0a0617442e088750d3d170614281d50f7a03a4072875506720afc15782b1040a14442e084390baa167c23a88690251216634b86a109f616ca2e8c8770aa20e7c14281d10f7a03a42a787cf067204e4283886d056e0b3c15782b10872216423a85d10baa1e1c2c5820904b6012435548598aa20ac421c839f0f7a03a407287cf10d2194c09488590b3e010c2c5817f104921b62a8839f08c61ef407087550672152c2748889037221b2434c47d02ea21a2444c69b0d3e1014429882b067e1a54430869c8b67002c2d94877859a1f9427484ff09fa06f43aa82850aa2153c0e7839f0a0621b43a1871b098a21e443b486d895e0c4c19888670092099c0fb46c38ab61e6c2ab87fd0d961b4c43686c506721d543de86cd0d861b42443c3cf07bd21b602783b1064a0d7a42ec2ed0ffa01ea36fc4150d891a4e00a8013001617ba309c54b09fe1b2443c80150c2505a621c81288273075414240dd8c6e0374176864e81bb156c4368633057e190c320863f0be618e42fa87550d261924011862f019603740b484490c8e21740dc863f0be618e412e86df08221094322863d07960a1c14283e103ee03c409c4169826a017c375875e81bb156c4368633057e1d5432480cb0d2617d406e864702d2217632586e70822) (q (ReplayFast.packedGroup 6 0xad617682b491b71894376877891b3052c15846038f9e180a0dac49b03691aa645e86a90ef1141628284b291af04a415847bb850a1eec14348d582fa15d2468c043037e07da466c32b09f120761758286804720d401184f10b190ede2918527047220741db45bb8b76124230bc70b0c2d218e320800b10c5232e12d81f6918f1a4c27d86d2918701240b88110918313f427f885f8e360054005885e917f0f0c24948bb8be213fc34746138c261a4245bc25d04ca1a42458c2f505e6161a454c1bd03e522362368550836b06d4254486b809205f408848638c8221aa42fc013002d210e16e82ba90730e6c1d08524894b095411b823b03e612942914815875e111c242476d87be0e041f046ef8ada1692354c31706260f82330c16b05b60bfa2e3c57b0b5a042a21ec3cd0882119c21e459187960f3c2c880f68b5b0544354457b828e05242a842d9862e0c6429a415988da1aa2032c2ef0a1a153a011c835095e0cac2c6401b80ca1a2c00d88630045038e33f82d88047006c33986750d1a0bb434080e30c62008c32882c1050e03840768683050a0abc2a8854f047206842318159080203b434180c70822105408886850cf6011402586ee82b305d42bd84910d09008e33f82cf0a96008c15f867110f213fc0ac457b85da05d4143868501da104434140e38c62156c2ac867501c61a1228fc503097913b62a781cf1085058615c8660827313c42df401b8d0218c42fe82970cea04e40b08689003619ec27686e7068e0c943f183cb0d0622a41fe44ed8d0218c40638139003619ec27686850822201c34144ed81c618c216cc00b02b3005400985ca8037031c15c867d06a2134c29e8415084a1a0c34283cb030205641f088b7104a0bfc075801b011e0b640294161852e19d409c816101c61a14276849108c6229c34644ed8bfa14ec208834b0d1a0b74182854f11621a1a0b0c2970cea04e40b0853d099a1a1c346830585ba21ba071c2b901c5058620a84250d06223434241398572156434280e389da1a32033c5a703c1019603280e30e9a04e43a483050c9a1cb40b0886d00ce1b5416e825910121a8c168866c8907140c2a6416182721d24182886d056e058446386d482c3193439680678e921f0416786a30cda06e4033873f0e92031c37887ed0e0a0f0c249849508c6103c39b83cb0fc60f7c29a85510a9a0e04222849709320bbc2d64067859e19b406382b709060cb440a889502ea1124234846d079e042c09a8067091904e609c81610da9120e167866d02ea227209cc3050c9a1cb424181390af60adc16682cf0d4619b40dc88110a3d1666284854c8a3f06e427984af0952149c3ea832b092e126c28f457b8a9613a438f81070d46215c0dc82bf06f2205c40882130092080c3b685270a3f16641db85c70b51120e18284830273097409c44838e5a1934063871d0c521bc428f82b7059a0b3c35184830cd9147e182854b09d21cb43268519018e1c7431486f1020e1a8c0de8501057e0de40fb832d1036010c46a88be860b193418287490abe157436a873f0f721d32276c1810cc1120e0ba84490ea2042c09983df1036048409183cb11aa03dc276857a860b1cb432686bd02c21b542b0873f0e9a1c7c29f885706f2031c38e86290de206f4196878d103620d418f85c3060a097412a851f0d46214c2c7866d00e605b41cc83ab09150c1619681f3039e120c08580e1060920d627584990951206e1e6844107bd0c161828290890705b42c782370a1a149424185528f67141c27585228d530bc42a845998a4607cc11c81e082c30ae4132816105f9019e03383b901ee16642e445bb88c615420b0c2dd0e99038e03280e30c861acc2dd8161052e1b2a0b0c6430d521a640b082ba8c2f002c30b46a98e16217c168866300f619e616e88088b77156c2ac85570d961c9c39582b904ca0604181416185ba01ea071c065107205842dd8679106a038c35481bd1036134c3d9481b818e1fb446046a9818e1a4436981b91199038e41a80c71192232c0dc88d1052e1aa430186af0d7622ac3f682cf11861954469881b09d21f5425484af0932126c19585bf066215c407181230565206e14b88ab11760c1c40d48d583721f5410b821300ce018407148d3879a234a468c1b9018e181c36086c70fda14f44618425082a1b3c366832d079622543f183df06620cac22088d1117e09442548499093616fc2e185710b1e039c0b6810a91a3127c29a48bf842e084c03582050ad6160241ac0c7117e20d436981bd119b134c3f686c4906b1f043d9c2970d7519e641c85bb0f66233441c81610b761ecc41a81bd03ee012402181f30066204433c88d1056e0b3c46a84cd052e235a462c8c50e65235e34787f70d71235606386950dee1b6432e84f3095e12a4109832b0a66038c469c44507bd23463b688c1099a233e14b86b8919b0974464476d8a9613a43b6807a906b23240dc825d1022230c41a88cd04ba06e416782970caa13cc40b8527095e12a401f83ab063e14cc1b88895084a1ada466c25d037213cc29184a903e6140c24b81cf0f3920d6464825d037214642a5807b0a7a1404212841510320e3c41a8297119920d635b86b5102e11a41e5803f106a0fd2466c6a70d9e1b343db846903e60b543df81cf01c20a42465c2bf1191038e0638203040208142df85c30ae2) (ReplayFast.packedGroup 6 0x215a364c9130e551ac6399894b0e511906396845f0cd90df6244837d09150ea622f845d0f910e9e19287e287471d1426a874280ff1c7c1d183a70c821c5c364872300fe0a6c48786b0874f0a9403f43a588d221321d1c3a5074e1c3c1d1841907f90e8e38786410e2e1b241d183a90e250e8e1d283a707451c5e150807e8e170b143a744e78a0e139a33fc5790b7101fe03f867e8df30d041fa419d833a1d7203fc07f0e3d1a5e0ec88508aff255c0f0452f82c60eca1d4c7b90e450e8e20883fc84f30b542a841f988d2258203fc07f0d920a5c39181f905da1ac20fcc3a5074e07e41fe83a5074e07e413c870b00fe1b241518641082a244c37c41f983f2190403f82a30d9107e638781f906721ac20fcc07f052e1b2203fc72305ba0ae443883a307521c6c03f871f0a5e1904152829d0cfe1ac40fc81bd0e2e15fc296824f0f9915fe38d85570e3d14be38f871b0aae1c7c03f871b07460ea4294852d09aa134c127867f0df209f6027881683f31c7c38d84c713790086010805880a301442bf8574810f060c2c7407f8e3e07e4274871b118201fc26389230e2d01fe2ab8697037607b4043807f07460ea4297824f04fa0a5c35889bd0f9a1c5a0fdc1bd03e907e6460867f0a7e20ec38d81fb03f220ca4dec3a5075212ea4ddc2e3050920ee34b871b10761c5c2748797892e1e5a41dc4cb107526e60728288936f118400a49b5884a10441a549b3829e042a2cdc7d30b320cfc2cd49b1920226be417855085cf031c326406780ce0b9a4d6c1bd0d1126ae27f801493531064215834a8ff701343fd49a785da0a122f8c45d0be1269606383de817302e444349a384ce095442949a18b4a078241cc325107122ae2af87b51155267e2a8823b0a99260608f82b08f6b11842f845a38b16165407b43ed8e5626043da41878b46061a080c3fd0b02057c1f680070201261e0ec828888d711ac2554247892e091a28fc1cf0a3d235e22480cb10790ede01983b6907306ec44c4591862e1642361c0b90d850c8646b8320876f20e41db49478626261a49bc3a1126d21ee1cd887a88cb0e7c23248fd8066251a47dc03111f521161cf884490a70e7c42948db862e23f22c8c0310b21197e38c88da8cb3197c32c43b383da006a0bcc179076502662698098920700f448149358ac624d218ac0350629216646088588f83157c3e045b38d2e16ca42bc71f10ad0d3601e834c868f00f41a34505879a0f3c2bc85b90b860d0c282499d81da24224cdc1d90ee1266602680470eb9265e19481c30955226e205889a932b00e401e840290d321a434c499389820d2e01e834a93230b3c4c7c4610a9526360e087f69317142447c498983c612f2139c49704e5261e19183290ead145e28b852e930b140c4b7489d82f622724c1c503097d26062ab872a92ff155c39e497d8ab6155c369497b8ab61b2a00bc5ef0aca005a458c8b1111a161a46bc31706260f8a061c58b0b3e235a022c0c3008a04424bcc4070ee525de010833c92eb0ae417f4973800e00440e44971819602fc321496f83ca133c25e496d8a72152a4b5c40708aa23fa42ec71f10b9130e2688349098525a616182b08eff106c3bf41ef83de0a224b3c3e112cb14cc25349638886119c244496187621212471c49911c5257e28484b492bb13a421f854a8eef1ddc255495b88aa25661f3831f0955255e2d3857492ab08bc11584b492a715743c94951836e15c24a7c1bd095d024604780910a4d2536048808d0915252e20583ea929303b4063810c928f07540e8875c83df07bc086494582be04023b8c0ed05110266212856307860d9c1b7802100b2026404d877111e9250e0768341106125060708400927f2104260493d81a60fa2235c1d9039a0d4c25b446588d611943bc493b817e05cc088493988421ed249bc50d0a0e1de2079c4cf0985028605080f28fa714243e9493589a62432499c1e7052124c61d8848a8b03100c1fe815f015a0402035c5850b0201aa497c2e50a1a154a496c3cb07e904e6275813887db0fb41f5845d067521ee1da887a925714cc2564929818e1faa122c5310a52091428b492789a621fa492c0bf0fe9248e0de87c692430cfc1fd491f8762149248ec4f30a450c0e0bd8302900b108440f40df8182201206dc0db000e037a48dc497037a22a425a851b09512466205853c922f109440f4915883a14f2489c325101b031c4064911891e055c23d490f81da2402486c4250a79242e2ac88f68a17142c3cc490982ea042a483c2651021241620583fd0806057c23c42e185c205bc17f427988160ff2136c27904d9240e2b1853d098e134c1a3490185c60a1a3b3c4b50966075c3b3834286e30f0c1b848ff87ce0fac015833a88a7114c1e08494817b010c05e811085b713bc16d48fd87a20f4c3ab447187f20fec1e985710b7e11c42ba48fb81d6039c3ae48f988d21532190c3e510360c843bc48f7882214f247ac5630786109424a48f38562029415782b109be04a42d085c291e303040b987ea91df04840b2813291db0bb43db48eb85da1d5221ec125087923a61e783e085b71264451414385b6050c17f45e38bc61442473c239045e07ca0a1c1430561239624c84a6903b03a440e48e38b7e126c2b846598bee19643bc48e184a60b9417e48df8f0e161a119c2b10466082246ec2ed0a9d)))) (q (q (ReplayFast.packedGroup 6 0xb8c4d8418580de046403882a905161ea44f981850cd21b9c43a866a85170b743d4876f0ca9021e1bf856a80e301bc04386a705da01c4043806f02320a2c27686a70cea1d5436887130d8a210406e85030aa51c4e33a86a70f4e1b2c33a86a70c0e1b041d8832506be0a1c4b088150aa601340a287b4851719d4353846308d21b343d3875505161b4441f86c485171b2c33a86a70eaa0ec4234846d064a0a2c1ab8267106513b60378071010e1b2c33a86a702321c4c366884f0d8a1d5436884cd09d91c4e043811900e201bc3538675109e1b143aa86d10e26221e0e789a6909f24c43d3c6d30dce1d543684087810e01bc08c87a70ce6118c234884f0d0521f649b854e909f250448047a7810e01bc3ed867289c30f2c1e780f487db02ec44343db85a21e9a043c17b010d028e066833107c1021e1ed82e300e204640438551114a1c9443a872b07da1b9c43e8728810f213c234846d08ce0e7c1ed82e30206153c43a89f70f7a1f5c3aa80870a6a0f3c3c880a2810f138428885eb010e058243ec463096226fa427c3db0fb70b8c2a847b5888224da276c28509ca260c2a943db80e201bc32a806f10861a3c16888750d76155c27e87b50a950a2e19283b106be14941ab804d0a1a142418a407180e21b520dfc1d9109d01c60388185104105be0df88a682d326bc3de407180e21a2c410871d0c520f6c4f9874506920b8c15c816110ea0bf40b7818304a6162c43e828b0aa2167c052816887b71cb417183da88330d243ed828b89da0a2a08cc119084624ba139c1d904e50616171876e8233061408c8667125e10ac39384190e620f2c37f872701961f7a497c73f023301bc08c86a70daa10643adc8ed0d99046603781190ce60b8c34584190f6e1a0a08cc18500de27d40bd89a90856106432a81190eb5021e0b7808682330b8c33284690eaa19a408c84c7125d27d60c289f493ef00c4019828a93eb208417189ed8ede19b2410c06f0d7906160c2806f1041009e013833a88630e0c21888e291271edc366467f8cfe0d121edc06f0d7a1c1431486f10e3a06f4192828503a21e3425583db0176033424c8892830b01bc0c286cf13da26a429d86b705c61a144f9893f0e7527ce171875493df27a434e49ed830a1cfa4f3c383095d147e4d3851f0a9d0616096806f02060aa420c842b135214ec4f386c70c0e1a9c33a86cb0d9a1b1423489ed05ea0bcc0de87bf09ca0a0c0fa804d06aa061424549ed8cea1a9c3aa893f0da1279e4f686730d020b8c4f3893f0ce5279e33d868313ce1a1a4f6c9ed05ba22944f749f18026002c1bb492f850a24bc2a949ef927e1ad24f6c9ed05c6229435a49ed914a1ccc3aa86b4855301bc154492f8a06073c25f48a7866212aa44ec4e310a51e7e192879e80df0a74037874c904f209c03d465981aa17e2037c29d00dd121627f8692823311a408c8325113a19ac13283b1102a12141af892f09161ecc220894d02de1962037c73f0daa01bc452873701f6100423188a690b7096c42d45db8752198a2b5c56b0bb613e24f5c2c705fd01be037829d0da901be037829d0e7d27a6168855709fa152c23089ca80df01bc3a684231001279e23488f387961be23adc66d0846198a037c06f0eb62386452873708461c923adc06f0eb6237e452877c8eb70f5c14e842c80df01bc16e8417068e03ec3ad855090b725340fb4831806200d41fd47e991be082230cc16702ee15d2272c46912590aee1ce87e883cb00c401a88310c3101be14c806e8287079426584c080df0a7403741198dfa1974234889c80df1b543a6873f00de01c6452873680df106439f86d50e9a1a2c038811500dd01c603882d110861a8a037c4190daa1d3407d806f0166047c051c2b905ba0ac2037c4190daa1a2c07d80a300de17e40f381af126607fc16a82b9055d01be20c86d50e9a1cfc037807182f619b2037c41900e21a8c03782ba80e3106436a873f058a0964272841913a2046403888568147106436a868b0e9a1cfc20b8705081a1cb407d80a3028617e2272c3030cd9050e012873f02860aee4e88119823204fa051c93305aa028c15d86a2814706c4314871d0572028c0a1c7ef0cd9028e192820f033604b41588143055e15443f684ab11c20bfc21c80a309ca060c42d48d991b223ca4f2c3bf10ad278e22e88628aff00cc2bf427b84f614c24f0c2950d79277e27f886293bb274433642df85be095c17e493d88be24f24edc1e70981276626784d9068d05ee0bd81609307073c19f898293a70ae44e949d785721b5a4eac2b90d95274e160865693a3118442b49cf88ba272a4e6c00b002600542f349cb8026002c00a860c93930d3c4e3c013002a0c6a4e2c013002a002c2f249c3802a0dda4e0c4fb077e14a24dfc34707f926f61d38726936f1c9c22d866293570f9c18f835e92971174349471f8e3e1b3a080c101080525160e081bd0ce123064a283fc904f01b412f8541104d01fe03f89b690f301fc4d5426d80fe09b2005c07f0015004e03f8012907701fc43c426b80fe09aa00ac07f0029055603f8154831301fc0c4408980fe0222419c255062920be085882f12611f8e1f3802b07d51d7622e88568e9f156c368470f88aa1c3c1f34723852e1aca38fc2970d6d1c6e37e89130e491b2636487028e2f116442b471386921334260470f8666) (ReplayFast.packedGroup 6 0x23d204cc425120602620a4c149030d12960b588d488a30f2c1fa876d08de1142246c2af091706840ef445188a220f423a446d8e2e21b2216c96507c50f661d58368877306ec3fb43b382fa161a1bfc2f907ae02e2018c0310b450dee4258395108e092e12581aa86430f64256422986f60dfc2574019803201aa0d2c9d1020d03de18c831309590276121833d00b202741b340b9834a02e407b822906410b8611b84b484530bb435381bd053619d20cfc9370a9903de05c81a501ee19d411486d481ef06940cf86d3017201bc36786cb0c6e031c30386c705da0bbc178832d0daa163c2ba897d0b92164c07b843f088e25f431b832d0da60ecc0b187eb0d8a0ee4493848b08d21b3207bc0c707da20f407b86cd021a249c447419f834a1b5405c82e1034a1b2c367819f0882111c05c806f0c6e031c363880d07b20bbc178853509320cb4354419f834a02e436586d5033e0b861148674833f01bc31b819f0d9d08a617684c2833f031c1968913101a1b1425286d5018e181c36086c7103620f43668415004621940b68586817301bc0d286cf0c6e1b2c30386c10d8e02e421686d3064225f4170846d0892110415782b1037a067c33a829b0d4e0a1c3f8828501ca207436682310252249c061859d0d8a05fc114446d92fa1b4c06381bd0cea0a6c35387f10d9a249c236442d86420694367806f01721b2c31b842d037a19d40db81c30919130e14d86a6891b181c36086c70a9e1dbc28386a711220a1c0728578885b01bc31b80c707ca199c19286c48643069436a42e1856e274c463898f0d2502e60d2806f0c6e1b3c36586d5018e1b04363832110360b8436980b90cea135414d86a7050e1fc407480e50d9a123422482b1055e153c09484e3085912364be887f08db200c36240b9818e181c360832d0172111c15785510a9e08d444e40b9818e0cb440d86070d8e02e441e86cd0aa2153c236848d05620abc09482350f1e161a246c1750fea1b7c43242e18b420b82190c1a500de18dc36586d5018e0adc372867505c21b4c4be84d505361a9c19c86cd10fe1b1419283a7100614cc3d342e18cea1b543b786a700de18dc36780c70daa0c84223881b06720a1436681cf0c0e1b0443785510a9e0b8436884810a06130c088804b0d890c8640d86070d821b1c2a8854f08da1434283866710f61b14246817f06411dbe2a7886f0a0625bc36846e5834a01bc31b86cf0d961b5437286d312fa244c36284d310fe224a372c1a50b421b2a170c54f05c21542333c83d0d9a1544437841508c620fc36845d380de0a9a2d0c06f0c6e1b3c06386070d8205642a7832d103624dc21ac4470b4109ce1e78534834b01bc0c286430f721c9a0c2c27300de061432386e50c3a1e4415b876f0e7a25fc21a89e909fa199c44f82dd055e0ac417d8121024a048c12781a50d0a135414d852b0d6e140c19c82850aaa1cc40d0847510fe174c37f8229808a15c20d2c2290c8e031c372871104c61fac37f84d310fe1cc408580bd079623ec0d28534886b191c3b7869d086a0b4a3edc25905f51ed61e683cf02511dbe3da82d105ba1dba3dac69d0f2b0b74385479180de061432382730f221cf44bf87950f6a1a744f484fd113e152c4e582dd055e0bec0ff824f10951ed64bf873d0c8e10d444f82dd0f2a031c0e082fb04b21a1426a829b0d6e0ce4398887f0dfe26f4192853307ca1e9e4ae84ac886b25fc39e812d05ba191c3ca82b1055e08043d384350d091e9e0e086e50e22135414d86b7050e0ce4398887f0dfe26f41928533079a12b427b88d8886b1e54063861d0e220964489886b05f61bfc0b584d30b1e21fc2e78731079620f43b6843508a11e5616382c513de199a3c8c2dd00de061432380c70c3a1b9438882b912ea05f40b582b100ca154421c858f10fa176423a832b0f291dbe333889f13d506163dc81848b430cac1f242e188da24da0c2c2dd030a01bc17082d102f705ec31742e1830a09cc037817b0c5e0b84325855709fa0c0c2a542e1825a0b82180c26906010b8643a863105c2168431a418584e601bc319876f108618c414d81850c690b8645282e08b4321bc2a789850c910c0e230886284e701bc32681838f721cfa038c38113cd01be03780710e8216840c182a508461afc34683030e96155c37389390e8e0d1c383898701c2100c139873886071a3421189d70dae09943d483030cdd1d6e02688fc8b4301c43a6419d85fa0bfc1428093045606720c1c80100e301c415281830e7d154e267893e830701c415281830da9055e0ab8478830701c415285531042060c17187a913d9154e0c183d7081a2382216c5a11121060e0c182a500e1060e0c186d4830b1edc170418383061cdc23487db03090b8615c82e312020ac40ac8551014a10e43c84183830a060c14540cd819a0cc41f241838e5a060c36a41e3817623a20c1c18311be10b20c1c41707e20614171890113761c1419286290e3a040c15c82e105fa0bfc115818303c50e861d0839f0aa5078e2c5859501ea138405d83e0830b01c415288208233133c0f184c080e3061403886cf0d0a01bc35b811913e61cec34286cf0dce1c4e43a873c830b1cfc038c18500e201bc276c75b0d4d0616038806f0d4e0bb4038806f023205a4353407180de061433982e300e204643d4876f0ca10aa61c785008517)) (q (ReplayFast.packedGroup 6 0xaf4231899e88a3058c2dd426385f20e8443a82b905f201bc16e860305620abc23685630dc61ae422a8285050e02940a581d1037a1f5c2b186e30e2a0b644ac849904c61e8c0fb816308a223d4380446d837a0abc158860305b21c6435d87430ab2115414282870fae20140e880a502961c0c4ac849908a711440fb826384b2098c3f44451808e1d6a226c17b07660be403783a1060a113434484550ac60fac071811308a5113617c806f074206f424b895a8873158c37143b382f6006c17c83a1053a1acc15c83b3054a1a021d9c2e300361d5439486e710e21caa1d0c42900dd05ee0bd8631076610e41d08649099e14f42ac88a50c8d10e61d9817b0c620a6c322828b0c690e8600d86430872191c1d08905067e276429e85570fa6192a21cc29b0c6a0b8c2ac853d09aa21bc325443192f2242c4ec858082f70ecc21c844d0c8e006c32186490862117c0bd4431803610c4321444d8036190c22a84310c9210e63738876886307b4424842d892e25621d9c01b0c861074205864707432294322439181a2035c30542df89f6218a0b9c38f07cd052601a8033096d02ee2d585ea8003006c16e81490c521c740b082b90f2a05cc0b582af056201942a78551087202ec28380008063052c052803082cf13fc42b414980360b741bf847d0292059c049c6bd05720b7c04940f58f7a01940d185ad0b5215dc15880a501e90af64fb83a10c32169c18281a3891a269a0b3c1a3057a0b7417e816705fd068e15e8872829b05342a8416782ce095c0a482dd00361af4314871d120218642c985a709c226ec43781df034614d218cc32b09e210b2049c6290e3a024a0a4c31905320522049c0930aa10c6600d88750d15052600d864c81270bfc17e809302910c061e5850481170e7c0454019805e0062147c409051d022e18c8430810f0e6c04340198116006215dc31911c5094e2ae846c834b0b440d24207806a0aea07cc41301f1079622a89ce833b26d448140278722009a0bbc53307c504c60be8300825f0bfc2a7816b02fa24da00dc37f003604c426a829b121604bc1038351069605dc06383b305c6201c14288850e6505de1bf801b09aa242c14d820706a20d2c15281770c920b8c49f412f86fe006c09884d51216156414d82a5033a24d4097863c833b125c192819d018e079412982e312860a1c255828503c61c3437081c3036e07742b88799094a09a60258110833b0c9424b864509560d040e086330f260eac1ab413180360dfc098819d0536081c48584d9099e1c02103c37f00360a941038559025e109440f8733121e1ae2103c5590c92245c31e419d86fe0ae400d829b040e0674208890b13b2133c13486b8833b031c19288bd07660b8c143833903c603a438686e10f1a070c0ce43b3818e094e40386b4840f0dfc00d829b02ee081c48584cf054a1922103c35100360d2c15282e30aa619220bbc2a50c6904c61bf801b040e04c40bb890b09b21c0c35682e310dd05de1bf801b026205dc2ac812f09b22432103c4b106fe0ae41a88325068e081c09883b31286094c208826887670c1435d42698b7a2402129c4970e6a1c3437086b50f962144255890104d2076c0e1850a840f006c0bbc2a5060a192a098c29b003504be356890f0df902ee0b583b2803702ec1bf812f02060f5c0b0867902c6006c328412f857202ec1bf8631085204bc37389030d0e125c05d837f053a19cc214890101c214d41e584030d0504be05d837f0ab218c414e8673085219dc2fd8689060a1a1c40f867b064a045c338812f0ca20b440c380e2825f0b8c4f5817702ce0ac42a787cb024a04bc098887d0a3614741c241178382220a05dc37f0176045c08180990ab2109440f82b905ba06f416c8875055e189438c87431246125c26f853502de12ac1e683cf0656170c1b985790bbe080c27c411786fe02ec21283d7040e02644818116840f0dfc2ac80bb084a207c16e88750c961d0c14e87550d7502f624b81e0817716bc1bf80bb0ab202f432e82070d2a0b442d0420786fe0ae416e82af056221d4381860f0dee031c23e83d70fb608040b5817d0b1e162c2ec85cf0b3e1ed429a84970e020aec373845108221c6a05ec37f057202ec2d782dd055e0ac443a87030c1e1b6437b80c702e6048c09281210b921e2412982630b1e161c2f0861f0dce1d8405e844d0ada081c354461f837a1c0424b89230956137c46645c985721d622d7c9130175006e22d801a8b47040c1eb86c9120e23c430f845b0036058c0b045a18d2a061c2cec0130016270a261c8590a9512d634a887913e1061e22c87dc81770dfc05d859d08520a7437381870d5a27cc3804187857211f42d086210e2a1ba40de86b9064a0b8c25585330936126448089bb129e0754261832504b21aac27b82fb009a05140c38779019612d22d0c1bd0f3d167605d863d0c7e18e42f9837f10920c944a784ab0a66125c32486e7098e10440f183dd0146191421888b2817702ec1bf44e388b60b442a540bb857221dc14e80bb0e061ab413287ca817721dc14e847d10ea189437686bb135a0b8c19284ab0a66126c24c89011376253c0ea80bb09870abc1588209014a16bc05185708177075419286ed0e32189412c84f70d560bec023804d028a23f40c3865f017612d622283e2822f0f0c21284d306ce0dbc08b8977106e) (q (ReplayFast.packedGroup 6 0x15b403480b707a602ac093810d0a6a0fe4097844f0942128c1aa838482870b742a78551106a146c23785c3064612ba07ac093008e1c1439b82dd01ea05ec3a4855d028609c427e885707821e4c29684cb0746140c41141438e0a1cdc15c834b0e3a18a43518339055e1af410282030286070424b87c70a6a265c27b88da82d705ec15c82dd008e024c38e86290cf219b416886a3038205840b5817d055e153c17e82050402084403b87c70bd1060e1e583a682f70b7402380930cf219b4168870b0d45050e0a1874481eb024c023818301261c14023868b009e03d42ae88171276096433681a50d4503d604987050d16011c027874904ca205a054c8fb08e1024e02381030152024c07a814b08160a6c16e82b90ec60a2c35b414b88160a6c21840f581520b7402380f505360ae43b1873106721ada07ac09301520b740238559083a0a6c0a280f509aa14f20a2c4cf0a7904de05a877481eb03d419c8735060a1cca07ac6bb10de1ae2049c0a905ba011c17c8093003602e42ac890b09aa133c3958729131a202434c866305a203d2049c0a905ba006c02387250672024a054c11d008e02a409b87b90d0904de08182f90ab2104400d81370d01050600d868081530474023810305f20504054814508161b9c15383471135051605480f985f202e2054c1410aae0474023810305f21044373801b026e011c16e82f901f2013c30a87090e5206f44ea8497124614d415782b103ea12ac26f80a9087606844a34141808e050445a81450f721bfa0a2c26504f9050608e804702060be42ac8411028204de4bc896b08aa1f8c1f3827f071e009c1c3854b026e03640cb82d3002225cc03e809f0419050623e81450b461bec0008702823b0b74023801b0282047434082b902961d8c342414b8aae107422a814b01c504760a0811d02c2060444f89e910861a720a5c3c1122209fa08ec47d0282155c00d811d028b040c33c89b70a5e05820a0c141116a21d41b686848283006c2ac81410d02047620e84550239050606a8455083a156408ec45102c1035643a80d48203199432a899b0cd103ee00d872681f3006c37d40f5830e185a06ac01b0e5502ee05f8110814302fc088804b12621d4441a885281270a6c359408b8b0a17141dd408787d60f9c3f180d10635019e20e843880af102c080404785f205ec326806f008e015c0338749037a021c0e0868b07861a8c26b8952810f107c3b9808701aa157422a81b10c5606f40e0868b0d460f9c42b827104fe022c10581888117009c19d838f043d021e067865880cf015c0bd864d05f201bc023841f0c521bc40de81c3036e1a2c3d4866d058e0b7414c86bd060a01943de80f5034603bc377405782f6193417c806f008e107c22a8057010e1d242ae877302261dfa02bc17b00ae019c35e82e30c9a011c17c806f08aa107c2be80870e921dcc15c825301a603542a385f907ce0b4c0e2802704e20abc0ff821e810f05ec02b81ed00ce1af417182f90c9a01bc23e82b902c2019415e809280cf05ec326829900af05ec345804705f219340378455083e1c7437882dd057221d44ac874909321dcc12980d305a60ac4336820f07ce215c092831f06f215ac257404782f61cb4000874905f2193403780570e8a011c34584cb0aba019c21383c3010d019e0bd864d05f201bc39680010e92015c023868b05321af4171874509960a140e7808b097a1234033408b82f61cb432682f900de00043a48057008e1a2c14c86bd05c60a140e787450996104c4c9404782f6015c3a2872d00021d2417c864d00de15740238705084e0f0c264808780ce217429440678aba18ac28981890e2e1252023c17b0e5a06f415c871d0c521bc419284ab0932126c02386bd05c60a1448081d505620abc052814b08a5011e0bd864d05f201bc39680010e9206f415c83250956126c24c8533095e13a42ae80570c561c7431486f1050203e404580fb00ce1a8c16e82b1090e0cfc25284990a660c940de84af0196049409183e3010e01c41ac80470575019e192800104b21aac0f9803f009a019c17d8163023a02d41f1843f092a12441e3846308ee02242aa82270a2202ec0f0406785ca019a045c49b0a660c9425786290c9a1bc439b880703c60f7405180cb0ae610fc045866d0b2a1efc0c680a10922050423d40f98c9a06f415c83250956126c24c8533095e18a4378841303c60f841ee80a30e6e15c42b98071011617742ca87bf09f2028412c814f028a0bea02bc17b0e5a00043a482f90c9a01bc258849704c615741d986bd08da03e402b84d707860dc43c9831f0d46070425684e9048903e60bd864d0e5a00043a484b1092e098c23682f900de18ac3828347064a11342558737038203e4351826d07fd1296271866c87ff05ec39680010e9213f417c864d00de0b8c48080e107fe118c2aa855d0a0614b4246c3c110ad11b617c806f0e5a109c20987050e6e1136192855d0956201c0e080cb0d4619b427e84e2876705ec326829904c705ec32682f900de1cb434581bd092e00043a4855d0572248c255832b064a1c143d8817b0cda00043a482f90c9a01bc38e86f104a6098c10782dd05620abc09284df0ad5098e17c82d282f705ec152817b07660be403783a1089a0a7413186730d0e0ae42ac845505c61b9c344877301a6044c0b086510922) (ReplayFast.packedGroup 6 0x1a9c3678351003e25f4369806f0c6e02e4371840b0d9a0d2c4ce811903c2195a033c6d300ce0a942148675053a1a9c04a86e70da102560de849708d5019e03386cb0c6e244c33a80b504321b4c26a897d11ed019e31b847d003e02d436986070d8e1074033819d0da2125c07c829b0cea06f404a86cd0806256407e845701b102561a0804f037a125c08884b3021a0d6c1ae80eb06460254473808a81f31b4c20e819d06a225f435380570d9a06c426a89148057013c0828928803f081c367802b003e02d44be86d3043e1b2c10d86e30da2125c07c8253112e1b12129c4d306e103e60e081bd0d2219d407c82a501b5086e21284110d8a086640386cc840f11f4037897d08fa086432b80b50c6e036c0ba81fd040d086606b80f4840f1a9c369863708fa02d44be865701b62674366812f081624141538145068d07f64be86d3053624e433a87eb0d8902e605c86d6839723b435341b18cea18dc2b186e313361b420d4c26704aa1de20a6c46907f50456178814d056103d605c807a819f1a4445b88b8815b156405c87fc81430004036872e8053031c05f86cb08be195a008c6d5002200a403b81c712e60284037841d08fa1e6c089827f0d25028616880d880231b5414d86a7014207141528637016a1a440cd81ed0c0e1b1c0d4898d0da2046400883490d9a03b419c810d02160a2411b8147011a255c0ef40118142004401482a504c60362050c6d500ee00a42f780cf0c6e02b40e582190436028436986d712fa135414d852b0d4e140c17685550672095a050c1b103fa02d40688657019e18dc050853d0816107414d80f48143034432b80cf0c6e181c36087fd0f3601940ba80a10d8a108414d81150d4e06ce36882ed0f6e06cc36641cb80ee00a42f780d105a501de03b80290396071c0e48973040d08d617782af046a153a103c20700de036413c897d0da9072e36a82a500ee06a636b86370da625f426a829b0d4e04c448c86cc826303b43de40f58d9e1a9c4ce86cc80ef00a403b85ef03960344098865680ef03d43c1863703da094c36280b50c0e1b1c0cd81c50d221b5414d86a7131a1b4408c880506921b340768339051208dc0ef85a90f36042c0a3817f00ed04c607a82530d8a00a405a81b1038a17bc05680cf0c6e1b54210829b0d4e045436887a1100a1b344ce879a822b125c4a5895881eb094c3628029036219d40e381c912e603d406c86d5053a045435384cd0da2248c0df851b0f9903d612986c501a60ab40d480f504f21b3c09885370ffa1b3423488f90b32140c3ce42538daa00a40d88259038e07244b982530a6e252c136427988be09b643c854a84a719d41a886070d8204540698637054e204441a845f04be094c27484f10a36152c2a689a30f35094e49184af0da20c7c12989da822b036408a853d04cb1564037425986a200a415281fd0536098c12c865684c700a40d880d10bde071434884f3131a12bc368831f02320d2c20587aa84b302d43538637025a036405682590d9e1e6c48a425982ea267449882578d9a118c4144253869608f620583e6844f101c1f342078da6157422a88c70a9503c61fb83f501e2081a0bec25d02f9087e20e845507cd042623486c503f224c40b6817f043e04241fb421f8c0e1b0429984330a9a24dc1c08383094d042623486c5126205d432b898b0da207e421f83b108fa038407681090d4e09e449980b906be0c7c1f7820d81ae078606885ee83bb0004351855b0d21076e1758151050d06ce2048418835b1c9c2058730834b070c4a841978d2a13fc25a418d8dfe244c3424189840208f2082c16307960d0447983f906ba118c08283ab107a10fc2494185895a0cc42b7406d800201b20bec1bb03e505ee0d9816b83a620aa0a3c14713650586063814b81da042a0a1c71b0d05050601f83d8823b24ac1f140fb857612aa07cc45b0aba0f6a05bc2df0a9501a600680050c15011e142828703ba076c3cc4001816e000407d873e800302dc000806908361c3a000c0b70e5a00043a48047056e03e2023c0b70e5a00043a48069008e0be40c2855d05ba1fe4336845b05fe15440b18463117d03e6129837e816f011c0b08141008e01a408180b701f2050c14d814b120a0d2408e873a82c3011c0348103016e03e40a1829b029602ac482833f06921ae43e986ba828702dc07c806909b20be448580b882830ae4171876281f303e407dc7b9008d03e603480fb01ea03e40238731121e1ada08ec06901ea1adc1718421016e136429e886f12fd03ee07c801b0d661c94171811d0f6e03ea08ec069016e13643d240f9853602de023810305f20a9c07c811d00d204bc04980b70d0e0c1434441318a8206b400a40b7816e01a407c80ab008e22d416e8131008e09943b4413181f201a405b80ab0e2504be2ab892681f302dc07c41278e4a23b435940b780d202dc07ac42508aa03563f183e70666272205bc069008e040c04c80d5028102ae2ab8938812713341474069808e024c16e82b900d21d8c39f4069812602ac0b5806908aa101c1f382b905ba011c013867902c219b40b18981027502ae0b5809305f21cb405c800104a61d22034c0930e6e01a4452873e80d3024c02387370e0a1c7431486f108fa03d412987490f2a19e40c182b905ba04c433082fd04ae161c2c785830b12050c0e181b711f6))))) (q (q (q (ReplayFast.packedGroup 6 0x104403485ed0306186a036c00f001a00142f6806d0c1218ac15089130bf9005e0078005001a02f4040803b002e0e2c1c9862b0ace123c4ca847a81e700ec00b838b071e18ac01e8037084a0da201dc01707160e3c315814d007a00dc0078005001a00ec308836b09b2134c26685fd0c4e00640ec88510b9900ee10d800f000a00343068017071e0e4c3158083010201e409b8781047a186c07984ff04b200ec2fe42598c02189c12ac04f04a709743554137802e04dc00b84ff0c0218ac036860910720a842fe421b815217d2079c4fb002d02a610d81868077189c3158083007a00ec3168515131603cc3114017802e02a42fe4187801e003400280bc802f005c041803d007614540c382150c59086e151862a842b23ac0a640a9801e0014006819f0bde000431640178c5600f401d80170c46131c2604017801a1464315800f000a18b400080170c1212c40548611033e17f404a814c8153134c054419f854218aa0cec04f0399061e2628622829b18ac0a682970c0905363028083010200ec01c82f7052104de27d8626817b17bc00085cc815f003c002800d0b990266057815c8033086c368827d0e8a094c00c873b01321ca420e82a10d0e19240a68701009e0a5c22a85590a7a02f435c80ed026e04320a6c09900321cec394829708aa156420e853d017a0fc415086870d7219240a682ed033902f600c873b0e52107439986b105a6089a04cc0190e76156405e835105420a5c34380990d721d0c10a873311ee06f44e2819f059a061a10ac2970d720a843438649018e1c5431081f787960ba20cfc649018e006438a86e90d3e067c279817d04ba0cac19881f700921eec0a383b6817b233c00c873b0e0219241508687009e0d1c06382150e66104405e4215929219220cfc80b0d3d00663a28019058e192206cc3b504ce149a00cc01901b2067c3a240d9817e031c06c419f8032067c1568668833f006421f827f0e8605d40cf880f0e01067e0ba8253052e1ae400c843f0516067c39488651189067e13c801881b31ca422f866880331d1412a80190e8a067c39482150842086c36880d90cd21c0412c86b0833f1d1414c864904fe1d0c374862100da031c368881b051e0f2c3b682a10d0e0cb403d846902b2067a147c2990c921d1410a8733082a1c0414789130d0d0a3e036828e842b1d1414c864904fe1d0c38a86e90c420854394806d018e1b4414b86b9103a206c1508687065a1f5c2c381bd00450a661638744842b00641f54207861a04fa00cc74505321ca405a827f0e861c5415e82c70c92036c036812d0da20b3c16b854b04be2714274837909fe1a7c11a81151036070410a8019104a05fc3548499040d085610b821504c2081435442d7856e152c4e284ff057e1a7a163c47d054601ba15ec2990e5201b43a742998e8a0a6415b82b905820afc36886690d3e156c06b80d104da179214cc745053202d410d86d1057a0b1a169c58106c20d1a163c6490e8e08d40ac82c705421a1a163c733047a09fc3a1832d062a2184380833313890af610d827d0da10a661298745052e1ae4476874684fb0a8c3a2425984fa09fc3a1817504b224c213fc21b0da2157c15e866904361b443a2827f0e020a8c09782970c921ccc08c86b884ff1d1414c8687057a19a410d827f0da10af610d86d1138a0aee27d8990855b11844e242998e8a086c147c2a10da10a2e20a84210e660584394427f924a09f6151864884f311744e242658fae15d42b8826382461b0a0b2c0e902ca042a12cc4690e8d095e22482d684ab1d1c000874e84a7086c368421f8ab6099210dc0010e8d037627988a30daa125c36884f304ba18dc0dc881102fa1b140e7888b01b9039e1fb83f501ce19fa05dc1750175086600f86d4840f081427341fd8eba21b20f0c2b1055e0484091885483630cdc19989c6833b1d5419c8732829b106c4134105890a1a4207ec34f002a002c009831b07cd0366167802b88be152c1f7865b00160cea00fc97d01fa19d4369814d053a18dc00f86cb1226041436286cf09a6109406c401f81fa19d40de814d053a18dc36989390d8a013c0fa81cf003e14ec205802b06961304368401f8da603f433a81bd003e1b8c36884970eed053607e86750da61a9c153814d074203620a6c4c709a61b4404a86c4821f012c0bf810e81fb1e0c31b829b0d4e03f436680ed0f7a1b5a07ec6d309aa03f406c4119817e2672082c3d708fa02e2054c3bf0489019e34984610cad00ae0de80d912fa019c3628105015210a420e863700561b2a054c0d907421b3c03386c501b2041430386c70d8218dc24b804f0682170425987fb06ba1f1c4cb81d303ae13741d680a8820b1b3407ec411081602e2033c06701b103be1a081d90eaa0a2425b81cd05ea0bcc077849d133103664be853c8137026c03e83c50a2d007e4be86d3003e1b14269853d003e1b14033c421084a02e200fc01f00ce02e200fc0d906a202d44be86d3053a0a6c31b8675009e007c20586e3068e02f620180e10219007e06c829d0c6e0a6c33a804f00ce1b3c140801f016a181c36386c10d9a06f40fe816d02ea05fc32b80d1021a205c0fa85ef0456066c2ba88fb0b4e02f44cb40f980ae102c371834681b30d4406c86d1068e1a9c03386cf0dae01bc05c89050c6e1b341a080ed0299036605a80670ba6) (ReplayFast.packedGroup 6 0x18f42f986390c6a03bc32240398072053a028c03900a1027601c809c84cb00e413240ef807203ba1cdc0390afd04e601c8138835300e40d4403d807200f21c5c03911590e0e01c8756811700e404540fb807203ea023c039008d00c601c8030860300e418043818072251a1bfc0391121030e01c80c286fb00e4458406b807201aa1bac03911b10dce01c876686e300e43bc40238072008a1b6c0390d510d8601c837286bb00e42c643598072163a1aac0390b0d0d3e01c85be869b00e42ba4349807217421a3c03910cd0cf601c879880a700e4029433b80721d7a173c2e70e590c9e17682c10196112446b828707da269c158892507ca074409083270f890cde0fb8242860f0c1c29842ff81720bfa056c55b01590c8e184824286370a7415186a6835f0a5432640b38f7a0bb44d380e105620abc0e7811f03fe06bc0598082861b000434943058a9609b415442ff83c2152a17ec2230a61089e11381930485053e161814e83470bb40d140198abe006217dc47d085d066623e819885ef11f42b442b988fa11e200dc49300350a46248801a84d7123c00d4243892a006a0cac1950035062e0c5801a8327064c00d4241880e006a11fc40f0035089e213801a84470f0c00d421588ee006a0fbc3c10035078622c801a839b0ef400d41cb88ae006a0d8c45b003506462b1801a831f107c00d41818852006a0adc55d0035055e2b3801a82ab104400d414b883a006a095c18f003504262ac801a8173158400d40b18036106c0aa40198aba0062037c2bd043500e638e80b9029619f4084863f02561bdc01c89130e1100e614b81570e1a042431f814b0cfa04ac37b804f00de02c41ce839b08160bac38c886106b2006c18f803882af042431f86af073e0e7407683fa825701bc058839f073a0b7438482d7125a1c32037c12b00dd054e212801a82970a8405c412b8e3a159c05c4109854602e636380010e4102c6390871d00021b1c14b86af134e0764150867c80df156c00cc019000201ec00c800101621d3403780a1003602e4084840b104d0426000874d0aae1d2c32781810e7219bc05f814b0d7e0a6c3f940b9803200043a680a108be209c29f854312d902c615c80188103000403d40198dae1b5400f806f0032037433a898d051e0a6c353807785da0bda00cc01b00de1b5405c80190d220b4403b4019803e1b5c31b8657010218dc0ba80bf0d82181c00f86d7013e02c400c86cc816302fc0ac817508d223e4088896306fa253449b40198c6e1b5c00f859b105e0064362409f8d4e072c17681690d990206210840b02121b3203bc0b90daa1a4422f801b0dae04142a586930a7201cc1f5807701a21f64111823f0322027c040813b016205740ad812a8103006c36b81570102054c095c401052213b204fc12b00f2027c09d4147828e22320d6c2bd0b01067e0f381ae831b00141f7418788120b4a0aac1e501a9053e375803c81eb269c3de81df01ca1bba05ec1e50f8102be07082d280371cfc0578727017a1e6c00d8812817b02bc05e82f901e9053621582e4817b02bc39386cf0546191c05e86ff018e187438882a10d0a06f438f814d013a0b5a0a6c6470e4e187438881f70e6102f6367835105420632057c74100021e6c00086cf017a000436781e5029e1a740a6892309e61cf449c82a30dfe02bc323414d80021b3c0f2814f0d3a0f5c16e82a30dfe0534323414f859a09b441d87e50c1a13fc009414d809e0004355825d0e7a0bac0d681310e3d02be00080ae817b0a8434240af8d9e0a8434281b9009e073438f40a985421b4c000874a811f26b434487190c4a023c489809c811f1a2424b89ad0e32189404a816f00a307641448755029e1f340fd822d011e014204ec1d9092e0a2412381f301da03a41a185b912aa07ec024858e800b00140d84087800a021a04dc00504d50226002831a810700141ba4081800a055203cc005011101b612081ea807b0b0c0f0403988aa089a01bc6a70caa22ac35d4017817e2422007c40b1182100a006c2ed063a269c3de87550672073c07082790bce101428184630aa900160c3819f029a003c0068005002e00dc2f3806d0c1a23b405740378c5600f401c840b0805005e0068005001e005c054860a802f003c0068005013a179c03c808301021e042e5806d0c56005c01e8037067a244c1bb84150136090a04ec00f001a001403c808301021e04036860d0fe2053204dc36909a60f22036c62b001e0014006809b083a1094214837700da182a04dc00f000a003405e819f001e0034002862b030e0a8c30585cb01360ddc027814d0502005c041808100f200f419d89130f02015c2f380ed021a02d405f83e908ae175a04dc62b030e159c1518005001e00342e58017007a173410a827f05ba0272049c4b1013500660498018820312c40804145828a006217bc51f00310bae371801885d3262400c42e5903e0062122c4b104890b8e49f801885bf222400c42dd900a006216bc88100310b4e3d0801883d307a400c42c7897200620f3c1e700310af61a48018855b144c00c429989960062147c4cf00310a2e268801884ff133400c427d8992006213cc4c50031099e25f801884b312f400c421b8982006209bc4bb003103ce258834c80d312c41a3403b898e006200bc0f30c2200ec315800f000a003400b8429083a)) (q (ReplayFast.packedGroup 6 0x157c0ae81270c6a02cc2698927077e191412281b282bb01f443182f9004e0214325855f0575021603e8057024e18d432782ed0c9a0a843188839077218f42a7827f0a06221c12c407d90c613fc0ae863104de01f43f2864c80fb218c27f82cd016615041818395109606ac03e808504920664187422389fe0b342af827506f61f020aec22302ba18f2111c0b30c9e049c31a82230c9e049c31a864d00b623ac16b422391da19120aec0b30c9e218c27f81270c6a17cc31c864d00b61f944c889e30c5e0c9c321405b8ab6016a093c64d052e016a06dc25d123902de27986f281671934016c02d00b718dc000864e805b0e24016805713be1f92016c02d0296190c0a9863d016e045c325402d8712042414b8635024e0ecc0ae81450a96193c4318819072e0e3c27f824307ce015c0e3812b032a0afc06d805b005a02ca093c10902ba02dc32583890a96218c27f812682bb0b3402b8109016e192c4c683b30c7a13cc08b815d0c860c7c0fbc1e507cd02de0ad864f000218dc1c480b7059e18bc326822306120e4412181f710c50e4631e8155029619143218971100d088e1118153064502de0ad80b707130784431434d85820dc42218125026508be293822f0a410c76049872a861b055c1ce43058e96000400f42f78ab60b72113c223044d0ba600a800b00260c72170c25d07621b6a0d8c1e103621f2216fc2ed055d074e24e81d312bd097e13a805683671fc446b862f029a19b20cdc2cd024f263402b4115859a015a07ec497064a0cac18040eb86821be41fd83d101d60dc207bc30d00f5037627784f706b90356233854c81a70f3c1e68382810708ec1704053858625a43758270805709843e14027804e003402b802b0daa1c1402980b1010e015c16780b100321d243a6873708d213cc0e082bf11da1af41498235022a05f40da885b0735014e1678019131a1d22015c027001a117c02b8053059e156c150854b09d200ac041842101a9020e491867a8057156c22f82cf0a960b7401580d701a20ddc041801506960e3c11e405383821b14210845f00a610b416e40538dae1b1400f821f0212037433a829b0d4e26340d940278d96009c39580930e59009e365800d00ae009c4c6872f0df61cb41d982d7052e049a013c6cb0ab61cb2006c00d0e5a003402b80270d021b2c04982a30e56190c4a2825d1021009e39682a10d95003602b800d059e117c01386d5003e18dc1a881c109e6263406e8675051e12bc18f829b047a1a9c366834b01da086c0e78288804f1b5400f8423127a0c7c0e08898801b03f422f8351001a00ac01383ee801b03f4029845f06a2015c07b825f0ab6152c274800d002a0e3c11e834b0f2e020e22f855b0a9600541c783e709f614ec16f400d89d2015c06880d701a602d41c8808303820a84071800d0dea013c3f5832d03ea1aac0da816d04560e6a07bc0d101ae17e407e805300ae066c069845f03820ba407b815d0f8e0ca415f862900321d343268749046a0ec4293825d052603d435e42e989d213cc2a5855f0e91083614986bc81fb014c02b80fd0daa0834069801f076213cc06e898d0cea0a3c17485030a4103f6029845f0fce03f41f5415d838212ba07ec693071e152c29c82f680a7014c22f869301fa042436a40fd8a9613ec0b9814b0da9014e22f80b90256014c00a801301fa002c0a585f880a7117c2a588190cb60e5c00d80d102ba04ea023c05305e6011a15cc0b90a950aa62068400840f012c19e41dd8b4e0d320b9c54b05520f9a043c409010d04de26d8136804f009c103415f84820f9a043c2bd05a60ff40af82b880af0e2417c86a311921a8c15081730ca60b3c0ee8057010e1a6c476807a810f19c414081dd0d460edc08183b50d2a244c34c840b01f2117c043830507cd0ed60ee86a305ae23ac03d4173876e0774351805702e619c44a2892502321a5434d82d7025e06fc3e689230a361a820b9c2a10d45015e351817302961a641c4815700ae0ecc34a83b50ce2244c1db4173877a1a8c1c4815700ae0ecc34a83b50ce20edc489869903ca05cc07e43bd8d460e240ab805707661a541da8671076e16cc0f082ff12261a640a583e7070e0c8a02bc3890d460a5c34786a307120a8433881d9076e0ef434a80690ee2015a1dec6a307120a8433881bd076e17fc1a8809c87770f9c47f83870485015e34d838906a20edc08186a3052e015c4898698876f18cc1c482a30d4507760ee86a4876b1a8c15083888767054c17243898d4a000434840a7814e03b41ea403d80c2017c01e4019803207f21a3c1c109550a4e345834705261b521b7c12502420dc21a3c0010e990a0e3be87650e0900f6375803c811b02340294267839e0a0c490826682ef052c41340c981920cc40bb816e85ef006417b42fd89a60bf2138c123024a0e0a09bc34b026d096e13887e08497092c11040798316065403c41b983c2185a049c72f052e0a84359868111d606e2010c22306ce0dbc0498020837300ec2b281b90d3209d427e87c10a620e2430b41b9852e1acc39782ed0546190c2b281b90df60b5c19c872483730afc150868103720a5c359872f05da0a8c32186dd009e0abc355825b04220d1c19484ae875b1c9416b86fa83f7086c0e781fa874f006403d43a38b6e17521cfc14b021214f21cec14b0a79053e151863c81df) (q (ReplayFast.packedGroup 6 0x2c438280b3017e022c0b88268811700340e0812900ae18a4378851901f20bb417782f10d7a022c07582930e6e013c12089aa8253126427784a881d703e41778359108a03ac2f585110a99044e06088d2820307940dc40f9855e25a4100836e81e7000436a40e98d16030e00682ba817b000402b409182120eca034c0570002003403482a30da501a603483d700ae000405682a30121028610e80e2812302440a6805700d2028400086c10c0e0e84362831b028a013433a40a18002060408482e50636051415186750d821b140de8325022e0bb404982b70476008425587d705be0ac42a288350936082409284f101330d842d840938c260784349409180ae142400082a3053a0a9435381bf0ce9020643d8524809b0c941d8835f009a0d5c040850d0a0e02141ac831506fe07e2042c1db0af624c2040c32507620d7c0de8545123e035427584f103e206a417a828480fb137c001406980d2108c151807d021201fe0f280f707d60aac1c3811280fb015c034800105460a74353842300f70bb40b4889280d3015c00082a30d95015e413874d0a7201ea021c189004100ee0bf80910221009e16282c9004e0082018c1cb0041006e04c801a805f04ac010c0210cd900b60428523045608b41424021805a0a8c010402d8cde000432b82970caa00bc01688eb0ca100be33780010cae0a5c32a862f005e198c018865d0ab60b5c1d987f10cc900c601689130ca100be33780010cae18bc0168651001a19ac1eb802f0cba013c01d82e10bb600c201dc02d0ca2003433581e504a600c6124821d0f9100be337800105ee195a016c2a10043195c000866e801b1464006801f0002155c03d400d801a00b4010845f04dd0086016800d07ae0be4013400d805a1594018893901020a5c0068021005e18d449286ac805f00b404082970aca00bc00680210102016c05f81190fea1bf201bc0bf01da013c0864031805a020414b8565005e0034317865500fa00c4080865d069600ec02781fa806300b40068565130e0b72017c92701f100b6168851900420a5c006831d005a00bc06380310c061f5c40e832d10360d543c783a705da1ef415880e5025100c61d382bf052e146418e802d005e00c41768339001a09bc02b807f002627340058913025e0dda018c08100420a5c0068519063a00b4017862f0cde0bb419c866500620afc0978130806318bc06385f7050e039407487d7065a206c061402f85f200dc1678654805b020402d808112e2146418e802111ae00840ba8449001a159416083df104a14cc017804f008601240858135026623bc02e802d0062097c16681150366134c125852a8063070410182af034e074411b8030805b0c5c1328590801b0a840348093005a020414b856501f21a0c31880210cf619cc08c82f90ca20ea4006826e80d30a840408631004200b433d8565018e200c3f787df087e1944299826f059e07042a584e9060500b62b2893905420a5c33980810042146418e812f0c621fc4341402183220084079825f005a06cc17e402d814203cc14b81770ce61a34016815503220bac034840301c21ef2016c02d0a3203cc05e831d0142050c0bb81830cf505de016802101e6146405e831d0263244c16640bd81e6008405e40f38a3203ca010c519004203ce0bb801e80430284182813109a6008409780f282630c1414b802d03ee0c840fb8131052e00b40c880810a32067435a80f912260c720cec1f7060a07040ce802c83ef04c418280a103820a5c0c880810a3219ec34180f90f3e0c72098c30501420a5c016830903ee04c433941f7852e0c141f8802d03ee0b2a190c09d0d5907de016804f0682244c1ad8093063e052c0fb43098d7e266c3464305805a1464182831d06420c9c0aa8309060a0c8401680a10696050c28c8305063a00b419080c700760a5c1e5821b039e269c3ef86ac864f0644175432183220eca184c70703061ce2182c19102960baa050c1910a321354150801f073a0282010c19101020082016c081005900860a9802086070c8429a42d18102016a166c0570b3902062ab82a30a32020400f42cb8d5a266c37e41138226090a04ec247006a06f404e42bb81521a2207ec33101f9031619880c50f19088e0ba876a820304043174177800205dc050420f871e0e4c1f340578446015a0b9c20f02e50036107800c804f083c013425b84b6015a125c24b00ad02f605e8056819f083c067426d84da015a0b3c16700ad09d641d80568137026c02b426f8f82015a083c10700ad094610787d084931f9402b420b8416015a122c20f0a0108ee1688056844b09bc02b41ab8356015a110c22100ad01ce0398056843b13fc02b41c7841e071a0ebc21d00ad07161128056836713f402b4199838a015a0c4c2cb00ad057602488ca8107239c12881d701060622054c0a90e9103be36982a30e9102ae3a48305000213a44be80ef015619aa077c99110bd02ae3a48305057e13dc27786ed0c4a02a434482a3052e192c35d82ed05be014c10888d0810b08e411d828480fb18bc076866480b71934055864b010a190c03e80570166193c093863505da016c150863110de0b74170863c815701f402b81270c6a193c176855f02ba190c0e0864d054202ac31880f901de0d2c01d82e282bb1934059815d0c5e11240cc863d0196200a0ccc86309f6) (ReplayFast.packedGroup 6 0x15c15f82ed0f7a0ac41ba82730dd620740c241298e5a1cdc20481ac82470a84339411b81ae17e2089c297052503de07b87ad0c610436196843510360db419e81ef106902560ec891a80a30b040de82850fae07444a784a90656126404c403588920254123803501920142047c08f0e55042624b84f5086a206c41a88af069d0416006812f124a04cc16e82d7029a235c39a40fb801a03ba075c2c901d60a1207bc29f0f15027e28c800d02d604cc07b82e70e5a027c401408f811e1aea010c6bd001a1aea00dc1b10256006c01040f98d161d2412a870481d70abc158820102ba04840ee40dd8d760ce439a409380d218c2044c325129d004600886d480cf087403340758362024a037c00d03ca052c0b940258442075c012807480b303840c3405585da00e419780f880830ba413c403f80ae001e0208007077e003442b4007800e151c2af804104fa0c1c00340098a92001e020827d0abe002401f800700aa004c1df84fb138203ac2a580dd055a0e341b58059052a07ac10d4009801201042af827d002a0efc27d80eb0112037402a836706d6046c02c406d934e1af202ac0b50082014c006833f057a01b201fc0b5008209f4029800d01f600fc02a821b067e01b639684e50e6d015602a83bf0015015613e80530abe003400584fb066a0374298852900da0b1c14a82fb06cd00fe020855f04fa014c15e800b077e13ec05583350a520dac06e82ad007e015403781eb0176049a07dc00d0bf102d62af816a8083003405a870500821af400c818900a6083449281ae8083006408a81c103120adc00686290de20104029407f85da0b7c3758555040a0804082404185da0b7c4b486eb025208040918121024a0e0425784f7042203ec03f804102f104162b685e281ef0034396832501ee0a7c17340f789d2259a06ec29904ed02d628c8133016a003439640b5801a215c029855f09f61fbc055c1890302152a04fc43f0892024e0c4854a80ff0d541b880dd11c9007e15e83fc8023015c00f8011022619d414d86a70053142446e40118126050c0148011073d013e2348483009d01ee10788fe809f03b423487b704ce0a22008c0110cea0a6c35380570126050c03d88ed08161b32008c0110126050c362894b0259004601480930286004431b8423043e14f2008c01f037a02ac027892500fe0044127881080ff01cc3494029803e0a3c13f86750d8a01a431b80ab020a00a2027c925032100a6049814300d218dc1478675037a09fc3628057003e00a40a581e5021203dc1f3831f070e09ac408894f08c6146c2a6402984fe1b1414786750126050c03f80690c6e013c1408057003e0ec4014809f0d9a043405a80bf032225b41f5410d809e06f40a38065021a0cb443081f507e618ec1cd409f881626aa014c3a900521fd203fc0570126050c147813900fe102c04f407f881601fa09cc6a70126050c1478139029601fe084807f054d04e636688ed00ad044e00f813b037a125c00f8093028612cc19f80690c6e04e4292881710220eac01f86c50842044c1b44139803e248c27884eb00ae125c360860710de14d42cc82f1086e06a2096c093028610841f3811386661a4a073c0ad05c9024e04980690c6d024e0498675003e1b0430389130d8a039c27881130122125c0b780570a6a074c0a44113812619d406380e7003e0f5c05684f312261b0440d880d0272127c2da8113025a22bc09dc50900ad04b606388d7107a064409d411387ae02b436282d7068a1b34272805681cf024c33a89130d8a031c0de801f07ae1b0430380ad124612a42578835036a024416b853306620cac36680e7065a20f4232847f045d024e00f812d0d8a0c943c18637018e069c30381830d9a0f5c360819d02aa06e40568093028a064424b81e3095606940898138837304b436287830c6e0c940638966833b0f5c09686c5015a1e0c31b80c7033a184c21f8802834f13cc4b3419d8fde0642096c12d09b20f5c05682a5053621fc31b86a70fe21b3209dc43f0c2504b626c815307ae02b429e406780e60712008c011015a019c30940118752184c29c83eb0752184c008853f038901d60968074804304ec010413d827a00820c8c23b0041035e06b802083130b3c01040d181a20082039c0730041060623080208113152c1c680130016005404440f9858603e2028c1bd00a1039e41880e6829314cc18040cf82920dca01ec2c3007902ae05e80ce813b244c04e40a989e602aa047c0a9011d05fe36482ba82ef21a40a14019801a0062014c0bd005105ae00681fc82bb08c4245415b817a25ea0a6c31d028702f4365413f82960c8a099c705001a1c0a098c629001a189207fc0ff042a1002097c64d001a192a085c6f1001a1bb2045c10b040e0442041c00d03fa0adc02986f10c52193405f817502d6125c16d892309ee0574041833b0886015c0458370825704fc01040f382ae0eca075c3c504f5005e00b864c818b0b6c1c140b183d2096204cc2af05620824092809880a7015c006805301e5022e17880f880a7056c006885d10ae07844c8826f004207040298193044e0cdc382818f0e5a032c3f64053801a056c0f0826f0382264401083790c521bc402b80b3017e04a4045872d018a234c029835d05da0bbc17886bd06aa230c149408b85fe056c4c88021056e0784137800d06f2)))) (q (q (ReplayFast.packedGroup 6 0xae0638802804f1c14145820d003619343968057074a1cdc15e82ed05c500861068021003a0aea011c0c1021206dc224889501fa0f92010c019017a004408a801b0abe027c05e80110abe00640d989e504b500760148056803702f43c240198036015c00080110042007414b80190d59006e00d8019804e008c010801904aa00aa00dc0270046007430786d9008e006a013c01900460b84013801d0d5a015c0008011052e0082013c01900460b84013802300ae0064010801d09e6183c36c80470752253c18f823d11da1bf2013c02300320b8402b8021003a000400886fb005a053a011c02100ae0004008802700d2008c0598297054219cc02b8001002200840ab801d003201bc0f2801b03360a8416c82ed027e19ec2fd80eb007a0eac0b882610096025a011c0570002004401080230111009e00c80570002004400e8021004e0a8408b8680805701a4059401b8042015c000801102ae006428c802f031201d400d82448047015c000801100420a842fd802100ae00040088023054219da011c02b004601b2015c021003a015c0008011004f0a8433d402180ae000400880210056079405c802703da007400c851901f202cc0c9818f0522118c4f0877b00ad00ae00c84f3003a1c141d886f3004f008400e87050032015c000801109e6083401381c103ca00ac01b864d017e12bc254831f0a66057c39b80ed105a0d4c1fc403783ca000400880b90326063c14884630ef500ae05c8189005e01d442b801b9032006a013c01d0e0a015c10686290de2000400880f7004700641d88057131a0704279802b045e021425784a906fa0ca424d80370ad90086396801d0e0a045c00c401d8042007402b8001004e004200ec02100ae0004008802301e600641dc8021003200744c68090803b008402b80010022017c00e809311ae0a8404186828073000414a801080430084027801d0de218a4023801909e606ec164825d042e018410987d500ae0804101803905e20e6c4544047803213cc0dd82c90faa253c16d8046809f0ee400c40218042083402b800100220064176898d01ee0ce414380590e6d00ee24b80570a1214d415887d30aaa0f340908343074611d2010c019041a1cb44c6835100ae000400880f7004200ec39b823f015e1ef201dc0570796213419c894902c2028c23982f301190086016872c803b015c0008011003a00ec0a98157005e006428c81b100ea0084121403b80ae0004008801d005e062405c807510ae073400dc3970035007601180570002004400e80278032263417b401d8382008c1eb8057003213cc37886290c82009c01d81ed04ba0ee40e380b701b603643d98213042e0ebc28681ff10a6154400e86bd031a035c068819f0bf1007602b82f5129e0074035403b87ae015c000801100321a2c106829301ee040c4c6828b009e1cdc09487fe8047015c1a880010022015401d802302b61c8c00c8057131a09fc16b804f0e49008e00c8055018e00b405283b9101a0c4c01140a580aa015c0168351007600040448010805b031c0e08057003213cc14081a70626180c016403b8032040c0e086f10e5a0b9c052803b04ba029c011c1c109e6206c0be81b501b6008c11c89a0814f203419881f303aa0744086816d069100ee396810305ce18a4378801900ae0704279820d005b206c01d802d00460df2052c6f10382015c00c850907720424106409385421a02044c2a1022619ca041c41501cd01561a880570002015402f80830112193432180ad024e0b5c31a80930c89022602b8001002201541a8805f010601a439680890e6e2784049c3cb00ae11a400c825d038207cc0ea885b01e1022600c82bd082e0974279894f063e02dc0a088168107024c345406d80ae000407b801080bf263400c405580ae00043d7404780aa015a01bc9b901ca077c08781dc8043073412240198032015c0008219008e017c00680c312fa05340548069025e1bd408282dd061a0a5c0f2813304a2008401b831f047a1cd202fc0470032070402b800104321d24396855f007e017c041806d052a0082036c8eb00ad017e02b80010432011c3a4803f092e014c00c82c90262042c10682ed00be04bc05f8175050e14d416f803d0562081409a81250896029c1a7405f80ae000410c829f01d1011e00c805700020f5c023800d018625f407d80a9025e05fc37a81050121011e00c81310216015c00082190e92014c01f8047092e015c1a3832b066205ec29a843d079e0312023c74900a6006402b8001043200fc3f7844901960b2408580e9041a0a7c09781650b2e033405d805f008d006602b80010432062400c802100da0a5c03dc749016a1cb2036c06d0032008402b8001052e0862036c0190042015c0008219025604c40858749007e0a54097880d06560cc424b892309de05ec0698534803304ac02b8281003201b40298749011e02a43958091011204ca00cc28100ae000410c818900320ea43a480a912fa01a4491854b025e0b74176807b08160372036c06d00ff0534396406d8502015c095806d001a023c05481310216015c15f82ed134e07444a787bd05620b6c1958331014a0e0c233807e80db04ac1408057000208643a4803f03b201b2095c0c3041a015c0008219057603a4098810b00a6157c0c4803f053e05ac24b812f0e5a0b9c21a881b0382) (q (ReplayFast.packedGroup 5 0xe2c28780ce804b006405e8011004a007e00d83d70042001c0818057037a0b9c406832b065a171c032881b106a0db2003c64d017a004414a801b07ae008400f86f101961af402b80bd002200d4003874908920c640de88350061007e32680bd0022278405e80110032007c012c74913ba09ba00fc05707ae006c01086290de200944758057003e1dea012c01b00ae1a5c026401f8e0a193400d805708c611a439b8283003d006e00c802d017a004400d872d02ae04040bb401b804a01a400c80bd0022006c01b402b89b604dc1a5802e8037009405e801113c2006c00c80250de2015c05e82ed00a2011c02980ee8037006c012c019017a0044012802b0076055c14b88bb00e900ee00c80bd006e0042015c0b3003202f400880250076055c150802b122602740ab80750122065a01dc019017a00440128037808602e40d88106804b00dc00c80b3037a0b64012894f095206d419583310a6612644d282c1018211141b088bd0b6209c411982b2804b006405e801105b2244c16080c103da13a408a805301720ae417f843f019220f401d802511421d2427884eb00ae02f400880190c521c1439b86bd047e03fc04d830f05aa0a3415882d303a609c2012c0bd002200640b1818b00f2065409a809b004a017410581c50016072201dc05705b20b0400c89a70f9e098c3eb82df03a201f201bc057017a004405980c105820b6402982bb007a10fc41e803b134e0b7c3e782310342011c01b80f503860cc408e404789e213ac018c2c100ae006417689a705be08c4018403d80a60aec00c8057017a004408a82c105b20ae401d84e905da269c16f83390f9e00dc11881a1034603d42d281c306621e1c2568499041100ee044820c806f015c1768753007500b602b802d000100be126821a805b00bc0348019005900c60d08098805f0064016803d052e011c0ab8037005e02541d9402f803200b401e82970296055c0258031005e0eea01ec115007900b608a80b90059012e05980370032011c30182d90005011e0f2803e800706f441a82c100ae006417687bd134e0b7c3eb80e503a2000c04c84f1065e01c41148063070900fe35e88bb049100f605c81e5098500de01b803d017a19d201ec0370032045405c81e50142152a000c001002100de05e80190022045405c82a1005b0794083402381a2046a010c01b00ae02f40088019004203a434586770bf61a04318855b0056235c06f86830cf60b5c0448509004500ae05080ab01c5008605e801105420082013c1810c2d008602b80bd0022006c37886290e5a08343268021007e0aec01380c700561104223815911ba1dec49b848104d1) (ReplayFast.packedGroup 4 0xea42ad824904da09d410e800d80260c42002c011002e0a5c3148293037a00143e380570036056427584f100ae142400d80650b3203544d18080800b0064008829702ce004400c8297052607b400b8519001a0ea442b8073003a00ac0c6800500460f9c1cc81e706ca0d8c10d401d8032004414b8043001a0ea442b8073052607b408380170a32006c04384db0616092c05881aa8023006400683a9007e015c0088019001a0ea4475801d043a009200ec057003623b447581ed003209bc1248737010e136c03b4017803200341d4826f0086001c03d855b002d004600c801f1176004400e8019003e08740128056804f19ec1508704804b269c46e81cf0a06010200fc057003200341d4804304921af43458857044a01cc0338221033207fc011813d023e0ad2008c01b0032008415d83a904dd003600380190e5a056c013817680131af40348634800f0f5c05e801b00320044003800d001225f400b8069025e05fc46b873505ae0a5c047401790b202ac42f4009800e02f4008829700360f5c0108057037a0024063880d06260cac301806502b20cb440d883506e1002600380bd00220a8c02d4007800e0094060801b02ea112408186f107ae008402b80bd0022006441e801f0e9209bc0048497122620341958017065a095c4b1848902a2))) (q (ReplayFast.packedGroup 3 0xe001806900220054431800b05d2004c004800f0bcd004602b80010032087422e82488007000c00c805700020454003802900f5002600d81190009000e02b8001000a006c00180090d7a004449282f70d59004635e805702460002001c0570002001400d8011002e01a42ad82dd134e016c4928033000604ca00bc0570036005c32682ed050e1edc2a880e10e6e118c15440178022001400d89250e0a021c08c87368023004402b801b05da000447682a10d06102c0b4401180ae000407b80570036000400282c102ea02fc4768737010e009c4d3823505be01140d0808a800b015c00080070032001436e86f10086) (q (ReplayFast.packedGroup 2 0x18a400c80570002001c08a807b0006002402b801b000a02fc0ba81bd05820444024823502b21d4441a834c8013015c08980008007001c00d800300fe0084359800f0c860254004400f800e01a43964009800e000c002805700321cb400d802102b605dc21f892504460eb2001c00300ae000400c85f1007d) (ReplayFast.packedGroup 1 0x380010dba1bc4008801500160032000c00300ae000414b8003000a193401c8056800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296213 : (runProg 6 (evenMask 217) (s2296213,get4 s2296213 0) p2296213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h28 h29 h44 h50 h52 h58 h59 h64 h90 h92 h125 h126 h154
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u154 := posOk (f:=f) (i:=154) ((endpointIff z 25 (by decide)).mpr h154)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u93 := (R u29 Z1447 29)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u188 := (R Z3864 u216 216)
  have u208 := (R u207 Z3875 207)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u136 := (R Z3393 u208 208)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2296213 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u29 Z1025 29),(R (R Z2219 u105 105) u123 123),Z3902⟩,⟨(R u71 Z327 71),Z1341,Z2439,Z3990⟩,⟨Z540,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2802 u114 114) u117 117),Z4109⟩,⟨Z777,(R u37 Z1910 37),Z3372,Z777⟩⟩,⟨⟨(R u65 Z65 65),Z1126,Z2263,Z3929⟩,⟨(R u1 Z389 1),(R u92 Z1438 92),(R u50 Z2548 50),Z4013⟩,⟨(R u29 Z602 29),Z1723,(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4130 u127 127)⟩,⟨(R u1 Z823 1),(R u37 (R u7 Z1974 7) 37),Z3449,(R u1 Z823 1)⟩⟩,⟨⟨Z154,(R u71 Z1161 71),Z2330,Z3950⟩,⟨Z453,(R u29 (R u26 Z1506 26) 29),(R (R Z2644 u113 113) u123 123),Z4065⟩,⟨Z705,Z1773,(R u126 (R u125 Z3187 125) 126),(R Z4152 u127 127)⟩,⟨(R u50 (R u26 Z882 26) 50),Z2051,Z3668,(R u50 (R u26 Z882 26) 50)⟩⟩,⟨⟨Z264,Z1198,(R u126 Z2375 126),Z3970⟩,⟨Z493,Z1559,(R u37 Z2712 37),Z4087⟩,⟨(R u71 Z751 71),Z1847,(R u126 Z3306 126),(R u71 Z751 71)⟩,⟨Z943,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3817,Z943⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1046 u5 5),Z2251,Z3910⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3995⟩,⟨Z551,(R u92 Z1644 92),Z2811,Z4114⟩,⟨Z791,(R u101 Z1933 101),Z3385,Z791⟩⟩,⟨⟨(R u65 Z69 65),(R u7 Z1132 7),Z2268,(R Z3933 u60 60)⟩,⟨(R u1 Z405 1),(R u92 (R Z1442 u90 90) 92),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z4036⟩,⟨(R Z621 u5 5),(R u50 Z1728 50),Z2906,Z4135⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z2000 71) 101),Z3505,(R u65 Z840 65)⟩⟩,⟨⟨Z158,(R u71 Z1169 71),Z2342,Z3955⟩,⟨Z458,(R u26 Z1517 26),Z2679,Z4069⟩,⟨(R u7 Z714 7),Z1799,(R u126 (R u125 Z3194 125) 126),(R Z4162 u60 60)⟩,⟨(R (R Z914 u90 90) u114 114),Z2061,Z3696,(R (R Z914 u90 90) u114 114)⟩⟩,⟨⟨(R Z268 u5 5),Z1202,Z2388,Z3975⟩,⟨Z499,(R u29 Z1564 29),Z2753,Z4093⟩,⟨Z762,Z1866,(R Z3315 u127 127),Z762⟩,⟨Z961,(R Z2165 u105 105),Z3824,Z961⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1080,Z2255,Z3916⟩,⟨(R u7 Z341 7),(R (R Z1393 u89 89) u123 123),Z2484,Z4002⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1659,Z2829,Z4118⟩,⟨Z802,(R u101 Z1938 101),Z3424,Z802⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1141 7),(R u37 Z2278 37),Z3940⟩,⟨(R u65 Z424 65),(R (R (R u29 (R Z1470 u25 25) 29) u61 61) u157 157),Z2594,Z4040⟩,⟨Z656,(R u50 Z1732 50),Z2911,Z4140⟩,⟨Z864,Z2028,Z3524,Z864⟩⟩,⟨⟨Z163,Z1183,(R Z2353 u62 62),Z3960⟩,⟨Z473,(R u126 Z1546 126),Z2683,Z4074⟩,⟨(R u7 Z723 7),Z1818,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u7 Z723 7)⟩,⟨Z919,(R u57 Z2076 57),Z3752,Z919⟩⟩,⟨⟨Z291,Z1221,Z2395,Z3980⟩,⟨Z512,(R u29 Z1569 29),(R u50 Z2765 50),(R Z4097 u60 60)⟩,⟨Z769,Z1870,Z3322,Z769⟩,⟨Z976,Z2170,Z3868,Z976⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1113,Z2259,Z3923⟩,⟨(R u71 Z365 71),(R u92 Z1428 92),(R u57 (R u50 Z2493 50) 57),Z4008⟩,⟨(R u92 Z591 92),(R u37 (R u1 Z1678 1) 37),Z2859,Z4124⟩,⟨Z806,Z1957,Z3430,Z806⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1148 7),(R u37 Z2291 37),Z3946⟩,⟨Z444,(R u29 (R u26 Z1501 26) 29),Z2639,Z4045⟩,⟨Z701,Z1756,(R u92 Z3097 92),(R Z4146 u127 127)⟩,⟨(R u26 Z875 26),Z2034,Z3651,(R u26 Z875 26)⟩⟩,⟨⟨Z188,Z1193,(R u126 Z2369 126),Z3966⟩,⟨(R Z487 u90 90),(R u29 Z1555 29),Z2693,Z4079⟩,⟨(R u71 Z742 71),(R (R Z1841 u52 52) u164 164),(R u126 Z3302 126),(R u71 Z742 71)⟩,⟨Z926,Z2122,Z3757,Z926⟩⟩,⟨⟨(R u71 Z319 71),Z1227,(R (R Z2432 u109 109) u127 127),Z3986⟩,⟨Z526,Z1606,(R Z2777 u62 62),Z4104⟩,⟨Z773,Z1905,Z3327,Z773⟩,⟨(R u92 Z1001 92),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3898,(R u92 Z1001 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u29 Z1028 29),(R (R Z2220 u105 105) u123 123),Z3905⟩,⟨(R u71 Z328 71),Z1358,Z2444,Z3991⟩,⟨Z546,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2806,Z4110⟩,⟨Z778,(R u37 Z1913 37),Z3373,Z778⟩⟩,⟨⟨(R u65 Z66 65),Z1127,Z2265,Z3930⟩,⟨(R u1 Z392 1),(R u92 Z1439 92),(R u50 Z2551 50),(R Z4014 u60 60)⟩,⟨(R u29 Z605 29),(R u50 Z1724 50),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4131 u127 127)⟩,⟨(R u1 Z827 1),(R u101 (R u71 Z1988 71) 101),Z3469,(R u1 Z827 1)⟩⟩,⟨⟨Z155,(R u71 Z1163 71),Z2333,Z3951⟩,⟨(R u26 Z454 26),(R u29 Z1508 29),(R Z2645 u123 123),Z4066⟩,⟨(R u7 Z707 7),Z1787,(R u126 (R u125 Z3188 125) 126),Z4158⟩,⟨(R u50 (R u26 Z884 26) 50),Z2054,Z3670,(R u50 (R u26 Z884 26) 50)⟩⟩,⟨⟨Z265,Z1199,Z2382,Z3971⟩,⟨Z494,Z1560,(R u37 Z2716 37),Z4088⟩,⟨Z758,Z1849,Z3307,Z758⟩,⟨Z947,(R (R Z2142 u58 58) u170 170),Z3820,Z947⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1050,Z2252,Z3913⟩,⟨(R u7 Z335 7),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3996 u60 60)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u92 Z1650 92),Z2813,Z4115⟩,⟨Z794,(R u101 Z1934 101),Z3386,Z794⟩⟩,⟨⟨(R u65 Z70 65),(R u7 Z1135 7),Z2269,(R Z3934 u60 60)⟩,⟨(R (R Z410 u25 25) u137 137),(R u92 (R Z1444 u90 90) 92),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z4037⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R u50 Z1729 50),Z2907,Z4136⟩,⟨(R u65 Z843 65),Z2011,Z3506,(R u65 Z843 65)⟩⟩,⟨⟨Z159,(R u71 Z1171 71),Z2344,Z3956⟩,⟨(R u26 Z459 26),Z1540,Z2680,Z4070⟩,⟨(R u7 Z716 7),Z1813,(R u126 (R Z3210 u122 122) 126),(R Z4164 u127 127)⟩,⟨(R (R Z915 u90 90) u114 114),(R u57 Z2067 57),Z3701,(R (R Z915 u90 90) u114 114)⟩⟩,⟨⟨(R Z269 u5 5),Z1210,Z2389,Z3976⟩,⟨Z500,(R u29 Z1565 29),(R u50 Z2754 50),Z4094⟩,⟨Z764,Z1867,Z3318,Z764⟩,⟨Z964,(R (R Z2166 u105 105) u122 122),Z3825,Z964⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1098 u150 150),Z2256,Z3920⟩,⟨(R u7 Z342 7),(R u92 Z1425 92),Z2485,Z4004⟩,⟨(R u92 Z584 92),(R u37 (R u1 Z1666 1) 37),Z2839,Z4119⟩,⟨Z803,(R u101 Z1939 101),Z3425,Z803⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1143 7),(R u37 Z2281 37),Z3941⟩,⟨(R (R Z436 u89 89) u105 105),(R (R (R u29 (R Z1472 u25 25) 29) u61 61) u157 157),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4041⟩,⟨(R Z675 u142 142),Z1749,(R u57 Z2926 57),Z4142⟩,⟨Z865,Z2029,Z3613,Z865⟩⟩,⟨⟨Z164,Z1187,Z2366,Z3961⟩,⟨Z479,(R (R Z1547 u90 90) u93 93),Z2690,Z4075⟩,⟨(R u71 Z736 71),Z1822,(R (R (R Z3235 u61 61) u64 64) u191 191),(R u71 Z736 71)⟩,⟨Z921,(R u57 Z2080 57),Z3753,Z921⟩⟩,⟨⟨Z293,Z1222,Z2401,Z3982⟩,⟨Z514,Z1571,(R u50 Z2766 50),(R Z4098 u60 60)⟩,⟨Z770,(R u37 (R Z1888 u5 5) 37),Z3323,Z770⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2185,Z3895,(R (R (R Z992 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1120,Z2260,Z3924⟩,⟨(R u71 Z366 71),(R u92 Z1429 92),(R u57 (R u50 Z2497 50) 57),Z4009⟩,⟨(R u92 Z592 92),(R u101 (R u65 Z1692 65) 101),Z2863,Z4125⟩,⟨Z811,(R u37 (R u7 Z1962 7) 37),Z3443,Z811⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1149 7),(R u37 Z2294 37),Z3947⟩,⟨(R u26 Z450 26),(R u29 Z1502 29),(R (R Z2641 u113 113) u123 123),Z4046⟩,⟨Z702,(R Z1761 u114 114),(R u92 Z3098 92),Z4148⟩,⟨(R u50 Z877 50),Z2035,Z3661,(R u50 Z877 50)⟩⟩,⟨⟨Z192,Z1194,(R u126 Z2371 126),Z3967⟩,⟨(R Z489 u90 90),(R u29 Z1556 29),(R Z2699 u114 114),Z4080⟩,⟨(R u71 Z745 71),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u126 Z3303 126),(R u71 Z745 71)⟩,⟨Z932,Z2126,Z3810,Z932⟩⟩,⟨⟨(R u71 Z320 71),Z1228,(R (R Z2434 u109 109) u127 127),Z3987⟩,⟨Z529,(R (R Z1627 u28 28) u160 160),(R u126 Z2793 126),Z4105⟩,⟨Z774,(R u37 Z1906 37),Z3328,Z774⟩,⟨(R u92 Z1005 92),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3899,(R u92 Z1005 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u29 Z1032 29),(R (R Z2222 u105 105) u123 123),Z3906⟩,⟨(R u71 Z330 71),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3992⟩,⟨Z547,(R u92 Z1639 92),Z2807,(R Z4111 u60 60)⟩,⟨Z779,(R Z1931 u166 166),Z3382,Z779⟩⟩,⟨⟨(R u65 Z67 65),Z1128,Z2266,Z3931⟩,⟨(R u1 Z398 1),(R u92 Z1440 92),(R u50 Z2560 50),(R Z4016 u127 127)⟩,⟨(R u29 Z609 29),(R u50 Z1726 50),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4132⟩,⟨(R u1 Z830 1),(R u101 (R u71 Z1997 71) 101),Z3500,(R u1 Z830 1)⟩⟩,⟨⟨Z156,(R u71 Z1165 71),Z2336,Z3952⟩,⟨Z455,(R u26 Z1511 26),(R (R Z2646 u113 113) u123 123),Z4067⟩,⟨(R u7 Z710 7),Z1788,(R u126 (R u125 Z3192 125) 126),(R Z4159 u60 60)⟩,⟨Z891,Z2056,Z3689,Z891⟩⟩,⟨⟨Z266,Z1200,Z2383,Z3972⟩,⟨Z496,Z1562,(R u37 Z2719 37),Z4089⟩,⟨Z759,Z1861,Z3308,Z759⟩,⟨Z952,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3822,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1075 u69 69) u93 93) u117 117),Z2253,Z3914⟩,⟨(R u7 Z339 7),(R u92 Z1373 92),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3998 u127 127)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u92 Z1651 92),Z2815,Z4116⟩,⟨Z797,(R u101 Z1936 101),Z3388,Z797⟩⟩,⟨⟨Z87,(R u7 Z1137 7),Z2270,(R Z3938 u127 127)⟩,⟨(R u65 Z415 65),(R u92 (R Z1446 u90 90) 92),(R (R (R u50 Z2566 50) u58 58) u178 178),Z4038⟩,⟨Z652,Z1730,Z2909,(R Z4137 u60 60)⟩,⟨(R u65 Z849 65),Z2022,Z3519,(R u65 Z849 65)⟩⟩,⟨⟨Z160,(R u71 Z1174 71),Z2347,(R Z3957 u60 60)⟩,⟨(R u26 Z460 26),(R u126 Z1541 126),Z2681,Z4071⟩,⟨(R u7 Z720 7),Z1814,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R (R Z4166 u60 60) u127 127)⟩,⟨(R (R Z916 u90 90) u114 114),(R u57 Z2070 57),Z3743,(R (R Z916 u90 90) u114 114)⟩⟩,⟨⟨Z289,Z1215,Z2392,(R Z3977 u60 60)⟩,⟨Z503,(R u29 Z1566 29),Z2757,Z4095⟩,⟨Z765,Z1868,Z3319,Z765⟩,⟨Z970,(R (R Z2167 u105 105) u122 122),Z3854,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1101 u150 150),Z2257,Z3921⟩,⟨(R u7 Z343 7),(R u92 Z1426 92),Z2487,Z4005⟩,⟨(R u92 Z588 92),(R u37 (R u1 Z1672 1) 37),(R (R Z2856 u117 117) u127 127),Z4122⟩,⟨Z804,(R u101 Z1940 101),Z3427,Z804⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1145 7),(R u37 Z2285 37),Z3943⟩,⟨Z440,(R (R (R u29 (R Z1473 u25 25) 29) u61 61) u157 157),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4042⟩,⟨(R Z678 u142 142),Z1751,(R (R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61) u185 185),Z4143⟩,⟨(R u50 Z868 50),Z2031,Z3645,(R u50 Z868 50)⟩⟩,⟨⟨Z182,Z1189,(R u126 Z2367 126),Z3963⟩,⟨Z481,Z1553,Z2691,(R Z4076 u60 60)⟩,⟨(R u71 Z739 71),Z1825,(R (R (R Z3237 u59 59) u61 61) u191 191),(R u71 Z739 71)⟩,⟨Z922,Z2086,Z3754,Z922⟩⟩,⟨⟨(R Z295 u69 69),Z1223,Z2404,Z3984⟩,⟨Z515,Z1572,Z2769,(R Z4102 u127 127)⟩,⟨Z771,(R u101 Z1890 101),Z3325,Z771⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3896,(R (R (R Z994 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1124,Z2261,Z3925⟩,⟨(R u71 Z367 71),(R u92 Z1430 92),(R u57 Z2503 57),Z4010⟩,⟨Z594,(R u101 (R u65 Z1698 65) 101),Z2869,(R Z4126 u60 60)⟩,⟨(R u1 Z814 1),(R u37 (R u7 Z1971 7) 37),Z3445,(R u1 Z814 1)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1151 u151 151),(R (R Z2299 u61 61) u173 173),Z3948⟩,⟨Z451,(R u29 Z1503 29),(R (R Z2642 u113 113) u123 123),(R Z4047 u60 60)⟩,⟨Z703,(R Z1763 u114 114),(R (R Z3099 u122 122) u123 123),Z4149⟩,⟨(R u50 (R u26 Z879 26) 50),Z2048,Z3663,(R u50 (R u26 Z879 26) 50)⟩⟩,⟨⟨Z247,Z1195,(R u126 Z2372 126),Z3968⟩,⟨(R Z490 u90 90),(R u29 Z1557 29),(R u37 Z2703 37),Z4085⟩,⟨(R u71 Z746 71),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u126 Z3304 126),(R u71 Z746 71)⟩,⟨Z935,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3813,Z935⟩⟩,⟨⟨(R u71 Z321 71),Z1229,Z2435,Z3988⟩,⟨Z535,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u126 Z2794 126),Z4106⟩,⟨Z775,(R u37 Z1907 37),Z3351,Z775⟩,⟨(R u92 Z1011 92),(R (R Z2217 u105 105) u123 123),Z3900,(R u92 Z1011 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u29 Z1041 29),Z2250,Z3909⟩,⟨(R u71 Z332 71),(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),(R (R Z2457 u44 44) u176 176),Z3994⟩,⟨Z548,(R u92 Z1643 92),Z2808,(R Z4113 u127 127)⟩,⟨Z780,(R u101 Z1932 101),Z3384,Z780⟩⟩,⟨⟨(R u65 Z68 65),Z1129,Z2267,Z3932⟩,⟨(R u1 Z402 1),(R u92 (R Z1441 u90 90) 92),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z4035⟩,⟨(R u29 Z618 29),Z1727,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4133⟩,⟨(R (R Z833 u25 25) u145 145),(R u101 (R u71 Z1999 71) 101),Z3501,(R (R Z833 u25 25) u145 145)⟩⟩,⟨⟨Z157,(R u71 Z1167 71),Z2340,Z3953⟩,⟨(R u26 Z456 26),(R u26 Z1512 26),Z2678,Z4068⟩,⟨(R u7 Z713 7),Z1791,(R u126 (R u125 Z3193 125) 126),(R Z4161 u127 127)⟩,⟨(R (R Z912 u90 90) u114 114),Z2057,Z3694,(R (R Z912 u90 90) u114 114)⟩⟩,⟨⟨Z267,Z1201,Z2385,Z3973⟩,⟨Z497,Z1563,(R (R Z2722 u61 61) u181 181),Z4090⟩,⟨Z761,Z1865,Z3309,Z761⟩,⟨Z958,(R (R Z2164 u105 105) u122 122),Z3823,Z958⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1076,Z2254,Z3915⟩,⟨(R u7 Z340 7),(R u92 Z1375 92),Z2482,Z4000⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1656,Z2817,Z4117⟩,⟨Z800,(R u101 Z1937 101),Z3390,Z800⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1139 7),Z2272,Z3939⟩,⟨(R u65 Z418 65),(R (R (R u29 (R Z1469 u25 25) 29) u61 61) u157 157),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z4039⟩,⟨Z654,(R u50 Z1731 50),Z2910,(R Z4139 u127 127)⟩,⟨(R (R Z859 u89 89) u113 113),Z2025,Z3521,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨Z161,Z1182,(R Z2352 u62 62),(R Z3959 u127 127)⟩,⟨Z470,(R u126 Z1542 126),Z2682,Z4072⟩,⟨(R u7 Z722 7),Z1817,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u7 Z722 7)⟩,⟨Z917,(R u57 Z2074 57),Z3749,Z917⟩⟩,⟨⟨Z290,Z1219,Z2394,(R Z3979 u127 127)⟩,⟨Z509,(R u29 Z1568 29),(R u50 Z2760 50),Z4096⟩,⟨Z768,Z1869,Z3321,Z768⟩,⟨Z973,(R (R Z2168 u105 105) u122 122),Z3866,Z973⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1102 u150 150),Z2258,Z3922⟩,⟨(R Z360 u136 136),(R u92 Z1427 92),(R u57 (R u50 Z2490 50) 57),Z4007⟩,⟨(R u92 Z589 92),(R u37 (R u1 Z1677 1) 37),(R (R Z2858 u117 117) u127 127),Z4123⟩,⟨Z805,(R u101 Z1941 101),Z3428,Z805⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1146 7),(R u37 Z2287 37),Z3945⟩,⟨(R u26 Z443 26),Z1500,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4043⟩,⟨Z690,Z1753,(R u92 Z3096 92),(R Z4144 u60 60)⟩,⟨(R u50 (R u26 Z873 26) 50),Z2033,Z3647,(R u50 (R u26 Z873 26) 50)⟩⟩,⟨⟨Z187,Z1191,Z2368,Z3965⟩,⟨Z484,(R u29 Z1554 29),Z2692,(R Z4078 u127 127)⟩,⟨(R u71 Z740 71),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u126 Z3301 126),(R u71 Z740 71)⟩,⟨Z924,Z2117,Z3756,Z924⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1226,Z2415,Z3985⟩,⟨Z519,(R (R Z1603 u93 93) u127 127),(R u50 Z2772 50),Z4103⟩,⟨Z772,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z3326,Z772⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3897,(R (R (R Z996 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1125,Z2262,Z3926⟩,⟨(R u71 Z368 71),(R u92 Z1437 92),(R u50 Z2547 50),Z4012⟩,⟨Z599,Z1712,Z2875,(R Z4127 u60 60)⟩,⟨(R u1 Z817 1),(R u37 (R u7 Z1973 7) 37),Z3446,(R u1 Z817 1)⟩⟩,⟨⟨Z141,(R u71 Z1158 71),Z2329,Z3949⟩,⟨(R u26 Z452 26),(R u29 (R u26 Z1505 26) 29),(R Z2643 u113 113),(R Z4049 u127 127)⟩,⟨Z704,Z1765,(R u126 (R u125 Z3186 125) 126),(R Z4150 u60 60)⟩,⟨(R u50 Z880 50),Z2049,Z3665,(R u50 Z880 50)⟩⟩,⟨⟨Z261,Z1197,(R u126 Z2374 126),Z3969⟩,⟨(R Z492 u90 90),Z1558,(R u37 Z2710 37),Z4086⟩,⟨(R u71 Z749 71),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u126 Z3305 126),(R u71 Z749 71)⟩,⟨Z940,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3816,Z940⟩⟩,⟨⟨(R u71 Z322 71),Z1231,Z2437,Z3989⟩,⟨Z538,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u126 Z2799 126),Z4107⟩,⟨Z776,(R u37 Z1908 37),Z3353,Z776⟩,⟨Z1023,(R Z2218 u105 105),Z3901,Z1023⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296213 ok2296213)
