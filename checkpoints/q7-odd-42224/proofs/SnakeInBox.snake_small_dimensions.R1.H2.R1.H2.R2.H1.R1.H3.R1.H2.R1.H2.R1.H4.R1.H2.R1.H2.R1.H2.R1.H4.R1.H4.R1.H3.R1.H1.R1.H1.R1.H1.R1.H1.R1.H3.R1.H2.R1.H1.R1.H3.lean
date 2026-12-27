import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3408193) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 106113677893777) (lf 125359358771296) (lf 106113677893777) (lf 106113677893777)) (lf 138001260044443) (lf 53332690051105)) (node (node (lf 918828892453732493) (lf 3342703) (lf 918828892453732493) (lf 918828892453732493)) (lf 1368103) (lf 125907571875973) (lf 57731273498697)) (node (node (lf 99516339658901) (lf 10201194520) (lf 99516339658901) (lf 99516339658901)) (lf 1053944578930204834) (lf 1712335) (lf 1958065)) (node (node (lf 120409073868947) (lf 12214362166) (lf 120409073868947) (lf 120409073868947)) (lf 106114751733905) (lf 136904298930389) (lf 3211535))) (node (node (node (lf 10000343173) (lf 3260747) (lf 10000343173) (lf 10000343173)) (lf 6644129827) (lf 103915996946589) (lf 6913024035)) (node (node (lf 5436219409) (lf 3473789) (lf 5436219409) (lf 5436219409)) (lf 127005875314855) (lf 99135754527527676485877828) (lf 15638241481)) (node (node (lf 2080579607) (lf 10469629980) (lf 2080579607) (lf 2080579607)) (lf 103915728511117) (lf 15101206673) (lf 2056419)) (node (node (lf 121508719730829) (lf 123157785346106) (lf 121508719730829) (lf 121508719730829)) (lf 12282405043) (lf 6241869851) (lf 3490073))) (node (node (node (lf 1630343) (lf 3424599) (lf 1630343) (lf 1630343)) (lf 29140078370853) (lf 21475369008) (lf 59930162274341)) (node (node (lf 5570224147) (lf 11543830572) (lf 5570224147) (lf 5570224147)) (lf 10920940888539839889416) (lf 876621) (lf 16040960235)) (node (node (lf 10330320810210796666888) (lf 13892911144) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11879702695) (lf 12544200349672429731908) (lf 138004414546106)) (node (node (lf 10805829783) (lf 1695811) (lf 10805829783) (lf 10805829783)) (lf 103915996995749) (lf 53332555767885) (lf 3375401))) (node (node (node (lf 110512261243017) (lf 3457381) (lf 110512261243017) (lf 110512261243017)) (lf 99517413531813) (lf 1859779) (lf 61029808365607)) (node (node (lf 46731190542357) (lf 15033491552) (lf 46731190542357) (lf 46731190542357)) (lf 58827831877675) (lf 5167947789) (lf 130307900350637)) (node (node (lf 972865490711134344) (lf 16644407340) (lf 972865490711134344) (lf 972865490711134344)) (lf 35737416605713) (lf 1540282755513466950) (lf 3187075)) (node (node (lf 35736342732817) (lf 126457259802696) (lf 35736342732817) (lf 35736342732817)) (lf 1107989974220161190) (lf 121510330736797) (lf 3424565)))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 123708011454617) (lf 16644866148) (lf 123708011454617) (lf 123708011454617)) (lf 9224227824150619963546) (lf 12986944728738600452128)) (node (node (lf 1695889) (lf 3424627) (lf 1695889) (lf 1695889)) (lf 56628003282983) (lf 7822338331541218279556) (lf 1621353597059760200)) (node (node (lf 117110136316053) (lf 125354526933016) (lf 117110136316053) (lf 117110136316053)) (lf 59926403964965) (lf 1712209) (lf 1908945)) (node (node (lf 1286173) (lf 13893025846) (lf 1286173) (lf 1286173)) (lf 7084346957107568115856) (lf 136903762026649) (lf 3326223))) (node (node (node (lf 13221601413) (lf 3178833) (lf 13221601413) (lf 13221601413)) (lf 12013838499) (lf 864795044384964764) (lf 15369789603)) (node (node (lf 10805715081) (lf 3383707) (lf 10805715081) (lf 10805715081)) (lf 8486285992611741450374) (lf 114912455614661) (lf 128108474212521)) (node (node (lf 84022336846697872777953286) (lf 125354795368476) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8707655931444491223180) (lf 6107603027) (lf 1859763)) (node (node (lf 8117414157133615939724) (lf 12885450816) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12550856883) (lf 16846135515) (lf 3277083))) (node (node (node (lf 22541666230281) (lf 3244381) (lf 22541666230281) (lf 22541666230281)) (lf 55528894308389) (lf 175926222913568) (lf 13134568224772871192612)) (node (node (lf 12013723795) (lf 12214919222) (lf 12013723795) (lf 12013723795)) (lf 128104447402149) (lf 1794253) (lf 15772442795)) (node (node (lf 10330573015638421454856) (lf 126455112319016) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12819226795) (lf 12544200349672429617172) (lf 25502253148)) (node (node (lf 12819095703) (lf 15033172035) (lf 12819095703) (lf 12819095703)) (lf 846776247694688404) (lf 53332555702301) (lf 3195179))) (node (node (node (lf 1155085) (lf 3408231) (lf 1155085) (lf 1155085)) (lf 125906229469349) (lf 55531042054213) (lf 13208337187768711561254)) (node (node (lf 29139004465157) (lf 2031623) (lf 29139004465157) (lf 29139004465157)) (lf 96218878664867) (lf 14832771277) (lf 130307497500845)) (node (node (lf 32437539397651) (lf 12080144436) (lf 32437539397651) (lf 32437539397651)) (lf 97318524526761) (lf 1777753) (lf 3260675)) (node (node (lf 53328528744465) (lf 15033172047) (lf 53328528744465) (lf 53328528744465)) (lf 9076653868811560468630) (lf 6510338139) (lf 3359031)))) (node (node (node (node (lf 1597587) (lf 3408201) (lf 1597587) (lf 1597587)) (lf 2617548835) (lf 106115557187757) (lf 15101272225)) (node (node (lf 1695903) (lf 3252619) (lf 1695903) (lf 1695903)) (lf 88858040197222780681601030) (lf 6912811079) (lf 128108608659625)) (node (node (lf 117110136283269) (lf 94568469331996) (lf 117110136283269) (lf 117110136283269)) (lf 11068532857727317475340) (lf 12396644407632502292496) (lf 811091)) (node (node (lf 10478164980977407000588) (lf 126456051843126) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 3557187619) (lf 136903761928345) (lf 3211543))) (node (node (node (lf 7231862348606289805445) (lf 3375445) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8338730055520019054755) (lf 106115691372719) (lf 8634112179769926238370)) (node (node (lf 14027071633) (lf 3506559) (lf 14027071633) (lf 14027071633)) (lf 22542605918217) (lf 114912455598217) (lf 136904835670185)) (node (node (lf 100615985488019) (lf 98967321215016) (lf 100615985488019) (lf 100615985488019)) (lf 1433647) (lf 14698586323) (lf 16712130743)) (node (node (lf 2214846491) (lf 13893107776) (lf 2214846491) (lf 2214846491)) (lf 12550824083) (lf 16846119067) (lf 3178785))) (node (node (node (lf 84122371432581) (lf 3408225) (lf 84122371432581) (lf 84122371432581)) (lf 55528894275589) (lf 869299194305052832) (lf 128108474179749)) (node (node (lf 1220629) (lf 1597575) (lf 1220629) (lf 1220629)) (lf 1044931881915957412) (lf 1794243) (lf 7315742821)) (node (node (lf 119307280507029) (lf 102266124582956) (lf 119307280507029) (lf 119307280507029)) (lf 16040583343) (lf 119311307415701) (lf 3129438)) (node (node (lf 1318945) (lf 15436636262) (lf 1318945) (lf 1318945)) (lf 170427993702422) (lf 6241755165) (lf 3391789))) (node (node (node (lf 9887797112474236461060) (lf 3539303) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 125905692565637) (lf 46734412128261) (lf 131407143297191)) (node (node (lf 83418980732527781374738436) (lf 94568200896536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 129204227498147) (lf 15906611405) (lf 7449927727)) (node (node (lf 87421711769747) (lf 13893009460) (lf 87421711769747) (lf 87421711769747)) (lf 11879702697) (lf 6510288969) (lf 3350935)) (node (node (lf 88521357631641) (lf 15435874383) (lf 88521357631641) (lf 88521357631641)) (lf 172627285327898) (lf 6510338079) (lf 3506487)))) (node (node (node (node (lf 4630618117) (lf 3539273) (lf 4630618117) (lf 4630618117)) (lf 2886000675) (lf 103916399599773) (lf 6913040483)) (node (node (lf 2214731789) (lf 3375485) (lf 2214731789) (lf 2214731789)) (lf 100616656707747) (lf 1646665) (lf 136904835915977)) (node (node (lf 1237015) (lf 105563585773596) (lf 1237015) (lf 1237015)) (lf 103915460059301) (lf 15101206733) (lf 2056439)) (node (node (lf 86322065875085) (lf 109963645616186) (lf 86322065875085) (lf 86322065875085)) (lf 3691405331) (lf 1117015867454455960) (lf 3375385))) (node (node (node (lf 581639) (lf 3490133) (lf 581639) (lf 581639)) (lf 55528088969251) (lf 864796144299262110) (lf 59930162520133)) (node (node (lf 1543675923) (lf 10469212167) (lf 1543675923) (lf 1543675923)) (lf 57727112241161) (lf 8560226109437932765320) (lf 7315742763)) (node (node (lf 1253401) (lf 11274838056) (lf 1253401) (lf 1253401)) (lf 7449468971) (lf 1744981) (lf 16712016089)) (node (node (lf 6375596059) (lf 126456722931776) (lf 6375596059) (lf 6375596059)) (lf 169328347856916) (lf 6510321755) (lf 3227943))) (node (node (node (lf 110512261111941) (lf 3342691) (lf 110512261111941) (lf 110512261111941)) (lf 125905424130211) (lf 811075) (lf 1044961022799544484)) (node (node (lf 46731190509587) (lf 1695879) (lf 46731190509587) (lf 46731190509587)) (lf 1044931881915941000) (lf 1679437) (lf 7315497005)) (node (node (lf 720660063086346376) (lf 13892943916) (lf 720660063086346376) (lf 720660063086346376)) (lf 35737416622125) (lf 990909030104334484) (lf 2040001)) (node (node (lf 53328528793625) (lf 13893173320) (lf 53328528793625) (lf 53328528793625)) (lf 105015642841255) (lf 121510733455517) (lf 3309873))) (node (node (node (lf 95118293049477) (lf 3211631) (lf 95118293049477) (lf 95118293049477)) (lf 8412490009117514285188) (lf 117111747322053) (lf 9076843046387410583718)) (node (node (lf 99516339626131) (lf 105563317338136) (lf 99516339626131) (lf 99516339626131)) (lf 129205167055019) (lf 663631) (lf 1076488969238724782)) (node (node (lf 120407060603027) (lf 126455917625396) (lf 120407060603027) (lf 120407060603027)) (lf 11879686313) (lf 53332287332377) (lf 3547567)) (node (node (lf 123705863954585) (lf 123159530176596) (lf 123705863954585) (lf 123705863954585)) (lf 105015911211163) (lf 123160269373646) (lf 3440955))))) (node (node (node (node (node (lf 1106053) (lf 3440961) (lf 1106053) (lf 1106053)) (node (lf 123705863938193) (lf 126458870415456) (lf 123705863938193) (lf 123705863938193)) (lf 7010609527555859234970) (lf 53332555735073)) (node (node (lf 9961593105864873607174) (lf 3482023) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 30239321546787) (lf 125908377247941) (lf 57731273498665)) (node (node (lf 117108525703317) (lf 13892780056) (lf 117108525703317) (lf 117108525703317)) (lf 1053944579064422562) (lf 1695943) (lf 1941737)) (node (node (lf 981871590655615122) (lf 13087719478) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953460905) (lf 123709622493337) (lf 3244303))) (node (node (node (lf 11074084997) (lf 3293515) (lf 11074084997) (lf 11074084997)) (lf 87650737709102135901454371) (lf 864795044787683500) (lf 106993846205060452603936802)) (node (node (lf 82209907429036952849055752) (lf 3506557) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 127005875298467) (lf 99135754527523827993837576) (lf 15638241449)) (node (node (lf 3691192343) (lf 13892812828) (lf 3691192343) (lf 3691192343)) (lf 130303739076749) (lf 8265082710607389065360) (lf 2056403)) (node (node (lf 6936696433977169445004) (lf 125356808634426) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12550840499) (lf 6376087635) (lf 3522841))) (node (node (node (lf 1122313) (lf 3473751) (lf 1122313) (lf 1122313)) (lf 24741763391493) (lf 21475368992) (lf 13134568226422340206660)) (node (node (lf 10134659219) (lf 12080021511) (lf 10134659219) (lf 10134659219)) (lf 10920940892388331929608) (lf 876635) (lf 15906726059)) (node (node (lf 84628054144109948558278664) (lf 116559507521576) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12819243183) (lf 12544200349672429731860) (lf 25502253148)) (node (node (lf 12819112095) (lf 1695939) (lf 12819112095) (lf 12819112095)) (lf 103366241173668) (lf 6510321749) (lf 3424553))) (node (node (node (lf 6198790635083801870468) (lf 3506533) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 95119098552453) (lf 1613893) (lf 61029808136231)) (node (node (lf 29138736029701) (lf 15301640199) (lf 29138736029701) (lf 29138736029701)) (lf 10994736874783114616866) (lf 7315628109) (lf 15906676941)) (node (node (lf 972865490711117960) (lf 100067638165556) (lf 972865490711117960) (lf 972865490711117960)) (lf 35737416572945) (lf 1540282755513466902) (lf 3195139)) (node (node (lf 53328528777233) (lf 16644636744) (lf 53328528777233) (lf 53328528777233)) (lf 1107989974220161174) (lf 1008927827197329612) (lf 3473717)))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (node (lf 8265006124671624773776) (lf 16644882534) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9224218816401005428890) (lf 12986944728738332016672)) (node (node (lf 1302663) (lf 3473779) (lf 1302663) (lf 1302663)) (lf 56628540153895) (lf 8412634141899923931268) (lf 15638257893)) (node (node (lf 99516339626117) (lf 126454038577176) (lf 99516339626117) (lf 99516339626117)) (lf 59926672416805) (lf 53331750395977) (lf 1908913)) (node (node (lf 51129237069845) (lf 116560447045686) (lf 51129237069845) (lf 51129237069845)) (lf 1466419) (lf 136904298930377) (lf 3490065))) (node (node (node (lf 11074183301) (lf 3211601) (lf 11074183301) (lf 11074183301)) (lf 15235063971) (lf 106115691405495) (lf 15772475619)) (node (node (lf 11879456905) (lf 3408255) (lf 11879456905) (lf 11879456905)) (lf 8486322024707295297670) (lf 110514274869385) (lf 16712016073)) (node (node (lf 87421443301523) (lf 126454307012636) (lf 87421443301523) (lf 87421443301523)) (lf 8707709976289488486540) (lf 5704933395) (lf 1728691)) (node (node (lf 8117414155484147122316) (lf 13087801408) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12282388643) (lf 14832853147) (lf 3326235))) (node (node (node (lf 40133852274697) (lf 3277149) (lf 40133852274697) (lf 40133852274697)) (lf 55528088969221) (lf 12953575613) (lf 13134568226422339960868)) (node (node (lf 14161207443) (lf 12482723847) (lf 14161207443) (lf 14161207443)) (lf 128104447402121) (lf 1925325) (lf 16846250155)) (node (node (lf 10330573015638421438472) (lf 16644374568) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 16040452267) (lf 121510599237843) (lf 25502253148)) (node (node (lf 14966579351) (lf 15033983072) (lf 14966579351) (lf 14966579351)) (lf 103366241058964) (lf 6510321693) (lf 3244331))) (node (node (node (lf 24740957921293) (lf 3424615) (lf 24740957921293) (lf 24740957921293)) (lf 125905424130181) (lf 46734143692805) (lf 13208364209916567142438)) (node (node (lf 46731190509573) (lf 2031751) (lf 46731190509573) (lf 46731190509573)) (lf 102816082665643) (lf 14832738501) (lf 1067481769849749676)) (node (node (lf 50031738724379) (lf 13087703092) (lf 50031738724379) (lf 50031738724379)) (lf 106114751783085) (lf 6510288981) (lf 3285391)) (node (node (lf 53330676293657) (lf 15034081376) (lf 53330676293657) (lf 53330676293657)) (lf 1531963) (lf 6510338139) (lf 3408183)))) (node (node (node (node (lf 1597603) (lf 3424585) (lf 1597603) (lf 1597603)) (lf 2885984291) (lf 106115557187741) (lf 15101206689)) (node (node (lf 1695919) (lf 3449251) (lf 1695919) (lf 1695919)) (lf 88859811084653856798556166) (lf 98531217785703672605851654) (lf 16712016103)) (node (node (lf 6641530511650192507012) (lf 98966515908636) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11068532859376786243596) (lf 12396644407632502259728) (lf 811059)) (node (node (lf 88521223397525) (lf 16644489270) (lf 88521223397525) (lf 88521223397525)) (lf 3557187603) (lf 1117015867454554312) (lf 3227927))) (node (node (node (lf 73735) (lf 3391829) (lf 73735) (lf 73735)) (lf 1351717) (lf 106115691372703) (lf 1876069)) (node (node (lf 14027202705) (lf 3539327) (lf 14027202705) (lf 14027202705)) (lf 57727112241189) (lf 128107668906181) (lf 1925227)) (node (node (lf 711652314142883974) (lf 100066832859176) (lf 711652314142883974) (lf 711652314142883974)) (lf 3288719403) (lf 14295916691) (lf 16577781943)) (node (node (lf 2214846487) (lf 116561118134336) (lf 2214846487) (lf 2214846487)) (lf 1482805) (lf 9224371956933029675162) (lf 3457315))) (node (node (node (lf 92918464454789) (lf 3440993) (lf 92918464454789) (lf 92918464454789)) (lf 88255274378863047984037892) (lf 565315) (lf 130307497435301)) (node (node (lf 29138736029715) (lf 13422362631) (lf 29138736029715) (lf 29138736029715)) (lf 8560081976655523119240) (lf 1925315) (lf 7315742765)) (node (node (lf 88520954929289) (lf 105564659515436) (lf 88520954929289) (lf 88520954929289)) (lf 8781505959783715651750) (lf 990910679573217476) (lf 25636487262)) (node (node (lf 35736342749213) (lf 2031683) (lf 35736342749213) (lf 35736342749213)) (lf 1396146124410372118) (lf 105180088500219139439820828) (lf 3457325))) (node (node (node (lf 86321394720901) (lf 3228009) (lf 86321394720901) (lf 86321394720901)) (lf 125906229436549) (lf 55531042021381) (lf 9076870068535266394310)) (node (node (lf 86321931657363) (lf 98966247473176) (lf 86321931657363) (lf 86321931657363)) (lf 129205167038635) (lf 14832738445) (lf 13503516619794991923246)) (node (node (lf 102815008792731) (lf 116560312827956) (lf 102815008792731) (lf 102815008792731)) (lf 12953460911) (lf 6510288921) (lf 3449251)) (node (node (lf 106113677910173) (lf 15436734566) (lf 106113677910173) (lf 106113677910173)) (lf 1414162721943142426) (lf 778331) (lf 3522871)))) (node (node (node (node (lf 2483200005) (lf 3162443) (lf 2483200005) (lf 2483200005)) (lf 3422871587) (lf 106115557138605) (lf 7181475939)) (node (node (lf 2214731785) (lf 3391869) (lf 2214731785) (lf 2214731785)) (lf 127004935774371) (lf 44535120453701) (lf 136904835915945)) (node (node (lf 30238247673875) (lf 10469531676) (lf 30238247673875) (lf 30238247673875)) (lf 95119232770189) (lf 14027432081) (lf 2023651)) (node (node (lf 121506572230797) (lf 12482895930) (lf 121506572230797) (lf 121506572230797)) (lf 3959840803) (lf 1794139) (lf 3408153))) (node (node (node (lf 1122439) (lf 3539285) (lf 1122439) (lf 1122439)) (lf 29140078338083) (lf 864796144030826654) (lf 59930162520101)) (node (node (lf 1812111379) (lf 10470088732) (lf 1812111379) (lf 1812111379)) (lf 10920688686960707141640) (lf 8560262138234951729288) (lf 7449960547)) (node (node (lf 18143619768341) (lf 13087604776) (lf 18143619768341) (lf 18143619768341)) (lf 7449468967) (lf 51132995624981) (lf 136905708339416)) (node (node (lf 6375596055) (lf 16644571200) (lf 6375596055) (lf 6375596055)) (lf 1387137825643986964) (lf 53332555816989) (lf 3260711))) (node (node (node (lf 92919001391241) (lf 3375461) (lf 92919001391241) (lf 92919001391241)) (lf 99517413499043) (lf 1614019) (lf 1062975421309026468)) (node (node (lf 46732801122323) (lf 14227767303) (lf 46732801122323) (lf 46732801122323)) (lf 1400875) (lf 6241787981) (lf 13429720636300764741676)) (node (node (lf 7969714099905612644488) (lf 116559775957036) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737416622121) (lf 990910679573102740) (lf 1843393)) (node (node (lf 53330676293663) (lf 116561655005256) (lf 53330676293663) (lf 53330676293663)) (lf 100617327796375) (lf 123709890928845) (lf 3195187))) (node (node (node (lf 112711552966797) (lf 3244399) (lf 112711552966797) (lf 112711552966797)) (lf 8412526037914533249156) (lf 125907840344261) (lf 9076870068535266164902)) (node (node (lf 117108525670547) (lf 10201096216) (lf 117108525670547) (lf 117108525670547)) (lf 129205167022243) (lf 647239) (lf 1958125)) (node (node (lf 120409073885339) (lf 16644472884) (lf 120409073885339) (lf 120409073885339)) (lf 106114751766673) (lf 48933972287513) (lf 3383707)) (node (node (lf 88521223381137) (lf 125358553464916) (lf 88521223381137) (lf 88521223381137)) (lf 138001528610987) (lf 123160269275294) (lf 3522875))))) (node (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (node (lf 106113677861009) (lf 16644833376) (lf 106113677861009) (lf 106113677861009)) (lf 9224227824150620029098) (lf 12986944728738600517712)) (node (node (lf 1302673) (lf 3359091) (lf 1302673) (lf 1302673)) (lf 56627600613411) (lf 117111747289221) (lf 57731273269289)) (node (node (lf 99516071190661) (lf 116558433779736) (lf 99516071190661) (lf 99516071190661)) (lf 1417261) (lf 1827023) (lf 1941713)) (node (node (lf 981886983952629915) (lf 109963377180726) (lf 981886983952629915) (lf 981886983952629915)) (lf 11879653521) (lf 136903762026697) (lf 3260687))) (node (node (node (lf 13221568645) (lf 3342667) (lf 13221568645) (lf 13221568645)) (lf 11208532131) (lf 864795044787617948) (lf 15504023779)) (node (node (lf 9731940489) (lf 3539325) (lf 9731940489) (lf 9731940489)) (lf 127005875364007) (lf 99135754527527676485877768) (lf 136904835899593)) (node (node (lf 3691175955) (lf 116558702215196) (lf 3691175955) (lf 3691175955)) (lf 6936768500368374268044) (lf 1728595) (lf 2056371)) (node (node (lf 8117288054694580748428) (lf 126456320278586) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12148170915) (lf 6376087579) (lf 3195163))) (node (node (node (lf 22541666164741) (lf 3490135) (lf 22541666164741) (lf 22541666164741)) (lf 55528357437477) (lf 175926222913568) (lf 13134568226422340206628)) (node (node (lf 10403094675) (lf 12080701492) (lf 10403094675) (lf 10403094675)) (lf 10920940892388331913224) (lf 12175328519692063703106) (lf 16846282987)) (node (node (lf 10330573015638421454868) (lf 123156577386536) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 16040468655) (lf 12544182333624451366932) (lf 3113068)) (node (node (lf 10671579287) (lf 14227767363) (lf 10671579287) (lf 10671579287)) (lf 103366241173652) (lf 53332555767837) (lf 3457321))) (node (node (node (lf 7379382255801213173892) (lf 3539301) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 125905692598437) (lf 46734412161093) (lf 13208364209916567371846)) (node (node (lf 46730922074117) (lf 15435874311) (lf 46730922074117) (lf 46730922074117)) (lf 10994736881380318609451) (lf 100344827939109294114897932) (lf 15906676909)) (node (node (lf 1269787) (lf 102266661453876) (lf 1269787) (lf 1269787)) (lf 11215841098488869093392) (lf 1540279456575832086) (lf 3227907)) (node (node (lf 53330676293661) (lf 14227767375) (lf 53330676293661) (lf 53330676293661)) (lf 1107986125593821334) (lf 1008927827197264028) (lf 3506485)))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 1335431) (lf 1335431)) (lf 8265006124671624741008) (lf 9224227823600260169882) (lf 15101305049)) (node (node (lf 1433735) (lf 3506547) (lf 1433735) (lf 1433735)) (lf 56628540137507) (lf 8412670172895966150788) (lf 136904835916005)) (node (node (lf 117108525670533) (lf 16644243480) (lf 117108525670533) (lf 117108525670533)) (lf 11068532859376786292772) (lf 44535388905489) (lf 1712305)) (node (node (lf 51129505521685) (lf 123157516910646) (lf 51129505521685) (lf 51129505521685)) (lf 3691421747) (lf 123709622395033) (lf 3178773))) (node (node (node (lf 13221666949) (lf 3244369) (lf 13221666949) (lf 13221666949)) (lf 11476983971) (lf 106115691405487) (lf 15504007331)) (node (node (lf 14026940553) (lf 3441023) (lf 14026940553) (lf 14026940553)) (lf 1384489) (lf 119311039013063) (lf 16712016041)) (node (node (lf 100615582834835) (lf 16644276252) (lf 100615582834835) (lf 100615582834835)) (lf 8707709974640019669132) (lf 745555) (lf 1126035161941164210)) (node (node (lf 8117414157133615890572) (lf 109964048269376) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12282388627) (lf 14967070875) (lf 3522845))) (node (node (node (lf 40134926016521) (lf 3318163) (lf 40134926016521) (lf 40134926016521)) (lf 29140078338053) (lf 12953575601) (lf 130307497681061)) (node (node (lf 12013756563) (lf 12885426183) (lf 12013756563) (lf 12013756563)) (lf 128104447385737) (lf 1794255) (lf 9224444023324234498218)) (node (node (lf 88520954929301) (lf 98967589650476) (lf 88520954929301) (lf 88520954929301)) (lf 12819226791) (lf 119311307530437) (lf 25636487262)) (node (node (lf 14966841503) (lf 15301640259) (lf 14966841503) (lf 14966841503)) (lf 1499191) (lf 6241820749) (lf 3309867))) (node (node (node (lf 24740957888517) (lf 3457383) (lf 24740957888517) (lf 24740957888517)) (lf 99517413499013) (lf 55530236715013) (lf 13208364209366475784230)) (node (node (lf 46732801187861) (lf 85772107743256) (lf 46732801187861) (lf 46732801187861)) (lf 129204361732267) (lf 15906480325) (lf 1957999)) (node (node (lf 10404368998033204142098) (lf 109963242962996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11879702701) (lf 5973385289) (lf 3293443)) (node (node (lf 53330676293649) (lf 15301640271) (lf 53330676293649) (lf 53330676293649)) (lf 172627285393450) (lf 794719) (lf 3424567)))) (node (node (node (node (lf 873787397950718084) (lf 3457353) (lf 873787397950718084) (lf 873787397950718084)) (lf 3422855203) (lf 103916399665325) (lf 8302034753247350751392)) (node (node (lf 927837191354318982) (lf 3187075) (lf 927837191354318982) (lf 927837191354318982)) (lf 88859811120685952352403462) (lf 927851487757353094) (lf 15638257865)) (node (node (lf 7822122132367603810436) (lf 100066027552796) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 97318390292645) (lf 123709085556937) (lf 679987)) (node (node (lf 88521223397517) (lf 105565599039546) (lf 88521223397517) (lf 88521223397517)) (lf 3959873587) (lf 1117015867454554264) (lf 3277079))) (node (node (node (lf 188423) (lf 3424597) (lf 188423) (lf 188423)) (lf 24741763391523) (lf 105015911309487) (lf 59930430972003)) (node (node (lf 7674638256168252833928) (lf 10200743943) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26940786663433) (lf 119310502109321) (lf 7449976939)) (node (node (lf 819742003801809030) (lf 102265856147496) (lf 819742003801809030) (lf 819742003801809030)) (lf 3288719399) (lf 14698569875) (lf 136356019617974)) (node (node (lf 6375612447) (lf 123158187999296) (lf 6375612447) (lf 6375612447)) (lf 29140480991253) (lf 1810525) (lf 3178789))) (node (node (node (lf 92919001325701) (lf 3490145) (lf 92919001325701) (lf 92919001325701)) (lf 95119098552483) (lf 581699) (lf 1062977070778040516)) (node (node (lf 46730922074131) (lf 13422878792) (lf 46730922074131) (lf 46730922074131)) (lf 1044928033423917192) (lf 1925339) (lf 7315693645)) (node (node (lf 119307817394327) (lf 13087637548) (lf 119307817394327) (lf 119307817394327)) (lf 1450033) (lf 990910679573217428) (lf 25636487262)) (node (node (lf 53328528793629) (lf 2031811) (lf 53328528793629) (lf 53328528793629)) (lf 170427993604118) (lf 123709890978005) (lf 3522861))) (node (node (node (lf 95117487743109) (lf 3178861) (lf 95117487743109) (lf 95117487743109)) (lf 6641602578041397330052) (lf 97926090784102505085681668) (lf 9076870068535266394278)) (node (node (lf 99516071190675) (lf 100065759117336) (lf 99516071190675) (lf 99516071190675)) (lf 102816082649251) (lf 8707854109071898083468) (lf 16040943847)) (node (node (lf 120407194837147) (lf 123157382692916) (lf 120407194837147) (lf 120407194837147)) (lf 106114751766697) (lf 5973286937) (lf 3482023)) (node (node (lf 123705863954589) (lf 2031695) (lf 123705863954589) (lf 123705863954589)) (lf 1414162721943142426) (lf 6376087583) (lf 3359035)))) (node (node (node (node (lf 4630683653) (lf 3195211) (lf 4630683653) (lf 4630683653)) (lf 6644097059) (lf 106115557138589) (lf 6778806307)) (node (node (lf 5435957257) (lf 3416479) (lf 5435957257) (lf 5435957257)) (lf 100617059377319) (lf 57729259987013) (lf 128108608430249)) (node (node (lf 1677910035) (lf 13087506460) (lf 1677910035) (lf 1677910035)) (lf 130303739125925) (lf 15101206729) (lf 2023635)) (node (node (lf 121506840682637) (lf 13893058618) (lf 121506840682637) (lf 121506840682637)) (lf 3959840787) (lf 6376104027) (lf 3424537))) (node (node (node (lf 1237127) (lf 3359063) (lf 1237127) (lf 1237127)) (lf 55528357404707) (lf 1581121) (lf 59930430971973)) (node (node (lf 5570207763) (lf 11274616839) (lf 5570207763) (lf 5570207763)) (lf 10920940892388331929636) (lf 8560262142083443769480) (lf 7449960491)) (node (node (lf 13745439023113) (lf 109962437656616) (lf 13745439023113) (lf 13745439023113)) (lf 11142328842871013457958) (lf 46734814781461) (lf 16846250171)) (node (node (lf 10551960966121102983190) (lf 13422362691) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 1387137825643986964) (lf 6241869909) (lf 3309863))) (node (node (node (lf 110511187435657) (lf 3391845) (lf 110511187435657) (lf 110511187435657)) (lf 125905692565667) (lf 1630403) (lf 1062977070777794724)) (node (node (lf 15944596496389) (lf 14228185172) (lf 15944596496389) (lf 15944596496389)) (lf 32438747504683) (lf 6241755205) (lf 15906726117)) (node (node (lf 972865490711134356) (lf 123156845821996) (lf 972865490711134356) (lf 972865490711134356)) (lf 35737416605737) (lf 6376022039) (lf 16644833472)) (node (node (lf 35736342732825) (lf 123158724870216) (lf 35736342732825) (lf 35736342732825)) (lf 105015642742935) (lf 123709890928797) (lf 3375413))) (node (node (node (lf 918820095555379332) (lf 3285391) (lf 918820095555379332) (lf 918820095555379332)) (lf 8412526040113556504708) (lf 125908377215173) (lf 9076870067985174806694)) (node (node (lf 117110136283283) (lf 13087473688) (lf 117110136283283) (lf 117110136283283)) (lf 1053937981860438178) (lf 778319) (lf 1958121)) (node (node (lf 102815008776339) (lf 102266795671606) (lf 102815008776339) (lf 102815008776339)) (lf 12953460909) (lf 53332287234073) (lf 3178765)) (node (node (lf 106113677893785) (lf 126458065109076) (lf 106113677893785) (lf 106113677893785)) (lf 138001528610971) (lf 122610177917086) (lf 3350935))))) (node (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 123705863905425) (lf 126459138850916) (lf 123705863905425) (lf 123705863905425)) (lf 9224227824150620029082) (lf 12986944728738600517664)) (node (node (lf 1433745) (lf 3391859) (lf 1433745) (lf 1433745)) (lf 30239724216359) (lf 125908377182341) (lf 57731139051561)) (node (node (lf 117108257235077) (lf 123155503644696) (lf 117108257235077) (lf 117108257235077)) (lf 59926672416811) (lf 1958095) (lf 1941681)) (node (node (lf 981886983952621714) (lf 12214460470) (lf 981886983952621714) (lf 981886983952621714)) (lf 12953460881) (lf 119311307448473) (lf 3293455))) (node (node (node (lf 11074117765) (lf 3490125) (lf 11074117765) (lf 11074117765)) (lf 11476967587) (lf 851282596235411612) (lf 15772459235)) (node (node (lf 10805715085) (lf 3359103) (lf 10805715085) (lf 10805715085)) (lf 6715398561535624495238) (lf 99135754527527676485861384) (lf 136904835899561)) (node (node (lf 3691241495) (lf 123155772080156) (lf 3691241495) (lf 3691241495)) (lf 8707709976289488486564) (lf 696403) (lf 1859795)) (node (node (lf 8117414157133615939732) (lf 16644522042) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12148170899) (lf 14832853203) (lf 3244315))) (node (node (node (lf 40133852209157) (lf 3539287) (lf 40133852209157) (lf 40133852209157)) (lf 29139809902597) (lf 175926222913568) (lf 13134550210374361710628)) (node (node (lf 10403111059) (lf 12214255623) (lf 10403111059) (lf 10403111059)) (lf 92919941079177) (lf 1695949) (lf 16040943787)) (node (node (lf 10330573011789929414664) (lf 125355600674856) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 11745452199) (lf 12544200348022960848916) (lf 3113052)) (node (node (lf 12819095707) (lf 14228676692) (lf 12819095707) (lf 12819095707)) (lf 99517749035156) (lf 6510321741) (lf 3522857))) (node (node (node (lf 7379454313395251101828) (lf 3359079) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 99517145063557) (lf 55530505183301) (lf 13208364209916567371814)) (node (node (lf 46732801155093) (lf 15436144742) (lf 46732801155093) (lf 46732801155093)) (lf 10994736881380318601250) (lf 14027432133) (lf 15906480301)) (node (node (lf 32437673631771) (lf 105565196386356) (lf 32437673631771) (lf 32437673631771)) (lf 11215908654132681342992) (lf 1540282755513368598) (lf 3252619)) (node (node (lf 35736342700049) (lf 14228774996) (lf 35736342700049) (lf 35736342700049)) (lf 1107989974220062870) (lf 1826911) (lf 3522869)))) (node (node (node (node (lf 1335443) (lf 3375433) (lf 1335443) (lf 1335443)) (lf 1335331) (lf 106115557187765) (lf 15101304993)) (node (node (lf 1433759) (lf 3539315) (lf 1433759) (lf 1433759)) (lf 56628540203047) (lf 1630279) (lf 128108608659657)) (node (node (lf 117110136348821) (lf 92369446043676) (lf 117110136348821) (lf 117110136348821)) (lf 11068532859376786292748) (lf 53331750363153) (lf 1071986469257216176)) (node (node (lf 51129237020685) (lf 125356540198966) (lf 51129237020685) (lf 51129237020685)) (lf 3959857203) (lf 136904298930329) (lf 3227925))) (node (node (node (lf 13221798021) (lf 3342673) (lf 13221798021) (lf 13221798021)) (lf 15235113123) (lf 106115691405471) (lf 15772442787)) (node (node (lf 11879587985) (lf 3473791) (lf 11879587985) (lf 11879587985)) (lf 26940786663461) (lf 119310502125705) (lf 15638012073)) (node (node (lf 100615985504407) (lf 94569274638376) (lf 100615985504407) (lf 100615985504407)) (lf 8707709976289488437388) (lf 679955) (lf 16712130791)) (node (node (lf 1302559) (lf 12885549120) (lf 1302559) (lf 1302559)) (lf 12550824099) (lf 14698569883) (lf 3522847))) (node (node (node (lf 40134926082057) (lf 3375457) (lf 40134926082057) (lf 40134926082057)) (lf 55528894341157) (lf 12953575585) (lf 125909316706469)) (node (node (lf 7748434236364146507923) (lf 12886007872) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 792726454291169416) (lf 1925327) (lf 1941613)) (node (node (lf 84122774184073) (lf 100067101294636) (lf 84122774184073) (lf 84122774184073)) (lf 16040452263) (lf 121510599237829) (lf 3129454)) (node (node (lf 8191210140627843104918) (lf 15435874371) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 170427993702438) (lf 6241820701) (lf 3326251))) (node (node (node (lf 42334217805837) (lf 3506535) (lf 42334217805837) (lf 42334217805837)) (lf 125906229502117) (lf 55531042086981) (lf 131407143526599)) (node (node (lf 46732801122309) (lf 92369177608216) (lf 46732801122309) (lf 46732801122309)) (lf 102815948431523) (lf 13758931085) (lf 7449960551)) (node (node (lf 10404369013426501148690) (lf 12080242740) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106114751783081) (lf 5973385241) (lf 3326211)) (node (node (lf 87046200935750735069642768) (lf 15302516836) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 172627285393434) (lf 6510338079) (lf 3473719)))) (node (node (node (node (lf 1089541) (lf 3490121) (lf 1089541) (lf 1089541)) (lf 6644080675) (lf 103916399665309) (lf 1859683)) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (lf 96218610196643) (lf 1035941177349128326) (lf 15638257833)) (node (node (lf 7822230220957683957892) (lf 102265050841116) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103915728511147) (lf 14027432137) (lf 203416228479026)) (node (node (lf 121506840682651) (lf 12482797626) (lf 121506840682651) (lf 121506840682651)) (lf 3691405347) (lf 1117012018828214424) (lf 3326231))) (node (node (node (lf 319495) (lf 3473749) (lf 319495) (lf 319495)) (lf 29139809902627) (lf 105015911309471) (lf 57731139264549)) (node (node (lf 1204243) (lf 10201653272) (lf 1204243) (lf 1204243)) (lf 57727649128487) (lf 8560262142083443769540) (lf 7315742819)) (node (node (lf 819742003734659206) (lf 105564391079976) (lf 819742003734659206) (lf 819742003734659206)) (lf 7449485359) (lf 981901281160872082) (lf 16712130793)) (node (node (lf 2080595991) (lf 125357211287616) (lf 2080595991) (lf 2080595991)) (lf 169328347856932) (lf 53332555817045) (lf 3211559))) (node (node (node (lf 110511187370117) (lf 3514795) (lf 110511187370117) (lf 110511187370117)) (lf 99517145063587) (lf 680003) (lf 1062977070778040484)) (node (node (lf 29139004465171) (lf 1695751) (lf 29139004465171) (lf 29139004465171)) (lf 1044931881915957384) (lf 1053962173398220994) (lf 7315693613)) (node (node (lf 119307280507017) (lf 109962706092076) (lf 119307280507017) (lf 119307280507017)) (lf 26941189365801) (lf 972894631594852500) (lf 2040033)) (node (node (lf 35736342749209) (lf 13422420040) (lf 35736342749209) (lf 35736342749209)) (lf 1396146124410372118) (lf 123709890977949) (lf 3359023))) (node (node (node (lf 95118293082253) (lf 3309933) (lf 95118293082253) (lf 95118293082253)) (lf 8412526040113757855906) (lf 97926681079912863791333380) (lf 8781695141208057757862)) (node (node (lf 117108257235091) (lf 102264782405656) (lf 117108257235091) (lf 117108257235091)) (lf 129204361715875) (lf 1695823) (lf 16040911023)) (node (node (lf 102814874558611) (lf 125356405981236) (lf 102814874558611) (lf 102814874558611)) (lf 97318390276241) (lf 53332287332425) (lf 3514795)) (node (node (lf 106113677910169) (lf 2031823) (lf 106113677910169) (lf 106113677910169)) (lf 105016045559979) (lf 778271) (lf 3391803)))) (node (node (node (node (lf 4630814725) (lf 3244363) (lf 4630814725) (lf 4630814725)) (lf 3422904355) (lf 106115557073053) (lf 7181492323)) (node (node (lf 3288604689) (lf 3441021) (lf 3288604689) (lf 3288604689)) (lf 127005338443943) (lf 57729796874311) (lf 16712016101)) (node (node (lf 30238650343447) (lf 109961632350236) (lf 30238650343447) (lf 30238650343447)) (lf 130303739125901) (lf 14027399313) (lf 2023603)) (node (node (lf 121508719763613) (lf 116560715481146) (lf 121508719763613) (lf 121508719763613)) (lf 92484965266054652776169490) (lf 6241869907) (lf 3473689))) (node (node (node (lf 1368199) (lf 3408215) (lf 1368199) (lf 1368199)) (lf 55528894275619) (lf 175926222913568) (lf 59930430971941)) (node (node (lf 1812127763) (lf 11275395112) (lf 1812127763) (lf 1812127763)) (lf 89464347790445215167578120) (lf 8560262142083443753096) (lf 7181459499)) (node (node (lf 48930482233367) (lf 11274936360) (lf 48930482233367) (lf 48930482233367)) (lf 11879702699) (lf 51132995510293) (lf 16846119099)) (node (node (lf 10805829787) (lf 13423370312) (lf 10805829787) (lf 10805829787)) (lf 169328347742228) (lf 6241869853) (lf 3326247))) (node (node (node (lf 110512261177481) (lf 3424613) (lf 110512261177481) (lf 110512261177481)) (lf 125906229436579) (lf 1728707) (lf 1892455)) (node (node (lf 29139004497941) (lf 15033171975) (lf 29139004497941) (lf 29139004497941)) (lf 32438613270563) (lf 7315497029) (lf 15906726061)) (node (node (lf 972861642219094152) (lf 126455380754476) (lf 972861642219094152) (lf 972861642219094152)) (lf 26941055115281) (lf 6375923735) (lf 3162371)) (node (node (lf 53328528777241) (lf 125357748158536) (lf 53328528777241) (lf 53328528777241)) (lf 855784546461073558) (lf 123709890863261) (lf 3391797))) (node (node (node (lf 918828891648401540) (lf 3309935) (lf 918828891648401540) (lf 918828891648401540)) (lf 8412526040113757855876) (lf 117111478853765) (lf 1908841)) (node (node (lf 86321931657349) (lf 109961363914776) (lf 86321931657349) (lf 86321931657349)) (lf 1053944579064430763) (lf 909391) (lf 1958097)) (node (node (lf 120407194820755) (lf 105565330604086) (lf 120407194820755) (lf 120407194820755)) (lf 11879686289) (lf 123709622493385) (lf 3162383)) (node (node (lf 123705863938201) (lf 16644735060) (lf 123705863938201) (lf 123705863938201)) (lf 102816351084699) (lf 1843297) (lf 3375425))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19125dcc4170785188630f8621142d2ede2e18542976b0e341db4bb3823e046c51148339066128c44e881097630a041f24b8f88d22e3a55dc7150a851f1655d87c4975f1d245d6cb2b0a852eae14c8a889753048c1e84ba7892219a25bfc37b06d6025256ac74310c32b5443047a38afa2dfa3cec8930f391de63bc87a28f031e040414ba58fbe052a5d1c10907892e8608783c4973f01ec19647758eea1f125cec2a107c128a63928719001e030c51483e5069a0f8a5cdc0c307891f0e44987c2973309a41e14b9784de0f225cac68b0cad2e4e1628447144b28943e1481f903e13125c8c1dd08850b6e16d83ec971f18643214b8d8b221cea5b8c0c716e12e2e07685c517092e2632387110a892e162bb8b84970f11a45574b8588d215225bfc1df16fd2e0e1328656970315ec5bfc04f02952df60fe81ac96f71c84354865696f3039c2a24b7782a60b3a5bac29907c1212e241865a9043212c3b5c4c50ed620825b9c07b065d2dc60e281868f43215c3d04b6f828a10fe21f8b6d944a1e725b5c38f149d29665a9826b14b12da61d083e494b30b5432b865909da009424441f983f229625b3c28b079d2d962f68b638b862d863a88b5f96021d1a5aec68305160af25adc28b0d0a0b02540c1eb15021d1241ec0e7077d09fe454883c84ef09dc003827e954b103c5524b5984d60b525abc0af01291e3600080f10ebe22543c64b558c4a11f4347865896a709ac243865896a31bd43158672969f03dc2aa4b4d825e0252453c8a711521f725a5c7e911312d261b88094968f1b743138654968b041c2ab4b4380ae11fc25d481b870e0dcc04a4345815e0d1404a47618ec2206c2624b41871e0eda59fc3d1079e0494147828d14451a7624b869d09292cf61c783bd167720e43a24b399126227a59bc6b50d76190a59ac5270ac52cce251809d09412cc6073857b07721c542a24b2f92f609245044b2d8e321cea595c89f106b224c41a420b8382082a58ecb1d012a2ca60b98437080d2c761758b1c964f0d3416b4b2588fa1952591c17715352c863148656963f20742624b1d886a101258dc5850e752c6613483c6962f0e841e2477b8ef61fd41f74b1585de102a56bc3a902e610dc56b47718f2e13143b88824959310b45644b138bda1d42576c4070816070c576436986d20252538c8eb13aa29c41e24b118ffe2c3e2f68b0d8ef6229c3a84b0b853a10d41ef415b8b0e040c0ad4b0988fa156a583c7270aa92c162f6874316071d44580ca7711312bfe2f6860a95fb0b5c11282d895f71ac457a4af9853a025257bca5f0a892bd6398873a95e70bbc1934af186f2099416c4aef87620ebc00a4aed86920252575c25905a92ba6312865495cf2a9c1df4ae584c22b8e1bc82d895c30a8416a4adf8dae1d1256ec5330aad2b6e516864695b31cbc24b46138e36195a105c61304152b5e1f18719080d1f4e18987d30e892b5644188a095a711f432c4ad185320eac1f24acf802a2b3622d845d09752b2e5108646959310bc04a483790c2220c41b4abf853a2afc2188ac78e3e0f9a562c29907560f7a561c3431583070c04a4abf88620f7a55ec36f053a0b5a55dc7750fc52ae6280850309791eb63bc87ac8fa7228444187d2956f0dbc04a485d913a217255ac2d905ae089413e4ab384ae0f0a558c3a50785214e298855489cf12f425d84e709191dce3b98852953b1c9c3148a9d0aad2abe29385448f4b225c3d247d1913a1f42556c0fd15352aae1d380f507892aa61bc838312a52a9e50988008f93225c3e44aa587460f0a4e3c9c700292a8e28e84bc954316442c68a04953f16442c389fe953b03dc00a4a9b8a66033a42fc89310bd2a662938546952f19843a747bb90fa1eea54aca7908812a4e1d383c4952317b42b14a8f8fd21f02546c6290cb12a2e04184c50f02225c40e4a8987c20f940e48132950f1c7c1e34a858e4e153432c4a838bba1552540ca31089128ae515844090ab215c42a46518e7219442ab4a7f8b121cea53ec6071137226c44e885094f70e9c07e83c494f31d3c531ca63114d21ae449886a8fe71de43f94a779152229a53ac86b112622b2539c3a107c529c61d383a5002929be2f6860694db22b43f6c8930fd929ae2b18a69915a299e449884094cb14c43964a6391521ffa3f3c7790fcd1f7e3ef889d0f3529863678744910b1c5c3a388851152226252fc7770fc9297607b85330aa9296e2e7874694b3081c04a4a57910a1c5a52ac10f0791294e03b832e8f13020c3b8878894a3172c3034a4f84820eda526c1fb149701dc05a4a49849e0eda523c22d0555290e34f8a42948b1b94137865694871b9432b4a41870a016c16b4a3f84920eda41cca15113d1dde3bb8838947b0e3c1dc4a3b8a4e150a113c32f0656089c1814a3983d628d251bca31088528d62218a338e8e28c64008a2f913a226a516c85b10cf22a44334a2b879e1ffc3f4c8a90fd128a600a82a901860f92513c005001e09e2318c22b0c6128964498802944700040418763112e1e023b3c0010ecb1d9c3b24a218fc6287e4418860943b0e341dc48058ef2201250dc89d1065286606883c8942f000426287651122207a50ac7730fc1284e44e87de840710641fc832a83eb080c0fa809494231a5c15082d689a7134c00a45ef824e17bc507c5630e2a0f42506c47d0aa5) (ReplayFast.packedGroup 6 0xa1c1e749d5883201dc19249d18e4615524e5c9c913d2237c51149c78832294a4e1c3a905de095414c82310e360f941f0812f086a025402d8377059d0dae215841106ea11441b58b7f025e270a1bac37508a1270e1d483df07c61c64399840505de0aa24dfc2ef1852004a4d5c38d11520ee450987ea93071cfc2d943f988220fe4226832a92d7189c396495587620ebc268451588f214542ed84f4927705ec39f8bea923b0e441c9876691fb13c42768558912b1cfc44a840691cf05cc21b840291bb014c05a48c188220dac1bd88c091ab187442c48d187622a6a0bec3b10a6604ac0be80ce91832b2404a81730805225e2d5873f112e22fe1d7840a91771c8c2ab48b78e561562454c38d07a122761c683ce912f1cfc26888950762102a33bc6770e3619ea44ac18109a11ed639583af08b6156203ec02900f9094e3af87670f6a207c36a825291270cac19286df0dca004c004827a912326c4179800913620bbc179801110e5223e20c8aee911b002c514488b88322b3200ac8e10029221e45b8886910723ac441487d919221f2439c8cf10e521b6462886c911323744e3485791ce215a426c8bb1099211645f8844904f2304413482391aa208a34ec5030d39135e46c84d688bb010422e46f98a061be2318c03f0c61125e2818496892b140c24a47fd91b21ff2249c4fb08aa124a26bc8d109ad004e00984d68013002426b40118022135a00ac9cb0029221e47e80149107275400a487d93060052439c9ab002921b64b5801490af274400a484d923a0052422c93b0029209e4aa8014904726fc00a47fd93860052268c4d10029117622e801488bf117c00a445b88b60052230c46100291dbe3fe876e8f9f1ff43e747bf8ffa1efa3d5c7fd0f551e5e3fe8796898b21342624083909a020a000c84d00011da643e8768902f224443947b991221ee23c9c8910f251e3e448878e901b2244406439f912e0e7a403c897163d1d8e44b87628eff22543bf41bd900e06f23e3c8070f8d1f5640387d48f0f224c3c348139126204a3c1c89d0f051fde44e87f689cb215c27240a390ae028a40ac85710891f6e42b88168447220c11147d7910621b23d9c88310290cf6454833c8e2f222c38b47af911a1c5a3c5c88f0e2d1e1e44487168f07221c38b44e5904e1392262c82309890e7e3ed839e867b1f5c19e42238f66088a0dec7af0379028e3c580a281071e1c041477f8efe020a3b6c783010500063b680008ed31da4000476f8ede000224dc57109352bbe2688aee945300445144b1d806a2eca52cc00914b12b361d48b1c903b13fc40e462188b2188254ec4611539139e56684e697e715bc61a4beb88562fca5f1c6af17c52d0e2c38b428d3b117434e4b0b87522c2a105c0b104152bc61ca83d095b31a8c5784295806e0a52148c037052104a601a8128852700dc149447788a611da379c4ff0de511d62298474892700e4249451189f21442289c4f90a2529ce2838bea948f1cc453943458a0e0d1237cc45d15b1122622d848880cf00ec03340638076018a032c03b00c9148e2808522826700f40994137807a04da09ac03d026918c61a38a46855300fc15442a7807e0a9a155c03f055514de22f85368917116c24545fd88c218c2282c5050bf917ee28285fa8bf314142fc449788ba125a24ac45d09291b1e28386f886970d2c3634c358a4e048c2b144098812020a3c2c5cf0f0930ce1c98391048e1d9a3b1c763000130c63fb889d115530be1788326985b2294615c3ef0ff7201c3fd4ac387de1f743fac8a90fe902be0578ac294af26dc124893690b322a452b436d86fe0db404a46238002188c3b787fd10b130a639e8404984f04ac29a80ce94970174525476582da00043b287a6903b1314379881d112e21e2612c58d0a3a1852611c3f90649308655d83b889e713c4279832a983f20e41df4bad975a1d1a60ec0170ecd306e030816298331c9c39186cc982b0ea420c8c14982f0ea460ac73d05e61012609c6e50cb930462fb85f315151ec63d880828937181424d85608f631dfc44a87b096731b94132865c8f0b03b459c440990fa1e12201c4090e4a100a607c37d0402292a606c38d16cd2bbe2d58c0d034601e45774c0d8b5216ac2034c0b8bda2682525c51f1495302603b81a2980f0e3459c448d88b612323e2c7c5057930165ae87c50775300e388853d0c8d300628385030cf52be61f183e1025e2be25fcc48f17f12ffe0968158822f00ac08b4bfd8dda1d3a5fdc433086202525fcc463096d2fde01f80410cf52fd61c68a4e956f0e0455b4bf38752104c2034bf18a4e15925f7c6250ce52fb6350865496b301645ac4b3987721f863f08b390e8d2fae31286270df11b1e36382fc97d30954177832497cf0bbc1184be582ee069a5f1c38500be0b5a5f0c38f077917a629685e90ac12f7e03b81fb03591d7e44a875f0001202e448880a97bb048c0a34bdb80c20b5a5ecc1190ac92106250856104fe203a3b9c6070ee621022d3c1a70346169c27985e297af172c3a34825904a13123efc3b90fbe05025eac3a3082a0f225e9c6ab0e7510fe21f814897a3052c3ef83b8979f0e341e94bcd8bba15fc2ad4bcb8a1e1292560c3e507c60d345604bc9976e2cac3a34bc78aae2f1639583c897870f1c5e0c72b0aad2efe20e83ca977b1c4c3a48bbb90c2)) (q (ReplayFast.packedGroup 6 0x203a6cfc101078936760838557004a057a6cdc47f168936660918d978ae62ea438a85629b2b1c4432447a381be1e8a646c249191935be6b789a085631a0430c82b09b272a9c1dc4d91871a28fa6abc1eb03ca23dc48b85891aad150e50d85428f6707ac22342b1907e210c42e87b30fae191c25182b10cd1363e332886b115a328a6c6c5c51b17149c2a185611b13286c41f4d878d26269241bc8370a8132660738c989b0b21643ee4d83890e00ac32e4d818c52097c5694d7f874a2eaa6bec1df028935ee32b865d0e36154439d4d79902a21ba6bbcb6918f6291a6bac25d04e2134a6b9ca25058535a61e38bc3074e0e946b44d718c4a19e26b7cc0b0ae2351e2488d469adb1cac2aa4d6b8b0e155a6b4c48708b5359e0ed84429acb1ac439d4a5f94be0ee26b1c51709e92d261a38b489ac309441dd4bf3876205dc20347f197521fc45f94b49845a0bf21c2c3851691357e13083a3082a0f0a598ca1314362cc264cc24919321c4c3888af7077532661248c989abb147425f4d5b8b061cac6acc5dd1aaf040c2aa4d558fae1fba6a9c04501ba052a5a6cbfb07c20f8c1528b4c9aa314b42978a168beb15942b3852f0ece17d26a7c2fb046135361d583ad08b517d640f85f50ed9352e090811d144535261cb83990ec5351e3428d470e261c445b387f10ac1351e145866910e221bc3f9881516ce1c542b04d3f88fa1964658c7270aad300e1d08421078a31dc12d8d0e943f351436b88a1943e22843a2448f84fe29dc2b0848f0e992e161d081490296046406883e51a520a0411982ba8aef15dc2e18747113e217c41a889908d21a1c5c28d3f1a66150436a86d10e2a14ac60188251962092c3b7454981c2173c2a48a5a9a8b1b5c6444d43883a0f126a0c72f0cf219cc1a7c34f054d34fe23486871a7b190c38885409a7718a45224d3987de02fc69bc3ed07de1ae40b687ab104934d607081dd170134ce29485bd1a6334743a34d2f8d4a162c57a47f1902a1fc2691c56f0b861d0c44c889f114609fc41a88551a4534b61e283cb074e0e941378273104d2abe2b78aae9a57108407c83c89a530e841e34c7d884231f2693c3a7074a220a692c56f1475348e2e185270bda2edc2b1813b0c0d3486409889e98fb0e8463b83c50056096c63e4a398b8628e22a4c89f106a152268fc4ef0359347644f88350a8133c64f48cf09a370d745404d198c4a2912529c37b14a5345e29585449a2b179c3a84d13836e05b20d8c1b1088534463e488790de5343e08580f9111134361cd861d0f05342e1ce852b0f05342619d8337057906c60d883ee9a0f0cdc40e4295852a0b02682c395023e0f42681c7110cd1340640f861d0ecd33fe03c81ac99fb1f243c04cfb8d2a33e6399862d054619d2674cce908a12e2642e8a1b08e6092c5c44cf7874a221a67ac3a7110d33ce35a8a8a99af335c1f643678fb20d9a43bc6db098a21da678c8df13922a2a677c36303ce1122676c92708422572410c8210ba533ae0db83ee999f249c07c810b0029331e30e8cce828f051c6638a8a99d3294c5fd4ce782da0fba61cc3cf18720f42672c1e70ed9338e314865a99c312642444cdf808a092c16244dd89ba209266ec2c504220b0a66dc6bd05c5336603d84f499af0e743b34cd583d6110a669c11907c5334648e881e999f08e43224ccd8092079c0a54ccb83ca110a664c3370e9d00ce01a80330291235622f84610e5911de41287610ede20241cd88d508ed13e627c84fd0c1513762a184dd0a89331e22b84530a8933160eb844299870d6c2204cc183ae06ec0a24cbf8a5216742a14cbd81ce28f265dc1bb0ea132e60da8750996f13fc27e874c996b115c22c8858996717c43a84cb1847218746018858995f1bb433a4cad915e1f5c3324cab84da0f2a654c0e71921329e0f58b1314c6110a34cc58b0d312e6e1d083e107ca2a242258b9a994b20042204ca38bda1d32650c11907c92fb623d8bec993f2c446214c9d82ca179c2d94c9b8086052a64cc64710ca218c3f3877707761c545bc4c97860e0fb262fc9b118bd325655384409923324451e4c41801231020a3c0350066051a649c11d0ecd32465538442891f123c3768672991f0abc2244c8d8c321a0c3224c8b90ba2042630c97118c132261228644990f0e8416282c304660a041e383e501a204640a34c8587c20f940e48c83818604ca640c1eb03ba249a63fc98900260024008887c98fb03e44394c7b869a0aa263cc6250d1a195a63bc3a1078531d60778a1698e71d34534856098e311a4323480d8b6e170441246998d321cea249c76d101a124a637c28b18db18643344c6b838e07342d94c6581ce319261ec009187931a604184090f9a1ea4171816d07e9319e3f58ba898cb048c4d54c638a56150a630c013002200244364c5f80260044004887298bb0e545d48c5b8fda31664568b1298af29b43a74c55821603e44414c53988620045098a4e98a3039c1dc4c4f8d7a3136041887f0de5312e1d28c4984b60f0a623c3a701f20f12622c6bd00021f341714a1984662862621c35d088131060098011109930fe170881c98730a1c61c4c3d802600444414c3b85ba288a61cc283163930de0a387990fd22bc261ac56b120d2ece3468625163f196432b84ed09112bbe16f83ec959b2db40a540a380d6143c0514a29872a) (ReplayFast.packedGroup 6 0x17cc3a84d25804a123264cc5cf1a4931061d5845c980315ec3438c9897ef0014007827a97370b4405582d4895f2e6c34d873b17ee0a843378679008212bc600466f85421a6c3378c4118031c0416b4bf785421a6c33d867517ee1254394859115112e6e15083ad07c20f9409681c90232002c5cd869b0e7615a460087570eb20e1450880431c2e388c48389b512ea0b441198dd09c47388c71089669c4b17b470e4e239c3623e4710c5ed1c3f079470ec5cb132d386e0ef80df0287050c3cd8e19945e2f5a70bc8ed124e329c48c4c4180760a8434d8c010cf619e439087290c5a0f941f088d503920d44029809497372e6c15083a107ca00f434d873b15122e340ab849515c219e413382570e4223525cdc2a107420f841f281c9007a1a6c39d8c01025a2e6c62082d7095e19ec70b8d86895f12bc24a4e178d360a841d083e5007a300409683e1018634a41308c4105ae09a40e4873b0ad210d404a805f092a19ec37687571c2e1d3c45588b1145e215470c8adf0e8e172c4ae4e19921228040ef85ed14a1385e4948911124e2b7c5808ca298830e8415083e107ca07241c2492392463102563c72f0d361cea1efcac707bd363e24885710bda363c70ac71118e52b0e1c78ac3076d384e153873305512d5e0df8b569c23013c2be814a9c1f0d241a682309563097c55840c58a6a03142d94e0d8dbe30ba680c42114a90eee124839301a60eea1f3c61b1a010dbe1c0836f17f6025409783e69b8f2eec56f4b4d8b7e1d1a06bc3bf076e035c07483910e8e1d9c3a285bf0ba2371a404c73316991d7e3af880908e9382e0b181c102bd382615082d702c6057c0e083849c0f15542a980d108c62b2c1df4667866e0cd43334e0581ae0ee2701c3b70e26191a700c23f0ecd37fe124864a9a331a2c68c4b8384022e0a6fec38305a137ee37a862b0ce9269e30189a69bf30de45b94b8383e6025204ec6250dca2e0a04dc09d0136182a681cd030ac12aee3f48a1b15760f426fbcb010e9d37d611d8dc89be71b4c3a24df18b8615e46104def945e37b62e1874693570e340918ba913561fac3f680df145e22b43a287470ea21d3c2ce84e30d6a20826e7c5f70ea1365e1438283144535561dc8dcf0e8d302e342897d824615d4248897d0aca1c5438883d31aaa19a24bec84710861fcc3eb83d30e2619a2465ca6712a1180e3ab86028d331cbc34c46038c0625f446581231342302c58988b311621fcc40a8d969bd707ac58981490ef222ca6edc7150ac936ce3a78a6d07a93696091849117e12a3e0878a8285870b0c54783d4978b03540728762933316f45454935821e2f1454148cb9196266435588f70eae24d26abc28b071a227415787eb114a22cc50987450e8e1d3c3a88d91149e315e27186ef0b3a21da157c38d100a1f9c3f982af0881269633c867305021bb462b889c926b268449a8b65133d24d62ff85890e761c746d98c0b16c1232e47b89a5126a36944654c8b8c86322c2504b5f8bd2376c3a348cb91961d644ca84430d5a1cec38e875713422c4c5af85b50b86355c4cf4de98d4e1cea6f3c6250c520aaa6d2c7ff14ee36926f2c71d0aad378e2dc87469bc31d1c3a284e30b72207a157c3cf055e0eda6b7c38d1ade0f3c15783b70c031f7450a8a77113e18026b7c7eb0fda28bc45686018e8e18043a849a591ee35bc4d2872f1b5e232e2c78589133e15a44654ddf8e5e1a3439d4ddd86c607b42244d6f8c0625f43ab8d6e9bb728bc41f4dd981a2375e1198d289bab227c41a8d249ba71bb46514dd181be07745d2cba5077d373e06885b50aa937361df83b71b97038c48e4dc98f021db43b1891d01a60ee2610c0e70e8e229444f87e7106a30826e3c6d1103d371648e8858993311a464c4dc3913e1d1253ac2491142192a301c60314e9350e1d08d429b83200c2214dbf961a1ffa6dec8b30ea136ee0f58dba98671ac458d4bc9877e30cc1dc4bb78a4e170c5e44a7d8a4e039c5db499794fa1d1a301c9970c0623dc0f585ff1b7622cc60587509b7720142214db98fce0eda6dbc44316da052244dc89b0e8d36d6010802b05a90c0e36183029b63077c5284da58ea21d5c605467b8d3619ea6c3c351087129d63ab89a090a31b443a245438a8621424d1c89b0e95266e58087448c071d5c301466b94ea19aa4cbc7591329180e3018589133e16444cc8da51195245e05c81289197149c4d085c318161d1c44c889f114609fc41a849b90aa126c2a046038e621cec6c387310e7619fc4d08da51196265c4cd87590d561ab434f89951816266449a89a3092215dc30c899f1b6219a430185b50b9636cc48b8525020615842ad84630561180e24887471132228c13f88550ace180c3024db38b6a172c2aa8103122d36c64358c589b4b1cc42b4875713421cec3558da49b5f1a4c39d4dad821209bc6b44dab8b6a1d1a4b2cda90ea1254645687508c070464145897d0502269c3988b6907ca259439486030466090412489511486268a301c73116d20f944b2838b076e2854401889f0886180c3a34da994d2159a546c69f151928de51b87449b4f0de41684d799af2159a6c9c619143d20c63c588590fce20c444c83bd0a8e19043a44a6b8e42195a3becd9319a91d4e1f2811914d61d4a038c77f0efa01c26d2c57113312ec61c58bb09b47149c2b04da190ce))) (q (q (ReplayFast.packedGroup 6 0x3c6c0068e0f015e3c740e3836c9e3b0bbc0068007162a10640d488bf0bc2004a78ac6e11e293c6e70783af1e2e0bbc0068007162a10644eac9d51125383e177800d000e2c5420c83af00f601dc0098ac90c5e22fc39e81c7111610ec707835106461b324eac2ef001a001c58a8419075e09545f489d500f6004c31788bf1c1e071c04a489386561b9c4494f19928a24f4499894911de17b4248812312c93c5e12d8d009e2b1ba40094f1396262632788c36d06553c3e6618ee69e1b164424a4bcb88822a9c6c8404d809a2f2a785c1a70356029c03f4f0987460f12074c0e912392c5620c817b0e7e255458a4f078b0a28325c4c0e51711318e06a8c629e0b10b42014f038d423b4a780c26f1a013bfe48e8de09dfb093448e4e51942a394277dcb3b077d3be636b82450fa53bde03c832e9deb020c43f42f98e7a10b417c84048ef705943bd4ef384661b7c1934eef8dae093c77748bf8e7a22fa778c6dd0cad31fe2f085d918fd3bbe5f088390e913bb63ac899298531cfc0bd84068d871b0c6144eeb9b7e3352774c7e71b993b9e42887450e8e1b542dc8a8a94f329e42214ee58b9607942f68571132d3b8e2e785270ada2eb2770ce8d07c208c41a484389dbf235426984d10e81398e0808e629dbb1aac58d47b1848e08dc3b341ef8f6207ba4a8c61905161a0c334886b12a12f9e1d7862d04aa2f9a73fc5551cfe39ea50cc83b10ca151450c8646995f0a046574edb82f606aa76cc2f30dbe1bd43664ed78e7a1b0c2064ed582f6260a769c7270ca93b4665886549d9f2c9423e858719613b3602d81589b3f1c7c6cf4d51801a35424e1c00d138506060058180895f1ccc2574d4f8c5e353a765c5030a0e19da748c7471d132c3c44c447788a611da5c2c7311709382634b8e089c8b114c7484e338aea3a226cbc0371b2d352e01a8d4a982313f46084d7f801638ca5dbc56b176d0276345809c8ebf114c3af4d51801e35fa5acc4571aa1028e0f180a2937f0ebc4df4ac19cf22b0252ccb5914b137e61cd8eca975700345d54da58ada3692692c6e71bf11ed61d887b4911b00144464c2f8dc230ba0c0c73f03012e3e3408b8e9573349455c40598d5201625cac625172919ee397867a9a9f0ebc6a74d2b874e34aa5f6c6e317d9294e20f8a52862b160c18a4d0f8eae391261ec10f1a1d1a764fb8c3c82fb03dc0be407d89de01f2020c0410d391be602086f8892f010424b4c2f84ba30ba765c2df07e9188e35b86229d9316346ae4ec7845a0aa2762cba90fe61e2a761c11903a20572431c56d0922149c30c868108d2191c42d886304fe1f6c3bb85650946151408c804301a2057a760c1051d7f099c1e34ebd8b120014398871d020e3aee02a8d9d1c1604da75cc86718d93ade0ae80a900cd3ad638d86a515a53ace179840a9c9f02b40314d7d88fa155a105c06102c612f4105815e9ab3048c2b98d7c98170a2c60548958d9e1d2a18ec5d50bb6004a18cc46d04a2191a18ac71d1ab102d630c86810c8901d603a8005005e008c18c8315063a101c05a84f5032e060a0c0c1810762003c00284d5112a393c2054ce9883e33a2758c3ad11053abe5058ead85421ccc6b84eab821a220a754c42b07520f82753ce7305a209544414b598d522d626b8c6911ae12a2673c8a88892b010424a4b9b9736019416a438187520a7421a83e080a70e0402982d89d4b1bec3394c6d8d0231b25d5c00f17553a8e15086770e020b42750c1eb1c993a7e13f85609d3b071c21c4c718d0218646384e9b8a1e182a74cc41902ee06aa74bc02f116d2e9e3408619174d3a564288de09d27143c2534e9188ce11b450b4e8f91961582746c3e503920f82745c81510c53a2624881231af2199269ec749113e20d442f8d3c9d0f093c1de4e858a663a0c39583c69d07095c133845e9d0328bc3a348d182ee2342738cb53090e39c43138e7f8bc217640044e7d8aae155423185b515aa190a73dc5570aaa13ac2454e79807a00fc1f24e77874e03e41e34e7584660f1a739c2d100460b5a5d5c3ab17552dd61d58b749ce32d4c08687270ab139be29980c30ab139b615083e49cd7123c4dc4a7d871e29f20e2c0c7038929f607385c314f939a610c82909ccf1bc43a7405980b2399613582d88a8707942e2854299eb0f2c1e2825704ce33d2721c92513f2077c7214e5d988e397400a8ab3874a2aca72ec10b1cb9398e20b83c4975f03845d74e6181c2173c5d64e5f88c62aba72ec2670795391e2b58e471a5138e671c88aa9cb7104c5c184509cb31d644dc4a7d8fc20ef22bcc5790bda29f46c48b349caf1b4436a88249cab1d644394e538aaa154c07e845a9ca3227c56f4baf8b9e2eba727c34905f939362f689969c97149c07085cf0dae2eba724c5ed1c75181e4848adf11e114f63a1889f10be192429e88848a87150c3034e4781a22eda722c7591369390e4fc8e25124939066678d289c7f17144cb4e358246316c71a4e33875a2fec7194e3d88420f2a719ce33012938ee2e581df132d38e65178ade9c6f1d5c4da4e35872a0f5a61acc350ade15cc4fc4c35986a2412692c4c70a02140c69284b69c6704c41f14e318eae241a717c6b100c20b62716c05f05b1084e0f683ed04260ccc51141c5838a04ca715c39516ce38a65a587469c4f0a8c1f24e2382ba00840b04e1794ee) (ReplayFast.packedGroup 6 0x2d5a1b7c08906dd35fe0448d7e9b8702247384d73811238225c1c089170520260448808870b02241c2400981120022008c08900212dfe0448b7e938702244e148c181122302009c08900250dae044836a97f702245fd40af811202ba57cc08915f10db6044836c95830224560481b8112206a0fcc08903f12bb60448aec911702244454ac981122b2204ac089012907d604481f4989318943728b2489e701ec19284f3005606b2602c10d090a156a5dfc4630ab52e3636a882095731cf439f869c805b154c0168554816702b405982d695031f841db4a238c561cf476c49f78d9e370a4f9c7470b6a3c1a4f7c2b5029127ae1d483e493cf1ab450549d98d361cbc53f446588ca15024e0c23f1b9126c613384f6933b053c16749898cfa19fc30b8e750c8925c6248856092b32cc445549418422288a491c10b00f206aa481c4210bf9235e2c68066911b136c54547b3838a0f7a39bc1fd08a103a607483be8bfb040458b45378212162453f8d690ca2141e12f82730a0714cc22f450187462e8227bc1050795133e3d987ff0fd209fc6cc44cd82022efa116c22d054d131e06987b0812717cc2b0408993ee383c04489ef13ee3014280850701261ab4387835506f222fc4ac438988d2149c2f6849105621582049c94113ee30142808507012626243ab89eb098e27cc1c487370e1e2c4c1aa888d1165131e4fb86930a050e264fb838913b21aac58d8b8d13ce28e44814389811227bc2f6849112a1024e4a089f70e62024c4b889f70eae27ac1c489d90d562c6c6fe438993ee1d5c4f5808913de09244e088d709ee1a1c2bb89e70bda15c465389030b121cec34989f30c3212446c786f1098e0e244cb44c78bda270446b84f7099a133c26381d103da07940ed89231dce040c44c815d04fe04642b343898bda16d470385251d1d024e4fb8731128202244f78c051382235c27b85010a0e0e244ec868701261a4c765870f05020d543ab89eb0aee279c53f8903009e35cc3d9438993ee1cc404486ab0eae2c6c55c8b8d13d6279c2b489030b863a82049c08913de25044f986830c32287c4ac89f70e62250404489ef1382235c27b84cd099e131c3ab89eb0aee279c2fe84211dca248a048c6ef10ed02260448c050a02141c4fb869f0e1e024c3ac8def07120c144a089b10eae27ac1aa8c4913e618cc4e084f7012225c46ab89890e621cec2b48b6513ce2c6c2c489d9120617b434281eb1502363c4cb84e30d6a16e443b409181123014280850713ee1a7c38780930eb237bc1c489410eae27ac62489f3099a024426784c7148a09bc390872907861054210899d0872248c29b85cb1c5626226f7c9f70a0e1404602869f0eb226c43ab89eb0e1e0d542638f3912e209a479b865712061ca43d983c7100235ec6f789e69e7327dc34f875913621d5c4f58b6513ce3ce42f6873b0b123bac4814f3993ee141c2808c050d3e1d644d8870f06aa1cc43098989046611045538bb49e6f09a432b865d0c261ca45c68a7f078e04142444f35825a0f92799c241077d3cc61d18e629e5f09bc5ea4f2d85160f5277bc2631ded3cae13083ca9e3b0e541e74d43821e350a707c759136137f65b289e691b30d74518488d900a110229bc731189213340498af507420f84154800f0c52089432c872d078e154429b45038a06024c283872f0ce63b2c31682a68ffb092416045fd91b2133c63b83a10ffa17f4136825b14f6117c39647fd8e4a31dc136825b078a22343fe4ca586c22a2a624c5030a0e1cbc5f74c058d9e27dc3ab89eb1d121d125f4c6a304d237f258ac70705a128c62208a310e8928861248c8d14422d024dfcb1b0929239e7468381012922fe2208a3115bd0ff61fe8369117e1b9c70743fd88320ebc6248369045625ea1b4c419001a0bbc4df88bf06d2239c6024369917e106400682ef137e0da44608b1486d322fc20c800d05de26fc6528f1d015e0ff412a8369065a05cc5f443fd801a329420c89bf05de22fc1fe8f1d015e0d5449b893306da1b9c0b9832d0346096c068893108823ca65538a1c9e3b0bbc58a4ca5917e106400682ef137e100c0b98c0586da2c521fec2ef0832003460283fd1e52100a602c8bf08320bbc4df8b158dce0caa1fec8bf08320bbc4df83fd0dce0cb21fec00d015e0d5420c8007162a0bbc4df8f1d0466096c4ea83fd0352068c2da80d1194a259c4db89b912fe0e346024ca59d023292794c17306d93c4660589ac917f10640068007162a0bbc4df8013117e05cc788800d000e2c5436f8012914322846464f218fd20f52707c72f137e0bbc20c832d044a383a115cf2106ee0ecc4df82ef001a001c58a841913aa224c38c873d06aa0db400981730dce100c19680af046608940d1822b01a226ec64acc95077d28ae1aa8281145514fe29f87469e4f0a8c1f04f2591561d3a791c4f30bc53c8620c800d000e2c5417788c106ee26fc192825b1125383e20c82ef137e0cac115c22b0d261c0433a4be989e206a25f3c0e7121926fe0068007162a106403d8e0f137d0dde14d8be686d300345f4837706d13c7e2ee86149e3b097478a832c8157071c0578343012a02ac0b149d5875e0bbc20c84050816071c707800d000e2c541b689d49e370ebc78b82ef001a001c58a84191e3626fc201807b02e60db45f4889290970974374884a9e37)) (q (ReplayFast.packedGroup 6 0x28141d087331a3e27fc5d08e63078e12542108961162622ac5178adf14121894345825f04e619e444182a5025a2a6c74e83e29a3f14e42c947d38202398c1e384390046347a05dc5891eb202ec34985891e1a164439985690fa627744fc89270a4e173c3a3889f106a1504231846914021894752cea515d12cd6710892494d317b45898a6916693d662c48f0d0b220e843998569031217f4080841708423e5469482330d263d847ac82790046056408c8f8d128a27744fc8ced14021a1c23486d715be192e430864a9f1b17b458988ab116228bc40a8b3512b62b7c4fd4f598e663d8469483a11cf2189413986731dbe04b452381591b0e347e042806680d301a403988eb1376347c2c38e27892a0a8439986970cf21ca41f28e8d02ae3d9268fc073140a15a4713892d0bda347a713c07311d6164c0308f65025e07c4713815880e70a843998f0d0d363d62034c56900d216240398f8d12ea259c4b989131f4717b471fc1e51c7d3e86587884e9f1b01cc2c480bb0b1216443e989dd13f2380e49380ed1dc51f4e2c485690bda1c065b284899c3e2492115c5ed0fa501ce2c48f0d0b2215a424480bb00e63e6c4ba40bb9f3226d2039c7330cbe01cc4e4894513ba27e43498f610176257420c8603071e08ac50082490d0e11a47018f3884571a4c31286e50ce631e437682330e9e229c1db40739f2e2d944f289c50456256c20c8603071e2c4c45980731155122678685910e663e344ba894513ba26d43498f61017625742448729075a0ea433980150dea1c0437d86f700f2089a244c7331e1a1a4c7b0858913f216444ee89c90cbe15a47ca848914020924343846914ea380e69986d10daa380c3a78f9f903a330c5128d089c0722cc45587e710ba380a244c6930dca31e45748271002a03cc24440bb8d2625144ba830507d2280431280ba9f3b2a9c5a04f8d8b123e347cdcb6512e53e362c48f8d1f332d944d9449b8a4e22ac4588a1b102a126a7c6c5891f1a3e5e5b289429f1b162478685911f1a180c1c78b1316ca22cc45589e5138a08ac039c7e70ff628bc0394f9582aa3e0a7c9cdbf18853e362c48f0d0b222d94115895b07fa3e445888f8c9f2303cc07f88889f1b0ff42c48b650e66169c44480791626110c45581d11dff28bc6d581ac8b4f0ea40968177019e3e0c2d3422b93b61ccc18283e913f618943468f61017719cc37d8c7915d200bc13a40698ad228144dd894b0bda01a47c6897b13a627d40c48f8f0b0e125411589a7071e2c4c45988ab100a1f9c3fd8a2f03620fbc51e87470e8a02ec2dc85c71a6d08ae08188e913a627d420c8b23045625844418017188620045098a2f149e37cc77f4f8f96ca27fa034ca050bda26ec2b480691f1b387c4964ed59622332a68fc97b13fe1f4e293854280d301a40a88e2680d325ec4dd894b00d22812315c5311da9152e0bb81a280d3274c4fa8b65153e27fc4f1849500d2269c1c78b13116622ac40287e70ff628bc6218073876e0fb43a3874504921ae42dc85c710ed01a6591822b11060ea4399807302aa055c68f806912c201e4315406986ba09041f48a090c4a01a439680270a9606b21f4c2410d0e3e22034c625090e196c01886cf00d21f4a039c3a911d61ccc7c18d1f07d201cc315c1ad0a9617842ec872d0c561a72115c7330c5a0a8c115867d12c21bb47c5c35d15292c8e1d4812d16453e2650f86d70e263ce268fc7230e7a1cfc34e85e11a3e1562713c73301e603fc7588e269f0f03b43c2871517593e161208b4116532a9c62143e987d22ca404a43e98e660a9421a83e89c4f389c4414f8383f62b0269cc25704ce220a675cceb1a713e061e382671cf53dfe3498af498c317642f08c609eef2acc1e28f7707853d863168f609e6f003c79b4f7d81fa044446a454381da150a7bdc0bb04253de6056870e9ae3292c44540af854202bc6b88c4107c92d162438b4486df0a841b74f778056220a5ddcbbb0e893c9e7588f2711051226244807b09d606b27bac48704e2196a0fbc20503ee02527b9c9610dce3dc636f869c9edf1b8c36e869c9edb09ac12c88829ed7121c4394f698bb23d0a7b3c0ff01e6220a7b2c3851421388e47583e507be388c7584a4b86fe07ec5254f638bb61a727b0c2a30cf12bae14c8aea9ebf15ac2b889da9ebb01440b1421383b6084a7adc05d012902be02a82a107be0f947a68db5015e0562711c0551c46057c057802b059d3d6633c86770e520f94096866e9eaf16d42e58555020624b27aac8511a0d3d4e0fd888a9ea319f402086749e9f08fc3b74eab81f63aaa7a6c729054219e47398c409e970a7404a4f499e8619627a3c5e10bb20042053c1a703560704053820c98830eb46204f458022002400980149e87121c24184d71e830044009845a9e7f120c374865c9e7b2fb434e4f3b8bb2178434e4c058bc2301279ccb3b076d3cde1518a889e3711fc2ad4f15821a1562758c3ab1d613c1e01e803f07bd3b660bc85b29d9708941534ea18b6a156a73fc6b910ed39d65178d549ce315d44f04e5b8d9e195a6fac47d1da63c1a473c24d1be9022604488e687fb02241fe436981120da2115c0890455383e0448e7e956f022455b4e0981123c52449c089112502ae04480aa93ab02244ea431d81120c72674c08919d137f60448f1a9bdf022472d4b578112) (ReplayFast.packedGroup 6 0xe144218afd05ae0b643eb8889050209ac5d389fa86870e1416b42138b9216242c880690ad2084c4dc89ad1f7e26ca115c0ed1b1908860ac88371f0607c41a183d8842717242c480bb00d215a410985b7045616dc39883ad07c60f9400585890b2215a42e08221053a0f3409c805b012a2d9421b89db13ca236c4e289250b76180a2e0c96d12e6244c2f687728b6f1cc41d683e307ca0a7405b800b000a16242c88569079a04e441b87b7012a05640d7843702e20b1c1658603019e1c9c2928b1f0b6e25e44e789f113fa27841c78a690bda2c4c09488b31156126c3cb87fb0f06203435f83ec8b6f162430185910b6e0e3c7cd45b78ad217b458988ab11621e0c40a86190ac212444ef4213817617243988ad10b1215a410985b700aa1702115c97913fa08ac4954221844205622e0c159042608842e445b790da2224115884c844316242b485ed03a22d9470e8924842702ec2e4873115a21624034856915ae180c585897911ca273c4f889fd10ae0e3c2938a690bda2c4c00b8213116622ac2e085b70ff61e0c1f783ed0d7e088405f8a169617172405d873115a216242c885691616015444488231f7f2c4c24888b1102a267a585c0bb0b921cc441b81591f2a07c41ec873906852b5e41b83a916162b5c21b8e79012917262e48a049f7b095c13380149f7703d408280149f0b110c220809f06b207ba4b2c0ff1f091ede41b89648ec71d8c3db82909f0f006c3c64f8581e600527acc25704ce21ca7a5c25704ce222271cce63078d316671c8b128b9317244dd496583e202522e4c0690ad22d945058a9f13c612442f685c90f2304644b245e98ace299c62c45c993fe17b40348a0b153e278c24888eb13a627d405d85691c3e24b458988b3115622c43fd8a2f102a1d143a385670bd2158427187150b9233ac4d345c9820620dc5858b2315ae10dc04a45bb83ca17b42488b13071e265c45988b1115e17242dd88050ff6205442a87d7088a0fbc2b385611d36059c05f871102521e443ca880708121bbc336c3350cd91dc6377877095af0ea441b8ac51e0e0f7c1ec83e303e205cc56b871902b2103420c805509a62d2241bc05b03f605621eccf071e960f7a1a1c3a907b210e41a182d689130a64441421390ae01540ac81d1132d02ee10980bb09123e1c2c8858913ba27e441b8d2901a204046bbcee3124d20de24480bb1f0e3e140348a030b222774248858913f21cc41d08569106e173c4938ced1f2a35dc08c812d17e220fc5178adf140209cc12f80149aef1cc47ac48378466149c5018491128a1a143988747106e2264500827f04be2fc408c8d7698f731ec5b448378c3211a441b86469f0b1cc463b8b1701ea04140a88f8500293e1e50284898912252c2c48f96891302ec03485691f7616442c48b6513b627f42f686851b1e124437786f10912271446d89e518063e1c4ad4773892207942e28773133d3d665238b69069a3d627ddc0bb00d215a45b285ed14162a7c4ff89e302121a146c78491162e1bbc3788fbb1c3e3eda7ddc8e913a627d421089611f0f2c4c1ae88b3115622c44028a2f0fb62054222804d0bd2076c54585c70e8d3e161128b68817702ec109c9bb136a16247cc40bb80d215a409c80bb12ea281450189e91392237c4a287310b2216244ee89f90a4e12443428eff0426269c1c78f8506d21d143a384e30b7a3c947dd88769e4b187c37787831e490da644c88a50fea20147d542138ad2251477f892704260da44ae4eff8b9e3e1a1b4c3a90ad20da420c8f95193e0464096815117e2005441f80791dfd3eee12486191f7336145a040bb817625ec2c48f9a9f6b11a415840bb80d202ea712c36d065d327e1d489eb18f60f8a109c35d04823ee462140bb96ca2a7c2b48e250e6216244a189fd13ca236c4e289db0bda12443428e1f1b1e249437786f1193e256c7a985b504262c4c45988050fce1fec05d421387523e541094f538bda1d1c4cb8b5f1146076c0f688551516142c3024e25953e15a44fa89d311d2282c4a589ff13c61a146c785ed09221bbc70f892d1ea6269c58988b3115622c43f38a2f102a2d0451e8de11c4a159a7a9c94b193e258447581031f6a2c8c38c8f531f753ed60818b23075217b44a58f951f6a3eee47583690832220c03c81a3035a05cc0bd85e106da224c179869c9f731ffc401827f0f862fc415e8119050227aa7dbc92d0b1224927dacf9312c13ece1d4840507c23ec61a38ec69f5f2f7c04a474d8882110c1b181ee81371d343778877151609241b1809b0589084e20c82129f5b1e540944fab871e110c66181b103de027c2204fa99256124448f4f5b80763d6a604c00b02ee302404a4ebf8c5a3afc2304fa786ba25727d2c35d08913dee20a844108860d740f289109eb304041d083e30fa6056251dc5c501da28ea67eccfd05c53a7605c878c9d37078c74d4e2581721ec26d1c1d303c21db268fc7b101d131d61c8839318e9267e2f68da2892713ec24945a7872604a2074c0e9076d084e1fe8f910b4e06b403c8888817727944e288db133e0e3c2218b41147a0fbc22082471ef501ce109844080d31ccc03483a101760a840398b69025a054469c83c6817701a405d8a051376347c49681e50ad238920e1c0850386056401180669cc703d408288829a3f01a405d8a051a3e2d9454f4d1f8202)))) (q (q (q (ReplayFast.packedGroup 6 0x27fc47588b9025a04bc47185710119238e45c812f025a04645b289ff0bda23ac58988b1102a159c248808d811a278a45ccb6513fe23ac3ae8b130e3a22ac7ab8e808f1f387c489475d8206057c0ae883700aa2b043958d4d0aad023603086af070a2d0c04645fd88fa1aa425d40b184b20b3a04dc1071105023657e8ace811702c4560403f807a00fc045808d1e0e27ac21c405180d21d74398809b128a238402883a115ea3dfc5e9867f1406277434f8a010c32287c4ae8903124e17f44fc8109078a1ae41e345fd90c6376477140518eba1cc40348daf00a1150e5a087dd142a1fd44018faa87130d7445f40518eba1cc40348bd300a10da62e7880d114a1d1a078c38f1f71014604d8a0313ba026c4a2868512ea26d446f89c913d21d7439880690e761a7c50082491f121864431895d00a2249c406886510e2229405a8319174e2d3406b88510daa0a1440f87dd16b23712028c9f90c3225d412488e111be27244f48139031201444d0838f06d22d04510874710a21f7436a88210a5a216204dc75d0e6201a404d83a115ea39e433f8f7f0d3e1aac0788109078a0f1c35c838912a624dc4dc8d93136d0e2657a867f021217b41c485430bfa387c2b8893d13c2364c4ab45fd921e24ac6c989108a87277c49485fd0ae2079413f85428d731054136825b1cf614cc76f4389874204241e28731084217b458988ab116222bc51788150fae17f456f895712be25dc1c48ba68bfb281c4ef84910ae215842b385250232367473d4389850204645b440f181e226cc4dc89b7135a391c119886281e33d7c1c485ed1c3e243c492892b1252247c7d48fb501e10e267af8731074204042fe84211f1a046456b40f1924a3ea44cf409b8eba1cc4034809b135e26a449b8967071229fc33f86930d3e3b744dc89b7135a092430c85ed03f622e44ca86b9071e14e409c8189162622cc45587e710ba28bc3c18be106323a54297878f01e122e62f688cf00a21ae648c85c196062f5a028c7311dba29fc34f8103164627f402841fb943e254a028c731111627540fd805102c50e267cc809b8eba1cc4034838914fe19fc349869f1dba1c2c384809b127e24e445e89311292251c49e85ed0c3215c46c784911c3e1bbc3788f53121e16d42dc85c70206155440f85250ac220fc42e87830632247204dc73114fe19fc04d8979118625a44b7896d0bda15c46c784910dde1bc470f891302062c4c7a988b10b6a20542aa85250ac1026e04d8603071e2c4c45988ab100a1f9c3fd8a2f07da28fc4f688e3139a1d1435c85c081371cc453f867f0bda29345858c9f060a259412485ed125622e4490891b123e3ea430c85711b1e1bbc3788f530b6a16e42e38e070a4a1584423883f04fe299c40287c710ba213c4568d670136323264fc965123e0fa44884b0b93da238c4e68ad11251293639883a91cf2040c59189fd161637f4445805114992ca65d38571092235e2585c5ed1f2615dc761897693fb1c8c39e8e0e80a30ea4445805111a925de2f6895f12ae2c4c2b884911b5125960f285779b7e110a1c4c0690eba3dfc7cb80690eba1cc439d875d0d561d7434f83890c062594461896912de25cc4bb857712d925965b289fb0bda092458687dd16810e267af869f12ca25e44b98977071225b24b2c69f1ebe19fc5b288db138a27f44f289fb13b6363c24886ef0de20fa47a9895b0b6a2c2c4b2892496171cc41d48e7907fa106464f8f91025a04bc5ef888906da025403c82eb0e060caa56dc25b00292b5e7c1815c95a32f5c534c8a5101b20143f3880c90af215c534496592ca29a64528bd692cb1f9c40289e511b6271440648578fce201447289cf13e22032426cdab0aa9208e2e88cf0901b1edc3fccd1f072638123dbccc31b46110a3cbc27304be05743b9c12d11051c5e50487018c321a0c6a246bf88fa1a8425b45c982ba02a456045c19ace330c3a387450b8e16e443b8a8b03da3e922ddc6a11d9d16de0f684490143028430543d997ae2442110c24116520efa109c7870ff105467ce8442817736842514069817601a42e487310b2216240a88a0313ba27e41108ad104262da414083d91f7634a21ecc23304d2280430c868108d22b6c5d3421381761724398815100d2280c1108ad10b1227e42c889dd12ea084c06889651aed084e2e4858902a227e405d8069140608842c889dd0426380a110c59113ba12442c489f911c215a408c812d025e055c5f888430fae1ab41c28afd05ae0b6400a828104d62e9c50042138b9216240a889f90a4e16444ee88e100d2280c39880bb106e088400283ad1f2a0f941f1815905020a7416582c7012a10dc0b889a1019e0e3c3938b1f140218641098ba6844302ec2e4873115a2054400a80550d5a0882109c7d70e2d05462e485890176084c7cc85ed07b21cc42c4856901ea0404082815115a2222471f884c87b31624694826104d20f622a1c84f14a10f665b2895b18b227ea109c5c90b12164439880bb00d215a4109815115a2150c4b389b9135a26cc2f683d9092208ac48c45438b1215a42db897913fa149c2f68543125603fc07988568b6f16242c885690bda1c041ecc5ed01a23e4407f80f3104612442e18d8a842717242c4806904262d944fe42138426055c097812d007a04642e485890b2202ec2b485ed16ca276c24885670d5a) (ReplayFast.packedGroup 6 0x27e424d853712ea178c3b0c94d1405178e14585e3060a1b6c2e78e2b13420e8c20a83c5078603d40828ada8db7249c67681011499178e4ae8c430ffe20043f48a2f1e3a1d1c4d085cf1e62249a29bc9f9136a25144c689c913d20abc6ab838d114a22cc62987450e8e1d3c35a84e30b7a1d8443a86db1a0e2f2a24dc1fb14090f660d181a700f60c6c44b85e283f70364461894d07b2126c461893701b224c44b38109137207ec29b855492cb22c445788150fae231229bc5b51d2107ee08488cf0e561c741e283c714fe2f4c29b867f136e1ae430c81fa92630f6449b804112fe27544dc48d1820623442e5891891a3034460348c58ae21a142488d02918726ec1ecc3d911863b5448748c380820f6449988d1093614e406c813903122c4c45988050fce1fcc4618f310c062bc4221811903a227f2461c8bd127224c41c68857876e22a444e8a1d042204947c343d991a2126c06c804107b2215c4618b111996244c0848b13118a22cc30187f315e23b0c22148c59ef63c22461ced51229215e58880d911a20f64020849b10ae040c0c48c43118a180c66184411ace0d8c4b288c308422e8469683cb0e3e1cac5e9890291870e54461896f162617b43c088b3159e1e943e487f30ff60a0c57883ed07de0494579496592ca257c4a6c72f1b5d2316798894d162622ac5178dfd0832231408180ab0aaa155c2da85e10bb231843a1873d05e61b3c4ef845b00f200bc19640ab9bfa1064081872b0e4614c42998b6308be301403c800905e6102c0558203064a1b3c0178ea10e85267e71587470de637da42bc8c71302261c46489631e2622cc4558805145e310c2208d671986253c1b18dad1dce263a1ecc041133e2b441c688d1093614e409c8a210ffe20043f48a13145e00d4454889d1b220a0c6068a4f076e2c2c1ec8cb504662c0c42b86e518f12b464638981130e2b4448a4b639bfa106439587230a6214cc22f8405180a0bcc004499f8936040c0c4853901b2010409c899f071a28843ff88010fd2284c01a88a9113a0a0c65a8b03871a0edc50e82471d392bce0b684c305c528862208d6f0885267e4638981130e2c4c2f688b311563e4c4028a2f0882359c66187470e8a0d8c2da85c70b723b9c2aa855b10ee263c29886b31e852596145893f8bda2b3a0c1c4050306102a468c49b008224fc4a5899312f62c4c2f688b3115620143f98a2f11a2332c49648d19886258408488e913a627d44688a0b1a32282479889a71ace2882468c28b16ce3cb4567838b0232269c6808f1704da2344441493f8082252c49f8992893725944d98f8f01b2170c2f6856b0a4e2c4c24d88ab116226b450d881510aa1aac4cf4ad798b622a24b2cf971daa25920c1c1c7030525962f6896493d70414655496592ca2d8c492496593d625924cfc6050a82267c2848bf8959f3c745368750940f0abc6de49fd820205724efc3b102ee3acc00849658082277a3ecc28b1e390d9604187d906c917be12d8af287a33ca422141e589ce00bc25d40d981b2162450280d90b1207944dd43cf85162e9a0f2c3d101b214e42c385891f6e3b944f140d987a201040f289b5124e17bc2c889dd128a26344fc88df139227a42e78a350e8e3b8c0f081d31132229407580d90fd220141e787b7072e1d9a2f7c1e5140917161b181e1088d07962b481e5136626ec2c88a0683cb0f442f7859112ca079477289da83cb07942e28a3492cb15a47db849b123d17be1e8856913fe3e8c496450184de0f0a01ac035006e0f521e8c3d10b1228141e8858913760f442c48041129616242c3856912ca27f42f689f513a623a44f18d471626282c45988ab116220143f98a2f102a310c2f789611a32282451084210a02269a510ca2908820d8c77349fd8b12264a4b2c589132624fc4bd49479e861562014c02909150f460c4804113fa26344a289b513f228842c88f0d0a4e25944ba8101149a33b420b894706ba26843ff88bf072a1fa45008b6707a2280a526cc4707960f141d2801504da09cc4ae8389140125964e489e91aae280c397869312c9288650289fd9f1e16442b489fd1286126c49e49fd9f1e16442b4804113fa26cc503c49b135927f64ef89eb93d604045b28b1311662014621895b0842311c1e283cb074a09b444449ed900a310a4f5cb65127e25ca1e8c72f0d1a0f424efcb651315275662d8c0c92ef282c4b4c68513c525961c689a5055e185c3c5434f8cf219cc112834e929309cc00a4947988633b249fc2af11662c4a24dc5ed0b86126c58943d18c4a350433c8007044a2eca050c09f01410f3e1e783d1024a365a494c6ed12430a0433b491b82ee2fcc39180ce922309cc12f8882920739ec01785568a070bac763403d8742140c028803c8a07018402a803b02120f1c12b82690a0639ea471c12d1582057201ec10902be0f1c760803d04ae3a0c22d8556917315ac4ff460984d21a8c1e38105163d0fde14c8b750c5201a677083f70461014607a812d02bd0106034805100820d163568af486871ab453f408d8d5a0d0a020ca051376014403488eb011a1ccc1508e23025e2d9458989ff115628bc3a38bd70b6a24b4081855b160e3d443048041092a12ac16b834502c5182634b8678811b282c24b85ed011a24b40f28bd70b96387c451857110aa278c30480610a121abc25e408d96ca)) (q (ReplayFast.packedGroup 6 0x110c22081e703ae0d9473388ab115e28bc3eb87450cce1b3c31f88d114d628024a8c7ff100229dc5178e810e9e1d142de85cd0dde21dc128886c928f039c4a08a1d131a1cc46288391107a237c4e489e9049e208c1268a011bd215a461085bd0b9a207c6f98899114a29dc40287790ea21d3c221844119820cdc0f38dc892831f7450a8a771006227c3a7844308821d143a3833703ce075c27186b50b7a33c2498c91311c2237c4e489e901ce0884461895d197a20f450e8603046609244c68a010d3e1b9432b872111a1244e4938c8111b3173c51a48d191160dfc4e348c38fba285453b8803113e1d3c2218cc319de1d143a381d70f02138c35a85bd100d2226653885690fb0a0402182d290eb01140a54857824a215a436ca131d020ee42de8cd08f3f1f5c3cf485796ca241a0ceca1d033a2ed2411cc511dfa20f23d7c69b05420b42039c38f00e51dde4ff8125140a18866f8890c8b131ad440f4537820238f2283c7230e7e1cf44a3419d803622a405c819c868711f41a18b54879f11f45e383438a0e155a0fdc1071539067e06d8a5f079d06762208443113a027c19a8940824b010406c819d11c204941a1897502123a14502858913b207ec29b8555092e067a2f1c6d7146d0d0e092819d0082263406c838d140a16244ec8a030b221f7444c8d550e3a0d0a2c8c7e914ee17f4454855d0ea104960ce89b50082263406c89f9140a178c4ba81fb0b222264452889f0fd229dc40288350ea21d3c2f985f7024a25345018e670dde149c46f89c913d211042218621013e173c3c08a8b0ec211c623880eb0a8d1d866a48b3e824b263409289f88b2307ec3a387450b9e1b3c4938ced02022b7c50086ad04d2195c183c729078d04962c889dd1e1a15a40fd83070fd229dc092874f14061bb434d872f0cf619cc140829b0e52189478e8ec11402268400a84691abe3cc407a895d124e0f1c56f86d70b9e08cc411430791be27a409c87ff1132110422187470e8a173c4938ced1e623e1418389a119720e54330cc3107d904962c889dd092215a429388df139227a43f4827f14ee2fc43a78e67024e049431085cf1dc628d407581e1167e0e5c4e5462191be27a409c892719da3cc47c289a110020e5478e86610f05178e06c819d008226344da8a0513f2237c4e489e9055a04e42f1852703661d822f1c38d11be27244f482ad027215a42c88f0d13ba149c0d98a030d361cbc4d286170c4a22143c587af0f0e28042de85cd0fce1ddc44f885108d2178c4128bb5079e3d3a0d9c38d0f0a3c942fe87dd0ffe22645da8a1d03661d143a3801b01b616f42e682530c4208443c587f3113917f61c687e914ee216454b889c8367110c7c281b3197229b4454453791c2042474283a7074a3aec00a44f792521d3a273c3a701ea0f1a105c26700aa0b6451582d483f72acc4d88aab0029067606c84e703f6233c0ce81091d0a14dc1058555137627641a184970e3e067e0cf84f6841716244dd419d81b2139c0fd8967008225fc4dd89d9092e16241c688cf11a221b403086b11866082c2fe81631c1612f438e89b7011a0e14382855510ae18c40cf819d065521b627381fb12ce01044bf88d101b226ec2c489ad0ae21ab453f871d0aaa16d42f689971d862b5a42bc9530e0f394452441fb89ce036402081fb02121c1c2c489d9092e0d0c38f871d078a13dc2aa819f80c21ac4105819f02c51c1e3838992909b09a46b4470d89221a4450547079daa126c4968b131e62108445988ab134e258440287fb145e0e5422086ff992e1d120fdc4e701b21c1c2c489d9092e07ec58988ab145e1bfc03086b1186612f45a1871d0e1a2bf43a3886d0b6a2d3a37fcb13115628bc2c4896d0d5a3b9453f89130e3a040c42641fb89ce1c1c06c81fb071a16243568a7f0e3a2c4c45988ab0fce39d20fdc4e70e0e03644ec8041092e16243568a7f165a1c6c38e8ebd10ae018425e85fd0dfe1c343828e2f05ae2ad40fd863101ee1b342aa8c7f0415215e2f689850ae2387c48a81030aaa16d45b0470789ce01044bd85390272264c4e988e910ad13de1e382691f01139e06c8b6513fe21d44b984f70b22018435884e689ef2d944d980d913fe21d44b98b13115628bc27b89db1dca2494080842112b62b7c4fd86a704d20f1c3948657163e1c1c02a82d890eb2d944d980411316271446d813910af0e3476a8b1311661f9c3f9885689cf359438f86f91d8212f4273870504d2184a411c89f0a83217c41a8d950a811b6e4bd8261079604044964073900a1f9c3fd80728bc703bc2398af70bc501ce22180731681178e0778d6089ef2acc55588891e9613da29bcab3155626c4439449b9566398c1e583c5074e34e21e7c0db1a2d0af65a0815f914e2c4a09bce0b026e057a0fdc26304aa21f206cc04101b207ec4c68945136a238424d853712ea0424502894d14060af44ae86db1b5a0f3c50042bd85160424470835d188622fc46c880314021b3c3e18d690b7608cc4ee868505790f3e4da83cf13ba2f4c38f871d078a155420a85b51c5626821e7c491079e254443888690be617dc4028a2f198617143a38851104514de24d853903f626d44a28041131a237c4e489e91aae281c15788a511661d143a3874f0d6a138c2ce881f10421fe450a88031986207224dc1fb136a2514020898d01b2) (ReplayFast.packedGroup 6 0x23a42ff835d088a32e43c4882f0a2623a44e98497182212dc36c806f08c61392033c3a1125a07fc08083c71222097c139812d02b2019c04387d305520f7a232c5cf0b8a11923b9c9e312c224b42c681ff020214dc0ae826d04b61dca37fc6d51821180e496896103fe040429b842104da096c5ef888300ce2ffa2d1c745113e217c5c78a088a83149c2b6897088cb149c608856d08c914d669c894a87b318643418c88867f3c1c57c805b040e058a18dc733173908361068c768447088c130825704ce209a111c92f04da096c422420d92c2096c7318b1680e32d94106898d00e22812106cb65087a14e431f8975044604944838913082e26840c489c913d20e5410687ff10021fa43fa8a2f15e234141f787470e8a046c2d085cd1a6d08365b2843d0a7218fc4ba8223024a241c489841713420e54106895d05bf110463381358fee28bc37f407196ca04d44a2843d0a7218fc4ba8125120e088c4898189041a25741d0873100e220045178adf140209a41fb8e4080e310f429c863f16ca25d41118125120e04d44a28913082e26840c4820d12ba272446f8441198a0d541ac83610d5a2bd42b4831b04663ef413480b714022b7c36b8899114a227c53b87d510be1d443a780710a8219242e686bb182101c646f89e908e611bc4e5807105be0c4218dcd2905a20a6466742e59902110a111cb65026a251421e85390c7e25d409289071cba244a09acb65140a10f429c863f16ca25d40928907026a08344ae835d139227a44898441117e062420b87ff1002200c50086030fd21fd453b8a2f0f3a1d443a787450e8e37cc36786d90b7a201c412869f035e333c1118273002a02dc172898d072a341469b42e58f56180c4e488df13d22bd42b485f71a6e05b41cd83f10ede0ce443a824383ce1e02111cd2918f226343ec8a02841b1084489413596ca28145b28135041a09145008235048610f429c863f12ea08cc63b8223131908be3f48a771e3a32bc3a7422386ba10f40928b65120e272446f89e9088228c43ff88010d9e1b4c36c87e914ee28bc63c87510e8e280c2ce8f2d0efa2092106cb6512ba10f429c863f12ea04d41198c77131a049448388df11c227a448981891a56088c667801517aa01e4301820d0e8e1d142da86cf124606b4196832f067e2d5a111c43d024a2d9448389130312257429c863f12ea04d41198c77131a272446f89e907fa180c1ca820d044504d621e85390c7e2d944ba8125120e27244f48913031204d430182e518860d743ff8801117e1fa43fa8a2f14021d1c3a285cd0b7a1b3c34f81af199e2c5c4c68395045d0b965b2843d0a7204d43018125120e244c0c4863f12ea272446f89e912ba0c6c6678b17131a0e5410687470e8a17342de82e51392237c4f48cc5198633bc54586d114021a7c4d8420d913208343f482831e390c6e5b2895d087a14e409a8603024a241c48981890c7e25d44e488df13d2083c12d8c77131a0e5410682238e8e1d142e685bd04460b963ff87e90fea08be6758af084471b3c4e488df13d211046628cc319de0d5454583270da208bc5218a00841b0e5444c88a50fd21fd453b880515e228a468283ed07de1d443a78cef017e1af42d28c68826b10f40928b65120e14e448981890c7e25d44e489e9026a0d7462188bf0ffe200450087e914ee28bc3a787471be61d142e685bd100e1b3c43c869f035e333c58b898d02463cb41ea82870de506be12f8b20826b10f429c863f16ca25d41d18125120e244c0c488e112ba0ff46678b1707922634136801502ee0f640e88123041a029c2da8135035d029e0bb80a71d32033c03d87230a6a277a106c43d024a14e461a41af96de05143f78abb0f3104d629c8b6511c210f409289071226257431f897503120ff466783a3079209b400a817707b2074461a843d024a2d9448380e50a72244c4ae83fd0c7e25d41d18189199e0f241368015016e3cbc5008b17131a272446f8135035e111c3ff880110061fa453b8a2f0f861d443a7874312622d7436886d50de6207443d88790b461d9c6a4861d0f0d06be4ae83fd002a05dc05b898d07d610f409289071392237c47089e906aa0d6c1b1831b145e1d0c3688223035e10ec0438349041a225c0d3422391be27a43c082230f920b9218dc7eb0fde236c08f8780826b10f40928b65120e14e448983fd0c7e25d41d18189199e0f24136801502ee2c5c48d84030636068c0e081348fdf1fac3cd89ef07a9088e4e488df13d21e046cb89cb11b6352430e82230fdd13e642a84f893ab315449649c792c225444964501882a14024e2c335066e36ca4b7c26f12dd26c65cb8729148925be3728a450e1e0c9c1758a7290eb039443a4897912e3c8a338c6710e1d25461fe8c54928f0cd41b2494182162112498c287057604f41ea48db9a9230e2444ccc906c921b63ce8dc08c7f049431f88f9136a37c44d9477d82361dba31fc1250c7e24143be89f890af37cc652477d93ca271446d8cd51dd61ffc40085eb14ee284c517874f0e8a1d1c35a84e3104a207c6e68857047609343be876e90af1ddc40f8877047e0944129877d923a034c3be47778492090443b463f8eee215c444863e8ccf28bc6f9886c8c7f238446f89c913d2039c4898931128a1ab44a08cbd107a314450e860304661c4c4c6894712ba0de43d78a0312a2))) (q (q (ReplayFast.packedGroup 6 0x144c4b049ab8886110404f8aba90af0d6442b43c184de0f0203ac4c900e902be39980ae81130ea4044456b8ad628ea35cc73317b10f061e086b88ec331944d54035806a1d8203ac08500e930262b98dea980f0eac770466f8e6619ba5afc5b916bd2ffe2c68e2692e3002c4b843e788b20f9a115c56b04551a4620c8c08815f1a4405740899cf202225fcc6971d45277e20c89de833f0e4c0cf491b8762246a1b7c73306dd2f661d58f3697971c7c7a64941883225024f0c3ad13c1124e01c8492964703ec5914bc78b0e366a2f7c4150bdd24be20c892e97671a946fa4bb18d1631225cec2051d99212e314884a937f1ccc7b046f98df226fa277c3a51e2d0d1e20e8d9e805313bc014422d868e08b25c7c7331415036e06d8b8787260ee2498c58d12612dd63a385b514b624b447589c308322d8c7b38435086e3eba5b7c01f155d2d8e1d48a5b0e8e24b42da81ff083230546148b630d39051e6608cbf028d0d4e175835296db24b420b8961138e3caa289c92d0a2625ea498c06112612d8e03d8f6703592d860d68b5d80f2220a4ccccef13321d1a5a5c97b12c2269c4e38f2e8e87173436a874292b31d3c231895894b32d2c57843078d4e09a45cd89b1060e29625abcdf3100e207c41187dd142a29dc4018e670486110a585cadf049e307a507c9c50ffe20043f48a77145e3a041ea874f10a2173450749c58882110c4e28b0a872f1b5c1cb4897892209fc5ec88968b17162c57d424383ae090a5a7c56d170d0a463dc8290872f28dc0eb8396905720ac2884b3f96da2e42596cd910fba1fa444e828717961d443a7836303763132590c899114a09fc53b88050a82399c3a784430dde079c608483b907620d43f3889f18a220f43a28adf10a20e441c9825104a52c46221844103ae2c2e0f383649607149c0d94af78492230c41e4af39132229453b88050ea233bc66185f70ed9297e27e8a5e94cf2a043a38713113e217c32344fb89f613fc27e8c728ecb08846298df318e90e5e09188bf15be27141b088990eda1fa43dc8ba907aa0e5c149458f9b4a211c41f8a67100a28bc456844108861d143a387510e9e399c04f86b50b1d0e7e3b387650f960fc419c8cda8437206445984a30abe1d4210ac8050f8e33bc6618781073e085410d82c095b71e0c4428787100222ac2e6889f08823d543a744f7908e299c3f988ad09ee0f52568c6d50da2341a510c76f1cad283e19d881c8587048c027835d188628c41618a210ffe1b6436982870fd209fc6088a0e958f28a444640bb817631ba446c04f0ffe203c44c8cef198a330c253874710a22232551caa31005140e1d483e11f66100c39e850316912aee0da81ee956b075c6724aa38f3a1f0c6434a97907622943a286cf1cbe2ba246dc745146e28c444c889f03ae079c1ad87e914ee217c3c4878111b61d3c440847304961bcc35d864890db07744368d3494ff2ed4553874c94db22644528a77100a1d343a84a29872a1fa43fa8a7714520fbc3a787510b4a2072535c3ed04320a4a52fca07130d277e0bb8941034d04fe5358cc3088633bc0eb813f14be22643a287470b9a2a2c35a874f11661fcc4ef413f8b7a14a43a388990fd23cb409f813b175929ae3ff8a5f8fd2277e0918f2c9283175c2ef892f93be1cf40084223925e1084623822307860f2c1d28940949b0fb473f8744946b1ffc3a6ccc3088606d43a64a2b8ffe1fa44338b0d1e5a157c637450187461402510c1e7009610fa4fec8c3197927be0ee88d893cf008416743f784d20e841e380d1078610f41fb8c55125a296c2e78dd493cb0e8413483c701a21a8c09c849913620a6462a884493b31abc1c289d9053a0b424f0c13102e2033a4ecc6af070a38b404a49b19b6a2e6a4d0c2a10d2e1ccc4758db51d620f94746814f1ec925c60fc816302ba016c0958094926307fc08081629247149c2b6882692272b7c36b889f10be2e3a3ddc05b02c51e5602a888281eb18642488527079a219c53b885901ea31b473383910f2a1eec148489790ce18646368bb110b1169e21181ac8b1f173460840f58a4e0f3413f8b0d10b22fc42fb85a680d3225c399803f0b1e278c034858f0e660e8443c83c7054a3cd448840698b1e03d448880688b1f163c6ef4897941634bc4f0487b84da096c44148798b1a07e40ae8163025e3d6a034c0f5020a1ccc1d083c310f21a647318f27054618b403448798eae278a0e1c49900e2070c24a88791d5e1cc42c78de890f30e8443d8a0b14121ccc150846907c20f94746812d1a7215b429388eb087a209c43c892d1d7e0f2c20b8d871ea121ee2c78af5158e279a0e1c87b105e282c312873309320e8421e84950a4e15b443c83c7122204b45b483e303860a9421c8f31125a209c231868b1d4921ee038882f1296282423486870c961264293856d104e180c2da8d308c972b7c36b82450c9521e60688101108b3b8c496482f8eae01c2413c5cf1a3a296a3ecc1e10fb11fbe55589108fb30d8422247d39cc60f123e4c6af15451e5e4f1877d8b1a1b6e03086af0a3a125c25e460984d20f1c73186290c11144e21086da89cb1a144a5406f8742278c35084e512c20d74038858d0cbe226445288a314ee20143a78e670dde01bc222892d03a204043cb83c689cb09bc69d8e3880df17142e7875100e2278c28e858d13ea) (ReplayFast.packedGroup 6 0x297462185b5146500f604c803d087a01041d9801913fe04244c981250b0627d447489d3071225841868a0b03621cac299887b078d06c64fa88e90aaa2a0c2da85d50bb624b43a3869d113222943598a230fea20144d38cc30b8a0e544cf81b11de90c363418a2b19861104221836303a2057408c8f2d0fd61fb451788ad10a21d143a3875119721b542ce8a8a854b15540f7860f02c508766f48269150d07be03080551cf502660e68041807a0ecc00c8905121a026402088ef0d5a1d5c39d89070e3e2c4c45988ab100a28bc66588ed021e2e84543842104d2181a04cc04111de1604483858511fe2c4c77288ab11da28bc0878cf5084223c456f890904d21a9c6e183c71cee33da020c90111f622d43ab89070082242c58988b3115620145178c431986359c6ee88f11dce346448440418eae241c47a804101321c7474885b50b96155408788ec813323d41458edd11fe014658985ed12c901062b4858511fe17b46a3403d8766006421e8051013207bc4ff894b007a160c02041ef8132073621e81c38eae049204cc05107660064482890d11de0d1439883a10ad216044838d5103de026458c89088133044407e888680a30ab41d98019087a070c10e82a513fe03641d08109078e0a4c0e6858300a225841ae823313ea23a450486d715be3be444c88a514ee20143ea874f0ea2111418683390d7a17dc04c8c4c854b1d5c06c42938e622e3a10ec1c307420ecc00c843d120a23ec480890d12161cbc73c87570d263dfc48386f9137e15a42f681ef1212346431288f10ce60d7437686fb0dea328c63c86551e8622cc45588b104e615342a8845b0b36299439f85b1100a1fec5178815078a02dc47b8425019e062408c84450ac6076c38a87450e8e08362718d3683df17b470f88ed1742108462c88f083870ab41d083b3003210f40e181250eae27fc0848583078e08cc106871d0aae1554231802f0b6a084c0f78a0884271a0c30c864710c21d1a106c3a102120f1c2c181cd12c2082c5048051922204b42e4805084171a0c6c941cd874239e408483c7078a160c1e0887b039a21e20f7c91108fa04b475b8050839b021c47141c387420ecc00c8905121a1cc40e188ed174210844788edd0eae23fc48386851b26242434f8af50ad22c4c24885ed1162259440a82811942159a0e1c757120e06462e58e9082df1ccc5ff82a11ae6016c0444105820a09cc1e34039807200dc33440c781061ef42938293043a1e1a034c2dd05121bc419e40678e9e1bcc35e86bb07da149c1094035872a1fa43fa8a771e3a0fb43a7833b0d7a29ac37987bf1101006600c89a7105e019c4c9839513ea23a4486897b00e217fc29c8035141601a449680c71296144c34b89310416349c3048a090dae22fc56f8a3706c20d6409a889903de20043fa81b0818f01c4417890d11d227d4034892d03fe04044e985ff055a29b43a385b50b9a05bc4b0853708422f7c43d826d034e031c0ae88d702b105be6218df314521ffa034c39511b2296c0e981e1113222943f487f514ee201478e83ed0e9e110419a8c4e806b00644d3882f00ce264c1ca89f511d224344bd80710bfe00d4496816f1296144c49889e300d2244c6938a090d46082a034c53900d105be1ca828b16ce2b3c3f48a34803320bc0338993003225ea075c9df16c2177c2eb869c80330fac41789f513a623a448681c30cbe209c46c85cf14b6074c0f08899114a227c53b88050f5a20d43a78441066e102404187810f5221fc37984c30d76149c44283991a9205bc0758547003206420e1c82f121a282c01a882680df277c43d4035905e27d44e988e911b2173c52d81d303c2226444f87e914ee20d43a787511cce1bbc01a4069839a278a01ac7810a4e00d42388c1080cf20bc486897b00d2019c1d0882f00e210f432f87330386278c34a858d00de2da41f08e8d025a10e41a88cf91cc6220c02b83c7005e3572037c8eb05460a94731887880cf20bc505890d12f60e84038853900de019c3cb85130efa0736489820c80cf20bc0378a0b121a27d447480710bfe252c53687470b6a019c3a888b31162201440a8c430a821dca033c94b121a24b40ff8a0b13ea23a42ff843d0bce1d34612880100ce180c42e871680df20bc505890d0742274c474807111b2296c21d81e11132229444f894b14ee201441a885f0e9e1d4473386ef08ca30440378a090c321a0c23786d50c8501a6417890d12f623ac0388539087a073421b843503f227b432f81c300d2278c34a858d1eb621e46ae8105091a13242758505184927b6417890d12f6209c417890d039a10d44758437012a01c45058097074227d44e988e911b2173c52d843b13da074c44c88a5113e252c4b08a77100a20d4280874f0ea2399c50486ef08ca28ec4f180d110f107361d0882f00e210f40e68c690cbe0c6c0e1894b00d20d7445f8a0898d3073441389ed8742296c21d88a513da252a413cf31125910ee29387970ada1e5c29c88270efa11a4106c609141107364b084150419031647583b102ee2fcc205834905e607d421d81a913be073403d80c50d39319e3998e6c98c3252c5598c4718aa314629a83ca989329dc3a748d58012004c46a4c3990f62f52606c3fd16c33d9c5b04a6b872a29ac78e4bd994ee2aee0dc8750953306044884a3b8be62a2c2378a988a27)) (q (ReplayFast.packedGroup 6 0x25ec47489f5087a243409285ff02520ed44c982af12961a8c11985270366282c06386251cb50abe1c68785055e29b4459878b0e8a1d1c3a7852909c61ad43bb43b580e6243400c897b087a04944ff81290782252c07a89e301d618cc2ff89f511d2274c293856d1dfe0ed42de85cd067a1d14185896110ee2dd4792838f134d0c2e1268df30616207c220891d0f06200219ec899114a09fc53b880506790ed644283b517590f06119801900e625ec075863313fe10f448681250bfe23ac4fa88e913a60da4120892d12c21b9453687450e8e138c2de88770d6a1d3c45988050ff611047d58355134e10641fe88d1064e0fec5b1412980e6278c00c897b01d618cc4ff843d121a04942ff89f511d2274c186899302521c4c3c283b715021f7450a85bd0b9a09fc53b8803113e1d1435b88770782252c19e80f487831c4c629430d871a2ed43c2816f8fba28543f48a771006054e44e87510e9e0cec4d5412982de01cc4f1801912f627fc21e890d024a27d447489d3132603d4293856d0922054c078819f1a6634c44d385cd061a09fc53b854117e21d3c2fb877102510c3600c807312f627fc21e890d024a27d447489d30fba22641df83b716ea03bc48e830d12c105be00c807312f627fc21e890d024a17fc4fa88e913a6252c1b4816f132629fc503435187fa25820b7c16f052601cc4ff80eb14161a2c312801912f610f4486812513a627d4474894b06d224b40ff85ff0a86269c24a835082df01cc4a5816f13c50e6620c8c0c82df0064039897b13ea274c6ab843d121a04944ff88e906d224b40ff85ff0a86269c293856d02a634cc6988a6d0b6a17340b74351937e19cc7b386ed14da3e2c3a389610b6a10644ef8b60867b150473389aa861b37cc40f41538922149c235815304fe21645f8854107220e4c2fb87691f5905be3b2896108320ff45b08f6713bd054e3ee88990a7e0efa07aca0b0d2e23ac14989a117fe0a846b98e2300aa04b424a89bf110503ae03989ff01ea282c075894b0d2e282400c897b087a243409289f511d2274c0a98993071a05bc119824f12c20de406386cf0c760cf432089e3061a018428e87c90ce20b4a063c38d0e8a28c451b8899113e027c3f48a77113a32e419a80c6867b01cc4ff8a0901ea243400c897b087a0494075894b02a6264c1c689d308d2149c2b68d3315b50c3600c807312f609444fa88e913a615a40cf8d330a4e2b6c31d863707ce173469e4153941623ac4d08bff1ae601840a9416f871a2ed454087dd142a16f42e687e914ee200c44f889d0e9e110442883351039054e50588eb05262684150816f1ae6054c711416f94161a5c475829313422ffc0b78d7302ba01540968eb1092a26fc76f40eb803201cc4bd8a09049203d450589ff087a243409285ff13ea23a44e98369125a150c1c481ff134e2584511841907fa3d9c07540f580e6282418682ad13fe00644bd843d121a04942ff89f511d2274c07a8b03132503d60398a09061a197c4ff843d121a049407a86db00e6243400c897b055a28244fa88e913a6278c23485a312261b44431856d04a208fc0cf8d3304a503d6039890d14120c3400c897b055a27fc21e81250bfe27d44e985690b1a278c34084690b4603d42488d330daa1b4440784a11666201c415430d80e6252c3418619003201cc4bd824913fe10f448681250bfe27d447489d306d2287c496854312c207fc4d383fd08323d9c4ef8b610b6a29b43a340138a623d0c2ad810708be212c00942bd8cd61d3a152c35d06c633f2148c291103d07b60f687470b6a1d1436a885115be0e3c30c8b4d103e1ee4152885b06320af411f825316b205a4615878a857b216c3ee8be10c8e03445df42a58fea219c53b83ed174e399c73441ed871e186444c889f0fea219c53b885910be0fb45d38e670a5e0c6410c8762839b092440688a511661d145a6874f0daa21447cf41b1820e3d720cec80d10ca22944598c8d10a2035c3a88e670daa285460888030b8901ce0e68072824f364415787dd114a22cc3f48851165a22a2039c01900e606c40ce81271c6106761a288ee80e723cc41789050b02241c2f6858511fe12542b481b111de240447d88b51c3e23b40938731054a2eac48481ed0d4e3ab46e1890b110e124405b83ad00e623dc0bb8791153501ce2f68b13057a2c3445987dd00e6006c51e412791e6240447d88b511ea2b5c5898127116620143f387f303390a9641789050b02241c2f68585092a15a439882a512161a6c58982a1116619ec33c8bf90fce1bb439482330ea61c541db42a5905e24142c089070bda161447f8569120223ec45a8681161a363c3ff884f11321bc46b385b71dcd076e31386dd164906c647981db120223ec0d888f51aae253448541b183b61cc439d87570d3e241c45a88fb120217b40d8890883db03ec086888683b723cc41789050b02241c2f68569120223ec45a8a070ea222cc45888050fce20546ee8d6719861db43c98bc9122e158c38a852f0f620eda0d8c7510aee22cc45581ed03b620145178f0e8133029c020c5e10bb224ba01ec8b3115620145178ddd1ace3c3a00cc0410766006404c89ff087a04942c1810911d600f44a5884d087a04942c1810911d6252c74282a4807b01041d98019013227fc084843d024a160c475803d141235a46d6891112c2) (ReplayFast.packedGroup 6 0x160c00980350d4602240ce80d70c52195c367874511321fa458a801900e625ec1408299113a264a044c6271de100d600982ad00e600644bd809f121a10f409280af0a7217fc4fa88e913a6282405589a70112264c05e8591006902f61c7823f04a21f743ff8899147a110c3a287470c7606340a9878d017a1e0a044c0ab134e01cc5048013055a278c486801912f610f409280af0b0627d447489d3079a022407a892d0d0207b2055c073002600644bd809f1412093c4b08379046602bc21e890d024a02ac0638a0b144605bc0cec5d51ec505be039890d015e004c1bb809b0d2e00644c9897b087a04942c18b070aaa1c7424a89a4818f01cc00c890d12f610f409280af013e08cc0098a09049e25841bc80ab132617fc4fa88e90c32031c292816f000e0bbc0ce819f0b6a0c743a38d4f11320a043f4889c833f01cc486843d024a02bc2c18552833b00a424584ed065105be00c807312f623a44fa843d121a04942ff8013015e027c1198a09049e25841bc80ab13261864063852513c61a042c1809b141215542ab8e7d0baa176c01486cf0d3a0bcc19440c7871a17f444287830fba1ffc0a98a1d031a110a055c5831386026c055829d07020b3c38e81ee815723ac0ce409b81ee026a009c07313c600644bd809f0466243421e8125015e160c47589f511d2274c4a58249165e090406380ab01ae18a44b08a5d0dca2e5450589771aae264c758849101de24b40818a8313a2004c17886cd04621bb414082bc81d32b4c0fd8d3e81af02ac52e8882818f0064039897b015e10f4486812513ea23a44e985b50bba1d1c534892c8163041c78d40ab890e06ca04fc01900e625ec21e890d024a17fc4fa88e913a6027c4c9838d176a2a043ee8a1514261fa453b8803113e054c44e874f08861d140f081d3169a174419d8cf2813f027c0558073121a018421e8125015e160c47587c9092e26846b940ab813e0064039897b015e10f448681250bfe27d4474894b015624b42a18103134e2f34591847d08fe2824441838906a102ae00c8073129625ec4fa88e913a6203445288b30e8a1d1c5a684e301de214406b8a151006330c2e28a8b0ea206d4221409f803201cc4bd80af087a243409285ff13ea23a4055809f125a02244c9816f1769022609285dd0b06040c2ad8b071ab607fc18a88eb0eba0cfc0b1812d07ba015402d88830112301c12c82550052169a04fc073003225ec4fa88e913a6027c4c9838d176a2a043ee8a150b7e17443f48a771006227c44e88a90ea21d3c2218745067606ec35a80c6813f02bc04f8633015601cc00c897b121a10f4092858313ea23a44e984951d5a282c07487470b6a29740cf80b1134e2d040e687dc816310f4092858311d610dc21a81f9012a016c0b0816307ba03440838c9511060d54058419f887a04942c18a5d033e03440838c9511060d5414c8259133a2b12074c899114a29dc40287e71cce110c0748da2833f35b40cf41cd8e8e17445a6838f0fea29dc1f783ed0ea21d3c733818b0d7a29346088be1154e1f620cec1f912e21e540b1409f80e600644bd89f511d2274c504809f13260e345da8a810fba28542df85d10fd229dc401889f113a22a43a8874f0886214419d81bb018f0784545409f80e6282405589e3003225ec486843d024a27d447489d301ea1a0424880c70b7e17440ce885101ae1f7450a8a7710061d4473384410886027c60841b3820e156a0cfc583067e1c742aa419d8d02186444c88a5113e219c3f3885f0cca03a42c480b4818f1d1c5338a811132119c2368bbd123a1b4470b881e815701cc00c897b121a10f409280af0b0614e42ff88eb13ea23a44e9894b018e2824077892d0a8629b408185dd134e1d143a3855b1506138c24185310d3a02ac3598961104217cc7c940ef901a229445987450e8e2d343a784e30d6a207c3fc8a151006310c43b40c7803201cc4a589e312f602bc29c843d121a04942ff89f511d2274c1f480c712c216d4077892d0a8607fc08189a713be0e62077c07313c61a1c4fa88e9003225ec4e9819d039903ae312868b172a19544df80db805e116a063c6870e8e299c54088a508da0e441c987e7101a1e341df40af81d618cc03989ff003225ec21e890d024a17fc4fa88e913a6031c35080af0466067c4a582af13260e343c28153142628bc50e80db0e8a1d1c29d80ef0f0606cc10b862282a720043f588ab02a50abe2c680610f922b8424b419f815e03ac3198073003227fc4bd843d121a04942ff89f511d2274c1e0833d055e264a057c073121a00644bd843d024a27fc07580c702521a842c685ff11d627d4474830d1326067c4a580610f922bac441812d015e125a0cfc073003225ec47489f5087a243409285ff13fe0c344c980c701d618cc47589d306d2150c536892d134e1d143a385bd0b9a1d944b088771ae21acc390873f1e7904a6350805709023b22063c01900e625ec075863313fe10f448681250bfe27d447489d3025208cc1da8711033e0cf40d98a0b018e1b3c5ca433d8e261e141208a6d0e8a1d1c27186b70b7a21da0cfc01900e625ec4ff83b50e261e14094821713c603ac21e890d024a17fc4fa88e913a6264c1e0894b0d4603d430f82330c6615b419e87450e8e1b3c27185bd0cba21dc40f8463049a067c3b343b581d601cc4ff89d30032))))) (q (q (q (q (ReplayFast.packedGroup 6 0x297c4de88d3024e2612049c013012607e2122c4910d0a08dc1238575009e110c6db87ff1002200c0908a77142628bc409874f0ea2399c6e48745094a1bbc2f9850d0eed029e221857714f22e4c40085f70de20d8c5098dcd0ed9025e3ce891d10061eda049c4950032004c04f8757018e004c6538013009e09242ba8dd102361cc41e685390272237c4e489e9048a024c09480010d2626fc04b89a701e22d0430b861b0fba20842ce848e812f249c14788df079a272400085b507d225744708687023610f41d4824b0832029c21b8435002a025403c8097035a0744146428f81f6043400a428d8492110c5c9857710020d6c6088a2f10a1092e1d4868707d209241e682ad0766237c4e488e112ba249c0008c1508320ff42da8c291e8a01ec373828d04f600bc12584f50e46146c445428d8dce01ec20c88d1065e2e7c2008355035207445c9424b84f600bc78a42458aea237c4e489e90126280a111c1dd01be2b9c22140198032085e00981f98eae07b66538a00815f376c5d4404b805a394a023c0af18b6133c15a83d48067154c01680fb08b5006600c80330026011c3ab80f503f6012c2b4894d1ce103d66538944808f004c3ab8047127a25b44ee85730095011e0098575008e07ec025c013009603d464081eb1cba263420b8ced0246269c52c8ade81eb329c07a419f8746105c5d040f5924e178c6768e5c809707743568e21131a178c0918db712ba010c5724047928a07ac30c8681033e22f449c89330aea048c2488a3712fa36dc22186d50da20a34147804700961ffc13f85f4803300640098757018f329c4ee40198066027c009849500321d5c2ba80c701ea07ec21e83a103da319c18d84af054207245d0867b082e361a0f6c945121e316411140f592f224ac50183a11742108462c895e818f062406384af1c422512063ce21140500660098757003207ec3408619194e07844938073021e375a00cc0130aea006471089748033004c2ba8e210312004c2ba89450d5a00f44ae826115ca010c00c403d95be229440282e4806700cc4eb89bd11a61d5c4ee803d162500ce0198013013e07b402782ad092a07e43ab85750426031c1198245049608e407a81ff015e25d44938ced12ba1a4c08783c909de1ca46a040f591ca27c450180f51321084e4c080af1391031e0278687018e1a4c2ba81ff024602bc01a8db709ee237c3ff889903ae079c661874510a21b546788c110a5a158a0ffcca71319031e47289f1139e031c50141f9809e1d5c2ba8e21131a048c0e941ed813e07b400981f90eae07ee653897483f30e84009875703f2004c5d08389194e33b20fccca7124d07b60098189009e15d40f681f9046600620fcc1dd0d0e013c01c811903a507b63ab89750bda1e3a01cc73107420f941408443144a0b02019c013013e00cc01c89bd11a6261409180bb9e5a1fac3f487ed145e1ffc456874510a233bc66186ff0ea100e6009820b0d0618640cf80bb0072302c4b188c9129e2454653810f084213bc4c68581150624d4299826d08bd02ee027868308aa114c4c085750175067e27f84fd1c66261a01cc0391816231c0fc403983ba013c01c89871302231c0cf403996b6289422140338416004c04f8033046600e44b68957074234043ab891f1daa27720e9c1dd1b6d00e6009809f0066082c3ab81ed0d0600e400981dd03a62f5c46f89c903f312442ba8239049607740e9874510a22d3432086d5103e2d641588767023a15920e9c899114a219c4028c8f174d00ce1058757006625b44ab89dd074217b42b98e1f03a6247a019c20b006607b665381e192ea249c67683a11741074e2108ba080671a0c01c85750066114c4e485cb042500e627f8d8f13d100ce0ee86830c32067c01c879f0065073613f8867036a199437788208377119c36a84db191506d62ce852d0ac1067e2488575009e1a0c30c81dd17260d6c1b1819f0ba206d43cc87c11aa6052416082851a9506d64338a770cca1bbc6088750833f07742ba804f04261d1c2368899114a219c4028779174e1edc0a482851925027e0cf809e83672a043a38715112e226209ec4910d021864021804700960b5c1408ba710e221a4437886b0fce21745178815115a0efc1db864510a2399c09e83910daa17d2093cd57024d067e21e87570c7d054e41085d30c36054c424416f8a321b9c66c40018d0e09245408a670e8e0e441c9846d114a000440287c70f7a330c14a41539b9a24746c240938492046c0278dd1025222843688491012620842ce8e8e81271a1c1248a6715021d1c1c883931132391413f809282531c5479c8a810da2167c410411b8d0e119c36a8a74813f027c06bc82f12e5027e04f8757002620bc4fd89f903d63b5449285e312b6098421080bc813f004c3ab882f12e6276c4fd894313f202ac4ad809f01ae262a07ac1eb1b6e3bac51b811b0bd6288206bc9f9009e02ba063c1eb007a3bac51b8b930e9e17ac56840bd87960f0c1d28c3c815f048c60440ab8dae346a04fc01313b615f46018b3480e71b5c6e3403582461fa4624892907a9006600981dd1a52034459f814a802701cc04f8233121a10f409280af0b0623ac009801908fa1a840948a9d0cb100660098073003225ec04f8233121a2824597824f1296258403086af15c5004e039809f0466243421e8125015e) (ReplayFast.packedGroup 6 0x7e411141d3849e01ca090c88301f63a62062cdcd1569029e2ba84690a4e2de4699883a812f27bc5b6403987520f34156801513c627d44e98013027212546af89610dae2b7c44c889f10ce29dc42f87510e9e17cc376803914160a4c1508c85131219da01cc6190d02399c5d380b50dde190c11e84670521006601c8c1512c1000600a89e30026252c02785ff141227d44e985750002264c0918761003225ea037c94101890066009838912c210540e98db7125a271c0e8806f0795000600a89e30026013c2ff8a0913ea23a44e983cd003227fc053812112f62cbc0008097116620143f3844302a7330c14a40978aea013c04b811b0d0e04a43a8874f0be63e7c0a986d108da29d2090c01307120ea40d9844314c6048209ec1f500dd04863a885f30e9e004c2ba804f0d0e274c2218db7100220142af8a2f0436048442887450c823e7a01cc961125a271c01c412188ce1b542518d210e89029e00a89e31412004c2ba804f0d0e17fc4fa88e90922029c3cc87ff101e128c25284670242075c0f38cc3027904860a4844702420d6c1b1813c814f00544f18a090bfe124447489d3002615d4027868713ea29dc73381e112f62cbc12980a683c300544f18a0914ee1d442f9861909221a1c43386650dde2e9c142820b003227fc1d489f511d2004c0d981cc805300a42ac41cd8aea013c34384431b6e201408e8e45043506ce4b081d103ba24b44e3806f1a0104f63bf88290a2100fe1d4813d07c500661d483cd0d0e0fac47589f511d2004c600846912f6248c325892d138e258420c80191416288c01c8437086a0db404a81f500ee01bc61181a280731064614869d17aa177c03d8e9910f500662938469180215d402786870c3212447da8bf10946048408e880f1032085442c40158032004c0f58757007207844d3803f039a06cc65386a7139226341ca8761175225d43f482690ffe2e444938dc3021e39dc1e383a5002900fe3538139087a1cc457a803f175615a410981b3194e04e435382ad11be25d40dc820d198a110c220892703ce0d546e18015016e0a3c4ae83650dca085c56c833114e63de4032428f8372110c0f38441198a08341c788df026a0d6445582430ea21e942f9816d1586093411d89ca83c3078465381cd036604e44e4898d02461d844ba8307051e0a0479087fe851f09a41d183c3082e0b920f0cca703c1084e3538af504d234a42a8811101fa118432c41e182721a9c57a85690e622eac1c0843d007e0ea40f08975061a1c84393862714e60c7421b8385012a084c4938dc3051e00540bb80cf07ba2e6c059864d0e1d084e0ee80df0446110c1198212863b0ea41f183e1038a101c2068b49062e09943728ad91e7e1c3c0568522861b2d4c00a85330e5a1cf439f8f431e8a0ad6371865483c309a4694811101fa005201cc7570032004c01c81e0837308341c787ff196a06e20f0c2b5092a078215ac69f15e90a367a182478e7e29920e6c5750ae6277201cc75703d600640098569092a07344d3803903c303d415a872f0d1a1894339834f0dda31e43a786cf133500e607a8731092a00e434686250ce61bb412381e103661d3c45988050fce33546618443147a2d0446f89c9098e2ad20f0cca71f16078201ccca7051a1cc44ee89751406013c342803903c20d745518c4280730e84027873103ba2e446db88050232086c523803907ca118c1a68233151a0aa20e6c495039a0ac42b48139061a3c62158c72f0d1a1894339834f1a82195c32c8a85075e0ac218ac73f0e590c360e682b5994e27744c68c0b14050ac6360872d055f1cfc7a141cd892a15a439881cd036603d4146868d0c4a19cc376874f116620143f38cd51986110c46f89c9052b06ec55a428d994e06cc46f89c913ba280c2488685048a094c37882890579094e0f381d7009e2ad43bf882903761f9450a87db113e128c252874509be1442122c685009e0914053424783ba29e20e6c24703120732123c5691902091a0e6cca70399091e22187ff10061e743e18b0f128a27744ba804f0a023e9c5c2423f8bda231210bc265148508360ee80df192106e61c787ff10021fd453b8a13145e0fbc3a88a3d0e8a1d1c0dc85a501a60832057c1230fd209fc057421390060b643ce8c9a83d71d5c009882f194e27e20e6c975124e105c6238c77156225220ddcdcd0f62034c5e4409783ba037c6e88bd10296091c04b413d838a140a063c1dd01be0f42019c0330aa9027e08681ac81272b7c1b088a51dd21db200cc2170032004c0498757018e15d40d9828d08ae11644c0838d1d89024e04984950032004c04f8757018e004c2ba813d0466093c0d98ca711be25144ae86ad06f22fe41688a03050212443408ba7057a21c43788805162106ce65b89e9116207ac27c413d802604f465389c8827b088c2ba82130e620ecc29c8139087a329c4a289270d5a2eac147813d14060a845fc867b0cf21bb437b866f0e4e1ca453c800513c20f840e8827d0d22361a09ecca711be088c30c84910d0206cc03981bb12ba07341bc87dd0ffe203c09e8dcd0886129441681e70a21084e65b84fb11661c546dc41f9847e094412781dd01be110c4008a13145e0ee43a28851169a0e4c12940938032004c0498a5f03f227344c78ca70ec107e652f81f9009e1d5c109828d994e092e3b0898c83f3)) (q (ReplayFast.packedGroup 6 0x4861e3811101fa220c14c86a3136103be0908539002a03bc4d389e30026252c027800113ea23a44e984950aea063c4b0814b125a062c4bd81b9071e110c6778cc3156a06ec3ee8a150fea29dc44f83ed0ea21d3c3a387450d7a138c608418b87423c020a5c0130aea013c4fa88e913a607745c88db70ffe2004401811d0fea29dc517879d0ea21d3c6a9814b0be61d143a384e30d6a062c41283f107de087c3b7418f86ba310c3ff8801100629dc3e88a2f0f3a1f0c58987510e9e17cc37681cd031e086e3a287471be6138c4104121802a03bc4d380131296278c4ff886d125a15ec027800113ea23a44e98139092a165c0908961043627f44bd421b8dca149c4a589e304de108468c83cb141625dc0688c55092218a432d846310661512090c0150026252c51c8a0513c6013c00089f511d2274c1ae8c430ffe20044018a77145e1e743e187510e9e1d143a38df30bce17cc37684e3042a16d40e688070242074412186151cce1c24505829317dd04862bd8b8110ea03543b740ef802a252c000863313c627d447489d30242086c4bd80ef125a0ea4009804f11d627d447489d30aea329c50285dd046a25841fe8eab047a07440fa82451b6e10d41498cd2847b0ff420c81ad13be2d7211acc4318a63e4c110880107220e4c2f980e3145e1dbc10a8744843700544f180130aea0ecc1f5804f0002086c4b08b4b1e5e07740688acd0885086e00a89e3002615d424a804f13ea23a44e9835d18861ffc400880314ee1f44517879d0f861d443a785f30dda07340c7819f1259063e1ae81dd1aa610fc0a5811d0ede08543a585d1031e209435e830e842b1b643698824839b08d466e82bb0cfe24844bb4121802a004c4a589ff13de24b44f1857b000223ac4fa88e913a604e424a8597024225ec61080e7118616f42e6822117920efc4b08af3103e08cc20c86e511a21d1435986b50e7e1a7454a835516e504860388013129627bc49683eb11d627d44e983b316960d7462187ff100229dc51787510e9e1d143a38df30bce17cc36784e30b6a201c0908437086a02540fa85210c29048620b83a911d627d44748013024230a40e88243039a1bc407c80eb1415083639e896a83f316f42948bac839b105c1e5891102ee2fcc0d3873d0bbe1a72090c4170af6252c0278449087e200c08c879d170203441e5891b1221029e6538a04800300540008a05012f329c0094029842e0ff42f0807b180a0482000c015141227d44e980130bfe00044d38029012e029c4c9813f872a2ea4094c7eb0fd21fb43fb8a2f0ffe22b41f788510e8a1d1c5c887510b4a2e32053c029055a005400089a7141227d447489d30026029c4bd81b9071e024c08dc443198a11040f38365066e0ccc330874e814f00545048001134e00a404b89ff13c623ac4e98013027210f41d080a701e2258421286d715be22fc2ee810f1132227c74283c714ee217c2ac823304ce1d443a784630916192405a85f309b2186c68340a786f2029a078ca7b1eed029e1d08261078e044407e888317560a6438d82cf0462019417480850872320c5624097855a00544f189f511d2274c0098097132615ec2348d330a92048c2c78039072e33145074097802a278c23482ad13ea23a44e98013012e25ec0dc809319522cc4662844103ce22ac4444097874200544f180130af611a42a4892d1a660ab44fa88e913a604e42938d310b6a00e46628443088207440f38355012e282c1498c6705421a5c50881c5190a39cc03280a50349025e340891309220d943788335057900e629387ff10021fd453b8a1b145e34343a8874f155e2b7c2fb80d501ca0e7a014c01513c617fc00089a71296029c00989d311d227d45048039132603c44ff838912c2013c04b8575024607740148c37125a349c0688421195503c6343857b08d204fc46d8d330daa1b4456340a79412004c4fa88e913a625ec59781b9071e300408d820d168204a46628cc308823ce43ee80f10da21fd430e82a507d900e600a8001134e2824009838912c2278c1d0803913fe00a404bc9f511d2025c009402983a2077449684211a021774087887b035a14cc01440978aea013c2218db70ffe200453b8a2f0ea221443a3859d0aba34340e64039802a2824009801513c615ec4fa868708d223a44e98d33111a29dc29c804f0272165c29387510e9e34c42f385f70b6a173401c81d10c2a142425388191022201442e8a2f19862cdc4cc4039888636dc402821a800317fc00a89e313ea274c00980010072264c04b876112f5025e0098993055a28241d180a712c2098420a809713fe06cc1e4811101fa28dc44186cf06f217ba04bc0970025029e1d1801313ea23a42f181dd125a105c1cb8adf113e217c36b8913016a27fc1198a548073000400a8a090026005401c897b055a278c4fa88e913a6125405389ff03c224b42ee81f91416024c4b082a111d61a5c10586770dee07d2049cadf049e22fc44c8359012629dc6e741f98026274c47489f5055a029c4ff81e1125a177447586190d02074c4b08419041607440fa81f9086a08cc692821684170ff420c837911d6085410b8437086a0254290807711ba082c0d4421788320ea460a8c290d3908561fe841900f634940d48263041705dc44141f9888615dc53c88010be61bbc509885d1b9a02d436a881e83c3) (ReplayFast.packedGroup 6 0x1a8401e892d03ba296c452880508920d541ae8961082a25ba01ec417185200f462a83cb12222fcc390873d1e7900f6350862904be2fb4044869c807300ec4ff8071007628244ff803912f600ec00980e7161625844e989f511d22bdc4a585ff0ade149c3b08eff184207e44c9892d0b6a20ec5bc846302de00f44d38ca9037228f41c781d703ce11043ee806786ca1fd419983ec807b23ac10b820b086a07d201cc03b13fe282401e803b0026264c4f781230ade27d44748039055a019c5b689a7072a2bc43f887e90bee1ffc4e240678026048c01d89f511d22b7c1cb88990fd23124057866307a900e601d801313de24b44a58389007225844d3842112a23c2201cc03b002627bc29389f511d2274c03387ff100229dc5178d0d0ea21d0c3a288510be6207c01c84730c72342c3b340678076149c009856f13ea23a44e98cef1986110c66280bb0486186404885bd0b9a02ac545403d8076149c009856f13ea23a44e9803d1cc224b463084170842269c4b08adf117e0d6444c88a5113e0d843fa8a77100a1de441a8751088633142f982430f121e9444080f502da0e7463180d500ce3c942e6814681eb149c2b783f11bf20b845e284dc807b0e8401d801313de0e2400c89a70076004c4f788e913a600f405d87ff1002200c53b8a2f0f861d443a787430e8a21442f98039103a18f43208d08817700ec4fa88e913a6000424c801319de330c2218cc50f121db4249888101761d0c4288998817715bc44c889f04fe29dc41a8bf100ce047409d839b0ece11cc557403d8076004c4f7892d0712258421085270ade27d447489d30002126430c803d19de330c66287890f0202442de85cd104a02ae42886ef1bed02465d6888507362f1201ec6190d06149c2b787ff1002201453b8a2f1712342c50c87510e8621442f98476803324b44b08421074223ac00c89c7086a04f41e44019925a0e8400c403b83d602440098757049600042c28013007600f453d8d650e3e0f0c6538fbc812f17b40a54091905e000401d87311866004c09c8bab007a162c04880ab186a073458b40478b0a1a9411a403b802604e4000803b0eae02ac02385850d4a0912023c757002603d43ab803b105e004c04b81ed0026329c124822311be27244f481bb0e8a21443a386d5104216743a88577116620143f38152807700040238585129a000402385850eae086c009803d0272125c01d801301ea07b400981fb0246329c46f89c90176280a0fdc1ff0025035e393862d009500ee352847d097612dc01d80ad079e044403140478026035c41789431316048c3ab80910bda011a06bc03d0002004c09c873118ee0e8458b8c85044a035c1548699186a20bc61e8e42839b30f459a40d78e620e84642808f069a320c52340ab887a18fc06b403d800202ac35881eb0b0a2bd40098757007a07340fd8213043e36ec452403d800202ac35881eb0b0a2bd40098757007a092e0fd8ca7043f27244f4824a807b000405586b103d6161457a85390026329c0098757139227a4500898d0246087c6af8417007a25720ddc89914ee32dc45287e7128a237c4e481ba815700040f5858501561a940098139048b1be411ac47d0d7e12ec28f870500c6360c76840ab81561d5c11a423997ae037c60f42358026329c009894511be27244f48a01049208d4111895d124e10644d3838f024206e454087dd142a33bc6618cc50fea227c1f7874510a2168436a8cf081571d5c0558097812e25d2055c0010eae1aac05585850a722bd400980f5194e004c4e489e914022634091838912ba105410fc9a7072a04a457840ab8eae10f431f80130eae035c41789fb13f2250c055895b1daa1084492421b8e622f4a0ddc1bb15e5084e3a287470d9e16d45d941cd9aca09a475a41b588ea191c11c82e319ad052e62d88cb1b3103c61d080f0828b1cc46a88212824309245a04091905e27e201ac0df1749005669d8a45084231543948b96800300540488993002600044f189f513a612546538a050ec225ec0908269028a27fc0a58961006a1ffc22181d103ba24b42ee810f1a02108467f8d26806b15d4057870d0069052e4ff801313ea274c653876112f609a43518089006a1ffc44c84430e8a1d1c6f981dd0d9e1b64410865d0b363d0a01ac575015e00d42488a0a828b004c4fa89d3194e1d844bd826911d2163c3518a0b006a2e5444c8a608243004c4fa89d31326329c3b0897b11d2252c6058a0b024234644b041218aea310c3ff80350cfe0b0a077c11101fa220a048c01513c6000407784951d5a282c24880130aea0ab431989f511d2274c0e6812112f6329c0a280910296110c22081d703ce086c45588b1115e28bc40a87d70e8a1d1c27181b510421adc35a866d06c9086e733836482971ffc4008a77145e1d443a7874518ae1d1a048c1dd08861ffc4008a77145e3a043a78745169a17440484145994e05140a588050fce110c22081d703ce0d643b688e71b9905160ee80df0446110c3ff8801100629dc5098a2f1d021e743a883b90e8a2d342e881450aba1c4c1854121800200544f180ef092a3ab450581cd13fe004c09c8269074204820e6c0130aea18cc4fa88e913a62794351897b184216f42e68b210e8a2d5c4b0887704ca1ad44ac8c12831f16e410a418b875209a45dc414b908e22943a381b50435))) (q (q (ReplayFast.packedGroup 6 0x156209dc13f126e09040868017119a26bc4d487e7149e031c1df871502a62264451815104fe21544d6858508fe156c2da80130bda15cc09d856282a737cc6f04151809e09043f38bb512fe1cc452783910e260e2c3e38017119a26bc4d48899113e29dc42f8141136e121c0a589b90d0a0b04162828906be32cc6e4414b8d3e189457481478dba1b8c1238c5e82831a1c6a2413f8d5a370c4db86d715be093c44c88a5113e09fc3f3885f14922ed4389871512fe01cc324873115ea3b742b489ad0bda12742b0409981f6026209ecd0f0eae172c5eb8125114623e442a812983be004a093c27304be117a090c1bf030d046e08785330ab225ac7a3410b96aa097c139845c81eb070409940f1840e07dc09240e78d921cb204cc41907620262072c5d91db503862ab8f690aa903767a182b481af1d1c41c8a3c81ab096416840c7923a0ee4069803c818b1b5c12780b48177094470040af844e01dc04a40ab81c23262053c05f0971024e0bc81aa8123135c00888d480fb042c13983c880e30e6c577406f852e08c2034c73d1d65019e2da8e80809709341df403d8ece247411d83b680531a8459240198e261922009c57314dd000601d80130002029a00ac5590c523aaa000c03b000200f44bd40018076004c00080150032012c23e89f511d2274c0148899114a1a8453b88050fce19643a78443088208cc19b80c4809715fc3938627033a283201ec019000200542bf851d0d421afc01e81db033900f650684970a6624445aa4029802a000400c847d0afe1d1c3a285b50d9e3c0c50640198bfe005429c803b13ea23a44e98001002610f4504801912f6024c4b0802913260e340638127125a00f44d381b90252110c2208cc5113a079c4a3403d8bba15fc47583fd08323aac5e689d108fe01bc22d40298076004c4e988e913ea282400c897b0126258400080150afe00f40f0892d0052269c0dc838f023500f601d801313a623a44fa8a09003225ec0498961000200542bf8b2f044624b428e85dd0052269c09081510fba074453b8d150c2900a62ee88eb00520ff421a8eab03ea08f200cc03b1412006401d8993007a258400a85ff0a7227d44e98013007204fc4d340398746105453d887b0785006601d8a09007a258400a8001003200e44a54019874200ec01e8961002a00042bf8067003224b45478a550a6621ea00cc03b002a00f400c89a7000215fc47489d300262e443ff88010fea29dc517874f0e8e2d3442885b50ba2012c73380690ea20d8c608404b93a627d440f86ed11d623a4505881d19f60ce402583f107da14cc22f816907363072033c03b002a00f44b08019134e000429c89f511d2274c24c8013084224b40ee8b910ffe200440187f514ee2174517879d0e8e2d3442885d1103e1314412880b0f9a1d3c03383371a0e0d8c30c86830f1206d465d804501ba0502033c001007600542bf803d12c200644d38013084224b45c887ff14ee1d3c3768801145e1d1436787470b6a147447580670e1e0c5c190851500d2282c06b8cfb00961c8c29886cd0d3901a601d80131722200451787470ba2274c4fa8851169a13143e6881f1016200c3e1885d0ffe29dc3fa80150a7223a400084990c321a0c7338cdf0369019e01d80131722200451787470ba2274c4fa8851169a13143e6881f1016200c3e1885d0ffe29dc3fa80150a7223a400084990cfe1a5466f8a0b0c32399c0da4019802a00ec01e8961074200042bf80130272105400c81b301e206242218801145e1d1c3a2851d0b6a1b3c03385ef000e096c177837f065a018c03e870b097d019e475804b0e3a1c8c2998f7d187100f601d8001002a15fc0098adf113229dc2f1875103a207742f3892d0a3a3c7a01cc2610d5e0de41d083c705a2044407e8488802b00ec4ff8071007600e44ff8013007a264c00a8c6512f5005601d89ff0072004c4f7892d00021a84033801512c1019e01c803b13fe004c01e899313de27d44e98067134e0e5403487ff10021fa43fa8a2f15e20fbc3a387450b4217346754069807600f44c98067134e0e5416f801280cf00ec00989ef125a105c1d183c3188e244201ec03b13ea23a44e98013007a269c034897b01ce02ac65481b9147a0e3c0eb81e708821f74461806680d300ec00989ef125a000435083a100d2258469d826f084231541e44069874200f401d801313de24b400086a111d60c14034894b04d20fdc4ec83c701121c6c0478c5505fe0a641184069807a269c01d89d313ea310c4008a2f0e8e16f43a282150f561ffc53b87f5002627bc47487510bee01a406a80e502da37e43b7406998861ffc53b803b0ea2004c2b78801145e1d1c2e68df310061e7450d880506ba000435089f5152e33340a38069141500f601d801313de24b44758001007a25ec048894b0156258413286e516f62342055c0130076274c47489f501ce15bc0fc8c210b9a02ac4008a131436199c5b7883c8157110c22081d703ce0d6442b876d114a1f9c41140918026039c01d89ef125a000435088eb13ea23a44e982211186258441e86e50466304c468847b157100f601d801313de24b400086a111d600f400c818b082e10d44a581f51886200451787470e8a16d436781af18aa0f2c0d38177122100f61d4851d0d4200f44a5826903160fdc49686130d9e15bc2938bae807b) (ReplayFast.packedGroup 6 0x259c05f89b718260224521854f01b33d0c3908ed8817f265447c88cd135e26a45878099871e1f7444c8a3d076e3a540718e0081171cc447c887307561ae45d58a89137224dc14082250d0a013c03e8b0d136e1f043fe407398fa259c4ca838f03120c1446689af135201cc06880d901f6035c1dc88730b8e1f7450a820f0fea29dc44f807d136e214405f8345126d01f63148a4280e731f44b38995071e01cc03d807700fa21cc0458c5f0a6217642aa408b85e21b7c0458a81076e16d43ee855514ee374c60c408b8c5e08cc7068a4306f2295a03ec8cf0a6615544f085b50bb20db404a8a8118be0bb47794073932a0e3c46780730a6615544f085b50bb217841b68a8118be08cc36f832e80e726541c7887300fa16d42ec85e11502317c11982f10dbe0cb200bc01318fa259c3ab863f024a00140868079002e01ca03ec555035a06ac298812080e71cc476e894d0e761ab434f87030e160cbc19589031f621cac5444017802e004c63e89670eae18fc0238995071e0494687873111f223344d789a90ad21ce42c286f9135a01cc36786e50e8a26dc44c88a511461fd453b87e710aa32cc0d983b703862702039c079021a23e4467807300fa24dc027808b001214c42ec8559035600bc0ba8e24811717b41c789af13521acc5a889b909222d7c3428b0d0fba203c44c83b7094a1d1c3a284db0eed01f61828aa91ded01ce0868005090a178427a88b7035a146c07a8ac0808f1cc409283a907fa106404c811310e601e40728047090a178437381ad035613d40e2808a808f233c62f88910e7a1b7c195837f1115004e023801312fd011e03980468027011c3ab812511f2004c4a98d0f00fa26dc0948919033e075a094cadf1146215409288f90b9604a203ec3cd0eae049447c8013008e0e8c687869f00fa067c48c813502a2161437c83c7135a09a449b82b1037d04d60688135114a1de46ac407d8eae049447c8013008e0e8c68789b30156246420b807d188e2ac44394135821e044407e891910e6172c44a81ae808f1d5c09288f91a1e011c08dc09712fd011e3ab89670c7e049468788f90026254c1d48147028a10a409d85ed008e26b424a8c59136e046c4dc8491026a1c9c314887301f605dc06781190bd1051e398863f024a23e42be8edd1359051639887570c7e3b740a240478b0a2bec49b82410d561cc42f68047136e1b5c56f80191132229444f84630fce217c1db83bf07b21c5406889b91962123a023c58515f61cc41d4804708fa052c24b41458eae049447c80130752343c31f8953135a12542f68c59136e046c4dc8491026a1c843148e3b123204ec43981770316102a09ac69f0e620ea409a81470ca904d639883a9090e07843968a650a4a14cc7a18c7310e61b7417d86ed1831046e34f87310752052c3128b510519004e09a811b132a254c6878757028a24dc0eb801312ce057c5b541c383d23b744d6857d0a1e2bfa0a2c145136618fc0558967123231dc6238f58828b05144b3801398ee004c58b4145871e2c4c45988ab0fce1fec51783b707da0c243a24135932a343c3ab8125026a23e208dc9951a1e070c47c811b026b31744bf411b884601ce4a98d0f039a26cc0398c59136d01ce398869f0e7615a468783a1038623e446789af13523b740ed86f903ba26b44a981451a522c5c03985ed126e08cc12f82730236013c43984630c9e02dc39681e1132a10940c489e103ce26e45a886730cf23d0c3768d870502166c65183e3116622ac45881190ff61f1c517881510aa158c0dc87150e8e1d142e38135057e127c30581d91a6d079e248868509462c3440741e18e7a0aba08dc25f04e621cc2f683a10ab2078432a8721023638ec48c41e18dba23f43268c5f0b521cb20eec0d9022203f42a88a8d10e5076e13786e51af634a2039c1d70a4a1c9c39c85691a5208cc39883a10386233c2c085850a663a144da89ad024e2a2449b89b7044a1a1c439826d12a617b40398adf0c3239ac44c41d7936607365b28d0e82a3087449b81c311f2233c6b48ddf04be09cc43985330aae194423e8af502a106fe60589b8815702ac41a81bb913e2f5a0dcc5ed0acd06d6120838d05161f141db419d95760fba0b7c38f149105b617988c1065504f620c8b8305d63c1200cc6d715be229444f87e710be00641db411387fa0264086887281b3004c4b3813d136e00ac119819d04ee09ec5fb816d022605bc06c416d841e0c1449b80d1119a26bc4d4818902060ff447c899517c21f7450a87f514ee227c0b6874710a22cf427180be82db05bc4da40bf871e06cc65985b90ed6131441287a90f9a0b8c3c483f3009207a40b680bf0fbd06ce1f683390e9d06764dd81c31c6e04f44db88f90026259c119819d01f608e448c419d8026259c01580d1046621cc12a89530dae3bea09ec02b033a096443980fb123204f44dd419d9376004c4b380d104660efc50a889f033a26b40e1893711f238dc068801312ce08cc1df87e50f421804708419d937606744f9847d0e4e14c47698bed0dba317a0cec69f1375062e390862706020bf41a48406802700ac07e887304be096c4a989b7021e04240b788f9136a24642e586d703be1d244518855002505be3ab89ba82a326e4788897e827f132426a86ea8277043409d88a515be1d143a389b70d9e16d434f84871da6)) (q (ReplayFast.packedGroup 6 0x2ee19980ba80e30ccc038413b866604ea025c333009508561998214873f0ccc50b439d866637221cdc33319d50e661998a8a872f0ccc4034389866620921c2c3330f110dfe199878081070ccc04143778666207a1b7c33316390db65f389fe86d70014007827486d3125412942738b5e16c439642518002254a0fcc26909cd03f60fc833901fa11f410e8251097612dc13482730212393a1b2c1f9039a2c9206cc33301b10d8e01b876281bb132406e43318d5e0cc21b0c5d90c5503c604380f086bb1a8c59c40b18b0e02c21adc5ff0b250d662ff859486ab17fc2f243518bfe16621a7c5ff0a450d262ff85f88217183c08543458baa042a104c20902150d0e308810a86831474085433f8eb6042a19ec60d02150cee2c1810a867315fc08543378eb20c82199c33306410cd640a81b886671d644fa433187062f6a196c6a1063a2c92194c38b071e1cb439f89a68643000409440bb817621da18ec47d0b0e080a18dc3a108360f1214bc411052e0c92161c70305850bd60fb829d16ee2afa0dfc2f5037d01060bb8040817f0e3c3a380d7150222643f487f514ee02fa18bc38f035a068c2da8165185a1d1a187c6a115a50c3620e8ba0840b08143dd430b86823b2a090c1ff07062f8c148812086132cec5fa42a38c520a8a085c10b14090c1e23e8d3f150a1562180c533024e2a1208ec551078d042e0008d0e81fb042c07e8250820b0e84082407180e2047217fc71d0e5607dc1028431051d0bee136840685eb048402d829085e3113416f812f07bd0bb6097809483072ff410f40e58de20392037c3af05ea01ba0aac00f05de0ff40c14003800605520c9c0030325031e00180c680fb000c03e40e9800603a2078c00301e105b6001816c824f000c093413d800604f2055c0030155036e00180da815f000c05742e580062352019c003006503ae00180ea85c3000c4ec425180060942046c0030119092e001824a83ef000c0fb42df80062ada161c00319d10afe0018dee857b000c5c142bb8006353215ac0031ae9088e00182228563000c1c242af800635a2155c00312a90aa60018b7e854f000c3da42a58006116a151c00308c10a8600184d0853f000c269429b8006117a14bc00311810a56001836a8523000c5fd428f80062be2146c003111d0a16001881a84df000c576426d80062b22101c00315390256001809482d30d0415340758006106427484f100f205cc0cb8b7f09e60cbc10182eb08020ffc03a8094814f3bb44bf400d8d5e147c053400b81be2872001c8eb001a000c00580011ca9052e32f8168824304840a5410b8216052a01fc65f007d08be117814a84d72d440a540eb81d6052a133cc670295096e18d814a84a73ab40a542518686052a126c34f0295092e1b7814a848f2f2c0a542459762052a121ca230295027604e814a847b2ba40a5423b9bf6052a113cb950295088e404814a844333ec0a5421f99f2052a10ecb550295086e14f814a842f0a6c0a542138546052a108c6f70295082e37a814a840f18b40a541ff8542052a0fdc697029507e6347814a83eb197c31841ed8cbe0aaa0f5c67d0295079e33b814a83bb19d40a541db8cf2052a0ebc67302950736312814a838b197c24b41c38cbe1b1a0dfca11029506ee345814a8357197c39a418d834e107c03f4149831a052200cc24f003105560fb8155157d02ee05d881e8327064c09e4017802e0eda020c041034d06866e583be833f104c215873682a7015473240d585320352063cb83027a0bac0ca832a8097054c06380e3009501f60688107077e2a7450a807d0ca903a623e858701d100d62be804f0069063e1d38aac83170e8c5cc414b8296282a0b4c3a1001e04b463d83e28297052c21e8e5882a33444171409f80f2027a0a5c0011371051e36e86e3001105167048ce282771d1c0c78744826b034c5c34129802626ea092c38f10b1014e135805282431a5c5e5831a81cb3854072411d87de0fb40b381691875046e38086d715a9044e21e8d0e81cf2e9c51680b481cb32b43aa40d9849e011c1de846708da1f745ac8e9e817f06cc00d8af11e3a0fb43a780b904223112055c47f08f23d0204ccf390e262eea045c38d0e0d01f644f889480e70e341db87dd0fd22d9a023cacb0779005e50a81ba8027343c3ab812511f2046c3ab812511f2343c0098919015626cc0ef85cb0e623b744d6857d1c99004e3ab8d0f00261cc4182812511f223344d789a918fa259c31f8047132a005c05f80d90e7216144d685ed011601cc119807d126e2aa46e187af1ce626dc4dc828116522c3408e809881b31d5c6878013002e02fc63e89670c7e011c4ca81250e620d144b3893700fa01cc47c407d846609244db869f182601f47b540bf98fa259c31f8047132a049439888f9119e14cc1d680fb13c20db40398233017e15542ec81a10bc2317c36f83290d96039a05fc12511f21cc463e89670c7e011c4ca853301f601cc11989e1016e23344d789a90e7217ec587889901321d1c4db85b51826022406c8a4280e70e3c46689af1352039200bc01318fa259c3ab863f008e26541c781251a1e1cc447c88cd135e26a400b80730e7216144d685ed011614cc07d89e10bf602fc11980e595020edc2e385b90fba1f9450a87f514ee215444f8cb30366328c0e18cf30e8902fe29980b718fa) (ReplayFast.packedGroup 6 0x10e033896112f624341ef811901860f843958eb104c60b3c0218021004a03142ab8569067a386c496841f0bc217647b88ef68187019c4b083df121a030c20f892d01db0cfc06ac5731c91030e38e845103a2070407a8c83018615cc2f689970b6a15547378351096612d416b40c38e3a0d0c085855480cf25ec4868305022a2824033842b1d521ecc38c8beb125a037c1d487b30e3210341ef8119121a1a8c1688e7305ae03547b6804301860494032847d1bca15a40768338824b0d2c04380b305fa3b5c3874067822a282403382910d462f8c19f82d101aa0d4458981911eda22ac4968533022f28bc6d5803280cf0f7c08c89a7022a28244bd8305121a1a8c1688e7305ae03541198f6d1d6214cc1f0871b022e278c0328575092202a4228833f084e0d440dc803300ce20fa08bcb2517da11f436786dd1cde2cf400880df0bb224b208acc59067d02d64a583330136023c486811504660984134853504ae25845048619022e27fc6a180ef0a6624b436b81250e92227c451885f10aa192405a846313c6155c19c85ed03be15a452841259a8624b4090c5cb067d045e4a58333022a14d41348a0904c22584047890d077224b42b78e4a822b0ccc1d0894b01b2023c1678117078e032c1d08c550042045406183df08960f0a08bc3a10786001c007894b0666045c2258ac4822f03644a582cf05a2023c09980850d5e0192076c1df028503664a583830665032e0778d28818b3ac445b802b13cd026e149894b03fe023c0fd809b07b20de44bd800113760484753824705a2278c1b483e5190a125450480cb03ce1bb419f85ed06a21d5448188ab13fe0db450d8b4e8137252c0fd829303fe026c1d082671d1a0ac4168853501860ccc1d0825b08962c5a04dc94b03f607fc0478001137604841c182d11ce60a4c5d5849504a609f2047c94b00060cca046c49503d501be007808f0e3a384c06781c707bd01860b581670731015601388dc80071d6404689e300de07f4001810307e1000e0378003011a278c4ff805501363d9a02ac06f03fa06fc00180551eda282430c82ad0a6a25ec04689e300c208cc0a68373025e0b7c0cf89a7071e036439b80c5083e25842e186d70a79036614883dd17c50316037808d13c601840fe8163080a0dca037c2ad0006015429a897b1eda28240df8619046624b406289a700de27fc29380ed17c204943ee406f800602344f1853900de026c20a406f811a278c2c3806f053a0cc2062c055011a278c00180c501b6220c06c802b0b0e01bc6f2838081b3000c02a892d055a14d404689e300c2045c06c814d957e07dc0ac40d993fe149c156800300aa14d44bd8119067e22e42f6856b1b12158a062c003011a278c04dc2250661015604689e300c2003c0968abf03ee01540ab8158811b000c11981bf055a026c08c812d011a15a43ac8535092225ec7b68a0901b227fc19d814d110609540628960829b1d64001826312c202340df8233013604642b4812d1eda282406c89ff06760ab429a897b092203160dc883f10ba031206cc49117e23a2c638408d813604bc0a780d903ee0a74046814f01b207dc55e809b029a0bfc0fe8209025a000c0df82ad0a6a24b44bd8491093217b411589ff0d46240a0a7c09b025a12640018233037e008c02d82cd029e0a4457a8eb111060a3c12c871d141239ec43189fe81b30cfc0b18759037e000c01580d1013604bc16f812d023208cc1e682ad13a623a42b88535110612444bd820f04aa096457e85ed03722584504867f107e210c30c8b2910ba1f5c32283190cca1ad437880d907260d8a04dcabf03ee07bc0b0833f0eb2000c55f81f703de056424c835b0136095412c8961040b316450441ef80060b1c02d829107bd01560308aa102c1000e19f800300aa0a6414e806f0eb2055e5b2841480df07dc10282ed02b9015617882cf00b60a441ef812f012a053c1d5828f078e04b4398871d0e360bd422880550006220c037823105d20bdc213801f13fe03840f7401f96ca0cfa001c003153e2d945504003867e000c148844d00b60b3c16c829907ba1ce45ce809b06b5000e19f81bf07b60a040018119025e055c16f82d90e72278c2b48491003e0cd4437401f85be0b6439c8ba70d462822001c3db05320a7414083ab067e000c0df83e30e361c7439889e306b6124404d8159173a015416580951106007c067892d02fe2f5c1de88991d7228221edc2f107be055c16743ab875610041c182cf05b20bd41ed816102b21ce420386a90812105604d89fe881303447b3884513c5101e39c83ab07420cfc4bd8a09013627fc7b3892d0d5e278c5c58b2b1bd910165db8a9e880301543ac8eb084973ac411141bf849606fa183c6a9060d0a6e299829a87ff1f9c5a043739542306a10dc37303f6086c16843fb870611421fbc58714190fce0e6865687e301842c3816286e31b5c1b843eb892a079a1f4c1f702c5065e0cb813c86e3093c04c42d58d522b4a079c269000e01540a9810505aa0dc40f6401f825a03cc41b89e10129007600f801d077d0f461368404879f0f441e743e7892a075a1ecc26103fe07ec6d343d582022df21e8c75913fd0f3e00089b28783021c1a743bd81123d221a2c531068a28321dcc41d188d0ed61d082930e590e9e06e801102f21764785403b8076004a199c0011375)))) (q (q (q (ReplayFast.packedGroup 6 0x11a020c041008d010e182804285073dd4023427d8636011a13cc9eb008d05560aa804684ef0c141b542759896011a121c243008d0916122804680eb01d4023416d82da011a09fc305027d09c61828a2684cf0d7402340398072011a034c069008d09965b0804684c721ec02342618d22011a12eca4b008d027604e804684b70ff4023425789de011a12ac893008d094e617804684a3212c0234181860a0602123cd01008d08ee15a804684630dd4023422b8552011a10cc3f9008d085614a804684270a340234209982e011a03bc077008d07fe18f804683f70bcc02341ef8646011a0f6c6e1008d01e603c804683d70bbc02341e5860a09e20efc30504e90206182808080ff0c1403f41dd8656011a03dc07b008d074e374804683a30c1413b41c7864e011a0dec32f008d06e61828426836f1b7c02341af84e2011a0cfc37b008d065e20f80468327106c023417184d20aba01ac1df006905161758046827b0c9402341278e4e2f1c18e4115828a011a063c1091786049c2ab408381060d9a060c6e5008d02fe28f805d097d027e1fe819704020af409e819305d605dc0ca829701b622dc2ac872307a101ae1c3870e806f005c05e402f805e00ec3ac802f805e282400089bb022a011c34389e305660a2c14082ad067e00dc04f892d002e25ec00089bb067e01ac43d8aa480d700044dd806b0147025c486409f800226ec208824306fa0ff404f80a3015e1a740bd873f017e220c03c832f0056068a05fc41107622fcc17d842f085a294c348895117ed02be208837d00f62dcc0578bf701f2152a057c37d08222dcc03d83fd1106036c0158d6300ea068a051c001137602bc36780a2813f10441be809e815f104419f837d0b6a172c2e1892d13fe010404fc0c7057a113c37d835280830ff4755809f0082220a035c411155500de00089bb005e282419f8115008e274c159867f05160a0c1438037134e0e5403580bd12f602bc2da80a30c6a1b4436a80bf103a0e243a787ab0f9e22cc45582e30fe61fec3c183f515e2030468940bf872a17ac3a888ab0a5a1e0a05ecb41017e16e40e0406b97ae22643fa8a7700d502be00089bb0836269c19f837d05160a044968c5d121a0d1c266810103fa0f5405e81dd047621ec19181a7042205c40574115805e28240008115137502f639482070fa5028e00089bb160a0cfa00bc38d002d00be00089bb005e0cfa021c40f153100be0cf859b09aa132414581cd0c6600044dd89d305720adc159867f050e00dc0dc8a45008e06f44d38043125a10740178b0f11321d2c2da85c3017a27fa017c92d039a19fc52280470c66274c36786d30db206bc11e83f306ee27540178911102e0e9c670868880870e542e58043042a1b4c36c8377103a205c3a788b311621fcc3fd868901462bc41f781b70709010e3a58899114a1fd43ea8043062506f6207818112222a920dcc9d312f60e3400b892d03720edc2cd87dd14ee07040de89a68383285444f87dd0fea1fa41c687470e8a2bc40dfc5c7073506f668a8360837325ec1c689ff0b862a020cfc67f05160a040b58161839a3dbc592816082d73e3c0b3c001067e26ea0b0c23d1e86082c1f541518a6228320a7c25d008d05366be8b090e5614cc29884f105c9050e59d8b40826724441e541258fc22d0208fca45008d02ce1328046815b0d3c0598087015a045e57e81ec81b303644bd4111872a0fb2085cc13008d03d644d8604809b01341bf40e786fa011a070c411008d03663ac800112cd0236103821305260884046405f84b2017a05ecba1017a349c0878e9681970d442ad40c598ba264a061c00d132502ee1ca83ef193a1d4205ac10900ba0fa204dc47f0222155a047c1cd043a2c9411986cf1e7101c619c834480db047c5ec85f1037901ae1ca874f03660fb435e821902a1019e09383c880bf18a416a405986820ce407e81c50d7d015655289a680a70a2c5e7404792c21d64128404380da01ac1ca8070801b0ccc19f800d1296010c14c83330136023c2f6804701963e3a023c90d0ae60714140823304c20b1c164826912c2282436b80e713c6011c6a18e3b1259011e1ac81e4801b252c047809b01b20ccc021801f13fe25ec14c829d121a011c351800d00a60cfc06a8055125a14cc6e1888280ab24341a880d5125a3aac15f80e10066269c04485b5071e08cc5404053921a007c023800d0d4627fc14c8291067e014c441853306a217b406a8751125a045c455400d85320164441801f13fe11f4351829d038a00346bf871b061e00a416387050971011e4bd8a09008e0cfc02f8413083e269c4b0838f0e0d011e4bd8a0905320a7419f804700aa017e06a892c80ab0af4228843305220b8402f851f00aa303c13e40478c3227fc4f180c312c2035449682bd1d561144148842b00ee0c5c4d340439296026c06c8333016a25ec02189ff011e0db405d890d12f610ac4d3838f018a278c2bd80f5141218643408469008e08cc03382d081eb1a8c19f82d1046629f2062cbe30521030e34081d281770f7c08c897b121a15e419f406780ce170c19f406793c619fc47489d3141218647778469106234f402385290a561b4436a80ba808702d44a5833301b2026c047806700860a44061833f12c23a442e5892d083e080403b81ad01f63aac75382550585030e2da8e91067d) (ReplayFast.packedGroup 6 0x3dbc1b2400998b20cdc01c80011376002406c819304f209d404f4009866e010c1228a09000e3dcc00089bb01ce17b401c85870cfe00240f08bd71132229453b87e719463644376899300d61c3c11185170e563ac41aa802c801304e400083371376010c14c8197132600240178ace800f0ab40218001066e26ec0238039014619fc03a80310102026c59780d9000e065c07081e1134e172c0924007855a010c00083371376011c01c80a30cfe01d4018808101362cbc06c80070bda04e405780b5132600bc567801700120782057c25d0322078204dc19304e9020633f8043066e00044dd8039008e01d415680a3006214c42c380810326026c04fca7b04e1020619b867f008600e40ab80011376011c03a82ad014600c42f685310b0e036459780811106027c078805d02c5027e00089bb016a264c0178acf002e269c0f080e105561cfc06740818a622f1a018ca090a6213242c382ad027e02bc0ab809f08fe02c404d8057017e17640e880810061027e50486d7055a220c04f80d90e8a22644528a770fce328c6c886ed132601ac05acc41044502be2c3800f015e036405a81091ad612ac09b40af8dae1d1444c88a514ee1f9c6518d910dda08844c940a38a62161c0e6821d048a031c0a88b45011f077c2d482290e5901d61568b4300ea28240e6821d048a031c0ed822503bd01d603a805d16861324319808f0dda084465181f7012a22ac5178bd703c217640818175031a0692047c07500ba14c415681d703ce1ca4103822302ae05a405e8d6b027e12c438740758b0e12ec25e847d0a3e282403a81d70e52088c62c80bc80eb147c29885870dda084465181f7012a22ac517807517ae07842ec810302ea27442d940758396056c5eb81e08073023c19b867f008600044dd8047121a01d405185ed0072036459780d503c21d442ec88b302c20102047c08f066e243402380011376010c33f80a301ce3e842b985ed1b620784057869d0416090c135870f134e12b4254850918ba18144c985b5043e3aac2ad40af88f20a5a051c3370cfe010c02380750409023e19b867f0086011c03a808f01f9024e6a181e0811f1b3c33f8043066e00044dd8047121a01d409f807d0073000419b89bb0072023c4d34039866e00e2047c90d0146350c062407d81b22cbc11c81e10bb2010449d8143134d01d623e81cd043a0d943678f6f056214c406c8329011d011e00083371376010c03a8293132600bc03e833f1412316404985ed0526264c38f82ad017a06440f0819703da243462e89a70486011c057869c83db065c4c98139159e002205ec5ed017a17040f040bd83121764186804081270a4c38f86cf01fa04fc0f681e1032e17640208257048e03bc13181ef012501060f08197132623a44e980d9165e02f40208047134d07b62e58b04823f035448640fd840a3dca051c0d503c101f6149821d06ca08cc367807d01fa0aba03ec365043a0a4c4c9807d018e028a03ec6cf04660aba03ac71d0e36000419b89bb008619fc3418a0908fa2c945698f6f046601d406383f70b0e35ac06c85b500f901d638d8ad3164a1b3c156890d00ea01c41198569035617b408f80d901aa1d140f088a502c324ec3f3828c823f350c0f085cb134636c202ac1ed0505010e15480010cfe0ab419b812912d2073402a83f3047a08cc02180d9067e047c376820b1e8614c40b0822d0362269c651824d87fe22ca116c161055219fc19b896900aa0ab41f981cd0499010600b81e111d2274c05e81970082269a0b0c2a90cfe0cdc4b48055055a00040948043023e1bb419f80d907e608cc1498993194622cc3f38bb4823f0cfc11e848307e6047c1498495051e079a08fc1cd07cd010e0008129067e0aa419b89690cfe01541f9825f047a121c48881cd023e000409482ad02c2010c4d3822d132600bc49f424d892a0932116c0ef0536349c14983b504e616a40c78555025a0d420b0c337047a07347a18161041608b424a826a851f0c2c1478eca845b1c64149822d0d990156154833712d20004094867f01823dbc14a86fb056a0acc0e6849503ae079c149828100a90ace0e6833701b20acc14e42b58d9e073432982b101b21d14159c8a50fce2fd44c9829307cd0ac6298825f01de15642da8b04855f264c06c8b3b1769015619b8993067e17b4567805485530cdc4f1868714110a7653082268533065c073873704ba0a42035c51f00d502d62c380b4852f178403d8d6283630ea418a41078bb20782012c1070362058c1118025178104d609a83bf01c600f214ac33702cd01861f683ef05ba0182087c10f03c109be1368402816b0e8405a822284cb0cdc4a542618a160e6212dc10303c100ce0f0829b006507260cb81e0819f05dc5f9826f0816033c0a281c904c1078619b892c833f038467181eb075e07841e8819f038d031e23e858702122b7406340b5810e02d2109c0c1044d05b60ec839880eb071411a4009866e24344d381fd04b609947b38213110601e40d1817b00ea00240db816c84270ec40bb8069034601dc03d826d04261a72132c25b1ece2f94132428f87821c3a08ac14f0229080e21e838d014d047608e8658806b090401a402b8182042c32a8ed10056080a08bc11705ad0a365a089a6850f1a8c0444271866e220a009c7590025027e13884e6808f027c02340af815e)) (q (ReplayFast.packedGroup 6 0xcdc03a403f885607240238731007d01260c280710032003c04580d90492007c3418049013101d600c808b052a01f404d8046809301d400c800f0116036414a85c70b720614038801f0d0600140e486cf0da201244d380e7085601042284049830a0ddc03c87e30eea1f9442a87dd14ee1fd4124829519660e3c0d98399009217b416285730141011e0e4842b0412011a00fc01f079e01ec0388185001e001400c808b01b2092409289a70032022c14a808d0d9e0cdc03e809a811b00640e4842b04120cdc023c0410392011c073805903d6100c07081dc80f702c40c280710032003c04580d90492001403d809900ea0a542f6808c80f716d4007829300e2001400f8019030a19fc15483cf00ea022c06c8249013e2c6c046807b04861d4412689a6811b0a542e385b9030a1b441bb8751114e01e203dc01f079e0aa414a801900fa026c34e80ab00f6358a03cc249034228fa038c00f066e003202ec0e70392023402381b703f6077403b80dd04dd011e046817b020e1a72007c005087a003c0534041839204c4085822b04da02540a280bd03b9003e04b8294800b01c402080190392040c00182150162096c13e80e708a210c4148843300ee00840a88107030e00140078046808301c4058825b066e040c00c81c9052a00ac0a4807501b20e34020894b046201744d380790b6a04f40b283ef18622c4a03cce910529017612d833702060724046826d020e01dc04d821902a1010614a80d90032040c0e4825b02f60cdc1568b2f008200dc08380e7134e1a7404d81fb00ba071c12a807904f502c600f83ce813f17b414a408d804204f403d8079016203a434e805d1105022e0c9833704fa09d4077405d8e7a027a02cc0fb01e5015e04a81450805009662d83d68047252c07e8ab30045006600c8294803b1d441ca81110e9e17ac0d98c3e8033006400e80d500e1006619b801d00e20004094801901fa00944ff810f162e025c0a44025830a1b5c00e8d2300e1008e4ea8a9318a100760c883370032000409480fd0936008a00cc337000204a406c8019003a0cfc01281850dae093c000812917ae172c452889f0fce217c02c8bf5121a05245b2805707161c4c5de82230c9219fc154805d0a3e118c54f84be80af06145eb88a50fce2922012c185000204a4090811a803b061406c808b0185006619b801f01b206540008129067e061436b824f00ea01ac56f88a50fce1f540128071077604d4383801906e205bc3e58391003a1a1c3af84c109c20c4c188835705cd00960c28adf114a1f9c5fa8149113e217c380889914ee09fc4ff86d700ea01ac00081290272040c02b8081055205046ff8711198e1c4c2368e870f1a02dc05c8163004a220c0c186fd0119058e2b48a9080af27fc12d8103153e015c0b1805d0495007e000801f0251065606c833701860e343838184826f041c2d6813c817b02f420140f3821a220a013c87d179d008e07e810301e60f1478483cb074a0794011802702b200840a885ab16e104be098812e8233046409b4117964e045a09bc28107ad033e09b80cf027906360798b1682930cdc4c940ff824603fc2ba814880570cdc015890c8317013c07f416981d205a40a1826d03fe100a0c4c10b05f5061619b8a0882f703c403d8020825f042c04a40c5825e03120bcc0b1027905de156800c82eb07341da4173934e38d4038416b802205fc613416980ee050a0b0c4910aea128a0adc10710a503fe2ba8bdc80d302c4034405780ae03fc0b140c5886e03140e74157831206e20aac189030905460d181e0828706a40f0413f834a078209ec1a703c104de0f881e0826307cc0f0407780ee078203cc07903c103fe07f81e0821b04340f0410b84020782081c1fd03c1040620981e081fb10740f040fb81f6078207cc0f903c103ce08081e080f701ec0f040f18bc20782074c17b03c103860cc81e081bb066c0f040cf82ea0782062c17303c102f60ca81e0816b05e40f040b182ee0782036c1d900d901be098806e815f053c0cf40678e56019a051c6a301e5027e1d7815480ab189c02a409b866e3dca047c40f0315021e19b8f6e80570cdc0154081866e278a03ac33711d101c619b890c80d70cdc4e940638996037202cc0df1e65011e13d813d060606f2021c0d9007328744c9402f98520782015c02b0002026c4dd402b9cc600044dd819304f229c2010c1ad03c10056552840f0fdd002659d8a3c800f0cdc0b580010cfe010c19b89bb008e001c3418a09001211f403a80390a7200840e286bf153e0ce448680d503c200ac0148ed3002900ae060802f1edd008601c847d055a01ac01080630b0e0cb40158f6f00b201c2010c47d0042008c0858d3f00b20ce2035c03908fa2d1c04381c3052a01ac02c80c080eb071425c405981b211f45a38241005e3dbc34e80290bc2049c0f08239121900e623e8b47055a031c6c0890d01de071402c82350602156406a80319e760782004c337000e1a0c504867f008611f45a380470a120d0428b869d0a6200246c080ef1afa15642b485b50bda03d2004c47d168e145c34e8341005e03040858029046606bc18e8009121900be06c8531055a0904004890d024e03a45e3808f07ed002606c853108fa08e40f085d90ab2034475583bf0c5228544fb8b24800f0a5419b8043000e00b40048a08805b) (ReplayFast.packedGroup 6 0x42006c04901b20ab4101801313260074011800d134e040400b400d921a274c47480290382009c006402996262c046f1402781a6038c0e0804b007a226445287a70fea01b467340238b6a03c40838a810d3a08cc0b8401d855a034402c800d00e2028450a89f700f5005e003801901960a9c04680170d3a05c417c8147025e05e200bc0ef01d2062400b401380020e0c00381c900c203b405981bd0112071c03b81f500ca0b4a003c007067d00360068042800f0cdc00081c5000e3e3c2c3812700521c1406a4007823e001a008cbd7114a1f9c01c4007800e002621e8012800f0cfc0038b6513fe026c004400f820610ac00e834908a2031414240098056161c12d80c7026622ec6f2814c800f001c486802d012e3bb2003c0070c420362003c9ff000200ac003809301fa043c00485590b6a03c4083869d121a008c4c9828b0246003c4d383951c520f4a007c00101fa043c0048093074606ac07040098a66019a003c00701b200340078071001209040138011134d009e5a08a15113e1d1436780288023003c038801d005e02c434e400f801a009c120800f0b6a03c4083869d002200be03583a9085604043618028801f016401585590e4e14c4007829a804f016401581c9005e16d407881071ee61a740358055053e01e401380690466004609289a6801f03cc0144007800200444e9890d01b2264c4a58007051600c4107800917ea09040da87dd0fc60d5c1af87e90eea014c160804506dd0026038802b0392053c08a80790a62041c367800f0ab2269c06880088063000401580590246014c3f58a1317ea00bc07881071ee61a740358028805f156438e8559116e1c9c39185310536054c02a809901210046357802b0266017c02c8031005604f42ac8533028d0006008803b02262d94000402d81fa31dc58b80f901b9000600083ce804f0eb40b18078803b0ea42158101005d00460b380011f1d003e0748169021604c4136805680030cdc000400b819a032409f8159014a01fa000c3330016274c00783b300220cfc0008003052604a408d8027092a075c00e86ed0d9e266c6514027823600040158587005a02fc2988bc704950046005801100010076088827701d5000619b89d30016003c00083cd01860a4c09480270d9e1d1445287e716d6269c00e8086804f05141e680c3055a0ecc0888277092a03aa000c00b001e2434199833f00c20f34061814513c6013c2be8007066600044748129023605bc03e823308c608e402389a7071e2d043ee87e50fc61fd453b87db0eea32cc0d98e9301060b1200cc089021a032a005c9d30642002c4c98019067d007e08180f7016a04fc3a8807f11662e7452087f30231006600780190466057c5da4019876605bc0bd88a50fce2fd44a58383013a04a408d80ab00c600640a080a705a20b6410d8531042e016c0fb82a500fe025407b812b02fa05ac0bf815d0e4a153c635813f02ae0fea00bc531020203a409b89828017003c005823313262ed40af833e8017003c4c9890d002e002c50a889f0fca1e843ee87e901be04844f181110d9e1d2400f811b0242278c1c18123004e03fa00bc00f002e264c08886cf006e0c244a540378252046c05380890282041c2988121070600dc10b82d300ca02a40528085020203a40a140378252046c05380890282041c29882a5006e02164d3811b025205ec44c87f514ee08bc38c80ba806f04040c0401f8316252a00bc00f02de053c08d812900c201f406d833f046623a44c98037002e269c07d804100b9003e19b8321001e036404983a1003e04240828ba3044634a42078085013e0a6c0ba81870e8205540c2829e830f04142d882a1030b04b40c740059bce00120c1c2a3000905d60ba800482f70a74002406380c6001202ac0550009005600a8004805b00b400240af815e00120b8c2870009023e047800482df084c002411d823a00120b2c171000902ce0598004824f049c0024087810e00120b1c23b0009054e1418004829f053c002414d829a00120a3cf6d0009019e033800480bf017c002414586ca0012051c0a3000905061de8004827b0c1c002413983f2001209ac153000904ce5a38004820b0414002402980520012094c1cd0009048610e8004823706ec0024115822a001204ec09d00090446113800481e7051c00240eb81d60012077c507000903b6133800481c3083400240dd9222001206ac6bf0009031e2dd800481832c7c00240bd97d2001205cc253000902de128800481632fb400240ab96a60012053c6590009028612c8004813f097c002409b8d42001204cc1d30009023624180048117194c0024089890e001203ec655000901ee32b800480f3196c00240758c9e0012038c629000901ae313800480c3030400240498d46001201fc269000900ae23e8004803f024c076890c8023001414981cd0376018c12280c10caa125414180eb057609ac07b812d153609cc008401d8a6206c2007c321067e001406c800f0056243408480c711d2264c00a89e3134e0e5400f80fd0b963a243a586d90da6007442785710bda2c4c74d88b30ff6018200ec7f514ee007200fc005155604ca00cc00503760222007c321067e025c4c94005800a064414a4005864201ac007800500320614038801f0162022c02480d9049204944d380b1055a04e400c803f0d9e))) (q (q (ReplayFast.packedGroup 4 0x265c285850f02d9004e00084910aaa032c009852508c6083c420850b073d005e0008241077e2e943f18a1503d207643ba889f058204ec144838480230004006800501b20f34003890d13c6030c27280111c321e6c3d1401180020f34061890d000e278c027857d13a623a403080e7008e07244d38351092217b40728011002616d43a380d7024a03d44cb88a5003608dc28781d90fce0e72009c019006500460008071029e02dc05c80790d3a118c0ad816101a220643f38a3c801b05dc002c001000e001400689e31326252c5eb828b113209fc433823e801b000400280d913fe264c4a5828b001a00041208072801b0e344e9800b0022269a005c061008202bc02c805c800b27fc0c88001001a0364003804904060e0c00281010392269c009800b0b6a03c40838747015a021c44c870f14ee2ff2005c001028e14cc4c98383026a040c12d80070ab206ac046808b00ea17b4056800b0e1e1cb400f86c50d39004e4c989d305a20a04008c0291626009445988ab0ff628bc3a381bf0e8900160008383026a040c12d83fb022e016c13689a7002200140a38533002616d4078874700fe22643bd8150802700842ac808d00fd0016000811700b6096c168834d000a02540a08107019d004600080610166071c0fa82d0801b0364006890d01be) (ReplayFast.packedGroup 3 0xa040b9400b800e0202002c337067e2d944ff8001001a00141e680070022036400588e913a6278c06184e50ae2004c4d38191001d004e0008d8f0dde1bc42488b5f071e09045b581250fba1f942e387f514ee1f6c1cb819d0099003e080800e8017000400380d911d2274c4f184e50ae212442f68d8f0de21bbc00585cb1c3a03d45af81e303aa0982005c06101ce040c0e4800b08a2269c148838f162601dc45981dd0ff60b6a008c005079a001c06c8011002624344f180350185004e000800d000a0f3400388e913a624344f180c30afa013c272801701a2034c0718351092217b46c78b5f0de21bbc00985b501ea)) (q (ReplayFast.packedGroup 2 0x2d9458780f501ca1bbc1e7884f0a16143c0848a511a52075406e8399029604b40378a9b0b360552006c00b000a03f40c6400980120014005811f0059002e19f800b001a0524000828b00a100360068001000a099409c803f000e01240518183014e0304152810902ca0e9408e400d84ca0524002808f017a) (ReplayFast.packedGroup 1 0x321067e0cdc0008005001600240018265000e25a400685cb0742278c47489d3002a15c42f684911b1e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  intro h28 h30 h31 h43 h56 h58 h60 h62 h63 h64 h92 h120 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3615,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z798,Z4147,Z798,Z798⟩,Z1493,Z2439⟩,⟨⟨(R Z297 u69 69),Z3825,(R Z297 u69 69),(R Z297 u69 69)⟩,Z917,Z1754,Z2650⟩,⟨⟨Z478,Z3949,Z478,Z478⟩,(R Z1074 u69 69),(R u101 (R u71 Z1988 71) 101),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z644,Z4036,Z644,Z644⟩,Z1225,Z2261,Z3384⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3666,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z830 1),Z1543,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z344 7),Z3877,(R u7 Z344 7),(R u7 Z344 7)⟩,Z952,Z1839,(R u120 Z2685 120)⟩,⟨⟨(R u43 Z500 43),Z3969,(R u43 Z500 43),(R u43 Z500 43)⟩,Z1116,(R u120 Z2057 120),(R u121 Z2939 121)⟩,⟨⟨Z698,Z4058,Z698,Z698⟩,(R u121 Z1265 121),(R u37 Z2285 37),Z3437⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3719,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z875,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z2560⟩,⟨⟨(R u1 Z402 1),Z3902,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z994 u28 28),(R u37 Z1876 37),(R u101 Z2729 101)⟩,⟨⟨(R Z567 u28 28),Z3989,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u71 Z1161 71),(R Z2138 u58 58),(R (R Z3155 u126 126) u127 127)⟩,⟨⟨(R u71 Z736 71),Z4082,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1319,Z2340,Z3508⟩⟩,⟨⟨⟨Z187,Z3780,Z187,Z187⟩,Z901,(R u101 (R u65 Z1704 65) 101),Z2607⟩,⟨⟨Z453,Z3926,Z453,Z453⟩,Z1032,(R u37 Z1912 37),Z2786⟩,⟨⟨(R Z597 u92 92),(R Z4014 u60 60),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1196,(R (R u43 Z2191 43) u59 59),Z3318⟩,⟨⟨Z772,Z4109,Z772,Z772⟩,(R Z1389 u92 92),Z2373,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z803,(R Z4155 u60 60),Z803,Z803⟩,Z1497,(R Z2459 u64 64)⟩,⟨⟨(R u71 Z322 71),Z3837,(R u71 Z322 71),(R u71 Z322 71)⟩,Z924,Z1760,(R (R Z2668 u56 56) u60 60)⟩,⟨⟨Z482,Z3954,Z482,Z482⟩,Z1083,Z2011,(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨Z652,Z4040,Z652,Z652⟩,Z1229,Z2265,Z3390⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z845 65),(R Z1552 u126 126),(R u121 Z2523 121)⟩,⟨⟨(R u71 Z365 71),Z3881,(R u71 Z365 71),(R u71 Z365 71)⟩,Z966,Z1845,Z2689⟩,⟨⟨Z514,Z3974,Z514,Z514⟩,Z1125,(R u57 Z2070 57),(R u121 Z2943 121)⟩,⟨⟨Z702,Z4065,Z702,Z702⟩,(R u121 Z1274 121),(R u101 Z2310 101),Z3446⟩⟩,⟨⟨⟨Z158,Z3745,Z158,Z158⟩,Z879,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2566 u58 58)⟩,⟨⟨(R u65 Z427 65),Z3906,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1000,(R u101 Z1891 101),(R u101 Z2745 101)⟩,⟨⟨(R Z571 u28 28),Z3994,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u71 Z1169 71),(R Z2143 u58 58),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62)⟩,⟨⟨(R u71 Z748 71),Z4089,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1339 u122 122),Z2344,Z3519⟩⟩,⟨⟨⟨Z247,Z3786,Z247,Z247⟩,Z905,Z1726,(R Z2618 u59 59)⟩,⟨⟨Z457,(R Z3933 u60 60),Z457,Z457⟩,Z1050,(R u101 Z1933 101),Z2798⟩,⟨⟨Z605,Z4020,Z605,Z605⟩,Z1209,Z2223,Z3323⟩,⟨⟨Z776,Z4118,Z776,Z776⟩,Z1393,(R u43 Z2383 43),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3653,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u1 Z814 1),Z1528,(R u128 Z2480 128)⟩,⟨⟨(R u71 Z331 71),Z3854,(R u71 Z331 71),(R u71 Z331 71)⟩,Z938,(R u43 Z1773 43),Z2677⟩,⟨⟨Z486,Z3961,Z486,Z486⟩,(R Z1101 u30 30),(R Z2035 u56 56),(R u57 Z2926 57)⟩,⟨⟨(R Z677 u30 30),Z4045,(R Z677 u30 30),(R Z677 u30 30)⟩,(R u57 Z1244 57),Z2269,Z3424⟩⟩,⟨⟨⟨Z87,Z3707,Z87,Z87⟩,Z859,Z1584,Z2537⟩,⟨⟨(R u71 Z369 71),Z3885,(R u71 Z369 71),(R u71 Z369 71)⟩,Z973,Z1857,Z2693⟩,⟨⟨Z531,Z3981,Z531,Z531⟩,Z1129,(R u121 Z2096 121),(R u121 Z3029 121)⟩,⟨⟨(R u7 Z707 7),Z4069,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u121 Z1280 121),(R u101 Z2322 101),Z3469⟩⟩,⟨⟨⟨Z178,Z3759,Z178,Z178⟩,Z884,(R Z1653 u92 92),Z2583⟩,⟨⟨Z440,Z3914,Z440,Z440⟩,(R Z1018 u92 92),(R u101 Z1898 101),(R u62 Z2758 62)⟩,⟨⟨Z576,Z4001,Z576,Z576⟩,(R u71 Z1175 71),Z2158,(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z758,Z4094,Z758,Z758⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u62 Z2349 62),Z3528⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3792,(R Z269 u5 5),(R Z269 u5 5)⟩,Z909,Z1730,Z2639⟩,⟨⟨Z462,Z3941,Z462,Z462⟩,Z1056,(R u101 Z1939 101),(R u63 Z2824 63)⟩,⟨⟨Z626,Z4024,Z626,Z626⟩,(R u120 Z1215 120),(R u43 Z2228 43),Z3328⟩,⟨⟨Z785,Z4122,Z785,Z785⟩,(R (R (R Z1471 u30 30) u31 31) u61 61),(R u63 Z2392 63),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3660,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u1 Z823 1),Z1534,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z336 7),Z3873,(R u7 Z336 7),(R u7 Z336 7)⟩,Z945,Z1818,Z2681⟩,⟨⟨Z493,Z3965,Z493,Z493⟩,Z1107,(R u120 Z2051 120),(R u121 Z2935 121)⟩,⟨⟨Z683,Z4053,Z683,Z683⟩,(R u57 Z1251 57),(R Z2274 u107 107),Z3432⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3713,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z868,(R Z1603 u127 127),Z2547⟩,⟨⟨(R u1 Z389 1),Z3897,(R u1 Z389 1),(R u1 Z389 1)⟩,Z980,Z1867,(R u37 Z2710 37)⟩,⟨⟨Z546,Z3985,Z546,Z546⟩,(R u7 Z1145 7),Z2117,(R u128 Z3095 128)⟩,⟨⟨(R u7 Z720 7),Z4074,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u62 Z2332 62),Z3501⟩⟩,⟨⟨⟨Z183,Z3774,Z183,Z183⟩,Z894,(R u37 (R u1 Z1678 1) 37),(R Z2591 u122 122)⟩,⟨⟨Z447,Z3920,Z447,Z447⟩,(R Z1022 u92 92),Z1905,(R u62 Z2773 62)⟩,⟨⟨(R Z593 u92 92),Z4007,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1184,(R Z2168 u122 122),(R u128 (R u120 Z3308 120) 128)⟩,⟨⟨Z765,Z4104,Z765,Z765⟩,Z1378,Z2362,Z3550⟩⟩,⟨⟨⟨Z290,Z3820,Z290,Z290⟩,Z913,Z1749,Z2644⟩,⟨⟨Z472,Z3945,Z472,Z472⟩,Z1064,(R u37 (R u7 Z1962 7) 37),(R Z2858 u127 127)⟩,⟨⟨Z632,Z4029,Z632,Z632⟩,(R u120 Z1221 120),Z2236,Z3339⟩,⟨⟨Z791,Z4133,Z791,Z791⟩,Z1487,(R (R Z2429 u107 107) u127 127),Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z799,Z4148,Z799,Z799⟩,Z1494,Z2450⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3830,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z919,Z1755,Z2651⟩,⟨⟨Z479,Z3950,Z479,Z479⟩,(R Z1075 u69 69),(R u101 (R u71 Z1997 71) 101),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨(R Z647 u69 69),Z4037,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u120 Z1226 120),Z2262,Z3385⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3668,(R u65 Z64 65),(R u65 Z64 65)⟩,Z833,(R Z1548 u126 126),Z2511⟩,⟨⟨Z360,Z3878,Z360,Z360⟩,Z958,Z1842,(R u120 Z2686 120)⟩,⟨⟨(R u43 Z503 43),Z3970,(R u43 Z503 43),(R u43 Z503 43)⟩,Z1121,Z2059,(R u121 Z2940 121)⟩,⟨⟨Z699,Z4059,Z699,Z699⟩,(R u121 Z1268 121),(R u37 Z2287 37),Z3439⟩⟩,⟨⟨⟨Z141,Z3721,Z141,Z141⟩,Z876,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z2562 u58 58)⟩,⟨⟨(R u65 Z415 65),Z3903,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z995 u28 28),(R u37 Z1885 37),(R u101 Z2736 101)⟩,⟨⟨Z568,Z3990,Z568,Z568⟩,(R u71 Z1163 71),(R Z2140 u58 58),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z739 71),Z4084,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1336 u92 92) u122 122),(R u62 Z2341 62),Z3510⟩⟩,⟨⟨⟨Z188,Z3782,Z188,Z188⟩,Z902,Z1712,Z2613⟩,⟨⟨Z454,Z3927,Z454,Z454⟩,(R Z1046 u5 5),(R u37 Z1913 37),(R u120 Z2791 120)⟩,⟨⟨(R Z598 u92 92),Z4017,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1199,(R (R u43 Z2193 43) u59 59),Z3319⟩,⟨⟨Z773,(R Z4111 u60 60),Z773,Z773⟩,(R Z1390 u92 92),(R Z2376 u126 126),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z808,(R Z4159 u60 60),Z808,Z808⟩,Z1498,(R Z2460 u64 64)⟩,⟨⟨(R u71 Z327 71),Z3839,(R u71 Z327 71),(R u71 Z327 71)⟩,Z926,Z1761,(R u120 Z2674 120)⟩,⟨⟨Z483,Z3955,Z483,Z483⟩,Z1089,Z2022,(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨Z659,Z4041,Z659,Z659⟩,Z1235,Z2266,Z3397⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3690,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z847 65),Z1580,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z366 71),Z3882,(R u71 Z366 71),(R u71 Z366 71)⟩,Z969,Z1848,(R u120 Z2690 120)⟩,⟨⟨Z520,Z3975,Z520,Z520⟩,Z1126,(R u57 Z2074 57),(R u121 Z2944 121)⟩,⟨⟨Z703,Z4066,Z703,Z703⟩,(R u121 Z1276 121),(R u101 Z2311 101),Z3449⟩⟩,⟨⟨⟨Z159,Z3746,Z159,Z159⟩,Z880,(R u128 Z1636 128),(R Z2567 u58 58)⟩,⟨⟨(R u65 Z428 65),Z3907,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1006,(R u101 Z1892 101),(R u101 Z2746 101)⟩,⟨⟨(R Z572 u28 28),(R Z3996 u60 60),(R Z572 u28 28),(R Z572 u28 28)⟩,(R u71 Z1171 71),Z2144,(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u71 Z749 71),Z4090,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1340 u92 92) u122 122),(R u62 Z2345 62),Z3521⟩⟩,⟨⟨⟨Z261,Z3787,Z261,Z261⟩,Z906,Z1727,(R Z2619 u59 59)⟩,⟨⟨Z458,(R Z3934 u60 60),Z458,Z458⟩,Z1051,(R u101 Z1936 101),(R Z2804 u126 126)⟩,⟨⟨Z609,Z4021,Z609,Z609⟩,Z1210,(R u43 Z2224 43),Z3324⟩,⟨⟨Z777,Z4119,Z777,Z777⟩,Z1447,(R u63 Z2385 63),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3654,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u1 Z817 1),Z1529,(R u128 Z2481 128)⟩,⟨⟨(R u71 Z332 71),Z3861,(R u71 Z332 71),(R u71 Z332 71)⟩,Z940,Z1788,(R u120 Z2678 120)⟩,⟨⟨Z487,Z3962,Z487,Z487⟩,(R Z1102 u30 30),(R Z2036 u56 56),(R u57 Z2927 57)⟩,⟨⟨Z679,(R Z4047 u60 60),Z679,Z679⟩,(R u57 Z1245 57),(R Z2270 u107 107),Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3708,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z864,Z1585,Z2541⟩,⟨⟨(R u71 Z370 71),Z3886,(R u71 Z370 71),(R u71 Z370 71)⟩,Z974,Z1858,Z2700⟩,⟨⟨(R Z541 u107 107),Z3982,(R Z541 u107 107),(R Z541 u107 107)⟩,(R u7 Z1132 7),(R u121 Z2100 121),(R u121 Z3040 121)⟩,⟨⟨(R u7 Z710 7),Z4070,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1288,Z2325,Z3483⟩⟩,⟨⟨⟨Z179,Z3760,Z179,Z179⟩,Z887,(R u37 (R u1 Z1666 1) 37),Z2586⟩,⟨⟨Z443,Z3915,Z443,Z443⟩,Z1019,(R u101 Z1899 101),(R u62 Z2762 62)⟩,⟨⟨Z577,Z4002,Z577,Z577⟩,Z1177,(R Z2164 u122 122),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z761,(R Z4097 u60 60),Z761,Z761⟩,(R (R Z1365 u28 28) u59 59),Z2351,Z3531⟩⟩,⟨⟨⟨Z284,Z3795,Z284,Z284⟩,Z910,Z1732,Z2641⟩,⟨⟨Z467,Z3942,Z467,Z467⟩,Z1058,(R u101 Z1940 101),(R Z2829 u56 56)⟩,⟨⟨Z628,Z4025,Z628,Z628⟩,(R u120 Z1217 120),(R u43 Z2230 43),Z3333⟩,⟨⟨Z787,Z4123,Z787,Z787⟩,(R (R Z1472 u30 30) u61 61),(R u63 (R u43 Z2394 43) 63),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3661,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z825 1),Z1537,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z339 7),Z3874,(R u7 Z339 7),(R u7 Z339 7)⟩,Z947,Z1819,Z2682⟩,⟨⟨Z496,Z3966,Z496,Z496⟩,Z1108,(R u120 Z2053 120),(R u121 Z2936 121)⟩,⟨⟨Z687,Z4054,Z687,Z687⟩,(R u57 Z1253 57),Z2276,Z3433⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3715,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z869,(R Z1604 u127 127),Z2548⟩,⟨⟨(R u1 Z392 1),Z3898,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z991 u28 28),Z1868,(R u37 Z2712 37)⟩,⟨⟨Z547,Z3986,Z547,Z547⟩,(R u7 Z1148 7),Z2124,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨(R u7 Z723 7),(R Z4076 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1312 u28 28) u58 58),Z2333,Z3503⟩⟩,⟨⟨⟨Z184,Z3775,Z184,Z184⟩,Z895,(R u101 (R u65 Z1692 65) 101),(R Z2592 u122 122)⟩,⟨⟨Z450,Z3921,Z450,Z450⟩,Z1023,(R u37 Z1907 37),(R Z2776 u56 56)⟩,⟨⟨Z594,Z4008,Z594,Z594⟩,Z1187,(R Z2169 u122 122),(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z768,Z4105,Z768,Z768⟩,Z1381,Z2366,Z3555⟩⟩,⟨⟨⟨Z293,Z3821,Z293,Z293⟩,Z914,Z1750,Z2645⟩,⟨⟨Z473,Z3946,Z473,Z473⟩,Z1067,(R u37 (R u7 Z1971 7) 37),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z635,(R Z4031 u60 60),Z635,Z635⟩,Z1222,Z2238,Z3341⟩,⟨⟨Z795,Z4134,Z795,Z795⟩,Z1488,(R (R Z2433 u107 107) u127 127),Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z801,(R Z4150 u60 60),Z801,Z801⟩,Z1495,(R Z2456 u64 64)⟩,⟨⟨(R u71 Z320 71),Z3833,(R u71 Z320 71),(R u71 Z320 71)⟩,Z921,Z1756,Z2657⟩,⟨⟨Z480,Z3951,Z480,Z480⟩,Z1076,(R u101 (R u71 Z1999 71) 101),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R Z649 u69 69),Z4038,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u120 Z1227 120),Z2263,Z3386⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3670,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z840 65),(R Z1550 u126 126),(R u121 Z2516 121)⟩,⟨⟨(R u71 Z361 71),Z3879,(R u71 Z361 71),(R u71 Z361 71)⟩,Z961,Z1843,Z2687⟩,⟨⟨(R u43 Z509 43),Z3971,(R u43 Z509 43),(R u43 Z509 43)⟩,Z1123,Z2064,(R u121 Z2941 121)⟩,⟨⟨Z700,Z4060,Z700,Z700⟩,(R u121 Z1270 121),(R u37 Z2291 37),Z3443⟩⟩,⟨⟨⟨Z155,Z3722,Z155,Z155⟩,Z877,(R (R (R Z1630 u30 30) u31 31) u64 64),(R Z2563 u58 58)⟩,⟨⟨(R u65 Z418 65),Z3904,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z996 u28 28),(R u37 (R Z1888 u5 5) 37),(R u101 Z2740 101)⟩,⟨⟨(R Z569 u28 28),Z3992,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u71 Z1165 71),(R Z2141 u58 58),(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z742 71),Z4085,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1337 u92 92) u122 122),Z2342,Z3512⟩⟩,⟨⟨⟨Z189,Z3783,Z189,Z189⟩,Z903,Z1723,(R Z2615 u59 59)⟩,⟨⟨Z455,Z3929,Z455,Z455⟩,(R Z1047 u5 5),Z1931,(R u120 Z2792 120)⟩,⟨⟨Z599,Z4018,Z599,Z599⟩,(R Z1205 u56 56),(R (R u43 Z2194 43) u59 59),Z3321⟩,⟨⟨Z774,Z4114,Z774,Z774⟩,(R Z1391 u92 92),(R Z2379 u126 126),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,(R u65 Z26 65),(R u65 Z26 65)⟩,Z809,Z1499,(R u128 Z2473 128)⟩,⟨⟨(R u71 Z328 71),Z3840,(R u71 Z328 71),(R u71 Z328 71)⟩,Z932,Z1763,Z2675⟩,⟨⟨Z484,(R Z3957 u60 60),Z484,Z484⟩,(R Z1098 u30 30),Z2024,(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨Z665,Z4043,Z665,Z665⟩,(R u57 Z1239 57),Z2267,Z3412⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3691,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z849 65),Z1581,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z367 71),Z3883,(R u71 Z367 71),(R u71 Z367 71)⟩,Z970,Z1849,(R u120 Z2691 120)⟩,⟨⟨Z522,(R Z3977 u60 60),Z522,Z522⟩,Z1127,(R u57 (R u43 Z2076 43) 57),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z704,Z4067,Z704,Z704⟩,(R u121 Z1277 121),(R u101 Z2317 101),Z3458⟩⟩,⟨⟨⟨Z160,Z3756,Z160,Z160⟩,Z881,(R u128 Z1641 128),Z2574⟩,⟨⟨(R u65 Z430 65),Z3909,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1012,(R u101 Z1895 101),Z2748⟩,⟨⟨Z573,Z3999,Z573,Z573⟩,(R u71 Z1172 71),Z2145,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z751 71),Z4091,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1341,(R u62 Z2346 62),Z3524⟩⟩,⟨⟨⟨Z264,Z3789,Z264,Z264⟩,Z907,Z1728,(R Z2620 u59 59)⟩,⟨⟨Z459,Z3939,Z459,Z459⟩,Z1053,(R u101 Z1937 101),Z2806⟩,⟨⟨(R Z621 u5 5),Z4022,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u120 Z1212 120),(R u43 Z2225 43),Z3325⟩,⟨⟨Z778,Z4120,Z778,Z778⟩,(R (R (R Z1469 u30 30) u31 31) u61 61),(R u63 (R u43 Z2388 43) 63),Z3575⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3656,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u1 Z819 1),Z1531,Z2483⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3866,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z943,(R Z1813 u107 107),(R u120 Z2679 120)⟩,⟨⟨Z488,Z3963,Z488,Z488⟩,Z1103,Z2048,(R u57 Z2928 57)⟩,⟨⟨Z680,Z4050,Z680,Z680⟩,(R u57 Z1248 57),(R Z2272 u107 107),Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3710,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z865,Z1590,Z2542⟩,⟨⟨Z386,Z3895,Z386,Z386⟩,Z976,Z1859,(R u37 Z2703 37)⟩,⟨⟨(R Z544 u107 107),Z3983,(R Z544 u107 107),(R Z544 u107 107)⟩,(R u7 Z1135 7),(R u121 Z2109 121),(R (R Z3050 u107 107) u127 127)⟩,⟨⟨(R u7 Z714 7),Z4072,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1296,Z2329,Z3488⟩⟩,⟨⟨⟨Z181,Z3762,Z181,Z181⟩,Z891,(R u37 (R u1 Z1672 1) 37),(R Z2588 u122 122)⟩,⟨⟨Z444,Z3916,Z444,Z444⟩,(R Z1020 u92 92),(R u101 Z1901 101),(R u62 Z2770 62)⟩,⟨⟨Z579,Z4004,Z579,Z579⟩,Z1182,(R Z2166 u122 122),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63)⟩,⟨⟨Z762,(R Z4098 u60 60),Z762,Z762⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2356,Z3534⟩⟩,⟨⟨⟨Z285,Z3810,Z285,Z285⟩,Z911,Z1734,Z2642⟩,⟨⟨Z469,Z3943,Z469,Z469⟩,Z1060,Z1957,(R u120 Z2833 120)⟩,⟨⟨Z629,Z4027,Z629,Z629⟩,Z1219,(R u43 Z2232 43),Z3335⟩,⟨⟨Z788,(R Z4126 u60 60),Z788,Z788⟩,(R (R Z1473 u31 31) u61 61),(R u43 Z2395 43),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3663,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u1 Z827 1),Z1538,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z341 7),Z3875,(R u7 Z341 7),(R u7 Z341 7)⟩,Z948,Z1821,Z2683⟩,⟨⟨(R u43 Z497 43),Z3967,(R u43 Z497 43),(R u43 Z497 43)⟩,Z1109,(R u120 Z2054 120),(R u121 Z2937 121)⟩,⟨⟨Z693,Z4055,Z693,Z693⟩,(R u57 Z1254 57),(R u37 Z2278 37),Z3434⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3716,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z871,Z1606,Z2553⟩,⟨⟨(R u1 Z396 1),Z3899,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z992 u28 28),Z1869,(R u37 Z2716 37)⟩,⟨⟨Z548,Z3987,Z548,Z548⟩,(R Z1151 u31 31),Z2126,(R u121 Z3149 121)⟩,⟨⟨(R Z728 u31 31),Z4079,(R Z728 u31 31),(R Z728 u31 31)⟩,(R (R Z1313 u30 30) u58 58),(R u62 Z2335 62),Z3505⟩⟩,⟨⟨⟨Z185,Z3776,Z185,Z185⟩,Z897,(R u101 (R u65 Z1698 65) 101),(R Z2593 u122 122)⟩,⟨⟨Z451,Z3922,Z451,Z451⟩,Z1025,(R u37 Z1910 37),(R u120 Z2780 120)⟩,⟨⟨(R Z595 u92 92),Z4010,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1193,(R u43 Z2183 43),(R u128 (R (R Z3313 u126 126) u127 127) 128)⟩,⟨⟨Z770,Z4107,Z770,Z770⟩,Z1384,Z2368,Z3563⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3823,(R Z295 u69 69),(R Z295 u69 69)⟩,Z915,Z1752,Z2646⟩,⟨⟨Z476,Z3947,Z476,Z476⟩,(R Z1072 u69 69),(R u37 (R u7 Z1973 7) 37),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨Z637,Z4034,Z637,Z637⟩,(R u120 Z1223 120),Z2241,Z3372⟩,⟨⟨Z796,Z4135,Z796,Z796⟩,Z1489,(R (R Z2434 u107 107) u127 127),Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z802,Z4153,Z802,Z802⟩,Z1496,(R Z2458 u64 64)⟩,⟨⟨(R u71 Z321 71),Z3835,(R u71 Z321 71),(R u71 Z321 71)⟩,Z922,Z1758,Z2663⟩,⟨⟨Z481,Z3953,Z481,Z481⟩,Z1080,(R u101 (R u71 Z2000 71) 101),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R Z651 u69 69),Z4039,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u120 Z1228 120),Z2264,Z3388⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3677,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z843 65),(R Z1551 u126 126),(R u121 Z2519 121)⟩,⟨⟨(R u71 Z362 71),Z3880,(R u71 Z362 71),(R u71 Z362 71)⟩,Z964,Z1844,Z2688⟩,⟨⟨(R u43 Z512 43),Z3973,(R u43 Z512 43),(R u43 Z512 43)⟩,Z1124,(R u57 (R u43 Z2067 43) 57),(R u121 Z2942 121)⟩,⟨⟨Z701,(R Z4062 u60 60),Z701,Z701⟩,(R u121 Z1271 121),(R u101 Z2307 101),Z3445⟩⟩,⟨⟨⟨Z156,Z3724,Z156,Z156⟩,Z878,(R (R (R Z1631 u28 28) u31 31) u64 64),(R Z2565 u58 58)⟩,⟨⟨(R u65 Z424 65),Z3905,(R u65 Z424 65),(R u65 Z424 65)⟩,Z999,(R u101 Z1889 101),(R u101 Z2742 101)⟩,⟨⟨(R Z570 u28 28),Z3993,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u71 Z1167 71),(R Z2142 u58 58),(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z745 71),Z4086,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1338 u92 92) u122 122),(R u62 Z2343 62),Z3515⟩⟩,⟨⟨⟨Z190,Z3784,Z190,Z190⟩,Z904,Z1724,(R Z2616 u59 59)⟩,⟨⟨Z456,Z3930,Z456,Z456⟩,(R Z1049 u5 5),(R u101 Z1932 101),(R u120 Z2795 120)⟩,⟨⟨Z602,Z4019,Z602,Z602⟩,(R Z1206 u56 56),(R (R u43 Z2195 43) u59 59),Z3322⟩,⟨⟨Z775,Z4115,Z775,Z775⟩,(R Z1392 u92 92),Z2382,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3652,(R u65 Z31 65),(R u65 Z31 65)⟩,Z811,Z1527,(R u128 Z2477 128)⟩,⟨⟨(R u71 Z330 71),Z3841,(R u71 Z330 71),(R u71 Z330 71)⟩,Z935,Z1765,Z2676⟩,⟨⟨Z485,Z3960,Z485,Z485⟩,(R Z1100 u30 30),Z2029,(R u120 Z2908 120)⟩,⟨⟨Z670,Z4044,Z670,Z670⟩,(R u57 Z1242 57),Z2268,Z3415⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3696,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u65 Z856 65),Z1582,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z368 71),Z3884,(R u71 Z368 71),(R u71 Z368 71)⟩,Z971,Z1853,(R u120 Z2692 120)⟩,⟨⟨Z525,Z3980,Z525,Z525⟩,Z1128,(R u57 (R u43 Z2080 43) 57),(R u121 Z3027 121)⟩,⟨⟨Z705,Z4068,Z705,Z705⟩,(R u121 Z1279 121),(R u101 Z2320 101),Z3467⟩⟩,⟨⟨⟨Z161,Z3758,Z161,Z161⟩,Z882,(R u128 Z1642 128),Z2577⟩,⟨⟨Z436,Z3910,Z436,Z436⟩,(R Z1017 u92 92),(R u101 Z1896 101),Z2753⟩,⟨⟨Z574,Z4000,Z574,Z574⟩,(R u71 Z1174 71),Z2154,(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z754,Z4093,Z754,Z754⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u62 Z2348 62),Z3525⟩⟩,⟨⟨⟨Z267,Z3791,Z267,Z267⟩,Z908,Z1729,Z2632⟩,⟨⟨Z460,Z3940,Z460,Z460⟩,Z1054,(R u101 Z1938 101),(R u63 Z2817 63)⟩,⟨⟨(R Z625 u5 5),Z4023,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1213,(R u43 Z2227 43),Z3327⟩,⟨⟨Z780,Z4121,Z780,Z780⟩,(R (R (R Z1470 u30 30) u31 31) u61 61),(R u43 Z2389 43),Z3577⟩⟩⟩,⟨⟨⟨⟨Z35,Z3658,Z35,Z35⟩,(R u1 Z821 1),Z1532,Z2488⟩,⟨⟨Z334,Z3868,Z334,Z334⟩,Z944,(R Z1817 u107 107),(R u120 Z2680 120)⟩,⟨⟨Z491,Z3964,Z491,Z491⟩,Z1104,(R u120 Z2049 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z682,Z4051,Z682,Z682⟩,(R u57 Z1250 57),(R Z2273 u107 107),Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3712,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z866,Z1591,Z2545⟩,⟨⟨Z387,Z3896,Z387,Z387⟩,Z977,Z1865,(R u37 Z2706 37)⟩,⟨⟨(R Z545 u107 107),Z3984,(R Z545 u107 107),(R Z545 u107 107)⟩,(R u7 Z1139 7),(R Z2112 u107 107),(R u128 Z3083 128)⟩,⟨⟨(R u7 Z716 7),Z4073,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2330,Z3500⟩⟩,⟨⟨⟨Z182,Z3763,Z182,Z182⟩,Z892,(R u37 (R u1 Z1677 1) 37),(R Z2589 u122 122)⟩,⟨⟨Z446,Z3918,Z446,Z446⟩,(R Z1021 u92 92),(R u101 (R Z1904 u69 69) 101),(R u62 Z2771 62)⟩,⟨⟨Z581,Z4005,Z581,Z581⟩,Z1183,(R Z2167 u122 122),(R u128 (R u120 Z3307 120) 128)⟩,⟨⟨Z764,Z4103,Z764,Z764⟩,(R (R Z1367 u31 31) u59 59),Z2359,Z3536⟩⟩,⟨⟨⟨Z287,Z3816,Z287,Z287⟩,Z912,Z1735,Z2643⟩,⟨⟨Z470,Z3944,Z470,Z470⟩,Z1062,Z1958,(R u120 Z2839 120)⟩,⟨⟨Z631,Z4028,Z631,Z631⟩,Z1220,Z2234,Z3337⟩,⟨⟨Z790,(R Z4127 u60 60),Z790,Z790⟩,Z1475,(R u63 (R u43 Z2401 43) 63),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3665,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z828 1),Z1540,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z342 7),Z3876,(R u7 Z342 7),(R u7 Z342 7)⟩,Z950,Z1824,(R u120 Z2684 120)⟩,⟨⟨Z499,Z3968,Z499,Z499⟩,Z1112,(R u120 Z2056 120),(R u121 Z2938 121)⟩,⟨⟨Z694,Z4056,Z694,Z694⟩,Z1256,(R u37 Z2281 37),Z3436⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3718,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z873,(R (R (R Z1627 u28 28) u30 30) u31 31),Z2554⟩,⟨⟨(R u1 Z398 1),Z3900,(R u1 Z398 1),(R u1 Z398 1)⟩,Z993,Z1870,(R u37 Z2719 37)⟩,⟨⟨Z553,Z3988,Z553,Z553⟩,(R u71 Z1158 71),Z2135,(R u121 Z3150 121)⟩,⟨⟨(R u71 Z733 71),Z4080,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u62 Z2339 62),Z3506⟩⟩,⟨⟨⟨Z186,Z3778,Z186,Z186⟩,Z899,(R u101 (R u65 Z1703 65) 101),Z2594⟩,⟨⟨Z452,Z3925,Z452,Z452⟩,Z1028,(R u37 Z1911 37),(R u120 Z2783 120)⟩,⟨⟨(R Z596 u92 92),Z4012,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1194,(R u43 Z2188 43),Z3317⟩,⟨⟨Z771,Z4108,Z771,Z771⟩,(R Z1388 u92 92),Z2370,Z3564⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3824,(R Z296 u69 69),(R Z296 u69 69)⟩,Z916,Z1753,Z2647⟩,⟨⟨Z477,Z3948,Z477,Z477⟩,(R Z1073 u69 69),(R u37 (R u7 Z1974 7) 37),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z638,Z4035,Z638,Z638⟩,(R u120 Z1224 120),Z2260,Z3382⟩,⟨⟨Z797,(R Z4137 u60 60),Z797,Z797⟩,Z1490,Z2435,Z3614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
