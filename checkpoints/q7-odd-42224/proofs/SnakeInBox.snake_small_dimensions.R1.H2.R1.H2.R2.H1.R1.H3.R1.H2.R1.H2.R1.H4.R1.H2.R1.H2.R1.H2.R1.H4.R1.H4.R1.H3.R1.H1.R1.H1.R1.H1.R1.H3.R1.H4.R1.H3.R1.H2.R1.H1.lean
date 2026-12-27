import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3539303) (lf 548869) (lf 548869)) (lf 55528894341157) (lf 55531042021381) (lf 68726792478821)) (node (node (lf 95118293049477) (lf 2031751) (lf 95118293049477) (lf 95118293049477)) (lf 129205167038635) (lf 1827023) (lf 8389615707)) (node (node (lf 117110136348821) (lf 116560715481146) (lf 117110136348821) (lf 117110136348821)) (lf 1466419) (lf 136903762043081) (lf 3490065)) (node (node (lf 6375596055) (lf 138553766936676) (lf 6375596055) (lf 6375596055)) (lf 35738221977629) (lf 1859683) (lf 3440961))) (node (node (node (lf 1409359877) (lf 3506547) (lf 1409359877) (lf 1409359877)) (lf 125906229502117) (lf 12027628456416746422278) (lf 130307497500845)) (node (node (lf 1187857) (lf 138548935098396) (lf 1187857) (lf 1187857)) (lf 95119232770189) (lf 1728595) (lf 14020088513050138345532)) (node (node (lf 1261025489326342152) (lf 138551351017536) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 33538661834789) (lf 14967070875) (lf 3391773)) (node (lf 6509830175) (lf 4362592315) (lf 59930162274341) (lf 3457353))) (node (node (node (lf 7231862348606289805445) (lf 3441023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 96218610196643) (lf 745549) (lf 1657384043480219696)) (node (node (lf 7674638256168252833928) (lf 98967589650476) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702695) (lf 51133264076821) (lf 141303956119745)) (node (node (lf 102814874558611) (lf 16913031292) (lf 102814874558611) (lf 102814874558611)) (lf 170428463366166) (lf 68725718556701) (lf 3244331)) (node (lf 123705863938193) (lf 1581121) (lf 196819561496646) (lf 3473749))) (node (node (node (lf 4899282953) (lf 1105987) (lf 4899282953) (lf 4899282953)) (lf 15637749925) (lf 7315628109) (lf 1859763)) (node (node (lf 46732801122323) (lf 13087703092) (lf 46732801122323) (lf 46732801122323)) (lf 35737416605713) (lf 9076798002144061571270) (lf 3449251)) (node (node (lf 88521223397517) (lf 2031823) (lf 88521223397517) (lf 88521223397517)) (lf 855786745484361882) (lf 53332690051153) (lf 3424567)) (node (lf 15235113123) (lf 565315) (lf 136904835899561) (lf 3440993)))) (node (node (node (node (lf 1106053) (lf 3506539) (lf 1106053) (lf 1106053)) (lf 99517145063587) (lf 125907840344261) (lf 7315693645)) (node (node (lf 918828891648401540) (lf 94568469331996) (lf 918828891648401540) (lf 918828891648401540)) (lf 1053937981860438178) (lf 6510223437) (lf 1007675)) (node (node (lf 954862087049461892) (lf 16644522042) (lf 954862087049461892) (lf 954862087049461892)) (lf 3557187603) (lf 136904298930377) (lf 3375385)) (node (lf 10805829783) (lf 68723839311901) (lf 876643) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (lf 8412490009117514285188) (lf 57729796874309) (lf 1067481769849749676)) (node (node (lf 3288473609) (lf 105564391079976) (lf 3288473609) (lf 3288473609)) (lf 130303739076749) (lf 14430150867) (lf 140754468946156)) (node (node (lf 1261056276323008520) (lf 1695939) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 1387141674136125460) (lf 53332555816989) (lf 3440927)) (node (lf 6509830173) (lf 4362592303) (lf 13134568224772871192612) (lf 3244363))) (node (node (node (lf 581639) (lf 10469212167) (lf 581639) (lf 581639)) (lf 1384489) (lf 1679555) (lf 811091)) (node (node (lf 10134659219) (lf 13087637548) (lf 10134659219) (lf 10134659219)) (lf 12819226791) (lf 12544182333624451366932) (lf 141303889002688)) (node (node (lf 120409073901723) (lf 14362935368) (lf 120409073901723) (lf 120409073901723)) (lf 16711688361) (lf 1826911) (lf 3440941)) (node (lf 1335331) (lf 11806208975238779502624) (lf 1908841) (lf 3178845))) (node (node (node (lf 756683911430455428) (lf 1695751) (lf 756683911430455428) (lf 756683911430455428)) (lf 32438747504683) (lf 14027432133) (lf 16645021910)) (node (node (lf 3556941829) (lf 116560312827956) (lf 3556941829) (lf 3556941829)) (lf 4362477609) (lf 9076798002144061472918) (lf 3383707)) (node (node (lf 720662262378037388) (lf 123159530176596) (lf 720662262378037388) (lf 720662262378037388)) (lf 1126002723126591642) (lf 53332555735073) (lf 3359035)) (node (lf 29139809902627) (lf 1614019) (lf 136355079848104) (lf 3539297)))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (lf 125906229436579) (lf 125908377247941) (lf 7315497005)) (node (node (lf 1433745) (lf 10469531676) (lf 1433745) (lf 1433745)) (lf 59926672416811) (lf 5436416017) (lf 16980598971)) (node (node (lf 2080563219) (lf 109964048269376) (lf 2080563219) (lf 2080563219)) (lf 3959840803) (lf 1794139) (lf 3490073)) (node (lf 12819095707) (lf 68723570745373) (lf 15369789603) (lf 3162439))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (lf 2751782947) (lf 99135754527527676485877768) (lf 16040706222)) (node (node (lf 5436219409) (lf 11274936360) (lf 5436219409) (lf 5436219409)) (lf 1062944631225090188) (lf 14430134419) (lf 25636585566)) (node (node (lf 50031738724379) (lf 1753283) (lf 50031738724379) (lf 50031738724379)) (lf 12148170901) (lf 53332555767885) (lf 3309861)) (node (lf 6509830161) (lf 516155) (lf 130307766132933) (lf 3457357))) (node (node (node (lf 1630343) (lf 11543085063) (lf 1630343) (lf 1630343)) (lf 10920688686960707141640) (lf 1794243) (lf 2056439)) (node (node (lf 10403111059) (lf 14362705964) (lf 10403111059) (lf 10403111059)) (lf 26941189365801) (lf 117112149942421) (lf 3227907)) (node (node (lf 1286173) (lf 14227767375) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 123710025195735) (lf 3375413)) (node (lf 6644097059) (lf 12953575585) (lf 860233) (lf 3342685))) (node (node (node (lf 24740957921293) (lf 14228185172) (lf 24740957921293) (lf 24740957921293)) (lf 58827831861283) (lf 13758931085) (lf 141303956185305)) (node (node (lf 46731190509573) (lf 16644472884) (lf 46731190509573) (lf 46731190509573)) (lf 97318524526761) (lf 6510288981) (lf 3260685)) (node (node (lf 87971467526284) (lf 15034138720) (lf 87971467526284) (lf 87971467526284)) (lf 68723839311931) (lf 12986944728738332016672) (lf 3195197)) (node (lf 55528894275619) (lf 1613893) (lf 16846266603) (lf 3457381)))) (node (node (node (node (lf 1597603) (lf 3539313) (lf 1597603) (lf 1597603)) (lf 99517145063557) (lf 7822338331541218279556) (lf 130307900350637)) (node (node (lf 1433759) (lf 14362574876) (lf 1433759) (lf 1433759)) (lf 59926403915789) (lf 123709085524113) (lf 68726792364093)) (node (node (lf 5972877333) (lf 14362869824) (lf 5972877333) (lf 5972877333)) (lf 12148170899) (lf 8255135771) (lf 3244315)) (node (lf 1318945) (lf 95509714816837451367415836) (lf 55531981545509) (lf 3342663))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (lf 335911) (lf 7969930299079227113608) (lf 202317388120112)) (node (node (lf 10805715081) (lf 123156577386536) (lf 10805715081) (lf 10805715081)) (lf 4228259887) (lf 51133264076883) (lf 210014908956734)) (node (node (lf 10404368998033204142098) (lf 15302418532) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228177943) (lf 53332555702301) (lf 3457321)) (node (lf 106113677910173) (lf 516127) (lf 1062977070778040484) (lf 3277139))) (node (node (node (lf 4899020805) (lf 12482723847) (lf 4899020805) (lf 4899020805)) (lf 10920940892388331913224) (lf 1679437) (lf 2056419)) (node (node (lf 3556941843) (lf 138550008840236) (lf 3556941843) (lf 3556941843)) (lf 4362477615) (lf 972894631594852500) (lf 3293443)) (node (node (lf 85837127663781805736280084) (lf 15033172047) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 94905178124557991190806554) (lf 1008928926708908190) (lf 3506485)) (node (lf 12013838499) (lf 17248559281) (lf 7047258153) (lf 3318163))) (node (node (node (lf 9887652997286160605188) (lf 15033491552) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 10994736881380318601250) (lf 647239) (lf 1153058410315186392)) (node (node (lf 117108525670547) (lf 13087752250) (lf 117108525670547) (lf 117108525670547)) (lf 97318390276241) (lf 119311441764553) (lf 3244303)) (node (node (lf 6375612447) (lf 125359358771296) (lf 6375612447) (lf 6375612447)) (lf 33539064438813) (lf 1013431976446263456) (lf 3326269)) (node (lf 29139809902597) (lf 46734143692805) (lf 1941613) (lf 3408231))))) (node (node (node (node (node (lf 548883) (lf 3359083) (lf 548883) (lf 548883)) (lf 55528894275589) (lf 97926090784102505085681668) (lf 59930565189677)) (node (node (lf 112710479093893) (lf 16912449543) (lf 112710479093893) (lf 112710479093893)) (lf 102816082649251) (lf 1958095) (lf 8389615675)) (node (node (lf 117110136283269) (lf 14362820666) (lf 117110136283269) (lf 117110136283269)) (lf 434227) (lf 123709622493385) (lf 3358995)) (node (node (lf 6375858207) (lf 16913465468) (lf 6375858207) (lf 6375858207)) (lf 68723839311925) (lf 827491) (lf 3473729))) (node (node (node (lf 2483101701) (lf 3539315) (lf 2483101701) (lf 2483101701)) (lf 125905692565637) (lf 927851487757353094) (lf 139104127393965)) (node (node (lf 1140957193) (lf 94569274638376) (lf 1140957193) (lf 1140957193)) (lf 130303739125925) (lf 6107603027) (lf 1711436585126035516)) (node (node (lf 1261056276323024916) (lf 13422362691) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 33538661720085) (lf 1126021967331868826) (lf 3490077)) (node (lf 53330676293663) (lf 4362592303) (lf 13134568226422340206660) (lf 3539273))) (node (node (node (lf 73735) (lf 3473791) (lf 73735) (lf 73735)) (lf 92370185240710) (lf 876621) (lf 1007715)) (node (node (lf 1204243) (lf 102266124582956) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 51132995510293) (lf 141304157634784)) (node (node (lf 120407060603027) (lf 13422420040) (lf 120407060603027) (lf 120407060603027)) (lf 12953493673) (lf 68725718491165) (lf 3260715)) (node (lf 123708011454621) (lf 11806208975238779502624) (lf 196819561496614) (lf 3490133))) (node (node (node (lf 79791760605864921497911300) (lf 1597575) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15637815465) (lf 6241755149) (lf 1728691)) (node (node (lf 1946329093) (lf 109963242962996) (lf 1946329093) (lf 1946329093)) (lf 4362477613) (lf 8191327264458147414166) (lf 3482023)) (node (node (lf 86322065875085) (lf 16912449615) (lf 86322065875085) (lf 86322065875085)) (lf 1126004372998078634) (lf 53332690051105) (lf 3473719)) (node (lf 8338730055520019054755) (lf 581699) (lf 128108474212521) (lf 3473761)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (lf 125905424130211) (lf 125908377215173) (lf 7315693613)) (node (node (lf 9961593105864873607174) (lf 98966515908636) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053944578930204834) (lf 5436448785) (lf 8255266875)) (node (node (lf 1237015) (lf 138550948364346) (lf 1237015) (lf 1237015)) (lf 483379) (lf 1008925627905638600) (lf 3408153)) (node (lf 12819112095) (lf 33538661785629) (lf 811043) (lf 3178821))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (lf 8412526037914533249156) (lf 44535120437257) (lf 1135037413930401964)) (node (node (lf 5435957257) (lf 11274838056) (lf 5435957257) (lf 5435957257)) (lf 792728653582860428) (lf 14698586323) (lf 17181942010)) (node (node (lf 1269787) (lf 14227767363) (lf 1269787) (lf 1269787)) (lf 1387137825643986964) (lf 68725718605909) (lf 3522847)) (node (lf 53328528777233) (lf 4362592287) (lf 13134568226422339960868) (lf 3260747))) (node (node (node (lf 1122439) (lf 10470088732) (lf 1122439) (lf 1122439)) (lf 26940786663461) (lf 1794253) (lf 811059)) (node (node (lf 10403094675) (lf 109962706092076) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 12544200348022960848916) (lf 3162371)) (node (node (lf 120409073868947) (lf 125357748158536) (lf 120409073868947) (lf 120409073868947)) (lf 12886376616) (lf 6510338139) (lf 3178801)) (node (lf 2617548835) (lf 1441187619047604256) (lf 860261) (lf 3195229))) (node (node (node (lf 900799099506311300) (lf 1105999) (lf 900799099506311300) (lf 900799099506311300)) (lf 58827026571307) (lf 15906513101) (lf 17249018103)) (node (node (lf 5704425477) (lf 14362771508) (lf 5704425477) (lf 5704425477)) (lf 3288670225) (lf 9076798001593970114710) (lf 3178761)) (node (node (lf 87971467575444) (lf 125358553464916) (lf 87971467575444) (lf 87971467575444)) (lf 35738222026805) (lf 12986944728738600517712) (lf 3391803)) (node (lf 55528088969251) (lf 1630403) (lf 1925227) (lf 3375461)))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (lf 99517413531813) (lf 117111747289221) (lf 68726792429645)) (node (node (lf 1695889) (lf 13087506460) (lf 1695889) (lf 1695889)) (lf 33538124898341) (lf 6510223377) (lf 16846250171)) (node (node (lf 86871553228934) (lf 12885549120) (lf 86871553228934) (lf 86871553228934)) (lf 3959840787) (lf 6376104027) (lf 3522841)) (node (lf 14966579355) (lf 95507501207548606221221916) (lf 15772442787) (lf 3211591))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (lf 2751782947) (lf 99135754527527676485861384) (lf 7315529777)) (node (node (lf 82209907429036952849055752) (lf 13892911144) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1062946280693858444) (lf 14698569875) (lf 25636585534)) (node (node (lf 32437673615379) (lf 15033172035) (lf 32437673615379) (lf 32437673615379)) (lf 12148056213) (lf 68725987057749) (lf 3375401)) (node (lf 6510092321) (lf 4228341807) (lf 130307766132901) (lf 3490125))) (node (node (node (lf 1122313) (lf 11543830572) (lf 1122313) (lf 1122313)) (lf 10920940892388331929636) (lf 1925315) (lf 2023651)) (node (node (lf 12013723795) (lf 123156845821996) (lf 12013723795) (lf 12013723795)) (lf 3288719405) (lf 119311307415701) (lf 3252619)) (node (node (lf 51129505521691) (lf 14228774996) (lf 51129505521691) (lf 51129505521691)) (lf 94902964506261946789871642) (lf 123710025195679) (lf 3391797)) (node (lf 87650737709102135901454371) (lf 17248559295) (lf 860201) (lf 3211615))) (node (node (node (lf 42334217707533) (lf 1753095) (lf 42334217707533) (lf 42334217707533)) (lf 10994520702001000833058) (lf 15906480269) (lf 17249018089)) (node (node (lf 46732801187861) (lf 138550545711156) (lf 46732801187861) (lf 46732801187861)) (lf 106114751783085) (lf 5973385289) (lf 3326221)) (node (node (lf 2214846491) (lf 15302574180) (lf 2214846491) (lf 2214846491)) (lf 33539064504365) (lf 12986944727638820388896) (lf 3244349)) (node (lf 29140078370853) (lf 46734412161093) (lf 15906726059) (lf 3506533)))) (node (node (node (node (lf 873787397950718084) (lf 3359091) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229469349) (lf 8412634141899923931268) (lf 139104127639725)) (node (node (lf 1695903) (lf 123155772080156) (lf 1695903) (lf 1695903)) (lf 90673421238059478307651620) (lf 1008921229322191048) (lf 1711436586065690716)) (node (node (lf 2214780937) (lf 123158187999296) (lf 2214780937) (lf 2214780937)) (lf 12550824099) (lf 104576584825608357357961242) (lf 3277083)) (node (lf 2214846493) (lf 1564735) (lf 59930430971973) (lf 3375433))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (lf 3154436131) (lf 8560262138234951729288) (lf 1657384043480219696)) (node (node (lf 14026940553) (lf 125355600674856) (lf 14026940553) (lf 14026940553)) (lf 3154468903) (lf 51132995625029) (lf 141304224751841)) (node (node (lf 10404369013426501156891) (lf 2031683) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 170428463464486) (lf 68725987057693) (lf 3506473)) (node (lf 123705863954589) (lf 106115691405487) (lf 1044961022799544484) (lf 3375445))) (node (node (node (lf 2751602697) (lf 12483354682) (lf 2751602697) (lf 2751602697)) (lf 11879653543) (lf 5436448781) (lf 2056403)) (node (node (lf 5704425491) (lf 102266661453876) (lf 5704425491) (lf 5704425491)) (lf 35737416605737) (lf 117112082825364) (lf 3326211)) (node (node (lf 85837127663780156267462668) (lf 15034081376) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 105015911211163) (lf 1004422578034032798) (lf 3522869)) (node (lf 15235063971) (lf 17248559265) (lf 57731139051561) (lf 3342687))) (node (node (node (lf 9887797121270329483268) (lf 15301640199) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 102816082665643) (lf 778319) (lf 2056315)) (node (node (lf 117110136283283) (lf 109963645616186) (lf 117110136283283) (lf 117110136283283)) (lf 106114751766673) (lf 136903762043093) (lf 3260687)) (node (node (lf 2080595991) (lf 16644833376) (lf 2080595991) (lf 2080595991)) (lf 68723570860077) (lf 1153045214564909216) (lf 3350935)) (node (lf 55528894308389) (lf 55530236715013) (lf 7315742821) (lf 3424615))))) (node (node (node (node (node (lf 548899) (lf 3391851) (lf 548899) (lf 548899)) (lf 88253503491431971867082756) (lf 97926681079912863791333380) (lf 68726792478765)) (node (node (lf 112711552966797) (lf 16912539772) (lf 112711552966797) (lf 112711552966797)) (lf 129205167055019) (lf 1712209) (lf 1007723)) (node (node (lf 810733704834072708) (lf 123157785346106) (lf 810733704834072708) (lf 810733704834072708)) (lf 3959857203) (lf 136904298930389) (lf 3391763)) (node (lf 86441664369572614550798358) (lf 35738221912093) (lf 7181475939) (lf 3506497))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (lf 125906229436549) (lf 963883583311200390) (lf 1135037413930598604)) (node (node (lf 5435957261) (lf 98967321215016) (lf 5435957261) (lf 5435957261)) (lf 130303739125901) (lf 5704933395) (lf 141304224768237)) (node (node (lf 1261056275651919880) (lf 13423370312) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 11363464594523139899412) (lf 53332555817045) (lf 3522845)) (node (lf 2214830097) (lf 4362592287) (lf 13134568226422340206628) (lf 3162443))) (node (node (node (lf 188423) (lf 3506559) (lf 188423) (lf 188423)) (lf 95668787273862) (lf 12175328519692063703106) (lf 1007699)) (node (node (lf 1812127763) (lf 105564659515436) (lf 1812127763) (lf 1812127763)) (lf 11745452199) (lf 12544200349672429731908) (lf 141304157634752)) (node (node (lf 120409073885339) (lf 13893173320) (lf 120409073885339) (lf 120409073885339)) (lf 16711688373) (lf 105180088500219139439820828) (lf 3309867)) (node (lf 123708011454609) (lf 1441187619047702576) (lf 1612345847780524070) (lf 3539285))) (node (node (node (lf 110512261111941) (lf 13422362631) (lf 110512261111941) (lf 110512261111941)) (lf 8560081976655523119240) (lf 7315496973) (lf 1126035161941164210)) (node (node (lf 3557007381) (lf 12080242740) (lf 3557007381) (lf 3557007381)) (lf 3288702993) (lf 9076798002144061571222) (lf 3514795)) (node (node (lf 88521223348365) (lf 16913129596) (lf 88521223348365) (lf 88521223348365)) (lf 1126004372998078618) (lf 53332690018337) (lf 3506487)) (node (lf 1351717) (lf 680003) (lf 136904835670185) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 1335429) (lf 1335429)) (lf 99517413499043) (lf 117111478853765) (lf 8389501005)) (node (node (lf 1187975) (lf 102265050841116) (lf 1187975) (lf 1187975)) (lf 1053944579064422562) (lf 6510223433) (lf 16980599019)) (node (node (lf 188435) (lf 12885450816) (lf 188435) (lf 188435)) (lf 417827) (lf 1117015867454570696) (lf 3424537)) (node (lf 14966595743) (lf 68723570810925) (lf 7181459491) (lf 3195205))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (lf 8412526040113556504708) (lf 99135754527527676485877828) (lf 1135037413527748780)) (node (node (lf 3288604689) (lf 13087604776) (lf 3288604689) (lf 3288604689)) (lf 1062946280693907620) (lf 14295916691) (lf 16980590828)) (node (node (lf 32437673631771) (lf 14228676692) (lf 32437673631771) (lf 32437673631771)) (lf 11363464594523139899412) (lf 51133398294557) (lf 3178785)) (node (lf 53330676293661) (lf 4228341807) (lf 130307497681061) (lf 3293515))) (node (node (node (lf 1237127) (lf 11274616839) (lf 1237127) (lf 1237127)) (lf 22542605918217) (lf 1925325) (lf 679987)) (node (node (lf 12013707411) (lf 13892943916) (lf 12013707411) (lf 12013707411)) (lf 8781505959783715651750) (lf 12544200349672429617172) (lf 3187075)) (node (node (lf 981871590655615122) (lf 16644636744) (lf 981871590655615122) (lf 981871590655615122)) (lf 16644473000) (lf 6510338079) (lf 3211569)) (node (lf 2885984291) (lf 1441187618913386528) (lf 7047258185) (lf 3244381))) (node (node (node (lf 900812293645844612) (lf 1695879) (lf 900812293645844612) (lf 900812293645844612)) (lf 32438613270563) (lf 14027432077) (lf 16712130793)) (node (node (lf 5704687637) (lf 123157382692916) (lf 5704687637) (lf 5704687637)) (lf 4362477585) (lf 1777753) (lf 3211529)) (node (node (lf 87971467575436) (lf 16644735060) (lf 87971467575436) (lf 87971467575436)) (lf 35738222026797) (lf 106389051217826615441096736) (lf 3440955)) (node (lf 29140078338083) (lf 1728707) (lf 7315742763) (lf 3391845)))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (lf 95119098552453) (lf 125907840311429) (lf 68726792429613)) (node (node (lf 1302663) (lf 109961632350236) (lf 1302663) (lf 1302663)) (lf 33538393350181) (lf 101553310987325458780586000) (lf 16846119099)) (node (node (lf 2214780949) (lf 13893107776) (lf 2214780949) (lf 2214780949)) (lf 12550840499) (lf 6241869851) (lf 3162395)) (node (lf 14966579351) (lf 95509714830349899919687724) (lf 1053967672365564066) (lf 3227975))) (node (node (node (lf 10000375941) (lf 3473789) (lf 10000375941) (lf 10000375941)) (lf 3154452519) (lf 128106595147973) (lf 7047094321)) (node (node (lf 10805715085) (lf 116559507521576) (lf 10805715085) (lf 10805715085)) (lf 1433647) (lf 8043744303020015894674) (lf 210014908956734)) (node (node (lf 50029859659795) (lf 15033983072) (lf 50029859659795) (lf 50029859659795)) (lf 99517749035156) (lf 53332555767837) (lf 3408169)) (node (lf 53330676293649) (lf 4228341791) (lf 130307497435301) (lf 3178833))) (node (node (node (lf 22541129293829) (lf 12080021511) (lf 22541129293829) (lf 22541129293829)) (lf 10920940888539839889416) (lf 1925339) (lf 2023635)) (node (node (lf 7748434236364146507923) (lf 125355869110316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416622121) (lf 118761551708356) (lf 3260675)) (node (node (lf 51131384602653) (lf 1753167) (lf 51131384602653) (lf 51131384602653)) (lf 94905178124558541550665770) (lf 123710025162911) (lf 3424565)) (node (lf 11208532131) (lf 141300197744801) (lf 7047028777) (lf 3244383))) (node (node (node (lf 24740957888517) (lf 1753223) (lf 24740957888517) (lf 24740957888517)) (lf 10994736874783114616866) (lf 1695823) (lf 17249018073)) (node (node (lf 46732801122309) (lf 105565599039546) (lf 46732801122309) (lf 46732801122309)) (lf 106114751783081) (lf 6510288969) (lf 3162383)) (node (node (lf 2214846487) (lf 2031830) (lf 2214846487) (lf 2214846487)) (lf 33539064504349) (lf 141302345490593) (lf 3277117)) (node (lf 24741763391493) (lf 55530505183301) (lf 15772442795) (lf 3539301)))) (node (node (node (node (lf 1089541) (lf 3391859) (lf 1089541) (lf 1089541)) (lf 125905424130181) (lf 8412670172895966150788) (lf 139104127590605)) (node (node (lf 1695919) (lf 125354795368476) (lf 1695919) (lf 1695919)) (lf 90673421238059478307602444) (lf 941365585509941392) (lf 1711436586065690684)) (node (node (lf 5972959255) (lf 125357211287616) (lf 5972959255) (lf 5972959255)) (lf 12550824083) (lf 14967070931) (lf 3326235)) (node (lf 35736342749213) (lf 4362592315) (lf 59930430971941) (lf 3408201))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (lf 319523) (lf 8560262142083443769480) (lf 202317387923504)) (node (node (lf 11879587985) (lf 16644374568) (lf 11879587985) (lf 11879587985)) (lf 4228243499) (lf 51132995624981) (lf 141304224751809)) (node (node (lf 10404369013426501148690) (lf 2031811) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 170428463464470) (lf 68725718556749) (lf 3522857)) (node (lf 123708011454623) (lf 106115691405471) (lf 1062975421309026468) (lf 3391829))) (node (node (node (lf 4899086345) (lf 12885426183) (lf 4899086345) (lf 4899086345)) (lf 11342766217) (lf 6241755205) (lf 2056371)) (node (node (lf 29139004465171) (lf 105565196386356) (lf 29139004465171) (lf 29139004465171)) (lf 26941055115281) (lf 118761551593620) (lf 3350935)) (node (node (lf 85837127663781805736230924) (lf 15301640271) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 138001528610971) (lf 1843297) (lf 3359031)) (node (lf 11476983971) (lf 1153027620231053472) (lf 7047028777) (lf 3375457))) (node (node (node (lf 86321394720901) (lf 15301927012) (lf 86321394720901) (lf 86321394720901)) (lf 102815948431523) (lf 1712335) (lf 1024123)) (node (node (lf 99516339626117) (lf 12482895930) (lf 99516339626117) (lf 99516339626117)) (lf 106114751733905) (lf 123709622509769) (lf 3293455)) (node (node (lf 6375596059) (lf 138553498501216) (lf 6375596059) (lf 6375596059)) (lf 68723570860061) (lf 1153045214564843680) (lf 3375425)) (node (lf 55528088969221) (lf 55531042086981) (lf 8389501035) (lf 3457383))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457387) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 95119098552483) (lf 117111747322053) (lf 8389501029)) (node (node (lf 918820095555379332) (lf 92369446043676) (lf 918820095555379332) (lf 918820095555379332)) (lf 129205167022243) (lf 5436448841) (lf 1007707)) (node (node (lf 954848892909928580) (lf 125356808634426) (lf 954848892909928580) (lf 954848892909928580)) (lf 3557187619) (lf 136903762026697) (lf 3490067)) (node (lf 10805829787) (lf 68723839311917) (lf 6778806307) (lf 3522881))) (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (lf 6641602578041397330052) (lf 1646665) (lf 1135037413930598572)) (node (node (lf 2214731785) (lf 102265856147496) (lf 2214731785) (lf 2214731785)) (lf 130304007577765) (lf 12470404363979179180050) (lf 140754468946156)) (node (node (lf 1261056276323024904) (lf 1695811) (lf 1261056276323024904) (lf 1261056276323024904)) (lf 1387141674136125476) (lf 68725987057755) (lf 3359007)) (node (lf 4362346525) (lf 532543) (lf 13134550210374361710628) (lf 3195211))) (node (node (node (lf 319495) (lf 3539327) (lf 319495) (lf 319495)) (lf 95668720124038) (lf 1695949) (lf 1007667)) (node (node (lf 82814444134824463330082835) (lf 11543273516) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819226795) (lf 12544200349672429731860) (lf 141304157438144)) (node (node (lf 102815008776339) (lf 116561655005256) (lf 102815008776339) (lf 102815008776339)) (lf 16711590057) (lf 105181121531399715726917660) (lf 3391789)) (node (lf 1008911880453079184) (lf 1441187619047702560) (lf 196819561267238) (lf 3359067))) (node (node (node (lf 110512261177481) (lf 13422878792) (lf 110512261177481) (lf 110512261177481)) (lf 1400875) (lf 100344827939109294114897932) (lf 16712130775)) (node (node (lf 5704491029) (lf 13893009460) (lf 5704491029) (lf 5704491029)) (lf 35737416572945) (lf 9076770979996205891734) (lf 3547567)) (node (node (lf 720662262378037388) (lf 14363033684) (lf 720662262378037388) (lf 720662262378037388)) (lf 1126004372998013082) (lf 53332555800657) (lf 3522871)) (node (lf 24741763391523) (lf 811075) (lf 128108407095464) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 1597573) (lf 1597573)) (lf 125905692565667) (lf 125907571875973) (lf 8389500973)) (node (node (lf 1302673) (lf 105563585773596) (lf 1302673) (lf 1302673)) (lf 1417261) (lf 53331750363153) (lf 16980599003)) (node (node (lf 253975) (lf 13087801408) (lf 253975) (lf 253975)) (lf 417811) (lf 1117015867454554312) (lf 3473689)) (node (lf 10671579287) (lf 68723570810909) (lf 15772459235) (lf 3227973))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (lf 1368103) (lf 99135754527523827993837576) (lf 16040935630)) (node (node (lf 5436088337) (lf 109962437656616) (lf 5436088337) (lf 5436088337)) (lf 1062946280693907596) (lf 14698602707) (lf 17181941996)) (node (node (lf 32437539397651) (lf 1753155) (lf 32437539397651) (lf 32437539397651)) (lf 1387141674136010772) (lf 68725718605853) (lf 3506467)) (node (lf 4362346513) (lf 4228341791) (lf 125909316706469) (lf 3342667))) (node (node (node (lf 1368199) (lf 11275395112) (lf 1368199) (lf 1368199)) (lf 26940786647049) (lf 1794255) (lf 1666398938913718322)) (node (node (lf 14161191059) (lf 116559775957036) (lf 14161191059) (lf 14161191059)) (lf 1450033) (lf 119311307530437) (lf 3195139)) (node (node (lf 981886983952621714) (lf 138551887888456) (lf 981886983952621714) (lf 981886983952621714)) (lf 16644571304) (lf 12913153249393756454942) (lf 3244337)) (node (lf 2886000675) (lf 12953575601) (lf 7047258153) (lf 3277149))) (node (node (node (lf 15944059559941) (lf 14227767303) (lf 15944059559941) (lf 15944059559941)) (lf 58827831894059) (lf 15906480325) (lf 16712130777)) (node (node (lf 29139004465157) (lf 125356405981236) (lf 29139004465157) (lf 29139004465157)) (lf 91880723694654925561987088) (lf 53332287332425) (lf 3326217)) (node (node (lf 86321998758028) (lf 138552693194836) (lf 86321998758028) (lf 86321998758028)) (lf 35738222026781) (lf 12986944728738600517664) (lf 3522875)) (node (lf 55528357404707) (lf 1859779) (lf 13355992207901063921706) (lf 3424613)))) (node (node (node (node (lf 1597587) (lf 3506545) (lf 1597587) (lf 1597587)) (lf 125905692598437) (lf 125908377182341) (lf 139104127639781)) (node (node (lf 1433735) (lf 116558702215196) (lf 1433735) (lf 1433735)) (lf 59927477755949) (lf 123709085556937) (lf 2072701)) (node (node (lf 1543675913) (lf 116561118134336) (lf 1543675913) (lf 1543675913)) (lf 12148170915) (lf 6376087579) (lf 3195163)) (node (lf 14966841503) (lf 95509714830349899919622172) (lf 1876069) (lf 3260743))) (node (node (node (lf 11074117765) (lf 3506557) (lf 11074117765) (lf 11074117765)) (lf 3154452519) (lf 8560262142083443769540) (lf 202317388120144)) (node (node (lf 14026940557) (lf 14362673192) (lf 14026940557) (lf 14026940557)) (lf 3288719399) (lf 1744981) (lf 25636356158)) (node (node (lf 10404224882845128286226) (lf 15301640259) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3422871575) (lf 68725987057741) (lf 3424553)) (node (lf 87046201075363972919820304) (lf 516143) (lf 1062977070778040516) (lf 3342673))) (node (node (node (lf 2751537157) (lf 12080701492) (lf 2751537157) (lf 2751537157)) (lf 10920940892388331929608) (lf 1053962173398220994) (lf 2023603)) (node (node (lf 1220629) (lf 16644407340) (lf 1220629) (lf 1220629)) (lf 3288719401) (lf 118761551708308) (lf 3285391)) (node (node (lf 85837127537679366701088780) (lf 1753295) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 94905178124558541550665754) (lf 122610245099679) (lf 3473717)) (node (lf 11476967587) (lf 12953460897) (lf 7047258185) (lf 3277151))) (node (node (node (lf 42334217805837) (lf 15033171975) (lf 42334217805837) (lf 42334217805837)) (lf 10994736881380318609451) (lf 663631) (lf 16712016089)) (node (node (lf 99516339626131) (lf 12482797626) (lf 99516339626131) (lf 99516339626131)) (lf 106114751766697) (lf 123709622509781) (lf 3211535)) (node (node (lf 4228128799) (lf 16913186940) (lf 4228128799) (lf 4228128799)) (lf 68723570860085) (lf 1153045214564909264) (lf 3309885)) (node (lf 55528357437477) (lf 55531042054213) (lf 9224444023324234498218) (lf 3359079)))) (node (node (node (node (lf 872488965) (lf 3424627) (lf 872488965) (lf 872488965)) (lf 99517413499013) (lf 1630279) (lf 139104127590573)) (node (node (lf 927837191354318982) (lf 16644276252) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318390292621) (lf 1008921229322190992) (lf 1711436586065559612)) (node (node (lf 5972877321) (lf 16644571200) (lf 5972877321) (lf 5972877321)) (lf 1482805) (lf 16846151899) (lf 3375389)) (node (lf 4362346527) (lf 35738356244511) (lf 57731139018789) (lf 3424585))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (lf 385063) (lf 8560262142083443753096) (lf 202317119488048)) (node (node (lf 14027071633) (lf 138549740404776) (lf 14027071633) (lf 14027071633)) (lf 11879702699) (lf 51133264076869) (lf 141304224555201)) (node (node (lf 102815008792731) (lf 16912449603) (lf 102815008792731) (lf 102815008792731)) (lf 170427658059798) (lf 51132995575837) (lf 3195179)) (node (lf 106113677893777) (lf 105565935485086) (lf 1062977070777794724) (lf 3424597))) (node (node (node (lf 40134926016521) (lf 12886007872) (lf 40134926016521) (lf 40134926016521)) (lf 11342749833) (lf 5167947789) (lf 1859795)) (node (node (lf 46731190509587) (lf 12080144436) (lf 46731190509587) (lf 46731190509587)) (lf 3288703017) (lf 122609976533143) (lf 3416479)) (node (node (lf 88521223397525) (lf 2031695) (lf 88521223397525) (lf 88521223397525)) (lf 138001260044443) (lf 53332690051161) (lf 3408183)) (node (lf 15235080355) (lf 1597507) (lf 136904835899593) (lf 3408225))) (node (node (node (lf 95118293082253) (lf 2031623) (lf 95118293082253) (lf 95118293082253)) (lf 129204227498147) (lf 1695943) (lf 8389615723)) (node (node (lf 117108525670533) (lf 13893058618) (lf 117108525670533) (lf 117108525670533)) (lf 864788446912512144) (lf 136904298930391) (lf 3326223)) (node (node (lf 4228112407) (lf 16644866148) (lf 4228112407) (lf 4228112407)) (lf 35738221977645) (lf 1153045214162190496) (lf 3408193)) (node (lf 29140078338053) (lf 55530505150469) (lf 7315742765) (lf 3506535))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15ca5a5c493015219023f8c7f10b492d262c4858b13392d1e29984c6968b19142634b4386062b325a0c10f021a26a256dc37115b5271e0fd8a848f7b0ddc4e3442f8f7a10bc418879c95bb0fdc56e4b3f8656294632684c68e73294439c4b3d8a02139259dca090c812ce62f085ba966f06fc52b4b3585f60bcc04f474b85de1d2c0454b338fe2168a533c1a90ae51fc653387f08e1b1c3441387e1166313d458b4aff89ea2bfa597c6070d391c4e413870c8dcf1b9c38946f78dee022a596c9e302512cae2c185c09653064c0a74b278f021d8456f4b25810a0ac2371c6e30e712c8e23586ae9643196433985b8935b26b412c4737904e1cda58fc22106692c7623885bc9637039c57f4a13942615ca4d6c9ad0e6d2c6624681b308660f2c4d6879e962f12342b94b1586de2c523d4c7a908892c560d383c6948b29145844b1383660ba4030825902521ce440a870e962316ac587c7ed0e692c361fb85d70b55063e27881b302450346068818e85230a441aa4b0b8b4e19242644b0989de0fdc2664aff83522bfa583c651160b1424581c5df0cf12c062798aff80c204a257ec6bd0d5d2bee32c85e30b712be606b817095ef03b42644af58c3a16e2579c4110b7907d60fa825895e30db41e247ab8f9e1b5e22286d70f552bbe04282b295db196c20384f909a9063e0c7814e8e231f9c3884aeb8cb21a9a574c40f0b752b9e4d6870c95c70dcc5714ae585020ac2571c30513ad2b862ee848d08612b7e11c833a95171a0c1d88a8b0d392b762c185a295b71a0c1ce869d15b326fc1e24ad78b4a190c34e4ad58b9e08e41294ad38c8e28c2568c2390baa0952567c0ed065d2b361c683269597104426a4ac98956136a563c21d082e16ea562c551095e1382561c3a707892b064e48ab6957f12ac26a483b907620f43a847a5880e1352366c6cd0f4a111255ec30506d60c9a55dc5830b492ae617684930c812ade33e869c956b272434e4ab3904e20ca558c3a70ba62642557c0a9014e0f2a556c1930a421562555c68906a92aa632386b4954f190c32385a7154b26941934aa390661efe41387be95430ec419e4a9f8c8e1a7a54ec40b0b6d2a6e251852b09951e9e32c86ac8e471e9c22246e58dca1c8a374c6e90ed20d5a54cc27d06d12a5e25484d694af0eec52b4a95830e29f61b28369031629f2549c2f1013d2a4620584dc951f125c2bf4a8d86fe0dac4614a8b8d6a2a264ff882c944714cc2b947f794461fda543c9e109912a16181832a950709f41564a81874e0f2a53fc37f0706236253ec2c7013d29ee2d38a798fe21b8c3ab832e94ef083419a4a758c3e16e2390c8310e4129ce23786a694e30f34192c77f06060c92537ca4f087610f4204849e8f2f202c3cb4a6d8cfa185434e4a6b8d061a7a530c6670849291e5308a4694d3194c2dc4a67902a20d2532c40b0b75298e10382f104820992530c43d0876101c24f4a5f803629761f483eb0875296e4d285a694b30aac1568473010d295e1de809e94ab0b0c0c5809e94a7082c2dd4a518dc61d5a527c47d08fe10f2392c6e70e490bd617a809e949b19042d58a4b901e1fb641887ec949312ac26b4a47887a10ec234841c8e2f20ac38b474790621d1a522c573142328443de4a438c3e1aa2520c2170bc6099251fc9950efd1cfe415873e8aa7154c2914a3d8cbe16ea51dc4090b7928e632e86ac925b24b400d4a3790e2254c04f4a35895a03523f7c8270fdd23e647c885b00351d0e40587429467237447986bd11e128c64f483c4945f1ac4516c9ff0fb928ae0858a1f067d28a630e86ae944f26bc3994a2583260532511c83d101928861d886b4943f048c3aec75d107a1c2250ec08b088a1bdc50dc82b0f4d285e50b875c9433197c26785ba942f1ba43be83c6942b1a443554a138f0a1f963f387e4905f20bc508c8310fbd283e25484e6941b0e9c1e34a0b8b9218e2504c9bd101d281e31c86b1140b27fc40649e98d6627a441d47fb904e1fea3b3c6e70ecd280e2f085b894031fac4ffc83d107527f63fd89fb904e21024fcc6910cc927de3fb85c28ea7063c06881128dbf069c1e643258dbe1d4c19249f58a921ac24f9c4a909c927c64208761904e1d824f7c4ab0cc927b611c85c293d706cc1e549e9907a1df24f3c6e70eb5279625484e093c71d4c418870a93c31f0c3ac481b9036193a4efc08b00c61bd441486ea93bb040419a49db8b86192c19f46ff8f321b7604586dd0dfd276603f809e93af07cc19349d5871a274e100832693a3077412349cf83f60c9a4e6c3050d42272e19489c98dc220ca3e1c6e50f85271e1828328938b0acc15781d7051927060d989c0938726fc1e349c1878e1a7c4dfc77f137b20c441749bb8b0607dc11c85a51373170c4dbc7eb136b20f43fb49b385b608e41e1833b13631df44d7c83d0eb908a60058015045126b64138780935705740ac8075025e04b44d4c00701161b3c41586f68da7001c368c6d30da1269e2d289a58eae268e40a87f093430c0c19447878dce1e1a4cfc8310f79267600384450da220943d446e18dc21d524cdc6830d3926660a28368932f1d7419e499590621d4a3a5c6f510521d2a4c9c1c10376027a229c4530035264611c898f8b86192c19d498d847e170a4c5c4890a7215ca4c4c40b09a9261e48488d706da0e744c2c2e30789) (ReplayFast.packedGroup 6 0x26bc56f4bcd8b7616e4237841897932f245e5c36f070a230a5e4cbc71146229c458884d115622bc185839d162a039c0d3877d0efe1e043b4899f0e26048c094805900ba1a2e1a9851984da2aaa1a9c10d01ce0c2c36d8b4104d20d4c1aa85190c8a1a2c263853f0f5d2f1e07381a717872f0c1ce88c311f60b6c03083cd178b2b9c0944bc3878e1df43c089af0e26048c094805700c2016c491894311f62ee41858b41178308c419d4bbf8c1619025ddc90111d22eec4b64bbd83ee09625ddc8cf177622d24d9c379061626ca5ddc89706f20c2c1a2891713670e740d389b297730c2c11a833a976f22c445589a8976b01fc1554bb38cb6135a589c97903e22b96499895910ee26a254ac2d90bfa2872537c417007e18941594a5d84fa2e7400c4a47863a2e5400b4a35860620f419489d1932a1d7a4a0c6950a4524f634a814b0aa2148a49cc42309c524d62c7866492630c7418d8450925b0c1c18486d29253243c157892588e2136a487c46f09b5238634a882906c9154e25586950292154a438c2f305f621c2464c54b0f5e1b5c25386db0b0e206a456c31d1469224e30388ba90e3295c04f813f06c120ae415886d86360da2431c66309b520f6181833c90630c0c19d482b8d2a1144414831d06d120a60a58450904f005c40948258cc60c6c411c3e909b51dee13d827d0ef6027a410c0171009207e5378a46903b13d45894815812a2a5200dc879003520264428808900f2204403480590be2012401c8571005204e438892c8ffb21d43fe47e790961f9a3ecc87d0fb11f2e42787ca8f8f214c3e347b990ce1ee2405c68f15c9115e436845687d701441f543df90c20f7a317c47f13a1013e027862e884b11fc212442388fe108a3bdc86d0ef5108623c83e30841115e43184568033006422b400f801e115a00bc01708ad006e49a801a9013250400d4807927a006a402c90f0035200e470801a8ffb24c400d47e79126006a3ecc93900351f2e456801a8f8f232400d47b9924a006a3bdc92900351146228801a87d70fac00d43df87be006a1f6c3ed00351126224801a87d30fa400d43ef87de006a36dc77b0db51de63bd87788e3b1dec38e46f38ef61bca377c77b0ddd11163ec844481171f6404540078fb2001a36ac80b0da91bc640586f08f2b20943ca472390561c8a367c82b0d9d1e4641587ca8f1b20ac3c6477190561dc237ac8290de91c5641487148f1320a43c841858f12061239ec7890e791cbe413872e8f3f209c3cf472b90621caa383c8310e0d1be641886f88ed720c43b547058fce1c1237ec7e70df902ce3f380b28e4f20543934467902a119a3d9c81510251ec640a87fc8f4320543d04729907a1ca228dc83d0a351c0641e8700818f20f4063464f9042193a3d6c8230c9d1cbe40f864e8e57207432745ef901217ba394c8030bdd1c9e40385ee8e0f20142f7451b8f8e146a253c7b9094d119e3d884668e0b1ecc23344458f5a11120e9c72f03a5061639581848e071ca40c247018e4e0612063c703018d1bf638380c68df31c1406340b38e0202ca045c6fd01151bd637a808a8db31be404540078db2001a36ac6d5000d1b6e36d800693570de44d54a4794ba291a589c5dd16252d060228b4096930f9c5a44b1b89de2c6a54ac09b152926ee2e789ba93bf010c4ef4b6d8cce2db2572c4ab0a452a8630d8ae494ef0c5c53b4a6186162a82253c3e5094d10161f084048a9f11ec2a7440387c2100a031c04300c510860248420892b11dc24a49d187d6298220cc3e9083101a6025806880d7012c035449d88fa127224fc47d093d126e23e849a82270134089462f858a2742122c04f0489091e02782468ab312042ac44b587da12d220dc3e90835120e241862e8c63120c318459587de16522adc4810ab510961f584248487013c121442387d6108a036c04b00d92ab62408aac8ea701343a94bad890211f45d64bb18b06170a1b3c36701151d562a08754975f0c2418381f90da5286e2228a1b0fa51b3e3678006975b15e44ad4bab8472095213fc27f05591dbe3c4876e97531d443b4c83d0ed1295605e8a54974f192c2d24ba58c960caa5d1c2f9013d2e8623580c0903720f440d4b9f84fa0d8a5cec69306c51b4609c80070da21c625cdc35b05552e663588b978a921382528ca5106512ace47f8ab2972b1a4c14083628e5b022c37a88290e59265e41e89968eab0e3c079875489d308e42e344e389c6195427446fb8cfa1a7a1b3c80b0df50d861b3865d06c12e4e0fd88d497230c0c56f475b8f120c0c3ad8328883b0fa420e4b8f87360f724fbc83d13ed2e36195873904a52e2e2fc85be971308040f988ba970f0c0c4eb42f585fa0bd25c2c0d706512e0e24686408eab1d541944ab390b6027a3aac75515661a7a5c0c10b0a9213924fdc5490eaa27ec3584b7f843a16e25bec20704fa0aaa5bdc14102d52de633e86b48d9720a436580068f1f20943c74b77856e0cea5bac2b70c712dce086812496e3196c3554b6f89ce13a4257855896db13fc2724b6b86522da64f084c696cf1e1c1e347af8f5e11125b2c33902412d8e27880ed16b92d8618a833496bf160c2e78ad5161e16925aec12913c60ca25adc5f90d592d66182836b06512d5e181833e96ab12a427c84d696a7140c26e4a6b86ee29aa5a8c4d9169f198c19a4b4d8fc2)) (q (ReplayFast.packedGroup 6 0x1394047842500d210e24d9c3a704da26bc3b0877d10821ad42a4857b109626ca578c2db15e126ce468897105b627aa425c42309c109b618583a715bd08ee21184e682a72eec4258153047609b4466484b90a6216c4d9884a969b06a429a84f1169a2c6a604c6ab0d5e1a34347862317d5301e56f8a2704a526ee1d8830b13762982602c50111d5300e1ce8bfd962a2fee3be8bf593fe2fc634486b297d30e9c1748be587961df45efc9af136a2ac25ecc6ab0d5e1a343478623178f006400b88f8977306cc593c2e9164e0f2a4ddc9ab0675209e03084f515c110ae35586af0d1a1a3c31182998032209a0a9cbbb02a60a6445288a7110e22f42158721868a22a2215c0e709da0e740d38b150efe1e043c2899f0e261f9409488b70a0213fc45788b90a6a15cc21584cc8533054c5dd829911ae23045f1888909da2f045e3850111a10a6614c81528d17152c50e429989da2eec1688299123e24ec4c1887f12be242444f830b01ce0de439086bf12f60ec429a81a917ea04a4091805700b62ff43dd89ab06761d7c3b5868a935708d45fd47218d561abc346868f0bf22fac30e89bb12fd10a63eb854e85332fbc14c8bef17e210a42808be4885313b45f284ff17b226ac5f481a90a6a039c09487090e161c3c38989af0e42267c37187e102ba13342b7857300e20f8423d834511c6215421449ab835214d4073885d121a244c488806115fe1c24385870f0e2626bc390899f0dc61f840ae84cd0ae601c4214c42917be26ac1d68bb897cb2464424c34511d50b462768bc105b609b449d895f1212227c1ce80e7034e0f143be87810e2604a45fe812284db2f04276826d0a02226416d80e7034e0f343be87810e2604a40918903125e25541ce8bfc84db0b6c5e084ed178e22344248891112a0e7403083c50efa1e043b489ff0e26226427f889b03662f0c09380db01d6043c185868915560d5c35a826d0a2e1b420a9cbbb04762f94601815309e613c4168891f130625344ba897b0d7e2a3c2bd86ab0aa21a345f5c019002e201a168c2d117962484360897c97971af435d891a85a32fac5df82d11795300e45288a918030d1445e4be591ae23045f1c3451189054e0a98be312120de444f4be397de0a661bc8bf082a7054c5f2891f1276260c43f895f1212227c0738be30d7e25ec1d8853503520b7c5fa812302522ff4600871f0e6620342e4815d0472094c14c863897eb0c2c384870b135e1c8419d8bb902ba08c403889aa97c70c2c4af887f12761aac32d86510cf60ec45fa8be314c2015c02d875f0eca1dac38883571556048c0b9812f04da2fe613489a897eb042c4ba84e50a921ad44f88ade97cb2fbc5fa8a3317ca0d144904be58d7a1aec4868913111e246c073853503522fe460085df17ca182c48e4c018762014c5ff89af17fa29825ffc7bb0fba13342b983f1090a10fa5fec05b00ae0c2c4d7833b17722fee1188b4097f30ec41858129179e1c225facbf517d52fde30589ba97eb2efc1684be585be2fd2168cb0305be0b445fa834517ca23ba5fac91d17cb07dc5af42d18bf21aba0a9c2d1123e25344c18909113e039c0a986bf17ca25ea0a9c0e7129a01844af893b0d5619ec5f189750762039c1858061021624e42a486b5108e20fc3b3876f0dce267c19d8bb906ae04a41188153034a2d045f9c3f909990b465f782d117e3222c1a2888e97df23d45f6c34511b50b461688beb92422f9e1a288f285a32f9c1684be980c22f2a5f3c0e70d7a1aec488891b17cb14d40d48aff169b12341a9c71316990b460738bbf0cf22f2c0308353035206945ec857f05a22f8e0928709135e29825f0c2df0c810b4624285c905a2123e1d8848e97bb19045ebc73710210b4603087330f362f7c218843307c611e41fc8b41046a0b4412b448f86162f3a1a9cbbf1796018433c85c901ce04a4384870b0e1e1c4c4d78769133e1b8c3f08bdd17b214d42b984cd091e0fe45ef8a6101ce14d426683e10ae611dc0228bd7075a0d4a5efc23103ce09525eec0e700c204a438787a10e1226bc2e4857f090a10cc1fc8a610f420184218847907c61b8c5ed83ad0672095c12a82dd03ce2d025edc30b15bd2f664768bd3868a246a5e5c911068a238a5dfc6510d5508ee5dd8bc104762efc3a388a3114e22fc45e839d162a13cc2788783115e22dc45c87b30cce1aec33c8b030afe172445d84850c162f2617186408e8f1d1c16d81a709e613c41e687810e6e26cc484890b11f6240c48286670d762c0c48381f715a92f065e5888906da223211dcbc904762efe444888d110e0b6c1858bd28477109c5e088a3114e22c442688ab117e22f4185839d162a039c0d3877d0efe1e043c189af0ed21c844cf87ed0e261ecc0918129116e043c3338bbf17b20d4c4ef823b06752f6603a8023004a057429a88b90d7619e458185c9161622ea5dfc2e100e202ac0ae853511721aec33c8b030b922efc45d4bc184d61d1e461830b073a14fe5938b1484d70e9c07381a705b60f343c08713024604a402d805700861dfc4cf87470efa26bc4d9826b061a2f02135c8fd11ee043416d80e7084e2d0436986cb046a1e2c19d864d098e132429f852d080a1ea40fb826b0c060a6a5ebc0e70a6a15cc266847707c22d025e4cbc9111222344438bd585b60c2c1b68bd3873a2f4659383c4979f) (ReplayFast.packedGroup 6 0x330e182826a99830b7c17488c4997f32f45a086f70a9a06843814cbd87720edc37b4cbb83d6169265cc1ab0ae532de1b78cb5835a0f1a659c20d15de006264ccc99098e1f3e65187ce99630c2c64a4caf8a4a15ba656c58b0b8932ae0228043024d32a623b863e994f0fb41f786648eef001c3bb4ca588ee11ec2b84ca3898e117426447cf8dae1f3c2a34ca19932153a64fc3e507c213221cfc19f073e0f1a64ec61f0d59326e36787d30a9d1cb634481790e5a048a64cc4a30a26131a63ac0ed16b1146e25185250a96146a396c689030231d237ac6f50dee1e2c36784a5098e132422e840482f305dc0bc86b4836f1cb40db46d1818a1b4264bc47b0d6132561f283e71035324e344854d18e9322e34483b30d652ea663d85ab07fa1c8a3d3c7a70b7900b601688a7116a22fc45e8ba91916324c35786ab0d1a1a3c641862311460db41ce4c938366069c45c88870d5e1aac346868f19062c8c239857f0afa05b427f8c918326156a641c8b3190532061e0834a9753229c45483450d120ec445a8c8b061622940768ba9110e0dd45f2cc2906512ea645a88a501da22cc35786ab0d1a1a3c5d48373114600dc3118c8097530ca45d48be499171af435d88a9117206cc64388a51806221c1ce836d0cd619d44518c8f1176324406b8c8a992322cc0b5817114ee021404087cb0632050c19a801705521a343564c8b991a22dc0858c8b09421924273841f0b96305442187b10b81323e110861f16421ab2646ca610eba063a645c6890616160c60a872f10810e761ce8c8998360f1a643c0ed18cb0dac6324c858c121ea2641c00f1903006400b87ca98ff00340844b838bba2e0a63ec0cb021131ee2fd85850b4931e62518525098d31de2fd863898eb0ed435a4a078ba6281a639c099011e0bfa638ca050c7131be029812898db1a3430b86ac8533003c14c4c6b87422c52634c5a70fea1fcc4f387c30656193457b4c678d5e17e431c4c21922a3082632cb59132a1dfc1d083c6972707cc5c94c63808a010c0924c6183e630b262fca3f078d31763be89ff0d6d316e3ca892d08420cac2e08c598f621d5a62bc3a907561b6262ac58318a7173c2d24c4f81ce14d46278b1a98a31fb43ce4c4f8e16267c5844c4d8c3a185c612c8e71849312e0fb85a4989306cc0d3889a982f0ba40d98c170795311e3f2856e988b267c2664c0f891a18fc40c8811102e1b9c6074c4389e2039c29a84c6988300540068106982f1e143f287810f3e1c4c60b4a4d85be182c2468a4c987f149429887ae94631a241d08a30987b1fb44078638805b00b460e890a987308e42e78c3898771e7c4084c398b06171261bc0ed065630d63ab86e317df01845684bdb8a022c0a5e7c3b117b500b60168c1d11ea242448086bd05b62fbc461830301da07cc19587510eae26bc3718c35179d2f1e0078bc6986b0e6c35e86ab07ba19441678c3504720cfa61ac3391206094412980610b921d1c47d4bcf8d7a0b6c46181f3060603b41958bcf0ea12fae0078bea986727441954c0992c200dc6044c318a96153450e4c2f80b606c40944c2d80c2177412c4c2b8252048c02d8b4085bb015c12a40c7894a0434063407185ba01c414e442b92a600dc2154c2998161d42609c00f1825309e25284c6984b006400b800f1005308e28089109843006400b800f1009307e39e87a2983b0ec460e48218d561a3c35786230c36245401b801910413076185868917d22b7a608c5310ae5303611a833b17d327c43594be58d5e1aac33d868d0d1e0d5c095816b02da00d42398017021100b60168bd987820d3a5eac0fd01ee201a016caf100592f0e27f8678978326543bf8ac296331dfc50642db91fe0b6a578c3c113670c7c1a5426b81da0ca2016c02d04d6242a3a3c5010cf114fe03082e90bba2c62227c97d09fe25da168c55d0d8d00b6016826b11fe0b4416dc03717b10b4635d890504db06cc5f4426b84da1d844208c1482a7122450e40d18a92020e20f84e280fb120423f84e112ad00de35586af0d1a1a3c311800e805b03440a9802d11b603f40b88037066a197435586bb17c900b61ce8bd5119e230407e817100fa020c01b802d00720cd432e86ab0d7619d433988d3093e26cc21f81b31821054e5e08153111a230c48081a705a2039c3a3826b1785054e1ce830b17aa14fc44440d182a6034422380930136113c473808902e205b407b814e81a3034457888c31202236c1d382db183e1aec48281b307961e043c287130f3e1f946068c1c983f1aac357868d0d1e2f1c30e846b08e6241c0b8816d03ee035c07b814f032615f4482881d183b23ec5ddc50112052bc6068839d15e21aec5dd4c1b8efa30664ff8c14982f06cc6064c15873a2fc2578c6ab0cf62bc2609c01700321f1a578c39d15e2233c46884ff11a606cc28089b31823232c3c087850e26303e3cf87e518192bc64f48af0981727fc35940d181a2214c5ea885a81a3034435d8c0b17cb230c48282db03660e9c5f24c0d89e201842ee848d160210cc261857298170e745ddc9b30efa26bc1364a8f8bf219024d9caf111a6212e0d982e9079508ee03085dd05d22c34587825881a30f041a586ab0d5e196c328867b0d1a1a3c06889b3120608ec4258753032a05ac07b811281a32c0c314846f08d62a3c239817102da03dc068814f155a))) (q (q (ReplayFast.packedGroup 6 0x1ddc1cb4d7b80c208e418188f711fa1d9439d8adf04ae2b4415c81e903f20bac5a04d79867e1d740924d778692174c4534d758692229a540ca810d760b6c4618d49120e0d245fb88a69acf0b7c6164a818d762a046b34d6f81da28d2633c73918592a0633b85c91ade23d435d88ff05b61aac461868f0d1a2f1c235857f05c6066454087830f66319a6b9c7f51ae31cf46164d6f8d761aba6b6cbf711852f061818bc1064d18ee076863a9ad70c0c1934d6990361d426b3c71d12052f4617483a717a135960cc802c9ac7177c2db4d6189ea357e0d982e900c212342ee81290e1e1ecc31f4d5d8ba608e419f8d3f0b85356e35d871c9ab326345a04b9989522e626abc34711b535560d481229a931aac3478d490d5d354e35d86aa9aa30d1c453453f89ea14fa6a7c7a10fc535361748c2c9a97083c11184529a9323fc30b861d178d351e1a288f49a8b042c2a48938935b26b41e64d338cc6135a695c4db0b6a1ab2693c4f11a4d34a61c1837111b5349e18180ed168e346e4f0832887930f243208cf78f661e0a634c3c7147e330a627c66709f627925f3c6cf178b1e4c21042c581d229c41e680231789077616281dc892b03a424a81290e1626544cf832b00562bda5efc20306551256011802509292e7e18d8b9e8f6f0c740a083648adb06cc08686cf0dda15b41e587810f0a1c4c3f281290ae202ac24680628adb0adc1768b4083bb0774144452d8fca1ffa0aac88501ce15b40aa88bf0bca17844a78423130213cc1fb897709fe199c29685490f6e139c0858347069223cc4908381074e28d23dbc4a109920d243dd892113fe0e9c35b452d8cce13fc27084e30942042c264834706921eec4798921135e0e9618183a7067905562b685c9110a0e944c085df129e108c3db87110f86346c4908be700c213cc073896311062c04092810b12ee13fc33384e7094208e4181810d15ee131c65183f90a5a05545a48329150f31642e147b7874a26042ef894f0b921d9439d87b700c2258c49f88831a520bac16b823906060cfc568810f021a07e467b47b78e760e944c085df129e01842e48be712420ba4693463b83f6313c3258649092b2a1c19543a58b2e09242b680e70b92160c2f38239074a24842e1880113ce271c5f343a58472109c63483fd0802160c2ae80e712c624fc44181a705d234cc0f585a1074a12545ef87331a56095a1d2c2e904721c2438789af136a1b8c4c6825700b62d0419f83411a6e0e9437b44959856331c091898d021a26d436d880d0f6e125431d4d3385d208e42c18ad513ee1cca634c58301ce31a46a2892117ce07ec69985a69a8b160c4b1893f11060ba411c8bdf0e66095c66b8d2b823e016c2e188010ece0cfc1a08d371a5531a62c180e712c624fc4418c4f17ce24840d382e90b06039c11c8d45099a14b463485c299f310843ca87a898d320043fc873d0fda33e412985a303d6334a627c1fb18d1311e2e185c1046e1bfa515c7110fca048c5c0856e8adb25f42b689810bbe17844a78b4d117d15b6073897d035214d433b84f10b92258c441856d117e313c2c182391a8a310c250864d12ee28ac33382390b06139c272841f0a92171462387fe9a8b08e43dd87c5136a1b9c4c685c50246331c08786ff8dfe10822b6c4f1110a17944a78423091a2c243e287bf0dce1f84091856d0216152427189769a8719246214d4184722b7c2e38d3f8f621d8a69ec4d51a77135c69cc03d0835038e02b80e30251312e32386b28c07180c6254d37861a0c3c367478d88061e343764d35881616ec32f84d89a671fd4689c9e71509314624684f300c2181c68983f70c86168c62884329a631ac4697ca050c6d34b655b8a090c7134ae1d283a30ded34a60308d278472095a692c67d074e1ad2691c7130fc134864d188350d39347e34e8d1d941218da5e1c37719862724535471d8cce2f0a062c357018a17b61aa83570bda04e438e87ae9a37039c0d38b00960b1b045824a2f945e15aa68cc0f70669343e27885331a1e1a6a654c47708f232a461d8430885f13cc1f183e507c2237c2178af69a2f1e843e046df85d21b7a68ac319062e201a511c4f1092606c45114d1389e2181c2ec806107ee14cc246869b08661e7c4194d1189e22d1a4e0c53313810ebe1d783ad0db1343e41987bf0999343625284c8989716146254d0b8a922de2684c175030215ba683c0fd01ee204a682c3110b0e1caa189c313094a1caa5c7c2cf171d340e2c285a299ab0c2c0878cd49a031ea42c386d299ff1c8c67eccbd0d6533ee0bc810f024533e63f6899f080207f45854cf1861633c267bc6f703d21b3a67ac37106ee2372679c3b10d6533c61d8835899df128c2624ced85ce06bc1e647ab8342043c09345458f561512675c17b06ad33a644d80f701fa006a673c53d19cb183434d4ce385d602be057864099c30f941f084c48f6b1ed424a4cbb8b0e32ea66fcc63193e287266ec68f190507d60f386d300ae07d20f3c1e70462094a4d5c33b13560cf266dc59107dd33662c885bc99af015c0fe825899ab0ebc19e4ba998f62ea4304872299a718242fd85a10f5e1b6c25280db09911f263e4854699a3259400c800f002e2022667c9ff0af633362a486b4999706cc1e3429992a60a62664c68d0d1e3082663c05b034a04a2662c68d0d1e3092410c8211189) (ReplayFast.packedGroup 6 0xbac16b8d7717da33f26bbc667156223d408584e70942376c6f24cfd973235724fbcb99047223ec2ea89f6973308e447d85d51206018442d84230c96190c6bb8b9904ae1ccc4d789ff1bc12e6642d842311f608e4481864b0c8635dc6f1899f0b16192433382eb05ae379419f8761108233f45cc890099fb192c11c833f0ec221042c5864300c2216447b88fd09e635e46e08cfc9bcb199c47b88fd02162d04507890109e603ac1fc84c89bc708e43af883f1bc30cfc6efc10b1bbb27d42714d778b16192c11c85d51206018455888f5036a242c47b88fd09da13ec27f8901120a12346bb875f0e6a1e743ef833f15be095c12a843314460ae40158b409aef06d44858649133e35dc6884bed86062fb26edc1e917d92ac61d381b5121619f46ed86b313fa2ac26edc1b51216376633e8be89baf20fc3594dd584720d026e9cd370ded374611c8dc8945b1ad4516856e9b9f12a427d86671b9b2dfc26b4dcb8c0207ac4ce4dc98d6627c41a04dc78202135a6e2c4fb1205370e41f87ed0b45370606d80eb0d9d36fe2958a1c9877190461d8432969f04045a784d69b7b34dc19f4dbb81ae0482638cc710d652f46181838317a136e60fd8b5e9b6f149c6dac6810d3d36ce34f869d08c2149c3d44db18c0e16aa6d7c67d1a3a1a6a6d6c3a717a20ba45694b3b85be2cea596cb2d065d36ae06b84d69b530cbc19380e91259369e37b86d90d9e24b406c8328974f2e9c1934abb8c0e07ec55d435386a604a259dcb3b0d453696321869a953f03b454f88391066279c3df8a50953f03b454f869f04d62da63228b689b470fdc31d4d218fde20cc55b4aa783f616ac5538d209b3b17640fd82528e5309cc3944d978ba618fa6cac5fd0cfe1a726c0c9ff16f1357e2468d578ba218da6a0c4cd1a2f345c2194baf86522ebc1974bb193fa171a417c69b105e15aa595c5cb16552c9e2e58bb0950f0184181823915a235e40fc81e916812a0629d86fa8adb2adc1d389c28a7f0fc42d142db8d5a19642dc426d891a15c20daca81120a2a1c47a82db0cea06d448183a704da236c1a388a7182e14fc27a890107e2357c25480d709b109b6181831f05b62a1c47a83a7150206d44818905091a19ac33a885911ee23f40d984f5069609241368b271202350450f810b09ce138c2508549092a15c43ee87e9135e279c418832b039615b250fca1f107935060da842710b6108a5bfc4e709c206540648112964f0b6c0da8903084e19ac33a885b0846368a461cd81199509b616d89030cea035c0768a97120106d648181b504da172c483426d85b62a1c47a826d114e0e9c540890503660d1c46d88fb0ce6216447b88fd164e0b8c17682d91186187c10b85bf07e2102c48080ed09e2365c3e28847099a14c46c44b2785b62a1c47a83a7150224140d9834711b619ac33a867310b223dc47e8d850796042c087877d0f0626bc4ff87b310621acc35b823f0d0a1a1c2a4815309ca18f432f84b10bf216e45bf820b11f109b62e981b5950e23d45408905036a236c1a3826d114d06d654388f5074e2a1c47a82db11f6240c6ce86751502241442c88fd06062c9c0d181b51a8236544208d571b431acc3218c469a83107c6a04b2786062c9a6cec2db0cea2a1c47a8a81120a216447b88fd03660e9c1818da5120213c40768d9d0efa1dfc3c089af136a27fc4ca8713106220f46d0832b0252042c0e5802309c615242b64d9d874e06cc1e58d8d05da36726d2c2db150e23d41d3866b0cea12a46d1841f1b4a210c3d885c10b0626244834da59b4220043b386b7170220f26d1c4a909ce313c0ca81130192135a6d0c41f1b3f1acc32185c09b3b216447b88fd1b2e1fa440c88470d6e15342a58d9b0ae61acc31b868508c230c26cdc1531b331a143594d97860623dc47e89e70dce1d9c418883d047a2d04074832b004604a26cac7610ff62ac26c9c4250a02108a6c8c3cb19ee18f26c3c6851b0d363e21685c1136a1e6a6c6c3a905b20f2a642c5fb1909362e25484d49b131acc35b86851861361e3438a1c8ee31bdc3b883989aaf20043fd876710821acc35b86470a920cf46a4c10b09c5315634386b082a7124c0a94b8f83f6315216dca8711ea0b6c1718d7a85b735244538d57150224145c788fb091a2a1c47a81b305b6361c2e4863e85b72a1c47a88190f0e0b6c1e64d879206199c54388f5150224140d9867909f624040768303074e0f2c3bf899506520b6e16d8a8c9b0b0f2c4d8883c971f352445385e5171d360e24685dd0c7d360651f83289aeb12346ba49cf8606273a6bfc68f0d5535b632088190e7a35326a4cd4905b635b44834d7589de15ca543c903150e35d26bec7ef102218da522c4f5091a039c0d48535148935de0768bec950f2fb454380d701da240458dc4fb152d2a1e58d85c9047235dc47d85df120e160c54389c69aef2a044828b1b0606172435e88f711fa35dc19581f31af70b6c4614d77860613d411c80611af21d443ac8757135e1c443718adf185e2b4412b81e903f20ae45a04b1b8d7a2c6c5c7c9030e8f199c3a34b1b8d7a240c58d8667120213ec33c4b1b91f60d2445380610d7a08e4540890509ea0d1446d83031aee0f0434b885911ee03b46bc810d1af61c4458d8129033235f43a88757135e1b8c56f8b8f04ad35f6076826b065607cc0f481f90eef)) (q (ReplayFast.packedGroup 6 0xcaa73ac0ed098d309e06d8c269ce70bac16b8a4e9ce31a1c2a586b09cdf0eec1b04a4d87ee2932736c533178539ae20b886294db1b845364e69828a05b2733c53309993996560832e9cc7084419a4e618362016c0934e5f8d260a161dd828506c51ba609586e89cbb267c4de8d469cb7267c59f486d8d2621b272cc27b0555395e34a814506c92e762f98b9c9b03332c6c0877c9b530e0c6d44e5583f207a43694e51929e17741748061074e08e47284e538eba0cf2728c2570e6626bc4ff8e4f98960cea60bc3a7182d2c3e0fb8bbd0c162c3c5864bbd8bb62ef2726c1270eba0d026e6c4a91b99392e333867898b302e413245cf8b9e316270fc7670fe931662c18239138e31642e24deb828a25026cdc65f0b6d232664a88c888ef11dc6cd4c99993e3262526c1f7149929be2098a6e986313bc6184c518bae314267cc3e319f1031e06d80c6829700440a5462d895237aa313c627089a18b2464c47b11911bd664f86f4992f325c67f4c9988f63262607c5dd181d30de1818c36949b17745264a6f807229ba6e9c0431ba52a9e1c18aa69c370f8470f4c318bae386a0a9c47702a523ee02388fa949f11ec618481f949e207a67cc47b19f12aee2e98aba88070f842014d97849200b25dbc84d176d297618d8a5c9a330b5c6cb40c7861e031a412c31d104909fe30c827e82971a540a54add8b9a2b7249ec3191a31146e343851a902b12c449e408f811e2052683c1011a0d2f6e3338bda982723346094bc791fe2f1a5f5c96117d5376e3498dda9b2701446c9462f80a218ba212c0510849108e028842284ff083c13f4e49894a1b6c3cc84210b81391e2e982e904a5374e02d80571ba530ce18180ed18660cfa3d6c7670f59391639e82529c87206c3f54e4185020da271fc40b09b138f630d86a8942f285c4184ae795ce048a29fc53f09a938ee1fd82030b4d38e601185a69c6f13c42998383153d38d63c083ca954f181c5534e3392da12a44ba4dfd8b0617342d248e18c361aba28ec1970a3a15620a5c14b063a0054005845511c237f41b44e318c3e0aca717c0ff100d38b61fb84c89a5f34bc35b46ff8b96389c71487eb0fde124c4da8811165638b437f4cf98a9633e2716c60b05a618e2715c7fb10822fc2215c42b119d33f60f88cfc9c53182c6be8e269a2f345c2624e278402182c6fa4e2595122fc2711c4ad09b538860a0816e9c3f0fd41fd899c9c3b19f43584e1b87ee123468b8b08879306cc24683c89c2f105c70b4e1986fa223a70bcac701fe197c26d4e158fee18e24ccc2891331384e3078ab69413282434d4e1188d6127a345c67d0c0e1a2a525ca4b0b49383e348831506c93836237841c9c17246417188d09c13245c17188ce9c0f247417188d49a43181c6908dfa9c0b245c35e896e9c070ec45f84e0189ae135407d83e894db20cc5364dff979625f26fec2c7051137ee3038df49bf332f437b8df78a9a1ad26fac5830b9616926f9c61f0b7d37c6303867d0d3620b44da8b269bdf259c27889709bdb03a402c81289bd713dc26b4da389e6176c6d14c6986d631a25d1c2c3174537a61c783811241379e1c182e90789379625484f71a79378e4b086170c3a2faa6f0c06109ea04a2666c4a10c8a33342914ddb8d221a5466842c9858e0b240f14b1d88e62c726e2c37906ad36d625980cb0a4535de00b800f020935462068b50849b093419f4d47968a1a6a685c1fb061203641954d01899219242d14cfd8b42334c25184c899f714a42a5856e98bf1ea42538685103515ae246856a974b1614680452f8a5e36d2365c4d509ae0fc406b8ba50b4d100e365878b080529ee26b84d501ae0fc453d4bed856e170a5ddc1f1040624b436780dd81ba0ca25a3c1f10da52c660fd85aa956306fc5584909836a2422558c1b9013d02ae05480ab0c81240e08b811b18be0ca233fc9e71b4d181633f86050d39229e0d983cc8d17172c63841b58d16229c0da890b12062ac44d4c3471a51240e481868b114e06d448589a911b60c0c135875113fe0d2447a867d074e1aca582c607156d28d629984f1153d240e4808b0512022414282868b114e06d44858349068e23d446d8d29074e0c0c48184a91b5628d4194810b0ea22db44ff8d0a960b371448184a90d16229c1a488f5068e06d44858d2911b606cc58c8303132a216a54ac2ed0c1a2a52558c34911e926a63458d5091f708d411889a891ef1b042828678849b09340924195832a044a42dcdab065121661c68a9e8d17216c5dd85d30d1623ec46d468b92061a2c48084a91b561a2c48089030cce0c0c42d8239036a242c5f689070bbe102c6e7867d083e33f42e388010ff2279c395832b0b0207942dd468b9206199c181885b156223d40da890b10b223dc47e80ed17da241c582890509e219f467e8b470f761f143df89af13fe206c373883315be33ec3588589185e339c1db868a99fb08e425086491aba170c08587fb09ca21044fa4bed938e269455d4b99935e26d419f85c513ef042c20f84e691f72ac46a3485b847223ec2ea890300c22ac447a81b5121623dc47e8b9910b613b427d84ff120224142468bed068a236c61b80ed03d207e46bc89f7144635645a089b505ae20346cb49f78fba1fa44da86e7185e356242dc23911f61754481806110b6108c55888f513ee1ccc3dd825704aa) (ReplayFast.packedGroup 6 0x1b413e8013001a2a6400c886d027e269447b8a7902360f042fc8a5d073607940b14b9783c60b241224b378bb207f42008db0939f2b044e74ad58eae1b844d1883315ad289e076853309e21a6c41c883313ce1efc59f49e393c6048a4ecc8330c961fbc2d247b584fa01b41578013001a2a644ec8a5c8d9727641b1411b80d6004c0068a9904fa01b447b86cb1d0e25bc4c0811b16fa0aac45f820d11e617e407689c70eae268c5c743c3935e042c1d242a7821205c208dc00d00262a6413e806d11ee1b2c74385f910e20a9c08d88bf134a04fc1b08a5502d9046e49082cf13020a3c0a887b5074e160c11c89211ca2289c2ec82cf04ae2d7c0fe83510392046c3b187b1164d046e02d85d912420b3c49f896311060cec1a0830f02361b4c3b9839907861df44da8d58944f0b3c2ec8b5f03fa109c49f88830e6626bc4da858304722b7c2e28d3717891ed62ec827d063607ec1d38a27187a1ed2513c1fb0e661cd44d787ed0b4a16040f1822f10611b2e009800d153209f403688f705620abc0f2820d040e0b3c43886cb130223cc45f8a2712412a4e4da89ff16561ac420f8b96944f0e9c5134a6397021ad2365c27d002601b415788710d220c6c1b182c30d960da2513cad5144e2e423dac2530b4a08bc2c081e28d8b1b343da406d8026003454c808514c62972035c06b04fa004c0068a9900da29741b08085027e1b1445e89a580262df417c8a928d8b01ac18d8e830cdf09241a6406d94c63a240368b370026003454c827d11ee01ac18d8e830cde0aac0f2817101ae22f44bf88f1130637ec4d289c68cdf19bc009827d1d1201ac43886c4966f298c0098b7d05f229541618e8502d919be5318013142a01b40b681910cde2e8c5be466f86363a0c035834c84b725fc303898280db004c0068a9904fa298c47b806b06363a0c52a806d055e0aac2fc81e5166e0e6c4c18d2114f2058e33e86b318e220fc17487ed1bf62472035c06b0a0e004c0068a9906363a0c7448e8f02c6196c13e836314c623dc12d84a10cdd280611c8df08cdf07944bb867d11d625cc6fd83030b06390a2f3c68b1175096e035850702c6197c18d827d0cb60d8c531825b1d06004c15588710695176e268817084b709f418d820716fa096c0f1406b84fa0c6c009806b0a0a176c32f865b06c60da453181910bce081c5be82f90592027a2f3c013001a2a6413e831b00d614142ed865b06c6298c47b8e831d1e3a2433785e691ef083c6b082b08bcf0e6c2f388f7140222dc1cd82e91bce23bc34588f29bcf25dc6f3877d1cff27fc33e86b294032374490891d115219f43598a01157524a617488a480d7004c0068a9900d629745cf865915e60c6c7418e8f04fa0d8432d813f02c624a474489191cfe3a2a579c20f0c422bca745c971074e27ac3bf89bd12ee25cc3038e8a9cff3a3c0358b9f04fa0d8432d81630026003454c8a5d027e24a448c8085059e2df473f4e9385d222e273fc2e9116d24a659a892902be207633a83dc80d73a2413e801314c601ac1678a55058621c40b68191013e0be473f82b103ca083c40e891b1222248448e88a90c0e175c748cc2d091a2f7240eca6304fa39fc15881e500d6004c52a816d03220b0c04f82f9059e3a3c744831b1d0625c457c881c9d172adc1c188ea9cff004c0068a991ac217e40358a6314aa05b40c882c3013e0be413e8871059e0e6c7478e8906363a0c48c8e8b1cfd3a3e25484fb02c53a2e4f587830f663a2c24686411d1b2a9c2eb88ba9ac318646b04e7f92fa25e445c88ed12360e0c73f4e8b929e3a2c457406b94c609f4035806d055e0aac2d985e69d17238c4a5891107060ba473f4a6384fa004c0068a990636021403f801914ae164c436869303220efc16482cb055217da036c27d0026003454c831b040e2df45da80850032164c43682c91d0901ae13e8013001a2a64036820716fa2ed4042806b0032298c4368e858322027a036c00d00da0c6c741827d00260d2c1e88a5700fe0abc74280c09d13004c0068a990d221ab4743c6230c360062742c46b093519be32a866f02c53a0e10689dc9ac3188400c416384fa004c0068a990636176c3d2801914ba164c4368693032219944c489d902c629c40f2820d16fa058c26a83f10cce29e415785f909ae035c45b89730b561fd44f389c711d5348645288a9117622fc1c18d20962323bc5e8891c82c7058c26b49d98586276253cc5d30b9622ea538c27d0636004c16482ab13b321c41df45db84fa004c0068a990636176c538820f0b220b2426a84110032186443682b103222762538c5db09aa09f4009800d083611bc23882af14aa0b0c438816d0d9706441df45db84fa004c0068a99173e29741b086911766021409f80d7020213541f8846f08222c9415781e5040e0b3c59a85db14e222fc4a788f313022a9c6a68735132a1fb43654a7194e2229445788bb0706175c53c8db094e329c4553c5d90bba252a538ca710e6a35344718aa7129529c64ca87ed1b6223bc1c1832e8bb72444490891d1152176c3038b111859207640e8a7111c63584452481d917e20744a74a71870606cc5384e81881a03fc26c4e7f878a28fc4e74a3994720cd273ec16b02de02d40444e7b87620cea077c0ef125939e630f868f0d592a660a2869512622a6273bc507131133f60768bdf19fa)))) (q (q (q (ReplayFast.packedGroup 6 0xe2c4d04bad8046277a165c2cb12c12e8e2fe8c9685970b2c48a88b3869201f2398c58308fb172c2d14205891a17442998dae800f001c39882048597258423e807d07060b2a03ec07d116518c6171863096cf141c69a447d874e19f423e86b316ce211a23ec1990366256c4b0847d0cea2eb223ec47d090215f203ec07d12c12e7607e808102dd2e5e30685430d452c46307869c95f308e459340ef81de0cba551cbe9172129c672a87a8937f084411284ad07d926961748a30919b181c164486d8ba60b7c318c60f1a5901f6318895b12ae01f448a847f0902313c4a9886d0a02305c4a2486d8cce1b2a318c47f0902255c33381db89fe026e04d84e080fb01f40ed462b87ee181c262809395461a6a03ec63100fa024c4ad84ff12ad024e1db809300c22514280895681270c0c276892708fe11d42408957189e14044a9894501da30dc0fc81e9047235e45a082eb0362303a03ec09300fa255c04dc47f01361204315463188fe026c24089570cce18c423f848112ae313c4a980ed0cce13b428084ff128a256c030886d024a04a408584eb0942233442387671721233624685dd124e21a435b86b30ac61a142638d170f820fcc3d98e731b0521b624685dd124e21a4384870f13fe1e843d986b70d6610cc6c1868507e639ca37fccf70c7d1b2e23f809b090218c6270862b89c612c408945f783e60cba2edc38119690a861108b6082cf0a840b34593842a00d415944cf847a1b3a25ac30b1cf5126e3f68adc887b07ec12a43c987062ada165c34711cd0b2656189bf156d076e1a288e681730c3c086833e813b07ec5528b8e811318ac044809d0692245204ec3490d22354c48d834711ba2434489885d00da231404e80b914e21164356861d123a172c71389b91c521fac17282d3091a27fc37f83b91b1102e6486891310ba1a4418d8593050e21b41b1813f073602e41df85f7056a0b242fc861703ca24746fa85cb13721fac71482e513fe1b2a04ec66706922462049c66712ad022631580890d2219ac35540898d220224356408f8b222692044c6911aa6023c3488d5312b60d1c473809d0136024c22383c1001a0efc1d38303173e2334044837f038e2be446140b9859618c2047c31b0d220f040ed8a71050e0d8c436813f0b26199422a806d068e003400a85f90c2e02e425a8e0d07920efc04882c91c22079421e8b110bca1404047443d8782235470388ef06fe2f021e4c3c1001a0f2205cc3c103b629c430b828710da04fc18d869106c6164c332845500da003435580b9079302240efc091077d02e625484250172384424d8067017e179428385db087502e6254842500da0f0400680b90836176c26785e5087a019c0e341db80da1a441a3831b08961aac35d86ad0bf21874239846f08d602e433281df03b607841b18369027e0f2433a84d487930e6c1e08b971622235470388ef12f2252c1bf85d107912e5e009800d002a17940848171038e295462c4b118782172c58882e31c12232c56e87ef102209144694b118b9618e440787ed162226e44678add11952c464748add11c502e61e083470ce619d404784a912e6382c05c4a998606230a05cc8eb13722342047c31b001a005408484b502e205bc04781c7155a1d4c05c84e3087e108a538c06d0d220d1c18d800d002a00640a283691cfa07844f7810894bb389c1008aa49373182c4dc462b868e23cc4b2806d11b218ac2c889810bce29c2315c96500da0c6c52e8981041617842dc85bb08de18ac1438b9d10da0b2409f8349077d297652e8a718692248252ec34711e6259403685e711b126e671385cb187926961058a028d9712246c445e79c4e1fbc40882c18b960a9e30582e30c710916246863683ab05fc0914163987a37d208dc0ed12d501b60b1844d00d6004c006827d00da005408d88710556083424181d514ae06fc15341d584fa01b40098871055608340ea806b001a00541668ab1054d046e08d8013001a2a6413e806d11ee091416085e714aa1b2c4d287b5827e05b2365c013058201b40068a9904fa23dc08d8245172d1a2e51f89a08bcf2df45cb42c1848a046c34b8013001a2a6413e806d11ee0d8409f89a511520e9c2f38ba305550916124801304fa01b418d868b041a0aac639824503c61964365424585820912345c11b0026003454c827d00da23dc3da8e4305d22c441d3868a8f6b004c0068a9904fa01b447b811b0f6a0abc2fc89b905d229724dcc24914f224746fa8583047226e23dac013001a2a6413e806d11ee046c16787b514e224743038db894e3046c009806d001a2a6413e88f7059e29765e887b591de181c5af416382c609f4009800d15320064436813f0f69058e036827d0026003454c801910da04fc4d28a5d0736046c47b816314e222ec4548871055607946904a7184fa004c0068a990032164c6ac820d14ba01b4436813f14e13566036827d0026003454c816311ee3564721c1e5055621c448e81fb11b93566009800d153217e4036827d14ba0e6c08d88f71ab1379e2998df09a4334846fd4d599ab223bc6eccdd9172135666fa8d219cfe1faa0b1c013001a2a6400c806d04fa21b409f89a514ba23dc08d816307822e5e34b8b97174707941068d20972f0e6c13e82ab0bcf0b3c2f341638026003454c801900da09f4436813f134a29742c9831b172e) (ReplayFast.packedGroup 6 0x260a73ace751e2719143594b778d0a0e9c35988470f0e1d9c5bb83ca955f0e9c3a887590dc226bc4ff87110f020cec09483cb056e2abc7794d4986123522788c96d12f606cc6438f0f92123c363488eb48bdf1c442f74d139a261f12785c6b7193319143428c989e13008c783c1cb16813c16343854b0d690f961f283e115ee24aa76dc45d08c216aa38cc7190279336e2ef85bf0b72103c66d4b8b87e207945c54b518cb61a543498eda937f102c5a889bf09b103860708d1b1a19391e11c8e469e0718542b64d9f874e302a0cec38101df0f141e383a3015a06740774a6d936a27fc6cf49d594da275269dc61b1c192eee69d8d8a81df1bdc36c8bbb01dd2f262eb860b091a2f2228ec69109ce138c3318aad0a3a0d92780c9ff074e312a0d1c54d034535260708d489dff03d45ef4d0d81c2343277ec47b0d6d3bee1788e58919b0ba446649fd874e27f2531c9af13fe298c41e4d45926a0c7440244139a8a1ad2035c06b0cc6196c25584ad07da0d8c2098281001d3be649f867d19293bc61b18ef106d13bde23786289d4726bc4ff833d1a8a2de20d6c1ad0a76270a722c69110ba243448982390ba639144888ecf0ea2203475186370c7e17e466082eb173e1b64076885d121a2a144e381e51caa247406185df100a103c2df4ea38926122436c8d870f2a1ac42108bb09c8b174c348848d08ea17e4722809b1239391664e8ea3118a330440c81f31c8932de5fd8cb69deb07946fa4ef39b0e1aca778c19102993686174854d0796076c3be848d092626d44ff8da09dd70ba462ecc5d079527f677589fd0c8e2b7a4fec5d30d663bac4fe89909ddf1a2425a8eed93e21ad2775c76110821d8c3d882390ba63b0c3594ee9863a050472080169dc31a4464e4d49894a2daa0d5c0811541055e20f8d48814b14d40798ee1098e1c6436c84a5035604f42b980a502ad2a0e1068a829dcf0e040798ee58d160f1a771c371070e242446b8b6100da087c4034ed383fa3b4a770c0f3167e131c2528e5493870e244e14edf81e626824e1c9c30df53b7675a8c6d0cb61a3c76dc41109b53b6601c841a9daf062c1df4ed5828a05aa4fcc31513f123fe3e0864311fd3b4e20085a69d773aec19a4225844a08444034ea989623aa2768c2b5013d3b3e4da89ff0b86190c3584ecd8816178c21d4ecb801e10624d3c6470c86269a764c7c310893b1e3d88b2a9d6f099c0f140dd9d6e0c2406e4caf8a9632ba762c9fd0d6d28fe51f82ca90470fb44114ec38c86170a760c72b1bad3afe632890894a326544cf8a509d7b187c66c4ebb842208944024eb992ee1ff41c3821f11a13ade72a80ef81de0c9a75ac6c90d553ace53f88f3070e2302546ca8d11b60db446041a3834615ba694cd29121623ca758c6910d513abe3df87e1162d28fe51f8abc9d2b12ac6f54ceb8412086440340c599d60312695cd2b18da3a52756c101152d3aae07d8103194d3aa60a080d49d4f00f42dd4ea5807a16f2751c5f90c3e330432040778c2201dc14e47f18fe21a72750c417044616f274fc21d0416201a53ac21714e93a76310861917d50e8e1d182d907893a6e007801700321f6274cc5bd0c42186455f8bea9d2f17942114e958d1e1042747c3a1121138be07c8e2e99eb186c5f5490b863e242c67a838311e9242e48589209d0f3a1c1c0836b1119242e1b5890a9d17245c1c1896e9d13245c1b589009d0f23d41ba888e81a3042c0684e8596fe136273dc35904ce0aaa728c61d1c1906260b5816f031202d40e34e4389621992706c00f002e00643fe4e07802e003c00c801a9b5f003c1134411882e10446bec457002e00641f44ad595aa0c9a6bbcc9d1189024e29980929ac3013402884e69ab326046d1896e9a73035c4a948a785c6229a221c4f30885348606b8b1a97272e245c988a29a2f0c7400d4195832a1382688c79f085933de32f85f90b7121a62058d9b1ced01f6254886880db01f403642f580fa0bd265cc07d1d0d32d603e8d6091ef01f447b406b80fa01aa659c07d1aed2ac603e8ab098b301f4659400f80fa003a00bc07d002d00de03e8036948f01f45234b3580fa2cd2438c07d10e1006603e801894ab01f452a4b6f80fa2dba53ec07d14f9295e03e8a56813f01f404f499380fa264a4d3c9a7064d29ce3a989e1955a13924b2c03b02e1258653f8921071a231220ac6210829104e07f841309b9105611184150b7d256e6f488a10706223a4abc3751211254e1f884dc928b152435b492789aa00f426b491589aa135c5398d3891ff268c2d148e7807a00e40b7409381263442459c37516b921a627c8988902f1a343478bea8dff1544365c4af1bd512064f0832a888f035c0768446889f113c4c1447f993a25aa23ac6910d59111e4bb8b1b12dd0b2e1d082ca88870fdc57b42cb86d60f1a03ec07d12c1026e6be8adc80fb01f42fc847f0902255c62789530cce22cc48a892710d211d41d386cb0a02251427684ff12b606cc24685d10c6e34bc6c8880d102e153417682d913fe1f9436e8d890ae6110c61f407d92ae199c23f848100fa19d404d41db8dfe0f2a03ec47f0902313c4a988b3122a076c03e895a83b7199c23f848103b501f60d982cb12ca01f4223834711ce321c47f8ddb0d5130f635e86a8982f00944ef4c0f8f2a10824c2c37f13092f462498cb89783)) (q (ReplayFast.packedGroup 6 0x30bc3218ec30a9a311c1258d8290f3000448f40058002245c00287510eb21d5c4ff87c31346246c07687db0a6a223c48c8bf111ea11d42fc8df50d222474636861d1842051425789450a451f6e2788f288fa31a44636861d133230823e6c2491365054e3f287c309e2131c2b784a11232152459e40018002054c4b48e8b12de0e9c376478981920422376c67d0bb727a466545578a82270a28ec057025111fe252881a82a70e9c000815301da25f4183c67d070630a44d041539e22000407686c71c6e13c40d9893f12c60c0c50f8153108e1e1c4f386e70ece3c2454241539c6e0c0c4bb80ed036613c450f810f021a258c441893f02a62a1423f898117be07c436786d30db61e4c2e586b3060e1a1434384210f5230fc53684890fba15ca23fc963110624fc5ed894f060f12342e886b303b61914342868705b20bb450e85311d5e328a0a9c0ed036613c450f810f06061d643e18e750a622aba039c3a715310006000807312d20e9c0a9411982323baa0a9c8970bb61dfc4ca838101ca2682039c3a7000225a40d98f1100e606d4744839c80e700044b3800112d2054c665877f132a1df44ff80730d223c5c356861b0532051425789410a92155c5548b8508fd054e00089671e22000403986911e2e199c0a989470a020c1c356861b0532051425789410a92155c23f8b7f083e3b14595447f828a3b540b7807f038d0c1e348847e82a73c44000807312d226cc0a982ed05b206cc4a8892b09ea3b844b5851d143e0c1c0f882031681147619183078bae12342c18307092b17e423a4307949618da0a9c66712d206cc1e58d850efa1e0c08589b513fe1ecc0a989470bca140428e841f0d6e2cac2a4896b058b139432f8a7482a71a442468ee112d61ab42eb8a8e8233174c6d04073874e0004467837f12d2229c3bf89950efa26bc70483a5134204641bf88a70efa26bc1d2811703660b14087810d0606285c3c2877f132a27fc4a8892b10de35ac0f686d30daa1acc11f86430d0a1a1c5a08c5f02a601cc05941ab8f022612000c3a7000221dc4ac81ab092a0c1c4828c7518d21a241828751035e067c3b489ff06ae322c35a851709bf1b743ed854e892b226c6248ee6860f0c1c22986e10f020f1c08e8d6e88a703b44d0430782a21a4424a88d31e2e0c1c3bf875f107e114a183c15101da21dc4998697132a267c528826b159e1934183830903ca2bdc65189b10056144436987cd0a8d125617189850efe2654569826a83570004788838106fe0dac44d88d3036a1a4478b81ab0efe1d7c41f845309da37bc33383a5021604743c483cb095e137c749445391361a4478b887906060e94086810f092a06640d78453028a39a43e886ac88a71a440368879126625647038ee909be114c45c801d13551256181869101da21dc49989591b1a0f2c74982ed09be05146668ef3193a328c24a8b131a25137e348806d10f2381c77489b1042a114a0d5cf1100020dfc469838111360dac0da86911e2e03b44ca86ed09da37bc2798667150a07940d58c9d09be25e428e8789083e1d76763884289bf07940d589b11bd6042c3ae81991daa137c5bf49b18d2201b443c8e071dd22a8404084528f132514272475d874a1d743c441ab80da21e425784b107da06ac70347898d2236141d2812105d20bb43b1802300c61ec437587890842327459589789057186c14082ac8ddb2654788800106fe234c1c0889b06d606d43488f1701da21e4499895906062a1437688470f0e1b9c3b383a5067625c4086810f039620ac0cc81af0d5a327430d89791c0e080c73484af1bd62b9403f85571da120ae6c683cb02520bb40118b408ddb03b444d86911e2e21e43768a1f03321ab430d8e07028a39a43e8c081054a20aa376c0ed132a2a144cf889b0d223c5c43b89330d2e042c08689710dda1ab464e861b12f2381c0f88511028a3334651854704061b6c3e846ed933e1a4403684c70dda191404086b50036152418e8ee91b6a3aa2376c99f1cb6131c0f284a10c8a2a8435a8e070a9237aa000c3a7000110b62eb85d913bd0f964cf8c79132a1a4472d832b0a620c04323864b125a1ab41b187a90bf2099c3834001800203b454c418f87fa1332000c1b309e203b40008847107e21143c389e70dce1d9c4cf87e51b1a0f2c0c7812907ca329405480050642008c783833a800b03b4542400183663c4464381b500020bb42498475000717e46c840019dfa03b427881b3000600043764003808a287a000c1b309e203b41f18001000600141f08c9f0606287c08787bb0f8a1f044d7878713ce1b9c3d0833b1b1a0f2c5428129045e092c4ef8bb7059e07940298265091a172421646ed9dfa06cc2788c111dfa06cc27880ed132a267c79083211362287c086810f1e2a1df43c08785135e1c4c3f2833b0252072c01186cf0db62d043768b7700c630fc6ba4f159dfa06cc6c68f1509e239d2794cf13098d26c677e82e903f227ac4d889aa98231dfc3ef8c109e4f14c424485729e1336341e58129067602a478445619de61adc16c85611b213c966c68d889e47153435b4c119b1a32bc35b854d1de611dc6084f2198960caa78fca510fbd3c764c28f1b8efe26546b54f198b1e16e278bc6230d593c562988ef28317051476a816f00fe0a940e3818b06c1396e4ca8e5a9e2325b4788897b1c6e) (ReplayFast.packedGroup 6 0x152424988e311d61794280866707ca1df43f583cb1b1a09bc15e863505c61bdc423830b11822ea43b3833d11de042c16243e591ca237c42a89af13fe3c047798321847e0cea15ec1b319960f2c6c682e30ee10a4e3488c4d0d5909be1e582ed1e49092e60a81b4831b00044768119874e06cc47288550231054e00088f0800b1a440da40018002246c48b800502a606341cd84f1124214cc54f81e51216256c33e80ed0d8e247c12588a904de24743038d0f12320fdc48885e50e8d09be48b885f1236178413785f90b7229a432c865f0cc219e41b287b71b262ab43a98cdb09d6142a137c53309e2397448c880f17b6357c488424b8a6619f4076885d121a244c0fd891d049617f430681c70f761f044ff87b30d6224647398bdb1b0624420e3c4f101da071a125c53309e2397448c880f17b6244424685dd0c6d063649081e50a6619f427880ed123e06342fc85fd0c1a092c30388a9123a17842df83f10d663b24266424b89e203b442e890d1226092c0e3cc79184e29c20c6c5330cfa13c434d8e5d106620fc3df87da82ff28746898c7882a703b448d84f1124214cc72d883f0fbe19f4513885d121a244c2fe860d144639c467f400582a6001400088790526246c48b84f101da2174486891306a2063444781a90a6a071c1f2891d03e2080c100817f132a294419082bc82ff244c38587df024604a42b9817f04dd0af627880ed133e31e426384cd184e33f4322864907fa1b4c3a087a90e0e0af413943e58a6a06a434884f101da0f94528838b1aed0f96489870b0fbe048c094857302fe008c137c493091a0edc4ef41c78d2207ec0f98d7712390636348835112360e6c34b891709e203b442e890d122605443db826f1152193c044891d100a07c4101820108ea231430d86230102308428881451cd20c0c1dc83b706ca06643318deb031a071c05086f716821c5c36781230276129437c870a8767188c6104153800a0e6c000891b122e054c29a888f123e0ecc45482930c9e247407684750bf22a143ab89a31be90ece00089171236054c2928531000a13c407689130de224742ec863b09760f9447a8689060a0ecc1da832b0ea21d6440d87110f8616146178cde87cb246c27885d90c761004292839b01da2174486891307ca1c2c6178a850eae268c5d48cbc8de3000448b891b02a6247c29a888f000a0a4c636891b07361a4423a861d184205141b286631bd615241dc83b71c89054e000891b000a245c27880ed1cb6247c3fc87df02a62b3c3ac87c3098e128448c86670f9a22a43bb839b0d2e0ec447a86910f6e022432788050e4e24720a9c91b122e247c07684f11cb61f7c38587cd11521bc444781a9024615cc085848d1222246433381530eb22a12378c39b0526247c378891d01da13c472d87f90d2e1a443db8089100a344c393c4f1099a2c241f889191222179403285010876107c59546f18c9e23d41b988c505ff085c17f464f8d2e1a443db8089100a08743e886ac85270ec447a40798c3a1ab2002c0011236001448b887900f20a4c29a888f04de193c47a8cc30ddf2fd43a8464f91520a4c29a888f03ca1a5c076869101121ab42fc87d1123a080c10088c51e2e186c61081450dde191c68d864e8ddf1494298885d121a244c35988471086279c13583010c9624b41b487a904ce1c9a327c201118a080c0f88535111e13c4076885d121a244c32386450d0a0ca457b8443187e1d5c2cf86ef0db61ecc0618805010239a40cc8b5d1696018a149c4f101da294441f87db0eb61f1203cc8790002246c00281e5122e0c8403c8535111e09bc454829311ea1a241b988c505fe2474359883f133e1a240f882030d6620fc3f685250a6213c442e890d1226334c3278ba50e5612ec23e464f8626166468642ff8bc2187c16d4293923601e429a888f0a4a14c419081e50d2e2174486891306a211d404487d1123a07c41018201072e1dcc3ba86d30dae129434285851d8109be0f28697049207ec0f9891d118a327430f8c6d1cf21a446108d97164a2bbc15f80bd05fd01e648d88a700f223d4344837304de302c3dd426f918a1a2445481e509e203b442e890d122631e426384cd184e1f6c250864907e200ac48c883f108a210c33387b3052624740f88b0919a60ff42cf86db0da624443d7874f0a021c1c63b8a2b04de06c417742938bc237ca03cc91b114e22a427880ed121a244c14987bb0f8a1efc4ff86e70fc201e444781a919f604a42b9898b0046124c24684678d66018c34286cd0dd501e63e1869106a20c8448d81e50d2e2174486891302a2022423a85f90fa224740f88203040223141cb8f170c361dcc3ba877918421b4c37880790a2212943d786850b0a193a03cc7bf0fc21f04278848907fa15cc23381b100f11f4634885e10c2e327430e8c21028a052c40287d10cc2239c2dd47d18c2e187461081450d2232741b487d112830b1c1b24293923613c40768c79098e133461384a10c8a192401589190cce1f6c42288430fca0a4c3bbc88f035215cc515848d18450a4e34883510d2e246c42e890d02a211d42fc8293123a07c4100877685271ecc42e890d122632744628295052607b431e87270db612243d748a783ca13c4076885d122607ec0f9891d118a187c12584cd07e21e9a125c5d30f761f143e089b513fe1b9c3d986b30d6e))) (q (q (ReplayFast.packedGroup 6 0x7943b883a7035a2704319837112121dde18a827106691dc6299867d03ca0d1c1d381ad138218cc1b881b5062a0cd406b84770e9e212a138c8d70fa2227a127c24f0e9e27aa054c3c1096e00040548771108a09c41a3877684e30e9c1e084b70ee200040548845068e14cc33e827113820dc44848633114606b418a8477163e1f3445d42b7856e3722138c3c1096e02a43b88001108a0d1c29982e904e11dde054851d93fa22fa190ccd513e2324a173c4f10efa1e043bb87130a390b5617382d506411f3e03687cf00da0c545b0821f101205040c48ea88a3b03ac28e477793fe26bc3bb4845874e23cc299867d036613c4516854b0a9a1b1c3edc7db11e619f447288df10aa1fa43ef8787137a27ac54a869a8fb723cc29981b311d635d43e688e317b623ba3e8c06d17a91dc600080a911e20e9c3b847cf81ee03f440447718ee206cc4c1867d0a6627044e1837111ae242444f806d17aa0a844bf85330f9b19f430386b315121a6a3b8c9830c6719f41c389c082a70d1c3b840a98c66054c1a380a90ee11dde62589aa8ee72b9c1e5477193fa22e2319c0a912f516a63e78b4483a314d407383a10e9e2c52054c5a902a602a41d381d1036a06cc1b68c888007124c00186ac8b1b06cc27887810e26048c08787850fca3c9c3be89ff1dfa1dfc4cf82b50d221d3c35685f9193e1582190cefd13561c9c3238df883a30d1c34881b305c61ab42fc81d104e213c40d983cb0f0a1f9479387810e2632ac3be89ff1dfa26bc4fe88ab0d661584323810f067909c627881b307961e143f28f270f021c4c655877d13fe3bf44d78167034627f445586b31de6191c19040a9874e16a405482c504e114460d98c2f05ce1c4c71a42c58d1206cc17689e9079509c60da86910d5a17e40d982ed03a3124c6c840a98002054c2d480a90a4a14c429a81d1058a0596344827113d206cc34b83cb1b1a0b3c17483470d120d44016884d110e228c458816506163234087810d01ee03f435983670f96211c38d820d0ede04e473d42718d120d1c4f48689036613c41e58d8d05d2213445188ab11620c2c646810f021a29dc35988b7021628741b386d9108e199c38d86e70ede04e4094835904e21b4c00e80590f9622bc18c84b101aa14044f042c5836a14d416289fd0a210b160d984f103ae0f2c3c0871319561dfc3f6877d13fe26bc16241d7836a14d40eb82e90a230d1c23bc887114601b407b80fd0f95074600081530b5202a40d984f101ae07441e5877d0efe1e044d789ff0fda1c4c6558bf1058b3bf429881b3036a1a4435685f918960cf4087856107ce231c150851083a3035c1a384bd01d6075c34482d905d222c4455830b0d66211c41f87670e56298419d81d11681075e1a38535036a1a4418a86ad066a0ba444388a300da0aa410f8e210f9502a605484f10366059e176849314260f2a054c1b309e20ad405481b50d120d4c1a380a903ae06d45fd869718d606cc1e58ccb09e21a24516847b05d23c9c45582c5191a211c41f810d0dce267c0b38129004a13320ebc1b50d120d1c0eb835398161f720ebc4f10366036c07581b517f631ac665869702cf15cc1e58689145a15342a5847b05b20ba479386330dba2edc45582c50f5e163441f82710e0d02a60d984f102ce075c3ad877108ee02c405483528ee30d1c174884c8eb715340d18a2d0fbe193e4cf8b4488ef059c0eb834709e211dc3ee864f0fbd11de0d984f1194a32bc2b982e911560b646ba8477108e20fc373899f0252305c266474f8efa1dfc4ff899f0fb5075e0d984f104a20ad417681d6856b011402180471c9909460d9854d0346043c51687dd0c8e265a0ebc0e706a21a5c0eb87dd0fd227fc3c38efd0579075e18a80d7068e0cd40738691036613c42b7854905d2228c45b888714ee087c78b86cb1dd21f2a0b3c1b309e20f2c3be877f0f021e144d789ff133e1c4c39b87e5034615cc24984f119563bf418a86910fb6035c07380eb02ce0cd46708e0f06c60d1c3a981d7056a1c9c12886f6856b0c5445188b7110e087c75487ca82cf13c477e831501ae039c19a834719c2059c7938ef282cf035c34882b5077e3b5c0c8836904a2228c0b3888684a308d4128811706811c9e69b89aa8b530e9c2d446f18d561a446bd464f93fe267c79446359812235a2d4c6c91812235c17181b307961df44ff86ab0cf61aca288c3e10b5224da162c6b3031b1a24342868707321de43d74153874e0004476818d114a054c162888b0a161f743ef89ff133e3c4c621450b8a6a039c0d984f1034615cc7938b1711d6124c47185010bca0f943848c6f17fd0b1600088ed031a22940a981b311ca237c42a82c50a62142c3ee87e913fe1e1c137450b800223b40c688a502a60b14292853102a20a4c4778511036a092c42387870ece06cc47288df10aa33542e5850a8a2323b427888e511be215434b835108ea17e4288877f0fda37d2288c1b319960f2c13782e305da20fc1cc82bd0fda1dd42a686d70ae218d463d4293914a23b40d982ff052623041718c5c8a170f2c6c6826f05da287441f87ed18f50a4e47688eb0a9222940d98293036a0bfc546839c85271b2c14942c582a206cc47288550d2e0b143ee87e913fe1e1c1e582ed04960d4479182bc858b06cc27888e511be215434b8caf034615bc2b98f27162e) (ReplayFast.packedGroup 6 0x14240858977083e093a149c3f709e603b4423883f13ce267c3f684431a02193467e40a9833e02a2137c6070cfa072c00185cb0b0609441c183a70d6620fc42187ed0f621ecc56e85a3165618dc47183f1083e12142f28509086d03be3c389e701dd0946303867d156e367c416423b868e072a0b2c5d102c9072e11d800303961aec50a81b504a20db44518d530432238466e42518006072c35d8a15036a12dc34b8d650739093e33384e68477000c0e586bb0476093c5838d52849f072c00186bb14f209140da868907421abc2fc82e918e1091635d8a148477000c0e5823b000a36b211dc00303961aec11d82451252093c50a8a8d04323314521424f8d7628c450a81b4848b12dc6d686bb048a28540da836d1aa631b4357868f0497187460942458c3e088410c8a4315d616f4346868f1d9508ee00181cb0d7608ec1228a15036a0db44658d53043200dc35788e10d1e32e400b87b8848b0ba44a5886512462a9c00181cb0d7615741d38ac30efa1e044d7876913fe1cdc66b8a15036a1a241858cd5096a298435a83570462043428b8c9a84772a9c00181cb0d7608ec1228a15036a0db446a8d53043223843478e9a848b0ba41d380030d762b0c3be8a151aa626bc4ff81b50cb619ec53086b5021615245b6897284770fdc1d3806109e6000c0e586bb0d2e12dc1748ca9142a06d4344802d0d5e06642fc83cb047630ec3be81fd092226bc65889ba8433188c357400586d600146a9420994c61d420f7c21f16c1075e23b8b6083a301b40b8816b0102050440141cb839614720e6c06104ad072e1e089fd069622c4455884d0cfa0e9c359818d108e20fc3c387ed137a04e445181c906e206d418a8477163e2d844498ef51175072633e8ce7074e2b0c1d183c70d3e3654176819f1b7d068e7748693002d06360d3855683170e1c3184167883a10e20b2c2a70c16126c4074153843e08344034139870e384a08cc3e307ce170206ac0d50426082410c87c681ab228c10f820d0f95000e001897b078212dc000800302a623b2054c1af0ded008e3be89af0ed2031453040078282062471080d5010a196c2598ee880070f0425b8001000623c41e084b70002000c27881b311ca237c42a863311e602a40f283a702322294003824f05c61df43c087830f0a27fc38987b30fca32bc793813903160594094802302ce1acc2b086850a9a1b3413686eb00c5062e2fc860b0d5a23bc32c8a0282cf124c31e4165878212dc000800301d6036c0d984f10c6602a447983a70232001c127877d0f0a1f9409c89ff0392222c47288df10aa1acc3428c3f0db607bc14988ee82733c9c0b381a2800f000c1e084b7000218cc4798119114a02a41d384f111ca237c42a88c1000e04e40da86890316149429882ff11de059434481b311ca237c42a83cb1b1a0bb4359884710861b9c3b387b30252008c66a8a1d13be10b42fd8244831713c40d9875b056904e60038003078212dc00088c1015218cc47983a7023222940e4888b09e206cc47288df10aa0d443488f1702721494298847505fe17e430d88ef184a05140c5877d0efe1e043c189ff133e1c4c3d98ccd0252132401183f70b3e2ae4233418b8366332c6c68399031a1dd435987430dae20fc2c28707039a09ca09cc4f103661d6c3a781670579001e00183c1096e000446080a90c6623cc1d38119114a07240d988e511be215406b80db01d6062c0da8689027214c425e82ff11de001c682877f107e09ba09ccbfb0d1213c40d98a2d0a9615340b380db1b1a1bdc38b8dc102720c440e683590ed6375a0c5c003078212dc00080a90c6623cc1d381190392222c3488f1708ea186c0c58c248347068c1f241c9914a13c40d988e511be215407385350a161d6c3ef864f056905963be89ff0495046600183c1096e000408c4003815207940b283c10c660e9c0018983066a0c5418081b310fe13c449d8d151212007434481d10642075c46b824f06da1df43c289af0ed21f9419e833b06ae32bc0e586d082cb059406b83c1015218cc1d38003130606cc43f84f11276257c44f8bd50392075c46b824f0efa1e043a789ff0e26149429881230252043401186d31b321ea2127c1b319960a541e541d78d9230220b2c3c10c66000c0e88f0f1305000e0eb8347116e199c31988bf036602a40f28003036a07444438165066a198c18c83170f960e741b688a3006e2e7433a8a7282cb075c1a38003036a07441908689116222ac4268633117e06cc1d380a9096e035c1ce82b506da0592001c3a7068e075c31988bf036602a40f283150d220cd406b824f08ee0b8c1e580030b19093e45888ab109a13c429a8251056a2d14508824e856b0d4c127c1b309e2059c3a78d8d1aea3c9c13788470dce2eb409441d7874e0b9c16a84f1074e02a40f28315066a035c288824f0b1a0d4466589eb052a075a127c4f103660ad412782c502520f84622870a85ab0e9c16a82e7836a0c2c5dc42d58c660e9c4bb81b309e224fc4418963015207941e08315066a035c28882c50a6a228417387cf199627ac14a88d8858b13c40d9824f0e9e04a44f587090e1626bc4ff899f05aa00ac2664165858a149429881648c670f0425b80010c6623c41e086970d8e18cc1e084b7000214cc33e81b309e20e9c516854b0a9a1a5c3ed403980721062319c67d0152)) (q (ReplayFast.packedGroup 6 0xc740a087b706d20b1c1408993077e05b45bd8197010a36d45f5416391020854040882b05560acc13d8623132639a45f5411f82820d6c084803b176902ce073801d00b20e04345801d00b20e040d38a0c80b3047447840538bea07842ca401d8b42047400183a70b1a22f44af893b10fe0d4c029889f00b213b427980b31212305442388430f0e1d9c3d88307130e298466a84b5042624f411e823f16821b7400e8799100e108408f8b2b12fd02ce44f83a70d2201bc35682e316b6058c42388430f0e1ecc1e586390c7a06642e58485016625fa0b1c3a70d661adc32385490d96378c4bf85cb054e055c406405986a6163408e8053113e000c2ae83a7117a257c49d887f0d2e0164484830b0d123054423883f0f0e1d9c4cf8307130e298466a84b5042624f411e823f16821bdc00e80eb0f22201c08f897f0b96160c200872b05fe133425186090a8d047e1098c6d0c3e39e416d826318b101661a9811d0006014c2d0855d074e163445e86910d5a17e403782e300b2211c42187870f660f2c31c863d033217442e58485129a25fc27e80b38732378a02cc5f9062a227c4af893b0d661adc02c854912fe1b2c6f1406f8602235a02cc5cb0c72058c40781e5133e09bc19a4053874e014c5fe890880a7039c0d3811d074e163445e895f10fe0d4c348805909e601bc423883f10861e1c37387670fda1ec418383cb1b1a0b3c17188d70426014c08786dd0f32133a029c94d127621fc19e81210682192c186830f00a608bc1328a410b9225fc2e084210f261b3c0128e3880df13cc0d3811d000615741d3895f127621fc1a986b30d6e191c32186850d0e093c19e833b021e043408f823d047e153c3ea87d30fae1b4c391836700de122c176830701661e12127c6910aba1d7c3b189af0fda1ecc3be83cb05c6235c4af893b0d5a32742fc897f0b960ad202cc0e7034e0e9c4af893b10fe0d4c16a82ed05b20b8c46b84df108e210c37387670f62093c094810f021a1bdc36e879900b2133e2108b2b193a25fa02cc93b10fe174402c84cf131d137e001855d074e1acc35b86470d0e16a408784de8b53394c12742d581ce069c001855d074e0b541e5810f0efa1dfc4ff899f0d661adc32286850d0e32846518a1a8b4304744ba458d849208ea137c0d704dd158619a8ea71799155e0a98b6082eb05d40bc8647067914464ff89af046a393a0bdc9ff135e05f40bd8aa90679142e13e8ef081df0e0407744cb841e3af2137c67d04dd058e2e581628137174404d44c9876e303225ec3b11ddd12ce1f38ba48613172c71440e18612038224dc5df10d112462c88af288cf0f04694444f8d2230f2216c4271d190f9618b8e82878711c476c43a38c92132a1ccc5510af10d66184832886a704740e4c1c913050c861e383a30152045469b833c849f069c0738122839307241c1811d127621fc4af824e860f06bc17683ca83930e9c08e893b10fe257c183890906e239fc3be882d03910c1e1d382c5023a235c478818d04760c06109877685ff1acc2c18dc2858b0e1c1718ad9027109be34286870c8a16a211dc11d17b106ae1c481aa839708840eb41ab91e2235c48482710541062e1b889a482cb27f445b411d8316072c0b285e10006047435d8d5b000a03b411d83a713421b840d588d08477187c5758a74823b0bfc162816503961784001818b01da0f0413782e7023a29fc4ad890b042e1bfc442823b0c421864668411d874e03b4001855d134235bc3a887590dc227fc6cf87c30f021adc1e381a7023a3262137c94f12862194491826e85ff109c211818b039605942f08003096e0f041d382c50cce13fc38e8ac505fe29fc4ad8217033a197c27384e116fe1d4c2ba816a85ff03b46b789a102161d4427189ff12890b9e1d38306858b062c4bb887312aa24bc137418b839605942f080030316356c15e418b839605942f0800303160b141a388df10aa239447988e30cfa0e9c359818d108e20fc4458787137a04e40e488c11352085c37f88570476188430c8c24847716fc66d84090345062e0e581650bc2000c25b842708460b1433384ff0e3a2b141a383a70ba2237c42a88e511e619f40c6818b0d66222c4608847107e085c3c389bd039226a40ce865f09c22dfc2ba81d0833b16e45e686210c32003a0b2c165000606740e5823b129617946ad89728477059411d88ef06060e9c001819d000a1a5c2ae84f301da35bc13589030ea21d645ae89ff1b3e1f0c0d38f0a85271d444d04165833a059400180050d76285414981b485ab069c073877282cb067400186bb03960b1433384ff1ab6179474b8347158a238c0b288c111c2086461242c583960af61a388ea84130e9c10489a0852b27dc5954293998630643a8419d847606744c0887b126e2574477826f8706093e07689a10dc21e0441981c8833b09bc47983a701da258c49f88830006172c181824f033a1adc42388430526279c3b387b106562f7c19e8b2b03e204345f3419d8d0e1a1432283030b06172c0768963127e220c001855d0a92113c4bb8295084e055c3a8877d0f761fac406832b056a067430485a10d9a1f2426542b58b4618e431b83fd05da1b120abc9af14da055c19e4295929e108c22184e307861eea127c3030b06172c4b1893f11061acc423883f10860a4c3b3872b0f62253c19e84a11656) (ReplayFast.packedGroup 6 0x371a0ebc00712e906be18a89dc8357040c07d880680df0dc41c1806e831b07fc0f683a880df0e1c0d540598d2624d2011c0071306257c43f893b12fe01644bd81b303ae0e9c1fa81ad0006235c44f896d02a623c4109810100de24f44848ee30046152c6c04153874e06cc33e838306060f1c233856d1b02230c3be82030c26180406c88c880b3001c4bf8983129a22044af887f1276016448483a1003a25b40a988f112ea38cc27b80d50319054e1b883a102a60b2c1cf83c5035e181c20982d90792080c0f8867f1071008e1858371074219f42b683c70c26008a0c6cdc70efa31ac44f4059800e260c4bf867d1102257c43f893b03ae0e9c02c88f107060c0c4ba801d12da13dc75187510efa35ac4d083c7078a080c0f88115033e06bc15b8da680b3260c18a824f031a25b402c806f057b0e2412d856c831b0e9c4c1818d00dd093e1d382c483af001c5ec418b932a093a02cc8d70332069c44f827100b22772003c00703160af40eb85e1078225dc333811d12de13ec16442bd831604744b782bd084618c215ec18b12ed075e28e818b800e075c0c586330bc20f0415e84fb0cce0b2215ec971057a0e9c31ec3830dd918ce31981d682a716a4182867d0efa32540a9463383a205921d5c6950821093e1c183aa839716242e0418b800e075c0c581cb0a0a178433e8d9f049d18c628284de8b53069c0728c6482a70c141d083830cfa1df43bf876913fe26544de835716f21ef41e48a6b02fa145c06c8152891717442e988ae8397075c0c581cb12120e9c1a385050cfa108c5f48a61021623ac173c667141d072e1a381cb03130e240c48eb283970e9c33e86b3108e1e1c56183c705c6069c46081898312222a0c5c1d7000e0f040e5890906960dc4282867d03160e843598a31108e0b8c3c388a318d608845a788868397001c1e082e7070e0e241a589fd03950b9e1e0834b0cfa27f41d386b3108e1e1c56183c705c6069c0e5c1cb1145075e00381d712120e841b8848b023a21bc4a8892b05cd122e2458595823a36b445a41d783ae0474437895112560c861d382e7870619f435982e7108e03a43c3876706410f2e1c1878713ce33b462b83ab9b52395406c8bae83af122c0eb811d1169075e08e88e91b5a0e1c1c488cf112e01b468382a0800f0f2c1d58595117e001c1e0897709f6199c0eb4467874e3c6c66540078756165445f800713020c7c1e585a9040607c4318890908ce0e8449f8963073a06bc3198751135e27fc41e8c8b168118ce2238b588c630eac00389810796165445f85a90402236428283a7110a17d4450806d0a8e12a44bb45f5834e03941c08ee48b5314142d4890907421a2455e875112ee12a43338a628b53141444285a9114225dc25485ed8112151a2d4c3a707020ba22cac00704922bc223bc0ff02e10fee1cd83a107f624221d5c007079611dc27d820887530e0c1d583a91b4d11de4b9800708630e0c12840438092010c21844138706181c2eb83c913b22b521fdc06b0b510c9607c80ff00350ba60d380e5064a0f1a003c3cb000e07462118dce81ab27fc4d7868908262982003c00712ed02a61e184dc800f001c47780a9079625cc1d3894b00c212a427d887d1b8e227455381a707121b7c174877d0f0226b475187130e6e0794185825712120cdc6dd8b6081530d1c45d400787960f0405483710712242400380d509f612a433381d1114a3acc445818903af0fec6e741d187120e1c1a3847709ad035606a88ea831301b442b85050a8e12b4035880301fe085404081d102de29545cd40d587120e1c1e08347110e11dc0eb80d5095a050426b88ad0a0a0622003c0a906e224241c4838707960f0412480070b2a0d2a2d4c06d0a8d16864938e008b2b12a427d8dc711122c6c6c5892701f60f0c20d87e708de083413e82b0800f23ac1c483870b2a0c541e088d1113201b44ee8101000e3ae22cac389070e14142c6c31511a2226403689dd1b8e12b475c454789ae135449380f907d102a61e588cd015216321fdce9705931b1c33c40a989f6199c2548d610a8e0d1c303885511be23944718ab7059215b42eb83a7105a20cc16c8ea30fde02a43258d3707f6168a2a3c8a51126371c2a3856c8b1b233415e88b68a8f069c44344df8cce37321e5c3c1079604744b7896b1d1609421e5c3cb099f047447443cb868e0f2a1fac3871e050f2e1e5811d128e25bc4b588b507ea25a4246842d0c0e0ba46b643cb8796122e08e834711d10f2e1e5811d07eb0794474896f12d622d40fb860705d2233c4668adb0712240444b8b6100da341a1e5c55d023a2544495894712de25ac45a842d0cfa181c6a687330e6a27fc3f689bd18f636c455b869b07ea0e242a285131a490e66423876710610d4e1bf8f1c860300fc1f442db803a25b216ac65b0d261a5415ac41109a90a9e34483a71ad628fc3a88199199d09be5c086b684c712a431686671ab63a5c5bf424f86060e0c3a8882d1ad6216c1e481e519ed0826333867d070612a458d80d7041108ee65c86ac82c711bc26a415388c217b2059c049008e171202ccb7b02a5007600e8163016624243778c74803b007402c41639d1e02ce1d380b3003a0d4c1e08003023a23c444f80ed0476058c46b898506fe1a2a0b1c8810d2201b40cb88070102058c17c82f1013e264c3da41979102))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c001850300e6102c09c800511e201bc46b82211d3101be003800511e2000c0118073130601bc28182e315861e0c3d9811c800b000c003802300e604e4205898300de140c440800501de235c74c8223041e079440382e9095a151c44f40ef800a001c15b40058006001c01180730272102c28180ef000a235c45e82171d3104e6281865f1311001600380230006140c440807301de235c1fd889f130601bc4af887f12760f2c41c83c90df6118400240ef800e008c00180730816260c037850312be21fc49d80ef10721e1c4f383cb117a178c09c889f16a62624717865f14a504e6003895f10fe24ec0d380e5079a0cbc170818c823b183c4c4865f095a08945058a6481df001c09c898280e7001c4c1897f00e610c447840bb8a0622040368e2f16a62ecc206819707d101ce00389830006008c281807311ae27f445e8213169e227c0d382bc811322042d086550cb612b4755855680e7001c162402385b6001e0018023023a01f400180230176140408e800701de373c20f86670d2e12a46b0834701120594039836b070224240c485ed1139062633384a9074e2cac40087fb0ece210413783a480e701cc06b8a9682cb02ec0118347023a001c0778dcf083e02244bc875d03b50226472885511be23bc47683a70366172c16c40078006008c08e807d0046000c05d80070782179410c4007800602ec011811d0a02199c2548d61068e18c4003841f074e059410485f51142172c2a38a6d088e02243a88b59121105960c488f2823b02ec0118003068e17941e08165023a356c149416581760d1c267811d12a221bc495832112dd008e00180bb0bca10940118507048a0a9c0b2840b1d9a10dc0338e11093505960b288eb074e09440d98165048a1a5c00180230a0e02ec4b9819f0bce234416484d704be035c0448ebe8593196c2558f171a761ab212fce810a8e00443fe42518006008c12282a712e1076e00182a7074e25e434b85070176076c5f886b30bce242433d88d308ea022478b861b064a29247034245848a05944b883a712ee18f447542458006008c283842501760914766840b0bca097c51e8e76848b008c001850702ca0914003c981000e23ba122c165017625dc0c4c251070606244d44165868e02ee00183c101760b24122850702ca199c6e7841f13fa22e41d382ed16360d2c2548d611d5a221c65b89090d220c544fc82ff8b223aaa176c1b31156213445888bb14f20b665958a6d0ff61df44068841060e36346c484890c1218da165c5070bbe00c2164c0bb00060914153c5091aa6098e32d868d0d1e093e49384d5080e35f205dc51d07820d2c00182630a0202ec1c482450952371c4fe88868177000c131859500fa093a018c40b087610dc05d8069006200bc69a42639902000c0118507084a0a9c13185df081610ec21b804b017626fc0818068854f14741b883870712163448442638a3a093e6d682511175091608e89fd11690866363874683a3172c17f418b8cbe39da003c20912e500166ca86df0a5e1dfc0c587a88007001400188f1048a24241d0868906d60b24003821904c6001427b81d111ae093c15a8c9c849f001410c82630c5a035c25484f709aa000c478824512120c141b5868907420f0c2d4832918ca227c3a881990dd205b20e8c0050432098c27b800311e2091448483a103a10916002800704c6000c10c82ed0d2212a427b862d0d5a1354493846f1bca378c2a888150d9604120e8c88105962612001c263000a220400383c1054e074400183a7049e25fc122821b1e1a2424344830b06de31ac3be876913fe03541ab86b5025615244058de31472134c3d3424f800a074400182a7000e0f041ce8909049e235c1098c03113e277432e8eb4849f0e74484800500060e9c13184a9054e25ec4a6836d05b2093a1cec2a7000e0014176c3c11e190916122889e80070014153800312d90b663c187b317910a9e0038263000a220400e896d1c6613dc26a82a718da10442a8880b0ea624e2153c00504c6001c00e8e3312da13dc6e3889f09aa379423786ad0d2224241d08b150efa220406a4263800a25d2122c1011db9086600282da83a32f64002c21903a200120edc5f5113503be27d8262800b104c1d38007000a03bc0ed890911d60dac4b88c1b1995076e77083c1129225c470581b3091a17440ed40ef800a08640038505056a354a002c41304320e9c003800501de2424475836b12e206cc1ce419f91d617d444c40ef92e625242eb869112aa24bc439897111d612342f380ef11a2226478b86ad0bf2186c6978e0d0a923a52002c4130432001c12289090a0a1aec4aa892f10e625cc4758005182a28c4153839d108e0bb416c820303e2067c33f42198752001c1e084130046199c08e829311d21aec27f8d5b0bc23a5c4b58ac50bce233c10c88e10531104e1a383a8878b17cc1b443a982ca27f41d440ef8702039407788c3108e312a1d4c11d03a222d21cfc97912d2368c47642cb81aa1df215ac65b0d1a1a3c15a4293800223a20ebc67509ad07260728b2c804704744b34007800e22044c1867d004601bc1d381d7039223c400e896d1c660a4c164c5db12f50a4e18184f709ae3a8c06b82928393001c1d389830cfa008c03781d7039225b471989e9049d0b161d382b7858a260a127cccb078e25ec0d3889f09ee) (ReplayFast.packedGroup 6 0xe0413d8161055d008e164802301d202ea0e4c4f500c207222edc65b06c516be34085270d3516b63078be08a230edc28845a98d1228821bdc37b16211656087819b0245163629a8a668adb1a5c6cb421389561344109450b8fde142a23bc08108ed155e1c786070861154e1c0816c8a6331b420b8ac9001d14762ef8b668a3332d466c42138cbe12b410983ec856f26f43f681f7056d142e30385d70b45134e1cd883c86b303641ac44cf8d2a3082233c5211651119616b82eb06cd04be3448357155604b40978bf888c30b7c5c643b38766231222bc4570032003c00b83e907da1352223c65b0d1e1a3426d890f001e106a218cad5134e192c3f84237846e171a02fc05f07f70bac12b418b8316177c1fd418b87f6062c205841394ca076426e43fb88460ea206ac3b101a90fd6310861918410f360f9825287972f5c0e643c986060f22093c05d0362049a1e4c38d13a90ece30d83b2878f03ac5f941cd8baa073216dc2db111d0f1656089a0877f296c19643a193421b841d043b581960d921d5c69307550ea66e78918874f2ccc34d43a585d60b5c50e43a190662a02117c30b0ede1d9c19d8355045e3ada1cec06d010a01fc0408a57104620941c4ce57148d05f61da835702fa1ad21c2c30504020dcc1934381956209ec737436f918a330463040018d760002143c28706c50dae28382cb0c5e2c0a1a9c83316090c4627d8918845b0e3473241d98622244411681d90bbe247a0ecc22d06de07642c8831112222a742fc836b06a6185c30e86ab1842247c33589ee86d70ccc46e80d703ca24841b58e6486df08b41888911007620140678e77123d08b6199803b06de0e04116436f83ca0ccc46e891d06de035c10388c5150a0e0e3ab89a31c4d0e061b7891d0622244419988dd007607941c08207100a033c48f85070b06172c53d436f86660d2a188c91f0666237406b81e506220dbc490836b065e1d5c371838311520e241c2888e871300ec0f280f9100a30b41078cc0870b035c19988dd03ca0cbc37088330eb21c44297838515fe246a1c2c33311ba035c0f2832f0dc220cc6ca87570dc61d444ff803b10ba244c4868505156e19f437d860f08c223141078805019e033426a85af06da30b433282eb05ae0b5450e86b3076a23d21c1c0d7066623740f2832f0dc220cc10b8e1311890dbe188833311ba00ec06b81e507120dbc10b820b118a201406480f9111e0e2c19787590fca0e141c1891a86df0c441a9836e871316cc33983530d510c46199831106950e1e35786ab0d1e32e2188c91d0666237401d80d703ca0984542875713460e1c4478105062200541c0822c870f0ccc46e803b01f220141038e2711890c4646e80d7150a1d643f283030bae054408280c9070a246c188838397960e0a1c2c42710be06a427a826d1232152427d89388707354c28286510cf10a2e32c858f0516250414443818666237401d8207100a032c06680f912b63a1c348836905461ab209cc0cb019a04e21b7c333123e00ec1b68c6d193a1ab4113861d0b5a07644f78c2086db199c48c436b8666237401d895b12c203e4107880486a71964346868f0822308430e82b50b6e1abc338891e867b0cb43f783218c96314a188c9210c0e2b52183c44b08aa18a217fc4fb1b150bb64da89af0ba60ba611c89da85c70c0c3aa42e18d621adc15c8d8685b703e440242d996362462164c6051b650b1641c89e716850b0600188d70d7a231215ec6910d1e053a15bc61515ad061e0b88187029d06060c0883c854f0c5411082a1054e06bc07d8eab13de142a153c31505fe0a82020c081008229bc14082aa8527186478c426f8c4633d212fc9e31341094653589c90f7909164b484fb12e109063d486811b65008e496832901b2008a10cc203168d0636298852509860632109ccb50b7902d60b780b502d508266d285a483db057423286a083b70804586418f8a62063a077c68301dd075656f8d3f187106ce1108a3a835b128c26341a78a6a05620d1c17703a9067e74e88d6832f1484512418d8966169a0c4c3110a310596347801682af09040f141538d260f12002c0050966169c6e585a282731a4c720411d9c4202140d1403988e200e2077c3051ad21ef205dc1ff065d008e369892d03da2b32002c52b19dd000e0118003000e0014048c0ef12fd022619d833d047e08f45a04005800e000c011808912ea13e41e080051b16101c40b8eb48113001c1d380050046000c1e08503023a1ab404488f1060617d444f809111ae186c31180bb17d62424524868906d6035c5f2409184020d4a044c0050046000c003811d0d5a140c1e0813902a6227c1c2836f11ae242430d8623062a2fac044834f0aa60034106827d173e0efc04882f114b1054e5a78dc7069e12b46754139800a008c0018007023a1ab428183a70272235c30d862317d612ac6e3889f034e0f1c3be89ff12ea154435985cb0c8e055a09cc2e315861e0c3d982c0823b140c32d87a5102d0016003800300460014077c07d12e901ce20588810bc6385c039820b1c5e388c41140738816286453284db0b2238ba002c007000a25ec01184b7130621fc4bf807302a623c2039c007130600144bd81b3004612dc00183c100e60e9c1fa81ad11ae227c7198e811a2a2774109834e80e7001c011800300df13e44ba40058046)) (q (ReplayFast.packedGroup 6 0x14ac3a886e10ed227fc419817d1b2a1c8c3e983898a9e16a217cc6c900da020403f801b02ce0e22178c2f905e2027a389c0030e26246a3aec68314d620b44ff8cf282f31b2403686cb0036050405ac0b502f205aa364c6c90eb723b4376897a83eb07d412b805b0db11d562f18ae88e9f03cc2a08b6a8e8716441f746c991a60c0c36486e11066193c0b246c992f605941c689d70d9222e238ec40b1a6a286426d4713869225ea08fc89b02ce01fc03681bf02e2154c6748325023d0e9e1d38449053e04fc2a9470786ee266a37fc67d0ba6183c16f8c708ddf0b7c69646ed80062f4a0b2c1650006246a0b2c97b02ca0d1447646eb9ae62c320b2c16512f51ba61db8b7510611b8e0948125034a2d0236dc7f916551b461828375064d1b360b38364879b0b7c1e646cb8636345a141c5d905051ad62048d6282cb25f40018dff0d960594355868f1452381a0b2c9790006246c35a800312361b2c2f681b502ca234c1b983050c1602720b2c387006e2bf4355801b0c460592365c68d0d551b26001834912351ad61a488b8812f07cc61a80968d172cc46a78826850708e42c1830301da30cc54285cf171a043c3a88757084226d4371879917da10f402d86dc82af0c6c14181568743005413e806d1de102ee1c780e50741002600480ba8427002410945538012154a1c0c00907010e76004839c81ab002406a430180120c02153c009054d151e00485468b4300242d0406b801201aa343c00919b51a060048eaa85eb002417a4627801238022fbc009156116b60048d4a8ab70024653446b801220a2228c009126111260048b34883b00243bd43e980120fa21f7c00907dd1066004845087db002452f43d180120fb21d3c00910e10b9e0048448832b002449c4179801229f20b3c00914ad027e004809e8083243c3124033801203fc20b803f0066189c59a8040825f0de4097414d884232b204bc38b0bed02562a681790add02360728d5480a313ec011404d82560e6c707404b81ca0e3c4d04023832a139a009c67d0045004629985d707ee181c36d86450c920e9a004c6c90096002400980110ffa2204028804d09f60b9a025c009002600443e5814d012e02540468a37083a012c3dc84190d02004c004801111021af4404867d07a2006c299848d09de0254028804d18a21f643fe8667145e2dbc2a4867109d6366c2fc8a091abd012e00980090022220402585010ff9012e0a683d1011a127c44080510096002440f85df02cd1076009801100121ff40468097012a28dc00188050f960f44440814d00a2012c1a288030ab61f6420e8da30f721404235455b802200240098881012a000c402834510061ff433387cb07a20144026855b0cee2dba2adc013001200443fe888117b61ee4030814d0832023404b8095146e03b41e8801b09e216b42ad88088b5b004c004801111022f6c3dc808d012e025451b83d1003614cc34381e50b591a1e5688e5b0e6916b60468097012a28dc009800900220f4400d8533029a22045ed84190f72199c028804d0b7e2f342fc865f09d612342a4867d105d156e009800900221ff44408bdb0f7230dc0f281f30d0e16fa235c49f08710f464408013001200441e884ff0ff90f4636480130022002434587cb07a21ee42ea86ca889f373c3fe43d18d16002400980110f96113c1e887d8889f0024009801111021a2c3608bdb0ff90f460098011001222042278af90bf21fe43f68b8f068a200a0a6c5ad1102053427f8874829b004c00480110d0222043688011012a112c2d686b508d62204360857f0386053400480130fce066402685770d9a219c02880610ab6199c5078d611026198c32d834507a213cc073885706ca0c0c45988f88d9b16b435a846b08de2204028804b0a1210e22d6c6b508d611bc4408051009616b443386cd087116b635a846f1102025c04a808d0b5a28dc17f88748b5b1ad400980090022006c2d686e9110a188c42988810006217c43e8a4d0da11ba643e83f70bae000c42f85f918a21b6c42786450686343c07688568b5b004c00480110036123427a86b511021874310888510a614cc42c8857068e213c2ea82df0b5a1b7e40c82390e7a073236dc3f709de14cc31588ff09891b461a4884e8d6b1ad4364884e8d6b004c00480110d02174c35a8881089e21f42ef88670cee1b2e44088750cce08e4028886110d6004c004804d0022283c27188130a9213cc1a2885701da3b3c39981cd00be0b5c54346b58ba6112c440809500a201343658867089e21d443e86670d6a19e43608b6e8d6b220443a866700c2025402880130012013400884ed09fe006c2ac848d09d6197c6cd85b907e207942198c1f0d691b2e368887d089f08e459387f90fda20043b38881012e025404684b51566113c4428abb0d951b4602888810096102421d86cd8a0221d2364c0130012004436486808d970d1442b46c986922202363c3dd05ee0d32362c52b03591ade1ba8ede88db11b424e46b580c22eaa34fc0e917bd1a2e009801100121a02343c61f0f8d1a06001880480470e34011467f8196119a1bdc68306f5193e1c68e128c7b13cc54f463387a60d92318c49305d61902317c607138e2da451346058db2181450e462d828a39f2302c21918f517d633e82e28be7183c59d45ed8d22179e35e86aa85930e3c1d040bb9562) (ReplayFast.packedGroup 6 0xd9e0be83668afb05f437b408b82fa022a2bdc17d0f5115de0be86d88adb05f461544cb82fa26ea15fc17d16910a660be8b4084d705f44ef4225844a01bc00e869109950986076896c844b205c0e488bd04c2089447886911212072410b88d706e60c14037801d052219ec328865b0cb216dc20483b111e225b413585050ea2298c4ba4291848a1aba113c30b076208e460342258392086c00e806f0d221a5c35783db00590076346868f0392187400b800f003201bc14c801d100a089c62683450449089e0e4868f0d1a187400b800f003201bc14c801d100a187c18f82270692378a0e4c68f0d1a1a4432c8909057e0c14148856d0aee15ec30e861f002e006400781c91906304c1f481f305be16ec2ef87b901da319c196457b80de0afc2b685798d5e000635e80008aef15b4001806f0d1e1a3434b82991c0a28a22b6c8170cb21a3c6f185bd081216e42f48291857e1a3c32c856d0692378c40b85b915f62c742e482910d5d15d627980f3091a14d478f858c8523253434889090cf6091424683050762380c42388430ede1ecc31f8d5f059e0acc46b8373052115b6001868f0d1a19642b642bf80061a3c3468659057e15741a1856d923e30842f08af48abb23741a488f0857f000c3478697057e28cc62686ae857f01bc3478691057e0d146f188bd09971abc1ed856c857f1a4448482b580060a3660e88a883931a3c34686910cb2005c00c800f178e0fa41b985bd0c3e304a05ec3db02e1005634686911d0e0acc1588c73057e0a3400a80bc80df1a3c34686590822072415a85bd0c3a000c610806f189a0d146f142b58d1a1a3c208865b099615d426d82b50aba084407d82e68abb0724478800300de247a15ac2b50aba16cc33886ae8aeb1a343478411099615742d980170032000c40286af0d7a205a2aec1c90d1a1a3c208865b0cb216ec2ae833309b5132e32d803b09b50726346868f0822196c32c84cb0b6e16ec563861d0436005c26d8c4d000607240ec410582a20412265c68d0d1e104432d865904c216f430e80170032003c26d8003100a0d0c62681c9820a0544265406f89961a343478411063e157403785750391132e346868f082219642ba85790af61a3434784110cb6136c18f85770aba01bc2ba80d70d2207942d986af121222f471784cb05820dcc16f8c67065d15de2bb857b8aea227a2bbc68d0d1e104432d84db0cb215d42bb85799bc616f22bbc20b1c5d07260a8831f0aee072445e45778d1a1a3c208865b048a136c5148cb283931a3434784110d2219640d485770b7a07944ab81c880df1a4403781b50bc2177c60e88ae80df0ad4037894c8aef1a3c6f145758d7a1a34347841105fe3944357455d8d1e1a3432c85b70b76187430f80191b5d0cde32583370b8915662a980030ab222a407b80fd100a01b460e88f48ab3000c2aac347123d154e00188c48aa30b4c31f41cb82fa1f543e987950e4610840e541ef89522eea05fc4f7017e126a0bec17d03dd098e13186aa82eb05dc0ba450f871e1d3a286c44b0c5901ce2838072846f174c11b405f8bba017a093c4f5024d076e30581da84c708bc13145098aba1b0a282c55d0a1d140e2ae850c893f157424f44ff8aba1562004c579001113f62be800889ef15ec004449b8aee002224cc57f001107160e28008837706ec00441bd837a002224bc551001111ee27b800888f313f400443a7893200221cfc55500110e762ba80088703125c00441c183820022192c6c100110af627f80088553141400441c383860022151c6bb0011091635f8008845f140c004422b8a1200220bec17d045622c423d8479047238742e98bb084570d244af41ef8006244a0bec96312be11ec00189130bda23f425e8239069222c20bcc38d156901ae036806b0a8d05965fb88a8817b0af404f80bd02d9047e0d18df680670ec4117400980121d6a00dc10303dd0026001891b02fa1c4c36481650d2e0c7c122838f06ee226c482806d064a05e41d3811f00121b2c115801b05460aa45bd4009874e11dc0dc85f7001200cc13d88630bb6136a122c7131172059417c824512f10be630389ce848b059417c889b12f603944d086e11066091455b413982720e0217cc2f9120a000c0bc891a870316b4149417982fa1b240368325073a2d440b8817904460aa2122c17d0bf2126c211817d096e25c412284de85f31c4c60e88b8855306e42fb84491cb10a8e364808505f105f64bd86ed11da05f448286c912d2007448d81650cfa0b8c44d806d07020f4c1ed83d9073e0a8c365801b1cae050452380850aa50a8e0be89050d920a8c04082ab050209ec364808102e2154c017813f028a027c5d08e0685471b240be890500da0a8c15483610282259400d439f92d2007448d838107b20f6c1e9897b02ca1bb4476867d05c6226c0be89050d920e7c2d4808112c916a6364806d0d96006c5ca8e570282381c042816c873f1b241598aef01021b2c17c438192f61bb44768969003a246c0b2867d05c6226c0be89050d920e9c1c0897b0dda23b44b4801d1236059433e82e302fa2414364811f07b90e06364817d120a05944bd86ed11da19f44b4801d05c6226c036891b0e2622e44ac887707ae17dc1c0827b0282058400d82ab03ca088c4bc839f050505f63ad896902ca1a0c4ac8933060a0ddc5e18cc30a7a))) (q (q (ReplayFast.packedGroup 6 0x91413147b5895211ec26b4727845e15722a9c10f02f615340c24193832615e223fc591063619920cac7530329009e35586af0cb61a3477b84d4804300840138254815f18e42a98636815b02b4057430f861e11fa325c6b10d660ee42a7455381621bda26cc2450d5503765cb80dc881b181c32540dd871e14bc06e8d950af50b0623d8d8a8497103426e402b8b2200aa0a6c8d709b2154c460814d0582236412588d70cfa19cc33a834911461c9c46784f101da18bc46888d50f5f1bb44da87af083e13a62e984e88f5f27fc6ef82ec8e4f235c1a4814d0cd619d446088a30582236435388d511a2373403e84228ddb14cc3a887bb105a2a147338b8b1a8d1a9e11c8abb136e2c9a336cc2f1a46288a325cd0b0bb21fb43368c530b5632ec201864b0d3d06661db8298829b0b0446c824b11ae231c4288003118a06644658349068a228c46088d117b623545c985cb04722aec303862f16be1fac3fa88cf05ae0bac4da89e70d4e0e8c0a646a78006231446b834511820d24451819911960b0446c836b11aa08e455d8e1f16ad066600188c511ae06643d7457d8466170a26cc00317c5066600188c511ae0d142ee80610496123427a82c111b2230426c88cf01da14cc6a082c111b2092c4608003118a1a9c17584d9119e14cc07682d7059e13d4463885107f20fcc0cc899f1cb639742fe81c68333092c46388510ebe1c2c580819903420f742be839b0e4d19b630385dd132a1fb44de8d0b19762c6463d85af0dd9136646b85dd00c2092c24684f509b21d8c3d0866c89b3235c26c84270846235c46884fb0952139c08586df84722d5a353c5dd0496123436f863e8cdb2b84219841f07e223442d8c66709f612a474242c18aa6235c1a488a30d2e0b0460e86f08aaf271c3a8850f936a2be2125c8d70a1e235c12584d98cce2342125c55311ae136446c83250cf20d241a288a3118208e4181855711aa177c00e88cb0846018446885b1119e13cc0768d790216138c24b86a70c2e092a2d8c01d0d4e18742d8455791ae154c1a488a30b2e155c46584230f69155e46b85530692228c1a288c103f6136446c832510a2109c1418263119d136646b84d90a1f0af446844d991ae154c1a488a3064a1ee426c88cb0bbe1eda26cc8d70f7219b42e48553068a2304181834911460f04428842700c2108c11c88d109b2233c07684f31af2042c08784e309ce1524250850f0cfa3b3c26487090e6604a414b81b689b3235c2a983250692228c1a287b90b9219b42ab88d1084e108c4f28a0f0952125c5bf84d9004610440698c1d00b224222abc8a3084e230446a8b931b46233c46888d511821f1c2ab88888f8f070c6c581ef08d212623dcc8d70aa60c9472588d08f6f1ea446a47b591a2154c46a88d7068a373c4608da3119d1ebe1a488a28f53181c2ec867d15f226d43fd880d0ef721043bd47a78d1e12ac48a45b18c2e16c455f8c1285830b0446c412f861604ba3d2c34311791e5e23d8a0e8f23125c291437b9c4a0dea3c6c7590eae1f0c4d18d008f0f17fc3164785826204b4316418980062462097c189025d1c762f1871c8e2f1c5c09e4783895a0f42206c4ad081a0f420a4c14906c11e0672a85768eab040c29843b5819a0ed230ac21d0ea901be091806f024910a62d9842887f718541fd477f8632390a1d1c1f901d22a120a6c10f0aee0a643ca814c828f0c743668147013d03c6078840107463b4a3bec16707b9191e278853301da289c3238481168918be278853301da07ec3174431871a28d216ec1fd05b90fee100843087570eac153429780b60fea12cc63f052e18da015c5e314c900a60158029065d0156175805504b11dee35886370a92121424d47778382027a050c0a101111dce31b8a0517e11dc622584550c491dae001876b122d06962d683b90ce20e940d2805b16ca095a0e2c1bd038a027a3b5c34512d91d6e00189168e430af433c46b58d0627322dbc06704c902d634a8145016915e629084fe8abb12ac4c4409781ca025a120c7970fad089673e892502dd01ee00e8c6d00f2005a003c34f000e22a2031c78d00c5007e00f845b00f5086e1158b028393072448b82118622062a0e4c8dd096e0004053c01d0d5501be05381b6803b01bc0e4801d044a001c108821b0af21572108c225000e1ad43908225000e072435a8211048216dc48885dd0442330434881b503ca089a2dbc225003a2bf2120c225003a0724347868d0cb2177c12085b7002e0c0235ac225000e007434b86b514661aba35ac01d00de15e41124241844a007432c86b4844b0894001891e82fb05f412041f582fa07d2371c17d0dc50a0e0be8282802705f4009460582fa1812232c17d08c91d3e0be8c84874b05f41d242e182fa0b82097c17d025d06360be818c800b05f4002474b82fa2672044c17d011105fe0be817e8e4f05f439341c782fa071a259c17d096502960be80a48e4705f467e471382fa374a37bc17d0e951bd60be8c5e8ddb05f470d46dd82fa30fa36cc17d1bf11b5e0be8d888d9705f447d40c582fa0312364c17d188d1b0e0be8cd2875f05f41d741b782fa06da360c17d197d1afe0be89aa8d7705f437a467182fa32f2316c17d143915160be85448bb705f45d445c582fa337a222c17d088916ce0be86d68b5b05f439145a982fa1eba2bfc17d0db9) (ReplayFast.packedGroup 6 0x10cc3cd89ff1c05049e00188dd1212049c2f688f2824f008426288a5024e08e42d44127824a23a42998021098a22942ee84d909ea000c46f885505be0bac16b856b024e043c232877507261bec41688330f7e0f1c237456b8a6619f43af8765137a1f94673869b0ad617de2fe8a4e8b531774030825784ae15c639b88111b05136609288e90042000c46e8b4d0a190496475812509f6199c01084270216108c5074125804213d400188dd0692229403084d91a42049226cc4fb0cce1c3c3d08827083e3732174c3f10b61049e00188dd0a1a215446f802109b2049c38489b50bba0ba2285c5330d3508961dc86710d9636f2093c06109e6049c09287ab01d6036c3658341044a0cfa26cc02109e6000c46e8349114a018426c888b01ce0494176870889b3008400188dd11d60d244528061057a0c9433381c30cf2172400188dd1baa08e41cd82ed0aca1ccc12b402191c63014010449d87ee19f4303862b0d361924285883288df08e44d789b513da276c2c58298885b10b4237849b857a23aa237c46f11e6126c24e8afd0c46331426c449d8b2e009a24dc46f11e623a435586af198a131431188a5029a018416f8b0e817f126c05f8b230939111e26288a5088e1ea44774565859e0f72298c339052e0b7414c45258cfa20443bd44c580060d2446e4447898a23bc010846f0c0e0044474867d088d14361a488a48a0721041d88b790a9213da262c325085911be0018a32888f00846af88eb101a199c2548a9280430084216c00311b90e1637985a8860f385457c42259a6e19c2010c8e3044a23bc0108bdb11d5008611288ef11c6177c1a488a50ba608e41e0885514660c9433583d3183a19f448483070e660a5c01087630ec21ec442084e91c3a1acc210854d076e1e542bb4021860e1c2442a88df03ea053433e85d304720a5c1c287fb1082387435985490a9a23ac1db867108361394085833f1a6e1c4c01081250aca048220dc6630cb612bc2588363173e156c1408415001d0e162e9823909d2276c4c8810f076e303c2bb43078ba608e44da82ed1d9e13a40858549010623aa0fac5d30472183c16f86ff0c720edc1dc880d103226bc39e80b903e908961a488a5060e23cc57c88010ece2f3c11243078692229430385830ba60c1c474834f0fda168c1f88d8b11d50d3e3fc8af8860f0d2445282391be214cc19282e78472379c3d441bb8b060fdc724414f88f6279205ec5730a2615c204ec5250989024626284a509461d2a03dc47b01a901e60dd877680671a24019402b841600aa039c0bd001605340a7809d123e2534039890906e60c1452e809080e7253434886ad00e622f416f89b912fe102c03c8de300fa01ec255866908fe38ba039c6910d5a25343db887f12760b9c4bf840b1bc601cc55f409d829e02f4005814d060e1af42f683490d56029c35781b50606196c346868f0bf20dcc04e824f8a0e093a04ec8af013a252a183c31f0392247410089110a0e0c1c50a86ab11ea196c2c185cb06e629ea183c31f03922474486885d05460b9e4dc8e270b960b4c3f587ef136a27fc40882e71655053e05e800b060e053c1a788dd1d5a24621a7c5ed06920d1446d8c1d11490c1e05e800b11e225340808b5512e9053e283814f1221061e01a8108817b05340c380a712d602f45fb88b4830f061c48b42e788421e643ca82e70c6e18e405884890afe0ee436b42e78bfe184467c8c550af5002e005896d0016053405e88b5122e1a5c7028345014e23a45c982df185a1cd44ca8ae3044b17b40da41878d7a25b205ec96d0692245a005c427030e002c05e814f8d7a029c35786ab05ce1a34080862908de0bfc47540bd830e002c3e6814d017a0074356807911e2378c080875509562b2468a8d2b13b902f605e842d091a23c43d2897f05be07dc3058bdd185902f61a188f08017061c3e68427044a0b9c00586ad0cb6007426d83c30179002e21382e70d7a053c005853118da01ec208850d0bf212342e8834f121101ee2988c6d1592136c03d801907a1053e237814f121d002e21382e7060e1af4314800b050b136c0a7c7c909b9002e21382e70d4a1af41e1841b02e205bc00581b90bee064c0a782850cae198c69987530a06108c27542e7814e1abc22386aa844b061c3e6814d044a17b435e81b5014e1abc35585f90d1a1a3c173801908de0bfc2aa8757070a25ca2aac7b31abd0b9e182814d06e603e407f82e70fb2274c1a48751091e320a112c0f901fe201c0c387cd029a08942aa85b50d5a1aac484831b12fe378c1e98e568b6b1a4400e89068aab25fc2e8801d091a1ab42fc834f87621dca112c22512120e143ab89a30402182c6fe42258402035c34886ad0bf208943ab89a31bf908961008a84830f1f340a6818711ba089448e8229891a0c22112c0a7123e19d40c541878202061c26d84dd0cb61aac33a891e830f04042138555030e277432e8d330d5619d41a74187807e061c356846f0b6a106a0c3c03f0cb61a44664801d0d1e08942388229030d1f363e687cf0fa21aaa3e7c01d0f9e1f46151891e8f9f009c154891e8f9b09140e184d9142a196c346868f0f9a006400b8457001e0aa440347cd8d5e2c8c487847309fa03e4233816c8f9731e43a547c98952140a143c69306360a1a3e3c3bb06c9154e0d083b90aa51ee6071856c8f6f)) (q (ReplayFast.packedGroup 6 0x2dfc20f843505850ad61a282b4851b0d1c14642c38d16244215ac909068e0ad2153c103043e35420ebc10103ae0404131428f8cb6006c1d0878284c71dec13183348497092c26b4263843e1e0a0e8c3f3067d069616382c3055502d6346879a8067000c1a28189068a074401983451042248405a8345122e0d1c45482e7034a126c2ac83331606108c48c8b7f0cbe033c257810707ea3a920e8c2bd123106961a2834711520b9c24d82a1023b307448440b5868a00cc15480b512420e4c13187a707661aba05ac34505520d1c4548033016a1ea424d40b5868a0d1c4548b03183a108c48483ab0b622462019c2a3064a0c044848003124219f405a8917055219ac1478033054e126c30385a109aa1bcc1f8839b03a102d615183250006248433e830112120d1c45483150ce619ac0d282a116c21dec24d821f0c0e20141b88541111e02d408e41a5896e19f41a388a910ba243418a80d70ab20ccc4478c410a820f9424d851f0be216042e989ed10021fe43fd86e70e7a267c4de884119ce1a6c35985f90bfa06942df83f1153517c633285b90d2a0fd228fc65f019e3a9c1e843e58a8219f4454860706e31a6c287882c86030d1c19282b480670c0425684ab0cc60f94192868109a2083428c849b0a3e242401983711c3100ce30380328a3f09f47784033841a1a0c019869c860312b433182a909ba0c0419a40339072198c32f803288371bfc2dc4301841a0c021f2c2a9083604041f28663095a137418083348837040415484d6851f0c94001891705520c94001865b068e22a414785f102c6308431287270a3e108c6278918851f196c147849b0c0e0c1c16785a1183a162c484428f84422c82013c28f004d002e147800a80e70a3c039414d883605323d5ce3102991e8678b814c8f3f3a840a6411d823a05321d5c3ab0299005600a814c827304e40a6401b803605321d0c3a102990bc6178814c8427084c0a6479b9c7a0532363c6c7029911de23b814c87eb0fd40a6436f851e0dba145c28f051508ee11d814c8ef729dc0a64387870e05323bbcefb029909be137814c85270a4c0a642a7854e05320d9c1b3029906760ce814c8eab20ac0a64721851e2582036c06d02990a86150814c8e272c7c0a645938b26053220ac41502991bfe65a814c87cb0f940a6427f84fe0532379cb9f02991246248814c8d9323dc0a6414b851e052a0eec28f03b91a96647814c8cd30a3c6604037806e053232eca4702991126224814c883b10740a6462b96fa0532314ca59029901fe03f814c854b0a940a6429f853e0532179c2f302990a06140814c8c37186c0a646198c320532311c28f0c510206040814c84fb09f40a642f785ee0532144c28f051118864e2814c85630ac40a642af855e0532042c0850299187e310814c8bef188c0a642ad855a0532159c2b302990cde30f814c842b08540a64207840e0532106c20d0299087e10f814c8447088c0a642fb85f60532041cadf1baa042c04183368bbb1a441b14341844a0d022e0c0db16e5162e541814c81430e6c05081668afb14cc1284393872605322b7c7c50ad7279c22945659c562c9a13dc27b029906060c1818085570aac0a6406b80d6053228cc519029903764de80dc862f0c5c7314517862a27e402983688a1b182c5f044d98616206a262c5f90c1e16f4110c2210299116e1178988870b32740a6401f83521c4437287e5025205740ac856f0ae6028c00f845b0a2e0e1215bc391056d08de2e9848d091226d44ff8e71030a1ac432186850b8216b45e241858ba6123424984890a9a1b242c48a4f19f208da0a4c3bd029105d64ff89af0a9a0ee4684817b02ea061225ec3450041126e001891c88cb0f244bf44478dc220cc3a88769135e0c0c33e83b106ee29ac3838a610a6e03120bcc60f02f22b32107c20f029910b64e4870687d70064007801707d50626333818887f3176449782390a1e1ccc3a8829705ba0fe414c81eb1c8e095448c8117138e21221fcc50f0e6608e416b8d9d11d60d140c443f38472176416e82970c0e32ec14c82d70c710c1e2ec8306876f279c66143a5928e14cc4a74393803a290a10bc217029908ce01088f0837b14dc672412586160ec455541138b1615f205fc6670e4100860928021017e23bc216849b088d02fe01084270846000c46e8125017e23a41548349114a08e44758667029e16c42548a0f0a92125c028841101a6016425e88da817f23ac1198549017e23cc33e8021084e108c00188dd024a0c9433382bd09c613841a4810b096222941768dd1022608e4399839b037a15940e64233817e23cc33e802109e6174400188dd11be21543588847107e210c3b3873d133e26f43d88ce70692229411c89ed1322017c2c58589076e0ee4338862d1b821b1205fc1250936000c46e8349000623740928325114a23ac05f8549092e313475888db024f1a241d88eed179d02fe0928003004223741928427017d049600188dd0a1a049c344812511d2008427a848d11be215403085dd072614cc517846508660fcc1fc82330fbe203c5118d5f1a3217da119c533091a13d4517854b0a9a267c4de8c270d3617f41d2874b046616a2232c5330d121e6c3ce879f13fe26f43f08c8b19ce1a6c51185f68727000c4798a330726029c4774393804217740308127024a23a427a848d07ee) (ReplayFast.packedGroup 6 0x94c515873a820f0c5425b81df020e032c145877e86670c54006837b1d760ccc07e86870ab6187430b847f095e30821bdc3150efe0504145c28b06d109ae135851886db0ec41bd426b801a243442e826b054607d4490426b801a07341158bf7123a0db458141cd868e22a4488800d0cd217442118239039a24643998737136a27fc176881113da042c6c18643057a37720c9cac108a50546072826a820f0544083408782a2021a0b6c16d032505a60b4819282df05bc0c9416b82d6064a0e0c1c1032506e60dc819280ff01fc0c940818102064a07fc0ff032503f607e819282bf057c0c941bf837e064a07cc0f9032503de07b8192810b02140c94145828a064a09fc13f032505860b081928287050c0c941418282064a1f2c4f913e50de60fd83e484d30de413446778c923922163c62f058d04be1bc812e80df318c0374027814e009a01fc721007d19061bb86b480a3199c028436f80060dba286c5350c8101de1c580768187368c061441b8bb21432107c20f08350276251809c80c7009403143fb871a0fea145c1e1051505ee1dc817a87430c6c1d043c789e60f1a138c00d04e1189e3c1862689fb163c27e428f862a0a3a28cc3470a3111b60018e04816f02dc23641ed8a8607b2339c65f09a216f2335c2451afd190607381a902b918a6022804716ad17c634183051929002e07280ed0016064a2e7c9a10465098e33182628b8f135c699826282e305c40c9431f863e0d322d0c325017d0d0605c8340896b12d44e886b6845b183c116442d885a1ef22c6c31f0391161e38b867089fb18643cf4195892e065429143558f7a03543a8427581ae1ed2098c35506ae09d409884fc8adf039c07288e884d30d546e282690f0905e60f9867d02f1156648884351241151e5cc87328a5b08543bb451f9b7222fa080c101032514661a280068a2f102c39382c2877f3004003432d87ee0cb41df87590c921f0c71644fd888a1d1223bce3b0e9501b616f867d0c1e142c0368a06879b08e403983cd0e6a26545c34183830602ba0d2c5f90c1e085c534403f921600fc4ad407987622a8a036c5d3105a20d44da87b3030a18fa035c1930f06151a01fc06d00d6151c3c180ff010211dc26e8079007e0692135c5950dd21b8c055826a870b06c4055812886ff00741c2407386fe0e2c039819288df19343228ab5065110fe33f84fc886b0b7c3078b8281bb0e3c4ca80dc80ef0b7c0f980768387070c0c943f3921207ec36843bd86fa266a0c9c193113d0cfe22483dc85c31ba437b8640851f12ac14741db8cfa0c0c11c82ed0dbe35746e88733101a20b43b085890772017c6c181bd108239cc17041979346076a0c9c33f110e000c447834500420c0c11c83f3112a226421180610cce0ef40c98325057a10d407684f31af2042c27384e30cc6196c2588549032e049c446836516e20e6c4508adf0cfa1d8442086b0886b373c44b440d983a06d21dec895067e221c44e8dcf1b46225a0c9c33f110e000c4478c1d111a0fcc44a84f51132199c03084230472174c1a28021060622446e7889701da30dc6bc81f903e6042c0c986750cee0e4c450867d0b521bb426482eb08dd064e27384e30cc6196c257819306ca0ef427f43f3867e221c001888f0472174c1a280210606224420688a10cfa1a9c264889d0bbe10d41f98675087e225c165841f084a13a425488011c7e279c3b3873d01ae0e8c19586df052e143e0f48298887f0cfc44386a7113a19f407684f10f5e226221ac33f110e103445086a7113a177c001888f064a02fc44c440d8006223c19f8887183a17b444643f397b622621f2c9950fda0cac69c8b18867f0d2419f43ab8fee357a19fc003111d0c1e27a870d02510c0633e89f485cf175c45742c783f61032161c20f0a3103ee18c80fb0e250ad613d82ac85070e3c51a40df81da15041c7856f0999033e0068020818703b42e7804903f60a0a019c4a501be131a006c345000600cc15a8921001a033c3b580c30ab20d1c454888f035214d406b8919058624745ed81af12210b0e454876b09e2181c72e834e856b033c0018820819f00341a286750ce619ac1a380c301ae00cc001875b115215642788c41111e14d40d48b4d122224640ef88050192033c2738a2b0ba608e420f87ff0b8d077e278803d005e10ec21f841f090a13a4296858c8377244435e894e81870d1400180c2831b10040dd40c38ef60d1c45481df0442087c24d88050186143c3dd40c3801a088424d8033018606340eac50f0fd506362ec891703ca13c442e890d18f603ac15a87e11022210404883f707fa063418682c303aa39c42ed41d590ba1e4c338842103a90b0e2ec82eb092618fa0c6c4f10d9e1d2c7828caf036219c2048cc7b0b562c2c2d38609031a161c04840eb880203ac58542b58ff62be2146c2d10e8d08ee3a3891883bf2d84146890883af218c13184da835f2cc46918de0801b000c0d78345104219d400683311a6500361a281af000620843358675001a168432d868104c500360018345035e20840eb86a5093619ac1a38007001a083411d868f095627bc35681e10bf230741838909059e145c2ee86290322077a11dc23b0d2204720d7c345035e000c48c8333163506be0018033056a0d1c0d78b61068a22a44478921035214ec16883111232062433c84a909aa)))) (q (q (q (ReplayFast.packedGroup 6 0x2484306816511ba078441c88350606279c3d98acd03ca14746ab8910842b1c1441b81e082e700fc48e8487091208520aec17302ca237406b80150e42057210ac143122105ce22c816511ba0054000875b02e637a448580f901fe20140efc31b034a1a4c267417381ae057600a892102ca237418189cb03c1056e00a89210cf61a0c23f88f48053117c22e801512421834220816511ba243442e81df1bd20394320802910720852014c0e513ce1c941ac80290652056c0ae892d02e61c6210ac16511ba00546f4892103c3183455b41df87e2062c000875b03be1354370883308ba0fc400a89210c1a116401f891d02ca2374000875b095630843518721058613f43c141df87e200fc48e81c782ca23740c5801500021d6c26e84d501ae076407f865f1672084c45481f30e420cba033c43b086e019c24f41c1894214fa031c6070d3a1a6c0de85af0e0e172c1fd85830c6e124c2b3856903821c243f58dfb0b460c8c03181288383172c31c8583135e26d43748b2705de08f43a6873f0e5216b201fc5cb02ca237400a89210382071c1fd82490c0e160c42e867d03061c1c01f88f4830720b441a89b513fe1ecc4c686b103061aca01fc015124200043ad816511ba062c55b803f1bd20b440ef86570caa19440d2892705b6135a0e3c0151242059446e86a711510706211800107521d6a0d2c27d074205141b4419d827e0d820c8cbbd03ee1cd43f682b70b5604044a9418b80020c443ad40539ae2206200ac0010eb60c44000875b031624740c480151232014c32d8691032223d200ac18900021d6c0c5816511ba247400a81a51151014e0c480010eb6062c48e89190952064447a8053084637320c8ce03108e210c3b387b1052a2982029c189123200043ad818b0382071c0ce866100a60d8c1b481910ea615e41f241c780021d6c2548189031624740b288dd038e080423a8b1b124e0ecc07c8451028a20144f781e106d107061518bbf00021d6c0b288dd0552062c48e801511520a8c0e042118952058c0f741e3835206ba0b2c0010eb6084448e800d068e05920efc5070bca19e20e3c0010eb6246418184a9038e36ac19541c78b06172c3a88757136a268c59585a7083e0ba20e0c679034b3a5c6e68918802b07ec2c1834f0fda314c2fc81fb0492160c2e580010eb61ab4357865b199219d426b84d514f611c45fb81d900290676000875b0a0e062433c82d1123200043ad850709520bfc5aa8927080e33243328331019a04120b4c0010eb6141c0c541438bbe00043ad840b0a0e050c21b807d0849050e000875b0e4e177c2058507070230842c7841280db03b44cf81c71cb500f624684ef0a6608e4102867d099218342fe8a2f149e39cc2b8805e80730af418084e280231c84436400180da0d2c03688dd0072247401e891107ee175c07684f301de12dc00886070001004601e891100da237401c891d12320fdc2eb80ed09e603bc008818902861fac3f987c30886128432282bd1525050e01c891d007a2b74488406f853220f41dc806e802312dc03688dd007a244401c891d002200064908001104103be30582010f1a2a1201ec5e500da237425b803d1242000411d403d807a00e448e806d11ba243442e85330c0e19f434d882d107220cc41a8837135e27fc4f387bf0fde1ecc3f280ed09e22cfc04a8c791446343c0c78c270b3e03063748604807b08ac2f28039123a01b446e80ed060603bc0b48143007a05040608207042a2012060c13f05e205140a0819d034a0e8440280810a5a027c0e083a7018106960a2869306be308404282aa833b0194033825d100a10741d0831b0cb2078a0a1c14300da237425b80010bea24820b4c06d11ba08041c1832a81df08ac2c188f500da237407684b702860004490890b0c0e11bc0774143831219e201ec91900da237411583030bca00e448e84b70cce1d1c00089210c0e19f42e58583007a2a4c3f5880d105a168c31b869b07e2121425d84370e56107c36d403d8cc6128432d83650e560e6c6eb403980da23742f081df033a00e40a18de912161c8401e822d123205a432f84af07ea16e20b4c29302d2102461086950f2105a62dd85bf0cb21e441fa403d807206740ef85e1084601b446e81430e42242c6f4803d0ca6197c48c82bd017e2dfc01184e102820e740b541438546029a01cc06d11ba00e42c68920807309ac03688dd01da077c2f0867d0df62adc2a085f90c1e06942df85b90526196432f80390d0e10246108143134227ec2914039833a178425b84230072246415e80bf09ce13845bf8753073a05a2135c06d11ba07262b58838833b01b446e81c9124228d40e4892103be178403688dd071a37a44858293033a04fc0a282f107ea30840e6c085056506760e4892100da23744858919071a09ac488848d0846062429984f101da077c2f0867d145e00f42a486590cbe198427586ed06ca042c4d784d2807b12dc2dd85b9179a06741f880390bf200f40e6426b839217841468918845b05040a283f50d0d072603681c883bf085c03688dd0b1a24840f280ed0459073648884f3124201b446e80df01da0f14485814502dd041e28887b880db09ac27881cd001a243442e8919031214041a388a90cd2174c0368c1d04722fdc49088f50b6a247418a85df066614d40d480e7020e0cd475d81e50962) (ReplayFast.packedGroup 6 0x3fc40342958c0e17640fd880d1032203c4d789e7041218a429b82c6851b172c01c4209937a1fb4104424d985e063c63c85c50532093463d428b86860efa144c123021a0a643698385092602f43a74287860617642c182390aae09ac36f811707f210f425484fb0a8d09ae3b187b115f1095606188be81d713c42e58583150a1d643ab87c31346063c63c8c7b01d6316c2bd423b9d2225320c5c1b9031508b618583af0111078e29a80e700661f2a07ac23304c22a12048c3f709de1f143fa809d0e9e086419680f5012107860408806831317dc0c441df82e210fc0b641d980a631f40b8416382c634f20d2c1c307b90676303837705f21c1c45a83b71071062630d8c8282bf02140b6413f8006000206ec0d702e10006000891e807b00e455382e6807300f40f08981031223bc05d813f117625fc0f08981007a0624477893710f603743af87f9107e1b7c274810b083e00e44b9411b871e150431e403d807a046c09fc00303c6247208dc18911de0c0c0f0898102f222ea01ec00312fe07844c0818911de00f40ce8906807b046c48e83db023608b40f08509023600f409f825502bd04fe01e891d063609f40d2865b0d2a1a4c74d808502da04fc22482af0cea058a0afc03d123a077c0ec823b02d60a1c0a28e9a823725fc135891d023606fc0dc809f089200f40c4816704f60d840a0816102be0a241a6852d0c561f62144cb1b12e5046e4bf811b04d7241c0f08981031223bc0cec377060a00f411689370eba149c4b98447170a2c6a08dc91d023608ec01e411b923a0f7408d844904fa067208dc1d9007b24744bf887b03c226044b5818911de08b418184f1023619f42998937069222ec264803d04d313c4336403d9bb20ee42bb8795007a108427488010ff2279c4cf8e5b074607a435d425d80fe05c201ec303007907660ec825581f203fc3ec423b82ce08ec1ae805280a304fc02841d982d605c40a081d8847701fc0298171028a050407f83a10fb108b64bf822d064a126a116c97f045a126c48381c304760aa427b825507ba11241cf897284ab241c0f08981031223bc341839b06922a8c45d423b92d6070c0f08981031223bc1bb845312e61b8415e8502845b25fc001891d045a070c34a86931d3602140b6835d027e0cfa116c91d03860d2411683dd0de60bec22482f3028e04fc3ec808102d908b60f089810cfa062447788bb07362a8a0f0c49b03c21af44bf4227863606920e6c5f7039908560a2805302da059c108c2a506c107860f081e3869225fa0f0c8bb03c225fc16f818911de2e242f6890714f2089a0f0c6af016a17dc6bf8e9a831306244bf4083936a26bc27c8082829318b43a5810d1cc1050e080814903ae08bc0a141df810a05c20ecc0810fb1071e366813f013d062e0df809e831306241a2891c804f0aa401341898782126a0bec13f06c9016e1b38e6100b6043436a823103d609520b9c47b12e905a64bf85d71299059603f808102ce1bcc404831d02821b32054c47b038602a40b8415d88f608420adc6ad0d1a18820a9c10116a9052608085c682870f0c0b8412f876204bc1ff8268819b1b843f78ba6819724241b982328193115404c82890291023e22a814502961b341b481bf051231fc0b540158bda0052029c07f02d901460b6829f06c100fe07f878280531b841a9401183f62a9458c400180021d6c16c80010eb60044255818b0052108c0c48b7f123100a601f891d031600042ae875a802300043ad81d901ae0574014803f123a059446e80151242243442e81730bd6163c06480f901fe2014008805107e2102c26889110312056c2e8848d011e014c454408f82ba00fc48e80151242023c2fc8d1e80a713d403084330f461e744f389bd175e05f2028c16511ba005459c85bb058622a42ef855903e619a40298910802300043ad80c901fe03e4402803f123a05cc2c781d9002a24840b288dd00a22ce400882c280a300043ad80c901f2134401f891d0286108c000875b00a22462064c03f123a05cc2c780010eb607640ef8417007e2474000875b03b2032c14985e102d2244421180d702ca04140e380c900021d6c48c81890f2d032e0b48911007e24742c780010eb6076400a892102ca23740828097019a032c45485e10b72054c1b688f483bf00fc48e80151242059446e85bd16720fd4008c011115105ce000875b03b200fc48e818b184210440b983f50ce62b2a0e3c015124214ec0f188a882e705cc0b4891100021d6c0ec81c682d300fc0b4891c838f00fc48e816511ba062c000875b012e22a4565865f167105ce000875b03b200fc48e816511ba062c07c80ff100a362c2c88491084a2ce416588a91222071c39c836e82bb00fc48e816511ba0054000875b1bd2242c390815d01f203fc402849103bd057600a816511ba1c84485803f123a062c000875b031229240b9841109b900a601f891d02ca23740c5801500021d6c22c815d0052242c3908189149230840b9c4fd0d260e843c18d448053057422c803f123a062c000875b03c200a42f0821705262924610402982e60054490860d1152174c01484631a3a1a8a014c17300520054490860d042a22a42e981e102e6057400a89210c1a00fc48e818b00021d6c2a184dd09ae2ecc69984170f06069447a86831a3d0786000875b007e24740ae8173002a)) (q (ReplayFast.packedGroup 6 0xa402541118222260a08fc17109ba05ac040814107d102a60018027015200040778111848a0d2431a40ef8692260a075cddb02c902a601380010152038600687a48153009c17b823301520e3c1bb81c312120d2406ec0c1019a05ac0b8814103c1033607c829e8183089c31586950d2602145f540a9846600e4582883913ce0d244d0804b01ae02a44ba409584f60b32049c03900ea19f404a83bf1156213445a86070466142c27880ed105a20e441a86471a1e024c4ff86e70f66080c0f8859f07fa128c252811f070a1d2c5db8d99057231da04ac00300020d2404a409d89ea123401c85d70606181c33e80270b06357c0c18d311a3e203440c880f0d3616bc2a689b510361b9c3f68563131a37ec19182a4812b000c00080750cfa00e44b6853309e2181c285882d106e27fc3f2809500ee25b4303850b106e1f9451184f10a6620cc3df8c27106a1ecc3f7882d135e21fc49d82610606063c63c80c109e202746878e670b3a120204ec59f0b36191a03ac0030002009c03a88bd117e1af404dc6ab0d1e06243574075800600041a48074812303b4423883f13ce267c3f687231a0101de1a1823280eb25b4278887f1276000c00080270072172c03b83f7091a291404d828b0bf608cc0768303013a1b743bc8075072e173c07089e7012101d61d88074813b00e4246809b0bf618241fb85cb0b0613c42668c310f761f1402e89b513fe154c4c68e710c5901de4c18003000201dc4b64097813e022e13d836080ef00e42e584f110fe24ec01382f7068608cc076830301d6079410181f10116242403b81a90a6a025c62184cd18f21b0c0c68801136a1b9c3b3880d02a1025e2e585830f761f143e087bf136a1b9c3d987e1131a0a22045c0390b96160c3448e03107e210c39587b10ced01de0e688170eaa2fac23a86ab07b6085203ac0390b060fdc2e6848d1b1e0f8c024809b0bf6182434485651c0608f441f899f0fda0c4c04e847680e306ec4a6403d9b1611a40f74027807a00e401385d900ee000c00083fb097900f6001800100ee0d14001800100ee00f4192802705be00e40fb8075046601c4154808b012e30b40e187350932265405b80dd138d022e0458071804e01c46ac803d004e025c0974071807a009c03a894f10ca248c4a38071025d00f6001800100ee12f401c80270bb20b7c0fb860b1d2200f4045c4b70606009c01c85d900ee01d4305894f00e600441f882ff129100f601380390bb207dc305803d091a293420d896f019a204201ec0270072176403a80ef128d009e013800305ba0002013c1d1007a022c0cd8003000201dc1928026811708cc0458134807b08cc03b8003000200f40c880390006000403a807704020444181812f07160c9c1a48757032e22d2097c0770006000419281c30d5e17b4355868d025e188a01ec003000201d403b803d02b9066e001800100ee06461a488be82bb000c000807704660d2407788b4826b01dc03a8003000204461a488ae807b0d2401e40778072182c03a8169022204d40fb82df02ba08cc03b823b129a01840b9819082bb11940884135849a044603b8075000600044c18111048a1abc0ae8974822300e403a8169022207dc30582df0475033603980cc822301dc4c184b700ea05a400180010072182c3d28233022208040398303064e1d5c4d185ab07e20b044ba412f9646077a088c075129a08cc045c229007101de4b682c305be00e403a894d03ee182c37540758456090411982e705b60ada038c0f30072182c0fb838b05be0b143a4829d00ea0a6c03880770eda17645c38303171a269c00887510eae08d411889af1346180c09782790e821d1439f86d3011611143388111026a066c0c08702858b1b8419e42b7800600043d2822b046609061c582d8825b00e42c1830b0d121da44da89ff056e0d5c59586b9094604b421082410a9d08ae115867d0072000c00082d3097a08041c682c5165d0b4e01c8bf70456093600180010f4a0742115c00300020934169822b097a000c0008349007222fc16f860b0a3d08ae115832503861abc24c86ab07021a3431142d38006000412681c31306091435786ab142a205c1c081df88e6077a161c003000200e4145823304020e0c07a424d800600041618345058609340a9c15312e90b0e119842700720c242c185cb1372389c249848905a61fac4da89ff01662cac08c8e7105861082173c003068a0002126c0030002093416ec28b05b72fdc01c404d93fe146c0268f04849b08cc126896f00e60b6601c830314b90936146823301df03b427880390402182c54280ef0ea21d643ab83e1135e27fc38887c313461ecc31482d8834313c431d84010606271c5c687510eb21d5c11a8231135e1c443e189a3049a06842b642d998f216941c286e90bb6190c36c42d1869222d2161c7930f3216b42bf86850a9a1ac215bc68909b104ee2d9874b0e3604ec06341d792da13b471984d6825f04bc01c41d180720f24119405b801a25b4080830b0d061764303887f12760adc1d681d10b5e075c2e383f109da016a0e8c239105a20e44198835135e1cf43f787b303a10ade006858315be1d7c3f689bd0b46142c1f8896d0202075a02dc30b0b0608e42d187eb0fea26bc40d86e70e7a335405c82dd00b6129a152c129024601740868367094d0a8e0b08360853f) (ReplayFast.packedGroup 6 0x3b2400f40af8072176463d80e7000a14d42788643168a314c3dd87c50c121b9c05740a980721764073800509e2176c00f87bb0f8a14443738c2f0db1007e01c85d918f6039c002853509e2001c001802701e200cc0c784c703c612cc2d984450c9a08c43ba874509920e5413b801f03a501360028c79009a1eea029c027096e000c00080071306001403a803d0466014c6cb83db0c69014e34880c307b61aaa01ec005096e001c03a80390bb213c443f893b03f6098418181a10c76271c16b82eb07fa1004008c7510eb21d5c4d7871113461afc63d81a302fd001e00280270072001c008800d0c5e0082008c0050cfa1a5c12d850b000a20e441684f1106e1f94003853302ea00e441987bf184e20d43d987ef135e21fc49d869704b617642888b370c6232ec36582990681001e25b8093000b009c0038003000200144b68325002210ac4b74011800a001c4b6800300020b44003800512da009c00680210006000419280390492067417c8909071e00ea002c007000600140008325004e0044006803d0077070c04883cf02ce01fc02981d902e20d6c01d82aa8123070c02881a4807b001c0018001000a0d2401e8909004e0034010819d007101be33e80390c0e1a6c41c883313ce1fbc190832a80a301442244005927600f433e8697002200e40018001004e096c00280c5046603b404885d9138e1d443ac87570dc226bc38889a30f6620cc59b8b1919761a6c25f806e812300f434b80270006096c43f867d0072024434d85830b96060a048c0270022000c0008005018a08cc181803d0d2e096c33e8039012212fc25c80a90fd61cc2054c0390b06206a048c0270022001c0018001000a03141198303007a1a5c12d893b0cfa00e404887090ea21eec3f5880d01ea3bfc2e581f1060603b4680806f097616643d64091807a14f42958091084e24ec33e8039136a27fc2e581cb0c9502460138007000600040088005018a08cc18180ed06a200f434b825b10fe24ec33e8039129a05a41fb84f3012212743c6852b0a7a03d477f80a90f761fac68040a9807207c406385851a060c3c3f788110151031e3a5813b02f6031a062c1c30185001601e869704b62424002823301da10b2002c909061600f434b825b10fe24ec33e8039018a176424787090f761fac406882d19762cdc34d8ce70a56001425f84b90982340c2d9874b0fae0434530875f0ec21be44208133071100160018039007a2cdc2ec869704b632ec185867d099221fc49d801101d6036c261800481d715b467184cb036e1d84420872c818b000c3d28000818709c404dc17102d602140408141028a2fac09a880680ef1a64062403d804e000c00080eb007200f419283490186026c45f403d804e000c0a18000802301dc008803d0a8219f41b88038815711e427b8499073e0e9c224877c80ef004433e802700ee0034171802080ef000c00088bd005201da008c0270006000407580110156092407780150072092412a40ef863e03aa055c003000202ac1a48015117d02ae00180011306091450a4011921200441be854101561a2407786a1091e20b2077c011007b181c01c4011921202ac34480390006000401380eb03f60fcc1ba83050ea21d5c3b48c95134603bc2e980110b4a0ff42c2803c81df009c001800101d60c143448c950ed2009c001800101de03ae119800d028502ae01c80ab0a8203ac11980f30f7a19043a886010c261da42f8803c81d7000c14580008157000c00080ab01d602b2077c0390c1217ec01ec30506ea1a2401383b1096a049415d803c81d7000c000837519861d5c4d18751052217e41d8803915ba04b2056c0ef117d02ae145823280df1ba403780ab015a04a2067c21f01fa0cd2058c08501d502be6638c630a22165431640a9807207c410c86cf0e961d3c6cc8c770c6e02c4338408380721d2c3678d9918ee0bac338407b804e00e42c1898d015d001e003813e80af189c081824a807b073c0984007810600f411981c3004e01ec1178427019e0f040ae83771212047c06b800680ab1e0c1274007800e00e430385d903f619f434b84b70606271c1bc84c90ea21d643ab86e10ebe1c2c39a883f1df2268c419862918f636c46298cbb0d36192476d85450a2a144c5bc83b90a621bf4201805500ae06dc090408380f600e40678007004e1764303816304660034054890906fa0ec41de8a8b105a152404189748153058c11980cf00f608bc34b8027051e0a9c08884d5041a09f420380a90b160ac417d80868153009c3b881350c4901ee0678165046600f401c8607004e00340548909077a20b403d89748153009c00681730151059606780390d4e001a0b1c0cf071e057601c800705f2033e0138143019e009c0a180070072054613586df050e199c1fc41439306091431a41358d260e82054c0270b8e040c313820d051e09f401384d502c60f0c158403d804e070c0a14007815200f4003411f9766089c08f403d807202a40138135117e181c33e803d045e22f4070832500420a342c183030a4a1fbc0e0872e807b02a40138135117e22f407083250552008401481c3093213dc05b803d02da14846484135848a026a054c0a9027d04461538626815302a4117802700720d243d282330222181c01481c3025e242438383b11c4904be17b80c1019a047a014c039071e))) (q (q (ReplayFast.packedGroup 6 0x3ae0a28131030e05aa04ec34d0117005c17b811f0036030404e8beb0d2a051407583bb011503ae00b82470b6e09940a38065100d02560df81b90316059c2248094819b03344b6404f862a1a540a286328083013c2db401b823e005c020801a819b054c1a680c38056033400c80c309b612b4075407b803a179a026ce6d1211003e03d800e804f0134090802682cb091400e866b00e21aa20b1c60f071a064a0aec38b1dbd056e12280a6822f091408040f7863203dc08b405f8b5a017c3a541518cb612c411383d080bf0c34118805f0ce20cea028c2fb02ce01420a6c38b0ae90526138807c8287035c03e401b8036009a069c145042a025e0df81b902ce025a047c08f028a1f1a011c4e701a6008a09dc04100c6334201cc03901fe0a1209cc4ab08f6065209ac01d0d5904ce0f98d66826305140b640018e860002096cacb000104ae27e80008253086c00041258a2e0002090c2230001047e10b8000822f1c4c0004111866e0002083c221000104061c9800081fb067c00040fb8d92000207ac20f000103ce262800081e3116c00040ef86fe0002053c0a7000103ae74f800081c30534000402b8056000206dc7ab0001031e3768000803b007400040c58e4e0002061c71d000102d609c80008167185400040ad84260002054ca910001027e1b58000813b0a4c00040998366000202cc059000100c6018800081270b2c000408d8ac20002044c2d50001020e766800080ff1044000407d8542000203dc415000101d613f800080e3378c000406f97b60002031c6190001016e105800080a70874000404d881e0002001c0030809010630f80008073105c00040298b720002013c5bf0001007e2c880008037102400040198816000200bc5e3000100462ef8000800f0004080831701f61c4c7358806800b01f400040038b2e0006013813f0022001c0008005004e00e4001896d0126003400f80208007006c1198003002e001c00f8038802f04fc01380290d7a35fc05a80410032003c1f58017089d010609f80270bee2bf2014c13f000e00a40c840038072006c11980070006007e0728556800700e402085cb000a21fc00d8233000e06a40728975009a2424001894d09ea007c38487510fba20340468ded150a33ec4c58d5f021a07c42fd874a809b001c11980e506ea380c41d85ce8007109c0028007035200e42e5887f000601343a88757136a27fc3d98b2b1ce210843ca874f00f615341dc810f02f61c02026c4f909521a440038233007204fc2e583030b061a7c23a8b5509aa249c2fc810507e20ed42d18e1f0141010600d8233000e001401bc0bb1305007e0028027091a001c07281a910fe000c4d7801f16620c1c3f487e300ba154c3d9849505c1007e002848d000e14e429484750bf2007c38787b30c6d007e4d78005091a13d400380e503520c0c01c80030002009c09181290b2a37b4086805d09660b8440c89e7003e2a1200dc13f004e00343d2804113063074484801b0d220c5435587a107a6383c01b85dc808304fc013800d000e001429d803914021e9201bc6f308d60a045f540158c5a05241188296800f04fc0138007002324ec00886bd15fa35fc1c38037016a17dc00b83de8023009c0068021060600e41f383e1127e3be430387eb08f9001e0088041004e001c60e8014808300440038027002a0a3402085f901c208cc1d88305000a00e45f88773108e124c4f387670d3e0222020c0050022009c00380150d120d4434b83c100022bf435786ad117a196c328868f102e0bdc04281cd12ea056c157820715da026413380cd00e205a427f81d709b605bc24683f102561d4c67884eb0eda107c6884015878224243788691002a11d4113826f019a08540a283d5042205ba01ec07f0565007e0f882190daa1bd2008c011015a009c00880e104660f0401c85830b96007c3148d3f0165007e01c85cb0c0e160c002867d0002009c04e8183160a1a6c031880d1032203c4da89ff0dce1fb459386b30d6237ec19c855f0ac60c8c0914011803e009c01c8011130600340a880208023007c0088233004e0004002803900b6242401e81b9037e027c013810104c60c540198e5f008100f6080800d013500ce0dc81bf0892059c04f827b05460aba00fc001000a009c01c886f12de25b4049867d001a008430381fb0bb20c0c14a84c90c62007c293853700660b1c1d189c71a161d7c39a883f01061afc1128231022e10f2019c00500721d443ab89ff13461b6463d85ac803f19f418184c9007217640fd860700de1a6c10480d901d220cc3af87350fde1afc1128cbb0a6100463538038800f1a5c000802712da11b42154001800a12dc003807500721764013801f001a00840fd84f101da18ec1f083fd00220004182832b0ea21d643ab89af13fe1c443e189a30c52322c6498c2f18f231ec31640018006000435e80270de1004601c800509e212dc00380750bb2009c00f800d004218ec20083fd07c203b40fd8883060606844e382d705d6004200fc005096e001c03a803d183a001425b800700ea014c29a81a901ce00e4054823309e221fc49d89831212013400f81eb015e2d1401940af8f761f143738106806700e40f581fd01ce00140d4853509e2009c019818f098e078c36184b30da619343a084c904e617bc3dc40a983aa00e200fc0af0152) (ReplayFast.packedGroup 6 0x242400783d30039003e119864f071a003a00ec11f05ee030404d806901fa164c1598807010a197200dc93b0032000413a847b00360d5448440198cfa012c1c787510dc226bc4ff88330d62060400c401b800225342e88009025d00662978d95172e10a2004c67d0c1e0e340028ab7090a20b400489ff13e9005e211847b095204b4493806b00ea115c24b814f0ca20652008c5d10f3a1f7c407883f002d000e0088001129a000c11984b701de05342828975003a108c35685f900e2357c257880d01aa242404786570045005e738848d1abe010c31f85510c2217fc17286d70c5a293c0bb826c8023260c000894d000608142fc82330cfa174424680050a1214cc25b826105060944484800b80660d3436382f7023e00f40b3400380060004005823310fe24ec4a680ef00e6174424683030352039427a8bc104be2d743a887590eae043c02e89ff0fca1ecc738898b0c6e15443c3400b8006007400083c1127608cc4a6896d0ba212340778135060600e4039800b0bf201c431b880d103226bc4ff89e71c060cbc48481ff08a205140084003869a25b411980370002260c4a6867d091a174400180058c1e0e3468f4003860600044a685d1091a19f449d800512120ddc3ae83b11c06347c0018537108e1d9c3b780771079001617b80dd023e062c04b81610eed000e7828a891b6d0006001807b0001000e000815b000a0004001896d09e224ec43f8017035214d40738019068622f42e9801b05be1c2439987dd101a038c09181e719f6262c31c810d0bfe1d2a00cc001022204041a18031023a22f200bc28b014e3074484804f00e211d2002c00310fe24ec119896d04c20c0c27880050a6a006400b88bd183a006c384871f0ea21eec3ee8595035a2d1426480a48037174c0d489b5046e144408985731a461ee200cc535035213c4181838b02ba29446a48b6b04be1d643ef883f0c8a128c08786e517a2380c01286b2802f005c000811100360bdc08f8027005a036a002c2330606098400c88bd0ba608e400281f308c10066000896d0466001409a807100a6032c48484531076380a008c0a106c900160778000800700144ba40018002000c00c8011064a16841a4809f068a00844bb867d05c6259a00cc019130500b61568041010d00660168019000225b4017839110da1e92017c0010a82000c4ba8343117a3074484867d08f200bc416869b0bf200c408380ab038a0f5c15a4031820e2d841e983d9055a0acc2c58281006a201c1da86590d2a02645f5402f8472174c4da82ed1d9e0344274402d8032000401782330ade0e3c016402f803200042a0896c8033000c01f8005084a08bc01783430062172400c800101e2015c32f812501e60e44377403f8f4a00be0028425000600fc000822f018a006407880a9095a041401784390702115c095839110d900fe0018001045e03c4054865f095a041405988bc805b1bec007c83913ce173a001c003097a000401f800f12de039c29a84f10352000c49f8011069222fc11c85d312ee199c037850100a20f4c016802b01c228ac3b287ff0e761d6436f8b9102260a5c1d18198801f000c00c804d001d00fe00184bd01760002007c3490125000e4ba8983000a000c45e896d127621fc0078000804b161c0d3400f81ce13c411c81a904d2174c00781130b8602bc6a1400f8cfa039c278853b0ff21fec4cf89bd1cba210463c81bd1745000e1a180010a76109c0078233071e039443f893b12da06a469385cf060613c406f8a5116c6191425284a30eb21b8412f875f004a1b94419810f0a1a07b40ac800301461e2c3c78715045a04f2007c00116aa035c1648232800300fc00880010b4225dc1928349013e0d14010800f071a183c4368ab7039222d2007c0110b420c941a48345004204a43288657116e19f460e8aa312120e6c0d2817d0891000601f8345007e0084000800f005724fc4418349117e0c0c11c81f305be174c12987330e6a1cdc4da8ecf132a20440c2825913ad003e000803f0042003c212802b0862259a015c0110032141c049808300ce00ac032844b089a0152007c021071a0d24007886d004210c445a400f80320bfa000c03f001e00040288976800300fc007897700de14041a483d30002103445f400f801e00fc028818b069222dc60e89090066025c13d8063028a058407d848304860252028c3db00dd003e061803f0042003c1cd8dd8801f00fc01080c3183a24241248051000300fc0458011000202d4034800f021219740a0815e80d303ac34a83b4800309740b5817102820514040800101ea01a41f640518cfa00fc40e805100f206d2061c03f0042022c1a488b501da15f448484f10cfa004445b80c70cce01bc28089ff07a61ac4070854909ca1d4c0b6816b01021e22045c0110032141c04580930036019a045c019009b0bfc212403f819201344c1803f0cde08cc1c688bd0c1e030c0c9896c807f08cc01f82610cde22f40458909019b380c41d87bc807f0064117812509ba00fc26a404d809a032643f893b13061e940fa809d8292047202dc0f70cc2007c06783ee809b016c0668983009a08ca02dc0cd013a260c218823280a7052c064805b00a61062064c1450296115400b81310192106417a806504ca091c0ee8e6e8263051434a8455002e007c0ab831b038e0bf42db81dd06d1)) (q (ReplayFast.packedGroup 5 0xaf40308d790216138c2738549073e125c0938449027606d4058815102420aca007c01100060014192800b183a003a008c003004200141928349001622d407680cd001f00ec0da400b8006001419282a900160d2408b80210002108c0078977117e199c62784a90b62125c2a4802300fe049c02c81b4801f0aa426f892f0031002e00081c309ee126405b817102da03e407f846700d6022411340098006008400080050012002c4a3816302b6253a005c0030002008425b83490606122c4578179079a253a004c0050006000408b894f004219f44918325069222bc60e8aa3036a0e6c00c8090800b00240088003004212342e88005005601ec00140058cfa0012004c0110012000c00a800b12de003c5a68190801f000c01080ed002a0c0c49f888309ea0f041a488bf00c2307411c8c371af207e40f4810f021a1b3c36a871b0eea04dc1cb89a116c61d4437081b10a221b02005c4f5000600842e8848d0cfa005c1a4801300c2003c005842f0a66081451785fd0036011402383031af1006e27a8e7300da203c6c1400b802e003c33e84f50ba224ac43781db06061324086800b0e121ccc3a88c2f17de0e8c287400f8cfa13d42e8848d01da24ac43781db06061324087800f0b1217f41d589ec802719f427a848d109a22ac45a80ed0a66081451785fd0a9616b40098a4f192e19c411f8398802706c402e83068023002400180210002251c1e080110862253c0dd80a6802300044918865128e000c010830301da13c400a894f074a19f41a488af047209a42648aa3077215fc2bb8799084213a440087f90ece396c05c8e548013002400080030846373c010801b125e21cc27a8011132a26f4009807b12ed006e00080030846373c4a440158d7a0402004c0010006108c6e78021060603bc4bb867d00121744497887309ea00541a488b7154613240ed83b9021a005c00587090e6630bc3c08bee801708e418189b5001616244f640178cfa06f430685551069002e767800b1ce607e45c6401581de000c0108977002a21cc2e8867d01d203641918349116e2fbc3998735136a27fc4de89ed1ce206f415f401589ea21cc49785d1091a000c010867d0606347c2fe860d069222dc0308239154613240ed83b9001e26845ae87510362293c767400f821a03a408a800b0e121ccc3ee80bd0029002e4da89ff022639c43a5400980022522001c0030012056c4c14009869a08cc49d8003003a006c119893b000600640048261019a003c484800b01a603f2004c001129a17444ba800108f6002417b8016803708cc49d80030036007600c81c2803725d400182331276006400d8261019a) (q (ReplayFast.packedGroup 4 0x1e0018345130500060018001000e08e407782df0b51001e2e982391306003403082df04ad00060018001068a2532002c00b0ba6000c003800503ca041c30782df0c72206439e8bee800b002c00385d30492001433e800300020024006809d0bd221fc49d8c1d00c224244ba831500fa035c007896d011a13cc2a0858113da20043fc86e70ece1cf44cf89bd1cba170436283c719ce17f402f400f80060034000842308f606ac08180ad16fe007c07a86510271002600382390ba6183c16f83cb0c71001e0018001124621940044005800a002c2ea80070a76123400783910be5003e003853b0016001400181a9183a06bc0a18908800f001400585d50492001c21a880d136a0464274804903e9001e0018001001a041c02d85e9005217e410280070ed5002e1458002800b000400288af10ca248c0018009929a07d400640058686000e004800b000a003c0ad80030042004409981f30e6a26544bb8a8501da09d44b740118322000a007c00b001217440018005004219f41c6860f0c9e34b44168839059e27fc4f386b30736012c19281a48017000c002800f0016045c192801112de055405f89768023000c010800b001e0014004811b12560062007c003000a0d240058117001200840008423001e25bc4bb88bf060608e427980ed0cce) (ReplayFast.packedGroup 0 0x4fc002800300160004003834502c9)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h27 h43 h51 h56 h58 h60 h63 h64 h92 h94 h110 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u51 Z3010 51) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3792,(R u1 Z7 1),(R u1 Z7 1)⟩,Z882,Z1732,Z2758⟩,⟨⟨Z290,(R Z3934 u60 60),Z290,Z290⟩,Z1058,(R u101 (R u71 Z1999 71) 101),(R u57 Z3111 57)⟩,⟨⟨Z485,Z4056,Z485,Z485⟩,Z1235,Z2257,Z3397⟩,⟨⟨(R u7 Z723 7),Z4156,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1512,Z2488,Z3616⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3840,(R u1 Z37 1),(R u1 Z37 1)⟩,Z908,(R Z1787 u43 43),Z2798⟩,⟨⟨Z334,Z3978,Z334,Z334⟩,Z1108,Z2064,(R Z3183 u58 58)⟩,⟨⟨(R (R u12 Z567 12) u28 28),Z4077,(R (R u12 Z567 12) u28 28),(R (R u12 Z567 12) u28 28)⟩,Z1293,(R u101 Z2317 101),Z3452⟩,⟨(R u12 Z765 12),(R u63 Z1557 63),Z2560,Z3656⟩⟩,⟨⟨⟨Z87,Z3883,Z87,Z87⟩,Z944,(R u37 Z1875 37),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z386,Z3999,Z386,Z386⟩,(R u71 Z1161 71),Z2130,Z3309⟩,⟨⟨Z631,Z4100,Z631,Z631⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2348,Z3521⟩,⟨Z799,Z1606,(R (R (R u51 Z2615 51) u55 55) u59 59),Z3712⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3913,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u92 Z1011 92),(R u37 Z1913 37),(R u121 Z2943 121)⟩,⟨⟨Z450,Z4021,Z450,Z450⟩,Z1196,Z2217,Z3333⟩,⟨⟨Z680,(R Z4127 u60 60),Z680,Z680⟩,(R Z1494 u94 94),Z2437,Z3575⟩,⟨(R u65 Z856 65),(R u37 (R u1 Z1666 1) 37),Z2688,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3808,(R u65 Z19 65),(R u65 Z19 65)⟩,Z892,Z1750,(R u56 Z2765 56)⟩,⟨⟨(R Z296 u69 69),Z3961,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1072 u69 69),(R u56 Z2025 56),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z490 u76 76),(R Z4062 u60 60),(R Z490 u76 76),(R Z490 u76 76)⟩,(R u57 Z1245 57),Z2266,Z3432⟩,⟨(R u71 Z736 71),Z1516,(R u57 (R u51 Z2499 51) 57),Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,Z913,Z1830,(R Z2802 u120 120)⟩,⟨⟨(R u7 Z340 7),Z3984,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1121,(R u121 Z2093 121),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4084,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,(R (R Z1311 u28 28) u58 58),Z2333,Z3463⟩,⟨(R u12 Z771 12),(R u63 Z1562 63),(R Z2566 u58 58),Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3897,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z970,(R u101 Z1890 101),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z415 65),Z4004,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1172 71),(R Z2141 u58 58),(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z641,(R Z4106 u43 43),Z641,Z641⟩,(R u92 Z1438 92),Z2382,Z3530⟩,⟨Z811,(R Z1630 u64 64),Z2647,Z3742⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3918,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1025,(R u101 Z1932 101),(R (R (R Z3050 u91 91) u115 115) u127 127)⟩,⟨⟨(R u12 Z454 12),Z4025,(R u12 Z454 12),(R u12 Z454 12)⟩,(R u56 Z1200 56),Z2221,Z3341⟩,⟨⟨(R Z700 u110 110),Z4133,(R Z700 u110 110),(R Z700 u110 110)⟩,(R Z1498 u94 94),Z2450,Z3589⟩,⟨Z866,(R u101 (R u65 Z1692 65) 101),(R (R Z2698 u115 115) u120 120),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,Z899,Z1755,(R u56 Z2769 56)⟩,⟨⟨(R u71 Z321 71),Z3966,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1080,(R u56 Z2030 56),(R u121 Z3138 121)⟩,⟨⟨(R u27 Z505 27),Z4067,(R u27 Z505 27),(R u27 Z505 27)⟩,(R u57 Z1253 57),Z2276,Z3437⟩,⟨(R u71 Z745 71),Z1520,(R u121 Z2523 121),Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u27 Z919 27),Z1843,(R (R (R Z2857 u115 115) u120 120) u127 127)⟩,⟨⟨(R u7 Z344 7),Z3988,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1127 u94 94),(R u121 Z2106 121),(R (R u63 (R (R Z3232 u55 55) u59 59) 63) u64 64)⟩,⟨⟨Z609,(R Z4088 u43 43),Z609,Z609⟩,(R u92 Z1317 92),Z2340,Z3495⟩,⟨(R u12 Z776 12),(R u63 (R u27 Z1566 27) 63),Z2579,Z3675⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3901,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z991 u28 28),(R u101 Z1898 101),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z424 65),(R Z4009 u43 43),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1183,Z2152,Z3321⟩,⟨⟨Z652,Z4114,Z652,Z652⟩,Z1447,Z2409,Z3563⟩,⟨(R u1 Z827 1),(R u92 Z1638 92),(R u56 (R u51 Z2653 51) 56),Z3749⟩⟩,⟨⟨⟨Z261,Z3922,Z261,Z261⟩,Z1041,(R u101 Z1938 101),Z3095⟩,⟨⟨Z458,(R Z4031 u60 60),Z458,Z458⟩,Z1209,(R u12 Z2236 12),Z3376⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4140 u43 43),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z1504,(R Z2460 u64 64),Z3599⟩,⟨Z873,Z1712,(R u101 Z2734 101),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3832,(R u65 Z33 65),(R u65 Z33 65)⟩,Z904,Z1760,Z2786⟩,⟨⟨(R u71 Z330 71),(R Z3972 u43 43),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1095,Z2055,Z3178⟩,⟨⟨(R u12 Z550 12),(R Z4071 u43 43),(R u12 Z550 12),(R u12 Z550 12)⟩,(R u121 Z1271 121),(R u37 Z2296 37),Z3445⟩,⟨Z758,Z1525,Z2551,Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u51 (R u27 Z926 27) 51),Z1866,(R (R u56 (R Z2881 u55 55) 56) u64 64)⟩,⟨⟨(R u71 Z365 71),Z3992,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1137 7),Z2118,(R u63 (R (R Z3237 u55 55) u59 59) 63)⟩,⟨⟨(R Z621 u5 5),Z4092,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u27 Z1358 27),Z2344,Z3512⟩,⟨Z787,(R u63 (R u27 Z1572 27) 63),(R Z2589 u122 122),Z3703⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3907,(R u12 Z156 12),(R u12 Z156 12)⟩,(R Z996 u28 28),Z1905,(R u121 Z2939 121)⟩,⟨⟨(R u12 Z443 12),Z4015,(R u12 Z443 12),(R u12 Z443 12)⟩,(R u56 Z1191 56),(R Z2167 u122 122),Z3325⟩,⟨⟨Z675,Z4118,Z675,Z675⟩,Z1473,(R Z2432 u127 127),Z3569⟩,⟨(R u65 Z845 65),(R u92 Z1650 92),(R u56 Z2660 56),Z3756⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3926,(R Z268 u5 5),(R Z268 u5 5)⟩,(R Z1049 u5 5),(R u37 (R u7 Z1971 7) 37),(R Z3099 u122 122)⟩,⟨⟨Z473,Z4052,Z473,Z473⟩,Z1220,Z2251,Z3385⟩,⟨⟨(R u7 Z714 7),Z4147,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1508,(R Z2483 u110 110),Z3604⟩,⟨Z878,Z1727,Z2753,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3801,(R u1 Z16 1),(R u1 Z16 1)⟩,Z884,Z1734,Z2760⟩,⟨⟨Z291,Z3935,Z291,Z291⟩,Z1060,(R u101 (R u71 Z2000 71) 101),(R u57 Z3112 57)⟩,⟨⟨Z486,(R Z4057 u43 43),Z486,Z486⟩,(R u57 (R u27 Z1239 27) 57),Z2260,Z3401⟩,⟨⟨(R u7 Z725 7),(R Z4165 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1513,(R u57 (R u51 Z2490 51) 57),Z3617⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3841,(R u1 Z38 1),(R u1 Z38 1)⟩,Z909,(R Z1814 u115 115),Z2799⟩,⟨⟨(R u7 Z335 7),Z3980,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1109,(R u57 Z2070 57),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4079,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,Z1305,(R Z2325 u110 110),Z3456⟩,⟨Z768,(R u27 Z1558 27),(R Z2562 u58 58),Z3660⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3884,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z967 u91 91) u115 115),(R u37 Z1876 37),(R u57 Z2923 57)⟩,⟨⟨Z387,Z4001,Z387,Z387⟩,(R u71 Z1163 71),Z2135,(R (R Z3311 u120 120) u127 127)⟩,⟨⟨Z632,Z4103,Z632,Z632⟩,(R u92 Z1431 92),Z2349,Z3522⟩,⟨Z800,(R Z1627 u28 28),(R (R (R u51 Z2616 51) u55 55) u59 59),Z3713⟩⟩,⟨⟨⟨Z164,Z3914,Z164,Z164⟩,(R u92 Z1014 92),(R u37 Z1914 37),(R u121 Z2944 121)⟩,⟨⟨(R u12 Z451 12),Z4022,(R u12 Z451 12),(R u12 Z451 12)⟩,(R u56 Z1197 56),Z2218,Z3335⟩,⟨⟨Z683,Z4128,Z683,Z683⟩,(R Z1495 u94 94),Z2439,Z3577⟩,⟨Z859,(R u37 (R u1 Z1672 1) 37),Z2689,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,Z894,Z1752,(R u56 Z2766 56)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3962,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1074 u69 69),(R u56 Z2027 56),(R u57 Z3123 57)⟩,⟨⟨Z493,Z4063,Z493,Z493⟩,(R u57 (R u27 Z1248 27) 57),(R Z2271 u76 76),Z3433⟩,⟨(R u71 Z739 71),Z1517,(R u57 (R u51 Z2503 51) 57),Z3632⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,Z914,Z1831,(R Z2803 u120 120)⟩,⟨⟨(R u7 Z341 7),Z3985,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1123 u94 94),(R u121 Z2096 121),(R (R (R Z3207 u94 94) u110 110) u122 122)⟩,⟨⟨Z599,Z4085,Z599,Z599⟩,(R (R Z1312 u28 28) u58 58),Z2335,Z3467⟩,⟨Z773,(R u63 Z1563 63),(R Z2567 u58 58),Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3898,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z971,(R u101 Z1891 101),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z418 65),Z4005,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1175 71),(R Z2142 u58 58),Z3317⟩,⟨⟨Z644,Z4108,Z644,Z644⟩,(R u92 (R (R Z1441 u76 76) u91 91) 92),(R u63 Z2385 63),Z3545⟩,⟨(R u1 Z814 1),(R (R Z1631 u28 28) u64 64),(R u56 (R u51 Z2648 51) 56),Z3743⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3919,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1027,(R u101 Z1934 101),(R u92 Z3085 92)⟩,⟨⟨(R u12 Z455 12),(R Z4026 u43 43),(R u12 Z455 12),(R u12 Z455 12)⟩,(R u56 Z1201 56),Z2222,Z3351⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4134,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,Z1501,(R Z2456 u64 64),Z3591⟩,⟨Z868,(R u101 (R u65 Z1698 65) 101),Z2700,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,Z901,Z1756,Z2770⟩,⟨⟨(R u71 Z322 71),Z3967,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1081,(R u56 Z2031 56),(R u121 Z3149 121)⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4068,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,(R u57 Z1254 57),(R u37 Z2278 37),Z3439⟩,⟨(R u71 Z746 71),Z1521,(R u121 Z2532 121),Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u51 Z921 51),Z1844,(R u56 Z2875 56)⟩,⟨⟨Z360,Z3989,Z360,Z360⟩,(R Z1128 u94 94),(R u121 Z2109 121),(R (R u63 (R (R Z3233 u55 55) u59 59) 63) u64 64)⟩,⟨⟨Z611,Z4089,Z611,Z611⟩,(R u92 Z1328 92),Z2341,Z3508⟩,⟨(R u12 Z777 12),(R u63 Z1568 63),Z2580,Z3677⟩⟩,⟨⟨⟨Z141,Z3902,Z141,Z141⟩,(R Z992 u28 28),(R u101 Z1899 101),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z427 65),Z4010,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u56 Z1186 56),Z2158,Z3322⟩,⟨⟨Z656,Z4115,Z656,Z656⟩,Z1468,Z2412,Z3564⟩,⟨Z833,(R u92 Z1639 92),(R u56 (R u51 Z2654 51) 56),Z3752⟩⟩,⟨⟨⟨Z263,(R Z3923 u43 43),Z263,Z263⟩,(R Z1044 u5 5),(R u101 Z1941 101),(R u92 Z3096 92)⟩,⟨⟨Z459,Z4032,Z459,Z459⟩,Z1210,(R u12 Z2238 12),Z3380⟩,⟨⟨(R u7 Z707 7),(R Z4141 u43 43),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1505,(R Z2461 u64 64),Z3601⟩,⟨Z875,Z1723,(R u101 Z2736 101),Z3782⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3833,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z905,Z1761,Z2788⟩,⟨⟨(R u71 Z331 71),Z3973,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1098,(R Z2058 u120 120),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u12 Z551 12),Z4072,(R u12 Z551 12),(R u12 Z551 12)⟩,(R u121 Z1279 121),Z2299,Z3446⟩,⟨(R u12 Z759 12),Z1553,Z2553,Z3652⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u27 Z928 27),Z1868,(R u56 (R Z2882 u55 55) 56)⟩,⟨⟨(R u71 Z367 71),Z3993,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1141 7),Z2122,Z3302⟩,⟨⟨(R Z623 u5 5),(R Z4097 u60 60),(R Z623 u5 5),(R Z623 u5 5)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2345,Z3514⟩,⟨Z788,Z1581,(R Z2591 u122 122),Z3707⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3908,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u92 Z1001 92),(R u37 Z1909 37),(R u121 Z2940 121)⟩,⟨⟨(R u12 Z444 12),Z4018,(R u12 Z444 12),(R u12 Z444 12)⟩,Z1193,(R (R Z2168 u110 110) u122 122),Z3327⟩,⟨⟨Z677,Z4119,Z677,Z677⟩,Z1487,(R Z2434 u127 127),Z3570⟩,⟨(R u65 Z847 65),(R u92 Z1651 92),Z2663,Z3757⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3927,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1051,(R u37 (R u7 Z1973 7) 37),Z3105⟩,⟨⟨Z476,Z4053,Z476,Z476⟩,Z1222,Z2252,Z3386⟩,⟨⟨(R u7 Z716 7),(R Z4150 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1509,(R Z2484 u110 110),Z3613⟩,⟨Z879,Z1728,(R u56 Z2754 56),Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3803,(R u1 Z17 1),(R u1 Z17 1)⟩,Z885,Z1735,Z2762⟩,⟨⟨Z293,Z3936,Z293,Z293⟩,Z1064,Z2011,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R Z487 u76 76),Z4058,(R Z487 u76 76),(R Z487 u76 76)⟩,(R u57 Z1242 57),Z2261,Z3403⟩,⟨Z728,Z1514,(R u57 Z2493 57),Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,Z910,(R Z1817 u115 115),(R Z2800 u120 120)⟩,⟨⟨(R u7 Z338 7),Z3981,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1112,(R u57 Z2074 57),Z3186⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4080,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,(R Z1309 u28 28),Z2330,Z3458⟩,⟨(R u12 Z769 12),(R u27 Z1559 27),(R Z2563 u58 58),Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3885,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z968 u91 91) u115 115),(R u37 (R Z1888 u5 5) 37),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z398 1),Z4002,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1167 71),(R Z2138 u58 58),(R (R Z3312 u120 120) u127 127)⟩,⟨⟨Z635,Z4104,Z635,Z635⟩,(R u92 Z1433 92),Z2351,Z3524⟩,⟨Z804,(R (R Z1628 u28 28) u64 64),(R (R u51 Z2618 51) u59 59),Z3715⟩⟩,⟨⟨⟨Z183,Z3915,Z183,Z183⟩,Z1019,(R u37 Z1915 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u12 Z452 12),Z4023,(R u12 Z452 12),(R u12 Z452 12)⟩,(R u56 Z1198 56),Z2219,Z3337⟩,⟨⟨Z689,Z4129,Z689,Z689⟩,(R Z1496 u94 94),Z2442,Z3578⟩,⟨Z864,(R u37 (R u1 Z1677 1) 37),Z2693,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R u65 Z22 65),(R u65 Z22 65)⟩,Z895,Z1753,(R u56 Z2767 56)⟩,⟨⟨(R u71 Z319 71),Z3964,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1075 u69 69),(R u56 Z2028 56),(R u121 Z3136 121)⟩,⟨⟨(R u27 (R u12 Z496 12) 27),Z4065,(R u27 (R u12 Z496 12) 27),(R u27 (R u12 Z496 12) 27)⟩,(R u57 (R u27 Z1250 27) 57),(R Z2274 u76 76),Z3434⟩,⟨(R u71 Z740 71),Z1518,(R u57 Z2506 57),Z3633⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,Z915,Z1839,(R Z2805 u120 120)⟩,⟨⟨(R u7 Z342 7),Z3986,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1124 u94 94),(R u121 Z2100 121),(R (R (R Z3209 u94 94) u110 110) u122 122)⟩,⟨⟨Z602,Z4086,Z602,Z602⟩,(R Z1313 u58 58),Z2336,Z3469⟩,⟨Z774,(R u27 Z1564 27),Z2574,Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3899,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z973,(R u101 Z1892 101),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z421 65),Z4007,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1177,(R Z2143 u58 58),Z3318⟩,⟨⟨(R Z647 u69 69),(R Z4111 u60 60),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u92 (R (R Z1444 u76 76) u91 91) 92),(R u63 Z2392 63),Z3546⟩,⟨(R u1 Z817 1),(R (R Z1632 u28 28) u64 64),(R u51 Z2650 51),Z3745⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3920,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1028,(R u101 Z1935 101),(R u92 Z3087 92)⟩,⟨⟨(R u12 Z456 12),Z4027,(R u12 Z456 12),(R u12 Z456 12)⟩,(R u56 Z1202 56),Z2223,Z3352⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4137 u60 60),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1502,Z2457,Z3593⟩,⟨Z869,(R u101 (R u65 Z1703 65) 101),(R u37 Z2710 37),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,Z902,Z1757,Z2771⟩,⟨⟨(R u71 Z327 71),Z3968,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1087,Z2033,(R u121 Z3150 121)⟩,⟨⟨(R u12 Z547 12),Z4069,(R u12 Z547 12),(R u12 Z547 12)⟩,(R u121 Z1268 121),(R u37 Z2285 37),Z3441⟩,⟨(R u71 Z749 71),Z1522,(R Z2537 u115 115),Z3645⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u27 Z922 27),Z1847,(R u56 Z2878 56)⟩,⟨⟨(R u71 Z362 71),Z3990,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1129,Z2112,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z612,Z4090,Z612,Z612⟩,(R (R Z1339 u94 94) u122 122),Z2342,Z3509⟩,⟨Z778,(R u63 Z1569 63),Z2586,Z3689⟩⟩,⟨⟨⟨Z153,Z3903,Z153,Z153⟩,(R Z994 u28 28),(R u101 Z1901 101),(R u121 Z2937 121)⟩,⟨⟨Z436,Z4011,Z436,Z436⟩,Z1187,(R (R Z2164 u110 110) u122 122),Z3323⟩,⟨⟨Z668,(R Z4116 u43 43),Z668,Z668⟩,Z1469,Z2415,Z3566⟩,⟨(R u65 Z840 65),Z1642,(R u51 Z2657 51),Z3753⟩⟩,⟨⟨⟨Z264,(R Z3924 u43 43),Z264,Z264⟩,(R Z1046 u5 5),Z1958,(R u92 Z3097 92)⟩,⟨⟨Z460,Z4050,Z460,Z460⟩,Z1213,(R u12 Z2241 12),Z3382⟩,⟨⟨(R u7 Z710 7),(R (R Z4144 u43 43) u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1506,Z2471,Z3602⟩,⟨Z876,Z1724,(R u101 Z2745 101),Z3783⟩⟩⟩,⟨⟨⟨⟨Z35,Z3835,Z35,Z35⟩,Z906,Z1763,Z2796⟩,⟨⟨(R u71 Z332 71),Z3974,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1102,(R Z2060 u120 120),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u12 Z553 12),Z4073,(R u12 Z553 12),(R u12 Z553 12)⟩,(R u121 Z1280 121),(R u101 Z2313 101),Z3449⟩,⟨Z761,(R u27 Z1554 27),Z2554,Z3653⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u51 (R u27 Z932 27) 51),Z1869,(R (R u56 (R Z2883 u55 55) 56) u64 64)⟩,⟨⟨(R u71 Z368 71),(R Z3996 u60 60),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1143 7),Z2124,Z3303⟩,⟨⟨(R Z625 u5 5),(R Z4098 u60 60),(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2346,Z3515⟩,⟨Z794,Z1582,(R Z2592 u122 122),Z3708⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3909,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u92 Z1004 92),(R u37 Z1910 37),(R u121 Z2941 121)⟩,⟨⟨Z446,Z4019,Z446,Z446⟩,Z1194,(R (R Z2169 u110 110) u122 122),Z3328⟩,⟨⟨Z678,Z4120,Z678,Z678⟩,Z1489,Z2435,Z3572⟩,⟨(R u65 Z849 65),(R Z1656 u94 94),(R u56 Z2666 56),Z3758⟩⟩,⟨⟨⟨Z284,Z3928,Z284,Z284⟩,Z1054,(R u101 (R u71 Z1988 71) 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z483,Z4054,Z483,Z483⟩,Z1225,Z2254,Z3388⟩,⟨⟨(R u7 Z720 7),Z4151,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1510,(R Z2485 u110 110),Z3614⟩,⟨Z880,Z1729,(R u56 Z2755 56),Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3806,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z891,Z1749,(R u56 Z2764 56)⟩,⟨⟨(R Z295 u69 69),Z3960,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1067,(R u56 Z2023 56),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z488 u76 76),Z4059,(R Z488 u76 76),(R Z488 u76 76)⟩,(R u57 Z1244 57),Z2263,Z3408⟩,⟨(R u71 Z733 71),Z1515,(R u57 Z2497 57),Z3619⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R u1 Z43 1),(R u1 Z43 1)⟩,Z911,Z1818,(R Z2801 u120 120)⟩,⟨⟨(R u7 Z339 7),Z3983,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1115,(R Z2086 u43 43),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4082,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,(R (R Z1310 u28 28) u58 58),Z2332,Z3460⟩,⟨(R u12 Z770 12),(R u63 (R u27 Z1560 27) 63),(R Z2565 u58 58),Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3886,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z969 u91 91) u115 115),(R u101 Z1889 101),(R u57 Z2925 57)⟩,⟨⟨Z410,Z4003,Z410,Z410⟩,(R u71 Z1169 71),(R Z2140 u58 58),(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z637,Z4105,Z637,Z637⟩,(R u92 Z1435 92),Z2353,Z3528⟩,⟨(R Z809 u76 76),(R (R Z1629 u28 28) u64 64),(R (R (R u51 Z2619 51) u55 55) u59 59),Z3733⟩⟩,⟨⟨⟨Z186,Z3916,Z186,Z186⟩,Z1023,Z1931,(R u121 Z3028 121)⟩,⟨⟨(R u12 Z453 12),Z4024,(R u12 Z453 12),(R u12 Z453 12)⟩,Z1199,Z2220,Z3339⟩,⟨⟨(R Z699 u94 94),(R Z4132 u43 43),(R Z699 u94 94),(R Z699 u94 94)⟩,(R Z1497 u94 94),Z2446,Z3579⟩,⟨Z865,(R u37 (R u1 Z1678 1) 37),(R (R Z2696 u115 115) u120 120),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R u65 Z23 65),(R u65 Z23 65)⟩,Z897,Z1754,(R u56 Z2768 56)⟩,⟨⟨(R u71 Z320 71),Z3965,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1076,Z2029,(R u121 Z3137 121)⟩,⟨⟨(R u27 (R u12 Z499 12) 27),Z4066,(R u27 (R u12 Z499 12) 27),(R u27 (R u12 Z499 12) 27)⟩,(R u57 (R u27 Z1251 27) 57),(R Z2275 u76 76),Z3436⟩,⟨(R u71 Z742 71),Z1519,(R u121 Z2519 121),Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,Z917,Z1842,(R (R (R Z2853 u115 115) u120 120) u127 127)⟩,⟨⟨(R u7 Z343 7),Z3987,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1126 u94 94),(R u121 Z2102 121),(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨⟨Z605,(R Z4087 u43 43),Z605,Z605⟩,(R (R Z1314 u28 28) u58 58),Z2339,Z3485⟩,⟨(R u12 Z775 12),(R u27 Z1565 27),Z2577,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3900,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z982,(R u101 Z1895 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z422 65),Z4008,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1182,Z2145,Z3319⟩,⟨⟨(R Z651 u69 69),Z4112,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u92 (R (R Z1445 u76 76) u91 91) 92),(R Z2404 u43 43),Z3547⟩,⟨(R u1 Z823 1),(R u92 Z1637 92),(R u51 Z2651 51),Z3746⟩⟩,⟨⟨⟨Z258,Z3921,Z258,Z258⟩,Z1038,(R u101 Z1937 101),(R u92 Z3088 92)⟩,⟨⟨Z457,Z4028,Z457,Z457⟩,Z1203,Z2234,Z3359⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4138,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z1503,(R Z2458 u64 64),Z3596⟩,⟨Z871,(R u101 (R u65 Z1704 65) 101),(R Z2722 u55 55),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3831,(R u65 Z32 65),(R u65 Z32 65)⟩,Z903,Z1758,Z2784⟩,⟨⟨(R u71 Z328 71),Z3971,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1091,Z2048,Z3158⟩,⟨⟨(R u12 Z548 12),Z4070,(R u12 Z548 12),(R u12 Z548 12)⟩,(R u121 Z1270 121),(R u37 Z2291 37),Z3443⟩,⟨(R u71 Z751 71),Z1524,Z2541,Z3647⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u51 Z924 51),Z1865,(R (R u56 (R Z2880 u55 55) 56) u64 64)⟩,⟨⟨(R u71 Z364 71),(R Z3991 u43 43),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1135 7),Z2117,(R (R u63 (R (R Z3236 u55 55) u59 59) 63) u64 64)⟩,⟨⟨(R Z620 u5 5),Z4091,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u27 Z1355 27),Z2343,Z3510⟩,⟨Z782,(R u63 (R u27 Z1571 27) 63),(R Z2588 u122 122),Z3696⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3904,(R u12 Z155 12),(R u12 Z155 12)⟩,(R Z995 u28 28),(R u101 (R Z1904 u69 69) 101),(R u121 Z2938 121)⟩,⟨⟨Z440,(R Z4014 u60 60),Z440,Z440⟩,(R u56 Z1189 56),(R (R Z2166 u110 110) u122 122),Z3324⟩,⟨⟨Z674,(R Z4117 u43 43),Z674,Z674⟩,Z1470,Z2421,Z3568⟩,⟨(R u65 Z843 65),(R u92 Z1649 92),(R u56 Z2659 56),Z3754⟩⟩,⟨⟨⟨Z267,Z3925,Z267,Z267⟩,(R Z1047 u5 5),(R u37 (R u7 Z1962 7) 37),(R u92 Z3098 92)⟩,⟨⟨Z472,Z4051,Z472,Z472⟩,Z1219,Z2250,Z3384⟩,⟨⟨(R u7 Z713 7),(R Z4145 u43 43),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1507,(R Z2482 u110 110),Z3603⟩,⟨Z877,Z1726,Z2748,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3837,(R u1 Z36 1),(R u1 Z36 1)⟩,Z907,Z1765,Z2797⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3977 u60 60),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1105,(R Z2061 u120 120),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u12 Z555 12),(R Z4076 u60 60),(R u12 Z555 12),(R u12 Z555 12)⟩,Z1288,(R u101 Z2316 101),Z3451⟩,⟨(R u12 Z764 12),Z1556,Z2557,Z3654⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u51 (R u27 Z935 27) 51),Z1870,(R (R u56 (R Z2884 u55 55) 56) u64 64)⟩,⟨⟨(R u71 Z369 71),Z3997,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1158 71),Z2128,Z3306⟩,⟨⟨Z628,Z4099,Z628,Z628⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2347,Z3519⟩,⟨Z798,(R (R Z1604 u91 91) u127 127),(R Z2593 u122 122),Z3710⟩⟩,⟨⟨⟨Z160,Z3910,Z160,Z160⟩,(R u92 Z1010 92),(R u37 Z1912 37),(R u121 Z2942 121)⟩,⟨⟨Z447,Z4020,Z447,Z447⟩,(R u56 Z1195 56),Z2214,Z3331⟩,⟨⟨Z679,(R Z4126 u60 60),Z679,Z679⟩,Z1493,Z2436,Z3574⟩,⟨(R u65 Z853 65),Z1659,Z2687,Z3759⟩⟩,⟨⟨⟨Z287,(R Z3933 u60 60),Z287,Z287⟩,Z1056,(R u101 (R u71 Z1997 71) 101),(R u57 Z3110 57)⟩,⟨⟨Z484,Z4055,Z484,Z484⟩,(R Z1233 u120 120),Z2255,Z3390⟩,⟨⟨(R u7 Z722 7),(R Z4155 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1511,(R Z2487 u110 110),Z3615⟩,⟨Z881,Z1731,(R u56 Z2757 56),Z3791⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
