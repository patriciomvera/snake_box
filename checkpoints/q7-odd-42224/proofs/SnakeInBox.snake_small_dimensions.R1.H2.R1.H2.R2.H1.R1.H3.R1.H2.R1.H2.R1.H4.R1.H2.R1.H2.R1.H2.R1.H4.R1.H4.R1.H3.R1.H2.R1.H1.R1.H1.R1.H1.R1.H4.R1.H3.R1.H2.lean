import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2469152 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244383) (lf 57349) (lf 57349)) (lf 8338730055520019054755) (lf 69823216705567) (lf 15906726059)) (node (node (lf 918820095555379332) (lf 15435874311) (lf 918820095555379332) (lf 918820095555379332)) (lf 828759099802157192) (lf 15503909063) (lf 2007251)) (node (node (lf 87421443301523) (lf 126455380754476) (lf 87421443301523) (lf 87421443301523)) (lf 35737416572945) (lf 14698569875) (lf 9445872513900345131196)) (node (node (lf 6936696433977169445004) (lf 15034081376) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 105565532897448) (lf 140202699579551) (lf 3326235))) (node (node (node (lf 1409359877) (lf 3211631) (lf 1409359877) (lf 1409359877)) (lf 95119098552453) (lf 140200551833775) (lf 130307900350637)) (node (node (lf 927837191354318982) (lf 13892780056) (lf 927837191354318982) (lf 927837191354318982)) (lf 837765199746654370) (lf 12175328519692063703106) (lf 2023543)) (node (node (lf 48929945346057) (lf 102266795671606) (lf 48929945346057) (lf 48929945346057)) (lf 11879653521) (lf 1108007568553951382) (lf 9445881521099197104318)) (node (node (lf 14966579355) (lf 138553498501216) (lf 14966579355) (lf 14966579355)) (lf 9224227823600260169882) (lf 1153045214564843680) (lf 3309867))) (node (node (node (lf 7231862348606289805445) (lf 3473789) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88859811084653856798556166) (lf 141300197744825) (lf 16040943847)) (node (node (lf 1204243) (lf 117658213859356) (lf 1204243) (lf 1204243)) (lf 130304812884133) (lf 1712333) (lf 16577650871)) (node (node (lf 828750302635262088) (lf 13893058618) (lf 828750302635262088) (lf 828750302635262088)) (lf 29140480991253) (lf 14967070931) (lf 3219847)) (node (lf 87046200935750735069642768) (lf 68723839311917) (lf 13134550210374361710628) (lf 3359035))) (node (node (node (lf 9731907717) (lf 1105972) (lf 9731907717) (lf 9731907717)) (lf 57727112241189) (lf 1728707) (lf 130857723101360)) (node (node (lf 86321931657363) (lf 123156577386536) (lf 86321931657363) (lf 86321931657363)) (lf 11879702695) (lf 1513254010252525584) (lf 16980598971)) (node (node (lf 981886983952621714) (lf 139650862661696) (lf 981886983952621714) (lf 981886983952621714)) (lf 101717107957927) (lf 1135030266031079580) (lf 3326221)) (node (lf 8264866511433774596240) (lf 1135011022429847708) (lf 1108016365720846534) (lf 3342663)))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (lf 55528894275619) (lf 106115691405471) (lf 9224444023324234498218)) (node (node (lf 647185) (lf 17046683655) (lf 647185) (lf 647185)) (lf 58827831877675) (lf 14027382921) (lf 2023635)) (node (node (lf 118208171548823) (lf 12482723892) (lf 118208171548823) (lf 118208171548823)) (lf 11879702701) (lf 1613973) (lf 14093884496544902398014)) (node (node (lf 4228128799) (lf 15436734566) (lf 4228128799) (lf 4228128799)) (lf 1531963) (lf 1843297) (lf 3490077))) (node (node (node (lf 2483200005) (lf 3342703) (lf 2483200005) (lf 2483200005)) (lf 774711505958748292) (lf 9371810785588483047582) (lf 15906676909)) (node (node (lf 3288473609) (lf 126454038577176) (lf 3288473609) (lf 3288473609)) (lf 26941055131685) (lf 1925325) (lf 974903)) (node (node (lf 10330573015638421454868) (lf 12214460470) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 3691421747) (lf 6510288983) (lf 141304359002337)) (node (node (lf 8191210140627843104918) (lf 139653278580836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738222026781) (lf 6913024035) (lf 3522861))) (node (node (node (lf 581639) (lf 3383707) (lf 581639) (lf 581639)) (lf 100617059377319) (lf 7121298999747529801888) (lf 16040911023)) (node (node (lf 10134659219) (lf 138548935098396) (lf 10134659219) (lf 10134659219)) (lf 8707655931444491223180) (lf 1941709) (lf 966744)) (node (node (lf 50031738724379) (lf 126456320278586) (lf 50031738724379) (lf 50031738724379)) (lf 1387137825643986964) (lf 16980386011) (lf 3285391)) (node (lf 106113677910169) (lf 68723570810909) (lf 1099008066820260004) (lf 3277119))) (node (node (node (lf 92919001391241) (lf 12483354682) (lf 92919001391241) (lf 92919001391241)) (lf 10920940892388331929636) (lf 1679557) (lf 1007735)) (node (node (lf 10537345173) (lf 139649252048936) (lf 10537345173) (lf 10537345173)) (lf 16040452267) (lf 14027432081) (lf 16846250171)) (node (node (lf 10477894764999764770828) (lf 15033172035) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 105015642742935) (lf 69825498701855) (lf 3260687)) (node (lf 2885984291) (lf 35738356244527) (lf 1108016365720617126) (lf 3342667)))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (lf 55528894308389) (lf 140200686117047) (lf 68726792429645)) (node (node (lf 1302673) (lf 94568200896536) (lf 1302673) (lf 1302673)) (lf 129204361732267) (lf 13960265864) (lf 2056371)) (node (node (lf 118209782145171) (lf 647220) (lf 118209782145171) (lf 118209782145171)) (lf 106114751766697) (lf 52232775720983) (lf 141304358887615)) (node (node (lf 6375596055) (lf 17047347326) (lf 6375596055) (lf 6375596055)) (lf 94905178115550791936065562) (lf 1585320401457315872) (lf 3359011))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (lf 1026915284316102788) (lf 11806208975238779502624) (lf 139104127590605)) (node (node (lf 5436219409) (lf 94568469331996) (lf 5436219409) (lf 5436219409)) (lf 90671650296583557193433100) (lf 1925315) (lf 7986798679)) (node (node (lf 84122774184073) (lf 125356540198966) (lf 84122774184073) (lf 84122774184073)) (lf 3959873587) (lf 1794139) (lf 141304358772929)) (node (lf 53330676293663) (lf 68723570860085) (lf 15772475619) (lf 3424565))) (node (node (node (lf 1630343) (lf 10200743943) (lf 1630343) (lf 1630343)) (lf 127005338427555) (lf 9445602264933327044768) (lf 140203773485231)) (node (node (lf 7748434236364146507923) (lf 100066832859176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288719403) (lf 647239) (lf 8523849851)) (node (node (lf 87421711769747) (lf 13087801408) (lf 87421711769747) (lf 87421711769747)) (lf 30239992635415) (lf 2072801) (lf 3416479)) (node (lf 106113677893785) (lf 139101174472891) (lf 1099008066820014244) (lf 3440961))) (node (node (node (lf 6198790635083801870468) (lf 1105999) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 101716705222823) (lf 1613957) (lf 1007699)) (node (node (lf 1237015) (lf 105564659515436) (lf 1237015) (lf 1237015)) (lf 8781505959783715651750) (lf 15101206673) (lf 1711436586065690684)) (node (node (lf 88521223397525) (lf 15435874371) (lf 88521223397525) (lf 88521223397525)) (lf 9076653869361651925142) (lf 105785658223678075989245982) (lf 3211543)) (node (lf 11476967587) (lf 35738356211743) (lf 7047274537) (lf 3342675)))) (node (node (node (node (lf 1597603) (lf 3539301) (lf 1597603) (lf 1597603)) (lf 88255274378863047984037892) (lf 105015911309471) (lf 15906726117)) (node (node (lf 1433735) (lf 105563317338136) (lf 1433735) (lf 1433735)) (lf 102816082649251) (lf 876621) (lf 9224480056518695862450)) (node (node (lf 7896026205551422750854) (lf 15301640244) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12953460909) (lf 103367511432038939215052822) (lf 140203773386943)) (node (node (lf 12819112095) (lf 138552827412566) (lf 12819112095) (lf 12819112095)) (lf 9224227824150620029098) (lf 15101321425) (lf 3260711))) (node (node (node (lf 13221601413) (lf 3375485) (lf 13221601413) (lf 13221601413)) (lf 56628540153895) (lf 1441187619047604256) (lf 1957999)) (node (node (lf 11879587985) (lf 105563585773596) (lf 11879587985) (lf 11879587985)) (lf 103915460059301) (lf 7315497029) (lf 17114783959)) (node (node (lf 720660063086346376) (lf 105565599039546) (lf 720660063086346376) (lf 720660063086346376)) (lf 12282388643) (lf 1827035) (lf 1157564759124213952)) (node (lf 53330676293661) (lf 35738221977645) (lf 59930430972003) (lf 3359031))) (node (node (node (lf 22541666164741) (lf 11275395112) (lf 22541666164741) (lf 22541666164741)) (lf 8486285992611741450374) (lf 680003) (lf 16040960177)) (node (node (lf 29139004497941) (lf 13087604776) (lf 29139004497941) (lf 29139004497941)) (lf 7449468971) (lf 1695943) (lf 8523833403)) (node (node (lf 120409073885339) (lf 123158187999296) (lf 120409073885339) (lf 120409073885339)) (lf 11437512784544503578662) (lf 2072781) (lf 3514795)) (node (lf 106113677861009) (lf 106115557073053) (lf 108203214755541699262988326) (lf 3178821))) (node (node (node (lf 9887797121270329483268) (lf 15033171975) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 828759099802173604) (lf 15369543813) (lf 13651140118577370775602)) (node (node (lf 47832447049751) (lf 13892943916) (lf 47832447049751) (lf 47832447049751)) (lf 35737416622121) (lf 1794259) (lf 17249050861)) (node (node (lf 10537361549) (lf 17047249022) (lf 10537361549) (lf 10537361549)) (lf 106115288719529) (lf 123710025162911) (lf 3490073)) (node (lf 12013854883) (lf 34638576148527) (lf 7315742763) (lf 3227993))))) (node (node (node (node (node (lf 155653) (lf 3277151) (lf 155653) (lf 155653)) (lf 1351717) (lf 96114251522628260181950494) (lf 16040943843)) (node (node (lf 918828892453732493) (lf 15436144742) (lf 918828892453732493) (lf 918828892453732493)) (lf 1400875) (lf 8486466157489704943750) (lf 2007219)) (node (node (lf 100615582834835) (lf 138550008840236) (lf 100615582834835) (lf 100615582834835)) (lf 11215841098488869093392) (lf 1728709) (lf 2089087)) (node (node (lf 1302559) (lf 15301640271) (lf 1302559) (lf 1302559)) (lf 105565532897432) (lf 8265145767599913156766) (lf 3391773))) (node (node (node (lf 2483101701) (lf 3244399) (lf 2483101701) (lf 2483101701)) (lf 125905692598437) (lf 140200551833759) (lf 139104127639725)) (node (node (lf 1187857) (lf 117657945423896) (lf 1187857) (lf 1187857)) (lf 1053937981860438178) (lf 1695949) (lf 1040503)) (node (node (lf 48930482233365) (lf 105565330604086) (lf 48930482233365) (lf 48930482233365)) (lf 12953460881) (lf 1108003719927611542) (lf 9445881518900173848766)) (node (node (lf 12819095703) (lf 139653010145376) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 1859683) (lf 3391789))) (node (node (node (lf 73735) (lf 3506557) (lf 73735) (lf 73735)) (lf 96218610196643) (lf 141300197744801) (lf 17114718443)) (node (node (lf 1543675923) (lf 123155772080156) (lf 1543675923) (lf 1543675923)) (lf 130303739076749) (lf 15906513101) (lf 7986815065)) (node (node (lf 1269787) (lf 117660227125306) (lf 1269787) (lf 1269787)) (lf 11363464594523139899412) (lf 16846151899) (lf 3227907)) (node (lf 87046201075363972919787536) (lf 68723839311901) (lf 13134568224772871192612) (lf 3391803))) (node (node (node (lf 92919001325701) (lf 12214255623) (lf 92919001325701) (lf 92919001325701)) (lf 57727649128487) (lf 1859779) (lf 1153052362329948336)) (node (node (lf 10268876947) (lf 125355600674856) (lf 10268876947) (lf 10268876947)) (lf 12819243183) (lf 1712333) (lf 17114816747)) (node (node (lf 1286173) (lf 1597519) (lf 1286173) (lf 1286173)) (lf 101717107859607) (lf 1826911) (lf 3162383)) (node (lf 8265006124671624773776) (lf 1135012671898615964) (lf 1108016365720846502) (lf 3162443)))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (lf 29140078370853) (lf 140200686117051) (lf 1941613)) (node (node (lf 647199) (lf 17046757502) (lf 647199) (lf 647199)) (lf 10994736874783114616866) (lf 13960265924) (lf 2023603)) (node (node (lf 118209782161559) (lf 12885426228) (lf 118209782161559) (lf 118209782161559)) (lf 106114751783081) (lf 16443285653) (lf 14093884496544365527102)) (node (node (lf 6375612447) (lf 16912449615) (lf 6375612447) (lf 6375612447)) (lf 33539064422427) (lf 53332690018385) (lf 3522845))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (lf 1026915284316102818) (lf 1581121) (lf 16980484301)) (node (node (lf 5435957257) (lf 138548666662936) (lf 5435957257) (lf 5435957257)) (lf 59926403964965) (lf 1794255) (lf 8523800679)) (node (node (lf 10330573015638421454856) (lf 13893025846) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 3959857203) (lf 5973401625) (lf 141304359002305)) (node (node (lf 1318945) (lf 138553901154406) (lf 1318945) (lf 1318945)) (lf 68723839311931) (lf 15504023779) (lf 3178801))) (node (node (node (lf 1122439) (lf 3408255) (lf 1122439) (lf 1122439)) (lf 127005338443943) (lf 9445602264933595545776) (lf 17114718383)) (node (node (lf 10403094675) (lf 139648446742556) (lf 10403094675) (lf 10403094675)) (lf 8707709976289488486540) (lf 1679501) (lf 7919698008)) (node (node (lf 10404224882845128286226) (lf 138550948364346) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363464594523139899412) (lf 2072795) (lf 3293443)) (node (lf 123705863954585) (lf 68723570745373) (lf 1062975421309026468) (lf 3350935))) (node (node (node (lf 10268844169) (lf 12885426183) (lf 10268844169) (lf 10268844169)) (lf 10920940888539839889416) (lf 15369609413) (lf 974947)) (node (node (lf 10268876933) (lf 11543150636) (lf 10268876933) (lf 10268876933)) (lf 12819226791) (lf 1843409) (lf 16846119099)) (node (node (lf 10478020867438799962132) (lf 15033983072) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 135802505322647) (lf 69825364451415) (lf 3293455)) (node (lf 2886000675) (lf 35738356244511) (lf 9076870067985174806694) (lf 3539277)))) (node (node (node (node (lf 1335431) (lf 3391845) (lf 1335431) (lf 1335431)) (lf 29140078338053) (lf 140200686117039) (lf 68726792429613)) (node (node (lf 1433745) (lf 10200973336) (lf 1433745) (lf 1433745)) (lf 102815948431523) (lf 13960249480) (lf 1859795)) (node (node (lf 118209782210711) (lf 1695796) (lf 118209782210711) (lf 118209782210711)) (lf 97318390276241) (lf 47834326425623) (lf 141304358756543)) (node (node (lf 6375858207) (lf 123159664394326) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 1585320401457250336) (lf 3178789))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (lf 1368103) (lf 1441187619047702576) (lf 139104127590573)) (node (node (lf 14026940557) (lf 10469408796) (lf 14026940557) (lf 14026940557)) (lf 90673421238059478307651620) (lf 1925339) (lf 7986798647)) (node (node (lf 101715094462613) (lf 126456051843126) (lf 101715094462613) (lf 101715094462613)) (lf 3691405331) (lf 6376087635) (lf 17249050849)) (node (lf 35736342732825) (lf 33539064438813) (lf 15504007331) (lf 3473717))) (node (node (node (lf 1122313) (lf 10201653272) (lf 1122313) (lf 1122313)) (lf 127005875298467) (lf 9445602263833815416992) (lf 140203773452463)) (node (node (lf 1220629) (lf 102265856147496) (lf 1220629) (lf 1220629)) (lf 3288719399) (lf 778319) (lf 8389615723)) (node (node (lf 102815008792731) (lf 12885549120) (lf 102815008792731) (lf 102815008792731)) (lf 34638307581975) (lf 1843357) (lf 3449251)) (node (lf 123705863938201) (lf 103916399599773) (lf 1892455) (lf 3506497))) (node (node (node (lf 24740957921293) (lf 1695879) (lf 24740957921293) (lf 24740957921293)) (lf 97318121824393) (lf 15369543813) (lf 1007667)) (node (node (lf 30238247673875) (lf 11543273516) (lf 30238247673875) (lf 30238247673875)) (lf 1450033) (lf 5839151123) (lf 208915598884924)) (node (node (lf 88521223397517) (lf 15436636262) (lf 88521223397517) (lf 88521223397517)) (lf 9076626847213796245654) (lf 123710025195735) (lf 3227927)) (node (lf 12013838499) (lf 69823350956087) (lf 7047258153) (lf 3359063)))) (node (node (node (node (lf 873787397950718084) (lf 3359079) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552483) (lf 140200551866551) (lf 16980484331)) (node (node (lf 1433759) (lf 10201096216) (lf 1433759) (lf 1433759)) (lf 129204361715875) (lf 745551) (lf 16980549861)) (node (node (lf 1253401) (lf 15435874356) (lf 1253401) (lf 1253401)) (lf 11879686289) (lf 122609976533143) (lf 9445881521099734106334)) (node (node (lf 14966595743) (lf 139652339056726) (lf 14966595743) (lf 14966595743)) (lf 9224227824150620029082) (lf 15101321377) (lf 3326247))) (node (node (node (lf 11074183301) (lf 3391869) (lf 11074183301) (lf 11074183301)) (lf 56628540137507) (lf 1441187618913386528) (lf 69826438291503)) (node (node (lf 14027071633) (lf 13087506460) (lf 14027071633) (lf 14027071633)) (lf 130303739125925) (lf 7315496973) (lf 17114783927)) (node (node (lf 828750302635278484) (lf 12482797626) (lf 828750302635278484) (lf 828750302635278484)) (lf 12282388627) (lf 1794259) (lf 3162371)) (node (lf 35736342700049) (lf 35738221977629) (lf 57731139264549) (lf 3408183))) (node (node (node (lf 22541666230281) (lf 11543085063) (lf 22541666230281) (lf 22541666230281)) (lf 8486322024707295297670) (lf 811075) (lf 17248936145)) (node (node (lf 29138736029701) (lf 11274936360) (lf 29138736029701) (lf 29138736029701)) (lf 7449468967) (lf 1827023) (lf 17114833147)) (node (node (lf 102815008776339) (lf 125357211287616) (lf 102815008776339) (lf 102815008776339)) (lf 11437512784544503578646) (lf 1679517) (lf 3547567)) (node (lf 123705863905425) (lf 139101174472877) (lf 108203214782563297027211302) (lf 3342661))) (node (node (node (lf 95118293082253) (lf 15033491552) (lf 95118293082253) (lf 95118293082253)) (lf 792726454291169416) (lf 1630279) (lf 2023669)) (node (node (lf 84022336846697872777953286) (lf 117659287601196) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737416605737) (lf 1728659) (lf 17249050813)) (node (node (lf 10805813389) (lf 14362001487) (lf 10805813389) (lf 10805813389)) (lf 106115288719513) (lf 140202833862815) (lf 3522841)) (node (lf 15235080355) (lf 34638576148511) (lf 7449960491) (lf 3342681))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 286725) (lf 286725)) (lf 29139809902627) (lf 106115691405495) (lf 16040943787)) (node (node (lf 253969) (lf 16912449543) (lf 253969) (lf 253969)) (lf 32438747504683) (lf 14027382981) (lf 2056439)) (node (node (lf 118207768879251) (lf 139649520484396) (lf 118207768879251) (lf 118207768879251)) (lf 97318524526761) (lf 1728661) (lf 14093884496544902529118)) (node (node (lf 2214846491) (lf 15302516836) (lf 2214846491) (lf 2214846491)) (lf 101717040758936) (lf 9371954918371161129118) (lf 3440925))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (lf 125905424130181) (lf 7084410014100092207262) (lf 16980484325)) (node (node (lf 3288473613) (lf 123155503644696) (lf 3288473613) (lf 3288473613)) (lf 1053944579064422562) (lf 1679555) (lf 974951)) (node (node (lf 48929945329673) (lf 12214362166) (lf 48929945329673) (lf 48929945329673)) (lf 7084346957107568115856) (lf 1108007568553853078) (lf 9408965512754617893054)) (node (node (lf 14966579351) (lf 126459138850916) (lf 14966579351) (lf 14966579351)) (lf 35738222026805) (lf 6913040483) (lf 3440941))) (node (node (node (lf 188423) (lf 3539325) (lf 188423) (lf 188423)) (lf 100616656707747) (lf 106115557171377) (lf 16040943791)) (node (node (lf 1812111379) (lf 125354795368476) (lf 1812111379) (lf 1812111379)) (lf 6936768500368374268044) (lf 1679557) (lf 7919698008)) (node (node (lf 32437673631771) (lf 123157785346106) (lf 32437673631771) (lf 32437673631771)) (lf 1387141674136125476) (lf 14967070875) (lf 3252619)) (node (lf 88521357631641) (lf 33538661785629) (lf 130307497435301) (lf 3440955))) (node (node (node (lf 10268778629) (lf 12214919222) (lf 10268778629) (lf 10268778629)) (lf 57727649128485) (lf 1613893) (lf 140753461969072)) (node (node (lf 10537312403) (lf 126455112319016) (lf 10537312403) (lf 10537312403)) (lf 11745452199) (lf 14027432081) (lf 17114816731)) (node (node (lf 15944730714125) (lf 14362001475) (lf 15944730714125) (lf 15944730714125)) (lf 105015642841255) (lf 69825498701915) (lf 3211535)) (node (lf 1335331) (lf 1564735) (lf 1071983720075411622) (lf 3195211)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (lf 55528357437477) (lf 106115691372719) (lf 68726792478821)) (node (node (lf 647215) (lf 85772107743256) (lf 647215) (lf 647215)) (lf 10994736881380318601250) (lf 114362498449544) (lf 2056419)) (node (node (lf 100615985488019) (lf 548916) (lf 100615985488019) (lf 100615985488019)) (lf 11879702697) (lf 134154513055892) (lf 14093884494345342271550)) (node (node (lf 2080595991) (lf 16913129596) (lf 2080595991) (lf 2080595991)) (lf 94905178124558541550665770) (lf 53332690018337) (lf 3178785))) (node (node (node (lf 4630814725) (lf 3359091) (lf 4630814725) (lf 4630814725)) (lf 1026913085091496068) (lf 35738356260913) (lf 16980484269)) (node (node (lf 3288604689) (lf 139648178307096) (lf 3288604689) (lf 3288604689)) (lf 26941055082509) (lf 1925327) (lf 8523800663)) (node (node (lf 10330573015638421438472) (lf 117659958689846) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 3557187619) (lf 6510288921) (lf 17249067233)) (node (node (lf 35736342749213) (lf 139653412798566) (lf 35736342749213) (lf 35736342749213)) (lf 33539064504365) (lf 15772459235) (lf 3375413))) (node (node (node (lf 1237127) (lf 3441023) (lf 1237127) (lf 1237127)) (lf 127005875314855) (lf 9445602264933595545760) (lf 140203773485287)) (node (node (lf 12013707411) (lf 94569274638376) (lf 12013707411) (lf 12013707411)) (lf 8707709974640019669132) (lf 15906480269) (lf 852056)) (node (node (lf 10404368998033204142098) (lf 139650460008506) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1387141674136010772) (lf 1794205) (lf 3326211)) (node (lf 123708011454623) (lf 106115557187757) (lf 1099004218327990436) (lf 3375425))) (node (node (node (lf 11342585993) (lf 12886007872) (lf 11342585993) (lf 11342585993)) (lf 10920940892388331913224) (lf 13758931077) (lf 974899)) (node (node (lf 10537312389) (lf 100067101294636) (lf 10537312389) (lf 10537312389)) (lf 16040452263) (lf 15101206673) (lf 2072701)) (node (node (lf 10478020867438799962124) (lf 15301640259) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 7010591510958326464662) (lf 69825364418591) (lf 3326223)) (node (lf 87650737709102135901454371) (lf 69823350956091) (lf 7047274597) (lf 3178833)))) (node (node (node (node (lf 1335443) (lf 3424613) (lf 1335443) (lf 1335443)) (lf 55528894341157) (lf 140200686117023) (lf 68726792233005)) (node (node (lf 1695889) (lf 100065759117336) (lf 1695889) (lf 1695889)) (lf 129204227498147) (lf 647245) (lf 1859763)) (node (node (lf 6715326495144419672198) (lf 14362001460) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11879686313) (lf 103367511432038939215151174) (lf 140204578824415)) (node (node (lf 10805829787) (lf 125358687682646) (lf 10805829787) (lf 10805829787)) (lf 138001528610971) (lf 12986944728738332016672) (lf 3211559))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (lf 30239321546787) (lf 1441187619047702560) (lf 130307497500845)) (node (node (lf 10805715081) (lf 100066027552796) (lf 10805715081) (lf 10805715081)) (lf 90673421238059478307602444) (lf 1053962173398220994) (lf 7986667575)) (node (node (lf 101715631349911) (lf 138550679928886) (lf 101715631349911) (lf 101715631349911)) (lf 3959840803) (lf 6376087579) (lf 17249050817)) (node (lf 53328528777241) (lf 68723570860077) (lf 15772442787) (lf 3506485))) (node (node (node (lf 13745036271621) (lf 10470088732) (lf 13745036271621) (lf 13745036271621)) (lf 127005875364007) (lf 565315) (lf 9372022478413690945710)) (node (node (lf 29138736029715) (lf 105564391079976) (lf 29138736029715) (lf 29138736029715)) (lf 4228259887) (lf 909391) (lf 8389615707)) (node (node (lf 102814874558611) (lf 13893107776) (lf 102814874558611) (lf 102814874558611)) (lf 65424633159703) (lf 16980385997) (lf 3482023)) (node (lf 106113677893777) (lf 139100906021037) (lf 61029942616103) (lf 3522881))) (node (node (node (lf 24740957888517) (lf 14362001415) (lf 24740957888517) (lf 24740957888517)) (lf 101716168335497) (lf 15369609413) (lf 811059)) (node (node (lf 30238650343447) (lf 13087637548) (lf 30238650343447) (lf 30238650343447)) (lf 26941189365801) (lf 12470404365078690807826) (lf 1711436586065690684)) (node (node (lf 10805813403) (lf 16912449603) (lf 10805813403) (lf 10805813403)) (lf 9076653869361651826838) (lf 140202833862875) (lf 3277079)) (node (lf 15235063971) (lf 69823350956079) (lf 1621353597059760168) (lf 3178841)))) (node (node (node (node (lf 1089541) (lf 3178857) (lf 1089541) (lf 1089541)) (lf 125905424130211) (lf 140200551866543) (lf 15906726061)) (node (node (lf 1695903) (lf 13087473688) (lf 1695903) (lf 1695903)) (lf 129205167055019) (lf 876623) (lf 2072821)) (node (node (lf 48929945346069) (lf 16912449588) (lf 48929945346069) (lf 48929945346069)) (lf 106114751733905) (lf 1108007568553951430) (lf 9445881521099734106302)) (node (node (lf 10671579287) (lf 125359358771296) (lf 10671579287) (lf 10671579287)) (lf 9224227824150619963546) (lf 17248821457) (lf 3457321))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (lf 56628540203047) (lf 106115691421857) (lf 13503516619794991923246)) (node (node (lf 14027202705) (lf 10469629980) (lf 14027202705) (lf 14027202705)) (lf 103915460059277) (lf 12249124497688531337228) (lf 16577781975)) (node (node (lf 828746454143238280) (lf 13087752250) (lf 828746454143238280) (lf 828746454143238280)) (lf 12550824099) (lf 2056411) (lf 3187075)) (node (lf 53330676293657) (lf 68723839311925) (lf 59930430971941) (lf 3424567))) (node (node (node (lf 9739988966106397196292) (lf 11543830572) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1384489) (lf 1614019) (lf 140753462198480)) (node (node (lf 29139004465157) (lf 13892911144) (lf 29139004465157) (lf 29139004465157)) (lf 7449600047) (lf 1958095) (lf 16980599019)) (node (node (lf 120409073868947) (lf 126456722931776) (lf 120409073868947) (lf 120409073868947)) (lf 11437512780695877238806) (lf 2072733) (lf 3383707)) (node (lf 123708011454617) (lf 139101174472861) (lf 131407143297191) (lf 3211591))) (node (node (node (lf 95118293049477) (lf 15301640199) (lf 95118293049477) (lf 95118293049477)) (lf 828755251310133384) (lf 12027664488512300269574) (lf 2056437)) (node (node (lf 84023517438318590189256710) (lf 123156845821996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 26941055115281) (lf 14698602707) (lf 139104664527037)) (node (node (lf 12684894365) (lf 14362992726) (lf 12684894365) (lf 12684894365)) (lf 101717107875993) (lf 140202699612375) (lf 3195163)) (node (lf 12013887651) (lf 69823216705591) (lf 16040960235) (lf 3359067))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342687) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29140078338083) (lf 106115691405487) (lf 15772442795)) (node (node (lf 385041) (lf 16912539772) (lf 385041) (lf 385041)) (lf 32438613270563) (lf 13356277897) (lf 2023651)) (node (node (lf 100615985504407) (lf 12214255668) (lf 100615985504407) (lf 100615985504407)) (lf 106114751783085) (lf 2007237) (lf 14093884496544902529086)) (node (node (lf 2214846487) (lf 15435874383) (lf 2214846487) (lf 2214846487)) (lf 105565532782744) (lf 9371950412022486253726) (lf 3473693))) (node (node (node (lf 2483134469) (lf 3309935) (lf 2483134469) (lf 2483134469)) (lf 125905692565637) (lf 9371810785588751483038) (lf 15906676941)) (node (node (lf 2214731785) (lf 125354526933016) (lf 2214731785) (lf 2214731785)) (lf 1417261) (lf 1794253) (lf 974935)) (node (node (lf 10330320810210796666888) (lf 13087719478) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1466419) (lf 9076798001593970114710) (lf 17249067261)) (node (node (lf 14966841503) (lf 138553766936676) (lf 14966841503) (lf 14966841503)) (lf 35738222026797) (lf 7181475939) (lf 3457325))) (node (node (node (lf 319495) (lf 3359103) (lf 319495) (lf 319495)) (lf 127004935774371) (lf 106115557105825) (lf 17114718439)) (node (node (lf 1812127763) (lf 126454307012636) (lf 1812127763) (lf 1812127763)) (lf 8707709976289488486564) (lf 13758931085) (lf 966760)) (node (node (lf 32437539397651) (lf 125356808634426) (lf 32437539397651) (lf 32437539397651)) (lf 1387141674136125460) (lf 1843419) (lf 3260675)) (node (lf 106113677910173) (lf 68723570810925) (lf 1099008066820260036) (lf 3522875))) (node (node (node (lf 11342520453) (lf 12482723847) (lf 11342520453) (lf 11342520453)) (lf 10920688686960707141640) (lf 1459208065340948484) (lf 140753327751344)) (node (node (lf 86321931657349) (lf 138549740404776) (lf 86321931657349) (lf 86321931657349)) (lf 12819226795) (lf 15101206733) (lf 17114816699)) (node (node (lf 85835946946058649289785356) (lf 14362894422) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 100617327796375) (lf 69825498701911) (lf 3244303)) (node (lf 2617548835) (lf 35738356244535) (lf 1108012517094375590) (lf 3244363)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (lf 29139809902597) (lf 106115691372703) (lf 68726792478765)) (node (node (lf 9961593105864873607174) (lf 92369177608216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102816082665643) (lf 13289160840) (lf 2056403)) (node (node (lf 118208171532435) (lf 1597492) (lf 118208171532435) (lf 118208171532435)) (lf 12953460911) (lf 1761367) (lf 141304358985951)) (node (node (lf 4228112407) (lf 17046683727) (lf 4228112407) (lf 4228112407)) (lf 94905178124558541550665754) (lf 1585320401457315920) (lf 3277089))) (node (node (node (lf 78582687194285503361908741) (lf 3424627) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1026915284114751620) (lf 35738356162593) (lf 15906480301)) (node (node (lf 5436088337) (lf 92369446043676) (lf 5436088337) (lf 5436088337)) (lf 59926672416805) (lf 1794243) (lf 8523800631)) (node (node (lf 88520954929301) (lf 123157516910646) (lf 88520954929301) (lf 88520954929301)) (lf 3557187603) (lf 1549291054346977304) (lf 17249067201)) (node (node (lf 35736342749209) (lf 139654889193596) (lf 35736342749209) (lf 35736342749209)) (lf 33539064504349) (lf 15369789603) (lf 3391797))) (node (node (node (lf 1368199) (lf 3539327) (lf 1368199) (lf 1368199)) (lf 100617059360931) (lf 9445602264933595480224) (lf 131407411994799)) (node (node (lf 10403111059) (lf 11274715176) (lf 10403111059) (lf 10403111059)) (lf 8707709976289488437388) (lf 663631) (lf 2056315)) (node (node (lf 10404369013426501148690) (lf 12885450816) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1499191) (lf 1843405) (lf 3350935)) (node (lf 88521223381137) (lf 106115557187741) (lf 9003074083391570215076) (lf 3408193))) (node (node (node (lf 11342651529) (lf 1597575) (lf 11342651529) (lf 11342651529)) (lf 101716168335525) (lf 1876165) (lf 1007715)) (node (node (lf 702645114753925252) (lf 102266124582956) (lf 702645114753925252) (lf 702645114753925252)) (lf 16040583343) (lf 1712273) (lf 208915598884972)) (node (node (lf 10478020867438799912972) (lf 15302418532) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 9076653869361651925158) (lf 105784551419033653416149022) (lf 3178773)) (node (lf 11208532131) (lf 35738356211759) (lf 57731273498665) (lf 3195219)))) (node (node (node (node (lf 1597587) (lf 3457381) (lf 1597587) (lf 1597587)) (lf 55528894275589) (lf 105015911309487) (lf 13429788191944845590604)) (node (node (lf 1302663) (lf 102264782405656) (lf 1302663) (lf 1302663)) (lf 129205167038635) (lf 745549) (lf 1728691)) (node (node (lf 7895918115861830975622) (lf 15033172020) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106114751766673) (lf 103367511432038939215151126) (lf 140204578693311)) (node (node (lf 10805829783) (lf 126458199326806) (lf 10805829783) (lf 10805829783)) (lf 7010609527555859234970) (lf 1585320401054597152) (lf 3227943))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (lf 30239724216359) (lf 11806208975238779502624) (lf 9298226494919463764140)) (node (node (lf 14026940553) (lf 102265050841116) (lf 14026940553) (lf 14026940553)) (lf 103915728511147) (lf 1679437) (lf 17114783975)) (node (node (lf 6789122479188201341064) (lf 139650191573046) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550856883) (lf 12765696389844703002650) (lf 17248821441)) (node (lf 35736342732817) (lf 68723570860061) (lf 1876069) (lf 3522869))) (node (node (node (lf 22541129293829) (lf 11274616839) (lf 22541129293829) (lf 22541129293829)) (lf 6715398561535624495238) (lf 581699) (lf 17248936173)) (node (node (lf 29139004465171) (lf 11274838056) (lf 29139004465171) (lf 29139004465171)) (lf 7449485359) (lf 1712335) (lf 8389615675)) (node (node (lf 120407060603027) (lf 117660629778496) (lf 120407060603027) (lf 120407060603027)) (lf 11437260579116744491030) (lf 15101173917) (lf 3490053)) (node (lf 123708011454621) (lf 139100906021021) (lf 108203214782563847118798918) (lf 3547567))) (node (node (node (lf 42334217805837) (lf 14362402902) (lf 42334217805837) (lf 42334217805837)) (lf 6789194545579406164104) (lf 13758931077) (lf 679987)) (node (node (lf 47832447000599) (lf 11543371820) (lf 47832447000599) (lf 47832447000599)) (lf 35737416622125) (lf 1761491) (lf 208915598770236)) (node (node (lf 10537361557) (lf 16913031292) (lf 10537361557) (lf 10537361557)) (lf 9076653868811560468630) (lf 140202833862871) (lf 3408153)) (node (lf 11476983971) (lf 69823350956063) (lf 1925227) (lf 3211609)))) (node (node (node (node (lf 872488965) (lf 3178861) (lf 872488965) (lf 872488965)) (lf 125905692565667) (lf 140200551866527) (lf 139104127639781)) (node (node (lf 1695919) (lf 10201194520) (lf 1695919) (lf 1695919)) (lf 129205167022243) (lf 876635) (lf 2007269)) (node (node (lf 48930482233367) (lf 17046683700) (lf 48930482233367) (lf 48930482233367)) (lf 12953460905) (lf 999917328870719638) (lf 9445881521099733975230)) (node (node (lf 12819095707) (lf 126458870415456) (lf 12819095707) (lf 12819095707)) (lf 9224218816401005428890) (lf 17248821409) (lf 3195179))) (node (node (node (lf 13221798021) (lf 3441021) (lf 13221798021) (lf 13221798021)) (lf 88858040197222780681601030) (lf 141300197744829) (lf 13503584176538449985582)) (node (node (lf 7674638256168252833928) (lf 13892812828) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103915460010125) (lf 14027432133) (lf 16577781943)) (node (node (lf 828750302635278472) (lf 12482895930) (lf 828750302635278472) (lf 828750302635278472)) (lf 12550824083) (lf 1794203) (lf 3195139)) (node (lf 53330676293649) (lf 35738221912093) (lf 13134568226422340206628) (lf 3522871))) (node (node (node (lf 84122371432581) (lf 425991) (lf 84122371432581) (lf 84122371432581)) (lf 26940786663461) (lf 1630403) (lf 140753462198448)) (node (node (lf 10182728842672787832836) (lf 117659019165736) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11879702699) (lf 1712209) (lf 16980599003)) (node (node (lf 981871590655615122) (lf 138551351017536) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437512784544503480342) (lf 16980222109) (lf 3227913)) (node (lf 123708011454609) (lf 864795044787617948) (lf 135805189808295) (lf 3227975))) (node (node (node (lf 112711552966797) (lf 15301927012) (lf 112711552966797) (lf 112711552966797)) (lf 828759099802173576) (lf 12027736546106338197510) (lf 2007267)) (node (node (lf 84023517546408279781031942) (lf 125355869110316) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35737416605713) (lf 14430134419) (lf 16980484285)) (node (node (lf 12684861589) (lf 15033172047) (lf 12684861589) (lf 12684861589)) (lf 106115288604825) (lf 140202699612319) (lf 3244315)) (node (lf 15235113123) (lf 69823216705583) (lf 16846266603) (lf 3211615))))))
set_option maxRecDepth 524288 in
private def p2469152 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd42170c90f10c20b8410e8a5885c32184489827d05020b84518438b88de04f453585cd01c6087400d4355814e008c010801f078a28a41a64351850209fc0f7822e847f02a4053805700aa021c0428023004208fc1a9835107160d543ca805700aa0214043823f06a202a405380230042007c21888cd119e0d243d887530f0a29d250fc69d143d29d64678a7511a929de2758509092529d646e88d914de239c539c3db0d3a1cd4538c62d0e02271e36e89c694df0f240b74a6d8c52171a535c69f0d2616bc521850c94a713ac39b86668863169c467435587160214043805500ae08fc1a883530466050c05480a70046008400f805308620d5452988930042008c05380a9010a021c02a8057047e0d4c1a88a53046603c400f8053003a2986487886111d60c5413d821b0036038c27d80d1067e24241d48a468f471204248479989d6199a3a4c6b90a410d56029801f0042008c02a8057014e02a41198085010e08fc1a98351071610c43d1889111320c4453088a700aa228444e8355114a13ac39b86650cce17f44f24355810a021c02a8057047e0d54002800300021b1c2f682410f321d243ba80fd149714a436447a380a6007c01080230146015402b80a701e2050c1198085010e08fc00e80a906a60d441c584310f460d243d887530f0a292c1bf88f110da254452a801b043629a6532827a94ab13ec07180d1067e295449c4a678902179a52dc9bd12b9292e13e827f149625444368a5b11e129561d7816e94970c44185885d11f228c605081c9027d28ae3b888370ef91e8e52a88928863169c51883bf08620ac43e7883d0f45169e1e2834305621ec441987a4871728ac525838b0b4d1e5652988ce8b4f015c02a80870b4e021411f835100460084012800500021e54467438b810e015c5158a4b010a015411f83510716015404380570b4e008c0108025000a00043ca88928717021c02b8a2b1496021402a823f06a20d4c119814301e202a405380230042007c029801d14ce294c487886111d60c5413d821b003613ec07180d1067e24241c58a4693c327844094a67810e015c2d38233004600840128053003a00140008a550f2b0d243d98755102e1e52532c315063e23c252aca4911d6242c18882770436243c4308a588f2b17042e185f905161e7c3a087950bda09022d3c005000216942d382410516293c3ca4a4b94560214043805500ae08fc1a8835301e202a405380230042007c029801d1496294c52a88d5119a238c447869f14ca0d243d887530f0a05bc46e88d90506050c1d1838b0792234c47386e1073a110450f4a6588de1a7c42c88d9027a038c00d85af14c7087c2e646338d3618cc3804a558042008c05380a9010a021c02a8057047e0d4c1a88a4b14a628ac119805314aa2244453889906222986111827a94ab008401180a701520214043805500ae08fc1a983511496294c515823301e2014c00e8a5494a70eec529834314bf26ec3e74a5594aa297652e8223043a23c447a885d00360dfc52b4a5d92b623fc43f896f06fe296e10d8a598036295e071813c94ab09ec13e837f062a23c2529c3bb086129463b88a4f906e1e7a525ca2b05060214043805500ae08fc1a98233028602a40538021003e014c46788931496293c5234a4b9492292c48588eb062209da527c3a307520f0c4848a4b12322474475869b0dc218cc1cf86950b9129364f087829497246411188ea94930dfc4854a2b80aa28ac1e283bf112608cc02b8053145d28ae042808700aa015c11f83530152029c010801f1456291e2188a378f9e1d4451b4a3f89d61242515c085010e015402b823f06a2029c0118021003e28ac51f4a458b4a17b42e04a4381c6006a520c4fb01a128fe02b823300aa014c5184a3d9066205251dc93d10d2006a51cc95b03ba267251bc78302dd28d618f865e946714443844a31912628be48588cf06fe0c7c13f4a2d863e1992515c3c5068628a63d88a278ea61e140b7423f800a000c00080fb047e1dd4412879890131c145088808944b06840af4a23811e12843b288370fc928864eb835a943f1c0431189c6943b17142864a1b93be10ea50cc7d3101b203c4064a178b22285641d883d1015284e27b85229413282442347bf8eb61efa508c849108d283e0ce80cf022928362b1870483e707cc505c33b0035213627b85208f7b213441987bc941321243e647b78eb61eda503c4f70a3928163d7883d0eed280e30586f09403212441c49ff83b60282416c82d0cf11db618f81c908a11d3e047874f0ed927f6105834493f701ec05f49f9878e27de10a834493eb056c00d49f383ee096a4f8c1cd03be02824f7c31f06fe09e24f6c6290b9127ae190806904fd27a64e1883e93cf0cac1a349e58a8e153c25a49e393be10d24f0c83d0f9d277e3e789dd907a20ea4edc6a50d8d276635289bc8a03140434c481b9092206a4ebc7cd13ab21243dc49d382de05ac03a8147028a2746003808f0e7e20dc3b249cf800e1d0e3a28742939b1ecc4e5c82b102d272619483468fab1d6c3ea49c78a96156425a49c5800e12843a188310fcd270e3a987b093831b5c37849bf89e20c84332474d800e1d3c3a649bd8bda1b1a4ddc83d0f5d26e604783030ec620d43d549b78dc61b9425a49b5849a09fa258c4b1003526ce294852d114526c64968529125d) (ReplayFast.packedGroup 6 0x2bbe57788b3117e215445d8a4707460ef41d283b9119222dc45886e115e32b2409f813d158e2aa60ca80cb0142006c182821b15512b1e1cd839f03322b1a577caeb10c207cc48783a912122b241d489090786247437083bf11d60e8c09f8913121e295c00d821b05260e7c266819515db0c140504aeb87760b860b382e106992b4e20d837090271d7442387088efb02841c5c249082e0db21a1c16706860b864e1878483e70e2c0b3414b80ae052c467805700aa052c44781f3115e0b8446a81d101e2014c2fcc0e902710b860a5805700aa0b84447428d85620ad42fc828c8a6b1b7436f84b48297204c02a889302961ebc3a8880b03e602ac05380850a6a2b4c45245358006000429a814d0efa1d043b880fb01fa2ba63548a4a8a6b14d42c94ad3902601540f9855311192b2e429889d148e10e41d183bd074a0f9445588970dc22b2a409c1f301e2014c4098ad3121622cc52481d1027d2b4e0f980f10146008c0128053003a052c3a2c7b30eaa205c3a2837d06fe254443688b912461aa407486c902722a840e9895b12b22914294895d12ae2a2e27b8a548e8b2b5c45d8855117e22e452b813f00360724050830b15c1052e0f98055010a008c010800300022a8c1a480fb06561dcc0a587450efd204e00e80a701522b4c1be82e1120e07cc459886101e2014c074813903a6245c354890f00aa0214011802515161d4440986c90a52245455084f712322954522891a95171aa400180010f9e10e436483e70a522a2c0a549e18d521b22170c9e10f5e1d443e781f3028603c405480a700aa028c04280230042014c0018001148e10e41d183b9077a0e941f2814b0efa1d043b880fb01fa1aa41f986c90a522a5453a82e101d204e40e281d3134221ec4d188fd128a028436d828f07390b8646188c9119622c439482e095a703c402981f30146007454a8a7515a6014c54a80f1027a07cc05480a7003a27843d787510f9e03a452b885500362b8418a88b1077210ea573c3b9074a23ba572ca1110712b8e209841501412b8613f81ef05012b7e202837095bb09141b94adb8492028256cc3bd11552b5e074813c93c307cc02a8085004600840018001069a0d241d2832913c2052a56ac3bd148d2b4e43088b3027a04fc07081c5003602841218ad1861a09fa567c3b9077a240a566c31504460a02565c39b15930cfc19e801a958f0b9c0504a4d843a09f21aac5770a4907ce00f80210046015c05381f3149a235446e88d9119e0d544668a7311ce0f241a687b10ea61e145374ac58b56171a526c05703e6293446747838d4a1a9c472848111bd0ae641e878283e7015415c81f311252b0e3058660958318942e44abf862a18b43334a61849a09f20f9ca4d03e51e6631683150f310ae60f982b9149b0eec05480a700460084523c34d146f2afc3d74a2b8c8e1c724f0ca2b01f50e2e526843a857321840f9814301e202a405380230042009400f8053003a28dc153890f07160df44838ac10572291c00d89e104e229841f283e707e6242448f8293067a2a9e37383a093c3278413d4a4781c613ec068833f12120ea41f38a4693c3091c0fc891b154e278452242b986fa241c48782a7043609bc00d8a6107ca0f9c1f98909123e0cfc37383a105720e6a560c90f15422462553c43b08720e8c1d483c307ca2424553891c94ab120435e852287170e2c48c8a990436295413e438b921e0e2a55fc7510f9e10ea55ec6d11577184c3784aa188de1a7c52c821d00362a4e07184fb0a1928de0f98a3711d529c618680a0946f0efc05480a70042007c51b843a94ab2a641228247120e246c513c6a91379205636b86f285c31b6c50f41f380aa0b8444c81f306f2225400f80210046029c4498aa30f621d4c3c28a55144e2a4c450889d14de22ac34e8a70847f1a7c23786290ba107ce02a82e111322954188801d00a6007c01280210046028c05380f1028608fc44988a110a6227413f82810446229c53480a115422254126840f102a0e8c1d7889703e62ae61b88ab78d0a0e6a550c6a906522a8c3d687b10eba1d4c3dc878506b20f94549844b144f0f6c5134a938e6a289e53788aa902b015405380230042009400f88a9148a289c40a4a6994f6092c44a8a931151295602a82e111260d54448482b90562102170c01d00a6007c01280210046029c078814305c22a84556837d1246292455187b30eaa205c3d887530f0a21b44a882a714aa006c10d8a6903f6091c4ae8a4512b62ad634f8ab388de1732558c21b060a090c13d4aaf848a0ce41b94aad90da0a9c54c821b155729941404aa9848609da553c6e107352a9635486c695470ca41a44aa185c203c4029801d15392a7e20886bb0e392a761bf8311050209fc10d804f15312a6e2f686c49533295c54bc01b152b117422f848e95270ca42d285ed06922a464e685c0951f1aa4546c32906b1133616282c7099a0202545ca2b01f92a2620480a0950f092453eca7d081a2a1634583749507091419c836c95030b8c53fc199014129f6206836c94f70c2c124827e87171a7c1c54a798eaa1eca53ac4d709b212423c5c75b0f15297641587a69453092c05042e181e2014c00e82e110ba23d451485b714ba296634f846f14d61732514c8f106fe29941a8479586160282170c0f10146014c00e83551492242c1708431863e)) (q (ReplayFast.packedGroup 6 0x237446c8aeb0e82235446986e107a21df2000c0250746008c02a816900421e2414c88ab1132224c000888d079e2b1c44b4001804a0e8c02a8169003e008401180a701521e2444c814b010e021400280030002059c3a087850f0e225c3a98755079a1ec43d3889115460a3452880fa804b00940118055015205a400e801f00421e2414c88ab1132214c44e814b112602ac19386830d2a2b2421c8897112a0ec455187ad0f621ecc3ae87530eaa1f043d2883f102e0ac444882b50c16184c453815788de171a055c05502d2224c00e8053003e009401080230146029c05480ab01e2052c3c48899053222ac539888d1142214c44e824306f222541948aa30f5a1ebc3d887b30eba1d443a987550f82202c3d2883f102e055c1e383b11122225c3cc875907360e5c37486eb051e12d405081c70352158c2ab85931149055e02a8169003a014c00f80250042008c05180a7015203c43c4814b11320a644558a73111a2284429889d0862224415a860b0c26229c34f846f0b8e1a4c2d785ad0036039406881570ab612d2218c8a110a6227415888970f321d641cd83970d1e0a4c00d80e501a10ac618886d7071e0f941fe88ad0562229c34f846f0446280c2e842b19142227452288a90c8e1adc39786650e3a197c26189b68487224c539888d04860f1c53488908487224c539888d1142214c534889108621a7c2378ac7112e1e6415887a50ea61ec45518895150e090c05042b1856a0ac430582830b8e1a341cc4ac786561b5c1a58ab18f621d4c556c83f0de529ce44982e187920b8214cc05502d2007c0108023014e1e2444c814b11260a641e883dd112e1d04446429980aa05a400e80a30f12224c44c8aad113a214c4508ab1111a0a6444b83ad14e6224214ccac905312ac64508853113a0ebc1e2889711222b243cc86e107320e6c4fac28f052627d2556c05502d2224c0118021003e029c0a582e10aba2232534c8a110a62274188828115c209fc111801b114e13ec0728a6901a2054405042998f321b841cc839b02aa054c00d829901412aa6240852693eb27d4050478980aa05a40a580a9014e028c0118021003e014c00e878911252a560aa8a4095131f942504a3189021af42f347899142214c44e8aeb111a291c1d183bd074a0ee4455889711221b843ac8788945f105c1cc4789913a214c56488a1073e0e6c565828f0f9e02843a884190f5e2a8c44a475982a6055455480a0899b1d643c443d78d760dc20b4c0f100a605a41eb84cd121617e60e885f8943f107420f80a0899b058c07880a3004600840128053003a2b5c1be837f099a248a505c62512b51e7e2bb86b90e3d10e619c8a0a87af05a400e80530042008c05180a7015203c421c8861121e1e7c48b80e9027a0df448386a90d9214a448a8aa109ee295448c89bd123505c61eb86e1027e04f40b88ac68f3f014c078879f02d110e656b837d148e0e8c1de83a5077228bc434885d110e21943708aa30f5e1d443e7887310de10e41f9888b0e4e287a517c3b9077a0e8c56b837d145e29d454480a1152a28c4564893511da1b84147839f02aa2aa6558801a9513054c0e2813901c22a2449a892711da1b84564801b15330a4c1cf4a8995461ebc3a88a950f9e2b2421c83e507e61d141cd4a3195461ebc3a88a950f9e2b2421c83e507e61d141cc839b0532055400d4a2f874a0ef42ae894a8f3f074c2fc47458dc21b9c4d74243866e054c20c8ab883e719b43644169829603c405480a70146008c010801f00a600740f98169048622ca266c7451545090e07880a3004600840128053003a22e41bf88bf10aa04fc3a281c91546028454388b482d30074029801f0042008c05180a7015203c40a581f304860df41bf8a4912462a8c3d887530f0a05a2121c01d00a6007c01080230146029c05480f1029607cc02b84cd04851df6564813f027a072456380a10196101c00d82990731090e4858861122604fc0e480a110c2243c52b801b048628ba266c01d00a6007c01080230146029c05480f1029607cc266804f10da1df41e2885d062209fa3bec74110d2013c0b387850ea61ec4551834b10ca0c9c202836c8e830cac1d78342899b0074029801f0042008c05180a7015203c40a581f3099a0e8c1d783c9078a1d0453a877d027d1e662038a888efb1df4478890303920284203830b0e6a112a3beca95027a2b245788aa90dc2257c0e480a1051e101c1cb4741928224e44778a3115622a62266c01d00a6007c01080230146029c05480f1029607cc02a8087010a0014001800102ce1e143c387530eaa1ec43d38aa3069603ec193832b0ee21d043cf84cd051a04fc53a8a950efa1a143cc8a42953b159c3844a4391da2b7c4784799953a2ab23bec799148623b40ca877c94872b1c577838b0142072420c8a4311e12bbe49188ed087a290e158828307411e6657883cd155913364a0892112722a1c51841f395de0df40f988bb10aa22fc45988b515461ebc3a887cf148e0e8c1de83a50772232445b88b10dc22b243cc80a1099a0e641cd829313e91e661478399099b0f9421c41f395d6243c489886103e60e8c1df83a9078623ac484891d0dc21e6409c8a431592032c00d821b05260e64266819f15d9290e487886115920e7c1498a428f33243c4308ac90dc223ac489842b158e06540f187330f31) (ReplayFast.packedGroup 6 0x2d962628b638982122a506c63914192d86207840d01412d7e37a875306892d7610a820b11c52d6e19489fc96b31a3c38d43558d720d525abc45d08be122a3cac31d0f292d56210842301411e8e4f0892a8e4701bc3d147218e461a143904b53907e2c5a2e8c4dd09ae19922e5c5d10cfe172a0f9c3c703e627f43d88833107e1b245a8c6690de52d3e2d585e0969b2ac41a34b4b8b562ca25a4c31f08a126de43480a0927b1b9c49e89b6968f07cc1a34b4583e61b241a3866915612d0e07885630a41181630282a296831a6c11285c8967f086c14982c4967b0a4c1004b3b8cf619fc12586490bc52ce61908b3780da09fa3c3c67b0cfe1e1a59ac67b0cfe2cce32385e296631b443844b2f906a1cec0034b2d80de09fa595c6a714951d7e418875e96531adc32385e0964f1adc2d98698950f0de45434b258652036458d4b238a46149427e858496430c4422544cb8996020258fc3bd12c12c7606c812c8fd31fa42504b1b868e28140934b1993ae10d258bc60b0ded04b60968a05068d2c5619583a5068d2c4e194835c96230ebc1a34a7f86e60dc41758a7e84631ba41184b0f87622052586c6930bd52c2e1f2837696131a5c28646f58ce619d437a877b8ef616fa583c06f091d29e61948a0093cf03d407989d090570ec44f3481781e2158c293479d94f21e7235ac0f70d6a0d6a18bc317060e02823bdc82b102d1d6e3ad877a960b1f3c21a47658eca023a581ca0502592c0629686cc95ff0f9422847558eaa1e7257ec10501a12bee126836e95f31a9c3654af787522bca57ac6a9126d1f9e3f384a095e706cc21a4af18216148a519c0cf14652bbe085837095d71a944d64ad782160df41b84a9195220a6256ac31f0ccd271e36d89791322271a565c24506dd2b261d3843287f301fc1674237846e0fe41ac4ac785ca07dc1524a33833a05823bcc80f0ef11d4e3d887b30ea61d5441f881714652ace1d68ab2859b0f5414b82cc95670cac4fe49ff839627fa551c10b06e528c62d58a308d671acc11c835895431aa43624a73808a011c1ae4a698e122b943794a338b7e19bc37845358e02131429a4a2f837a286c37847f390921fca118c337080a0e6a115c22b001a08c2500c3c70689279629f815e8f93076418e837f08a1100e04784030ed220943e4476f833602e405040df800e037c39d88350edd211e2d58ab28eb31a7c11284790b991cf632386b70cca1c2c20a857b0e450b8630d86410cb906a6170875903521cf4364483b8d4a1b223dcc61b0cb91e9e35186c88353230c45f88bb0f4e06a446084810d7a13ac245875108d212d43aec6410b6217823a8c5730bbf13f428e41a98f4e1b0c46188bf117628bc46285f3115e06a42d889e4835322ec45f88c309d614ac446806f092611c42488a2f035227922cfc107014106a646288bf10aa190450080e30b3e178c119824d049622d42ef86650e5a1cdc0d488cb11720fcc3a886610e661d74305861d119220e445883c10de11d463dc884714660d7a2efc32104e202840e581408b3f038c00a8641117e215435b86bf0bbe232c45a855111921b442cf860b0c3a1bbc458883b0ea21f3c52882f3063e22e41e08a5987e610ca528c22f04f5167e32e86610b3e0c84186813902020282500c6411176215400d82470bc61a1435b86bf119622d4528865d0cc218243998737062a0a0c14f88c9117222c445b861307820fcc198805702e228043e04a518c16186c30e88c9116222cc19483c713f227a40b84a2f8b561a7c23785c70c3227923d3c7a7118d28ae237848a8f4f230c2f688c5117e22ec3d34a03843a17224fac84710921eb23f1c9d510711ebe2ea87068f4f1a7c23789e50f4b18643c4c5ad0b8d1e1e12685e68eb30b8445d88550e7a1b242968529111a230427b8759118e17c42f688af118a2a843c2c69f08de1df6075850c8eb313dc45d885509021af452a81050e82006c2d985e7048e07bc4578a590be623123a0c06508e2123a39ec6a10d461a9435386a91196231c46088b50c8e12042f085e90b56093446285f3115d169e323824d0bc50b862d382e111851c3636d8a2a8b4f169c363470b86460c3c05045f989de02822d3c43111961a8435286a7118e230421cc5770871155e24085248873120450344318d461b1a1a1c73d0fc61282170c2e10d9a14b444642e18d8e1a8435286a70d52231c46088b509ee0ac608584810a450a6619583a506890a362d285be848720dc39f41a98e661cb446486d1119505c636886f082d327a4378414b906620fa043c48114aa1a4c2f340858e1a19a438540578db20e3202ac66d0ce61c22011c5c1139a0d12010c64b061a199200fc1d103a62562002c6af07fa0d6a000c05700aa0004447814b01e202a405380230042007c02988cf000a239c0428169115e2b54043416995d60f2446a834306f60ca4468408585c22b5c457401d8ce61bca002c00100ae233c02a888f029603c405480a70146008c010801f00a600740028085115e17e4467885911ba236446a83810872291c1d283b911a6233437083a302cf009405080ab82a610641cd408590b2237446c8aeb0e822354469837b15921e6437083d111a20e641cd83290506169c4fa88cc800b00144578085010f17e446a408590b2237446c8a47074a234c5648170804b0a3c517400590b2))) (q (q (ReplayFast.packedGroup 6 0x1d2c3d48456961b003c5ec45a9961a149a0f6c2870b5207b25f6c2fd00e60ad25f5c8f90c562f760078bdc97d3005c3f74be78032005c007880497cb006400b800f101d2f8e3de870697c31f3c4dd89fc97bf147c290805109fa13fc00c84608f4317ec003c0070f420a2a5eec01700321f5a5edc6930a392b2617d8ac897b3006400b8a3a97af006400b87f093a30a144e84bd58d5e0d625e9c6b70c9a17825e8c99d0be623825e3c6a1109a2e1a5bec3d300f60b1257ec99d041225a44bf887913a12ade119835d01e209d609c827502752a9e32685b10c1127ce071810310aa04dc1c5806901410c1e20283cd06f62a242248307062e041c4f94a8986220dfc22449f3866e0db41b886850d7e0e64149825892f30a4c3f280188f630cfc3d8801692ef260429688a091eb23d44c049738cfa0e6a4b7c82f0a561ff24b5c92f0a5a22524b3c8ad0a5a268a4b1c01b0a5a20ba4a8c9b3132614ac452492786521e4c1a389bb0f75243e4d18529133523d6294897c91b31a7c2d6869891770cdc20d8aa6913b0cfc19e84ae817f01ac27780be90ff038c57e4873865a0cbc4e74871866e106c437c6e7073121763458ab690b31a7c2e74855867e13ec080815b01a1214e3cc80a102a60e5a424c33d073d20f633e868f0a191e4e194835a8bcb179434385e882bb057425740398072020210ccb2f139e1e4c3f38611043120de16582c50c3a18a400c800f045920d64aa8297001e25541498297002e203a419c72f16f9059e1e98166803721ec00d4831910e20c2417c853105d20964328824901f21b4407480590c220123fec8770ff91fe644187f88fe321543f847ef90fe1fba3f5c88b0fd51f7e42c87de8faf21743eb44b590e612d23e5c8710f95117e028845e8907013c4f9447f89b2120a22bc4d108ad11f6268847c88af115c23f447d88ae11f225ac86f0969006600c84b4801f003c25a4017802e12d200dc96b003520c64bb801a905f227400d4825924e006a407c95100352016487801a8ffb259c00d47f992e6006a3f8c8bb00351fbe4b7801a8fd725e400d47df91b2006a3ebc8f500351f2e4b1801a895f12bc00d445f88be006a230c46100351296252801a88bb117400d446388c6006a3cdc7cb0f351e063e587808ec31f2c3b0408f900a023a003c805000d1d1e41287468f8720c43fc479790621e5a3b9c8310ee51ea641887de8ec720dc3b14791906e2a2239fc8370e7d1d5e41a87568ed71f5c3d44679906619e23b3c83d0f8500be407802e8a6f212429b41ed909207b233cc82f0cf114de3fe853689eb1fc427a47638fde13d225ec7eb097907b63c881ec811f1dac04747578ec6023a3a5c767011d00be3ab802e800f1d2c00347478e8e001a4e9c3b313a52df65e38b7c95b70df456d4b578ba22d5a4f3c04513cd1cf6398873c82cf0cdc0b344a189aa128229ac45d0a6929ae2318a6a95f314a457c40878d7a021a55cc33715711db61bf876c978f0c645e342cd8c460b32146c5ed0519009619b802487170cdc1c540058662001253dc37914f503ee02280fa8483011c12044f588b213d231fc4d50c7d138626784e08c7b135431e457189a615c22b7c4d30add119e22a846680bb010c02e447f809211fa23ec04908f903fe02280fe81fb011407e48478d3e211a3b7c4db0edd01c60258070822f013408b4119809a046208ac04d022927ce17289f284b3013c12c4257809e095a12dc04f04b5161626d85848b0f136c2c3458389b6160a241c45f0905195626e86548c0b0ba43024a0f809a283a5e7c4110e5e11425e6c4110e6211425e5c6bd09021782583c481160d0e761ce808e979303f4121c00704861dc25e3c72f16fd2f1624089429787092c178473f8e7e001a5e0c2830c160b1a5dfc295058d2ef62f98aa497772c3c0a18845071e1f1e3eb87c6977317cc36347c190921f02540c0b915012ede08883708e77001c10c873b106a1e4a409c563102520b6424882c976b0c6c18480a093f70a4c1cc47e58dd20e623bfc06b13f505360a68743800e1d0c3bf44a1894218f43f2883710412ece29086930bc5290e19b88f106f60d3c360810b14852ec62b1851c975f1b040898370975b14f429c871e97571bcc4f4834c97530134027888b0d760dda5d3c69106e12e9636385f312b52e8e085851e936f25044db4ba180de05025cfc3370f631ba414b83988297052c3d84b9d8c861c725cdc4c10992198a5ccc5ed12b52e5631485ca8adb1ba42fe86010ada1c725bec3cf172a2df25cbc3c9076222da2b6c68b073115ae382856d0ad6288a5cac6e708160f3c187872f0e16054c1cb839b0d160cf4302871c972708cc13f4b918e5e191c32f478d811e1d8c41a878c971f18a411185ca8a4b136c26b85a08a3f147c34485248ed31b4437945578d7a155a1cec8250ed10e5e1ce8691072d2bd63518af4971b084447f4b8b86521aca0a5c14b161d2e2629e853f07352e1e35386a9125927ee27789fa970b1ef45984b8380f606025c0c6d116d30ca45a64b5796ae2da25bfc3cd16fb102c2274b7b8c8e19925bcc6430c3a198a5bbc37f08a52dd62f986ca96e7120428e4b718f3a09a256dc37106de041c56d4b6f821604ea5b6c24906dd2dae3688ab096d3199433384c90bfa12d25b3c3e50c721c1a29dc53b0a721472575c6a315d5) (ReplayFast.packedGroup 6 0x28ee2f988d300de17b44a48a3b198e065c0cd8ccb05e62f1c5e2c37d136928ee2f988d300de17b44a4842b128221a45388ccf03c6333427786a7178a1242138c5ed129217cc46985c10f66272c3d689d505c20eec0b1894110d2034c06c889700de28ec66189210d5209c46648ccb199a333e2758c5713fe11943248ac30b853336215894503c613bc33786c89997072c0cd89450d9214a44a184810d7a281a664c869128201bc66189210d5204e455b80f106b60f941f9894d0c8e1adc2f185e9195e1a342408725193614e40d2858284e321a44a08cc312421aa44e187d10f5a27541798a71198a331c09c80f1034a068c1ad83f3129a191c35b87250d1a09c42f14cc7835610ea662c141032e04f2661c37d049a09fc0a0813d032e29c251dc94110d20ca451d892106fa093413f8a81028117061dd894110d20d141a68327065203644908897198617cc2f688d312920df4126806f0d7e0dcc13f810714e112e62e085bf0972119a661c66d0d8d2dce36386a516e5330616a85970b2202c40c9874a997f1e5c3a54cbd8aee1ae428e4a3b864e0ca4490824d0d7e0df41b742e18b4a252433585a305c225142dc88d30d9214a42968943112e1af424085e714261d04123810514751c8e39386b70e1916e63358bb885c313ac2dc894b0b4a25244a087330e4632f41708b0c997b16e42aa894a8e4716e42a4894a8cdf14a429689430e46225a2dcc66f077632fc37885b9197932fe3358675108a1edc2ddc3450b761b1a65ec5a516e532ee3998abe9973082410b88730e7e32de06b8346996b08244e74cb38b5632c634d85c6995b07546564c538c8216c45e548178d7a17942f386390c8e1a4c4a683f318a6205c0424caf8c8216c42f143f9862a0fe2634c69d18d132b60e380a0927b1adc397893d15c61c72655c73709d61992654c5ab146230f45e545358d3614d22fccb7b194217e2653c1d116ed31ae34e8c6a994b327c5b9cb7312910d56240810b06a92dce36386a3129a1aa449086a712861b3435084f7194a25142bb8b72994b14b444b8ca38902313a0abc69f02ad328632386b70e36069c38e4c9f8d4a32762f886c6993725042a785471619326619483448f570c5432f430387de0fc418146d58da6183c37843038eae1eac37986f70da61b54511861506052e4e5c9835c992f06f421d4c9591de184c4a34c93834a0452648c4691619097e36883bd04be323e42286f284bf0ca43ea87b70f7e097c2194be38d5e179c2f082330c722f8c5464c8d8d121432645c6d50de5097e1ac825f06893226219843b0eea0fbc0df8a22990f0c040df843a960703640d98b03069932161a6834501b621ca641c7650e961cfc43980d5068d3206069834c942f285c37944f3806200ec13e42a5859e0b1430082a481f713cc3b980fa98ff14841b982eb034e109a63ec6930d0e2bc263dc17107e6278a63cc3c1086531de19c86bf04a60dda63ac5230a3a069450cc0c90229165650c85949647147c2918b230d2e069c5d741198282032408c4c7381d6143401a813c8efb11c43be4c718372164a634cc690c36318a637c1d5063a114a636c4790076172a635cc690c46318a634c7010dba318e4a0854b18c514d631287010a6a1a342e34c67843e089c2584c658b56179a631c559161919e633c883e8eeb0fc40d884348e8f0d741ac8747031e1dd407e4c4587563112630c2170691317e62e883113f70cf44fd4c5d867e05541cd4a71864229c262dc32907e60d6a56fc33715bd31663bc880d02522d0c2c84c5789d6124a0fcc1f904ad3156262883c962303645884c538d520fcc1ad8c518ce61c1a2cfc37b16c20dbc1b882550b3d313e360810b1425313619c833b08b9312e29586ca98931a7c2378c470b992e76374872d08361aec5ce4c478cfe1a4c2864a1b94361bda328c6510e3931161de890898870c641ec844e90832fd430989cb10821bc2620c6f1187f27a41a24bf58c262fd261ec2ed04ad2026404858e9877044427f8a5498731a042e34c378902264a527c481165120862b18b30830b0fac0c2843487f7293c410863c830b06141c74237866208da07ac33101ea0fea61ac6430dc61c6a619c2f907ea10ca618c6bf0b66094c2f14c2f87560ec44854c2d87fa1c1a615c99d0e5a26a21ebc41107ad30a65398862984f16ac2e44aa98d7a2aa20ddc1bb0e9530960d7843487f70fec1ad4c23931a00640078017106130862f986cc983f1b7436f8be497d318945f44c1d8c562f925f4c9850c5600640078be89837189448c4c198c4a23fa60bc6dd0dbe2f9a60ac6a9120d304e1f2871c98230cac1d2838e981f0ea4606c1b908692b261f68ac882570114021812a981711842318698899f133c26985949813090c07f418b8312062c3844c0789aa134c38244018db215a42004c0391ba300a58ac3a5162930161f687089807003c00c80170fbd28265048434880310043844c0188d6171a5feca5f06892bde1f68af697cb25545f24b15962a0fb45fe4bff94be10ca5ebc00f17ad2e361058b8c946f2c541d28a3697fb297c21a4bef97de148a5fdc3f507ee1d2a5fcc6310c3e2f9a5fbc6d907da1ea25f3c91317cd2fd610685be97e706f40d988c297e324ac00c800f002e20925f7c1130b0a14725ecc2eb04b12a764ca820d11f51ea63568a9c88af)) (q (ReplayFast.packedGroup 6 0xfcc4984c85877a3212693c07b059534961078205139d348e35b85e50bc21a342d98a9f05c2095a690c6270c32308a3c6c37b06e107063c681c0967b0cf42d9821b1679316e3578c5a9a3f192c32f4d1d8c5e18746114d1b852e187468cc6410c11345e3748601074130e63498c389a2b1a7c62385c69a27055c2378c469a2308544824d0f86fe01a409b49f3802227ca158c6c10561343637386e30dca294a660c04f00a21792216c4d909ba1792181c42d0605283635e8a0c994b32ac65244cf899e33024f9c37d13e508c61bc8230833b0de40ce4c6f86f231ba233c45508cd205e393881698bf0f4c62f4bef8d822fba4bcc33d12f129fe66c8a7e902b0edc40a43f98c5e0fe2588c32b162107b619a81ec8f131a7c3c44cc98e5e3322669c6bb19a52bc63608af09a171a6c5604d098b563002659c627180121fe27f887e97d718b45f54c198c4a32ca5eec62d18312a9e3718aa697a716c45e94b0d91f22f72529c941161921560718854898f1ba45294039898e00e223fc05108fd33de4c8800f19ed341e29c85869a0b0a5c1cf4d03816e01c2680c46f0a1933fe05d849099fb188c3804b1996322a3267dc9e90ded33e62a3854f003133de4c88019002e1faa67ac6870cf61722679c405066e0dba067c6c1019d08c635f824d090208c42f3831d061633ca118c24d14ce1a54343824d04611e26237878898df33ac6378b6099e71a54678cb61175e0282677c3370492105c1b74ced8b66118a590c3db164133ae225844d061632b2674c5b3048e178a673c9dd0ded33961b981a306dd338e4558893077a2262670c6d10e09337e373841b0e390d2e1e382150695337638e871b034e160a66dc7590b5a156c2a6800e99b30134027837299a70924210836e806709e4019827e95970ce45654ccd80ce11cc2464bc7978e24741d68902978f0ec41da88ea90a7081c4e740cf819e2f1a118cccd06de09fc0368b60833b0cdc20283cf06e20dbc124824519a60c4418e80a110a6067411882a2941b12045e58a0d0a3918ee35583f50c761c1a66bc067044a0a0266ac3c11579334e1e78cad08913346240848e999f1d3c30686110fd13336025804f04fd332e202844a9993104c325871c9977182c3334cab89ba136c38d4ca581422b8c228819b0e3d326e2fe865498d701bc1404bd780da0a025e3c19d022d2efe2ba86e50e3d2dce19c825306e52d6609d8031027d29a62b18a68968f0ce422f422d801600541164b2f87920eec4af4a858b56089410e845f0bcd22fe45f8bd686db2a141b645e98d7a12042f44a538dc21bac611420185ce0bac1004a2989b2136c26e86b916b2149a434c3b3071d1f6600b800f01dd1c36476820b11a11b4e30e8bbe89871b4c30686f084e31c34261894b04e224e439a87d88e1b130c4a58271127221a435086a50d521a8c4a48921129a1cac208870c90d321a4363437586fe0c741858b610142041c1ba493d8206295a434c4c31296294c4a28a2904e224e40b1894110d217b44a48735063e2cbc4908a77112e0dfc037893d04fe1eb4119824b13aa2a341f287c90eda0282597c31f06f2093435f89b5167201bc5b0845106ea065c0f047438e86053a581c2150ea61bd450044c389862dca530c3c901b214b45a244c394a625141e48a2904e224e44a088690bda252418f8a61108a1edc261894d0d4624f444b8a778a5a1b2249ec31f06fe01bc14089b50406326449044c38e5e2e445bd8647098613bc49e4a618dee1bcc30586d1172225323bdc77b15790b8635b82e094a709c449c8a2914c2250418f8a530c56186c2a48b0c94c328a413889390b6e2dcc2f68949063e294c6558a610c82132431b4a619272294c30e8c9a9453170446949b78d4e1b1a2cfc6bf0b3d219e3218a9e902f1b6c65086b70e1a1c2c20985f88fb30e8c1e28c6b11dd19be294894288cf2cbc3ec84668b8317cc65242e18ca6104c38e4271928221a413882030422085446988ef13b22524170889700de2f1c2e089450d92292c337894309de120435e8315140e284c13d81a51451170613883bb0406084446989d912920b8444b806f0ad62484194821511de17041a380d3178e1b1c0378203128221a42de831509d609ec65d824b129627fc37b87e319911706037856b12422f1c4a088690f5a275418a827b0466092c54683f3129a191c2e088170142251439689be8b832f1c6658a768ad70df453042e184e2084446989d91292080c1dd80d903660b844a2852d080610ec17986c90cda1aa4096892100a6093413d44038f9e26ec5a342e193b226dc4a4427196e617044e187d10f6a1de417083bb02c6219c49f85ed129209c42b58897036626dc4a2852d086a10ec3d386c902522c0c16a86a9031e02a420149b7936e250c648c6a7147714ac36449b789d625042408c530d7a122c3a88c908ad717b44a485f311a6270c3e887b313961eb4508894110d2219c49d893f00de28ec5e38a7714e2205c4a284eb18ae124423284810b86250c30586670cc21ccc39686390c92252c4a680a10da21844306870707ea028c2b54817978e1eb450889d514961b244a1866f090213bc62789b71242092c40b4a77978e01bc3d689d510d2331c49083291992038c0758a97048e29dc4a28a4b128604240434cc786fa041c09f4bc78d4e1aa44a18ca31241) (ReplayFast.packedGroup 6 0x137426b82730cba198417987370ba21cb44aa899100e223e436484d909ae2d3c4958d6b0916357c237898480e310b413984d709ba198426c8095062a29d4245803500e110b621684a31b022372251c4d70ba21364245846f17722612216c09d131a137426b82730cc2136426d8941094626244aa831f11ba16a434387a311ea29d45e5851f0262344c21689848f47244c47c45a98b521e8a489c1f3122516a626c84db0b51262604f80950856360419244a384e6135c26e86610cba02744a0892b131a0bcc18c831512aa1ce446e84a3122516a650388f4894716a425186b7131226062f88aa48b530ef419486a908661f344ea86c90b5223d2251c4db09461374686497d82060dca4a0c94114521b224a0c4d909b6137435086a50d4e26244be85e10216359a293c6c90d4a35e46b744ad8d921b346c285f3130912ae105834c813b09cc26b84dd0cc2197439a85270e4e1ccc4c8895505e602744a08bf7074a244a04ec27309ae137432e87270e6626044c88d6904e6135c26e86610cba1cd429387270e6612b44c887a709b212ac04f809d09b623d4514851f085204142ae8a0702be2172256c99112aa0bcc255809f012a12b425183a317ee294c1ea83251b061b225fbc98109b2136c1f684330f9a27545088bf70d9225f44bb851f145203c4002892a95df1b045774d6d87ce303a606c3bb181935ae26d84dd07ca0fcc4c8872d0e412f6e5ed85ea8ba31a8c2e8872d132135460df874e9a6b088469a4cab841629e25d1c3311aa116a626c84db09ba1acc1ac835b131208cc07885a8969f136426d852b1b0d28a626c84db1745174626c84db09ba1a8435186a50d521a9c4c88989125625f43908d7714521a341b485ea8a4f1a843518cab1321149635189bc885b1744495427384e614944c285f304ba136404f84db09ba2d3c4c88d6b13122ca421686b70d1a1a4c2d9872504ae0da429389b712f92d3e139852515322612292c2730c16136426e86290c4a23e44c6852512aa0bec1e08d73132235b464f892b13121afc5a74d7389b22d2c6b945259b0a149439b8d7309b213742d585e10d7a23d436445259b0a136426e8c9d131216ac2f086bd12fa1b2429588f50a4a22825d1cba311e914960ee85249ae30bec1e08d6c944f0ef40b845d1944e2622139c2730ba218a46b889848ba309cc46e83151afe17426c3c97d0d82281a6bfc91311ba35e41398629130a12ac3168d1d0c16361c495824d1afd361e6bc82330d92360c39b872d12aa26441de8bd50fc605c26bcc6a50d5235e26bdc0c306b909ce46e84ad094609cc6bd4d8589b21a8c352899116962622139c2730e4e1ccc4c889811a5636044504d8392ee36060378a749aff26f44c44d7d85fe288a6bcc989049a24aa139cd790ba209cc53a4bd586520fcc5ea4d799af235f2686c3e507ce34343924d7d895a128c6bdc63709b2135c5154d79885a262425584ad13b22fa2655c6db0e4e32aa6bbc6bb195535d63db82989a8b35143d94d73993e26226b8c9d91adf10b44c44d6d94b2277c0b84d6b8bde276a6b4cd2b114116a635e85a89acf1a4c29347678ece1eea6b2cce519de02826afc3c118f2277c55e4b43923217cc4674b3f94be27221afc9a50422246a1abc35f0cda0d5a59ec6bf04a631dc099836e940b28140944aed96861c2254cc5f3086125e61de89229093091c59e42018526004c1e98201072e054c5da83d30026003454c820112f201fc149839702a620dc0098b3f06262bb21cacbb9134908064248395067a0a4c1e98399073e067c1008013001a2a645da8d5f106d358e36887a890930a4c009800d15320f4c424855b003135763108d5c9ac30ca435a4ad995b2224a100c2930026003454c83d3067a01fc03d80190f32287c2da88490dd2067c0b3842904020bbc16186089abf0a4c009800d15320f4c19e821b167e2df403f80190b6a2124100819f014120de165862f106d357631a80189ab705dc2864d5988e203b42864d5781b206cc5234d5589921c026a9c6690de135461fe8bd49a9f26ec4ee801d068d35362a5855917e1352e06e887295330f4c0ac86eb113a2a62437c40b10dd352620383969a8f1b9c6644c3f987e05c26a2c9cb0519350e1f28b309a830a7c4244d3f938620fc55e4d3d95ea1b1a1a5c32b069534ee39786430e4105ee0bd89069a6b01f41674d278e120b743824c43811e209a0bdc17b1a76310c187844f0826349a621cd3502f634ec6978c4310ca24ac69f80a10e1634f4693860b0c3a186441986f711da24c4490884506561edc4fc4d3f8aa634d469f831f0632234447681f312d626c408484f714aa327c4994d3f9a7605ec22784151a4d34f669d8d2f0646349c32184ef0cc5349e69d85531a5e24dc57a87a712d626c465386c711a2314c2f889329887219449583b1078e248447683191886187414b8d270f3134ee697872f15ea24dc39b87a70d8e26c462989330bda24c469cc6190f1105ee0e881d702f61cbc49b896b0f4d05ee69a8865125632b40e3870b02ea05ec0ea8d2f1a7224841958b0f076221143db8645068a34ec300865e9a77080c16288ed042a24c42d68ab49a731e6469bc29d072d34d62ae89349a6707d411448498dd22122698c6190b9134be2ad854d17e134b6375815907351f9630087e49a5714b43d34d299352)))) (q (q (q (ReplayFast.packedGroup 6 0x30763528d791aba30744cf4d5d9af2348c35380591aba35fe43889929af3348c03c86e50dc61a3c33e868d156a055c31386291ab200641144783801e08a20fcc99f14c2231a03ccd230d521a9402c8079133e35bc497407983f21a9429680791a46016415d887100b10aee6b78b8683f307e469186a500b20aec3c1899f11860f2425c47838d521a9453088c71ade22d215dc1f91a461aa435386a500b21a8415d89330f06265a6bbc0190ff135ce23c8475096a35a600b801908b91e0e208872f0e3e15f427b8d4b09ba343215dc11b0b561a9c3c184b9108e2e1c1d183b1078e055c4a182bb11f507e669181f91ad22c0658089a09adf1cbc3238a9e9ad31aa435280591ad2267c49784110e4535a629686a51aba01e26b3c0170032003c3fc4d5d80b221c429686a71acd07e669186a70d4a0164350869f1aba35a44d5899909ee07e26b4cd6900b135ae3268a9e9ad31cac35486a5023611bc6b28933153e1894321854b0ab21f6468a4d5d8d4e1a9408d855d13561e0c4cc4d238d46268c69189af14c2232c353899b0236259c57587831ab9348e35186a713362bac57a84f70902152c5f74ceb8b5e1a620fcccc90e5e16ac32386990bc62a7c0fc48718e5e12043238d2289bb0c8c2778b5685770aec43840598d4e1a9402c84dd0d4233ac4ae843912ad33ae26e805919d60ef4334866d0de621143db834701b2154c0d44ad3866e2b4a6abc99709d63162681c72d0d4e1a943508999170e265c36d864709d630c43dc871b18b215d43158017001e1ff2675c6a70d4a1a842a889ab0872266262cc6470cb91d862408b4a89770f94391405989ba016425d88e711c21a9435386a914c2239446f88d1115e191c27b8c3118762f2c3ef867f1ab112ee25d876112b62564610c52d18411d8625d80590cd219b43b089a1133a0ef4620c211168b2ac41a247618a5a2d143b04c1d8a5a01e23b0c761160314b45804b45877a2c0661089a689771a9402c84bb134225644cf87db877a12e225dc6a70d4a137408d84bb12be25744ab8a610f0622e22f5c6e70bd51e0e27b869f08de1204247848b1ab2340a25dc52d0d4606f425d47618a5a19a433686f3108a1f543db8c97068a09943664745877a0e944bc894b0e8a17ae19b869889771a7c35486a70d4a11bc25d89ab14a6265c27b85bf8a1a034c5a244bb8b6e1a842d5884702ae080c25d84b911ba0bec47c44bb8b56055c423869f07460ef41d28acf12f2252c10f86350c421d1467544b98cd219b42d5884706cf055c101860b18810d2630d8c1c80b3137435080590d4a1a9c3c188e511be13dc28e857d17a6300c39386470c56138c32e40599ad21a9402c895d133e14b402d80799842269202dc1bd09ee1a7433686a108de14342ae80d318b2231c3da83bb068d016635484dd1ad213dc08d866b0cda1a842408a55140e03c42be8d6b1ade0d9c580899d042215745f988c301b20eec1a48b1b0f6a1ecc02d8059099a272c25c816f0b7e1f6c25d87611aae0bec03c43678d3a1b6c35089230ab22f9432685b10bd60d9c34c4d6f8be624c4391864706d217926b5c48109ee1a74237850d0ab215745e987d89ad3046c35286a712a2265c6b28d67984226526b2c46f1831137626e89138d421a8c353899b15d612043a8848118a6244c2348cf689bb1a8c353899b15d6120457a86a109ee13726aecc211351352e02680510a45343658e871f0e3a160467cc64b014133c60268cf0812b19b404a4cf1809e0db2675c3370836263266dc55917c9165633284df037a165421a4b8d96ba2e3446645038d26140c2e74cc3867e006a5d8c4811761324e649851c93db088c2d589ec80e301c46b2423180e208c23cac0710f2932b60388d5c906f01c441b4c6f80e233e2100c07104010dd6038837497fb01c467547d980e21f620cec07103392fde0388cf097bf01c466d4bb580e231ba2fcc0710bf12c8e0388b2296c301c46614b5580e232b240bc071102d14d603885348b3f01c42cf4a7180e229c2007c071001d005e03880168f6301c43d849f380e227ca18bc071062d2d3e0388bde803301c400c430780e20c1a58fc07116c12a060388a80963b01c45aa4a1f80e2287a571c07115c520ce038883295b701c456d4ad780e22ed253fc07114fd1c2e038870a93ff01c44ff49f180e227c239ec0710e79059e03881668f3301c43cc40a180e2028253ac5ab0c52055a529c9ab077a2572236c06708da33424bcc97912691396567895f078e23c2030c06108da13942494a29965e23241de88b893232c7c4d7498d80e22e2400b800f096a302a4c4c071173e1ec40078c0a930b15743d18297116125de24087868a87150c34c495596d60d124a0c5b10dd2346a495c5270902284c1b185e6922713ac24548f997ba18a448148f5926a157445a48dd8cda22fe5fe843a914323242ad854d18451e8e2ae854b0ab222fa25cc66b0971136e1f684da8ba303c42d4c33706e5149e349848109bb281c29c8bee89b70e9421a44d9874e135e1f38432895b1b0419b8ad689470f144e4442d83a22a22067c36f019e0db2139c37b03a2112204fcd4b069902760fb8256812b06d458e4071885a137426b82730cc201c44bb809f012a255418f809c813f25dc18a809d895a237204ac09f012a10ac293832480e310b4450809d131a) (ReplayFast.packedGroup 6 0xeec47a8ca31b1d1c5e25c86a7132a084435389930cd219b438b8999077a2d1238bc21115ea1a9c3368717068a270c3e8855d118206e425dc4bb08691c5e1dd8d9080c3042c24082b1187628c42ab8bd309fa013c12a82530b0211840508061001d059e0fc8a2909ca221c20d8c5f00bf059c073805f039e04e2387c727155912e66c78af50d521a9c35084b912ae1c3c49144b989721d8457a470f89ee1e1434f85ab0216313c29080790d321b8c38787171b0e31dc6bf44b98d4e364c6b284b91331364e1de83bb133236462ae88c09b1f0084354889516c71a9c4518af50d4213dc6c781110c8e12046298c31140e20bc2be847116c6003a6c7c0210d4e29544514a7d86f635e412a8a7c9b1b13cc6c74af58d461a9c4cd8021115a328c57a4c6586fa09342798d8d18c9363e5918d8d80f20dca6c5c37d049a0db26c4c4ef16f5361e34f850d175a35ca6c2c58101410dd6126837504fd360e372857d0e4936063738c5c9aff038c22f4d7983b207240504d6b82162b7a6a9c1090141348e372857d0e35330600b882e994b04ec0a0810900d20282637c1cf014130be007801700321fba5a6c3d50e0126d653889b4968f09341be8a4d01421a54329c6530bc52c8608585770a421a3c686877f89d6076c2d0431b8636073c3bf4b0b8cba02f432f4aad9696189460c848518b1294612985e6949b336458e8ada945f091452649cd8126078a335c8d91ae5008e335866d004526fe02f814091bb01ac46e491380d6028246ec1cf02811de61dd81b911b913ce031837d049a0db41b9896b09e62a0409b45bf80c62d6409e8a81007609da02dc6390bba2c2c04240598356136a010c0210d4a1aa4499805b15d61c542bb80590d4213dc6a5852102261cb421cc4eb14e2151c5ab402180422bd402d86a108722e1a010c5bf00b20934010805a8e7b151c39e47458c8e1792010c6470d4233042f1868d0e5a13ac65089bf004202822dfc6a30d4e266c02c824d00b61a8424085e70ea216c42a78cf683f307e461783bd127107e60fc895e836b06d4273c3bb074a22da0bdc17b116911b6346867d0d1e1b6c373874512be30bc49c41f9874a252a0dac939075e22e2094c3dd1769016e27380590cd219b4350805b08da1a943548933133e10441bc85bf134a04a44d581f9033a25241d8872f063e112c1ec890113f204b630981688253016435486a512660de43508411159614b438a866d0e561b6c2ae8b210e3e231c480858101b206d41e28347025a1ed43bc812901e22a1c1b68371009e0cec3ca8ca50ff2114405d805308e2124a2dfc46d0d4a267c296805900b61aa4499871509ce1a8448989ab03f206744a483b10b7d06761bc819d009e33ca489c69f00b20de4350841115961c54336872b0db6157459085590e3e231c480857d01b206d41e283470f6a1de409480f106e21a5419d87f908f2089400785cf8c3e173a38ac6a50d4e265a236c4e700b21a8448986a90e2a11b449747158d52244c27389cd14c21c5452849cd8d52244c2738c6f0d420164273846d122525ae34a824d0bce00cc03c491380b6139c02c86a1170e09342088379099f0dbc34882ba80b7139c02c86a10d4a1a9c354805b12ba255c236892280b7016c352896b133e14b40de86a70d4a265c4b88881077a19a433685bf134a244c06d80d5155a270c1a286cd041216f44e78d53145e211442187d5101a133c21a45bf8d3e13dc23785be92d7016c354896b139a24bc5308a51916a314c69749cd92d6139c38ac0590d4211b612684f712ee30ec24085e91a9614742f38bd30afa1c5434a85b3181611b4007496b80b61a9c02c86a1170e264c1268a61118232bc2a6855b1191016e35486a70d4a139c02c86a100b625744ab892312be13dc12686db0d3a16543238caf198230c452845958b561d645a6869880b71aa435386a509ce01645a38595135624cc4cf89970a5a13dc39386db00b219ac33686a100b6352c4d28d0d064201b42778abf0926199c48084650c1608541a289cd0b85165608d805909ce2d1c35486a10c8e3304691896b125e24d436d87270e461c6c65083e50ac629c42ca4d2380b2139c6918d5d8c8e09342f44a518e4e343438d83210afa199432f8b9b016e18b40078a509a47191c66086a7170e266436d87270e4632842108a710bf12d1e35486a50d420eec47a8c1d049a32bc5a34cd18ab20252637c93509022f4c6a64c1d93562e5e2ae88c6969b093403c8c64968f1e8c4504b018b56055c2a5861f0c622322556c6691559299e12480a092270ef4334866d1699149e6b985cc89cf1a8c353899b00b22bac57a824d0d42149c533407986762d1a02cc6a300f223a402c86a711be1a9443888e480f30164350807912261cc435286a909ce10445c389330aee151c39e86e30c9a1c6a273c7310d422efc27385770f3e1b8c39ec54f18de003c00b845f140d139e35186a70e621a845df86a5132e2e1c58088c905761a442738ba90e792c063718d6a9227244c03c47d98fb21432464c00f002e00643fe4095802e003c00c801a80f3348c03c86db0d4e1a9402c8c1d03f202540d48a611afd02563528d2300f21b6c60e81f9012a2c020fcc1f91355025669180790dc61b946b98c1d0dce1b6c04a86e7172e12e204ac6a7134226644a588c90a5a0ebc04a805319a1)) (q (ReplayFast.packedGroup 6 0x13dc5a68c7f06e132b64098aad195933065958914955b21cc3418c6e8a17330440985d3195a0cdc360810b09ee16a466c8371155a14840fd824f0832161405089130dd604fc34c80bb0a16124a5fac5a50bde2fd2692c8450faa1742681c76913313306409833718de32b664f8c779656237a637c6c1021604f409d80b514fd204e4098c5f993e2352602ca290ed121ce0858c04902721cc62f813318de233c48485f101d21b641f68af91166245451b86c109ee1f34409852098df034c64f88d3162a03a40dc88ae98bf327c59588df0216301434f8ba89883237c607c5290f4d30163608a1309ee14842868539090e16140cd813890e721cc5eccc9f119d2e0e57c891490e70cdc64f88db11ae215c5c180d3026603a407580e3115e1f7c0098b2b11be1b045ec887306ee27640f78ab511c52ffe370869d0d312f662d78ba993b2238a5c1cc9f1656237c27b89d911c62dce34f8d0096c711c40204b4f835604e2180c3010e9521ce1dd81b907ca106420b843501421f343e780a314220ae44dd816f068e0d34013867300aa21cc31d85690e9516362c68434841b08341464b4d8d2e01e45784b4787721742252c4a509b527360cc89cd084d2d1648a83bb11812c860738b20964f10645414b2181c2006a57ac06301ce2b9c09b81c501412b9e03481cf026d2b760e28c6e959f2a6c48c4a6799e2299c1b64ac98db23012556c3370b522f641b84a958dc22d32536c1c5030107062f886cc814f029c0e04a5f922a230447d81b907761742489c04b12252946008815517060282521c62b17cd28de0dc8c0f086a285e0da890893f70eec458498987720bec219487185de178a3d4c3c319161b542e887e9035a06dc3a7467183720f0c50b45d185f610ea28bc9570ace093435f87f314221ea433886d90a2e174449c47db84e2251a3d4c567049a1afc3d4870507ca18e41b786950bc51de61808bfa8ec306b40db874a8e93349404f44d18c52267222bc4d108ad027e04f83448e531afc5b94717959e24741e088ea8cdb233c1de88e6874f2b9c48483a711d5177e62281f91239133e37087008943349c2508704894b297c14c446d866e040c54a405f84160a6452f8ac8804716cc528402180be1a94011899f15d61a8401088a90e2a1aa4499810b0aee147c028872d1641008e02f87150d4a1aa449980211152042c57586a1004610441bd878d0d061a5c19d83390971008e352805f0d421c5401088a90d5224cc011816786fa042c627806f14ae04f4075807915ba1fe2011c05f0d4a239423689a506be2574354802111522bac38a86a30cd219b435080231356059c5a2402380be1c5457586a100421a9445486a91266042c27b85210afa352c2f986db0d3a157439388c71a1a15641dd877909de008c17982fb08ca24042868b7901c603ac6bb446d8d4a017c4ae805f0d4a239401088a90e2a1a8427b846d0f0a1a7c6a582fb08de24045358a6c88db1a94354805f126600844548aeb0e2a1a8427b87850d3e352c237850d14d6034c07485eb118e25240dc8a3680bf017c57a86a900421a842368b870bbe225223bc15501a111b6267824d094a1a8423b810b06fa11b2267c4a500be0084651888e894b017c57a86a700421a8445188df06fa09342528411099d1296353805f11be00844518af512ae129401086a71146017c46f837d15ea1a846c58cf1020e2d1c03489b48bbf177c468470d9b0a1c7a2efc48100de2c1c5e98491097e2fc42be85de8c67042c09f446d88da0dca25cc10b189e31cc22f44a587ca106c4a183a5049a0df4037856b04fe080c1798bff053111de0108b62857715641aa405f80be097457a82bb10e22e1a15dc63300be2bd4350841109722bd402f84110c660dec67886a70d420aec34886e30dca1e341b788c90206094c252847701d620f215dc05f05762bd2319c05f04ba2bd4353802110e2228a25dc3db0c6512e6085878d08db1a5c1584355801e0064660405f95ea1aa43538d8f00be11b44ab8355124511b602f8d8f15ea1aa435186690cda1a8423684b902ce12ec6208af506aa12e225dc6a10d461aa457a8d8f08da017c25c816704ba12ec49a87290e1a120465487170ea232b2394c6a915ea19a433686a1068a270c41f86f10c161c5e2bb84810ea214745e98c3908d62fc225dcaf500c212e20b3c9790216059a25cc6a713320ef457a86a70d4a19b43ed89950be608441a287530e5a182c6ab446d80be363c57a86a90d421b6c394846d0aee1c6c32684b9021615242aa8bf0897315dc3a484fd0aaa003c5a7446d80be1bb46818af480bf363c57a86a90d4e1a8c334866d0d4212e425d89571246256c08582110e2e257c5a28923074611b451481f909ca106c19b82011752360402f880e8e2f12e425d895b042217cc35489230d4e255c6c78af50e2e008c23286db09ee313c34e850d01d6038c22f8079164d1c5e25d8d8f15ea0e8c36d86a712ae1aa4491810b0d4213dc34e855d1a96148445c81b50afa15641e2841b066e290c4fd898882cf11b41de816689771c5c25c8d8f15ea1aa4334866d09761d845568c419262310449a4aad95ea120463e8b288ec30e8c1de83bb12f207e4272841b173e228225dc7170972363c57a86a90cda1d846518931125e08442ae83450352270c0dc87d109751d8637687170d52) (ReplayFast.packedGroup 6 0x327c59e891a8807013c20188af188219b46288a3796562662457c40318ee100c64f8a368cdb2cac4964403809e13dc457840311a219b447383f30da22cbc5b988e313b2239435e8d4b090229543a08be3020a33b2597c0d31701100e27b8403165e2ea4628c3f304bd2ea65dc89a6965f0fcc5d48b7303722cbc0698b4497532dcc560c0e90351100e4318925125224d420188b501d22dcc5dc8930915f13dc027855d1582234445783f3065206e41dd84350f9a1f3c4ea89bb18b632641a380f10406034c52a8c4917522392560c04f0d3a2b041f98c4d03720eec58c84350f9e26ec64c82610d8d31362ae81a89583327c36389330be62b044984c3d8d2a26325d9c7bb10961e4c546870701e208cc31c8bb2980b067c0af47bd8db22e8c3de87088a030cfc2804beb8c362faa5f0c33f02aa341400b4bdb85a60b5c5a7cc5106b12d1659f84348aaf28444ea84810aae0d5e0788356967b1a6c56043578d7a0d5c1ad82330ce6015438385630c722f6a560c4810d7a16ac4e68ac081c3038423b4b238a9633424f1c3c313c52be60d88d5093c7278c3b44aad808a011c1ab4477867e041423b498987722f844c44a9b833210a2523c2fb18f127362f385e10a2f07bc61e450b87e60fb4490447789fe11da027c04f0a2e268c28588719656266a28bc517009e328c48786c88b530cb419780de8a2f013c4748c9f1359026610a834c80b703c45a7404f80b60df4027887b01321afc126851710e22a6c2d4487190f603a45b045a98b5204fa28bc24d0d7e21ec1be806300d2145c0818107003602844388aca8a2f1afc39483730676006a04cc04f00b6267c04c837d0d82042c5568aaf0973038c075801a813311fc03789cd137a2672027c05b06fa12e4027886d1216257c04c8b3d12ae14a428b883900de2c8c602409992be242c02d895d013228a43b48843101a291c23f89570ace14a457c858f0bda137c515895a948f1b040858b448133016c04c88dd9496255a04cc6c10131013e02d837d18fe1afc0278b3d148e1afc1be80e9189a041c3d38529122a01bc46e856b0282028410181ab19de12944a14c7f98fe11fc02d87a70a52265c03789cd137a2652626c0e906fa04f409d8ae700c629fc3418697189a143263fc05b0a170df4360810b155a142c557806f1257295c075845e8973016c1be892b10da12e435f806f15362d12591c6bf10da0df45918a9b820e26d225cc05b12ba12e423f89570a5201bc4e68a9a968b01bc1be8aaf027a295c075880e95372a6c4ad4b2386fa2c8c557813d01ce203a25cc69d06fa1b0425c492b8aba2d144954c6f849a1afc542856a968b016c1be86bf009e2cf4523cc0f148d21c62d98870948f093435f837d168a230448a81b900de15ac13f820305e61294523894301a60cdc03880b902812cf612686bf06fa042c6c6492b8d3a24aa04cc37d155a038404c492b96562cf449586c1137a265a62fc06f13992cf649586c108fe016c0378b3d139b11bc247492b98de27344ec892a939b317c02d44b9821601bc25c45a98b5227341b64c6f80b60df40278c5f08fe2cf405dc06f06fa28bc248848f08e62a5c6268103027e02ec53f4c5f80de0df408584b9955e042c27b8a5709712cf6595899481330df40858aad0a162abc073845e809f01340278097013233c42d484269647040c070813c94bf0f544754a17886a1f343e78a11137601541a2487389de1242285c10b1645016e02d89590a16267c48b887313420ef43638bd10b561a7c423846f02ae32cc101860b0c32289c04a884509f21edc504cc810a1921ce02d850b0ef3267c3638d6517a1177e2a58cda80b7016c285895d0d9214a4651895688070eec3b48845072b1f543db877880b7142c02d88e510e6034c467839511ce19b407480eb01c622bc3ef81b906722cf46a783e516090e5602d88cf0a16239435f887301a603a407580e3115e1f7c0dc83bb06722cf42d98b1507ca234c21a8bff080613dc29488de80b721cc069850b072a297c2ef8b2b0d8e17cc07480eb035206e450b8b4d1412016c48d4a5f866e2cac36385f301d206a4504891b19462452504c1b901d228a462f805b14be29d44ca405b81c603ac360810b142613dc22f85210ac630c459e805b07ca282262fc9ab160331fc65643958a160e5451bc92b16561b1c2f98b0092572cac4cb439590e6034c28586c1021603a407580e3142613dc5a6845f0a42158c1ca892b03520ea451b87cd0f9e28444dd870900aa1b641a3890892570f941f68b3d12910e565ff85b30b5e0e52439c87318ee21cc2858ca311c921ce495850b18be2cac363894310e624542f9805f132a29d447d4c5f8a16143c651887294bf340c69288fa9257142c637892b1236328c660492b82c60cdc1dd8b2b0d8e21cc2f98c5f1256340c4ca884514ea1f5452f4cad908a1da262fc5f318be2c0263fc7b70faa22044b889870ef131be595850b10e606a436385f318be26542d5869f1a2632cc30c854d1191317e19b892b98de1afc4954b0196022652439c9970d8e17cc4d2869f10e529b60a98a6c8a17142c619cc9f11c11de61dd87790e931d241978cb68ef330cc3b084350ef210ea285c50b18bd204e29486c48a17142c4098cad01a603a40758c7f035206e46078a1792862c5448a43a98752285a63fc6c10216))) (q (q (ReplayFast.packedGroup 6 0xe945528357133a17b44cf855d11860f5420183150c5a2c8c36e80588203086c123827a80b30e9443d85b10c8218243308283052a0a442778057003602843e080e302021f3402c813887ab0e94194869d07e603ac238877d188e20f43448b23195e186c320860904660a0c5ea876700ad0ae612f806f004e2564027892f0dc2157415c88c3154a0d5c4ce85ed133e0f54201862d164616c414b8d18880726741f9887912fe097447e821519321eb44e189d50fa22f54219843504660bcc16982ff035a09ec3a5822f0f2e079412043d58dc201bc34e887b01d611c43be8c4709261a242ac8b231a3613bc657808304960104050826f19890d5e312878916450b363158778857325641dd81b58aba230a05cc5ad0b9d01562d6861f1681009e02780271246097c4858055149633c44af86d10652255c27b80b907ca0ff449c82b90cfe1a7c4ad81b5059a28a43b4883914221b1c2f68d80859b01bc2018cb6857313dc436850d0efa11bc234895b036a32dc2b0853f0a7a227443f83a1052611720dac95f11e213940afc21512a902e64ab895f0da202e433f867b0d3e256c36385ed12ba12045f140b992be255c27b8cf10a1a1df4232846f08d2256c05c815f196e24e4587883913aa28444de8cd082bf257c4ab8a290ac21da429c88390aae296a05cc8f109ca085405c4055804e23742ae84f7009e009c491825f0572015406980e301d6203c65489c90f5a2754508806f0d8e057c1fe8939036a09f412381fb12ba2ad45cc41b589ee08740fa895b0cda17b4676415f951a0d5c119895d04fa17b410e895a80ab0ae4013855d09ee1a74027892304be1434232854b0ab22f9402a86dd00de1df4237813d198a256c082815f036a203c1f283fd12720a7c19e83a08573009c27b869d04be0ae407180eb0266203c52a86c712ba17b44ad8a0b0b5e280a15cc04f004e248c2ae84f70d3a0ca412f850d08ca152c2ac8be500aa1df4237895b036a0ff449c82b9010223c410a83450f66272c5228c5312b90ae6101826f068a1ecc4e58a4512ba1af424085b10bcd06d605c8203042a23c404089390db226f44ae86bd090216c45f140818c460f5414b82cd058e0c4c04040b986520d143d687b313aa28444e58cda80ab2f9445c83a3078a06d447888350c460c5416382cb0436088404082b9101d009e013804f00aa314405c83f309961b2429485691331132e1de86c908ef14a44cc40b993621e9a02ac04f004e097c02a891d120e1b441f98d85123a0fcc4f188b301d2311438b84770402132c4024055809e009c12f80550b1a0fcc287806f0e86278c4ba888501711d0e1f986c90ad201bc27b88870e861a7c4d389d91356120452a8b3b10e6354a3a1c1a901d213dc28688a108de269c4ec8c53135516361de8a2909ca07e4074820108ee20c4265c0630807088403e8b6280ab13dc432893512f2132c45a81b90ed2278c422884307ee0fd43ea87b7101a10ec02a89310d3e2dcc237878501c629ac20185cc80ab06e4494892510c601544ec80b11266164c35e8bb0899713dc0748b73099515a62c68768899724c450b8d2e804f013c12f802709961a74483886107e6157445981b9165610d448a87cd09ee2754508877d06ae246c4ec891908de29ac2e3854b17f1132e1d188610aba22cc1d483bf11d6152c2ac8be70c460a5c18a82cb058e086c11084b10102215459787b0804f132c364802704be14a443a896500de02e462644cb8aba13dc265802707e606a40dc8c0d16321f343e7804713aa28444dd8c991392080c069856906ae31244b889d912d915a6287825f00de02e2265c25f009e0eec1dc855d074622c40da854b0ab226143d18623062a0b1c165821b0442132c3f882b98126024421487b0804f097c02788f505721a7427b855d116a01bc3be80270a161b1c6c380e3104a15a449885ed17fe24ca2b4c4030acb16bc55a42b993621b2202ac7650e9632e404f40279b0e034c60687cf13760d1c197832d03722c541a687d3101a0ae43e68a11124a218c02a85650ad205bc0b580270e85361e27b869d0a1a11bc6a68931142f314c6c34055942e01542c98203068e137c0698491189212044988d8793b224ca47ac6ed077623d26c2c7a70de6163641c884514221f542c68b309b0328344ae4d7f80c604f205cc3f30236058c0dc83bb181a2c643e687cf046627544dd8c5b1932272407880c3040600a40f380d302721cfc13d8771017203f40c181e29a1716bc6854d77840632626abc4d509a60212201c225080535461118cf49a4b06e41df843488070874412425f8806097c48b47798c36025212fc40312b22384027892f07e61de412f89a08ef3100c4708c9f0ef134161dc89fc9a072f443634cf192be034c0748a2917012bb64ea8a1115da1e4a676c6bd12b9336e1ab8a4512b92ffe35e8bfe995322e41d183c5036a23c4370833d0526152c6024403809e100c46e88d5193e1b1c4ae85f312b632a442381ef146133461ab895c996f0384100880e980b0e64602839e97ff16cc336c33d17fd100e201866d18a131fe0dc83c3086931466078914915f159c29485908cdb19b4201804f120e0fcc457891d13c706e44f1435794aa12041ab48af916622bc0748c4189ee2dca336c4030cda233a597c093085119b602784030cda22be5a186c68cdb) (ReplayFast.packedGroup 6 0x1aec3738aa3117533c629689e099db1a5419d8759095d013e310804e976f0cec5db4cdb8ae2164a11fc223047d277e1f3881513be31fa66ccd7316791d16126874499a32c3c4f4882a898313045ab4cb9843a09e265bc55b0a9a025265ac2151931320e53c820719050ace12082b2990729e41098c82940b28144e449d7886a275c3c94ca9842e32d2210c6bb049210841bb49fb995227ec4754ca9877e0ee44594c8189fa15f42904c659272247a567c6a5159d315e4ef86f698a32f8421a4c4589de199a5edc6bb163a2f6a612c329065624825f4c61b17d11236036848c8aff15fc38f4c0b8406082c5ca8900980f106c1b74bff928a0f9c4974bf987ce24d225ac4b5002e280a5f1c1a10a8a160a5f0cd4f0f9d2f5e4bd8bd6940b03dc5024bdb8e5a1c7c38e857b19f128962a28a2497af259443a8a229547181438e4a8b8c2a1bda270c571092e138219acc070da2262a143c335050e015a427c2010ff11e8e1be8a8b00de28fc5518a2f00a229c454b827f02061e8a2abc6d1108a213c0b885570e0d2d462358b5097ab16f40b84bb39236120448a4bb193921eb44e189d514221f444f34aad87860eec48e49e79aae2ab43518433086a06dc0d68bdb137108f65dc88e682d70d641ad823d0476279a0a1c14302d52d0633a85c295f72d0457d47f1920208043f887f897330fdc1fa89b896c71b7445a4b518c4e172a307c6150c1e1fa25a2c6e911b12bee1de8cd5042a357c42282f715f61f54612477b842a1dea5a0c3f507ee0ef466a8215108a2bec3ea87b7087632140d74b3d8c4e171a59dc6eb0d312cbe0d980d916292c8e06c8926963306cc06c83bb16892bee66a82ff108a1d2c3db8c848433082410b8215077a26ec4ee8347144e130c645832f04312bd607280ed003526461f989e290431b4401087ad1376284441089908ef7184c3bd4aed8b5a34c2040c46f156a02046244ad394e22b82551c1cb198d2a562d58c270b8e008c01fc03f08b92a361be806f095a19b43d74a8b80ca11cc62b4a638f6e320252dcc670a0529465088d26937f03ac4df4a4d8da20ef450bc8390de520d607280ed105d1e6e2ad854d0fe10b6e19889d50f8228445d180570e0e0b6c2fd88350c7a1e6c4144a0b80de28fa501c00f0032302a0c5c187031619cc1ad483586621b6441a8ba293db050c0b649918d5e26421bac6bf06e917be35285ee8f7b1abc3de45958d3e1652279c6bf09e526c635f8c6480e30cdc03848f98d7623e21d4c42b0751237636088dc93231af45d9435787820d5a12fc3bb04bd26160108aec86033364180429580420a521bac37906e925e60108b188bdf17bc36247bd87fa1ef2201c3c7080525d61e98a508b7f00242df45958d7e16524b5c6bb1a1913ce00484f280e3336403849278042249a49cc0210d91243e0048af491f30df452644578d1625aa0b3c6c102cd043619d810c8093012422b40ab866e02aa236c0e508d90ea60b183a88fe30f4c3f848f587862d4246ec37b1ad5140e34085028bd71aec2f548cb83b2343a3c9c0210f2515a63608568916b154459140b98d3602e2445c6b91b05221e35c8d22910b1aec56940238d7e008a43dc5b711f121c63168d1c85cb1894690409d85ca0272436c32f068d029e02681130141010e02180a690cb1b0455141bb8c5a2a520d7c1af037520d61c6824183d609023f8cbe10dd2005a32ac6650cce186c32a415194e21f4c1248278821b04340a880d08fa729c45eb80a08f5f11fc51f47a3827e09244ff47678c160a3221bc3bf036e0bfc21b474387c60e62336c6bf15f5173e0f7801a8b1b18a4333456989fe044429045578c722b0a22acae50ddd0c066728a7104ed0ae622d84550b8625b202cc6eb02b222741cd404f8b5a1722013c027123e009c4b0804f126e01644d7899106521b2448784f7057226a45de84030aae23a4482830107ce25344ec89ad10922c1c52a810508e21faa180c4f70ad10ae634f8301057223a22b4c79301e229544ec89ac8aaf1eec4dd89dd19321bdc265c5bd0d8d100e4fc83d58c2633ea1abc7750daa35f464443019116243c27b878508de29ac28685cd01c608743f542b985722ef44d442b98572241444586c9121e13dc3c2846f14d614340718a630fd50ae61948d05154a270c2f985f1107e26a44d6846f162e2b1202cc02700b2247a099c1571a2602060758a6a80b3013c013893712c2268c15c80590aba232c180887107ce253446581b90d3a222c27b806f0efa02044e187d108760bcc1ab80e3152e2b840998a55135a27644d4821d1a150d5e27b869d0a961434234846f19ee26a44ec8c531359020634e8c991392080c069854b0a1a11a42378cf71352020468843019346303436487cd0f9e243c4ea89bb09ee1e4c64c89c901e2080c0698a55189226b44ec89a88573009c4d1804f10e223a449b8c9f154a26b42f98b3d1351097e3ea87b708761d24180405992c20eec2ae88ca804f009c48b802700b226844ac804f125e097c1de82b9133e0d5c3d687cd1072326452c8aa5144e16f4157899d11fa1a7c4f6435787e627545088793166203c454589930a221b2215cc3bd05721eb441c89c9154a289c06985ed0c16344c4ce42b98da22a9414ac3f313aa28443d78bd480b3009c48b804f004e24bc4ac832907e6097c03782b9128a)) (q (ReplayFast.packedGroup 6 0x14844cb412b8a5a04ac3cb8c7e8cb706e41dd843a81c30384427431b8dce1ae41f2857d11161c7c32d872713560f94445864b0a620a9c35c898712e2220c4408c810216042449980a112260fc41f780a30636124c463846f03720f0c4d28d7d1372333c50d46578d7218743178d670afa222c32b871e900f0cdc6be86c3951a23920dbc7030d8610ac0138589085e06b40db86d1133e1b0c4c388831102365c41c8a1116621c1c16b874f100e20a431e85f7093e15bc287847f09d6122c2a38d1c9b2f0f0c3b44cbf930e2204120c6d707561aa43638241191d0fee36b83ab0de509061f383310d521f543df87c709ae10d41ac838d030a0b4c0568263197e0902145c3fb0515364e6cb89aa9703246c4d58d93135a2e046cbc3c91b2b154c4634d938e5a1cf25b4c5530aa2231c4d580d90da20f245b44aeb8a56265a31fcaeb133e009c31f4d9187920ec446389490ab636326c3c6cf156111d66c384750cfa1a3459e4d879b0e14f43c48d669b1f1b943718d669b0f17fc29e8d6686cf1b3c33e868d1b0e32cc6c6894906560ec41b38ab49b1b1bac3748d669b0f1f844d24d858c32189c0074a518da21da452888389b0726b401386d10aa226aa6c0c8e511062cac36389970be613dc4d286290f0a11bc53581569afb26946b5c5f31a47165c48d4a5b8d3e11bc28684f909f6348c3108a5a98a3154c4638b2f129231441f989330f4e35a619b869f023614ac4cb86c109ee11bc5a2854f0fb3151c3ec4c51836603646284c85995232126aecd5d1215357e320865e9abb1f844ad855312b224e434f852d0a5222644ab80e91a0313dc680486d81aa21b26abc06f04f9354e37b8d4b8042132a495c06f06fa1b040858c4f155e24ac09e4751804213f428e87510afa009a6a4c02106561b64416445788ae19b2698c4ff020a148a697c453089607643cc49d18db20e3c02b8145028e27425c5cb8b0fc62c3a57fc1d908a5279e1ae8359031e03f20f4c9e71151001e16c802900ae0e3c38385fb03d2031400347a185b200a41fe80051746015c38380c303ce1e82384c5a10ac615e4384879515fd349e61283449a47347441e850d0a9e348634b84b49a3b11c42348d688ca31b8c3284d1b944a0e5a68cc08118be1d6410e845e964703dc5914d118d8e343e01086a71229342e29586cc99c7165c48f4c2d8db230b2669c64719bd325e1e3815e9557080c10a8aaa992b138c24940cb81960e6a641c2a714ca34d25c2c9e913f12936277866493cf301c2a88a4d180e10ac44f889b10a222ac368889319c6154c379888d108a0e54447824d13cd29364498895180e2e144518551065222ac52683f30d462754508835b0a222cc25eac7ad10722f541a24a4d949a22aa5c2cc070d7a120444a83f30d46284c50380f10aa2158c62d8b851155301e3818c070f4e254435e8a13140e0694621c5390b0914662b38518980f22942408b2b11452ec61dd83f31761279e1dd825d0a8e15442a788ab06aa1b443798839108a275450887d50f6e34e44538caf0d7e22541f98cb513cd2dc635d8c069683082c194823916e22802267c3d1099d0aee2a582ba96670cac10a83ad068929a61e98b55051e3522527c021112523d60dc83bf087520763098abd108a20fc3db8a3d16820d12401c37d114a0df44ec8b2b1152357445143ff8d760dbc59c8b1c85b30ffc1c682d90e0d1fb648587e180422ee2338c6b7166519a630581568b4f18d431080168b2f008436344b3894e12cc31b42bd87420af41cd44e18d76169a095c3c30a5a1e5c64b82d50f4e06f43648b2b0cd223d433888451086134c0c9875b101a04ac2cb80b1073a1d5c40187ed09c11e5e3e789dd11ea1b2236ac6a309e229a42d046538496194a348c5ed0fdd18fe29688a88bb71bcc37b86d71929168e4a2852d112d045e0cb811689d30c7c5e781df13e22f6c3488cd286a706443c942b383b635e4013411f89d2047c4838aa30e5a24ba08fc11f09d21cb4687411f8e2e1aa4274811f0e5a29dc47e411f89ee1ae435484e90e0610ac08d872d07062784296897f10f2245c1948b3f07de2ffc37385a30f5a1ecc4ea8a5d0d8e176c621869506a62fcc08f842f035e0d743cb85f5133a184c10a85ed056517d62ad84f7168a153425a43538d521c0c2d186c713861f4421d82ff06a5176e33f869f133a17b45278d0a8b4732d464c89c91a2230aa1a9c6b909ee0ca43738c430b460fc41f7887912fe25a4287870319061d5c3a787ad138620743f0881b0fa220fc23e843b0daa0bcc31f8353080617d21a9c3290d5217b42ed8c2b04660d4c237827f0a1a014c0698b1a98871a6419f833d00361d64201899c8c7f1354621863e9a23080c460c0d3189113a646084e9125e2a8c48344e9918213a4687c6a9023634364a886c889d3230438b89e10a5a245c2748b3f967e047c0918926967f275c21a811d167d13a627b86b91a960f945ff86e70e3a1c7c321864b0afa1604050809500db01b427484690925342e678899e83ff00540ff8a250741230646089350e7a266429589e091831cf438b88c0997723ec295893891832e1c4608a3b125923065c38cbb036628ec2a988c099772e1c51d891509d6154c46080d91392270c3e8883f08760bcc65d86f699f30fbc17b8c788e7b15dc35c8c350e792a8e29689389177) (q (ReplayFast.packedGroup 6 0x14ac4f88203042e082410a873f12021dc418a828100a6365443680d90366272421a8127031e03fa4f8c91b115200dc4cf89f106992aee48d88a9006e267c555c02118a229a64d6872d0e7a29a2019c037133e246c0198a6d8aa2364a019c91b115200dc4cf803313e303646ca4033923622a401b899f15560d1c49c87ad0a5628444cb803312662e04384c0370aa2267a019c8a90a56265c27b8a6d006e267c44186c1157625243cb87950e1227c42068249176e2b2c01987f88f2f22a429589970d8200dc4cf81130af21e5a384c037133e246c010888308a22f3458f89ad09da1b643844abb915214ac4cb86c114da00dc4cf8883080a33bc4f88b48955729b448d8329065624cc4a484051692246c1958949065224cc4548037133e008444189f119de1b045344a6d806e1cdc4cf4a6995d61b2250ec06f021618cc5438d78800f1b640034a098c3e1e2243fc50902810e461ed8cfc86d301bc1bf828080b30cac1d88344807308441e386130be62d7a01bc03711ca35ac02c4037910600e44ae8369006e0e8c18f887f12921c341c8487f806e246c1d783b118391c361bf8d2e86bf152c5f541438d722b8c3864037828626ac01b893312360da401c895d063e01642db802106be22a41bf887f07b6292c4cb869d09ee01bc3be835090ff0dfc48d832904ba00844418d2f0896114c4a481d91af22b8c17589ad0db20b6c3d68345040609e20a1c91b0286282446380371266246c1b483290072257418f805906fe0744653887f08a20f646b98abb1201282601b893312360da4194803912ba0c7c02c888314c222a4201837f120221fc40a8949079a34ba43fc91b108a1edc1a2820318d50da648d803712660ca412e80590072257401087350e5e26ac4d686d106d2057c48089ed05b6252450483cd10fe231a504c369006e24cc48d803912ba1cbc4d6873513560ca402c8a6111522554037837f15550b6e1fe82da93db00845ea86c690ff080443f879b0ff10da601c895d0e6a26ac48d83a307620f241e38949118e240410083690ff221fe641862f0c3a15346b3436992360f1c48083c9118e0ec44a48d9107462574441815518ba29a4203840901ca25d201bc03707210afe27780930cca326c6224037807225741bc891b0042220c01b8411163e1034159806916720da409f4037910600e44ae8379063e01642db806f05022b8453d8d79089200dc05f8cc7014100de15f8037045d01fe1e88cca80b3269403f805884e70f3c202827282e7091465c407f8072257448d807f1356189439a869b10fe133c46383af129101fe1d1803912ba246c44183c9078e0ec44638901129208040b9807b00fa01fc3cc87f91b1a31720b9c88312ba18a418c817304020b3c11387f902aa03940c0417396aa29a41478173059521fe31287350d36157c1ee8d970e01016602c88c7134a0e44074891b0d3e00845258d01132d0e461af88a882670cac1c84059934a246c0a1888308de0164312813280b30164472846f06361a7c0b185891236220c4d586571a26143431387f189f2158232bc69f01a603ac1a68a6b13862d4c2e3431b9816246a02cc91b00722574441831b0e6a1cbc4d589ad0da2298402c86f3115214a44228081132e1edc34f846f09ee080c504431b8072257418f891b11060c6c1af88a900de195c194832b1266252453d84051af2114232bc03912ba0c7c18d835f115201bc13f823319ae2b843fc82810406246c01083450f5a275424189330c7f0d740788a56890701bc49e435f9546246a18dc03912ba246c1bf8143954622a202cc939123500e601c842b1236294c1dd8b968073016401c8933123600843648b2b0d8e14b44cb88a909ee059c4728d810be624044d282fb0d3e11bc47a850d01d2231a02cc0391266246c01087cf13761b2459586c70a5a265c45484f702ce23946c085f312022694105869f08de282201cc91b004225c4440832900b200e43e687cf13aa26ec4e48c990d922cac0698029040614b462488a9134a0d7c65a820911ca240418a806f04f608cc1ac835d07e2030c5e44059923610ac2c480210e0618fc3644039935a00e45cb80390e4e1b6c34e891b004206e460683e507ce25240dd8901168e239436488830a5a14a445489970d72333c037871f0c8615f46b38d1d192900e648d87750652261c4b88883110226ac02c88c70cb604ac0dc8c0d115200e45a382ff08060c0c4d2884501021edc6bb40399102261c48d89ab197e231c0dc89390a52265c1f783e5025622a44a486e706520d3c48086570636050c68980391afa080c47289b9068a088410d80a50f6a1fe4266833f13da21fa0a1c91b01a603ac07183470ff21ed419e8293099a050c1d04039920226ac463812b11520bcc2c489871102344c6be88e5137201bc051827b09060b2401c849309c6158202cc91b0042016453b88a880b332fc4a4891b01d201643f88c4901c226923f8c91b1656265c27b80e1134a1a7c50e8d1281c30ca4201405992360084480805914da3604595822101c2265a02cc90107a6220c03e807b00fe1fc450f805894db0f4c07488830a9a29b456b82cf0c5e18746b34a0b8be6282c4724d9b89d628aa6ccc54f1b19365e36f86dd1acd35ce36b86d11292102c4d64ccf8d721c72546c453089a103c3ca484f8a1a151c6b947978a56) (ReplayFast.packedGroup 6 0xca2f3cb910065179661880328bc72a9c01945e197a600ca2eecbc3006516ce5bd80328b631e1c01945ab966a00ca28fc8470065021e04380328a0728c401944f194aa00ca128c2510065095612a80328497092c01944e98bba00ca123c2470065094e12980328903120401944c38c9200ca23fc64d006511d63208032882f193c01944038b6600ca126c24d00650e1e35b803286ef1af401943678d7e00ca12cc5d304b1096e2e9825a8637179401942998bc600ca0dbc5e70065059e2f08032825b191c01940ff8b6200ca04bc5ab006501462e9847e809b102c3738cce80970ca44fb82151a89004e2f88aa08023036c630400981fe025c028801300120134008804b003614a443b8a130a3e1ae4621404b80a2012c51f40ff9272218201bc52b0f4d00ce01b899f0aa203fc4ae8037133e1cdc48d89ab025a00cc0ee8547036e0a64472837f063e059c228813b12660f946b980f10de61f8c3c94299836e00dc4cf854f0a8e359c48d80210d8e17cc4d286191a2506de48d89ab025a00cc010888301a614240db88e50d8e17cc4d2831b0cad06de01b899f0a8e03fc4ae8737123626ac096803303ba0dfc18f84511ae61bcc42287b702ce2724499416781fe257401b899f0066077439b831f06fe114444184e9081e059c58f85870efd057e1018368825b00dc4cf8a6d123503fe07f89a5025a240431487091356246c0db8949006e267c4418b0f19a2211406987b70532080c67a8a5a81ff00cc01b899f0e1226ac0db894901fe01bc65f893312561eba07fc5b701fd04b638489ab036e252436b891b0856294c0af89a5025a2cca0afc15f135a1c244d581b71292246c1958037133e220c65f89330d7611d43968bdb0a9e151c6b3864318260dda0afc91b036e25241958709135610ac5298033006e267c02f815f197e23944d287a312650bbe10a881c8503184c3a986f513f906de01b899f0aa6246c38489ab0856294c0198037133e220c46382ef07ca06dc499841b082e10644d689ff01421b441c386d4836f06dc177842b0e120f8c4638883070e130c1408403034e26b450f8037133e00cc4418ad709e21dfc5bc87190aea2e6c6b342ef88561c240db83e3118e0bbc499891b0e1226ac01b899f098635f41b38403135a1cb43cf8a688987239401b899f09862694111862908ea1a7c5ca850319ea17242a386950cd5130e384891b0856294c019811b006e267c01089711102130c42287b71392326436386c901ba035c1048a0b0e9a11fc3fd850f0a5d130e38489ab123610ac5298033023600dc4cf8021130e25c464584c30d8e1b24505847f0a1e14bc3fb87910c221bda21ccd5319310bbe0198037133e0cdc36188c7006e267c177872d080626b2177c91b0e1226ac1b388c71afa00dc4cf869f080626b435d82ee88071c244d5891b0856294c58042ef866e2e745df854f09690a76373871d0e3e0a743028399072e0cfc512429d802a0cf4512839a836f231c1778901036e00cc01b899f1106153c2a38d8d1ace100c499833707320a7414f860713fe1c244d5891b0856294c0198037133e261c4b88881173a26b43b48845072a23944f988070eb21fe2201c7091356246c01b899f0a9e151c6b38329080634e44d241b7923600dc4cf888307ca06dc4d6841b143e24cc194854f0a8e359c1bbc91b0e1226ac01b899f1312100c47289a50e5a0c8432186190cbd06de48d8709135610ac52981b685df0bbc01b854f133d0bbe4638037133e0bbc1c38439135a0ddc1f98933173e151c6b34439806e1cb44cf438787ca00dc4cf872d06ef1c244d5891b0856294c4d681b7836e0c263e789dd0ed106de48d8709135610ac52987a700421b1c0198435036e10ca177c309070e0ddc0198037133e10ac48d870914a626ac010888307ca069c56b82ef03b6151c6b38b79135a360c36a42ef910602841778664870f00dc275899e86ef00dc4cf85471ace1ec414b8d1a861300cc01b899f11060a0427585a113fe072c2a3828f0f6227941cb4281806e267c44184eb0b42151c5408b5684330c2468f403380661c244d5403380662aac1c3825d0706257448d88a9006e267c010898712e2220c44083bd0502231c06c81b315762694648899709ee10e439689ad162a1e9c57d89490f2e240453884eb1b320ddc051821913861edc3e88557173210ea10cc1b301b20ef4436834d195208645fd8b0486ef0cdc36080a10492105c1478377074204444f2443991522aac648899709ee00dc4cf803307060e1c441873d135a1e9c3cb84389577246c555895d077a2aea555caab135a00cc4548037133e246c2a8855316d226ac46389330f4e03641bc8cd111ca25246918d690be62692555c037133e1cdc48d88a915560f94205841112923094499873d132e1ad43dd89bb16223652555c037133e1cdc01988830a9e151c6c78d670c8634ec54f85990af60e143ca8664806700cc01b899f0a9e151c69c8d66806700cc07fcd7d11c900ce48d8037133e1c246c989ab0066257445480ff15562692534c47f1b3503fe38489ab123600dc4cf88a9004203fc3688a6881ff1c244d5891b006e267c6c988a901fe0a044638ab113e3036401084cb06990a0601b8553133d03fe019895d0e1226ac48d8037133e364c454802112e2220437888450faa1edc3ad886d0d92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1044202840d1356268c4a28a0d01461b6419583ad15020e3c1c6828707ba0a144618505028a03741ce878f0386274a020c73506f6238434e823504da2674115804109f6038c081850d06e211945228366808301042328a5308e2291423a85e5003501061bd855d025e08cc14d826904d6006c179805301d61144020855903b2020a097c37b0d3a0dbc0978c8c85370dec119824f04d228341798450825f0dec1b68107025e1c2c37d41fb8d0e07ec1b7426d8c4a344c237815701d6258a11ac23511c108de47086cb046b17c440e8bd083fb1a5c19c833b0efa006a0c6c69d156606d44a2832707a2101426787e51169031e56d88fd13422a8413b88e1125e0ca40da89a11542256439a89a115422b6c13b88e1059a000601087ad13aa26845508959193e0a6c4a2823715b623f41d687b314ba1d543e08329041621e44b4897f03fa2e8c00283fd0db208d402b838f05060a24063818d06d6025425b855f118605244e283431446207c5f6800105fa185c2f9826c86d71b7407f84750c1107f634e89a3138e0e1c170812d116a337407f85e314b607f4150429b8d3a1b841e884cf1aaa1de20dac1b513f909de1b58a5312b22b741b588fd04ee24bc58281b5878a06d213bc9590e6a142437c86dd06fe1a74380806f087a21fc09e8a0d088e040c124829b007e09da21ec37f00de21fc506843d088e092432282f08df30dfc2fe86010df21bfc0378009198a28343ca840d04920bc2582c02111fa2b8c58086c686d723f44ac8b63116a157446183c506d624bc5758ae30b2e2c062f6878913392bae56e88b495c7182c30f804b13392b7639a831f0c3600ca282c28712b90dae28288b506fe1a7428680e301d6006c2da83390d322b7420689ab06d62834034813e95bb0dfc5418107025e1e5437dc4490df61142282c37f0d2e1a242828add028201a44d5897695bb1a2434b8a0d03b210344bb4adb93422a844ac83db0d3a1cd43168b630e012b4e19583af06892a864d08ad315412b5e32181a295a72aec4ce86250f1222d2562c99d157717b42cb4aa1934210ac55d8939004222d436e86bf12a2009c39383871541008e011801a9577186c45a4aab902e265a554c6b70c9e265c553c9b1102d2a8609681a2884b17b4171c38703471c7438d865f1616069c4cb82e3133e109208ac1150346065c2274a978f320e6a2f3c5ed0bcd2a56540844b081a2832546c5ed0c9902661e28098950b0dec5e74a8186f611342298323135507be0f7850294fb041c1b64a75867a330a538c37d049a355a3a4c1070141097e1dd87b704be1d243b04a6d84a617945b3836e94d70f243b44a69802a0a4c1008c0494b713dc1bb869894ab1abc1e38171107221144ea87b70f26272408e86c8801300245464129801204a250ec00914391c36004870c828700240a146578012195a159c0090565294e0048d1c947f002456e43ff80120ffa01fc009007d28c60048d18944b00246764a038012280a040c0090101287e0048ad28fa700243e94881801222020a8c00902a102ee00480ba941b00246bc4a0b80123292403c009100d1fe600487f892d700244b5437580120dd23cfc0090f3d08c600482308f2b00243ca49ff80122ff24f2c00917ed27460048bb48bf300242fc46c380121b0a4e6c00916a91936004864c936b0024633459f8012167a4d8c00914e10576004815c913b002444e431780120c5a22ec00908b9118e0048462895f002425749ad80122a5a258c009096111860048460860f002418349ab80122c7a4d2c0091501267e0048b1c932f002450f498780122b8a419c009106525de0048ada92df002456b470b80121c2a3b7c0090edd1e66004879892c7002453540a1801202824aec3b313a124ce5a6810b06f62d62255c3c5095524060228c0882f705ec491484f80121a44417842b09621c0c351895d004d1a46348890110611a46402893900120ef4010811b08c6117c4b1896f12e2213c49987eb0d821b443b48a071072158c50887050d8e18e434886d492e30024230845f12c632f44b7495d8b1222d2480c8050042046c48086c8891b13bc246484f801212c4230869f109e154c077494981b225061e489c89267002422e846108be246c33d855301de143248dcc930a4524062a889628ba7192c2098720857f174c15f40339abe00ca472ccd30065194e3298032918f309c01948a9980e00ca22bc4570065138627080328ce319c401947458e8a00ca441cbc500651d763ae80329043208401946558ba61952440ca95006521de67480328cdb19b40194101820200ca430cc6f006521264e68032908f328c01947298e5200ca030c06100651c562e98714903b359401948179b1200ca403c9b500651fee6c580328ff329f401947f7958a00ca3f1cc59006516562ca80328e1f1c3c01947af9ade00ca011c02300651e8e583803289e713cc019437586ea00ca3cfc9b100651e5e59480328f0f25dc019477f94ea00ca118c23100651d4e4a080328e7b2aa40194723909200ca384ca0d00650ac615880328bd317a401946f5950a00ca170c2e1006517e62fc80328dab2f2c01946c396c200ca35fcc5300651af665780328d6f1c8c019466b983200ca2b5c56b0065193e65080328c9b205c0194649969600ca2cfc59f0065191e61d80328c8330dc01946079a12) (ReplayFast.packedGroup 6 0x124a0c6c37d00bb01bc40340438226004c49786bb0062010c02e837d049a0dcc34a84e08087044c018811b002624bc47e800112fe25a443c879f11c208ac119819d12b2010c4a286e70836044c00088fd002624bc018879f11c208ac0c6812d0c9207b41b0887912d225fc08d8233033a25643768043128a09542f286bb0e4a2f8c1cd83a107c60a8c51f8b210c3204e40358489064a1982021c2fb04160f1c1958ab313121ecc4e183e907d61d543e8883f04ce174409480430c2a1ea20f6c6bb06e21a0c34b877d00f1067635d837b08222e9c3d7418d890231f43cb411380622b142cb85f103862382036c5f10b2d00c6009892f000223f41e3893912a213dc01888e1041601b4237869f0a1a034c1a689c3107e063430581570b9631b4699406d8002238410583c7133a2f443098b5e8063254401889c3107e1ecc4e588a500020f1c089899d0ed2268c58b895109ee1a7c237850d0d82055c2e5878918da1a540fa8971019215a464084210b02025403680a0831b1bdc0004113800225fc4b488790c2608541468143090225643a28afb134500c636088a500020f1c4bf896910f200c44ce821516660d344a280d9118606744ac8afb13b2268c2408744806313dc360800108de1a7c28680d3068e20ac1a68327128a080c5a28ab50b961a3431385f5012a14e42b4852101de044c01889b102a20d8c13d4143849a0de418f8b391356115a090c69f0c3216b45a28aed0b8e13ec10e803e8027004c49c40f3898a3252009c1210d3e063400988e111fa00041e3846f038622944a884f70a1a034c4e489c3107e004c47088fd01e60f941a78001078e1bb43b489a30d72047c4ac831f0e5e2eb41368b5709ba050c27186e30129070e237869f00de020462f821d044a01444d684f701c614320c6c01311c2048447e8001078e025c49c818d13461924096838710ee1a7c3ac801b09f62ad423784810406143432b8950831b23f400083c70da22ac400988e101e60fcc4ac831f11fa04841948001078e29e41a3820306d207b2090c8fd133a0384000401384ba004c02ecbd10b2d004e47e80f30026025c00083c716b6270c41f8b1702ad004e00083c716b61ecc3aa87ad13aa082c194802112fe21e42f8823900262d04135835d05fa0bd4029818f02421d5c3fa818c8007017400189e6831b11bc297848f0a1e01420b5c0d9140905162d7846281e70ca41a7800111fa0f1c01081c306b62a3c119823503fa09a44ce81450406084c079895902d610cc179827904f601bc1c1416b80020f1c3e789bb11820d1a079c00100420ca41ad8a8f03fa09a44ce823b046603c44bf896910f20c7c13c827b06fe22946b080f302d6264c3a680a3031a268c52a860b0c1e33d42e5853108d6121c04a85230d022bb20c6c72f0d72261c13b86b90286028434785810a41051600088fd00420ca40e1835b151e08d4119897f12d221e453c89c30fa220fc0a28959031a1b2213bc64b110e09b6328864b17360252134c3c70c26012a0c6c001063e0f1c0c6823712a21ae44aa89a2831b000418f89c3107e0f1c11b8951031a25146c387690dee268c305872f1a8e31140a1423786fe2cb20fec233065200041e38021046e268c0fe89c314020d1c3648203023a22944f7802683fb20fc0fe4237865200044bf896910f20e1c1158671133a1a344fc89c30fa220fc0a28959063e1cbc66485f8846b070c54782330652000447e83c7004223845ad86b3138620fc0fe89a31a0608ae04b867083fb0f1c3b441c393aa1f3447e80010386256419487bb137628044ee83c708660abc37b41c38652000447e83c70f7626ec4fe88e11402080c4fb899d068e070c0f6c8a501b2230c34f8aed196d070e18f8368836b0e1c096871c831b2c3c0004145878e10cc21a8cf9015a061c3a78c8b0c1e1bda097c8c30f3207542048407079e080403d812f030225d41c9853f00362df41108836825f230c1008af482530ec44e040018002245a092ca95018f0724385407f890234c2020c12d0e3500064d0854b000100164c3857f014100064d08aa115b623f4020807f125e001447088b509520ca44ac87350ef200040da40b98c62181a002c9590e6a0012041c61f0fed00164ac892f0652229434e8021063e020c2ae88c3078a03644e487ad13aa1f0440d86cb0a5622d456e8ae3099e1e2432f8945133a18e432185a50bae268c6a4847d07fa1b6400287dd10d203cc0a4876281070c7c041899d0bda2baa041c6250cbe22d4580847480ff23f44ac80210106238468684f706f222940108735063e04a403f88c3128a2c443d6881b116a08c436e861b0f122c04622865f133a25ac31c85a517de11ec2eb408381061a5c19c833b003611c412e869d004222d4286803b0172340a041c9590106097434e8021018e1cd411b895109ee1b0445a86dd0c361a643808603088a197a063c20b04ba22940108735031a1eb43da87b3099a1d5411b8951046a1b045d7836f0e1608cc225845100fe09a413583dd0356251417e82f5024a230c43c896912fe22d437f89d303da00ca041c25d114a0084208840d1356103c2c28735064613bc11b89510a5613dc360851d0caa1902020cadb11fa2a844ac89a10d3a21e44b4897f023609dc470820b018e1cd40c687ad0f6a1ecc3e084cd0eaa272c0fe804107ca)) (q (ReplayFast.packedGroup 6 0xd7406d80d505c208ec0a6426d8d7215f4136411d90362754009802312b20c441ec804f021a113c4e6811d133a09cc4d1864b0ba6274449789ff0d52000419886d70bba0bc42f685a5046609bc41685d906ba0fe416385130c3a264c2be809484e700040118959009e004c1ec810d122e27444978311089e273412e811d04e6267208ec2230c520b1c174865e821b004c08e82210436006c00f88a5004625641ec804f13a224bc19883e50002043448b820300b21eb44ea86b5132613fc010835b01e21ecc4e58a1104462674188825d05460b2c305862f0c3a0a3413980950e7a15f44d142a3802601ec16189870cbe268c31c8c2c823b0004086891700420f94011895900260f6402789d1125e0cc400f88a506220b1c3058129107221144ea87b70d920d6c08e882a84e70ec40108331031f1b5c36389ed0bda0b6a086c3e50046256400983d9009e2744497833100021b5c14182e7139a245c1d8838d0f8a270c41580d30219013e48b802312b2063c02784430219013e139804f133909ce00080210026008c4ac8311054e25a443c872f1346044c4978379137a115a0cdc72f1345063e000812f81a6334200fc013004625641ec81630622000400f842d122e0f9409789450dae0ec4195810d01a62c84415821b0f5a270c3e0883f071a2f04094410d80020f9400983d9054e25a443c810d00f6261c4d589a3125e044e19583b10dae00845878cd112aa20e44ea87c114221e82086c32b07621b5c5dd81808047245c01188a5021a004c1118080821b00842158023114a009c00083bd00260c544ce827306fa24bc0868203043608841378aa51932006c2f689c3025a19c441f831b01c6311c2428ac30ded043601188a5133a09cc1be892f00020ef40098315021a0f94089823303362a3a086c023114a004c18a810d022701bc13d410d804622944ce827306fa24bc1948001021a008421580270dce0ef455d8387022604b41258725031e0d1c3d689d509720a8a0c7c99d0002008c452827306fa24bc1de818f03371eec4dd89dd0871063e06980010042008c452899d04662aec1258329077a2a3c1ae818f07de030c1518c9900522bf405180a103362ada151c233151e0fbc010832906ba063c00083bd00462294215825d00260a9c4bf887913861f4455b81ab147e066c21d81e3014626e2139c013062a09cc00080210856008c4528027077a043400982030436088400d82a3125e0ca464c87ad13aa01bc13f82330c7d0a8e0818884821b008c4528235000204344a2801312fe21e413986c706fa24bc120829b8bda0442139c023114a004c18a8c6a84d70bb412d42358042245a086c001128a080c48b8059138620fc1fd40a7867625f2011c0130236029c11a899d0046086c110801b122e0a8c010829b0d921b1c4a885ed0c8d008e0538013062a008c1e9826b0545008e011811b122e008411a899d05361b2436389510bda1e1a011c11b014e004c48b8021046a267408683d305361b2436389510bda13dc2408d590c8e008a086c0a700260c5448b826b04e60432151c01304021e6c00d429b925e00041de802117fe0a4659f86c8821b004c0008cb70c3a1b4c16382cf15ea006c14b829100f605e427d8a41128a02840788b0f021a20e44978bff13aa1e4a139c0a700260c541358001122e0ef41938a75128a1b5c65b8b0f0c3a1b4c41c82c700361f04141833b17fe0e32135c01300fa34d41628601196d08d6053804f8d3e004c111804f196d029e0098917014e2aec088c23f1339029e461891701b200041e18bf30236097400982a712fe21e4053892f12722c644e4895107e20fbc4e184f70fa213c421d80f1137202a459240a7922e004c126826b128a1c8c11a8273014e088400d81111922264a139c5b11922190211ac11b1272021c4a840a7849a245c010811b002603c411a805304f60c4c18286c9014e254211ac8c3122e036400083c317e62c6c09386730eee26ec4ee86f10c1627c411a426b9186245c06c8cd1000108d6463899c8027004c48b41f5812e055a0e4c36719e5044e20182470ce1010e2f6806f0e5e0c7c13f88170496261c3b680a0806307642cf401391fa000401083c7002624bc01880431346009c368837b022607244ce81f5157a07f442283670ff61edc56f89ab128a232c069834a839323f4009892f0062010c4d18021004e044c1bd8235081e0db40e488e1049a28740288c5e839300c4009892f0042010c013837b11fa268c0898235081e0db40e4826b04e50a16193859e84ef04fc09d805301a6099c3ce834c84e702045ac85ce846b23f40098031008624bc4d18021004e044c1bd8273046a1fe43948b59003509ce47e80130062010c49789a30042009c089837b04d623840378a5684d7327c009892f002a002c47e80310086268c010802702261e7c114851e822700040818107022607f44ce823586f630cc3ca817319ae006a0fec3c70bda16943bd411380021b44089819d03eb267400083c711c22f440f6c5b91081044e08380010da20f1c376809702261bc442287b7033a2384105834d00b21a7c06989450e1611bc659850d04e61fc20cec06f06e9044e04b8668808700c4009892f11fa044c0218001020e0634470820b078e06744ce8bd1050106760818107025a179400d8065045611cc12a80a109de) (ReplayFast.packedGroup 6 0x115419a432789ee009c1bb831389021472182c02712210bf635c819b18690bd612f866685e3066c5eb42ef8922123c25f800e85cf120427b85e114a61432041c08312210b86050870b09861992140c20b05010b661e382ee83171b6416c411f84ba047a0c4c18903150b6e2538cd8824b0dec09242cf8d5a1462166c41b11750b263578c2c80130de400442c7877232d2159c0930565004e39a80128587162439c41e38b12078a157c5890ac10ab62c48584854716242c140018b4200020edc1db0001077e0ef80008397072c00041cd839a000214dc57300010a362a4800084e7151c00041dd83ba0002137c59d000109b6276800084bf13ac00042358b36000210cc599000107862bc800083af15ec00041d38aea00020cdc5770001063e2a7800082ff1554000416b8e5a00020b4c553000105360e9800082671cdc000411d8aa20002088c7330001043e3988000821b075c00040d59066075c39789cd0ba61b9c664868b079e075454b864b009a2f8a05cc4750f71004e39387330025020e04188db004202e45dc89828173009c40e40b58d3602e2041c0b50d36009c04b80210aa2000453b889f08de28c42ac854b0106005a05bc019002e003c3e540b58aa2000405b892901aa254c086893f07ce02d46b6855d117902d601387cd13aa2a3c3c98b2b046602d2086c55101aa004c01386b7021a1adc3938aaa821b107c4d840d581aa24fc086889f0aa20004013864d1a56263a086c3d10e6a0c7c38640d5816e24a42a88001004e134c326831f131e1ef46958233046e227a05bc0270286009c12685510002260c01080130db61b24525852d12f61c9c4b58803167102d6078808712f502ce1bb8481036d009e0108027137a260a013c06d004e236a04fc31f046d009e01381c3113d009e010802714ee0002013c11b0a9e1a7c2378d9b0f4a014427b85530fb1004e010800114ee004a00fc55b098d004e0108027002622ac456801f00a7282415d401f812a22a2009c021004e004c00f88ad115224e4029809593b2229a029c69f000226cc27b846f0ab6356c286854d01a605fc41a835519a235042d1401f95460002009c6ed1452000401080270d9206a400f804f13d2004a027ca610ed222b200fc2030dda28a40008021004e1b240d4852d12ce226c428889f11321da44f183f5037207a442283f704be27643ea878b111e229c32d823f1892224406982ad14dd004e3768a2900020084013852d12ce226c428889f113222343b489e307ea027c0f4884507ee097c3a587d5111e196c4ec82ff114e08fc4484005890a1432000c00100262f440024013803e1dfc009404388de258a006c015001a03ba012c67b1919008e1d584d6803f0004619401b86260c140504005846a1b1a000c04f00462564059899d122e0084000837f00861b1a000c001004a251400282030026245c02c87b31396008410d8221003602cc4ce804f00462564397801f11860c4405a80530bce086432f86670d96028432184e312a2043c04a86b9190102d66228767102d00160098005004625640128945003e230c188891706d2014e3058001076e1b5c452816916210016059899d009e008c4ac80130622179c00286a10d72014c1bf89510d95014e009802312b2013c3978053130e245c00286b913261aec4978001003e230c0128945076e0c4422881ab18d622944a8816a80a7013c011895900260c443978c44800b013c01189590e5e009400983110432197c333864300a6001427180948167013c01189590e5e00940098311044618a45ca858d0432197c67a84bf0c8602540028053816602dc1648ac704f500163728004809f004c08889171346007c4618001004a251412e804f125e1abc19883b7031d013e4d1802312b210c42f68142804b004c011895906220f34012872304360a4c19e886f058e268c35580130d8e17b42684025922e008c4ac8013079a007c0278053080a0cdc1bc80b501aa078405089770d0a009206ac197032a2ae205ac02312b2004c1e683790622101422583370cda02d40cd8013159a14944ce4053809e008c4ac8013079a0c44029870d141a110c14780d501ef130c2ee40d5804625641bf802100261b1c2f6899d00de2b32029c04f125e000400f88c30792229406c8329035624e42cb895109ee03dc278848101e2065c58d81e100a633fa027c02312b2004c1e6801f11860c44027870d16fe113c4d183e5080a03543cc404f8002007c46183c90042008c4ac8013079a0c440278a89089222941bc80d9125e272449c83290f5a25442cb89d509ee03dc1bb84f1090203c4507891b06ba0cfc119839b0d1a06da07bc29b002503d61bb848118e9013e00f88c30026008c4ac831107ca110420584050f32268c49780d50972013a06ac92f00020f2401088a501b227243db84ef0aad013e1948001003e230c1e4802100462564009806911962b34078899d06b627544f6401f8046007c4a28013040225641ec83110f36006c110807d058a0a5c65b401f84e6268c011895900260f64027810d122e0004188844f139a192c00f88390cbe182c094401f809e09cc4d1802312b2004c1ec8311021a113c4e685d30002245c1d889d1125e1aa40e381ab06621b5c00f88a502c625a443c89d50f8203d408e8283026609b44c989510b0603dc50285310dca))) (q (q (ReplayFast.packedGroup 6 0x13ae13888b6899f087455a44cb83b6072e0e580a0898f01bc4958c5f00a212fa216c4fb08c10f7e15383de8853076c24242f785fe0bdc18242478806091c05943f981e2013a15ec9c30fa21eb44ea8793151e03e4219843505a602b41d6426b84da1e620e4cae902d106ee12f865c819b357445c40cb819a032a057c0af0b21057632f806f15c209aa057c0af0b1d040609981dd08a103de00981ba80130de418f80090266112a004c133001102fe3098b0280cf04cc51a405d86f209340e4404f80422c4a019c6ed009e00cc4b0404f81ee241402784eb0406084447483110b2e17b41b488ad14c20fe449c404f8042132c07b89050042013a019c021135e03dc48280331a96013e0f786c70d9223a42f6804f00ce01743f54033935e13ac10888e9040610ac4d780211112165c01985ed115a01bc2b58937004e02fc4a640f7842a184c27540bf80de15ac18a87530e4631ac13d824b01ee18bc67b80bf08e2134c3d18a4b133502fe37587eb113a05740718855148202842148135057a02fa07bc06f01ee0b0c12f849109d2198207bc24b00de197c62284e90142123c3a0885508b900ce18a823f135217b407b89af002618b455f854b0066138c67b40f7804204ac14d8a3b1335017618a805c80cf0084033847109a6123c5258481133501761238101080601bc05988ad0a56266a027c4eb0c2624141e4802100ba270c3e8883f0d8e1b242f680f7115a013c1fcc52b07f103de1e4806f01ee20544a640f781c600843a98855098e0dfc4b080f7027204144cd8b2b085903de18a81ab056610d405083e5051e03da263c4c7099d01761e4802100b20d141a6894d0652036449b88ad0d8e0df442a85ed00b913ae1e48b5f13b217cc47484eb068a0d3419480d301b224dc456806f0d8513ae1e48cfa89bb1b044d58b6d13c9135630986f6863b1e5418e8153152d134e12f849289a318cc08582b314fd133e0a084cd85660282263c24b15a1131612686bc805b00b4015834c874b1dd4643830505f20fbc2194291874a008414844bf8f3e040c43043b7876e1bda25cc1d300810afe19082be87630c7c5ab4149876a2702004c9ab03be00220a3c14702920ec2254c19b0a39129e1bb84810a7512761e18af289371a8c598449592de198a0e6c1cd03be0282244c21514f1121e12f8490890b09b4000410d879e0434227447d8d72066c38f447b8cce1c44330447393621992235c3c912a9115e146817f01910bc6381842083e3025c23a8aed0f4a186437486090ea60bc40f8803e88870ef448a41ef84ba07bc2218ce308ab17c421e444782160dec0ee813f126601ac4d58aee888726a42f98ce283df108445684430d9214a44cd8c9f0d8e0ddc03f84810be61d044d487eb03de147a222c25f05c1108621087a718c9110e010891e85c304cc0ef81cd05c11086210852d04ba327c21e44418d3e2bb4293443d812e1a7c237851f0efe32cc3d28273011910e623787a5085b063c1398cf68843327c295852d07f210c42f9829b13290fe64cd829b89ee0ddc240829b0a3901061c3804086270ddc27b831285c717c417143eb831e09cc5f84241939e0c12013c02704810fa6013895c876f009c30743b1804e27120d7c027035d0eb601389b886af009c1ab4395804e0e521cec02715f10e4e0138760871f009c6444303804e0c0a1bac02717f50d8e013879086c3009c3f44343804e1d3a19ac0270ec9023e013808e864f009c3f34305804e1d2a077c6250d1a1a6c60080ee85e3002c00a822881df189407786df0dba1a3434d8017003200fc2e3412593561e32077c6df0dba1a3434d80ef002e0064007845d0b9903be346869b0c621722064cbe5002e0064007884e816f058c077408d80321e0a045c125150102262a08542810709b40ef800080c3097c2454027804e00844884027804e25ec52580b6804f018404189110cfe1a4c28686950d1a1a1c013832701fe1204278853916ca0324501408380c21a1c488802701fe120419a4061810602dc24e849b092a0234045808905e214a42968bd7113e11c403088db1222009c1bb80b300fe091c3e54061893a0224046808b092a126c05b82f10a522f5c03089830be60c1448843358a76294a182c0270daa10c4096898e85e324e4488408385e2227c05b849d09361254046808b01121b242948bd709ee0c1404142f194ee02da041c0b30daa120427882ed091e042448940618106262c26984d50d3e2444013809708de171c3058061131e1b4422a8ce080c3244423780270a3e025c05b849d09361254046808b01121b24294852d17ae227c05986d50f46018428b40b7816e04cc05b82f102d6263a178c95301061a8c19a884b13ba262c48883bd0ed102de041898b016e260c1a182f11222009c12f829b12f60d8c46d83610b66199c4c7860b0da20cd442589dd02521bc451386c9127e0e8c4a9852b0e1a227a1b0c083063e0c54272836111ed0d8e12f80270106262c2f982110862263c0eb85b30fc61c2c4b7860b09ca2d7a1b0c2f10106262c4d881d7131e2af457283348537097c14d84810d7e294c245434b83ba04ea05bc3430d3e11bc3d28539031e02da178c49d09361254046808b01121a8c35382f1131d0d0e18280831316063c12f800104e602dc5ab86bf08ea26944bd865d0e421a9c305898f0da2) (ReplayFast.packedGroup 6 0x25c2e641c99206002447683c9039222c20adc3c911d504a61998d7a81ab165c47540cf978e23ba03ac5f1119901c6225844d05be2732004c8eb00ea0354094890500e2056c067800882b709340ad40d580ea241403880d512060a740ce88911a56047216ec69d08de15642a587a51619035603a890501aa0a74038842b14ca0674448860b1a560b6e09982f4853b01d4094c0210251063627b818c833f17cc2f881f511fd04a646686c705b6067a06ac075120a008414e80d511de04a442287b700b2080c16e82db17190b76038842b033a29941bc889104f234ac124811681ab241403880210856035447f87a705b606745328379112234ac295811711f61b0467742db919a108464f8891087a211c16b400980e206740048d2b1121035603885f30bda035214ec075086224120ffc33919d5065e295852d11f6043c23e40d580ba233203ac2dd00e20d945868301053a240c3978411004210ac1b688ff05b606d454f80d511de327c36488cd033a29941bc812f136601d206ac62702ae01c406a88b1066e1cbc35d8cc9082206d438f829d120607fc0c7819714c2224216dc68d05b50db60388abb0f5e1a3427087e111990d9639786e310cd0c06038872f0822008433e869f036a26f447f42dd80e21cbc35d841100421b9438f81d30afa0b5e52588fa853b01c439786db153e190c14e42cd8ab22c32038c2d711fe01c4481887b0ab2152c3c48b0c80e323c447582cd05ae23fc34f8071112211bc04087a50406195c689850d0c4e13e4586407191d60b5c47f807104ba008453b84550d8d0b5e03887e111d50b36272855d13f501c603882bf927223aa10ec6e70331072e0b585b282430b7416b843280e301c4448812111fe23ac29588fb0a5a04de55d829a824301c44488137066e0484296852b11f613dc36081ca82431e9c09041958b5e133a090c9050d3e04dc46681210b5e08742f584f90881048609b8337120a1aec4668121032a0a762ac854b16190656038889111e223ac4668137120a1aec20d829d0d221b9c19b819502d6337c166860502aa1d0a0cac8eb00e2065214ec5b7044a2f7c23c88b10b962f7443d83e314c205ac14e407180e223fc26388cc80e323341be8137057e0d9c12689eb00e10afe55d88ea826f233415f88910602240c09b84c711fd04de47786d711e202ec287837d11d60cac1d3802100de04dc49e890507da27b45088d630e0e04c4269863900a211c42f287d6826f23ac010806f0d8e17b409b832111050c0646682bf112202ec595811c857f0afc08e82eb954623aa15fc8eb119a240c15f8aa311de0bac47f8cbb025f11bc27b812f0a190bae01086c70d9217b4295829b11f50afe34f88ff11d6008436386c90bda14ac3c388fa85671b6c393825986be1c02117c253080602ca0edc5670239072e1398b45031e2c320cfc5f311fd06660b581b4832f0dec0ce8a0d04b22a14289870a832b2a8c448418d890213c450381a5055905460858c4f0d8213dc639852100f22bbc43284d105d6069c48940758266192c0e68117130e1c64242407380ea01cc19883e8822f04cc0e68450819f26ac21f82be802b033c42e400b86f20db42288117032e002c00a822f02a1056e1bc840f13561e5459b413f8be219c209bc24d06ce0df447c899f0d2a0db43298748826301bc24340bd826202ec05e89190d4e041c4de818c817b041c08180bb0a1e0df403784bf145e01444028225017a145c13e4131817604c43fd86b106fa2a0c09f88050676038c52083710d7604dc5338195174104de03482b3026d04fe1be8063033104c609f815b049a092405d899f08461ac4287805106fa1b1c2f68919091a1f4c27789b102610666075813c82b702ec09f824d0d620d94124819d02b602ec09f824d0d620914124837d100a066403180eb0832133409b413f86fa04fc0cf809b039620140378a1e83970df4241419f827e06741be81cb100a0cec05386a10d76056e0718a41033e02840ad842683970df455786a10d76072c0ccc19d06fa109c0cc84fe82b70acc4f9413f86fa16fa068c06903b604fa05dc92b01a21aec0ce895706fa02ec4ca838b08ca0ffc00a8339048a056c5b8894308f616942f6830104062a4448a447b87fe0ce412280d106fa1aec672818c87ff0e2c06886bb06fa0ffc053815b007e09f2236c2a7045d0ffe126891501762aec4ca438b81a20df41c588f907fe1234028824c871701bc068869509c2014424740bb81a21aec03784bf00a202ea098c5c508f502f666b80bd1999034648a80d1098e2652068c19d12ae266c1be813100de034c0688943162a165c0d585ed198e201a098c06f15761b0a068c0d1020e0df42828131122a201c1be8abb145e2652068c37d110a0e2c4cd86a301a2141454181cb8832028403482b3027d03461be838b01a204f409d806903950346236819d06fa04f409d806901a2078c593851888db0df41c5846d01d22b9c48780a1164e1ff228cc7fd0a0a35fa0adc06300d214643fe40d186760e2c0ad80a101a2106434483708a471b641f68c1082b7056c1c580a08a330ce447c4517849202820cec06f0339144e2078a7c833b067449580510a2629ec506837d0e82331c4d6879515c1144e08180e306fa2a1c50681368a0b038c07587fc87d30a1c1f444ff80de04fa276c5390545)) (q (ReplayFast.packedGroup 6 0x21143ea8cf913aa0fcc368870718f6291c21b8189119e023c098882700a218f215ec90b06ae2cac287831d07821bdc0cbc60b0c26246415e819686af1aa436482f911261b1c1ab86a9063a245436386c905f2224c1b8807f17660e245a182470e8220121c4c6bf012e32cc29d8be686e30d5c1bb436d899600021abc5ed193e24640e188ce863b1aa436386c905f2224c18e869f168601bc28384d2863b2cac48a869f0d5233c4363831d11250cfe67c833595160d5a199c10b0cf61a0c1bd878d07ae134403589aa863b246433d8b430bda091c3d1807f08e22012185c33107fa015a17cc52d05f2246434f846f04e6063c3d28be685fb14b417e816911650bf655682fd123e2474295891509ee14b4139818f0ed22f9c42287d5093a2bdc1f98909120e0cdc37482f90d82236448c42fd8a5624542968273031e0a2c5f342f98a56245429689d905350bae5ca800885d30c6400442dd8c36290a16bc3cd00110b364b78836857f06e450d429f86fe0a7c50684130616112a159c3db00110a7e2268453082a1e52143cb110fb5026606c80988293184c0a442598176313c46f41b1836206fc19a424b8c9e0e1c096865f0e16068a0a3c3b30db221a4143814683930084525415b94962652086c9b30d91033e69588a680eb34ac449407195d2228a026c5ef119d009e4d98d0f0d910026004802711f601d40e488ea8013009c47d800911da2ba408e402782b6157403a815b178e23bc01386eb0dd2156c586402780ea0e8c0ad8009004e23c41998bc711de092c27b80cf04b234b414f8399073619ec0388153141e0e14290831d089e04344e682ad05d2013212cc07502b6009c478833311222f1c477840b120a34ac0b440cf80ea0acc2ae80ce82b722c403a815b11de0ebc475415b9162056c15f825882b701d434e815a857f01d4370815b82b6240a12cc8b111d6092c03a83a307920964481429f89ee0acc03a83a31a5a35642ad8b0d0dd231741cc829f0fad0ace341833d067e35643eb424b8496009c478873512060acc458833305d62242159c15b00e90a8e04e83988497009c09988f0846f092c11b407580ea23aa0cfc54503420a8a0cbc46f0fed0356532865e80eb01d448182dd00ea240c0cf8905004e23c447f8a8d01a901d60cf8905001223b435486ed057e065c47f86c700ea14a429688fb056622420cbc2bf033e241400488ed0652009c478846f059a080c1a289c31b0e20fc58786f711de182c2058d15032e195c44842cd857e067c482800911da009c4788c4901a633444e488ef1b0e102c04081971121067e0cf890301aa1c0c00488ed06da047457481eb11f5067e218819f11fe00244768329004e23c416485f1119a070c5328891059a2a8c16d42cd801223b4194819f11fe0b242f888cd03862244237869f0f4a189c5868d2b04e50b2604b851f02ae080c3058c3e857b01442378060833f1bb4381819f11f610c42f6807503d70ddc0c6c4a70319067e376800911da2ba421880758b6e009c47885f3119a04cc18f825f05ea12cc1d84027801223b4354819f120601d447f82bf03d6009c48283f30da223ac194859713da17b44ea8a11036a1e4c598851111f506d627b83771309009e0da8169004d06d615f807511fe002447686a914ee14a444888fb11d60acc2cb4027804e0024476807511fe067c48188b10d5206d409588911322241436382b38d7217b42f9848100fe04b4466874110ee1f5a0dac027001223b403a88ff0d5206b64de829a804f23ec01388ef001223b40d686e90dd62c34574818e835b23ec00488ed00ea23fc0cf890311620f0c35481ad0f9e277436486c7149614ac2f9825f1122233403784d304e61da437b8a53120a182c321816b0cb906b645888fb033e240c1e1885b001223b403a88ff0d522ba40da8433086a02b40d682b305a60be447582bd151e32643dd8d4b19cd0ace5dc83ac836b0024476807511fe067c48186a907ca0fcc4828bb902d623340da811f00a204c4448428b82d60bf203ac28b00ea063c58685ad02ae01d4145818f0c322c32145c075033e1a7c15f852d0a52224447d846f09ee1df4286804301d22cf41574075801223b435486c904e614b4294889111f6129c0e1807501a907ae38b819f833e004c475419f86be002447681eb120a0fcc01388ef0aba22c434e86e111e6216c380811d0746297c57481b9181a152c194859711f625e43e782cd033e26ec5d8834501ba035c0f3873b13b21afa0f5c1eb0a960b34321802711de1b84215800911da0b741c541eb804e23bc34e82b314be1b845ee87e1119a2764554402787120e9c1b8800911da009c1b2890307ce0cc435487cd13aa0d641198a110f8210ac0f589050db61c9c096804107d22fac0e9888705ad07ae19882c90316015c2fd81eb05150fa600488ed0db61c9c115812d071723fc2128aa486e30024476802706ca240c35486c706db17b416e88fe86cb1f3c4ee83fa804f009c475429184be0002013c00911da0f9c1b2890310b6009c2cb82910bda327c44888ff038623321b2c00911da04746b6855d11610cce1b2837f119a05a42a6855b161a0ccc47d8c9f0d7d0d961b281d101d204ec0828109028215342ad8b0d00de019448988cd0fae327c2da84170da90d9647d81690667002457488ec860316bc19e8698853b) (q (ReplayFast.packedGroup 6 0x5361e981a8806710e401981ef11d100ce0a68033073a26a2019c14d123e12444d78033091d133e34f846f152628c2123c377048d124608e814d829a1242034c069028105360a6891f069e008469e8a4b0bda0ed44cd4491923e00844d486c90a52266c0e183b4829b133c45684910299133e0a681ef11d224dc48f8021098f292c05d428d849a025c1b385950eb20a320a6c11d029a10e621c88ac829b247c4d781ef11d224dc1be84c7135200cc0d4814d01d22e82263c1ef11d2131c49b448f82d206a2047c48f19f2023a266c271121112fe2f6812c86170dfc467428385060c2a25dc3c109a912ce51480f709cd127627b84f0848f01bc123807f1359125635186d10c72130c38383e5022d0c1e341897280630c1c19b8030838314b40e044918a5a31920c8c1910ae1123e1e085d08873247c49c852d073a14b4295899b05362aec4d4439d8d3e10e2175c3f107de0ca41d68b850605098e13182eb0b8e345401d8962811f0e74047448d83a6300a15ec2bd04fd121e428886310d6067442b43918032005c0078691105d0d4e36e839080130d4c004405580aa0022166cd5100110a9e166800880170a9c0054485854e2f1a241c495001103de07b800888fb29a4004401b80360022046c2a701190e461c8800888f71d4c00444798f560022231c2a70bb511562d38008823f0a9c08f44538f36002211fc23f001110fe15384e484030804004443790e20022152c2a5001110b64da8008884f0a9c54e44218f62002218bc31700110c1e183800888330a9c302441792de00221ffcb9f00110d46153835080f701ec00442b7856e002214bc29700110fa6311800887c7188400443e1854e18da03ec07d00110a4e149800886230c440044229854e08a2192c2a706490a8615382a085970b2c00443db8c6a00221ecc2a707c10f5e30e800885830b0400442218442002210dc21b0011089e1138008862b0c5400443d387b200221e6c3d300110ede15383e286a703bc25d428f851e00220c9c19306a50946128852d112a00841db88d1038626f449843b7993e0946294892d09ee14b444a848106ee13c403f81090e82209413383b71226094405943b78a5a2254294892d06ee01fc133852d112a14a449684f709e204241bb84810922059c0db82ed09de0282162c2c500110ed61bb807f090201bc12387411359054605d88df09ee042c1998c7302a22d341eb4365924602ec46a420f85f2224a102c329041e08141a2420f86520d144e4820f06c9010e34f86930efa010a1d9c9a7075715744624385870a11421cdc18f18450db608e89a686cb04a43a342e189020ddc0db86d5046618e45a74071812a01c4004869d0e6a0152038c11d00a6225403884f70aba22341d9889307fa0cc436c89f7130a1eb202ac3910575014e02a8053114d015602a888f046317cc164405585c2226408e8055114e293c52586c7114605ce2f6823080ab03bc02a833b09f6236415d405585c222641bc831f02e60aec02a882e85c3293c1b286c7001a22b436d872705c2229c2f686b70c9e2a9c4cf42e1801a22b439386db085618941704365801a22b444786c70be617c438788a6863b003444c431986620f9c1d586d706ca10d426b80ad06120e340c282d185a20eb2184c7c110720fea170cad705750b2652786c683d305ac0cd8040801b00343d340958dba0aea006c00d057600340f4861b0f120252006c1e90d46003414acc9d111d003645586d105c2229c56c81e9052a225423782c90d3e1bcc42287d509ee143406986c10f4a2e3c21588930612189c1aa82730a9a14f4668888d07c6003444b8c0d144a0f944c643098d3e172c61c850d0406034c5d542958da207a44498597052a285a170c52503d10b2602889b300c10a3627d842d0dea1592131c62900110986277806b092508e612f836c83431e9c48f86c90d4a1a9c6878313176615f42f08b6517cd05fe05e890680e708e4119804704c2098c2f982c90a1e0c744b6839b13522ba412f830912b604cc170817f134e05a40c7827300022d5c0d48c2f0b0e0c6435e8475034e0684004868b0cba182c68b8073128d05fe0bf80b9051a30ba184c2c90be60c741cd89a904c62ba408e8169134e06a41e1830914b10e6e18e8233047219c4349868d070e1af42d582c90be627842958529114e05ac3be804104ce074c0c7801686e30974595843c86af097c170853900010c7611c82c904ba2ba421e42c9847208cc1cd831d0592140c40e8998863b17cc453899507320ddc059831b1a62021c20184c30fde0424032887301410b2611c82330be60d5c18e8371122a0b241d3c77f00110b2619483c705910e6e11982390be60d5c21043998be612044ca438b865211aa039c3b507fa1bdc41c88450f821dac03982b4843f087c004438996e61a5c27d84f90992280a0a5c019001e005c22f4059829601621b8c2390466140a1abc22b132a1204096831a863b266c28189a8811f0f0404742678806118a001c00304cd088e1118008857b2b8412d419798f20bfc1e08343011f322c1db402386ae242c15e8b2b0782063c1398be7054e1bb40b483e3108a1f5412f808f123e05ac3218b570cba0bcc011843312120f942b6408f86ae1aa448582bd0d92217c59583c11072284418e850f032e063c1398be70bee05a445982f91126) (ReplayFast.packedGroup 6 0x1d543e88c29074a2cac3af87730005013e10a83c71a7e29e2023c69f196501160228047009e218a07ecae901fa316a0d7c6a3159106b6539835905a606c20ccc6d707ce0cc418484d907f60e3442282a91ae9061e3dd89d513ba1f34645833e82d7214c17b4127879a06a2091c387090212a2090c34d0b520d1208fc0f101a6249a07cc1ab03722b0409d40c38da2323c014c3f30faa1edc3df8a59086a272464c8793151e02b40618029030e0b4c0f3824081b705ac019402f8d3e09cc237825f14561e940c7814a8023008453b8011127214ac0d64011877a008455189390a561b1c2f985ed0022211401780f90ed200ca017c29b11bd004601086c70bda2a8c49c852b002200bc6a5825f0c1a184430583bd02361f543db886d190a0d344f88327024606a4298843b05e6198423a855b072100be4de812680232a8c4ec83bd127214ac00886cf0da21b5c01981e90332250c1f2841b167e24b2008c9d9127214ac09383bd00421bc436388450be61f543db82a310da321401780f9104600cc06d81210c7a127c00840db877a1bc442287b7005e21b4642883f147a1d6c3ea88391422210c4ec80210e0e1c141fa80110a66036c05440f98dda12fc0b580f9062a26c424d811e824f0a6c43a402f804219d42dd4011877a1f540d7843507ca1edc43689d9004200bc1a2801104121d3427a80a90066049c36786c90a5a0662093c6790de102a601086d1105a27b2017c3bd0faa06bc21d82f3086a1edc436875b104620044ec80210ce61bc441c883f1086284451e86c90a5a03e401983f706ea15bc05480a50e0a18f424c802e81b7208c4368021092e127c170870707ea0fdc1ba81af087602a4052802f824e085c06d802d005d049e194832d08ce24042e18341024d0b86090863c854724e4295813711bd06b601081ad12c9066e0cd8032853f0c7c14f40e981d206a40ce8931123208bc194837f063e31ac101846a853f04cc1ad40e980de07441bf80e9028108be019872f053d04f6037819d12620dfc18f809f18d608cc101891906a229e401d87ad027a27541fc421d81b212aa0ffc597123107be5f48700831b12744ca408f869e21f44b68919065234144c48aa513860f941f38d290be21f4441f89470d6e087404789a68307056c552409d813a18220adc5f102b6060c12e809708de055c43d82e504e619ac0c6893515d2129c4cc418d88de09cc28f869f03de00ec0c641ef89f214320f5cd2b11550636237866b0a3e24741148939045e11da0c1c25d0be2056c21e825d006617c40ad869f08de1e9404b8cb3074e055c305851f04061b4404684f903060f1c378884514c62dca0c1c51f012e1a8c0c1834f15d205a448a83771091060e53b846f0d3e025c1d38cb30f4a2f9c44984f90a3e1a7c3be89070a7a08a41b381fe82d3241c5748bb282b717cc2f8818d12b6056c019811d134e1b4412f8445026621f4351825d02d20a6c0d4800103de09cc0c7856303062d5c61782e90bee11d41e5865d0ed229443058839108a28443b587050c7a20a41a1891916ba2fb2059c67f0cfa0b8405983e50545056e01985f30d46056c2f881ea831b00cc2f986a3031a0dc426889a714960472268c033181e2464019896d10fa132e0b481a9072a110e422844286e317c41b8818c89870cdc59d444382d21da41e181a8831b00cc2f884430986132c1bb818c899717cc2f88995012e20740ab83a71332182c6b844438be617c42658995012e13444cc844308de055c1d3860b05f61a7c3d28627119209cc15f84d58a9a06a2268c5f10be6132c40e8994899717c41b3818d831a0a6a230c367090208bc03f82b108c21a0427e8d851101130e2f985f104ba24b449883770902025c4248ab4897700ec114403581d60dec4df81410b3e00d43418b0889730de426e44b78a5a046c4a3869f04e611bc0c787a5072112c610781a08937075c21187208923130c32f404d9232083c026448d841e1e9a244c25f0cc909fe12f813100de1994274827e83c30bd418689b103c208e222bc4cb14150f4e2f685f111c50d6e0ee8b76865f006400780170722300c22f8130858b09443d342a7854e006e00d8221058909560e586c68497241c011891c8397008460a41978d061a5c3be41898f320e5a0a4c0b311bd021e31c836702cd01063858100805717b404383670082239c015803302d623944698149108a1edc59988ce8057010447383c10bda021c1b3825f19aa1a8c422829b0f6e237c364852b111e233c16c8b330056119446984750d7a098424985e504aa01942588855014100ae42b8c97042a0b641a6832d065e00ac23384b7022309cc601404184be17b42158040810f097c2f6842b11a206240438041822202e422b81110066271c12583d3008106261f283f307ce00cc10e88d2810f239c46881890782184c35487cd0f9e27544ee86f10d8e1b24339835906b608cc043418991ce0f0435485b710ae33e421a8c79015a0bcc25d883913aa284436385ed04be03e401986d10e0e062431c83430cc220a4264863d0bee0f8207cc25f0395021e07885ed10ae235c04388df0a2203e40cb87cf13761224467419784be33e463c819705e620e4508849b039600ca21cc4b900650f4e315848c85df01bc35f83770902091c3a882ee873b19fc0b341ef9a0e0002031c06308bd))))) (q (q (q (ReplayFast.packedGroup 6 0x265408e89990542237c2f982111229003e1d2825f01b6003c332806106461c2c18d81d7068901861eb85ff0d4e018419685f1136d0cb606d83d70bfe182c08e82bf068e0f9436385f3134e256c1e08c57148d018635380db00c2069c47188d503b700ac363406184be036c33286a700a2018409883d30d8d018612f80db00c211cc0eb8345134a0002030c6a707a6312c44740199262023c4ad4017839a0cb40ed400f8992006400b800f08ba052c03043a584be132430c8d850296006400b845d09150e7e0a5819b054614721ccc19b05460d6211ac11d09920f842fe85ff01b6182c15f83590336109c4ca8b5f12290886145822083b704cc11a81db03990d26473898112690c6e198832d01410a8612f81331459095e0378ba10a12134a0d3c2bf06b20d1c10c81a708e507de09982fb08a2045c11a81db85e20d120dbc39117c905a615482a7185d052614582fb06ad045615f868d05520a9c0a58166817301c415f8735138e04b41a383310e160cb4043ca4d014101c6038811d0e6a1bfc40e85590a96039c08a808701722b5461788c9180614a41a44115861e1242043c4df023a152c073855900e20acc1e88115054204dc63188c9001e052c00b86d90d46076c5748529104a099c0438808822b04742a585590806006456e8475026e17940fb831b0292241c1288114829304740b48ae90292165a08ac93902d101c608e87350d3a152c2ac80710e02186c07388c915d235340458d2b0575039e24e80e7062501c639a85590a9614d408e868d0d0a1b8436e8c69185e052c00b800f003206dc0b382ed00e2353412b8ae9063e1ff424e83b5022901c639a811d011634ac03842dd8d3a15642a58c1705ba1c021a4c6a316e9052609f8148864b04744af42df825a0c6a15bc2a303362132149c021052607d45d242938526257c26482b704e62f941eb86190072256a15bc2930042033452582af094e255a149c69d002609742ac854b0bbe307c1a4813708ea1c04585865f056e0b7c192422185c20d1a0d2c1270526079c0ac839e81cf0694156406580ca039c0a0421b84360884407438987ae120a1c3c2f1068d0dd617880a082c7058c1db437182c60f7a0f1c16303c50abe0b182ae8353058c1ec4181830206a20e2c1c50351071e0e381a880f701ec0d4417d82fa06a203ec07d035105de0bb81a881cf039c0d440ed81da06a20eac1d50351073e0e781a883a307440d4436d879e06a21b5c3dd0351039607281a886bb156c0d4415982b206a20bac175035105e60bc81a882a7054c0d4415582aa06a2161c70305850ab638182ac86b71c0c2c340338e4a00ca1acc71b00650d5e38f8032868f1c7401943458e4200ca0ebc1d70065043e0878032868711fc0194341883a00ca19fc41f00650cc620a8032865b104c0194327884600ca190c57d00650c26205803285f7104401942f78e2600ca178c64b00650b9e3218032825b04b401942e38e3200ca170c41b00650b6e397803285a71c9c01942cd8e5600ca15fc38700650aa63728032854f1b8c01942a38d7200ca145c6bb00650a06373803284cb0ce4536412f8d3e04ba0a8c37b02a1098e34f838884830f0c15f422b8d3e098a109c13306ad015634e805484230f1c140402b8be600aa105c6d10e0d02fe1e380be840b007c4eb4201803e25e20fdc6eb0a0107e61908a4c83d317c41cc41e7867a11f20adc31f05b504fe09f815a83a7007c64c41bd86f6144a0d8c3670989068e19c81fa80ff0ddc03f41378c360daa091c6c1176d03e602184ce81b30a5c1cb4011802224e2055c1d300650046008852d005d00460108a77091e004409b80ab00661e9c296887d003e00cc59789470362269c17888e30366036412f81228157004409b811b004202ac4d38a6101f21b22055c11b0db602aa0b5c9390a5a047209bc1370dda0044551836c826f00444b6887d0366036408d801f134e298449c852b132a068c0198cad003e1f543db843508760d3443683f7042605aa008c9390a5614b4008811d026e26620d8c11b0dc202aa091c31502462f8421d4123806606cc09183f7003e0bc416a83ad014a32b406c878b02dd048e00f8021086a1f542ab40f981f2048c139818f0f120e42091c52b024626540d1c28b0307063c139839081f314ac07c81238022266427b89d9024503e613980f90a5626540c7828b072103e61ed83e3072102ae2a580ab0ab20e42055c0ab0aba06a407c8033001a2cbc27584b70f4d03e61f48021023a190c53b80130856165c21282e30346229c166888e81571a7407b401f803e0eec626401f877606a41dc842b03f208041de83a301f2114c418807d003e228414b8183013602440a980ab072e06044cb8a9a83070ee421581f9077a0eec450829703520e8c1008453106201f42a682a681f303b407288308007060c2158003036203e41de84b30aba2ef44d340f9954a000c1c381bd042221f44b6812d069e09742158381065201cc1328cf1114e03e41a380d303ce27543e6843316560f944ca888b05cd079e194834f04ba10ac1c080f90d522ba410240f98d521eb44e189d50fa20d7421d80f101f106f619486a9068a2a943d685f300e627541ae8b2b01e226541cc8a1283632ef4047400386521aa41a7822b04660e9c17d820b1a0a0ee445f87ad0f66270c0de81bf13aa) (ReplayFast.packedGroup 6 0x3620cfc08f134e24644b6887d19a2044c0698b6f126105761888379089103ce174844e811f2464009815d12b604740d286ed000e271c48c8011114e03cc047893105160eac1b8833705c208841ab812d193e238c1be84ad1596067c20c83a0811f1bb40ae895b000e271c07981a5011e0dc41d540f38d3a152c0f7408f834a05744ad808f11c604743768007123200444538c4d037224e42948995054613dc03780f307ca0cfc1a08205014203c40fc82e30a4103ce376815d12b6001c15189c7068e0d5c173832101e630ba0ffc5290175069648c801302ba256c376800717ba152c2ac8c2f05ce11e4376815d12b6001c08e854b138e1a742ac8c2f05ce246400888a70042238c0d2893105160d1c1ac83270d8e13b41e98846834b2604001415d8e6a05720b5c33d034905760ff811d02d634ac453819d06fe24c457489950d3a13dc0ae831f055505760ae84c907d2152c617416b845e229c0b58918845f07fc0ae837f045e0acc37e831f17d213e415541ff852607fa0aec91900420574363829387a602e20aec919023a0574144caa3114d057634e828906a604741bf80b9063e0574149899509ee0aae3be806f06a10a4e48c8021102505761e9831f033a0dfc0ae809e8513152c2ac8c2e85071c2c57f4249809e198a0acc981025905560968665173609b4100407d824e05640aa8c2f0fde0a5c03e82ca837f02c40df85630b25090e03d80a080af015c4ad802108ea1b1c2f988d50d7e06c44ab892315d204744af87a70a56092418e40578042001c00886c70d920c741218bb90506004418e86ed08ea1afc43a88df00ae06c416182510652325c1eb8478850700841218bb9000e1b1c23a8b2b0492215c02bc47500ae0924468802b063211ec469424984be01bc269846505b20f5c18a866080af06c4015847b00ae110a121c021000e1b1c00f887d12da030c498836703621d7447181e91656132a02bc01f00ae24ec46980290362248211dc34503ae08de385848884030afc096831b022a03f2042c085115506be139839a832f2fe44a5419380220be40d04185825a0d1a0b2c91d033a1f8447341478b3e0ce419d8197106103f609682db068d03de17d810f08a102b64af80858022247202dc2371419005619b8249002a33ba003c6a3000e269c363891d0be6239c2f6842b002222ac17789990392016a02bc32b0db20fb400f87d50f6e1f1c26d8433030a27dc02b80ad05a1001e08e8007001b34ac0064007800e021407b8cc10d3a2764044c4f70efa039c189807f06ee2274133808881ef1a8c07b80fd09ee26f415840fd989a06e407b82c507e6165c10285ed01e2127207bcc4d03921a7407e892d07e630343e789bb058e03da07ec1c90d46032605d826e810b246404281c91329021648c80070856143c1d98283037225b443e811b0d3a327c47180bb12620fcc2cb8201181a175411d87cd0f9e03dc4ea8a111376128c04280d701ba064c12180fc800f1a7435180c910fa25b448c89470f4e007c19583ed0db214a41d989950372303427b8b15094a1f343ea80d301ba1f04508850d0a460e3400381af08ca059414482ab0b1612f40a340c98d4610ac06486c713b22ee45958b4311be0a0e073848106ee1d42137c9d917722cac42388de8193032411ac0bb039202f209bc2c5120d032628586a3085615642a58c4d01920ea40dc84350d8e1f342f687c1076a2cac09b8943050624b2108cd250239083625380e680b704740c782731846083447384310bda11d4030831500b50836351811d005e2ea20fbc00f02b5076e00780010cc614e41ad82e2836714e4385835b03ed019e08e88e7193e0186007811d031e09cc611847500c2036c0dd4061823a123c03083c51239018608e818f04e6308c23a800f00c2257c54c806711cd018635181db023a063c1398c2308ea06c449a83f300b60bcc21987cf13760b1c48e405b801e197c1378660801f04740078273009e0b944d3806100b60c744ec829b006e266202dc04f023a003c139843705ca269c030895f091e2a6447383bf04be132461186a300de124c28489bd00de04740d8891d126a0fcc16387ad138627543e88c5b00b610d2030c04f023a13241398c230bfa0a8447382e5134e17cc218800e809f123c007860b0da21bbc218883914221e9c13984c9023a00bc030804f0bda0f4c4ad863b03660c7400882fc83670f0c017887d023604c4028850f125614bc49887c3072631ea027c02f0c161b4437784311072275442287a7041a06cc5f2895b07ae06c4491804f004506ce12e829b005e182c08e83c3065e0f5c0d881b3063a01bc269824b08ca011416c896d018624c20d9c3c3036614ac63d892c841b00bc5a18077041a0cbc471802b07ad08362f9887d12da0e5203bc29311a90186017825f091e003c30586d10dde20fc2188a3d108a1dac3db8839142209cc35184c9023a04cc5ab83b116860bcc174830f07a60f245ae83e1039a0ad44aa82b9069a17dc000816500ee19dc2b185370941003e139800f0cb2097c06d8b56801f036c264800f07321a3c15482a7073d003e139825f01b61324305811d074a003c4cc88c9132a0f5c030895707821bdc422883f0faa28f4108847311be00ac10682348423036c04d81d7068a08e41f288a3086a06cc24740618992003c46483d7074a)) (q (ReplayFast.packedGroup 6 0x1f243b680a100d219ec34482aa80f3023c4d38919000a000c0058a61114e03a418882d7128e057c02c40738006002c48c802112b6004445384c71232256c00888a7001621f44b6808f134e0014001806f04ba0f2449880731656061c4ca82a309ee024c4e1894103a6034c06b80dd00f201f2049c7d1107e23d463f82ff060501e619480210406081c39f877113ce08cc13e827b026a0c343b7852080e724c44ad80051232023c4d38079128201cc0e9407980162464047895b134e2cac4ca82a3000a277c4a3828110fa25b400888a7000609743da89c3101a1f4441f8c7f0cb60c0c1f280a3037e2134019810906e901ce48c800501ba035c069895b0022229c005800310fa25b404789a712622cac4ca83b505460c544ef8947050201bc12e82030e7601cc13d81e50126026c1a082f103c600cc13a851b020a1d043f7407384ba080c39d827b03ca096a034c28106820e1a001c00b11c6000c5958c9f041a2652001c00311c6023c4d380050016246453088a705b601a4498808b00e607cc0d4852911ba2652039c003011e269c0058919000a2984453806912620dec17d82db00420ba42288a0d0d8e0bc41e9801480d3000c471800b02b201cc1748c9f002b0b6c5268b9b0401000e47180051232023c4d3896d10fa256c0018a6b072a2112001c9190042002c471895b1496265400888a701e6002c4ad891911c624c42cb815907a62cac15f800303d20e72005c06902aa01e40ce837902760cdc2028015063e04cc150811705da024c25c800a827701a40aa8079033a229c04789a70276246400283c902b60a1a00ac379033a101416b815d002a073203cc15500d224644ad8011114e0df4037892b0262134c028847106ce09344038079020e0dca0aac13b011e269c48c80050792238c0aa88a702d62dac10e416b91c605ac0ba41559232023c4d3800511c6097c0ba8133085601a41e4837b1472111c000815503660bcc1748107037a2d74119827682eb023c4d3813b123200141e4896d10fa256c1ca8cac80d304ec04789a7123200141e48931018601a40bc8069027624c4061842b06fe28e412b406982ea01a409d4179914e25240adc9c3107e05c4305815a82eb04ec49880c302d704cc0b4c2e902ab097c1398b56827705544ad813b011e269c027815a82ab30ac48c8011114e023c4d3813b00de04c4269846902d2054c028804f03c1054e09681a6827f0dec04580410352041c56f40cf82b2033a09dc919011e269c615859707a6049e09680cf809e06ea032c1d70471006e08582b6800b001400d8065091e049c4ad819d019d049e24780650036001448c80110f4e07fc45340658036123c06788e3091e049c00281d106f62b04032813b0282041c085810300d6244c4ca87ef135614a412781a3027e1b32093c48f11c6006c002891912b600443d388a70a522654079cc9f108d006e0028919091e006c079819d051103ce00d848f000a24644ad8011046a229a00dc48f12320084079801b12b60b6c00282fb158207441bd84510e16041c09d401b9232238c24780050022229c64f8b2b108e2652002c48f1262001467888a6800b006c4988005091e049c061813983a203c2093c07311c503c61bf80d995822e82061c919011e269c4b6887d0186256a034c91912620ca404789a7078e2d744aa4005926200144538cf1091d00660878154800b24644988329011e269c00d83c7004225b443e8ac100d2256c2478019030e2cac471899500de01f40e289b1000a03c409a8b92800b006c034895b12da023c4d3887d1656265448c8ac100de01f40e281cf01420bc44d881ab09ee0a8c1e385211426158c19080d905ee05f40ba81270c16198426f80050b260c1c40589dd08c5049e48c808f134e006c1e3835d02fa05d437b814b108a1f540cc8d37128d03664d8865f08e6182c26f86f7142a164a03ec3c7030e0ca40108ab7027203c4084879313620fbc13d820314f2270c3e8883f19160cd2034cac10036074424782db00e6238c1bf831f08a201a418d40739232023c4d3802119561eb44ea86c71656327c039899507f2127200dc91900fa0044453848f011e269c010896d10fa006c06189311656265405d84f715e2238c0f486c68187007c061401b86ba023c4d3801b128e01f424789190022229c010887d09aa1b246178529132a1b1c35f8c9f07a60c6405d8930803701f448c8011114e049c00d81cf038a02841a081a480370a040b5891900fa0044453848f15820d7426a8c2f052e006c17383d7039218244ca867f01b204ea00dc12700fa0a040b584d506ba30bc0c4829708560e0418a801b07ae0cfc1a082430595006e6178297024e10841cb87ef02a605e400d418985c20ffa06cc4f7020a143423887ee80fb03644ad848f038e123c4ad80d900fa251c04789a7123225b443e81130f4e24c42968529114e26541bd819e80fb256c1ae84d505d2053461786e9052e0f5c0f382cb00fa01ec0c441c783a2033a0c6c4d501cd03ce53b88a681b3256c16d895b01b2074445389191546123a06cc919091e0a2406c895b029a03cc247808f134e256c48c8947029a03a44718ac107ca0bec18d893100f613545c589e1030214a4519818c81b3256c0a6830901b207540e380a1034b0a3c0ba839681b3256c0a6844f09aa0d7418b8c2f02a6) (ReplayFast.packedGroup 6 0x19840e984df138620fc00e402b806617b40968021005601ce44a824d00c717a4086402b90a2226c096831504ba0d3c18c8383112e11ec01580630c1619840e484e311460e4419083128057007c0108839108a27543db89c903a6080c10b820904f200ac06f4063803e1bda019c5ed062a018c039817f078606e4096831504ba1aa442f807d0c161834308866109be1b242948083003a211442187d50f16203463f8775006610ea00ec6a90d9214a41e18c8b003a0d841b187810ffe01fc4088c710ae206443ba83f1144101fe1e18c8b13be06e43ea878b18fe1dd421d8303014a05bc0b680c5029d01f61e1824100fe211442187d50f16203463f877500670f9416a83ad078606e415f80b1014a31c40b7856301a600cc62a811480e7024c01083c30bda04b41a7832900e6182c30686110b7a19840e984df0f5a1ed44e186c913aa20343e8883f0a5201143ba8c8b00f901ce4ef827105020d3c010812d057e0974120807f149620e44228843010627543ea880d008a31fc1f282eb006602c403940638bda0974031885f02fe0c64484835d09aa11ec5f340638bda023c2de8093062a04b4047860b0cc2137c308860d003e00841a7832900c6074c64587ad0f6a270c4ea880d0fa201143ba81c900fb020c1b1838f0ffe01f466d408f811e024e01081c90d9202ec128408f803e0c5437b8063869e007c0108839108a27543db80451392074c0e48203042e082403180df01070ed44b24063857e04b443b80c1025208cc16f806304f501e62cb88930b2e01e203fc3c30ded01f621781ac80f32a940bf40738ac631c2032c0010006005c032800100cf2a8c485406592162264029c25d00361b1c59585ed009b0bbc4ab4041857e061201cc28b00a5005e00b803900f2235201cc0170002308400140178002005c001888f119e008436385ed025a31dc00cc4810daa01fc3a08266802f000c00b8231000617cc64f86c7108e343a00bc5f304a9000608e8000801f115c08f80d0800b077c49a89991646026c0394001800a07dc0008005021e0064007814905520a9c1cd400f80022474010800f11ce000c2f980168033003c00088e7000617cc002810f003201041a480d7035d006649a86a9002f066c62589988003003c002810f0006005c01c804d11a20bec12f8019068a0bc40e680008033075c0cd870b11be0064685404d80060014087804d00ca0d140968269119d013635481d70336237c295870b0d9600662f6801880730014087803900fa000c2f986cd001e046c00b8003000a00e4033819b009a14ac4a1808317ea20643db8ab3041d020e0878126809b0a2c00185f30c26001414080fd009a0f1c5814067800a00e4087806700fb0d1417881cd0521019e00180050be6066c5c38067189624b2033c10f019d00e6087831b01060cc4385819b0636077c198810f0071005e007811b000a043c00b82e9014601941a282f105ce07341c281490552063c6014065800a010608780830635005e0208005021e097c00b8000808300140078003021e066c68785f30d9602ac0cd852b031e023c464403984be076a007c0050006003c01c807302ca24d201cc067000601044498039111d0106033800f000a0104468807d091d01060498067000a003c08780a1120e0dec0328040814300e4001409381420012033c00f00ce2254002810f05f6024c1a2814905ce0aa40c783548127001408780ab031e023c1aa4067800a02840ee810f00ce0d14049837b05d203da049c2e707d5019e0ee810f03ae02ac18b845106f6063c0478bf0801f000c049806701260014001800f021e233c1348126801f000c0498005021e003c0618159068a075c385889304d20052007c005021e0cc418d81590e1609b400740a186621c2c05040c3800a043c0ac8065046d003e00786628127001404988e70186043c0d7898101af0afc1538343068d030e0398331062e0282049c005021e024c44782e90142063c051834505ce0442051c005021e063c055808f180502860ee810f0662028418d4093800a024c08781590475024e087833106360c5c04940a184da10a40cd81da81270564136824880fb043c17d828b027d001608e80930326000c002809300fa028444a88930b2e17b40d88182814301f44558093069e02841e080a30495028603e8893012601f44558851000a0974001831901b6225c2cb85ed0141028e00183d5058d0286140815280fb000c00280db13b201f204dc06f023213fa027c04f05e9024e06d825f031e09cc0078be505ce197203ec25f025a0194239402b846604a200dc6a70d520d92005c12d08f10016002800b0006006c00288d5005602fc467401b800a235403e80050016000c00288d501b6024c468801b11be1a9c36385ed025a097c03284170cc9024e42b831911a62a9414085ed057e10e423d806914a6019448984d2800b000c00285f301b6024c6884005800617cc0024093831e024c13981b681270a9c1738398811f0b9c0eb82190711019604d806480fb223c03cc011119d01ce08e88aa8017047447340058d8e343c00d81ca8007001404789a71232002c0018a61114d000e039808f134e000c09e807880e7246400580730006256c0618011165624c405d88a680e701cc001800b011e269c48c800514c2229c1bf80e900f206a418f82db0612))) (q (q (ReplayFast.packedGroup 6 0x2ba4016404d80ae0004351805b063a01bc36380690006182c00b80010b7a013446a88d107e6074c574882111bd01360348001002e0b0c00284790c72303c026807105de24b2038c6a307e6074c4fa820a80df233c0008017181e00b2034c001000e257a031c9250002005c5748d2b0106226a02ec0170002158c2b3831311bd016e043801680af000402b8d2b002d015e03e805700b601a444781b10095016e002814d03a20dec0ce8ac100620ba4224840d1356103c03d818109aa28cc0b08729045a0a9202bc05b112a005c57480571145016e0028069029a10ac0bd801715d2015c09c88de80af005c0c68000809f03b4072882e80970d7426a8354807b076453f401b919e006c48a403b922a23742e0403786220da200bc069002d006607181030695005e00c80370856000400188cf002e17b402b8273031e0cba01bc01911aa04cc002816880330004001803d003201bc09884d308d2276401b805704e6052a01bc01900de134c0028003007600f401b89d908d205fc42f8319121211ec1398be6806f01bc26984690002242c03e805704e62f9200cc001007a0c7400c80110919006601e800100320c7401b89568033000c00c829a807b04cc0028315009e00ee08e8001000e0c940fb88e6805b0ed448a401b94921e8c123803d003500563d38000801f0d3c34180b2800b000401d8005091a000408e805a800b00ec0168003000208541e28005002a1b440fe8abd00e621143db8a79001e08545698099099a223c02e8894802b00ec0008007064a000c00086a3023a07dc11e4005805a0f1400182150076000400286ed0da207f455e80731072211450887b714f2003c099801511a20a7c18f837f03521254080826b0cc9003e000800303fa015c3688073031e09cc1978be4800b00ec0008007064a00b40028003023a018c4734005878a067414f831f06fe047449a81a902020f942048799080e003c002403b8002012c038807500060004351807f086227645dc8b43061600ea038c00300960004003890b123a149405c404b805a01c4025403b863e006c037836900760d42038c003042a000453588450f6e29e435186d100e629840fe87a704a201c40328143111d01c652580c88097000400186a3009601940f589bd0171012e02580010d461b1c00080030bda17cc03888e700de0c7c1bf801b06a200ec635404b80021a8c36380030bda17cc025402d810a000403c802d091a1bb4000805b8862000c2f68b4304be016c125813304260ec2042c02d010a022e44980879a560002042c02d00f201fc00080030d462ee40e888cf0616036203fc0010dda1a8c12587a70d8e14a410780bb168501e60168001000e2474485836b00c31cd416e402d8002000c03086d100e600b42474073878e17cc0f6402d8002018400183c7157a34ac10a88450f6e29e40fe8073005a223c0a1889480e70004695831d005b000400183c7157a20fc6958613042a28f415c88450f6e29e416c87a7005a2cac12881210176215a030c06100d3000c031ca990001018603e806300c2000a031c07d00c60004033807103d5019e00080659a560c72031c001000e01f4031811d12be239c099831f06fe09fa031c07d0002012c0e8807101e2239a025c001000e2354025892300b70df41b38a7100de018c2368807020e13ca025cae9009900662f680178862000200ac13306ce022c09f84050351002e15182a906420d5a000c00b0032005c000811b041e2b3c00a40018042005c53b8000802f000c00b87e1112617cc36389db1a1e211c0e5404181c603ac40240178032002c0018041002e012c44940178032002c001804b119e0674188842b05b6005c037809f18d6005415e82ed05820352025cabb0029010602082c90016165c18540418032002c00185ed0029008e15f80ff06860a6200ac12d05d2005200dc06f0036050200cc01900fa0afc005800300460104025890905020c2407e404b8be6247424286d703d9010600c88cf00fa002c096804a8033000c03e8001004601042f980bf025a1b342968529115600644cc404b863e0052020c00b00fa0004020868d025a005436a831f18ed0106005807d025a0afc07e83310e160052011c07d0172002a00dccc50f2a016a00bc0170896031c226401786620a0c18d400b80ca002c00b80010006006c02580228037000c00d800b008212c40088067007201ca020c01705a6271c00080030036002c03c82dd06e201f415f812d008201a419f89b1010d01f64ec800280f3024c033c21505a6271c0e98aa5138617b43e8804107ca0842031c2450672339450f401b989a002c00b80010006006c0338023810a008c03989d900c501ce44a8011120d018e096802b049a293c031402381c2008a033c001002e002c001804b803a012c4ec82ef03922662025c0e10125006e000801b007f019c44c401b802e097400d800112be000c005890b087e2b04025892306ca0a2c1be85290d8a17b4096824d0bca029c6ab8299007e311a025c61300962cac026401d817a092a005c017000600741af82d313b2002a019c37d049a029c10d8a70803b0194000801d0057004429681a0803b005c0008003003a276445583b5146d007603280170002000c03c85ed025a0c5412e8033113621444498021005601cc2f6812d00fa182c30686110b7a) (ReplayFast.packedGroup 6 0x162968004801320ec00140059366013c04a400380120034001805d00c601cc0414003802e000c0068009057e018409680470bca045402e84bb003d000e00c8017000600140078023126a257c1948021032e262400988e68047003c21f802300430afc0018061001200840184005802e0012011c07f00ba182c10186f713d2349a00cc01700120062010c01509f207ec050804d095d006615f800300c2017401188490112024c27c845f01c6021a00bc06101460d9c00c800d001e002403b802111ce017c4a5801700630054030804700e90086003800f00c2011c00483670006005400d884700ba01bc03c820300b21e9c00b866e8033000c051884706f60d9c0108147012207640188019137e20c419c825306de04cc136832303b500c60018847146d0086051800f001a0f1c36886a300060dec0ce8367002a0184010801903ba00d403f860b02e220e450882650452117401d4021878e000c423819d00fe182c3d381710a52211446f87b7003627f413082848013004c001c03100a6008401c80030022002403d809900ed0026010807f0066014c01082cd00620bec06b800900f6026402e80838a960232001c0030043003c029803106ce01840968167000e00843648481136501e6046808280a7014c003407580ea023403c40538f4e08344d940318062047405289390007000c03f4009859a0022018c007001e008405286c88047024c044808f057e018400a884908be014c0188a53054e0d0c04e8022814b26cc27b80f50129011600a80450a1a20f41eb8d208147028c49a800715d208344cc40a3801e028c1628006814700341e3805d040629e44e1883f02e2182c03f40a18dd6021204fc015007500060a2800081372d440004047808e000204cc28d0001025e1158000812b31040004093844e0002047c2230001010e0218000811710b4000400980120002044c21f0001021e5b98000810b0c040004083853a0002040c195000101fe0fa800080fb04bc000407b81de000203cc441000101d60f8800080e72824000407183860002037c7a5000101a60ab800080cf2ad40004063816a0002030c0970001017628f800080b7020400040579962000202ac6570001014e22a800080a308fc000404d8f0a0002024ccd70001000e0018c1a808b216400040418eb2000201dc5cd000100de1128000806718c400040318b8e0002017c5ad000100b6312800080531a6c000401b88de000200ac69f0001003e00a84b1003600041b38097008e04b400785e50082007e000869f08de07d43d282628037000401780010f4e14a42308914802f000434f84f90985005648e80150496003200ac005001a072c483800700021b4404b8ae9122a13dc00a83cb0ed220e45088708802b2ba40c68914802703e4000400f85520a9c5f3400d874e0002003c02f000100160008097008e04b416d820106462932001c5b70003000c0038005129e0004486805b113606743f088d68003001c00280010d46000c4928bbd11ae26f400380630009001e00b80010d46000c006842b000e04ac1e181b9063a1da4421880d005a03240078001026e005a007c001000e00344c88016800b000c00a890b15760054009800f1216000c00283670fc200cc46a4015801e004c00a801b003e014400185ed002e000435188130002000c54c8258803f000435180030a1e1f840a840158026003c00d819d069e046c00187e1090e005405c88e6802b000c0068005006209c419583af0002005c3f0819d069e046c3518a6b1072210c3e087f31422203402e818b0802054429480af0029006e002801b123a0acc030401b8006067446785f3002e2e0c0ce88cf06f600043518003001a143c27b86c1021600ec29088150ac60ccc3be8839169a28446a18aee802b000400b856700920c1416780fb0a29003e00b8015001e248c57489570026000c3f6859711aa17b4177400f802a000c3f080010d46000c4de8013002a02e400b8001058a00043518003137a0ca4000801715d200340028003001e0e8c16b82710db20ff400d84f706ee0ed44c289ed11cd006e0028001133221d4089400f8652000400b8ae9001a0014001801b11ce215c46f83c9022627b446989d51422003a00dc001002e2ba40068005076a26641c58203006d00564858013002e00043518003002a14a45dc800313b2006a007c01700021a8c00780888027007c00b80010026019400b80010006005429689b31532165c0b9888e8027005c0008065003e0014014805b012a004c02a4029802e0004351800d000a000c02d88951156214457483290da20f242cb88a313da044c2f684f71422225c0da870901ce0b5c1f286951711007e0458016801b005c000800300ae003422c845b129e001c014890d003e1f8405488d70652024a014c05700ce005a006c05700520004006804500220c741a7801700021a8c001809304dd01160148057002e03341a78001181e0d94032400d800600043518bb9001900b600b88af00010036014834f001a05fc467400d802e00b400680008053313400189d9005100b602b890a8053000435180031772015c0348001009a016c18e802d008a23544688857003e289c0148844808b0134000805700b60c740168069002e000c02980170002007c5138839108a27540228029012500b600b88cf120e)) (q (ReplayFast.packedGroup 4 0xf94065882f006e010404d8c3c801b000c3528019001a0a52010c021000d0046008801e802f005c455402180061a94010805105290086015801f800e001401f4011802212c200bc0050159004e003800500c9003e4738a61111d001600d8005005200b42ac80570a96003a002c005000d002e00d8096800b001400580030e2a3272005c0050016000c0388c76800b002c002891d000601c403688e6800b002c00284f7009a004c1bd80170d82042c5a6803c8027000c04a80e309ee013402180710036004c64f82a309ee005446787df00fa234c14080848027000c07180d3193e233c3ef80130112027a005c027001622ac00cc0030a5a20ea005c00b000a006404a8379003e02dc18f8048803f048c2b4840f05f614e4156400b800a002c00cc01900062984036888e80332f64001400b812a034c0028051063e12c400982a305b60064005832106622864426401989820aba009ca6b108a1edc25182c4800b123c0098004802f0dec360810b0c6601ac49981248027005c00980150036010c023805b00de13540464017802a006c5608043010e20f4012835d09aa1a5c27d84b501160112007c687001d0016001800d000a22ac0e088e6800b0024296820f1366001403e8897009602540bb836d1a81003e3468695005e12d2006c0810012) (q (ReplayFast.packedGroup 2 0x400d806704060152002c005001e0032004c003193e00242948011012a237a008c00300e20032005c00b0019003e00e88ce801b001c0068017002201cc15d400d800a000c00f80210d4a1bb4006812b02c6327c449800f021a005400d806f0102007c1e0801305460254069807d1a9e225c3e782811a4a) (ReplayFast.packedGroup 1 0x70006327c000802d0a9615640088c03005e01a2000c00d0006000403888e68003000c0048c9f001a2b04376800b0796001400680eb01c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469152 : (runProg 6 (evenMask 217) (s2469152,get4 s2469152 0) p2469152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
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
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h28 h58 h60 h64 h90 h100 h106 h108 h110 h116 h120 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2469152 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3753,(R u1 Z3 1),(R u1 Z3 1)⟩,Z859,Z1569,(R u101 Z2736 101)⟩,⟨⟨(R Z295 u69 69),Z3929,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1022 u116 116),(R u100 Z1799 100),(R u121 Z2933 121)⟩,⟨⟨Z520,Z4012,Z520,Z520⟩,Z1199,(R u121 Z2109 121),Z3206⟩,⟨⟨Z699,Z4119,Z699,Z699⟩,(R (R Z1442 u90 90) u124 124),Z2427,Z3449⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3820,(R u1 Z37 1),(R u1 Z37 1)⟩,Z902,Z1597,Z2786⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3950,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1070 u69 69),(R u37 (R Z1888 u5 5) 37),Z2999⟩,⟨⟨Z555,Z4034,Z555,Z555⟩,(R u120 Z1227 120),(R Z2219 u108 108),Z3261⟩,⟨⟨(R u71 Z746 71),Z4151,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1499,(R Z2486 u108 108),Z3524⟩⟩,⟨⟨⟨Z87,Z3877,Z87,Z87⟩,Z940,Z1639,(R u120 Z2833 120)⟩,⟨⟨Z387,Z3972,Z387,Z387⟩,Z1120,(R u110 (R u101 Z1933 101) 110),(R u121 Z3041 121)⟩,⟨⟨(R Z598 u108 108),Z4055,(R Z598 u108 108),(R Z598 u108 108)⟩,Z1296,(R u101 Z2313 101),Z3320⟩,⟨Z780,Z1515,(R Z2565 u58 58),Z3589⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z3904 u90 90),(R u100 Z180 100),(R u100 Z180 100)⟩,Z974,(R u101 (R u65 Z1703 65) 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z467,Z3992,Z467,Z467⟩,(R u71 Z1161 71),(R (R Z2034 u36 36) u56 56),(R u121 Z3138 121)⟩,⟨⟨(R Z651 u69 69),Z4078,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1369,(R u110 Z2379 110),Z3380⟩,⟨Z806,(R Z1551 u90 90),(R Z2641 u116 116),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,Z873,Z1582,Z2748⟩,⟨⟨(R u7 Z306 7),Z3937,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1032,(R u100 Z1851 100),(R u121 Z2937 121)⟩,⟨⟨Z526,(R Z4018 u90 90),Z526,Z526⟩,(R u120 Z1212 120),(R u110 (R u106 Z2161 106) 110),(R Z3234 u64 64)⟩,⟨⟨(R u7 Z713 7),Z4123,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1447,Z2435,Z3456⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z911 u90 90),Z1604,(R u120 Z2792 120)⟩,⟨⟨(R u7 Z340 7),Z3955,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1077,(R u101 Z1892 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R Z569 u28 28),Z4039,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u57 Z1239 57),(R u60 Z2229 60),Z3293⟩,⟨⟨Z754,Z4157,Z754,Z754⟩,Z1503,(R u57 Z2503 57),Z3534⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3881,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z948,Z1653,(R u120 Z2839 120)⟩,⟨⟨(R u65 Z415 65),Z3978,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1125,(R u110 (R u101 Z1939 101) 110),(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z609,Z4060,Z609,Z609⟩,(R (R Z1312 u28 28) u58 58),(R u110 Z2358 110),Z3324⟩,⟨Z790,Z1519,(R Z2589 u116 116),Z3610⟩⟩,⟨⟨⟨Z184,Z3908,Z184,Z184⟩,(R Z992 u28 28),(R u106 (R u100 Z1749 100) 106),(R u57 Z2919 57)⟩,⟨⟨(R u106 Z479 106),Z3998,(R u106 Z479 106),(R u106 Z479 106)⟩,(R u71 Z1171 71),(R u120 Z2053 120),(R u121 Z3149 121)⟩,⟨⟨(R Z674 u46 46),Z4089,(R Z674 u46 46),(R Z674 u46 46)⟩,Z1384,Z2392,Z3386⟩,⟨(R u1 Z817 1),Z1555,(R Z2645 u116 116),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,Z879,Z1586,Z2770⟩,⟨⟨(R u71 Z320 71),Z3941,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1053,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u121 Z2941 121)⟩,⟨⟨Z535,(R Z4023 u90 90),Z535,Z535⟩,Z1219,Z2177,Z3246⟩,⟨⟨(R u7 Z723 7),Z4131,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1472,(R (R Z2458 u46 46) u64 64),Z3477⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z916 u90 90),(R Z1627 u28 28),Z2796⟩,⟨⟨(R u7 Z344 7),Z3961,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1097,(R u101 Z1899 101),(R u57 Z3013 57)⟩,⟨⟨Z574,Z4044,Z574,Z574⟩,(R u57 Z1248 57),Z2276,Z3300⟩,⟨Z768,Z1507,(R u121 Z2525 121),Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3895,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z956,Z1657,Z2847⟩,⟨⟨Z436,Z3982,Z436,Z436⟩,(R u7 Z1132 7),(R u37 (R u7 Z1971 7) 37),(R u57 Z3106 57)⟩,⟨⟨Z626,Z4066,Z626,Z626⟩,Z1355,(R u110 (R u106 Z2367 106) 110),Z3331⟩,⟨Z796,Z1530,(R Z2593 u116 116),Z3616⟩⟩,⟨⟨⟨Z188,Z3919,Z188,Z188⟩,Z1001,(R u106 (R u100 Z1753 100) 106),(R u57 Z2924 57)⟩,⟨⟨Z493,Z4002,Z493,Z493⟩,Z1177,(R u120 Z2057 120),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z679,Z4093,Z679,Z679⟩,Z1390,Z2408,Z3424⟩,⟨(R u65 Z843 65),Z1559,(R u60 Z2656 60),Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3783,(R u65 Z33 65),(R u65 Z33 65)⟩,Z887,Z1591,(R u120 Z2780 120)⟩,⟨⟨(R u71 Z328 71),Z3945,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1060,(R u37 Z1876 37),(R u121 Z2945 121)⟩,⟨⟨Z545,(R Z4028 u90 90),Z545,Z545⟩,(R u120 Z1223 120),Z2195,Z3257⟩,⟨⟨(R u71 Z739 71),Z4145,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1495,(R u110 Z2463 110),Z3503⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R u65 Z68 65),(R u65 Z68 65)⟩,Z926,(R (R Z1631 u28 28) u64 64),Z2806⟩,⟨⟨(R u71 Z368 71),Z3965,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1107,(R u37 Z1911 37),(R u121 Z3037 121)⟩,⟨⟨(R Z594 u108 108),Z4050,(R Z594 u108 108),(R Z594 u108 108)⟩,(R u121 Z1276 121),(R u110 (R u101 Z2304 101) 110),(R Z3313 u124 124)⟩,⟨Z774,Z1511,Z2542,Z3572⟩⟩,⟨⟨⟨Z155,Z3900,Z155,Z155⟩,Z966,(R u37 (R u1 Z1677 1) 37),(R u120 Z2889 120)⟩,⟨⟨Z452,Z3986,Z452,Z452⟩,(R u7 Z1145 7),(R u101 (R u71 Z1997 71) 101),(R u57 Z3118 57)⟩,⟨⟨Z635,Z4072,Z635,Z635⟩,(R Z1363 u28 28),(R u110 (R u106 Z2372 106) 110),Z3337⟩,⟨Z801,Z1540,Z2618,Z3632⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3925,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1018 u116 116),(R u106 Z1758 106),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z512,Z4007,Z512,Z512⟩,Z1187,(R u121 (R u106 Z2096 106) 121),(R u110 Z3198 110)⟩,⟨⟨(R u110 Z687 110),Z4102,(R u110 Z687 110),(R u110 Z687 110)⟩,Z1425,Z2415,Z3437⟩,⟨(R u65 Z851 65),Z1564,(R u37 Z2710 37),Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,(R u1 Z5 1),(R u1 Z5 1)⟩,Z864,Z1579,(R u101 Z2738 101)⟩,⟨⟨(R Z297 u69 69),Z3930,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1023,Z1817,(R u121 Z2934 121)⟩,⟨⟨Z522,Z4015,Z522,Z522⟩,(R Z1205 u56 56),(R u110 (R u106 Z2148 106) 110),Z3211⟩,⟨⟨Z705,Z4120,Z705,Z705⟩,(R (R Z1443 u90 90) u124 124),Z2430,Z3452⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3821,(R u1 Z38 1),(R u1 Z38 1)⟩,Z903,Z1598,Z2788⟩,⟨⟨Z334,Z3952,Z334,Z334⟩,(R Z1072 u69 69),(R u101 Z1889 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z559,Z4035,Z559,Z559⟩,(R u120 Z1228 120),(R Z2220 u108 108),Z3262⟩,⟨⟨(R u71 Z748 71),Z4152,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1500,Z2488,Z3528⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3878,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z944,Z1642,(R u120 Z2834 120)⟩,⟨⟨(R u1 Z389 1),Z3973,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1121,(R u101 Z1934 101),(R u60 Z3060 60)⟩,⟨⟨Z599,Z4057,Z599,Z599⟩,(R Z1309 u28 28),(R u101 Z2316 101),Z3321⟩,⟨Z783,Z1516,(R Z2566 u58 58),Z3591⟩⟩,⟨⟨⟨Z181,Z3905,Z181,Z181⟩,Z977,(R u101 (R u65 Z1704 65) 101),(R u120 Z2909 120)⟩,⟨⟨(R u106 Z470 106),Z3993,(R u106 Z470 106),(R u106 Z470 106)⟩,(R u71 Z1163 71),(R u120 (R u100 Z2049 100) 120),(R u121 Z3142 121)⟩,⟨⟨Z652,Z4083,Z652,Z652⟩,Z1375,Z2382,Z3382⟩,⟨Z808,(R Z1552 u90 90),(R Z2642 u116 116),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,Z875,Z1583,Z2753⟩,⟨⟨(R u7 Z315 7),Z3938,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1046 u5 5),(R (R (R u100 Z1865 100) u108 108) u116 116),(R u121 Z2938 121)⟩,⟨⟨Z529,(R Z4019 u90 90),Z529,Z529⟩,Z1213,(R u106 Z2163 106),(R Z3235 u64 64)⟩,⟨⟨(R u7 Z714 7),Z4128,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1455,Z2440,Z3458⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z912 u90 90),Z1606,(R u120 Z2793 120)⟩,⟨⟨(R u7 Z341 7),Z3958,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1083,(R u101 Z1895 101),(R u57 Z3010 57)⟩,⟨⟨(R Z571 u28 28),Z4040,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u57 Z1242 57),(R u60 Z2233 60),Z3294⟩,⟨⟨Z758,Z4160,Z758,Z758⟩,Z1504,(R u121 Z2516 121),Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3882,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z950,Z1654,(R u120 Z2841 120)⟩,⟨⟨(R u65 Z418 65),Z3979,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1126,(R u110 (R u101 Z1940 101) 110),(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188)⟩,⟨⟨(R Z620 u5 5),Z4063,(R Z620 u5 5),(R Z620 u5 5)⟩,(R Z1313 u58 58),(R u110 (R u106 Z2361 106) 110),Z3325⟩,⟨Z791,Z1520,(R Z2590 u116 116),Z3613⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3909,(R u100 Z185 100),(R u100 Z185 100)⟩,(R Z994 u28 28),(R u100 Z1750 100),(R u57 Z2920 57)⟩,⟨⟨(R u106 Z481 106),(R Z3999 u90 90),(R u106 Z481 106),(R u106 Z481 106)⟩,(R u71 Z1172 71),(R u120 (R u100 Z2054 100) 120),(R u121 Z3150 121)⟩,⟨⟨(R Z675 u46 46),Z4090,(R Z675 u46 46),(R Z675 u46 46)⟩,Z1386,Z2394,Z3388⟩,⟨(R u1 Z823 1),Z1556,Z2646,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3776,(R u65 Z26 65),(R u65 Z26 65)⟩,Z881,Z1588,Z2771⟩,⟨⟨(R u71 Z321 71),(R Z3942 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1054,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u121 Z2942 121)⟩,⟨⟨Z538,(R Z4024 u90 90),Z538,Z538⟩,Z1220,Z2185,Z3247⟩,⟨⟨(R u7 Z725 7),Z4140,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1487,(R (R Z2459 u46 46) u64 64),Z3488⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,Z917,(R (R Z1628 u28 28) u64 64),Z2797⟩,⟨⟨(R u71 Z364 71),(R Z3962 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1098,(R u101 Z1901 101),(R u57 Z3014 57)⟩,⟨⟨Z575,Z4045,Z575,Z575⟩,(R u57 Z1251 57),(R u37 Z2287 37),(R u120 Z3304 120)⟩,⟨Z770,Z1508,(R u121 Z2529 121),Z3568⟩⟩,⟨⟨⟨Z141,Z3896,Z141,Z141⟩,Z958,Z1658,Z2850⟩,⟨⟨Z440,Z3983,Z440,Z440⟩,(R u7 Z1135 7),(R u37 (R u7 Z1973 7) 37),(R u57 Z3110 57)⟩,⟨⟨Z628,Z4068,Z628,Z628⟩,Z1358,(R u110 (R u106 Z2368 106) 110),Z3333⟩,⟨Z797,Z1534,Z2594,Z3618⟩⟩,⟨⟨⟨Z261,Z3920,Z261,Z261⟩,Z1002,(R u100 Z1754 100),(R u57 Z2925 57)⟩,⟨⟨Z496,Z4003,Z496,Z496⟩,Z1182,(R u57 Z2080 57),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z680,Z4094,Z680,Z680⟩,Z1391,Z2409,Z3425⟩,⟨(R u65 Z845 65),Z1560,(R u60 Z2662 60),Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3784,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z891,Z1592,(R u120 Z2781 120)⟩,⟨⟨(R u71 Z330 71),Z3946,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1062,(R u37 Z1879 37),(R u121 Z2977 121)⟩,⟨⟨Z546,(R Z4029 u90 90),Z546,Z546⟩,(R u120 Z1224 120),Z2214,Z3258⟩,⟨⟨(R u71 Z740 71),Z4146,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1496,(R u110 Z2465 110),Z3506⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R u65 Z69 65),(R u65 Z69 65)⟩,Z932,(R (R Z1632 u28 28) u64 64),Z2824⟩,⟨⟨(R u71 Z369 71),Z3967,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1109,(R u37 Z1915 37),(R u121 Z3038 121)⟩,⟨⟨(R Z595 u108 108),Z4051,(R Z595 u108 108),(R Z595 u108 108)⟩,(R u121 Z1277 121),(R u110 (R u101 Z2307 101) 110),Z3317⟩,⟨Z775,Z1512,Z2545,Z3574⟩⟩,⟨⟨⟨Z158,Z3901,Z158,Z158⟩,Z969,(R u37 (R u1 Z1678 1) 37),(R u120 Z2893 120)⟩,⟨⟨Z454,Z3988,Z454,Z454⟩,(R u7 Z1148 7),(R u101 (R u71 Z1999 71) 101),(R u121 Z3132 121)⟩,⟨⟨Z637,Z4073,Z637,Z637⟩,(R Z1364 u28 28),(R u110 (R u106 Z2373 106) 110),Z3339⟩,⟨Z802,Z1541,Z2620,Z3641⟩⟩,⟨⟨⟨Z287,Z3926,Z287,Z287⟩,(R Z1019 u116 116),Z1765,(R u121 Z2930 121)⟩,⟨⟨Z514,Z4009,Z514,Z514⟩,Z1193,(R u121 (R u106 Z2100 106) 121),(R u110 Z3200 110)⟩,⟨⟨(R u110 Z693 110),Z4116,(R u110 Z693 110),(R u110 Z693 110)⟩,Z1426,Z2418,Z3439⟩,⟨(R u65 Z853 65),Z1565,(R u37 Z2716 37),Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R u1 Z6 1),(R u1 Z6 1)⟩,Z866,Z1580,(R u101 Z2742 101)⟩,⟨⟨(R u7 Z304 7),Z3935,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1025,(R u100 Z1845 100),(R u121 Z2935 121)⟩,⟨⟨Z523,Z4016,Z523,Z523⟩,Z1209,(R u110 (R u106 Z2150 106) 110),(R Z3232 u64 64)⟩,⟨⟨(R u7 Z707 7),Z4121,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1444 u90 90) u124 124),Z2432,Z3454⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,Z906,Z1600,(R u120 Z2790 120)⟩,⟨⟨(R u7 Z337 7),Z3953,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1075 u69 69),(R u101 Z1890 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z561,Z4036,Z561,Z561⟩,Z1229,(R Z2221 u108 108),Z3263⟩,⟨⟨(R u71 Z749 71),Z4153,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1501,(R u57 Z2490 57),Z3530⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3879,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z945,Z1643,(R u120 Z2836 120)⟩,⟨⟨(R u1 Z392 1),Z3974,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1123,(R u110 (R u101 Z1936 101) 110),(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z602,Z4058,Z602,Z602⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2317 101),Z3322⟩,⟨Z785,Z1517,Z2586,Z3593⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3906,(R u100 Z182 100),(R u100 Z182 100)⟩,Z983,Z1712,(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R u106 Z473 106),Z3994,(R u106 Z473 106),(R u106 Z473 106)⟩,(R u71 Z1167 71),(R u100 Z2050 100),(R u121 Z3143 121)⟩,⟨⟨Z657,Z4087,Z657,Z657⟩,Z1378,Z2385,Z3384⟩,⟨Z811,Z1553,(R Z2643 u116 116),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,Z877,Z1584,Z2758⟩,⟨⟨(R u7 Z316 7),Z3939,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1049 u5 5),(R (R u100 Z1867 100) u116 116),(R u121 Z2939 121)⟩,⟨⟨Z531,(R Z4020 u90 90),Z531,Z531⟩,(R u120 Z1215 120),(R (R u106 Z2167 106) u108 108),(R Z3236 u64 64)⟩,⟨⟨(R u7 Z716 7),Z4129,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1469,Z2442,Z3469⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z914 u90 90),Z1608,(R u120 Z2794 120)⟩,⟨⟨(R u7 Z342 7),Z3959,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1088,(R u101 Z1896 101),(R u57 Z3011 57)⟩,⟨⟨(R Z572 u28 28),Z4042,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u57 Z1244 57),(R u60 Z2242 60),(R u120 Z3298 120)⟩,⟨⟨Z761,Z4161,Z761,Z761⟩,Z1505,(R u121 Z2519 121),Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3883,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z952,Z1655,Z2843⟩,⟨⟨(R u65 Z421 65),Z3980,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1127,(R u101 Z1941 101),(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R Z621 u5 5),Z4064,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1314 u28 28) u58 58),(R u110 (R u106 Z2362 106) 110),Z3327⟩,⟨Z794,Z1528,(R Z2591 u116 116),Z3614⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3910,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z996 u28 28),(R u100 Z1751 100),(R u57 Z2922 57)⟩,⟨⟨(R u106 Z484 106),Z4000,(R u106 Z484 106),(R u106 Z484 106)⟩,(R u71 Z1174 71),(R u100 Z2055 100),Z3158⟩,⟨⟨(R Z676 u46 46),Z4091,(R Z676 u46 46),(R Z676 u46 46)⟩,Z1388,Z2401,Z3390⟩,⟨Z833,Z1557,(R u60 Z2649 60),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3778,(R u65 Z31 65),(R u65 Z31 65)⟩,Z882,Z1589,Z2773⟩,⟨⟨(R u71 Z322 71),Z3943,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1056,(R u37 Z1873 37),(R u121 Z2943 121)⟩,⟨⟨Z540,(R Z4026 u90 90),Z540,Z540⟩,(R u120 Z1221 120),Z2191,Z3251⟩,⟨⟨(R u71 Z733 71),Z4141,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1489,(R Z2460 u64 64),Z3500⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,Z919,(R (R Z1629 u28 28) u64 64),Z2798⟩,⟨⟨(R u71 Z365 71),Z3963,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1102,(R u101 (R Z1904 u69 69) 101),(R u57 Z3015 57)⟩,⟨⟨Z578,Z4048,Z578,Z578⟩,(R u57 Z1253 57),(R u37 Z2291 37),(R u120 Z3305 120)⟩,⟨Z771,Z1509,(R u121 Z2532 121),Z3569⟩⟩,⟨⟨⟨Z152,Z3898,Z152,Z152⟩,Z961,(R u37 (R u1 Z1666 1) 37),Z2858⟩,⟨⟨Z443,Z3984,Z443,Z443⟩,(R u7 Z1137 7),(R u37 (R u7 Z1974 7) 37),(R u57 Z3111 57)⟩,⟨⟨Z631,Z4069,Z631,Z631⟩,Z1361,(R u110 Z2369 110),Z3335⟩,⟨Z798,Z1535,Z2601,Z3619⟩⟩,⟨⟨⟨Z264,Z3923,Z264,Z264⟩,Z1004,(R u106 Z1755 106),(R u57 Z2927 57)⟩,⟨⟨Z499,Z4004,Z499,Z499⟩,Z1183,(R Z2086 u42 42),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R u110 Z682 110),Z4099,(R u110 Z682 110),(R u110 Z682 110)⟩,Z1392,Z2411,Z3427⟩,⟨(R u65 Z847 65),Z1562,(R (R Z2670 u36 36) u56 56),Z3725⟩⟩⟩,⟨⟨⟨⟨Z35,Z3793,Z35,Z35⟩,Z894,Z1594,(R u120 Z2783 120)⟩,⟨⟨(R u71 Z331 71),Z3947,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1064,(R u37 Z1880 37),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z550,(R Z4032 u90 90),Z550,Z550⟩,Z1225,(R Z2217 u108 108),Z3259⟩,⟨⟨(R u71 Z742 71),Z4147,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1497,(R u110 Z2475 110),Z3512⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,Z935,Z1635,(R Z2829 u56 56)⟩,⟨⟨(R u71 Z370 71),Z3969,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1110,(R Z1931 u46 46),(R u121 Z3039 121)⟩,⟨⟨(R Z596 u108 108),Z4052,(R Z596 u108 108),(R Z596 u108 108)⟩,(R u121 Z1279 121),(R u110 (R u101 Z2310 101) 110),Z3318⟩,⟨Z777,Z1513,Z2554,Z3575⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3902,(R Z163 u36 36),(R Z163 u36 36)⟩,Z970,(R u101 (R u65 Z1692 65) 101),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z457,Z3989,Z457,Z457⟩,(R u7 Z1149 7),(R u101 (R u71 Z2000 71) 101),(R u121 Z3136 121)⟩,⟨⟨Z644,Z4074,Z644,Z644⟩,(R Z1365 u28 28),(R u110 (R u106 Z2374 106) 110),Z3341⟩,⟨Z803,Z1542,Z2639,Z3644⟩⟩,⟨⟨⟨Z290,Z3927,Z290,Z290⟩,(R Z1020 u116 116),(R Z1787 u36 36),(R u121 Z2931 121)⟩,⟨⟨Z515,Z4010,Z515,Z515⟩,Z1194,(R u121 Z2102 121),Z3202⟩,⟨⟨(R u110 Z694 110),Z4117,(R u110 Z694 110),(R u110 Z694 110)⟩,Z1428,Z2420,Z3443⟩,⟨(R u65 Z854 65),Z1566,(R u101 Z2729 101),Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3757,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z869,Z1581,(R u101 Z2745 101)⟩,⟨⟨(R u7 Z305 7),Z3936,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1028,(R u100 Z1848 100),(R u121 Z2936 121)⟩,⟨⟨Z525,(R Z4017 u90 90),Z525,Z525⟩,Z1210,(R u110 (R u106 Z2160 106) 110),(R Z3233 u64 64)⟩,⟨⟨(R u7 Z710 7),Z4122,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1446 u90 90) u124 124),Z2434,Z3455⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3824,(R u1 Z41 1),(R u1 Z41 1)⟩,Z909,Z1603,(R u120 Z2791 120)⟩,⟨⟨(R u7 Z339 7),Z3954,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1076,(R u101 Z1891 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R Z567 u28 28),Z4037,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1235,Z2222,(R u120 Z3292 120)⟩,⟨⟨(R u71 Z751 71),Z4156,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1502,(R u57 Z2493 57),Z3531⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3880,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z947,Z1646,(R u120 Z2837 120)⟩,⟨⟨(R u1 Z398 1),Z3975,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1124,(R u101 Z1938 101),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z605,Z4059,Z605,Z605⟩,(R (R Z1311 u28 28) u58 58),(R u110 (R u106 Z2356 106) 110),Z3323⟩,⟨Z787,Z1518,(R Z2588 u116 116),Z3596⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3907,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z991 u28 28),(R (R Z1734 u36 36) u42 42),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z477,Z3997,Z477,Z477⟩,(R u71 Z1169 71),(R u120 Z2051 120),(R u121 Z3144 121)⟩,⟨⟨Z673,Z4088,Z673,Z673⟩,Z1381,Z2388,Z3385⟩,⟨(R u1 Z814 1),Z1554,(R Z2644 u116 116),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,Z878,Z1585,Z2762⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3940,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1051,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u121 Z2940 121)⟩,⟨⟨Z532,(R Z4021 u90 90),Z532,Z532⟩,(R u120 Z1217 120),Z2170,Z3240⟩,⟨⟨(R u7 Z722 7),Z4130,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1470,(R (R Z2456 u46 46) u64 64),Z3472⟩⟩,⟨⟨⟨Z61,Z3837,Z61,Z61⟩,(R Z915 u90 90),Z1614,(R u120 Z2795 120)⟩,⟨⟨(R u7 Z343 7),Z3960,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1089,(R u101 Z1898 101),(R u57 Z3012 57)⟩,⟨⟨Z573,Z4043,Z573,Z573⟩,(R u57 Z1245 57),(R (R Z2245 u36 36) u42 42),(R u120 Z3299 120)⟩,⟨⟨Z764,Z4167,Z764,Z764⟩,Z1506,(R u121 Z2523 121),Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3886,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z954,Z1656,Z2845⟩,⟨⟨(R u65 Z424 65),(R Z3981 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1128,(R u37 (R u7 Z1962 7) 37),Z3105⟩,⟨⟨(R Z625 u5 5),Z4065,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1341,(R u110 (R u106 Z2366 106) 110),Z3328⟩,⟨Z795,Z1529,Z2592,Z3615⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3914,(R u100 Z187 100),(R u100 Z187 100)⟩,Z998,(R u106 (R u100 Z1752 100) 106),(R u57 Z2923 57)⟩,⟨⟨(R Z487 u90 90),Z4001,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u71 Z1175 71),(R u120 (R u100 Z2056 100) 120),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z678 u46 46),Z4092,(R Z678 u46 46),(R Z678 u46 46)⟩,Z1389,Z2404,Z3412⟩,⟨(R u65 Z840 65),Z1558,Z2651,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3780,(R u65 Z32 65),(R u65 Z32 65)⟩,Z884,Z1590,(R Z2774 u56 56)⟩,⟨⟨(R u71 Z327 71),Z3944,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1058,(R u37 Z1875 37),(R u121 Z2944 121)⟩,⟨⟨Z541,(R Z4027 u90 90),Z541,Z541⟩,Z1222,Z2193,Z3253⟩,⟨⟨(R u71 Z736 71),Z4142,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1494,(R (R Z2461 u46 46) u64 64),Z3501⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,Z922,(R Z1630 u64 64),Z2804⟩,⟨⟨(R u71 Z367 71),Z3964,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1104,Z1905,(R u121 Z3036 121)⟩,⟨⟨Z593,Z4049,Z593,Z593⟩,(R u121 Z1274 121),(R Z2299 u46 46),(R u120 Z3310 120)⟩,⟨Z772,Z1510,Z2541,Z3570⟩⟩,⟨⟨⟨Z153,Z3899,Z153,Z153⟩,Z964,(R u37 (R u1 Z1672 1) 37),(R u120 Z2887 120)⟩,⟨⟨Z446,Z3985,Z446,Z446⟩,(R u7 Z1139 7),(R u101 (R u71 Z1988 71) 101),(R u57 Z3112 57)⟩,⟨⟨Z632,Z4071,Z632,Z632⟩,(R Z1362 u28 28),(R u110 Z2370 110),Z3336⟩,⟨Z800,Z1536,Z2615,Z3620⟩⟩,⟨⟨⟨Z267,Z3924,Z267,Z267⟩,Z1017,(R u106 Z1756 106),(R u57 Z2928 57)⟩,⟨⟨Z503,Z4006,Z503,Z503⟩,Z1184,(R u121 (R u106 Z2093 106) 121),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u110 Z685 110),Z4100,(R u110 Z685 110),(R u110 Z685 110)⟩,Z1393,Z2414,Z3433⟩,⟨(R u65 Z849 65),Z1563,Z2700,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3810,(R u1 Z36 1),(R u1 Z36 1)⟩,Z897,Z1595,Z2784⟩,⟨⟨(R u71 Z332 71),Z3949,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1067,(R u37 Z1885 37),(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z553,(R Z4033 u90 90),Z553,Z553⟩,(R u120 Z1226 120),(R Z2218 u108 108),Z3260⟩,⟨⟨(R u71 Z745 71),Z4148,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1498,(R u110 Z2477 110),Z3519⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,(R u65 Z71 65),(R u65 Z71 65)⟩,Z938,Z1636,(R Z2830 u56 56)⟩,⟨⟨Z386,Z3970,Z386,Z386⟩,Z1119,(R u101 Z1932 101),(R u121 Z3040 121)⟩,⟨⟨(R Z597 u108 108),Z4054,(R Z597 u108 108),(R Z597 u108 108)⟩,(R u121 Z1280 121),(R u110 (R u101 Z2311 101) 110),Z3319⟩,⟨Z778,Z1514,(R Z2563 u58 58),Z3579⟩⟩,⟨⟨⟨Z178,(R Z3903 u90 90),Z178,Z178⟩,Z971,(R u101 (R u65 Z1698 65) 101),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨(R Z462 u42 42),Z3991,(R Z462 u42 42),(R Z462 u42 42)⟩,(R u71 Z1158 71),Z2011,(R u121 Z3137 121)⟩,⟨⟨(R Z647 u69 69),Z4077,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1366 u28 28),(R u110 Z2375 110),Z3353⟩,⟨Z804,(R Z1547 u90 90),Z2640,Z3645⟩⟩,⟨⟨⟨Z293,Z3928,Z293,Z293⟩,(R Z1021 u116 116),(R Z1788 u36 36),(R u121 Z2932 121)⟩,⟨⟨Z519,Z4011,Z519,Z519⟩,Z1196,(R u121 Z2106 121),(R u110 Z3204 110)⟩,⟨⟨(R u110 Z697 110),Z4118,(R u110 Z697 110),(R u110 Z697 110)⟩,Z1437,Z2424,Z3445⟩,⟨(R u65 Z856 65),Z1568,(R u101 Z2734 101),Z3752⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469152 ok2469152)
