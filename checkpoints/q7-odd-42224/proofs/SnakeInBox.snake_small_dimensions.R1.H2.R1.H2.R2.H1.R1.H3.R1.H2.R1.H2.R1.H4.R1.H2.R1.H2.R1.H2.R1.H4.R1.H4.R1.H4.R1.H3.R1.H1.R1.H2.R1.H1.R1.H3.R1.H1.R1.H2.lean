import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2483064 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3522881) (lf 286725) (lf 286725)) (node (lf 123705863954589) (lf 126458199326806) (lf 123705863954589) (lf 123705863954589)) (lf 35738356244527) (lf 7181475939)) (node (node (lf 95118293082253) (lf 3252619) (lf 95118293082253) (lf 95118293082253)) (lf 11879637157) (lf 57729259986953) (lf 7449960547)) (node (node (lf 99516071190675) (lf 98966515908636) (lf 99516071190675) (lf 99516071190675)) (lf 11879702701) (lf 8265082710607389065360) (lf 1007667)) (node (node (lf 50031738724379) (lf 117660227125306) (lf 50031738724379) (lf 50031738724379)) (lf 3825655861) (lf 119311441764505) (lf 3293443))) (node (node (node (lf 1409359877) (lf 3178833) (lf 1409359877) (lf 1409359877)) (lf 12013838499) (lf 1144019320927797406) (lf 13134568226422340206660)) (node (node (lf 1433735) (lf 10469212167) (lf 1433735) (lf 1433735)) (lf 58827831877675) (lf 8560262142083443769540) (lf 59930162339885)) (node (node (lf 7822122132367603810436) (lf 98967589650476) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12282405043) (lf 51132995510293) (lf 7986667575)) (node (node (lf 15944730714125) (lf 16912449600) (lf 15944730714125) (lf 15944730714125)) (lf 94905178124558541550600218) (lf 14967070931) (lf 3162383))) (node (node (node (lf 7231862348606289805445) (lf 3211615) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10773348923200854310916) (lf 1613893) (lf 57731273252903)) (node (node (lf 11879587985) (lf 14227767303) (lf 11879587985) (lf 11879587985)) (lf 90671650296583557193433100) (lf 7315529805) (lf 139104127590573)) (node (node (lf 100615985504407) (lf 100067638165556) (lf 100615985504407) (lf 100615985504407)) (lf 11363464594523139899412) (lf 103367511432038939215151126) (lf 14020088513050138345532)) (node (node (lf 846764701413228684) (lf 16912449603) (lf 846764701413228684) (lf 846764701413228684)) (lf 35738222026781) (lf 1826911) (lf 3277083))) (node (node (node (lf 110510650499205) (lf 3457383) (lf 110510650499205) (lf 110510650499205)) (lf 1368103) (lf 125908377182341) (lf 57731273498697)) (node (node (lf 46730922074131) (lf 98966247473176) (lf 46730922074131) (lf 46730922074131)) (lf 7449468967) (lf 1695943) (lf 16040960209)) (node (node (lf 84628054252200188107210760) (lf 109963377180726) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 93696104730989123407855654) (lf 6510288983) (lf 1040509)) (node (node (lf 14966579355) (lf 15033172047) (lf 14966579355) (lf 14966579355)) (lf 103916399665325) (lf 9371950412022486253726) (lf 3473717)))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 1106053) (lf 1106053)) (node (lf 123705863938193) (lf 126458870415456) (lf 123705863938193) (lf 123705863938193)) (lf 34638576148511) (lf 7181459491)) (node (node (lf 112711552966797) (lf 3449251) (lf 112711552966797) (lf 112711552966797)) (lf 15637815463) (lf 99135754527523827993837576) (lf 15906726115)) (node (node (lf 117110136283283) (lf 10469531676) (lf 117110136283283) (lf 117110136283283)) (lf 11879686289) (lf 5704933395) (lf 13651140118577370775602)) (node (node (lf 120407194837147) (lf 138550948364346) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542169) (lf 123709622493385) (lf 3449251))) (node (node (node (lf 4630683653) (lf 3391829) (lf 4630683653) (lf 4630683653)) (lf 15235080355) (lf 4362575929) (lf 13134568226422339960868)) (node (node (lf 1140957193) (lf 12080701492) (lf 1140957193) (lf 1140957193)) (lf 129205167038635) (lf 8560262142083443753096) (lf 15906726117)) (node (node (lf 30238247673875) (lf 11543273516) (lf 30238247673875) (lf 30238247673875)) (lf 12550856883) (lf 12544200349672429617172) (lf 1693418338057388088)) (node (node (lf 85837127663781805736280076) (lf 647235) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 105016045559963) (lf 53332555817045) (lf 3293455))) (node (node (node (lf 581639) (lf 3342687) (lf 581639) (lf 581639)) (lf 99517413499043) (lf 55531042086981) (lf 108203214755541699262988326)) (node (node (lf 1204243) (lf 15033171975) (lf 1204243) (lf 1204243)) (lf 90673421238059478307602444) (lf 100344827939109294114897932) (lf 69826438291503)) (node (node (lf 118209782145171) (lf 109963242962996) (lf 118209782145171) (lf 118209782145171)) (lf 103915996881045) (lf 119311441649815) (lf 16980476092)) (node (node (lf 4228128799) (lf 13422420040) (lf 4228128799) (lf 4228128799)) (lf 68723570860085) (lf 105785658223678075989245982) (lf 3506467))) (node (node (node (lf 110511187435657) (lf 3309933) (lf 110511187435657) (lf 110511187435657)) (lf 10846928735012479320070) (lf 8412670170696942895236) (lf 128108608659657)) (node (node (lf 15944596496389) (lf 10201096216) (lf 15944596496389) (lf 15944596496389)) (lf 12819243183) (lf 53331750395977) (lf 15906709681)) (node (node (lf 119307280507029) (lf 117659958689846) (lf 119307280507029) (lf 119307280507029)) (lf 105015642841255) (lf 5973401625) (lf 1040449)) (node (node (lf 1318945) (lf 16912449615) (lf 1318945) (lf 1318945)) (lf 139100906021037) (lf 6510338081) (lf 3408183)))) (node (node (node (node (lf 1204359) (lf 3490121) (lf 1204359) (lf 1204359)) (node (lf 1008894837821472912) (lf 138553766936676) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 105015911309471) (lf 15772475619)) (node (node (lf 385055) (lf 3187075) (lf 385055) (lf 385055)) (lf 127555161342116) (lf 119310502125765) (lf 15772442795)) (node (node (lf 99516071190661) (lf 13892812828) (lf 99516071190661) (lf 99516071190661)) (lf 3959857203) (lf 14698586323) (lf 15168323762)) (node (node (lf 120407194820755) (lf 13422362688) (lf 120407194820755) (lf 120407194820755)) (lf 11511056563710617616408) (lf 1008925627905638600) (lf 3383707))) (node (node (node (lf 11074084997) (lf 3539285) (lf 11074084997) (lf 11074084997)) (lf 29140078338083) (lf 565315) (lf 130307497435301)) (node (node (lf 5436088337) (lf 524295) (lf 5436088337) (lf 5436088337)) (lf 1053944579064430763) (lf 12175328519692063703106) (lf 130307900350637)) (node (node (lf 47832447000599) (lf 13892943916) (lf 47832447000599) (lf 47832447000599)) (lf 12550824083) (lf 118761551708308) (lf 8255135803)) (node (node (lf 103914654638235) (lf 14362001475) (lf 103914654638235) (lf 103914654638235)) (lf 855787295844221098) (lf 53332555767885) (lf 3211543))) (node (node (node (lf 1630343) (lf 3375461) (lf 1630343) (lf 1630343)) (lf 15369347237) (lf 117111747322053) (lf 131407143297191)) (node (node (lf 12013707411) (lf 15435874311) (lf 12013707411) (lf 12013707411)) (lf 130303739076749) (lf 13758931085) (lf 16040943791)) (node (node (lf 7896026205551422750854) (lf 117659824472116) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 846776247694688404) (lf 999917878962077846) (lf 8523735135)) (node (node (lf 6375596055) (lf 123158724870216) (lf 6375596055) (lf 6375596055)) (lf 68723839311925) (lf 140202833862871) (lf 3227943))) (node (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (lf 15503515811) (lf 98531217821735768159698950) (lf 15638257865)) (node (node (lf 46730922074117) (lf 116558433779736) (lf 46730922074117) (lf 46730922074117)) (lf 16040452267) (lf 14027432137) (lf 130857723101360)) (node (node (lf 7969714099905612644488) (lf 138550679928886) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855784546461073558) (lf 5973385289) (lf 794689)) (node (node (lf 18143888220177) (lf 117661971955796) (lf 18143888220177) (lf 18143888220177)) (lf 139100905971869) (lf 123709958062288) (lf 3309881)))) (node (node (node (node (lf 1597603) (lf 3260747) (lf 1597603) (lf 1597603)) (node (lf 6644129827) (lf 139654889193596) (lf 6644129827) (lf 6644129827)) (lf 140200551833775) (lf 1876069)) (node (node (lf 1187975) (lf 3441021) (lf 1187975) (lf 1187975)) (lf 127555161325704) (lf 128106595147913) (lf 59930565189677)) (node (node (lf 117108525670533) (lf 125354795368476) (lf 117108525670533) (lf 117108525670533)) (lf 3691405347) (lf 14698569875) (lf 974903)) (node (node (lf 981871590655615122) (lf 14362001472) (lf 981871590655615122) (lf 981871590655615122)) (lf 67624193450011) (lf 1794139) (lf 3293449))) (node (node (node (lf 13221601413) (lf 3490135) (lf 13221601413) (lf 13221601413)) (lf 55528894341157) (lf 1614019) (lf 1062975421309026468)) (node (node (lf 14026940557) (lf 13422878792) (lf 14026940557) (lf 14026940557)) (lf 26941055082509) (lf 1794243) (lf 15906676909)) (node (node (lf 84023517438318590189256710) (lf 125355869110316) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 31339638579221) (lf 1761367) (lf 8389501021)) (node (node (lf 103914654638229) (lf 15301640259) (lf 103914654638229) (lf 103914654638229)) (lf 855786745484361882) (lf 68725718556749) (lf 3490073))) (node (node (node (lf 9739988966106397196292) (lf 3506533) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 99517413499013) (lf 117111478853765) (lf 1071984270166769830)) (node (node (lf 7748434236364146507923) (lf 17046683655) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8707709976289488437388) (lf 647239) (lf 140203773485287)) (node (node (lf 31337759301641) (lf 138550545711156) (lf 31337759301641) (lf 31337759301641)) (lf 34638441930775) (lf 48934106603593) (lf 17114710206)) (node (node (lf 12819112095) (lf 139651399532616) (lf 12819112095) (lf 12819112095)) (lf 33538661785629) (lf 140202699612319) (lf 3522861))) (node (node (node (lf 9887797112474236461060) (lf 3359091) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 100617059360931) (lf 8486466157489704943750) (lf 1908937)) (node (node (lf 46732801122309) (lf 126454038577176) (lf 46732801122309) (lf 46732801122309)) (lf 1450033) (lf 15101206729) (lf 974931)) (node (node (lf 972865490711117960) (lf 109963645616186) (lf 972865490711117960) (lf 972865490711117960)) (lf 104465886920854) (lf 6510288921) (lf 3227907)) (node (node (lf 53328528777233) (lf 138552693194836) (lf 53328528777233) (lf 53328528777233)) (lf 1135011022429847708) (lf 1013431976446263456) (lf 3350935))))) (node (node (node (node (node (lf 286727) (lf 3547567) (lf 286727) (lf 286727)) (node (lf 123705863954585) (lf 138552827412566) (lf 123705863954585) (lf 123705863954585)) (lf 35738356211759) (lf 6778806307)) (node (node (lf 112710479126669) (lf 3375481) (lf 112710479126669) (lf 112710479126669)) (lf 11208532105) (lf 57729259970569) (lf 8255299691)) (node (node (lf 117108257235091) (lf 100066027552796) (lf 117108257235091) (lf 117108257235091)) (lf 1450159) (lf 1728595) (lf 811091)) (node (node (lf 10404368998033204142098) (lf 123157785346106) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953558553) (lf 123709622509769) (lf 3326211))) (node (node (node (lf 2483101701) (lf 3211601) (lf 2483101701) (lf 2483101701)) (lf 15235063971) (lf 4362592317) (lf 13134568226422340206628)) (node (node (lf 1433759) (lf 10470088732) (lf 1433759) (lf 1433759)) (lf 96218878664867) (lf 8560226109437932765320) (lf 68726792233005)) (node (node (lf 7822230218758660702340) (lf 100067101294636) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12550840499) (lf 12544200349672429731908) (lf 974953)) (node (node (lf 51129237020685) (lf 17046683712) (lf 51129237020685) (lf 51129237020685)) (lf 94905178115550791936065562) (lf 14967070875) (lf 3211535))) (node (node (node (lf 73735) (lf 3244383) (lf 73735) (lf 73735)) (lf 11611185315) (lf 55530505183301) (lf 56631493189671)) (node (node (lf 14027071633) (lf 14228185172) (lf 14027071633) (lf 14027071633)) (lf 90673421238059478307651620) (lf 6241755205) (lf 139104127393965)) (node (node (lf 118208171548823) (lf 102266661453876) (lf 118208171548823) (lf 118208171548823)) (lf 11363464596172608667668) (lf 103367511405016791359471638) (lf 2072812)) (node (node (lf 846763051944411276) (lf 16913031292) (lf 846763051944411276) (lf 846763051944411276)) (lf 68723839311931) (lf 52232909938719) (lf 3522845))) (node (node (node (lf 10268778629) (lf 3506535) (lf 10268778629) (lf 10268778629)) (lf 56628003266595) (lf 8412670172896167502018) (lf 7047274569)) (node (node (lf 29139004465171) (lf 100065759117336) (lf 29139004465171) (lf 29139004465171)) (lf 7449600047) (lf 1827023) (lf 16040960177)) (node (node (lf 84628054252200188107194376) (lf 12214460470) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 93696104730989123407855638) (lf 53332287348761) (lf 8523849825)) (node (node (lf 12819095703) (lf 15301640271) (lf 12819095703) (lf 12819095703)) (lf 103916399665309) (lf 1843297) (lf 3506485)))) (node (node (node (node (lf 1204357) (lf 3375433) (lf 1204357) (lf 1204357)) (node (lf 123705863905425) (lf 138553498501216) (lf 123705863905425) (lf 123705863905425)) (lf 69823216705591) (lf 15504023779)) (node (node (lf 918828891648401540) (lf 3473785) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879620745) (lf 99135754527527676485877768) (lf 15906726059)) (node (node (lf 86321931657349) (lf 13087506460) (lf 86321931657349) (lf 86321931657349)) (lf 1450129) (lf 6107619411) (lf 1859795)) (node (node (lf 102814874558611) (lf 139650460008506) (lf 102814874558611) (lf 102814874558611)) (lf 4362543157) (lf 123709622493337) (lf 3514795))) (node (node (node (lf 4630814725) (lf 3424597) (lf 4630814725) (lf 4630814725)) (lf 15235113123) (lf 4362575905) (lf 130307497681093)) (node (node (lf 2214731785) (lf 12214255623) (lf 2214731785) (lf 2214731785)) (lf 102816082649251) (lf 647245) (lf 16980484331)) (node (node (lf 47830433718291) (lf 13087637548) (lf 47830433718291) (lf 47830433718291)) (lf 12282388643) (lf 119311307530437) (lf 8389615675)) (node (node (lf 85837127663780156267462668) (lf 1597519) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 105015911276699) (lf 53332555816989) (lf 3326223))) (node (node (node (lf 1122439) (lf 3440993) (lf 1122439) (lf 1122439)) (lf 125906229436579) (lf 55531042021381) (lf 108203214782563847118569510)) (node (node (lf 1543675923) (lf 15033491552) (lf 1543675923) (lf 1543675923)) (lf 130303739125925) (lf 14027432133) (lf 13503584176538449985582)) (node (node (lf 118209782210711) (lf 12080242740) (lf 118209782210711) (lf 118209782210711)) (lf 103366241173668) (lf 999917878962176198) (lf 16980476092)) (node (node (lf 2080595991) (lf 13893173320) (lf 2080595991) (lf 2080595991)) (lf 33539064438813) (lf 123710025195735) (lf 3178789))) (node (node (node (lf 13490069641) (lf 3162479) (lf 13490069641) (lf 13490069641)) (lf 10847144907794593103878) (lf 8412670172895966150788) (lf 15638257893)) (node (node (lf 29139004497941) (lf 13087473688) (lf 29139004497941) (lf 29139004497941)) (lf 16040468655) (lf 53331750363153) (lf 15906513073)) (node (node (lf 119307280507017) (lf 123157516910646) (lf 119307280507017) (lf 119307280507017)) (lf 105015642841239) (lf 53332287332425) (lf 8523620417)) (node (node (lf 18144022470681) (lf 16913129596) (lf 18144022470681) (lf 18144022470681)) (lf 139100906021021) (lf 106389051217826615441096736) (lf 3473719)))) (node (node (node (node (lf 1335431) (lf 3162443) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 139653278580836) (lf 1335331) (lf 1335331)) (lf 140200551866551) (lf 15504007331)) (node (node (lf 647199) (lf 3219847) (lf 647199) (lf 647199)) (lf 1044931881714614408) (lf 119311039013063) (lf 1071986469458690218)) (node (node (lf 117108257235077) (lf 116558702215196) (lf 117108257235077) (lf 117108257235077)) (lf 3557187619) (lf 14295916691) (lf 1040503)) (node (node (lf 120409073901723) (lf 647232) (lf 120409073901723) (lf 120409073901723)) (lf 1531963) (lf 1008925627905638552) (lf 3178761))) (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (lf 55528357404707) (lf 581699) (lf 1062977070778040516)) (node (node (lf 9731940489) (lf 1105984) (lf 9731940489) (lf 9731940489)) (lf 1053944579064422562) (lf 1679555) (lf 139104127639725)) (node (node (lf 47832446984211) (lf 116559775957036) (lf 47832446984211) (lf 47832446984211)) (lf 6863008549520194945170) (lf 972894631594852500) (lf 2072701)) (node (node (lf 86322065875085) (lf 14362894422) (lf 86322065875085) (lf 86322065875085)) (lf 855787295844221082) (lf 68725987057749) (lf 3375385))) (node (node (node (lf 1122313) (lf 3391845) (lf 1122313) (lf 1122313)) (lf 12148056197) (lf 125907840344261) (lf 1071984270166999238)) (node (node (lf 14161191059) (lf 15436144742) (lf 14161191059) (lf 14161191059)) (lf 6936768500368374268044) (lf 15906480269) (lf 17114718439)) (node (node (lf 1253401) (lf 123157382692916) (lf 1253401) (lf 1253401)) (lf 103366241058964) (lf 999917328870719638) (lf 8523735103)) (node (node (lf 6375858207) (lf 125357748158536) (lf 6375858207) (lf 6375858207)) (lf 35738221912093) (lf 123710025162911) (lf 3309863))) (node (node (node (lf 24740957921293) (lf 3309935) (lf 24740957921293) (lf 24740957921293)) (lf 12282355879) (lf 127008023060679) (lf 15638241481)) (node (node (lf 46732801155093) (lf 117657945423896) (lf 46732801155093) (lf 46732801155093)) (lf 12819226791) (lf 15101206733) (lf 130857454665904)) (node (node (lf 972865490711134356) (lf 139650191573046) (lf 972865490711134356) (lf 972865490711134356)) (lf 104465887019174) (lf 48933972287513) (lf 3162371)) (node (node (lf 35736342732825) (lf 123159530176596) (lf 35736342732825) (lf 35736342732825)) (lf 139100905906333) (lf 1013431976446263456) (lf 3359035)))) (node (node (node (node (lf 873787397950718084) (lf 3293515) (lf 873787397950718084) (lf 873787397950718084)) (lf 87650737709102135901454371) (lf 140200551833759) (lf 57731139264581)) (node (node (lf 1302673) (lf 3383707) (lf 1302673) (lf 1302673)) (lf 1400875) (lf 119311039013061) (lf 68726792478765)) (node (node (lf 117110136348821) (lf 126454307012636) (lf 117110136348821) (lf 117110136348821)) (lf 3691405331) (lf 8043744303020015894674) (lf 8523800679)) (node (node (lf 981886983952629915) (lf 15033172032) (lf 981886983952629915) (lf 981886983952629915)) (lf 94902964506261946789871642) (lf 6376104027) (lf 3326217))) (node (node (node (lf 11074183301) (lf 3539287) (lf 11074183301) (lf 11074183301)) (lf 55528357404677) (lf 1630403) (lf 1062977070777794724)) (node (node (lf 10805715081) (lf 647175) (lf 10805715081) (lf 10805715081)) (lf 59926672416805) (lf 1925315) (lf 16980484301)) (node (node (lf 87421443301523) (lf 126455380754476) (lf 87421443301523) (lf 87421443301523)) (lf 11363464596172608782372) (lf 52232641470487) (lf 8389500989)) (node (node (lf 6936696433977169445004) (lf 15302418532) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1548349) (lf 51132995575837) (lf 3522841))) (node (node (node (lf 9740205138888510980100) (lf 3539301) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 125906229502117) (lf 125907571875973) (lf 1071983720075411622)) (node (node (lf 1220629) (lf 17046757502) (lf 1220629) (lf 1220629)) (lf 3288719399) (lf 778319) (lf 140203773452463)) (node (node (lf 84628054144109948558278664) (lf 139650057355316) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 31339772698647) (lf 5973401685) (lf 17114579134)) (node (node (lf 14966595743) (lf 14227767375) (lf 14966595743) (lf 14966595743)) (lf 68723570810925) (lf 140202699579551) (lf 3375413))) (node (node (node (lf 9887797121270329483268) (lf 3391859) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127005875298467) (lf 1646665) (lf 1925227)) (node (node (lf 83418980732527781374738436) (lf 138548666662936) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35737416622125) (lf 123709085524113) (lf 974899)) (node (node (lf 1269787) (lf 12482895930) (lf 1269787) (lf 1269787)) (lf 855784546461073558) (lf 5973286937) (lf 3252619)) (node (node (lf 35736342700049) (lf 139652204838996) (lf 35736342700049) (lf 35736342700049)) (lf 1135011022027194524) (lf 123709555343520) (lf 3375425))))) (node (node (node (node (node (lf 286739) (lf 3178821) (lf 286739) (lf 286739)) (node (lf 88521223381137) (lf 139652339056726) (lf 88521223381137) (lf 88521223381137)) (lf 35738356211743) (lf 7181492323)) (node (node (lf 112711552868493) (lf 3408249) (lf 112711552868493) (lf 112711552868493)) (lf 15637733541) (lf 99135754527527676485877828) (lf 7449960491)) (node (node (lf 99516339626131) (lf 102265050841116) (lf 99516339626131) (lf 99516339626131)) (lf 11879686289) (lf 5839167571) (lf 811059)) (node (node (lf 87421711769747) (lf 125356808634426) (lf 87421711769747) (lf 87421711769747)) (lf 4362543159) (lf 123709622509721) (lf 3350935))) (node (node (node (lf 4630585349) (lf 3342673) (lf 4630585349) (lf 4630585349)) (lf 11476983971) (lf 4362592313) (lf 13134550210374361710628)) (node (node (lf 927837191354318982) (lf 11543085063) (lf 927837191354318982) (lf 927837191354318982)) (lf 102816082665643) (lf 8560262138234951729288) (lf 13429720636300764741676)) (node (node (lf 7822230220957683957892) (lf 102266124582956) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12148170915) (lf 12544200349672429731860) (lf 974905)) (node (node (lf 85835946946058649289785356) (lf 13422362691) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 105016045559987) (lf 14698569883) (lf 3244303))) (node (node (node (lf 188423) (lf 3277151) (lf 188423) (lf 188423)) (lf 12148056227) (lf 55531042054213) (lf 108203214782563847118798918)) (node (node (lf 14027202705) (lf 14362001415) (lf 14027202705) (lf 14027202705)) (lf 90673421238059478307651596) (lf 7315497029) (lf 9298226494919463764140)) (node (node (lf 118209782161559) (lf 12080119860) (lf 118209782161559) (lf 118209782161559)) (lf 103915996995749) (lf 103367511432038939215052822) (lf 16980476092)) (node (node (lf 846764701413179532) (lf 17046683715) (lf 846764701413179532) (lf 846764701413179532)) (lf 33539064504365) (lf 105784551419033653416149022) (lf 3359011))) (node (node (node (lf 13490004101) (lf 3539303) (lf 13490004101) (lf 13490004101)) (lf 56628540137507) (lf 7822338331541218279556) (lf 7047258185)) (node (node (lf 46731190509587) (lf 102264782405656) (lf 46731190509587) (lf 46731190509587)) (lf 11879702699) (lf 1958095) (lf 16040927409)) (node (node (lf 88520954929301) (lf 13893025846) (lf 88520954929301) (lf 88520954929301)) (lf 93696104703966975552176150) (lf 5973401673) (lf 8523849793)) (node (node (lf 14966579351) (lf 15302516836) (lf 14966579351) (lf 14966579351)) (lf 139100906021045) (lf 53332690051105) (lf 3522869)))) (node (node (node (node (lf 1335429) (lf 3408201) (lf 1335429) (lf 1335429)) (node (lf 725166411895472272) (lf 139653010145376) (lf 725166411895472272) (lf 725166411895472272)) (lf 96114251527134608856825886) (lf 15772459235)) (node (node (lf 918828892453707908) (lf 3506553) (lf 918828892453707908) (lf 918828892453707908)) (lf 15637717129) (lf 99135754527527676485861384) (lf 16040943843)) (node (node (lf 99516339658901) (lf 109961632350236) (lf 99516339658901) (lf 99516339658901)) (lf 1466419) (lf 5839151123) (lf 1859763)) (node (node (lf 120407060603027) (lf 548928) (lf 120407060603027) (lf 120407060603027)) (lf 3825639449) (lf 119311307448473) (lf 3522821))) (node (node (node (lf 78582687194285503361908741) (lf 3473749) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8338730055520019054755) (lf 4362543153) (lf 125909316706469)) (node (node (lf 3288473609) (lf 12214919222) (lf 3288473609) (lf 3288473609)) (lf 129204361715875) (lf 745551) (lf 15906726061)) (node (node (lf 30238650343447) (lf 109962706092076) (lf 30238650343447) (lf 30238650343447)) (lf 12282388627) (lf 119311307415701) (lf 8523833403)) (node (node (lf 85837127663781805736230924) (lf 14227767363) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 105015911211163) (lf 68725718605909) (lf 3195157))) (node (node (node (lf 1237127) (lf 3490145) (lf 1237127) (lf 1237127)) (lf 12148121765) (lf 97926090784102505085681668) (lf 131407143526599)) (node (node (lf 10134659219) (lf 15301640199) (lf 10134659219) (lf 10134659219)) (lf 103915728511141) (lf 15906513101) (lf 16040943847)) (node (node (lf 6715326495144419672198) (lf 13893009460) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103366241173652) (lf 999917878962176150) (lf 2089087)) (node (node (lf 6375596059) (lf 116561655005256) (lf 6375596059) (lf 6375596059)) (lf 35738221977645) (lf 140202833862875) (lf 3309861))) (node (node (node (lf 13490135177) (lf 3211631) (lf 13490135177) (lf 13490135177)) (lf 11745419427) (lf 1630279) (lf 15638257865)) (node (node (lf 46731190542357) (lf 109961363914776) (lf 46731190542357) (lf 46731190542357)) (lf 11745452199) (lf 12396644407632502292496) (lf 130857723298000)) (node (node (lf 119307280490633) (lf 125356540198966) (lf 119307280490633) (lf 119307280490633)) (lf 100617327796375) (lf 6510288981) (lf 1024097)) (node (node (lf 35736342749213) (lf 17046683727) (lf 35736342749213) (lf 35736342749213)) (lf 103915996946589) (lf 123710025179345) (lf 3506487)))) (node (node (node (node (lf 1335443) (lf 3195211) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 138553901154406) (lf 2617548835) (lf 2617548835)) (lf 140200551866543) (lf 15772442787)) (node (node (lf 647215) (lf 3391869) (lf 647215) (lf 647215)) (lf 127554490237064) (lf 114912455614601) (lf 1941613)) (node (node (lf 117110136316053) (lf 117658213859356) (lf 117110136316053) (lf 117110136316053)) (lf 3557187603) (lf 14698602707) (lf 974951)) (node (node (lf 120409073868947) (lf 1695808) (lf 120409073868947) (lf 120409073868947)) (lf 34638576115739) (lf 977398781112287384) (lf 3211529))) (node (node (node (lf 10000375941) (lf 3408215) (lf 10000375941) (lf 10000375941)) (lf 55528894275619) (lf 680003) (lf 1062977070778040484)) (node (node (lf 10805715085) (lf 1597575) (lf 10805715085) (lf 10805715085)) (lf 1417261) (lf 1794253) (lf 16980484325)) (node (node (lf 47832447049751) (lf 117659287601196) (lf 47832447049751) (lf 47832447049751)) (lf 1482805) (lf 117112082825364) (lf 8389615725)) (node (node (lf 103914386186389) (lf 15033172035) (lf 103914386186389) (lf 103914386186389)) (lf 855787295844155546) (lf 53332555767837) (lf 3408153))) (node (node (node (lf 40133852209157) (lf 3424613) (lf 40133852209157) (lf 40133852209157)) (lf 15369412773) (lf 112713432342661) (lf 1071984270166999206)) (node (node (lf 10403111059) (lf 16912449543) (lf 10403111059) (lf 10403111059)) (lf 8707709976289488486564) (lf 1062963875027648652) (lf 16040911023)) (node (node (lf 13745439023113) (lf 125356405981236) (lf 13745439023113) (lf 13745439023113)) (lf 1499191) (lf 1777753) (lf 140203773386943)) (node (node (lf 10805829787) (lf 126457259802696) (lf 10805829787) (lf 10805829787)) (lf 68723839311917) (lf 140202833862815) (lf 3326247))) (node (node (node (lf 24740957888517) (lf 3342703) (lf 24740957888517) (lf 24740957888517)) (lf 15503581351) (lf 7896134315035445444742) (lf 1908965)) (node (node (lf 46731190509573) (lf 123155503644696) (lf 46731190509573) (lf 46731190509573)) (lf 16040452263) (lf 123709085556881) (lf 129757943038128)) (node (node (lf 972861642219094152) (lf 12482773050) (lf 972861642219094152) (lf 972861642219094152)) (lf 104465887019158) (lf 5973385241) (lf 3187075)) (node (node (lf 53328528777241) (lf 125358553464916) (lf 53328528777241) (lf 53328528777241)) (lf 851282596235411612) (lf 123709958062240) (lf 3391803)))) (node (node (node (node (lf 1089541) (lf 3342667) (lf 1089541) (lf 1089541)) (lf 11208532131) (lf 860289795624386718) (lf 59930162520101)) (node (node (lf 1433745) (lf 10200743943) (lf 1433745) (lf 1433745)) (lf 32438747504683) (lf 128107668906181) (lf 68726792429645)) (node (node (lf 117110136283269) (lf 138548935098396) (lf 117110136283269) (lf 117110136283269)) (lf 3959840803) (lf 1744981) (lf 7986798679)) (node (node (lf 981886983952621714) (lf 15301640256) (lf 981886983952621714) (lf 981886983952621714)) (lf 94905178124558541550665770) (lf 8255168603) (lf 3178765))) (node (node (node (lf 13221666949) (lf 3178845) (lf 13221666949) (lf 13221666949)) (lf 55528894275589) (lf 1728707) (lf 1892455)) (node (node (lf 11879456905) (lf 1105999) (lf 11879456905) (lf 11879456905)) (lf 59927477723173) (lf 1925339) (lf 16980484269)) (node (node (lf 100615582834835) (lf 138550008840236) (lf 100615582834835) (lf 100615582834835)) (lf 11363464596172608782356) (lf 52232641372183) (lf 8389369917)) (node (node (lf 720662262378037388) (lf 15435874371) (lf 720662262378037388) (lf 720662262378037388)) (lf 35738222026805) (lf 68725718556701) (lf 3195163))) (node (node (node (lf 84122371432581) (lf 3359079) (lf 84122371432581) (lf 84122371432581)) (lf 125906229436549) (lf 125908377247941) (lf 1908841)) (node (node (lf 15944596496403) (lf 85772107743256) (lf 15944596496403) (lf 15944596496403)) (lf 3154468903) (lf 909391) (lf 9372022478413690945710)) (node (node (lf 84628054252200188107210772) (lf 12214337590) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 30239992635415) (lf 48934106603545) (lf 140203706269886)) (node (node (lf 10671579287) (lf 14228774996) (lf 10671579287) (lf 10671579287)) (lf 68723570810909) (lf 8265145767599913156766) (lf 3391797))) (node (node (node (lf 86321394720901) (lf 3506547) (lf 86321394720901) (lf 86321394720901)) (lf 127005875364007) (lf 48933166964805) (lf 7449976939)) (node (node (lf 83418980840616371454885892) (lf 139648178307096) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 35737416605713) (lf 14027399313) (lf 1007715)) (node (node (lf 32437673631771) (lf 13893058618) (lf 32437673631771) (lf 32437673631771)) (lf 35737953558581) (lf 123709622509781) (lf 3260675)) (node (node (lf 53330676293657) (lf 123159664394326) (lf 53330676293657) (lf 53330676293657)) (lf 1564735) (lf 1859683) (lf 3408193))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342661) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123705863938201) (lf 125359358771296) (lf 123705863938201) (lf 123705863938201)) (lf 34638576148527) (lf 6913024035)) (node (node (lf 95118293049477) (lf 3424633) (lf 95118293049477) (lf 95118293049477)) (lf 11879637129) (lf 99135164195684672269221896) (lf 16040960235)) (node (node (lf 117108525670547) (lf 10469507100) (lf 117108525670547) (lf 117108525670547)) (lf 1450157) (lf 6107603027) (lf 679987)) (node (node (lf 102815008792731) (lf 126456320278586) (lf 102815008792731) (lf 102815008792731)) (lf 3825655833) (lf 119311441666201) (lf 3416479))) (node (node (node (lf 2483200005) (lf 3375445) (lf 2483200005) (lf 2483200005)) (lf 12013854883) (lf 4362592289) (lf 13134568224772871192612)) (node (node (lf 1187857) (lf 11543830572) (lf 1187857) (lf 1187857)) (lf 102815948431523) (lf 8560262142083443769480) (lf 13429788191944845393964)) (node (node (lf 1237015) (lf 11543248940) (lf 1237015) (lf 1237015)) (lf 12148170899) (lf 12544182333624451366932) (lf 860249)) (node (node (lf 85837127663781805736280084) (lf 13423370312) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105016045559979) (lf 122060489244826) (lf 3260687))) (node (node (node (lf 319495) (lf 3318163) (lf 319495) (lf 319495)) (lf 15369281699) (lf 55530236715013) (lf 108203214782563847118798886)) (node (node (lf 7674638256168252833928) (lf 14362402902) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 90673421238057828838834188) (lf 7315628109) (lf 1957999)) (node (node (lf 100615985488019) (lf 13087703092) (lf 100615985488019) (lf 100615985488019)) (lf 103915996995733) (lf 122610110881943) (lf 2072764)) (node (node (lf 1302559) (lf 17047249022) (lf 1302559) (lf 1302559)) (lf 33539064504349) (lf 105785658228184424664121374) (lf 3457315))) (node (node (node (lf 10268844169) (lf 3244397) (lf 10268844169) (lf 10268844169)) (lf 56628540203047) (lf 8412634141899923931268) (lf 15638257893)) (node (node (lf 46732801122323) (lf 10201071640) (lf 46732801122323) (lf 46732801122323)) (lf 11879702695) (lf 1712209) (lf 16040730801)) (node (node (lf 84122774184073) (lf 116560447045686) (lf 84122774184073) (lf 84122774184073)) (lf 93696104730989123407757334) (lf 48934106505241) (lf 1040481)) (node (node (lf 14966841503) (lf 15435874383) (lf 14966841503) (lf 14966841503)) (lf 103916399599773) (lf 6510338129) (lf 3359031)))) (node (node (node (node (lf 1597573) (lf 3457353) (lf 1597573) (lf 1597573)) (node (lf 1008894837821505680) (lf 126459138850916) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 105015911309487) (lf 15369789603)) (node (node (lf 647185) (lf 3539321) (lf 647185) (lf 647185)) (lf 96768164659336) (lf 114912455614661) (lf 16040943787)) (node (node (lf 117108525703317) (lf 10469629980) (lf 117108525703317) (lf 117108525703317)) (lf 3691421747) (lf 14430150867) (lf 1728691)) (node (node (lf 120409073885339) (lf 1597504) (lf 120409073885339) (lf 120409073885339)) (lf 4362543129) (lf 123709622395033) (lf 3547567))) (node (node (node (lf 10000343173) (lf 3490133) (lf 10000343173) (lf 10000343173)) (lf 1351717) (lf 96716463925156082222497824) (lf 128108474179749)) (node (node (lf 5435957257) (lf 12483354682) (lf 5435957257) (lf 5435957257)) (lf 1053937981860438178) (lf 876623) (lf 139104127639781)) (node (node (lf 47830836387863) (lf 11543371820) (lf 47830836387863) (lf 47830836387863)) (lf 12550824099) (lf 118761551708356) (lf 8255266875)) (node (node (lf 88521223397525) (lf 14228676692) (lf 88521223397525) (lf 88521223397525)) (lf 102816351084699) (lf 51133398294557) (lf 3277077))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (lf 11611185285) (lf 97926681079912863791333380) (lf 127008828350631)) (node (node (lf 10403094675) (lf 15301927012) (lf 10403094675) (lf 10403094675)) (lf 130304812884133) (lf 15906480325) (lf 17114718443)) (node (node (lf 7895918115861830975622) (lf 116560312827956) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 99517749035156) (lf 972895731106496662) (lf 8523833439)) (node (node (lf 4228112407) (lf 117661166649416) (lf 4228112407) (lf 4228112407)) (lf 35738221977629) (lf 123710025195679) (lf 3211559))) (node (node (node (lf 7379382255801213173892) (lf 3244399) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12282290339) (lf 56630687899719) (lf 1908967)) (node (node (lf 29138736029701) (lf 10201194520) (lf 29138736029701) (lf 29138736029701)) (lf 12819226795) (lf 123709085556937) (lf 130857723297968)) (node (node (lf 720660063086346376) (lf 126456051843126) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015642742935) (lf 53332287332377) (lf 1024065)) (node (node (lf 35736342749209) (lf 17047347326) (lf 35736342749209) (lf 35736342749209)) (lf 139100905971885) (lf 123710025179297) (lf 3522871)))) (node (node (node (node (lf 1597587) (lf 3244363) (lf 1597587) (lf 1597587)) (node (lf 2886000675) (lf 139653412798566) (lf 2886000675) (lf 2886000675)) (lf 140200551866527) (lf 8634112179769926238370)) (node (node (lf 9961593105864873607174) (lf 3416479) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 127555161342088) (lf 119310502125705) (lf 68726792478821)) (node (node (lf 99516339626117) (lf 123155772080156) (lf 99516339626117) (lf 99516339626117)) (lf 3959873587) (lf 14430134419) (lf 974935)) (node (node (lf 837756402579759250) (lf 14227767360) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638576050203) (lf 1008925627905540248) (lf 3227913))) (node (node (node (lf 11074117765) (lf 3473751) (lf 11074117765) (lf 11074117765)) (lf 29140078338053) (lf 811075) (lf 1044961022799544484)) (node (node (lf 11879456909) (lf 13422362631) (lf 11879456909) (lf 11879456909)) (lf 59926672416811) (lf 1925325) (lf 15906676941)) (node (node (lf 84022336846697872777953286) (lf 123156845821996) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 31339638579237) (lf 118761551593620) (lf 8389615709)) (node (node (lf 103914386186381) (lf 15033983072) (lf 103914386186381) (lf 103914386186381)) (lf 846779546229620890) (lf 53332555702301) (lf 3424537))) (node (node (node (lf 40133852274697) (lf 3457381) (lf 40133852274697) (lf 40133852274697)) (lf 15369281669) (lf 125908377215173) (lf 1044962122311188646)) (node (node (lf 12013756563) (lf 16912539772) (lf 12013756563) (lf 12013756563)) (lf 8707655931444491223180) (lf 663631) (lf 17114718383)) (node (node (lf 18143619768329) (lf 126455917625396) (lf 18143619768329) (lf 18143619768329)) (lf 34638441930791) (lf 53332287348821) (lf 17114710238)) (node (node (lf 10805829783) (lf 138551887888456) (lf 10805829783) (lf 10805829783)) (lf 68723839311901) (lf 140202699612375) (lf 3457325))) (node (node (node (lf 42334217805837) (lf 3482023) (lf 42334217805837) (lf 42334217805837)) (lf 15503646887) (lf 8486430125394151096454) (lf 15638241481)) (node (node (lf 46732801187861) (lf 125354526933016) (lf 46732801187861) (lf 46732801187861)) (lf 16040583343) (lf 14027432081) (lf 974947)) (node (node (lf 972865490711134344) (lf 13087752250) (lf 972865490711134344) (lf 972865490711134344)) (lf 100617260679318) (lf 6510288969) (lf 3195139)) (node (node (lf 35736342732817) (lf 126458065109076) (lf 35736342732817) (lf 35736342732817)) (lf 1135011022429913260) (lf 123709957996704) (lf 3277119)))) (node (node (node (node (lf 872488965) (lf 3440973) (lf 872488965) (lf 872488965)) (lf 11476967587) (lf 1144019321196232862) (lf 59930162274341)) (node (node (lf 1302663) (lf 10201653272) (lf 1302663) (lf 1302663)) (lf 32438613270563) (lf 119310502109321) (lf 68726792429613)) (node (node (lf 6641530511650192507012) (lf 139648446742556) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959840787) (lf 46734814781461) (lf 7986798647)) (node (node (lf 1286173) (lf 15435874368) (lf 1286173) (lf 1286173)) (lf 94905178124558541550665754) (lf 6376087579) (lf 3244301))) (node (node (node (lf 13221798021) (lf 3277149) (lf 13221798021) (lf 13221798021)) (lf 10773132750418740527108) (lf 1859779) (lf 57731273482311)) (node (node (lf 14026940553) (lf 1695879) (lf 14026940553) (lf 14026940553)) (lf 59926403915789) (lf 1053962173398220994) (lf 15906480301)) (node (node (lf 118207768879251) (lf 139649520484396) (lf 118207768879251) (lf 118207768879251)) (lf 11363446580124630417428) (lf 103367511432038939215151174) (lf 68726792364093)) (node (node (lf 846764701413228692) (lf 15436636262) (lf 846764701413228692) (lf 846764701413228692)) (lf 35738222026797) (lf 105181121531399715726917660) (lf 3244315))) (node (node (node (lf 9731907717) (lf 3408231) (lf 9731907717) (lf 9731907717)) (lf 8412526040113556504708) (lf 117111747289221) (lf 7047274597)) (node (node (lf 29138736029715) (lf 94568200896536) (lf 29138736029715) (lf 29138736029715)) (lf 4228243495) (lf 1712335) (lf 16040960233)) (node (node (lf 84628054252196339615170568) (lf 13087719478) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 93694038668630720082395158) (lf 53332287348809) (lf 140203706269886)) (node (node (lf 12819095707) (lf 14362001487) (lf 12819095707) (lf 12819095707)) (lf 68723570745373) (lf 9371954918371161129118) (lf 3424565))) (node (node (node (lf 95117487743109) (lf 3539315) (lf 95117487743109) (lf 95117487743109)) (lf 8486322024707295297670) (lf 40136939708425) (lf 7315742763)) (node (node (lf 86321931657363) (lf 94568469331996) (lf 86321931657363) (lf 86321931657363)) (lf 11879702701) (lf 15101206673) (lf 1007699)) (node (node (lf 32437539397651) (lf 116560715481146) (lf 32437539397651) (lf 32437539397651)) (lf 31339772813337) (lf 119311441764553) (lf 3285391)) (node (node (lf 88521357631641) (lf 125358687682646) (lf 88521357631641) (lf 88521357631641)) (lf 35738356244535) (lf 6913040483) (lf 3440961))))))
set_option maxRecDepth 524288 in
private def p2483064 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e044098b77122e197448888a3148e246432f891b09f22d6c3698a3f0eb21d5c0f380a4972f1b3c35586ec972b1b3430886529727172c28a854a972317343ab4b8f8a2214ba5c6c30301492e2e354860d0c652e260898532970f1b4c13b865496f31104564481396f2204c38b89150e2a246c389891f170b17445c1c6d30ead204e4098b81923e1da44834a3d8cf21bd2409c7290aaa204c48a85610aca245c4868a3d16ff13e42f84a3d8e52204c48a8561122e1734488890b147a2df648e8b7b8ede241a51ec7430d5628f2409c81316f3245c5bbc771120d2dd627e80a4947b1aec25f48138ba2155448888a30eae1d6c36b85f50be2076451e47758eea204c2584b73828a2be25b8c311077a0cea5b7c5ff0c452db61b183610266099c1328a5696d7224c3bb4b6988f219c423a4b6783be065a33ec67d0d0218825b2c5050a812d8e24480af09092d860798573067a1c1c2934b5f8e5a0e725aec62514c60cea5adc6d706061bca5acc899105722244154afb870a2bea59ecb51167a02925a8c2a516a12d5e239855296ab183c31a4815902a12c25a9c3e107652d4620783b0969f0efc4c44b4d8ee2282a5a5c415082e02925a4c6b513392d1e2e8875a8817102c4d14b45854e0eda5a1c10f1683143c2984b3f86522cf60c3841107652cee3b8896a96731dc44c14b378ed2247a58cc3b3076e076458c4b3587d61d1a599c41306e92cc61398371881e0dc2597c70b0a612cb63b788e6965704141a64b2989f2163c2fd4b27879a0ef44924b25852e087414c4b2384e60292590ca7b0a4d2c7e1818296963b0f341e8893c96370c1c128829896330bbc0524b17848e0a5258ac60b0c652c4e12483508d831b0431a4b118d6a18d2587c6950e852c3618386bd0de92c2e2f885fb03b60832584c24d060e0a62583c41b06e92c162678742960709dc14a4b0187de0d2a562c6bd060e2b1257fc6d30eb12bf635e874295f70ffc2174af988e6153a57bc88b14c22b8a57ac77112a52bce536864895e3267c577cae313392bb622b863695d709bc195837695d31d9c4d14ae795020cfa572c30f07020cfa571c5ff0cbe1892570c01b15bf10e421d84a495bb298c312485790ae21dc4164adb85d22b660ec80a48f871e3c3e147d790ee1f5a51cca3910a52b5e44b885295ab15b455d8ac295a70a6414b821d04bd2b46122834a959f1af43a24acd8a2214c2565c4a7094a132c2354aa58e16183c55285329593156c563c5050a4d2b1627c86f4958716d42b685289583133c37a47bd91261ef255fc10915452af6193810106992aee557872895732abc2944ab7860e249a55ac8850e512ace2c6810302e92ac62938aaf94962212556c24d127126be4d7801a955713e42534aa9918627740524aa789f217ea552c10300352a8e28980d89453269c45c8a2890ab222442a497792ee22bc00d4aa18cea274a54fc1150b1a05d254ec67704aa0a5254dc1e103312a661b18a9782ba1f9e3f3889b0f652a5604b84b10f46224c40a4a9386e60ddc0f1814e909b213c4264a918a1e153a547c32702120d323f7c78f0fdd221e4448886951b182c3358654951729ac4414a8983ba03540a64a878a1e1532542c5110e212a0e2b489ce95031e3c3f24a7f8a1e152a53ec6e10bed1f763ee88970f6929ee3c587e294f3040c53bc5130a6129d64e6855b139d29ce10580a490f321e43844a71812e016c3d088910f2529be08d83508f57020416c4785812e1e143d54a5984720cea417c22504fd096e35c825b0c691e463c88a3a8f171e2c4174895912e2252524c255069d291627f85f6939729a4441479f8d761d0a3c8ca490eae1b4c4ea88b91396269c23b86cf0dae1b1c3ad879f0e861d1c34a86df0dc21b8c35a86bb07e20f9425f8991148a258420d80a514de273c38e832113a6275445c89a70f2229641c788ed00ce0a645328a2910bb146438847918bfe220c44287910f0e217442986470c460984117829094df14542d3855301aa065a522c99106aa10740ec85f7148929b64288a6b913621723fdc7fb14d3226c3f34a6784aa19d41858299017e1bd2532c2230c2d29764438a5b91121ffa52bc007012e1ddc44987a28f3f1d6c52b89488ef70c4418789790826258203dc1ad034e01ec0bf879f0ef3001c3bd877894af29243ab86d313aa295c52e8961061e1d0c3a386950d6a296c1dd89d3067617fc3118a638fc2298643b885694bf0eec3a24a5d94ae1d5c36989d50e2a292436b88b91396104c20d899112f2029418883bd14b222143c387dd06761d0c52dc6bd0d6a24b411c89d294b31ca42aa877113a213fc2f84a578716264252ac5150aa5294e187833c90031e3c4004a51824e0d8a524c7570da629244ea4a4f88260fd2526c7711321292e44b88289493197c4e98a478d6a1d0a522c77113a1290e04d809d08391f7e00384b10ef2220440b47898f121f7a520c631053128fe27f830b0de51e0e00387850f0528ee51d89d6947b13fc0524a3b8ede264251cc897110928de4428a35912e1f72519c74313ad28c618386ee945f09341a54a2d841208040524a2b8eaa1bc2514c24504a6006a513c66f04ee0a5a25dc4bb003528962a0870706c5288e51185610aee273a511c9fd0aca2742510c5610af223ca50fc9f10ac227ca50ec4570a5d286e45683851165) (q (ReplayFast.packedGroup 6 0x6a43dc95f003521de4c7801a90e3251c00d486b9366006a430c9bf0035213e485801a908f26ec00d4839938e006a40fc92b0035206e4d3801a8ff326ac00d44b98972006a21dc43b003510f621e801a896712cc00d44398872006a21fc43f00351f563fc87d48f371fe43cd44b1908e12c204bc847012d001e42380068f33211c3cc477d90e21df23e8c8810fa1205644988148eef224c3bb47ad91261eb23c6c8910f19200e448886a805b200c01647d990061f623d4c8970f511fd644b87f49023213c41c480f909e20423d0c8770f411f2643b88608f8f21dc40747a591361e92384c87d0e111f1643f87088f5321ec38444c9903e1322258c81b0961086e3e4821a8f4b1f1410d47a18f8e086a04bc7a9012d1e363d080968f031e9404b402d8f1a00b2003c781000d1df63be800696db1c745b64129808a04a25d6c00f17592cf61948b3c97bf10dc6004adf8ab62f7a552c43f15492b2e56f8aca94e3010c5384ca38aba328a602c575180930ae33c8c2a986714442d34b6f8cbe2dba5b4c43b16d12e861c58b7096a30ca45a84b3186522cc258dc67516352a760368a9c84d3011c1344137808a04da135c04704d51b2e26e86ca889f10c422745c989b617222e2c4db0b89171e26d85c6889b10c4226405b8086016a02cc04300b111c6024847089db135c2764139808a04e2280c4e31741119621c846480df012c03744df89be14020a7c04d029d05460268150829b01340a6482f85da20ba13fc04f04fd287e6398a1e8bbf138c2ef451b887a146a231c43908c5119e21c846688d310e42344a65887e299230bc43f0c2d178627185e08bbb138c2ee4479887611e223ac43b08e91b7627286dc88ef10ec23b42f185e230ca544c04d151132ae27d80a4995317fc3234ca78ba217d2652c4730ca5328e28281310a811e9e3d3809696d7001c5b587b08eef1ddc0034ca180be0a3a64fc88b14c218a264ec39f0fb61fce44d87f295b7030456d4c9b8c1e08b264cc7050c45325e0a483748ee7001c120877311221f2a64ac5d1192713e42c185f090f3226c43c430186120c040524c91854e0ec2647c13b0a320362646c3050149322e031817697ef052c1ba48298e521f9644788851006225c3f2882917ee0cf2644c04d009e0dea643c6d70de125f60a28550915f25f44574c85865232061f38c8099070ca4640c2a9076131fe35c863a98fb19943944c7b910a2ef263cc51f0a4531de2b8856d13a131d635c82510c751fde27184df0bf1103620687f7012d1e9e43887a697b71c4c5ed4c738ada156c4fe4c718e2e1c644b44c6f8d7e1bc2636c381071a238a235c43908d531ae3368c698da61bca633c06b018d319636786ad0de129461fe8a508a3f1c0c28f862498c704fc2a64c618ec2268a62fc5050a493176130829096470dd41b981411645316e09e816e98b300ec0924c57824e05ba5e3c713178d3156036817898a70dbc1474c518832106c0524c4f828a05da626c8331105312e03380c6989319d4623c6a9188b183431a4c438eda266a620c5050a8530fe019828e987b09d436d8654974701945d14c3b977a274261cc6fb0df2306a61bc60b184122be45780a4986b25d44d1895d08261d6a619c68f055d30c612b8634985f090c15382d2985b0a9c1164c2b861601ac14b4c29810208140e24c2791221dcc0034c2587022572611c1270a851e5e4408796955f2abc2914c218da6194a60fc4850a7e20cc4054c1d8a0a306e19e8a7b0a4930661e889a2903b20742584c178a1e14ca60ac6870de5304e19183e106a130460b187dd0679303e18883bd067930361878364981703ac1e3833c9813143c2bf853095b30ddc1ba82f315b1301e1a7870f0a6530161c680f302c5300e2828559088a149c42b86209803181430387de8ff70e0c1ff8317085e1fec5fa4bff8dfe1492094c12d0252295a5fec30f067d2fee130837697f30e241a14bd7888a2f5a5fbc7070a492d663a08b590a492fd6098872106c52fce2378648911309bc54947bb8c8a1b1c37847b791121eda3c7c78f0f752fc61c489a28f471e8c04b4bef8fba058a5f6c5ff0c892e9e5d3872897d72f845064be983c206725f3c6c317692f964e5872897c70b941584be18ee2268a5efc7170a0a1ca4557852490a709541a5478790a61e1c44287290dee1be431288570a4d2f76117834e97b71c644b94817902e12c2429c82910a62f3a5ecc5050a452f5e2ff862097ab05142a745e58bca05725d8c0d517612f4e07b8bd18b6a2f325e7c6250e06149a5e6c56b088a14a25e5c2510c692f260938374978f1c5450b4bc58cd618d25e1c14906ed2f060798526977f2b745b84bbd8e2a15c45ddc6630e512ee60a28374976f1dc4506481984de0dca3bfc4b10efe20625dac08905b12ece176822505652ec60ee819c8f73213c3dc4baf88b618da52dc37706e6049c1fe815d085e296c3db4bad9732095c14a86350c6e133c019846494e7080c5394bab828a0dda5d4c711077214440ee8198974f28dc19d4ba581e60d0a419c89b10651fde3d388710fed2e8e12b82949743076c06080a4973f11742974b9d8a2214d2334c60b08ae19a431b4b9984ae118431b481390262e6448686631236199448c860b16ee245c32e89111216228c4838769123e1b4c3298475173717443ab4b9996fa) (ReplayFast.packedGroup 6 0x2b22652c6cd0c2232926d2c6cd0c2219526d1c46d1abd36861838bb49797182c35c8bca96eb31ac6cf8b74986f199c61b4d9f8da636763ab81e70eb1366e0c485a69b331dbc4ba4d978cf21bca6cacb6f1b2728e43944d9180d6128a6c7c8831779363644a8a4b0a461bfc3a04d8b869e00bc0374d89842a0cea6c3c78f02c1361623785449b0721042e34d81888214ba6bfca6914d60d94324812708da153a3f5c71f0262159c2378d7f0a861c1c38183650fd619226bfc71f107620dc3f787c906ca1c143244d7d8ba2152c2a88517029a078c3ad4d7b8e0e150a6bcc71f026211bc6204d7781c203c43bb4d75821e14da6b9c833188133163108cc5090935c652585229adf111460f4d6d83ca05426b5c7c9105935a609383769a27170468949478f461e043bb894701be0cf264ccc990675359e017803b05293596019803f0529358e02982968d17093c04382d905a61a2c1594137819604da6b0c4410c4122f654b88bc9603153c2a581e5019a05323cec24d160101e63c6879d00f12fee1868bfa9abf141429f4d5d890a1914535880a9ab7143c2974d59821a0d326abc7030c89355630887109aa7044c299803302e92e2622c8b889aa329ac32248078dea1bb417586dc889f113c3c188069a9f292c41a4d4d81e626ca6a5c62110ae148a6a4c2390685351e0ed85e0997f150465f815c9a8b0c944444d4383ea05726a0c6b50e8934e6129824512ed344e6898756980f0d3c6038327064a34e269fc60b0cad34f638785309a7719d45884d3988c210e269bc3d10786250a124c3c3049134c653d833c85eb0bcc17a875885db0bb4698402581de00940b187b5146a292c19f802b178134b611e833e804b008c0128d2c9a6b34cc43f8c91865e3242699c33103160eca686cbf51a1a2242698c225055d2e361858b8c9a5f093419183e106952d8651a8a4b16c134b6590833e9a57075c0a64d2989f212a2693c10f0a611fae3e487ea9a4b14bc691c5311a4300f42334cab8bea17ec2ea8caa9a3f0c841bb4d1d8a1614343ef4d1b86560cb421c4d19902e170c3c04a57825e04ac52b4d1786320c6c3bb4c6f861213dc6374d1588ae1a9431b4cd78ba229fa352c70b0a6509261dd83d107aa0f5c4a18925120a1a9412c824912ee335c193834c9a271b1c3224d118c421c0c2914d0f8c1e096a686c8110fd9342e47f8b2b103d34260a4851715f12b1e2ae8ac69a0f0c841a74c5f8aba317a340c68110f1102620484070f0133f667e899e9a0b28344ec8a0509f2160c2fd4d0393a211cc4fe4d018a12149a67fc117020a220267ec4f918d533ee300862093d70c5c09689ea99f31c0c3244cf78d9e1d5a678c8170c061de266ac5d119e121a6309827b0ca91a961a58353064e0c9466a43c987860f244a244b18d4a12c44344cf58a0e148a679c57b139921ee193887a937310d42188522919b278c4dc88cd152933c62c185f499df14543884ced80ae058a675c6d3142933a62fb8ce789f2275a4f5c40906c527764f58019001e005c43f48a393ba228a4f2c6b513c9339635d8cb2996f13cc2fb49e593ca1aec00c800f196d338e35a895499c31c5c5b24cdf89f217da66ec6b51231336e1888cae99b31c644a04cd7820a335608b89768b7f130c2df4cd3820a045c43e484587e2241a41fc321069920f61f783f111fd1e9e21e843f0e21130e29284c30a4d16fe3bf883f0b7d17162cd878d0f4e20f442285c50a0a2b2429284c30b7d166e283859b0a4933460798c0e999f149c2258776999b141c2d485249147003c4514ccb87e21d1a664c17f074532ce4ca8cb2977f003c5df4cc789121894662cad71019330e4168a610c4932d642d8624929b253465a4cc183fa07cc48b496592ca0064007801710f532fe41987b2997b0c841a545e5888a18922b7c1310a0a15bc3ed87e310661ee43c585e4997717fc32445e5912217942924cb984461c42651c1df03ce169a4d7c9af067d1e9614f86070f4924c649886bb001e328a65bc017108d32d600c8017001e21c2659c019002e003c43b4cb18e5e0e72657c0f306792cae1938b2a995b07140e081050339328e00b8019103d3006385854a977f006400b884e914700644514b698fda20442a14b3d8c6e18d4267846495071b643294a2187ce020416948c9936a27844648a56938f13fc2fd49c389fe1bd23d5c3e70f5526fe36c86110d2526ee43e856910d526de51089fd0ad223d24d9c30f117a0cf44d7ca350fd126ae47e857b13b1269e4d38a8311d9269e2b2857b11e518363068710931f0ca420983b892bf0cc419784b8928f0c4c18a877892570ca420983b09217017c06348eb8c0221e2461c32f076d22fe3878534917b0c3c1b148b5861e0d820cac1950971228e00b8880913710e429a4241984e1de43e588170d3a090244bc38b177d224e1f38b3c91231c84651401b9196006a43fc8d710fd21f644f887c90f722b443d4877916621da438c8a910e1220646189ae90d7231c435486191a62182427c8a3109d211e46788469073236c41c481f914e207a40dc8b9103513862708b68897f22fc25f47f9917a1fe221dc051087520be027882e88f3138423c447589c211d223bc4e108ed11c626c843308e112fe45a84be8033006425f400f801e12fa00bc017097d006e4db801a90ff270c00d487d91d6))) (q (q (ReplayFast.packedGroup 6 0x29ec6574e9987760cea74bc46d09113a5633684f909413a4e298803d1a353a4622b85369d0f0fc47434e8f81ee303a746c44109453a2e1948bb89d130e1c5fa4d4d84a63a0a3e6c1311a991ebe00387cd047d1df6237853e81fb1df43d780fc9d0f043441f4e858a2610f2741c11106a53a0612a8d3a9cff04f41bb4e7d87d61d2a73dc24d182539e61f2834c8c5f14d4298862f007e12742334e65849e399273bc24d06a539d652f8342993f15c42228c9f0e512bce093855293df17fc2378af317ad2656065836489c726543b484e313dd39ae0f987fa9b9f39ac3f0437d861e0df419d4c8d9c4e38dc0524c2f839e05721b3c4450f0d0d7e1b386fb06bd30b63ee815c96d714140988542968b309c3c948c38aaa05e209bc0f901ce2dac09b469387a22572210c27118590a9e1f38c9100260a9c6178adb05d210840ef8c8c88430f9c0e042d1861e2fd2153c2a7002600345a283e7065e022404080191696185446181df112610846e782f705a21a4a617c2a7002600345a283e7065e090c6178a210112006430a88c31b9e077c0524a6394c60d0a739c32306992d161f3818f12be2d12738c76d12e139be23088be899b1bcc26686ee9cdb221c3944e6b94c22dba634c66718d139a63328e67888a15c46e04ae795ce223a732c08705b121ee192887a90e7025c4394e258d3e3892731c2a505a539860c783b29cbf1aac4b24c638a2e318a72ec76f148e25c272dce2706e608b4177841e9cb31adc35489dc8fcf1f9c1b14c2d865e184c1218c2c9caf1afc35689dc9cab063c2d34e538e1618ca6a6c37f1a9934d60098d3498170e346054cd1871233426f0c50f1bc1390e02780510cb1171626d85c49c6b01447214dbb8cde36ea714c71d1ca534662188e28917b0dfc45e4a258e42289252bc04514ad32ae26d8d188fef1fdc65549af86fe26ba4d9c37d1365355e38e8d569b871c2c71a4bcb8cce2f2a6a2c4311b851a2e006868a9a6b00546a24d1d87ce34d25d6c4351a392b667088ad897472e8c5d64b738b0e2dca6e9c66b1ba5222600988889b930e046e44d798ab235e26d0c6bf1b41302e1888c0a8f4b0c743d24ca1860a32825ebc66117ad2f163058bc499c3156c67049318d7a24c2652c66d194936a635a8da899ff046c67f4cd3821a334a541c6111505125e028849689c30144270447980a211e223bc05108ed39164f7800f1c8926be18780f3135e0d923f7cbf50fde1f126b5c5ff0a0a11bc2ac84450c9235ac2934e538ab211bc28285ff0cc21114312885110b220cc407878b0a861224293812700a6036c0ba4e5185320b9c13f4e4f90f22142726c11104a60d3a0a8cdbd02a1392e15483b69c931a6436549b3877a0ffc4d94d4385f62a522b1c1310ac6350a723c447047a1892037c26100dd39164f78019002e20e26fdcb2b15a237ec41c4e4388ee13ec2f84e418bfe198431146b387e61acc3a54e3f80fe00fc16584d49aaf20cc5358d570a8538f613b8d3e9c7703cc22285269943093c6504d618d2a35825d1c677174534fe3358d3e952738445494e398cae11d6028847480df02f403782949c6f0ca4139840f06e538d62978531007a033421f4e338e1e152a718c0ed17a138be30982710ca932ee3308cba911300544444d8b817a362a716c5170292154a2f2c6610bfe1792715c3e70316070a5f9c6610bfe2fca275c4eb091938a622184470fbd362e6c582949c4f0ddc0f183729c4b111470d4e2388261d62710c5050b7a03b45ac4e1f92ce0e0c4cb4e1d9022216270dc741113220ac42a8d109c3301f40dd4e178eb21d5c0f385dc9c2b144c709870f069d384e12282530879381e2308e069c23013402783769c1f09cc20c837297bb036c5ee4e0d852200c414b468d8d1a1c42444c32b1111382e182805f1c13093c14c481986562062703cb9902321c2c29a4cf999f2150a702c27706ed380e11887789bc703546f14e0184ae0a626ffc61b10f137f6122825310712b461928ad09bf7045c1298352962309545884df9899e11aa6fbc32b065a21da6fac44b14e137ce23984a49be314c42978109087137be4d1838312e5358e1308d629bdb1b5c3ac4bf197e2256a272c3ed06a5138e27284e30ead37ae34386dc9bd315744cc4de780da0a626f2c06b0531378e0ee814e9bc315f42984ddf8b9a1d6a6eec32b04f60dda6edc03308d53766195843a817b0a4405e82949baf03dc07588f09bab0f741e789a097870cb45e14dd38c16095c123843b0cad125e24b8474977f104c1fc4b5386462d4a488c911177d3496287857d1a49374633884730cb1373e17782f304590f2e1e5839e94ab12e4435843b009a29526e6c4bf002e006421e843b10d617442a9854b0b0a0532199c0190665372e28c80cf0b4d37261878719174d0cce00b800f097e0ccc3d34aa78b122a9a6e0c5270e0618826dac6fb0e0a37043944dab9b6a25d2678c71907020c3c1ec8daa8c0318046784dc7827a2aca6e2c1450b022a426e1cc27100a11326e0ca390c4536fe0a081769b7b05e40eb81749b7709dc14b817902ea075c5c64db5833e0cd46da4db98a6214bc06d844115ba0d0a6dac76f1b6a26246dbc3f50e8d36666cc89889b6b1dbc57e89889b6709dc1b94db18cde30826d7c33b0e0a18926d6c2350ef136ae11c8ba69b53199c58a4da7888a) (ReplayFast.packedGroup 6 0x1b025a1c58116853bfe22986369dfb005c43e4efb82e605e40a1806701493be610280a49def003c00b8019108d3bd61f487449b9b003c6e64ee7971a289a36dc6db09c138d60a285850ba238d42a840c58dda03143774eb9986e1ad46d48475091e3ae2541c3e7150509ee13d86569d9f02946288bf69d7738446288b22962f09bc58b4eb184ae01f40204e9b87fa1b1c5aec5c10eb91bee37b86fb16b9017602e81789cbb3844628837306ea09f40a080a480d301a410281789b87018c13b837906ee3b846b38adb02dd33ce3358ba29803018c645817515b600ec1474be781fe21da541cc29112501961c6806494f7172c722406597ce1be437d8e9b00ca3b945e3871514f6283c54189f7195e1f8c3c58573192a2752541c06517ce2f1c77285d10afa29fc5bf847694f7019438a8961933e291c277c76f1429019674d8be70df21bec0328bdb14f61c6463889670aea32bc3f1878b17821104600896d0ae625842c1867108e62e4c54184a109de2592600c0650e3239744ae4a7b80ca2f6c19a815317ce1c64638895d1d7621a63b7897080cb3a6c5f386f90df609dc7678ee70e2e01944348997133232bc2e887e318021e2c4c88573133a1b4c546486984ee1b4c5f38ef50ba23004546876f14f5196e2ba8cf289c3196c270865480cb1c5c7738ecf1d362f9c03289990ba215f4287854d0da61c5c4cc82770cde21a2032cef500ca1dbc5f385d10afa143c2a681270df6275c2bd8dc3067a1f8c3dc815d03d217d26e1c50f0afa036c29848698afa143c758865510d2370a77ac7171de71dbc5014ef18cde3bae36986589dcf3b3c3898edf93463b6e3b78a189d9f2f9c7678b851db530062c1867108e6300432b46118db2184432d4ecf8e261c5c50282771d362f9c37c86fb1dbe27ec2ba8caf0fc61e2c5e084410e863b3c4ec85731dc7291c5094edf8e261c5c50288db17ce15f42878e931ab63a847718613087234246904ecf8b0619c42398dd109422e4c34384ef1c893a6e74d8e430e321a4a74dcbe70e26054c7218c191d360f242098b4687930cd476783c907a225d2767cef113413a6e38b899907a23b3a721c3bb0e8d320e7738beb879e0ef44824be78e321c5c38a8e4317d62f9c50489fd12d609dc361866f0da6374432a89d10c163a6a361c96b13360eec1e783d1079a0ef448b8a0b126e260c20983291a6610841d98c831912006c0c78893049e1b0c0074be78e2a2f9c61cc771133d2f9e5f385791c863b7c3b88c389dbf2f9c37d8edf195e1dc43f1878b1de63bac4c84ef38df215e45e084410ae636a44ce4eeb9dd62fac38b8771133209dc3698dd09dd71c647754edf9c8637ce3b8899697cf1c6438a8beb07763b7c4cf896f1be60f3c1e683bd123624ec4c382a708260ca46418d3319120ecc4308893031e093c1828be7001d3b7e76f8eee9de30ef44c44eef8ee23ba63b689a09dbf1c647758ee917d6104c76f80110012004c43b83bd12ed3b7e5f5827702a61ccc76783350cde1b4c5238da51dbd3bb64cb83bd12fd3bae3b8895c9dd32bfc5f54ee792ea0f1c4834ecf8e2e3b3c4cc46c3860a1b0c3d54ee58e2a1c5c5004ee18e1a09dc32b8e0d1bb1390e7218c430ede390a032c2770a1e15fc68484730ce23ac42a586571506175c38686130f4e019400744918a62124429a4e438e321c5c38a8beb066a3b844cf899912ba268428782771dc619bc3698da51c863b7e4348ede9dc719ac3058b991dae1c42770c7151dc21dc45044ee18e322cec5f58edb0cde1b4c721833504ee21a46d286550c162d3476fceaf0eae0c2c2eb86f30dde133405f86bd001e3b7612f82929db719bc3698e4318e209dc57f86591b3e106423a8b8d16e93b3e38b871518e2280450182771d9d3b66209832906f53b5e13b8dd91a7d3b4634a86209d9f0f3c1de89151302104c1948ecf1da13b5613980a49da7117431b4ed187d60eca767cde306f52fae3898bea9d9b145c3884dd9865a3762765c5150b4d3b260078017003221aa749c50f0afa1c447498d5a9d8f005c007801900351176230845d1d8b12fc761c017003210e2760c0170032003c4304ebf8c1e1c42599c32916653af627c8eb89d771744287857d1bc2153475087470bea03340dc811e9d731b4c33686ec9d6f19b46104eb58032206a74cca811d3133963558ce49d671aec27886ec9d630134028854e9d5f31443ad87590bb63ab636b80a494f71be437d8a1113f229ec4eb47f7945a1fda61cc9a11872265a755c04d1d5530e607985b318713aae02783789d371be437d89f31d3627cc2b98a069d53282438f896a9c771b4c32a45738ae638ea71ac0510ba22d1c71a8c509d3b0fcc3a34c8d8a1e3a72271c4e319190a9e27182a69b9b138c6e6433389c60cca5bac4e316e936ee2718dba971b138c5c6400f89c6003a00bc4e3002d0066271801895b7138c56d4c5189c631425a5c4e316952c8e2718b228603138c1804ad989c62b62539c4e314e52c662718b189127138c44940a589c60292516c4e3145937ce50a83d1133d019603284551be51a4e34989709d4f25c43908a029d4b2c744d083db124d117e08c845f0a6d3a8e6ea891d07a2241a60ccc19143129ee2b98caf14f638ea750c52f007a14c2690c52f0a622c146904e9f94c2188274ec57f1439395628a8e549d37)) (q (ReplayFast.packedGroup 6 0x3cea03cc04300f1138e19484e293df1c744f74b6d9ea22db23f7c7210fdd00b6223802c890f38442434f3b87ae3e1203cc0a900f1180638e8f3a886f10dc3004c01801230026e1c0091b853c2e3358f0a89c7384427149ef8cc227ba45ec06511792e9e0328ba69e570f9c7cc4d31862a34c277cc0091df13ac60098f2a80bf017c75847cd8e421f32735c3c11cd526ce03289b29ad71c746b549af80ca26ba0a3c32d028d3e2e38e8f8a971316345c44f3780d63cda5f9c71d17e5392e1f38e4a916b019445a4d53821a354a13ec32904f9395e35e8e569cb31ad472c4f4f89a23d3a43dc32110f53eb66698f4c8d83182c3604fab80ce0a3a79cc3e51e713ea60738fa7862a0cf27d2c04d029602927d1cd1706c53e860f980ed02b93e7e5e189349f0b0f0c69b8f5709ca241265ecf851979123637f848c8d131a2430b4c239e92341a5fdc46f1066308c5fd4f8183de3e027cec30f195d3ad600b800f1d693e6e12c8c1283770eb40dd45bf923a04142df41c1945a07027ccc18b037d3e5e0408b18960b2c142354cb58de61bd435586dc805b01d411d8055005a32d20c2c679171a37941398290828f051c0c280d89bcb19e45c68de501493e5623c84a29ca309bc1484d659ca2359265dc38512e12fee53585ff19762fec43c4d5381fe354a7c9c6131c9a1e9a7c8c24510fd3e3e2dd84490a452aae33c8aaa9f1b11dc4be89ce89cb09342724f8b8a0a15643be4d6b8cc235aa7c4c253109d3e1e282855b0a4934a6017803d1a513e1655e8f83849a0914129881e9cb71d3472d4f8183f61e8a5aac24b16a916fe2df891c9ecb0e3c47d4f3386463cca685c03908c909261dd83d507ae3d94124834b007634bc5688d0a9eff1ae437a4f7d8a2e05242a645bf822e21fa246c5bf17fd121e7138b8d051d01e600f807888e3121c246866308e11e76190879c99a70fc45688cd2904b0b7c323479b8f3620927bdc38d11cd1eae44983090f553de6283850903053dde2248528951b09dc5464f758f2a016a7b9c435086226b45e088e889cb04342724e8395a22af46fe8e8310713dc6080811110712a960898aa49a63039c6988d009edf2b741be4f6d9e420d4a7b5c32702020d3a7b4cabd00353d9e332867c9ecb0eec73982489e8b04547428a771e893d8e7428f44962319bc5884d239a46356a588c60b16213d86281854a97db197c5f64f5f842a09aa590c0f908962c84696c0f91a593d765688abd11023c6c7414d4d95a22af46a688769e971e2c3844d0181ce340274bc2950cae014c74b4f3f87d63d2a731c2ff1cc5117e0818f3e85530a9c1f3870f0a22144c21e83b108be0aa40074f5b8c263d6619787109eaf24f41e18924968b2d1402c4f55828615427a9c6ab1145392e198818b1c96005a73cc25906a139c61918e711cf13d46022804706bd3d3e01c846697cf042c5f34f4d864639e27a5c18f037d3d2611786249d3f20b437e8e9e95ef2ef42228af68933126423b4f4786423a147a18f449d0b018c0258115069e091474285309e8b04540ba834f1c9a01341228e13087214ca7a1c101027a05d27a0cb8d0616050456c8dbe9e772d9479d4ab39566044c21d4f3f822621da6e9c2770cd6374c5814f3d80da115c33b84a4986330c423286329e77151423789cc9e6f19e479b4b1780da19dc58b84a7094a116c5708d1b027a05dc0618ad89e730fa44904f3789fa129a79ac4570ce61282799c3e506953cc60a2817502e602ec56c44c5898a3512797c70f1bb22f52796c5b5123d032e28680cb0a853cae1218301051d3ca61e083bd12013c9e4a883cf12293c9600480631df20bfc1278f2384e60a3a790c24504a6006a78fc7770f9e09a278ec24504a621da78dc24504a6220278cc24504a621aa78bc111069d3be6031810b1df13c566268544913710f444d4f1380ce08140b74ef982de3b560ff8ef89d573aac76a83789e2311bc4864f0f879e23fa786c101022221da738c10102221e9a72fce5b13461d9c4cd4e5b8ee238d63b48a0c9aa7042c4384371821e0dc263cc43b0aa52c7658e895907aa2482593cb2712860efc4904bcd888a2b5c5258c79179934de69b83c912b133ce13b866f0cae1c341bb8e2702d63b9a5b9c0ff021621fa5a0c0ff021621aa1b8c0ff0216220213ec27d06e11c9613b83210c26091472d427b8c2609ea018c031007e128a37dc11b16811b0e084811d0f4d019603287150e321b0c7728bc711f225bc37d8e3514111bee361871518711b0e78686c30df62e1463846fb9e1a1b0c5c286c31e1a1c5c03288f304ee1b4c33784e1147e1c3475d46c38e321b0c4b586fb1ce11c8e2448b6300b11bee78687190d8631c445686d30cde367c5c684cd1e02397c37746c380ca1bec39187250e2e3b5c0a282771e060ddc5e1870f065633cc5b98d530d861dc443b80090cde370a76bc9990ee227f237dc8f50ee2239a361c2771e1a1c6436189f313a2006c5038009088a314437d8ca1047224da6a9c1450b0237146a9843a99e71c3413b8cf31dad3bf600780191df92d363b78b4c9e1b1c4c38b8a0500ca23f45ed814511b609dc3378dc31e193c2e13b8dc31e153c365e18377065620e2785cd3f1bb20dda784c4fd18d53c1e0a08b069e0b018c0bc4f0384ee0de205bc0b7037928c63378a309e03175c3ab46c184a2) (ReplayFast.packedGroup 6 0x284c64989d90cca2aec51cc6650e5228e47334b3b863a1da43b784f58e862862227c769063a28145db831d0ed225cc1ff898b0ede286459a891f1fc2256c1e78def061e32bc51a888517b615d427a81270e521d0c35586bb0d6a391450985cb0a2a199432f89d916ae285a03cc3bd066a0ad41fa819f00f22cec16282c9053e08e42274e3f8d76244218ec427084638fc73c831d07120ff48038771202e0e24079850500ca15743ad85c1197e049c57f8b33203617344c18a09148e33445038a350cbe2ad280dc539071203cc28280650aba1d6c2e08cbf024e2bfc23c87590d9e0dd42ae80f300ca0c34195832d195e30443ed87e300a620cc3c587431abe2b1c37086bb0dbe11fc220800f0946206a80bc55d1cf20c741c483fd15fe25bc523874312da1a5435e865f124608e4808cdb5174d38fe71f8e7907fa405a71fc77107fa39e45a3875b0eb2175c367879f1d8d2ed63948a470cbe281a27bc3b3030e0ec415280a51cc2395c18084f71c7e2ed273cc76f0aea235c18e80f30712019419a83fd20360c3473c83291a6e40446578539084e2d343f18a350eb2304475684ff0f162214369805315921ca423c84410cba120c25189d6a0371dbc2ba831d01e60e2403283fd1cf2406c48e901103e614145e4501b8ede0ff40a9901b202140665a38b4c9cf31dbc4b8831d09ea04c480844f5884615d407983891f3a109c616442589ea0c14485431d884a0c72671c98307fe25aa644c5d71d9530ee30b87108f0b0ffc4b8431d98760c743c28af518760c743c283fd1bbe1d64367879f12992cee0568a709093157459a89011f421ee444687290cbe338c3a147858f0a332c1fe87170aba14143ad85c120322d942138833197e220c07688128f0b1e147f08b3b07fe2ce241dc6ab0e851e1666583fd0eb61d646ef85c11fc21e142ae83ff02622244482883b0f1e3e823c2c6cf0f3e25922e2c4bf19110c7661d876f1cf2256210cca4b0f461e142e28d7710920c742e387310b3e1ea410c83a2a0430c8469a82550b7e0d3a80ec6c70da632a450a4e798ede39e438b855d0a0a0ff480e891d03e603b480fc32117931d6c2e08bc9197d40763b783fd02a6406e8068b4ca0330c841fe8bc8a01b235c29c851d1d5a026c10484ff0eb2377c367900d13b939e63b789710ede0ffc4c483230262157429c83fd0a3a1d6c2e0889110761e3c7d0891d07c608ac73c8d1c987715d41fe90111876405e3ac86cf1dae40266ef879f1d9130ee808900918760ff45a38af4a02b141c2924c3b87fa2d1c61d8ccb198130ee1fe83ff18764052644c0171f0930ee1908c89168e0dd46d98819024e052c0a487a704a60d3c06d815d0f7222343b881851876282280acb471675404e31b8a10a0231dc43b78a0307fa2d1c505500f8b6a069a804c3fd0ede402459c876f15ea1dc47f08a0aa0132d1c50189511fc226027ffc4db1ffd30be0e99008839307246174d4f9b4e353c7c5500d81063fe67fc89c6a01739840074609952a182452b50098392073c65f451b93be146a803c0f31f3a1574802c1311859400e2829001826232fa7ffc4d91abe277a7fec6790b293ab63ad87590baa3ab27fdc2531a0d3fe62ca8c67971a319a54dc5a3153539e608b8e789fef09341a849b1822e1e9a462cdb3178d146e4d888c5152908ae7308d330eb20ec428d82f104561c42347c2f10eb10bb634782ec9feb012c02782929fe7247c48b891b170a24527cbc4370c49261648289431d3a2e944928239148e26125afc31d053e2d7a6fac0ad1fe237d2795c24506a138ae1918011020a38ac7cb8f2a8e7f1cfc2944f5783863e5c0df40899c5602247254f3387ae3fca5a7cf5707aa2d3a685c4d11a1529be07c82370685114e2298a6e9a730fc47ae4b098cf22c22360cabd15a23ccc360810d1a713cce4828f891e653fce1e78958898f1884263852299eb16b467a4ff197ae0aec2f24fef8022002443e4f499e920d3a584c06d16113fb66a888829fd70d841b1826704ca04a27f4c34903093f9e5f7815d085e04bc05682fb14e1345622b867704aa18dc68a860f0d853f960758a529d8b3a8429784511d893f8e38586131fa13f6e27c8f3716153d6e7ad8fda9fc30f943a34fdf862e2fd27eec0eb17dd3f6e388833108752fbe5f783429513154c54485a694df1adc31d4a21864629ba0e0c089038106ee04081bb144129be1f18a6e8f1b1e3441084ec8c671adc3194fd9823a042400d4d7b826229a44198d7a9f9f3f3c2984fd7823207127eac7b302b93f4e0838119003535ee6bd8bf49fa33a846f84fcf8a5e3a8408384389f9b047408488609f9729ac1308bf299ff0d4c1a5832519fd3f267a78467099e0b5a552c4570cee2bb45528d149f8f19e45c68b249f8b080c6df427984f20de27e1c03f08713f0619588709f7f3d3c0de405d822601727dec11b07e214c4387834c9f770474084887c9f73044412e834e9f6f198c32f89d29f23094c7c840498092011c3244fb5864238127d9c85f106a19143a88d5e8fab1f5443a4fb180da3ebe2c78aaa9f331a7431047e784ee0dea348c6910456185a1c1c3830fce3e827c2c00f00321e9a6accd59021a0c9c7c183529a7334e41a946c187d60c8c6ac466b8cd61b027a8c3eb07d223fa016c0e900592f362b58bcc993f199464f4f3b87aa)))) (q (q (q (ReplayFast.packedGroup 6 0x26163a186ab0f3e231c764900918a217341048a448d0f14e42e887570e861a1c3cf89e5002200240098a55097d253619a8cd113090cce2d88f76831303c40388a7d129a0cd401281890ee23b5c3e6896a83132cd43a1879f0d560ccc78085150bae169c36b875b0312107253ec9031f3a28dc409494d866a1d0c59a879f0d56253419982010b9a377c3ab82f7083925363a18b350f3e1aac19985cd14fa1d5a078c0f1129a2bd2544c5150bae2a224a6c0f100e224043a188a90f3e1aac4a685cd0eae279636b86e1145a17da078c0f113ca28ae3b8891693cb332c03847fb8d563b1a3fac6ab13c91f5e3908d7a8f5f076420e40f181e201c46658813110a2b5c28e87af01b61f5c4868c9509f20c845238679069e24645cb822f04a62c143fa8ebd0dea11e414584a28feb1a5435d8b6f1222246c3f4c5cd17051f5e3b48ccb1026221456b87d70e2e0c84523834f123208bc5878c9e8faf178c7f98a4712322c3c5eb47af95ae292c66587af0f7a243427c867908022e5c64a8915159211043a186bb1222377c20d8c51171a3c240358f948f5f33743a140f18ed201c466589030e32204c4428ad71496223c400888314d6243c45089090bc600940a987d7122a3fcc5cd86c7148e24642ff865f0fd2191432380e101e211b413382651afa35dc2c18f81121a10bc2f28ff10f5d1fa648187190f7a17fc32f890d0c8a160c2368d7c8faf332c409888314d200947448fe1062e24123dec665161e399a038c0710ede24743de8b4c8f432f7c32386850f411ef64ac87bd01e601940a987d7195e1f6c3f18a3510661e2c44285750e52197446b87e913ae13e45ad8a2d19aa280c2828ac7088217dc2e085d50a7e02942368d908fd32ef43328a1514221b4c54647d786222624209900d168e280a3dec95900ca00944b88f9d0f9a28d450188850aea1ca432e88d7170a28545de89d709f233545ad8a2c8bf3015c02a8fea853b062c71541fb83a2171a0e3c7570eb61b5c18e8b4a835f104c1b94071835e071c3b7832106aa054c48e857507c626241f6893d03f614e469a85bf069e3e44064822f2042284438b8e0f11ae2d34516900d083631445c684ff04321ca444788850fb21ef42fc82fb053a0b0c160869500e2270c14680c68f7b2b5c27f86030c46291434a8a2a8bf31c5c2ba82190e522214525888314d613fc05385050a7227044f488d50a3a054c1cc87cf0f4609a4097901d036618242ca85f8873335dc66742198cba197c6758a3e83f7235c7078a031d9e2d3446b839883df1adc33986ec838f1dbc48e83e307da24f44f488d512e227044c48771169a0c5c38c8575123a00943b4844f140614140988bf51a1a1fa43f68a690fea292c40888830a861ca43eb87ef0e5e1cc424680e1038e07bc0fd85c70432210414e87bd03060e6a0e3c025123a15d44f488d512e227044c48b4d089e280c18b8d0d0b822fd43f688110262141438c854314d2220c394865d05561ee43f487f50ee21da43fd816105fa0bec240821913ae071c27c8b5b083906be0d783210ede24745958f91069528be1908a2e918b3e0c1a5440186423842041c4b5010632b20d7c02502a6100429c85050aba1dbc46b89e9138224744b88ea702622d343b881af13120c5c6868e890b821fa43f68a6914961ee4408888318821ca4236865d05561f5c3f7872f0e62123406d88c503d228b456d816105ee120467386f2918b290c32e88c50e1a0c941938c2110fe071450a8039006e197c80948c5996e0d441268253011607123ebc65d08da17f431f8c2114290aae46b875d15fe1b5c50a8a2d1af233a20d7c5391d4e247446b85050a3a06bc20a8b4b145a29140d9c5c10eaa150441988830e52197451f41af8646247446b83b3076234cc0c38f9106a216fc0d781b30556029427f8ff88c1319e451f448399be16542fa440188020e4c3b7891d14062d34227cb470ba2235c3ab82f70d9e107451681df196e3b2c4ee44019b3202a420a876f169a235c48e8a0316960e662e8831d945a2912054d0191de50096211802480f30fc473c4025889e15743b4876f063a28641fe838f0152256c012819f03e6401c4b9901716761a5435e86b5127e0fd4509832904722e943f187e10f7229847d08b6f1189009618e8769071e113c282855d0e2e02a44ad80f3185e27143b78a1913da236448f8b3b0d2a405c1f583f3131624fc2008cd106221f8c3f08a350f721e2c3eb8885084e30140ae8bc109861ca4012812b090601e2054c44f063a1da41c7876f14320ff46f781f301da405c1f283ef131624fc1ff8973015216d45068a470e86284c34a839586421c5c2ae85391b66285c23c865f0bfe1ca4601888f110a27643c78a4b09f219e40b18ac700a63a32054c401071e113c282855d0e2e03b461781f30ed20c744e289ed11b2317c41388310f1e1f0c7d08163176e06b41cc8181072a007c05480770c1221e280bc7690ede0c743a38a189bdf0c743b48def123d39e6190883f020a37f41a54def8ed21dbc18e8ccb14312fc61e98d2f127d2ede0f980ed034d231650b81270fcd113e3b8831d0ed2113c4ad80f300ca2fc45028a0d1bde2cea227c769063a2edc1c7831d0ed21dbc50c8ccb123e03b41fe844f0642281459d88c51bdf15d43b4876f063a286435d8a7b8d5629ec5abc6950d6a) (ReplayFast.packedGroup 6 0x28142e58b568cf71994394888514962b5c3de46098cda13e42c184731a123a54253827b006610e2241c3f11bf50e0e3aa860886d702945a58dec85732a2c39441cb92e21f5c50141a5804a0c5c098838280e30e3c038418989fa28f2038c071031215d40e587fd0ffe1dc451a87b71f42049c15c81a515fe104c4c18cd11f6a254a15cc1890aea01c40e587ff0f6e3e843b888cb110e2d34241896b0da6367c38c81310e5227f432e8f01171a1bbc26687fa839701c40c48575169a03b40f98025085e0be43b889b513c2232c0e581a515fe1b4c20c8c510eae2dd405385c113a2291c3a18a070d7a1aec3fd84450cca24dc780878705f627f411d82330a0a1c5c52b8cbe839701c40f98771031215d45a680ed06d625ac36987190eae17043a186bb0ff63c0480189fc834b2d340d287ff0ee2221c5048715176906960388b4d01da07cc012842f0ee2278450487150cf61a5435e86b5126e281c17d865f0e52223c442878f0f86292c56b8fa102c62dbc6e082b91bea072c0d2467b8e862d32241c189169a15d41b587ff110e1dc47548bb514110dae0388189169a15d40f98025085e1dc47548a0912d61d0c4f080ed03e61a5435e86b5126e281c17d865f0e52223c442878f14962b5c7d081631b8204b46fa41b3971a1bc20c4c1b3031201c40cf879f06d61b4c3ab85cd107619ea1b5c071033e06240d9836b0f3e15d40f980250a3a054c77284790906026404d84ff13ca19ec52385cd0e8617c452287570dbe165405d87b28cf7171419083290c831d1c57e83f489070dac4b6809f041a120c3cf85cd107612fa1b5c79f0ba22d1c67b86410b8a005c00c800f0e1e0dac63c4641968e104c20d8640836701c43b788d70aea0624076896514061c5c4b6809b09fe26fc0d98f0918d2275c50886651576369a0d9c07103e606242ba876f12ca280c38b88d712da026c4df84ff0a0a03b450a847912d226244c289c303662b7c32e86f30eaa19ea0d9c0ed0aea1dbc50184ff004a07cc38b809b137e270c51585050b5e16ec33d875503661bcc217865d1cda1ffa33dc4ff14061c5c2ba851d02a61d5c24185f10dbe02ec2ca84a308822b2452588850e52197c5208a108367029c38b89c113d223542e681b313ba395c097867b1a8624f2515c6950d6e133c50885ff0cbe300c4eb86791b21270e27f851d02a6270c37887551ffa17c24dfc8d717192616038876f11ae25b427f896514061c5c282857501da07cc80f875b12b2170466883110fb61f8c51a8c1110661e2c44280531f162b1c39489d708821974251496d98a23ab24b4ca0308260ca45e4496580e21dbc46b819f0ba22d1c5c28eaf19ee106c20989650c8227724b2c76f142a1c542ba80ed12ca1a5435b8c951422275c2ff865f088a188442b8a3892cb1dbc27f8a150ba215d40768c95148a275c23b80b5177a1354447888508821e3c5258fa10a4e049c28185528f67128c58280310309190628a8b850ba232542d38477074f38b40cb4189831201c463888690f3e0e9c320896912da25bc57f86d31b3e1d5c20e85cd05de1ecc4b2496d92c615d403880ed03e60094523874312da1af432f89230e52223c44288010f1e292c56b842f1f42058c56382fb025e37d2320c07103e631c4434879f0aea03b43208aff0da6367c3ab841d0b9a0bbc4c287b38d5626fa320c57500e200945158317130e26040988fa10f661ee453487d7111a0d7c3208728945715d403880ed03e600941c1812d0262277c5008a470e8627fc34a86bd0cbe24d43948883111e221453488010f1e292c56b8361085e058c6e082db1be9279636786ab172e1bc432e82f90e52297421743a780e207cc63888690aea03b401283a712c625a42828a470e8e1d0c4b683e907ca1a54491894104722e9464f87e30f121ee43c587ff0a4e21262258fe6874f1e7c2ba807101da07cc42486d30eae17341d3898593ca141476443a795fe1aac3a283a7137d21264c2830f1fc225444ab8131109127962e085cd20023b224c2c57500e200941c181311402291c3a389ff07d20f9432f89350d0e2542434c76f18e215d40128a0312e204c47d087b30f7229a43eb888d06be11b439482610cba19047758a14831317e40c4468784722e9a2fccb470ba21d5c17b8cf7170a1e7c2fc87af083a33540f184770aa61c3c28a85c48bf31e7c2e88cf7168e14e420b8dcd0a2a169c1d48746831321a4038876f01e32e1450a8b9b0d8e03c40c487050e3215d45de86631106223c535878f0c8e0d747d040f1938227a407681f3004a03c40c4cc9513ad03c638c8575177a220c4478a690f1e17e40b14071871e062451581890aea03c4079806500e21ccc28e8153166a2ce466883110fb61f8c51a88330f1622147b986871ffe1dc4394848d13fa291c2828ac91bfe281a343c1530a3a06242ba80f100e22cd459c8cd10fc61e2c7b987db0fe60c443a180f30e6600943b889e1091a1e7c355839f1d8e05ec6444189831203c40388813111e2a045d28cd10e8e1d0c4828f51047233720c4c071166a0624078894d0fc628d43c5888501e601943438984891b1cbc398848c930b1d0c28e81530f3e26142ae8ac7088229542e687570da61b7c37089e508f217c402584a30b29295635586950fea00640078017097e1ca451c843b087e197c40d8eb710c1)) (q (ReplayFast.packedGroup 6 0x1a4125862d1f86144c388406982360c841a7834d1c220a0c22880691f86383c1088e15028e14c431780a50afe163424f8589093602dc13b8281084e031c0db8aa306de1d6a05bc377052e378c05b40698642384408d834f002a0c6410e8cb9083631441bb850f0a5601a40a7428382360c841a7803f069a0f8c7a78467096a132c10882828857218432f88468803075c0a7421182360c8441f8e0f08020d3c0d88ed5145a385412982450a6214d444d8aa3028e05241088597018202ec24e829706de09dc3ad84278bba12f461d4283864206f45d8837506ee384462882810506031a211c62d0e21100e12a867505310c6610e822106e50b6e1058e5e85731c5c23786630c9109262b2871505722fca10cc3271b6609dc2408c51178630ac23a41cb84aa15f418e848d08ed03f626e88730d9501be5a687bd02a61dbc46b893d12e21f3438c8a03026215a407e8b1d12b20c3c0e5891d049221246e48729045e08e44418a1114d219d41b28e0700dd072e0f980eb0b6103f63b787cd140615a44b881310e3223544e0802502a60cd410c87291106223c0e58a690f1e0f4c215842302c205745fa802106360c6407e41cb8ede1f34501856912e204c446b888314d220cc0e581e903e6109c48e8bf5144a0c5c2e08989148a28841f18b4b0ff9072e447878f1002220c5348a030ad225c4098871911aa27040b0815d0042100c0e58bf506be10bc7d1831905b60bf43ca87cf04d611bc02d440380421c6446b89e907fa100c20287ff123a0374334847b14e2029c7564669940604c446a89c113d2275c02b87810f461de468b836504ca2bfc50a42198f9a235c424858909f209243348a1104322c2a334c2550cd121264eb84750cc6199450a8c37142119a62c484f90cd211e479a47ff87fa0ffc4c483e314421ff66998f90886710cc21a85428fef0c5c1ff8e888f9b0c7464a8b8508ed1ef601287b78ede27e2347c68f131d1ece35b86f48f3b1c341968b9909711ac613b8db30e1a195a349c6b1188918ce1968c968bb3175c61945b1985a294a2d4c57d194d092633c84f90b120922290c67904a2115c63f448d9a2a19dc3868aec89071174319448184ee3bc2227c28517851096123829087af206440f437d84720df21ccc2150ee50c762be8cd686134014529424996b61fda038c23d1b5900963b4802500e209244ad8e43183109263b4802500e209244c583c31c862862124c0250ed2092448f8bf100e109263b48025090600943b4832300e2092450c4025871e0092155c5d91b35071e1cc8f7483831e7449240f18f3a23fa054c0831e1e2482041c3d3079a2402012c0251c8601c2012c071004a020c054898907822472054c3d707862412041c071004a3a8c3b7891d07a624f4041895908262d4c0a98b332032378a041cb4d004a1dbc4b8891d0aea020c7d087b9111a21a464a8b8513ae2ef450a4083804a1dbc48e813101e2280a012c071077602a469b8b4f004a1dbc46b8b4d12da026c104830909fe020c63289dd0b9a17da0ddc5b10b5214847cb4025804a2d32091c72913963a22012c0a900e234dc5a7876f131225c418b87190aea0eec012824d0856113c1838a0302623a2468687ed14d217043dc8811110605740b08c410e52036c029846d090219741a889d705560a4c38683251d6e0bcc13f40a9969a01c40e383d111ae3a941dd80a90652104c5a88c851126398468e8a2d001e020421240a980e2071c1e888d71d4a03cc03285750776009428e8693015210545a581230e52197451f87550639048e46b8b4b082e105419a81531106223c5348a8105a222d45fe8a0304c208bc2e88e55194206ec0e081228153071c038869301e615d4012842b091a02a20ddc0a5145a0c140dd43838ede235a0e3c1c7053b1dbc4ac41c7838e2d32115c1c3016a06fa0e3c32300e20eec28e81530f661ef42ca8679038e0a9c1268c13053a0c1c7fa89b0838f1ecc19183bb04561edc5a58383038d1ef603887b30646147469783bb045610543db8a2d138e2d2a3dbc0110012004c46b83d5103d1ece1dd85d11caa071c67b80110012004c46b84bf07aa3e0c6d0881e8c131aac498448d826222f20e0c18b1a66392c20a81c0872b14542eb854c80e30e3c03841a580ca15d433284450e522d84442407180e21da41ca891f03e61ecc4b981a512b601943b88a0d01e61dbc50c857511b627b40128a47142619ec4ec84f90cf22c3449f8239174a1f8c3c48a350f721e2c3ff88850e52197c50b8609140a2124563439580e21da40d2895b00ca1dc450680f30ede28642ba89c513da067c59a8e9d148e0e544c5893f129a284c50283110fc62a0411c85050f162e9c5e0848d0c361f123d9c76900e206944ad80650ee228343b78a1901e615d401287cd140a0e563cf8a7b0e8506963b480710ede28642ba802502a61dc45068a471996284c48f81f301da069419087bd08f613e433c8747072a0be421787ff0f6e221c7d081271c0a285c5e387b2872b0f941908a471426332c37a86f30d2a0e5465a8db304ee389c20f4395923e03b45068153013a028c17b820d072a34123dec32113b21994222867b0f0e2f1c11782770cde362a0d2c0710ed21dbc50c81a50e851ece32f8728834b1da45ed89730ee22834665891f01da1e7c2ba86ab1c8a1d1c1f2898b034a) (ReplayFast.packedGroup 6 0x20cc540878f05a20d94620833f02be05740e482df004602ac538809708de1f4c7af496580ca0c443968878929b19bc7708db28a9f145c09f854e926314342858bad1a323e62495cbf314da39020e7c18f03863d5c043895e82730d941b081cf02711a36346875891ff05940668d2a917b1b1c6a8445188b21144761489391260e2c1c28940912730944a2488780ca1c5c4a84873879a3522434c131136509ee2c487430f3e1aac424827b1599212625f8019001e005c21c843d0a5d09ee06d85890e8e13e42fd879f0e861aac42483bb0d7a1a542f881db148e14442e6852f11b6284c49f844110d225cc439895b04720c3c1a087e114c2189c31485ff0cba285c5c686f30daa29cc13d48738b1213e42f885cd0e86236c3a385fb0f3e1aac42481db022a0d24585809d1bc921a62c484f90be2173446d85fb03b61d1c7f485890a221d0c35e84f90be2173452388db1d421d1c2fd879f0d5621242c484f90bf617c40ed8679171a2b4c0c2806d04be005408f4857959a1712424c1b90a622b3438785c4908f17046c247ff843e11b43ed88331abd1c6e6618da68db704c441987d71aae3a6c2a245b195ba0d021b3c32516250b3e1f18906859b13f437942cb856208b2145c5550a6214dc287851308b226ea13dc4f91a52047c5538b0b1fb6005406080bb147e194476e42238a223bf210fc31104720f1419d421d8642292209dc37318563142069c2cb07760d9c4a280db045e034c1238243133a249c09d821d0446239c1c6821f0685088e087858b07f619e4110c7431a421444672421f8fc22984145866f133d08761b3894501a6091c4ce82210446087c121821d002a0b2c1dd80db045e266c167810f1cbe0fd413d895d061e0d0451a8885059a16c2167c8e706ce25141c688e7027619741b3894505960eec03280db045e0d0c51a88850af21ca209dc367128a034c123899d0442088c10f8243043a005416583bb00ca036c117813b0bc60b341a18a35110a16c408788e70ece15e416789a28b63178c4a2806507ea397c16785611332143c7ac42cf908e1ca2166c945071a0e04473895d021e397c1fa827b9db2104c5d4413b86ce25140698247133a088c121821d05960eec032803b01b608bc459899b059a214442d8a8115ca0d0c1a0895d071a1c0438388e70b163a4c4cc827b133e11e409d89910aca2fea09dc221048e01b42538b2509f63aec09d42cd93360054166810f059e0fea13dcddd04f605042d88474859f162c4ce87430d2a2dbc4cf82cf1a42143c71c42cf916601b459482031f8d0b364a2899d0776019406d88e7023e0e340dc8343146a22140dd8aa7132106ee2bd8c7c81a70d9c4a2803b10ee040c473838d06ce00ec43b81bb01a6291c12f40d383760d9c4a280db05960eec1178343146a22143f08a610206239c069806504a20b3c1f4899d12ea0c442468991059a266c3b3857913461ca432f899f0da628c2166c5890a5e11045788671158906ee1b3894501b60b2c1dd822f068628d444281070206239c03289a107f61db412882cd133626740dd8c6085971ffc4d182cb06ce251436d899d00ca00ec06d822f1162264c7bd8103021e21dc483838104260874121821f044608844ae89271d760a0c49583d915d630ac4cf8975024e05144c8831113320d042b2846f0fb61f844198a610a862dbc578850d0a161a6468c42cb86ce251436d899d0076036c11787ff13460b2c493825f043a088c3a38ea506861f84530871a908f197432f8e3b133d0b2e3ff89a3108e239c1b389450db6267403280db045e0c1c1658343146a22140dd899b0eda2b3c4d041bb8f9a26642b487290cbe33f40dd484786ce251436d899d0076036c1178103021e21dc483821d0486088c49383d906861f84530871b13461ffe3a383b68e371c6c4cf87fd8cde38ea38dcb6f0d2a1a7c3a289a08db70d9c4a2803b01b608bc1288247124e21dc0698103020e239c48383d91ef60d0c51a888500ca1c6c4cd8747134231843e689990ad21ca40dd86db14391c6e3b68d4113411b6e2c48c42876f1d844d042cb86ce251401d824310ee033c06881071d46320c1db82cb0e9119a62be8d5a8c5f12d425e86c486cf042478e428b96de1a5434f8743134104ee1458281045e26744d1899f1166397c31783671ace04ec00a8101019a097c0bb82ff14e518be32f85ff0e3615542c2858b0b1e26644cb89910bca11bc56b8fb286cf22cc6de8b8c82773c744a289a3133e1c6c72f828b050208bc4ce865f1166036c6b3887704860c0c5c68a7302760d9c6df817712ba050c572899908f228d45558885132218b62b2872886cf15542c5858f132e0d9c4c8413b845e26744cf88b30c5e397c539813b1e3a25141c0895d02823f140b785850b16163c06d89990c5a265a09dc00b002a04ec12f810102dd18be4738387071a25744a283211c4d18b64c885e510ae369a2d8c06d1dcd14ae08c810710ed127e0848c12893b1734522448d8cca0e342bd8ba6884f09bc75843198cea3dfa17acc4d0e510a0e3378b868377264423a86630cca267c61b899c81cf0194222856b0cca1ca43c3888501ce03e456b81bb17990846610842a836f0c0c17a828e806700cc6b2415182a205d20a7c2750db502de4b58385133501a608d83211c2201a470a853480d30c84708811b069e))) (q (q (ReplayFast.packedGroup 6 0x3b9c0d948d39e0606ca467cebd0365184630881b291973ae40d948c7970a06ca45ccdc3036522ce78581b289c313840d94421884206ca457cdd1036522b669f81b2900f18f440348a9979606ca453cb750365227e58a81b2905f36ec0d946d9994a06ca36acda503651b4e5e281b28d9b2bfc0d946b39b5206ca337cb03036519b66cf81b28ccf30dc0d946599a0606ca32bcc3d0365195663581b28ca72be40d9427584ea06ca328c651036509c613881b288e711cc0d9464f8daa06ca326c6d90365185e36681b28c2719340d9460b8c2606ca13bc277036516b633781b289df19b40d944bf8c7a20ba13fc63d04fd11e632c81b288ef19540d9442b8cae06ca1dac65303650e0e36981b286e3193c0d940a18c7a299204fc63d0c2d026630581b2811718f423c40518c7a11da027ca270365013633381b280970c5c3f740139d3e148a004c009115d0046187838114b208e46e74009907613bc02783550142027c0098009002221dc3b888cb009622a43a3879f07ca12fc20e8dde80970024008801310ee013c1aa8a1b148e233c0258afd103d012e00480110026022c42783cf0ee2232c3a6804f0e32028404f809900a2013411c837d146a22141b8889f009622e433287290aaa15942b888c715222aa2025c05100963eba1b8c0090022004c045884f079e013c18787711196028404f8099004a1234554827b1171022e00980090022022c46941718d521bb2045c08b0b5a1d1c46b408b80260024008808b07d60e0c43b408b915e013c0098009002225dc18b81710116036c38c83550142027c1f8887714361074454876907fe303c41c87db146a2d1c5238aff14d22214463842b1d121ca444f855b06e105c602780a1013e026400980090022081c7f78877004a1da43b783b51552235c4538747166a09ec52383bb07e225dc45c88cf11520c5c4de408b813e0264004801102e212dc25e85ad11ae1acc04581c5037a0fac0ce45ad8ede22ca0b8c17111660ed63b78e9d11ad05c602783550142027c02580130012013400888a7076a25dc43b841d0ed21dbc1df883911ae2d1c5238aff1996233c21588a9047237242aa817113750ed6459876f11ae3cfc73e86bb097d06d62d69014809f004c0048011009e006c3b88876809f004c0088009036a220445688af076a21dc012889f1072013c1c980991d761e7c46d80110e1e20ec25f85cd1722169c3a18b670dc2081c2fb48db9bbe1d6436784be836b004c0048011036a234e00d8771116506d6457804f0726004c004801110ee1da441c827b0e861d1c523879f0d56119c25f8b9d0b9a377c28885a7036a2d9a457c3831165013e456804d009e027c04c80a1115e3b64277c8db076b004c00480110ed221da0d9c1b3133d0bc63ac875b09de0bc41d883b506622a6a277c015065e2a6c1d941b389de1d0c0d98c391412234c35586bb1d82270c2e68b910dae1b8453985f68e7f1b5c5cd46dd85ee1b72334c57501e601940dd81a5088a2214525873f147106ce4cf84ef133e27dc51288f90366255c4ea888f150219a44c38b350e8e246c1f48a4701d624ec4398a0e93ab1da44ea46698366255c51288f918162dc448d8e9d148e19a24eacc39141206cc4ab8a2511f2019413d8a4713aa06ec50749f793ee23e4012899e944b23e40d9838d12ad285e2c68f3c902f01c440b4a158b0e313a500c38d0cca36d424649e7862226f611c848c92df13f404e86790de637ac0c4496180c63802212c26f0849234628785810a6119a649d8239141d17e62098e8a836706cc2fc8fe1142917e63b7899e8367267c3b78a15161e267c0d9896f130e1dbc50a83850e320ffc18b89e7137a234461c8a090cd227dc01288f912c2283c3b48a171996246c2fc879f08f228042ad85050e861aac76085990b9a28943948883110a29a45258ad706c60d840998a2b13aa19ec64f844501ea08542918cfb0b761f7a515c58f16fd28963328fb113a919a64cf876f142a19a45238a0e92db04545124669933e06cc4b7876f142a0ffc18b8a2b022a23e44b6888314d23a24500857d0cd125b650a81b312de267c1c2871912d928ae4cf81b312de1dbc50a83850e320ffc18b8de1140228ac47c8bf514d2220c4b6c1bb0ed225b2515c58b144b29e4298870f1ec525b613d89d490a70c9c55f449d89f2162479a412d825a07ac0ae41cb823a0d4a0d9c99f039627dc01288f9144a30e450488d310a61e7c4b684ff0136082c24e8ec10d561b3c0d948618202316a429c4ef133d072e4cf84ef039628940348c3914120c843a3874307ca1aec3558ec10b9a377c28888608397291c512806918722824469821d04aa072c42988891f99289650b8769133d288634a84410c512186388841b1866185c00a819690a70c8475d80670136214c7268f6b10c220642138bbe93cb0cac1378fab1d75277609e832d1e263aea4e3c0871fad19a628788d31fa20c943348ebf141d19a6334850f11a6271c30c8d20938f324c2e5883b08a1270e3b48a16937f1aa435b800e936707d47ee46db870e1c54331846f0db5037e06f8fa693630f2475282a717ce0f9c15381c5037e021c0c588768ce301b43388294930b01b42c081451b8a2bac559817492d314542a58b930bae397a268c5a317d1072601c84d108d502ae09880f3061e0194413883114d2) (ReplayFast.packedGroup 6 0x19ea0dbca0b0922254c10c8f6b11ea393400d899b10ae0f944c1896b069e045405b844f140e396c50689f30cae197c58283170e32338c0db888314d20d84130828f052a1ba43a141b7836e2ef439489d10aaa31cc33c8add0952176c59286e70ead23d624889530432282c7b5885707ca1c3419083250036018c72f81b70cae09fc147829515361b946ce48578922254c5688abd16523db23fdca0b0922254c1f88cd316563db2329c5ad08f117662bf86528433266c10c8e34889f183c7404219941612444a9821915a20fc41f2899b11ea00944f985d91a6a266c5238a07130625ac227865f0c16195a2ecca0b002a1d0c35d87fb0bb2175c47c444f8e3223d41c789fd136e2f943fb4219933623d401289f3071e282c2488953136a278450f83bb07ca0fbc1f88983126e33047ec8acf043225ac6718719062e215c1a7870d064e3a0400d8a07003a1da4506844f0cae197c3948883111e29a44008feb05fa10ba32bc5ad0d9a19b432b841c90af12444a9899b11ea00944f98fd914160fc466083ef126e0f944c183bb071e08bc12a8f21068a281c3b48a0d089e2cec59c85ad070619b449d86bb0ff62a6c42b8b9d1e021bcc24d859696770c5c38c865f0e52220c447888514d21fcc4008ad706c610bc5b78127056e214c0bd839a889f266c47a802513e612444a9855515b508662488953133623d401289f31fb20c847fd834f0036113c10c8e34889f12444a98321133623d401289f3143e0d2412a8f21159e38d438880a10d1212f436780c5089e385a594c49112a604447b44a1f951e006c79081ca892312444cd4985a02218a42aa8d8091f32d9c3ad48a795fe30fa32cc60b06561c422fcc98500a23712248c5f91416124457e8937079a0e2c5238a070bfe08e432f87430d2a1aec3fd90110a2215546dc4491941617e424886bd167238d2248c7430d2a1ad435d87fb140e124471a893704720f341c5833507061b3433687471e022a6c1fa8a7d11f2274451186652021124649b86b5140e08e435d87fb0a221a541e6838b166a260c5d087e114c219647e98af1173a155422087692022189c50686650bfa27442488a308cb309c430587fd1c6917e6505899b114e1d0c59485f9143e1a544f980651cb628341c586bd0d6a24dc50386590472260c8088c9f0cbe2744366866d14fa2a6c47c45f98d2a27cc72d8a0d004a23d41c585f9067a1f8453086bd126e1ad435d87fb140e3c0411c8b6f07052ca64cd83cf079a245c59489368bf30c3c188896b0bf2260a453ca0b114e1d0a59cc3830b5a0312453c9f301ee245c4cd8a0b0d6a281c4538b3513052ca674e8a0a914f196435e89368cb31a544f980651cb628341c58239043e327c3ed87e113a220cc5308b6f09de1aec1c186cd0cda1d5c54d85c1114e0bcc23c86ab1d8e3c042368659143e357a062c7590eae1bbc06281e714fa0ba4545841c9647223c5408e7496330f646a44b1784ee19c258acef9078f05040524341878e0d02589cd0101f210da588c11511a12c2e237871d188238745eb41cf906629ac67c40098012073a228c00908a12c0e0048ed48433002410c413b801204ea57fc0091f8513de00484f686d700241b5479d80121e7257cc0091ead2bd60048d1495e300247e74aed8012319a513c009144d2a960048aa495c300247e34add8012379256dc0091fa1061600481849413002450447ab80121eaa154c00905512b3e0048e14958b00247a049878012261a55fc009162d226e004889a957700247384a8380122a0a559c0091df5235e00488d69167002445946c380121b0a555c0091c252aa60048df0914f0024453482f801220ba553c0091a352a6e0048b8c952f002460347a780121e9a0cac0090329257e004895e8873002421c443f801210fa25cc00909712a460048ae0887b002421e4a8d80122b6a545c00918a129f60048b4a94f70024591430180120c02280c0090a0129ce0048a7294db002458c40a580120292532c0f70b7a156c60e4a5d8aca2eea4f3c5750e5112ee1e289e6896715fc2a54347801212e425984bb042221f41a38a5c90f7002443d87a684231dbc108887e94bb1dc400d4a578ede21fa1a3c58b1091084600484b3097212ec1088877004a220444d8f85068e1d1a3f4c7f702622a5a108c00910e20e3403281530fd210fc21d8877004a220452b8a5d12ee303c51a88850ed21ca441c865d148e084252ec00910ee0094440815314ba067c08f889a94bb2cd44274a578012036c44d4a558cf213f46c84a458b5a290613b842a947b03ac44cc3dd14a51fa6004887d087210f42aa85750a5e22023c4c5bd01ee0f7436e83410fc61e243c588990e832ffc3a046dd8e021c1c5ac41b38fd206ca31ec63d0db925be31e896e8d2318f43484a319b6206ca0a7c14f036519c633881b2929b25340d94219843206ca141c28303651ff63fe81b2945b38ec0d940338c7a00ca358c6b10365120624081b294573d6c0d94a279fc606ca512cb950365286e31e8cb48fcf1f9c0d94a0f9c5e06ca344c63d0d1128267c981b293ef38140d949d59b6606ca4e1ce3d036519ae33581b2937b18f47c649bb9d2e06ca4cfcb110365261e67981b2893318f424c49579ba606ca13ec27d036524ee6aa81b28e4b1c940d9491b9cba06ca47ccf090365236e51881b291af)) (q (ReplayFast.packedGroup 6 0x12bc25684ab012a024c04784dd09b21ca440b864b0bfe09844668993071e2a7447741598baa277c0ac88370f9216a20acc4d70366198c4ef856509b20c7440584850882122c441871d09b6151428d88ef02b2233a2d4c1b30cc61c7413d894b095e12b425580950126023c40b85a90bfa3a04466451b8366277c38e827b1296136c26c877d1abe140c4ed811514c90c7638e84db106629ac18e877c836712bc25684ab012a024c04781b313922ac44f683830eae1fe42bb85650ba2146a3fccab113da0e0c3ab89930ff21dc42e847f983662724463894b156227b41c187570cda1fe447784d909ae277c465871713c6199447a89db022a258c281870314ca11045878cc494cb2e7429985dd0b15258e0d989c9118e252c3fc88ef13be2ac44f687171196278c33288f513b604541c187570cda264c26d84d909ae307c29f844110662e7444185dd0e52162c4b1853091eb136c26c84d711e91fe60d989c9118e252c4c9802513b6054c55889ed0706267c59c87570d761aac3fc85110bae17342cb8d2094bb17444be41b38366264a215c60b04e210aa51fc4a7094a132c00749638e1e0e141a7896313ee04f45554a2d8ee2162250fc5d10ead1e8632786f2800b00143d04a178e3a2fea506c71f1fd502ae1bf80aa8db7159c36d430986fe0c22073c8c701cd243e38e890e9353011c78f497b87ba2992241c4b5090524be2c48ec48efb1c743be48cf8e3a2972124c66104911a3e209868e89e3026c57642b78b0e0ada168c37f05a107be27881ee86fb0f341be45f38e663cea2f1c67518e916462f185908b27178c2c9420f8bc6083a2cbc5e30b2d137e2f184de8bbf178c2ef45dd8bc6177200dc5f3003517de2fb801a8beb17d400d45f18be2006a2fdc5fb0035082e105801a8403080400d42038406006a2e5c5cb003517be2f7801a8afb15f400d45858b0a006a2c1c5830035163e2c7801a8bdb17b400d44ff89fe006a27dc4fb003513e627c801a8ba7174c00d45d58baa006a2e7c5cf003517362e6801a8ba3174400d44f389e6006a103c20700350826104801a8b17162c00d45898b12006a0d9ca2300361da44f688cf03661aac35d87f98032005c00787f8885711cc21548c79446006c23d827b0b5a2ac44f68383147e231c23a847904ea19b4052473f8e7e23ba47ac5051add1f3626e84d909ae17fc33084451ab916a62ff8661102d12764198a6b0a7e0c76381881684f709ec00d831d145a16a218ec76d13d109ee13d85ff13c60c743e6849d13b522ee2c688f48f9b09ec2ff89e3063a283455288ee8e7f00944ed431d84f61cfc4f687cd145a181c38187051352023c45d84db09b2135c03280511392198c48789df063a276c5de8571111e22345d38a81101e0cf46578fa90916009c5a2490f940e313452e47cd8f9a24bc4bd890f079e264a4bdce9d13d20f444c947cd87b60f141ec89e912f62cd4487473f945a287c2d4c27b0bfe278c38285fd0f9a34ec447822f1d32350213dc065142e278c32f881714d6220c4c9838b0ede1dc43b4872913d2006c4f685a90e7e276c13d879f13923494594473f804a156c47789df0e7e29ca2d4c9ed0b52272413d8cd513b6156c4ef45a9977a29744ed85a913bd2ca652e89de942f285c516c38b1325285e03287cd110629ac40b8663142e272250fc76113d1285e5168aa5142e23ba3e6ca2d143e23bc0328aa513922ef452e89db13be1f344f68761148e27a2552c6750b1e01b427c84a701162a94562c9ed15631da44c94aa589f22d6c5398cd4943f287c516c01b14471dc44c94a1f80ca282c4e48a17893a276c506c0251325282e2bd8bba893b1274646808a940f15943be481789b2137432242a9854e0aa457844b1902e12c24fec38d0716239a4f9c311174d278600a800d023d27460508cee936f04747cd422b845629b40df49b5827a2cca4cdc6791bcd260e5d982d692d70cb473f48958a8e169a3a0c89514960f7c2de87408ffb182c13887fc92a719d459e49378cee2eba48bc32113ed195e24088d700da11d200dc657003523d622b806d154a285c123825701162a4428781030a652326677845c90af183c21f47fb87b61a7c00846e7809a0264516465793361ccc5a6449581321c42248c5bd1c490ade239854e84331ad436941ed86423ee20dbcab10e5102de1c18756803708640db896b1cbe266c24889531416215c1f28ce3016e006c12a8a07068a3c841a4822f07de24dc4c183bb02a61fec48b82b703da155424a817502f236f409f820f1446022c79b44958aaa3a140368c7713e50ade59c85ad0d9a0e0c33686bb1486107454d82f316b60a5c23c849509bd07b618b87190192197c3948883110a29a456b836106c62b8c1338265024e0adc0f481ed03ee05bc464806d088e274215bc3170e32197c394888314d20d841328267110a2b5c57185ff0c46223c40087f3019210bc59d82fd056e27cc1cd844b02fa23220dbc49112a6006c12a821910ae0d147908349141604f44fb8e5f1d76347c0338281050a05bc0618b970dea028435d87110a32005a00dc49112a608644cd8f6b11ea0d3c726801b1cb628340db8ebb15d627940338169158906de10c849112a6282c47a834f022a27cc7b58e4d0036036c4b580b70e32113c50386570cf201b414a8229036d195e50589d118ee) (ReplayFast.packedGroup 6 0x1dc43db81fd14c911f6037894f071625fc1de831100ca1dc43b789f90c0224cc44f86c7148e27d432f85ff043e08e43ed8ba7112e29ac2aa84410c8a11b423e89cd0cf212ba44fc76913f61dbc4fc8771113e1d5c2e685d514e225be54d86f0913f180449987690ede27e43b8897f00de253c1de84f9139a198c27c89cd09fe27ec037894f0eae1d642e88a8b148e27c44b389f50aca1ef611c8dc88cb7198c467846f1fd918063b78afd13f107360a0816e818b0824052406f932e073403786b50f6d01be0e68601039a265c037896715ce27ec19087330f7a299c556406f86aa03140e6806f11e227b44fc86b504aa19d42278f6b0c7600cc440406f86aa387c4cb8ae713f60734552806f0c03291c4fc406f86aa1ccc03740c5839a196c47880c50132095449b86711ed609c444040c5818a18044fd40c5839a199c1c180c508ea3c044ed46d18b9a02da32dc1cd133e1ef44cb4601839a267c57d40c58706073404c804d018a227c37684cb186107364f68df3039a27e457681fd8b5a1b3405b866d0b9a277c54d86d0839b265c3b88aed0c0223c41c787bd03fa07344e6867913ea197c2ff871509f2135c3a386f314e20f9436385cd0be2196c4bf85830e5227c44418a6914d61fdc323896704c20c8409d41fd95da180447881cd139a27d432f8715154a24cc17c8a9b132e0e3c3de896f03fa1dc427c85d513a21ca44478801085e28361fe875a93a315542b4801b13e22a344f441fd83d207f427c85d50bed25be1df83d3141a25fa47cc30b12dd18066f9860091830c847834601839a273427c89970ed227ec30082030416029433c8b5a8c0307344e6855189f2146e2c785fa83ef044458241cd932e07dc4b381cd13e211ec0288aa5070a146c47886011181146e0e689f10ed227ec0fb847b00a21dc42c285d10a9e38cc2a885f51e36146a460c9f90ed227ec3a18a8914e11806399876500de27ea0fbc9970ede07da1cfc261175507de0e689f1064211ec02889f915ce27ec0fb83f107ca1d0c53885d70a2a169c71688f883ef0d2c3a28a710d5627420e6c99703ee2b9c4fd832113ea2a9449981cd071e23c475d830b00ce1dc43b7820b09fe27e40638e871c9a1e7c04641cd93f611bc2b2847b0cbe17fc38a88c10492233c1308883035e0ddc1b987f3106629ac4bf812707fa2a2c32283bf0c02150c05382e10e0e1bfc1cf839d039a0a8407e4afb8ec227e20fbc1f715db2b9c4fd41f793ea259c32f85ff154a24cc57688cf1106223c4428a690db6200456b88f1132e1dbc4fc8f5d07ca25fc0fb88cd8476111c31241f78e2a26b41df831707fe1dbc1b189f9026a34e4466891303ee0bf457d4aed92ce0e144cb4ae78ed2265a0c0c17f03021f7a062c38309de031220fc64f0706107a562c24d04ee16b418382908a9717442a54ab18706236a556cebb11e12a964f689f907de1d1a311c6230bfa185a54ac5830be129ce18086f08cb715542b4865b0af227c427c85cb0be129c635d8f5294cb1da44fd4a2389f2129a368c4f309fe029445186d10d561bba50ec4ff0035283659a891293db1dbc4cb44d78cf2135a4f4c5d10eb5278e035829293bf17543aa8a9b0de5276e35486b7114527261ee83088457063c11545df8b46177a353cc471da512ce2888a1c863b143c23984b309de0c72260c4c10d4d26ae0a985550af226ac2b484f9140a1d0c2f8850f0d56172c497461786421c420b8c61702e105464688a7902a1264e2e6884892c71de43c044b1827a347a047c08f0961252e0478b129263023c49840ab811e02aa002c08f00091f7e04787de8f1b023c3c64947811e283221bc08f086d23fe047894691eb023c5d6440d811e1032204c08f081123be0478a948eeb023c3ba477f811e1dfa40ac08f10292076047881c8f47023c3d14097811e025a3c0c08f0f01090604782408253023c09448cd811e2db2465c08f14e123260798ae713cd231e27985fa902f0e1c56f480b8ed232ca3fcc70506ba0ae226cc6e309b11f362d087108b4b16943884643906629a438c85750a0a04c443c85430c860d9239fc6751a1d1bee46f8025124d16a612a8aac811f264c047876f13d114fe44189e68a3723fc1a744db8a0217c226cc5d50eb912be27c84a0895b09547b544ab8a1e24ec04c88c8850f1bcc1438478863b13e42c485cb08e61b6422884a084f72a6c32a41b384aa311a0acc50f1a45025627985f0812717d406185f0811f264c5118159011e174428d408f94460c740ac81b304f6252c2fa85f1018613e4028855103ae023c28786fb0a620454106408f94460c742f884f9139206cc38a84af095a12ac04a8093011e276c2b887cd148e233218ec993144605642c2857d0e7d056651189df02b2264c0d9871d09b6136418e89db004a14142ad88ef0a7e20dc3e485a913921fd627c858f0be1146e3b489ec863b0c7428d464b893a17c228dc5f10ed227b426ec743093b1b843ab431d836615542c4858b139223bc331838f093a220c4674159958a17342ea81b313be05644e484dd0a361274441831c893b1c7426d84d90939146e0d9827b129615542ad856913b625b4477431d83661c7426d84d9063a217c4318ad71022357c29f89db0a061c0c2c48a1d0e8614bc6b089e289bb06cc32e865f0fea2a6c26bc4f90de90c760d9827b1296))))) (q (q (q (q (ReplayFast.packedGroup 6 0x152a565c20b040602924f4c51308791ebe2c289e90eae024c3d785f4955b0ad41fa4aa584160292533c7570eb61ebe5458a7d05ee1eba532c20b0bf513ee10584fb0035298e27d85fa944328843a14a5b85fa0bec3c04a13879e3f924edc6090e8527162fb85f509f216524d5c58b0be9262e2c484f90bf525ce2c58a78926f163c62a483989f21bb2099c50d02661502167c2cf12e909c613884b8900f095c49b47ed95560d423f4c3e512e91f9636088dd1f5a23923dbc06d0b1a05e2392c2390d3e2802269c4ff00ce031c37a84d301191196279846481730c9c76640b3817202cc25145b388921f7a28dc065181913d627c82070a35113e1cf89a2843303ac1ee80650b7a15d43f289e6828f03cc572407992b600ce01988fd0432268c01289fb028e286403c8a13043a0474084844f042101e60a38a190c32268c01988fd004a27ec10c8079123e07cc27a83bb06420e3c3b8874313561aec3558e450a2219c46fe8d0701b60474108826f0b660be452d45b38432268c01988fd004a27ec30c8771028e28643a186bb0d56391428886711bfa341c08e821104de0a4433c8d210afa16ca338c00b002a042456d85350b12119a2d9c2190066341c08e8109111220e227aca8f15a237f40e588388433268c10c89fb006623f42d984f513161dbc50c8fbd123e07cc3388973006623f41c3821913f6143c5678a0501b615a43f44671934616cc3b78a19043227ec3a387431f7a00cc2988349148e1aac6908771125e13e42f885fb0b9e19be106809d15b916ce2d9898b09eb1dbc27a45b3806623f44b9821913f61dc42be8a05026216244ec8555070e2f6c3fb87ed14d21ee4441876f1432332c48f81f31cd6058417c8053080606ec50944f59fc2286210cc03311fa00944d141f788de17fc2228883110a22344198a6b15ae203c7c58c4117e619145b181d105c219f407e40338f6e27ec10c872513b201b40fb85550ab615b45028679145613e4253847309ea003401f8033064227b227acdf908d612dc40341f78e4a276427a882d1496298444285b313b619c43948be1161224fc338806d0432284c3db8a2b088219bc34a869f09ae286454d81f71b7919be33c806d0c52188411785ff0cde299227ac72513b201b427a8441138a2f84515c67909f212a24f6ca15028a0b6c56c49c58e4a27642d9cbe10b1d13d639289d90f6e27ec27a86710b1e161c2d98a05143214145158f2d0a4519c6036865d0432284c32f88d90ce209c47b88dbd02f20b6c05246718432284c32f865d00da19c414b8dfd153604046de48d984ea2c7a2d9c58f0b0e16cc5ec8a048b770c8413b8e2711ad13d639289d913b613d42dd891f11b22b5c442872913460e143b789731d0e286246cc10d0432284c314822f06a6268c1f88eda8b771c944ec84f50432284c3db89fb138a23644f686210b7637024f6c72513b2276c3db89fb10a22b5c41988850e5227b406d810102222b242938839140a140c1928711134608a41c28bab12e527b603689db04321edc4fd89ed140a141429185b50b1e05d44d18127070a31044b9846d1ff619e456549ed80da299a27ac06d13b61edc4fd8a63123e13d44f685230a522b5c28280db110a28143948a678b0e05d40a28a6592e60e144d14a638432284c272893f0d3e2864515c3f11d0527b610c8a130f6e27ec4e288d909ea148c29485070a12147c07a8957161224fa4abc6a10d32255a27ac6950f6e27ec2de84f48e4b1edc4fd82191426271446c8725110a292c56b814714323a0c1f8891f161e21762b88665088a188473385bb8c5233ec3818603004e039429187830b5e16ec40e47259346276c10c8a130cca1edc4fd85710e521dbc1c28a1912e60c847418e4d07ca1c945878a130e861aec3558e4513da09bc04f885d107127b65d58377140a049c58547258e4a09dc25888388dab16b413b86d493b71c5438b8bdb04ee28141908baa93a3292c56b85230a52141c28480f50a3e255e11987de9167292c56b8d10913f1dc42c547b7822a2b3c4d187710c03162c298421984323b7a0f6c255001a018c4b081ed052a0c0c13f42198cea0864256844f0c0207b441c460184aa1ad4227863b006620e210cc255028e086450c41478ede268a015c13d01fe3c4c0a380a4805300ac014834288fb042c07f8838873f1dbc50c8ee3073e1dbc50c8771071611f44fd802511fa1edc4ec858f0c011ede1c587710ede28641cf847d13f6019433284450e52223c4428a8115ae1c9c49f86bd1d3a1d2c48f83e901ee303c6d5472784720f346d7460193f613e433c806d161a12a449f8441047217ec10182db040e2a6c052891f0de603dc327865f0f0d11f619a87470e860eec34a86bb0d7a1aac49f8e4504721444808865d0cbe19944ec84f90b1217c42fd8acd1d4214bc2e780db0372110454d834307ea1bcc3f0864f14c202943138f370bfa28aa1cfc76f14321dc42aa847d14260e7c11c893f060e1af426b89d90ae215944fd8a050a1e348223ec76f148e28621cfc7270aaa1dbc50c87710716019423e89fb004a15c42ad88fd13b2281427c867900da2c3425484a7127e11042368473079a2b8c2ff88511ede225c535897313161924194839e88fb1d0c3a386950d761aac1dd8e450a222b344c280db14c507f623e81fc895f22cc09e895683fb) (ReplayFast.packedGroup 6 0x12961418679139e017c4ff85ad0bfe197442489990ee2129400a832b04de01fc0d7822f1e3226044a88311112e0e2c44f8ba7088a036c2aa853713e112964e78849133212942a0838b03322bdc48a89f11682162c29b4541909225441908ebb1c9a019c105886110d512961aa822f047225441908f6b1e2e21ea1b6c84912d6094c75d8e271942109c435407d80fa2122141c8490e9a266414184a51d76026c03385410d62109c1828e0b053221ac126836c8d6315044248ebb00be230c35888491d76026c54d806710d62b4c09e89b51e8604044ee816f0416030c2c886f515461a242d2819a9187212475d806706162c92358c06701362a6c14c8b4d0bdb1dc44cc454190923aec04d8656894b0a0c23a870d065a0cac43585411c1624d42528a408a830cb4195886b0642254414184751092266454586b1094a24d45a782ff162a25e2252c05f13fe0a0c4e7866106422544387830d1092266411c838b113e2e9c57b80db0aaa14cc4f8428390920a0c75d813b14aa022c13b428380da21244cc870d0506022c2a084a480bf017c4cc84af80da12bc0458abf0a831dc42c7405f9092017c00a832b04de091c129848680bf11d44e188490e9a266402f886b095a0db6393895080fb2d044ee405f80be212475d854112a211d44e189990332245433a870d12c22e8c173836d1df1017e03184751386027402f88c3122a2c0c5a08f1302f211d44e188c3122a01f404e8b0304ae018c42485910616242c2f68c530eb5017e2a0895108ea270c42489991676118402f897983322452461c54112a221240cc8998909326643b48a048d1f019c052419980a206643b8858514b9066602e84d30d1e1d3439383cf071601742698715113e036c07b89f11092223c540833b045e1dc4129819f0b1636f40cc468f87161c5418687050622260420981af10320984347864714d6220c5de89f116762122347c6c71c45094e031806704a621aa0ccc3350ee21dbc2c58a03159a1d1c3a1807f03321af434783f490930e2c3b78729140615543a18acd0d761aac424489f87161c5419e8a350ee21dbc4428a030e522ef42aa89f10e861aec35589930c95206e4198715039e355c2a182e113521c1c10a8ba68ef70b844d44727865a1c9c75d839e8ee70cb45d5851704e600aa3afc2b917e6181c3b94727827a0174033839f136a2d441c5810303fa2ef44478a810e4d1d5618987728e4f036c07f8c0f15d901764c8805d065a04f4393892d0ebe25243b487710ede0e7c4eb8ebb0d7a0c1c27f83750de21d543c8475f849a3daa393c05d065a26445a2805d027a0cb44c8872713a61da44ec8ebb06ea1dc4105816f020225243bd88c28e4f264430c832d0ed2276475d8aa10ede1dc418589d709fe1ad437a454182223fea146c2ff1e45094e1958eba80bb2644146805d10362d4c03fc32b13ca0c2c75d405d851a2644514894904a62a845a9899100ba24b4183807f07760f3c1e8890d13ae1af4732407f93220e2c031805d125a0c1c14782730e2a134c3938729111e2a044de89cf04c217fc4418a6b0c8e1b1c4428ad7106625e44e68113113e044c4e786c7125a00742ff89a5116e049c0a0836f014a01fc02084411b5e188433e82350d2a1d7c2e085410a1a142c1208a3292f309cc4c8838b12f2049c1b78b5d16c925e64bc8990937b26442fc8145139a25e677c8b33121a3a3c4bc472780c6155439389cf137a17e42e8856d13991c9e2aa855b0ac227340898dbd154a05e202ec01d13220e2c45b84d30e2a230c1868313062a1dec75d8bb906ea273c0938a4d139a1c9c2aa856104160172393c239079a0e2c80887290d42223c4428d4515022b5c3934a4d8ab61ca4441883319c217043c848c384720f341c58a590fc229845b7876f0d2a28ca146c991145225241c5825309a601441178285051a293440d824f007624b41e6842513b2230c186870f174e15545ea853114e92936117899109a60cac121892d079a29345a988c393220e2c75d83730ef61dc45d3820b1185293619589910ed21dc41cf8ebb15d6082c27f81690bf528a65148a4d0642341c088881b04de121a526c321168a2642129c991149a25241908253168b019c5ab4253864226445a2881b04a60a6418587691d7600ca5a2c26f048a0a52526c99109a61c541c58b6d16c2036c5268b59168a2a6c1838141040624b40bb83cd0aaa1ca43b4888f13b22a04583830d06792d1614c8b2516892d664c88b5916db019c1858299164a206c3b88b4d8616082c27f8b4c96c326445268b610282080c0b78b5980c62d625b0c991153602941398e0d16b3206c1958b579d762d4e3b489d8969f018c70444d38cba198c32f899113a60ac45a784d31036095c4b0830b153605045a9816f0ee2080a5a9c03d0ed218ec3b889d9137e173c545875a89a7198c32f89d30cba2d3c58d899100160cb409e876913b22c1c75d8a9b16a203fc3b8820b09a52d460b787710415227e44f8174969f019c03182b110360cb475d89d9084b1da44c842b1865609bc1238c9b084a0b9454d830702820de42088c4705612d3601b890a9697110c3508cc4968f1d9c2c54b458076206a1a0c31106812cee081811310d52ca60bb87670b092c7e33a8954962701b42c78176961b27e4089887e95f700f45534aed9b562412572c57d0a1e)) (q (ReplayFast.packedGroup 6 0x81c0b985371e9e119c0de8e37096a2ec2061c0bd00c603644ad805f0ee2030c3b0895881b309cc707896b1f81030e031806d0b1614dc71b846707ea133c3a440bd8ee2162c0ba8dbd02f204f4103820b014a02f4438832b084e3aec4ad876512b238dc6db40bd8ee2162c0ba813d001a02f457f8536817b1dc42c58dbd02f2082c0528273051e2a3475080858e1e29ea03ec4c30b3620546c1405f810a095c031800b0c321dc458f805f00fa0504101816f007a06bc31d841b09b102163b48084815301b42c78a22810b1dc44ad808504de21c4196813d160e3aec033820b0152067c27f8a9b163602f404680c6817b186458f8a9b0f6502164ad861912d621c458f832b048e02f475d407d9536017e158896110e1010652a803f15b900ce1cd8701074100ae015803300be05142c280411e5e2eac139827700f62b640528b1303ce01444be407b80ce082c0bb404180be1614019814519163004105836915b100ce02f814517721c3c01585851e5e153464585d304163aaa015c77100be0514575807d128a00ac03d8877021600ec0898907132e030c4c880f10b0a021426980330eda2ee41bc89a10e1a09840208d3b133901060328bd30bfe209c53586470d8e1d9c3ac89a28067017c015814515d601ec43b810b01e2161403e80630eda268406c805f01e2161401580db00660514575807b10ee044c4cb807d128a019406184d30eda26841fe85551322042c483803b006a018c4c688b102a611145e98ad5104e20b43f98a6117ae2b8c34a8239066e1d9c4938ab713460b6416b83e9051e2a2c14d897504c2029c020839a81e3017c0a28aeb00f621dc061899100fa25140158113132e042c483803b00c6036c4c688b10066054c0bb81e901e2300454681d904c209cc13b8299014a014432e80a705b6082c5ea8b330ad616d428189750a4a20c43b687c31342403c06c804182fe0102078c1451772234c387805117a9030e0318a150056161c01d814501862ee4387854d03b60612061ca8d133501ee02f802b01b601f44a28065131a22c40198145065a2f0c28b863301fe040c1308277120e265c078806d142a161c4f681e915b22a342a78b33014e082c061846d12ea16d42b6816d133a197c2ff864910ca217c54087c314960d041998239047a08d403d416d8cee0a6421184a881e3017c03e89450056040c4cb80ff120e2f0c13b827304c218cc28b80c9131a22c40a28153132201445ea85530aaa16140b681e7014a134c053876d1342010406cc99d16921d9c58d8745149e268a020c065088a2f4c2ff8827105a29ac3e38a610c8e2b8c3108e470cfa08e411a80710f061ddc43388090f2a130402c847080570514575804110ee0cb45e186331e6209cc13b858700a200aa020c14500c605d42c28041013a028c755841915d101060a28041010b16b445c4041828a3be4483808506521c3c03181750b02265c03e894501ee161c2c2816f0066014426985530eda076c28089a1014a02d406c804106f1036616d83691942293c3a34085828a018c0ba8581132e01f44a280f70b0e05bc0198bab17722b6413b8a8d05b602d42698b330083010433a8960808325d41888997132226742ff84450b6208bc11c8041124e0214231407d828a2bac19089f71a3e0dd478682731e62161c028802b1c9a21da015cf310b0a051428b802b01b238b40ef85a30bbe2ccc0cd4033877600cc6a68033028a251403e89751d162ccc71b84111346029403382db165101f6019814515d60e4c1e28c83124e1dcc792887680670eec0a28aeb00660e4c1de83c107860efc03e8f29164e1dcc792887080fb01f46ac80f080fb24f42df8e768067051403e81990ed200cc59981c10be626220ccc14515d606644a18b2717d61dcc7928976833305145998199079e06be3b4895a8333051474584111c6e02940338b3305b605bc59b814515d61da423e40a99202354c789407d8776051457582b5079a0f4c1ea807d164e02a471b8b3f1aa63c4c052407d828a0c8436083750ed226242098a1880bf266402f807d033226040d783cd07aa254455d8a02835f266402f8199130201f41dd8935197a3c9c5a08a8283330ef41e083bf12a22454272893480fb017c4248999065609bc0d7836d13020efc49a405f9092266402f89ff0506110403e8015065609bc12981af130206642ff865f090e08bc78c889712a1066603e832b04de2124713865680fb0a0c424807d12d6094c57f8295051e0c2c3728a8b0eb101f614682830882017c4ff899904ee17fc03e8321065225444c082390cbe225a03ec28300fa10e401c884904a609dc14682b51d760a043588289033239344a84199909226640cc85ed122a081c27f80c68503212475d809b050601f457f818480fb0a0c02f884900160cb409e89b500fa3aec583806708d612d40cd8281050a0614234428582062a8a140c28300be21241968ebb00ce11ac26584cf050a0a0437a428d8506017c4248935051a0cb44da896b1d76019c182846b099e132c04282850de911ae00584671b8e11aa042c4b7099e02144c1428d85062bfc49a884904a60c1c027899b05190a0e42482830b5a19e42528935113e0a34142824f12d621aa146c849113e0c1c3a689990ee21dbc50185410d7a1c9c0cc825310d6245414687ab07e61a2a44fc24300fd) (ReplayFast.packedGroup 6 0xa3611c8628844f1a544c241e183762214525857b01e628e20eec5a303c21772034c069124d07063818930833b143c2be8530832b162425941758d061a020a6c40506c501a603481c0823f04543db40cf80da05d2034c77100d10336005819c80d3033452389390e86182435585cd00d224cc067864b0b1224b2034c0b70cbe1d340348923070a1c6445286fb0f5e24d4045855b0e5207dc054892c81a3197c6c98ae2819f01a449181dd11be0e1c38c80d1127206ec4478a81019e249408f8746819f01a449181dd11be0e1c38c80d1127206ec4418a6908f6053449a80cf01ad053603489230fee249a06bc50f0afa3482068c0d701a201a449181dd11be0e1c23d8719148e24f43b68253126a11d43338a0b0db6220a068c45d01a2035e06b893e823f0eec1c38f391fca3d4206bc761148e24f2068c51108c201a449181dd11be035c06d852d032a1c44068895f103e24941928921023e0aac0a68395126a21a449341958a2201a449181dd11be0e1c146847b0e3202643078051103e2c046e589350b8204c42378f151415035e2308acd063601a449181dd11be2b342be89350a2217342d3847b08ea0e1c38c8227103e065406b89250e220c5c199809914d2220c505422780d2248c0ee88df070e1c643078711061a089c1998a691106282c456433380d2248c5068e8886371444230806903ba11ec2cb85d70b4e2a2402884ab01ae207c11386e683bb0774523893903ba11ec30c80cf0b1606644ed428d88f615542b289350a1e0a3449e8a471a410b7e5348381061e04c45fa86db0a360b7c13543158636265216dc5ad0de50b2e27f85f6855f0cac75f427d84c232a413b42538afa356a034c27d00d2249c146893d0ed21dc41cf87430826094a134c6450c920b8413442a381be26a41898d8880530cec6d78c9906260c5401484c4851309243bd865a84fb249c034838b00ca0cd44528925164e09f449987690df624fc01585390ab60a8c144892d08ea199439481f709010a2637d802b0ab601a41888505124e0e2c59080651252229403682890e522e9c441888f110a08bc11a8a8114962b5c58b8fa90bfe1e0c43c87310e5e207422484c6854709f449986fb005614e44938939095e24e413e89330df600ac2ad853900d224941888335124e2c9c1c58929114a24b423a89c309a6233c5d38883111e29ac5408c0f1f5203e4142428d8ede249a145c22f03090a2632f80bd0616013a142c3990ebd09f60348335124e07743b48771073e1d1c3a183f50c1217343ab8c330dc206c42fb42538eb617343044069924e07044908253126601a409dc50f0a260c84555834f022a22243614069924e24841298933027601a4066c769127d01a6496828506421c442fe80690cb2125436189390a6a199422080cd11be0e3c0dd88850e862b5c76840cd8642282413b84b080d30c8406688df022a0874460834f1f0601a44b540cd819a054c114c3210e221d0c11486c30d1218ac29a4229864200541148a92819b24b406680510ee215f42a540cd86421c442fe82850cb2033424a86c30b0224e446f85350cca0e3c13e81ba850b1c5438b89350a1e03343b8857c84fb11044428ad7184504ee493892104a624cc13e813a850313e42f8413b91be0e3c19082811a0e2b3c11782450b523e0c142813b0516197c394888515ae2b8c2208a2d0a6504ee13b813a850b1c5438b82771f3d0a0e277842a85030c8446f8109023a0844137813b8ed204ec49f427d924216347a342539242094c37d89270ed224fc13e841915161dc42c78acb14c509f637d832106ea04f472683d684a7248437d851d0642249c01585390ed224fc7078ebb1c9a019c129827d1ed601fc40f427d9f060d247a1813d0b222b2c0b74253957a23120eec92703831dbc49e40cf8ee2249a066c65915e214c42978adb1d422bec40f893b019a033c6db827d055e263c49f8769124d02ae055857283331444690417f840e26aa0bac6770531023e34b869d011d05b62ae869f1c4101a6289806906423d3438880a1097a066c429836f0d1905ae0ee85a682d300fc61f414f83ae17da0a0c67915362b74052814115a502a633c80a8828313f401840f18c16184416540d98b9a17da063c83d1239030e2368d69188101ee1c5806700c601b4032802b0e9a3aec54580bd12d61c3c553837909a60174093816702d61594467846f0a66220c6b9807a817b09dc01585391d762a2c3868379029e0f1a03dc06507161ca44478a81110620cc0158355135a27ec75d8a8b09c60cac1bc897f1dda22040938c0f003a032c40d405f8ee202f410580670136017c03d876912b600ac4a7850512aa14e432b8a9b09fe022c38e85ff018e072452a89490ab219842378a65018605bc0938543161620dc34a87c90f75030e01580db02d200d46b58aeb10e209844b540bd8ed2256c3b88a8b0eb21d6c2ea86d7014901ee3b880bd00f6059406184ff0b1617ea061c0bd0226040c438832b018501ee06c80bd0226040c438832b021e1dc42c5807b02ee3aec101895b014a109c598876507ea1d1c4ac40d9817a044c08188710656019c061cebb035d02f63b8858b017a019c06180a50282080c0b940c3817a018c03687710b16017c06c80c301e229dc43840f181460c04139832b04860a8c1168fc90d490366031806d0b16))) (q (q (ReplayFast.packedGroup 6 0x3bf42e6842311ce17c406c80b7148e0fa41cc88e304461d6c4768a8b083616242c180bb0116128c6fc80310309108e35d86ab1dfa173424e43e990760fa43ab86df0e850fa62e683e8882313cc4b743998ed223f41c284110ee20e62208c7710d6a23dc35e80690d561aec77e869507761da447e83850e32227447485cd016e197c008841111c222141f883e514962b5c46e88e510ba0ffc476842309f207a406c44238d6a23dc35e80690d561aec77e86950776239c3b488fd070a1c6444e88e90ee217341cc80b70cbe004420888e11106223c44283f107ca29a44008a4b15ae2374472842f10ba2dbc18b82f911da08bc1b0867918b90e6635586bb1dfa23c428886b511ee1af4034869507761c642e680b70c9630cc2ff80110b120e6447088ed0cb60fc41f286710d8e2d9c3ae44118e522ef42aa828111d90fd612a8efe87af12a42c1808a844711ec1eb8051165a23ec473877107ea238452388f708221114478874315ca1aac35d82230451104659688fb11ce1dc41fa88e1148e23dc23d83d700a21d0c35e86ab0d7601a477e80010b9a332c479875b1fc238b428a8b670b4d0fd659688fb07ea291c47b43f5965a23ec473838b0ee211ec1eb80510cc60fd422288f10e862b943a386950d7a269c1dd9011047201a21facb2d11f6239c3b883d707ea101e57e806887eb0e2c23d80510472000457b88f315ca23c21ebc3d7165a23ea1ebc47b07ae11d424043d787063c0459c86ab07ad0fa63cf8efc87af1aec77e43d598de01a21e1c5d1016d0f0635c80688067101c53487f3116a0b74019434d8696034c1a6426984d225621dfc0e512ad0ef638a8bec84c713e413143a1871e23841c2839580be25021b7c1310aba057a1b6c50502622fd42ae8b6886d30064007801708750bee01288f684b7096c03442f5870611e2164c60b087d0b0e479802513e10b0638f8d7e84a3094403442bb964a09fa134c76f1289098e565801a8493356c2e88a7f091e17c210bcc7f00d1072e38e846f106629ac6898f8a82eb03842dc843681fb3bd403440b18aae148a04bcad1151e3e240e5884e80b3302c6d54049911a203c447878f00ae122c0588160803f20cc28588790b3a1df2000c46f0aca17fc38a86650092000411d8379077a331c068885110b6007c1c28a6b0fb209a45f986450fa20b843b4842910de0b04164867f0d95012623785650bfe1c543328049077a1894068885110b621641c2838f14d61f6440783690e462fcc32282170f26098c3b484290586200c724404988de15942ff87150cca08cc02c8049106e20cc3e38883119e0e141c7836880b311bc2b287710bfe199442f886314d62b5c40788830c4212145b188cf0d420e3c276879b0e450126119846f0aca17fc38a866517e61914170804916c620344078ad7111a3d9c4678769070a1b2c3ea826880932fcc23786650e2a17fc32282e1046615943b88049070a0164394404988de1c5432282e100921594134836f0fa610d4219809703a21df202cc46f0aca17fc38a866511062214446883314d62b5c40780490c8a18842428f670d4223d41b6878c80871dc42ff866505f603f411d8233057609244428ad70c4217fc33287150492220c535804917e62234407883314d211bc2b2843108860dbc1c2804309161e3417a84ed03a607447d18822808719942ff85650492220c4198a6b08622fcc1b7838508de1c543228a690086016417a839502ea1fe42a143958e0e143429d877906c610143c042f588de159438a8a070a8a14343bc81350f01092621688ce80b3010c221843108de159438a866511ea0164655842d121d016602187970ef20164095838f05ea150a07ec2fb08de15942ff87150cca0ef42188443088e0e843b4842d0e52092432d8883110a2234023883315ae203c5b7848b0d320efc36580fd00b221b41e085c307290f06237877d0a8a142c09788ee877f1a6422184310f2a1e5c1ca8cab0a161df21dec5650e2a10b406843a185f615943b885ff0e2a199422184ed1042200c3b4842d0e52196c44286cb15ae1a645b7439f8bfe220c53580490ed207da1cdc57d14fd0e66478857d11e50e5634c86a110290de633288cc86df1c54237864505c2012413489a90fa6143404b836d8a86074450342e385c620921b4c2690e461e643e943418d421a645258665088a26e44e843338a0e16bc29141ab888a15c42948831105a1f0c53085e517ae08ec11986a1057e06040d540c58402031218dc4f908c90aae3d8813884f7034c29a417f8e8618645a4400d80d200344cb8747132205fc3a1858904f62b34672427b82fe06e44c5417f87e225141dd87671346291c3a1899d0d2a08e40bf810f0a56239c4fe85792022197c3fe417f8ece268c3a18ce50a220aac1f88945148e267411c8065173a2b34220849b0aaa16344fe80d104f500364cb800d128a0fc45958f1d19fd003618d806908f6291c59a899d070227f411c895d1686043c015847502fe08844c3876713461e7c3a189dd0d2a33944958511173a0aac130846715360034453417f821e05fc103858b12e613447df8d74863701a43a3831b0666239c087858b159a0cde6728742866701a43a383f1128a0fac199897486370fc44a283eb12ea0eec18d88e7066712ec523899c86370c445a189990abe291c4ce86650d0d) (ReplayFast.packedGroup 6 0x5cc03383c680ff23ec5018fdf131101f632f838280e319e41664007920e2cdc483877100fa246403885ff0e2a241c00389130ede24743a1808300fe24542e6864b0b16162446e890d071e196c3638756817b34d4048408395ca15f4124805080ff1d0c3558e3e80fb241c3b78a47123901c603e890100e2241c05e80830472246411786d319ba01fa041c90101060e2c409888515ae223c540833b06861c1406d876f123a031c3a18919000e244c34a86bb0d56189c48884411739031e480838b1026223c54080830ede247419d830d000e244c24a89e908c21aca038c90716f601c448e40c387821b4a05ec9070ffa2cda04bc59b0842024608a8109023a08447dd407d800e244c483809700fa0f9403fc76f123901f648380071226025c03e85ad120a0fe403f89030642275413b89f70b76078c20f847708f2289c2a4849680ff001c48985ad070a0ffc18b87191026220c534836104c2267c03f8115159e2344298858d168e11d417a891e80ff1c641c283ff062e204c4418a6906c6049c003891308c6143c2ec877101ad01f63b780c680f713bc0368283056e2a42003c00716f900ce0888f04800f241c003803312060ca403e87690936247a019c0331026223c5408007072601f4483802500fe2404187807b123213641e6833b045e3374369407b920e0094003839300fe24040198813111e2a0403e837d00e31da448f849d167100ce0198903070a241a019c007065201f424d8b80800f1ccc03e8747000e240442280c7004a1da446e891f00660e14481827700560c844b585391c9a282442784e1048a2794116864d096d00ce3a38007120221143b4891f004a2374482807d1026220c534803312061c641ff831706c20984366866d083a01f436682e90dce24642d68b3911b20a4434a806d045e327c48640339026220c4198747000e24044228769123e009446e8733018e01f4190891b013a27dc13b802b1c9a04f42ad8717109e030c12280f0800f1d1c03e8335000e246455684d8800f1d1c4828311066a0eec03e89091142241c55680250ed20e2c46e891f1026220c4478a811a5a2dc47d4822f046a01c400387bf0fa600cc481827700f602f2019c7f314d20c4403283ff06c209ac048803305ba060c398839c80f701ec182828e83a31cbc47541378dfa1cc42d9862480fb241c3b8807c80ff0f943f2407d80fe1a54483807d070a204c4428ad70ed2247c5bd891d004a237435586bb19ba24445eb85cd0fea243203fcb7b0e86247203ec9070ed2247c03e890116ee240c483802511ba0c8472682ad1d762b2c033886110f6091403f407d920e1dc448387691206009446e802b0a72022c0548907004a2374481802b0a0a156c48f838b10262214525888310661c5448488a1121a3c44269890f039631040e886070c0a04dc03e43ef893a0fbc3a2412b8bf617dc2e5859481bb04ac06e815c80f3113c03c463389e61eca262ca0b098918be5408ad7005114be18384d682db14bc7508467096a13cc04a8d470bf505361ef816c826b04d40a646158d3e1e22308c8fb004a27e2030c4a7094201846fc460b91da00944e646098eae1d6c36b8a7d018a0b2a15dc2bb052d02ae2b38505015517ce07589c88083026c0c48a55008237e22dfc0190b7d0e4607b80ed01ea03941c880070fe1048e38c8387024517b603288e713fa06ea2f1c65f0ae5178628480e50a49177e1f089748bbb25744b3802511c5170e19183e106950bee17d89f48b3b22fc29a836786ce16741a845bf802e003c2d4c21110f9167612c89e885df0bbc17482d285f70bec4ce42b5888a1c6a115c22b011101a65a7806882830ad40a0400d856a0032078c2b501e1166e73d80688b0329cc0344089811201a22b9cac500d115ae55880688abf26dc03445578e7e01a22a5cc8100d1108621080688a83236c034453b938e01a2178c2b505e114b615a862e801300240344427884e01a218cc31900d1127e24f806886cf0d9c034452b9fee01a227bc4f700d1148673180688a2f28bc034450b8d2601a2280c5e300d113f6290806889db2be403444e59d3a01a2176c2b505d9138e584806889b319ac03444d1856a2c9a265c2b51639131e15a8ea4898b22a403442a7854e01a2261ce5700d11306648806886030c0403444b7856a2f8a259cc2900d112c658d80688103020403442ff85fe01a2046c2b5011912be15a86c4810f021c03443f387e601a216bc2d700d1097e15a825e85ab0b5403442d985b201a21fcc2b507f112ae3568068894b1afc034449d8d7a01a21f0c3e100d1093e12780688487090c034425984b201a2182c30500d10c1e1838068849b093403443e787ce01a21f6c3ed00d10fee15a83fa87ef0ad41fb449b882627521b6c5050ab61c641c3836d0c861fbc441863f0e51122e0768816890328dc4f3447d8e1a2822238c58b12d911ae5678530855b0c84707426d8c2a09b4156822c854b0a9403444698cee22ea169c2d300d11196015895c85530aa40344337866e2682231c8dd0262245222ac1150339102e1ff840a8887241c21ac4f5132110ce27c858f022a262c2f88acd04061782218c5cd050110b6037894e88571154582442989d22d2a1f7c3ef00d1108e473877107310fa62e585f4873300c447e876911cd088e5258c7a80631d1c3a186bb0d56)) (q (ReplayFast.packedGroup 6 0xa34495846f077a00b436487510ea6281c5af850d1351081e1178d07023a222425c41a384ee2a4a0b6c36f148e00c41cc81a30a22162c22a843302d9068e1cc836f0e861a5466580071fc20fbc025803100f2291c2cc83470ed201bc4c688b1040e26640d1822f04663dac4cd89910cca0a5c2d682990522018c13842978ab617fc58589ef18060c141ad8390840f172c28a858518c6169c2fa81d5032d068e1b787470fd20eec3a186951996001c1f7804b0b3226640d189910152022c10341a39162263433281a2840f16b427c80a900da1bcc32882968347141422285710c52216c42c87d90f162b247c7852301ea03940d182c701830a7c15087de80970dbc02587430dd617dc2e78a9a80971d1c0608a8d006201e41b78a47040e332c3a180070dd60b941cc820d03aa075c0ed85a70be230cc38785030a2a15541a3806f0ed203b43f48999084217fc025837512b9012e03c872d070e102c02542e586062b2a103ca8d006201e4523843b1596081c17f82e505d60b9c556844f0b16118e1a38769128a03e44cb444f87760dbc018807908c60ee42d1844e88c7291c386874306521a5437483470ed211dc4a2801112b910ee21d8a9b03b6113e2f8843d8dd61d0a21dc3bb06de17bc21d8a9b151a07540eb85a70e1e0dd221dc5ef0aaa00c403c839906de291c0f48769133a25144ae83071536035c0ea8201132230cc00385831bae0c244cc443581460832218c40b062e048a215c40b062e0e1c686442180f21c4c0f48a8d13aa25741e3c13108160c5c1c38a98875313cc26d88c685df15c45258ad705dd0e9e458898d0bfe197c5778621074b08ec4ab436f806201e441d879f10150d76565858515650d1e3b4899c867f08e4636830f01e60cfc3ee836e866f03dc1c08a53146e2ef217dc9e701e62c8a041c2390e2e15a41c690111b6a232400640318e8600c441d86bb01060bec65940838d7600c441d808307160e141d082fb0032003c00b887a8107020c38a83a5066e197c24e86bb0d6a1a54018883b06ba08e4394888515ae0e9c1d48019001e005c75a834717ae22021d4c5cd033210b45eb8790874f20ec2188019001e005c2df843b01510e9635d803110760e9414085d10b9a006400780171d9210f42ad892f11450e9635d883b074a17442e68ec90aca3ad21d2c0310c950d760418695066e08a632f8228866f1aec35a803110763bdc17dc5cd0bea024c53342298e2a3652041c6bb107602dc2e68019001e005c21f843b146100c641d80310ba2173452387430d7612746728019001e005c76485bf087e10ec2c7858b1d6a29c40418a308063137401840d98bfe19842228cc481070f1c77b403180621d6a02ac3e50ce2065a018c0b70e66108404e80d90bee07a41058a8d018a00c44cb8407066e08a40414031800e00c405b8a47133a197c2ff8715131a029c1fe85550a3a03b417d84130bba0e1c3948883111e29a4535878f02ba058c09883a513321b1c2c1864713220d7402a894685f7147405b8a470136290c3a18ce505f6160c28a8051074e169a17dc09d011601042ca40d98842036401282fb0731036621080d905f7082c2fb40d98e86108404e80b710761a5435a86bb093a16fc06c80c5000e0f4c0418413045201bc4a7896700220bea114c747075230ca041ca4303fa1d1c041851104522ab2210ca670bed10463058990878f111400041fd83fa265a0d5c3bb131a22c43f481ab13390e961d2875685870b0c4cc43a58b9a175450f883b1d921aec20843938ede23ea197c0f30aba141436e8c1a85a70b4c198832f07262cd443f4393865e0cc4169876f10ed0b4e59a810b07260e941e382d3076e01e21e3c3a50726042c3b4807905a70b4c3ad43bf8cea18da1d5c76900f10e961c9810b06620ca4031817902de151c6b642d394fa0e941d58e18849f0c0412782d287272cd4102820703fe1db44d0876b06d70dac03c437980ca33621a0c24f0a41046e08d8006839f11bc0e743058ab61c5c394888515ae292c222885d0cf60de41df862485eb1284253842b1bb50bbe1a0885c85bb036c0868f870b6a001a0e5c5ff0cbe01e46d381cb104d0b3627c8654856f1b4403c42ad8e06186c29342a98472185207cc23900f21da407c80f707b20aa415685550ada156c27c899908ca19e4036807b061e12a432f85ff088216c215aca3716310ab63b480f707b20aa4032806d055a2c643f18a350f162214394865f0ece01ec2c78a2b16f22662156c19f0a3a0cd41c0895d08ca14e43b3806d0b1e02a40458277162e20bc4b58c58855308e44c886650ae2035c4ae84650a720ad423a828c81f301e43b4800701f215b42b8843481f301e43b380f880f7161c03686790db211cc03d8969147d03e60038769050608e40328153040e13d44c88665088a03e4394838112ba119429c850508ea0a3431282b510a2036c4b2897507d63cfc672874a851b17f42ff8a4481f3111433288b1131a08e4442888d14962b5c4078d010bca0a345e786250d2a03e42fe86030e961ddc1dd879501ae1c8c4ae846d14890a0e3b483b684d703dc58c4249840e001a113c3c9007e3a8a087c10f000d05ce13288fe807f0a9c1f382a915e227a408c80870a7614dc062803f05dd03c61138742801b0f3400640d78cca1ef2006c3d9001a001a063cacb02f2) (ReplayFast.packedGroup 6 0x197c16641d58aaa15ec2b480b303871dbc50185d10501069e3b78a1080130a9c0048107023212e2043ce43079e001c1e883cd07760f2415381a716e60b4c0e184ed054e062c0c3887f014a021c152824e83870a9c5b984b2834f0f341e7800707920a9c1e883bb0c2206b4115887f010e14ec0e181d5049e0a9c0d6822b10fe0ebc1d681a685170a9c30881ad045621fc04381c30a7607541a080a484570cc411541ad8232041c43f41a789ee152c8054075834e06b403a818084f313cc560426b88260bc212fc0ed03ea06b2023ca6f1f52380c19d4045808a011c28d88aa840f0ffc1b041fd87160e820f0c4bf05ad077e7018a5a839302b427541c787ce001a05bc6cd09f2277c05b41c587c6001a0dcc667078611d20d8c76f13f206be3b88030834b06542c4845709f219cc79a8b8b06d2120c3858b9e807f0a9c1f3803f1a6616a429d85ef0eb5068e2e8807883331e04477877905420c7c664418f8a6234f41b3417b8a2218020b6c1c5000d059632782f308f103e608a858b152d03c601889d6816728ec2bc80308157223c3178884814f0e3419e808381b60672037c611134101862ea841b0eb901562e58a94809712045d240378cca18b2018c03100f21da41b780610e8e0eec3a1849d0a2200dc5238055009626744a2895d04720e04187833b0fc229840788665132213e42c481af0be22b342e780d315b90186523803100f201541a38769128a265c0c78037006201e452380550ed225744cb894511620d1c025839900c2266409880ab13221d0c33c849d04720cfc6b189ae80c30154018807906de00dc3b4894512ba0c3c1c089970b9614540b685a71caa13940bd89750e5a0f1466d840b193900de01880790ed2101c037899902ca265c02a8945006201e41b78a47068e018402580f9073216543a184f90d2a020c32e81af0cbe1bcc13b80a70b9e17bc05284f113c6072405980370c2637643e640a7806201e41b78a4702ca0d1c02a8945132e03e41cc806f13321d0c34a80830cbe012c030859509f206bc32e847b01e627f411c8505116226342aa8713138a07a414b80c5000e0f641358bef0fb61f8c540805310661ee43c580dd158e0ab4220844b12ca128c4ba846d0652357c3f3874f03b21f140528313014e071a0b2c06100de291c02a87430b16162434a849d073205944ce8945133206944c8416580620eaa030c06f06de291c018807900aa012c389816502a6018428887430e8e06645c78acd1d421a5424e84f9131611042f881b90b9e2784106825f01761da40a9899d128a26644fe82390ad2020c068865d04ee0a4a030c40702ca054c0378055006201e41b78a470e861a540d184f90be217ec2e085cf0362001c1068ae70d2a068c1a381530e261da42ba8945133227f413580830fb619744198da300c106c60188079148e0d1c0b2806f00aa012c0d184f90bf603143b48999035e020c4a241af8cba197c3d041a3868e068c4a789f1139a0696332808283470d1c0a987130ed225140d2899082cb0154018836f148e0e640d785a102ca139469381b082cb0dbc0d785a1073201540188a47034613e42fd8acb0e8612740d88a790c822b34750840f02ca09e425c41b188c601e20d1c079148e068a0d7c39900aa00c403c836f148e17c427c81a383320d1c3b48945132e063e07c840680df0dbc2e5851500de0e640a285850a9901be1b785cb0a2a169c02a803100f21c4c523815302da13940c781a30afa160c037834703fa0eec268874b128a264434a81a593fa07820d1c36f0b9614542d385f503621d1a037c58300f20d1c0a9806f13fa2b9c3b481a5132105b60a9836f0b9614542d380550062291c3a187470d2a12741dd8aad0326068c2c1816c834717d4049820c82db01e42aa834700de08e4500842480df06bc4a24055806201e41b78a47097a332c7f0816d0346172c28a85a700aa0c842d2806f040e07540a581df07d20dec2c1805106e1081e1908fe1032e00540a4809f13ed01be2a98e2d0296065a02ac5cb0a2a169c0a98ccb000e1c4c25a805507d215542be8583068e01bc2ee876901da0e1c103405582a6001c3a3871303aa0154106834700de177404987690aea03b41c38583040f19ec4c841a382da054c66580070e8e00c403c8713034601bc3b4857501da1fa44cc82070b8227140f4828b078e1772145c32106de05b40a982070b82068c4e28297148e00c403c806f0ed22664665800701da0d1c3a18695009627dc32f85ff18060a2a103c1a306de291c018807900de1da44cc87470fd205b4665800701da0d1c0a9804b085625741908207138a0a5c4fb8d4f05170a2c4c842978802378c28c85a6851713e4190867913ee286c47c8434840f00c41b78a4700f20d1c3b485cf1fc2012c103865d0cbe19944a68991083e09c627c86f2840f00c41b78a4700f21d0c34a816d03460d1c03787691332168419085cf1996001c076857500961c4c25e8207106a357c5b2846d024e0a344fb8c03132213e433c88f90de618f4755420794962b5c6d38623051626420d1c16d02a60dbc3a387430d2a332c00383ef0062291c25a85110ce2068c27c898b0b1217c456685cf069219ba0d1c079068e01e43b4807908ea054c4d3851107761c4c4c687e913322644332843112ba0c84103862310a21fcc4198a6b0346)))) (q (q (q (ReplayFast.packedGroup 6 0x117c13781131bee034c5758167090d0ebe3b38031076d0eb64cc856902621c644c884750376220c53487d706be11bc13083ab850a194a1d0c50f0afa068c2a6439f8b0e022a1c8c761050a13bc41c438b8aaa156c2fa81a31331046608788d0820f041c08c8876871309f41694383821e14da0eec1dd05bd0dfe60b899886f71b1c16640b18a0a02c21b8c5c105bd0dbe08b810510ed0db62398de908da11cc5b5899886cf17040d18f8b1331042e08580ff10ed0d262fa8093068f08040524341841217da19fc3fd05420a9c0ec895d12ea006c18b872b0b060db44cc433b8cf213e40528a9b067601ac13c83d686772a6c33c827914a90cc654d8d96863f12ac2c0431d8b5a0ed218cc28905a50c4e36382850bfe093a184c28901490c1627c898b0cf217c40ed80611536305422842fd87b615542c4858b13221c9447342fb850a1bb20cfc19f1559083e0cf83f8841b067c10741bd833e0832090c19f024104960cf8124811b067c046419b833e066a0cbc19f032d001e0de8006837f06fc00342f187da001a175c3f3000d080610080068413082400341ff83fe001a040c081000d042e0858006823304640034117822e001a102c205000d0b9e1f5800685cb0fc400340ff81fe001a083c107000d04160828006821b04340034187830e001a0c6c18d000d062e0c5800680f31d5c03c42df8eb601e2169c75900f10b363ae80788563175403c42ad882a01e2153c41700f10a8e20c80788543106c03c42978bae01e2145c5db00f10a2636b8078850f1b3c03c4285870601e213ec41300f100162bf8a868007000c002426b80ca0bea020c30b0081098e38e839e83ef1c740fb401f8e3a007a12fc3df0921094e2b88a38824715a409141cf8e3a073a113c4c7044d010e17e8042849f1c7432d422b8b5a0a1a10cc57b1401081e4d88ea283db0dfc51e41df8b6a097a0eac317040d04d639081348387163c13141b98cea07b20d9c38d043106b62ac8b0a834f1c545054189871a19a20b9c32b0f39020e0fe808280e30c2c03841718cea0ac2067c255019d04ce390813282af163c27d404d809a05c20aac6750365052e2d688d8825f0c1c18c40ef8616062206fc9e915510366339845281a304747fd40c586422752044c38f011102ce2bd80b2818706c44cb40b780622682053c67707e902261c3895c810725141c08464805326844cc899d132214147db855b088a11bc06c8485101a1ce46b84023818a001a004c02503620e2403280090ede06bc0118771034a275c014825314061da403c81b91416220c44788331502020c29a870b0a0614445038e590b8218e4304822f17422622041c029004606bc3b780250362002404380db035a2fe4307822f077d00a62208025036200243b881a5005206e41d54029835e1dbc01281b100121dc40d289d7004600a41c4808700ca282c331888f111a2a044078083140611bc04484888107143c2be808315e2294c1578970811306bc3b78025036200243b881a513ae015c053838900ca282c4478a810112021c06f8801110629ac33189c111aa02dc0ab8155025e2fe419e81df04621c1421782e311fd02de0538389035e1dbc01281b100121dc40d289d700ca282c4478a810112220c4198a690cc6270446a8029010e073c6ab854305c21c1c1518bf5080a05ca053c7710712021c03280090ede06bc0a5888f1502037c4418a6b0046270446a8025036218640d289d7016e26241888ba1181e029c1178a03018603bc14240b7804a06c40a983e7016e082414540238ede06bc4e088d50052002430c8389010e019400380eb03e603440a5888f15021e3c06f8bf9067a058c0118754829700940d88771034a13144eb40d18ede06bc3b48079001200940d8838900ca1dc40d289d701a228d44428a0b037103463b781af000e1da419a83fb00f20e246058a13131209ac4b840b7854e0f9c0d6853b0456226a044c08701de08dc5fc40618b9a01e2014c009004a06c42bd8579034a02ca004c76f0ee200c400485550af615a44eb81c30755002603e877100620184003802503621dbc1c48065001228d444281bb0e521da44eb865d00f213e44c58b5b0189002603e877100621dbc1c48065001206ec394876913ae197432f80b700f100260438009071201f452c870510e6036c3b88031004a06c411c876f00ca221456b8029140615f429b84410c4a0344332831d13ad00a64428ad7010e00241c4807d14b21c143b880310ede087c4c4837d12e2235411c802500ca1da403c84130d9a388c32f86c70cb600a201fc14b0ba61532004c07d0ee21dbc1d5840700c2001c01281b102a6069c4c483e7054e00240d6808910fe14ec0628415007d069e3b783ab080e0184003802503620e2404380650622069c4eb848d037608f411a888f1502037c0ea86d1098615aa0eac8d513821ddc3e7806513ae06ec44185ff00a22b9450182df0511069e2c484f90502262c2ea85cd018a0c042618c8680fb1dbc3b88031142101860d781a703e603ac01281b10712021c032876f0ee21da403c803103aa21cc51a88850376275c2c481c30ad20c24394824f12e201f40308a9a83ab1dc4018876900f21dbc0f980eb0712021c03281d5060e093c441888f14d62a043c78a5300b205744b881271c463b64363807d04f9093e0dd872913ae) (ReplayFast.packedGroup 6 0x1941878bf5082604c401ac3fd04c20b34423865280530334013c3e9018602040138183049a2adc01483c7064200d44c884f9030a0ac4150814f06e900d62b985ff0bc60c8406188e70aea03b412685bd08f611140e580510a52266441681a30732170c6838a611c5a0484310802f006a1a542438bb305ad00a655b83e9018602040138183049a16f4399899b132219942228571030e170c6a6897507761cac70d869501c217fc02881b708de14e428280290a46139c41388bd0de106de0c3899908ca068c2c283170366036c294878b1ec21c220d9c35d05120f6a0c3c7170e3211920c1c945079a080c07b8539156e060c4c884750396023e13b83aa804f023c4a280c3010216f41f48ab7004e264433c84f90a5e138c37984ab094a239c1428cb301da197c0308adf0be2160c4cc40278b7a19942228571004e239c0768ab907cd009e33285bd0ae211141f1898d1162054c23287190e52220c4428a6914962b5c01385230a520ccc2f086970d3a1c1c07a851f0482205410a82aa811f030c04085bd07d20f7407b8ab7011e26440c1c4f90cf214bc37984ab094a0a241428cb30cbe01840d981c311cd023e03286650ae220a2040c081049a0bc41a98ad106dd020604080c307d225141e6820313fa14e4282855b0492110c2a88665088a11d4146808f0d2a1cd439c8523104e285c070c2850a81023e222850500ca300c6a5862106721cdc727408187d22adc047834101860934178834711ce15d44c688b10cca11141c583e71106221453487f31496009c67a86950d2e1a743bf82d505b21f0414d8081030e25d439580e10a2e2572070c5750e320c5c4f583a31ef2060c07081b6830f0c8c0c343e793ce069c38c857312b90e2e061824d05e20d1c473898d11621cec3328575004e22144f3873d07cd009e222866514962b5c4598cf50b72009a1a3c10d06a5023e55b80c3128a023c47381890683264433c84f90a5e1bcc25584a5051232cc0308341068e17da047c0650e66263445882490886081c1c58665088a1ca4698888f110a2a045258ad719ea36bc0478445149633d456b80270b723632218c249021a24da18fc2a30542029427f831f00c201e2216c589159a114429b442b8d0a1b2a212c03105120c4c565898b13ad10661c4840f13e636aa207c03107b6280c2b289d709f2028c1eac5810793130c03085f086d70a8405242ed871209f417683b882d70a241b540138d3e11140098e24816b0c840e58bdd1c5102564c584f903b606f403080b5063e0a1c1df8451094a1352049c1a30742143c2be809507320efc0b585f5012606f21ccc28707b50c7e18f83d5077d028e051841887070e6447d4379822e16a21b5c2a305990cd62fd85f509fe0ac41b542d1931613e42c48201041217c4052806105120c7c2c084a51965086619a88e7132202cc2f682190452220c1e4828514d20b4c1c483db07fa2574168840e85d70bac3a342a585ca1d1a066c58b0706043c124898b118e17d42008f4f08ce0ac403081c7019a001a11fc887028a0de2013c571088a199473486290c4233ec013860312961dd43e5823e830f0bc4152818701490bde17b82a701490c66156831888430ac42fb441f8a5e01b420dc3051455106615881c2828b05141d041cf865209f41fa8373024e09840e7416982d214ca200c58b021e100220bc2650f49012e032804a854b0c8c152416d8236063c2ce858902d9056e029815a882b046c73941598afa068c04a815888270e1c38c856902621ca44e5836486f70ff42a28d570b820dea04fc71105a60a1c04f43ff87fa0b7a1fac27d06e90f862d682fa87970a8c1b942ed85da0dca1d9c3fd0795061e1538186854b0ab41524187838e061c1d943af8ed20eba101c08313f903e608880f91341044638b8719005625c207cc7690ee203e2080c58505623d5207cc1011f2204544fc811101b603e454d83030562080c0e189d707c2284442b895287c315c42228665036e17d42828585140503e60808f91022a27e408680db138223544cd80f913ae28442b882e9088a19942d787870e5206dc442850914960e9412943cb87c20fd21dec1a307360b3423686c7077a0a120c0c7df03021cc41e5429d83460b7a0d7c785131101f614e83230ede01f40d7898880fb00940618153053a0c9419385a9012222fc22c8e6f0e1e3a84190830d035e0094061876f0ee201f42be897113ae280c1ff866502450a760d780090539103e4cc800912a101fe03f898907fe2682205c3b507b611d21d8c28505a50a9615283b0880305b41c142e785ce1d1a1fdc70f0a261fb21fac3f50b350fe61928f2a831f046c178818e87eb1304048416d9e9e05b21f9cad101210fc61228e5087db07141a841bf831606fa174c6650ae20bbc55a41b1804a06c2037c0c3059a13e4018865d0de60ba40e1806f0ede239c19f833087d70a8c16943e980fa26721f3c6f70df2019421684451a950f8e38b8505155e1ca21edc1a300f10f5e4cc839b83460e6a14cc317024503e633a829913363dac03180f910ae2cf21e8c255095e09321e7ccbb13410f360fe8c24878f0224473838511c5079615b81e4878b3d944d043c38b5a09dc14843bf8b7e32ca0f2c369076906462478493171d05ae0f2816a802f005c0c88c8e876f193c3288c2b0149059e5108b9c8227)) (q (ReplayFast.packedGroup 6 0x55a013c28505b5009600980c3004a00a41f48013004e1dbc2c281a300b20f6c06f8289050a0294028810081bf082c50e4027804e0196061802500531dbc1c14027818600a4015876f00b2275c01381fd049a15cc0e580db1a0d009e332855b0e2e009a014cc710ede0f3c501855b00520166183858f09f20f2426b402993ae1994013c7290ab60c4c1318541056e130a009c0310026016401480930026016406f802911ce009c4cc856902422514190834d00ca083a090c02700b226841ef83e90d3e004c06f802911ce08e417e89fd0e4a404411489910cba048436a84f905f60c0c1d484ae8027016406f8029004e0fa406180b711ce15d41548945064205340d181231536048400989910b0606147be8f1c829b239c2ba82a9128a0c844cc814d0e5625d4032c2ed1bc60fd202cc03100b2037c01488e7004e0fa44d0869f00ca0e344a2811b02760c8429a8d07033a14c40408441045e26642c4802313223d3c33280070c52378c42889171f960dda032c05901be01940d1857d02d60d22032c3e9004e268434f805901be00a447389990ad201944a2811b01a204ec04285310a6a08bc2c48467045213cc26783e080cb268434f8239043208a40b640598062037c01488e700b20e344a2832100ca068c040802302460b2c052412385422fda032c02911ce01641c6894501860fa401389a10d3e037c4cc814f09f2048c54d8331030a135c1438289050a0cec1e840599342037c01488e7004e0fa402c81a300ca05a44c840658346030c458806503121c544a28277122e031414286530a920a8c1a440598186037c014802713321c5c02c84f902462a6c19884d7050e0a24142833b095d048e10082b11389037e06f815100520f1c4ae88e707d2024c091858909f2262c2f882b1037a01ac20d80ee81bf00c40a88029078e2574473802707d205d44a2811b033a048c2c4898b159a14c429b8d3d040208242898aab08b21144052826d01bd048e4cc81310ad21c644c8847503760c4c4418a691066048c16683fd0fae0d7c23782610ca5048e2e082b100c2151454d846f024505d64d0869f04721fec10c816d850a262c27c8201066105460188150828f08e40a3415187d2009c01488e7078e257438c80c302a226442ba89a10d3e05b40768741106a22144f3867909f2197c1c8836d050a14b4512822b0946133c659416d87d2009c01488e7078e257438c80c302a226440b6899909f205d44e2820104120c2419841758e3217041588891153620cc090853e82db068c0b4c5830501054645880b700cb06ec4428ad71496111433285750d3e33d464f82531166188411d8174805300a42c5806502260382032c029004e0fa4032806d0b1605a44a2811502a105a64ae803113421fec0acc4f9050a055e051833080cb2574014802707d2264433280650aca05646788157128905664c8858b07d2092408784011a7a0eec7a280d712890196032899882af11c4014406582b200a605b83e9004e1a7c06180290056156c032814f8ab6141429c83e9132211d43328445051a352c31088510e6e285c04740298e6600a4013895d070225140a7815709f202a404580a3076e0cc20abc4310346055c0b4820f1a9905a60d183db05ee0b7a0a7c0c3004e0fa44c886650ae2053c009c5bd07be097c37f8012829f030c4c8802912ba0e044a283e9004e1a7c04a899908ea053c2d6828508f209d46a6807905a60714158841c829f06b41ad89ee824716b41428a25099a32ca04ac249034616142fa4029816e030c014802b0ab6061c01383e900b201962c7806d00ca0aa44a28f4301463c740c2406588f6110a02cc55b0a720fa4458899108ea199439481f7062600d613b86528053257406180b7030e009c4c688b107d21ccc01485bd05d226442c7806d0cf213e40518a2b06622a6c13c8287095e135a014c44307d21a7c0c388b10cca11142b88c9f0e5208bc11d8883110a22345348a4b15ae22cc407825319ea2f5c31085b90b5a17f421b89bb04c20c52013c0b7004e00a4126803508e20f1c0688d0702760214084839b0afa00fc30b887706020b241f88499084d00d602c8029049a009c1f4806511ce2adc0498121010a257401a89910b1213e404a85f0810b03446838d35021221da01ac47b08ea266418987170ad21ca4441883314d204c4042831717ea00d4209408588f609344ba85df0abe127c43b84c107fa0eb2032c58b022a34f41a740598052093401383e9031e046c178858b0afa1624683835102da239c4cc899112ba0c342f7866507fe048a014c02707d225140328029010a239c4fe8ab7012604844cc85690e52223c540805903da25741c4827d06320b7c1438313050a0ac40308cb306762642042c945004e162c0a783cd0226031c04e82ff04e60a8c1b9808502d237da0a7c0270b16053c20f8990829f0fa4458894500522adc09080270b1611ec0ac899908ea0c4c0a7895d02260fac063414f80ca1594394888515ae223c54083dd061e372411a823d1132036c0a786970e6a18740e087a8829f0c4c29b8b2f088218842ff831c8243197432f8665050a09c44c84029928a009c01483cd13fa044c2c580e1818e34f4040c273079500a6013894500ca0fa401488e705a2264405986650376220c534883302b2266423a83130102257418f82d28103) (ReplayFast.packedGroup 6 0xa7c132821a811f141418b83e90cbe17fc4c688b11e1a0b741098827105a20cc43c8a6102662bbc2258136804b14142da865f0bfe01b433c8d4b08820094047822f087a266a047c1e916de214442c85e910661e2c67082dd18ad021e036858702f205dc786814315c100fe0368115023e16345668dbd19ca00fa03fc00100b2001c6a687e9030e01b44c688b1001a01941f4851d00fe257423280418642021c29c8e4d0102022c3d38041027a2b64430407f8cbe1ca44428a4b0b6a178433c831700fe2c3c0474093882e1f7a047c65f0e522234426888515ae220c5358a690bfe01b40a98b6f0c4208bc119823b08820a543bb802504c21ec4273864906ca04e429e85ea80ff0c5c32f8729110a292c2da85e115ae220c534806d0cf207e45878b6f045e08cc11d82950ef209842048360800f01b42aa856d0ac2030c4cc8115153e143c6de8007027e2e245708438802301640008ee9001a01940088285076201c403c81e7014a0ab403f401180b22514036800d00ca004410183cd0a72022c04b82d30512050404d8a7b065201fe0cf874680230fa4000806500b2251400683d9161e197c11c801120221584232407b864216ec4ea808105421a3a035c3c7064202040354075871e108a02fc245068a027a021c1e303b205ba01fc0ef04190096254839f094500360218059001a0a944a2400d8002003402c804300ca0fa4473838d047215e401280c305ce1d0c4ba869519ca12ec1148511132216b414283b100e2328c19880a503220592012c8e7071a08e42bc88b101ce2644012895d007e0a141d8807107d60daa01fc38d0cbe08a434a826a804b239c1c682391162039c4c880f30af2051c03f856f050a00944cc80790db200fa006c04300b200341728d4c801b000402c804300be04644cc8561128a019428e800d021e0fa411c818702a60b9c3a1897519ca1aec3558311173a2b34220807508ce264423a801d0cca035c0b3895d10a2216414689871066203c2d8846f01961c8c07d87ad0f29017e06183e900ca01644a282390086000403d895d08ca14e402f899108ea1644714808e80bf0164032806d010e042c049808b012e0b4c144805f039a050204bc06505420a8c0a0409387620a8446b408784de0cac7138ae080f715b411c818711620e0407389910cf201fc14283b100f601c403c89990b82079c05282ad02ca1ffc4ba407f870208e432f82291b921a5452f4075821e1634566845080d716ec062806b06d50196203804280bf08140ff80a48087010c02cc7710001010e7748000807f0a5c1df40338f8601d2012c28509de3aca00dc10506f1004e3558ce501422a12003c5550ac20dfa000c031004a004c02c800900fa00cc080895912e2034409d808701020004003820f04fa0fd438880c510321a4421f80d50771001e03e80810276054c12680351a0e068c1d0857d007e3e940488427017e02ec00d4001810e04ec06883e902360bc403281c50046067429a8589140611047a7846713ae000400384b51762245a01ac0bd1a0d00ce0098059071e054c1f480250e320404019803507a607cc0498a030ad204c402185890cf213e404b865f01161ca4253888f00a6361a021ca03071e1c6403e89d708ea06ec189888f1002010c21783fd05a5010e17c804300bd00d6012801300b200240808959023600d44eb8589085a19e427c8537050e0c14376403587d2004c012805902a60e3c080800912b2046c0ce87190376220c534807f038a1052019c01300b2040401283e90066162427c83c90a5d00ce0a9807d0012256401981f30e320e3c4eb81bb110629a40498a03006a01fa04bc4f9050a0cc415885f080b3004c02c8392810f0fcc41f4065823614c202cc02500260fa405181fd047e01941ca8059012e1dbc4b8802b084a0e246d5821f146a221401b80cc80b3004c0518065072a021c012823f03fa162c1f48101138225c4015814501be0c1c02c842513ae11d420783890cca0a346d587290832220c447822f046a08f45358a810786303c15c824f01c61dea06fc58b021e0382051c47100490196009838506aa00941f4806504d20df418787db14d229ac3b781210146280c2b28425019b037c4eb40a38e320e8452883bc812f00942c5824913160cd41fb840080cb00942c5801307d204044ac806500b2025c1cd83db00a20a1204bc9d70cca23544e0830f010e0e1438c8355140611d42b283130e523724441888f046a08f453487f315020cf4071878310ea025c4c481af03aa09841d585ff04ce093c365842b1961025e16982ad054e029427f83d480cb0334012405f856e0a142d68a25099a171201ac5670262025c1d9859b08de036c3eb8fd480670bc408d852a804b00c40098065004a030c00983e90066068c2c28101006a0a044eb40358a7200ac1e78571024203e40d9403387d2004c0808a03022200d419080811596017c4eb858f00da00cc7a18dbf15c221fa02fc47b088a11d4000827712d611f452240359406017c0fe8239006a275c03680a90146022c46b403588f62bdc189847500690446501855b02220f3c09080f9029a275c2c7806d126e36f456584f905120cc20a6ca030ab611ec332844508ea1ca4000888515ae0c4c2d683b50bfa1c347a4412192e209a426580d70f7a275c32f815882031dbc00940df89f2))) (q (q (ReplayFast.packedGroup 6 0x39e1288000814f029c00040e5855e0002071c1710001033e067800081c305fc00040df8372000206bc195000103563538000809b013400040d382aa0002068c4ad0001033640380008197155c00040c592c20002060c4690001026604c8000817f3a4400040bd937e000205dc21d000102e62018000816b04bc00040b183de0002057c50b000102b60b980008157140400040a389fa0002050caf50001027e6238000813b2d54000409b967a000204bc45d0001024e729800081233a04000408f948e0002043c2170001020e306800080ff12c4000407b953a000203bc6a9000101ce357800080e318dc000406b848e0002032c2570001017e12e800080b7092c00040598ce6000202bc45b0001013e35b8000809718ac00040438c620002020c461000100fe31a8000806f18ec00040338c1e0002016c25b0001009e1e08000804b19d4000401f84aa0002009c259022e0d42008c03112b10036536818b0421001e12482068007024443b4001800e000c0008769016d001e3b0800080071d9c000c00100b2000c4c883e9001a01940038011128a004c77482850b5a0ec403c81e71536009c26684df017e02742dd8fe10839004e02c80010eda2684587805907d2019400680031322001c00086650aee1db44d088e7003e030c02881f50026165c1104013802225143a383e50e2a239c009885b15ae1e3c44281bb078e0c840918a9b004a341c78e81491c5a2a8c14b819a804b0c8406d80d30d8609bc575828f024e056a009c50f0e8e0f942ff866516de188411784410026257419081231a0e1b0c0848aeb032e1d0c6ad889519c9004e33285ff16de08cc28787e9005a1c544c68387062e1ca4441888f14d229ac3c7801301b6058c0ae805702520b8c4a3401f8bfe38c42228831105a1f0c53085e50c420afc15e81de8023239c4fe80eb056a17b2003c00100b2000c4c8857707d2199400680650eda268400383b10b5a0a1403c81e71536009c26684df00ce013c4ae8a4319e23f844a240078002016400189910aee0fa4332800d00ca001c061874700222c444cc8b0f022a2b3c3f483bb030e15dc332898d1162004c4288ad714d622145f9803704c2007c4ae8d0712d63c7200fca6b17e620cc3f985ff08de10a418b801f06b60d5c2a185450dfe14342f3839d198a111c06040138bfe1884220853480230eec4a2819f047237244ae85f9065209f40ee82ec800f01640c3800313222634458800d00ca00041f4851d0b6a0ba40038d4d0022257423285390b2202d2008c7e9077626341f488b10b6a0bbc406885f088a17fc2bb8665062e00443508699035603d40728013074a0e9c3ef841710a1004e28383330e623d2a008c4450b6a17fc5eb8d4b10a2216c42c88550dfe141c28487f30fb21e2c5e880f5002603041d1839d002206840be82e304660b140e48198802701dc27484c880230b1c0d083a2800f251404180f703950016192843880070fa402c800d00ca000400388e7000600140358ee9050a19e41d8807100f20ff40f385c11536029419886ef05460ab4179816519ca25744ba88af03220c5c4cc8d0d0185001614288e70af2251411c838d07b226cc02983b100e201e40f3814b0149000e02c80011dd201641f48065001a22c423d800711ce00042bc8011128a000c0618747000a0c84012813b010a004c040805f01de0daa002c05907d2019400688b108f6001c47380010af200444a2800301861d1c3f483bb0e2a197c2ff81f512ba0f1c18b87291106223c3c780331332143c2bf82c104c200140698c08800b19e414a829100a62a6c0b0828b024e0012019c71507d215e432f8729110629a44f5888515ae223c3c78a6b062e17fc0fa898d116204c414c8563082603740b082e301d209944658c2700e602b40578805006616ac2db844d074d00ce446884d110a2b5c44787d90f8607d42bc88b107d206a42f5859f072e0e9c16286a11a89000e02c83e900ca0034458847b000e239c0008579002225140fa86790a3a16d407680030642020401289990b26022c7c382f51e6e20ac27380a5109617ac1508370804b0c84040867900b2048c54d8185014a0fc478e80ef0d1202e2001c8e701da16d438a865f03ea15e44c688b112ba0f1c245872915aa220c4478885111a222c224844b14d61e3c525884d02c604b42f08525199a1c1c0128777102a08cc1328002804b1e54420805b0b9202bc2f540118e2a197c11c838d07b21ca402580aa800f19e402c800100da0044003828500f6052c5078f0d1dd22aec1d880430839001e02c80011dd20164008806d001a000401f8007008200aa003c01107d20004032800d00b222c44c681871a9a0eec3f48007007e030c4ae802500fe26645878505062e16d432f85ff00da19e46a58449010e08bc119899b052a0c0c13f8325069e036c16e88271062074401940878bfe197c6a5844b08920c5c5b7885110b2074443c878b0e621784049407f80da19e4043807f03b2076c16f407f9536083404e82ba804b01646a687e912ba0c5c061807f001a00042da800707d2197c0c3806d131a22c403281e9010e266401286a10d3217a404782330476187c4e880b1106a209c0998ce10fe60d640c0408f8a0a0c5c2da83e90cbe17fc4c688b1011e05bc0938b65106a204452587a913a21784398844b0fbe) (ReplayFast.packedGroup 6 0x943b484c70e2a0084013876f01e227044b8887f0cc615c45de8337061e00740328dc91106223c446823110662a0440780471f52210c61387930052280c2378009020a11042cc80bd006d00a604a8002804f01340088045116e29a46c740218006163c03680211521003e0098269098e268400688930eda004c012800f000221dc03587610136008e001804d09f2163c05485f10346022a007c003009a00444ae830f1162263438a80650ec2027c01089910ae22ef419b8883111e09244198a8106ce011c2fb85f5108613cc2c2800f1332166423781048043000c031858f00ae28aa009c0130006009418380ab01c601a421c4013811e00340138025060e02ac777801300370c6c05a4013800601340738063007207841494011818600360068003022a045c094400d811e09a4001804d022e03ec0288011021e0034799810301b607f428e8013161a03c4071897114a61da451a839b110a233c50140118006045c2c5801100d601944f4853080271dbc006c0e1000601340608051001a251408b89a10026036c08781131126257444c8761146a0e6c44288cf1331004e4a280130023009400840138006045c2c589a100ca004c4ae8df7018e1d840404013809a000c08b858b045e089c4d080c100a200343318dc90ec215941eb40118006045c0bd858b01ea035404b86a4800b013400180d101be007c012800101de0014038400d800601340608990801300242448723046e00841a1400982a6000e004800300ea1dbc1e240098012004400140098006006c014801b000601f401180090aaa02cc2b480d7001a280c3cf874300e60efa006c3af0a1e0e6c080808306d100260268003001a008c03e801b00120ebc00f801300a20e6c01a804d03e603c409080310cc6069c23788d5138225c4441888f02621fac3eb878f02c20574024826504ce101406e802112c50036026800300fa006c004811b01620034019819d0046275c5018663017626244b881af053100460d8877100510026001876f0036000c1c180090021008e3b7800280371dc400140138b120282001c8e7075e006c4fe8089004a251405d8321003e0d2c0098003008600c4011820f04fa0fd4176829d1bc5008e03f80ab016a00bc18d4003817604ec07280028027007c190834b01a602ec01680128037013438a88e7116226341d780410096030c2ba8043016e006c07685bd004610440288663177a2b7c441888f110a0b0c535878f14961d040d181190a5206d429286a30d36140c38188150aa6049c0af815d08fe07ac322864905c21e8a011c04d09f20f7c47380c301da0ebc2ba87150046034c00f80d9077e018401f86950e8217dc3da888503d2279c0b1806f00a61b8c05c403f809a13e426b8a9b067e0b7a011c4f900b2030c2de88e7128a008c37a80e90d2a01dc1df832f00aa0b0a011c04d128a13e41d788e7018615d454d82b1067e17c42fb858303d2075c16185f312f625741868374803701341d780430096030c020802500be034c02d841100a22ef4441883306ce006c02783bf00f20ebc14486e1004604aa00dc04d01862ef44418a69003e1c541d7803f013a17f4385870d05be006c03c83fd01760d44363895d059e093c18b836315e60b0a02fc04d075e00c406188e7128a131c079805b08222ef4441888f10662a041b38a5319b630d202dc3af09f2021c37a80e90de601dc1df828900c2015401189c48097013402088e7075e023c4d0804301f6014405989910736266402d895d00960f7c02f8945003e021202fc04d034e223c54080eb18160cf408f8974809701341d788e7008603ec059899100a20e6c4cc805b12ba069c446880f075e239c07d80b3004a017c0278077077e144405680e50e22041c025853480bf013407d899100a20e6c4cc846f0cc6017c220848509ce1bd4043c3031536008c210405f812609ec01b405b809a069c441883308de198c38a88b1024a048a021c08f1dd101060268041004e239c05580430882030c2ba80ed00b602dc29785bd0822088c294405b81da009c3b68ac3134220c41f780fd1502251460589748087013418380e7004a009c1d780a3007e01444c885fd011e26843b6839b0dde04744cc404185d626843b68027075e009407380ab060e010429780af017e342c377808705ae0a240e382b28083009c1d7802501ce02ac05180af017e00fc0208097020e1c2c0008109031a01842d3403385ca046c1a8874907f6010c29a402d80360714019826f07e212dc1164013805a0bc4009400d80fa04b40e2809900b6017c104800c825b046c1f641298b1611aa092c04d1066198c38a846f053204c41bd412382621fac3eb85450092099c0e9840c81330c8c08d809907f20fec1a88aff0a6904160828d5e824300c4501411f8e0a0e2408ec6c7049d04660f88cec817f00cc121803e807700ec09240b18b12046c05f401381621c340198013087d04160fd8c40809b045c018804c8037006c1b740b1864e0414295404d822e0a0c0264099820a06fa026c099050a16b408c84f9016201340f2411981320a142054117811e3bba088c441006d021e0438d0b05b104264f48acd0972165c0c682970b4d000e08e81090005000642b800081b303640004101973e000207dc1a5000103e672c800081eb312400040ef94920002074c6330001)) (q (ReplayFast.packedGroup 4 0x210400481050882166407c80368017001c3b8800f0016004a00ac0030b0a153a003c00313422514007800b004a3ba40038015027a0cb4009828301020dd456582a115360294074806709fe312c0b7808d01fd0056006804d0022000c0128945001e0054005889312ba1d8401189910cc615c419b8bbd1b9209240858883045e20cc04d80f506ce1c3403c85f7051213fc27980170149004e006801b0155003e047801d01b6003c0fe8771002609a43b480218006013400887150056008c2ad84d300ba1ca4441888f039e2a043b78c0f1311001e0018dd5000d003e0068003001e3ba44d0801d004a038c0858877007600f46b380c50ec200dc1398a9b0dd62b2c210401d811e004c00e804d0022000c3b8876903fa1c5401580e3004614142ad84d300ba1ca4487846f11061704419816b18822b2c093816f00c6295a00ec013003a000c01280e310ee018c062830315362b2c0e6401d800600344d08013004a00ac07185390ec621dc03180c515360c2c1508dbd14f6164438680cc8027004c4498269001e1dc4008804d0ed2131c012801d042601ac01180270ede27044b880f1061e198c2b88bbd066e3724441888f111a00a411b8a6910662a044078a03008e3ea4282846f026a1df44218c270b8e1e4c2cc800901f2044200ec04d0022) (ReplayFast.packedGroup 3 0x38003001a003c00080908007001c00f800d0026009400280f5001e000c000800b00e2002400880a70872089454d832515a20064107819307720a0c1534013800e003406580ab001e10e2001c10d000500460678002801f000c06f804c801b0344001400b801a026a004c07b0005001e0478003001e001c0fe8771001204f419682690ed20044001802101b603dc040837504920a84347816e8013001c3b881fd001e002c2658269009a00443b480c90e2a009401180510ede009c00a89c112e203c4501830f0cc615c45de846f174e220c447888d045e08c411b88331502203c61387770f26))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483064 : (runProg 6 (evenMask 217) (s2483064,get4 s2483064 0) p2483064).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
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
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h58 h60 h64 h84 h92 h96 h110 h120 h122 h123 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2483064 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z788,Z4142,Z788,Z788⟩,Z1555,(R u57 Z2493 57)⟩,⟨⟨Z287,Z3854,Z287,Z287⟩,(R u84 Z997 84),Z1828,(R u37 Z2712 37)⟩,⟨⟨Z469,Z3962,Z469,Z469⟩,(R u120 Z1212 120),Z2059,(R u57 Z2925 57)⟩,⟨⟨Z609,Z4057,Z609,Z609⟩,(R u60 Z1398 60),Z2253,Z3325⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z845 65),(R Z1604 u96 96),(R Z2562 u58 58)⟩,⟨⟨(R u71 Z328 71),Z3897,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1032,Z1865,Z2772⟩,⟨⟨Z488,Z3999,Z488,Z488⟩,(R u121 Z1265 121),Z2135,(R u57 Z3015 57)⟩,⟨⟨Z657,(R Z4077 u96 96),Z657,Z657⟩,Z1471,(R u101 Z2313 101),Z3382⟩⟩,⟨⟨⟨Z87,Z3752,Z87,Z87⟩,(R Z887 u20 20),Z1712,Z2604⟩,⟨⟨(R u71 Z368 71),Z3921,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1097,(R u37 Z1908 37),Z2797⟩,⟨⟨Z525,Z4017,Z525,Z525⟩,(R Z1313 u58 58),Z2193,(R Z3183 u58 58)⟩,⟨⟨(R Z702 u110 110),Z4099,(R Z702 u110 110),(R Z702 u110 110)⟩,Z1503,Z2382,Z3446⟩⟩,⟨⟨⟨Z180,Z3789,Z180,Z180⟩,Z917,Z1758,Z2650⟩,⟨⟨Z444,Z3942,Z444,Z444⟩,(R u7 Z1148 7),(R u101 (R u71 Z1997 71) 101),(R u120 Z2888 120)⟩,⟨⟨Z571,Z4038,Z571,Z571⟩,Z1363,(R u60 Z2229 60),(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨(R u71 Z746 71),Z4118,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1531,Z2434,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z799,Z4148,Z799,Z799⟩,Z1565,(R u57 Z2506 57)⟩,⟨⟨Z293,Z3861,Z293,Z293⟩,(R u84 Z1003 84),Z1842,(R u101 Z2732 101)⟩,⟨⟨Z476,Z3966,Z476,Z476⟩,(R u120 Z1224 120),(R u57 Z2074 57),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z629,Z4063,Z629,Z629⟩,Z1406,Z2260,Z3333⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u65 Z853 65),(R u64 Z1619 64),(R Z2567 u58 58)⟩,⟨⟨(R u7 Z335 7),Z3904,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1058,Z1870,(R u120 Z2780 120)⟩,⟨⟨Z496,Z4003,Z496,Z496⟩,(R u121 Z1274 121),(R Z2143 u58 58),(R u60 (R Z3076 u58 58) 60)⟩,⟨⟨Z676,Z4081,Z676,Z676⟩,Z1476,Z2330,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3757,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z895,Z1729,Z2618⟩,⟨⟨Z387,Z3925,Z387,Z387⟩,Z1102,Z1931,Z2824⟩,⟨⟨Z535,Z4022,Z535,Z535⟩,Z1331,Z2205,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u7 Z713 7),Z4103,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1507,Z2408,Z3485⟩⟩,⟨⟨⟨Z185,Z3816,Z185,Z185⟩,(R Z938 u20 20),Z1762,Z2676⟩,⟨⟨Z451,Z3946,Z451,Z451⟩,(R u71 Z1163 71),Z2022,(R u120 Z2898 120)⟩,⟨⟨Z576,Z4042,Z576,Z576⟩,Z1378,(R u60 Z2233 60),(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨Z758,Z4128,Z758,Z758⟩,Z1535,(R u64 Z2445 64),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3658,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z809 u96 96),Z4156,(R Z809 u96 96),(R Z809 u96 96)⟩,Z1591,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z314 7),Z3866,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R u84 Z1018 84) u92 92),Z1846,(R u101 Z2745 101)⟩,⟨⟨Z480,Z3970,Z480,Z480⟩,(R u57 Z1242 57),(R u121 Z2096 121),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z638,(R Z4067 u96 96),Z638,Z638⟩,(R Z1415 u20 20),(R Z2270 u124 124),Z3341⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,(R u65 Z64 65),(R u65 Z64 65)⟩,Z869,(R u37 (R u1 Z1666 1) 37),Z2586⟩,⟨⟨(R u7 Z343 7),(R Z3909 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1073 u69 69),(R u37 (R Z1888 u5 5) 37),Z2786⟩,⟨⟨Z503,Z4007,Z503,Z503⟩,(R u121 Z1280 121),(R (R Z2166 u110 110) u122 122),(R u57 Z3124 57)⟩,⟨⟨Z681,Z4087,Z681,Z681⟩,(R Z1495 u125 125),Z2340,Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3775,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z903 84),Z1749,Z2639⟩,⟨⟨(R u65 Z421 65),Z3929,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1121,(R u101 Z1938 101),(R u120 Z2836 120)⟩,⟨⟨Z545,Z4026,Z545,Z545⟩,(R Z1339 u122 122),(R Z2221 u123 123),(R u64 Z3219 64)⟩,⟨⟨(R u7 Z723 7),Z4107,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1513,Z2414,Z3501⟩⟩,⟨⟨⟨Z247,Z3823,Z247,Z247⟩,(R u84 Z947 84),Z1791,(R u84 Z2683 84)⟩,⟨⟨Z455,Z3951,Z455,Z455⟩,(R u71 Z1171 71),(R u120 Z2049 120),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z594,Z4048,Z594,Z594⟩,(R Z1388 u92 92),(R u60 Z2237 60),(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨Z769,Z4132,Z769,Z769⟩,Z1545,(R (R Z2482 u110 110) u128 128),Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3666,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z830 1),Z4167,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1597,Z2541⟩,⟨⟨(R u71 Z319 71),Z3876,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R u84 Z1022 84) u92 92),Z1854,Z2760⟩,⟨⟨Z484,Z3974,Z484,Z484⟩,(R u57 Z1250 57),(R u121 Z2109 121),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R Z647 u69 69),(R Z4071 u96 96),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1463,Z2276,Z3357⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,(R u65 Z68 65),(R u65 Z68 65)⟩,Z882,(R u101 (R u65 Z1692 65) 101),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z364 71),Z3916,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1088,(R u101 Z1898 101),(R u120 Z2792 120)⟩,⟨⟨Z515,Z4011,Z515,Z515⟩,Z1291,Z2170,(R u64 Z3172 64)⟩,⟨⟨Z690,Z4091,Z690,Z690⟩,(R Z1499 u125 125),Z2346,Z3437⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3782,(R Z162 u20 20),(R Z162 u20 20)⟩,Z907,Z1753,(R Z2645 u123 123)⟩,⟨⟨Z436,Z3937,Z436,Z436⟩,Z1128,(R u37 (R u7 Z1971 7) 37),Z2843⟩,⟨⟨Z554,Z4032,Z554,Z554⟩,Z1347,Z2225,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z739 71),Z4113,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1517,Z2424,Z3534⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3833,(R Z269 u5 5),(R Z269 u5 5)⟩,Z954,Z1817,(R u120 (R u84 Z2692 84) 120)⟩,⟨⟨Z460,Z3955,Z460,Z460⟩,Z1182,(R u120 Z2054 120),(R u57 Z2921 57)⟩,⟨⟨(R Z598 u92 92),Z4053,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1392 u92 92) u123 123),(R u60 Z2242 60),Z3321⟩,⟨⟨Z773,Z4138,Z773,Z773⟩,(R Z1550 u96 96),(R Z2486 u128 128),Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3620,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z791,Z4145,Z791,Z791⟩,Z1558,(R u57 Z2497 57)⟩,⟨⟨Z288,Z3858,Z288,Z288⟩,(R u84 Z999 84),Z1834,(R u37 Z2714 37)⟩,⟨⟨Z470,Z3963,Z470,Z470⟩,(R u120 (R u84 Z1215 84) 120),Z2064,(R u57 Z2926 57)⟩,⟨⟨(R Z621 u5 5),Z4058,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1400,Z2254,Z3327⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z847 65),(R u64 Z1610 64),(R Z2563 u58 58)⟩,⟨⟨(R u71 Z330 71),Z3898,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1050,Z1867,Z2773⟩,⟨⟨Z490,Z4000,Z490,Z490⟩,(R u121 Z1268 121),(R Z2138 u58 58),(R u64 (R u60 Z3057 60) 64)⟩,⟨⟨Z670,(R Z4078 u96 96),Z670,Z670⟩,Z1472,(R u101 Z2317 101),Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3753,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z891 84),Z1724,Z2610⟩,⟨⟨(R u71 Z369 71),Z3922,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1098,(R u37 Z1910 37),Z2799⟩,⟨⟨Z526,Z4018,Z526,Z526⟩,(R Z1314 u58 58),Z2194,(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128)⟩,⟨⟨(R Z703 u110 110),Z4100,(R Z703 u110 110),(R Z703 u110 110)⟩,Z1504,Z2395,Z3458⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3791,(R u84 Z181 84),(R u84 Z181 84)⟩,Z930,Z1759,(R u60 Z2655 60)⟩,⟨⟨Z446,Z3943,Z446,Z446⟩,(R u7 Z1149 7),(R u101 (R u71 Z1999 71) 101),(R u120 Z2889 120)⟩,⟨⟨Z572,Z4039,Z572,Z572⟩,Z1364,Z2230,(R u64 Z3267 64)⟩,⟨⟨(R u71 Z748 71),Z4120,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1532,Z2435,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3652,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z802,Z4151,Z802,Z802⟩,Z1566,(R u121 Z2516 121)⟩,⟨⟨(R Z296 u69 69),Z3862,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u84 Z1008 84),Z1843,(R u101 Z2736 101)⟩,⟨⟨Z477,Z3967,Z477,Z477⟩,(R u120 (R u84 Z1227 84) 120),(R u57 Z2076 57),(R u121 Z2942 121)⟩,⟨⟨Z631,Z4064,Z631,Z631⟩,(R u60 Z1407 60),Z2262,Z3337⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z856 65),(R u64 Z1622 64),Z2573⟩,⟨⟨(R u7 Z339 7),Z3905,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1060,(R u37 Z1873 37),(R u120 Z2781 120)⟩,⟨⟨Z497,Z4004,Z497,Z497⟩,(R u121 Z1276 121),Z2145,(R u57 Z3112 57)⟩,⟨⟨Z677,Z4083,Z677,Z677⟩,Z1485,Z2333,Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3760,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z899,Z1732,Z2619⟩,⟨⟨(R u1 Z389 1),Z3926,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1109,(R u101 Z1932 101),(R Z2830 u56 56)⟩,⟨⟨Z538,Z4023,Z538,Z538⟩,(R (R Z1336 u92 92) u122 122),(R Z2217 u123 123),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨(R u7 Z716 7),Z4104,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1508,Z2409,Z3488⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3818,(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z940 u20 20),Z1763,(R u84 Z2677 84)⟩,⟨⟨Z452,Z3947,Z452,Z452⟩,(R u71 Z1165 71),Z2029,(R u120 Z2901 120)⟩,⟨⟨Z581,Z4043,Z581,Z581⟩,Z1379,Z2234,(R u64 Z3274 64)⟩,⟨⟨Z759,Z4129,Z759,Z759⟩,Z1536,Z2457,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3661,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z811,Z4157,Z811,Z811⟩,Z1592,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z315 7),Z3868,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u84 Z1019 84),Z1849,(R Z2748 u125 125)⟩,⟨⟨Z481,Z3971,Z481,Z481⟩,(R u57 Z1244 57),(R u121 Z2100 121),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z641,(R Z4068 u96 96),Z641,Z641⟩,Z1447,(R Z2272 u124 124),Z3351⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,Z871,(R u37 (R u1 Z1672 1) 37),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z361 71),(R Z3910 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1075 u69 69),(R u101 Z1890 101),Z2788⟩,⟨⟨Z509,Z4008,Z509,Z509⟩,Z1282,(R Z2167 u122 122),Z3158⟩,⟨⟨Z683,Z4088,Z683,Z683⟩,(R Z1496 u125 125),Z2341,Z3432⟩⟩,⟨⟨⟨Z141,Z3776,Z141,Z141⟩,(R u84 Z904 84),Z1750,(R Z2641 u123 123)⟩,⟨⟨(R u65 Z422 65),Z3930,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1123,(R u101 Z1941 101),(R u120 Z2837 120)⟩,⟨⟨Z546,Z4027,Z546,Z546⟩,(R (R Z1340 u92 92) u122 122),(R Z2222 u123 123),(R u64 Z3220 64)⟩,⟨⟨(R u7 Z725 7),Z4108,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1514,Z2415,Z3505⟩⟩,⟨⟨⟨Z261,Z3824,Z261,Z261⟩,(R u84 Z948 84),Z1799,(R u120 Z2685 120)⟩,⟨⟨Z456,Z3952,Z456,Z456⟩,(R u71 Z1172 71),(R u120 Z2051 120),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R Z595 u92 92),Z4049,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R Z1389 u92 92) u123 123),Z2238,Z3317⟩,⟨⟨Z770,Z4133,Z770,Z770⟩,Z1546,(R Z2483 u110 110),Z3589⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3668,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z833,Z1598,Z2544⟩,⟨⟨(R u71 Z320 71),Z3881,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1023,Z1855,Z2762⟩,⟨⟨Z485,Z3975,Z485,Z485⟩,(R u57 Z1251 57),Z2112,(R u57 Z3010 57)⟩,⟨⟨(R Z649 u69 69),(R Z4072 u96 96),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1468,(R u37 Z2278 37),Z3359⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3724,(R u65 Z69 65),(R u65 Z69 65)⟩,Z883,(R u101 (R u65 Z1698 65) 101),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z365 71),Z3917,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1089,(R u101 Z1899 101),(R u120 Z2793 120)⟩,⟨⟨Z520,Z4012,Z520,Z520⟩,(R Z1310 u58 58),Z2183,(R u64 Z3173 64)⟩,⟨⟨Z699,Z4092,Z699,Z699⟩,Z1500,Z2347,Z3439⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3783,(R Z164 u20 20),(R Z164 u20 20)⟩,Z908,Z1754,(R Z2646 u123 123)⟩,⟨⟨Z440,Z3938,Z440,Z440⟩,(R u7 Z1135 7),(R u37 (R u7 Z1973 7) 37),Z2850⟩,⟨⟨Z568,Z4033,Z568,Z568⟩,Z1349,(R u60 Z2226 60),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z740 71),Z4114,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1518,Z2427,Z3563⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3835,(R Z270 u5 5),(R Z270 u5 5)⟩,Z958,Z1818,Z2700⟩,⟨⟨Z462,Z3958,Z462,Z462⟩,Z1184,Z2055,(R u57 Z2922 57)⟩,⟨⟨Z599,Z4054,Z599,Z599⟩,(R Z1393 u123 123),(R u60 Z2243 60),Z3322⟩,⟨⟨Z775,Z4139,Z775,Z775⟩,(R Z1552 u96 96),(R (R Z2487 u110 110) u128 128),Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3632,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z795,Z4146,Z795,Z795⟩,Z1559,(R u57 Z2499 57)⟩,⟨⟨Z289,Z3859,Z289,Z289⟩,(R u84 Z1000 84),Z1839,(R u37 Z2716 37)⟩,⟨⟨Z472,Z3964,Z472,Z472⟩,(R u84 Z1220 84),(R u57 Z2067 57),(R u57 Z2927 57)⟩,⟨⟨Z626,Z4059,Z626,Z626⟩,(R u60 Z1401 60),Z2256,Z3328⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3696,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z849 65),(R u64 Z1613 64),(R Z2565 u58 58)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3901,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1051,Z1868,(R Z2776 u56 56)⟩,⟨⟨Z491,Z4001,Z491,Z491⟩,(R u121 Z1270 121),(R Z2140 u58 58),(R u64 (R u60 Z3059 60) 64)⟩,⟨⟨Z673,Z4079,Z673,Z673⟩,Z1474,(R u101 Z2320 101),Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3754,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z892 84),Z1726,Z2615⟩,⟨⟨(R u71 Z370 71),Z3923,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1100,(R u37 Z1911 37),Z2804⟩,⟨⟨Z529,(R Z4019 u96 96),Z529,Z529⟩,Z1319,Z2195,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R Z704 u110 110),Z4101,(R Z704 u110 110),(R Z704 u110 110)⟩,Z1505,Z2404,Z3477⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3792,(R u84 Z183 84),(R u84 Z183 84)⟩,Z932,Z1760,(R u60 Z2661 60)⟩,⟨⟨Z447,Z3944,Z447,Z447⟩,(R u71 Z1158 71),(R u101 (R u71 Z2000 71) 101),(R u120 Z2892 120)⟩,⟨⟨Z573,Z4040,Z573,Z573⟩,Z1365,(R u60 Z2231 60),(R u64 Z3268 64)⟩,⟨⟨(R u71 Z749 71),Z4121,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1533,Z2439,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3653,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z805 u96 96),Z4152,(R Z805 u96 96),(R Z805 u96 96)⟩,Z1577,(R u121 Z2519 121)⟩,⟨⟨(R Z298 u69 69),Z3863,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u84 Z1012 84),Z1844,(R u101 Z2738 101)⟩,⟨⟨Z478,Z3968,Z478,Z478⟩,Z1235,(R u57 Z2080 57),(R u121 Z2943 121)⟩,⟨⟨Z632,(R Z4065 u96 96),Z632,Z632⟩,(R u60 Z1410 60),Z2264,Z3338⟩⟩,⟨⟨⟨Z61,Z3712,Z61,Z61⟩,Z859,(R u64 Z1624 64),Z2577⟩,⟨⟨(R u7 Z340 7),Z3906,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1062,(R u37 Z1879 37),(R u120 Z2783 120)⟩,⟨⟨Z499,Z4005,Z499,Z499⟩,(R u121 Z1277 121),Z2158,(R u57 Z3118 57)⟩,⟨⟨Z678,Z4085,Z678,Z678⟩,Z1487,Z2335,Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3762,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z901 84),Z1734,Z2632⟩,⟨⟨(R u65 Z415 65),Z3927,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1113,(R u101 Z1934 101),(R u120 Z2833 120)⟩,⟨⟨Z540,Z4024,Z540,Z540⟩,(R (R Z1337 u92 92) u122 122),(R Z2219 u123 123),Z3211⟩,⟨⟨(R u7 Z720 7),Z4105,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1511,Z2411,Z3495⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3820,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z944 84),Z1765,(R u120 Z2679 120)⟩,⟨⟨Z453,Z3948,Z453,Z453⟩,(R u71 Z1167 71),(R Z2035 u56 56),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z587,Z4044,Z587,Z587⟩,Z1381,(R u60 Z2235 60),(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z761,Z4130,Z761,Z761⟩,Z1543,Z2466,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3663,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),Z4160,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1594,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z316 7),Z3874,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R u84 Z1020 84) u92 92),Z1851,Z2753⟩,⟨⟨Z482,Z3972,Z482,Z482⟩,(R u57 Z1245 57),(R u121 Z2102 121),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z644,(R Z4069 u96 96),Z644,Z644⟩,Z1459,(R Z2273 u124 124),Z3352⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,(R u65 Z66 65),(R u65 Z66 65)⟩,Z873,(R u37 (R u1 Z1677 1) 37),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z362 71),Z3914,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1076,(R u101 Z1891 101),(R u120 Z2790 120)⟩,⟨⟨Z512,Z4009,Z512,Z512⟩,Z1288,(R (R Z2168 u110 110) u122 122),(R u64 Z3160 64)⟩,⟨⟨Z684,Z4089,Z684,Z684⟩,(R Z1497 u125 125),Z2342,Z3433⟩⟩,⟨⟨⟨Z156,Z3778,Z156,Z156⟩,(R u84 Z905 84),Z1751,(R Z2642 u123 123)⟩,⟨⟨(R u65 Z424 65),Z3935,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1124,(R Z1957 u110 110),(R u120 Z2839 120)⟩,⟨⟨Z548,Z4028,Z548,Z548⟩,Z1341,Z2223,Z3257⟩,⟨⟨(R u71 Z733 71),Z4109,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1515,Z2418,Z3506⟩⟩,⟨⟨⟨Z264,Z3825,Z264,Z264⟩,(R u84 Z950 84),Z1813,(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨Z458,Z3953,Z458,Z458⟩,(R u71 Z1174 71),Z2052,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R Z596 u92 92),(R Z4050 u96 96),(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R Z1390 u92 92) u123 123),(R u60 Z2239 60),Z3318⟩,⟨⟨Z771,Z4134,Z771,Z771⟩,(R Z1547 u96 96),(R (R Z2484 u110 110) u128 128),Z3591⟩⟩⟩,⟨⟨⟨⟨Z35,Z3670,Z35,Z35⟩,(R u65 Z840 65),(R Z1600 u96 96),Z2548⟩,⟨⟨(R u71 Z321 71),Z3895,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1025,Z1858,Z2770⟩,⟨⟨Z486,Z3978,Z486,Z486⟩,(R u57 Z1253 57),Z2117,(R u57 Z3013 57)⟩,⟨⟨(R Z651 u69 69),(R Z4073 u96 96),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1469,(R u37 Z2290 37),Z3372⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3742,(R u65 Z70 65),(R u65 Z70 65)⟩,Z884,(R u101 (R u65 Z1703 65) 101),Z2594⟩,⟨⟨(R u71 Z366 71),Z3919,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1094,(R u101 Z1901 101),(R u120 Z2794 120)⟩,⟨⟨Z522,Z4015,Z522,Z522⟩,(R Z1311 u58 58),Z2188,(R u64 Z3174 64)⟩,⟨⟨(R Z700 u110 110),Z4093,(R Z700 u110 110),(R Z700 u110 110)⟩,Z1501,Z2348,Z3443⟩⟩,⟨⟨⟨Z178,Z3784,Z178,Z178⟩,Z910,Z1755,Z2647⟩,⟨⟨Z441,Z3939,Z441,Z441⟩,(R u7 Z1141 7),(R u37 (R u7 Z1974 7) 37),Z2858⟩,⟨⟨Z569,(R Z4035 u96 96),Z569,Z569⟩,Z1355,Z2227,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z742 71),Z4115,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1519,Z2430,Z3564⟩⟩,⟨⟨⟨Z284,Z3840,Z284,Z284⟩,Z961,Z1820,(R u37 Z2703 37)⟩,⟨⟨Z465,Z3959,Z465,Z465⟩,Z1196,(R u120 Z2056 120),(R u57 Z2923 57)⟩,⟨⟨Z602,Z4055,Z602,Z602⟩,Z1395,Z2250,Z3323⟩,⟨⟨Z777,Z4140,Z777,Z777⟩,Z1553,Z2488,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3641,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z797,Z4147,Z797,Z797⟩,Z1564,(R u57 Z2503 57)⟩,⟨⟨Z290,Z3860,Z290,Z290⟩,(R u84 Z1002 84),Z1840,(R u101 Z2729 101)⟩,⟨⟨Z473,(R Z3965 u96 96),Z473,Z473⟩,(R u120 (R u84 Z1221 84) 120),(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨⟨Z628,Z4060,Z628,Z628⟩,(R u60 Z1404 60),Z2258,Z3331⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3707,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u65 Z851 65),(R u64 Z1616 64),(R Z2566 u58 58)⟩,⟨⟨Z334,Z3902,Z334,Z334⟩,Z1054,Z1869,(R Z2777 u56 56)⟩,⟨⟨Z493,(R Z4002 u96 96),Z493,Z493⟩,(R u121 Z1271 121),(R Z2141 u58 58),(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨Z675,Z4080,Z675,Z675⟩,Z1475,(R (R Z2325 u110 110) u125 125),Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3756,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z894 84),Z1728,Z2616⟩,⟨⟨Z386,Z3924,Z386,Z386⟩,Z1101,(R u37 Z1913 37),Z2806⟩,⟨⟨Z531,Z4021,Z531,Z531⟩,Z1320,Z2203,(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128)⟩,⟨⟨Z705,Z4102,Z705,Z705⟩,Z1506,Z2406,Z3483⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3813,(R u84 Z184 84),(R u84 Z184 84)⟩,Z935,Z1761,(R u120 Z2674 120)⟩,⟨⟨Z450,(R Z3945 u96 96),Z450,Z450⟩,(R u71 Z1161 71),Z2011,(R u120 Z2895 120)⟩,⟨⟨Z574,Z4041,Z574,Z574⟩,Z1366,Z2232,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨(R u71 Z751 71),Z4122,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1534,(R u64 Z2443 64),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3656,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z808 u96 96),Z4153,(R Z808 u96 96),(R Z808 u96 96)⟩,Z1590,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z306 7),Z3864,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R u84 Z1017 84) u92 92),Z1845,(R u101 Z2742 101)⟩,⟨⟨Z479,Z3969,Z479,Z479⟩,(R u57 Z1239 57),(R u121 Z2093 121),(R u121 Z2944 121)⟩,⟨⟨Z635,(R Z4066 u96 96),Z635,Z635⟩,(R u60 Z1413 60),Z2267,Z3339⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,(R u65 Z63 65),(R u65 Z63 65)⟩,Z864,Z1627,Z2583⟩,⟨⟨(R u7 Z341 7),Z3908,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1072 u69 69),(R u37 Z1880 37),Z2784⟩,⟨⟨Z500,Z4006,Z500,Z500⟩,(R u121 Z1279 121),(R (R Z2164 u110 110) u122 122),(R u57 Z3123 57)⟩,⟨⟨Z679,Z4086,Z679,Z679⟩,Z1490,Z2336,Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3763,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z902 84),Z1735,Z2636⟩,⟨⟨(R u65 Z418 65),Z3928,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1120,(R u101 Z1937 101),(R u120 Z2834 120)⟩,⟨⟨Z541,Z4025,Z541,Z541⟩,(R (R Z1338 u92 92) u122 122),(R Z2220 u123 123),(R u64 Z3214 64)⟩,⟨⟨(R u7 Z722 7),Z4106,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1512,Z2412,Z3500⟩⟩,⟨⟨⟨Z189,Z3821,Z189,Z189⟩,(R u84 Z945 84),Z1773,(R u120 (R u84 Z2680 84) 120)⟩,⟨⟨Z454,Z3949,Z454,Z454⟩,(R u71 Z1169 71),Z2048,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R Z593 u92 92),Z4045,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1384,Z2236,(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨Z764,Z4131,Z764,Z764⟩,Z1544,Z2468,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3665,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),Z4161,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1595,Z2537⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3875,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R u84 Z1021 84) u92 92),Z1853,Z2758⟩,⟨⟨Z483,Z3973,Z483,Z483⟩,(R u57 Z1248 57),(R u121 Z2106 121),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R Z646 u69 69),(R Z4070 u96 96),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1461,(R Z2274 u124 124),Z3353⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3721,(R u65 Z67 65),(R u65 Z67 65)⟩,Z881,(R u37 (R u1 Z1678 1) 37),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z363 71),Z3915,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1080,(R u101 Z1892 101),(R u120 Z2791 120)⟩,⟨⟨Z514,Z4010,Z514,Z514⟩,Z1290,(R (R Z2169 u110 110) u122 122),(R u64 Z3161 64)⟩,⟨⟨Z686,Z4090,Z686,Z686⟩,(R Z1498 u125 125),Z2344,Z3434⟩⟩,⟨⟨⟨Z159,Z3780,Z159,Z159⟩,(R u84 Z906 84),Z1752,(R Z2644 u123 123)⟩,⟨⟨(R u65 Z430 65),Z3936,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1125,(R u37 (R u7 Z1962 7) 37),(R u120 Z2841 120)⟩,⟨⟨Z551,Z4029,Z551,Z551⟩,Z1346,Z2224,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z736 71),Z4112,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1516,Z2420,Z3531⟩⟩,⟨⟨⟨Z267,Z3830,Z267,Z267⟩,(R u84 Z952 84),Z1814,(R u84 Z2689 84)⟩,⟨⟨Z459,Z3954,Z459,Z459⟩,(R u71 Z1175 71),(R u120 Z2053 120),(R u57 Z2920 57)⟩,⟨⟨(R Z597 u92 92),Z4052,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1391 u92 92) u123 123),(R u60 Z2240 60),Z3319⟩,⟨⟨Z772,Z4135,Z772,Z772⟩,(R Z1548 u96 96),(R (R Z2485 u110 110) u128 128),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3674,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z843 65),(R Z1603 u96 96),Z2560⟩,⟨⟨(R u71 Z327 71),Z3896,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1028,Z1859,Z2771⟩,⟨⟨Z487,Z3979,Z487,Z487⟩,(R u57 Z1254 57),Z2126,(R u57 Z3014 57)⟩,⟨⟨Z652,(R Z4074 u96 96),Z652,Z652⟩,Z1470,(R u37 Z2291 37),Z3375⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3746,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z885 u20 20),(R u101 (R u65 Z1704 65) 101),Z2597⟩,⟨⟨(R u71 Z367 71),Z3920,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1095,(R u101 (R Z1904 u69 69) 101),(R u120 Z2795 120)⟩,⟨⟨Z523,Z4016,Z523,Z523⟩,(R Z1312 u58 58),Z2191,Z3178⟩,⟨⟨(R Z701 u110 110),Z4094,(R Z701 u110 110),(R Z701 u110 110)⟩,Z1502,Z2353,Z3445⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3786,(R u84 Z179 84),(R u84 Z179 84)⟩,Z915,Z1756,(R u60 Z2649 60)⟩,⟨⟨Z443,Z3941,Z443,Z443⟩,(R u7 Z1146 7),(R u101 (R u71 Z1988 71) 101),(R u120 Z2886 120)⟩,⟨⟨Z570,Z4037,Z570,Z570⟩,Z1362,Z2228,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z745 71),Z4116,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1520,Z2432,Z3566⟩⟩,⟨⟨⟨Z285,Z3841,Z285,Z285⟩,Z969,Z1822,(R u37 Z2710 37)⟩,⟨⟨Z467,Z3961,Z467,Z467⟩,(R u84 Z1209 84),(R u120 Z2057 120),(R u57 Z2924 57)⟩,⟨⟨Z605,Z4056,Z605,Z605⟩,Z1397,Z2251,Z3324⟩,⟨⟨Z785,Z4141,Z785,Z785⟩,Z1554,(R u57 Z2490 57),Z3616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2483064 ok2483064)
