import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2435190 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100067101294636) (lf 155653) (lf 155653)) (lf 8486322024707362447494) (lf 62128917192721) (lf 16980476124)) (node (node (lf 253969) (lf 15033172054) (lf 253969) (lf 253969)) (lf 62125695688749) (lf 53332690034775) (lf 3227943)) (node (lf 10330573011789929414664) (lf 4228341803) (lf 1071984270166769830) (lf 3359067)) (node (lf 10805829785) (lf 98531217785703672605851654) (lf 9298226494919463764140) (lf 11543830572))) (node (node (node (lf 11074084997) (lf 13893025846) (lf 11074084997) (lf 11074084997)) (lf 128104984289445) (lf 1810629) (lf 3162371)) (node (node (lf 5435957257) (lf 16913399920) (lf 5435957257) (lf 5435957257)) (lf 132503030833321) (lf 12986944728738600517712) (lf 3473717)) (node (lf 10404369013426501148690) (lf 69823216705583) (lf 136904835899561) (lf 3457381)) (node (lf 11476983971) (lf 114912455598217) (lf 132507192058031) (lf 2064391))) (node (node (node (lf 1122313) (lf 136351925076026) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 66526426882073) (lf 3227913)) (node (lf 1677893651) (lf 3959840803) (lf 6778806307) (lf 3309887)) (node (lf 990879889489035404) (lf 140200551866551) (lf 15906726059) (lf 3342703)) (node (lf 95119098552483) (lf 5436448781) (lf 132507192074417) (lf 136349643374616))) (node (node (node (lf 110511187435657) (lf 131954818023496) (lf 110511187435657) (lf 110511187435657)) (lf 7449485359) (lf 12765696389844770185242) (lf 3277079)) (node (lf 47830836387863) (lf 104465954168982) (lf 1062977070777794724) (lf 3490121)) (node (lf 12819095707) (lf 811075) (lf 139104127639781) (lf 3473785)) (node (lf 56628540153895) (lf 663631) (lf 25233924184) (lf 136349911810076)))) (node (node (node (node (lf 1335429) (lf 11543429164) (lf 1335429) (lf 1335429)) (lf 26940786663433) (lf 132506252353741) (lf 69826438225983)) (node (node (lf 1433745) (lf 2064470) (lf 1433745) (lf 1433745)) (lf 62125695672337) (lf 53332690001951) (lf 3424553)) (node (lf 119307817394327) (lf 12752216218) (lf 128108608659657) (lf 3244381)) (node (lf 10805813393) (lf 126457663250566) (lf 69826572574827) (lf 12483354682))) (node (node (node (lf 13221601413) (lf 136351656640566) (lf 13221601413) (lf 13221601413)) (lf 8560118005452542083208) (lf 14832672917) (lf 3252619)) (node (node (lf 82209907429036952849055752) (lf 17047715966) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879653521) (lf 12986944728738332016672) (lf 3408183)) (node (lf 1286173) (lf 11732412989545260630046) (lf 132506789159081) (lf 3457383)) (node (lf 2751766563) (lf 8560262138234951729288) (lf 8855513644349823500462) (lf 85772107743256))) (node (node (node (lf 40134925950981) (lf 1695811) (lf 40134925950981) (lf 40134925950981)) (lf 90673421184014633310388236) (lf 66526426767385) (lf 3162383)) (node (lf 1677893637) (lf 1499191) (lf 59930162520133) (lf 3195205)) (node (lf 6375612447) (lf 140200551833759) (lf 62129722712165) (lf 3457393)) (node (lf 125905692598437) (lf 7315628109) (lf 1085498367919390896) (lf 94568469331996))) (node (node (node (lf 7379382255801213173892) (lf 1695830) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879702699) (lf 1567303803656044572) (lf 3424537)) (node (lf 47832446984211) (lf 12416639145) (lf 1892455) (lf 3244363)) (node (lf 14966841503) (lf 11953832472922519257092) (lf 132507057823949) (lf 3219847)) (node (lf 88859811084653856798556166) (lf 1712335) (lf 16712007864) (lf 100066832859176)))) (node (node (node (node (lf 872488965) (lf 131952938975276) (lf 872488965) (lf 872488965)) (lf 1333088032240467976) (lf 132505178546321) (lf 1720444884026638398)) (node (node (lf 1433759) (lf 139653010145376) (lf 1433759) (lf 1433759)) (lf 97318524526761) (lf 105785658223678075989245982) (lf 3309867)) (node (lf 7969822190145161576596) (lf 483357) (lf 132506789404841) (lf 3375457)) (node (lf 15100813457) (lf 44535120437257) (lf 69826438324327) (lf 1105999))) (node (node (node (lf 73735) (lf 109963645616186) (lf 73735) (lf 73735)) (lf 10994736874783114616866) (lf 1540279456911376406) (lf 3350935)) (node (lf 14026940553) (lf 8855234388183685070992) (lf 1013431976714764496) (lf 3522871)) (node (lf 6241361941) (lf 12819325087) (lf 8855486620552901755048) (lf 3244397)) (node (lf 24741763391493) (lf 12175328519692063703106) (lf 62129856946257) (lf 102264782405656))) (node (node (node (lf 40134926082057) (lf 16643981379) (lf 40134926082057) (lf 40134926082057)) (lf 792728653582860428) (lf 16711885001) (lf 3293455)) (node (lf 10537345173) (lf 1396149973036711974) (lf 1603336999258325028) (lf 3162439)) (node (lf 6375596055) (lf 104465954111648) (lf 62129722662957) (lf 3391859)) (node (lf 1026913085091496068) (lf 14027432077) (lf 1007667) (lf 109961632350236))) (node (node (node (lf 9887797121270329483268) (lf 15436734566) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819226795) (lf 139103322218701) (lf 3277083)) (node (lf 100615985504407) (lf 136901614297257) (lf 1612349146651181094) (lf 3244369)) (node (lf 53328528793625) (lf 13490495621) (lf 132507057627309) (lf 3408255)) (node (lf 127004935774371) (lf 1712209) (lf 136904768684216) (lf 11274936360)))) (node (node (node (node (lf 2483200005) (lf 102266795671606) (lf 2483200005) (lf 2483200005)) (lf 92919941079177) (lf 8855378520966094717072) (lf 17114710206)) (node (node (lf 1187857) (lf 139653278580836) (lf 1187857) (lf 1187857)) (lf 132503030849705) (lf 1843297) (lf 3309873)) (node (lf 1269787) (lf 1564735) (lf 136905372803301) (lf 3539297)) (node (lf 6644080675) (lf 12101460473106039095304) (lf 110621361574202983892762670) (lf 15301927012))) (node (node (node (lf 1122439) (lf 123157785346106) (lf 1122439) (lf 1122439)) (lf 129205167038635) (lf 66526963769431) (lf 3547567)) (node (lf 1543675923) (lf 417811) (lf 1013431976446263456) (lf 3277117)) (node (lf 121506840682651) (lf 17114325175) (lf 7449976939) (lf 3211631)) (node (lf 55528088969221) (lf 15705161932) (lf 1657386792662171696) (lf 13892780056))) (node (node (node (lf 84122371432581) (lf 13893173320) (lf 84122371432581) (lf 84122371432581)) (lf 1062946280693858444) (lf 123709622395033) (lf 3522835)) (node (lf 1237015) (lf 105015777091735) (lf 130307766132901) (lf 3342663)) (node (lf 10805829783) (lf 104465954111648) (lf 13429720636300764741676) (lf 3375481)) (node (lf 30239321546787) (lf 14832738445) (lf 25233924184) (lf 123155772080156))) (node (node (node (lf 112711552966797) (lf 16644694136) (lf 112711552966797) (lf 112711552966797)) (lf 16040583343) (lf 14832738461) (lf 3178785)) (node (lf 13745439023113) (lf 16711622809) (lf 130857454854342) (lf 3424599)) (node (lf 53328528744465) (lf 1026932878649892996) (lf 139104127393965) (lf 10201653272)) (node (lf 127005875298467) (lf 53331750395921) (lf 8255135803) (lf 131952670539816))))) (node (node (node (node (node (lf 286725) (lf 102266124582956) (lf 286725) (lf 286725)) (lf 8486322024707295297670) (lf 101553310987325458780586000) (lf 16980476124)) (node (node (lf 9961593105864873607174) (lf 15301640278) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62125695688745) (lf 69825498701915) (lf 3309863)) (node (lf 10330573015638421454856) (lf 94905178124557991190806554) (lf 130857387475110) (lf 3391835)) (node (lf 15100813471) (lf 98531217821735768159698950) (lf 9298240007367613317292) (lf 12214255623))) (node (node (node (lf 13221568645) (lf 12214517814) (lf 13221568645) (lf 13221568645)) (lf 6789194545579406164104) (lf 1810581) (lf 3187075)) (node (node (lf 3288604689) (lf 139654083887216) (lf 3288604689) (lf 3288604689)) (lf 11879686289) (lf 106389051217826615441096736) (lf 3506485)) (node (lf 102815008792731) (lf 69823216705567) (lf 128108474212521) (lf 3539301)) (node (lf 93469629776035) (lf 8560262142083443769540) (lf 140203907735727) (lf 2064519))) (node (node (node (lf 22541129293829) (lf 16912957498) (lf 22541129293829) (lf 22541129293829)) (lf 3288703013) (lf 66526963769417) (lf 3326217)) (node (lf 1946329107) (lf 417813) (lf 7181492323) (lf 3350935)) (node (lf 1302559) (lf 140200551866543) (lf 16040943787) (lf 3375473)) (node (lf 125905424130211) (lf 6241755205) (lf 1085498367919587536) (lf 16912678936))) (node (node (node (lf 110512261177481) (lf 136352864600136) (lf 110512261177481) (lf 110512261177481)) (lf 4228243495) (lf 1810525) (lf 3326231)) (node (lf 47832447000599) (lf 101167352037526) (lf 127558718357668) (lf 3539273)) (node (lf 14966579355) (lf 1613893) (lf 130307900350637) (lf 3506553)) (node (lf 56628540137507) (lf 647239) (lf 25233924184) (lf 16912711708)))) (node (node (node (node (lf 1335431) (lf 123156845821996) (lf 1335431) (lf 1335431)) (lf 26940786647049) (lf 123709085556881) (lf 1720444884832075870)) (node (node (lf 1695889) (lf 17046683734) (lf 1695889) (lf 1695889)) (lf 62125695639569) (lf 69825498701855) (lf 3457321)) (node (lf 119307280507017) (lf 104466155389082) (lf 128108608659625) (lf 3244383)) (node (lf 15100813469) (lf 1646665) (lf 69826572574823) (lf 1105987))) (node (node (node (lf 11074183301) (lf 16912924726) (lf 11074183301) (lf 11074183301)) (lf 8560118009301034123400) (lf 120960776175764) (lf 3285391)) (node (lf 14026940557) (lf 16174686377) (lf 12986944727638820388896) (lf 3424567)) (node (lf 1946378261) (lf 11732696719070832476190) (lf 136904835670185) (lf 3506535)) (node (lf 55528088969251) (lf 8560262142083443769480) (lf 9372026984762365821102) (lf 92369177608216))) (node (node (node (lf 22541666230281) (lf 704579) (lf 22541666230281) (lf 22541666230281)) (lf 97318390292621) (lf 15101272265) (lf 3211535)) (node (lf 1946329093) (lf 34638307680279) (lf 59930162274341) (lf 3227973)) (node (lf 2080595991) (lf 12819308721) (lf 62129722712109) (lf 3482023)) (node (lf 125905424130181) (lf 14027432133) (lf 1085498367650955440) (lf 100066027552796))) (node (node (node (lf 7379454313395251101828) (lf 15034081376) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819243183) (lf 15101305037) (lf 3473689)) (node (lf 47832447049751) (lf 12416639129) (lf 61029808365639) (lf 3260747)) (node (lf 1318945) (lf 13758963909) (lf 132507057823917) (lf 3416479)) (node (lf 88859811120685952352403462) (lf 1695943) (lf 16711876792) (lf 102265856147496)))) (node (node (node (node (lf 1409359877) (lf 136350985551916) (lf 1409359877) (lf 1409359877)) (lf 1333091880732508168) (lf 132506252353681) (lf 14093884496544365527102)) (node (node (lf 1695903) (lf 131956697071716) (lf 1695903) (lf 1695903)) (lf 11879702701) (lf 140202833862815) (lf 3522861)) (node (lf 7969822186296669536392) (lf 3959791645) (lf 136904835915977) (lf 3440993)) (node (lf 8264866511433774596240) (lf 48933166948361) (lf 69826438291503) (lf 1695879))) (node (node (node (lf 188423) (lf 12482895930) (lf 188423) (lf 188423)) (lf 102816082665643) (lf 12617996333166656798742) (lf 3416479)) (node (lf 11879587985) (lf 450611) (lf 8302034753247350751392) (lf 3359035)) (node (lf 85837127537679366701088780) (lf 17114325179) (lf 9150666052579047833768) (lf 3309933)) (node (lf 55528357437477) (lf 1695949) (lf 62129856946225) (lf 10201096216))) (node (node (node (lf 79790579942186610048679940) (lf 2064451) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1062946280693907620) (lf 14564270233) (lf 3326223)) (node (lf 10268876933) (lf 1396149973036711958) (lf 13134568224772871192612) (lf 3211591)) (node (lf 6375858207) (lf 12752191664) (lf 62129722466349) (lf 3424627)) (node (lf 1026915284114751620) (lf 15906480325) (lf 811059) (lf 10469629980))) (node (node (node (lf 95118293082253) (lf 16107044943) (lf 95118293082253) (lf 95118293082253)) (lf 16040452267) (lf 123709890863261) (lf 3522845)) (node (lf 86871620378758) (lf 136901614297241) (lf 1612345298024710182) (lf 3342673)) (node (lf 18143888220177) (lf 125907571875973) (lf 139104127590605) (lf 3441023)) (node (lf 100617059377319) (lf 53331750395977) (lf 8523833451) (lf 13892911144)))) (node (node (node (node (lf 4630683653) (lf 12214362166) (lf 4630683653) (lf 4630683653)) (lf 128104447402149) (lf 8855446076609906966672) (lf 17114579134)) (node (node (lf 1140957193) (lf 16913317990) (lf 1140957193) (lf 1140957193)) (lf 16174686383) (lf 53332690051105) (lf 3326257)) (node (lf 32437673631771) (lf 34638576148527) (lf 132506789388489) (lf 3375461)) (node (lf 87650737709102135901454371) (lf 12101460473106039078920) (lf 132507192090855) (lf 16107044871))) (node (node (node (lf 1237127) (lf 125356808634426) (lf 1237127) (lf 1237127)) (lf 1053937981860438178) (lf 53332287348761) (lf 3383707)) (node (lf 10109040946669330530323) (lf 3959873587) (lf 1013430876934635680) (lf 3326269)) (node (lf 720662262378037388) (lf 17114325167) (lf 7449960547) (lf 3244399)) (node (lf 6778363941) (lf 5436448837) (lf 13577312605488510795824) (lf 10201251864))) (node (node (node (lf 92918464454789) (lf 13422477384) (lf 92918464454789) (lf 92918464454789)) (lf 1433647) (lf 136904298930329) (lf 3178773)) (node (lf 30238247673875) (lf 105015642742935) (lf 128108474179749) (lf 3375433)) (node (lf 12819112095) (lf 12349472928) (lf 132507057873125) (lf 3408249)) (node (lf 56627600613411) (lf 15906480269) (lf 3080313) (lf 125354795368476))) (node (node (node (lf 918820095555379332) (lf 2064463) (lf 918820095555379332) (lf 918820095555379332)) (lf 8781505959783715651750) (lf 16980353181) (lf 3359011)) (node (lf 18143619751945) (lf 136901614182553) (lf 130857454854310) (lf 3473751)) (node (lf 10625473221738958618640) (lf 1630279) (lf 9298240007368016167084) (lf 10469212167)) (node (lf 127005875364007) (lf 62128917192777) (lf 16980476124) (lf 136350717116456))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11543371820) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 123709085556937) (lf 2089087)) (node (node (lf 1187975) (lf 16107044950) (lf 1187975) (lf 1187975)) (lf 26941055115281) (lf 53332690034719) (lf 3375401)) (node (lf 10330573015638421438472) (lf 105015911211163) (lf 132506789404901) (lf 3178845)) (node (lf 10805813401) (lf 113263121064070) (lf 1957999) (lf 12214919222))) (node (node (node (lf 10000375941) (lf 125356540198966) (lf 10000375941) (lf 10000375941)) (lf 8560118009301034123428) (lf 1613973) (lf 3195139)) (node (node (lf 5436088337) (lf 16913465464) (lf 5436088337) (lf 5436088337)) (lf 16174686381) (lf 12986944728738600517664) (lf 3522869)) (node (lf 10604478619) (lf 69823216672815) (lf 136905372803273) (lf 3359079)) (node (lf 1351717) (lf 7969930299079227113608) (lf 140203773485287) (lf 17046683655))) (node (node (node (lf 22541666164741) (lf 139650460008506) (lf 22541666164741) (lf 22541666164741)) (lf 7315267629) (lf 53332287234073) (lf 3178765)) (node (lf 15944596496389) (lf 303125) (lf 6913024035) (lf 3547567)) (node (lf 2214846487) (lf 140200551866527) (lf 130857723322538) (lf 3408241)) (node (lf 125905692565667) (lf 7315497029) (lf 1085498367919587504) (lf 139648178307096))) (node (node (node (lf 110512261243017) (lf 16913072200) (lf 110512261243017) (lf 110512261243017)) (lf 7449468967) (lf 53332555816989) (lf 3375385)) (node (lf 30238650327059) (lf 855785096552431766) (lf 129757741613220) (lf 3162443)) (node (lf 12819095703) (lf 55530505183301) (lf 139104127639725) (lf 3539321)) (node (lf 56628540203047) (lf 778319) (lf 136904835801273) (lf 139648446742556)))) (node (node (node (node (lf 10872733828) (lf 125355869110316) (lf 10872733828) (lf 10872733828)) (lf 1333091880732508196) (lf 132506252353737) (lf 1720444884832075838)) (node (node (lf 1302663) (lf 131956428636256) (lf 1302663) (lf 1302663)) (lf 11215841098488869093392) (lf 69825364451415) (lf 3506473)) (node (lf 6789122479188201341064) (lf 12550750362) (lf 136905372803303) (lf 3293535)) (node (lf 10805780625) (lf 40136939708425) (lf 62129856897071) (lf 13422878792))) (node (node (node (lf 13221798021) (lf 139650191573046) (lf 13221798021) (lf 13221798021)) (lf 8560118009301034107016) (lf 1540282755513507910) (lf 3293443)) (node (lf 10805715081) (lf 132503030800529) (lf 123710025212113) (lf 3473719)) (node (lf 2214830101) (lf 12819325111) (lf 9150666052579048063176) (lf 3539303)) (node (lf 6778298403) (lf 8560262142083443753096) (lf 9372022478413690945710) (lf 94568200896536))) (node (node (node (lf 40133852274697) (lf 15301640259) (lf 40133852274697) (lf 40133852274697)) (lf 130304007577771) (lf 16711950553) (lf 3244303)) (node (lf 10182728842672787832836) (lf 30239992635415) (lf 1603340847750594628) (lf 3293509)) (node (lf 6375596059) (lf 12819308705) (lf 59930565189677) (lf 3539313)) (node (lf 125905692565637) (lf 14832771277) (lf 1085497268139327664) (lf 102265050841116))) (node (node (node (lf 7379454317793297612932) (lf 15301640271) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 16040468655) (lf 16980386013) (lf 3490073)) (node (lf 84023517438318590189256710) (lf 16711622839) (lf 61029808136231) (lf 3293515)) (node (lf 18144022470681) (lf 125907840344261) (lf 139104396091597) (lf 3359103)) (node (lf 96218610196643) (lf 1827023) (lf 136904768684216) (lf 11274838056)))) (node (node (node (node (lf 2483101701) (lf 16912842796) (lf 2483101701) (lf 2483101701)) (lf 1333091880732491784) (lf 8855446076609906966728) (lf 140203773386943)) (node (node (lf 1695919) (lf 136354743648356) (lf 1695919) (lf 1695919)) (lf 132503030849709) (lf 123160269275294) (lf 3178801)) (node (lf 7969822190145161576584) (lf 368669) (lf 136904835915945) (lf 3490145)) (node (lf 1335331) (lf 12101460473106039095364) (lf 110620845065368920025317422) (lf 1106006))) (node (node (node (lf 319495) (lf 13893058618) (lf 319495) (lf 319495)) (lf 102815948431523) (lf 1777753) (lf 3449251)) (node (lf 14027202705) (lf 483379) (lf 1013431976714764448) (lf 3522875)) (node (lf 88521223397525) (lf 12819292335) (lf 9150666052578913616040) (lf 3342701)) (node (lf 2751766533) (lf 1925325) (lf 62129722499121) (lf 109961363914776))) (node (node (node (lf 79791760533807327459983364) (lf 17046683715) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1062946280693907596) (lf 16711884953) (lf 3490065)) (node (lf 10537312389) (lf 1396146124410372118) (lf 1603340847750348836) (lf 3227975)) (node (lf 86441664369572614550798358) (lf 12752191648) (lf 59930162339885) (lf 3506547)) (node (lf 1026915284316102788) (lf 13758931085) (lf 203417839222834) (lf 13892812828))) (node (node (node (lf 112710479126669) (lf 16107823216) (lf 112710479126669) (lf 112710479126669)) (lf 12819226791) (lf 139103322218653) (lf 3440927)) (node (lf 100066162565254) (lf 12416524441) (lf 1612349146650951718) (lf 3359063)) (node (lf 53328528777241) (lf 15369609413) (lf 139104127590573) (lf 3506559)) (node (lf 127005338443943) (lf 62127843418185) (lf 8523833435) (lf 11274993704)))) (node (node (node (node (lf 4630814725) (lf 109963377180726) (lf 4630814725) (lf 4630814725)) (lf 101716705222823) (lf 1810649) (lf 140203706269886)) (node (node (lf 2214731785) (lf 139653412798566) (lf 2214731785) (lf 2214731785)) (lf 11879686313) (lf 53332689952801) (lf 3375413)) (node (lf 32437539397651) (lf 34638576148511) (lf 132506789388457) (lf 3391845)) (node (lf 11208532131) (lf 128107132035271) (lf 140203907735787) (lf 16107233392))) (node (node (node (lf 1368199) (lf 126456320278586) (lf 1368199) (lf 1368199)) (lf 1053944579064430763) (lf 66526426882121) (lf 3178761)) (node (lf 1220629) (lf 3691405347) (lf 6913040483) (lf 3244351)) (node (lf 990879889489084564) (lf 17114325151) (lf 7449960491) (lf 3285391)) (node (lf 55528357404677) (lf 6241787981) (lf 1657386792661942320) (lf 125354526933016))) (node (node (node (lf 110512261111941) (lf 123158724870216) (lf 110512261111941) (lf 110512261111941)) (lf 3288719399) (lf 136903761928345) (lf 3211543)) (node (lf 47830433718291) (lf 855785096552431766) (lf 129757943210180) (lf 3424585)) (node (lf 14966595743) (lf 565315) (lf 139104396091627) (lf 3424633)) (node (lf 30239724216359) (lf 8707854109071898083468) (lf 25233924184) (lf 126454307012636))) (node (node (node (lf 918828891648401540) (lf 2064591) (lf 918828891648401540) (lf 918828891648401540)) (lf 1450033) (lf 139103053652125) (lf 3391779)) (node (lf 10330320810210796666888) (lf 1116994424628641944) (lf 1071984270166769830) (lf 3490135)) (node (lf 10625756950164884652048) (lf 56630687899719) (lf 8855504637150434525356) (lf 10470088732)) (node (lf 6715398561535624495238) (lf 53331750363153) (lf 2072812) (lf 16912810024))))) (node (node (node (node (node (lf 1106053) (lf 13892943916) (lf 1106053) (lf 1106053)) (lf 26940786663461) (lf 132505178579145) (lf 69827243663423)) (node (node (lf 1302673) (lf 16643981398) (lf 1302673) (lf 1302673)) (lf 62125695672361) (lf 69825498701911) (lf 3408169)) (node (lf 88520954929289) (lf 12752216234) (lf 136904835916005) (lf 3195229)) (node (lf 123705863938201) (lf 1035941177416278150) (lf 62129856929895) (lf 12482723847))) (node (node (node (lf 11074117765) (lf 131953610063926) (lf 11074117765) (lf 11074117765)) (lf 8560081976655523119240) (lf 14832836805) (lf 3227907)) (node (node (lf 5436219409) (lf 139654620758136) (lf 5436219409) (lf 5436219409)) (lf 132503030833297) (lf 12986944728738600452128) (lf 3359031)) (node (lf 12483543195) (lf 69823216672799) (lf 136905372803241) (lf 3408231)) (node (lf 24741763391523) (lf 8560226109437932765320) (lf 140203773452463) (lf 17046757502))) (node (node (node (lf 40133852209157) (lf 13422362691) (lf 40133852209157) (lf 40133852209157)) (lf 7315234853) (lf 66526963769369) (lf 3244301)) (node (lf 1946361877) (lf 169328146415636) (lf 1876069) (lf 3178821)) (node (lf 4228128799) (lf 140200551833775) (lf 1941613) (lf 3441009)) (node (lf 95119098552453) (lf 5167947789) (lf 8892402629997261095088) (lf 92369446043676))) (node (node (node (lf 6198790635083801870468) (lf 704591) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449600047) (lf 53332555702301) (lf 3408153)) (node (lf 47830836371475) (lf 104465886920854) (lf 1062977070777794724) (lf 3195211)) (node (lf 14966579351) (lf 55530236715013) (lf 139104396091621) (lf 3187075)) (node (lf 88858040197222780681601030) (lf 909391) (lf 16712007896) (lf 94569274638376)))) (node (node (node (node (lf 1089541) (lf 126455380754476) (lf 1089541) (lf 1089541)) (lf 10920688686960707141640) (lf 123709085524113) (lf 1720444884831944766)) (node (node (lf 1433735) (lf 16913268832) (lf 1433735) (lf 1433735)) (lf 11216124826914795126800) (lf 69825364418591) (lf 3522857)) (node (lf 7969714099905612644488) (lf 483373) (lf 132506789404873) (lf 3318163)) (node (lf 15100813465) (lf 44535120453641) (lf 69826572574767) (lf 1695751))) (node (node (node (lf 1105927) (lf 12482797626) (lf 1105927) (lf 1105927)) (lf 1400875) (lf 1540282755513507862) (lf 3326211)) (node (lf 11879456905) (lf 16174686353) (lf 123710025179297) (lf 3506487)) (node (lf 6241394717) (lf 12819325103) (lf 9150666052579048063144) (lf 3195245)) (node (lf 3020234789) (lf 876635) (lf 1974385) (lf 100065759117336))) (node (node (node (lf 40134926016521) (lf 16107044931) (lf 40134926016521) (lf 40134926016521)) (lf 130304007577741) (lf 15101272217) (lf 3260687)) (node (lf 86321931657349) (lf 34638307581975) (lf 1603340847750594596) (lf 3342661)) (node (lf 4228112407) (lf 12416589985) (lf 62129722662989) (lf 3359091)) (node (lf 1026915284316102818) (lf 15906513101) (lf 1007715) (lf 10469531676))) (node (node (node (lf 9887797112474236461060) (lf 15302516836) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11745452199) (lf 15101304989) (lf 3522841)) (node (lf 84023517546408279781031942) (lf 101717107875993) (lf 1612349146651181126) (lf 3342667)) (node (lf 53328528793629) (lf 15369576645) (lf 139104396091565) (lf 3383707)) (node (lf 100616656707747) (lf 1958095) (lf 136904768684216) (lf 109962437656616)))) (node (node (node (node (lf 4630585349) (lf 139649520484396) (lf 4630585349) (lf 4630585349)) (lf 97318121824421) (lf 8265082710607389065360) (lf 17114710238)) (node (node (lf 927837191354318982) (lf 16913301604) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702697) (lf 139652943691934) (lf 3244337)) (node (lf 7969822190145161560200) (lf 173726729863196) (lf 128108608430249) (lf 3514795)) (node (lf 2617548835) (lf 12101460469257547055112) (lf 110621361578709332567638062) (lf 15033491552))) (node (node (node (lf 581639) (lf 12482953274) (lf 581639) (lf 581639)) (lf 129204227498147) (lf 53332287348809) (lf 3482023)) (node (lf 7674638256168252833928) (lf 417827) (lf 1013431976714698912) (lf 3244349)) (node (lf 88521223397517) (lf 12819292319) (lf 1925227) (lf 3162479)) (node (lf 6778331173) (lf 1925327) (lf 1657386792662171728) (lf 10201194520))) (node (node (node (lf 79791760605864921497911300) (lf 13422420040) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1062944631225090188) (lf 136904298930377) (lf 3391763)) (node (lf 85772108734596) (lf 1396149973036613654) (lf 130307766132933) (lf 3293511)) (node (lf 10805829787) (lf 12752126112) (lf 13429734148749316948012) (lf 3252619)) (node (lf 1368103) (lf 15906611405) (lf 2039929) (lf 10469687324))) (node (node (node (lf 95118293049477) (lf 16643981391) (lf 95118293049477) (lf 95118293049477)) (lf 16040452263) (lf 16980353229) (lf 3522847)) (node (lf 1253401) (lf 16711622825) (lf 128108608413863) (lf 3408215)) (node (lf 53328528777233) (lf 15369543813) (lf 130307497500845) (lf 3539327)) (node (lf 127005875314855) (lf 62128917192781) (lf 8523833403) (lf 125355600674856)))) (node (node (node (node (lf 10000343173) (lf 12214460470) (lf 10000343173) (lf 10000343173)) (lf 128104984289447) (lf 1777861) (lf 140203706269886)) (node (node (lf 3288473609) (lf 136355548954736) (lf 3288473609) (lf 3288473609)) (lf 97318390276241) (lf 53332555800657) (lf 3391797)) (node (lf 50031738724379) (lf 69823216705591) (lf 136904835899593) (lf 3424613)) (node (lf 11476967587) (lf 128107132035269) (lf 140203907735783) (lf 16644104312))) (node (node (node (lf 1630343) (lf 131953878499386) (lf 1630343) (lf 1630343)) (lf 1053944579064422562) (lf 48934106505241) (lf 3211529)) (node (lf 15944596496403) (lf 3691405331) (lf 7181475939) (lf 3277119)) (node (lf 990879889489084556) (lf 105015911309487) (lf 16040960235) (lf 3309935)) (node (lf 6778298373) (lf 7315529805) (lf 1657386792527724592) (lf 131951596797976))) (node (node (node (lf 92919001391241) (lf 125357748158536) (lf 92919001391241) (lf 92919001391241)) (lf 4228259887) (lf 6376104027) (lf 3227927)) (node (lf 30238650343447) (lf 104465954168998) (lf 129757943210148) (lf 3457353)) (node (lf 10671579287) (lf 581699) (lf 132507057873069) (lf 3449251)) (node (lf 56628003282983) (lf 1695823) (lf 25233924184) (lf 131951865233436))) (node (node (node (lf 918828892453707908) (lf 17047347326) (lf 918828892453707908) (lf 918828892453707908)) (lf 26941189365801) (lf 1826911) (lf 3211559)) (node (lf 10330573015638421454868) (lf 1531963) (lf 127558852591782) (lf 3539287)) (node (lf 10805829789) (lf 98530627489893313900199942) (lf 9298240007368015970476) (lf 11275395112)) (node (lf 8486285992611741450374) (lf 62127843385361) (lf 2072796) (lf 139649252048936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22ae21c84470f75 0x22b623284810949 0x22be1fb84670955 0x22c60f2858d09e1) (w 0x22ce071843b0861 0x78427885d305a1 0x14440fb822a916b 0x19243b38694916f)) (q (w 0x22ee3b5869e9173 0x18ba45ec76b0eb5 0x17ea317c0050c62 0x1d5c37448bf88da) (w 0x230600283b10c4e 0xee2461c4770771 0x1d2c39048c58ada 0x1431486268e43))) (q (q (w 0x18943b4864a8c4f 0x17a2314c0050106 0x2c42e648c78a4e 0x232628e82ad045a) (w 0x1c92465c76f0d4d 0x233e38d88cd8ede 0x17aa468c8cb0eb1 0xbce17988d388aa)) (q (w 0x96412a819f047d 0x235619c861a847f 0x175246bc56b09bd 0x235a3a8c6330ea2) (w 0xbdc46348d78a32 0x177c31c876491b3 0x1d642ed48db8d4a 0x237e353863b11bb)))) (q (q (q (w 0x23860c18191012d 0x80a471c2a506ad 0x1d6c2ed48e58342 0x239e34f86338c66) (w 0x18c604186310ca5 0x174c16a46538db2 0x1d3c2ea48e989e2 0x1dac333474f8c76)) (q (w 0x216a34fc1010d3e 0x18e435248eb8882 0x23b60f084f08d4b 0xee2477c5470bf9) (w 0x1d7c37c48f18ae6 0x1aaa479c7730df3 0x23d63b986ab8ebe 0x15d447bc47b0c05))) (q (q (w 0x23c62b088f091f3 0x10ba47dc4870949 0x121c31dc63b0dea 0x23fe466875891fb) (w 0x1db2480c75f0eb9 0x240e38d876d8ede 0x1d0a358c6390d61 0x1c5c38a49058eda)) (q (w 0x241e28385e88e2b 0x230a484c47b0bfd 0x17f4485c5ff0aca 0x243e20f84e2921b) (w 0xb7c171816501e5 0x192c3b486e69223 0x161c489c0830762 0x1dbc33249158b1a))))) (q (q (q (q (w 0x245e07f86a78d4e 0x4923a1c76f0e85 0x232c342491982c6 0x1c4248ec2d51237) (w 0x2486305891f8eda 0x8aa491c5070bcd 0x148c26e49258556 0x24a63c4800c924f)) (q (w 0x137238fc75f0e3d 0x14ac2f8492b86de 0x11742f8492d88a2 0x24c61b784e2925f) (w 0x72427149338a46 0x1e063c0800c926b 0x204249bc5750bf9 0x3249cc29d0556))) (q (q (w 0x10e42ee493b8f3e 0x24fe29f83b8927b 0x43a319c6330e39 0x15bc2fe4941831e) (w 0x12ac31a87129287 0x251e2af83b8928b 0x1c724a4c3330611 0x1d163a2894b8ed6)) (q (w 0x1c724a6c297012d 0x18e4339471d917a 0xfa41f583aa8ce7 0x253e31b86a0917b) (w 0x254614b81f30455 0xb8a4a9c33505b9 0x56c04b495583de 0x7cc4a9495784d6)))) (q (q (q (w 0x2566198809692a7 0x4524adc3390c31 0x13424aec18f08b6 0xacc163495f897a) (w 0xacc47382c692c3 0xa440f6822691cf 0x11442f641ed8382 0x259619c82e092c7)) (q (w 0x17624b3c63312bd 0x18dc3b049698eb6 0x25b62cf861892d7 0x8a24b7c56f0bf5) (w 0x118c2fd497183ee 0x15d426f49738a8e 0x25de2ae83b892eb 0x25a4bcc46d0bfd))) (q (q (w 0x7cc04b497b84e2 0x25fe19682e092fb 0x14ac4c0c2f712c5 0x1c963a187249307) (w 0x1d0e115819d0459 0x261619d833d012d 0x17fa4bbc56d12ed 0xdbc215498788de)) (q (w 0x114c068810e9313 0xbec295892e9317 0xc340ad897a931b 0x183a4bdc1570612) (w 0xcbc4ac498f890e 0xd0c1a28096865f 0x11ec485860292b3 0x264e19f83069323)))))) (q (q (q (q (q (w 0xb824cac6e70761 0x7244ba49978632 0x26662a3860292eb 0x264a4cdc58b0b6d) (w 0x1d742ee49938466 0xc7c16946358c6a 0x267e2e8860e933b 0x16ac13c8273060d)) (q (w 0x145c1c249a18a7e 0x10042df49a38712 0x269e3b48624934b 0x18424d4c4bd099d) (w 0xec24d5c58b090e 0x25a311c6230dca 0x25a136c0b304da 0x1372372c2af0536))) (q (q (w 0xa6404b49ad8ab6 0x26be07880968533 0x138a4d8c5670bf5 0x24c24d9c1cb06ee) (w 0x1d9c32d49b58a12 0x33600280cd0c42 0x57432dc0b3012d 0x193c39e86be936f)) (q (w 0x26e617a83588d7f 0x7524ddc18d0552 0xc220e7c1cf0012 0x1dbc37a41d5865a) (w 0x26f628c85e88deb 0x8324dfc1e10421 0xd416a49c183c2 0x110c2ef49c38066)))) (q (q (q (w 0x271e071888a938b 0x178a4e4c1e105a1 0xfec1cc49cb8892 0x273e11c8256939b) (w 0x19b24e8c37309c5 0x274e3b1866d8e2e 0x4024eac5e301fe 0x14422489cb13a6)) (q (w 0xec431586ea93a7 0x1bae0d882148c57 0xb7a4ebc37509c9 0x41c11149d983de) (w 0x276e28584de820f 0x4124eec1270279 0x147c2f349df80a2 0x278e0ba89de93c3))) (q (q (w 0x19aa4f2c94b0d0d 0x4144f3c68b0e96 0x1ba637483b093d3 0x137a4f5c3fb0955) (w 0x1d7c34449ed8a0a 0x27be38e89a88d13 0x7dc16f49f18bb2 0x27d646885de93e7)) (q (w 0x1a2a31bc6370d15 0x27de2f1896b92d6 0x144c2f349f9841a 0x27f60b1812693f7) (w 0x234a17dc2fb11a5 0x12f427749ff85f2 0x20a501c37d1403 0x18e4337464b8c96))))) (q (q (q (q (w 0x19be3af86688c73 0x27aa4f1c44513c5 0x1d7c38989eb888a 0x22e404146698cd2) (w 0xa4c04b48b9851a 0xdf42794a058546 0x282607182d2940f 0x2582345c94f0d15)) (q (w 0x36c314494f836e 0x115c2f74a0b81be 0x13144604a0d8a4a 0x25143ae4a0f8986) (w 0x25161fd875d8bc6 0xe62508c1f305bd 0xacc16a4a1387fa 0x285e17b85f0942b))) (q (q (w 0x12f44e089e5099d 0x28660eb82e693cb 0xec250dc1b70429 0xf6403d46ef8dde) (w 0x287e4668684943b 0x254a510c29d06a5 0x1bd436d495385d2 0x13e2512c42d1447)) (q (w 0x1d5c3204a278b3e 0x28a6032822a8c83 0x16e2515c0e30201 0x1d5c3654a2d84ba) (w 0x1d9c31080048d97 0x1206240842c8c43 0x68a031c0630455 0x8d41284a2f846a)))) (q (q (q (w 0x150c11d4a318382 0x28d63c480969467 0x137251bc2ab06b1 0xfa42e54a398a36) (w 0x17c05b4a3b87de 0x28fe37a8758947b 0x25a520c5d90862 0x25321a4c3470692)) (q (w 0x6bc3fb4a438552 0xcd404b4a458376 0xf5c49f4a47866e 0x25f249fc5cb0b9a) (w 0x25f617082df01e2 0x14061f783eb0a01 0x832270c1c909c1 0xd6a345c2c70d16))) (q (q (w 0xccc1ab4a4985ea 0x293618c83569497 0x2032527c2b31391 0x1cf43274a51836e) (w 0x1afe35f80828c9f 0xa0c145873d8656 0x364020810e94a7 0xfb41f484b894ab)) (q (w 0x13862b584e094af 0x19e632487670cf1 0x20a0bdc08302f6 0x123448946798cf2) (w 0xbf41ad448f891e 0x296e199861c94b3 0x186252ec1250611 0xf5c2e44a5f8a7e))))))) (q (q (q (q (q (q (w 0x6941294a61879a 0x29962ce861894c7 0x28d2533c239060d 0xf6412a4a35906a) (w 0x9403f4a6987ae 0x17c51e811707b2 0x29ae3b68758804b 0x165437387690e71)) (q (w 0x8dc0d146e78762 0x1ce611a8306846f 0xa561538295012d 0x1aca153c0b312ad) (w 0x1b1435a46b38ede 0x189631280048d6b 0x1972194c6bf0651 0x20a35fc005134e))) (q (q (w 0x38c217464f8c9e 0x269e25e84f092af 0xce41ac4a6d8b16 0x28ce1398a3294df) (w 0x16b2036c03900d9 0xfb424a45ad87de 0x125e1f68496892b 0x80a2d5c3ef0b55)) (q (w 0xf40fe4203807a 0x16a61f785a883fb 0x8020ffc03d03fd 0x9bc4724201807a) (w 0x3d601d80f491cb 0x1052079c03b01e5 0xfa420d441587d2 0x105e1f484168837)))) (q (q (q (w 0x1a220cc3e90831 0xe403340698072 0x1ae01c806a80cf 0x9b24dbc3ed136d) (w 0xcc076426d87de 0x3be01980ee81db 0xdfa201c3e10805 0xdc1c0437f806e)) (q (w 0xe0e01b83828703 0x152029c03100a5 0xc402b40558062 0xda61ae836880af) (w 0x1662248c3e50921 0xf9c2ca459987ce 0x165e1f385968b2b 0x79a0f4c03503d1))) (q (q (w 0xd40f541e7806a 0x257617c895c83d7 0x26724a8c2e912a1 0x15944e7499d8576) (w 0x24be17c892e939f 0x26824bdc09312f5 0xd8450749a187de 0x1b9e1f386e6941f)) (q (w 0x24fa505c0331415 0xbbc4be493f9476 0x16316800492fb 0x20a316c64d0105) (w 0x194404146498c92 0x2a632a80a88107 0x2ea326c6570175 0x19d40aa40bb8cb2))))) (q (q (q (q (w 0x55633b81548ca3 0x66a32ac67d0335 0x1bb41d8419b8cf6 0x195e38184608763) (w 0x1752230c70108c1 0x1d542ea46598ea6 0x66e3b7819a8bab 0x1b7a230c76f08c1)) (q (w 0x1d2c39446758e96 0x19ee3a587488cef 0x1bf233ec7170dc1 0x1c5c05446df8e2e) (w 0x19363b5864c8153 0x195a32ac76b0ca9 0x1d7c36e46578ed6 0x19663af86588dbb))) (q (q (w 0x1a3a349c6c50d25 0x1b1405d468f8d8a 0x55636281548177 0x1cda362c7670da1) (w 0x1d9c32446d18ece 0x1b263b486c88c93 0x1cba370c7690e0d 0x1da431246ed8ed2)) (q (w 0x1bf63b489948c4b 0x197a36ac7570da9 0x1d5c340465f8eae 0x1b5e38786d68d03) (w 0x1b32380c70f0e19 0x1c3c00246cd8e1e 0x20e3878082800b 0x190a1d8c70f0761)))) (q (q (q (w 0x1b0c33146438d86 0x1a6e361869a8cc7 0xdfa35dc6c30d75 0xd7c1c0437f86be) (w 0xe0e1af83828703 0xe021bfc3e306fd 0xf8c1c1438187c6 0x1b0e3c9800c8707)) (q (w 0xe121c3c3eb070d 0xfac1c4438587d6 0x1c0e01e88e48713 0x32383c78b0019) (w 0xbc006470d807e 0x1c3e3c8800c805f 0x268a38bc7930771 0x1e34006472987d6))) (q (q (w 0x1cde3bf800c8e5f 0x323a4c7a70019 0x1df4006474b8f32 0x1d563ca800c8ea7) (w 0x323abc7850019 0x1e8c006475f8ef2 0x1da63cb800c8ecf 0x25ea3b5c79d0019)) (q (w 0x110c4a2476f811a 0x1dfe4a382548efb 0x8cc11a86c3012d 0x1e4615982d08f17) (w 0x1f6a3cbc2b305a5 0xc2a3d3c7c7036e 0x239619780970246 0x1bbc31784c10e9d)))))) (q (q (q (q (q (w 0xa8c47249458906 0x16c05b48e58526 0x251e1a0830680b7 0x25ee15b82b90c4d) (w 0x265621e84490f75 0x23ae4ca88eb0f69 0x2da4cac43910d1 0x110c43549a3881e)) (q (w 0x26544354a7190b2 0x26e614e89b8932b 0xd4450280f105c1 0x18a2539c32d05d6) (w 0x942383c7070e1e 0x57c07a4a7580e6 0x29e60d9821494ef 0x179a53dc0870561))) (q (q (w 0x194c1c14a7d8a1a 0x69c1084a7f87c6 0x1a243a341a783b2 0xa1c2df4a818b7e) (w 0x7740ec8a0a9507 0x14422289cc950b 0x2a2628685e8950f 0x8c600286910461)) (q (w 0x19aa348c3f71225 0x23d43064a8b8cea 0x2a360ee858f05a2 0x852547c68f0dc5) (w 0x2042548c04b0516 0x842549c807118a 0x14410a4a95808a 0x12c0bc8104952f)))) (q (q (q (w 0x120c24589129533 0x2a760eb82109537 0x1d1a54fc4bd09e5 0x78454f46dd8dba) (w 0x18b436a8380953f 0x2a8e2c5860c9543 0x16e2552c37b0729 0x10b2553c67b0b0a)) (q (w 0x2aae3058aa991e6 0x16aa556c36309a1 0x2abe27c84ff04ee 0x137a558c5f71545) (w 0x17dc4c74ab38a0e 0x2ade3a285b8956b 0x2ae621786f50cc9 0x3ca55dc8210771))) (q (q (w 0x2af616f82e302ca 0x6cc2674abf83ae 0x27a64f48a1a9583 0x402561c6770d41) (w 0x2942562c0330062 0xbb42f44a51835e 0x75c06c82e6958f 0xd5419b8a049593)) (q (w 0x2b361768acb86b6 0x2b3e10681d709f5 0x183a1b6c36d1471 0x12fc2674a398646) (w 0x162c3054ad18a92 0x2b5622b89e095a7 0x1dca56bc54f0dd1 0x15d430146598cb2))))) (q (q (q (q (w 0x2b6e3f983b895b3 0x17dc190858f0c19 0x17dc2458a3895bb 0xa2c20080a895bf) (w 0xd843a740a98096 0x5f633c817c95c3 0x5260a381490c1d 0x19e62fb81511471)) (q (w 0x2a235fc6bf01dd 0xf9425440a982f2 0x132c2dc4a3987c2 0xa0c1318267041a) (w 0x2b8e2ba88928997 0x2b961f083e70b79 0x40a242c4850949 0x842573c0330062))) (q (q (w 0x541094ae980a2 0x5dc2554015841a 0x5c40a789d495d7 0x2bbe0d584ce95db) (w 0x2bc619383250c95 0x2032579c0d905c1 0x2b8a57ac8110ace 0x21bc4624ae38ade)) (q (w 0x21d41dc48c59126 0x2be62b3857315ef 0x2bee2b7857915ed 0x2bf602581730209) (w 0x231257fc2850429 0x21f41dc48c595f2 0x2c0e19c82de9603 0x84a582c31d05a5)))) (q (q (q (w 0x65c1094b0783d6 0x6e410a4b09842a 0x2a141694b0b808a 0x1143754b0d85a2) (w 0x2c3e37a84308dd7 0x1e0a577c4c115dd 0x3e41084b119386 0xf841f284a09627)) (q (w 0x5c406f8102962b 0x1e6c4278912962f 0x2c6e05181049633 0x183234cc699051d) (w 0x3bc0814b1d863e 0x2c7e260862681df 0x37c5824b218dd2 0x12fc2664b058576))) (q (q (w 0x994130820c9647 0xb042608750964b 0x5140a884a48583 0x2ca625f8ac0964f) (w 0xc6e18e831b0c59 0xc761768a4706a9 0xaec55a88f51411 0xfdc48a48f5863e)) (q (w 0x24562df85b90802 0x1282595c53b0e9d 0x115c25d49219242 0x9dc0fe4b2d881a) (w 0x2cbe27f84f904ef 0x1c4a598c4870c15 0x288c1cc4b338cde 0x2cd648285b69447)))))))) (q (q (q (q (q (q (q (w 0x2cde39586df0859 0x2ce635786df085d 0x2cee1b486c90c7d 0xe4c00b844700aa) (w 0xaf415f86248727 0xa1c2a889e4857b 0x3743144b3d8366 0x15345944b3f81c2)) (q (w 0xb840fd89ae9653 0x26be1758a4705be 0x4125a0c5d10c19 0x1ab2062c045018a) (w 0x194c1bf4b438cee 0x194e27884ef03be 0x2d161bf86d50dd1 0x1a2e0db82b30d15))) (q (q (w 0xa625a3c2ed0bd5 0x68411d4299855a 0x2d2639c8766855b 0xab25a5c1bf058d) (w 0x101c1ee42ad84de 0x2d36369837e880f 0x159c2fe4b4f8c4a 0x23c641a88f096a3)) (q (w 0x2d4e0e281cd0019 0x279e10a89e70205 0x1caa478c8f10bf9 0x5d407f472b8dbe) (w 0x230e41a88c296ab 0x13c25abc8b11415 0x7842c582d51686 0x2d6e22885e696b3)))) (q (q (q (w 0x2d7641a89770bf9 0x17f42ff85651185 0x2d8622685ea96bf 0x10fc5b1c37d161d) (w 0x11342f34b6581c6 0x2da61438a9696cf 0x11ec3d880c70f99 0x12742194b6b88aa)) (q (w 0x19b436f83990206 0xb5435686af0cea 0x1276222837d01c6 0x1a9e16a86a70201) (w 0x784028849d106d 0xbe417b87b10fd6 0x25e441c88310bd2 0x2d6c56388190566))) (q (q (w 0x1a9c0eb84fe893b 0x2dac2ff4b6d8566 0x20c41c2805116da 0x20643c480e308a2) (w 0x1ec42f38435158e 0x17a417b87eb05f2 0x127641b849d107a 0xe6c10883671509)) (q (w 0x19f431b81011532 0x111435186a10cda 0x253c0db83fb00a2 0x144c41d883f1062) (w 0x20bc41985070a1a 0x6d412f8a0a96d7 0x2a644df82130352 0x232c33686371392))))) (q (q (q (q (w 0x1a9c34e86a30d42 0xacc22281e100a2 0x2db65af88028d4f 0x20cc35382c7035e) (w 0x2dac41e82b3105e 0x1a9e4bc8839093a 0x1c8427885b3099d 0x1a2c34e86a1119a)) (q (w 0x1a2e25e894f036e 0x147c292883b107e 0x20f40f086a71062 0x12744bc883916d6) (w 0x624154835a8d4f 0x5fc4a6835296d7 0xbdc5b5831d148e 0x253659b84ee863b))) (q (q (w 0x266c392c72509dd 0xcf424a4b378b16 0x14fc5b7c6170c32 0x2cdc42285ff1186) (w 0x20c425e83fb06fa 0x20e4290852b1076 0x2d7441f849d12f2 0x211641b85fd0a8e)) (q (w 0x11445a38b3d1031 0x13a442287eb0a62 0x2d7c4018b5d107e 0x211624e88f11076) (w 0x16ec31282670c95 0x3040648b0d15de 0x5e4465894b0e8e 0x1a2435382b302e2)))) (q (q (q (w 0x8544f386850d0e 0x20cc5a3881901c6 0x20dc21d8787105e 0x6cc14385fd0a8e) (w 0x23c441d8b5f1006 0x1fac4ff87b100a2 0x144c41883fb0a2a 0x20e424e8845107a)) (q (w 0x1a9e5ae883f12f2 0xc6426785d31411 0x1a1c1aa88cb1296 0x279c10a816b0d0a) (w 0x75c488478781c6 0x16fc3a6868f041e 0x1a9c2f287871032 0xa1c0d9805107f6))) (q (q (w 0x145428987eb1062 0x23c441d8845107a 0x2d7c2fe88030a8e 0x1ec421d8b5d107e) (w 0x1e2424e883713fe 0x1282107c9791072 0x11444fd449d890e 0x1a9e2a885b88bcb)) (q (w 0x185a3c3c3fb0b79 0x1c942de478988fe 0x20ce23185fe8e4b 0x10b241ec5150bd1) (w 0x6dc4d448458dea 0x23c606389e29187 0x13ba4f3c97916dd 0x14945ad4b37919a)))))) (q (q (q (q (q (w 0x38c21d842e96bb 0x1a46200869096bf 0x244a5b7c5f50c15 0x17cc54d4b718bea) (w 0x2dce2c58aa30c22 0x2b5a4b9c9730b7d 0x17cc5b84ad78a92 0x2dd60d7821496e3)) (q (w 0x2dde55185cf09dd 0x12a248bc9170f2d 0x28141a94b7987f6 0x1cae395843296f7) (w 0x280a5bec1f905cd 0x162c5004a038b16 0x2dfe1be83989403 0xffc5bf86dd0b79))) (q (q (w 0x75c27a46dd809e 0x2e0e1fd899a9703 0x2e162c785891225 0x12342c5837d1555) (w 0x2e260db820c970f 0x17a25c5c97b0e9d 0x2e3e1788b8d8a42 0x6240bf8a4716f5)) (q (w 0x83e107884296f7 0x256a5c8c15905c1 0xbc44634b938b82 0x2e5e1be8430972b) (w 0x13ca5ccc16b06a1 0x2e6e0f089bf071a 0x27922f8c5270be1 0x24fc5964b9d836e)))) (q (q (q (w 0x8c03380ad015e 0x115c20683a30756 0x24fe2868a26815b 0x19dc16a85d309e5) (w 0x10c437f86fb0d62 0x2cb6071843f06fa 0x18a60ee81d90c51 0x40c2df867b0cd5)) (q (w 0x1cf25cfc1790516 0x2de426586090912 0x1c4c504839b0b6e 0x232c31b86750cf6) (w 0x40c332866b0cde 0x14421f83fb173e 0x1a7c4a744cb81c6 0x2e7e0db84d48d3f))) (q (q (w 0x40a5d0c37d0865 0x2e8e0b884891572 0xd4a5d2c08900d1 0xbdc2f54ba78632) (w 0x186a5d5c44d1753 0xbdc4c28355136e 0x13d24dbc2a9052e 0x1c742ef4bad91fe)) (q (w 0x2ec61be842c975f 0x2ece050809d0951 0x2ed604f80a10b7d 0x17f2090c1210265) (w 0x5fc04b41338aba 0x15b43014bb78312 0x189a5dcc47d0adb 0x9742784bbb835a))))) (q (q (q (q (w 0x1a043164bbd84c2 0x45c0ac8112977f 0xbbc07881148227 0x25c617789709783) (w 0x2db245fc547117d 0x15444014b6d862a 0x1c7638e84ce9787 0xda25b6cb6d1085)) (q (w 0xf14310c6210d8e 0x119424184a0978b 0x4b409884aa978f 0x2f2e22385dc9793) (w 0x25c172c0f105c9 0xbd41548297148e 0x2c8625f8b20979b 0x12925e7c3fb0941))) (q (q (w 0x289a5e8c4650906 0x1c742ef4bd3870a 0x3041634bd58ba6 0x68a5ebc1b70572) (w 0x41213ac27104ea 0x25da5ecc051088a 0x55c32d497790f2 0x25342e78aaa82af)) (q (w 0x196e1be8437090e 0xee24a6c02d0019 0x1c3427f4aab8faa 0x24425edc1cb0386) (w 0x13fc01f838508ba 0x117628a85ed03ee 0x45227bc4f7070d 0x45200fc111003e)))) (q (q (q (w 0x11c082406b80d6 0x114c21549118192 0x57c0794bdd81a2 0x2f86032822c97bf) (w 0x185a5f1c53f0b59 0x183a5f2c3ef07da 0x2bc43258be78916 0xcec2d1861897d3)) (q (w 0x2fb6196835297d7 0x285e2958457142d 0x4fa5f7c30f1029 0xdcc1d34bf180e6) (w 0x2f7c170437380ba 0x151c26f4bf38612 0xec01e82e297eb 0x38c39584ee97ef))) (q (q (w 0x16143c44bf986fa 0x17523c4c4ef0866 0x2fee21885d58dbe 0x172a5fec8cf09dd) (w 0xb7a5f1c5cd17c6 0x10b20b2c2e302ca 0xd9c46042e3890e 0x12f45034bff86ca)) (q (w 0x300e1fe84a89803 0x196a602c1f109f5 0xa5c5db465b8b16 0x26a2603c35306aa) (w 0x2d1a604c1bb0aa2 0xcfc16f4c0b88a2 0xcb416f433f83e6 0x2240348950981b))))))) (q (q (q (q (q (q (w 0xe1601f8384981f 0x266a5f9c32d17e5 0x1d162a88c090e8a 0xa5c60780210449) (w 0x16da607c95103e6 0x10742f54c118a8e 0x30562b085fc9827 0x291a60bc50b09fd)) (q (w 0x2d125b5cc0716d6 0x18425a2c4870906 0x35449d4b35966a 0x306632d8886980f) (w 0x24ea60dc1f7182d 0x106260ec1c30396 0x21fc1dc4c1f8796 0xd9c0df84d09843))) (q (q (w 0x17c07a81149847 0x7845964c25810e 0x30a61fd8394984f 0x30ae071843b16a9) (w 0x2f12616c5650bf9 0x2f5c26884cf0192 0x1aa445d894b129e 0x744159819505aa)) (q (w 0x22640d287a510aa 0x2a2c08141d18ffe 0xff40bc83990f4b 0x21563a7871a8fff) (w 0x268a545c1a103fd 0x83c42049a380e6 0xe1e01f83869083 0x1ca21c4c03f0711)))) (q (q (q (w 0xf427b4729807e 0x2f1643c83b889ef 0xee2617c8350771 0x2b8c57a4c31900e) (w 0x2bd62b08af895c7 0x1dba57cc56515f5 0x2be4549476f810e 0x29fe01b8a7e9527)) (q (w 0x11721b6c56906d9 0x148c1b942f185e2 0x2b629280ac86e7 0x2f6a22ec2e9181d) (w 0x21cc58c4afb8a16 0x2e1e2fa8b869633 0x2daa310c35d0c41 0xf945a24b6b85d2))) (q (q (w 0x2a6e1f28a9a968b 0x2bb2017c02f0e0d 0xf942474707888e 0x2bb60198b3e891f) (w 0x1a42314c0350c51 0xf9c5c2469187c2 0x2e1621f8bf8967f 0x1ffa5edc35d17fd)) (q (w 0x2b9448a47ff888a 0x25161f28944922b 0x15ee2bd83b50b05 0x1ffa2c1c35f1689) (w 0xa2c36e47ff809a 0x251657089448dbb 0x8e42af859b0a89 0x15c42af8b0095c3))))) (q (q (q (q (w 0x253c56184f295cb 0x1342561c4bd03c2 0x252c31b86771736 0x78416a86a90d5a) (w 0x2d160db84bd0566 0x186a517c1c1145d 0xbac1704b9b8632 0x12f45d78ac097f3)) (q (w 0x15a42ad8b0097ff 0x6d40d48626981f 0x30d62268b469867 0x40a61bc52512c5) (w 0x157455d4c3980a2 0x30ee41585fd1772 0x94261ec541060d 0x156c26f4c3f8466))) (q (q (w 0x283417c80ac9883 0x5e40258102815b 0x183c133860a941b 0x172c1e785c49887) (w 0x311e2c58ab6988b 0x176a624c333060d 0x19fc0f549019202 0xa0c1b38c4b8c4a)) (q (w 0x8444d484d515de 0x1d6c347894b152e 0x313602889cb0eca 0x313e4e5896b152d) (w 0x314614582831535 0x2aea5eacbd5058d 0xc7c1684c5388ee 0x315e0278a1298ab)))) (q (q (q (w 0x17f462cc3d70bfd 0x31762bb83b898b7 0x15c612a85710efd 0x15c405b83cf0829) (w 0xd34197807304aa 0x1b411a800b0bd2 0x58404b477f8012 0x1a40f6830d18bf)) (q (w 0x243bf81c114ea 0x317a0f6c2350016 0x70453a830d04ea 0xcba3bfc2350016) (w 0x140a53ac00b00e6 0x318629f8c5f870a 0x25644d0c9a118bd 0x30e60718c3892b3))) (q (q (w 0xf3c0448bb7016d 0x14c463083b912b2 0x9442b884d9033a 0x7b43bf806d04aa) (w 0x29d411a800b0012 0x13661598a0883db 0x2a023bfc56318b9 0x7b24acca9707f6)) (q (w 0x7b611a800b11ca 0x275e0e2857713ad 0x15c20f6c1ed0e71 0x58453a800b052a) (w 0x317611a8307061a 0x8d400588e51461 0xb6453b4c5f94ea 0x25c057810f022e)))))) (q (q (q (q (q (w 0xb660b082a704d6 0x268429882f90bd9 0x1dfc0ce833308aa 0x317c16c825504a2) (w 0xc1c1868a7518ba 0x2c0f680d108aa 0x14c45b341ed846a 0x9440ce89a085b3)) (q (w 0x25a4d0c23504aa 0xa9c13584b3016a 0x58400584971342 0x268611a8307061a) (w 0x95e0e2877f04ad 0x11bc19989a105b1 0xc1c53a825718ba 0x7b611a81ed089a))) (q (q (w 0x28c414f8275012d 0x29d40b081ed0382 0x8d40058307061a 0x28c410e81a283db) (w 0x87611a892d0382 0x9d621284210281 0x2c16cc8e504a1 0x109611a830714ea)) (q (w 0xeb41d285130711 0x2bc05a8275075b 0x1144153826b012e 0xe7427d838884d7) (w 0x12f407181d0854f 0x222c3e2889d03c2 0x2cd20e8c82d1132 0x222444d84870b16)))) (q (q (q (w 0x1ff40e8888f1142 0xe2c53b898b0666 0xcbc4d1832d0632 0xee429f82a70a06) (w 0x26441d683f1079e 0x874004825718ba 0x9542a38425033a 0x2c186816104d6)) (q (w 0x8d41838a7504ea 0x230a13ac1ed08a2 0x225c44d89ab1206 0x2c419742a79142) (w 0xeb623784b2873b 0x74444482a7111d 0xe2c196832f00c2 0x125c1d685470632))) (q (q (w 0x9ac12a8275073a 0x29d412b821d084a 0xc1c62e830d02c2 0x2c0048991046a) (w 0x8743fe81ed08a2 0x7b411a830714ea 0x8d418383331322 0x7441a685ea83a3)) (q (w 0x7b422883070bca 0x27bc2ed41d1846a 0x229444b889b03db 0x239412a421d9212) (w 0x95c0e8821d0a8e 0x87653a800b046a 0x8d410e81a505b1 0x239210eca750016))))) (q (q (q (q (w 0x133a135c00b046a 0x9541288547034a 0x87610e873884eb 0x28ba153c9910ff9) (w 0x29d439c439d83e2 0x8d40ce82d8875b 0x1e5a16cc3ad0016 0x264313864f01ca)) (q (w 0xcbc35b86b91056 0x6c2c78317065a 0x174c2e782c70c1a 0x1a944a58275173e) (w 0x1d943ad88cb0eda 0x312445485db0eb2 0x214c44b88a51142 0x15c42a387a110f6))) (q (q (w 0x68c0d2826b04aa 0xa9c39c831905b2 0x7444c8821d073a 0x90417f81950252) (w 0x2c11a83ad04ae 0x3964a588c28037 0x26a20d1c2ed1819 0x53c07f41d1988e)) (q (w 0x95e4b18384843b 0x9ae2a88ab71811 0xfbc1f6861710fd 0xa9e3198c0884eb) (w 0x12da16cc1d71819 0x140a1d6c18b08ea 0x21a2212c3eb07de 0xfac27c45718882)))) (q (q (q (w 0x2864108463387de 0xafc06d82d48d73 0x20b61be88688e73 0x1c6c466889d89e6) (w 0x240e28d893091cb 0x14744b1c2ab1475 0xfb41f7861e9317 0x21e40dd81ec8c3f)) (q (w 0x258e2a389630a4e 0x21c44c8c5110a01 0x78444e49a192c6 0x1c6c46681a31042) (w 0x216444ec8c3097a 0x21c40f688790a4a 0x1fcc0d98547084a 0x68c4e08820884b))) (q (q (w 0x28ec13e85db10f2 0x1c8c4a5868f0eb6 0x109428088711352 0x151c4d087f30366) (w 0x2a4c462823d055a 0x2541db887d15f2 0xc3c41a423d90ea 0xedc4b188c4884b)) (q (w 0x21f443a899110e2 0x23944d44723900e 0x21c442c84bd0376 0x172c43785110a52) (w 0xfa41f782ab1316 0x75c403854710ea 0x7b443847238e46 0x1c8e39187f291cb))))))))) (q (q (q (q (q (q (q (q (w 0x18724b1c0b905a9 0x2be4572498b8672 0x1c8e43a87231323 0x21d24d0c1b70421) (w 0x279443849919322 0x9f456388210c66 0x151c1f483ef0b96 0x21c24d1c8070366)) (q (w 0x8042928859113a 0x1094102850d012a 0xad43a74201900e 0xcb418344258bee) (w 0x1c6c2128841113b 0x21c425e85d71186 0x14345f2887f0402 0x151c43a89911346))) (q (q (w 0x2162100c723047a 0x115422887b9184e 0x21bc4628c0e847b 0x80643a83b70402) (w 0x21f24c8c18f14ad 0x11b425849a395ea 0x27961f483ed086a 0x17624f7c44f1321)) (q (w 0x26a44a5875b132a 0x27944b44a2f90de 0x21c44d48a2f1296 0x201c2c081b30c66) (w 0xecc1f785cb054a 0x21bc2a383b707d2 0x21e439188751346 0xfbc4c549698402)))) (q (q (q (w 0x30e43dc498b87da 0x113c21a816b10d2 0xfa41f684b1096e 0x28be0eb850293cb) (w 0x10b4167838d0421 0x28ee243898f085e 0x21a24f2c46d13c9 0x216453885cf1476)) (q (w 0x252c2878ac109aa 0x21c437a876d0d1e 0x7b43ac87650eb6 0x28ee0d9886b0bb6) (w 0x19b421e87630bbd 0x23924f2c9e510d2 0x28ec4f288590a1e 0x21e44108be510fe))) (q (q (w 0x7b2472c86f0366 0x10b443449e58366 0x9fc142838d1536 0x140c0eb820d0422) (w 0x252c59484d506ca 0x1d943ad86f50d1e 0x21ac53885df0eb2 0x21243c783eb07de)) (q (w 0x2bb251dc1b310b2 0x314577827f050a 0x1a3c4a58a790206 0x1d943ad80510c72) (w 0x113c0b585df0f72 0x21a425884b7087a 0x28ec1d6846d1556 0x2794438850f10b2))))) (q (q (q (q (w 0x2a4c472898b10fe 0xfa41f683b310fa 0x151c42483df076e 0x25a410088790e46) (w 0x8064d1886f10ea 0x91e02882470429 0x21f2391c25d0421 0xca2100c2010bfa)) (q (w 0x83243ac78f07be 0xb3c21748e5835e 0x262e15d8c5492d3 0x18b24d1c1e105ad) (w 0x21a24f2c0550c82 0xbbc4ec4a3b9412 0x33c23d814094e3 0x29d61be8858819f))) (q (q (w 0x2082011c02300cd 0x116c4c84ab7986a 0x18ce283863288b7 0x295a4c8c2b3156d) (w 0x144081816b089a 0x295e22d87b9087e 0x21bc020851f1179 0x2aac063894f01fa)) (q (w 0x115c25c816b0316 0x22ec3368a5710b2 0x282407186a90d5e 0x1ee44c88c351042) (w 0xfa41f683b308b6 0x21c245ec869076e 0x1aac3b985e51356 0x1aae10082b31412)))) (q (q (q (w 0x21a455a8bf31081 0x1aac60588209323 0x21a445e886b04ea 0x9f40b5835a8d57) (w 0x1a3c38a8a1b16f2 0xbb44c887770eea 0x10ec07b84870bae 0x21c4319886f00a2)) (q (w 0x21ac35588590cb6 0x9d41008869117a 0x283406486288eeb 0x253c5eb89a1162e) (w 0x1abc45d86370cda 0x282407186a90d5a 0x21bc3ba88210566 0x196c02888710c66))) (q (q (w 0xf7c21d86ab10b2 0x21a413a82011092 0x1ee2355c8bd10d6 0x1aae355877593fe) (w 0x21ba0fec1a103f9 0x2d6442c84bd13c2 0x22f60718201184e 0x21c428181fd060d)) (q (w 0xc7c4208869117a 0xfbc5a388210566 0x175c10283eb012a 0x22f6355831904ea) (w 0x264616a891b0421 0x24c4f0c0f305c1 0x13040cd4a5781ee 0x1aac18c8a568337)))))) (q (q (q (q (q (w 0x28bc4c846ab85da 0x21c4319886f036e 0xfbc43480e3047a 0x8f641082b307d6) (w 0x8f4028845110b1 0x8f63ba88bd0d56 0x21f2319c82d10b1 0x7aa355c5470c06)) (q (w 0x6842814775977e 0x2f52416c3eb07de 0x1adc18b48bd836e 0x2bbc5eb86271323) (w 0x180c56c854710de 0x90443e88490f1e 0x28be094887d08f6 0x28bc3dc8185019d))) (q (q (w 0x4943c5800f00ee 0xbfc3c980930116 0x1a9419683070612 0x176c3ad894b0eca) (w 0x3e11e887910fa 0x1bc30185470491 0x12a431383f70c8e 0x1c1c24581710182)) (q (w 0x1e3c375804b10ea 0x1c54349887d1092 0x83413182150ec6 0x1d9434781af050e) (w 0x80411e88790bb6 0x33e0c2835080df 0x154c5b9424985d6 0x21c42c581df0b72)))) (q (q (q (w 0x1ee4025806f105a 0x11ec43589950492 0x8540928129075a 0xa1c0d78195041a) (w 0x3c40382b10476 0x1d843b6868f0cf6 0x8bc2ed87590eca 0xcb443f8309060e)) (q (w 0xfb41f782ff14b6 0x24c04583b707d2 0x21243c783df012a 0x8f443c82050b5e) (w 0x3e164887d0402 0x189c1e380a90c59 0x2e7c5778c4d0c42 0x2f5c16380c90d56))) (q (q (w 0xf7c56c886f036e 0x21e410088490f1e 0x21ac56f847b047a 0xc3c5558807075a) (w 0xfb41d98311056a 0xb2443e83b707d2 0x252c3b286a50ec6 0x1d643b68add0eb6)) (q (w 0x3c41a85710bc6 0x21fc100823d10f2 0xc4441a406f97ca 0x23e443740a9801e) (w 0xc3c40382c7036e 0x93c0a0423b856a 0xc641a8847b0c06 0x2f44038869156a))))) (q (q (q (q (w 0x1db4352823b061e 0x26542ec87590eca 0x2aac1d6818510d6 0x1bc3dc82eb0152) (w 0xfb41d98be510fe 0x8f443c83b707d2 0x3e007883510fa 0x21a424389ef10d5)) (q (w 0x1db451d860f0f72 0x17dc2ed87591196 0x21e45f2887f063e 0x3c41082b3047a) (w 0x21bc2ba880680df 0x1a944a780a9862a 0x208443e85db0eca 0x8ee11e8879001e))) (q (q (w 0x1df43108995115d 0x1e3c5cf8aef025a 0x21ac11e88790402 0x8ec05480cb0186) (w 0x2aac41985fd0a8e 0x1d8c38a875b1296 0x21f41db83b30bb6 0x24244f7823d10f2)) (q (w 0x12c31440a990fa 0x2f5c5c48b0b1436 0x9f4158893710de 0x28ec18c832706a6) (w 0x22c05487b905fa 0x16bc42483df012a 0x1d6446582b3040a 0x176c3b2868f0d4a)))) (q (q (q (w 0x1bc6178a5b10fe 0xfbc1f683b70766 0x3c410820110fa 0x1292007c23d10f2) (w 0x29b2037c131025a 0x187443f408b83c2 0xfb41f78319063e 0x2a631482d4812b)) (q (w 0x13e2007c00f0fe5 0xfac1f788710a2a 0x8f64f9800e8477 0x92600782e905bd) (w 0xdf442c83730d85 0x3c1f583e910d2 0x75c4d384f510de 0x27643ac88cd0492))) (q (q (w 0xba411e88710b16 0x80430f887f001e 0x201c0c289b8847b 0x3c188830f0faa) (w 0x92451d87b88493 0x1d6446582bb012a 0x1b6204ac23d1042 0x2424092423d8c5e)) (q (w 0x20d4184887d0126 0x1aec18b4093812a 0x13340d68bda812b 0x26643c783df099e) (w 0x142c28b886f10b2 0x118c3c881d70a02 0x3ac07486910942 0xcb4217858f1042))))))) (q (q (q (q (q (q (w 0x17cc2fa861110e2 0x121c4d588350b9e 0x21ac4ca8ab5131e 0x21f400788490f1e) (w 0x1d643b686f51196 0x1d8c38a875b1296 0x92610080930632 0x232c4f784d90f71)) (q (w 0x24c12483190eb2 0xeb418887d4849f 0x20d443e83ed07d2 0x9241278821065a) (w 0x2baa049c8690126 0x24c13a42498802 0x93e05085bc8127 0x17dc3ac876d1639))) (q (q (w 0xbdc41e88710b16 0x24c43c8275001e 0x18cc50043738402 0x2e3c563886f0a56) (w 0x20f443883731042 0x2334007820105ee 0x24c43c82750eb2 0x17a410f835286e7)) (q (w 0x20d400781a3065a 0x68e049887906e6 0x3c2958a7509dd 0x9d42c58759119a) (w 0xdce100809310f2 0x116c42c8b650f71 0x1d640078869142e 0x68c410809310f2)))) (q (q (q (w 0x21641b989808347 0x3c598865b0b9e 0x21ac2c587590eda 0x21e413a82010346) (w 0x3c17b88690126 0x21e411d809310f2 0x304a049c00f0126 0x21f42ff800f05ee)) (q (w 0x68e2438b38801f 0x3c43c80931395 0x113c22587b910b2 0xfa41f6846d0962) (w 0x24c49e420190fa 0x21a4007887910d6 0x24243f0400f8402 0x11ec23b8aaa8127))) (q (q (w 0x1f8c23c8b008403 0x12a213ac2010477 0x22921b9c4a5077a 0x20221d6c7e108f6) (w 0x22821d9c8830aea 0xede44d881515c2 0x2b8c40a856b1141 0xf1e06c897e877b)) (q (w 0x8aa1efc3111081 0x21021f4c0b1016a 0x3c1dc43eb861e 0xfb6007890c8773) (w 0x316c2fe85651841 0x25e007809687df 0x2382197c00f065d 0x3c372445b801e))))) (q (q (q (q (w 0xa5600782948963 0x2612280c00f12f9 0x3c1a44571801e 0x187e0078a468693) (w 0x2812319c00f14e5 0x3c5654647801e 0xa6600782988d27 0x2b32355c00f135d)) (q (w 0x3c5db46c3801e 0x1c1e00789b68dcb 0x2daa3c5c00f16f5 0x3c18e478f801e) (w 0x1e4e0078bcc863b 0x6a0abc00f02ad 0x3c3bf401b801e 0x1ee6007890a8eff))) (q (q (w 0xee2007c00f1485 0x117c24847d586ea 0x29443f344918956 0x15e456d47f3948a) (w 0x1f1a403c7e70aca 0x11dc1dc48219212 0x20d618c82dc905b 0x40a424c15316f1)) (q (w 0x11442f54859829e 0x17f42ae8a9290d3 0x11d43f2486b8b5e 0x2fcc1ef486f9122) (w 0x1b0e3c586c290e3 0x10aa3c5c8330949 0x316c5e2437186e2 0xdd42bb84e69067)))) (q (q (q (w 0x21e62ce83b890eb 0x1f8a43ec5790771 0x2f7c173487f8622 0x23863ea84e29123) (w 0x180a485c5650771 0xd04173490d8f72 0x2606231877c92fb 0x8be181822f04a1)) (q (w 0x1ca6281872909f5 0x45a030c061012d 0x1134491405980b2 0x2fdc1a48500930b) (w 0x26560fc84fe8693 0xd224ccc0b50b89 0x141c27f434985de 0x202e485880a9357))) (q (q (w 0x242e0c68181012d 0x26be1bb81cd09c9 0x26de0fb87930455 0xee23c9c1f70f25) (w 0xd43ba447d88fa 0xd264dd83488eeb 0x27e24f7c1d713f1 0x2a4a502c1d704fa)) (q (w 0x2a82517c55d0b5e 0x1b5c3414a3b87c6 0x290e0bb8c028daf 0x332522c14f085d) (w 0x1d642ec4a478172 0x296e243888894af 0xb9c183826f03fd 0xb9c0d0830683ff)))))) (q (q (q (q (q (w 0x18601c80608343 0xee2539ca3f085d 0xdc2194a758aba 0x6840ff4aa18066) (w 0xd7c171884a8343 0xb8e5d9821483ff 0xb7c545c26f1515 0x11543f04ab5860e)) (q (w 0x15ac14a8258956f 0x211642287589597 0x177231ac6350ee5 0x21142ec4acd94e6) (w 0x1c543b1484586fa 0x189433f81e695b3 0x121c21c842e95c3 0x2bae05384a895c7))) (q (q (w 0x2cd624384391599 0x24aa59cc3c50c41 0x146c1d14b598a36 0x22b44894b6586de) (w 0x156c1dc48ad86e6 0xdb65ac836d16d7 0x1f425bdcbb30425 0x2e3e3ee87df0cb6)) (q (w 0x1caa5dbc63b0d09 0x1cae600843706fa 0x24ea32cc65915a5 0x148c1d44bbf81a6) (w 0x2f360328bc586de 0x7dc2858afb12e1 0x13c42e78ad292e3 0x1d825f2c8cd0eda)))) (q (q (q (w 0x181c2784bf78cea 0x28c5754c038ea2 0x302e2ae8ada95d7 0x13fc27c819d04ed) (w 0x8f611e838084ef 0x1c72014c02906f1 0xb5a38ec5dd0b9e 0x15216bc033006a)) (q (w 0x2d041684c13802a 0x30be0f089a69683 0x492523c1d9148d 0x162c5f2412582c2) (w 0x1d041fc863082c3 0xfe634885950dce 0xc32373c7b911ed 0x180a092c307024a))) (q (q (w 0x293a186c82d10fa 0x10dc5e7474191a2 0x1d042ed47b9890e 0x1aa44a584d08e83) (w 0x2f3e1488c3e90fb 0x2f960e381c10ead 0x1f5a135c58b04d5 0x10e44444b8f971e)) (q (w 0xe2627483889873 0x30fe0e081f1044d 0x162c466876d16ed 0x30862ae8c2096ef) (w 0x1352623c04f0c51 0x183a626c3c30792 0x180a62ac5f50906 0x29d42fe4c5d8af2))))) (q (q (q (q (w 0x1041134c5f9772 0x318e5d9810298c3 0x8fa379c6430de5 0x29a41ec8a6104e6) (w 0xf662b585cc847f 0x267a530c1cd1595 0x15440e848f391e6 0xd842774a698366)) (q (w 0x18d45514acb86be 0x140c1bd8a409547 0x319e02f811698cb 0x17f2247c3f5091d) (w 0x15742d6497792ee 0x84a634c5cb0b9a 0xd842664c6b80a2 0x2c245834c6d86ba))) (q (q (w 0x17f462d8a74960f 0x2aee2bc8aba94eb 0x30c2584c47118b9 0x15040924c6f8ae6) (w 0x159455d4c718afa 0x2b2656481029577 0x16e42de83bf0805 0x7f613781fc98e7)) (q (w 0x303a014c3d50051 0x15bc57243d58ace 0xef626383bc8adf 0x24d2056ca170159) (w 0xdc51d49358a16 0x28ee0038a60942f 0x2a32530c3611641 0x3845d14a8d864a)))) (q (q (q (w 0x26de17489b695cb 0x22b21fcc3e707f1 0x10ec57248ad9472 0x29a61438a6895cb) (w 0x25d236bc6d706fd 0x267c16949758a16 0x1db4465814d0296 0x163c0ee8b408297)) (q (w 0xb4a0a6c76d1196 0x2c860a281490ba2 0xd741b084d11099 0xdc01a84f2909b) (w 0x1b9e37387a89683 0x162079c15901e5 0x124623405981a6 0x13744ca894c8093))) (q (q (w 0x13ba4cac50513da 0x34c1b84ba38b16 0x238662088e086e3 0x2206222843f1101) (w 0x179a607c44d14f9 0x1bd45d84c478a4e 0x31de014842a98eb 0x222263cc0d50281)) (q (w 0x28244444c7b81c6 0x31fe0718b0e98fb 0x243a640c4c309dd 0x216a641c50704ee) (w 0x220442e88810876 0x22062b484dc90bb 0x1f72642c1db0421 0x321e3eb87cb184e)))))))) (q (q (q (q (q (q (q (w 0x179a644c2bb1411 0x2d0c5014c8b8a2a 0x28244798b5e991b 0x70c38641a38346) (w 0x2d6e28f8b5a91e7 0x1044a58aad0751 0x19c0108930955b 0xdbc1d483a30162)) (q (w 0x68a010c4510a3e 0x19e071843b090e 0x282a0d1c43b11f5 0xb4416981e503c6) (w 0x23ee59b87588753 0x2c02498c0070ebd 0x10f42ec43b7876e 0x2d7e00d8800966f))) (q (q (w 0x872647c5430559 0x58c24a421d828e 0x1f8c239888e9923 0x324e0d9820c88e7) (w 0x16a264ac7470b75 0xb7a139c54304e6 0x1e941cb45a98682 0x27245a18a9e872f)) (q (w 0x23142ae88928f4b 0xad440c48c595ea 0x23fc2ef4af58566 0x2d0e2c28c2e91ff) (w 0x245a64bc5cf099d 0x1574408491781c6 0x139264ccaf91526 0x6fc5dd4c9b8efe)))) (q (q (q (w 0x11fc2c28b849777 0x2e5e36f8b96993b 0x228264fc37d18fd 0x30a442343d587aa) (w 0x186a423c35f06ba 0x15fa614c619193a 0x30ac4444c9d87ae 0x19dc36f87889943)) (q (w 0x2202357c6ad0d5e 0x11c1cb46df8faa 0x158c26f439786ce 0x220657c85fc8f13) (w 0x2be643289b51135 0x23fe21e88ff1801 0x1e5a42cc14710b1 0x14741ec415182a2))) (q (q (w 0x184412f8b7087b3 0x7844744ca38c16 0x329646688cb0b16 0x285a649c2871925) (w 0x329e217842d01d6 0x280a654c68f1381 0x16cc4e048cf919e 0x121c4ab4a03985e)) (q (w 0xee2656c43b1957 0x161c6404caf86d6 0x320624384328b0f 0x1862658c4110b95) (w 0x1bc2659c30704e6 0xe3426846f18d96 0x6dc25e8ac3137e 0x253c35087210c6e))))) (q (q (q (q (w 0x2242088be28e43 0x2ff446140af815e 0x2c140544411897a 0x236c4a740a98576) (w 0x2b0e59c84d091b7 0x842582c41f1245 0x194259ccc01143e 0x122408d84330df2)) (q (w 0x19460638c2a8237 0x40e02681790205 0x2c7237cc47f1741 0x1a3c54e4b1d8bee) (w 0x2e861458212953b 0x77c27a4be3809e 0x14fc2814bfd8b1a 0x31c2fe85ff04ea))) (q (q (w 0x73c0ce8728996b 0x277623789dc839f 0x22945b0834d10fe 0x32de199833d1082) (w 0x148c5e689b311e5 0x25e465b48f39266 0x27740b184b4996f 0x21fc0c5846f027a)) (q (w 0x112c2f28cb31082 0x27764bc8cb7114a 0x2d7465bc9791149 0x31ec16a49dd93ba) (w 0x253c0f0869d1196 0x1f0c44b87fd1136 0x14ac41589ff0566 0x32dc56a85e516ce)))) (q (q (q (w 0x27764bc89dd017a 0xb54168814f01d9 0x2b560c6835a81db 0x1aa3d2c37d0f49) (w 0x2aa4309401f803e 0xd4c0c6832e80d7 0xa2c327461386b6 0xdac5ee4aa98506)) (q (w 0x166c2e24b6788f2 0x29c10a4bdd8a1e 0x32de0bc804b0956 0x8f2123c245048d) (w 0x8f6217842d01ba 0x31e265cc0d10281 0xcdc0074c7980ee 0xd4a65dc35b06aa))) (q (q (w 0x5b407f4cbd8536 0x27d4504416d81be 0x536192814c997f 0xc1a375c2870dd5) (w 0x11ec4d84cc1833e 0x330e28c8ac69363 0xcba662c2f50c25 0x242444d4cc7855e)) (q (w 0xd54663835a9993 0x1b941978cbc998f 0x1b0a372ccc70312 0xa8c19746c385da) (w 0x1e4265ec35b06aa 0x2eec5684ccb83d2 0x19417a822c9777 0x2f362298bcc845b)))))) (q (q (q (q (q (w 0x426485810912a5 0x5bc59f8ca30b79 0x121c23384a91486 0x290e1fd8bc70f72) (w 0x2eee3168bbb1225 0x1f7418a83ed101d 0x16fa3eec89b1992 0xbf2407c4010516)) (q (w 0xccc52f489b913a 0x109c21481169993 0x10a64858632884f 0x333631989931215) (w 0xd5a667c2790b59 0x24641844cd18556 0xaa41974cd38c36 0x335617a861306aa))) (q (q (w 0xb9a66bc0f117f1 0x28d401d803d065a 0x1e14047808d010a 0x33662bc87168f0b) (w 0x1c18889090ea5 0x1e163c287a30016 0x1c3b484390f29 0x336e3d189790016)) (q (w 0x1c5a66ec5ff0f45 0x6140874cdf985a 0x338601c803b01a2 0x1e8c3c0847719bd) (w 0x33843a9831519ba 0x1c5a66fc00b000e 0x11dc50e89cf939e 0x336250ec085000e)))) (q (q (q (w 0x1e0450e86030aca 0x1c4b08315034a 0x17743b286a50016 0x2876094878519b6) (w 0x27523c5c16b0f15 0x1f266cc0df02e2 0xf6e1ed87170aca 0x17743ac80e311f9)) (q (w 0x186a38bc78519b6 0x232c26c8319092a 0x1e1466d85dd0eb2 0x24c438b8749011a) (w 0x2c003876919be 0x23f60648b4a8e2f 0x1e1238bc7170f29 0x5e46314b4b9956))) (q (q (w 0x2d2c5cd874898c7 0x1bd4071842f08fe 0x336c49885dd0eb2 0x2c00387690f0a) (w 0x17743ac88cb09b2 0x2c3c28cdb1262 0x2d2e02889be9263 0x23da3cac9310f29)) (q (w 0x61423d8cb907b6 0x22021edc085000e 0x28d450e8bc907f6 0x1d4c18a83110f02) (w 0x23c046808507b6 0x1e3400580070ed2 0x1c5438b879508a6 0x1e8c66d85dd0ec6))))) (q (q (q (q (w 0x27e404f8210811b 0xf461e88418811f 0x1d4c1edc9870f45 0x1c494808d0622) (w 0x113c4a047178016 0xe401d80c70ef2 0xa7417e4779817a 0x2323c6c35706aa)) (q (w 0x1ec4e743db87b6 0x1e8c3c081a51612 0x1d4c3bc831512c2 0x214005800707b6) (w 0x17743b286a5011a 0x23638b878519b6 0xf6e155851d0b99 0xf401c82f71249))) (q (q (w 0x1c5e046879f0a4e 0x1e7a3bcc5fd0f45 0x1e7a3c0c08d13fe 0x74a3cac08d1756) (w 0x8a40058007171a 0x1e7c17b822b053a 0x74e01e8039011a 0x1e7c01f803d1355)) (q (w 0xf5c66e4229811a 0x241c3ee47a38ef2 0x14ce27485329103 0x1f72286c50d0fb9) (w 0x22dc3ee45058a0a 0xe1e2748386916f 0x14ba296c4e90a59 0x13a42d6452f89d2)))) (q (q (q (w 0x167e2cf87dc8b5b 0x1f7227cc4f90fb9 0x13ec3ee44ff89fe 0x13f627e87dc89f7) (w 0x80a281c5030fb9 0x13a4381420389d2 0x143e28787dc8e07 0x1f72284c5090fb9)) (q (w 0x145c3ee45138a26 0x145628a87dc8a2f 0x1f72285c50b0fb9 0x141c3ee45118a22) (w 0x14c627485308a0f 0x1f720fbc1f70fb9 0x16943ee459b8b36 0x169e2d387dc8b4b))) (q (q (w 0x1f722d0c5a10fb9 0x7c43ee41f983f2 0x7d60fa87dc83e3 0x1f720fdc1fb0fb9) (w 0x26d43ee49079246 0x249651387dc9247 0x1f72494cacf0fb9 0x1aac3ee49319566)) (q (w 0x250659787dc8d57 0x1f7249fc93f0fb9 0x25b43ee483d907a 0x17962f287dc92db) (w 0x1f724c3c9ed0fb9 0x2abc3ee49ab96fa 0xbc617887dc936b 0x1f724e7cbd30fb9))))))) (q (q (q (q (q (q (w 0x305c3ee49ed95f6 0xe761ce87dc943b 0x1f72513c4e91515 0x26dc3ee47298e52) (w 0x24d649a87dc936f 0x1f724f9c9f30fb9 0x9dc3ee47938f26 0x68627481a084ef)) (q (w 0x2ad24b8c9710fb9 0x13a45c74a3589d2 0x2abe61f87dc9517 0x1f724bac9750fb9) (w 0x31943ee4ab39836 0x27ee4fd87dc956b 0x1f72567cc050fb9 0x303c3ee4995932a))) (q (q (w 0x2c262748c6895f7 0x1f7253eca7d0fb9 0x322c3ee4b2f9906 0x2e3e2748c8696fb) (w 0x1f725cdc4e91965 0x276c3ee4b05960a 0x26164c287dc93b7 0x1f725d5ccb50fb9)) (q (w 0x2a243ee41cf839e 0x2f265ee87dc9513 0x2ba139c4e904e5 0x13a466740af89d2) (w 0x1e6411487dc89d3 0x1c5e38b879c8453 0x27723ccc08d0f3d 0x1e763c282c9011a)))) (q (q (q (w 0x22c2a380e50e4d 0x82045c7850ef2 0xec01c895d007e 0x22c2f247798f32) (w 0x1e743a487790e96 0x1e64003800b0e6e 0x10ac23787528117 0x10fc34f80bd018e)) (q (w 0x1d2c1bc875501c6 0x1cbc02887850f46 0x25743af87370116 0x1c3cc803b0072) (w 0x309c3aa43798016 0x22c3978379130a 0x25743af87370f0a 0x1c3cc803b0072))) (q (q (w 0x309c57d408b8016 0x25743af87370f0a 0x2b4397803b0072 0xfc3cc808b0ed6) (w 0x1c3aa800b000e 0x1e6422687950016 0x1da421b87548077 0x22e00580070076)) (q (w 0x1a7a056c9ff0ebd 0x309c07182291756 0x1e1401f803d00a2 0x1d9c04587550e6e) (w 0x1e64056800b000e 0xb52045c00b000e 0xd8c15981b710fa 0x78425e841b074a))))) (q (q (q (q (w 0x38c3a585e516ba 0xe43c0875f0042 0xec3d18085007e 0x11443c287550e6e) (w 0x2c003808b0e5e 0x145427f40398f32 0xe43cc803f007a 0xfe32d8754807b)) (q (w 0xba042c1d30071 0x5d4615811b017e 0x21045bf8753008e 0xccc33286db1212) (w 0x78c63f87670632 0xdf461487ff03ca 0x1d243aa80e3165a 0x1d2c25e8785011a))) (q (q (w 0x1c5c1fd803d0a42 0x1da4295872f088a 0xe43c0875f0076 0x2143cc800b000e) (w 0x14ac397803d007e 0xec3b48717010a 0xe43cc800b000e 0x2dda005c00d000f)) (q (w 0xdf45b180d9106a 0xbe14385b8801b 0x129201cc0c716a9 0x209a01dc48b0292) (w 0xfe3e5803d9876 0x1f2a023c0330d7d 0x138a042c81916be 0x9bc214408b8a0e)))) (q (q (q (w 0x16a461e8947055a 0x25f2046c00705d6 0x251c61e82ad17be 0x292a046c08d03aa) (w 0x2282056c00708b6 0x30f404682411526 0x52600782fc811b 0x2b612682330159)) (q (w 0x22a0e9cc5b15ed 0x8a62bd8a33033e 0xf4c11480ad1921 0x25246248b9b15ee) (w 0x297c30c81d30c36 0x32444a440ad8666 0xd540a483568453 0x8a422784af0293))) (q (q (w 0x234056894902c6 0x522114c0070666 0x10ac48c813501a2 0x2bdc1eb83d30452) (w 0x2b44a48a5f02c6 0x186c0038333011a 0x1c04b408d8666 0x2b6003832e812f)) (q (w 0x9b209ac0070961 0x1c14a4149800e 0x93600385008453 0x187a136c0070ae1) (w 0x1c319426f800e 0xcbe0038646852b 0xa621bcc0070d25 0x1c3554299800e)))))) (q (q (q (q (q (w 0x10a60038b5287a7 0x1e3a21bc0070e0d 0x1c4e7445b800e 0xc76003831c895f) (w 0x3a0abc00702ad 0x1c4db400f800e 0x1406003890a8963 0x2652290c0070f25)) (q (w 0x1c3094571800e 0x16a6003894c8af7 0x331a309c0071989 0x1c372461f800e) (w 0x191e00386c28c67 0x422349c0071979 0x1c6664109800e 0x1afe0038cd48d57))) (q (q (w 0x20fa003c0071975 0x11dc57b408d811a 0x227c4ff87be8d87 0x1c1e4bc888c8dcb) (w 0x227441380671109 0x325c4c747178e0e 0x1d643ad876d1296 0x1b940dd8885127a)) (q (w 0x231464c87070e2e 0x150461e83191142 0x20fc0e988a30a8e 0x6c092408d811a) (w 0x2344504125846a 0x1b961548a3c83a7 0x1a4c2bd8181065d 0x97c04f89e48af7)))) (q (q (q (w 0x293c0a789c11342 0x27e0f082b305aa 0x209a38bc4871109 0x1cde44280e3158e) (w 0x2c623a5c04d1425 0x1bda3a9c46508ce 0x2c64240811f0cae 0x47e3a984a307e6)) (q (w 0x17dc190859300d5 0x16444cb806a8643 0x1b6c388874b023e 0xdf419085f702ea) (w 0x25fc41f871718ea 0x2884187881080d7 0x1f7c03588a30672 0x14544bf845b107e))) (q (q (w 0x3840718737104e 0x22143df8861111a 0x10d422a8451089a 0x1ae17b80d91752) (w 0x2e3208fc33319a5 0xbdc41e432185ee 0x128e071899c8903 0x27ca32bc0f1012d)) (q (w 0x29ac2ed46db85de 0x3238bc58b163a 0x23342c5837d1702 0x1d2e14388e48e6f) (w 0xd541ad82af04dd 0xbac537475385d6 0xd2619c83488ebf 0x1da64f9805f04dd))))) (q (q (q (q (w 0x1d4c1a983350a01 0x1e062fb8aa28ef3 0x1c5f6826902ad 0x55e196830703aa) (w 0x13fa3c2c0ad0611 0x5cc505478f870a 0x1e423c9c1050202 0x1e56192858f145a)) (q (w 0x23ca3ccc5010229 0xcd4126479d88a6 0x93219ac501031a 0x45c126c05f04de) (w 0xbd420e8423066a 0x108e39b8a56883b 0x20b23cfc8c50bf9 0x1e8e2fe85ff187a))) (q (q (w 0x1f760eb889103a9 0x24aa0abc2e902ad 0x144427e48118a12 0x202c18987d889fb) (w 0x30b42ae8c711072 0x17fc416856118b6 0x157644789090bfa 0x1de40c0c1810269)) (q (w 0x7e078801e8ef3 0x13fa3ecc2f51451 0xe245e6480b83ae 0x33e17a80ce9033) (w 0x12c241ac5130bd9 0x140241cc51700ca 0x6341e9487d97d6 0x223e0c68c66911b)))) (q (q (q (w 0xb7a448c52313a1 0x1bc420148e584de 0x2f82201c3bb06d2 0x1da445b46f18a52) (w 0x7cc08389528ed3 0xa4404b41078a02 0x10fc5bf4291853e 0x22e582808a853f)) (q (w 0x259c4df838d153d 0x28c34b828e916f 0x87610e8be68d2f 0x1372479c3ef102d) (w 0x242e27c89b50a7e 0x13ba48cc5e50709 0x219a495c3e307ce 0x10f45d84947885a))) (q (q (w 0x253646688dc9293 0x10e4433492b9256 0x252451f8b3692bb 0x25f642b88671293) (w 0x159e5ac856710f5 0x20140e681c50e1d 0x249c27287f1050e 0x19ec2de85b70a8e)) (q (w 0x159c43985db0ec2 0x21b41f383e106de 0xf944be892b097a 0x242409787d28acf) (w 0xf941f084a11472 0xf8c4a3412f90f6 0x4bc38886f507ca 0x1c3e4bc855c825f)))))))))) (q (q (q (q (q (q (w 0x219a097c87b025e 0x1f4e097855d0876 0x1fc443688bf0821 0xf9c1f1852b0a3e) (w 0x1f4c2f3856710ee 0x159c43b887b0f6e 0x10423e9c12f086a 0x24bc28f886d11de)) (q (w 0xf8c3e9898d0fe2 0x159c43b887b07ce 0x159c17c887687cf 0x10462b3887711a6) (w 0x10443db843f10cd 0x4be09783e710ae 0x20f21f3cc350ab9 0x2a1a208c2f7025e))) (q (q (w 0x1574433885d144a 0x144c439885716c2 0x1edc1f283e30a1a 0x10443f8812f13fe) (w 0x115e22b855c8a27 0x1792289c5130bd1 0x288c219412f825e 0xf8c1f0843f01c6)) (q (w 0x215c028881f07ca 0x1edc20887f1025e 0x144c176886713fe 0xf865fb85de825f) (w 0x184a1f1c1c913b5 0x257458a43e58556 0x21dc2ed87630e2a 0x11b42ae8463025e)))) (q (q (q (w 0x112c2ae412f8bfe 0x62e0c5855c8823 0x1572225c44d0ab9 0x113c2ae444d88da) (w 0x11b623a855c889f 0x15720c3c1870ab9 0x10142ae446f88de 0x11c6238855c880b)) (q (w 0x1572235c46b0ab9 0x124c2ae44098812 0x124e256855c88eb 0x1572206c40d0ab9) (w 0x104c2ae440f881e 0x102e205855c8827 0x157222cc4590ab9 0x60c2ae418f831e))) (q (q (w 0x6460c8855c8307 0x1572256c4bb0ab9 0x12dc2ae44b5896a 0x12ce259855c896f) (w 0x125225cc4b90ab9 0x126420a44958932 0x106e24c841a882b 0x64a20bc499082d)) (q (w 0x114c1b841938932 0x126628e84e086e3 0x1b92003c2e9000d 0xbd444744bb831a) (w 0x144e0ad8b9089c3 0x1de2081c4450205 0xbd43b4455d85d6 0x41e17a81068acf))))) (q (q (q (q (w 0x2c82372c03515c1 0x51c0bd4769828e 0x46e0b7811a8ef3 0x1ede22c818f0959) (w 0x25c09a85a10b95 0x12be28684ae8fa7 0x21ea3f8c40d0b99 0x11ac256412f825e)) (q (w 0x207e56c84a4900b 0xe6a41ec2ab06a5 0x13ca1f0c3fb07c2 0x1d4a166c5d3059a) (w 0x4a406b455d8aba 0x215e0488a7a81af 0x2d2a42ec287189d 0x4bc50548679236))) (q (q (w 0x21ce0978a0e90db 0x18b243bc12f14a5 0x4bc374462d825e 0x21ee0978a848dd3) (w 0x20a324c12f0c91 0x4bc3254083825e 0x193e097864e8c97 0x1bba318c12f0c61)) (q (w 0x4bc37e46ef825e 0x18ae097862a8dfb 0xec2311c12f0c45 0x4bc48943b1825e) (w 0x22fe0978af0911f 0x5f2477c12f1619 0x4bc18d417d825e 0x194e09786528637)))) (q (q (q (w 0x2bb2489c12f16ad 0x4bc39e491b825e 0x18a609786288e7b 0x132a493c12f16e5) (w 0x4bc5f444cb825e 0x24be0978bda9257 0x5ea45cc12f1171 0x4bc194417b825e)) (q (w 0x251e0978a608653 0x1224aec12f16e1 0x4bc1d44049825e 0x230609788c08753) (w 0x2a24bcc12f1945 0x4bc3bc40a9825e 0x25f60978ad68ef3 0x1dd24c2c12f1551))) (q (q (w 0x4bc5dd4775825e 0x26560978a42931b 0x1e4a04fc12f013d 0x161427c412f825e) (w 0x441e080708f27 0x1c636483688023 0xf062ff8c2d18a5 0x1ba24cbcb3b00ad)) (q (w 0x2a1a365c3690d96 0xa1c4dbca97151e 0x308447b49bf835e 0x60c3e948f79772) (w 0x21c00f47d38322 0x27060cf85a8803f 0x31044d6855b0a8a 0x11c41dc455b8b36)))))) (q (q (q (q (q (w 0x274639d8594939f 0x1a4c1a981910159 0xa6614c85ca8d27 0x25a3f8c5290fe1) (w 0x219c527427184e2 0xacc48e89a090cf 0xeac0578022923b 0x2be20680238746)) (q (w 0x6c413f828510d9 0x1445a58c6b034e 0x104c25c428583c2 0x11a431187048747) (w 0x1c1640f85e28757 0x25a40fca6b0c15 0x17224eec1830322 0x56c13842298452))) (q (q (w 0x9c61c284f882b7 0x100a059c0b30325 0x16fc5da80170722 0x6cc143821509aa) (w 0x1d1c347894b0aa2 0x176c48087650eb6 0x9bc0c880068807 0xda4364892a93cb)) (q (w 0xfdc20080170b9e 0x85456084d507f6 0x534347894b0b7e 0x1d943ad87470ee6) (w 0x100c2ed89010eb2 0x1b2614381b30aa2 0x16641b486cd0e7d 0x13541fd83f7002e)))) (q (q (q (w 0x16e410a8b251652 0x1d1c347894b0b7e 0x240420187650eb6 0xa1c0d985510bb6) (w 0x58e0b184948b33 0x14ae29584570bdd 0x1b364cd89051561 0xdee0eb837b0a05)) (q (w 0x1dce1068a1f1801 0x2112482c1e111fd 0xea2422c43d090e 0x2b418343a98132) (w 0x13741e585c29257 0x2cdc1be88fa9417 0xa2c021821491f7 0x283e22685fa8087))) (q (q (w 0x29f24f6c9ed1245 0x295416a4a138896 0x2e8250fc2b31342 0x6e454a4a238096) (w 0x289631084d08373 0x2582514cb170c51 0x3032516c1b50192 0xd4a519c2e903ee)) (q (w 0x28e617482ab13ca 0x27940c1800f06a5 0x2baa4f2c2e9000e 0x63c1ac4a3d890e) (w 0x121c51e8b7a947f 0xf242df85949487 0x1b4c36a86fd0e76 0x10b41fc83810942))))) (q (q (q (w 0x184451e85f50be6 0x1c5433d81ff131e 0x1d8c3b086f50eda 0x121c21c85e30eb2) (w 0x29425040818102 0xe6c1e183aa814b 0x19f40408bb302ee 0x13b41fc84a10952)) (q (w 0x267c1688265085a 0x18442f9842f01d6 0x232c16b86f503fe 0x17743b187150bea) (w 0x121c21c876d131e 0x14c00181e88103 0x1a0c1e1839b0092 0x20c653895d0c7a))) (q (q (w 0xfe425080810c92 0x1d8c276867d0e2a 0xb442ee842d04ca 0x3ac07485f50be6) (w 0x10bc4c78611133e 0x1bd43b682d703fe 0x19c24384391196 0xc3ac893c8007)) (q (w 0x19422981168007 0x206167863a8093 0xb5e2fe8c5b1815 0xaac0678b6d0f99) (w 0x1e8c3f587b1107e 0x19f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,4686017983609290866743),(2,14942159955973048942596),(3,12282306720),(5,1327236),(6,68625127698899583331962191615913287753),(7,11879653534),(8,9887819639268466335753),(10,1333091880732508165),(13,102815948365981),(15,534850550051491080441796223129),(16,9187509983536232071320),(17,42207877501355026914694550031290269799),(18,300845505733192607123278528083850012336273),(20,125357748953229),(23,13577312605488510509097),(28,10330613578821661827094),(29,945892580172179104599559045151),(30,100066095136822),(31,100063074762780),(33,10920981420936351850501),(35,212945636025510547506212257796),(36,7416419872882147139732),(41,9740061028098951421956),(42,9740205143287027277828),(43,9740205152083120300036),(44,7969822190145161535621),(45,62870636635070970534658181),(48,905319193217540233),(49,70125113957525223174881425),(51,4685909891718998056985),(52,900803498022609028),(53,1121528259952902167),(54,900812294652502148),(55,12986944728738331598869),(56,1769956439830863876),(64,124825059259460919876837415),(65,1823983139865886726),(66,6715348961458999623708),(69,136904566931558),(70,1139542663025786938),(71,89464975159887706387152913),(73,139104864895004),(74,224854020554780),(75,11678236816),(79,421999318507146011408633734137530198048772),(82,106389051217826615440711697),(84,51508923621792879963710693824400588804),(86,12819325072),(87,42207877501355026656426605706725875808),(89,6530872568505076744289),(93,15975105562108967944211),(98,84628054184646193965113349),(102,163418362088262686699541282820),(103,9334908246802777309208),(107,83572884013085),(114,1878060425154437161),(118,767606847874486693312988381202),(119,46528618580245311527752238998231334920),(121,10805772439),(122,12215107735),(129,10330613570575056158737),(131,6752301057431852818585),(132,977381735796056217),(137,7969822189595405746312),(141,1967611635297845658095384078295062),(143,17114292380),(144,386607625975242043052543571850766057619468),(146,12550774947),(151,381130873798179934302814576795383159128068),(153,16980517099),(154,16174686366),(164,131403519107230),(165,15237582596125317390363),(166,15237582624162864029737),(168,1396168115448373279),(170,130869688240410236721250326),(171,12550856873),(173,105014837387408),(176,15237582624166085640230),(177,14966546529),(178,101167352037535),(182,84628054247696038992486420),(189,13903864545800483934175238),(190,29015916919841163728519174),(192,132503030735001),(193,10805829728),(195,88521223381088),(197,10805813344),(199,10805780576),(200,10805715040),(201,5940563246247708852321),(205,124825317342716425280978979),(208,7010605021756537356391),(209,106390158035981836828803097),(211,10920720214357323309064),(220,10920927377740957687813),(231,8781677094369861328998),(232,38387564223370526038818852),(233,131957301051450),(234,12550856858),(243,10846928735012546469922),(244,10847144907794660253730),(245,10847144912193109418018),(246,544994935452770340),(248,92919941062758),(250,96218610196582),(251,100616656707686),(252,100616522457190),(253,100617059360870),(254,100067035119783),(255,1540300898059354179),(256,139103926198300),(257,819750800901554279),(263,16711630906),(270,7748573753404834130117799375478804),(276,8892402629995650195614),(278,8560194570494699405465),(279,52175768967025015422452630625523744794),(280,2150098839976533167854894152990724),(283,1058441031329284259),(285,138554170384412),(286,465523227511554482182240438307168861601796),(287,596758434192982190348830113965),(291,10920963424130632589337),(292,106389641527147773028442129),(294,100616656593033),(295,13577312605484483747849),(299,136904768544952),(309,4685981958111746195501),(310,17114325136),(311,12819292304),(312,130857454600294),(313,131957435752551),(314,15705284636),(315,8560181062994285076582),(322,6003848280394318659732448968122391),(328,97318390276254),(330,842273747243368601),(332,8892402627796626907294),(335,99135717629535929439035400),(339,544997684231839789),(342,128654404575399),(350,14499438109751106387972),(352,1878068121601269795),(358,13208332666024256495639),(363,139104395526184),(364,102816686727207),(369,7140141070308564444235945855975441),(370,7010591510957521100953),(376,136901479964774),(377,16711606425),(381,16711491737),(390,16980459693),(397,14610105065593773359110),(398,136901479964829),(400,16711983273),(404,19042721724462630468452358),(407,11879686302),(410,100616656658585),(415,842274297670394025),(420,140200014848153),(436,1459208065542299652),(438,16175112393),(440,120959769190533),(441,12986944728738331992096),(444,101167352094880),(445,130848729391143),(447,179226167279687),(448,179227241021511),(449,179227241136199),(450,1638599),(451,13423403111),(452,1630311),(457,36573585112554985096347657),(459,250090486997218241700841046021),(462,842268249416818790),(465,8892330561403274535008),(468,6287906010875685696251216376569860),(469,3911128627874894463004),(470,136354273886236),(472,1824016129241743426),(473,1139541004564217900),(475,9298077850285451821100),(476,1917132),(478,130307496738860),(480,139100436144182),(483,102816686727191),(488,1080978822956974221),(489,100615582777446),(490,138554371776624),(492,8892362082203693588649),(493,1085497267938001065),(495,12483231773),(496,36574175444400738159591432),(497,1062975417752035430),(498,132503701889177),(499,16711606368),(500,8560230603689764896913),(501,12483231789),(502,2072749),(503,139654956687486),(513,4464621028127384379433),(514,114912724066400),(515,72846488485888830138253452),(516,132505178579040),(517,114912723607648),(518,132505178546272),(519,114912455172192),(520,14564270176),(521,132505178087520),(522,1080978823225868385),(523,941364485729419361),(524,1080978823225868432),(525,1080978823225409633),(526,121508317175961),(529,3732416491514145200980609972494409),(530,227057674764347),(531,8154348190872022229128),(532,15369347237),(539,140204444098729),(549,16711884896),(550,16980353120),(551,14563876960),(555,136903761928288),(556,119310501748832),(557,12282306717),(558,8560190070743765426328),(560,15237560095721850101786),(565,14832738400),(566,139103053258848),(567,14832345184),(568,139103053652064),(569,1135028615890337820),(570,140202699120736),(574,139103926198429),(576,16711491686),(578,106389051208818866430148639),(583,172882219891447854267765631997889447329798),(584,58493130969887786348735114278743572510),(585,122610379268192),(586,14966571105),(587,17047478430),(588,1085493417432424617),(590,106390158035981836896362576),(593,11437553330685313736729),(598,990910679237263456),(599,1148554810352009318),(600,8560113501852042068070),(601,8191345279406278180960),(602,999920078052130912),(603,999920077515260000),(604,999917878492004448),(605,936841641494454412),(613,10323059691380417403721590698892515767182325653510),(620,1396163717401862169),(624,972870438513442961),(628,1144045712696664167),(635,128106528039079),(636,130857454583910),(637,130857454321766),(638,8892402609102311964774),(639,127556637737062),(640,11678261401),(641,130855172620390),(642,132506789388390),(643,136904835899494),(644,128108474212454),(645,128108473950310),(646,136905372803174),(647,132506789159014),(648,132506788896870),(649,101167351996575),(650,136904835407974),(651,128106594902118),(656,824256049930510438),(661,1121506820483260512),(662,9150666052578913615975),(663,9150666052578913353831),(664,8855486619451510816871),(665,9150666052577034305639),(685,1085496718383685734),(686,16174735513),(691,8892154899028178575462),(694,139104395952333),(695,16175177901),(696,8892393618947433750630),(701,102816686645401),(705,38387305919409498479984711),(707,1612350796187099206),(714,13503521126143666995246),(715,13503584177088541573166),(716,38085627938889496478982185),(717,132507192090726),(719,140203907735654),(720,132507191599206),(722,140203773485158),(723,140203772993638),(724,13221798050),(725,1144046262788374702),(726,1144045712696524903),(746,188574432247858),(754,16711753830),(760,1121528812863422633),(777,102816149741721),(783,132503702012064),(784,22972247214591635689095172),(785,1751958535203815490),(786,14499438098204019703812),(787,14647012050793696116740),(788,163424709428498568361369796612),(789,1806001730732261442),(790,1783450743219552262),(791,15089733908562725355524),(792,1841997538375368710),(793,132503702012061),(794,25703686232),(795,3481897),(796,3547417),(797,1860038329056813078),(800,3252489),(801,3350793),(803,136901479997597),(804,1751925545827958790),(805,1765436344710070278),(806,15384809751750262292499),(807,1805968741356404742),(808,10330613578273650876441),(809,59485184131476656944725157582402093062),(810,126034132481866612198375459),(811,824254399589310608),(812,38387896287281850746650674),(813,4685981958111478079561),(815,3252503),(817,3350807),(820,84931208228988104170799129),(822,3514649),(823,3449113),(825,3547421),(826,3481929),(827,3481959),(828,1720444880603570199),(829,3481969),(830,3514697),(832,3252519),(836,3449129),(837,34155954888286260039041044),(839,3547433),(840,2292174757820739162940200003551238),(841,842274297200615520),(843,14610325736477352624161),(844,14905473641656705450000),(845,3350833),(847,250090486333004846809611403272),(850,3547445),(851,13577312605488040771629),(853,102816619536537),(855,770075777256977643929143394326),(856,3547447),(857,3383611),(858,3547451),(860,89467521238471766490513416),(861,3350845),(863,102815679905945),(865,1139542662825353328),(866,3187015),(868,314473344153948986817225498630),(869,32039854976034099578814468),(870,38387564223370524629647419),(872,3187055),(874,3252551),(875,162183737049159),(877,855784545856987238),(878,279807698138960988214537822225),(879,1085496168627871949),(880,3219805),(882,163424407381515613989675089924),(883,1139505823681314840),(884,1783483732595408962),(885,10920981423135710715909),(886,3219821),(887,1837526928123854914),(888,72845197051658138817953945),(889,2760969),(890,3383639),(892,103371385288826814867251222),(894,1769972933713297474),(896,3318111),(897,100067035111527),(898,4464548966684787671072),(899,139104327958624),(902,13355991172),(903,2072672),(906,3514721),(907,4686017992406457606199),(910,4538444037067868143652),(911,3449189),(912,3800484182882397790228),(913,10920693193859070722056),(914,34156213151734133345009712),(916,130853226463334),(917,255046177048825342514161827862),(919,109962035494984),(923,8377090783555639134358773275746377),(924,1396146123604959251),(926,38083487868848175575072774),(928,544992183921860649),(929,8560118009301034098824),(930,4685981958111746457645),(932,139648849444990),(933,1333127615128870950),(935,227057339220018),(936,229256362475570),(937,132503433379993),(938,10872717398),(939,100066430844982),(942,4464548965585007542304),(943,1148518522105888921),(947,16912760964),(948,14094708658021261910047),(949,131952268050544),(950,3383679),(951,12550676639),(953,255046176679795864005171789860),(954,30829600855720030204313616),(956,19042278908019373257129990),(958,4464621025928092917792),(959,15906676909),(960,38387859393793702656196667),(962,12550619280),(963,13577312605487772540976),(964,1058473471150235812),(965,12987647327114445439064),(966,9150440844556307267736),(967,127556771954790),(968,170428463505446),(969,127556637286502),(970,111232612957890866326200367),(971,170428463505430),(972,7969822197841742971016),(974,125907571646617),(975,16979460196),(978,255046176679795871702692806697),(979,1026913084486492188),(987,990906280720932960),(988,106390158108042179981795401),(1001,8892375593001568485472),(1002,15705350341),(1004,8560194570494699421849),(1006,855786745819758631),(1016,8892393603552794452064),(1017,125355869667365),(1023,3578997151557035933713),(1026,972891882479943776),(1027,1139541009127276584),(1029,127556637212711),(1031,13577312604388260651025),(1032,129757741654118),(1036,1031434826929086567),(1039,1697926886695223390),(1040,139099495530524),(1046,16980459741),(1049,139104865828984),(1050,1121515067961442406),(1052,905324141758062694),(1054,132503903338665),(1056,12483231802),(1058,4686017986908497043529),(1059,12101964894407857209411),(1060,871543943390376534006433054751),(1062,195728371114020),(1066,196271013642290),(1067,1080961228892078239),(1068,10330573032681254363144),(1070,36574175336290705454956569),(1075,31132533358964879061712921),(1076,16711753912),(1077,16980516908),(1078,163424709612943488351884935172),(1079,9372085521654668328988),(1080,828762946951643165),(1081,31133492715769044853112836),(1082,1044961021390069924),(1083,311995044378870931555342336006),(1084,140203907735756),(1085,163424709428498565612926271492),(1086,140203907096729),(1087,16912711739),(1088,136904567095398),(1094,100616119722086),(1095,262470491963644309505084358662),(1096,1031434826929176709),(1101,9150427335406491336856),(1102,12550856874),(1109,83571004678233),(1110,32154218092820564902849630935278565915110611746822),(1111,106389641527145573267013661),(1112,13208377720165357772847),(1113,12618009843414642122777),(1114,108210298332287599078989865),(1115,7261835535184361484421271174586404),(1116,14811038588914364519153670),(1117,3416373),(1118,93091752708836575162998804),(1119,14462819345579271913478),(1120,262470491963644302907209203716),(1121,1603340847884836905),(1122,139104126632036),(1123,136905372401833),(1124,72846488526409679764750481),(1125,3383607),(1126,3383655),(1127,107901315382563765589041225),(1128,3088695),(1129,16711614617),(1130,17114579127),(1131,1121528813735747748),(1132,16712081577),(1133,4464566977782278856724),(1134,3375225),(1135,2547833),(1136,132506722279588),(1137,132503903248544),(1138,101167352037520),(1139,66524144762900),(1140,108210298332287598609088534),(1141,109961364316249),(1142,13208364209366475661353),(1143,6287710403957583072697317876432900),(1144,10330613570576129957913),(1145,139654956302380),(1146,4685909891718796730393),(1147,1144053409747542142),(1148,139103590260893),(1149,4464607518428148457545),(1150,1387164213922963461),(1151,4464575992130506924070),(1152,3448953),(1153,132506520723620),(1154,36573806527533112722120745),(1155,136904567357542),(1156,2072733),(1157,76775645027645354099114086),(1158,16980345005),(1159,127558718529700),(1160,10330573038178879610885),(1161,487303126865555186989384510943087852388356),(1162,61146779985817524696903957444972232710),(1163,26599578044244082919940116),(1164,16711737446),(1165,215421515808933400127878594564),(1166,3726490023411373490184),(1167,3137889),(1168,314473646274705433077383626832),(1169,125907571605606),(1170,1148550411701502054),(1171,519972560441794387891505622361117085007878),(1172,89469292346552836539359268),(1173,12550750352),(1174,136902688047273),(1175,262473817026188621641226010630),(1176,1121526064956604518),(1177,125907571646628),(1178,1031432078418583654),(1179,16980418733),(1180,97318121373740),(1181,136350314561656),(1182,206716306989143),(1183,1148554810351992934),(1184,8560181062994285052006),(1185,16980517037),(1186,4605276767211846636697727248446603419751333892),(1187,30529029805961730265759748),(1188,544992186069606473),(1189,3416421),(1190,2941049),(1191,1387164214258638868),(1192,1044935730609332360),(1193,100617059377302),(1194,828762948092846230),(1195,12617996333166656675865),(1196,279807093454622676578401026073),(1197,17114710199),(1198,314473947251642101741538902022),(1199,1603338098971279396),(1200,169328481959956),(1201,11437229051169768382483),(1202,140200082071702),(1203,544992186539212836),(1204,103366625961301252025802791),(1205,3088681),(1206,140203907334246),(1207,139104395952301),(1208,8449433037409784758374),(1209,13577943111084603473968),(1210,1139536611417333862),(1211,139104865886328),(1212,63473212937124617897047596412019277830),(1213,1787965339372404740),(1214,14610330273066020192322),(1215,102816686727318),(1216,8154005878263450771488),(1217,16711753897),(1218,14794797680813739851782),(1219,1085497267937640550),(1220,1031445275444060308),(1221,1396185707433091110),(1222,484580867889603056056466038603479337009158),(1223,14093884496543493054526),(1224,217707194974236),(1225,102816619552941),(1226,4259943287052064601811271024049735725452861446),(1227,22972247214594934089785348),(1228,8892402629997261103249),(1229,13577375657532561612880),(1230,1396185707433091094),(1231,1720444882952634419),(1232,1333121017790644232),(1233,11437445230550092947478),(1234,13577312604388260708369),(1235,1612349146651205670),(1236,1603340847884836900),(1237,855784545454309478),(1238,1085496718383685828),(1239,129757741424773),(1240,139104396026013),(1241,127558718136453),(1242,9372026982013452468326),(1243,279803768023161510011229995033),(1244,855779048298905753),(1245,104464947290257),(1246,136905372770488),(1247,34155733401264832563716121),(1248,13221847205),(1249,170427993702407),(1250,206716306989129),(1251,1143983578275848215),(1252,11437445230550093021225),(1253,206716306792473),(1254,99136086609457797950652424),(1255,139103926198368),(1256,14610325770566240092206),(1257,4464440851152175808532),(1258,4464508400198784040980),(1259,125907840114851),(1260,855785096552456355),(1261,1062975417483559014),(1262,11678261344),(1263,84628054328766330044620820),(1264,855785096552366232),(1265,84628386370159656615223316),(1266,12282306656),(1267,17114833134),(1268,250090486074750433626169704456),(1269,106389641527147772021833753),(1270,1031434826929193062),(1271,6161757504555635253284),(1272,4464598511229095051300),(1273,855785096552456294),(1274,20871848024),(1275,19932323928),(1276,4464508408995950936100),(1277,136903694819430),(1278,14966800539),(1279,2039961),(1280,13208440776058035019846),(1281,7261835532766731215143489757323300),(1282,6530899569757311541284),(1283,13208332681419566948390),(1284,11437373172956055093273),(1285,8892402629997261267149),(1286,84628386437713650757320721),(1287,16980476000),(1288,855785096552505513),(1289,136905371730016),(1290,170427993604118),(1291,3763460089245669244944),(1292,104465886789671),(1293,1333121018260430856),(1294,1031433177661751398),(1295,51513588964746630618907150724656078886),(1296,104465954087081),(1297,10920981420936486133777),(1298,59152694578457945109932739583069437956),(1299,94019519832167),(1300,3122236371975499292792537209709830143224119300),(1301,84628054391824420939399176),(1302,1387138924551544837),(1303,139104396091436),(1304,6899875012220888047756),(1305,102816619503718),(1306,7010605022307299950695),(1307,1085471976150343840),(1308,132503433453664),(1309,8892362062961031872645),(1310,106390158035979637805686801),(1311,855785096082563168),(1312,544983939262496790),(1313,7140141079375618771831547400339473),(1314,12617996333166656741407),(1315,10967246599276628074597917686899982340),(1316,96768365953177),(1318,11812470847),(1319,1396172513494884393),(1320,125355868626981),(1323,27649843288),(1324,9150404812460417876120),(1325,138546988720223),(1326,104466155290780),(1329,1062946280693907493),(1330,140203907702974),(1331,129205368479917),(1332,4685981958111746170921),(1334,13208440776058035019814),(1335,1148519072331595936),(1336,855784545857069209),(1337,1697908742471475222),(1338,2072817),(1339,12215083159),(1340,10920927381589718278152),(1343,3763523139640452431888),(1344,1337631218984419376),(1345,13577312604387119833129),(1347,99136086609449551411879961),(1348,136905372401766),(1349,72542928577138602074185756),(1350,38387896287255459245973545),(1352,10920981420936351916049),(1355,10920801280799883427865),(1356,84628386437713650757304337),(1357,2576128492272046993798200480104454),(1358,1950150450624102408),(1360,1540282755513507847),(1362,12101960377063193518148),(1363,1914161240856166448),(1365,128656551936028),(1366,8458339274190385725309421787316233),(1367,70124191570778093102628966),(1368,14093884491596093177915),(1369,1031433178601300070),(1370,71937211131094543377293334),(1371,977366891315003420),(1372,1265563178243907606),(1373,1139541010067857462),(1374,101167352037528),(1375,101167351922727),(1376,13134568224772871004201),(1377,59152856845169063651016293270935355396),(1378,1261056275853246471),(1379,16712007863),(1380,693303852728149318016837033992),(1381,196819964190787),(1382,544987237864628246),(1383,1071984266005733478),(1384,1603343596932341796),(1385,14093884496544566927454),(1386,101166882168977),(1389,128656552034344),(1390,1720444884227678255),(1391,1720444883153936415),(1393,12618144970096973111318),(1394,436896994691325960),(1395,1261056276323049479),(1396,10920801276951391404057),(1397,12986944728738331762705),(1399,1603340847750127651),(1401,104465954168855),(1402,12483739699),(1404,1135033011185434696),(1406,84628054184644544429195281),(1407,10920675176161690656776),(1408,16913350860),(1409,140200082071718),(1411,732949363068065809792615391240),(1412,628950013407439397946630979687),(1413,10920927381589449711621),(1415,1860035030454681622),(1416,170436516528135),(1417,89462023455653181838778389),(1419,84628386437721347741392904),(1421,84628054220671142089334792),(1423,119989614284947483120418820),(1425,1603340848153272388),(1426,1333126515751460900),(1427,12986944727638819987479),(1429,1860053723763269682),(1430,3800421132487614578713),(1431,75264081857186408105836646),(1432,14093884496544365551703),(1433,2892057),(1434,572023679639805974),(1435,206716306907209),(1436,255046176679795860156679749640),(1438,4169428086949006385193),(1439,2576145827663652890332513010057222),(1440,196819494387719),(1441,13208945173718607781929),(1442,3800484182882397790230),(1443,16711876791),(1444,1135011572252778628),(1445,89464311009554755215458329),(1446,215510050996295),(1447,212947450041573385342862540804),(1448,16980517093),(1452,132506990715081),(1453,16711983305),(1454,16712081609),(1457,15237474524030059487254),(1458,8892362086603887812806),(1459,112713432015001),(1460,89464679944430731848351769),(1461,132507057823948),(1462,12482723869),(1463,1720444884026638427),(1466,1333091881000968200),(1467,15237582624166085443646),(1468,106389641527148872540430368),(1470,136903694557286),(1473,111225861386506744732852297),(1474,272377942098623961824756162585),(1475,38387564200845929960104009),(1476,1333121018260430886),(1477,124836238139498022710591492),(1479,55011880640527521374502937),(1481,1148550411768488113),(1482,136905372393641),(1483,15827770334388765138966),(1484,104465954111521),(1486,3984960646211910893609),(1487,1603340847750348841),(1489,13208440776058034995270),(1490,900816142943199364),(1491,12349472831),(1494,1697917539570991142),(1495,23958855768),(1498,1657386792527208457),(1499,1337620772281835542),(1502,1612345298024538159),(1503,1116981778298609784),(1504,65288746528717261757423752),(1505,6862963476685583589434),(1506,8449581673792694198408),(1507,106390158035981287140491293),(1508,8892393622246169903206),(1509,206716306989081),(1511,6899870508621260685452),(1512,106390158035981287140098077),(1514,93091752708836575162957844),(1515,1387164213318983699),(1516,84628386370159656816549908),(1519,10403119255),(1521,10920981438528873611281),(1522,819750251279982646),(1525,17114734767),(1527,16912842811),(1528,8117346603139205382289),(1529,102816686727320),(1530,127558718095469),(1531,3088713),(1532,104465886814358),(1533,36875853456449237563097110),(1534,13208377720163478659113),(1535,36573991003988746660323369),(1537,1032550196310799577941149106214),(1539,1116981778567045240),(1540,1603343596663906349),(1542,102816686727334),(1544,1657454962584436816),(1545,6004246896784072951436411433779209),(1546,16980467941),(1548,74958086829595815662329929),(1550,1117018613012013176),(1551,1080978822957408400),(1553,1603336999258365957),(1554,65288783480757152201777297),(1555,3800421132487614603289),(1556,631406847812446314865657045017),(1558,16980467885),(1559,13208364209366676987945),(1560,128656552067116),(1561,14647012054643261980678),(1563,136905372541112),(1564,138546586067033),(1565,132503366246454),(1566,130307900031163),(1569,1720444884831944751),(1570,1085498367650930864),(1571,136905372663977),(1572,17114292394),(1573,2068969203979851894350259825983492),(1574,1603336998922854436),(1576,21103786607843360405955800021114101766),(1577,1139539363417735222),(1578,1720444883154198590),(1579,99135496273106796059893777),(1580,16980484301),(1581,2072781),(1582,139102986543277),(1583,16980517021),(1584,8560081976655523119113),(1585,871594416043372474616028250129),(1589,10920801280799883444249),(1590,195720318328899),(1591,9335119983066949713964),(1593,911225422852347120575190532112),(1594,15237474527328661594185),(1595,8412706208290255831181),(1596,990887036516016261),(1597,138542156292119),(1598,11438116266894571225113),(1600,103367843486943064869093398),(1602,10920936384940078293000),(1604,11437373172956323569689),(1606,93998668456995530079920201),(1607,131403183644839),(1609,10920981453922304860198),(1610,15495773989154304163888),(1612,139104126631980),(1613,125907236135076),(1614,9298240007368016109740),(1615,124825391300854247319855129),(1616,84634104968916594214510612),(1618,124826276857168570947543062),(1619,6936836652629889282319551539036176),(1620,15975344268833882185764),(1622,12618144956902162227225),(1623,15705120965),(1624,8892402627796157202577),(1627,7140141070308490657255802391437329),(1631,36573253062146761549037593),(1632,104466155348131),(1633,136905372770487),(1636,140203639267515),(1637,767611684168092490135100522530),(1640,132503903215776),(1643,104465886863513),(1644,36573585108039838046822420)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2435190,get4 s2435190 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2435190 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf0e31d82cf02c1 0x10e42ee8759019e 0xc18f8319090e 0x17841e18758819f) (w 0xf0e00184870872 0x10b42e784eb1661 0xfe63b686f5090e 0x300c165c2cb085d)) (q (w 0x1d6c37a88cd07f2 0x13ae0f085e30eb2 0xc2438439019e 0x13b60718acc819f) (w 0x33e2438439019e 0x10e40718a731795 0x28f4171463b890e 0x1d62171c4870872))) (q (q (w 0x10e424385dd0102 0x2cac4bc40818006 0x2f1c233895d0dfa 0xe3c25084a902f6) (w 0x1bd455081ff0eda 0x121c37a842d090e 0x204108820d194e 0xc9419382e3117e)) (q (w 0x1d94347863b019e 0xb2c55087630e2a 0xc2ee87590dea 0x1892040c439090e) (w 0x82c14781b1034e 0xc942438ca6834f 0x5ec233895c8363 0x66425084a90ea2)))) (q (q (q (w 0x541098625071e 0x10b407482cf034e 0x192434a81b1085e 0x7fc1928327117e) (w 0x66624382cb1542 0x6640d3c9691485 0x1d6c31d80cf0006 0x1d8c38a87650d1e)) (q (w 0x121c2ee87590dea 0x2de2040c0810872 0x1c543b6899502f6 0x7fc3b0867b0ec6) (w 0x121c3ac86f51542 0x1284233817a8333 0x162459f869106e6 0x1bd40cc8ca68363))) (q (q (w 0x69c0ccc4870eb2 0xc9419384870102 0x1a3c31d80cf0006 0x1bd43b187150eca) (w 0x20621c85dd0eb2 0x12920d3c06f12c1 0x72c44840a5814a 0x1fac41e883e851f)) (q (w 0x2d444a187f28c7b 0x29420089728c93 0xc9c2438199147a 0x18ec0678003064a) (w 0x1d8433d87630e2a 0xd5a0ccc4390bb2 0x1eac3df82ab0f16 0x1a560e986028d23))))) (q (q (q (q (w 0x329a3a8c3e508c6 0x1654598895d07e6 0x74c30186c30a6e 0x128405280830e7e) (w 0x2a840ff83e50ea2 0xc9c17a863d090e 0x664348876d064a 0x1d8c38a87590dea)) (q (w 0x33c31d80810bb2 0x121c0018319063e 0x69c41040cf8872 0x66406787f90c92) (w 0x1d943b186a50e2a 0x121c21c80810bb2 0x33e1eb83b88103 0xc243843909d5))) (q (q (w 0x7fe14b85008333 0x1f0a1f9c5050b8d 0x1b5437444a192ae 0x14ee29d838109d7) (w 0x1bd404084870941 0x128621c85dd0eb2 0x181c3a783f90a75 0x171e17a8a368a77)) (q (w 0xf0c0cc88a10ffa 0x17cc37e43c38632 0x14ec1c08b310da6 0xbd41aa453b8eda) (w 0x18ee5f187fd0c0f 0x22842e38a430ff9 0x5ec252463b8c76 0x2de42ca463d814a)))) (q (q (q (w 0x25741d78b31194e 0x1b8439f837308d2 0x18f445f808302f6 0x16562438327064a) (w 0x2d9c1b88b4900f9 0x25a421c863a80fb 0x165404c807d10ca 0x214c3b686f50632)) (q (w 0x20442187650d1e 0x18f42318141063e 0x232c58880f70252 0x1c5416482b30eb2) (w 0xc9c19285dd0ec6 0x34421c84870006 0xf0c250407d8942 0x261a1e1c0810006))) (q (q (w 0x6dc0d78897077a 0x69445085c70ffa 0x225c4ca8af88b2b 0xd5417a87fd036e) (w 0x1f8c0d381a50b2a 0xc6424383c300fa 0x1d9435288530eda 0x1d8433d87630e2a)) (q (w 0x17743ac88cb1622 0x128416482b30872 0x2cc203ec0810006 0x121c20081b112ba) (w 0x14440fa82248363 0xfca1e1c29b05ea 0x6dc0d78897077a 0x6942d083c30ffa)))))) (q (q (q (q (q (w 0x32021dec8a10536 0x21941be8a07059e 0xfe43fe82f50de2 0x228414d83bd0332) (w 0xfc40d381a50362 0xdcc25487e308ca 0x5ac0c28501094a 0x1bd41928327090e)) (q (w 0x1a94429876d119a 0x2c443b187150eca 0x10e42ee87591196 0x128407b82c90566) (w 0xe03e80810006 0x1f8a03ec5731555 0x69e00181998e1e 0x1bba0d8c48d085d))) (q (q (w 0x110452b4095812a 0xdce20684ac8537 0x110465f43bd8822 0x17ea1f9c2b30787) (w 0x1ca21fcc44d1932 0x70c499442f83ee 0x43c17580f48b2b 0x307c04380b1022e)) (q (w 0x161439440878856 0xce445185f70c1a 0x28cc41f86db0632 0x17643ac876d03ee) (w 0x218444f8885087a 0x3d629085671072 0x16ac1da8415089d 0x9c02d8117085e)))) (q (q (q (w 0x159c41c800b0056 0xf4c0c680890a42 0x16e17786db0672 0x183438e85f71785) (w 0x10562ec87590eda 0x22a220ec41d0c05 0x3d44528897082a 0x12c428a89711466)) (q (w 0x222421e886481eb 0x14fc20e80f5114a 0x7040e785850b56 0x1b6c18c833900b6) (w 0x69429085671072 0x224258851512e2 0x17c1e9405b87a6 0x88a02dc05b01eb))) (q (q (w 0x7dc290805b01ea 0x2ac441b405b85de 0x44207ac8851116 0x140417784e10cae) (w 0x34e0698754839f 0x41a20ec37d1481 0x1f92083c00703fe 0x9bc16e442f9516)) (q (w 0x41c177821900be 0x4344aa8bbe8433 0xbbc4a985010432 0x140410c811508aa) (w 0x14b208ac2ef12a6 0x1f8210cc93b0386 0x70440980d1062a 0x17c4083802b1276))))) (q (q (q (q (w 0x1d0a258c2ef022e 0x12c4179893b0432 0x3c4007838b00b6 0xbbc08b802b022a) (w 0x9bc1a84219820e 0x93419a82188963 0x210222ac4550433 0x116c1f28ab70626)) (q (w 0x221c227865b113e 0x71c409821900b6 0x229a290c455020e 0xd2622a85210692) (w 0xae4061811d0c99 0xf943728ab71082 0x308c277859308b6 0x1bdc37d894b0cee))) (q (q (w 0x229c2438c810e56 0x6543a1852d0ebe 0x12f422783491276 0x221c1be8c1d112a) (w 0x424085845510a2 0x3c40078219086a 0xb24102811501b2 0xe2c083805b05de)) (q (w 0xcb466081068213 0x254c280810c8217 0xcfc0e7411585de 0x42c49d802b08a6) (w 0x424431810705de 0xbbc19a80488217 0x204a084c10910c6 0x4245df81c1061e)))) (q (q (q (w 0x4260858841020e 0x422085c9530f31 0x1574296410985e6 0x16c08485d7039f) (w 0xae608381c30433 0xae439781cb0431 0x113c08b4219820e 0x17e45fd42f3831e)) (q (w 0x41c0e581ce866b 0x73e08485d700b6 0xd26084884500b5 0x9bc20980250959) (w 0x7040e1852d147e 0x4242eb805b05de 0x960c781070442 0x63c51f83a304dd))) (q (q (w 0x1dac0068a568747 0x34401284970746 0x63c22782f31782 0x424177843d0692) (w 0x16c083821b0442 0xc3c41b400d8c0a 0x70c404852d07ca 0x41c00687550382)) (q (w 0x16c10c81090bae 0x12540c7400d839e 0xce4177861b06b2 0x1d2419c82dd01e2) (w 0xbbc0e7800d0572 0x36083821b0442 0x13841d283cd0835 0xac229837105e6))))))) (q (q (q (q (q (q (w 0x12b2012c389005a 0xb6177818f084e 0x34403f84bb0961 0x1b5a03fc2ef0092) (w 0x13c42ec81e70872 0x252c466875b09de 0x73e25e895f0e36 0x10e410cc6351661)) (q (w 0x2264441883b0bee 0x9ec2c28307039e 0x634280826f04b6 0x694164820500fe) (w 0x4241c5805b020e 0x1fc19c89d880ff 0x6540cf81c1005a 0xd8c2d4839f06d6))) (q (q (w 0x148c083821b0442 0x2c0a016c2ef08a6 0xbbc085407f85de 0xbbc20788e48217) (w 0x16c1c48453074a 0x9bc4ec800a833f 0x1d6c49e80f4839f 0x3d638d894b0eda)) (q (w 0x226444986cd1075 0x10e43c042219352 0x226444188931076 0x202421c84148573) (w 0x1f7a16ec5510b16 0xd2641f82f38622 0xd242a882dd102d 0xcb407a82210572)))) (q (q (q (w 0x16c0e08a710632 0x3440848107034a 0x2cd43a440f589c2 0x1fc0e780f50eaa) (w 0xfc408580d9033e 0x94229802d074a 0x3429485230712 0x42408382ef0436)) (q (w 0xcdc172400d80b6 0x6743a1800f004b 0xd42016c10705de 0x3c4007822b05b6) (w 0xbbc005802b022a 0xb44a88501020e 0x140a006c24d001a 0x4243fd402d870a))) (q (q (w 0x1fe0fb8abc80b7 0x3d63fd805b05d2 0xcdc137800f00c5 0x145c4f9806385d2) (w 0x592083c2e903ee 0x59c46a410985d2 0x113425b410b92ca 0x139a08ac2e102ce)) (q (w 0x45460f84190ae6 0x1c9c4a58c09112a 0x196c2c5818309ea 0xdf4452810b114e) (w 0xcdc174838b110e 0x75c10b821f113e 0xa7440982a9001e 0xba400781650556))))) (q (q (q (q (w 0x3a085c0f50ff6 0x269a084c7fb0212 0x1c6c466895b0b0a 0x4561358c09114e) (w 0x45444a828f1275 0x204c08481d703de 0x1fec155829d113e 0x42c431827d01ea)) (q (w 0xce455888a68213 0x14fc274410b8632 0xfaa08ac5cb0b9a 0x6245f84165865a) (w 0x704117419d88f6 0x5040ce8c070232 0x1f841d6818900e6 0x1ad40b288130622))) (q (q (w 0x229444f810b0eee 0x229c2fb826f0632 0xcb442082b50672 0xd4407982e08217) (w 0x3d408482e90216 0x229202dc7fb00b6 0x27741ac40f592ee 0x16e07a805a8213)) (q (w 0x27ea07ac16712c9 0x27fc409410b88ae 0x5a424a41658f5a 0x29bc5c985e882cf) (w 0x149c22585ee833b 0x1c3c40a419f85ee 0x17f42b08c6e8383 0x118c0d18816839f)))) (q (q (q (w 0x1c4c1a985ff086e 0x194448b866f0632 0x31c0e081750876 0x202440982f702ca) (w 0x19b432888088347 0x68c3f3894f0d46 0x73c40681c1018e 0x24243e441a382ca)) (q (w 0x21c43e441a38346 0x68c40082ed01ee 0x59648481651026 0x68e28689191249) (w 0x1a7a0e0c1e11429 0x73e31480c110f6 0x24720b2c1651029 0x2cbc48341ef9016))) (q (q (w 0x20d210fcc270437 0x14fc498422188a2 0x8be27c89b504ee 0xa2c126c0c10c51) (w 0x1444db89610422 0x1b8c3528a2d0d1e 0x2704183428f950e 0x269c0fb42b98856)) (q (w 0x24245f742db83ae 0x205216ec3110f92 0xbac5ef42e598b6 0xab615682df05ce) (w 0x200c624854312b5 0xb961728c3105ba 0x2fe425281750f59 0x20240af8439090e)))))) (q (q (q (q (q (w 0x594231844d14ba 0xab20afc1d50f92 0xc1c0af8603187a 0x1f24188880303aa) (w 0x5942ed87630e2a 0x57e17288171212 0x2052156c0a71171 0xefc1cd415f82be)) (q (w 0x63c1de42e5878a 0x7dc28b806285df 0xcb416e880280c7 0x60c09a415f82be) (w 0x5660ac80968307 0x60e1aa818306a5 0x23ba16ec13506ad 0x3ac16a4349917e))) (q (q (w 0xa2c103864b01da 0x69457442078cba 0x16e415685b686d7 0xafe15f8962855b) (w 0x6600980190421 0x252213dc5a104f5 0x59c30c439f88fe 0x1e4c2db41678c2e)) (q (w 0x12121d1c54709ae 0x27d43cb43a582e2 0x43408b80d9086a 0x176c4688a14821b) (w 0x2ebc4af43ad83c2 0x52c2458154882b 0x304c109414b81be 0xd26312834882ab)))) (q (q (q (w 0x5be0bb816f1171 0x16bc49c85290b89 0x106e0ba877c82ef 0x52e0b883270295) (w 0x1afa0fac1f50fb1 0x332440141ff83fe 0x316c3e483111862 0xc40b85fd1212)) (q (w 0x57c40081650e1e 0x18620afc8151012 0xffc2df41658666 0x109e0dd84d487ff) (w 0x2a5a21bc24311cd 0x1f0222ac5511502 0x16ea22dc4450886 0x109c49485850722))) (q (q (w 0x154460485351436 0x6cc1c585af050e 0x1d6c4a587650d1e 0x1ba21c8c7610cf6) (w 0x152c2a9858316de 0x18c41938926890b 0x266c2dc80a707ee 0xdfc36c86d5090a)) (q (w 0x17dc10c40a78b16 0x12843dd42198b16 0xa2614489a4890b 0x79a250c999082d) (w 0x90c4d4426384c6 0x117c2544243848a 0x12962418b6e88bf 0x1bf222fc45f0955))))) (q (q (q (q (w 0x1f6a255c54d0aaa 0x2db2258c8971212 0x69c3eb44bb8622 0x17fc6168200834f) (w 0x21fc18784d782be 0x139e22585ea89c3 0x95c27f44e985ee 0x6e415e88be84af)) (q (w 0x1bfc31c868f141a 0x78416a89a30596 0xaf6243843b01c6 0x57a165c4770ad9) (w 0x38c5cb4521854a 0x23a4262886c8a53 0x78446588cd11da 0x235407a84948a87))) (q (q (w 0x8ba2a5c2ed01eb 0xde40af422f8a0e 0x310c052864a86f3 0x174429d842c814b) (w 0x1bd459884a50c22 0x291229dc4870eda 0x11b455544898912 0x11c4239454d9602)) (q (w 0x1d0c10144718a9a 0xfa404480b10407 0x172c62280b1882e 0x57a239c58507d3) (w 0x12f432c41c98392 0x154e5068a288a9b 0x2ae448e80c90182 0xbb441580e30d3e)))) (q (q (q (w 0x11522b0c05110a6 0x228422ac28707f6 0x159e0d98c271512 0x20aa22ac1b308a9) (w 0x1ff44508cc3043e 0xbb420f85ec843f 0x196c283822f1216 0xe2c1c2821f0b5e)) (q (w 0x324a10fc8890c0a 0x8be0f08ca50d0a 0x107e48e8aad0d51 0x1494011840d057a) (w 0x6cc25e822f1142 0x179444b838903c2 0x214c3d080e316b6 0x181444480f70ffa))) (q (q (w 0x20aa011c86508a2 0x21942288023168e 0x2ce210fc21f0047 0x11544508a89157e) (w 0x14410f88970366 0xbb427388890046 0x159a10fc0f70ffa 0x111444484870ac2)) (q (w 0x8e01188971056 0xfba10fc21f0ffa 0x29b459e815f13ce 0x2334617858503c2) (w 0x2e22117c0e31112 0x8bc34281e10506 0x84407c894e857b 0x6e415e886d0356)))))))) (q (q (q (q (q (q (q (w 0x8bc342869d1446 0x6e6071884b03c2 0x57a067c0cf1311 0x75c3c741c5838a) (w 0x2a6c2c18bfc845f 0x121c24586530986 0x162c1fd840107ee 0x1bf42448b4c857b)) (q (w 0x173c2f9895d09de 0x584308860b03be 0x23343b684a5057a 0xfec20083f70dea) (w 0x207c2ec41618b16 0x16fc13085b687df 0x11f623e85fe89df 0xe122b0c56b02bd))) (q (q (w 0x159e0fb8ab313da 0x15b628285691415 0x1f4a2b9c32d05f9 0x17fa2d0c40d0a1e) (w 0x102c25645a9939e 0x16ee13783528817 0x57c186ca670619 0x22404881928b8f)) (q (w 0x2465ef81a08113 0x2a0a0d0c3110dcd 0xcb418645ed8aa2 0xc340d087b0861b) (w 0x227418987b08343 0x1ea441685fd0a82 0x17fc0d0815f1212 0x192c3918a1a8343)))) (q (q (q (w 0x1a9a02ac63f00aa 0x1144298430d850e 0x14c62ea842c8627 0x16dc2dc84010519) (w 0x1b6436a869b12fa 0x22c4252837f014e 0x23343b6867b1402 0x12f42c587590ec2)) (q (w 0xa36143815e814f 0x150638788ab0bbd 0xc3c2eac93702bd 0x11f43b780b28bdf) (w 0x1c3c60a835506a6 0xb242eb820505fa 0x1ec415989c90632 0x233461787bd0bde))) (q (q (w 0x2ce46f85410eb2 0x33600c82bf0199 0x2d3a059c0b30f85 0xa6a00acc6b002a) (w 0x6454c429b919a 0x1b4c36c86250c62 0x11f63878888857f 0x277a041c0830d31)) (q (w 0x20c2a0c0a3058a 0x1a3c31c8b4b050a 0xa1612f80df0066 0x18c402280191635) (w 0xdfc36986d90c4a 0x97c06f8639050a 0x7843478033002a 0xa6c4fa88e8850b))))) (q (q (q (q (w 0xa6e0f080e30882 0x15041f0801d0a85 0xdfc5a58051050a 0x22d400a825f057e) (w 0xcc06f88ed098a 0x13d43b286390e72 0xa6c23e844713ee 0x232c47480b31596)) (q (w 0x178c3ac88cd03c2 0x2cc14d847d088e 0x22640408882802b 0x177c3ac88cd185e) (w 0xa94528820c803b 0x224c43e835704fa 0x1bb431f408183c2 0x2841df81550ab2))) (q (q (w 0x1e1c10985b90b7a 0x61418887da8167 0xc6413e887706ae 0x3dc040874b0166) (w 0x1d8433d89f7002a 0x130c474814f0066 0x22d418c81e111da 0x1d644668c2f1196)) (q (w 0x225c00e86050bbe 0x177c3ac88cd185e 0x15d414685b8803b 0x97c10340818a8e) (w 0x24dc45040b38166 0x21fc119884281bf 0x2222103c1850a02 0x81c1ab42858006)))) (q (q (q (w 0xc6400a82a504a6 0x1d6446588cd116a 0x57c00e856b0bbe 0x23c12f8082840f) (w 0x2d44103428d841a 0x27dc2d7828d034a 0x784474814f0066 0x1d6446688cb116a)) (q (w 0x57a103c01d0bbe 0x189405940df81be 0x19ec4fb801501ee 0xcc6178acb0ec2) (w 0x232c45a81e111d2 0x23b426184c50ba6 0x6d42ef8759119a 0x1b6432181548167))) (q (q (w 0x1e1c2de837f0802 0x16dc17285588537 0x1b6439a837f07f6 0x97c145820b0c62) (w 0x3dc05980e90536 0x1d8c33e89f7002a 0x13d461787610cf6 0x784474814f0066)) (q (w 0x23b426188cb116a 0x2ce2ef8759119a 0xfec2998bf50b6d 0x18c436c837f0716) (w 0x175c14d825f0516 0x6d4473420b840a 0xa2c31686270032 0x2cc10641b584be)))))) (q (q (q (q (q (w 0x37c10580e9036a 0x19ec4fb801501ee 0xcc27a8acb0ec2 0x22d40f088e9029e) (w 0x233447684c51196 0x81c00e85df0eb2 0xcc07481b4803b 0x2e44b040b3829e)) (q (w 0x261433080b301da 0x740d2820d051a 0x1a944fb801501ee 0x53c0198acb0eca) (w 0x232c45a81e111d2 0x233447684c50ba6 0x6bc00ec5df0eb2 0xcc187873c8167))) (q (q (w 0x23c00e88e9029e 0x27dc059820d04be 0x232c46688b503c2 0x10da06fc5df0eb2) (w 0x37c00180ed0172 0x23c12f864f0cc2 0x3dc00e80b3041a 0x53c01989f7002a)) (q (w 0x232c45a81e111d2 0x1d6446688ed0ba6 0x1244254401d8bbe 0x237c4a688b48167) (w 0x240c105888481bf 0x220c42d8961034a 0x37c0a78037185e 0x19ec3b2868f0d4a)))) (q (q (q (w 0x3b405c85db0ec2 0x13d41bf86d90cc6 0x174c00a80f70886 0x23a400e843911da) (w 0x237c0f088dd119a 0xde64d815e803b 0x6dc00cc019013d 0xdf45d68b36813f)) (q (w 0x6d600e870e81db 0x1ac43478019129d 0x30bc0db872d0d4a 0x2d9444b401983c2) (w 0x219422c840d0032 0x1e8444488a101da 0x5407b81e1036a 0x93a00cc389003a))) (q (q (w 0xecc50740ed8516 0x293406f41b59112 0x5400e818f04fa 0x18dc3b085da81bf) (w 0x5543798c72840f 0x13d407685bd071e 0x1d643b088cd0cf6 0x3dc0f080df0bb6)) (q (w 0x81c00c801d002a 0x5406f8212802b 0xd5a00ac20703c2 0x38c3eb4019865e) (w 0x640af401d8f52 0xc6430e830f08ea 0x232c15d89c9031e 0x6600a85850eb2))))) (q (q (q (q (w 0x64454886f0bfd 0x1d64465898b0622 0x31ec3e1401983c2 0x6415d82d50e1e) (w 0x663ac88cb03c2 0x186206fc3fb08bd 0xc64076c0150b0a 0xaec3ac88cb1392)) (q (w 0xd7c1b084f282ab 0x2740518212840f 0x271c16a409d82f6 0x262c0aa87c50576) (w 0x5560f087591196 0x22640ca80cd11b5 0x222c47c87490872 0x4a407b847b18f2))) (q (q (w 0x228c3a5815f030a 0x2c443b2868f11ee 0x233410380190592 0x262c45482bb02aa) (w 0x660f087591196 0x262c00c83110fc9 0x3b40f087591196 0x1d6446589c90632)) (q (w 0x5200cc5db0576 0x162c1f740cd8b16 0x16f405184a681db 0x9440af40a38802) (w 0x81e21c882282ab 0x1a940f0809f129d 0x232c4e187650d1e 0x54204fc2b30eb2)))) (q (q (q (w 0x99c3c8415182a6 0x194296420b84ca 0x184a112c223044a 0x265441141ff83fe) (w 0x8ce119815e849f 0x1062128c8d51145 0xa3625c84b5079a 0x18b214dc9091141)) (q (w 0x22ca08dc31b0236 0x47405f80bb0dfe 0x78c1cb811b0c4e 0x2cb40ba87ff03ca) (w 0x218421a87bf06fa 0x17ac17d84811126 0x1f7c19084e7125a 0x213c3cd82bb0536))) (q (q (w 0x2ee442806b05ee 0x10cc640847f04a1 0x1bfc31c80388237 0x10fc03584e70236) (w 0xbc41be800d0f7e 0x221417b892d10c2 0x1ac18e87de80d7 0x2282035c0bb104e)) (q (w 0x1ae03581d30bfa 0x2ee41f829b05e5 0x24e4163823914c5 0x1d9418a86a502be) (w 0x1b0c15980c71796 0x1f7c383808d0c06 0x55c41382ff0536 0x1ae035889f0176))))))) (q (q (q (q (q (q (w 0x23618c83a90159 0x2ea035c06b1141 0x1ae03587bf03fe 0x2bfa05dc32d1469) (w 0xa8c0af411b8096 0x74e150815e823b 0x57a0e6c1cd02bd 0x157c0af41c7838e)) (q (w 0x96612c815e84a3 0x57a129c25302bd 0x15dc0af429b8af2 0x1e603c815e8543) (w 0xac212ac25502bd 0xa740af42a38482 0x8d611a815e853b 0x15f203bc07702bd))) (q (q (w 0x9042c042a58482 0xafe2b1815e8563 0x15fa172c56502bd 0x8e40af42f38482) (w 0xa4e149815e8473 0x57a125c24b02bd 0x264c0af407380e6 0xc76533815e85f7)) (q (w 0x57a1afca3102bd 0x25bc0af4295852a 0xcbe197815e872f 0x57a1d9c9b902bd) (w 0x10a40af43cd91c6 0x1066510815e87c3 0x57a214c9d702bd 0x15bc0af44378efe)))) (q (q (q (w 0x6e00d815e88b3 0x57a248c87502bd 0x28ec0af44a791ae 0x13ce5f2815e8987) (w 0x323a299c97502bd 0x12640af45418482 0x150e3c4815e8933 0x57a2accbcf02bd)) (q (w 0x8dc0af43d987b2 0x157e486815e846f 0x57a2b1c2411939 0x1aac0af45658f1a) (w 0x15be616815e8ad7 0x57a1cec39d02bd 0x24d40af4575955e 0xf8e1f1815e8aef))) (q (q (w 0x57a148c29102bd 0x15ec0af4125824a 0x15ee12088568af3 0x57a2bec64702bd) (w 0x1a4c0af457f935e 0x17be62e815e8b03 0x57a114c22902bd 0x9045f745f19576)) (q (w 0x8fe11f815e8483 0x57a1f6c3ed02bd 0x309c432415f8782 0x2e3c3d443c19112) (w 0xf043e145f98fa2 0xb941dc43c19056 0x27ac5998bd88c23 0x18d661388828c27))))) (q (q (q (q (w 0xd6231dc06b0ff1 0x28340544115822a 0x2594079819c8153 0x27fc3d540f385da) (w 0x18f65ae885e833b 0x1ef444181a3184e 0x68e4ff8339104a 0x68e0d188d90fed)) (q (w 0x2fac17680f50211 0x209431a87bc81eb 0x25b407a863d0c6b 0x23643fb81a313fe) (w 0x68e25e8c2881eb 0x68c18c86af09b1 0x12f41be80e3087e 0xe1449f87f5033a))) (q (q (w 0x27fc079419d8716 0x67646c819d0fd2 0x20aa0d1c2030455 0x16bc01f831502be) (w 0x2222115c2ed0407 0x18f606385f91212 0x2d1417c82ed01c6 0xe1449f822b0e42)) (q (w 0x20a31fc19d0716 0x97c027873d061e 0x1e943b98b3901d6 0x2d14019863f0f76) (w 0xbe411582b303c2 0x24fc0db86050b5e 0x3ae1c58385033a 0x1dcc18c827d06a5)))) (q (q (q (w 0x78415981b70f4a 0x27fc31e87ba8457 0x24fc16487210456 0x3ac1c58385033a) (w 0x3dc079820281d7 0x3cc3d7419d81d6 0x3ae4ff819d01d6 0x9b430c85c10bd1)) (q (w 0x3ac4de80f5055e 0x67631a87f681e7 0x1b7a101c38b0781 0x80c56d851914ca) (w 0x2994257819d16a2 0xbb4075838b0696 0x3ce07982f705f2 0x3d428c8b6b0b89))) (q (q (w 0x67643c80f301d6 0x15a42e683cb09b9 0x3cc07a8519033a 0x149465840eb81d6) (w 0x272407286a881e7 0x14342a380f50fde 0x172c2e485190a4e 0x20740b382bb0826)) (q (w 0xcf4136813501e6 0x256c30c88410632 0x39607585d702ca 0x3ac1dc8c5b10c9) (w 0x3965ae80e50b3a 0x129a075c4091009 0xc543f240f3838a 0x39445488f710d6)))))) (q (q (q (q (q (w 0xad42fb853081eb 0x83a0b2c37d097a 0x1f5c243816517e6 0x87c48483150bf2) (w 0x11141c58205098e 0x59e43587e282cb 0x210461d831f10cd 0x6762eb86330afa)) (q (w 0x83c196886b0781 0x6740b3831106a6 0x6dc54481650a42 0x5961c580f513fe) (w 0x21ac18a89090fa1 0x59661b816510ca 0x27fc0b28a750f85 0x27fc46387aa82cb))) (q (q (w 0x11cc5c2416782ca 0x260c243882b10ca 0x222429382ab172a 0x59c0b280f50ffa) (w 0x2c2207aca89097a 0xb2c05881150112 0xaac5ca84511212 0x27fc0728527188e)) (q (w 0x59407a82d71512 0x2242d7879e8113 0x2c44de88968163 0x2262f5844b0112) (w 0x2c605681910c3d 0x2ba07ac14502f9 0x2be4ff80e508ae 0x17e208ac3c10ff9)))) (q (q (q (w 0x284c08a83151212 0x27fc04482ed033e 0x242418a87c682cb 0xbb44ff811502ca) (w 0x596509819f0112 0x1494057c389015d 0x5960cf8a1302ca 0x284c0b2886b0229)) (q (w 0x27fc04482ed033e 0x14940578a1282cb 0xb5a057c19f02ca 0xbdc3fe808905ee) (w 0xe2420f41658112 0x179425e81e10382 0x59e0b2852508a2 0x5f6286805103dd))) (q (q (w 0x59c2fc87d1070a 0x1f2c3ed87a7003a 0xbb40b282f70f52 0x1a7a0cec9ff0112) (w 0x67e06380e300a2 0x19b432889e310b5 0x7be063894f0d46 0x1f0c101c31507d9)) (q (w 0x59405789ff03de 0xc54435889683df 0x15bc62941ef83de 0x7bc18a882b072e) (w 0x6745ae808905da 0x250418a80f2833b 0x2d6c1c2851905da 0x3ce0ce808905ee))))) (q (q (q (q (w 0x3cc18a85d50781 0x27fc5ad816505da 0x86a079c19d0112 0x2d6c1c280f30bf2) (w 0xbdc17689ff033a 0x86a079c1650112 0x26c40b282ed0782 0x27fc5ad838501e6)) (q (w 0x1f0a0cec08905ee 0x59417b80af0046 0x27fc04482ed033a 0x1f0a011c0f31212) (w 0x2be07989ff18be 0xe1443283c102f9 0xf444480e302ce 0x12c40db89ff05da))) (q (q (w 0x3cc094819d0b5e 0xf605781650112 0x8c01e847b072d 0x23dc454402381e6) (w 0x8e07280f30046 0x1474174845d0211 0x166c3ea403d8556 0x2fc07f408989ba)) (q (w 0x71401b40af81ba 0x2fe19683cc806f 0xca206ecaeb0105 0x39662a84831886) (w 0x20a079c88d0529 0xff45748a9704ba 0x111433481048107 0x5960118a8a8213)))) (q (q (q (w 0x12040b2811f0fc9 0x139c27087cd125a 0x59e14e858082cb 0x135a0b2c2f702c9) (w 0x2cf43ed417d88aa 0x316c5558c150ade 0x1f1c01187df0fc6 0x22a0cec7cb02ca)) (q (w 0x594283891904ee 0xa2c0e7408b833a 0xe6c4d08a1b06ce 0x19b433e8637162e) (w 0xfec02886a30d42 0x2b9431441cf888a 0x286c4e6828b0706 0x111402886370cea))) (q (q (w 0x2f5c0ec862f0db2 0x40a0f7c1cf145a 0xa3c314838301c6 0x1b640f7866b162e) (w 0x111402881d90c5e 0x73e0e78bd7145a 0x6640e7801d1239 0x1f2c3e7877b0f4e)) (q (w 0x8c3ef808b0fb6 0x6742f287d100a2 0xbb40b287c70f52 0x22e1c28276803b) (w 0x139c00ec2f90039 0x1f1c2a58b8e8333 0x1ea20cec7a902ca 0x1f4427388d302fa))))))))) (q (q (q (q (q (q (q (q (w 0x1f1c01187df0442 0x22043ed87e302ca 0x2adc0ce4165803a 0x742f581650bae) (w 0x5f422887d082fb 0x74273801d0bd6 0x74434842e82fb 0x8c0be819902ca)) (q (w 0x249c42c888e803b 0xa2c10485490a9e 0x12940ef85bd1336 0x23342c58a6d02c2) (w 0xec439941658eda 0x1014256417d8aae 0x6760d387e48333 0x15ac17582d90e95))) (q (q (w 0x73e0c78294834f 0x261a0f7c19d0f95 0x110c1cd42098ac2 0x474129421b87f6) (w 0x60a10fc2351256 0x30543f140b18162 0x80403e86028307 0xe8a03ec1830fc6)) (q (w 0x19ec3b1867d154a 0x17fa0c1c3630ec2 0x4ce3f1813304ea 0x16fa100c9dd0799) (w 0x1e42115c7951172 0x82c2dc825d04be 0x1f8408f819c84bf 0x1f2c27087cd003a)))) (q (q (q (w 0xba46048418833b 0x1d6c4a5819d1466 0x1f6c00e87e10bb6 0x1f7c03e84e10f9a) (w 0xcb40f7419d8266 0x743f0819d0666 0x1f8a0cec4e10f9a 0x39c31041ef89ae)) (q (w 0xfdc3ba8393156a 0x2ed42c2858f0fae 0x1f9401786c90bda 0x5c1c8811f0e1e) (w 0x75c2138aef0fc6 0x15446048a1b0f9a 0x7bc143830f1926 0x1a3c3bd819d0f8e))) (q (q (w 0x19ec3ad894b0eca 0x4cc3ef85db0ec2 0x743f0807d0fb6 0x22246448842803b) (w 0x62c00e407d8f86 0x10442d0837281cf 0x4ce1fa85bc823f 0x23ca0c5c5050ab5)) (q (w 0x22a20cec8a9062a 0x6760ce801d1212 0x7202ac62500a9 0x165400541ef88de) (w 0x95a136c5231366 0x720fbc1f70a2a 0xa3e18a82579212 0x72086c05f0219))))) (q (q (q (q (w 0x2c4c50a401b8036 0x6a60d481d911ce 0xa560bc8bb50209 0x18420b3c2f702cd) (w 0x34400e429b8536 0xb2e14e835a81a3 0xb5e432865b1111 0x2de20c3c1870039)) (q (w 0x274216cc1510ed2 0x4d451f434b9886 0xe4e011863a86e7 0x15621d1cb9d0ff9) (w 0x71c0aa43b1838e 0xe8c41541c78522 0xe8e5ba87fc8523 0x29221e5c27d1731))) (q (q (w 0x7ec0ac43cd831e 0x15920acc2df05c2 0x23aa0fdc23313ba 0x1c3c43242e181ee) (w 0x1026001882a87eb 0x23141ea441f9112 0x7f60fe854487ab 0x248a217c2bf0afd)) (q (w 0xe241d3445587c2 0x5060a0801c874f 0x170a22eca77021d 0x30cc047446f8942) (w 0x23e195873d0d7a 0x842239c2ab0799 0x1352250c031006a 0x13c21dfc3bb077e)))) (q (q (q (w 0x28543c144a7898a 0x1b7a019c033006a 0x8c4bb44af876a 0x11de23b85ee8963) (w 0x2192270c4411111 0xf42273c5bd07f6 0x26c00840ab8156 0x9617580248023)) (q (w 0xf6204dc4c707a9 0xaac3f841d383a6 0xf5622489de87a3 0x109a00bc017132d) (w 0xd7436543d98aa2 0x87e0e2821e884f 0x67a224c44719b1 0x3401e419f887e))) (q (q (w 0x143621e8736807b 0x194a11fc3b5047d 0x2a8411e43b59682 0x29601d80a4847b) (w 0x6721c8c2050721 0x18540ce43418682 0x14662cf819c8a2b 0x672291c59d0339)) (q (w 0xce40ce45258b46 0xcce199819c8673 0x672293c5a70339 0xcec0ce4347868e) (w 0xcf619e819c8677 0x6721a2c3450339 0x16940ce43438686 0x11d623a819c8a63)))))) (q (q (q (q (q (w 0x6722a2c61d0339 0x186c0ce454b8c32 0x67630b819c8ab3 0x16aa24bc605092d) (w 0x18142d6455b8c0a 0x4de09b801c8ad3 0x72091c1230039 0x11e400e41398272)) (q (w 0x1e603c801c88f3 0x7203ac0750039 0x61400e447b88f6 0x6260c4801c830b) (w 0x7206ac0d50039 0x1cc00e407780ee 0x5fe0bf801c80e7 0x72236c46d0039))) (q (q (w 0x4fc00e413d827a 0x7609d801c827f 0x64a03dc12900f5 0x12f447d41298252) (w 0x152a09dc5850a32 0x14c401641938a4a 0x1dd42608424805b 0x87456e8a990422)) (q (w 0x1a843b6866d0c6e 0x6dc163869d0d46 0x17dc15a844500a2 0x2b446288b78843b) (w 0x19bc233894b0e26 0x23c44f486130cce 0x1440db80c702ea 0x1bd4656457d888a)))) (q (q (q (w 0x16761a085448b37 0x10aa2cfc43f1455 0x168e06885a183de 0x9c22d2c3410a95) (w 0x92c18542718a7e 0x1cc09f424b827e 0x143e2878cb08b4f 0xd6a2d5c1270039)) (q (w 0xaac2d6c2f5030a 0x170e19c854a8b83 0x12e22e6c3390ab1 0x9bc19b8413092e) (w 0x2daa24bc18f0672 0x5a414c44b987ae 0x14440ce854b0926 0xcf419d809682d3))) (q (q (w 0x15a40d1805f0533 0x5441541a384f2 0x13845ff42798ffa 0x9441dc433b912e) (w 0xcee19d87c284a3 0x8c249c70f1149 0x189c07481e68a23 0x1bd439d84310d02)) (q (w 0x1d641328597037a 0xdf447d89f1032e 0x222421e88ff166e 0x21943fe8169097a) (w 0x1c3c2d787a110a6 0x14fc29b85110a8e 0x225c38783d70562 0x5a61eb82510e1e))))) (q (q (q (q (w 0x84426a838d0859 0x1bd4347894b08fe 0x1d943ad819d03ae 0x2ffc2ef802d0eb2) (w 0x14fc0d98889087a 0x21945808459112e 0x1c3c1eb854702d2 0x11620b4c4b90a22)) (q (w 0xdca0cbc1ef062a 0x7ba012c2eb004a 0x2414444419d862a 0x1ff4452882b037b) (w 0x79e011870f10ca 0x94609a818f06b5 0x180a014c0290281 0x2b24574426588f6))) (q (q (w 0xb9450742b180a2 0xdce06c8ae285cb 0x308a014c0290b45 0x31dc0a0438d8ba6) (w 0x210c519882a87af 0x12e615a82b30863 0x135600d80770ecd 0x7bc07385118282)) (q (w 0xc542bc88428ad3 0x113a2eac2f50622 0xb4c06c8111050a 0x2f415982f50632) (w 0x1a94006882b12c2 0x176c3ac88cb0eca 0xbd42ea818506aa 0xcb41f9882a8223)))) (q (q (q (w 0x14041aa45e98632 0x7d42804297852e 0x1ff4136886483eb 0xf1c421426d912e) (w 0xba43e183110072 0x8cc18343c7801a 0x129c29c89148bdf 0x244c45c888f03c6)) (q (w 0x36c439804d1162 0x11944888105062a 0x31c01c844908ce 0x2334221841b02ea) (w 0x19ec3b286390eb2 0x210a20dc9c50ec2 0x17543e144498622 0x81442987a10836))) (q (q (w 0x110c1e3882b10ca 0x21944e287650c72 0x106e19c8358878f 0xa8a232c5190a95) (w 0x11942a583590a4e 0x119e4ff88a48547 0xf4c0c6811d06a1 0x502253c33905d6)) (q (w 0x6c3b380d504ea 0x17560398339063a 0x1444e5896b14f1 0x14c40fe85028bf3) (w 0x86c5fb89ca83fb 0xa64232450380a2 0x184e0ba87048c0b 0x156224ec4390939))))))) (q (q (q (q (q (q (w 0x1ea30ac00f08ea 0x1ee12a8253004e 0x17ba30bc1230611 0xd1430b45ef8686) (w 0xd1e1a382de868b 0x277209fc9fd027d 0xa4e1a983550526 0x16ea30bc189012d)) (q (w 0xde40bf8189065e 0x177c46882d486f3 0x25a16ac44101c6 0x5022ddc7850246) (w 0x152a23cc47900f2 0x186e04b86198a4e 0x187604b818906ad 0x187e2c280150a31))) (q (q (w 0x36c50646338a96 0x12da31ac88f1182 0x4d456a44b78a2a 0x18f614783ec8a2b) (w 0x152a31fc29906ad 0x149c4ee46438666 0xc6455880628a4f 0xd5c23a832e80c7)) (q (w 0x2a323c3330ab2 0x19260a0812500ee 0x49e0f781270b4d 0x7bc22780d10051) (w 0x92e091824a8053 0x4f41d089fd0965 0x3442d18029022e 0xd422d3c1ef089e)))) (q (q (q (w 0xcba326c29d05d2 0xd6c1aa864f867a 0x25a17cc18505f2 0xbb41bc46538bde) (w 0xc6408682988caf 0x19661998306821b 0x16ec0c482a906a1 0x149c32342a9867e)) (q (w 0xbac51f45278c86 0xd061a082de8b77 0xce41748a1113b9 0x197623a85cc8cb7) (w 0xba432d841b001e 0x14ae17b852a8cb7 0xcb4326833f13b9 0x18f444b466185d2))) (q (q (w 0x19a628786048cc7 0xa20c9c3430325 0x11b42ff4343830e 0x19b605e814088db) (w 0x19be4f88aef0479 0x165a33ac70f0f85 0xf0c444453d8a7a 0x283a348c2bb0b2f)) (q (w 0x1be427e4693900e 0x38c18c81d70a8a 0x13f61598a0905aa 0x4f20f9c1f3068d) (w 0x194a087c10f14ee 0xbac1bc4345868a 0x8c2908a58868f 0x229432b882a8ca7))))) (q (q (q (q (w 0xcbc093863e8d33 0x112c32384b508ea 0x1172093c0e703de 0x168c256813d0742) (w 0x39c22780d10052 0x193c1ad43a183de 0x49c1d082fd0aca 0x1974197412781ce)) (q (w 0x49c19c83570743 0x10fc5db445d81ce 0x38c2f28865152e 0x22844448287167a) (w 0x12d423f80230376 0x1ff407381ef0896 0x11744ff86630f86 0x10fe45283e71056))) (q (q (w 0x190a22ec9dd06ad 0x2222293c5271686 0x149c1ef419f833e 0x20ac4a7869d119a) (w 0x27fc33a80c707ce 0xc5433187fd087e 0xa6415143df887e 0xbac19c83548547)) (q (w 0xf7c452443f831e 0x49e164812687bf 0x152a293c3330975 0x11ac0cc463f8a62) (w 0x222421e88651602 0x193e31f8b008333 0x12d42c2846b002a 0xd5c19784750a8a)))) (q (q (q (w 0x63c0938527089e 0x49e1ef87fd0cea 0xccc293c30f1085 0x1edc2028b008cbb) (w 0x178c2278198880b 0x11c420288650722 0x63c2eb8b3d0c7e 0x198c1ef87fd0cba)) (q (w 0x151423a82dc8333 0x19740cc88a10c3e 0xc540c787fd07be 0xd5a093c1270cea) (w 0x14942e1419981ce 0xe4666b832e85bb 0x49c33a843f1055 0x101617d845c824f))) (q (q (w 0x222422ec44109d9 0x210a238c82b08fe 0x156418c83330d22 0xf7c415847109db) (w 0x101425d4471824e 0xce423a832f0332 0x101623885cd08e2 0x154437585f90cdd)) (q (w 0x1d6437a81b3050e 0x1d6c4a587650d1e 0x101a238c4410bbe 0xc5403a854706c6) (w 0xcec20a8b0110ca 0x1194291813b012e 0x6cc07b85a50326 0x20ac19c844108ea)))))) (q (q (q (q (q (w 0x11c4450819d08ba 0x1ff4429847f1112 0x198c20283df024e 0x20aa03ac4050a4e) (w 0x49c03a85cd09da 0xbd4612407587be 0xc1a093c191089e 0x18540cc413b83f6)) (q (w 0xcee27488a48323 0xacc17a87c30b2e 0x12ea1efc31900ea 0x64419d85d70276) (w 0x1d441582f507be 0x1d41ef8191062a 0x49c33a413b9056 0xaec18c88890786))) (q (q (w 0xcec41583331086 0x12ea15dc0750532 0x1d414e81990b02 0xd5219dc2bb0276) (w 0x113c14643df81ce 0xcec18a83de851b 0x1d432d813b0576 0x14fc15240758e1e)) (q (w 0x198a09dc5fd18b6 0x51416942a59352 0xacc12f817b028e 0x195418082d0828f) (w 0x12f415981ad03c6 0x5e00b84cc82f7 0xaee2a5833307d5 0x9143fe8ca91055)))) (q (q (q (w 0x6ec4f885df0eca 0x145414c42d39872 0x12c444f4301867a 0xd4c0c083548677) (w 0x57430b41818602 0xccc0c983570ab2 0xd4c0ae81488327 0xccc321855906aa)) (q (w 0x229417b83eb0293 0x4ec15d415d851e 0x5743fd813b8046 0xc061998a348577) (w 0x5760ae82bb0ff9 0x21042e182730cb1 0x16bc59e830f1052 0x574331813b0676))) (q (q (w 0x9ce01188a08277 0x210432185850619 0x302438f8747061e 0x57409d88a504e6) (w 0x48c0ea413b8cc6 0x64c155813505a6 0xc3c42183151142 0xaac0c942a7854e)) (q (w 0xccc17482a88577 0x4ec14782a68553 0xa6209dc0750cc6 0xa9e1a9835b0312) (w 0xb4e14c817f06a9 0x124089800f03e9 0x126032851708a6 0x19624a85410b39))))) (q (q (q (q (w 0x44e4ff82571149 0x2a5c1fd86891929 0xa1c3e185e510ca 0x190c2c282730aa2) (w 0x44c452830f1082 0x6ec09d807504ae 0x44e18a815d0cc6 0xd420aec5c10ff9)) (q (w 0x210c17a8333052e 0x61414782410ffa 0xa5e15d852683eb 0x7a450a42bb8ffa) (w 0x97c002886d0d06 0xa2441580c10982 0xaa45ea88fd099e 0x232c352894b0cf6))) (q (q (w 0x1d8425c84471086 0x9043ac87650eb6 0x1e8442987fd0f86 0xaec31d85510bb6) (w 0x6ec089813b00ea 0x160fa828f0cc6 0x146418786431085 0x7d42cc88a083eb)) (q (w 0x198c089813b000a 0x185a002c315051e 0x9cc452411382fe 0xa7417b82a68277) (w 0x16aa0fac7fd114a 0xccc19e829900e6 0x50c31442a9800a 0x9f419780a31712)))) (q (q (q (w 0x15641ab858508fe 0xa742d640a38a96 0x146429086688577 0xc641d48298861b) (w 0xad44bd899086ab 0x174c15b8ac28753 0x22f416380c511e2 0x18e44a583df97ae)) (q (w 0xfae3b2875b0d4a 0x28e30c85010145 0x245a202c00507d9 0xce41a94407974e) (w 0x222421a84071056 0x31c14e82f70bd6 0x1f0c0fa87fd02ea 0x1a2a0fac8a513fe))) (q (q (w 0x280c267440783c2 0x1ab44a586370cee 0x70221ac4bd0d52 0x6e60db84350372) (w 0x11143318c7b0d3d 0x10d63e1886500a2 0x2a5c18b828b0635 0x19ac465863709b2)) (q (w 0x189c35b85530cca 0x2224071891d03b2 0x14421a80c10192 0x6e42f28865088a) (w 0x6dc42987a10d32 0x1d400281f50276 0x22944ff87c30cc6 0xc4c5a3431b880a)))))))) (q (q (q (q (q (q (q (w 0x198c203882b158e 0xd4a189c2050046 0x2584199882b05da 0xc4413e88bb1082) (w 0x23c402889e90cce 0xc4c2f28865088a 0x6dc18d8175018e 0x4ec4ff87c303ea)) (q (w 0x10140028075114a 0x43441541f58cc6 0x61400682f50766 0x233434788b6821b) (w 0xc4e3ac8765013e 0x20ac0db80f70bb6 0x11e4327431b868e 0xc6c15480d1030a))) (q (q (w 0x34408687fd030a 0x198c202800503ea 0x1e445238796821b 0xc6e29884fa8553) (w 0x22220bbc45902ed 0x5dc432838709fa 0x25c37a84470a4a 0xd542b2818902fe)) (q (w 0x214c3b286a511fa 0x20ac15987591196 0x2f2c2eb82a705d2 0x18820bbc29d0f86) (w 0x5ec2a783878182 0x23f44f8841512c2 0x117c4be44078566 0x21b431382950802)))) (q (q (q (w 0xb1406dc0ff01b6 0x1c5431c8447035a 0x23f43b0867b0ec6 0xacc5e587650d4a) (w 0x30406f892e858b 0x2584568840702f6 0x5dc45082c5082a 0x25c12d85ef1086)) (q (w 0x15940b5817f0312 0x252c38a88fd06aa 0x1d6c3b188cb0d4a 0x1e845e587590eca) (w 0x1f0c22385d710a6 0xa9c174882b0566 0x151c12f40df853a 0xc64199807c82ef))) (q (q (w 0x1d6446585d70aca 0x186a0bdc82b0bb6 0x5ec0bf8189069a 0x198c15382e901be) (w 0xa740fa810d00ea 0x37e00284050ffa 0x2c020bdc5291111 0x25a12dc16b08f2)) (q (w 0x19340bf818903e6 0xc5a0f9c33905d2 0x189c35b8c7b0152 0x214c3d08a2d0352) (w 0x18e43ac88cb088e 0x1d943528bd70d1e 0x226a054c7c31796 0xad41738843144e))))) (q (q (q (q (w 0x188407c8c84858b 0x36416288fd058e 0x2f5c0db82050f42 0x11431042c58f86) (w 0xd361638101056e 0x66c13085b30a79 0x76c36889f909e2 0xb0c1b486210d8e)) (q (w 0x1e84162834d0192 0x18e43ac88cd0bae 0x1d943528bd70d1e 0x27c420a83c5097a) (w 0xac20cdc1b70f86 0x2a5c13e835702d6 0x1a3c31c83790336 0x1f0c0db83390eca))) (q (q (w 0xd140c485d48337 0x66a130c2b51086 0x2f2c054882b088e 0x3e435c419b8f86) (w 0x1e41ee40f981b2 0xfc42a38caf1602 0xa0c59285bd0b72 0x9f430e407984ea)) (q (w 0x7ac32589f90286 0x1e84312867f00f2 0xcd418b407990a6 0x1b1435d88890702) (w 0x109c1b486c70d9e 0x130457784d10a9e 0x2284568861900f2 0x219407c8a0d061a)))) (q (q (q (w 0x1d943478639088e 0x1d8433d875b1296 0x20ac19c863f1796 0x1e412d82b080f3) (w 0x1a3c31c84470c7e 0x20ac19c8bcb0eca 0x23f4163819b017a 0x2f5c054882b04c2)) (q (w 0x6dc5e587650d4a 0x1d408687c301be 0x7d43318405000a 0x2a62bc844880f3) (w 0xccc1d985ef0a01 0x1ff403c80050976 0x145c11640df880a 0x101406f87c281f3))) (q (q (w 0x7d45e5807481bf 0x3284415410d81be 0x1ff414e835305d2 0x18e425d8333018e) (w 0x1d406f810d0eca 0x37e2028079000a 0x6f404f8c390bb1 0x1c5433d80a2813f)) (q (w 0x4c406580c30d1e 0x1d943b187610666 0x22842ed84bb11ce 0x6dc4298865061a) (w 0xccc23288a08147 0x4c409684bb0efa 0x27c051844311b6 0xbac054409f8f86)))))) (q (q (q (q (q (w 0x27e3e1809f1056 0x5d406383eb1795 0x37c0db809f088e 0x10143d081f500f2) (w 0x1600280750cc6 0x18ca03ac1b70625 0x148415340798666 0x28e1c88350813f)) (q (w 0x25a054c2ed00b5 0xd5c0bf818905ba 0xcba06fc3390a42 0x436153811d05a6) (w 0x1fa208ec1370615 0x1c4591413785ee 0x4d2038c88f0c96 0x4d61ab83090246))) (q (q (w 0x6620a1c2570275 0x6f6196819b84fa 0x12920f5c3230c59 0x251c4a286270696) (w 0x1433184bf0982 0xc540a141f58eda 0x8b60c287528287 0x8b453a8285007d)) (q (w 0x50c31d822d800a 0x984387815c84c3 0xa3c444415d8c76 0xa9e002800304c3) (w 0xcb419f8113146d 0x1ff417482411086 0xfc0f6854704ca 0x198c31d81bb054e)))) (q (q (q (w 0x232c04642418286 0x210c3ac836719a2 0xb8418789cb082a 0xacc0f783bd10ca) (w 0x39c38788530376 0xa9c51c803e854f 0x90438786750ffa 0x57431d81430cc6)) (q (w 0xc53a88888483 0x149a153c0050c76 0x29d401f87fd1466 0x90431d8143054e) (w 0x232c18c8c7c854f 0x21944e5875919a2 0x1c3c25c80e7023e 0x28e4415411f833a))) (q (q (w 0x1c3c33a87fd023e 0x18ec0ae8241054e 0x2d41d3411f8286 0x9a404b886100c2) (w 0x22141a88123108a 0x20fc196889d03aa 0xfc175855d0a5e 0x175c07b8075030a)) (q (w 0xd8c2ed830f040a 0x198c0dd800512ce 0x1d60ed862080c3 0x6ec12189f91616) (w 0x1d644668b410d1e 0x252c4618555097a 0x1d943528bd70eb6 0xa3c3e18447048e))))) (q (q (q (q (w 0x252c46187650d1e 0x6ec4b385db0eb6 0x2282030c0610cc6 0xd2205ac22d051e) (w 0x48e15981a9145a 0x174c15b8b0b1449 0x22f41638555048a 0x2f5c3ad894b0d1e)) (q (w 0x5760dd87650d4a 0x198c560871d03e9 0xcb43ee89f8845b 0x111c0dd830f1086) (w 0xec32542418f86 0x1c741168625189a 0x90413f824515de 0x1db40ae80c90586))) (q (q (w 0x48c01f87630e2a 0x232c3478bd70236 0x214c3e184470eb2 0x2d40308a750f42) (w 0x1d94352875b1296 0x198c0dd80050bb6 0x2bbc62a84aa82bb 0x5c43ba83290c96)) (q (w 0x2a5c57482b104fe 0x48c01f832d02ba 0x210c2238bd70236 0x29d43d088530f86) (w 0x1d643b688cb0376 0x1d6c4a5868f0c72 0x176c3b286a5061e 0x2d403080050cc6)))) (q (q (q (w 0x228423d869480c3 0xa2030c30f00c2 0xa60c3819d05de 0xa405ac70f1141) (w 0xa60a1811f00c2 0x9f4058857306ad 0x219418785f91086 0x175c387819d077a)) (q (w 0x2d433a80e7040a 0x198c08f80610052 0x2b2014c3150286 0x1861ad83530312) (w 0xef208dc4850f5d 0x2b4a08fc0e703de 0x1bf431885f30916 0x4da0a1c6d30db2))) (q (q (w 0xa3c45241378152 0x210409b806082bb 0x2cc44bc85f7064e 0x249c0a1837f090e) (w 0x2d045008acb094a 0xa0438d88cd0eda 0x302420083f704fa 0x1d142c584bd04d6)) (q (w 0xa41c586630bca 0x1792030c00502ba 0x198c0ae806114d2 0xa42030c0050052) (w 0x1ff41438551168e 0x14ac08580290cc6 0x184208870f114a 0x1c3c3fe4061862a))))))) (q (q (w 0x263c48f87b882e3 0x18b40608b1e830f 0xc9c16388fd099e 0x1c4438d8c63064a) (w 0x38c03386650d3a 0x111444484870b36 0x1e8442988650f86 0x6ec2a882b3051e)) (q (w 0x5744ff80610cc6 0x7da0cec0050052 0x219441583fb0e8a 0x67409b828f0ffa) (w 0x18400280290cc6 0x13782ba 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,572023679639806007),(2,1867902),(3,12282306720),(5,1327236),(6,12282306713),(7,11879653534),(8,1207009233309114377),(10,544996034964021289),(11,7220805244477473162485590185345033),(12,544992183720534057),(13,102815276302364),(14,720660612707876892),(15,534850550051491080441796223129),(16,9187509983536232071320),(17,2040049),(18,8892186428073659539552),(20,15301738541),(22,1058455874735947878),(23,13577312605488510509097),(25,20805238791),(27,125907236053036),(28,10330613578821661827094),(29,945892580172179104599559045151),(30,72846230141391558111731808),(31,100063074762780),(33,10920981420936351850501),(35,212945636025510547506212257796),(36,7416419872881677336678),(41,9740061028098951421956),(42,27038906576266518419100255701950762181175694901252),(43,9740205152083120300036),(44,7969822190145161535621),(45,136351723749416),(48,125357815431213),(49,945846945583946652945073709115),(50,463044889358518253313327898669),(51,4685909891718998056985),(52,900803498022609028),(53,16107511920),(54,900812294652502148),(55,12986944728738331598869),(56,3969679664104289816447114647418803176666611716),(57,79724055724060),(58,2089276377825304019882875019116548),(59,77524495597596),(60,8892172885935675334697),(61,71334150421572197374328861),(62,11438116335070801805367),(63,828762948092756070),(64,111230510524526194458476585),(65,402912933593926429467952157338321343946758),(66,6715348961458999623708),(67,594277717746996138682736648340),(68,8892407133596888637542),(69,8560190070193539817574),(70,6288019926748107240219572781129732),(71,27039185402280499852508968363459540015586169995270),(72,57430876338229554359500903),(73,139104864895004),(74,32039854976030800305553436),(75,11678236816),(77,15906676848),(78,6003707145557400452708510323638278),(79,1085468673722122268),(81,7010591510957118398508),(82,65139920545477648263511426641215291398),(83,4203863352142853077663242675451479201369358342),(84,101717107474472),(85,131955422724237),(86,12819325072),(87,84628054391811776824156179),(88,132503702012000),(89,7140274776597630137997032073461790),(90,16107044960),(93,842274297670336615),(95,1085470326815719468),(98,84628054184646193965113349),(102,4686017992406457573417),(103,8744810659159710703764),(104,10268876828),(105,89070710726742),(106,10000310300),(107,83572884013085),(109,18481945472231125049636701177086190333274659206295345264902148),(110,58488303684600688019827368506857603078),(111,1085468123966308380),(114,63473212966836086087627730144525942790),(115,10805313564),(117,1085486271210717280),(118,38387896323316145659297880),(119,46528618580245311527752238998231334920),(121,842273745900716076),(122,29015916919840063881347078),(124,7416383844085396611174),(129,10330613570575056158737),(131,110513200898150),(132,279803768724151286813908172808),(133,136902687375456),(134,101163525832732),(135,544758905995162013824277610524),(136,9297920205607802970148),(137,11678261276),(138,9298059833141921775719),(141,6715299459800746434584),(142,7010605014609241939996),(143,132504640815132),(144,386607625975242043052543571850766057619468),(145,3457034782832305192788013081773731847996571654),(146,12550692908),(147,819748051182821472),(148,5940563244048148340765),(151,381130873798179934302814576795383159128068),(153,13577312605486430363696),(154,1085471976351596572),(155,1026886692248068136),(156,121506840666140),(157,16912416880),(158,990879889287708700),(159,8228238751057801478172),(160,990879888884989980),(161,4259887443359068207959252269838435434885152774),(163,61150775632890354076322567826241093638),(164,12550865022),(165,130881457555898974932819993),(166,15237582624162864029737),(168,170430678097951),(170,792727003912568876),(171,12550856873),(172,7010591510957185433702),(173,105014837387408),(174,16643981357),(175,139100435169324),(176,68623971428221527998218611217848934406),(177,14966546529),(178,37729114731857815948842153324800687219456979705862),(179,1121499122894635052),(180,8892398118149148360800),(182,84628054247696038992486420),(183,240175178659952687695150686214),(184,11275075624),(187,13578199884434426486831),(189,129666591776601273631432729),(190,33853944816848729199362092),(191,10805829660),(192,132503500431486),(193,7647055273373572719143816627093577),(194,10805780508),(195,314473646385385896419793641534),(196,10805714972),(197,132506923606118),(199,10805780576),(200,855776846389444636),(201,1085470326345678876),(203,132507057758304),(204,104465416585244),(205,104460047491100),(207,76166053206817539455426585),(208,139100503080984),(209,39715433032383527419405056704624402535),(211,10921314765381955362857),(212,93702672037591191327629337),(216,12618144953603694714902),(218,54982024544300),(220,4169428086949006352409),(222,842273742075076636),(224,1396172513025007638),(226,125905155678252),(227,6272654180269088088108),(228,125905424130092),(230,125905155432492),(231,842273745900666924),(232,38387564223370526038818852),(233,1085493418237698092),(234,12550856858),(243,72845160149158389667897440),(244,10847144907794660253730),(245,119688341898602225726521350),(246,544994935452770340),(247,14831845404),(248,92919941062758),(249,824251648997425180),(250,37727553464632970385580629828223815639702653943812),(252,100616522457190),(253,614075690361882343953763401772),(254,71335294218790557849731174),(255,12550742169),(256,1085471975478657068),(257,2072605),(259,819721659145199670),(260,1085493415284359212),(261,170431751839791),(263,16711630906),(268,314473344153958017109110480955),(269,99136381829425519143714824),(270,172882219810333074155649712939800627191828),(271,1062975418691510316),(272,136902688047206),(274,41210936212193543456770558058296451175),(276,8892402629995650072620),(277,4103759087768403234527247899160817476634279942),(279,127556771430439),(280,2150098839976533167854894152990724),(281,102816082649132),(282,102815814148140),(283,1058437182904361004),(284,129205167022124),(285,138554170384412),(286,56826565858344053000761772254293073924),(287,72846488490392428758827052),(292,106389641527147773028442129),(293,544751048161878524514430976028),(294,1338775219638260272020190000185348),(295,34897455407539651944502304778142154461572298416134),(296,1085468675870498912),(297,1062946280492531756),(298,1062946280492335148),(299,2072604),(300,1062946280089681964),(301,9298212936829232226332),(303,13578199816264370020399),(304,704557),(305,10846969271807239315490),(306,16980475932),(310,138545176576040),(311,12819292304),(312,1067482319873966182),(313,16913473648),(314,15705284636),(315,8560181062994285076582),(316,9297978760648893251687),(317,72844791187259170500165734),(322,1134976933206695991),(324,13577312604388260683793),(326,72543740432054374196445280),(327,2072621),(329,104465953456172),(330,7464620014721953866697271475863569),(331,9298244473576998936604),(332,12818972798),(333,16980484140),(334,11879653420),(335,99135717629535929439035400),(336,130307497500716),(337,55616786528936822118858797),(338,1603406818918064164),(340,51508923629220520199436487372390318084),(342,7464206541842137955266714042351622),(348,8117540274417870086292),(349,92919000563740),(350,59485528957200231372036462875813158918),(351,130307900350508),(352,1878068121601269795),(357,101166412464172),(358,13208332666024256495639),(362,4464503909245218242585),(363,9298059802901660622945),(364,63477776974471430240255609680217694239),(365,13208693008427788386405),(368,109959283679257),(369,7140141079376504256079482105135121),(370,139103992283180),(375,1085488469965480032),(376,136901479964774),(377,9298240007368015970349),(380,1121480428310855708),(381,102816619552812),(384,6899911046515397738599),(397,1058473466921992294),(398,129205368479788),(400,16711983273),(404,19042721724462630468452358),(407,11879563308),(409,12819325054),(412,12819292286),(413,139104864895088),(414,12819095678),(415,842274297670394025),(416,842274297670320254),(417,1026930676471693340),(419,100615581958172),(431,6899875010021461950508),(436,1459208065542299652),(437,10921215625709496877081),(438,16175112393),(440,120959769190533),(441,12618253059788175581271),(444,101167351037980),(445,130848729391143),(447,179226167279687),(449,179227241136199),(450,1638599),(451,188188649181934683414364995588),(452,1630311),(454,1603336997580464133),(457,16711024680),(459,139104395952172),(462,842266049990410284),(463,1004369244270026825),(464,824256047044362284),(465,10921607491104350248968),(466,106389051208818866430140441),(468,2435199925501791617028),(469,3911128627874894463004),(470,544992183451983894),(472,6899870506420291018796),(473,855776848671612972),(474,7261375016049396599697895212695568),(475,9298077850285451821100),(476,1917132),(479,1603336998117548068),(480,9298059833140847632425),(481,4464503913093844582425),(483,623982232326356884605954170909),(485,104465953071137),(486,96768365895776),(488,1085497266058633312),(489,100615582777446),(490,84629271813875194875027476),(491,68916889258313776574398492),(492,1603343596529418285),(493,1085497267938001065),(495,266418963468365997831345495199165798116991890287132678),(496,15369281580),(497,1062975417483051052),(498,132503701889177),(499,16711606368),(500,40047821160970891077406837174342312033),(502,2072620),(503,4686022500404601536600),(505,544983387828838425),(506,13422559304),(508,139095737892908),(511,13577312604386650095633),(513,4464621028127384379433),(516,9297978738108904775767),(517,8117540282662395191392),(518,132505178546272),(519,114912455172192),(520,14564270176),(521,132505178087520),(523,941364485729419361),(524,104465954054188),(525,828762948562583678),(526,4464575984983681343510),(527,1135007170179309665),(529,3732416491514145200980609972494409),(530,227057674764347),(531,3911115109379162546180),(532,125907840032812),(535,129207985283116),(536,1135000021675491382),(539,15906676780),(543,100615582629984),(548,16912957469),(549,16711884896),(550,16980353120),(551,14563876960),(554,125907571097644),(555,136903761928288),(556,16175177772),(557,1116976276981882953),(560,15237560095721850101786),(563,16912687224),(565,14832738400),(566,16979329052),(567,72846562344937562622722145),(569,132502493798496),(570,122606217838688),(571,16980221996),(572,923325894473646108),(573,16980353052),(574,786518),(576,16711491686),(580,12618009843965538852895),(583,172882219891447854267765631997889447329798),(584,1044961021389996076),(585,16643981408),(587,8892303526063158534240),(588,1085493417432391724),(590,106390158144070977000759376),(592,162730472669191),(593,11437553330685313736729),(594,1720444884026663003),(595,824242852904878124),(598,990910679237263456),(599,132506722279629),(601,8191345279406278180960),(602,999920078052130912),(603,72241435226220261983371360),(605,1523741),(609,8892362054713486647340),(613,10323059691380417403721590698892515767182325653510),(618,1135009919897272348),(619,16978903068),(620,1396163717401862169),(624,138546586001433),(627,111230473464341088950820912),(628,16711491680),(629,1472735358306844738),(631,1657386792527724591),(633,819748051987382316),(635,128106528039079),(636,130857454583910),(637,130857454321766),(639,127556637737062),(640,11678261401),(641,36574175444392491486617625),(642,132506789388390),(643,136904835899494),(644,128108474212454),(645,128108473950310),(646,8377090783555639170393068859482185),(647,8892402610752048996454),(648,76170444045375171390177308),(649,101167351996575),(651,128106594902118),(652,132507191197798),(656,16174686252),(657,132507192090750),(658,132507191599230),(659,16912957485),(661,136902687924320),(662,9150666052578913615975),(665,1139536611148349484),(669,68623971420793585531051429210366738498),(673,1058473471150161964),(674,130856783429758),(678,38387896287281850947977266),(684,14899724414),(685,1080995317913337983),(686,16174735513),(687,16980344876),(688,132507057823788),(689,9298240007368016109613),(691,125906363687014),(692,9298001267650235564060),(693,102816619372588),(694,1085498367449604198),(695,16980467756),(696,8892393618947433750630),(698,70124191552760394246045740),(699,1031432078149599276),(701,1080961228623568941),(702,21103786595463959201400208287391227910),(703,129757741097004),(705,38387305919409498479984711),(707,1612350796187099206),(714,125907571646627),(717,15237582615368918556697),(719,84628017435285878737109000),(720,972885281584447516),(721,972885281919991836),(723,68915634735579585546289180),(724,16980459616),(733,855784546326749280),(737,15973408894),(739,139100973129772),(742,14899667070),(756,9298019303490899861529),(758,13577312600538829135913),(760,1139541010066882604),(770,132500815855718),(771,104464947347609),(776,139104127385644),(777,36573585135081780601397273),(780,104465349722214),(784,22972247214591635689095172),(785,1751958535203815490),(786,14499438098204019703812),(787,14647012050793696116740),(789,1806001730732261442),(790,1783450743219552262),(791,15089733908562725355524),(794,1716474333248014073769080401348312858821565081522404376580),(796,3547417),(797,16107044904),(798,253),(799,129205367980134),(800,3252489),(803,842261099705008172),(804,8117409653533383688220),(805,1765436344710070278),(806,855784545857044524),(808,10330613578273650876441),(809,8892150391029900705836),(811,136901478940700),(813,100616656371808),(815,3252503),(816,842273746974408748),(817,1867876),(822,990879888347201557),(825,3547421),(826,10201333784),(828,1720444880603570199),(829,3481969),(830,3514697),(832,3252519),(839,3547433),(841,1139503071144280104),(843,14610325736477352624161),(850,3547445),(857,3383611),(865,1139542662825353328),(874,3252551),(878,279807698138960988214537822225),(886,3219821),(890,3383639),(894,1769972933713297474),(896,3318111),(897,100067035111527),(902,13355991172),(903,2072672),(906,3514721),(907,4686017992406457606199),(910,4538444037067868143652),(911,3449189),(914,34156213151734133345009712),(924,1396146123604959251),(926,38083487868848175575072774),(928,544992183921860649),(933,1333127615128870950),(935,227057339220018),(939,100066430844982),(942,4464548965585007542304),(947,16912760964),(950,3383679),(956,19042278908019373257129990),(958,4464621025928092917792),(971,170428463505430),(974,125907571646617),(975,16979460196),(988,106390158108042179981795401),(1002,15705350341),(1031,13577312604388260651025),(1032,129757741654118),(1036,1031434826929086567),(1040,139099495530524),(1049,139104865828984),(1056,12483231802),(1058,4686017986908497043529),(1059,12101964894407857209411),(1060,871543943390376534006433054751),(1062,195728371114020),(1066,196271013642290),(1068,10330573032681254363144),(1070,36574175336290705454956569),(1077,16980516908),(1078,163424709612943488351884935172),(1095,262470491963644309505084358662),(1109,83571004678233),(1110,32154218092820564902849630935278565915110611746822),(1111,106389641527145573267013661),(1112,13208377720165357772847),(1117,3416373),(1118,93091752708836575162998804),(1119,14462819345579271913478),(1120,262470491963644302907209203716),(1121,1603340847884836905),(1124,72846488526409679764750481),(1125,3383607),(1126,3383655),(1127,107901315382563765589041225),(1133,4464566977782278856724),(1136,132506722279588),(1139,66524144762900),(1141,109961364316249),(1144,10330613570576129957913),(1146,4685909891718796730393),(1149,4464607518428148457545),(1150,1387164213922963461),(1152,3448953),(1159,127558718529700),(1164,16711737446),(1165,215421515808933400127878594564),(1168,314473646274705433077383626832),(1169,125907571605606),(1174,136902688047273),(1175,262473817026188621641226010630),(1177,125907571646628),(1182,206716306989143),(1187,30529029805961730265759748),(1189,3416421),(1191,1387164214258638868),(1196,279807093454622676578401026073),(1200,169328481959956),(1203,544992186539212836),(1205,3088681),(1212,63473212937124617897047596412019277830),(1213,1787965339372404740),(1214,14610330273066020192322),(1215,102816686727318),(1216,8154005878263450771488),(1220,1031445275444060308),(1222,484580867889603056056466038603479337009158),(1223,14093884496543493054526),(1229,13577375657532561612880),(1230,1396185707433091094),(1231,1720444882952634419),(1232,1333121017790644232),(1236,1603340847884836900),(1237,855784545454309478),(1238,1085496718383685828),(1241,127558718136453),(1245,104464947290257),(1247,34155733401264832563716121),(1249,170427993702407),(1250,206716306989129),(1253,206716306792473),(1257,4464440851152175808532),(1258,4464508400198784040980),(1261,1062975417483559014),(1264,855785096552366232),(1265,84628386370159656615223316),(1266,12282306656),(1271,6161757504555635253284),(1278,14966800539),(1279,2039961),(1280,13208440776058035019846),(1282,6530899569757311541284),(1287,16980476000),(1290,170427993604118),(1291,3763460089245669244944),(1292,104465886789671),(1293,1333121018260430856),(1294,1031433177661751398),(1295,51513588964746630618907150724656078886),(1297,10920981420936486133777),(1302,1387138924551544837),(1303,139104396091436),(1305,102816619503718),(1307,1085471976150343840),(1308,132503433453664),(1311,855785096082563168),(1318,11812470847),(1319,1396172513494884393),(1325,138546988720223),(1334,13208440776058035019814),(1338,2072817),(1343,3763523139640452431888),(1347,99136086609449551411879961),(1350,38387896287255459245973545),(1352,10920981420936351916049),(1355,10920801280799883427865),(1357,2576128492272046993798200480104454),(1358,1950150450624102408),(1363,1914161240856166448),(1378,1261056275853246471),(1379,16712007863),(1381,196819964190787),(1383,1071984266005733478),(1384,1603343596932341796),(1385,14093884496544566927454),(1389,128656552034344),(1390,1720444884227678255),(1391,1720444883153936415),(1394,436896994691325960),(1395,1261056276323049479),(1396,10920801276951391404057),(1399,1603340847750127651),(1401,104465954168855),(1402,12483739699),(1406,84628054184644544429195281),(1408,16913350860),(1411,732949363068065809792615391240),(1413,10920927381589449711621),(1415,1860035030454681622),(1419,84628386437721347741392904),(1427,12986944727638819987479),(1432,14093884496544365551703),(1435,206716306907209),(1439,2576145827663652890332513010057222),(1440,196819494387719),(1443,16711876791),(1445,89464311009554755215458329),(1452,132506990715081),(1457,15237474524030059487254),(1458,8892362086603887812806),(1460,89464679944430731848351769),(1462,12482723869),(1467,15237582624166085443646),(1468,106389641527148872540430368),(1470,136903694557286),(1473,111225861386506744732852297),(1475,38387564200845929960104009),(1477,124836238139498022710591492),(1487,1603340847750348841),(1489,13208440776058034995270),(1490,900816142943199364),(1498,1657386792527208457),(1502,1612345298024538159),(1506,8449581673792694198408),(1507,106390158035981287140491293),(1508,8892393622246169903206),(1509,206716306989081),(1512,106390158035981287140098077),(1514,93091752708836575162957844),(1515,1387164213318983699),(1519,10403119255),(1521,10920981438528873611281),(1534,13208377720163478659113),(1542,102816686727334),(1544,1657454962584436816),(1546,16980467941),(1548,74958086829595815662329929),(1553,1603336999258365957),(1569,1720444884831944751),(1573,2068969203979851894350259825983492),(1574,1603336998922854436),(1576,21103786607843360405955800021114101766),(1578,1720444883154198590),(1579,99135496273106796059893777),(1580,16980484301),(1584,8560081976655523119113),(1590,195720318328899),(1594,15237474527328661594185),(1597,138542156292119),(1606,93998668456995530079920201),(1615,124825391300854247319855129),(1627,7140141070308490657255802391437329),(1632,104466155348131),(1637,767611684168092490135100522530)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2435190 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2df44d488cf1111 0xa42a887fd10ca 0x198c0dd8061000a 0x4dc225870f02ba) (w 0xa3c432413782ba 0xa3c3e1419d80c2 0x15444ff819d12b2 0x4dc14381b302ba)) (q (w 0x11b20fbc0290cc6 0x253a116c1f7062a 0x12b445d80ab0cda 0x2a5c07381ef0d0e) (w 0x112c33a819d062a 0x6cc03085af13fe 0xa409b82870cc6 0x20aa030c15d03ee))) (q (q (w 0x7dc2258b47045a 0x285a030c06102ba 0x263c144842d0912 0x1bd43b6867b0b1e) (w 0x1c743ac876107de 0x7b424384390bb2 0xa42a880050376 0x4de130866300c2)) (q (w 0xa3c43284110b41 0x252c18a83d906c6 0x239c05e85db0eb6 0x198c0dd802900c2) (w 0x676147882a82bb 0xa3c3fe8a331085 0x6760ce81ed061e 0x6ec01480610aa2)))) (q (q (q (w 0x100c09b815d0cc6 0x4dc01480610cc6 0xe6407d8146826f 0xb6454d8a7f16f2) (w 0xc47389c3062a 0x1db446581ed0886 0x1d8c38a867d0eb2 0x13bc1448ad118da)) (q (w 0xd941fd87610cf6 0x252c26785d307b2 0x154400289c50eb6 0xa403086630376) (w 0xa3c21887fc81f7 0x15440f680fb061e 0x198c01480610376 0x38c0d8892e81f7))) (q (q (w 0x19d447588890182 0xa3c26087fd0222 0x270c1ec84cf15a2 0x1d6c46586f51296) (w 0x239c15985db0eb2 0x1840dd838b0aa2 0x3ec3318029000a 0x1840dd8551033a)) (q (w 0x17b207dc6630052 0x2404201874707f6 0xa4030866301f6 0x7a439c4029826e) (w 0x192c31686250d02 0x232c18f807c80c3 0x10040a140fb9086 0x12944cd837f07ee))))) (q (q (q (q (w 0x28045658b41177a 0x1c7c466876d0e8e 0x162c4d481d10e36 0x44633184bd000a) (w 0xb2c0c6815b00f5 0xf9411f82bb0832 0x17dc04a407b872e 0x25601480050be6)) (q (w 0x148417a8a2f00f5 0xa422c83d080f7 0xf0c3048432826f 0x2224071837d11f6) (w 0x1bd417082b3097a 0x1443289cb0eb2 0x1c3c45287c31056 0x7ec13d41438cc6))) (q (q (w 0xc640eb88430402 0x22241e182d50946 0x272c3ac88cb0286 0x20ac159813710ca) (w 0x1445287c31472 0x11cc38780290a42 0x18ec38783930ffa 0x50e24b8a3e826f)) (q (w 0x16a0a3c31d15b5 0x3ec415415b87ce 0x27940cec70f02bb 0x19d417085d90eb2) (w 0x69463041b1800a 0x7940f188e7025e 0xb84432882b1846 0x29b40eb84bd018e)))) (q (q (q (w 0x23342eb85af0a5a 0x252c3b286390eb2 0x198c17085d90eb6 0x1820d9c853000a) (w 0x5b60b6812f009a 0x5b419284d91111 0x239c47e81ad0366 0x214c432882b0566)) (q (w 0x1a9414e86390bfe 0xa433080330eca 0xb842ec87591196 0x31c0028663026e) (w 0x94c0bb816c8377 0x8e447e81a5035a 0x6cc58082b311ce 0x11ac42988651056))) (q (q (w 0x18e406381bb089a 0x1a9414e87610cf6 0xa433080330eca 0xb842ec87591196) (w 0x1d9a0b6c663026e 0x6ce00d817781aa 0x7bc07385ff0a22 0x19d40d8816d0377)) (q (w 0xa42af416d8052 0xb9423c83b88363 0x59c24941d18052 0x2224646807c82cf) (w 0x21944158481063e 0x21040028663114a 0x56c387802902ce 0xf3203ec13702da)))))) (q (q (q (q (q (w 0x1f40adc029053a 0x1040b980fc80fb 0x6940d6822700c2 0xacc47e80c712c2) (w 0x144207eca1503ae 0x3f40f780e702ee 0xe743cb8327064a 0xa414e851718f6)) (q (w 0x1f438788530f42 0x18e435287591196 0x1433185db0eca 0x59e1f9888881fb) (w 0x14ac14e81fb04a5 0x259c1c388e682db 0x151c2a7816d034a 0x78c0b38327055a))) (q (q (w 0x162c53688b1011a 0x19ec47e80fd097a 0x1d8446588cd0d4a 0x176c15987590eca) (w 0x1c3c3d088531056 0x1403e838b0052 0x23633a81370cc6 0x142ed819d0eb1)) (q (w 0xa4330808c81fb 0x18c0738350811b 0x3f425d884305d2 0x1d643b6870f011a) (w 0xa414e807d0bb6 0x14ac2498137000a 0x1ff2031c15b00fa 0x18e03180290d26)))) (q (q (q (w 0x236c03ec70f1055 0x2360318663018e 0xb1c3ab82b50109 0xa405e80d511b6) (w 0x572042c663036e 0x39c04281d10a22 0x1d64014808d03de 0x142ed87650d4a)) (q (w 0x21633a82e100c6 0xa0c48d8145008d 0x2a5c4e983d51846 0x174c15b83f5036e) (w 0x18e406382c715fa 0x1d943528bd70d1e 0x176c3ad894b109a 0xb843318063036e))) (q (q (w 0x41407a8100808f 0x14405e82830516 0x21943d08511152e 0x39c0f782e10bfe) (w 0xad46118830811b 0x2b1416385d30752 0x2ba207ac0290cc6 0x2f7c432826f1432)) (q (w 0x50409e81d100e6 0x39c04680f5017a 0x214164804703de 0x1a9433a802905c2) (w 0x21343b2868f0c72 0x6dc2ed875b1296 0x15a2023c66300c6 0x20ac4a780bd018e))))) (q (q (q (q (w 0x19d401480fd0e1e 0x18c2ed87650d4a 0x54c194408d8cc6 0xa0c2d9860d0c16) (w 0x153c31080431616 0x174c15b84cf09a2 0x1c3c16387a10ba2 0x1db40db80c70622)) (q (w 0x1d6c4a5868f0eb2 0x176c3b286a517ae 0xe2c3318063000a 0x288c0f5830281eb) (w 0x130462582310c4e 0xd8c08c84d112ce 0x23f405e842b027a 0x17dc15a8add058e))) (q (q (w 0x39c3d081bb1086 0xb2407a870f03de 0x2b440238411011a 0x1a3c4a58bd7109a) (w 0x1d6c359876d0d4a 0x142ed87590eca 0x198c03181b70052 0x2c441340478cea)) (q (w 0x198c06384bb11b6 0x9744bd8696811b 0x2a5c57483d51846 0x1d9434786390052) (w 0x6dc2e984d106ba 0xb1c331875b1296 0x1a3c57480350d4a 0x3d633181b70eca)))) (q (q (q (w 0x504039826f0331 0x2f406381ef01ce 0xfd454b827d01ea 0x17643b2868f010a) (w 0x18c0db802905c2 0x21602386750cc6 0x175c17e84e10119 0x1c3c0238063040a)) (q (w 0xbec100408d8cea 0x228404684bb065a 0x47c02380290e1e 0x11c042870f1142) (w 0x1440a6812e808f 0x21642988651056 0x20aa046c28b07fd 0x198c3878865033e))) (q (q (w 0x180207ac67500c6 0x20ac226882b0be2 0x4061fc88a081fb 0x2c055801b027d) (w 0xf5c25684b501aa 0x112c07a81ef01ce 0x11c249802307ce 0x6e4085401b8052)) (q (w 0x19d403186630036 0x8c08083e701fa 0x6e01480470926 0x11e07381ef0c91) (w 0x239c05e822f143d 0x20ac465868f019a 0x73c38787590eca 0xa40db84bb0bb6))))))) (q (q (q (q (q (q (w 0x14331818f089e 0x16bc03182050a6a 0x2222055c01b13fe 0x25f42e78461091a) (w 0x6dc4298b9f09a2 0x176c3ad894b0eb2 0x183a06ac663000a 0xa2c02a88bf02a2)) (q (w 0xeec26785bf0b9e 0x1b3c06a83690a9e 0x76431786270c4a 0x30c0958131143e) (w 0x19ec47380bd0196 0x232c3b6868f1296 0x1d943ad87611056 0x12ec2ed81cf0eb2))) (q (q (w 0x3dc3d08853036e 0x198c00d818f089e 0x1c3c1c5800500c6 0xeda02ac0290156) (w 0x18c102866303ce 0x63c22780eb0e1e 0x12ec01481010036 0x7c12840ab80aa)) (q (w 0x18c10280ab05d6 0x40400d818f089e 0x50a00fc02900aa 0x2f242c2827905d6) (w 0x10340cb8b010b92 0x1484075801f05de 0x81401481010e1e 0x6c0c7844f00c6)))) (q (q (q (w 0x6c4ff849300aa 0x12342a7898c803f 0x2e7c33c80b90086 0x2674154860f1112) (w 0x232c3b6868f1296 0x2a343ac87650eb6 0x176c2fb831f11ce 0x210c41581b715ea)) (q (w 0x3dc08087a110a6 0xd8c1a182ef0e1e 0x19242d382eb0b46 0x7c0c781ef01a2) (w 0x14014801b089e 0x27fc24980630cc6 0xd44d0401b8036 0xa7407c401f8062))) (q (q (w 0xd62c282288063 0x1c92021c24b065d 0xa2c58340558b06 0x12e33f864b0096) (w 0x286a031c4670f85 0x13c3a680ab8d1e 0x198c00d828b101e 0x6c20480048173)) (q (w 0x32e03180c39112 0x86c1c1836509d5 0xfec22186630732 0x11ec0d840d58036) (w 0xd1a065c0cb01d7 0x3ac06587c30052 0x8cc08e82548197 0x62419780ad012e))))) (q (q (q (q (w 0x19c44440f582fe 0x9d411c83070632 0xa400d80050a22 0x3e601481b280cf) (w 0xae4265845110c9 0x55418581391112 0x2b404b85470466 0x5fc0c480f5065e)) (q (w 0x135407c806702d6 0x4ec3d086631082 0xa445282b30036 0x23d444440679056) (w 0x6c4158067015b 0x2a033c0cb000a 0x741988305038e 0xa741af82f706a2))) (q (q (w 0xec43b3401d8052 0x740bf8189012e 0xa7426a835f02ee 0x2b4107401d8052) (w 0x20ac45287fd003a 0x32c00d800500ce 0x14142801a80cf 0x19e0618066815b)) (q (w 0x3e601482e906f1 0x3ba07ec38d11f9 0x372077c001008a 0xa40228b0b10b2) (w 0x1d943478639088e 0x6c5e587630e2a 0x3e43fe40458cc6 0x8d412a40dd80ce)))) (q (q (q (w 0x3d40a0804302ee 0x12c0fa404389aa 0xb0421288fd0c4a 0x6c0028adf056a) (w 0x12e3318bd70eda 0x324310825b16f1 0x22f45cf88a1017a 0x10c2a3845915de)) (q (w 0xc640258843063a 0x17d42418c551886 0x1db43d084470592 0x1d8c38a868f0eb2) (w 0x118c3b286a517ae 0x252c06e81b7189a 0xa40338bcb0eb6 0x198c002801b0196))) (q (q (w 0x126c0778b8a81eb 0x14e41f78b310916 0x12fc2f9865f099e 0x111c23483ab0e12) (w 0x1d9431c87590eda 0x1d6c4a581b7189a 0x198c002801b1796 0x1d3c4bd873081df)) (q (w 0x12f44618557008a 0x315407a80ed1886 0x3bc1d785f50906 0x1e8422382c9189a) (w 0x1d6c4a587590eda 0x1400d80cb1796 0xa403380dd036e 0x296c05240458cc6)))))) (q (q (q (q (q (w 0x6c22380050f42 0x109442140ed8dfa 0x14e430683190086 0x12fc11d84cf0a8e) (w 0x1db404a80ed0a6e 0x1143ad894b0eb2 0x2f2c3b18715036e 0x3740658029000a)) (q (w 0x2222076c01b0cc6 0x6c00283bf093a 0x12c07240ef8cc6 0x17d424183a51886) (w 0x1e8416480ef01da 0x252c35287590eda 0x6dc0228cb70eb6 0x1d8c38a87650d1e))) (q (q (w 0x19c22380051796 0x6c33180dd0196 0x18b407e86268097 0x2cc40ef81db076a) (w 0xec0be859109e2 0x6c0148005012a 0x198c46184bd17ae 0x155c37680a48077)) (q (w 0xec1d785f50906 0x5944618967078a 0x6dc0228cb70096 0x252c38a867b01ba) (w 0x1db435286390d1e 0x1d6c3b18761119a 0x1e845e587590eca 0xa40028663088e)))) (q (q (q (w 0x88201dc0cb0036 0x6240ac404585da 0x153403f404b86a2 0xbb400e820f056a) (w 0x10a00ec663000a 0x13241cd4043865a 0x1a1434684250cfa 0x1dc203fc663000a)) (q (w 0x16cc62589790582 0x2a5c10882830516 0x2b9406080c900fe 0x1441fd8889043a) (w 0xb240228865088a 0x6dc002801b0f42 0x83c15a854d0cc6 0x120c00e87fd0086))) (q (q (w 0xf242a483ab0bea 0x6c09d80f70a8e 0xec45280cb000a 0x118c331802900ce) (w 0x24b416b82f0803b 0x1fe002801b05da 0x2294176832d0095 0x130442a8aee8097)) (q (w 0x198c572864b0c4a 0x87406080c90036 0x83c2fb82b51112 0x256413e82830096) (w 0x11443280510172 0x1400d87a10592 0x1fc3fe81b70196 0xec452813b003a))))) (q (q (q (q (w 0x58204ac66300ce 0x1c7c3a3899b093e 0x6dc04a82a50e36 0x1400e807f0ffa) (w 0x229409d87a10036 0x7633180670076 0xcb4021831d04e9 0x1c642d980aa8087)) (q (w 0x198c24387b91242 0x222400d83fb000a 0x151c021820f0bee 0x1ff40288445000a) (w 0x2294014801d00fe 0xec09d80cb00ce 0x2a7416f40958036 0x61c3dc83190e32))) (q (q (w 0x17dc00d80051112 0x256413e804b041e 0x1144328051012a 0x6dc002801b05da) (w 0x4ec00e807f0ffa 0x19c01d88a50196 0x314402a404b8cc6 0x198c25e801b1242)) (q (w 0x134202ac0050b16 0x8345858bd700ea 0x16d4342869d0e36 0x6c002805502c2) (w 0x15242a784bd036e 0x10ec44440558cc6 0x10c10785f700aa 0x6c3d08547012a)))) (q (q (q (w 0x7403f87fd000a 0xec45280cb0276 0x76025802900ce 0x266c088843b02c1) (w 0x1c6c38f87471706 0x6dc025801d054a 0x229409d807f0ffa 0x198c033803b0f42)) (q (w 0x76065801b000a 0x12a433f86091995 0xab406084010c4a 0x52c12f80db00c2) (w 0x18e43ac88cb0052 0x19ec3b187150eca 0x6c22385d90ec2 0x198c0df81ad000a))) (q (q (w 0x208c243823c8077 0x10e00d8447000a 0x1fba00ec0eb0039 0x352025c83102ae) (w 0xc4254055976a 0x18640d80050036 0x7607588530039 0x19e56f80830735)) (q (w 0x288a02ac58900a9 0x1d6447863503b2 0x1d42a4880f00e1 0x52c442814d115e) (w 0x252c34787590006 0x3143b0867b0eb6 0x2f443b2863915ce 0x1d8c38a801d02ea)))))))) (q (q (q (q (q (q (q (w 0x111c00286630bb6 0x6ac26940718036 0x251c46085b1084e 0x14ec05784a90b12) (w 0x209c4578823090e 0x1d6c4a5875900e2 0x1d9431c8ae7018a 0x1c5400e817517a2)) (q (w 0x1433185db0ec6 0x3fa038c01b088e 0x2f2c3b2863918f6 0x31c00d8175088e) (w 0x1408d882b003a 0x409040758036 0x1d7459380570022 0x118c33886450492))) (q (q (w 0x180c31586230c82 0xa42a3854912fa 0x744578bd10cc6 0x10a000c01b000a) (w 0x2f5401d81ad037e 0x19cc37a86630002 0xc443ac88cb0066 0x31c31c810501fe)) (q (w 0x1d94352886b0c76 0x2f2c3b187150052 0x6c00e8175088e 0x2cfc60886028023) (w 0x1df4026848b08c6 0x22bc5e883fb16f2 0x740ba8005088e 0x12f400b403b8036)))) (q (q (q (w 0xec0008011052a 0x19cc331863b115e 0x1d8c38a875b1296 0x232c01987610cf6) (w 0x41407f83110eb2 0x111c0ba80c70c72 0x6c5e5876510d6 0x1c2000c029003a)) (q (w 0x236c4f1882702ca 0x19ec019886b0002 0x1d943b088cb0c72 0x111c5e580c70eb2) (w 0x7400d80050cc6 0x8aa000c02900ea 0xc01485b700aa 0x1d8c33e87591196))) (q (q (w 0x142ed87610cf6 0x14a008c01b07f6 0xe0c124839506ce 0x35436a864108c6) (w 0x14000811a802f 0x164c45640018036 0x121c07080990b22 0x2224289812905b6)) (q (w 0xba4519864d181a 0x23340ba87a10052 0xe43b187150eb2 0x198c2ee87650c72) (w 0xc44421832d0f86 0xe600e80050036 0xe43fe81b707bd 0x31c35286391296))))) (q (q (q (q (w 0x1f0c3b2875b02ea 0x198c00e85dd0f42 0xe600d88ab0036 0x12ec1968157028d) (w 0x1b0a01dc029003a 0x151c4bd860312fa 0x3145e888bd058e 0x18e43528175018e)) (q (w 0x7c0db87630e2a 0x21ac2ee87650d1e 0x6c002801d0cc6 0xcb418e81a10052) (w 0x7423b803b0976 0x6c45580290072 0x5c30140018002 0x442a3854912fa))) (q (q (w 0x110c1fd82d9178e 0xe74069804910b6 0xc07b801d0052 0x19f43b688cb0c76) (w 0x1d6417a87630e2a 0x1400d8a750bb6 0x72008c0010cc6 0x443fa40178622)) (q (w 0x232c019801716da 0x30c00e85db0eb2 0x46002801b0006 0x151c0b789810c05) (w 0x29c1fd8b830b7a 0x21ac31d858b1162 0x232c466867b0066 0x12f42ed87590ec2)))) (q (q (q (w 0x7401480030022 0x30c00d80050cc6 0x4627980308007 0x74008824f1039) (w 0x1d643b680290f06 0x1d8433d87630e2a 0x6c00282070bba 0x75c27982248023)) (q (w 0x18ec466801114da 0xa7417a807b0eb2 0xc10387e90bba 0x198c2eb80290186) (w 0xe000801b000a 0x4601483ed0159 0x267c62184890651 0xb8c03782c70ba2))) (q (q (w 0x12ec17f81b7090e 0x1d643b686f5003a 0x1c543b2868f0d4a 0x6c33185db0ec6) (w 0x441038823000a 0x176c3ac88cb0066 0x862001c01b0006 0x15ac25d40118872)) (q (w 0xc000801d0052 0x2132001c0610003 0x20bc0ab87ed036e 0x1d643ad84251296) (w 0x198c00d80051796 0x5e000800306c2 0x6dc25d896701e5 0x5c3d9800d0fda)))))) (q (q (q (q (q (w 0x198c000835d0006 0x1992000c01d0052 0x6c44486510b36 0x180a001c005003a) (w 0x5e23b84630c22 0x18a00fc02907d9 0x11da001c0010006 0x15bc1dc80318052)) (q (w 0xe01480030073 0xc415802902bd 0xc42b78ada8007 0x16c01482f10ffa) (w 0x24b416b40318002 0xe4c00d80050ffa 0x16c0548031003e 0xcb42e3401f8002))) (q (q (w 0x12ec00e40318052 0xc45280310077 0x15f443240318002 0x7400d87a10276) (w 0x40028003003e 0xc402280630cc6 0xa401c80010006 0x81405d803a8003)) (q (w 0xc41768001003e 0xa401c88530006 0xe12001c4c70003 0x181427c82af0a1e) (w 0xccc0c840058a32 0x428280048037 0x7741418212800b 0x5e438580b2803b)))) (q (q (q (w 0x7e1c18a7f0daa 0x158429080890b89 0x13ea014c0010a0a 0x248c28481a513de) (w 0xdec10940318002 0x139c0288a870b0a 0x12ca01cc28710ca 0x4f432489fd010e)) (q (w 0x63c22780d103de 0x10e1f080008077 0x1f540fe84f70059 0xb600084e509be) (w 0x2c1c281f11439 0x43ce850b1366 0x1262b38000808b 0x1cc13789ab0015))) (q (q (w 0x4f40a08bdf00ee 0x2324000404d81ce 0x15628f800080a7 0x202bc36f0001) (w 0x1394000405b8a3a 0x18e26f800080c3 0x2037c4dd0001 0x136c000407186ee)) (q (w 0x1de1ba800080eb 0x203dc2a10001 0x72c000407f8a36 0x21e0e180008107) (w 0x2044c4e30001 0x26cc0004095857e 0x29621480008133 0x2053c7d50001))))) (q (q (q (q (w 0x2d6400040a9921e 0x2b65b280008157 0x2057cbc50001 0x8400040b98986) (w 0x2ee24c80008043 0x2061c5430001 0x15c400040c583a6 0x32e28380008193)) (q (w 0x201bc0370001 0x262400040d38a0a 0x36e491800081ab 0x206ec5090001) (w 0x276c00040e1943a 0x3ae285800081cb 0x2076c3210001 0x206400040ef935a))) (q (q (w 0x3e60c5800081eb 0x207ec9330001 0xdb400040ff91c2 0x41660a80008203) (w 0x2085c8110001 0x15dc00041118b2a 0x33e06780008233 0x208dc1c50001)) (q (w 0x1244000411d886e 0x4862b68000823f 0x2094c57f0001 0x14cc000412b87c6) (w 0x2060408000825f 0x2098c0030369 0x73400041378392 0xf601e80008273)))) (q (q (q (w 0x209dc79d0001 0x60c000413d8412 0x50e1ed8000827f 0x20a2c21f0001) (w 0x26c000414788aa 0x52e21780008137 0x1e7a000c4af0001 0xc13641518006)) (q (w 0x56611b83b88007 0x156a0adc07b00c1 0x3ac5678575174a 0x30c053808882bf) (w 0xa74061815e82cb 0x1d9a004c00901d6 0x572061c0eb0132 0x20ac0bb8285008e))) (q (q (w 0x3ea023c5db0eb2 0x3044e940fb828a 0x151c046812310da 0x1ff40a68a2d01f6) (w 0x1f0c3d081950012 0x1a3c35287591196 0x176c3b0867b0eca 0x2606d88651142)) (q (w 0x1ff40d48a2d0109 0x2402380c70186 0x1d6446580db05c2 0x1d94352868f0c72) (w 0x20ac3e188a10bb6 0x30454881228013 0x69409b88e70ffa 0x232c352868f0012))))))) (q (q (q (q (q (q (w 0x1f0c2ed87590eca 0x20ac45287a11142 0x34c07f40098052 0x21614288a4808f) (w 0xbf404c80870ecd 0x21418788430162 0x2402380d31056 0x39409f8088811b)) (q (w 0x14fc56787668183 0x394044807705e6 0x2da2061c0eb0132 0x30c3fe80fb835e) (w 0x22843e180db10ca 0x1d9a061c7650d1e 0x222401385e91982 0x2140f780e70282))) (q (q (w 0x239c05e830f1086 0x176c3e180c3034a 0x20ac0468315114a 0x46c00540098012) (w 0x216043800a804f 0xea043c0eb02c9 0x113c06881ef01aa 0x23609b80868077)) (q (w 0x22429f807705e5 0x1d9a03bc0eb01ca 0x342061c459028a 0x4943b340e5862a) (w 0x29c0ad40ff8296 0xc4442180ff1602 0xa614280290076 0xa408d81390ecd)))) (q (q (q (w 0x9c405340299056 0xee06d80630112 0xc5402081ef021d 0x3ac3fe82870746) (w 0x1a3c0c7844f0076 0x11c45085db0eca 0x1d4045403b81ca 0x1140f785a301aa)) (q (w 0x39401d8315089e 0x20ac45282850052 0x116c3da40098012 0x2541dc402985c2) (w 0x1c3413b403b80c2 0x11609c811b026e 0x11e095813f0231 0x26427f81f10015))) (q (q (w 0x43417e838501d6 0x374022407581b6 0x12b420782a28113 0x22e20881ef01ce) (w 0x2a02dc05b00d5 0x10842af40838106 0x422072c29b00c2 0x118c23d8175018e)) (q (w 0x157c063847a81ff 0x23c426b410992c2 0x18e408487e9103a 0x4bc5e587650d4a) (w 0x1df2084c29b0216 0x11ec3df88e7025a 0x1ed42af8a7508c6 0xa6c08581090f5e))))) (q (q (q (q (w 0xa6c50780e5034a 0x14407f833a81cb 0x124c3fd88630abe 0x4bc08580e50f82) (w 0x396004828f0536 0x3fe3b08aa70061 0xc084c5e3050e 0x42c2a381470136)) (q (w 0x40c126410f8716 0x7c07182d50b3e 0x2a1c0288b17003a 0x19f438a87fd145a) (w 0x11c35286390d1e 0x27141fd87650ec6 0x20ac15980051142 0x48404d846e803b))) (q (q (w 0x7e450851901a6 0x26404280eb0181 0x19ec01c87fd01d6 0x1d8c3b0868f0cfa) (w 0x7c4e283fb0eca 0x22ac0878865003a 0x22a00ec7c301ca 0xc10282fd062a)) (q (w 0xe1c580db0112 0xbf442183330525 0xe603a80870622 0x258417e80c70219) (w 0x1a9401c81a5026e 0xb8441585df0eca 0x210a01cc7c30006 0x1ff418783150036)))) (q (q (q (w 0x177c3b2868f01f6 0xb8401c80051142 0x1f0c00e800310ca 0x20ca001c63d01ca) (w 0xc00dc8a5020a 0x7618a80928007 0xe001863d10a5 0xa1c01785850061)) (q (w 0x1d8433d87fd0136 0x151c22381071796 0x1f0c00181470216 0x210c1b18066805f) (w 0x4f4061806f034a 0x1443d085af01a6 0x46c3b340318252 0x140c1b180610073))) (q (q (w 0xa409480311142 0x219400180490ffa 0x1ec04a8b008063 0x1db40178031008f) (w 0x19f43b2868f0eb2 0xee2018cbcb0ec6 0x2284069800101f2 0x1ff443280fb0003)) (q (w 0xbc00180490062 0x1f0c5e587650d1e 0x7e408d8158805f 0x1340bb8031814a) (w 0xdac030404d83de 0xc7417380a703ae 0x274c42180d9065a 0x219402680c70622)))))) (q (q (q (q (q (w 0x11c02487fd0216 0xc2ed87650d1e 0x2174000402f805e 0x602487fd035e) (w 0x176c143844101fd 0x42c2a3809b1112 0x1243fe800110ca 0x63e18003005e)) (q (w 0xbe08583850191 0x631e80011149 0x47409480310015 0x1ec1dc40318006) (w 0x7c42e8864809b 0x151c084809a803f 0x1ff40d7801f0216 0x1240188001088e))) (q (q (w 0x39c256401f8006 0x3541e7802b01ae 0x40420883b90ac6 0x25ac07d402b81b6) (w 0x219445080618bc6 0x1243fe810b005e 0x26c0308864805f 0x2224220802f0056)) (q (w 0x12400f863f0ffa 0xc400080030672 0x184a00fc8a50f86 0x111c13285fb08c6) (w 0xce431f83b88057 0xac62c80010006 0x68419c855908fe 0xae0018001003e)))) (q (q (q (w 0xbe19c863f0b51 0xfb4017802b0039 0x60018001003e 0x246424082770151) (w 0xe00080cb0bce 0x400180cb158d 0xe42980088003 0x3cc4218311068d)) (q (w 0x25fa004c0030002 0x1d6442186f506e6 0x2224175893d061e 0x3034293401d8002) (w 0x113c02c876703f2 0xf4c0c68009003a 0x2294000800305d6 0x37402280da8007))) (q (q (w 0x4a401c802c8013 0xc0468009008e 0x13e410b80768013 0x6141a8838501c2) (w 0x3ac00082f50276 0xc6c067401d862a 0x4229810b01ba 0x1cf43bc8848803f)) (q (w 0x7c4328443009e 0x85405e80130552 0x258418a81d703ba 0x1ff40d7874b050e) (w 0x3dc17f8333003a 0x1d6446587a10002 0x1c543b2868f0d4a 0x214c45085db0ec6))))) (q (q (q (q (w 0xc41580050a4e 0x102a002c8a50012 0x11d41dc809708d6 0xccc31f85590c32) (w 0xc000844f031e 0x149c0044005800a 0x129c0004005800a 0xc1a004c0050006)) (q (w 0xd044bf80f100ca 0x149c19c800105d6 0x10fc00180050012 0xe00280030002) (w 0x160a5804d0251 0xc14783ed0005 0x2618888368007 0x600089ff0005))) (q (q (w 0xe088808301f9 0x15c01b80050015 0x78416a8888800b 0x1f0c41587fd0566) (w 0x4e0008003114a 0xcb4000809103a9 0x4c002830f1086 0x53c39e40038006)) (q (w 0xcfc0898006800b 0xd3c09a400785d2 0x760c983330027 0x11e400fc0430075) (w 0xae0c2805701a2 0x34405580ef019d 0xb603f805708a6 0x10441582eb022d)))) (q (q (q (w 0xa1c3a5821503c2 0x1d94347802b035e 0xb43fe88a10bb6 0x61407a845301a2) (w 0x740c0402b8002 0x22940158002803b 0xce41d081988057 0x44402e800a805b)) (q (w 0xe242288021015e 0xbe000802b0043 0xba018c4570bcd 0x2015c02b13fe) (w 0xc5401b402f8602 0x2e02b83710016 0xfc40b080ad1141 0x10e442987a1093a))) (q (q (w 0xc4404740378002 0x293c105814f01d2 0x20ac13c81e10382 0x1d6446588530f42) (w 0x1ff42ec87650d1e 0xe6000843901ea 0xac01dc02f0891 0xe400082eb01ea)) (q (w 0x1c540058463006e 0x1ff42ec87590ec6 0xc01580f508a6 0x229444484390712) (w 0x8400040378002 0x8601b89ff006e 0x11ac18a8057003d 0xc010802b0016))))))))) (q (q (q (q (q (q (q (w 0xc02a80308007 0x2b9c15e40038042 0x23340ba86130eba 0x178c3b286390eb2) (w 0x29d4035400b8002 0xe31e8002803f 0x1cc3818069044d 0x4dc12c807104a6)) (q (w 0xaac00184590176 0x4dc03140218002 0xc620f88a48057 0xde3e188f10ff9) (w 0x18ec3df88f110c1 0xc631e80308073 0xc43288451111 0x10e1e380008083))) (q (q (w 0x10645280410001 0x95a022c00310c9 0x814001804b0622 0x151c0048264808f) (w 0x19ec02388451706 0x55c00f85e10ec2 0x29d401c401f8002 0x1fba023c00304ae)) (q (w 0x162c2a380811706 0x5c00540498002 0x211c3da87ef051e 0xc2f187630cfa) (w 0x1df40ba81a08017 0x2c147855f08c6 0x19ec023804904ca 0x178c3b287610c72)))) (q (q (q (w 0xc40018029003e 0x306419d400b8082 0xc005801790c6 0x2182005c0010082) (w 0x221200fc00314ea 0x400f884514ea 0x216c0088830803f 0x211400440118002)) (q (w 0x99418a856b0022 0x176c3b0867b0092 0x4001800d003e 0x4663a80008013) (w 0xc0058009002d 0x2600080410062 0x27c17e805b0041 0xaa005c0091142))) (q (q (w 0x1f0a00bc45900b6 0x5c01b401f91e2 0x1d9431c800b0072 0xc01480450bbe) (w 0x2c06f88a08017 0x47c20b40178012 0x16c09b80c500a6 0x8622c800305d2)) (q (w 0x177c3b28639003d 0x2c43280210ffa 0x228400180170052 0x1ff40d78b4a8017) (w 0x243e1882b052e 0x21942ef87650d1e 0x400180290016 0x5e00583151142))))) (q (q (q (q (w 0xce40c980130291 0x5c00588a10a4e 0x2e00583150012 0xd641f485230345) (w 0xc17a805b0556 0x2e401340138002 0xcf414c807304b2 0x61422c852106ae)) (q (w 0x1c041be80b2802f 0x1cf43608c5707fa 0x19f438a809d0656 0x1d8c133814f0d1e) (w 0x78422187410eca 0x271400c83ad002a 0x5c3cd863b10c2 0x407b8003007e))) (q (q (w 0x5c00e8526802f 0x149428040179142 0x16c155801307d2 0x4e000800305ea) (w 0x20ac3fe80790891 0x2400580170026 0x157445040139142 0x544452800b0026)) (q (w 0x88c38181548017 0xecc14c805f00e6 0xa7409b82f5030a 0x5ec41540138002) (w 0x1f0c00085df0ec6 0x2f8c0024017808a 0x78400c83ad0e82 0xc0148016800b)))) (q (q (q (w 0xccc0c28606802f 0x10c009830f1086 0x1400040138006 0x20ac13c87fd0b1a) (w 0x1a3c01980450002 0x176c3ac87651196 0x2c00480170026 0x149c0f940058c7a)) (q (w 0xf1c0028009000e 0x1e000800b0006 0x1ff4543837d1111 0x42f087630cfa) (w 0x2c00380450f86 0x28a009c0030052 0x149a00bc18505d6 0xbac19c8017005e))) (q (q (w 0x1c00982eb0076 0x2752003c0050012 0xce417480c715e6 0x1fba009c1a102ea) (w 0x19ec2fd8b790102 0x1d8c3b084630e2a 0x5d400985e30c26 0xc01482570342)) (q (w 0xce42ac847f0016 0x2400385c30b0a 0x69c4184013800a 0x176c3b2868f061e) (w 0x5e00680030fde 0x19ec5bc83cb0b79 0x27143b187610e2a 0xbac00b844307f6)))))) (q (q (q (q (q (w 0x170c23f85850026 0xce400383ed0ab2 0x22940058009000a 0x1e23e80058c7a) (w 0xfd441580e30839 0xc4758a390cea 0x1ff400080050e1e 0x1c002863b0e1e)) (q (w 0x38c5b183f48013 0x42f087590006 0x20ac17484228017 0x1c3c000800310ca) (w 0xc47586750016 0x1c002800902e2 0x1fa417584228013 0x1ff2005c4f5059e))) (q (q (w 0x4e31d870f08e6 0x440e87171061 0x9f409986fc802f 0xb3c13183590cfe) (w 0x161c27a84c50632 0x2e1c5b18ba316ee 0x2b2c0ff801706fa 0x1d643b088cd0cf6)) (q (w 0x162c0c780030bc2 0x3600082f5001a 0xc006843d07e9 0x2c5bb400d8026) (w 0x17843ac88cd16c6 0x343f7843d06fa 0x1c00480130b16 0x1e00080050006)))) (q (q (q (w 0x9bc30684130069 0x2622c8319066e 0x210c0b580bf0ca5 0x814063831107aa) (w 0xb842ec87650c72 0x2e38780030cea 0x1cc05b80b900d9 0x194c19b826f0826)) (q (w 0x148400580e70332 0xfd4102870f1142 0x6f417e400b8006 0x210c34780b10746) (w 0x22842ec830f0eca 0x14417082050e1e 0x2c33a800307ea 0x140058315000a))) (q (q (w 0x161c5fe848e8017 0xdf414f80110dba 0x1442c588cd1596 0x1e8443281310002) (w 0x1d8c33e87590e1e 0xc33a82e10bc6 0x4607d8864801b 0xa1c2dc8547141e)) (q (w 0x1d84347867b001a 0x2c2c585e30eca 0x14001867505c2 0x1d02006c001000e) (w 0x22009c001149a 0x73c2dd88430bee 0x1d643b680131056 0x1484387818f0bb6))))) (q (q (q (q (w 0x66a004c70f1142 0x1d041068319062a 0x1d9434781af03c2 0x2812009c0010bb6) (w 0x22242dd8025087a 0x149c009882b065a 0x2405a870f035e 0x4c2004c00307ea)) (q (w 0xbac2ed87590a1a 0xc387886504f2 0x4004858b040a 0xc50788648027) (w 0x173c0a98ad2802f 0xe3c5bb8ba30652 0x77c0508547002e 0x128410a85bd0b72))) (q (q (w 0x1a3c33d830f0e96 0x1d943b088cd0eda 0xa1c0d785db0eb2 0x242c580cd0026) (w 0x40028007001a 0x172c0b484b6800f 0xc14c84130286 0xce401e40098556)) (q (w 0x5ac323400d8006 0x23ac64f88888027 0x21944e587591056 0x1433a870f0006) (w 0x343fe40178002 0x14005863b0e1e 0x210a005c017000e 0x31c18883d50026)))) (q (q (q (w 0xfb401688650ffa 0x443fe400d8006 0x1a3c32d800d0e1e 0x2c2ef87650c72) (w 0xc4758675002e 0x1512005c007000a 0xb341688319073e 0x1d6458788cb119a)) (q (w 0x459b837d087a 0x460938298801b 0xd6400784750519 0x16bc001818f1376) (w 0x1ac0048a36801f 0x260c7805b05ea 0x542c2800d08f9 0x5c403e800103c2))) (q (q (w 0x3c00183f50012 0x1c005801105ea 0x7840064009800a 0x9e43fe88890b0a) (w 0xc387800110ca 0x34002807c801b 0x10fc00280070012 0x6c00280070016)) (q (w 0xb5c003c273000b 0x26000800307da 0xb5a003c151000d 0xc0048007051e) (w 0x13a43fe40098002 0xf04000400b800a 0x14001800b07ce 0x144ff80090e1e))))))) (q (q (q (w 0x3b400181148013 0x1432b82f907da 0x1ff2005c0010012 0x3600280ed1042) (w 0x3e001825710c9 0x1f0c444837d137d 0x34005800704ae 0x144ff8001001e)) (q (w 0x106c2bd89e0800f 0x3b401182ed0672 0x27fc073800b0012 0x27fc08a8005000e) (w 0x3b400180070e1e 0x452003c001000a 0x1407680030406 0x144ff8001000e))) (q (w 0xc24188820e8003 0xce400385cd02c6 0xe00280090002 0x1400183e70001) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h52 h58 h59 h62 h64 h73 h96 h105 h107 h109 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2435190 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4000,(R u1 Z5 1),(R u1 Z5 1)⟩,Z968,Z2031,(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨⟨(R u7 Z304 7),(R Z4140 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1186,Z2383,Z3501⟩,⟨(R Z570 u28 28),(R u30 Z1449 30),(R Z2645 u123 123),Z3733⟩,⟨(R u96 Z790 96),Z1788,Z2804,Z3902⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4040,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1009,(R u106 (R u105 Z2148 105) 106),Z3317⟩,⟨⟨(R u7 Z341 7),(R Z4163 u62 62),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1221,(R Z2456 u64 64),Z3568⟩,⟨(R Z625 u5 5),Z1568,Z2688,Z3780⟩,⟨(R u65 Z849 65),Z1857,Z2839,(R Z3935 u62 62)⟩⟩,⟨⟨⟨Z141,Z4062,Z141,Z141⟩,Z1076,Z2233,Z3353⟩,⟨(R u26 Z443 26),(R u57 Z1253 57),(R u57 Z2497 57),Z3611⟩,⟨(R Z704 u94 94),Z1592,(R u101 Z2736 101),Z3825⟩,⟨Z891,(R u37 Z1909 37),Z2892,Z3957⟩⟩,⟨⟨⟨Z185,Z4110,Z185,Z185⟩,(R u7 Z1139 7),(R Z2299 u41 41),Z3427⟩,⟨Z500,(R (R Z1390 u89 89) u123 123),(R Z2590 u113 113),Z3658⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1678 1) 37),Z2784,Z3862⟩,⟨Z926,(R u37 (R u7 Z1962 7) 37),(R (R (R (R Z3077 u28 28) u52 52) u59 59) u64 64),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4009 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,Z976,Z2051,Z3231⟩,⟨⟨(R u71 Z321 71),(R (R Z4145 u62 62) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1198,Z2389,Z3510⟩,⟨Z579,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2676,Z3745⟩,⟨(R u96 Z798 96),(R (R Z1817 u97 97) u107 107),Z2808,Z3908⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4047,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1020,(R u106 Z2161 106),Z3322⟩,⟨⟨Z360,(R Z4167 u62 62),Z360,Z360⟩,(R u96 Z1225 96),(R Z2460 u64 64),Z3574⟩,⟨Z652,(R Z1574 u32 32),Z2692,Z3789⟩,⟨(R u26 Z866 26),Z1868,Z2855,Z3939⟩⟩,⟨⟨⟨Z157,Z4082,Z157,Z157⟩,Z1099,Z2243,Z3382⟩,⟨(R u26 Z454 26),Z1341,Z2547,Z3633⟩,⟨(R u7 Z714 7),Z1598,Z2754,Z3829⟩,⟨Z903,(R u37 Z1913 37),(R Z2909 u128 128),Z3961⟩⟩,⟨⟨⟨Z189,(R Z4117 u107 107),Z189,Z189⟩,(R u71 Z1158 71),(R (R Z2354 u42 42) u62 62),Z3434⟩,⟨Z509,(R u96 Z1425 96),Z2594,Z3665⟩,⟨(R u71 Z751 71),(R Z1734 u42 42),Z2791,Z3868⟩,⟨Z940,(R u101 (R u71 Z1988 71) 101),(R (R (R Z3100 u122 122) u123 123) u128 128),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4013,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z994 u28 28) u52 52),Z2056,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z330 71),Z4152,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1209,Z2408,Z3524⟩,⟨Z595,(R u30 (R u26 Z1506 26) 30),Z2680,Z3758⟩,⟨(R u96 Z804 96),Z1831,Z2817,Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4053,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1046 u5 5),(R (R Z2194 u41 41) u59 59),Z3328⟩,⟨(R u71 Z367 71),Z1231,(R Z2482 u128 128),Z3579⟩,⟨(R u30 Z671 30),(R u96 Z1582 96),Z2696,Z3813⟩,⟨Z876,(R u37 (R Z1888 u5 5) 37),Z2862,Z3944⟩⟩,⟨⟨⟨Z161,Z4097,Z161,Z161⟩,(R Z1123 u94 94),(R u106 Z2263 106),Z3388⟩,⟨(R u106 Z479 106),(R (R Z1363 u28 28) u59 59),(R (R Z2565 u52 52) u58 58),Z3642⟩,⟨(R u7 Z723 7),(R u96 (R Z1653 u94 94) 96),Z2766,Z3835⟩,⟨(R Z914 u90 90),(R u101 Z1935 101),(R u57 Z2925 57),Z3968⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4123,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1169 71),Z2369,Z3446⟩,⟨Z525,Z1429,(R (R Z2616 u52 52) u59 59),Z3691⟩,⟨Z765,(R u106 Z1753 106),Z2795,Z3882⟩,⟨Z947,Z2011,(R (R Z3104 u122 122) u128 128),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4034,(R u1 Z43 1),(R u1 Z43 1)⟩,Z999,Z2060,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z334,Z4157,Z334,Z334⟩,Z1215,Z2435,Z3550⟩,⟨Z599,Z1553,Z2684,Z3764⟩,⟨(R u1 Z821 1),(R Z1843 u52 52),Z2832,Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4058,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1058,Z2229,Z3339⟩,⟨(R u1 Z389 1),(R u57 (R u26 Z1245 26) 57),(R Z2486 u128 128),Z3602⟩,⟨Z682,(R u96 Z1586 96),(R u37 Z2703 37),Z3820⟩,⟨Z880,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),(R (R Z2881 u52 52) u64 64),Z3950⟩⟩,⟨⟨⟨Z178,Z4104,Z178,Z178⟩,(R Z1128 u94 94),Z2267,Z3410⟩,⟨Z493,Z1373,Z2580,Z3651⟩,⟨(R u71 Z736 71),(R (R u96 Z1657 96) u128 128),(R Z2778 u62 62),Z3858⟩,⟨Z919,(R u101 Z1940 101),(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64),Z3973⟩⟩,⟨⟨⟨Z293,Z4127,Z293,Z293⟩,(R u71 Z1175 71),(R u106 Z2373 106),Z3469⟩,⟨Z548,(R u96 Z1439 96),(R (R Z2641 u113 113) u123 123),Z3719⟩,⟨Z776,(R Z1761 u97 97),Z2799,Z3896⟩,⟨Z958,Z2026,(R u57 Z3124 57),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4001,(R u1 Z6 1),(R u1 Z6 1)⟩,Z969,Z2033,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4141 u107 107),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1189,Z2385,Z3505⟩,⟨(R Z571 u28 28),Z1473,(R (R Z2646 u113 113) u123 123),Z3735⟩,⟨(R u96 Z794 96),Z1791,Z2805,Z3905⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4042 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1017,(R u106 (R u105 Z2150 105) 106),Z3318⟩,⟨⟨(R u7 Z342 7),Z4164,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u96 Z1222 96),Z2457,Z3569⟩,⟨Z628,Z1569,Z2689,Z3783⟩,⟨(R (R Z859 u89 89) u113 113),Z1865,Z2841,(R Z3936 u62 62)⟩⟩,⟨⟨⟨Z153,(R Z4063 u62 62),Z153,Z153⟩,(R u30 Z1087 30),Z2240,Z3359⟩,⟨(R u26 Z446 26),(R u30 (R u26 Z1294 26) 30),(R u57 Z2499 57),Z3613⟩,⟨Z705,Z1594,(R u101 Z2742 101),Z3826⟩,⟨Z894,(R u37 Z1910 37),(R Z2906 u128 128),(R Z3958 u62 62)⟩⟩,⟨⟨⟨Z186,Z4111,Z186,Z186⟩,(R u7 Z1146 7),Z2329,Z3430⟩,⟨Z503,(R (R Z1391 u89 89) u123 123),(R (R Z2591 u113 113) u122 122),Z3660⟩,⟨(R u71 Z746 71),Z1712,Z2786,Z3863⟩,⟨Z932,(R u37 (R u7 Z1971 7) 37),(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64),(R Z3978 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4010,(R u65 Z26 65),(R u65 Z26 65)⟩,Z982,Z2052,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u71 Z322 71),(R Z4146 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1201,Z2392,Z3512⟩,⟨Z581,(R (R Z1497 u94 94) u125 125),Z2677,Z3753⟩,⟨(R u96 Z800 96),Z1818,Z2811,Z3913⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4048 u62 62),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1021,(R (R u106 Z2169 106) u122 122),Z3324⟩,⟨(R u71 Z364 71),(R u96 Z1226 96),(R Z2461 u64 64),Z3575⟩,⟨(R u30 Z658 30),(R Z1577 u32 32),Z2693,Z3791⟩,⟨Z868,Z1869,Z2856,Z3940⟩⟩,⟨⟨⟨Z158,(R Z4087 u107 107),Z158,Z158⟩,Z1105,(R u106 Z2260 106),Z3384⟩,⟨(R u26 Z457 26),Z1353,Z2560,Z3635⟩,⟨(R u7 Z716 7),(R u96 Z1637 96),Z2757,Z3830⟩,⟨Z906,(R u101 Z1932 101),(R Z2910 u128 128),Z3963⟩⟩,⟨⟨⟨Z190,Z4119,Z190,Z190⟩,(R u71 Z1163 71),(R u106 Z2366 106),Z3436⟩,⟨Z512,(R u96 Z1426 96),Z2606,Z3666⟩,⟨Z758,(R u106 Z1749 106),Z2792,Z3875⟩,⟨Z943,(R u101 (R u71 Z1997 71) 101),(R (R (R Z3101 u122 122) u123 123) u128 128),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4014,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z995 u28 28) u52 52),Z2057,(R Z3237 u59 59)⟩,⟨⟨(R u71 Z331 71),Z4154,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u96 Z1210 96),Z2418,Z3534⟩,⟨Z596,(R u30 Z1508 30),Z2681,Z3760⟩,⟨Z806,Z1833,Z2824,Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4054,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1051,(R Z2195 u59 59),Z3331⟩,⟨(R u71 Z368 71),(R u57 (R u26 Z1239 26) 57),Z2483,Z3589⟩,⟨Z674,(R u96 Z1583 96),Z2698,Z3816⟩,⟨Z877,(R u101 Z1889 101),Z2863,Z3946⟩⟩,⟨⟨⟨Z162,(R Z4099 u62 62),Z162,Z162⟩,(R Z1124 u94 94),(R u106 Z2264 106),Z3390⟩,⟨(R u106 Z481 106),(R (R Z1364 u28 28) u59 59),(R Z2566 u58 58),Z3644⟩,⟨(R u7 Z725 7),(R (R u96 (R Z1654 u94 94) 96) u128 128),Z2769,Z3837⟩,⟨(R Z915 u90 90),(R u101 Z1937 101),(R u57 Z2927 57),Z3969⟩⟩,⟨⟨⟨Z287,Z4124,Z287,Z287⟩,(R u71 Z1171 71),Z2370,Z3458⟩,⟨(R (R Z541 u73 73) u107 107),Z1430,(R (R Z2618 u52 52) u59 59),Z3696⟩,⟨Z769,Z1754,Z2796,Z3883⟩,⟨Z948,Z2022,(R u57 Z3116 57),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4036,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1000,Z2061,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z335 7),(R Z4160 u62 62),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u96 Z1217 96),Z2439,Z3551⟩,⟨Z602,Z1564,Z2685,Z3775⟩,⟨Z833,(R Z1844 u52 52),Z2833,Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4059,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1072 u69 69),Z2230,Z3341⟩,⟨(R Z410 u41 41),(R u57 Z1248 57),(R Z2487 u128 128),Z3604⟩,⟨(R Z699 u94 94),(R u96 Z1588 96),(R u37 Z2712 37),Z3821⟩,⟨(R u26 Z882 26),(R u37 Z1906 37),(R Z2882 u52 52),(R Z3952 u107 107)⟩⟩,⟨⟨⟨Z179,(R Z4106 u107 107),Z179,Z179⟩,Z1129,Z2268,Z3412⟩,⟨Z496,Z1384,Z2583,Z3652⟩,⟨(R u71 Z739 71),(R (R u96 (R Z1658 u94 94) 96) u128 128),Z2780,Z3859⟩,⟨Z921,(R u101 Z1941 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3974⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4128 u62 62),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1177,(R u106 Z2374 106),Z3477⟩,⟨Z557,Z1440,(R (R Z2642 u113 113) u123 123),Z3721⟩,⟨(R Z779 u32 32),Z1765,Z2801,Z3897⟩,⟨Z961,Z2028,(R (R (R Z3205 u122 122) u125 125) u128 128),Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4006,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z970,Z2048,Z3211⟩,⟨⟨(R u71 Z319 71),(R Z4143 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1194,Z2386,Z3508⟩,⟨(R Z572 u28 28),Z1487,Z2674,Z3742⟩,⟨(R u96 Z796 96),(R (R Z1813 u97 97) u107 107),Z2806,Z3906⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4044,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1018,(R u106 (R u105 Z2152 105) 106),Z3319⟩,⟨⟨(R u7 Z343 7),(R Z4165 u62 62),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u96 Z1223 96),(R Z2458 u64 64),Z3570⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z1571,Z2690,Z3784⟩,⟨Z864,Z1866,Z2843,Z3937⟩⟩,⟨⟨⟨Z155,Z4064,Z155,Z155⟩,(R u30 Z1091 30),Z2241,Z3372⟩,⟨Z451,(R u30 (R u26 Z1305 26) 30),(R u57 Z2503 57),Z3620⟩,⟨(R u7 Z710 7),Z1595,(R (R Z2748 u113 113) u125 125),Z3827⟩,⟨Z897,(R u37 Z1911 37),(R Z2907 u128 128),Z3959⟩⟩,⟨⟨⟨Z187,(R Z4112 u62 62),Z187,Z187⟩,(R u7 Z1148 7),Z2333,Z3432⟩,⟨Z505,(R Z1392 u123 123),(R (R Z2592 u113 113) u122 122),Z3661⟩,⟨(R u71 Z748 71),Z1724,Z2788,Z3864⟩,⟨Z935,(R u37 (R u7 Z1973 7) 37),Z3098,Z3979⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z4011,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,(R (R Z992 u28 28) u52 52),Z2054,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u71 Z327 71),Z4149,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1203 u32 32),Z2394,Z3514⟩,⟨Z593,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2678,Z3755⟩,⟨(R u96 Z801 96),Z1822,Z2813,Z3916⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4049,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1022,(R (R Z2191 u41 41) u59 59),Z3325⟩,⟨(R u71 Z365 71),Z1227,Z2463,Z3577⟩,⟨(R u30 Z664 30),(R u96 Z1580 96),Z2694,Z3792⟩,⟨(R u26 Z873 26),Z1870,Z2858,Z3941⟩⟩,⟨⟨⟨Z159,Z4091,Z159,Z159⟩,Z1106,(R u106 Z2261 106),Z3385⟩,⟨(R Z462 u42 42),Z1355,(R (R Z2562 u52 52) u58 58),Z3639⟩,⟨(R u7 Z720 7),(R u96 Z1638 96),Z2760,Z3832⟩,⟨Z909,(R u101 Z1933 101),(R Z2911 u128 128),Z3964⟩⟩,⟨⟨⟨Z191,Z4120,Z191,Z191⟩,(R u71 Z1165 71),(R u106 Z2367 106),Z3437⟩,⟨Z515,(R u96 Z1427 96),Z2613,Z3668⟩,⟨Z759,Z1750,Z2793,Z3880⟩,⟨Z944,(R u101 (R u71 Z1999 71) 101),(R (R Z3102 u122 122) u123 123),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4015 u62 62),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z996 u28 28) u52 52),Z2058,Z3257⟩,⟨⟨(R u71 Z332 71),Z4155,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1212,(R (R Z2430 u107 107) u109 109),Z3545⟩,⟨Z597,(R u30 (R u26 Z1517 26) 30),Z2682,Z3762⟩,⟨Z811,(R Z1839 u52 52),Z2829,(R Z3924 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4055,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1054,Z2223,Z3333⟩,⟨(R u71 Z370 71),(R u57 (R u26 Z1242 26) 57),(R Z2484 u128 128),Z3596⟩,⟨Z679,(R u96 Z1584 96),Z2699,Z3817⟩,⟨(R u26 Z878 26),(R u101 Z1892 101),Z2875,Z3948⟩⟩,⟨⟨⟨Z163,Z4101,Z163,Z163⟩,(R Z1126 u94 94),(R u106 Z2265 106),Z3397⟩,⟨(R u106 Z484 106),(R (R Z1365 u28 28) u59 59),(R (R Z2567 u52 52) u58 58),Z3645⟩,⟨Z728,(R (R u96 (R Z1655 u94 94) 96) u128 128),Z2772,Z3840⟩,⟨(R Z916 u90 90),(R u101 Z1938 101),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3970⟩⟩,⟨⟨⟨Z288,Z4125,Z288,Z288⟩,(R u71 Z1172 71),Z2371,Z3463⟩,⟨(R (R Z545 u73 73) u107 107),(R u96 Z1437 96),(R (R Z2619 u52 52) u59 59),Z3716⟩,⟨Z771,(R u106 Z1755 106),Z2797,Z3885⟩,⟨Z950,Z2023,(R u57 Z3117 57),(R Z3991 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4038,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1001,(R u106 (R u105 Z2144 105) 106),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u7 Z339 7),Z4161,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u96 Z1219 96),Z2444,Z3563⟩,⟨Z605,Z1565,Z2686,Z3776⟩,⟨(R u65 Z840 65),Z1850,Z2834,Z3932⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4060,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1073 u69 69),Z2231,Z3351⟩,⟨Z440,(R u57 Z1250 57),(R u57 Z2490 57),Z3609⟩,⟨(R Z701 u94 94),(R u96 Z1589 96),(R u37 Z2716 37),Z3823⟩,⟨Z883,(R u37 Z1907 37),(R (R Z2884 u52 52) u64 64),Z3954⟩⟩,⟨⟨⟨Z183,Z4107,Z183,Z183⟩,(R u7 Z1135 7),Z2269,Z3424⟩,⟨Z497,(R Z1388 u89 89),(R (R Z2588 u113 113) u122 122),Z3654⟩,⟨(R u71 Z740 71),(R u37 (R u1 Z1666 1) 37),Z2781,Z3860⟩,⟨Z922,Z1957,(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64),Z3975⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4129 u62 62),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1182,Z2375,Z3479⟩,⟨(R Z567 u28 28),(R Z1444 u90 90),(R Z2643 u113 113),Z3722⟩,⟨(R Z782 u32 32),Z1773,Z2802,Z3898⟩,⟨Z964,Z2029,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),(R Z3997 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4007,(R u65 Z19 65),(R u65 Z19 65)⟩,Z971,Z2049,Z3226⟩,⟨⟨(R u71 Z320 71),(R Z4144 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1195,Z2388,Z3509⟩,⟨Z577,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2675,Z3743⟩,⟨Z797,(R Z1814 u97 97),Z2807,Z3907⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4046,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1019,(R u106 Z2154 106),Z3321⟩,⟨⟨(R u7 Z344 7),Z4166,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1224,(R Z2459 u64 64),Z3572⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z1572,Z2691,Z3786⟩,⟨Z865,Z1867,Z2850,Z3938⟩⟩,⟨⟨⟨Z156,Z4079,Z156,Z156⟩,(R u30 Z1094 30),Z2242,Z3375⟩,⟨(R u26 Z452 26),(R (R (R u26 Z1312 26) u28 28) u58 58),Z2541,Z3632⟩,⟨(R u7 Z713 7),Z1597,Z2753,Z3828⟩,⟨Z902,(R u37 Z1912 37),Z2908,Z3960⟩⟩,⟨⟨⟨Z188,(R Z4116 u107 107),Z188,Z188⟩,(R u7 Z1149 7),Z2344,Z3433⟩,⟨Z506,(R (R Z1393 u89 89) u123 123),(R Z2593 u122 122),Z3663⟩,⟨(R u71 Z749 71),Z1728,Z2790,Z3866⟩,⟨Z938,(R u37 (R u7 Z1974 7) 37),(R (R (R Z3099 u122 122) u123 123) u128 128),Z3980⟩⟩⟩,⟨⟨⟨⟨Z35,Z4012,Z35,Z35⟩,(R Z993 u52 52),Z2055,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u71 Z328 71),(R Z4151 u62 62),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1206 u32 32),Z2401,Z3515⟩,⟨Z594,(R u30 (R u26 Z1505 26) 30),Z2679,Z3756⟩,⟨(R u96 Z803 96),Z1825,Z2815,Z3918⟩⟩,⟨⟨⟨Z88,Z4051,Z88,Z88⟩,Z1023,(R (R Z2193 u41 41) u59 59),Z3327⟩,⟨(R u71 Z366 71),(R u96 Z1228 96),Z2468,Z3578⟩,⟨(R u30 Z668 30),(R u96 Z1581 96),Z2695,Z3811⟩,⟨(R u26 Z875 26),(R u37 Z1885 37),Z2859,Z3943⟩⟩,⟨⟨⟨Z160,Z4095,Z160,Z160⟩,Z1118,(R u106 Z2262 106),Z3386⟩,⟨Z477,Z1358,(R (R Z2563 u52 52) u58 58),Z3641⟩,⟨(R u7 Z722 7),(R u96 Z1649 96),Z2765,Z3833⟩,⟨(R Z912 u90 90),(R u101 Z1934 101),(R u57 Z2923 57),Z3966⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4121,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1167 71),(R u106 Z2368 106),Z3439⟩,⟨Z519,Z1428,(R (R Z2615 u52 52) u59 59),Z3670⟩,⟨Z762,(R u106 Z1752 106),Z2794,Z3881⟩,⟨Z945,(R u101 (R u71 Z2000 71) 101),(R (R Z3103 u123 123) u128 128),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4016,(R u1 Z39 1),(R u1 Z39 1)⟩,Z997,Z2059,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4156 u62 62),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u96 Z1213 96),(R (R Z2434 u107 107) u109 109),Z3547⟩,⟨Z598,(R (R (R u30 Z1524 30) u32 32) u62 62),Z2683,Z3763⟩,⟨(R u1 Z814 1),(R Z1842 u52 52),Z2830,Z3926⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4057 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1056,Z2228,Z3335⟩,⟨Z386,(R u57 (R u26 Z1244 26) 57),(R Z2485 u128 128),Z3601⟩,⟨Z680,(R u96 Z1585 96),Z2700,Z3818⟩,⟨(R u26 Z879 26),(R u101 Z1896 101),(R (R Z2880 u52 52) u64 64),Z3949⟩⟩,⟨⟨⟨Z164,Z4103,Z164,Z164⟩,(R Z1127 u94 94),Z2266,Z3403⟩,⟨(R (R Z487 u73 73) u90 90),(R (R Z1366 u28 28) u59 59),Z2579,Z3649⟩,⟨(R u71 Z733 71),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z2777 u62 62),Z3854⟩,⟨Z917,(R u101 Z1939 101),Z3052,(R Z3972 u107 107)⟩⟩,⟨⟨⟨Z290,Z4126,Z290,Z290⟩,(R u71 Z1174 71),(R u106 Z2372 106),Z3467⟩,⟨Z546,(R u96 Z1438 96),Z2630,Z3718⟩,⟨Z773,(R u106 Z1758 106),Z2798,Z3886⟩,⟨Z952,Z2025,(R u57 Z3118 57),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4039,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1003,(R u106 (R u105 Z2145 105) 106),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z340 7),Z4162,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1220,Z2446,Z3564⟩,⟨Z609,Z1566,Z2687,Z3778⟩,⟨(R u65 Z843 65),Z1856,Z2837,Z3934⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4061,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1075 u69 69),Z2232,Z3352⟩,⟨Z441,(R u57 Z1251 57),(R u57 Z2493 57),Z3610⟩,⟨(R Z702 u94 94),Z1590,(R u101 Z2729 101),Z3824⟩,⟨(R u26 Z884 26),(R u37 Z1908 37),(R (R Z2885 u52 52) u64 64),Z3956⟩⟩,⟨⟨⟨Z184,Z4108,Z184,Z184⟩,(R u7 Z1137 7),(R u37 Z2278 37),Z3425⟩,⟨Z499,(R (R Z1389 u89 89) u123 123),(R (R Z2589 u113 113) u122 122),Z3656⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1672 1) 37),Z2783,Z3861⟩,⟨Z924,Z1958,(R (R (R (R Z3076 u28 28) u52 52) u58 58) u59 59),Z3976⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4131,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1183,Z2382,Z3500⟩,⟨(R Z569 u28 28),Z1447,(R (R Z2644 u113 113) u123 123),Z3724⟩,⟨(R u96 Z787 96),Z1787,Z2803,Z3900⟩,⟨Z966,Z2030,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),Z3998⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
