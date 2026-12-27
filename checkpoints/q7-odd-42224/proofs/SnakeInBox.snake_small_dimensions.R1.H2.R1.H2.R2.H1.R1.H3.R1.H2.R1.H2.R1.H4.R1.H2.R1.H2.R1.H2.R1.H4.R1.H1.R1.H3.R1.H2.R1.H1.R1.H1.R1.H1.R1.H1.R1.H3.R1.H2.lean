import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1184660 : Store4 := (node (node (node (node (node (lf 286725) (lf 14832738501) (lf 3473717) (lf 286725)) (node (lf 990879889287708812) (lf 9150593986187843141784) (lf 3408249) (lf 990879889287708812)) (node (lf 95119232770189) (lf 16712081641) (lf 139652339056726) (lf 95119232770189)) (node (lf 103916399665325) (lf 1711436586065690716) (lf 103916399665325) (lf 103916399665325))) (node (node (lf 148437157003280) (lf 123159329734856) (lf 3178821) (lf 148437157003280)) (node (lf 12953329817) (lf 15101305045) (lf 3441023) (lf 12953329817)) (node (lf 62126769446929) (lf 68727060930605) (lf 62126769446929) (lf 62126769446929)) (node (lf 4362559535) (lf 3195139) (lf 4362559535) (lf 4362559535))) (node (node (lf 10182981044251920580612) (lf 1761367) (lf 3359063) (lf 10182981044251920580612)) (node (lf 11611218085) (lf 139653010940122) (lf 98967321215016) (lf 11611218085)) (node (lf 169328347856916) (lf 1966319) (lf 169328347856916) (lf 169328347856916)) (node (lf 1459208065542299652) (lf 3244303) (lf 1459208065542299652) (lf 1459208065542299652))) (node (node (lf 1261025489527685140) (lf 136903762043081) (lf 3424615) (lf 1261025489527685140)) (node (lf 10920940888539839889416) (lf 7449665575) (lf 117659824472116) (lf 10920940888539839889416)) (node (lf 136901614280857) (lf 203417839091762) (lf 136901614280857) (lf 136901614280857)) (node (lf 118761216090308) (lf 3506467) (lf 118761216090308) (lf 118761216090308)))) (node (node (node (lf 2483101701) (lf 14832738445) (lf 3408183) (lf 2483101701)) (node (lf 270367) (lf 1810525) (lf 3506553) (lf 270367)) (node (lf 385063) (lf 15638012073) (lf 138554572243056) (lf 385063)) (node (lf 139100906021037) (lf 16980476124) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 3288604689) (lf 6107619411) (lf 3195211) (lf 3288604689)) (node (lf 123158188531864) (lf 16980353237) (lf 1474612) (lf 123158188531864)) (node (lf 132504104607917) (lf 16175177933) (lf 132504104607917) (lf 132504104607917)) (node (lf 1040449) (lf 3326211) (lf 1040449) (lf 1040449))) (node (node (lf 117110136316053) (lf 1540282755446259734) (lf 3539287) (lf 117110136316053)) (node (lf 2751782947) (lf 53332690051105) (lf 98967589650476) (lf 2751782947)) (node (lf 103366442524836) (lf 62129722499121) (lf 103366442524836) (lf 103366442524836)) (node (lf 116561924391109) (lf 3358995) (lf 116561924391109) (lf 116561924391109))) (node (node (lf 119307817394325) (lf 136904298930389) (lf 3359083) (lf 119307817394325)) (node (lf 127555161366692) (lf 1612349146718060582) (lf 116560715481146) (lf 127555161366692)) (node (lf 136901614182553) (lf 25233924200) (lf 136901614182553) (lf 136901614182553)) (node (lf 745549) (lf 3408169) (lf 745549) (lf 745549)))) (node (node (node (lf 22541666164741) (lf 62128917192777) (lf 3350935) (lf 22541666164741)) (node (lf 35736342749209) (lf 68725987057749) (lf 3375485) (lf 35736342749209)) (node (lf 62126769446959) (lf 7449976939) (lf 62126769446959) (lf 62126769446959)) (node (lf 139101174472885) (lf 139104060407996) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 1220629) (lf 51132995624981) (lf 3178833) (lf 1220629)) (node (lf 29139809902627) (lf 69825498701911) (lf 1736788) (lf 29139809902627)) (node (lf 3959857203) (lf 16980484301) (lf 3959857203) (lf 3959857203)) (node (lf 4362477601) (lf 3482023) (lf 4362477601) (lf 4362477601))) (node (node (lf 2080579607) (lf 1818839) (lf 3375457) (lf 2080579607)) (node (lf 1384489) (lf 1585320401323032608) (lf 117659287601196) (lf 1384489)) (node (lf 417815) (lf 13577312604388730732592) (lf 417815) (lf 417815)) (node (lf 44535120453701) (lf 3408153) (lf 44535120453701) (lf 44535120453701))) (node (node (lf 118757994471572) (lf 136903762026649) (lf 3457393) (lf 118757994471572)) (node (lf 10994520702001000833058) (lf 7584161865) (lf 116561655005256) (lf 10994520702001000833058)) (node (lf 1116994424494424216) (lf 16711876792) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 5436448837) (lf 3522857) (lf 5436448837) (lf 5436448837)))) (node (node (node (lf 40134926082057) (lf 123709085556937) (lf 3473729) (lf 40134926082057)) (node (lf 53330676293657) (lf 15101305051) (lf 3506557) (lf 53330676293657)) (node (lf 62126769446957) (lf 1941613) (lf 62126769446957) (lf 62126769446957)) (node (lf 12685058221) (lf 2089198) (lf 12685058221) (lf 12685058221))) (node (node (lf 29138736029701) (lf 120960776315076) (lf 3391829) (lf 29138736029701)) (node (lf 29140078338053) (lf 140202833862875) (lf 2031736) (lf 29140078338053)) (node (lf 417827) (lf 1957999) (lf 417827) (lf 417827)) (node (lf 106115490054304) (lf 3211529) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 1253401) (lf 119311441764505) (lf 3514795) (lf 1253401)) (node (lf 26940786647049) (lf 1013430876934635680) (lf 139649520484396) (lf 26940786647049)) (node (lf 106115288703129) (lf 1085497268139327664) (lf 106115288703129) (lf 106115288703129)) (node (lf 57729796874249) (lf 3522841) (lf 57729796874249) (lf 57729796874249))) (node (node (lf 1269787) (lf 136903761928345) (lf 3359091) (lf 1269787)) (node (lf 1523883) (lf 7047028777) (lf 131955623329876) (lf 1523883)) (node (lf 12617998490) (lf 8389615723) (lf 12617998490) (lf 12617998490)) (node (lf 7315497029) (lf 3178801) (lf 7315497029) (lf 7315497029))))) (node (node (node (node (lf 141839281831940) (lf 15906480325) (lf 3506485) (lf 141839281831940)) (node (lf 990895282853200020) (lf 9150593986187708924056) (lf 3424633) (lf 990895282853200020)) (node (lf 130303739125901) (lf 16175145129) (lf 131956428636256) (lf 130303739125901)) (node (lf 12685107381) (lf 208915598884972) (lf 12685107381) (lf 12685107381))) (node (node (lf 2214731785) (lf 5839167571) (lf 3227973) (lf 2214731785)) (node (lf 15100813465) (lf 15101305037) (lf 1245208) (lf 15100813465)) (node (lf 91882494582086001678942224) (lf 68726792233005) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 4362559519) (lf 3227907) (lf 4362559519) (lf 4362559519))) (node (node (lf 10182981059645083369476) (lf 1540282755446358086) (lf 3408215) (lf 10182981059645083369476)) (node (lf 12148088997) (lf 139652943790294) (lf 116559507521576) (lf 12148088997)) (node (lf 1387137825643986964) (lf 2081007) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 13758963909) (lf 3260687) (lf 13758963909) (lf 13758963909))) (node (node (lf 1261021641035644936) (lf 119311441666201) (lf 3457383) (lf 1261021641035644936)) (node (lf 10920940892388331929608) (lf 196819964198982) (lf 123157382692916) (lf 10920940892388331929608)) (node (lf 106115288604825) (lf 2039929) (lf 106115288604825) (lf 106115288604825)) (node (lf 127557309112516) (lf 3522851) (lf 127557309112516) (lf 127557309112516)))) (node (node (node (lf 4630585349) (lf 8707854109071898083468) (lf 3473719) (lf 4630585349)) (node (lf 253975) (lf 53332555817045) (lf 3539321) (lf 253975)) (node (lf 1450033) (lf 136905372803273) (lf 139654083887216) (lf 1450033)) (node (lf 16980091067) (lf 16980476092) (lf 16980091067) (lf 16980091067))) (node (node (lf 5436219409) (lf 5839151123) (lf 3244363) (lf 5436219409)) (node (lf 2617548835) (lf 16980353229) (lf 1523770) (lf 2617548835)) (node (lf 132504104607913) (lf 16175177901) (lf 132504104607913) (lf 132504104607913)) (node (lf 1040443) (lf 3350935) (lf 1040443) (lf 1040443))) (node (node (lf 14295670933) (lf 14899937495) (lf 3277151) (lf 14295670933)) (node (lf 3154452519) (lf 1585320401457348688) (lf 102266124582956) (lf 3154452519)) (node (lf 103366442524820) (lf 13577312605488510992464) (lf 103366442524820) (lf 103366442524820)) (node (lf 5839069255) (lf 3195157) (lf 5839069255) (lf 5839069255))) (node (node (lf 119309428007061) (lf 123709622493337) (lf 3309933) (lf 119309428007061)) (node (lf 127555698237604) (lf 196819963920422) (lf 117660227125306) (lf 127555698237604)) (node (lf 864792845361676440) (lf 136904835801273) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 181426532859980) (lf 3424553) (lf 181426532859980) (lf 181426532859980)))) (node (node (node (lf 40133852209157) (lf 53331750363153) (lf 3375425) (lf 40133852209157)) (node (lf 53328528793625) (lf 68725987057741) (lf 3391869) (lf 53328528793625)) (node (lf 35737416605737) (lf 7315742763) (lf 35737416605737) (lf 35737416605737)) (node (lf 12953559213) (lf 2089087) (lf 12953559213) (lf 12953559213))) (node (node (lf 29138736029715) (lf 1531274456545771588) (lf 3227987) (lf 29138736029715)) (node (lf 29140078338083) (lf 53332690001951) (lf 1753174) (lf 29140078338083)) (node (lf 3557187619) (lf 16980484269) (lf 3557187619) (lf 3557187619)) (node (lf 175926222913568) (lf 3514795) (lf 175926222913568) (lf 175926222913568))) (node (node (lf 5838675991) (lf 123709622509781) (lf 3408225) (lf 5838675991)) (node (lf 26940786663461) (lf 1013431976714764496) (lf 123156845821996) (lf 26940786663461)) (node (lf 319511) (lf 132507192107185) (lf 319511) (lf 319511)) (node (lf 57729259987013) (lf 3424537) (lf 57729259987013) (lf 57729259987013))) (node (node (lf 118759605084308) (lf 136904298930377) (lf 3482023) (lf 118759605084308)) (node (lf 10994736881380318609451) (lf 7584161833) (lf 123158724870216) (lf 10994736881380318609451)) (node (lf 1116998273120665752) (lf 136904768684216) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 6241787981) (lf 3309867) (lf 6241787981) (lf 6241787981)))) (node (node (node (lf 9740205152083120300036) (lf 132505178579145) (lf 3506497) (lf 9740205152083120300036)) (node (lf 53330676293649) (lf 14832853205) (lf 3539325) (lf 53330676293649)) (node (lf 35737416572945) (lf 68727060930667) (lf 35737416572945) (lf 35737416572945)) (node (lf 16980091061) (lf 2089182) (lf 16980091061) (lf 16980091061))) (node (node (lf 46730922074117) (lf 990910679573102740) (lf 3424597) (lf 46730922074117)) (node (lf 10773096719422698307588) (lf 140202833862871) (lf 2064508) (lf 10773096719422698307588)) (node (lf 417811) (lf 8523751535) (lf 417811) (lf 417811)) (node (lf 106115489988768) (lf 3227913) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 18143619768341) (lf 123709622509769) (lf 3539297) (lf 18143619768341)) (node (lf 57727112224777) (lf 129757942939812) (lf 102266661453876) (lf 57727112224777)) (node (lf 136902151184565) (lf 1007699) (lf 136902151184565) (lf 136902151184565)) (node (lf 12101532530700077023240) (lf 3244321) (lf 12101532530700077023240) (lf 12101532530700077023240))) (node (node (lf 14698373275) (lf 9150593986187843240136) (lf 3391859) (lf 14698373275)) (node (lf 1417261) (lf 66528037642313) (lf 138552693194836) (lf 1417261)) (node (lf 103366643761306) (lf 8389615707) (lf 103366643761306) (lf 103366643761306)) (node (lf 7315628109) (lf 3375413) (lf 7315628109) (lf 7315628109))))) (node (node (node (node (lf 872488965) (lf 13758931085) (lf 3522869) (lf 872488965)) (node (lf 990895282450497676) (lf 6376104027) (lf 3449251) (lf 990895282450497676)) (node (lf 8707709974640019669132) (lf 16712016073) (lf 138553498501216) (lf 8707709974640019669132)) (node (lf 139100906021045) (lf 208915598884956) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 3288473609) (lf 6107603027) (lf 3342663) (lf 3288473609)) (node (lf 15101075617) (lf 16980386013) (lf 1376296) (lf 15101075617)) (node (lf 106114751766697) (lf 13429734148749316948012) (lf 106114751766697) (lf 106114751766697)) (node (lf 532527) (lf 3252619) (lf 532527) (lf 532527))) (node (node (lf 12147957909) (lf 1540282755446358038) (lf 3473751) (lf 12147957909)) (node (lf 12148121765) (lf 1843297) (lf 123156577386536) (lf 12148121765)) (node (lf 169328347742228) (lf 1974385) (lf 169328347742228) (lf 169328347742228)) (node (lf 14295834821) (lf 3293455) (lf 14295834821) (lf 14295834821))) (node (node (lf 1261025489527685128) (lf 136903762043033) (lf 3506535) (lf 1261025489527685128)) (node (lf 101166882300068) (lf 196819964198950) (lf 131953475846196) (lf 101166882300068)) (node (lf 136902151184553) (lf 3080313) (lf 136902151184553) (lf 136902151184553)) (node (lf 127557845983428) (lf 3178789) (lf 127557845983428) (lf 127557845983428)))) (node (node (node (lf 2483200005) (lf 1712209) (lf 3522871) (lf 2483200005)) (node (lf 778271) (lf 68725987057755) (lf 3187075) (lf 778271)) (node (lf 35737416622125) (lf 136905372803241) (lf 139654620758136) (lf 35737416622125)) (node (lf 106115557138605) (lf 16980345020) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 1543675923) (lf 12470404365078758055954) (lf 3293515) (lf 1543675923)) (node (lf 10699336765825203077155) (lf 1826911) (lf 1572928) (lf 10699336765825203077155)) (node (lf 131953275011240) (lf 139104396091565) (lf 131953275011240) (lf 131953275011240)) (node (lf 11732696719620588290078) (lf 3416479) (lf 11732696719620588290078) (lf 11732696719620588290078))) (node (node (lf 116560313385109) (lf 14899937495) (lf 3318163) (lf 116560313385109)) (node (lf 335911) (lf 1585320401457348640) (lf 109962706092076) (lf 335911)) (node (lf 103366241058964) (lf 13577312605488510795824) (lf 103366241058964) (lf 103366241058964)) (node (lf 179226167279687) (lf 3227925) (lf 179226167279687) (lf 179226167279687))) (node (node (lf 119309428072601) (lf 136903762026697) (lf 3285391) (lf 119309428072601)) (node (lf 127555698294953) (lf 1908841) (lf 139650460008506) (lf 127555698294953)) (node (lf 1116998273120764072) (lf 16712007896) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1794253) (lf 3457321) (lf 1794253) (lf 1794253)))) (node (node (node (lf 22541666230281) (lf 62128917192721) (lf 3408193) (lf 22541666230281)) (node (lf 35736342700049) (lf 68725718556749) (lf 3416479) (lf 35736342700049)) (node (lf 62125695672361) (lf 8255299691) (lf 62125695672361) (lf 62125695672361)) (node (lf 139101174472877) (lf 1720444884832075870) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 46730922074131) (lf 1531274456545771540) (lf 3277139) (lf 46730922074131)) (node (lf 29140078370853) (lf 12913288357932669026334) (lf 1835104) (lf 29140078370853)) (node (lf 3557187603) (lf 15906480301) (lf 3557187603) (lf 3557187603)) (node (lf 869298094524989600) (lf 3547567) (lf 869298094524989600) (lf 869298094524989600))) (node (node (lf 5838659603) (lf 119311441764553) (lf 3440993) (lf 5838659603)) (node (lf 22542605918217) (lf 1013431976714764448) (lf 131952938975276) (lf 22542605918217)) (node (lf 170427658059798) (lf 1085498367919587536) (lf 170427658059798) (lf 170427658059798)) (node (lf 44535120453641) (lf 3473689) (lf 44535120453641) (lf 44535120453641))) (node (node (lf 118759605141657) (lf 123709622395033) (lf 3506545) (lf 118759605141657)) (node (lf 10994736881380318601250) (lf 8121032777) (lf 117661971955796) (lf 10994736881380318601250)) (node (lf 1531963) (lf 136904768684216) (lf 1531963) (lf 1531963)) (node (lf 7315529805) (lf 3326251) (lf 7315529805) (lf 7315529805)))) (node (node (node (lf 13758734477) (lf 132506252353741) (lf 3522881) (lf 13758734477)) (node (lf 10625612834976808763408) (lf 16980353243) (lf 3359103) (lf 10625612834976808763408)) (node (lf 62126769446953) (lf 68726792478765) (lf 62126769446953) (lf 62126769446953)) (node (lf 16980091053) (lf 17114710238) (lf 16980091053) (lf 16980091053))) (node (node (lf 46732801155093) (lf 120960776315028) (lf 3490133) (lf 46732801155093)) (node (lf 10773132750418941878276) (lf 140202699612375) (lf 2080894) (lf 10773132750418941878276)) (node (lf 1482805) (lf 7584210991) (lf 1482805) (lf 1482805)) (node (lf 869298094524989600) (lf 3162383) (lf 869298094524989600) (lf 869298094524989600))) (node (node (lf 18143619768329) (lf 136904298930391) (lf 3359079) (lf 18143619768329)) (node (lf 10920688686960707141640) (lf 7449944103) (lf 109963242962996) (lf 10920688686960707141640)) (node (lf 101716973658265) (lf 1007667) (lf 101716973658265) (lf 101716973658265)) (node (lf 119311039013061) (lf 3277089) (lf 119311039013061) (lf 119311039013061))) (node (node (lf 14631256219) (lf 9150593986187843240088) (lf 3252619) (lf 14631256219)) (node (lf 11068262641749675245580) (lf 62129453998121) (lf 123159664394326) (lf 11068262641749675245580)) (node (lf 106115557187765) (lf 8389615675) (lf 106115557187765) (lf 106115557187765)) (node (lf 14027432133) (lf 3391797) (lf 14027432133) (lf 14027432133))))) (node (node (node (node (lf 1409359877) (lf 15906611405) (lf 3359031) (lf 1409359877)) (node (lf 990895282853150860) (lf 14967070875) (lf 3473785) (lf 990895282853150860)) (node (lf 401455) (lf 16712016041) (lf 139653010145376) (lf 401455)) (node (lf 12685107373) (lf 208915598770268) (lf 12685107373) (lf 12685107373))) (node (node (lf 5435957257) (lf 5704933395) (lf 3490121) (lf 5435957257)) (node (lf 123708011454617) (lf 14832804045) (lf 1409068) (lf 123708011454617)) (node (lf 132503030833321) (lf 16980517101) (lf 132503030833321) (lf 132503030833321)) (node (lf 532511) (lf 3260675) (lf 532511) (lf 532511))) (node (node (lf 14295441557) (lf 1540278906820018198) (lf 3490135) (lf 14295441557)) (node (lf 98967590600869) (lf 53332690051153) (lf 131952670539816) (lf 98967590600869)) (node (lf 846777897163456660) (lf 62129856716849) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14295867589) (lf 3326223) (lf 14295867589) (lf 14295867589))) (node (node (lf 1261025489527668744) (lf 123709622493385) (lf 3539303) (lf 1261025489527668744)) (node (lf 1044936280432255140) (lf 196819561267238) (lf 139650057355316) (lf 1044936280432255140)) (node (lf 136902151184537) (lf 25233924200) (lf 136902151184537) (lf 136902151184537)) (node (lf 127557846040777) (lf 3326245) (lf 127557846040777) (lf 127557846040777)))) (node (node (node (lf 4630814725) (lf 62128917192781) (lf 3277119) (lf 4630814725)) (node (lf 1318945) (lf 68725718605909) (lf 3219847) (lf 1318945)) (node (lf 62125695688745) (lf 1117024664621220008) (lf 139654889193596) (lf 62125695688745)) (node (lf 12953559221) (lf 139104060407996) (lf 12953559221) (lf 12953559221))) (node (node (lf 82814444134824463330082835) (lf 1744981) (lf 3342667) (lf 82814444134824463330082835)) (node (lf 1351717) (lf 53332690034775) (lf 1638472) (lf 1351717)) (node (lf 434227) (lf 132507057627309) (lf 434227) (lf 434227)) (node (lf 1581121) (lf 3449251) (lf 1581121) (lf 1581121))) (node (node (lf 1677910035) (lf 1769687) (lf 3342687) (lf 1677910035)) (node (lf 319523) (lf 1585320401457250336) (lf 116559775957036) (lf 319523)) (node (lf 417831) (lf 13577312605488242360368) (lf 417831) (lf 417831)) (node (lf 1646665) (lf 3375385) (lf 1646665) (lf 1646665))) (node (node (lf 101165808427156) (lf 119311307448473) (lf 3342703) (lf 101165808427156)) (node (lf 1400875) (lf 8121098345) (lf 116561118134336) (lf 1400875)) (node (lf 1116998273120764056) (lf 16712007864) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1786060) (lf 3506473) (lf 1786060) (lf 1786060)))) (node (node (node (lf 40134926016521) (lf 12396716465226405969936) (lf 3440961) (lf 40134926016521)) (node (lf 53328528744465) (lf 123709890978005) (lf 3441021) (lf 53328528744465)) (node (lf 35737416605713) (lf 13355992209000642732074) (lf 35737416605713) (lf 35737416605713)) (node (lf 16980123837) (lf 17114710238) (lf 16980123837) (lf 16980123837))) (node (node (lf 46732801122323) (lf 1531270608053633044) (lf 3375445) (lf 46732801122323)) (node (lf 29139809902597) (lf 12913288357382577635358) (lf 1966192) (lf 29139809902597)) (node (lf 483379) (lf 139104127393965) (lf 483379) (lf 483379)) (node (lf 106115490054320) (lf 3178761) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 5838725143) (lf 136903762043093) (lf 3490145) (lf 5838725143)) (node (lf 26940786663433) (lf 1013431976714698912) (lf 138550008840236) (lf 26940786663433)) (node (lf 106115288703145) (lf 1085498367919587504) (lf 106115288703145) (lf 106115288703145)) (node (lf 57729796874309) (lf 3490073) (lf 57729796874309) (lf 57729796874309))) (node (node (lf 972878685320454292) (lf 136904298930329) (lf 3539313) (lf 972878685320454292)) (node (lf 1409195) (lf 8121032745) (lf 123159530176596) (lf 1409195)) (node (lf 12617998506) (lf 8523849851) (lf 12617998506) (lf 12617998506)) (node (lf 6241755205) (lf 3522861) (lf 6241755205) (lf 6241755205)))) (node (node (node (lf 13691617421) (lf 132506252353737) (lf 3547567) (lf 13691617421)) (node (lf 10625756967207516225552) (lf 123709890928845) (lf 3383707) (lf 10625756967207516225552)) (node (lf 62125695639569) (lf 68727060930637) (lf 62125695639569) (lf 62125695639569)) (node (lf 532539) (lf 3162371) (lf 532539) (lf 532539))) (node (node (lf 46732801122309) (lf 120960574849172) (lf 3539285) (lf 46732801122309)) (node (lf 99517413531813) (lf 123160269373654) (lf 94569274638376) (lf 99517413531813)) (node (lf 169328347856932) (lf 13503584177088541573166) (lf 169328347856932) (lf 169328347856932)) (node (lf 1613893) (lf 3211535) (lf 1613893) (lf 1613893))) (node (node (lf 18143619751945) (lf 123709622509721) (lf 3408231) (lf 18143619751945)) (node (lf 10920940892388331929636) (lf 7047012391) (lf 116560312827956) (lf 10920940892388331929636)) (node (lf 136901614280873) (lf 679987) (lf 136901614280873) (lf 136901614280873)) (node (lf 128107668971721) (lf 3424547) (lf 128107668971721) (lf 128107668971721))) (node (node (lf 846764701211852940) (lf 9150562459341049888920) (lf 3375481) (lf 846764701211852940)) (node (lf 11068532859376786243596) (lf 66527500509225) (lf 138552827412566) (lf 11068532859376786243596)) (node (lf 12953559227) (lf 68727732019293) (lf 12953559227) (lf 12953559227)) (node (lf 15906513101) (lf 3424565) (lf 15906513101) (lf 15906513101))))))
set_option maxRecDepth 524288 in
private def p1184660 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x116a107c215041d0d561a1835487af0f5c030447b825e11ea17ec21105fa0d3a2f2c2070719178e171846508c2109c250824306b60e5223dc03d08f611a22f0c4270805177e134836c86b309141ac80608b67030c2d9456f82fe05da205c0990add092e12b824a8293057c05f818102910ae61ef840a852f0a5c15c82d48b7b04e409d839e8a6714cc1c3439585620e522d7c3050b5d096e10f825b05b108b61168540833306642cf446b82a6038a0c6c0c503190c9614885bc83d70c940f5846a8bbb046c2edc0950365163e09083ae8b0b02541d344e9839a0b9a265c0990365082e00e820a893f087c16b4495821606ea247c1330855108e00a809500cd1086057814c8383108c0e04235811601820fbc23503ee08da113c3bd077e10841cf8227046a08dc0fb81c0891b031416d448584e6165a145c225051608d2200c3df08010d6622083ce84430c041ac82db06da07f40ee822088fb014c066815488f7014c11183fb080611042c683b308f50ec601e814308020ec400c858888f7120c2ce823486af09842cb404f86020d5a017c227009e00ba239c227046911c612e836c88db06741c64469807a0502107c20f0ab5118e0cf84e888b31104226c54f0905111e08a8350886b067c265443382220c6c2ad442d8756113a099c133026a0e8a214c205047d104617f858e87eb10441fa43e788220f9a0f5c44d03d500862268020800711b4001422d88fa08b21e6c47d0799107e2478428873f123c1cf43cb891e0f2a1dec48d077902b620f80ac87e3107c1f843f7883e0fda1e0c48507810d8624a8360884f116422343e388b2109a1f0c47308e10f7e2398462862f127c18b402f893e00ba1b0c47b06c10c5e2348316845b10cc11643c9886a08b20f5c42d03d502b61f180ac878b0f8405643c187be02b2017c3c9005d00861e28020877b0ef401043a787820082001c3a700050da608e858485f70bec1b4456b82ce15aa2ecc5ad0709120e111805304890826104802087cb0d942418485092e0a441c243a1807a14d21cfc3a10005038606680e08177000c05d839f091a0f922ebc12f0a4d175629a854107f5174e1188541893e15022d4c5a90281117624f845d05c50cae19582da861f0c3c16d45d1855a173e19c839c8b9b0cac06082da8b0b043c08f83c3835a1614010420988da0f0a03fc07f0412007a2e5c129032606ea2e4c27509451586111856106c90fb60a183ed01bd171e1f681428b8b088c11a45c3851216f22e0c4a505fe12ba21cc4830902121424a8497087208ce1c2835b046516fe11182468b7b0ddc24983848b770d7c29345b98a4e124c2bf45b784520abc121442388fa108a04ec03d01390eee23e83ba8ac3158411945b58282150e2a182348b67055c0a3442f885e07aa2b7c03d0add16060328529036515be03383d787ae11642018140892715bc24945678b6216041c2436984220da42b384828b630a4411a45af84e60dca2d6c35b04690146028804f074916ae0a185a986be08d22b4c2ad04a10fb62b483ec87b3072c17343d3890a0f4a1dac3b507b10efe1df80208a5f059c29745a782d214ba2d2c0490295168e025814a820b007408245498a920fb21d8c3b107d9168604781b887d712141f5459f818a0532215c42b03d5167616480608b370264030459984ca0dc22cbc30506d9165600c80668b2700f411b45278a4e0d922c8c0cd05cd163e00c836900c612242c6c45907ad14a629483d28b1704c429d4589819a0be4070451d8a3a04fa2c3c03d0289110624f84408b0b0f0c236840e8b0702bc09f451786760bcc28b4581892e10ee242843a84eb09d42bd457f86ba0e122bec289047d03be0778176885310a40f543fd85760e6a023c04707f915ee051807085530aa407fc18b071903f6023807081eb03f407f831301e915e6185836c8aef066c1c645758552065c1c643fd855208f21c4c32707110eb61d683fc8a930ec424343ad875a15221d7c3af036515ce1be83848ae30d6c1c2456f875a12041b24539825e14e40a1456d825e050a2b5c0a704ee01d22b4c3b108010ebe20b83af09060d922b3c2d1075e11520cac33303290cb6196838a832b06541c54565824a02fc0ab80e48ac7058c09280e4831b06340a445618a4212022afc33307210dd613c83748abb06441c6455b804207ac1df848f0851156620e81b28aaf0a8411e455586020db22a9c2a907191546193838a8a9f0ab41cd454d86020dba299c5330365115e22c84568a97124c24a84528a9310540d94547818a0522230c48508c110361da840c893b127c24e4405876a10122a2c3fd092a0f4223cc361070a11e424f84908a870ecc201454188f20d8229fc02100360ef424683b68a7b012c0a643c7830605321d5c02107560f1a29dc0b5027d14e62028367076a122a29bc031029510f61ff849687670ecc21e452d861a14b229ac131028114ce20a8531892a124a297c27106e114b60af836e8a57127c22e4407893e101a294c485082d0e9600180210742123c1df43a380060e941d1452789020eb41fe81408a4b04bc09f4523825e050220ec3b50839148624a84388a3f000c0f583a308fa10aa1ffc3af07fd0ea600183ab07511476240851b892a0ff228cc02102460ef424683f88a2f0334172451580a6091a289c29d055607ba288c1c50471) (ReplayFast.packedGroup 6 0xa541c285ad07660f12056c37907060c4418980ad08ce0baa08dc0bd03520a441b983d108a601842ca85f505a2014c15b81e9042d037605e811d03661054298813906360d842ad40d78c5612e201ac015006a022c030858d09120d9201ac015006a0d941b98480817b108c29485dc806b00d40688363002a06a40d7805902e60d9424583b500c2014c2a38230806b00541d78365091612041da853100ce04e4012851906c2044200ac1a7002a06a405e803107ea129401d80350306035c248849b0932101c20e8457036608241df844b023607a406485bd02aa037402982b70c05046e1da83bd0862082422583bf02ea0da422b84070076046c2de81f505a217cc10b801900ca014c15b837b044907d61df803b0b7a00d406480dd806203740aa411b8412112c220803105220a3c15a83e681af00540d480bd00620fd4252803b006a060c06b8295019215fc1c381f903ea08cc204845302aa0b4406e40d78272005405e803107ea12940c180d7070a0de42ad40d7852204e401881a90412112c15a811b01ae06cc209844107cf120c1f340d78272082422582b507ce120c22483b5081a019406b85f102a9046e01880dd80a60f9a00ac0bd00620fd425285dd082e0fac08d8015030616040a9842101b90fd60c18625097102f60d380bc87cf167c118c4d909a60ff426840bd817a0d8c0188183035e01641d7823101a2189a118c365090214c409c851904620d8614a85ee84630d942408531022102f605e84a502360eba05ec3af06ca00942458481076a14c403280bd02730dec23c40bd827214c409e823104660e1c0fc80bc846304e409e8295017904e62988379070a08c40a88360817b00ec01a8175085e0fd41d480f302a604e421783a907ce034405e80ac8bab04c42ea461f8c3e0e8a2ddc5bb046d18ee0c184aa8c7300c4291432f8336053218ec323063a10ba10ec30d06d9082e10e832f041518de0d7861c847708ec311c2a7053607ba2dbc0b90c450a7e14685b683fb0a7c0fe42ab833a0aaa31ac29d08d9011602284a8806f00dc09ac135028118ce06180ea8c6304bc23440ff854a03fa2c2c0910b0918be00c80e28c5b0be40e643b98a620c6c1dc4479851e0e12112c22508f105ee06184a4817f129405f84a68207040c0bd45478302151a200c03b080118ae0a484a68c53144c255462782e6052a312c15f029514462d88064845b04cc116448f8a6210cc1dc44018022019a1dcc51b0a220504147848e844f146c20040b1801200f400a80190162089a1cfc39f0772006a20fc1a7083e17b230ec61d097917e606685f88c4702cc1cf83bf0136188608b83ae8c3304bc30c402b80560b4230bc18b0c2d187e09980b3027d0f6617c83d88c3b06a425646198062149a239c03708e5185e03d8616805300a430c461b82320eba289c18b071b144c1c6461980560b3a016c22b005a091a30bc29d0105157e289855e8c2b044c0d941898312157a121c2b10485184e1608250872f16ac0f74201839200741008086857b0af41cb43378b9e0d3217ec11d05f90aae19b82aa8c2301ec0f741fd83fa0b620e3c1c7066a0b6a307c29d03dd181e22b86068c1b022c032460b8232132a304c19f0955181e2a7855888b7116c09184ca8ae302e42b8459b807a166a1d6c119075a11a2302c25706d911c618084708c070b340f982ce88b7026c22d460184ca09322ffc0310a6916960ac85a4842b084410a82d08bcb06140a543c780960f1a073c3030186039a20fc41f021a045c1df45458a8a01822d5c5e50715144628d85310afe050211dc26d0a2107f60fe823a89df0c0c07444018a4216aa0bcc07b02f10ec602284ee816f02dc05883a2867b1004173412182be152a017c035005d04460908110843f04bc1d8410f821e0cf209dc30b043d00be09d802e8bfb012c25845fb808a128a2fcc2f3023a037a2f8c015002217c21c7c0cd071d111619085f8871f0be422243498756113c15a420f8692083a155c2ab071d178e178833b0bc517e629883868bef110429582e30ba20922119c5210a6208ca277c18302950d1e0c28178862f13bc08c84ce841f083c1a38316802700e400980668bc7072c15885e28a93094425940d581aa05521b3c0df0a920d9a073c12b02ae039a03fc07f010516c60138023059d15c6059856687f302ac09f431f84ae08f2091c1a5034e0eac1de83f9063e0a341498111085e048c219c379063a0e0a18fc3bd07f20e141c3837906f60c7c2ad832302450dce2988521052215c42d8431f863e10ca065c16506e5032606580c90749035606a8062888b014c0e583df048e0d7c15cc15505720b9a1efc3df088917d604c85f385220b322f8c5bd077d087e139821f03cd155e12b824e82d709a41b8816b0096155a2f5c28d070d16de1bd85b70bd60e122f7c31f070d07ee1c2838303f60a3421545ed8366069c0d2809b0ab50f7e1ef82e68bd714c422145e985660abc2ad45e78396091a2d4c145027e00e4099457984da15e22b3c3bf074e0e7c09980330281152e183836e8a870a4421dc03d0a86126c24b8405087616a22a1c03d0afe0e14234835b0a850cf6179833d069d0c6e18d854a82230444219855b0a970de41c1438184460a442b342cb8702152c1654315862a15022acc211059d116e09081b28487088c12142158ab2)) (q (ReplayFast.packedGroup 6 0x137c27b812f07fa0d94293848b090200e42028531016610cc0d285850c36022a06bc01501ae118a045c01509ea0d9424583b508fe014c1c983af00c2019408b810d034e001c1d5808b08de0cfc0e582f508b9036e04c83af06ca045c2408531024503060ce855e80cf12940338608810301f404040678226044408d84b900ce06bc02c811904d2036c0c380c1060e071c0f780a9053601ec04140db81b612d208cc16b0971036e04c803101b612ca089c4b90aae046a088c6090972019c0a484a8817715a42ac40b3826602ea033c067016503ee2198383070e0d74149842b01770504019861e816702cc26b80fb09720444264812f097e00542678099060e155c26880530226112424d811909aa116c2098415080e146c0aa85230a4a00e401980ab017504662bc839b099a0ab40af40b381f612e408880b30975044e20e84050366149408581d88167054408980b30981044e18386050342014c0d1811303060614209841508320c8408c84410a620f841c1835b048a0ab416383368347014c0d381a5013215e41cd82ad039a10cc0ea81a30996160420a841b0a36115c2d88152834706940d380530132042c08b81a30a3614940ecc0af01d1068e22183d108a609240308065059e00e40d141d589ba072c14f82490892110420e84510c06107a0e6c0990922126c24c8441083a0ed422b82490996018403282cf022e001c0d1c1d50a7d068605984e0830b044c0c184450829060e05984e48227182c265811309c9054600a84df0167044c0594111802a044209dc17b078d04460cf84ab0222060c261817b0a7902ce04c84cb082a146c29885250a4610cc05980b900660e8c1d481fb06f60c7428f82930a65044e0d381a5022e048c21e815281f700540d7805901f612e40a88609002a044c267813b09a505ae183836c82270054088811309c6025404881a502a60fec2208307002a13dc1cd836d055a095c13684fd09e6014c0afc1cb0491054e2b885248227005409d84b081f7182400a81af00b212e407d811302a3130c0b584c48227005408881130276141427184d3064204bc08c853303660a2420984150832101c28d853107c21494291831b070602cc05c803100660dec18f851f09fa07cc0298351069a0b740aa413b860e177a089c015035e133c27d84f709be0c5c19081b30a66105420c851b0a620f84291852506360e0c019803901660dec242851f09e207cc17883508223060c0af85a3096103ee25c801501f6130c26384c504d2155207dc01501f6044c26784d50222134a089c015022604bc183813b09ee140c2bc836d09e6095c27e8053034a069c1cd82ad03960f5c12480330072112420e84050366187c08b83a68277177c08dc0150961036e06d85228227137c27184e5022309a410e40fb8306057c29685a309f103ce004801a815b0a8c14c81ee806b15a42f94015806a06a400a850f071a062c0d480350159022e01281130a7d00d601a8067833e18a201ac03500ce18c422c83fa80cf00d431883ff082e100c22b83b30b1a0fec295812f034e06940cf81a9002a00f404580990b360a2c20581b302a600941de83ab0862113c15b82cf0c0603cc28483ad023a019a079c39906720d1410b81d503b20ba2078c34f0ba20b3a01ac03501e2067c28984da81e30e6c3048347030a0a1c1cb40d9812a163a045c4ff07fa1412033c02107e6082422583a70776019c145808b056e03c42ac80010035022e104844b0516019c15b82cf0ab214fc005823706b6083a01ac4bb002b06a400a80d909ce150c01e850701160df40d081a3074204c41ff80f3006a143428584710a02088c2ea408b81f600540d480d909ce00f4111808b0a860694097863100a616d41fd8403051e11042c6848300c20ad404a842c81f703640d485010352036400a84e709da03ec28681a901b2005427385430a0e06940d3863107fe00d4238850a81f706a42a18507007a16e41b28289052a122c24084050a42161c2dd800f037e0ee4247850b09b2082c0c3817903dd03ce01e8526811b0d041cc408b811a022a077c0890469036600a80d90952150c25a408b8112022c1ac4035882e125c01a40db80a6151206cc3fd002a0e6c15684a9096600f424185e10a4502b60cf84ec806b04e418d83610ab604442ed40158c1206a425e8035002a026404a8091035206941b2847f090211042988139015a026406c40bd87fa12ca028c295017900d60d484bd002a026425a81a9002a026402880db097200d41cc8341027603761c784ae81b712f406cc4b307fa12d206bc18301ee05da05ec323070d00560288014815b0d242414051830605dc07d80f6806b035c2524015834a069c00a803501ae129405e8183015a126c24b841d076a06cc03080670802054c0a880d900a203bc1e040ad806a00540d480d7094a037405e820908960ef4218811b0756109409c82b501e606cc2098415082e1104295852107a6120c0308067080216540a9815100a207340fa80ad01b60b9a079c209089604e415a83ab084a035c25280f300c20f3c1e884410a56148424181f5019a07a2079c1390756109406b84a502ea054c029815101e60f3c1e8852b0a4207a40fac55b052a17620f4c37907060c44175862d05c903ce02981390756109401083f300ce10042ca80d9039a014405680f30ab6) (ReplayFast.packedGroup 6 0x26251800100b6175a002c3ab084a13a2000c4a306ca122c202847f080e011c1b1815500020a0c00284a90012017c2914009896a128c1b2847f080e122c1da815500020d8c0848047050600142548093012e1014031803900660fe41d24005896a0264256818f000a03342524005845e17f42d94001896a128c04b809302120264256808f000e12cc1b284810a42122c1fb83b5080a11fc0238363039e095425880270976065c01f84ab009a12a41a38079005e000403180310076179406481570949000601083f3077a0edc000801101910006252801b0aca055c0008009000a129c0da810b01e901361de83b704120f7404e80630ada02c4079403f832e05d40d584bd07320e6c0dd81b900fa00fc0268171024a01fa01fc19702ae0e2c2af83530259009e1b284810a6202e404980970212026419283c2800f0d942458405008e0d8c120827d045e001c01885fd02d5001e25a84a306ca11fc2038441093a122c1da8363008e0904140807104fa014c0038245004e019404c84ad0aea12ec16480970566014c1b284810a6211fc203857f01560552013c4a306ca11fc203805306c6011c120828104fa12d4220849d00e212f40038515007e091415982ad039e122422b852b038a022408480cd094a062429f8097004e15f41684089897a173c172403f85da0bdc17782df094a12dc0e281550b9a04bc25480e7011600a42564007896a0d9423f84070882127424583b500e2073c029848908ae0d7c115815501120acc003809700ca009c1688289007d001e084836509160ed41de83b70156018403280070192006a055c1090412103c1b284810a62026416484ad035a15d42b984ba81130d9423f840706be014c0aa8109045612d4220848b076a073c244845704920b7c06680cf094a02ac04483a50312018c032803901dd06261b2848b076a001c00480610a7203be04c84a9095a063c2d9408981de0224003839e8157025c288407180a602aa023c04700e20d942408521030a057c01885c50bf905ae29184a8808f011c0afc24f0965043615f839a81570ac4086824506be0d6c0aa82e10729011e023816b0961011e02384a3015612d2082c39b097902ae1b2847f0882120c158844d097901c625a804709460d9412784b300e200c4144823d096200f414884a90aee12ea038c28909160ed4202847f0882101c029814300e2018c03084b100460b24122835f04560554084823d0bfa12a42b6800901560e92038c48300a61672023c15f09520d942458405008e18e403840f9815e129405a84a7031218d419980f9020a07ba023c0470962057c25483650912115c245841d08fe14ac09784b506c6023c0cc807303420b3416882ad041a093405084b3095a05b41118561055e06fc0f881e1095e0bec0eb81d1096e0c0c2e684a705c60c5420f41a1811e011c25884b505120a4425d80a1095a0e2423684b70c36129a0ccc15f030b1864254415f82be05640c1c0a100e9057e09e815f008a01c20afc4ad06ca122c20e813d011e0114039815d094a057c09e80450331011e023804902d7188c11e415f8c2a129a023c4a9025e149c1b2803100e2023c039848908ae120429884b506c60284256816d075e0344023823d09760a24015812281170bb4193808b05b5051619984a680a300dc028413186fa04c205cc2910ae500fe0e2823e801f00fc2dd800f0289014630f8050816702cc05c41538642111a0a8c42901b10526152855c8287122c1da80ee82830c141b741318916101429a8131090214c41c285d308fd044e17a81cb022504ee06683d8826b00cc09a40518866014409c842a80fb0a1c03e40d580a600f40978437087e101c2208405076a05542df814300c60184077810901aa002401181cb0a7d047e0cb855080af09941274055819a0bcc0e5805700aa0ba405b8467074e0fc400bc017023e038a099c1cb0571037e06682f305d2119c20683f102aa037c02b83688237086c1aa411985f218ba08bc1cb05f20334097833d027d044e02985f682230c0419540d381a60552086c2b1049103660c7804b010d035e12b8238817f14ac28b40b9886607ea04ac51d06c90246133823c81170bdc0bd4077809209ac03b408981121832014c0290975010e04a86208053010c045802900ce0d9424581a5080a069c04880950132054c271409186ca120429883af022e048c05f84e281170244045402989a6019c1b2848908ae1204298848b083a132c091854f005102460cf813b0955010e25d806707fa010c04884c909a204bc029852706ca00e423f848b080e10141da81550a4a06940d380ab0ace025406c80d6816702cc05c85a881230b141c9810d01220254088805306ca11fc24084410a62069406d411189c20d942458405034a054a086c2c5072604440298365075e11fc2408117021a110429881a701b5044627080bf86ca0ebc2458117021a10140d381528087022c1fe8043086a02fc1e340d780ca0ebc01281a5034e1462021c19f00ce010c048809509260b141c9836508fe11040d280d709d6014c06dc2090756112c06d838507060c7411482850489036e1ad837b056a0912021c067027a005406b84eb00a60ebc1b28117021a11fc2458441076a018403281a7000e0e9c29f83cd008608ac2f340d781860f1a045c067002a13ec26780d701b6))) (q (q (ReplayFast.packedGroup 6 0x55c251847d0949006e000836509160ed423f800f0966002c258808f014e128c029811300c212bc01880908027002c2588001097a06ac008c4ab02fa05dc15080a5078e036408080f6801f002c258800104a6093a005c001001612cc00780150946097c12682bb0c6d003e00084ad014a063c0078031029605340ab80af094a033417b849506cd003e000800b0966003c1fe84bc801f12b40d58001095603fc25d83650002063c052800b096611fc00784af0372055c25280bf096e170c12d400f8002063c052800b0966003c25181cf06ca122c1f881bb0372042c0ab84a50b8200642358410801f097c053815900e9002e005800f031e12b2007c0330017002c25680150946000400785fb014601bc0ae85c1001612b400a84a30bf60004051806f02ba12941b2800f095e11fc29581cb0b21003e00a84a30bf609d2005c241045e04f4000836306ca11fc243844107c2029400984a309060ab4005800f029212ec16a82d704fe077c0e7844109060ab4257849f096e088c00884bd05aa0b5c10681dd0036173c1a5401b86320c8424684a6802312dc1bb833b0a560b940a78540801f02b4000400b827a004c251800b006216cc17b84a480170d9423f84410446014c12380010902148424583b5035e0b140a1823703ee018403181d30046002c04f81c107b5000e03481b88003000c25880010036004c25a801109760a441b284810a4211cc298848b080a04bc00783e5087204e41c3813f00a20de40fc80af094e10ac2b180b70949006e25a80030962004425d8291095a0d942458481091210742988457034a069c00d83e502720e1c1bc81f90bda156c0d8802a803712d400184b106ca0a4421c401180020d942458405002200c429180448023004425a84ad06ca122c202800309620004023801b00da0084253819f034a069c25585e5095204bc01b85b7027d00860ce84ad033e12ac15581ef053a01ec1c881030109006e1b1800100de006c010832f02d90086000806f096a12b41b2848b080a000c258815d095204bc06084a7006e04fc0d381a50b6d006e000806f06c60d9424583f1080a02bc00d815d0a4a12a200dc4ad094a05b40cd801b0b56007c30780868037066c057832d0bf212da008c001002604f400884b30036058c0108195018d0086000804704c6000c009801b02c612942e0806b032e02841b1811f096e007425380b5022a03341b3401d84020ccc187401b8002004c1b2848b080a028431c806e80270284254804502b201ba008c19506ca1204290848b080a000c0238363048209ec0cb84b100020044018806b0b8a15b414480af01f20c240754011894e0d942458405032e0004050806f02c612942c584ab0c2e0e5a003c623000b021c041801d0c21000e003800309520d9423f852b025e011c0008259096609bc25785270062028403781630009001e00184a906ca122c202847f088204bc023800104b212cc13784af096a12b40d380070a4e04fc0cf81a50956061c25380110b6d001e000836508fe14ac0238259096609bc2578005096a000c254836508fe1104023800104b212cc25681a709120f8c240853109161014097826f095e08bc02c85530976149c09f80af001a069400383af01360efc1e580410023072c016400781a2042c09180e90426009417681cb03b5000e00080490006001c0ae80c3028d001e1b2847f0a5600040238259096609bc257800582761292001c003006612b2001c18f0b4a000600081370956001c25984a306ca122c2028047096a000c12a84b1002205dc0bc835d03de03dc15583e50975000e0008137095604bc25484a306ca122c1f8804706c612bc1418005078d000625183650916101400184b1000211a42544001896a0d9400184b10002001c259848908ae004c01a84ba802712d42518365000612c400a84ad0002001c244845700260a242ae4013859a0ab42a44011802a12b40c786310951000e00080070966128c1b2848908ae1204298848b076a101402384b504aa12bc01084a90026009c001813f007212ec008802f06fe02cc2538193030e006a01cc1970316006e30484ac8007001c259804704aa12bc00083650912115c25a8003003602ec19384b68037001c25983650912115c25a801b0721000e01380010946001c259804704aa12bc1b2848b076a00842548013045e122422b84810a62101423f84b5097604d404a802f00220a4c146837f0166000c18d822d085500461b2848908ae0042001c3650916101409a822f08fe14ac149828d06fe07ac188854105ea0f2417280cf000500be09a85eb07060e1c05d80fb06f20a4c25b84a7085602dc252812709dd009e1b2848b004212a420285828043000401084ad004e00bc019c19f0c7500be054800709660d942448457096a006c0258087047e0814062801e804f0084256819f078e12aa010c18f0a7a128c1b280070966011c12a84af09160fc4002c005015e00240bd401b851200462b482cc80130064070400585fe05ea000c4a3008e12d41b1808f013212b400484a9031e0004141804b000a004414d80d90b3e007a008c363011e128c25a8099095a011c14181ef000b012c15381508003002425484a30002017425a8099095a024c04b800706ca122c1f8847f0a56073c00884a505ee03340718107000900460ab83090c65) (ReplayFast.packedGroup 6 0x12b400384b50002002c0ad847b0951002e00584af02820002003c001000e09741398277096612bc251800b0002001c13b84a304d209cc257825d0966003c2a540078002001c068800d095a009c00e85a70945003600680078002001c2b584a3094a004c00d84ae80270004003856b09460d5c11d83050b5e12cc25881e502b6088c0df84a901aa164a003c001094a001c2cb84ae800f12b40d484bd07fa12cc0008007096e0e3c1b884a302c212a409780cd035212f41fe84b303960be415c8009825e072c0d484bd033e06941cc833900aa037a003c5550003000425c4005801212bc00280010972001c13b826904ba128c259800f0026152c2524013800a000425c827709460974259800901b9003e2588015095a000425c816500170e3c2524007800a001c0ff8207001612b416c8013001e12c2009c0070406081c11c400f800a005405184a28017001400584a5001b007c010400b83da001400381ff040e000425c856b09460b4c00484af001e093c1614009800a001c0ff8203000212e413981e0800b001c0ff8203000212e400284af060a078a002c00b096a001c1018207000212e400684b101ae12cc00284b7002612b4013811d00320be400440138016000425c800d0962001c103820301ae12cc008c38f00461292002c00d0962002c02c800500250036003802b096a08440058007000212e419883350976129c148843b0952048425282f9022a054c23b80cd07e20462005c4b503da128c01284a5002212bc005802d096e0234006402d8652001a015c329096d004600381ff0406000425c827903c1002e00084ad035212f425184b90016004401581610bf601ca015c4ad035212f417c800b096e001c18c8211023a0d4423b8405095204bc29d8335094d0096000802b0971001e00084b9000e129401284ad004e128c015c3070053000425c816906dd009e00081a900ce12f2011c001004612e2012c0010972001c01184a4803f000425c8269003d008e0b2854a8043000425c801d095a007e18380ca803b12c400084b9002a128c0b480a300e9002602981a9097a084404c806507aa0f4c1f0845501e1001e0038009095a0d040d483990979004600081ed0972099413b8341057e12b40d4839d0979002600480070119003e1fe80108013001c25b81ed0012000425c800f0946003418284ae801f000425c8305095e0e3c259800f00370e3c0af4009800e12dc0f68009095e0034251838f0966093c00084b9071e12cc007c25d0c25003625e8001097215ac25a82c10bc618042594009800e033425e84b706760bcc00084b90386078c0f2821904c209e417284b50966128c233846508c2103421384a100e1001e00382ed000a129417c800f095d0016002800d0c39001e00084b9000e0024258801f095e000425e81a9095a12e429784bd035212b4002801380261292004c0010972001c25e81a9095a0d0c00f84af003612a400e8031007a128c0b38008803b001425280cd000212e400e804e8037000425c80070035007e185811a803712f40d484ad02b61532004c001097a06a42568005094a033425c856b00e612d413284b303960f7c1214007800212e4005800702ce1532003c0070016006c257800d094a000425c80cd09460e3c2598557096215340ad84a9025e00f400e8221015e171c004401d825e042c09484a7016a0fb200dc00109720c2c007c21b0386078a005c001097212b400784af0af2086c00584b104f20054251400f895a000425c800d094a001c0f68555001e000425c82650219004e00084b90946155c008c38f0965003e251838f002a12cc2ab84b0801b000425c80d1000a12b403384a302d21532002c001000a12e2003c0010972001c2aa400b800212e418581e6800f0ff42598001097209a413b82730962128c2578015095a0e3c252800582ca04ac18680ec8003000400584a9025e0d942458481080a14c40078007015a149c09f81a90062003425e8013000a03fc09784a70a76129425d802900a2128c00884b0800b061c0024013801612a41b28007000211fc203848b080a06a425e812f027e02bc0d78363011e028c1d784a302de042c05e80e500a6034c2524007895a003c00584a906ca1204298848b080a04bc00083630a4e04fc01880af014a05fc00384b10c6200dc25185c900de058c252853b016e129c2e584b1096e007425d813906360d842154007801e12b400380f70add001e00584a9000204bc2938031095a003c0bf80a5000d0046135857a801f182425680110002029400784b10956002c25483650916101431884a300de058c252858b0262129c0ca84ba8023002c0c2400f8956002c25483650916101400885ff001d00461b2847f000209ac1338253094612bc25981ab022612f2007c00109560a840cf81ab095a12f405282d503fa0a5c03e80810106064c00f400b801612c4000800f094609ac024857a801f00441b284810a6211fc220800f0966002c2588001058a014c0cf84ab055212ec0098181034e129c0d280430352036a009c3630016004402c81af096214f42d180c302e500462568013055a00440d581048023000400584b1002212b2009c18f001e12cc000800b09620084251805306ca11fc220824506be004c150801a8043029c0ac807680370d9423f8407001e12cc00d81b902b2)) (q (ReplayFast.packedGroup 4 0x584254812f02ce12b42528005039e072400684b3001212dc0e5800f0a3614ec2538111015e045a007c0cd05f2117c1734009825e0be406680090265003602b80008007002c2518001001e12bc001800d0b3212ca006c4ad001a12a425683b10c110036252812f00020be406681330a9a002425b40038016128c006818300060284037400f80020c141ba400d801e002c00684a2801f04bc09b84a902fa12aa006c0a1000e12d4258800100de01d4018826509660034254817d032212ac25d837d07010036258800100ea0994259822300de00c400384b50b6a0a440cb84ba801712c42528001002a12b400584b3001a0d5c25780cd05f2003c254821f016a129c0c9803d0032005425681b70216038c1f7858d0b421652007c4a5001612cc000800d06ae12bc00c82f9019a153425b84b1002a12b40c684a7025a045407183ef0b1a063c0de808f0a6e1652006c00109620054256815b0952002c25984a5001a0dac127400d896600041ab84af003200140e484b1007a003c00684ba801f00041ab84af0962001c25a8291002602bc05a800f094d004e2c4822707d1003e2588007096a0a44002800106ae072425782db02220c641a084b703de094410882bd055a0b2c1bb84bc801b12cc0008357095e087c05780b5028a0b6a005c4b1002a) (ReplayFast.packedGroup 3 0x300020c1c0018023000603442568029004e128a001c0010006001411d84ae800b001425b8003001612cc2528001071e128c1388554800b000c00584b30002001425d8009095a14bc00884a2800b001425685750005001600384b5000612940d48005097a0e6419c82fd0c0e11d2005c5570001002600384b50422129417c8003023a00140d9841708320fac1f082fd06a20c44066810f002e00140d9841b08ae001c25a8001042a0a4c2ac82ad049617a42594005800e12d4000808f0132128c13880fc8007000400584a3000612bc13c85968007002c25180010006))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1184660 : (runProg 5 (evenMask 217) (s1184660,get4 s1184660 0) p1184660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h30 h31 h44 h50 h58 h64 h66 h73 h113 h114 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u115 := (R u121 (R u114 (R u113 Z2516 113) 114) 121)
  have u117 := (R u121 (R u114 (R u113 Z2519 113) 114) 121)
  have u81 := (R u121 (R u114 (R u113 Z2523 113) 114) 121)
  have u67 := (R (R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81) u97 97)
  have u3 := (R u67 Z88 67)
  have u68 := (R u71 (R u67 (R u65 Z115 65) 67) 71)
  have u75 := (R u71 (R u67 (R u65 Z125 65) 67) 71)
  have u83 := (R u71 (R u67 (R u65 Z126 65) 67) 71)
  have u99 := (R u71 (R u67 (R u65 Z127 65) 67) 71)
  have u72 := (R u71 (R u67 Z319 67) 71)
  have u79 := (R u71 (R u67 Z327 67) 71)
  have u87 := (R u71 (R u67 Z328 67) 71)
  have u91 := (R (R (R (R (R Z1393 u75 75) u83 83) u89 89) u95 95) u123 123)
  have u78 := (R u67 (R Z3898 u14 14) 67)
  have u27 := (R (R u67 Z3906 67) u91 91)
  have u33 := (R u67 Z3913 67)
  have u39 := (R u67 Z3919 67)
  have u103 := (R u67 Z3920 67)
  have u51 := (R (R u67 Z3930 67) u115 115)
  have u59 := (R u57 (R u51 (R u27 Z3014 27) 51) 57)
  have good : Claims4 f s1184660 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u101 Z1936 101),Z3568,(R u1 Z6 1)⟩,⟨(R u78 Z700 78),Z2274,Z3859,(R u78 Z700 78)⟩,⟨Z1108,(R u114 Z2684 114),Z4146,Z1108⟩,⟨Z1531,(R (R Z3179 u58 58) u64 64),Z1531,Z1531⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z2059 u72 72) u103 103),Z3632,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u78 Z796 78),(R u78 Z2368 78),Z3883,(R u78 Z796 78)⟩,⟨Z1202,Z2768,Z1202,Z1202⟩,⟨(R u31 Z1555 31),Z3319,(R u31 Z1555 31),(R u31 Z1555 31)⟩⟩,⟨⟨(R Z462 u14 14),Z2170,Z3716,(R Z462 u14 14)⟩,⟨(R u114 Z903 114),(R (R Z2432 u79 79) u103 103),Z3981,(R u114 Z903 114)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R (R Z2855 u87 87) u103 103) u115 115) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z1735 u33 33) u50 50),Z3385,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z2257,Z3787,(R (R Z569 u28 28) u44 44)⟩,⟨(R Z994 u28 28),(R u51 Z2613 51),Z4026,(R Z994 u28 28)⟩,⟨Z1436,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),Z1436,Z1436⟩,⟨(R (R Z1866 u68 68) u99 99),Z3485,(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u101 Z1940 101),Z3574,(R u1 Z38 1)⟩,⟨(R u31 (R u7 Z713 7) 31),Z2329,Z3863,(R u31 (R u7 Z713 7) 31)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R u114 Z2689 114),Z4163,(R u31 (R u7 Z1146 7) 31)⟩,⟨Z1535,(R (R (R Z3205 u122 122) u125 125) u128 128),Z1535,Z1535⟩⟩,⟨⟨(R u7 Z342 7),(R u57 Z2076 57),Z3663,(R u7 Z342 7)⟩,⟨(R (R Z809 u72 72) u79 79),(R u78 Z2374 78),(R u67 Z3904 67),(R (R Z809 u72 72) u79 79)⟩,⟨Z1223,(R u114 Z2791 114),Z1223,Z1223⟩,⟨(R u31 (R u27 Z1560 27) 31),Z3327,(R u31 (R u27 Z1560 27) 31),(R u31 (R u27 Z1560 27) 31)⟩⟩,⟨⟨Z482,(R (R Z2195 u44 44) u59 59),Z3724,Z482⟩,⟨(R u27 Z919 27),Z2439,Z3999,(R u27 Z919 27)⟩,⟨(R (R Z1336 u89 89) u122 122),Z2875,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨(R (R Z1760 u66 66) u97 97),Z3401,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩⟩,⟨⟨Z585,Z2261,Z3801,Z585⟩,⟨(R (R Z1019 u68 68) u83 83),(R (R u51 Z2619 51) u59 59),Z4056,(R (R Z1019 u68 68) u83 83)⟩,⟨Z1440,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z1440,Z1440⟩,⟨(R u37 Z1875 37),Z3509,(R u37 Z1875 37),(R u37 Z1875 37)⟩⟩⟩,⟨⟨⟨Z155,Z2028,Z3613,Z155⟩,⟨Z764,Z2341,Z3873,Z764⟩,⟨Z1191,(R u37 Z2703 37),Z1191,Z1191⟩,⟨Z1539,(R (R Z3209 u122 122) u125 125),Z1539,Z1539⟩⟩,⟨⟨Z440,Z2124,Z3689,Z440⟩,⟨Z866,Z2388,(R u67 Z3922 67),Z866⟩,⟨(R u57 Z1242 57),(R u114 Z2796 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u31 Z1614 31),Z3335,(R u31 Z1614 31),(R u31 Z1614 31)⟩⟩,⟨⟨(R u27 Z499 27),(R (R (R (R Z2222 u75 75) u99 99) u105 105) u123 123),Z3758,(R u27 Z499 27)⟩,⟨Z970,(R (R Z2461 u44 44) u64 64),Z4009,Z970⟩,⟨(R u31 (R u27 Z1353 27) 31),(R Z2885 u64 64),(R u31 (R u27 Z1353 27) 31),(R u31 (R u27 Z1353 27) 31)⟩,⟨Z1819,Z3433,Z1819,Z1819⟩⟩,⟨⟨(R (R Z594 u68 68) u75 75),Z2265,Z3829,(R (R Z594 u68 68) u75 75)⟩,⟨(R Z1044 u5 5),(R u51 Z2653 51),Z4105,(R Z1044 u5 5)⟩,⟨(R Z1444 u91 91),(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u37 Z1906 37),Z3515,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩⟩,⟨⟨⟨Z161,Z2048,Z3617,Z161⟩,⟨Z777,(R u78 Z2359 78),Z3878,Z777⟩,⟨Z1197,Z2753,Z1197,Z1197⟩,⟨(R u78 Z1543 78),(R (R (R (R Z3259 u95 95) u123 123) u125 125) u128 128),(R u78 Z1543 78),(R u78 Z1543 78)⟩⟩,⟨⟨Z454,(R (R Z2164 u105 105) u122 122),Z3708,Z454⟩,⟨Z881,Z2411,(R u67 Z3934 67),Z881⟩,⟨(R u57 (R u27 Z1250 27) 57),Z2806,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R (R Z1655 u95 95) u128 128),Z3352,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨Z546,Z2253,Z3763,Z546⟩,⟨Z982,(R Z2487 u128 128),Z4016,Z982⟩,⟨Z1432,(R Z2911 u128 128),Z1432,Z1432⟩,⟨Z1837,Z3439,Z1837,Z1837⟩⟩,⟨⟨Z599,Z2269,Z3833,Z599⟩,⟨(R (R (R (R Z1075 u69 69) u81 81) u87 87) u117 117),(R u51 Z2657 51),Z4136,(R (R (R (R Z1075 u69 69) u81 81) u87 87) u117 117)⟩,⟨(R (R (R Z1496 u89 89) u95 95) u125 125),(R u57 Z3110 57),(R (R (R Z1496 u89 89) u95 95) u125 125),(R (R (R Z1496 u89 89) u95 95) u125 125)⟩,⟨(R u37 Z1911 37),Z3545,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u101 Z1937 101),Z3569,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u78 Z701 78),Z2275,Z3860,(R u78 Z701 78)⟩,⟨Z1112,(R u114 Z2686 114),Z4149,Z1112⟩,⟨(R u78 Z1532 78),(R (R (R Z3180 u30 30) u58 58) u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩⟩,⟨⟨(R u7 Z339 7),(R u57 Z2067 57),Z3635,(R u7 Z339 7)⟩,⟨(R u78 Z797 78),(R u78 Z2370 78),(R u67 Z3896 67),(R u78 Z797 78)⟩,⟨Z1205,Z2773,Z1205,Z1205⟩,⟨(R u31 Z1556 31),Z3321,(R u31 Z1556 31),(R u31 Z1556 31)⟩⟩,⟨⟨(R Z465 u14 14),(R (R Z2191 u44 44) u59 59),Z3718,(R Z465 u14 14)⟩,⟨(R u114 Z905 114),(R (R Z2434 u79 79) u103 103),Z3990,(R u114 Z905 114)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R (R Z2858 u87 87) u103 103) u115 115) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u114 Z1750 114),Z3386,(R u114 Z1750 114),(R u114 Z1750 114)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z2258,Z3789,(R (R Z570 u28 28) u44 44)⟩,⟨(R Z995 u28 28),(R (R u51 (R Z2615 u49 49) 51) u59 59),Z4027,(R Z995 u28 28)⟩,⟨Z1437,Z3052,Z1437,Z1437⟩,⟨(R (R Z1867 u68 68) u99 99),Z3486,(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1957,Z3577,(R u1 Z39 1)⟩,⟨(R u31 (R u7 Z722 7) 31),Z2330,Z3864,(R u31 (R u7 Z722 7) 31)⟩,⟨Z1182,Z2690,Z4164,Z1182⟩,⟨(R u78 Z1536 78),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u78 Z1536 78),(R u78 Z1536 78)⟩⟩,⟨⟨(R u7 Z344 7),(R u57 Z2080 57),Z3665,(R u7 Z344 7)⟩,⟨(R u1 Z814 1),(R u78 Z2375 78),(R u67 Z3908 67),(R u1 Z814 1)⟩,⟨Z1226,(R u114 Z2792 114),Z1226,Z1226⟩,⟨(R u31 (R u27 Z1566 27) 31),Z3328,(R u31 (R u27 Z1566 27) 31),(R u31 (R u27 Z1566 27) 31)⟩⟩,⟨⟨(R u78 Z485 78),(R (R (R Z2217 u99 99) u105 105) u123 123),Z3754,(R u78 Z485 78)⟩,⟨(R u27 Z922 27),(R (R Z2456 u44 44) u64 64),Z4001,(R u27 Z922 27)⟩,⟨(R (R Z1337 u89 89) u122 122),(R Z2880 u64 64),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨(R u51 Z1773 51),Z3413,(R u51 Z1773 51),(R u51 Z1773 51)⟩⟩,⟨⟨Z588,Z2262,Z3816,Z588⟩,⟨(R (R Z1020 u68 68) u83 83),(R (R u51 (R Z2620 u49 49) 51) u59 59),Z4057,(R (R Z1020 u68 68) u83 83)⟩,⟨(R Z1441 u91 91),Z3098,(R Z1441 u91 91),(R Z1441 u91 91)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3510,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩⟩,⟨⟨⟨Z156,Z2029,Z3614,Z156⟩,⟨Z765,Z2343,Z3874,Z765⟩,⟨Z1193,(R u37 Z2710 37),Z1193,Z1193⟩,⟨(R u78 Z1540 78),Z3211,(R u78 Z1540 78),(R u78 Z1540 78)⟩⟩,⟨⟨Z443,(R (R Z2138 u44 44) u58 58),Z3701,Z443⟩,⟨Z869,Z2389,(R u67 Z3924 67),Z869⟩,⟨(R u57 Z1244 57),(R u114 Z2797 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3337,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u27 Z503 27),Z2250,Z3759,(R u27 Z503 27)⟩,⟨Z971,(R Z2482 u128 128),Z4010,Z971⟩,⟨(R u31 (R u27 Z1358 27) 31),Z2889,(R u31 (R u27 Z1358 27) 31),(R u31 (R u27 Z1358 27) 31)⟩,⟨Z1821,Z3434,Z1821,Z1821⟩⟩,⟨⟨(R (R Z596 u68 68) u75 75),Z2266,Z3830,(R (R Z596 u68 68) u75 75)⟩,⟨(R Z1047 u5 5),(R u51 Z2654 51),Z4107,(R Z1047 u5 5)⟩,⟨(R Z1445 u91 91),(R (R Z3103 u123 123) u128 128),(R Z1445 u91 91),(R Z1445 u91 91)⟩,⟨(R u37 Z1907 37),Z3524,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z2049,Z3618,(R Z164 u3 3)⟩,⟨Z778,(R u78 Z2362 78),Z3879,Z778⟩,⟨Z1199,Z2755,Z1199,Z1199⟩,⟨(R u78 Z1545 78),(R (R (R (R Z3260 u95 95) u123 123) u125 125) u128 128),(R u78 Z1545 78),(R u78 Z1545 78)⟩⟩,⟨⟨Z455,(R Z2165 u105 105),Z3710,Z455⟩,⟨(R Z887 u50 50),Z2414,(R u67 Z3936 67),(R Z887 u50 50)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u51 Z2811 51),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R (R Z1656 u95 95) u128 128),Z3353,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨Z547,Z2254,Z3764,Z547⟩,⟨Z986,(R (R u114 Z2593 114) u122 122),Z4018,Z986⟩,⟨Z1433,(R u57 Z2924 57),Z1433,Z1433⟩,⟨(R Z1843 u44 44),Z3471,(R Z1843 u44 44),(R Z1843 u44 44)⟩⟩,⟨⟨(R u78 Z635 78),Z2270,Z3835,(R u78 Z635 78)⟩,⟨Z1076,Z2664,Z4138,Z1076⟩,⟨(R (R Z1497 u95 95) u125 125),(R u57 Z3111 57),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u37 Z1913 37),Z3563,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u101 Z1938 101),Z3570,(R u1 Z36 1)⟩,⟨(R u78 Z703 78),(R u37 Z2278 37),Z3861,(R u78 Z703 78)⟩,⟨Z1127,(R u114 Z2687 114),Z4151,Z1127⟩,⟨Z1533,(R (R (R Z3181 u30 30) u58 58) u64 64),Z1533,Z1533⟩⟩,⟨⟨(R u7 Z340 7),(R u57 Z2070 57),Z3651,(R u7 Z340 7)⟩,⟨(R u78 Z800 78),(R u78 Z2371 78),(R u67 Z3900 67),(R u78 Z800 78)⟩,⟨Z1219,(R Z2776 u50 50),Z1219,Z1219⟩,⟨(R u31 (R u27 Z1558 27) 31),Z3322,(R u31 (R u27 Z1558 27) 31),(R u31 (R u27 Z1558 27) 31)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z2193 u44 44) u59 59),Z3721,(R u78 Z478 78)⟩,⟨(R u114 Z908 114),Z2435,Z3992,(R u114 Z908 114)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z2859,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u114 Z1752 114),Z3388,(R u114 Z1752 114),(R u114 Z1752 114)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z2259,Z3791,(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z1017 u68 68) u83 83),(R (R u51 (R Z2616 u49 49) 51) u59 59),Z4030,(R (R Z1017 u68 68) u83 83)⟩,⟨Z1438,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z1438,Z1438⟩,⟨(R (R Z1868 u68 68) u99 99),Z3488,(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2011,Z3579,(R u1 Z43 1)⟩,⟨(R u31 (R u7 Z725 7) 31),Z2332,Z3866,(R u31 (R u7 Z725 7) 31)⟩,⟨Z1184,Z2691,Z4166,Z1184⟩,⟨Z1537,(R (R (R Z3207 u122 122) u125 125) u128 128),Z1537,Z1537⟩⟩,⟨⟨(R u1 Z389 1),(R Z2086 u33 33),Z3668,(R u1 Z389 1)⟩,⟨(R Z833 u49 49),Z2382,(R u67 Z3910 67),(R Z833 u49 49)⟩,⟨(R (R Z1231 u72 72) u87 87),Z2794,(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨(R u31 Z1577 31),Z3331,(R u31 Z1577 31),(R u31 Z1577 31)⟩⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R (R (R Z2218 u75 75) u99 99) u105 105),Z3756,(R (R Z490 u66 66) u73 73)⟩,⟨(R u51 (R u27 Z926 27) 51),(R (R Z2458 u44 44) u64 64),Z4005,(R u51 (R u27 Z926 27) 51)⟩,⟨(R (R Z1339 u89 89) u122 122),(R Z2883 u64 64),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u39 39),Z3415,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R (R Z1787 u3 3) u33 33) u39 39)⟩⟩,⟨⟨Z591,Z2263,Z3823,Z591⟩,⟨(R (R Z1021 u68 68) u83 83),Z2647,Z4064,(R (R Z1021 u68 68) u83 83)⟩,⟨(R Z1442 u91 91),(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z1442 u91 91),(R Z1442 u91 91)⟩,⟨(R u101 Z1891 101),Z3512,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩⟩,⟨⟨⟨Z158,Z2031,Z3615,Z158⟩,⟨Z775,Z2346,Z3875,Z775⟩,⟨Z1195,(R u37 Z2714 37),Z1195,Z1195⟩,⟨Z1541,(R (R Z3232 u59 59) u64 64),Z1541,Z1541⟩⟩,⟨⟨Z444,(R (R Z2140 u44 44) u58 58),Z3703,Z444⟩,⟨Z875,(R Z2406 u39 39),(R u67 Z3926 67),Z875⟩,⟨(R u57 Z1245 57),(R u114 Z2798 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z1653 u95 95),Z3339,(R Z1653 u95 95),(R Z1653 u95 95)⟩⟩,⟨⟨(R u27 Z509 27),Z2251,Z3760,(R u27 Z509 27)⟩,⟨Z973,(R Z2484 u128 128),Z4013,Z973⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R Z2906 u128 128),(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨Z1825,Z3436,Z1825,Z1825⟩⟩,⟨⟨(R (R Z597 u68 68) u75 75),Z2267,Z3831,(R (R Z597 u68 68) u75 75)⟩,⟨(R Z1049 u5 5),(R u51 Z2655 51),Z4132,(R Z1049 u5 5)⟩,⟨Z1447,(R (R Z3104 u122 122) u128 128),Z1447,Z1447⟩,⟨(R u37 Z1908 37),Z3525,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩⟩,⟨⟨⟨(R u78 Z293 78),Z2051,Z3619,(R u78 Z293 78)⟩,⟨(R Z779 u14 14),(R u78 Z2365 78),Z3880,(R Z779 u14 14)⟩,⟨Z1200,Z2762,Z1200,Z1200⟩,⟨(R u78 Z1546 78),(R (R (R Z3263 u95 95) u123 123) u125 125),(R u78 Z1546 78),(R u78 Z1546 78)⟩⟩,⟨⟨Z456,(R (R Z2166 u105 105) u122 122),Z3713,Z456⟩,⟨(R Z890 u50 50),Z2420,(R u67 Z3938 67),(R Z890 u50 50)⟩,⟨Z1288,(R u51 Z2813 51),Z1288,Z1288⟩,⟨(R Z1658 u128 128),Z3382,(R Z1658 u128 128),(R Z1658 u128 128)⟩⟩,⟨⟨Z551,Z2255,Z3784,Z551⟩,⟨(R Z991 u28 28),(R u51 Z2601 51),Z4022,(R Z991 u28 28)⟩,⟨Z1434,(R u57 Z2925 57),Z1434,Z1434⟩,⟨Z1855,Z3472,Z1855,Z1855⟩⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z2272,Z3854,(R (R (R Z651 u69 69) u73 73) u79 79)⟩,⟨(R Z1097 u30 30),Z2666,Z4140,(R Z1097 u30 30)⟩,⟨Z1527,(R u57 Z3112 57),Z1527,Z1527⟩,⟨(R u101 Z1932 101),Z3564,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u101 Z1939 101),Z3572,(R u1 Z37 1)⟩,⟨(R u78 Z704 78),(R u101 Z2317 101),Z3862,(R u78 Z704 78)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R u114 Z2688 114),Z4152,(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u78 Z1534 78),(R (R (R Z3184 u30 30) u58 58) u64 64),(R u78 Z1534 78),(R u78 Z1534 78)⟩⟩,⟨⟨(R u7 Z341 7),(R u57 Z2074 57),Z3658,(R u7 Z341 7)⟩,⟨Z803,(R u78 Z2373 78),(R u67 Z3902 67),Z803⟩,⟨Z1221,(R u114 Z2790 114),Z1221,Z1221⟩,⟨(R u31 (R u27 Z1559 27) 31),Z3323,(R u31 (R u27 Z1559 27) 31),(R u31 (R u27 Z1559 27) 31)⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z2194 u44 44) u59 59),Z3722,(R u78 Z479 78)⟩,⟨(R (R Z911 u66 66) u81 81),Z2437,Z3995,(R (R Z911 u66 66) u81 81)⟩,⟨(R Z1335 u89 89),Z2869,(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨(R u114 Z1755 114),Z3390,(R u114 Z1755 114),(R u114 Z1755 114)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z2260,Z3792,(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1018 u83 83),(R (R u51 (R Z2618 u49 49) 51) u59 59),Z4033,(R Z1018 u83 83)⟩,⟨Z1439,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z1439,Z1439⟩,⟨(R (R Z1869 u68 68) u99 99),Z3496,(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2025,Z3610,(R u1 Z45 1)⟩,⟨Z758,Z2335,Z3868,Z758⟩,⟨Z1189,(R Z2698 u115 115),Z4167,Z1189⟩,⟨(R u78 Z1538 78),(R (R Z3208 u125 125) u128 128),(R u78 Z1538 78),(R u78 Z1538 78)⟩⟩,⟨⟨Z410,Z2117,Z3670,Z410⟩,⟨Z864,Z2383,(R u67 Z3916 67),Z864⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2795,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z1606,Z3333,Z1606,Z1606⟩⟩,⟨⟨(R u27 Z496 27),(R (R (R (R Z2220 u75 75) u99 99) u105 105) u123 123),Z3757,(R u27 Z496 27)⟩,⟨(R u51 (R u27 Z932 27) 51),(R (R Z2460 u44 44) u64 64),Z4008,(R u51 (R u27 Z932 27) 51)⟩,⟨(R u31 (R u27 Z1352 27) 31),(R Z2884 u64 64),(R u31 (R u27 Z1352 27) 31),(R u31 (R u27 Z1352 27) 31)⟩,⟨Z1818,Z3432,Z1818,Z1818⟩⟩,⟨⟨(R (R Z593 u68 68) u75 75),Z2264,Z3825,(R (R Z593 u68 68) u75 75)⟩,⟨Z1023,(R u51 Z2652 51),Z4070,Z1023⟩,⟨(R Z1443 u91 91),(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),Z3514,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117)⟩⟩⟩,⟨⟨⟨Z160,(R Z2034 u39 39),Z3616,Z160⟩,⟨Z776,Z2356,Z3876,Z776⟩,⟨Z1196,(R Z2722 u49 49),Z1196,Z1196⟩,⟨(R u78 Z1542 78),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u78 Z1542 78),(R u78 Z1542 78)⟩⟩,⟨⟨Z450,(R (R Z2141 u44 44) u58 58),Z3707,Z450⟩,⟨Z878,(R Z2408 u39 39),(R u67 Z3932 67),Z878⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2799,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R Z1654 u95 95) u128 128),Z3351,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R u27 Z512 27),Z2252,Z3762,(R u27 Z512 27)⟩,⟨Z976,(R Z2485 u128 128),Z4015,Z976⟩,⟨Z1431,(R Z2907 u128 128),Z1431,Z1431⟩,⟨Z1830,Z3437,Z1830,Z1830⟩⟩,⟨⟨(R Z598 u68 68),Z2268,Z3832,(R Z598 u68 68)⟩,⟨(R (R (R (R Z1072 u69 69) u81 81) u87 87) u117 117),(R u51 Z2656 51),Z4133,(R (R (R (R Z1072 u69 69) u81 81) u87 87) u117 117)⟩,⟨(R (R (R Z1495 u89 89) u95 95) u125 125),(R u57 Z3106 57),(R (R (R Z1495 u89 89) u95 95) u125 125),(R (R (R Z1495 u89 89) u95 95) u125 125)⟩,⟨(R u37 Z1910 37),Z3534,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z2054,Z3620,(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R Z782 u14 14),Z2366,Z3881,(R Z782 u14 14)⟩,⟨Z1201,Z2767,Z1201,Z1201⟩,⟨(R u31 (R u27 Z1554 27) 31),Z3317,(R u31 (R u27 Z1554 27) 31),(R u31 (R u27 Z1554 27) 31)⟩⟩,⟨⟨Z460,(R (R Z2168 u105 105) u122 122),Z3715,Z460⟩,⟨Z901,(R (R Z2430 u79 79) u103 103),Z3980,Z901⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2830 u39 39),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z1712,Z3384,Z1712,Z1712⟩⟩,⟨⟨Z557,Z2256,Z3786,Z557⟩,⟨(R Z992 u28 28),(R u51 Z2604 51),Z4025,(R Z992 u28 28)⟩,⟨Z1435,(R u57 Z2928 57),Z1435,Z1435⟩,⟨Z1861,Z3481,Z1861,Z1861⟩⟩,⟨⟨(R u78 Z699 78),Z2273,Z3858,(R u78 Z699 78)⟩,⟨(R Z1102 u30 30),Z2667,Z4145,(R Z1102 u30 30)⟩,⟨(R u78 Z1529 78),Z3166,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u101 Z1934 101),Z3566,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1184660 ok1184660)
