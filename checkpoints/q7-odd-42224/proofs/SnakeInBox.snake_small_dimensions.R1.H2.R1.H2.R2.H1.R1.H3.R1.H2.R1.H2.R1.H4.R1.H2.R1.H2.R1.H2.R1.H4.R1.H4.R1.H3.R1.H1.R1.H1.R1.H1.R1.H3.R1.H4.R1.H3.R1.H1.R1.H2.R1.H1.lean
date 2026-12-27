import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2376024 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3359091) (lf 286725) (lf 286725)) (lf 29139809902597) (lf 46734143692805) (lf 139104127590605)) (node (node (lf 9887797112474236461060) (lf 15436316700) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 96218878664867) (lf 1712209) (lf 1711436585126035516)) (node (node (lf 117108525670547) (lf 125357211287616) (lf 117108525670547) (lf 117108525670547)) (lf 97318524526761) (lf 16846151899) (lf 3490073)) (node (lf 2214846487) (lf 33539064504349) (lf 13134568226422340206628) (lf 3227973))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (lf 125905692598437) (lf 1630279) (lf 131407344681134)) (node (node (lf 1433735) (lf 16644374568) (lf 1433735) (lf 1433735)) (lf 90673421238057828838834188) (lf 14698586323) (lf 141304224555201)) (node (node (lf 2214780949) (lf 16912449603) (lf 2214780949) (lf 2214780949)) (lf 3959840787) (lf 68725718556749) (lf 3309863)) (node (lf 14966579351) (lf 95509714830349899919622172) (lf 131407277777095) (lf 3440973))) (node (node (node (lf 13221798021) (lf 12885426183) (lf 13221798021) (lf 13221798021)) (lf 127004935774371) (lf 1695949) (lf 2056439)) (node (node (lf 11879456909) (lf 102266661453876) (lf 11879456909) (lf 11879456909)) (lf 4228259887) (lf 118761551708356) (lf 3424517)) (node (node (lf 50031738724379) (lf 1884239) (lf 50031738724379) (lf 50031738724379)) (lf 12148170901) (lf 53332690051105) (lf 3375413)) (node (lf 123705863954589) (lf 516143) (lf 128108608659625) (lf 3342685))) (node (node (node (lf 2751602697) (lf 2031751) (lf 2751602697) (lf 2751602697)) (lf 10920940888539839889416) (lf 100344827939109294114897932) (lf 141303956185305)) (node (node (lf 1220629) (lf 12482838586) (lf 1220629) (lf 1220629)) (lf 8781505959783715651750) (lf 53332287332425) (lf 3244303)) (node (node (lf 51131384602653) (lf 16644866148) (lf 51131384602653) (lf 51131384602653)) (lf 1531963) (lf 6778806307) (lf 3506491)) (node (lf 12013838499) (lf 17248559265) (lf 7315742821) (lf 3391845)))) (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (lf 55528894341157) (lf 55530505150469) (lf 1135037413930598604)) (node (node (lf 112711552966797) (lf 98967321215016) (lf 112711552966797) (lf 112711552966797)) (lf 129205167038635) (lf 6510223433) (lf 140754468946156)) (node (node (lf 117110136348821) (lf 589891) (lf 117110136348821) (lf 117110136348821)) (lf 97318390276241) (lf 1126021967331868826) (lf 3277083)) (node (lf 6375596059) (lf 68723570860061) (lf 130307497681061) (lf 3375433))) (node (node (node (lf 2483134469) (lf 3506559) (lf 2483134469) (lf 2483134469)) (lf 99517413499013) (lf 57729796874309) (lf 7449944113)) (node (node (lf 927837191354318982) (lf 105564659515436) (lf 927837191354318982) (lf 927837191354318982)) (lf 130303739125925) (lf 14698569875) (lf 141303889002688)) (node (node (lf 5972959255) (lf 14227767368) (lf 5972959255) (lf 5972959255)) (lf 12550824099) (lf 105181121531399715726917660) (lf 3457321)) (node (lf 4362346527) (lf 4362592315) (lf 9076870068535266394278) (lf 3277139))) (node (node (node (lf 319495) (lf 589831) (lf 319495) (lf 319495)) (lf 1035920284480454790) (lf 1794255) (lf 2056419)) (node (node (lf 7674638256168252833928) (lf 12080185396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449468971) (lf 118761551593620) (lf 3514795)) (node (node (lf 10404369013426366930962) (lf 16912449615) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4228177943) (lf 12986944728738600517664) (lf 3506485)) (node (lf 123708011454621) (lf 105565935485086) (lf 1925227) (lf 3293535))) (node (node (node (lf 79791760605864921497911300) (lf 94568469331996) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15637749925) (lf 15906480325) (lf 1153058410315186392)) (node (node (lf 29139004465171) (lf 123157785346106) (lf 29139004465171) (lf 29139004465171)) (lf 3288719401) (lf 15101272277) (lf 3375377)) (node (node (lf 85837127663781805736280084) (lf 16913465468) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105015911211163) (lf 15772459235) (lf 3277117)) (node (lf 15235113123) (lf 565315) (lf 59930565189677) (lf 3539301)))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 1335429) (lf 1335429)) (lf 95119098552483) (lf 97926681115943859833552900) (lf 1135037413527748780)) (node (node (lf 385041) (lf 13087604776) (lf 385041) (lf 385041)) (lf 1053937981860438178) (lf 101553310987325458780586000) (lf 7449862207)) (node (node (lf 954862087519248530) (lf 15033172035) (lf 954862087519248530) (lf 954862087519248530)) (lf 434227) (lf 68725718605909) (lf 3440927)) (node (lf 86441664369572614550798358) (lf 35738221912093) (lf 130307497435301) (lf 3490121))) (node (node (node (lf 78582687194285503361908741) (lf 11274616839) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 6641602578041397330052) (lf 99135754491495030974873608) (lf 1657385143260479536)) (node (node (lf 2214731785) (lf 11543371820) (lf 2214731785) (lf 2214731785)) (lf 130303739076749) (lf 51132995510293) (lf 3227907)) (node (node (lf 1261056276323024916) (lf 2031688) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 33538661720085) (lf 6510338079) (lf 3244331)) (node (lf 4362346525) (lf 4362592287) (lf 9076870067985174806694) (lf 3424597))) (node (node (node (lf 1368199) (lf 14228185172) (lf 1368199) (lf 1368199)) (lf 22542605918217) (lf 1053962173398220994) (lf 1859763)) (node (node (lf 1812127763) (lf 123157382692916) (lf 1812127763) (lf 1812127763)) (lf 12819243183) (lf 14161600663) (lf 3178761)) (node (node (lf 120409073885339) (lf 15436775508) (lf 120409073885339) (lf 120409073885339)) (lf 170428463366166) (lf 1153045214564909264) (lf 3424567)) (node (lf 2617548835) (lf 1441187619047604256) (lf 7449960491) (lf 3408225))) (node (node (node (lf 24740152582149) (lf 10469531676) (lf 24740152582149) (lf 24740152582149)) (lf 32438747504683) (lf 663631) (lf 16846250171)) (node (node (lf 5704491029) (lf 138550948364346) (lf 5704491029) (lf 5704491029)) (lf 3288703017) (lf 136354476007636) (lf 3358995)) (node (lf 86322065875085) (lf 1126004372998078618) (lf 15772442787) (lf 3375425)) (node (lf 29139809902627) (lf 1614019) (lf 8389501005) (lf 3457387)))) (node (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (lf 125905692565667) (lf 125908377182341) (lf 909359)) (node (node (lf 1302673) (lf 116559507521576) (lf 1302673) (lf 1302673)) (lf 33538393350181) (lf 6107603027) (lf 210014103650366)) (node (node (lf 188435) (lf 1884227) (lf 188435) (lf 188435)) (lf 483379) (lf 53332555767837) (lf 3309861)) (node (lf 14966595743) (lf 68723570810925) (lf 1044961022799544484) (lf 3244363))) (node (node (node (lf 11074117765) (lf 12080021511) (lf 11074117765) (lf 11074117765)) (lf 1368103) (lf 745549) (lf 811091)) (node (node (lf 5436219409) (lf 125355869110316) (lf 5436219409) (lf 5436219409)) (lf 1062944631225090188) (lf 12544200348022960848916) (lf 3293443)) (node (node (lf 1269787) (lf 15033172047) (lf 1269787) (lf 1269787)) (lf 1387137825643986964) (lf 15101321375) (lf 3391789)) (node (lf 6509830161) (lf 4228341791) (lf 57731139051561) (lf 3490139))) (node (node (node (lf 22541129293829) (lf 15301927012) (lf 22541129293829) (lf 22541129293829)) (lf 26940786647049) (lf 7315529805) (lf 2040055)) (node (node (lf 12013707411) (lf 138550545711156) (lf 12013707411) (lf 12013707411)) (lf 16040452267) (lf 1108004269683425430) (lf 3244301)) (node (node (lf 981886983952621714) (lf 15436873824) (lf 981886983952621714) (lf 981886983952621714)) (lf 16711688361) (lf 9445746397715736690848) (lf 3359035)) (node (lf 6644097059) (lf 17248559295) (lf 15906726059) (lf 3514795))) (node (node (node (lf 42333143932933) (lf 13892812828) (lf 42333143932933) (lf 42333143932933)) (lf 58827831861283) (lf 1712335) (lf 68726792364093)) (node (node (lf 29139004465157) (lf 12885549120) (lf 29139004465157) (lf 29139004465157)) (lf 4362477609) (lf 6241869851) (lf 3375385)) (node (lf 87971467575436) (lf 35738222026797) (lf 59930430971941) (lf 3506497)) (node (lf 55528894275619) (lf 1613893) (lf 68726792429613) (lf 3441009))))) (node (node (node (node (node (lf 548869) (lf 3391859) (lf 548869) (lf 548869)) (lf 55528894308389) (lf 55530236715013) (lf 139104127590573)) (node (node (lf 9887797121271134789636) (lf 16644276252) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 102816082665643) (lf 53331750395977) (lf 1711436585126035516)) (node (node (lf 117110136283283) (lf 15436611648) (lf 117110136283283) (lf 117110136283283)) (lf 106114751783085) (lf 14967070875) (lf 3522841)) (node (lf 4228128799) (lf 68723570860085) (lf 13134550210374361710628) (lf 3211591))) (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (lf 99517145063557) (lf 1468216364241534982) (lf 7449976937)) (node (node (lf 1433759) (lf 138549740404776) (lf 1433759) (lf 1433759)) (lf 90673421238059478307602444) (lf 14295916691) (lf 141303956119745)) (node (node (lf 1543675913) (lf 16913031292) (lf 1543675913) (lf 1543675913)) (lf 12550840499) (lf 68725718556701) (lf 3375401)) (node (lf 14966841503) (lf 95509714816837451367415836) (lf 128108608413863) (lf 3457357))) (node (node (node (lf 7231862348606289805445) (lf 12886007872) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005338443943) (lf 1679555) (lf 2023651)) (node (node (lf 14026940557) (lf 105565196386356) (lf 14026940557) (lf 14026940557)) (lf 7449485359) (lf 118761551708308) (lf 3449251)) (node (node (lf 50029859659795) (lf 1884367) (lf 50029859659795) (lf 50029859659795)) (lf 12148056213) (lf 53332689952801) (lf 3391797)) (node (lf 123708011454623) (lf 516127) (lf 136904835915945) (lf 3211615))) (node (node (node (lf 4899086345) (lf 16912449543) (lf 4899086345) (lf 4899086345)) (lf 10920940892388331929608) (lf 14027432133) (lf 17249018089)) (node (node (lf 1946329107) (lf 12482895930) (lf 1946329107) (lf 1946329107)) (lf 1450033) (lf 6510288981) (lf 3260687)) (node (node (lf 51131384569877) (lf 138553766936676) (lf 51131384569877) (lf 51131384569877)) (lf 11584834534455804051498) (lf 7181459491) (lf 3522875)) (node (lf 15235063971) (lf 141300197630113) (lf 8389501035) (lf 3424613)))) (node (node (node (node (lf 9518817198302440767492) (lf 3449251) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894275589) (lf 55531042021381) (lf 1135037413930598572)) (node (node (lf 918828891648401540) (lf 102265856147496) (lf 918828891648401540) (lf 918828891648401540)) (lf 102816082649251) (lf 53331750363153) (lf 17181942010)) (node (node (lf 117110136283269) (lf 1597512) (lf 117110136283269) (lf 117110136283269)) (lf 106114751766673) (lf 53332555817045) (lf 3326235)) (node (lf 4228112407) (lf 35738221977645) (lf 125909316706469) (lf 3408201))) (node (node (node (lf 4630618117) (lf 3539327) (lf 4630618117) (lf 4630618117)) (lf 125906229502117) (lf 44535120437257) (lf 7449747505)) (node (node (lf 1187857) (lf 11543273516) (lf 1187857) (lf 1187857)) (lf 130303739125901) (lf 1744981) (lf 3162371)) (node (node (lf 2214764553) (lf 15033172040) (lf 2214764553) (lf 2214764553)) (lf 12550824083) (lf 105181121517887267174711324) (lf 3506473)) (node (lf 6509830175) (lf 35738356244511) (lf 8781695141208057757862) (lf 3342675))) (node (node (node (lf 581639) (lf 1105992) (lf 581639) (lf 581639)) (lf 1035923583082487942) (lf 1794243) (lf 2056403)) (node (node (lf 1204243) (lf 12080242740) (lf 1204243) (lf 1204243)) (lf 7449468967) (lf 14564352199) (lf 3522821)) (node (node (lf 102815008792731) (lf 16913129596) (lf 102815008792731) (lf 102815008792731)) (lf 170428463464486) (lf 12986944728738332016672) (lf 3522869)) (node (lf 123708011454609) (lf 1581121) (lf 7449976939) (lf 3318163))) (node (node (node (lf 79174032212100) (lf 98966515908636) (lf 79174032212100) (lf 79174032212100)) (lf 15637815465) (lf 13758931085) (lf 16980599019)) (node (node (lf 46732801122323) (lf 125356808634426) (lf 46732801122323) (lf 46732801122323)) (lf 4362477615) (lf 16711885013) (lf 3408145)) (node (lf 85837127663781805736230924) (lf 138001528610971) (lf 15369789603) (lf 3309885)) (node (lf 8338730055520019054755) (lf 581699) (lf 8389501029) (lf 3228009)))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 1597573) (lf 1597573)) (lf 99517145063587) (lf 125908377247941) (lf 1957999)) (node (node (lf 647185) (lf 11274879016) (lf 647185) (lf 647185)) (lf 1053944579064430763) (lf 123709085556881) (lf 25636487262)) (node (node (lf 954862087049461892) (lf 15033983072) (lf 954862087049461892) (lf 954862087049461892)) (lf 3959857203) (lf 68725718605853) (lf 3522847)) (node (lf 10805829787) (lf 68723839311917) (lf 1062977070778040516) (lf 3539273))) (node (node (node (lf 10000343173) (lf 11275395112) (lf 10000343173) (lf 10000343173)) (lf 8412490009117514285188) (lf 99135754527523827993837576) (lf 1657385143260282928)) (node (node (lf 3288473609) (lf 13892943916) (lf 3288473609) (lf 3288473609)) (lf 792728653582860428) (lf 12544200349672429731908) (lf 3252619)) (node (node (lf 1261056275651919880) (lf 16912449608) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 11363464594523139899412) (lf 6376087583) (lf 3260715)) (node (lf 6509830173) (lf 532543) (lf 1908841) (lf 3473749))) (node (node (node (lf 1630343) (lf 15033171975) (lf 1630343) (lf 1630343)) (lf 57727112241189) (lf 1679437) (lf 1728691)) (node (node (lf 82814444134824463330082835) (lf 125356405981236) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040468655) (lf 1108007568621060294) (lf 3211529)) (node (node (lf 120409073901723) (lf 16644735060) (lf 120409073901723) (lf 120409073901723)) (lf 12953493673) (lf 1013431976446263456) (lf 3473719)) (node (lf 2885984291) (lf 1441187618913386528) (lf 13355938164705535475754) (lf 3440993))) (node (node (node (lf 24740957921293) (lf 13087506460) (lf 24740957921293) (lf 24740957921293)) (lf 32438613270563) (lf 647239) (lf 16846119099)) (node (node (lf 3556941829) (lf 12885450816) (lf 3556941829) (lf 3556941829)) (lf 4362477613) (lf 1794139) (lf 3391763)) (node (lf 88521223348365) (lf 1126004372998013082) (lf 1876069) (lf 3408193)) (node (lf 55528088969251) (lf 1630403) (lf 8389500973) (lf 3285391)))) (node (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (lf 125906229436579) (lf 954875284410613892) (lf 7449960495)) (node (node (lf 1433745) (lf 123156577386536) (lf 1433745) (lf 1433745)) (lf 59926403915789) (lf 5704933395) (lf 210014103650366)) (node (node (lf 253975) (lf 1884355) (lf 253975) (lf 253975)) (lf 417827) (lf 68725987057741) (lf 3211559)) (node (lf 10671579287) (lf 68723570810909) (lf 1062975421309026468) (lf 3260747))) (node (node (node (lf 13221601413) (lf 12080701492) (lf 13221601413) (lf 13221601413)) (lf 2751782947) (lf 745539) (lf 811059)) (node (node (lf 82209907429036952849055752) (lf 15436447788) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1062946280693858444) (lf 12544200349672429617172) (lf 3326211)) (node (node (lf 32437673631771) (lf 15034081376) (lf 32437673631771) (lf 32437673631771)) (lf 11363464594523139899412) (lf 14967070879) (lf 3440941)) (node (lf 6510092321) (lf 516155) (lf 7047028777) (lf 3178845))) (node (node (node (lf 2751537157) (lf 1884167) (lf 2751537157) (lf 2751537157)) (lf 57727112224777) (lf 6241755205) (lf 2023655)) (node (node (lf 14161191059) (lf 105565599039546) (lf 14161191059) (lf 14161191059)) (lf 12819226791) (lf 1108007568620961942) (lf 3260685)) (node (node (lf 1286173) (lf 16644833376) (lf 1286173) (lf 1286173)) (lf 12886376616) (lf 1153045214162190496) (lf 3391803)) (node (lf 6644129827) (lf 141300197744801) (lf 16846282987) (lf 3539297))) (node (node (node (lf 42334217674757) (lf 116558702215196) (lf 42334217674757) (lf 42334217674757)) (lf 10994520702001000833058) (lf 1695943) (lf 208915598770268)) (node (node (lf 46732801187861) (lf 13893107776) (lf 46732801187861) (lf 46732801187861)) (lf 3288670225) (lf 6376087635) (lf 3408153)) (node (lf 86321998758028) (lf 35738222026781) (lf 57731139018789) (lf 3522881)) (node (lf 29140078370853) (lf 46734412161093) (lf 139104127639781) (lf 3457393))))) (node (node (node (node (node (lf 286739) (lf 3424627) (lf 286739) (lf 286739)) (lf 55528088969221) (lf 55531042086981) (lf 130307497500845)) (node (node (lf 95118293082253) (lf 138548935098396) (lf 95118293082253) (lf 95118293082253)) (lf 102815948431523) (lf 5436448841) (lf 141304224768237)) (node (node (lf 99516339626117) (lf 16644571200) (lf 99516339626117) (lf 99516339626117)) (lf 106114751783081) (lf 14698569883) (lf 3195163)) (node (lf 6375612447) (lf 33539064438813) (lf 13134568224772871192612) (lf 3227975))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (lf 125906229469349) (lf 1035941177349128326) (lf 7449976913)) (node (node (lf 1695903) (lf 98967589650476) (lf 1695903) (lf 1695903)) (lf 97318390292645) (lf 1794259) (lf 141304157634784)) (node (node (lf 5972877333) (lf 647240) (lf 5972877333) (lf 5972877333)) (lf 12148170915) (lf 68725718491165) (lf 3408169)) (node (lf 1318945) (lf 95509714830349899516968988) (lf 127008828350631) (lf 3539277))) (node (node (node (lf 73735) (lf 1105987) (lf 73735) (lf 73735)) (lf 127005338427555) (lf 1794253) (lf 2023635)) (node (node (lf 14026940553) (lf 12080144436) (lf 14026940553) (lf 14026940553)) (lf 3154468903) (lf 972894631594852500) (lf 3457285)) (node (node (lf 10404368998033204142098) (lf 2031695) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 99517749035156) (lf 53332555735073) (lf 3424565)) (node (lf 106113677893777) (lf 106115691405487) (lf 136904835899561) (lf 3244383))) (node (node (node (lf 40134926016521) (lf 16912539772) (lf 40134926016521) (lf 40134926016521)) (lf 10920940892388331913224) (lf 15906513101) (lf 17249018073)) (node (node (lf 3556941843) (lf 13893058618) (lf 3556941843) (lf 3556941843)) (lf 26941189365801) (lf 5973385289) (lf 3293455)) (node (node (lf 51131384569869) (lf 2031846) (lf 51131384569869) (lf 51131384569869)) (lf 11584834534455804051482) (lf 13060772240729089523746) (lf 3195197)) (node (lf 11476983971) (lf 1153027620231053472) (lf 7315742765) (lf 3457381)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (lf 88253503491431971867082756) (lf 97926090784102505085681668) (lf 1067481769849749676)) (node (node (lf 139271) (lf 105564391079976) (lf 139271) (lf 139271)) (lf 129205167055019) (lf 5436416017) (lf 16980590828)) (node (node (lf 810733704834072708) (lf 14227767363) (lf 810733704834072708) (lf 810733704834072708)) (lf 864788446912512144) (lf 68725987057755) (lf 3391773)) (node (lf 6375596055) (lf 35738221977629) (lf 130307766132933) (lf 3424585))) (node (node (node (lf 2483200005) (lf 10469212167) (lf 2483200005) (lf 2483200005)) (lf 125905692565637) (lf 99135754527527676485877828) (lf 7315529777)) (node (node (lf 1140957193) (lf 13087637548) (lf 1140957193) (lf 1140957193)) (lf 130304007577765) (lf 51132995624981) (lf 3187075)) (node (node (lf 5972959241) (lf 15301640264) (lf 5972959241) (lf 5972959241)) (lf 1482805) (lf 1826911) (lf 3522857)) (node (lf 53330676293663) (lf 4362592315) (lf 9076843046387410583718) (lf 3375445))) (node (node (node (lf 1122439) (lf 1695879) (lf 1122439) (lf 1122439)) (lf 1384489) (lf 1925315) (lf 2056371)) (node (node (lf 1543675923) (lf 13893009460) (lf 1543675923) (lf 1543675923)) (lf 11879702699) (lf 14967054535) (lf 3547567)) (node (node (lf 102814874558611) (lf 123159530176596) (lf 102814874558611) (lf 102814874558611)) (lf 170428463464470) (lf 12986944727638820388896) (lf 3359031)) (node (lf 1008911880453079184) (lf 1441187619047702576) (lf 7315742763) (lf 3342687))) (node (node (node (lf 92368171745412) (lf 102265050841116) (lf 92368171745412) (lf 92368171745412)) (lf 8560081976655523119240) (lf 15906480269) (lf 16980599003)) (node (node (lf 1946329093) (lf 15436562490) (lf 1946329093) (lf 1946329093)) (lf 35737416605737) (lf 16711950553) (lf 3457297)) (node (lf 88521223397525) (lf 855786745484361882) (lf 15772475619) (lf 3326269)) (node (lf 1351717) (lf 680003) (lf 7315693645) (lf 3359083)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (lf 125905424130211) (lf 117111747289221) (lf 909419)) (node (node (lf 9961593105864873607174) (lf 11274936360) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053944579064422562) (lf 114912791199888) (lf 25636487230)) (node (node (lf 954862087519248516) (lf 15301640259) (lf 954862087519248516) (lf 954862087519248516)) (lf 3557187619) (lf 53332555767885) (lf 3178785)) (node (lf 10805829783) (lf 68723839311901) (lf 1062977070778040484) (lf 3162443))) (node (node (node (lf 13221568645) (lf 11543085063) (lf 13221568645) (lf 13221568645)) (lf 8412526037914533249156) (lf 99135754527527676485877768) (lf 1657385142991847472)) (node (node (lf 5435957257) (lf 116559775957036) (lf 5435957257) (lf 5435957257)) (lf 1062946280693907620) (lf 12544200349672429731860) (lf 3260675)) (node (node (lf 1261056276323024904) (lf 14227767375) (lf 1261056276323024904) (lf 1261056276323024904)) (lf 1387141674136125476) (lf 12913153249393756454942) (lf 3309867)) (node (lf 53330676293661) (lf 4362592303) (lf 7047258185) (lf 3490133))) (node (node (node (lf 1122313) (lf 15033491552) (lf 1122313) (lf 1122313)) (lf 57727649128487) (lf 5436448837) (lf 1126035161941164210)) (node (node (lf 10134659219) (lf 15436513332) (lf 10134659219) (lf 10134659219)) (lf 11745452199) (lf 999917878626533526) (lf 3227913)) (node (node (lf 120409073868947) (lf 138552693194836) (lf 120409073868947) (lf 120409073868947)) (lf 16711688373) (lf 1153045214564909216) (lf 3506487)) (node (lf 6644080675) (lf 12953575601) (lf 16040960235) (lf 3473761))) (node (node (node (lf 42334217707533) (lf 10469572636) (lf 42334217707533) (lf 42334217707533)) (lf 58827831877675) (lf 778319) (lf 1135045110511911098)) (node (node (lf 5704425477) (lf 13087801408) (lf 5704425477) (lf 5704425477)) (lf 3288702993) (lf 6376104027) (lf 3490067)) (node (lf 720662262378037388) (lf 1126002723126591642) (lf 55531981545509) (lf 3440961)) (node (lf 29140078338083) (lf 1728707) (lf 7315497005) (lf 3375473)))) (node (node (node (node (lf 1597603) (lf 3539325) (lf 1597603) (lf 1597603)) (lf 99517413531813) (lf 1026932878448541828) (lf 131407411994799)) (node (node (lf 1695889) (lf 125355600674856) (lf 1695889) (lf 1695889)) (lf 90673421238059478307651620) (lf 12470404363979179180050) (lf 141304224751841)) (node (node (lf 2080563219) (lf 2031683) (lf 2080563219) (lf 2080563219)) (lf 417811) (lf 53332555702301) (lf 3227943)) (node (lf 12819095707) (lf 68723570745373) (lf 1062977070777794724) (lf 3293515))) (node (node (node (lf 11074183301) (lf 12482723847) (lf 11074183301) (lf 11074183301)) (lf 3154452519) (lf 876635) (lf 679987)) (node (node (lf 9731940489) (lf 16644407340) (lf 9731940489) (lf 9731940489)) (lf 1433647) (lf 117112149942421) (lf 3350935)) (node (node (lf 32437539397651) (lf 15301640271) (lf 32437539397651) (lf 32437539397651)) (lf 1387141674136010772) (lf 1008928926708908190) (lf 3457325)) (node (lf 87046201075363972919820304) (lf 4228341807) (lf 1621353596925313064) (lf 3244381))) (node (node (node (lf 4899020805) (lf 1884295) (lf 4899020805) (lf 4899020805)) (lf 10920688686960707141640) (lf 7315628109) (lf 17249018103)) (node (node (lf 10403111059) (lf 12482797626) (lf 10403111059) (lf 10403111059)) (lf 16040452263) (lf 1108007568218308758) (lf 3162383)) (node (node (lf 51129505521691) (lf 138553498501216) (lf 51129505521691) (lf 51129505521691)) (lf 16644473000) (lf 1859683) (lf 3440955)) (node (lf 11208532131) (lf 12953460897) (lf 9224444023324234498218) (lf 3342691))) (node (node (node (lf 42334217805837) (lf 123155772080156) (lf 42334217805837) (lf 42334217805837)) (lf 10994736874783114616866) (lf 1827023) (lf 208915598770236)) (node (node (lf 46732801122309) (lf 116561118134336) (lf 46732801122309) (lf 46732801122309)) (lf 4362477585) (lf 6376087579) (lf 3424537)) (node (lf 87971467526284) (lf 68723839311931) (lf 59930162274341) (lf 3547567)) (node (lf 24741763391493) (lf 55530505183301) (lf 130307900350637) (lf 3482023))))) (node (node (node (node (node (lf 548883) (lf 3506547) (lf 548883) (lf 548883)) (lf 29140078338053) (lf 46734412128261) (lf 139104127393965)) (node (node (lf 95118293049477) (lf 94569274638376) (lf 95118293049477) (lf 95118293049477)) (lf 129204227498147) (lf 6510223437) (lf 140754468946156)) (node (node (lf 117108525670533) (lf 138551351017536) (lf 117108525670533) (lf 117108525670533)) (lf 106114751766697) (lf 16846119067) (lf 3244315)) (node (lf 2080595991) (lf 68723570860077) (lf 13134568226422339960868) (lf 3342663))) (node (node (node (lf 4630585349) (lf 3473791) (lf 4630585349) (lf 4630585349)) (lf 125905424130181) (lf 48933703852101) (lf 7449976881)) (node (node (lf 1695919) (lf 102266124582956) (lf 1695919) (lf 1695919)) (lf 97318390292621) (lf 1728659) (lf 141304157438144)) (node (node (lf 2214780937) (lf 1695816) (lf 2214780937) (lf 2214780937)) (lf 12148170899) (lf 105180088500219139439820828) (lf 3424553)) (node (lf 2214846493) (lf 1564735) (lf 9076870068535266394310) (lf 3178833))) (node (node (node (lf 188423) (lf 1597575) (lf 188423) (lf 188423)) (lf 783718705347707014) (lf 1925325) (lf 2023603)) (node (node (lf 11879587985) (lf 13087703092) (lf 11879587985) (lf 11879587985)) (lf 4228243499) (lf 117112082825364) (lf 3482023)) (node (node (lf 10404369013426501156891) (lf 2031823) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 3422871575) (lf 12986944728738600517712) (lf 3473717)) (node (lf 123705863938193) (lf 106115691405471) (lf 136355080077480) (lf 3277151))) (node (node (node (lf 4899282953) (lf 92369446043676) (lf 4899282953) (lf 4899282953)) (lf 11342766245) (lf 14027432077) (lf 16712016089)) (node (node (lf 5704425491) (lf 116560715481146) (lf 5704425491) (lf 5704425491)) (lf 35737416622121) (lf 6510288969) (lf 3326223)) (node (node (lf 85835946946058649289785356) (lf 16913318012) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 11584834533905444192282) (lf 15504023779) (lf 3244349)) (node (lf 12013854883) (lf 1597507) (lf 68726792478821) (lf 3506533)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (lf 88255274378863047984037892) (lf 97926681079912863791333380) (lf 1135037413930401964)) (node (node (lf 253969) (lf 11274838056) (lf 253969) (lf 253969)) (lf 129205167022243) (lf 6510223377) (lf 17181941996)) (node (node (lf 954848892909928580) (lf 14228676692) (lf 954848892909928580) (lf 954848892909928580)) (lf 1466419) (lf 53332555816989) (lf 3440925)) (node (lf 6375858207) (lf 68723839311925) (lf 130307766132901) (lf 3457353))) (node (node (node (lf 4630814725) (lf 10470088732) (lf 4630814725) (lf 4630814725)) (lf 125906229436549) (lf 99135164195684672269221896) (lf 1657385143260479568)) (node (node (lf 5435957261) (lf 11543314476) (lf 5435957261) (lf 5435957261)) (lf 130304007577741) (lf 46734814781461) (lf 3195139)) (node (node (lf 1261025489326342152) (lf 1884232) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 33538661834789) (lf 6510338139) (lf 3195179)) (node (lf 2214830097) (lf 4362592303) (lf 9076870068535266164902) (lf 3391829))) (node (node (node (lf 1237127) (lf 14227767303) (lf 1237127) (lf 1237127)) (lf 26940786663461) (lf 1925339) (lf 1859795)) (node (node (lf 1812111379) (lf 116560312827956) (lf 1812111379) (lf 1812111379)) (lf 11879702695) (lf 14967005383) (lf 3383707)) (node (node (lf 120407060603027) (lf 125358553464916) (lf 120407060603027) (lf 120407060603027)) (lf 170427658059798) (lf 141302345490593) (lf 3408183)) (node (lf 1335331) (lf 1441187619047702560) (lf 7449960547) (lf 3375457))) (node (node (node (lf 1155085) (lf 105563585773596) (lf 1155085) (lf 1155085)) (lf 1400875) (lf 1062963875027648652) (lf 16980598971)) (node (node (lf 3557007381) (lf 16644522042) (lf 3557007381) (lf 3557007381)) (lf 26941055115281) (lf 136904298930389) (lf 3490065)) (node (lf 88521223397517) (lf 1126004372998078634) (lf 15504007331) (lf 3350935)) (node (lf 24741763391523) (lf 811075) (lf 7315693613) (lf 3391851)))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 1335431) (lf 1335431)) (lf 99517413499043) (lf 125907840311429) (lf 7449960495)) (node (node (lf 1187975) (lf 13892911144) (lf 1187975) (lf 1187975)) (lf 1417261) (lf 1728595) (lf 25636356158)) (node (node (lf 1237015) (lf 15302418532) (lf 1237015) (lf 1237015)) (lf 3557187603) (lf 68725987057749) (lf 3178789)) (node (lf 12819112095) (lf 33538661785629) (lf 8707908163813707907236) (lf 3195211))) (node (node (node (lf 10000375941) (lf 11543830572) (lf 10000375941) (lf 10000375941)) (lf 8412526040113556504708) (lf 99135754527527676485861384) (lf 1657384043480219696)) (node (node (lf 5436088337) (lf 123156845821996) (lf 5436088337) (lf 5436088337)) (lf 1062946280693907596) (lf 12544182333624451366932) (lf 3285391)) (node (node (lf 1261056276323008520) (lf 14228774996) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 1387141674136125460) (lf 15101321435) (lf 3326251)) (node (lf 4362346513) (lf 4228341807) (lf 7047258153) (lf 3539285))) (node (node (node (lf 1140924421) (lf 15301640199) (lf 1140924421) (lf 1140924421)) (lf 57727112241161) (lf 6241787981) (lf 16712130791)) (node (node (lf 10403094675) (lf 16644472884) (lf 10403094675) (lf 10403094675)) (lf 12819226795) (lf 1108007568621060246) (lf 3178765)) (node (node (lf 981871590655615122) (lf 125359358771296) (lf 981871590655615122) (lf 981871590655615122)) (lf 16711590057) (lf 1153045214564843680) (lf 3522871)) (node (lf 2886000675) (lf 12953575585) (lf 16846266603) (lf 3490145))) (node (node (node (lf 24740957888517) (lf 10469629980) (lf 24740957888517) (lf 24740957888517)) (lf 58827831894059) (lf 909391) (lf 2072701)) (node (node (lf 5704687637) (lf 12885491776) (lf 5704687637) (lf 5704687637)) (lf 35737416572945) (lf 6241869907) (lf 3522835)) (node (lf 87971467575444) (lf 35738222026805) (lf 59930430971973) (lf 3473729)) (node (lf 55528357404707) (lf 1859779) (lf 68726792429645) (lf 3408241)))) (node (node (node (node (lf 873787397950718084) (lf 3359103) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552453) (lf 1026937276495052932) (lf 131407344877774)) (node (node (lf 1302663) (lf 15436415016) (lf 1302663) (lf 1302663)) (lf 90673421238059478307651596) (lf 1745107) (lf 141304224751809)) (node (node (lf 86871553228934) (lf 2031811) (lf 86871553228934) (lf 86871553228934)) (lf 3959840803) (lf 68725987057693) (lf 3260711)) (node (lf 14966579355) (lf 95507501207548606221221916) (lf 128108608643271) (lf 3342667))) (node (node (node (lf 13221666949) (lf 12483354682) (lf 13221666949) (lf 13221666949)) (lf 10846892702916925472774) (lf 12175328519692063703106) (lf 203416228479026)) (node (node (lf 10805715085) (lf 138550008840236) (lf 10805715085) (lf 10805715085)) (lf 3288719399) (lf 119311307415701) (lf 3416479)) (node (node (lf 50029725442067) (lf 15302516836) (lf 50029725442067) (lf 50029725442067)) (lf 12148170917) (lf 1843297) (lf 3178801)) (node (lf 106113677910173) (lf 4228341791) (lf 136904835916005) (lf 3277149))) (node (node (node (lf 40134925950981) (lf 2031623) (lf 40134925950981) (lf 40134925950981)) (lf 10920940892388331929636) (lf 7315496973) (lf 16712130793)) (node (node (lf 7748434236364146507923) (lf 13087752250) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040583343) (lf 1777753) (lf 3211535)) (node (node (lf 33537319477269) (lf 15436906596) (lf 33537319477269) (lf 33537319477269)) (lf 16644571304) (lf 7181475939) (lf 3473723)) (node (lf 11476967587) (lf 17248559281) (lf 1941613) (lf 3375461))) (node (node (node (lf 9887652997286160605188) (lf 125354795368476) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 10994736881380318601250) (lf 1958095) (lf 208915598639164)) (node (node (lf 99516339626131) (lf 123158187999296) (lf 99516339626131) (lf 99516339626131)) (lf 91880723694654925561987088) (lf 12765570287955625000986) (lf 3473689)) (node (lf 1302559) (lf 33539064504365) (lf 13134568226422340206660) (lf 3178821)) (node (lf 55528357437477) (lf 55531042054213) (lf 139104127639725) (lf 3539313))))))
set_option maxRecDepth 524288 in
private def p2376024 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b8a1b6c3730c9a0db2590c20311711d2e3be83110e960cda58fc3390e52097a257c639095e160a2cbc2210ace165a58ec6130d292c6e10481fb11392c6618889aa962f038419b4b15891218da589c5670b4d2c463a2833694af045c26b47458e8a295c33f4b0f822e14b426b4b0d84220a141594b0b850a07aa584c14d02ed2c1e40b867a8d572034355800a8f0320243c04b05857e0d2a581c2bf0c612c0608c81328dab202436a4aff8ade195257ec4ed09ad1e7e3cf843e95f70cdc4de812e95f3138c07b8af295ef0c8c1a24af5840616dc1324af3826e26f419b4af18bbe1a32577c31306ee0cda576c311069d2bae245843495d30e0c33f4ae78ca60d12572c7d30a992b8e31d86810fcb1f942c04a0f896e283c2bf4ae18a2e12d256fc11b0232262253bc37d14ed2b761018a2e93430e0c4d04adb86722b6631e84b4941714b426e472994161ca256bc67d15ab276431b4ad38b8a166239fc30b060602a217fc2ff0e7e0252568c7e50afd28560d9854c8fcb28543f246fd8dfa202c3e98acf89ce2ab254bc4e7152d2b362f5867c8e07202c37e46cd8d9a1c0a36fc6df01292b2e4ba878a959326f409b4ac787f210ca562c19f02b12b0e04482b88d8f1b1c39447a7812a1e9c40686dc958311943474abf8c92198c2ca498b93160992393c80b0e4d2af61158344957711ac2cd4ab981e22a5a55bc9e10a992ad61328ab387a2262e4c58726956312240dd843707a22abe4c5878c955b12242a64aab86f62aaa3ccc799087d2aae0d883ce93bf277c54e4aa983760be40338265137704dc39487fd0dfd1ebe4dd87ae954f161c552c7e10e492a8e1ff85b50b0d2a8627181bb02612a7e2c18639096d2a7627083ff09752a5e0d98a9695370fe425d4a9989ca2a5e0338136952b1a7c3474a938b821652548c0e102f92a3e07b84b6951b18042ca4a8b83fa0992544c37907991e6e3df86b7887e1adc3cd4a8781120aea542c2d503ca0a52380c7d90e012a0e4c586fc8d871d1436188170d0129fe1bf8a7e95030a2415c4a7f862626aa53ec5bb091210d253dc2f30be629da51bc3bb146e19f253cc5b30b0e082410188bb0b86221a53bc3a90cfa29d64cb83cc94e7011c024834e94e3184c4408a6f8b7e16a2536c0f7067929ae1cc833494d3031c0544a678942131a532c22708321662531c537094a134a530c3b3079926e64dc8758903f12842604795903e20843a046ad8d5a1e5421f4a5f86260ddc19a4a5d85fa296e247863694b31ed433e4a579016205a16cc5d50c420b7c16c836e94ab02cc05883d094a7067c281853c94a310cc05a842c949f03dc27283370c7a12da4c3c9870669293646b820312c1292e40b87b190161ec2524c3bb0699291e24b84d6948b19243464a438ad616523cbc797087d290611c81ea8d9f1b3c3ac8364947f0a141ba4a3d893e130a35ec6bd0f3d28461e28a1094530dc41ba8197145128ee18080a894730e2c1bb88a6946f1a5c51ac9d3102128ce28b854c946326dc25b4a2f86220ce2516c3b307a128ae1c5838f117d28a616b80a8944f1f943638747067928962b385929447085c1a24a218456287e30185948e1b20543864a1d88d21a1a50dc3d30e871dcc1888742943317e433e4a178c86165250ac7fd1031284e4c3858294230f1c0544a0f8fca1ff43d94a0d85a2065c0544a0b8d8e1d1a387c51902d61c3c36187450f620cec31e84b88e7b1ff439e4a098c6e161c3fb87e1902a1f82503c4a10985281640787048e73205439c49df8a9a277c3d74a038c061a22500c9750ee527fe407872e93fb193434646bf8fc21afc3fb8636921f243c00f49fb90a224dc05447e390161f8a46fc8df107e007a399c7f30e6527e646188d90d3e235a38fc7f30e3d27de4e283cc93eb195c2df866893e7274c3e749f18c021a3a4f7c98d0e4527b61dd869693d704c43a6c74d10421be24f4c095087e1b7c407879693cf1d343678771079d2796234868e93c719bc345499193220f324f0c7790faf1f643eb48139026277e40a87d093bb127c26c49db87660f3a4ecc9950fed27364e987f4938b1a544e2881e8ef71dec4e686968eaf1b343ab49d78b8a16524eac13906c9274e410881e93a319bc32a419b8ace17042d440dd8336037408f49cf83620f4a3a1c6bf0e860cca4e6c6cd1055272e412875190161d424e4c4a10ca9271e0dd83d0938b20843b849c38d9a1d2a4e0c49f09a526fe09989bd8e8626ee40a86fa9373208440849b78d921d224dac5230cfd2006400863e9367025403486dd101a1b424d8c109068926be3c386e7812a1af437349ad810a02a24d5c1fb066926a61cc89a784120cd24d2c2030669268e1898681066e1ed64bd88168d931b243da49a186260cda4cfc2bb056e077c14a499d837626624cdc997079d26661e7867f132f1dcc4cac8151025264e254865493230d2c4c7c771131b20843a64233801e0064119498b90161dd20b4c16b02d201dc09e813b1313002c04a86af101e1b7a359c00b0d631acc35849878e8e26163fe87e493070c4419b49818d9a1dea4bfc8150f5d25f6005843f0d6220243cc497b8d861d124bcc15106e925de3a6834c92eb20543a1473f8dba203439f4973838e0704054444d889a007a4b8c63b069525be243851d0a9925b647788bd06f20ea44b5c2f30799) (ReplayFast.packedGroup 6 0xd5446449af88e626bc2114b6996a62dac5b48b7909ca21d25bccb7509ca224a5bbc2f30c6d2dd65ab84e5115d2d5e17681b107a61ddc3d084e309ca2d5a5aacb5509a92dce296869696af24c4499892b125e196434e855b0cd227d424085b316ae24b25b5cb6b10d20de44364b7181e214642a684bb08e20fa456f4b6996d221a4436888310ce21d417683790752019c1e687750e4e22042dd826503da07fc43f8b6f8b7e159c5b6c5990b2a11a40354b6996d22dae1bd8391114d2da65b0888711162254447889306320ea455580f103621dc43ba87590e0604c409b805d00c62d9e5b18b6584e60d8a5b1c31915be09c41b14b6181e206c45aecb5d0752229c47082ed00ce0f4c5afca83026d2d761e787710eea26343818131026e016c0338061121224944708b4f06322b7c11d834a96af17bc31b4b5391ce233c44c895512a621ec45a8b5316ae2d4626f8935121a0ea455581b105da1dc43ba8779131a1c0c3938b4f09da24a44a68067152e04d40768b5d16a22b7a5aec07309161b825a9c8b510f622645a98b5716b70ea455582ed0eea1c9c4a889290cae019c273894d0d3a19a44fa85b3129e2d660ff826496a722d443d889916a62d5e1aa88fc96a70ea455581b105da1dc43ba8779131a1c0c3938b4f16a624a25aac1170a692d4e0338b4d16a308ec0f7825c969b24d44868067026e04d45a680ed15bd2d3e18c823d06952d36039848d0dc12d2e44a888f13112d2604282b29553192c2614a8192ae07e4491c9111272214c4c4491f85d6178c4f4491b8832010430482ba922f0a14599801c92270cac595801a921f0c444058337121725d43a748f58ce61422463c67302aa14dc28448ad89aa135c32d842491230cac194844a90e70c5418b86b290a311ac263484d88d2131a402c673100a0dc2425c30306162082423c52f0f3e1adc37a86bb0ac21f72422c5eb1139208650880a902960db2403c807102b0ca41ba480f8ca6131a406c867040621fa405c31106992026188834a900f19cc225880506560dd22d5c5ab0c8616ba402c1550895200e00d87f08ffb194c194871787e2131a107c6ab0d661c5c3cc85f7041d1fee00d87d88fe7139c554401f90aa007a3f6c8650fd91fae43087ea8fb3210c3ec47cb90761f2a3f8c851121d1f2642e87c88f7320bc3dc47ab90b21eaa3d4c8330f511e9641b87a48edf212c3b747ef8cda2a02228c84d08a10fce02983f287cf21141f3442588f61092211c47307d6108a228c84708a1007600e84508027004c228401b8036114200fc913003d1fb6491801e8fd7247c00f47d991ea007a3e5c8c7003d1f2648d801e8f7321cc00f47ab922e007a3d4c891003d1e96456801e8edf242c00f444b8896007a1f9c3f3003d0f9e1f3801e87eb0fd400f44438886007a1f8c3f1003d0fde1fb801e8d771dbc35d476d8ede1db2385c76f0e1510fe3e5843e812b1f2c04a400b8f96002a3d1c7cb0f911ad63f986b48db71fcc36d479790121faa38ec8090e391e1640487848efb203c3cb46af901e1aba3b2c80f0ec91b2e40686ca83231df40c840d38efa034a018c77d00611cb63be872c8f3b202c3ce46c190161b023c6c80b0f191c4e40a87128def205437b46e9902a1ba23adc8150eb513fe3ec84fe8dd71f6437546e18fb21b823c8c7d90f211c463fe87108de31ff437846e58ffa1b9235cc7fd0d711e863fe87fa8f1f1ff43c745d39042174a376c8210dd918fe403863e8f3b201431f4713900618fa2e9c7ed0ba51c463f885d28def1fbc2e944ff8f7213fa24ec7ab09391bd63d4849c88c31e8423046f38f4a1182378c7a308c110fe3ce843e83231c4c0c846ef8e220642069c6f701a51bb637880d28dd71bd406946e98de6034a05dc6eb01751b9637680ba8dc31bbc05d46dd8dd202ea04ac6e501291b2e36e80948d8b1b8404a40318d9600c2360c6c100611ae6362803080171ae400546b58d6a002a35dc6bb001505a61c28168955316ec5544adf808e2b7a387c0fb0e1d2ae62708ab885b311fc16c4a7b872629ea4d9c0451365165e2e0859695fb196457e4a8189421422524c5ff1501288e1928a228a6b0c64524423f809208fa24ec3ed0939103e1f4840e892311d429a441187d21042206c3e9081901a602280688847012c211441b88e21242035c3f108350136026806a892b11e424a411f809e047a125c0510495091e02882468a7b11f429e441d87e2107220fc3f1083d187e23f861e8c4311fc310424980a20922212c3f3084901b6026806c94a711f452940dd809e03721b9c37301291b8e29186e2968f04e40bc4b4584860b82357c6af00152d0e1ff8432968318bc31b861505f627a259fc28705691d8e3be8762967b1d043acc8210eb128360638a0c967715ac0f54b398c76160259bc63b0671200623280c88fbb208440045658016159435d876f0fb92cd6142836e966719c41b74b31850e07aa358c14500161ac4383473789ae193c2d4472f86d20aca35ec27d087e1af439b4705901e1c143978005828a001413e4b2f95b20cda596c7b506792cae338828906dd2ca61cd838310d92c9e1ff857e895f12bc25947158e2a0252592c5670cb616c238ac6dd101a1c52591c65b03352c46110859c92ef20844bb46e3873603ec58844db88fa11e42ac44d589aa191426d43738fe6)) (q (ReplayFast.packedGroup 6 0xea45db8771131a0a4c41b4bc58bbe18da5dbca89116e2da60dd82f907a10a4e1d483190a6a0d2c08b865904722edc324864d0c9619ac33688ad0a5a294c29e869702ee05e405180991056038407f82930116260422181eb03da2a245b44bb78d1a177c5e2864f0ca6129c1fa8bb70bb217ec0f581ed178e22bc45c8bc980ce16ec17c8aa3154a09925e3c2ed06f227541e681390ee605e439c806f05452f1645684d914a610940bb80ff07e60c9457f4bb78c9e194c25284a707ea0074236817d02f2038409c815901460a4c0f581ed13aa2da645787f3116d27561768379079a0d943ad8772906f0ea418c88b5129a24a417683790376139c1e68b5d0ee203843ac89d502ed20be1e5835b0d16192c320866b105e20dc06e81a102ee03fc08f4b5394a6135a544c2ed151120de34784d709a60374212817913ea11b4306482f8d1e136426b842513ea1834232846d0ab6294c0bc403196a620bc0188b69174a22ca417cb6b106e20bc5cbcb9716af2d5c5b04b7b836614642718b7b15712ece345868f0cd619b43038ba8975b0eec18c8bb30a691af61e58bad06be137c35e8bb7110a23c4078837b03620ea41e78bc38eea1c0c54c8932976f2edc3328bc0976f19945db4bbb87520c640d88aab0ee21dcc3ba8779131a25fc38187d717692ede5dd83a903622aac3ba870301e22a64345868f0cd619b4303801d00361dba35ec29711ce243449a895510f60c641d4837b03622aac40187710ef21a744c6875913a61f5c4a6896f06c60d2c1b286950592174411d81410d792eb61e58bad06be2edc43688f101e206c45e0869d11d20ecc17c83d10eea1c0c54b88e097831a2c347866b0cda181c5dfc01d0036237a5dbc3a9176e22145dd869d10fa06ec27182f907a21dc43ba898d13a61e3429a8697022e14b426a887508422ef60338a7c97771a2c347866b0cda181c5dcc01d00361ee25dbc3a901e206c455587710eea26343818a99176224cc523c0f103620ea455587750e062a6432c87790fae1dcc4bf869d148d2ed607881370262016c0308bb50a32153425d847107d22eca5dac91112722ece5c3834a948f06c4078892b09c614645508549096a045c2968a46976319644998baf8d161a3c325866b0cda181c29a801d0036045c1f984d8975b239c4aa895310f60ea455587710eea26344e9878d10061a744a685350d2e045c29684d512522eae2108b9d80ce139c53e48038d161a3c335866d0c0e05a600e880280632d4c01881691112222c43388a117262e6e1aa888c972703c426f83a903622aac3b987750ef225fc38187d7026e13b4449889b0a32153421584ba82d300c45a98169117a22945cf8b8b90d2137c5b58b6082d300c426f8b53172e05a4482891d12d2217c4a288ef11060c64078838517161a844ad83bb16cf14640d98b9b026e04c402d8061170e0d2c3a7875b16cd2e1e11e8b8697171a2c347866b0cda0eec5d4860108ca25841788b8183fe24c427880670aae16ec5b982650e5a20aa5bfc3bb070a0c644c6875913a62d3c1b2869706e60504214c7c7092105a65c88b9d17222e4c26f84ed16fe10a45c581b30a3203c409b86f90df61bfc381898d0e1a25fc36387d302d612ec2a4854d00e60fa423a8355119220e40b4442983661464078884111e623e447b8067152e1be437d86ff0e062634386897f0d8e1f4c0b584bb0a9a01cc0b4c429170205a41dbc3b7169d2e5e26f8b6b05da2e9448e894511de220c1d480f103620f343b887750e0604dc5cb8130974b0bb45b584df16c221b4416887110ea0ea403383cd0ee21dd43ac89d30e0613b443e81bb16ba04d407380f502362e8618c836306ca1a5c13984fd0d6100c65a98b6917422e9401884e516f224c25d4c01d00361faa5d3c69f0d3a23fa5d2c889111a2e8e1aa88a0974322f44528b9f86aa22a2018c031173e23bc1c28882973f2e445cec38517252e6e18c86f90df62634386834b169e05ac11d807302d12e661388988972f018402d8319131a0d2c5a78b8784762b7a0aec5df0d1d00c60188905126225a4477888301e205743508b8712b50576078893100ce251448e868b0c962e141dd80f10632019c08b88ad0a5a1a5c41588230eae1d8c366897f06962d3c1b28137047605740d78adf172b100425d4031972200c45c9c86b06aa21ba5c8c8db171f0d54460403180622e36483835511b100c65c480309717019c5bc4b8981e21a7c34e88f711fe2e1e28c81b3152e2dee2448ae58e062b92018c0f10cb219a45bc806716f606cc0d381af16fe156c0188b8582661be45c1c98d0a690b961788636806312042d982e5077600c25b1c6370e4e1fe2172c0670e461e245c08435086e0fac239840115be08f417282628063011c03380f1131a1d645a789af086a1e4c3968b8116c601dc20081fd00612d8e5c18355118a232c5b14b8391e623e45b14b7b8cb22de403386690b6603c409b86f90df61bfc381898d0eb225fc36387d316f62dfc28c854d0976122c2008b810a6a03c428c84bb07d215342388b71076e2d8a5c0c23b03de09825bdc0f100ce04dc37f878f0df226342d9855b090210dc20085350f1e019c21a847307d61b1c023811b16f60edc1a4826304c20bbc0f78ade96f72d3c5bd4b7f91a22df61aa88fe96f71e3c21a89af05de01cc3724b7991ee) (ReplayFast.packedGroup 6 0x10e426f84ed1266257403381bb026a04dc08c82548873056c1d48a8912ce1dcc3f08955087227d44b181ff126617bc551443987520c645448771131a274c417853513aa1a5c08c811b09fa0514248870b0f99095607a8ba1011e2eb201cc3a912aa2d3423c895512922484431803909be10e4276893304aa2572558c06705f216ec55842558376019c1d483190a6a09541a583d1047a08ec3ba87770e0604dc07080f502fa2b7c037848b0dc910e621c8a4789da257221cc98d0ee20ea45b4403988720a5c1d4894b129224844318039176219644b3806709ca19a44fa85b312c60ffc17c8ab112ba155429683a9063214d41a5823d148e2d463bd83d080731d4441283a900721a5c4ae852d0aa910e61d48439169b22140d880f117862aaa21cc4790cca0a5c21c83a9063219644a4892110c614d41a58117047a24cc033882f05f216ec52383d10ee21dd44e987030e4e1a5c54c82650a5a03840f68ae709ad291e272806702360ea4523482f879614fc353425589ca019c18c83a9069608f429a811b05ee09545d689af01ea2d32224c78f0dfd10e63a88825131a1dc43a986c70e9e25fc3ad83a91292218c34a8697087200e63a8882507521a5c2968695131a1dc43aa87010e9e1d6c0ad83191292218c0dd84e30a6214bc1e882f705ce196404a83730e6a1c245a783670ba209f40e78b510fd900c6018803908922394473882f15b30a4c5e0482f8d3a23a40dd83b305f22f4223cc087020a05f2224c3a908921a7423c8021010e05f40708105118a232c46788d10376138c17c83d10ee21dd44c68703175a018409b44798cca1a7414b882f08f211f423d8b54905f0ea43a78753131a1d443ad897f0d8e1dc4412882f07521a5434b8b6915b12d4607f84a702ee037426b4b4f828a033c08c813095b311dc1d4885308730be430c861507a206a40db86cb012a0dcc3bf87350f8e124418c843909ea13f41b3827d000208ec0e9825d04be019c096812b0b6e103c25d482f96d2253223cc3a90d3a14d408b8479105e2da456c4b4d826e100437f878f08652b6618c83a9069608f429a811b14e6244449c82f912560f4403384e50b76291e0db8121175a0dcc4d784010f8e10cc3c4878b13a625fc34b84bb09ea1242417c6590ee2274c34b852d105e1a3432584d6905f19642ff8607105d20de24389e8905f135426b8053094a129c00e83f48d7b16e45a14479929a06ec17c83d112521dc43ba806709ce274c3c6869714fa14b421084d488931a2c34786490c961904335866d0bbe181c30184790526112435e4479875211f423c847b0aae0be449d81bb07a21dc44c68535022e1372224c3a9003600743d582f90b6e11241f983190a6a0d2c08b87c9047213b426e85b10a7a028c31046bd8cd216cc35e847d08f6134a35ec3a90036007417c8baf08931d4c4c687510f421dc4412863707a21a5c24081bb0a5a155c00f4039806200e443688e511ce06c407886bd05261a74474851909c60ecc17c83d10ee21dcc3ba8779131a25fc38187d715b22ed201cc0310072199434e83a9052e112435e8021105e291c43e81bb05f20f443ba87790e061e343eb8bcd10e920be1d48319109e243449a887b06f62aac3b8898d0eb2274c29a8bad06960d8c34a8119012208ec3f9c5d109b7002c39a827c889324dc5238878807300c401c84df089211f423c893710f2155c5dd4039806200e4224c6bd05271a2c347866b0cda181c0094039926e21e426d893b09c62eea018c03105261124460810502fa00e41a2864d0d161a745e944498752112445a88a5020a05f401c83450c9a1a2c34e8bd488930ea4544877113a626345e3877685272dac149886d114e2e5c473429380620084224869d16d60a4c43488b517762e2c5ba4293905e0ea418c869d176e1dc44c689d30eb22dac1b1853514e609cc08c811b05261fca224c03100422dac2248869116a06c45c580f116ea2d72417cba516a221ea224c3a915121dc44e98759131a0c645b583630a6a29cc34b82730232046c29687f308922e945a844498aaa0a4e0d883a915121dc45b5898d169e1dd43818779052611242718b608fe721c45d0444985da21ec4948b5b16990a4e5b5894d16ae21f2018c0310526110404e80a508922334045817d02f203fc0ac42938526229c47388c107660bb43f9869d11d206ec5e847f38d161a3c335866d177e1804232846d11d605f40bc81ff01c203fc0ac819f0aae23a43f988e085270a4c1d4882f0d3a2edc3b887750eee1de44c689d30e061e343eb8bc7115e20dc45b8bd983762f325e3c3a9169e0c6429a8a730d2a1a5c08c811b178d20be1d4868b0d1e19ac336882f131a1d443b8882515121a5c2968bd708ca155c5db4bd7803600743d2482f87520c6429a8a730696046408d823d105e22d42768bd5916e06ec5db88af0eea1de4381878d0fae2f32417ca890ee21ddc4e98695178e1a5a149c293009e0144029865910ba1364327864b0b5a198c3454293905e1a745e983a905262edc46788d10eea1de40dd87030f1a1f5c5e688c897a7229c47388e905da06ec1d98bd187a21dd43bc87030f1a1f5c5e688e0979f193c2694bcd89c6019c2dd8489153210dc5e5c4b10a992f1e23b815b05da275409c84fd02f205140378709140a0dcc3e18061036e1b9424784908527))) (q (q (ReplayFast.packedGroup 6 0x220c03a85df0bca17d4346864b0c8201bc4c689d30a6a1a5c08b852d09e2135a037c6f90f121b0403081b9091e096c36e80e100de05f2360c31916c2251442f891d08c21a5c41587570a6a2eb408d805b135e29f449844618a5e14c44f4425b80c206e409b407b89c60c641c280f116cd01d6178831916c2138c4a2885f123a096c4c689d30a6a0d2c34b8695023208ec297861500ea038407a8121024605f45d686bb00de123c3cf86e50a2a1f542a640758a6a04642718075175a07f403d407585e201840dc848f026e1bfc372807500e225f203dc53502362eb4373805b0f3e121c28a807b080e1b04230425b85e20c645b0894510be247412d80e101ce03d40be817700de04e45cb874f0eb60d9c13982750d761acc5bf4b978a6a2eb40908123091e1b725bfc7530ea2209434b852f0a621e7c362848700c206e4372425b8fea1be4178831916c2138c4a2891d16fe07f40f7833303722eb456f8751170a209412d86970a8618da5bfc72312622d3e03385bb04c92bfe2dd893094e3241446b86a112b622f45388b4f15fe220a5bcc51903662d8427186f90f5a1f3c5da896f0a9215343a8852f104a1a5430a8531091e27a25a7c68d0cda19ac326894707be2d3c1a1822902fa02245d44b4f928e0d14543801d16a929c648286a112b629c457fcb7b126129c645e86070bfe1a1446b8947110629c45aa8341003a259432d84a515fd29c630385ff128e288c0be8177010e2ea40a787ea866704dc098806115bd0016018800507760cca3cac05b04c11bb624d81190dd90cce3ca833304a90bbe177807305450cce18c8a71100622d40fd83330e9e1e2c41185350d2e045c296892900ce1a2c494864b0c822bf426e84d7129a108426f8a7c8667200c45a837f126e0cb44ba875b06662d6c077887a900724dc149880294e32d3c18c8b970e82274c34b84750a5a263440482390a6a046c08b86590d2a29cc3a389850e7a1b1c3a487d70d921e4438087590d1e1a2c2ef86490c962ec41bf81fb05e20d945bc82a3027201bc0bc8a7100e62ed45bf4a7194e221fa5dac4e30a7e06cc5da4bb18cb2137426b8afd0842137c4578bbd116d2e5e07b8a7f067222cc101868f0d1622e4335866d0c022e260098bd6969f03dc18c8a950bbe17fc3038603169e080c19c87410e8e26344e986c7130a1a5c23a8b798b6e161c1f4840b175a018417d8264969f1a2c336893f0526007400d87aa8f2b1a7c5d38b9711fa1e5447b47fb893612d23cac31916c203dc27180670b7612245c2811b0cb21fec404890304722b2c48086030b7e159c2ca85a903da184c19c87950d292b2e10183ff06722b2c21b47fb80ce138c4208753169e1e3c5d8429b935e29f2002c3bb000a0a6c1aa8b9716f223441aa88a505e21964276855b0aaa19a40ae84810a5a16cc3fd4b7986aa233c27188a51196231441c8b9706320bc45b08b790a6a0d2c08c811b0476232403385bb09121a3c2ef86370ff21e843c68b89176329f40dc89ae96f30d5446787530eaa1d443c787010fae209434b86950a6214bc30a8bb1179a2de25d8c8cd1196231441c81b90dbe1df434584530cd619b45d7c01d0036004c3e5429b800a0a6c47f8b9711520bc45bc84ed0b76156c2aa815d090214b43fdc637139a1a5a14dc8a911fa138c3fd88f911e6210418c82f116c20a6a5d2c01d0036004c3ec4b9786321a7c5d388fd108223cc47c88a909c60bc45b087fb05372d3c29a834b023208ec47b80670b7612245cb8b890d8e1e843728265053618da5c4c48909c61f5437f88270a9a2a6434a850b0a2a03d430a897c969f1d4c3aa878f0e021f5c5e688f68ff70c645b082f111f223cc42081ab03721b9c3fd8535175a26bc09381fd11ee16ec53e8265168f1cb43c947fb85e223e447987530ea21e8441286970d2a14bc2a186150f3e17d431b83a58b7623da002c3a5077600121d2c8c313f2233454a868b052617fc303866d003a006c3e54005852e0e9434f800511f90e961aa80bb8d1619b434786070bfe23ec149801d0ff5001634f8ba709c60e940028b8906322d8447c88f3108221bc5a788f700ce12245cb82fb168e2a64070817702fa04e403783650eb602ea5a3c6f90dfe1d64372836500de2d1a5cbc0670a6a046c2718bad135e03d45d24b75889204da5a7c4e306321d3c3aa8751172e1d6c38088250e120d9434b818909fa2d3a002c31916c223e442081b3035606e41b980950dce1c2439a8787000a14d42118119024e23dc53e87890eb2274c1b2869709fa0512002c74f0ea21d6c412836506c61a5c34a84fd0ba200121d2c3190d3e2d845d384e311f221045ba8baf17120e925d7c31916c2138c47c88f310821d9c3b48785172e14d41a58423023208ec359805b01ea23dc5d2c1371743112453e4b978eaa1d443eb88250d2e1a54298852f0c2a0dcc35b848f171714542a64b75836606ac0dc83a50eca1b7a5b0c23d0c320d2c5aec9cb0d292d6e347868b0cd619b41b2813902ee05e401b846d0036044a018c03116af0f2c1af4b55820a03fc3f54031887200c25a6c4ed0cd12b664ba877314c127563b989da88f3239456c443987960956196835a807303dc19b40318062255447888d9007222fc1bc8255172e221212ac3a915121dc44c6875906f21dd438189d312922484431895502b6) (ReplayFast.packedGroup 6 0x723dfcbf9096a301c3df4c1584be009413146178c2e1e62609c31916e130462858548981f011c0228134981b11c423b863488af115c22a84ba98170fd41fb86548ed7002c3b54c0988e211d42a54c07896a116c25b47bf8d6e1efc2944c058d5e1c6a601cbf9092130061f683e9096d0eae0d483ab079d2ffe301868c97fb1abc3e1849097f70bdc0db83d097f3126427a84b497df03dc5774b5b83722d6a5f6c4fd17b5103e36586df0efe1abc24d84b5096e116c20747158306061434b41bd8e2a06f25edc0d10d612e4e23b84750d252dc61f683ef0fb92d6e03082fb091e1b8259ec53117b529161de85438c321a521d4cbe10b0e10143be40af948a166a002c0051116226445188a10a860ea40578b3d16e22e4c55587710ee626344e9897f0a6a1a5c08b852d0cb22d6a5b8c68f0d1619ac3368abf0c0e221c1bc871e967b06ec44d868b0cd619b455f8ac109da156a55fc89717dd150e445888d06aa0eec44c80af0632222407b8abf10ce0e0419b890f0e821d2408b898d0eb2274c364834b06c61a5c34a86590596075c2968543167a2d6e26b8555092e2dfc44d4b3d81ee0cdc3a487d70d92137c2768af31136224c02e806316e1150e0d985430aaa226a55fc899111203dc44b868f0d1619ac3368abf06fe221c149860717d92afe19b8b3d16b5150e0d984ed113502be4478831112a1a7c34e888d113606ec5fa8889015e219c38f83790cba19943318887157e22745fc80e10a852fe644b817702fa288c04480870f520c9c0a7834500360ac4335868c8a87138c1d4816b022e224c24483ff0b6a2fe424b84d909ae1084296842d0a861a5a5fcc3a9063212dc3d6898d13a61f741a586950aba08e444f8bf78c2616a255fc22b0c062afc346416b8a6a1d3455040af8376138c1d4831906f603c428c8aab0ee21dcc3bc898d0eb2274c38687d706960d8c34b869502d625bc2a682cb0ba202bc230471f87520c641e78771131a1d644e9853506960d8c1b286970d2a046408d82cb03ae13f40a2823f0e3e1c225fac0f7177f0ddc5df4bf38a6226ba5f8c5ed0f312fbe0098bed803a006c3d44bc181ee080c5e04b6785f206ec5b383d297d700440894be98b762c525f3c7a10e8d2f9606b811297c7152c315869897c317842af858097bf126428584b497bb18542f0863097b70efc34b446f890211ba5ecc1390a5a14225ebc0a301320c325eac9cd0c612f4e33585fb0d190a7e137829e97a30eb45444169802605a25e3c3ad155501d603a894e9787160c3f487e713861b2419c863d151d2e9647d8ba4978313943724bbf95de25d43b983ad079d2ee60098bb8964307ec5904bbd808e01140994bbb8e5209925dbca01079d2ed606b8178937726ec57a4bb181e214645d88ab897671f843c54bb18df625fc54e4baf8c0217ec5d4c8cd175d2e5e0ff8580972306ec0d8887c971b0be40dd8b6707a12e064bf84ba96ff138c078851909692de62b385bf0b29043e00c8011021d2d9e3bc87d70eea1e343818bd89597169c2d682dd0c4129c61bb82f914e1282617885ef0912282254dc50b0a2a1e7a538ca5f12ea1dcc1d683cc8907184c31840758ace16fc50f40318916120c23040298ace1e3c3d086370c6a177c30985930b4e0fe4210842c800b00c4002895511e225a4014807517191c3e3c687f88bcb03dc19c87490e8e1c043c886c709c6096c03385bb1532098453e81ab047a26ba03ac0f70bca01d44ae46e58b720ffc54f45e587760c6427685550a5a1a5c41589c30672259c10189f512c500a64b489070d46257401480759292248443185e50e9e01d4360c97514fd179607b84e307760c641a589670cb208e449980670b76122456589630ace16fc2d485ad0c26108434a8a7d0a871e34412407581ee0c641dd8b6109c61d3c3aa898d0ea225d43ad897f0e022de4412833904b61a5c34a81f1040214c42978615066629342a087fa805325a4483835513f10016018800511b623bc473869f08f22e44453831101ee07ec19c87490e8e1c0436380290d3e11e403a88a682bb004c5df407585e201d40ae845f89ca238203ac34900ea09720aec13300eb019c47040298d3e11e445381fb062203dc19c87490f221c043a089d3131a23b432c869f069a0d2c08b823911c2019c2728a990d16192432586970d2a14b430984dd15fa16a421088e90b66150c21a4005806200141dd802912a601bc45e82f100ea256c4a3868b0d1e19ac336807b0c0211944b08b810ab501ee0098ba880df251c0374075928a217c48e840700f6220c0ae8074880f251c45e806f85262eca014c94510be254c48e890506321a844ad84e316c201bc07b802900f629fc44187410e9201d44e987010bca17d434b825b08c100a607b831916c2138c4a2885f123a22f4360898d0eb2274c29a88090d2e1a5408c823b0a5e1854203806105f606e4247825b14e21bec37f89750dca0ce422f802912f9101e2978809047614d408d811906322eb42308a4d040201e4203838103661c3a538c2fb091e096c37d86ff12ea1e8419c82530c6d293604a83730e6a1c2413e86dd828a0d9a360c0f7065a138c4a2891d06321be43a087ad04b60ce40f681f1040229345d683330c061d4434688250c921a5c2cd8541153501be4a989050d42256c271894510be247453882f100f6)) (q (ReplayFast.packedGroup 6 0x334e020806a88f3277c46d847905e633da23cccd311163384669888b19f619644ef88db0cbe23a40dd866909d6239c07b831107660f443b98975066e11e451c4d09931e202a683c9e107a134162ea861e9a0712242dd863499ff280419b4a79891229e24d2c3111349334e4ef88db0cbe23a423c868f0bbe33fc4758cd31a0319b43454cff914e0be42db81ff11c2122467ec6370ffe1cb466b4a7989c215324efca7914c50456273848901e206cc28c89de82230444007811494f32e3c53c80e101ee239c67cc4eb147929e653c865f11d233c44764cf788f2229a678c5b311ba238c2df88eb11c22b74101848900ce139c3a487470e021e44363813304b610dc1308403170d29e634f865f11d220f41aa88c1062223b432b866906b2222c27588e111ce117c4758a790bc91dae3b583a097830d3c3a6813294f307b40fd8b790c06229a531c3591115197e53188e70cbe1a741ac83551116230453c87490e8e1b244c288e1178223ac4768cdf8b7e2d3253cc0f715ba337c4754a638d3a13bc66e8cf70d1d197e34e865f1699117e2dc83ff08bd28b607b890e8e531ca45a7465f99e220fc333865f145a334c2df842514c528b667c88e711d6199c67885df11b61a7447284790d16229c336866b02ba11942ad82f3034a28b43b987e114f20ffc4704a79914e16cc2c38a7903fe336c4604cfb8b8623b267cc69d19e2199c3458cf791ca192c336866b098211a40ae4cf58fd233ce3968b4e99e31a743474cef86222b6419a445f88be2f0e07b8bc299db0c4419a4ceb834a0012674c1030216237a673c4e719cb06ec17c8067091216ec09b86ff0e061e843ba87d30c6a0f44348854a99c71a745a64ce186ae230266fc68b0cda334c3474cdd8d3a1a2a66dc35711152ac62738ab099b31e3c3ea4cd785f22d3a66ac219045a1132669c8e50bf618040ae4cd18ace16b2667c1170a5a22b24c5c98b07a5333632984c29997131c2c8868c99930ec40d683ce998f0e3c1be88c0998b1e843bb4cc3879e28046154b5f8cb213ac4e04a1b81e6286c1e9802516bd28c60798a31026e1bec4ba897f067200bc5474cc184160ce2518c025004e28c259ac329166932fe195814d06e132f60dd81190d5e1b4c65e83d10eea1de438187d7026e152c05a848900d132f615f82fd15bd32ee18883b30699293e4ba897f149d2f0e1018bc30c7618e4518ca3106712f0e1018bc299731c043eb8131161e152265bc195023d32d626084c318fb00fc20e45e98bd231f2659c28f03d532c618d831d0d5d32a632784c496cf239c5b388db195223846538355118203dc1018aa30fd232be4e18a2e99571a4c4e6862e96cf2d9c65588e8995b19f44ec863099570be42d986630cce15542ad848119461fd431b8ca98bd6329e47585bf11d9328e29689d318430ecc34b4b6791ce138c28b81bb16ce0e3c1c988c1114e328c475822b11c230842448ae51531329638187d29947328c4734b6796ce2382651cc8711c132864c288190cf9327e2f58203193b19f43da83349937138425d8bdf07f627a264cc38318561ed45744c978cae16b42d382dd85ba091a5a6c65916991ebe25b87af026532561b280d10b9b0d8c1b285cd028a1c2c3cf4c9381e206c454c4ad78be60bc456b4c839102041464140b78b762de42ef80b6992303fc1a24c8f89c6145c642867a991b11c42398c0d0e1e10d2645c78f0f65273e17c89ce979b0c9c19287ea9467138c24781b9146502de27280670a2e122433d881d102e206440d86cd0f1a1e843eb8bcd14fa18dc05b81ab05d226ba644c5cf0fb9321e27185eb0b6e019c1ff8c8697e712242dd867b102e206440d878d0f421f5c53e86370a8e0ba417d8bf2990f145c244867b086e1e3440b4ae189c62b824cec5171339321640b87b10975316649c8c589907220407f87c89903124434b4c7f893612da63ec55f172d31ee211843498f306040c6854898ef041407f87f098eb0c7c2b0871286430c8424d871298e70e244da4c71830204ca637c55f0afd1b762e886dc87730c6408d83b898db1e642b086b298d720b443889e898d31df4612854313d1308607080f1068a21b419383251842237c633c08702f931963f0897f0816081454f4c6386323172630c37d0706230a62fc3bb0d2931761dd836698b712642594c5990a624444f44c5785ee06dc1e94c558356046c09a479b8c2a1a52293c79b0a4d061e0c3836498a721f407f8105003d076e3ee81db06cd314629085f10cf502de17d80b70c6d313e1f683e90965313623884770c5d308e2b08c2298972ef460089e8989322c441a88ab13d1311e3368abe988b018c09b41ef83de1acc545c05b151507be0f7823b04bd310e1a58b87069931060db86c4987f15ac2cd4c3d80b608141324c3b84ca07441314c1d983a16a21dcc3b906990ea65f083a90bda1df261cc0e712f930de2f685e10afa1e7c35d849b186b039c25b47a78c6218dc165841b8f4e106a4a5c94b003a004c00d87ec986719b40b44c3183760f3a0b4c93702d130be335866d174906be03081af026d30b6335866d175102ee05d88a898570c4c01c4c2985e20be44544c27984a2b7c36f853103561bba612c3c307821b7a611c1f30b01308607f810511bd307e03081b7026d307611c81ed04bd306e1bd8c19836a0f3a60bc217150e) (ReplayFast.packedGroup 6 0x222c23c88f106b20d5c46d88c1198e0ecc188849f1a7e243c19b81170e822bf44e98b7293ab188404d804c937f13ac24f80b711160d6446d835708f223c466388c103762754188897519d1247e17e85f1123d0ec605b888b08f223c408d89bf11d20d641ab88db11820ec46638d09199126fe05b888b137e06a457dc35911b526fe08d84ed016e222c23c88f106b20d5c46d88c1198e0c4468f8afa931302dc66d48e1937e2b7233cc7a10dfd16be11e823b1311117e12881328343068408f40b791c216bc46d8355118223b423c88f100ce02dc2d986670b7e198c475845f0bd6080c473849f169a2ca433c88e909ce33c424480e1098a0fe421b8bb30b0d2d3610189a50e8e261465e8d428cf3130c0e484c10ab6041c231841c816f16bc46d80b711d21a8c5a640b780ce16bc46d835511822e3c23c88f1107a237447184e7016e127c2758bfb0b7612242108a7d0f121e4c3c689d313861b343e987f919d219e45f985470a9a17c42f185310a5e06e463446798cf2143428d84c30c5e03846954ce99a7e0cda05bc8e70b5e236c1aa88c1171e23b423c88f1107a321c2f288eb03da02da5c7c5af171e236a65ec3f909812e3e1888b8e8b5f16bc4704ca989c6145c2a44ca799621b7a2d7c2f90b5d27ce34b89f30a912fee24f84eb0cb22b1e68e84c2914f179c0f9897c8b5f16ec2d747af8d2a272c1a845af80ce0f2c126847911e216bc26f84e511ce196424f835b07662fec11c88ed0f5e0f341ca886d107f042426147af87661ebc3b8877513a61c9c34a8cd70c2607b42d486510ade33a41a245af8766229c47384eb049a0f2c3d78067114e239c5fd88ed0cae20fc11c835b158e1e4c41586950c2616bc2d484210ade10cc67483f919512b1e03386cd0eae1cb4099834d19ae03841878cbc907f20fc08b849f09d6277445684210a5a1a5c41484c10f222b1a5fdc2631a6e1c8c393811713a61dd434b89c7093e14b457e88e8914f019c3d783cb049a237447183b30cb20d6c45382631a6e1c8c392872b0e4e26344e9897f0e021e443ba834b0d2a329c5fd831b0c322b7a453c65908f223c4033823911da353c2ef85eb0be623ac453822b16f1353e5ea86130b5e16a4210855d0ace23ac1ff8433176615fa5eacbd50d2934de13189ef06a1329e07a8401026610cc25b8d37022e108424b84d89947039c07a86ae8f5f0ecc3d74b6781ce04ca58ec51113d11c3e31b870f086d1ebe47682f908f223c42df88eb0bd6238403385b311ba238c651826319ae30f465381ed11821ebc3b987750eee265438187a10c6e122424688e9170e2c7447384ef15ce21b41ca867c963b11e447880670956139409a81a516cd1ebe47688e100ce16cc17c8ca3194e230466b81ed04c608f42df88eb187a30ec23c88f1107a23744718bfb079a0f444e38b87072a06a4474866710da1b7c58e86af15ce239c27280e709361eba573c10915ce130a651c8ed05f211e447885bf11d617ac2d987230e4e1dd43fc83d1138e18dc0d288e90902198c3338ca30ab13536658834e9a9703840974d45862226044e187571a8a0f325aec5ad0b4e08e43098b5d101135264ca87249a8f15fc5d9842c9a8b0d2c12783349a8711e44788d418bd6161a56ac2f115a92b26564833c9a7f03842614d3d867a0cd407988729a771b7c36286af10e6039419b4b3996720cd2572cae5026d2b5656a86829a7303dc33f881d102e270c3d88b2e9a6f137c23c88f10976145c27688e89a6b0ffc5e14d338c261a6a650c2031942161a698c3f9098d34be2f1867c9a5b247c33e4d2b84b604dc0d58d298c3218544f44d278b8616ba692c4bb1917322c21b4d238cf6204c2a34ca795ea329a690c51f0cfd266e33e83b3133533961c983cc997b07b41a24b1d87f20ffc47384ef021213224efc06b0c02237e34686490b29197e244854a88f3197c47489df11b611e433288e10766237c460835711162e3455884e711ce0fe4672849f01c2131246fc311065a11e44ef88db0766197c47088e909121974332883d11ba238c0dd84e706b609346908cff1472237c4738b1d13d6045c26c84d5092e14b4518854b0f9e1f6c4c689c310120ce40e88cbc93d727ac4054b1d93be236c1d988e10cbe23a441f8421084a345447583ff0b6a2c7268ec4d909a60684688c0d5023d2c7627381bb09122f2c2168d110f1a1f4c2a548df93be236c32f88e908f20ecc1888d2119fe0e344368a39065a0d6c47084e70cc6122432e8665107e127c68e8421084a130426183f9007e345447581010b6a237c216856f04821e242d489d3163933fe67f8c309a4311e43328d1f81c203dc51e88e69a3b127c26c8b5f0342047c06a84c29a3718ac34a49e193c2152a68cc567088e17ec68bcb7919a7334c2c940818d961b5c0404d158c063452689c3d1198a18ca5e5c1bb09120bf403183d10eea1de4381878d0fae04dc5e5842e9a23238c46e883d1a22122429888ed1a261ddc3ea854d0a2a0ed44d78461085a1e343fc86350c5e0be417985df0bc2222c45388eb1a2b08845bc43b5876a0bac1e84d138f1e1e84216863505d626ba688c4890a62186430a89af08c214541fd854d19b210b25f8c5e117e1343e24f84c09a1b11844d783fd08591d9636f8765074520de24788369a1718e42c24cfb81de2a5a670c63d1885)))) (q (q (q (ReplayFast.packedGroup 6 0x5c008841d08d211ac15b8a0d05a2212c0bc8a27833a0f22355c285002e004451f8b35122e0db43378aa90112052c070810909820fe4234841315860adc0f6821105c61cfc5538a27114624cc46c89631b8e335c39289750fc21aaa513cca11112224c44e838f0b6a289c6a04ca19942371e2db85bb125932866e3872519ae2324650892c9b8f25d43f08d4111a60e3c19e4aa791ee241c480888d0b7217ac5538b4e904307740f28245169220826e2c20500be100c13287250e561f843c885870c4a10c24fec9fd0689370e0bb817b017e022a6e0c3bb069503e607c88729b7f180c336868c947f05443398891147d2bee07b8cc115f60ce2632c0f518c936f607387fa9b770bec17484609b73189430c854d0a8e06e42304db78a5e1a4c31285469b6b0f141b64a0987fe28226d9c517193136c620c880e9ab325ec6ac4daf82a205e26d6c517097536ae52c833c9b53086c1a24da7810e0aea6d2c1b900c204d26d1c6711b430f14146836e8d9f04e43674d9f92fe2b6a40ac6711029367614182b29b3319cc0a8837096671764599477b8ef630c269ec38f1a7931ee10081f10d652ace4998d9b0b760be403384e509562524431892107662acc0d481b7036231ec6cc823d0dce1b7c3c38d9f080224cc2dd806712ce36745a7872d0f26108c2194d9f970e32c4099874d069936760f68021040a2dbc4b14d9984c61c8c392898d13a625fc1a5863d0d2e1a543dfc6150f7d31ee07380f502423662559c5bb05f2019c27283d115661dd411e823b0e061e3409b813501ea328c56f8783091a31ea6cdc3b3171936662d78d36954b07fc5ac85ef154a2a8a6cbc3290ade08445854b598b722d626b7c1350e9a0d42559cab304c52b1e24f8ac69a8719643344d2d84722fda68bc15111e9211e5b888468f4f01243d347bf98021efa5e5c4e51795324632b8d16941307fc504491b882a246a634c4e11add1bb607386ec82ab00540aa4611893e34b22d5c5711921014602880530b55182e30584470c21211e23a8846881f30042074c4d972631a25a0cc4d1681326e6a18c9a8f4f30343d347bf88ea1efa2f2c3110bc928262dd8a08923700ec48d4ca7808a329a650c38f194135ce1f48d729adf16d46b7403188ea00c24efc9df083d34a623b8d28906f11c441b45af809216ba670c3ed19c1118623a8460881b0fa42064c6b90ee31aa693c24d00092d2e4188b4a922f0ca448b46ed863a1bb23fec32b0ff92cfe2fe8b3e82ab19cc0aa4cb38cae349a648c329196531de1938c90935f012c4d748c7894e231a5c4c10918ed23964598b8882bb23940ae407b928e01ea2d1c0510b4531b63388c6c884b014c2124b3f84322cfa653c061194d307e0998c1f194f016c6534d95889204d26c9c28906e936462ff868893cf279c4044a83950604c26c7cbe70c6d36362718517071e34e26c5c77507a132862f58ca09b13118c24a4d55893e254a402c5ff0d1d077e1e2837503be0a420aac15506560064007844f100a35541ba4d878c060aea2e9c5d30fbd361608387ea9b070ffc25b4d81932a19ea6bfc419015d33462e08cd09a1b16d424484e70bd619ec69188171032206c298878d0f421f5c317854d0c2a18640dc8d0c9afb17ac28d850d1a5232aa401c80311692bee0fc8afa9a2f159c2d38acb088e175468b4d7b87f2177c6474c8b991612ca6bcc56f048216a26bbc3f90b3135d60a6817a8917122c21b4d7387fa100c4be4d71807e01aa6b3c87f020a359a6b7c3ff0912322c54e4d6d871221ba409c1b30a3e153440986829ad708844544979852225e26b4c5f30cf927664ec867a9acf1eac07f887e9acb19bc19183709ac723f417988b49ac3240c17988ba9abf240417988b89abb23f434f89549ab7130c260810307e1356640b8a189aaf2e9c4ae4d5585ae0a426a9cc250dbe354629886969a9f180c2ce4d4387da0fa425c4d3581e6017409b4d2d89d2130a2d1c5a3084934ae27285b91a69330e1bb8cc297730e6c1c6890690f321e45dc4d1f871e342617c83cc99e3127c2748cb499b7251c2fd860100f529a60c98a689993019c2738136997b125c5b9850898db19bc339894a97e70b5c16d81ea957711b455d4bb7870a0d925d9c4a901ae14225a6c01b0026043222fc45f069d2cde101831701ca0ce2594c4b70c7215fa57dc57d186e126425b4ad98a1e14bc2a446f58dea1f72531c4890a8d26fe2af8c6c8eff144c33f415f82be058c2a646ab8982130c1fc80e1166e160a206c6ab0efe1032074c0e9066d26260fc86b291df080c2c34479838a11e2445c0b711dd11e60df80a8876302cc05a8636816f02dc445847911e20ec41ac835711b6230466383b306222624516880b169a26343b88c309313048c0938bb7066d238e4e18d3a87a706ec1e943b1816e222c23c88f10762298c46d883d11c6239c4c488c106222b6401c48e3965211e447883b114c6236c05b888b107a23a447188e709d6127c0dd83d30ee625d41ab88c1062233a2471c1bb07a61dcc4ca85170cfd0ec605b888b08f223c41d88afb107b0d5c66343b1937e0ec405b888b08f223c441e88dd11c62624460831100721d044bd89d3102e0d6446d8bb30766189c34a4bb385fa1a0c29085111a592e3e28b84e31a71298e05b8a62937f239c4df8b4d91ce23a4594c4ef016e) (ReplayFast.packedGroup 6 0xacc10b81dd0d56004400c82e108f22aca125c01705be092c20f846f141a2a9c51d8c15829605e2553c24b113d245e500898288df2c3444f441f84960a1416f836d029628ec44f424b849a005c14282df065211bc10b82b317ae092c0f58649083d092e167824a88df240c168801705be004451f82851baa0ecc62c85eb12bd0ab61568285002e004451f801d102a052c23742ad85be0a1400b8011147e007440a814b14760ab448b888d0ba6227a48bc285002e004451f801d0ae2305410b891705be20540a58aa6982b0b7c1428017002228fc00e8815029628ec1568c871baa320460a4c87802e004451f828505be375465085b70ba62402640c1ed0566212c4808203118530561568c15118626444814c15802e004451f85df05be0a1448b83a70d56375442585d31422257c0e280ab182a377c2c3894111aa254448c863b081637843a78c42982b1fa44e18a911bad0ab600b8011147e007416f8285102a052c51d89170ae20ab444f89911112085c55342ad802e004451f801d05be0a1440a814b1476245c2b88329055a305400b8011147e0ab416885df122e0e9c10b8c599a12235260ac1eb17e6092a156c017002228fc48b83a7013106062db82050816350204cc5d31b2e15bc16f828506520264643809b856607ac167830c8133004400b8a3f050a0b7c35582d1138a174c194809b01320f2448b845308ca37ac055856f039e0ab406381eb02fa08e40c04b5180ce13941ff82630e4a1f1e4bf87e11651060607085eb05f216dc0c0874f0ea626343a8897f132a1b1c3d08771104a19ec13186370c620f442a2804517ba186434b87150a5a13d462c85531a52137c600890c887718641b941818bd60be42db843b121a24d45ea83510c32060456f89af1b8a24a221dc97101c217ac17c85b706960d440238bd503022d4423b861907d210ec1b9857f0f8e1f7c4e98c8f19012d4602382f917aa11dc30c81811a521b7c2888cb10cf6352460a4181830206345a849c59322174c6cb856f05a21aac00b8011147e0a1416f8dd50652006448a8857129e234c10b82b3057207ac17185df04720b3c5eb830d01562a9c1d98b35122e0db432584530272047c1af8de306960d4431e89c49bc71d3c4c68751132a1dc4412867b07a21a5428887151a5127164a78857122a046c6e3892d1bca2f540338afd1a52098c296851109fe1caa4c8c5d30ade0b4400b8011147e0a1416f8dd5065227146f181ed040624041c78311076626426f1c9c505a2378c1c78311066a25ec3ba83b31a3d37be52c89a4830b195c16f8285057207740c24de3850a0b7c6f182e31bd7321c1594de3802e004451f828505be37542e98901138a16dc1888d970ade0ca464382b303d608e41678b1f061a0384063817c990f174c6f549c58ba6365c00b8011147e0a1416f8dd505a222346cb81cf108a27124c8c2b303d60b8c11c8990938b0c441c783b3133619f4408881d131a274c4c089c319760d2c34a8715079a260c19a80cd05960bf40168b4a9043271468f45d38ba6005c355801100320a1416f884b0566085c559467990461a522e9c017002228fc142884b1b2e0b7c15982171baa1aac41082d106c2073c0d281c908f20af41e282e1122e184c22985d312ae23446f1889a8ba70acc0f682b70bbe174c44c8ded1111174e15981ed056e177c14b85d311a6233c64388c88ba737b44a78ded126a213c48685b71bde143433c80f301ca1aec359879f0e622f842af827b0ba519e64948489199219e43174def926a213c4868d0d125137b607b851709c619ec40e881713861ec456d49bd937a04c26f5c21704220d6a4d6c8170c761f8c2c0446f850a0b7c15b8017002228fc4d68916883f26b41b74185842e0a1400b82df056e212c1088bd705c61aac0088a3f1baa078c0f682d1135a2cd448b867105a616a420f85eb08a616cc2378839118a230c46788c907662a8c5ea87df0fd21f8c4e989810e5a205c34b83d104ca19ec0c284f5016234a2237c3110bd6327c1c788fd11ee2a8c3f187f908de18da559c11302f90b4616f86ab002e004451f82d11b9a0a1455982b3042e2c3445188d91baa37ac4b14ab38022005c51f828505be1aac1688dcd12d2212c55988a31476052c1b68a0d02f12ace4aa8ab3120d0b4616882df050a0ae410888a3002e085c46c8011147e37544b186ab1bd725546f4cd2b1265379e4c689d31976289e587869685a70b4c31042d1850a005c16f82b7109619bc194836f05a2289c1ba4de5925a253c4ab8b8d1139378e4a68d2b125537864ba8a9115b934261c78d091bb31dcc4ca867c8d5737646cb86aa85bf005c0088a3f01120b7c48b4d978482365a51dc017161a0c2451d4ddf856e0acc2ef81ed0b013776126835c8d570ca46e586ab06b9376e4b085eb12d1376635589649baf257c56e88d49bab08646e482b89ba70be444d4dd1969e12245b146ab893e13ac3554dcf9b8e16d444e4dc98bfa37222eec49f0ca90b7e1428017002228fc1948089010a00745088571102a19c40ce83c917e60b7c15885dc9b9b181c2ff801c9b97085c4d84dc98c0a00724d6c2d11359328644f85b712bd2a9e1428329002e2fcc15989ad90960f22355c285002e004451f83290d562a9c10c856b17e61304209801d0bfa205415c819d13592a9e35584c1050a)) (q (ReplayFast.packedGroup 6 0x38de2b38c970b5a00440ee8b6e9c6b08a41a24e338816160a716ce2d068938c6117821b0fd538962538e24857b0af405440f984de07aa074c0f9062e03a2608c52f18212806500847c8e2f0fd438b46798e2619e2597c97512fe2cba717c603187d38b610d822f0fb103e663d80f9066938ae354868a9c2728ac46c8393114928e6444838f1145230651c88c106f22292257c3ff0fc225fc2578a9c835b06b42a44cc7998e318446c4a019402297a648c5bf1921325610982230fd5061e0c38c949997332c5e98e129c53042451e4e278206042c6054e25829a037a711c03f0b3117d62fa807d054538863f2867c9c3f01ac044817c9c3b1064116859a9c37089c10a87ea943f088450f4e198c0a17f403d43af875e0bac1e64e178026006c00e87aa9c2b170c2124e138cda37e2708c3ad1115029624f80a49c1b03ac63d4d8582023612703c5ff00f531861968e0718c20e3c46d4e079c1a241a436ce07071a0ddc4364e0f802a00343e44e0d86ee23c2705c8fd071e2552704c8fd06ee239a703c8db070221ba702cd1d0989380e6fc85989c0305dc0bd8195017e07326ffc4a50a1137f600d8013003a007a6fdc013046137e620c841308a2006c00e83f09bef006c00e80130f9137d62b586549be7104c302859c9be303540864deb97fe22a26f2c9af0865091e28b82469bc7013c02984d89bc3258c69589549bb31fe46814dd781c232ca6eac567044216621e9c2f307a511fe272847e9b9b038467c4a419482098a4f0c1bb13c20f3a6e4cb1b1642221a6b5c5df0be635ac5bc44d38656007a0d0c1a109a537163c6842c814b1a345f984c10c0e107204cc0a50131092e052824a938b02944e24dc1814a37326cdc0a51b910b4605282d08d5702943554a69814a29a25a6c0a5169911e60528478982f029460b4013814a004a00dc0a500350a4e052829292270294489473f814a1cfa425c0a510950076052801c941b02945064a29814a28a2508c0a5142102a605280a892e702944b94897912e108a6b0c967071e240a5a9c0dd16a5357e01e817c9a9328ac4838399115134260838415099133be5dc8885071e21ba662c381111532ce1fc84c898fb129466d4b0f82622c3c32f4bf3898200fc2614a1d8982130c50e8c7c95c300fc01d817a848f091c5704bcf89ca24aa3a2c7450669291e335866d00f526de29b8947894a345a4a1c9b7067124fe01d8abb00d524ee2db8580926f038407b8718924f291c4b448fb99f22542459c66f0d191c6667c895488fb0eb423e447f87fe2a3a23ec377079d02964a38659179e249c27680a5127511ee5f983d0814b122423d847d16be24dc271871911f606ec32c80a508fe250c4598cb30b8624fc11c85a707fe16d41d9864f09ba045c1a88d6f0ea61d544c680630f1e1f5c3b8842d0cbe0ed429889ae9943009c4d9496b871625aa643c6150e213206020841c98b300944d948978d761e1a38cc3590149083600587190419029644b80a5128d1a0e082808702f514962f885250d05077e0ef837081f303e419e4c1998f61e6230fc5eb10290296052893b0c3e23ec23d847d16be24dc6cd8926814b11ec23e865909da0294269461f9832187a5a8c3ff0bd612cc123ca4b0cf507960f28246814b11ec052847d16a1306623d847d16be24dc4938d2b127e22cc4a14bf3998a18d2459c5bf11652f3e23d80a508fa134c5a8c4d5094e047a589c1fb06792ace1c68c18954f08ac57b4a91979e16c251fc3191b81283e63d82649323080c13048cd871e19f2459c47b08fe195c58948159bb2298230fc3551199177618e8119069d174e3ad874e830b018c21b409d830a0274220c3591205027630f8185013a19bc32e868a813b19bc04e868c814f15ac2e9409d8cde33742ee866f19ba24ec1ab88cd014e029404e8441079600441e483b306222cd4459808b071607345488cfe8d7f0854108860c8bbb0ca433783cb141e2644147836f102a052c2b8809906ae177c2fd85dd07922fcc0f686bf079622e46af88d3071633ba2eeca0f13220ca433785710bb9283e04c866f0d161a74346846d08d2283a35fc3cb117623546b0895112b224bc1048aa30b6a122435f4a0f86ae199450784c901c222ec46a895907660e2c51dc31119fd283e0088019022605ec52980dd084a13524c8c0990cde0d5c1948011003200740a883751b8607a44e481128c3f06144b345d3842a275a0c2c56f1b2e195c12085c30b520d641ab8185117e241c46c82f307160ca467781ed03d616ac1458620830b195c2b783290cde1954337832905b2061216fcaa30b6a1f8c3fc82ad891218ba0c2c64b0d1902661948017002228fc14282df1baa1aac16882ad08a6092c2b78d970ba6264404c888d111e20c444e88991112085c15982b903d62bdc17185df0472038404d80ab0766378c4b8834b0c7a224c6e783ff09ca283a04cc61f049626442e98a3b030a2a9c04c88c2954f092c30f8a3b030a0a1416f86ab0bbe0ca42e9856f042e0acc0f58af705c608e40708aa711fa16dc5a888f6954f092c30f8a3b030a02661d980989477092c2e98017002228fc14282df1baa2714480461f8496174c6cb835e88df062c098441f81ee253a125c2ad088e1aac00b8011050a0b7c00c824b10960acc10b861f083e28440e28ab2883f0a1416f80171096) (ReplayFast.packedGroup 6 0x19bc2448e5b129e1a342da8bc4824b000c45a838b129a0f4c3ba872702b606ec7428125016e0c54126871e824b000c45a838b129a0f4c3b989750ee226346b18cbb130604941c583d30ee2263465d81bb143604643bc87d70ee625d4486884f19da07d410486b3083e1ef4494866f02b619dc32f8aad0a5a14bc2958bd308a605a40a88dfe862b22640fd8cd712510af65f783ad12f61dd44b540038766000c4298939057a1b4c18a88e917de330c1898741036e06a43ac89d306ca291434b84fd0f2f1b9c3e684908da721f45c88e56862b0c54294897b0eea0f3c0948a2c8a5303dc4c1431582b619bc33b87bf116e3a2c18a87730e9e208c3cb431582b603dc42989110cee25d44bf8b2f007229b431e8315062e07b45478c070da600bc27986b30f7a14a23dfc0f705e625ac3b8877313a625d44bf80390c7a1a5c3df89f6857b000c742838d07160ddc45b80b7057a1dcc3a78823179e1e5e43e866f1d1621541888cbb0232046c40381a5036e1f040a88daf0f2e1a323e0c66f0132215448889391bfa397c3e0844d113600846214807862219bc07b885312220ed41e88dd305fa1f042798151197a1fec5ff8c0714622a0465747c18cde026442a8dfd1cbe1b4c10f844c857b000c5e782bc8da719bc04c88551bfa397c5248087089914ee2ff828905690af64ba8e8500060e2c45b838d10fa0ddc05b866f1d1603dc42a891112720c4451786d310562604366875719760d2c08c811b03a21f040d281b70d1a2ffc2ff89571bfa082c6d784a51a2e248c042853b05791f061da83d1026e0bf40128ade8da703dc43e866f1d16215436989eb034a1a342ff8dfd02a236bc3cbc0870556201a369c0f712ea28bc4bf887d0cde3a2c42989110cee045c08c86d30d1a2ffc2ff89571bfa07e42798151197a301c294820b0d761f02369c66f01321b4c0438697003e14b41958e5f17663892369c97f1b3e12d40f6849714921a5c6fe852d1a2d000e1d980028b7b16d42db89b28007000c1f6c0f71475024604881bb09c6295409b8b050df10fae20284ba800706ec27180f7000620ac41188291302270c366875712fe1f5c1da83d1154204dc1f68c090166015419780251cfa0d2a02ac0f7145d000e07b84e3037601547428bf5016e2a4400182fd091e0f443b987750eee1de44ba897f0e061e843eb83ed17be04dc12d854d00c6015c28a88b30bbe344c31b86150f321e5c43985bd067207e42bd80eb0d65000e54880f709c606ec02a80030da5015602389ea800706ec27180f707d6000c003800907d2300418889eb02361eb43db87b3131a26044e186cd0f1e0d2c1da83d1145e04dc11c824f13662d2c17181ed00aa09b424485b308591b4e0dd84e317162a440dd84e301ee25d44bf8e95065e263c4f58119023638f43b887750ef2263438187d7069604dc0e880250d5e1aec56f86d30c3601a454d8a789c7b138c07b8bdf1c7a06ec1da8a9109c603dc74484bb0fb600bc36686950d2e04dc30a8531193626ca4c7ca9105f208044e3898f18852e2e3b987d117153a5e28a84870a9939fe1da83d1026e0d2c0598e7e97c70f443fd853117c52e2e1e88c1117c614c43fd8d1b17153a565ef8adb0d2e145434a8e938a6234a2748cb2f0fa13a3e3b9897519d915a62b485949d1b27a4694855f0ded3a2e303868c9c7b14543fd419782a238f40bd8085055607340cb836c9b3f25d46cf4e8592a63a144ad8d8d12d13a260dd8e6e960b263411f834a8c370ecc30d8695105626043ab8b0507a13a1e1d987410e9225ec4e987010eea04dc52a87fa9d0b254c4ad81bb17ea3a0e4458e818cde38aa657ccaf0f6d39fe0128e7d83a22b7a73dc52f0d2d0fb61f683e9151e243273cc45b08ba161a73bc5cb0d29390e32586730ce2390a73ac5f913353566108824104d916762e28603044216724d4cd591351342e2e08598893b1aec24e4b778fc61ec468584b293bf16d42f7848916ed16764ef859c9ce715a42fd85949ce3125c51341ad8a6206b2737c3d11a36153207ec0fd198131fe45281b510d503ae0758c7e952311dc23a86988c3f0c046ce41b5836a0e441e744d585f2187a268c98d1ca613441a284d50452085c1f944d193a6263408b84d1152139b61958654944f26344e98a271015342635389f48d571aac329864b0942128c1fa836f1a120a24009415786de055c1ba4e6b88d218326f3c3b31bcd39a62b78e6786522742732c98d13a60d34667cccf0d2d2f460da851f133123c66728bd111e11cde3a788231016202434a81170472184c39b47fb9a521a520cec0eb0ff5055e0ce81569cc70cac4c94a6f8cb214d451f81170472135426b84250c9e29ba730c0d109b5397e195814d1b26006a72ec047008a012469b4e5b8cde2ffa72cc8370c69395e1c680fb1cab245c1e74e538c8e295a727c37d0726222c45e8af70132393a728c9951bb619ea727c2290fd538ce1028e3294af0c3c3298a5706992a4632d835104721a5c34a852d0c262a4205ac0b50a99341e17c8d070cbd393671b890093330e544cc4e4b81f6260a724c04700920d42723c489168139167158bd30c9619b4721cdf9098d390601d841c9a8b0e3c6a24e378cae16fc71b4e3f98a234a2672c2ed19c938f60a8817685bb16b42d381dd05b938ee19189d09c7317fc00d80130edd))) (q (q (ReplayFast.packedGroup 6 0x241c28b8d9f10461f446f6884111e623e42f185f1146636dc30d877d184902462988183195101fe2f88d28801702440058003100e01fc47f88fd09c603dc42088f311f20d840cd886f036614641138575120207e41058209031625d4597832f058d062e47c86fb0fa204c409b854d0316121a163c4e301ee25fc5ef84b5097636f457d8639080a1acc39887990c2a1bdc163827a8aeb14640d9866f09c603dc2ba8b2f072e37aa2bac8f90df61f4409881370a9a062c0128487891e12241e089b2844f19bc10181fb1bd624020cdc66f06c223fc1d3867711fa138c07b884111e623e40ad8cbf03362234113809d12021f640fc820b041222cc45485ff0c0e021c5d284f302a236bc18883c307820dc40d286531a2e06640e680ab0dbe2b7c50286af0262051c24d86e90df50c863038ba48123002c1d3800311fe23f4048851910de2414190888d00fe089c48080f71166177c5178747130a1f02190c00311fa23fc42085e511ed024600188ff001623f427180f71b3e24143e8832114da1d243648091111a25e41d383bb11b6089c31f432191fe23f407b84e31b3e1f44048888d12f20e9c4828321120203dc65784868643089c46d837f115209de11086da844f19dc3378cbf013a1f6411386d30d1901fe1dd88da80ab1804346400b800623fc02a88fd09c603dc403800b00fe146428a850b10de066c13b88db18561d043a489d30f7d09de446807f0a3221bc0f686770cde027434685df0da624040fc820b041222a474585ff174a05442858515108223cc47c86f11056209c4e18039061e18ec43983750f3209bc643407f89c603dc59787d110461ef43a587b68017201c00188ff00aa07b447e807f0a3221bc0cd888d0cf2236c1bf88a90db624040fc820b0de2208c4bf81f904161bc4411882b0eae209c285851509c6210447988f9186e0c8435d800b137e2a6c39086150e2209dc11f880886430c842ba80ea8de3138c07b884111e623e434a86970c2a150454d89eb02321aea36dc5c50c06237a33cc8ff00fe1464437850b0a2a0cbc0f68677108223cc47c836111660274369890103f2082c10483a10ece1da435986b70936157c30a8678833707b433b824d040607ec48088a917fe180c5e98dbf0cde2e946938ac3150e0b34063830c80ff0cbc47f84e3108223cc47c892300fe236c1bf838103361eb43d8898d0eb2274c3e98b3d148a1a5434b86150a5e20dc29a834b023215340e881b91499066e454888d03da138c07b84bb07f2066c31fc901090f2a7447b419b8b8a353a03fc8ff12462234271884111e6066c3d687b113a61f4c03f886f03662b642a6896f091e186a03fc6c90cde0d8419788ff03da19dc42088f311f2056c04e88b30bbe1b4c48081f90416082445483a11d1617fc3b387690eda2e9435986db00fe13cc24d879f0abe18fa03fc7b10fa61ecc2718487080a153437881b900fd1b4e33785c50bf62ffc3008ba502a205543ec86d30ca22b842cc46d38bf618045d281510cde2ffc1ba86d305ae0dc23b5c5c51ce5066e47f8923111a0cbc27180f7097636f41fc802f033620a43eb876b12f321bc0d9854d091223da3b5c3610cee2104479815b12f224040fc82090ed525e60f685c50b32159c481419b8cb2138c25d86950f7a240c30987cf11ee26341ff834b120208e40cd492383da080c0fd89011152180c47acb791205201e00189048f7f1c043df47c1954623da02ac00311fa01543a0874913a61c0436487d711fe03dc3de851509c62f7c3dfc84111e61a5c30d8541026e018c47b47bd89c62f7c42088f311f21a5c34a85310c32185441b88f70a9a06e464d46d38cde2f4c30089791749186e34a8e930d2d0246126825480073a140018091129a382c4aa83b3126a24344278c310ef61dc43b9852f13a625d44ca8695119a19fc2e5845d0f3234f40f685df0bd625445bc894e87db21f45c883d38a46266218ac05b026d049624d87dc8123000c7428091016e31841d68bf517de0fb40db81a90e8225ec488885312ba274c40b8ae918a214443fd40918766000c09283ed012233ba092c0f712ba0e3c4c1874112f6274c3ba88170d2a0f3431388cc81233a1400180f70d4e0cb46c684e303760fb449089491a92049451c831113d60244415898113861b343ab8e7f145d02466c6831101ee06ec27189eb023604644a4886312420c5451781ed07a6258c66081f90d5e1aec38d80910ee21dcc4c6897f069608fc499861b15362a72048c71b03760ed404886de87a719642e2866912ce2de46488b6f0bfa181426684cb002631b40a88508862b03dc0dd84e313d6046c3a4897b0d921f5c3ba8bdf1d12145474341259b1a01d65c689328007000c03a894d076621ec559877312ea0e34077898280eb0ecc092815b000625340dd8e85062a02dc704871f12a229c40f6820300e90c56001894d062a30c43b889d3024a19bc745868d0bfe05a40a884a516e623d218ac0031252000c092894d062a0bf417581bb126a243442784e71cb6253c36989eb07a607e41058ade87a7139c4f58119145e1d043a489d30e0234d41e946d38b6a139c17e82eb03760cc407980e507a6208c41487e10fae2f8432f8aad1cf211821e9c5b509121a5c34a8d530a5e14c430a86270d5e1df44d7856107fa351a18ac94d03760f443bb87a11252) (ReplayFast.packedGroup 6 0x1e0c4498423179509e6393870300c236942db825d068e08ec5b885650f39024e27181bb07a21de43eb8e9718221dd43818c0f0ee2274c049888f0c35024e27181bb07a21de43eb8e9718221dd43818c0f0ee2274c5c686970a62274c4f54051876601c404880030ac609e40468050811f06ec12d82f70e06362a046c08f012602340dd84e305fa0f443b8877513a61c0c34a86150b3a076e3ac850b0a2a146407a80e7095a304c54d87990d661c2c18f814503b5014605b866f06461a3416c866f0d1a177c0dd84e305fa123c1e887710eea1ddc3bc87030e4e1e8431b85b30cb201442cec13704b6018c1ab889280a319bc34683230a2a146427180e101ea039c1ab83450b3a227c433888700a2026411482b11aea302a2cec08d00c22d6c6d2825d01060d1c11d86d916e21aca13cc003012201c42b1850b0a2a146449180070b3905ae30a8c4a801321c407f810507cd001e0dd84e306ae05ac3b887750eb2274c3818a91167a1a545228c0f0ff618540038009063229320b5c1bb09c60f441da82f91062223c44a831902d6046c08c861b13d20dcc362882b0e121b343b18145026e0d9c13c86b300ba224a2cec0b70a3206ec27188f507a21dc43ba89d30e06303c098859d131e142c28a8b8d023627ae48487fa8b3b06ec27188f507a21dd43818c0f0ee61f843b889d3131a167247ac0b70a3223d417c898f86ae25e64338887013203fc08287a89247000c04880710ac6142c28a81bb09c6038449183d10ee21dcc3ba898d13a61f843818c0f0b3a304c30d459d8a16145405b866f0d1a177c4bc834d02361fec1f7859c92f318ec30d859d91562a9c2ce492381c20d5c25680f50a16145447a82eb05f22254418888f0632186c41588230eae1c4c29a834b03b22b7a47ac3570a3202dc33783230d1a0d1417c8867110e026415882291aea1ea22b1c8f50ac502d63ba87790e061f5c05a813691eb138c0dd876585fa123c55b83d08ac706ec27188730eca06ec47a83d109c627cc298852f08ea248c2b187cf0fb61f444e986cd12fe1a5409b84bb05861b1436a802787d2009c17c8d2907f601a22b1c35703761d9449180b711ea06ec2718e6f02d620ac41181190d9a25fc2b18137004e12ea491c0b7037623d45e383d109c627cc298852f08ea03d4073835712461f3c4c6875913a61a54161837305f21c245a58145063228fc0eb83669247138c0dd80e701ea02dc47a85638a9a0f444f985310a5e11d417582f91d2e18ac31686e71696223c737879f0ac6208c13c86f691eb138c3b887730eea1de44e9897f0e061f5c60788df93e614bc74b8c4f0c351d960dd84e3035a1d943df88f511be02e40598ae491eb0d5c17c883091bf06b43b281bb09c623d43e787db0fa226344e986cd12fe2a4409b84bb07d2237a47ac1bb09c630242a682f905d629e468d882b10461b344bf8137194212ea46fc02713e61a5429782c30ff61b1436f83fb0daa1d2c034476789c6153460887710ee61dd44e9897f0e061d9a3b2c1bb09c6201c43982fd0ec921ce0238045009235ba403c1bb0f7f14c44f9476581e20d8433b87650f9e1f6c4e9898115221b4a3b2c32301c20d5c1a280f10cde06ec27185490a5a0be44438867144608a474589471cbe1ea20d6c1bb09c60f443b887730eea1de44e9897f0e061f5c0d6854d091e138c60787648f7b0c8c4438867045238943d4476789c6303c25d845707d2186a3b2c4e31822313c74b87fa8e9732c46214071876601c2011c023010109ce345866f19ed01c63548945123a217c03788bd05e606ec27183d10ee21dcc3ba877913a61ce438187d718223a5c4f1868f1116177c30d837905460a7403880ad04ea09cc61c81368de30fbc2cec3e90b0a2452257c3231c4a32541a242278b7212ba0c2c45508b22dda048c3b3000623441138889012206ec27188c51072061443580f10a3216743e787db0fa2274c4c0897f07a231fc25d82fd07f21bc44698bdf080a186a378c5c50c062c422cec5190dd1061600188d1044e222404881bb118a20e42ce85150a1606143e787db13a626041e882fd0c35061600188c90006234411388890122167428585150376138c46588c51072122432f85310cf2234c2da83ff0de21dc43ba89d30f1a061430d46f187a20ed42ba82fd13d2208c3f08be08cf32344296815b111206ec33c80b704ee230438f4679928e19e22cec1bb09c61ba43ed87d113020f4417182f3114a2324378859d0c0608846d346f191a616d425746e983761b6e2718aad11911b4e0dd8c3107a20ed417987648cf319bc5d7868c8aeb0f4417e8be2844f000c468818b87662e3446440918006235a005c66f016d000e00188ff11fa002c0c58227074e138c48385171a7207b46308d4901ee2414048888d0aea24042f58c8f0c7f0ffc47b457591fa23fc2e285750bbe35ac2ca8a170c92193c3288371084a294c06e84dc8aeb171464783f91baa240a048c1ed01ee080c4808091065f177c47a42c789c603dc16340918a2e138c42088f3191e19ec6c088170df61f443fb87b104b6024447b8bdf091216ec1fd8d290c5d089e48380f7120a089c2ef832f0bd6223448084879ad6240a197c90503da080c47a8900858f2f7c6de8c18844f145c33d8d81102e1f4441187b10f79066e4f48caf17bd062e07b88ff09c6)) (q (ReplayFast.packedGroup 6 0x232c462883901e214643df80268043001c1e584ab0006062a003c07503da02341e580810766001c4b4834506460c3c0dd885f09c624745e6888b004201c44c78091117a06141bc87710ef226343ac87d7069a0d2c1b28c1103a22f6a046c08d01c20f2c03a80810766001c4b481bb10be138c48e894511062d540e78091117a06143b887750126274c381850b0a2a04c409b8119004a1acc3cd87988127138c0dd8092830b06ec618829907a10246354806e811b0f2c040800700e23a0c4b44007811a0d5c32c8081114606ec03a81ed012202dc0388867000e0d143298327064a1ea438f8379110e0a4c341866516a5001e0468357012202dc038898f112a223c41881bb076601d4070871f004e0de4003409187660d5c04684e3037601d40f68323068a0384048897905e60f443ba85630e06167409b4091912a223c41884e30a32023e403802789c606ec3b286d9076a1b2c36883d113e614bc04787cf0fb61f444e986cd12fe1a5409b80270975023e0dd84e30eca1b641da8a791d2e15d441586cd18b204da046c4e303760ecc03a81ed011a02dc038808f068a0c3c439898f01221dc43ba8779131a1d644e987030fae14d41db8a3f17261a5418a8c11023208ec1288137182606142a684ad1912076a0c2c6b5106e1c2436e409187662da2047c08d016e138c0dd83b300ea03845b487710eea26343818a3f04a204da046c18509c60ecc03a81ed06460d14070808f011a158c1b08c31138e0a6447a408d89c606ec4398091011a04dc1f48b810df5061627181bb0766020403a81ed10c624844a48999030a02dc18c898f036a03841a28259095a07544e3877113a6076c3ee85cf0d29075618c82e705ee1b7c48f8ca303aa1c4a12cc651016e19640dd85490a5a2da43b8898d13a628fc52b86950472199c5fb8966836b06ec27189991822023c04685150c2e271c12c824f026e1d3451f418581020ecc0dd84e31242218c4cc8c11129201d40f683cb06460d14070808f011a146428a88850c2e06d461889c7053222fa046c4e3011e06ec04886d9026e271c37c86fb131a274c4bf8279005e12ea003c08d0a16145400340b5830a2212040c081079612ac00185170376138c1d989f30a5e14c433b86e8807700ec035408180ea07b405a83b317a22674040837d11160b2e19180b3068906b65aa8882816b138c28b81ed06ae0ecc5e8899d01020df405b8323068a03844bc808f0db22da2059c8bd0f46220a048c4e3011e096436c89c680eb0f2c255800300a202443d380b306ae0ecc03a40b387660f2c255800300a202443d3899d06fa222c19184e30a2e06ec4f9853101022f441ab81ad12f2219c4438345013208a43de87a9022e032c05a87cf0fb626344e989810d9a0d341a8869507a204d4550831b059602cc07a8b4a816b0f2c2558091000601443d3835709c6145c0dd81ad133a0df44458081110e2f441918979157a2274447887301690afe15f82c30f5d06b628b82f9035901d60288075114526660dd84e30f9e1f6c4c689d313021b344e3831504f1134625384d0931f0ee44e58b3c8c2f138c3b887750c2e1c0c18a491f8e9e1bec18a8bac84f30bdc1738278836b02640da809906462bdc11487ed029a3804712431581ea0c5230bc9d3131a310c13c831d06361a5435986168f4f0ecc46c85170376138c4f9852f0a621ba637488d91196231441c87db0fa226044ca89c7123e19ea374c8d90a2e1ba23d1c09916a90246001805111ae0ecc04841b581fe061608287ec8123024427181bb10be25a428b899d13320df445e888b110602645aa8aa712c2061472887d0830b247428b80b58a9a02d44f9852f0eca17ac30d8a350cf502d62fb8185160d02464b4808187262672028c09100a2020405a83b306ae06d23cec141047e12443d1872084bb06c407881ef8eea1c0c54c892a836b226c0d88dd3036902d6040809107660d5c02880910102000c05a8bcf11360bb433b81b5034a001449c891111360bb40da81b703521c2c4ac81ef047a186434a882b0eae1cb41a8812704b907be44d8853122224e436286df0f3a255c2db85ef12462d3c61e825f03de1d2c24d874f0ea625fc3d08c070f4d248e3918725131a31943a5479d8cae19bc2b38e3b00aa16fc2528d191bf905ae54183d0816b226c6e981b5034a06dc0d480b50f3a05ac1e6479d90a624e433b86950c320dcc3b483a306c2001205ac82b0e5a02d23b3c25f04ca310c11e8ca68e1703d4073812b024216bc1a889ef04b906d61e8816b8eea1c9c05acb4f12550206028895a80e3146407883ad0376138c0498aaa80a301c40488051076606ec271808101e214640da8093816a1b62040c093016e06ec2718379079e1de43eb8c110eea1c0c3b889d30d2a2cf4548877312fe291474b8615010205ac047871e8103138c0dd8379079e1de43eb8e9705e61dd43818c0f0ee61ce43b880f503b61d942a680810c4a0a8a36cc7790fae06ec3b340938126138c0dd835705e60f443ba8703026e158c047859d80c6224a2b1c1bb09c61dd4381813102361de43eb8e9718221dc44e9877312fe21cc60087fa84f32a443a58d528127039c07a83570cde06ec27182f307a21dc43ba87770ef2274c38187a10fae2a446078c111d2e06b4256868d0bbe024c2478a5d1a26185413c888f0efa) (q (ReplayFast.packedGroup 6 0x1e8413182790c6d09665ea86190ee21dcc3ba8777131a274c4ca87270f421a5c62882630c6e011412c818d06a1002617c8009118a20e446985eb0b6e0ab45ea83d10c3206a40db82991c7e144433d4009830a0b342f58008859b0c8c43f88b90132359c57b822903ee1eaa004c18505f216dc5ea86150c320b3414c8c510cf6144415683d1034a06a40db8c6b0012397471f40098132002457b8177045205341f342ad8b6e1dc43b9898d0fc20b6c72482f90b6e2f5430c82990cf614446288615055a1e6214cc5b705f2001c29f881d102e20644c0872d0f621f8c3d083d10c6e06a413c826300920a6416dc3e907de15fa166c5b705f222ac41a829918a219ec28887990f3e0ab41e881a9036e1b9a156c5b70ee21dcc4c687e10302308c3598119063a0d3214cc811103a26344c0872d07a230f40d481b70e961b7a047c18505f20f343b887730eea26343ac89d3132a1c9c34a818b18a234bc33e867f0c26188c2ef85eb0a22097448a88d311721e64047887f122a215c04c8d6715ee07b4114825f04ca1eac11d805b01961aca13cc045025a04ac22b825884ef02640be8177010e05343e5425d8cae16fc2b38c1d16f107be4b381ef113d088e62883b314c20ebc1e7867f1a5e0bf40d48b1c83ef005411141ef83ee07ba12cc06100ce106a128cb93139a30320fbc185110207dc1c9837d117602dc191824b8496383c6418af704521f24111c14d1aea05dc0448085145219cc109ce5f0ce2006a0fbc3b31232250417c84d514c220544af87710ee617c42f9898d0eb2265445d867f0a2207dc047c08f016d07de440824b19062a9a0f7c3cb05f2216c4a0891911aa0ecc1888d611a8a347c4108815103a1dcc30a85f10cfe25d42888ced066e38343cc41db8be620520eac1b107a506161ca89cf132e06120dac5eb07fe19f440b87b10fc62ca20cbc229042e1faa0c5c3931ad106161ca89b4811b144433f40818102087410982230f4902064438229042e1ea2013c239147d001e003895b079612ac001800711a2009c1ab889a80a306dc36f4027800e256c003802700a207fc4ab83cb0956000c46881ed07660934040895d12b2195c5bc85bf0ace17ec3008dfd011a02dc0a2ca8901bf1dc4049c98d13a628fc6968694811b19b41918e3b05b214142d48d6506ea0b6c0f2408185da001c1c988150bbe2de44ac4051800e01441e584ab0006234401381ed076609340408af7068a02dc32886471ba6256469381a507a21dc44c689d3147e1a5c34a82390a5a184c2d486671ca5020604080e1000e014425583b3049a374c69381a503de0f42040c00700a222dc1e584ab000623441268dd30102056c1688c528103001c1d9887d172209741e84051800e22dc1e584ab0006234401381ed0766214c42a893907da056c63b805118a6007c57b8087016e0df4040867d0bbe1a0c0be82b905760b345344051800e0ecc1f6815b116e24444298939013202dc1be808c804f0f2c25580070766244449c805112ba0fb40ad8027016e0df404988f10ee21dcc4c68759132a19fc33e85210a22023e18c808e8127001c1e584ab00a2257401380b706fa0ecc1f6815b1222214c49c808d86320234040c8110102263411d8a3e811b19fc33e85210a220234048c771131a1d64047c1870a6902361be824d1ba60f32040c31906fa204440e898d0eb2274c4c08535076e0ee41b183650d2e1a5462b807581a2174427e8a4c804f0f2c00383b3095601444ae802719ca0e4c3b989951ad101c610d8a42804f0f2c2558003000e234419183b300a225741f6815b116e026462983450452007c010c14d1c0235d406f80890c9612a472f4007879612ac001800711ae0f2c2558003000e138c0dd88c51072020446c807503da0ecc010888900e206143b887750ef2274c38187d718223a5c0468027012502362ef85ef0d1a234c32489d6804f0f2c2558003000e03d407381bb09c6020403a88d90766008403881850ef21f5c36d87770f420bcc013886b1196231441c808d091e18cc2a586150cf22a6c46981f70d7502361e584ab0006001c0dd84e300ea0ecc03881850ee21de43eb8e971822274c46288390ff614c432f88c880e3001c1e584ab0006020446c8021111201d41d984e30376232c4628839114a01c404680b7011e142c28a827711a602443b8877513a61c0c049c8c9188a186a048c1bb1196231441c83d1076a0bf430d882b104e1b343ab87a1026e00941dc89e91a5226cc2de85e10559023e271808e811b01c400383cb0956000c4528075010223641d980211112009c43584e31196231441c83610cde3a2c046850b0a2a22cc13b85df0bfe234c5d4815101221dc43b9877713a625fc3d08cbd096e15ec52e861a812306ec61883d1076a0e8c17e87690c361ccc35b88230c2a157c37b81d304f5023627181bb0f7e024c3b286d280e3001c1e584ab0006229403a808111b20ecc0108889004e138c0dd88cb118a20e407080e701ea01c405b808d0a161454256827711a6083463a87730fa2208c2ba408d89c606ec3b2808d0ee21dcc3bc89d312fe1f5c46f408d89c606ec4f9852f0a621d9407383b50dbe28146518145063e074c1b387610eb61f5c4118e6e80e3001c1e584ab000601d404088d907660084013886b0cde3a2c45985ff032e2ea2013c4e30376) (ReplayFast.packedGroup 6 0xeb4095827911b108360da820d12c6215c48a893d11a60e3c07b898312f61dd440b8222841b083446c83b304f3259c00485c3000e24cc188865701ee2524490886309ca0ffc2da82790d2e14b413d82db0e6e25d44bf8afa85b714fc493427b8cae13b43e3873684f30ffc27280f71056208c4e1897f0fc211fc594863d15f508361b08009049a17ac095838f0726384c462883911960ecc106882b1046209c4c08757132a1e84628867b0a2209e417e82eb016a0b6c08d834d06a218ec18d823f0e3627fc3be827b0e210b6e04a8e8d0e6a09ec18d81d706950b462bf8c6f0ac225c4156c77d0e3608fa05ac6151a521df408d871b016a0d3213cc3b3107223142f583d1035206dc71f82ad0c610836095838f07660e5443588cb107223141c985eb0d2a1a5c30986150c3214b41068c510cf614443be878300a209e417e86290c5638fc0c6842311920b3627283ff1a8e10b431d89770f1109e61d988d50012001c1e887730eee1f843d08279055b16d446442798b86195c41d863709da12042a9897304860c0414185a90aba193c2b68ddf1a2e02245d4405183520142106c6190766002441c88c5049a207440b89810f1a1ec43f1827907a218a431588c900bb13941ff8aa3086e15fc594805d0ac2039c1064279902e1f8c3d888cb107223140d481b711921b7c27283ff0b6a15fc5948561194504ae2f5867d1022207440b89d31302270c3c683b30d2a0f341e786290c5604ac29488c8836b0d5c004412b89ca0ffc0da812b086d07de40a8966801307dc00380090d3a278c05b827906f2221c66e8185100a311a13cc00700121a740fb89e3016e0eb429f84ab063209e455582998ee226343ac89d3077228fc1b18365148a1a5c0eb879c84f319dc675871e83ef001c00481f704b31a7466f8cdd04972f4c347866d0c0237da0fbc00700121a740fb824b13c602dc1bc88af19ba0614149868f100a19b46e0801b0edd09564578dc11c71092e17c892d109224246e3800700121a7429f83b314c21dc43ba898d0eb2274c3938c3d13c602dc18c83b9147e14d434b83650476046427e8bfc83ef371c00380090d3a07dc12589e3016e0de445c8cdd030a20143368e1684970be41d980070d3a29843b889e319ba26344e980b70c9614d434b81170a5a2bf20fbc3ff0766019c272800700121a7433b84ab05f232344f180b7000a1a3c0d285df07a22f243878771040a12344c68c13175907be335866d10f10616303868e80170ddc0058cdc825b289c3a040b586a20c6c11f408f84522bda040c3231102092c45d400987960954004402783523102004c00903de001c29f84ab11b20ecc0138963011e1dc43ba898d13a61c9c05a8081016e1a5434b86130a5a249c53740b5914607b466b8932811f228c17c83d1034a06c4002888512c602041a1822f04362c243f640818646258c2b385bf0b320d1401f8b6e804f009c004800703de228c46c83b305f2195c29f808f07a21dc43ba8081131a274c38180b70a6a0de434b8117117e14b449384d709a224cc0708a98811f0024451802711b20ecc17c89491242218c25581a5036206a40db80b50e9e1d4c3aa897f0fc21b1c096808f000904b62db82f9187a1c040db81a90e16099412f8127025a08f42d78c1f0dbe126c6de86eb09f20ea205ac5b71292248443180b5016e0edc29a8bad0dbe04a44918c3c816b16dc46c89491242218c1b0808f016a1c8c39289d30fc206142f783a30d2a10ec3b441858b6e24ec2c3863b0816310a05acc3d0ecd023e191888503da07fc1a288bf05a2023a013c00903de228c46c83b305f212ac1e687750e4e1e3401389630b7e159c4998c9109ca16ec0338cd7084207b46bb8432804f0be41e687750e4e1dc44e98759131a248443185b7187a009c04080b706320ee451f853506ca1a5c11d8bec8103009c44287770f420be42db8bdd0eea1c9c61e877113a625244908863064602042f685ef117e0b44047834503da08a412f82650fda08ec03080cb0b5e1acc34b85330f31023e44280ff016902063ba872705f216dc61e87770f4225244908637126616dc3b987e10ee226341ff848d0afe18ec62140278eea1c0c6498932801307bc1e5800906b60ecc0ea8867004e0e4c1be8887016e0c8c4bc818503ee0202013c3b303aa023c01385df0be62de41158886804f159c2df86570cfa205440882f3131a274c44386950456184c0c285a9004e02da047c1d5112a20c4422889d0cfa204440e8817131a1d644e989810fc61a541e683cf0c3218a417982fd03520254390808f030a02dc128ca3f06320d8c0eb823e830b25e457b408f83da02042c08587019615842058b4a801307bc17c800908e211dc5c982511056208c41385b30b6e270c4ca87a1127a062c31985671162177c2ca81ed0456232c1c78a6c801310e40c282f903de0f2c1d9808f07260df405b80090b7e159c1ad82590bbe164c5bc807103da08ac02083430f4a21a40a6827907a206940bb427987960d6c3ba82990e4e335a12cc3cb09560d6c2b385bf0cae096413c85bb115d0a662b385bf095622bc13cc22b154e2de42cc86051ae109662b38573030a0be4003853f17aa184c30a86190b4e16a411c825907a206a40db827918a219ec2888c4918d627141158aa718ee04141f94279903a205c40c872d0f62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbe445a84d514ee0e54473887b15ee02645c442d98a7e002449a890d125225544a788991b9e17ac66b87230e4a274c3f0899517c2350433e867b07fa0e5429384f518410b4602083f0859b01744a942bd8c9619c433982999bf2130213dc3b314c21dc43ba89d30e4e1a5430988150bbe188c12e420d8406083213cc49f0c2219646718e151a3909ae32c838f093e33e4111c0e104f108361c785b7193e17ac31d87e51199078e6e0868c832f11a4260416b8bde07fc3b987750eee1f8439387a10b0e0994215863682cf078c713412988ba1732039cb09032d01be2fb857e80bb0174004812900e6222c42f894517de2fd41bb82bd06261d040d881a90eb2274c1b18365148a1a5434b84fd00a21854382405d80ba01ba094ce1100e70ecc039805d05da0f2c003800911ae220c07b827b025222f44b5838b122d04a6430866f0132059c3f5808702520c2418080a912e630520b3c8610656053465f837505ae0a244b983c902f22c240d18089176601ea094c861043e021c29d82b305760a0c30389731b5e01ea03ec14d06d2044c01e8b4880e703c402e806f071a245c02e806f071a06c44ed406f8012235a034cc1311b901762a182ed065a002442f891d128a22841d980070ac6196c034888300e6222c03e82fd05d60bcc45e831700de059c4b085df0d0a17fc303807b09e614dc252850901ba135c26e84df126210842da83ff02521a54415882310521d5c4bf87e10f220b44242805c82530ffc2da83190c2a18ac6a382cd085a158408d81190f121d64526407d85da00242a188a1000e158c034888300e6222c32d83b300fa20ac41489810eae1e444b683d10a6a0c5c0938117025225840b385ff0c0e01ec29b84a509ba24c421085b51685059e10e868d13fa059c335866d16aa0b4c60b407d85da00242a188a1000e158c034888300e6222c32d853f0766251448e885f148a1a5434b86130a5a01f445e831700de25840b385df0d0a17fc303807b09e6129428480dd09ae137449884210b6a0ffc0b587710ee61dd44c687e10f1a0b4424284df085905ae11183d103521e5a0b3c21d0d1a27f4335866d16aa09ac6bc407d91160ecc4a2885f052e0de44b6871f0ee2009c4c687590e3a0942039c88310c20c8c33782cb0d1a0a5c16c8073038e28a406e816d095d01ce0398c9506862c22039c66f0d1a01f4191865b068a2d542b782411c7616c42d584cf09961834232855280d3001c29f83b30a8601a4445831915560dec14c40698362158c00480070766150c45082ed00e60f443b889d300fa258403484e5126101f632d85670b82089471d8c7d0b2901ce17182f3117a087429d8af71b2e19bc32d88610d1a181c03d88c70a6e1294284844b1c76037401984dd0b4a167c136406985da19bc34681b100120ecc1e887730fc2158c32d82ed0bbe01a445e85ff0c0e01ec2528e3b126215742da8b2680d300240d880f107660f443ba8703026e1dcc3f0897f0e721c340b5811b05da0c8c003853f128a247442f85430722059c039807d00ee1a5c5fc8c03041a1f1436a80688ac700244b2426b84d6305a165c2cb1179150e126827a8a67004c00e8c0a89ff0d147118b6c89f317ac2728b510a420832268c9d30a8512de4e9829f83121a5a0b3c66f02ce04e434683750bbe0a7a156ca910a6606341a6835106361a5430a82ac895b126427f43178b820c5a011c045004512a610c8e2e88af196c39b443b8b76391a20dc6151b7102b61e08b60804702b401143ed87de26fa1e9c5671a150ed62e08dd4875f0f2c66343a3864a372a16ac46b1c81079616a81e4862f159c50f42f7862e0cda176c00900eb01d44b442db99620d3203ac2db00e9088e0db82fd07a101d61d981d5031609ec1268009123a217c4a282ed11160df418c871f035206dc111898d0eb201d451f81d706c5088e3b88811044501d618c898d0eb2274c29a836506c61a5c34a8a4500e90bb61d9818b001222f446b81d504f60b2e10e82ca85cf0a0c170418b87260bcc53a818a84f700245ab400b872a235c45e888b01662a9a004c009001617140038ce30012002c2e28007079609ec173896705da28ac6778c61044237545bc84690bfa26dc4a542ed85ce001c004800b12ce0ecc32b827b01ee171429f898312661d043a4897b124e139473886c90eea2a3c4b583f91baa22fa173c27b05b703dc1c783b30622260c487874112f6011c4e98b710eea205c5c9822284f7002400585c507660d5c46a88d90cae159c0ea886b04f620f47098d97044237545bc84690bfa2ea40a88ae10ce620ec3e58891132509ee004800700160d5c46c88d50b8a14fc13d8221114a076e17981da84f7159c465883907662de42cc85df08d219f440a899b10220bcc17e82eb0352274c45286e70d2e17f43e68ba909e61242095c59516da18142fe80128017002c4af8007025609ec00441b58e82260a005c1b502560024003800b19c6170c497400b800e002c004865909da338c70a83ff149e1d3c07b898319761d2408b86c909b2125c23f41b58256001c00481b511aa09ee2e18ce282d706c4078816a84f30ecc0968982841b13941ff85b5165215fc07380f5137d04ae0da83cb041a331c05b83ad0256258c42b891511a60c4c5fa8c2b035206dc3a0897b0eb2274c40b83650d2a1a5c27e8e3e8257) (ReplayFast.packedGroup 6 0x2a039c02712d2251442f891d12c201cc4ad81bb01020ecc1768bd1000e22f44418953014e235c10e8109059631dc4458e4f012214bc3bd40a7876606ec1c78311079e112c4cd877b19fe1dc410585f70bce03944234073804e25844b4893110c2251442f891d00e6222c1d6805d12a604a446b8d5509d2132c053412986fa0eb4094847d07560f340db85eb09aa0bac466820b03f2238c40e409186320df41d6899b079e17dc04840a7907e1dc45e3888280e7009c4b4896110c2251442f891d01020ecc03988d7071e0c4402e89531aaa13a473287410ee233b44c183cf079a082c0fc8121035206dc15f8d3a80e725a419180a703aa254c03982cb072a376c4cd41d5876625a40ea82ca814f0ecc0c54081804e2d5a039c8bd034a06c444180b300e626c2013c0270102029c13b85c507961964004895509d60c2213bc081014e228c4ae893300120ecc4aa81f797f6108422b40a781022194013800912aa13bc0fb85c50766127c32c820d06ae109446c856714ca09dc44583af09961dc45e3896b14c2221445f82e30792029c6bc8d590bfa27520fbc081001225542778865004e0f2c1d9849f0cb2259c2b3835b03ee20fc445888504bb132c13d41f7864607da040c08104ba009c1e582d917f6342421240df81be30c20a2c3ad1136051445b42f39192139c468412983120c4c3b88b7102510b66275825c84d719cc6fc408184ba13bc135808084ef07dc195832907e50836277820c831306c40778bbe82530c4c1d6838f0ee21dcc3ac89d312ea26541b2869713422334574818909fa039409441f7893e0b62062c89f0b7624ba040c25d09de009c04085c503ee222c41e83b306ae20ec46a86570ace024c3b88a61178e0f3c17182f310d6069445282211be60ed45bc85fd1bf2128429b83c90aa63564062849483ef0d5c13b839503ee384a13bc4ef0b8a0ecc15e88d50cae159c53282770ee2274c34a86131af21f2c2518e6c84ef0ecc53083cf05e606c445281f784ee21aa040c25d004e0f2c040888b06b60df41d684ef03ee227c32b85bf0ace024c3b88a61178e0bcc43382fd110d09ee3b88aaa83ef0df413d81f685fb08ac57341f786fa13bc21282f914c21dc44c68535022e076e32c89dc8103097401383cb03b60e4c1ca835b010213bc32b85bf0ace0bf4714886883b70f2c1ad84ef03ee195c2df856705fa09ec0ed888684f70be413d42fd864608ac5538599097a0b6615e865483ef227c19182f903ee24bc45d80670b7608ac5538a610216040c3ba87c90e4e0a142b58a4083ef0be42f981f684bb0f2c12e800305fa009c1c8888b06fa0b6212ec027071a222c1d6837d0a860c4c004892904ba22642e284ed14f622d44a882210ace32445bc812b00a6177c2528e651022233212ec3ad04b9150e17e82d980120b6444c438d8a8600242b185c507660e3443d818b116a08844a88567136e04aa2b1c00911320ecc004892904bb002417c88211a3e16ec30987730eea25444ca8727119a177c12e454385fa0e461c88439801222621c8c009119e0b641c98395116a21ec04c8b89154d0b6617c827b12a1009e01385430872228c16c83cb09d619641c8444b87663a3c61842d98a8610e445182d912c60cb4013844b041607e42b1888b075e0eb44908949071a1c7c0db85750e8226344e9880b148a2b7a2bac93715dd158e2a182d912c6009c21c88a30896082445f84ef076621941c688850132127c1e4438d836203bc1c68e54889713bc225888b075a297c3a0849f0cb2289a225c4ef10ca112c442849f013a0f22225c3b3071a112a21cc2d9049a10e22a5c10702f9150e16c802709d609aa21ac3f91a1d012e0258045086913561c785eb0b6a23344d68c9c899f0404083801e889706c40778743079d0b6616c88d90896009c16c88d917f610944b189330b72019c1d984eb093e219441f888505f206c41e887710eea05ac39388bf19ae098c0f682390996222c1918af70216040c3f6856f1615132e4e9898d199e14d2225c35711450d1e16a84c885b30b64469844b004e0ecc4968067093e13ac42c883f10fe371c0d88395139e0be43b8877513163994381872703da0c64131888b068e352c57b444b86ae227216cc02707960b641be83951116112c275849f0cb2132c4448e1310d609dc1c8c39117f5132e1ca839306ae25e42614277813220ec27783c909461aac3e58107043e021c13b817b141a1cba225c2d906fa222c1ca8393004e0f2c126844b06b512be5f98d5a88af0be45ce8aaf138d112e24f84eb107e21a467c8d0f17e6040c16a841d0f7211a410b8285057110ae2a58cd908690f2626184c117e604041f842d9804e135416c43919c2a0c26353866885b313ac32c849f1bc60b641ab85eb1072231446588c90cfa20544cd85b50766204440b82eb1cca1f8c028863b1962100c2bf42d99112211441f899b0362219a106c659158d009e1e582d9000600244278935121a25544a78e0b041a22644a885c3076613b4180898319da039407981f90d6617ac40a899b05d6009a180c74112ea274c5b98456841b0024106894e85b30b6400488ce85b30d5c16c42ed872639d216cc2d9001224a44aa894f11320bb44a684891b9e17ac17c8cfc85b30b6417ec00906ae233a16cc2d900120bb60f688cf12aa253c44c81ff0bd6)) (q (ReplayFast.packedGroup 6 0x4040ca42cb800e22f434f88a8857f240445481ff11190ab60be819302b10a6625184a102b109ee0c6880a84f3080c132419586560082021c0870086246c14482b282eb17f42b4411f81ba047c0ca817484ef181c703425d937a260a12cc0e11a610956505865e84472ba43da89a0843b139c5874213841626220b5c5150a1612c40b541d983b207442c0420f9b36166a05fc17b017e05da0fbc8af0c0e09520f4c957125634ac44d41d584122a8a0ddc51507d506de6ca8432836311440d841b5893212d20d8c01b0a65060e0c1846e8353386445e418b820a38d20c4c1e90ca9061628884ac82d70fb42c14167863e2d92094c66d003501d6338807481bf01fc1f68583114e15fa068c6711b2502d66ba8089042500ee235803a815f334c2ca40a581321f2203fc51118b501ce0708a3c80af193c2b784ae806319dc002400b9a4203bc596400780e6247442f89451262001c46b80af11160eb41bb83130016256c0dd84e718621dc43b987750ef21d644e989750e061f5c1b28363167a1a5434b8d3500fe1744164852f0062153402b81d314bd015e35886b30a3a1e62005c00b014a01cc2748057117a02d40408bfe816b01cc052861101c2127c27484c1000e235c057888b06260ddc1d682d503120cdc5df88830e820694367817880af01cc05284e9000e235c057888b075a127c02b40af80e6002c00380a5030a19bc24f84e90c221a342608bf308d233c466d8537118e251c086407f81ca0344098405790c206d44b5400780e6218400583cb02ce01fc003849f0766015c4b080df044a3a04445831906f62f1c3b8875913a6132c1b28697027214b43f78cdb13fa12fc057405780e601fc003824d02ce256c0058931128a217c48e83cb0316222c09488bd043a015c44189b10c9a38aa02bc3190766139c0dd837b178e1dc43ba8779131a1d644e9878d0fae14d451f83630d2e1a5456c811903ae0b142e88d730062136c4b785b5016a015c21b41298316222c03980070766127c0b3895b12620de40b581288317059c0058073030b0f2c74040df81be220a003c07302ce001c4a9416b8eee1e844ef4167801601cc430805d12a6355427484c102ce2f4c6fc85370fde0374456416780e6002c02e8d5512a613a441f8883098233c4234868d0cde222c1d68aab0ee2218426540df82123912052c073059901fe5ab807380160ecc039807f014a1964275849f1bc605ac5fd84251c2a059c2b3831714ca00ac44588c1030a06a432c88b7144e037a0c2c8d1036a30c2015ce690055059e005807300fe05ac2758bfb0842029432c849f1bc60ecc0c2888b02ce0ddc0c541a99862379c3b8418b893e088c51e4167893e234c46482f311a216d424484cb0f12059a0c2c49f1a1e22cc5f98469083905ae2758278828b195c2e1866880ff01cc00583cb014a002403f8ce30b86254206fc77112d502961ab807280eb17641ba407387960d6c039800b00ea002444c84eb093e20cc1d98e29014a219c12e888a80eb0f2c1ad865900e6002c03a84eb076638a404180a511162fec21285bf0ace28840a28b6b01bd029624f86591c762fec2b38424810713ac34e80810d1501d6005807304b20ecc0528009129a115c2108c9112a101ce1e5835b00e6002c1d980751066002444c8083111613ac714886706f6224c44d84e70cb2373c2448aab13c21dd4296878d138210840b3c4350859020e24f84eb0cb219bc19181a902ce38ea03ac4ed0d3a062c21c40738766002c04181b1111605ac0c28075119224b4495820300e501d627582f900ce28f40708ce711a201d44ab416b9b8e19640c284eb093e38a46f1816b125621d460d81b589961dc20b5c4eb1c5207dc17c806717220f443ba872704c601244ab891110fa0dec0b541b187960d6c337865906460614275849f1c76378c0d4816782ce130a0d4c4eb0cb2127c6f183230cde0d145fd8e271cd210920c2cdc7014a019c02e82f9129e213c486894d138e06ec273848915621ddc55a8d0708f60ff42be87a10a6214bc52e8d2881070ecc0058083111613b434e81850317127c67889e509810616004869d1b8e02944a7884f121a05ac1bc88b519ba20140c28c3282d70c6405682f900ce29843b887750eee05ac4c687590e4e1e8429a836306ca30f461d8bdd1cc1029602e892881071a744f140818c9619ac336829880ff000c4674075840616e45dd820314bd01ce0dd8a0080e31994261405181de2b22015c9d106560fca013c49f1bc619bc05283c90d1a343c73385711cd5002e013891d10be2514430896900e6002c1d98081049a062c01588d7062201744a98d5500a2256c0dd8c310ef614bc67f844b1336279c3b880e501e607444e98e77041d014618884e90986399407081b48057009c1d9896900e6002c040818b00ea254c6aa81290ee2274c34a86970eea1e343818773132a26343bc824d1262251442f891d0cfa19fc2e5845d09ea1ab43cc877d0c320ab4313807f0c46189436b878500a2259403186e10846196c03884310056020a0c5c0270766062c4b4412998620f3c4ad81b1110613a441f40a7864626c2048c10b02061faa005c37d071e002a038c1b1093e01cc0138969126221845e8867d12b6177c2748d0f095e130c1fc807101c216cc097811713ba22b4210852d0862189434c400b8726) (ReplayFast.packedGroup 6 0xef419a400b8736002a2c5c085010e022450887c908bb117465f458988f20e4c141816f056d0146273806700a115f623d835512c915d6325836e8ad3143433d456385e22a2a268c3c109a1152e1c38d688a87046c0d381308a6719b43358df689ab146450a44cb8cee349a25ec69f12c9083e25084bd041d12fe3f1838c896b0d944dc867c8963259c1cc839b0706358445d888111da072404c84ad0f92040458444ad810e152a23ec39b0bd600aa23dc007120511be1c9817888bb19cc3388df688af2f4c20c8a67002511466cd8c3e841f193c251820f07e90e3e4ca8a18871b17ac2da857e86e717bc2db8373172e1fa439681fb05e20e321b9c90505e207ec1b987470d8e0e365a788f686e718ec0fd833901c203dc67c88fc85ef039417b43158ace2a4a133c275190d074e2818ac483a30ba417d8372819f0d941b1813b027a2e62016c2c9005a0d8c1b286950ba2074c06784da819b0b2401683bb0a6a28fc1b18695019a07443f940d581aa32da0d8c3211151057e228801d0026006c1f883f50981049e32281b08107192c336866b098e2134009841c8057327431d8e20804f0bec1314021804e008434e80810d0e18042fd858d103e2e92010c0270b8a0082013c02701060082013c38d13ea2e9c34e8315004d00861c680211119009e2b3865711ee139c244884314ca0d5c46182670842127c01386550056236c1dd821d0df21e240af87511016394c296865f024e343c1fc842e84cf159c32b8cd11596099c3b5438d884a2fea013c6590a7e2fec2128021111a0d5c46184eb028a1a9c70a88f709ce127c47c88f30f9e1f6c4e989c30d9a009c43781b301de04c469a813700c60e341e08adf145e07e40fa89011a2a22a21c6c11709ae14b44e9898d06221a641a586191cfa0ce210ec3bb0995057e275849f0cb21f4c412802710de06cc077821c804f19dc42183c9013a35e446d861318bd008647f88f709ce13ac24f86591086019c0af8bfb11b6108453e87930d9a0e341c7886f004e1a9c010438f9a7e2a5a1c6c24d09d627d42b3835b071e1a9a197c6050bfa2e9212fc1fb04bd0c5604086a6832b148c33d881b01e21b2425d4021849a0d6c24485bb049a06540f6838d173a1e343fc802118520afc19786368043139c033838d173a1e4c3668c550f1a1f4c3c489d30eb22634421884111f223cc14b802111b60c641dd815f0a6a0edc51f86950d2e23f408c823b0c2a14bc5bd8a4d03720c5474b897c871b06542738067049a2104479842117f623f448184231c6e1e0c48082bf040a07cc01086af1946236c08c8b84832b12242dd824d032a22a46148b4f0e561c9c3c887f9173a18dc21085ef17f63934481419589ce122403385bb049a210c42088f9052e008446d890302be23f45bd8195173a10dc21083ff1c99065618c80ad07761e243c9898d0eb2274c3968535077228fc34a8697169e046411d86150a5e0bec526415f87762fec275849f08420e32010c65909ce122429f80670646008447e8bfb032a13ac24f8421084a21bc33489f5173a06cc2cf89010f261e2c3c689d10d9a26543e98907026e057c5664021864614fc5bd886f0132062c3ec80ff004110e618884388897018c0dc813488730e644d443218bfe0c82113c5b918ca1f844bf82270dca039c0b5443581ea2e521feca5913050fae509833a87a3260c1dec97b0779065619183a3031606543ec426b8ce209aa1e7c1ed15ed0f36568867a877f0bec17489e8877b205c69043b38d46337a07cc3190ec61d5c1a58363047203e21d7c099011202140438a110e2e1ff41d6cd9912250a7e1df829f06c90eae189820906fe0cd21caca1116650e4e23c82831b69000e34e8002871f23fc4218657093e2fec2758e3b0842222c47b83bb07190a3e147836e871b132c1bdc78917390c7e40b8acc862f13ac33442c9877a0d8c164869486130e646d5423791ee24141a188c301c207b411b8309120e0c5c19e87470d8e0c7c446838d06f621ba1c6c03d03da04043ec8b4f043230a21bdc0e10686230c0f6833d12f6205c3a487010efe0dec54b88fe86f70d0c46180e103da0cf44bd88171a5e1d1c363874113a600f442088f911e613bc33e867f0be6117445482190fb2036c06c84c10b1619645a7865505f60ba431382bd13d21a541df88da863f03841a188c303da0cf44bd8817044235a44544309846e0d0c461803d01c207b41bd83090442085445487d901aa036c080886f072e0cf43a487d7071e0e3447f4309846e0c2418f437b8b1e198c1848688846f0d0c11b835a85e71a3c345866d1b8108de48085b50686230c01e80e103da09a45178747130a0e4c437810d05e600641bd8236872700f40f681010fb2084445485ef0b0e0e461fc82ea85e7230c0708a2f0e921f5c188815b021a035406d838f11fe0bcc1c6cba707190e3e42181b309ce197c29684eb11590e3666e84ef0c8219a21bdc343118600f410887d901ae03640808cef10da19bc1ba82a90d190de606b80d901a10c7e1a18905007a19645e98bff0d1a08c4300858903c227245d243178686230c01e8cef1a92040410c87d886131924335866d1bf22e9430080810b261a3c330890485fb0cec3f182f98c7624ea179c9070bd63272176c445089e1832175c4eb1a1d0b6618886e2859b041c08087d8832b))) (q (q (ReplayFast.packedGroup 6 0x256a046c8b70622196c4bd8817011a002232dc95b00120e644d5865b11351b461ac895a80fb21f40d08085013207140be846f18a6133c03e46cf879a110c153814b08dd1b2e1c1867c8d871b0c19d46ab8cb215bc4e481568d4f001c5be40098012001c47f400992b600241aa88d08d3733d455140098012256a34cc3c10c322c0c4044683947e14d411f81191809198618983810669195e0d0837084bf0bc412f44d38652134a094c48d135d00264ae8129129a195c0048ba68caf04a44a68009025225744a6865711fe0d640f446578d1619b433589f11bf904a64ae80071aae1984094868b0c9219b46fe8df90c0216942c9412992ae001c47f8657000e23fc3308129116e167c05b8683125504a61798293152a1a2c00f860702511a0e033867987561d1c36382f116b11986335868a8cb7001c1ac88fe8caf0d6444d4645959e33645ce463d80c62baa319c39b1a41055e00c82850132055a1e8c39b01de0f422c4c49f0b161952006c00d0b11083e006820e88df00342374395801a0e521c9c00d07250ebe00683ae843b003410e42d1801a0b421e4c00d0791015e0068056895f00342574629801a1aaa312c00d0e2d188e0068e268c1700346ad4479801a11e22a4c00d19a913660068c0a889b00344484443801a1cfa1f8c00d07e10fde00683f68883003422643f5801a0fd21e6c00d10950ece0068442841b003445641db801a28a20d0c00d142102a600680a8808721343044035801a041c20c8041006a182c39f8042819f0e1406740a188ce16942cc409f872e2c4a04bc5310e2a1522029c0ef0736260a027c1a109b1005e00683bb07ea0fdc1f9898d13a628fc29a8239022e159c26e86130a5a1a6a00ac5170b6a0ffc2f584410c720f32006c20d001a2184029804f09d6076a006c017002a003404b80a1013e27ec00387d90f5221841aa87cb07661eac695876e87672184029845c80470ecc0114315862a008a30ecb23004505160a280228127024c011405780ae008a180c3010045186e6bc802287a70f4c01146179ab2008a308ce6900450b7616e80228bf7324401143b5876a008a2e8cd970045173e5b780228b972d7401145c39596008a2e0ca25004516fe64b80228b7b2de401140298052008a2d8cb45004516b659280228b2f165c01145a993ea008a122c2450045090e12180228483090401145a78c3a008a2b7c56f004516862d080228b4b16fc011458b8cb6008a2bec5c1004515b62e180228acf16c401145338b52008a258c5ad0045123e2d3802288f715b401144678ace008a22ece3700451106270851716a1083600b800d002a08341ac8860884b0e0472542a188ce1252133c55d1275092e0798cc0841b001c3ec40d781ae074a062c77f1a5e14944ba80c48047008c4b241719bae10da062c0e90f3102361cc8d688047008c133889e804711741258967004625642be88d510ba0234258839b07060e646b0888111da22ec0e482a102fa05c4237408d80462564212808d041a2542046c92f00ce1104126857d11aa092c4b389411232216c27280c50622260c57987410e921d1c4bd89d30e021b1c40b8c51011a1c540998d2f02320efc507879888bb008c4ac86a308f511062be88d501ee038447d424b88f61964125802312b2254427788fb093e173a125c92f06b2227c2be88d51a56092c4af402d805a0cd21bbc3d906e1092624782fb0c6d064e6128c42814b17ac6f640238046259405289670afa23540c98b8f11f5064e052896712ca008c2be88d510ba35841cd83830732220447688bb01320a84237817d0326071423c873f14220a0c2c483590492341417042a1813221742c54275837206ac6944267800e1102089c3b904b60edc088c9af173902964b283770afa23540528951000e03dc481869f0b3e16f44768c2b0e821d244c687010f220ee41ac889f04b60edc2d240a592ca008c25588fa805f1b1401789e88047008c4b2402f84262f82011c57d014a254407088d5128200bc088800709c6056c481811312ce278c12585bd11da257c345868f062630ac29985df0e821d243a384530c0e1d644e987010d921cf445d82c9053e2f7c104827500462be40dc8c4b0abe099a13ac2a305420bd413a8c4a822702944a88007120615f4088802f11aa21745c78383073223b445d817108de021404380891422117408941718222172c06b814b02e2044c39f803d0e5e0f922e5c16d072516f62be88d50d16278c347853311da181c1bf88ba833b17cc56a402f814a254448c885b000e138c481869f12ce145c497802f102e1f4c3fc8c510cf628cc53185e308360d64230889f05d2340a017c92f000e240c27180e10afa235448c885b12f61e343d884bb15b6067401785cb03e2225c5ce40a5814a0dde273892e814b029447689650b7a15f446a837707020e0c1bf89031102259c45d869f020e040417987c88b7b25942be88d5014a23b418980e1000e240c19b87410e921d644e987010f2216f22e7c4251a3916f62be88d506260b2459e85bd0b970d6444f45bd84b616964d78b9d125d092e34f824b0d1502962be88d5014a22ec2d28967073217cc07083fc8b4b259423d859f8cde12f634f868a814b11ec0528881052e0d84070859f12ce12f4139459f8afa23541cd83d0814b041c08080a48b3b0c4c1c18334877b) (ReplayFast.packedGroup 6 0x361425482cb06fe0bc4394833c838319ac3368df9065a031c0e0809a818f19ac3368df90c92031c0f786010b2607062d28882818f19ac3368df90c92192c26380c70b26166430086bf06b23612063c66b0cda37e432584c70c921694063819999b6166a063c2151b0901460ad832d018e014445040c78cd619b46fc864b018a131c4f88b4c80a319ac3368df90cde19240d980c70b3607b466280508313169449840c78cda336a04fc2f103f61ca404f409b8cda19ac32485930b321804301801d1bf500c627680070a6e008c44680ff020a1f6404c88db042e073c479884101c212ac18680c7013600c4483818909c6145c1238d81191e19ec24d874f0df60fe440b83b9076e096c22887e30dbe24040c086ae831303fc08287d9042e026c0638905064a06642b78189050e0b3c15a41898132007460b80890311066604c819903820074236846502f2074c23a866508ed070622382870ae207ac11a82b3010a09140548495072611da0ccc2af03132f5c0ac81788137031c07f81050fb2085c04d84ef06420cbc483890102e7005447b409b81fe04143ec8325042e15bc04d40c7861a03fc08287d9064a085c25281c102da031c1e685090c92026a063c16d02e61294227844505020bcc33685090332073425680c70cb20624159428189c6069407089070a2e241432c84ef191e19ec30483f9103615ac2cc866719710706011830d111a03fc08287d90132236c0e788f31082038425581c109c600c44838517048e126c6478d810e9e1bec1dc83b704b61b7c357840111ed00c604c8030838303fc08287d90ade03fc08287d9064a0f3422281c1120a141411a817908ee021424a41c18cb2241204dc1730382071c05482810135141628285070ca913be0b982bb09de0ae2186c4ab0bbe03fc08287d90a72241c2f58901042e30fc186844500d50c362b58099064a085c29e8bd7059e0564186453d967e305a186c01d15762b0c2778178859f2cc414382cf057202141864539911a03fc08287d90132085c346866b0cda132c6178c17158613be5eb80c709dd14de00384f186ae2412277c281015113b600388a881f3127c65a40818d161a3c179866b010239aa011c0f90046232c1aa894484a30eec12844e989ce18f2225c4e7089507562f781d489a714fc35244cf8a7e13c20e6c53f039912b629f86a8892714fc29e40098ab2002223bc553001111d62ab800888e7155400444718aa20022237c55b0011072e0e580088383070400441c3838600221e6c53700110ebe2748008875b124c00443938a720022158c54f0011071e0e38008854b1a8c004423589da00220f4c4ef001107260e4800883b71a7400440c58d420022011c023128901ce1108314804703e4062889506222494039893501ee34ac49e84670b4a008c00481db0f26270c3668339152e33240f681fb10ee06942cc85cf116200fc63341db818a22544928073126a34ac49e8023001211cc5ce4073818a2254492806703b61964239847109d619a42d98073072210c2039c0c5112a076c27585a9127a1e4c4e1807315b9076e062889508ea11dc23981db00121a4c4148791173a24920edc9450d4603e600388f8818b001c1ac88f881270e6452c408f861e0c4c32a86731115023604c8629079101f60c18d50806b0eec07c40338776024a004c0090cb5007e085808e8013001c47f80330da202340048677065a03141cd838310fa23a404c84cf03b61b3c03e803509a608d400f81e9054a2c2201ac6cf095a06fc23c800d006a0a0c4078575098d064e1888203166e2d3c35782fb03250316368889b00120aa40628956855317ac6f740c580121b4444d89391222214c154887d018a1c943c5895b01de260c4bd8817056219f21bcc37907250aa615488e9000e076c47f43938a9205d20edc033011a026426783af1c8605f40ed822d05490aa600486d111360c4c64f895705521d243a3897b0f221b1c40b867d12b60ac649586d1113616ec2ef84670b7a19642d281ed0b820fe40338b4f04c218b411c8431084212c2154c95b001200cc6e689a0818b265406242a5837e11e42218d9c85130a941e641e9811a02241d6403392b61a9c46886d711d202344a6805d11fe002416c887d013207a41ec83e107be0e4c01984d3003e36640a68913011211ba019c6d711d20234154808705660a24141808d010e05f423780330296054405488011bf90aa604686d711d2026415482b106da05346af801e8727253402e88ff03d20f7c1f083d912b6002435388d105b221f436b88e9011a0e4c36c80871abd1b66046809909a6007c5958d99029a37f404481788727023415d8a87010e134c1d641e992b61a9c468894d00ba23fc00482d910fa1b5c474808d0d9e07a44ad86a711a2253402e88ff00120b6436b88e9011a01f41f241e9811a1b5c474800912b61a9c468894d00ba0b6443e809911fe1b441ee847907260a0c0a6816f003e0acc11681e88daf196c4a68009127224441898383193230ac29085110e8225ec3ac89d3102e0a7c697877d0f8612444f646d58e82263451f43ad811a02640438085003e06841d646c395c61b0a25cc3ff097218e41c646d1800e1b4447f46d386260e0c57482230e8a20444c6875913a603320edc08d0132134c00f814d017f02fc0ed8176811b023432dc8d10d4e)) (q (ReplayFast.packedGroup 6 0x22f43ff87f90e5a1e3413c8b4f086e22e40f683f90141020627688bd0cce22f41ac86a110d218b444388b90cee0b2c45e88af1a5622d4275849f0792020468746a18c5a22e423e80ef0d42221c56e87490e0233ec45746a186b222f2316c6770596017223ec8bd046a1a8445e84ed054a11f445f88af0c5a221c2d483551172229469588b50d1618f4325866b032e057a350c4ed08fa043445f447d917a08d445788bd0d4216cc276835506b20a942d28887114a22e46e48d2b116a22e445286a708fa21a2353c1c90d4b343c07c86a388c611ba350c8bd09da0a946a1469d86b2221a333c3551149196e0f486688c7b19b42508a1c85970b2c45f462d917a0d6427640cf8632033a314c353114118265f98df10985059e3a487470d922614594413b828204ec19940cf82ce033a300c4a307e9018611c85b30c26162c03045f983a605da0a9c15306d9173663d81688b5f042c22b442988ce1652028c13100a204ca0c6c6970d2a0d3430a818d053e10a2015c5f90055163e10080f3145d0b6e65882db0696046411d86ae814b080c052457587322e3a2b8c2050f2900ae104802a88e31694030c4670a65009e030802684cb3154132826105d20bec11d812d16ce1142027c653064e013a02cc2fb00b209921b7c52d090211c20e1c1a106dd00260e183930011156e1c3867c827b04f40a085068ab3119c49f859a8aaf111422786088397070c0e580a88a57001c47e42af8a560abc3dd4555846a19a22a9c46700651546360874e877b0e6c1de40bf8ce6054405f454f8a06124a2a4c1fb05e214fa04fc0ef013d14fe5a78b47173914f66e1885102f514e60028bd300aa006a293c00711190dde17d8450844b0c8c337837683d71e040cc418983d2076c33440b1816223f4063c4eb004102c646184ab00060176002868a80a302c40de400580a2031c02e8005000e149c11281eb0311149e00280070a4e2e6c063852704560014003805d03da0144324853d0a7223dc61485bb00ce13942d285fb0b2610841fc843319e61e4a29ec05100ba19dc00280071aba1a3a29cc00500ba2a52293c00700ba19dc29389f90d1d14de11a85a88a4f017402881eb000b00140c9c0071209008e0118192805f008c01741d18046074228cc02317e10efe01183be819f008c06742278046089a0b5c02302d5037e01180de8a0f008c4be44f9804613e20cdc023033513be011874a858f008c16343ed80460fb2270c02315f50bfe01182fe89ab008c6b944cb80462a6a254c0231a1912560118d7c88a7008c6a94451804616ba21fc02319c1061e0118186837b008c0de443b8046309a207c02318850ea6011840e86cf008c6124333804627a2190c0230a4d0c3601183a885a7008c62542cf804610fa157c0230d590a7e01186b6850f008c3be428180461b9a134c0230dbd02560118094839b008c5c3419980461e620b4c0230d890576011833282b7008c526412d80462b7a002c00500a20174337815c807303dc4a940059142001446b866f1116031c11088bd06fe0c4c028805d021a190432583bb11ae254c01c84cf02590436062868e800b031c112805d00a219bc33b868f07c2001202ec66b0cda031c300801b00260074028816900ba1f640868baf06aa38c2086c0c70cda19ac300801b00260074028816900ba1f64301832d04620d6466d40c78cda19ac337888b02b60c4c0cc81cd021a1804301801b003a004c0638abf11ca07ec178876f03df03dc394833a821b01440ad810d03d71a3c001c69f00050736086800700a219b4335867702d235744f8410d8cde222c1dd8a470c9219b466d859b126216542d983f91576001c482805112a619bc445815b062619ac320810d07020dfc3478883117a031415d82b909c212241f182d304de2a140bc8567027210841b3842d0f1e1d7a086ca470c9219b466d859b126216542d983f908a6056c02881991142001c482885f123a254c337888b0d1e031407b802309c20734075831317be12ec28c810d0f121e343ac89d30ff20a7c52285cd08750436189810d1056270c19b41cd8f5a1ecc4e9878f02190666336819906b2336c18a41c189ca03ec24485191d2213520ccc0070cda19ac324819882b7001c336866b0c92056c0c48353033324145d285c515190626461835911ad056e336815b175e16f446b415b80a219b4337815b06aa336c450815d8d1e0f84265415b800e19b43358905174a18042de410d948a2cf4244842d086e01944d740c78cda19ac337864900360074009815d07e20dfc2cd860311c9026e1f0817c80a319b433586491bf2031c04d859b0c02001c5d28051175e0d5466d409b8cd619b46fc864b021a026c263815b0312086c08183b28313031c46b800700a224120adc66b0cda37e4175409b8cd619b46fc810d0136163c00d801d000e1f64347869f148d026e063866b0cda37e432586490b32026c1a184c6821b192c01e84c6818f19ac3368df90c96192408685930b32299430082250036131c5d78007018e08da086c66b0cda37e4325864904d2166c300801b003a004c26380070fb20d4c5d780c7821a056c0634051818e19ac3368df9065a026c0c485a500a1031e335866d1bf2192419680c7013616940cc81c10cd619b46fc864b098e0cb4063809b03121694070866f03da163c347888b1142) (q (ReplayFast.packedGroup 6 0x21ac0b0812f01c2038c07684c50d5e06961fc8367091a10c20b0c1a502ca18c465687f702c236020b2c2e307c9009e1a480270ae204b20b1c5eb0b6a0b343f18c230e06019c4628bd50d2a0bec1748823104e26543d08acd0cf618bc240846f034a0724435816302ca04bc09b812d084e081435c42cd8ff22094317836f0d2509d60038359118505c616688d311920ab42f585b5118a20e400a88cf05ea230c254851b0a1a05c40dbc359111105c64648489118a20e403381b702e209d4655417180ce139c244865f0fb61f4c366878d02e233220dbc8c909ce14b42a0849f16be08346878421022e0fe40db42f5855a19dc41742ed904a0eec34b852d08e50b36152825e855b001c4fc425f800e230a120ccb106cd026e24f809a842b1e1428c41eb87d207ac208415989f613dc2a340c18a5e1a4a05ec4b309361264283409b875e0872041c2f514b5008600b89310042005c47b869f0d1619b4335868f0106041c08082ad0edd00864948017802e254c00b80810042226447e86771aba0d5402e88cf1b920bc45a7872512ea29fc02ac59f016d00864a9835911f9005e01080170d3e0174347868b0cd6085430640178042005c1e2808101360014346805511ae336c08485af0942299c5e68ccb1361026e04d8dcf0912235c314896105e207fc04ec5ef16c62d3a04dc35311ad005e01083c5002e020c04e868d0c96001426382d501350276041869f02b2027422b8dc317a6097c6fc814f0c4a16442c682cd02fa022c06080bd065a0d74120826c859b0f84041425f88ae2f4c53384c70a7200741fa4159893e213204ec2ed0102183404e849f098d02762ea85d901061a1434f83f905aa10740be817b001e06fc23c83db07c6067c0ac8da105c2191c3298ccd0472037424484df09ba10842d88dcf085a1e4c396825f1141020e02e868f01061a2a00bc021013a167c34f80b700ba1a3c34586410cd619b400b82ad803a085623482ea802f0c4c040837f0202041c3d589a7002e1d0204ec101020e1fac01083c50102027410a82ad0d1a1a2c445832912c2336c1ec8d98855b19bc00288ea842b041c070837f12c20854002856b09121a342ef82cd1142090415642cd83f60bc46c7833c855b162c2be861d0066184c3fa862e842b16cc4b0805d17a616ec4508241042a0f7c13689d50c3902760e7809d111616d41d587470f4226143a089d30eb2263410485730bde1bc429e840306260dfc42f82c9091218dc1788682813b19bc194856f0b1100861e28081055a230c1af8905059a008448085b50cee12242f78373111a19642b6809d0c36236c30983ab17ce18ba010c05d120a1994010435f878a13c424f84c3095a0d7a29ec2090b0d12b661784690d1e199425642ad82120ab4278c4c70992192c1afc68b0cca2412156c10909e20ab44d8864d199a1a2c332835e855b0104156868d08d2164420e42ad8082192c3378c2f000a19b429e846b04660ab21e2c3c50d7e1b0434546c5891a18da35fc0050d7e1b060ed89048d7f12440f48904878b03140e4827913c6192c335866d078a007400d815f002607a43f543c58d1e2b04426846d08ea04040e98178851f19c4194828e86e30f141b846b783560f0c2a746ad86320eec1b28bd913d91aa624f858b144d1a9e24f83af0985153e08d84b70a62064212ccadd04b223ba0cfc19f0a9d1a86031812c8d3b1c740b44667898e213464083448c6b0ebc35345c388ce183c2cd44ed81ba0832248c68b0d1e192c3358e6b09810336066859c88fb18e424d806f80de037a165c631059618ba092c31d02491036349869507861242165c0b905fd09e6062868a81d3149407441998bd60b2a074c39b0efe03a4697819884d30ebc6874081917a09e427688a5062209a404088bf08fa22f445588350cc619741ac8887015a170c45a84e30a2e03dc05288b9091e108445784890bca19140f88201081a06e409645c3917a0d6444382690cba19944528ac7093e0c44056847d117a22ac21088af09ce12245ce87890f26289c4e186cd0786163c674856903e20cc412d812d081a2c822b4cb9d0f26270c2c7872d00ce16ec29f8a2f04c20bec0728450891f119c24785c305ba17542de44ef84b63294519440d80ce16ec188813317821bfc12785a500510b2e59b85b70fc20f2449d85871846103431d824a84d322bc00388a9117a09a434e4279800e2e7a134c007115222f41aa85bb00ce11f424484e7010222fc452827905f615a416588b501ee145c6928081117e11f44528007115209e417d8569059622d428b80f705d20b8c27388ab106a10041fd826912fe367c6c085e3058d09a623e88ab106a1d3c37d8a99034a06ac1f28269074e13ba2b4c8a50b76019c126847d0912139c04088bf115620d445c8dc907921bec392878b04c210dc2018c5508a203940e688e0879317ac2dd89750fc2265459b8c2311de2f842b484d4859722f427585a884f316ec23e8081117e22f413c8b150bbe17ac45c82cb116a0f243c9872d169e07b42de43c9917a16ec033847d0912139c53e843708420fe41e4462d8b4a17021e4c65909d6127c70242cb8b7611f42448081117e09e431a8b150be2139c45588350a2e0b2c3ed841a859711f407b85bb00ce139c45586cd0e5a096c0998b4f04c608040e642798b76019c23e848909ce) (ReplayFast.packedGroup 6 0x85c040422984520202116c22d01010b96185808085b704bc1a840e781ce2c02166cc850d010b0e3a885348447145c111416382c60202141c7b7138614a213dc2830101063e0c7827a85670acc040408d811a0202060c0c1077d03a64ca80e8855b0c946d44215842a108a14dc5ef05c909e65ff808084eb177c2f9859b045708ac040425f8c82191c321858884af0e741c742538c6e0b0c3174153878e054a0c8c9d30a620f0c63c84b70e2a0642120c5e3077e3962030caff04820184113c35500110186113824115fe095c129825f054a09d451787410e92274c380820509c604cc1a48dc700c21a5213ac22704e9097e113825f04eb03dc102425f95fe097c2d484df04721964238861304ae094c51787410e92274c380813306921a5212fc275044e095c129823d145e1d2438087910d9216dc48a894f09c604dc0998c5504b604644d7845104be24b213acaff046a2bfc32c85b30cd1097e21a84010a8a10ba113c24115fe19642d983550012089c127c2a50cb5089e11385bb1211089e1208aff0b661964275866907b21a7c1888253009216ec499800b012607940408227011a222a120c5bb000e23da117c007120105c63f581711615089e2ce86d30a1a061a110c31907760e1c29a85d306c9086621c8960830f25ec40b87410eb2263418883bb07062ba436585350a36061a049c5f3012629aa106c22f179908162dd892883e708640404019801e006400d85cf0462181404485c1176a387a0f2c5bb10e907461ee82b6836f1ed4365419f803a004c00d83f282e315bc1fb409d83fe16e41788489013905a64e18c2a82c70014501414984420202094c00911ad035618c83bb06c501fe06a8476805319642aa4009800e230c01482a50a6e232401488d300fe08d40044029800e230c0db8149119e232446288390052005446980d3084217ea069c51709ce2e74322878b0f1a06ac4ca87d30ff2314433d8a630bc6106c29783bf1a0500a600388d913f200a402e88d2805323242dd80670052058c0a488cf09ce1224462883907fe282421b87890f261e2c4c6875913a61b341138c6518be04a462a81f313da0c6426886150232136c29786b118b900a600388c3111600a42cf88d8805305244678659119209d444485bb09ce122446288390a2e0054469816902e2169401487530faa1ecc0698a33086a07320b4c149119e145c46482751112058c2738007118a20e417882fb05d2067c069811b03a205a43b48785073e19fc40b878d08462e720cfc5170e9e1d544ca87d718a219ec53185e308c105c628b85bb00ce139c13187250e561c9c4ca87d70ff2314433d841b1a05058e0a488cf1192001c4618b7b036d05260a4849f09d6196446484e70912001c46188c51072045c26b89dd0a5a067c21081630cd20d642d485b31112234c08d8067173a10ac3c4878d037208743e9888b14c6278c24a88d882c719644648007118605c41ec835911122e743c4821d13a6222c349836d0c26079423841499192139c00388c306b2222403381491b9a04ca0a4c4eb0cb21bfc3c78b9d08422b1a09fc6590b4a123a069c8c9000e230c46288390956034c09f89f9002a234c1ac888902521bfc3c78bab08b904fe00388c3036e034c46484e5118a20e403381290dfe1e3c09f83ff0b72122421b413f9072231446480d302521bfc3c784ab11a604fc2dd814882c3145c33d4149849a13a4210845c827f234c41c88c51192034c09486fb12fe1be44e9888b0cb2139409f8149080236b44f188d8829320e4462865901a6232409486f913a6234c09f86ff0f1e1bec4bf870300ce13940a483c107860a6a0a4c34d06a210fc16d831d063608f421d8b7f17be1acc3838148827f03d4073812f06a208e422884710a6234ca097c3c306ce11446a6412980ce1394225813318aa03d4073845106a209041a740d39116232400388c306b2222411a82a50cb2167c46c812f11a6034c094412f8b4a19a2094c8c901c7139406fc3ff0bd62d4433d8639097e205a069c0670b7213941ff88c510721484291886b039211bc24084370f1625fc3f08c6508fa30d406f407f84be08d415688d900fe034c54a8607185a09e2069c573092101fe15688d9119e1a2c3478c2d04ea181c444808100ce0bc45524009919209d4444817111a623142f58659001201fc07186970a5a034a071c5eb0b6a20ac41188270eae1f843d0838d0b0e18ec4b88205081e093c36240d3800e230c06988cf09ca065443581c908e5034e00388c3093e18d4304820c80ff034c469400980fe1864469800707760f0c445800900ce16d410284031a821fa43f3872d0f2230f402c862b135e10c2004c8d30012034e1fc83ff04d2233a004c8c3074e186430988d30bd616d446280d30f121e4c3c5878d131a1cb43f087f918460e342c380270c7607fc1a780810472093c31b8481001211bc22182e70395034e1e186150c32234c2f580670b6a231441c80ed119e2b1c31a842110d610c424684850c560d9c1998cb10a2619ec40e88170e5a1f8c131838d039a114431c80e3027e034a076c0670b6a139435e8129086d01fe46985eb0b6a001c46188c510720b343d887e301da233c1ff84e500fe060423e84f881db231446985b50bd60b3439387e31846058c1e08027074e1e34381806710722b1c24f86350842))))) (q (q (q (ReplayFast.packedGroup 6 0x1c43780f510ce21c42d2813f049e10842738b9d09d6127c3c48793131a134435b89c30d9a15a42c78ce903e20cc422f825b025903d61ac800710dd030627386fd026d02fe2da8892817b080c0cc405b864e040c1df405787362e3a027c0f70a460e6c14184ba80630024000c04f06aa0d5c0008057000e14ac446803110de2dec47b405991ee1a7c499400186aa001c027805711e6210447e835106ae223405f81ed045608a411787d90b6e00043d687b70f66274c366872d130a2f8435b863f021e161c61e85ed0c4e0302000c04f045608bc02b80cb0b6e23f40f684e3108223cc05e87df0fd2274c26886b70d9a1cb4087800100b603d402c8bdf037604cc01387fa817b16dc47e81ed09c62104479811f0c7e2f842c38a9f0b0617b40b585610179047e20580f5153d043e27188f304ca036e03388f6817f015c02788fd06ae0d4457b888b068a194432380bf045e036c0b9890681b7223406d80330b7e1e242108b9d11ed036e33180ba817f015c02788fd068a194457b888b06ae223405f890702c6198c1c740bf91ee019c2dd848909c62104479851701420fe4645843709321e243c5878d131a26543e987f907720edc628867b146638fc12040a7901e02d42634071959e3294664404f800e013c1aa80bb0cca01c41a08ccc80e30d540278007017619743328071095e192c31180b480e3015c0038355009e02ec038886f0366197433183570a4e0d4407080a70cda15bc4e440a783c61924337888b11ee00cc37c8cc8809f013c1a18cf8809f001c02b804f06ae029c57b8355111a21bc48381b30a3e13ac32c849f1a3a108406d404f86aa222c00380570cb202fc43783571362223432988f709d6013c2738067043a038e210878914f9036e32288f6817f06cc483851f1116127c27588f7043a1f3c5674071821201c408480b4803f192c00f81570c0102d61a883450452180203fc66b07c5015e0038659046a01fc1aa80bb120e015c05f88fd06aa0d5c44688f700ce139433485b30b5208bc05a86530646013c4458421043a1e2435e40b586aa23dc1ff85eb0a4621bc018835103160d143ec81ed016a129c2c3888b043a1f7a05fc35511fa0d5405f85a9045d02fe07188f680af0d5403f81e900ae241c0b1863d03621a3a02bc355074621bc0f4807f0b5208bc02b8811017e026c44540bf86aa0e8c437807f03d216a41178057102e1f8c33b86690b660c8c00f82eb07f2107416a8d4108d207b41e782b902be0a1431140578cee07a42b98acd0712222c02b815f0646007c32a842b0c0101fe0ed82a500fe222c1918007017e23f40f4865d02e2127c02b8654817f076c1528007120e01fc44583230cc6197406d83c115ee0f3c1a8822f045217ac3ec80b50cf6205c3f187c0816b148c43780bf0169036e255832300620d0c437810f023e08bc06d84670caa1654339832e81b7193c06d8e2307e9047e29180e10bd619ec40b87b10fc612e447b407f800e076c1528907023e0634133852b0746040c085834306fa1f645668325045e083c2b5865900fe1952133cc73006221ba0c6c2a507760c644088817131a274c3c683b906961a5452286590472184c23888f701360d5c11788fd111a03b61ff80ec823f0d5c152800706320eec0ed8907108223cc4468659023e07b41158229042e08bc3ec85eb0b6e032c3318267159a19ec1be83a311fa3144288818d0fbe2f8461181810a0d06364c689d30319099e408881700661f8c133411f854a001c1b0865903b6241c332846106fa0d141a88c770ca61f64043811f09ae0ac42fc44618cca198c32c81db054a001c4838477045e17ac5668a37102211842968033022e193c26b44778cb2119c2de80330bbe204433e4461970620421bec37d1ad910c61d58594874707a421881090746194c25184c905a20d12218c10903d2130a0b8c2a5000e23f40f4807f02bf192c26184c117e60d0c0b8815f088e10720b8c4450839057e32584c1095e057c33a846908d60a1415c407f800e07a41ab888d0c9619242d2822b014223dc0ba83f904d637e403385bb091e222c2808a07006610843c4843109ae120403f408182e202020e8c1d101010a5e14b8490802f0a5c00b4021852e008222bc2970b85110e6c38080887f3a2c040443b9c3a020205ac0b501010de61bc8080803f007c040442b8d5602020abc15701010a26144808080e701cc04043b5876a0202213c5970101083e10780808837185c04044118ba202021f1cd9101010036006808084670a5c119432f865e02020f1c1e301010bce1798080857f0a5c15f43dd8c3e020213bc277010105d60ba808081a30344040418b83160202095c12b01010f1e29d8080878b0a5c6a44099813202021e0caa701010efe55e80808757366c04043a3874602021cfcb350101077e14b81de82ab0a5c0aa438f944202021b9c29718510a4e149808086df110c040435f961a02021a8ca2301010216042808085570aac04042a7854e0202181c30301010d3e14b860e869b17fc04043498bfa020218ec2970c19021e0438080850b0a140404307860e0202118c2970461022e14b808a85230a5c148431b933e020215cc2b901010ade15b808081130224040430b8c0a020217ac60701010ad615a808085770aec04042e78c06020210fc21f010108461088080842f) (ReplayFast.packedGroup 6 0x14ac23380b10646051615e858881772d640ff87250fc2095c2c38109196502c600184eb0a550276001852b0cb202ec0c4865901622404001852b028a236c04e878909d623dc56385b50912139c210839108590516001852b016219bc34689e30cca03ae24f80d1832e03e204ec09d1186000c29584eb03c5031e2738067040616dc07781b319f626ec03886fb0e0614743f087d317c236ec32f40bb813a15b41ad40b181620276001852b018e02ec0ed88f7120200041ab809d111902ee00080030a5613ac02e404f8a2e03dc2a38d230fa217c42f1897f058e367a00ac4e500ce31c454c400f829a0342001c00f06b6003c461804f120223dc1ff85b501ee139411984ab002a08d405d85eb120e000c0a240bb91ee003c4618841009e24041ff85b501ee139411980150cb20c444798167145e03f40fc80bb0fbe1f9c3c886c908fe03ac24b86bb0d5e1e1c11a8a2706ce108c52840bb801e230c027890101ee23dc2da83ff09ca059c51781f9062203f44208233002a08d432c88f316521eb43db87b3028a2634366878f0f42071c134869914a204b440583c300a10056255800f118623dc0278901002a241c00180ba84d310841ff857f0ada108c2ae878309621abc11c85dc846717bc1048167145d00be34c802e838f003c46184ab00060b64483408b81120aea027c00f11860d2c48380f7009e07b41848148809f003c46185c50696241c24384ab085202842e783f9007600fc0278385065d013e47b84e5120e003c461804f01ee0ff4630815102f5003e007834306ae000444683730116003c25585a5085202842348d70801f0004255800f06ae0d144468327064a0dcc3ec81c70b4a09a405088f708ba0e942ef83f909ca019c21084330f261e3439687f904c608e4241825c838f000444683730117240415f808a801f0cfc00783571c5a2404446800103da0dcc045c5ef0d3623da007c35703da1964000800f0466169423382dd08420e8c29b81db120e17cc1c7855b0cfa236c1ce814d02ee05ec0e3808b08da11ac31643a3800222341b9853f11ed0e3e000881d0e5a204425586590b4a119c133855306e6236c19188f7169e07b427f4385920e17cc1ab88c3078a05e652c85288227139c089402382f2008a0bdc17b004505de0bb8022838f071c01141bf837e008a042c0850045021e0438022820f041c0114105820a008a0b6c16d004507160e280228203040401140ff81fe008a044c089004505460a880228297052c011416f82de008a0a7c14f004505360a68022822304440de413b870a04ea05ec0a50179033e1c280ce80a32ef402842978356153a02ec05d052d0e2e1f78564870f0ca4215437d8706268a08fc1f3023d06661cb8198853716dc14d437983e610c2015c39900550d8e1e184b6866319cc73141578652055a150c4e5086902ce00080b285131804305401f8646007a133c35704cd09e6002827884bb19642384205800e3572061c0c3054105f60a48ad282c709743508af2805b274c3ac8313070600b44d04047808e012457640b58d3a08fa04cc45508b2161a046c31316e10116022804904c1005e07780f7002e008a030c6530169015e2618ccd016901560be802280530cb41ae400d9b8e001c2d98aff074a0064006822680330a94014400d811a2bfc10280f7065a119c2d9824d00aa36cc2ba80570662222c01183f90132323c2ef85bd015e0b441448445088e003400c405595fe001c1bc85bb126601840b1836300a90de62dd805885b7177416d4351979a38c41a84365947e242c21243638aa228fa184c5f3061106de0db89a086a32cec3f5434b865a02c2198c4670c5a166418bc5df03da37b2114c6d51349023600385b315fe1964046824f074902366e3833115fe196423380070b6616ec47b835511920c4418b83d90cca0a04114834b111602340118cf9077a0de40f68e028697127c114888b0ce619542268419045a1662114c49f1b9a08a219dc38711150cc600385b30b7624c402c82b58cb20c5a066c311070603344d042b1879a13b42844229934208743a0414186c60d9413e814104510a0e2c5861a82770d8c5db827102750a060fd809284d319442c98417015d087e10f83dc82130424011426786aa149a132cba30a4d09061ff833b07d61d2431c86c91b0508a6167873483cb063c38a865e83c70eec35441c983720ec409b402187160e5c010802281af035c23a41c385e217cc5f441b18736148c07d86c281d30e6c4ba80e883330bc40fd85f4831b0724011418b9116080c3304173871219f2011c023110505c61b783e482bf1a6417f8636827f0314343411f987e0a14194826b03860b9415a410f864a37d200fc4a1003d03d614087cc81a726140ea4023800e21bc1aa8009004621ec43a800710de03d44338871105a34ac43f813f0842043c44280d3054a14da087c69f0a6e15240b14023800e21bc1aa800901ea219c43a81e500ce043c43f880d0046221434f815f013a1a2c336811e82bf1a7c43f887501ea219c0f4863d0b3e02dc33c811f952a0d3417a8878804703d44338067062221c441685eb023e07a40af874f0e4a098411d816b11de1fa44e1858f004505ae1fc826882bf25d43f083391bae23ba08fc311015a17ac033848909ce0f2425486fb0fee143428d8c551681043e43a86590622)) (q (ReplayFast.packedGroup 6 0x26344e18d81008e146c05e41f184b606ec5ef82d3025a117c5f041ef86a60992090c117024209520f1c933009e2b743a48791173a10845fd41d19ba224c20dec129007228ba093ca67101e049c26341b1810e1faa0b2c2f502c9069621f86891a0205920d1c3f9101d035e02a80d70045065e0588be500a90626078852309ca0ffc166417f831a0f920b8c2030b6e17ac0d841698bd60e0c15486cb113205a440e4165869a2afa099c00701d10446070805481d3000c482406f8fc225fc31c849b1c6601ba05fc04f1b8e02fa027c04f03de258c16388d307a204cc4b0889d1b8e24b416381ef12c6234c027839b122a215c16c80e9129e1e2c0f4805300ce1d044bd88170a4a34bc3bf8659093e2fec1438a2708420694175404f809e0444099c00705962402088c2c711a60c440f7896305022272027c00712c207bc4b182c711a6013c09988ea809f044448083e1022205c40f784d30222013c0bf822f02c905fe027890106520a140f1864b0ce619c470b80890046052c1b782b70cca065a0b2c04f12020c6c0de81a302ee0a3c0a88e16822325840b28901022207140df80a906de013c16381a104f60db40a6816f02da33e41ae821f06be1eaa088c9610222059647581ef12c60b1c469813387060c4c0278171122a215c369850d030e2c5c67c4111920204440d1804e822324041f2811106de0a140c44111837a013e4808961009e215c0f78963129e0b1c4698171083e24541ac86630cca227408884e309dd044608883c3125a0c4405684e300ce039c4d78ba082230c4405684e30a2e04441a380e70602163c19c840f03e21d3c4bf83a8822306ac3df40e789c6039a027c1ef12c605c44a782c711a6013c6d988ea809f07bc4b18171129e240416388d3009e07140df81a106de02a413d836d02de074418b82b2809f05c44a78901058e234c20f81ef12c6245442b8359113a08d41f2816506de05fc099892d062202b42718517091201c402781b902221a443c68dd882670b1c0f7896311a60c4444e80ad10ae138c28b8915125a019c03885e5037208040f88347025a04ca11ac2c711a60c4444e80ad10ae138c48a83a7034202ac1a3892d01cf019c00a85e501ce17320dec1bd045f040408387aa834706840d1836b0161023e0a5808e837b05dc02a814d0611068e04280b100aa05440a6810702ae1eaa0b8c96102e20a94117417192c205c411788eb031a06f40f4847303460f941c9836e834723ac0de81e9031a11cc296846f03de258c16388d30706068c1b78235015228dc16b85df01860ada11ac0b1075a0a6465a41bd929e06340f78963058e234c1c1852912f608d4176417192c2001c4808171031a06f40f4846f018601540808107070e1eaa0b8c18d0ce619c470b808900460dac0a58170837b0b1c469890106220d6444e80ad058e234c480841f129e0d6444e891510ae24b41a183a7034202ac1a38015037a2a621a3c3110df21bec4c689750b1e103a1a1c18d07ca0dbc0c68235072611ca0f7c22f03de1a7c4b0433f8652078a045c2f501150cee0a880b100460684197c2ab06d907be0f782cb86b225820f7c1ef065e1a3c2ef82cb1b8e2272165c89d05e20b1c4698b1b059507be44e832f12c20bc416388d316360cec02e82c711a60c4444e894f03de24b219dc96107960b1c197809d03cd0cbe347807f05ea340470b42c7858e258218fc10904ce029a18dc08900a90c2604387aa858f0b1c1aa89008597374449641d3831a03fc23a81d3004501760f4805c858f0f2c11742bf92c216d449842bd875e06341a38054854f0ebc07542918cce1a32134c68d0cd60c6a133c2d500a904ee0a68176819f0eec0678409027500764bd87e31671004e009819f003a006c1fb856684af0cec4b441e791160dfc09441db889e05440aa865706ea07141488beb02ed03e63148128813b167c04e40b1810a008a047c023054e0db2001c08f0162000c687852a81b725ec18f408f81f202c4001852b011e00fc20a8268811f023c16a83f9083a11a40f3825701b6230c058809d000614ac5dc8c61078a076c14281e3057a0ae212bc8f7120216d406d88c3013a241c12b88db06122234015841103b60b1c566425781b6230c18988f7120216d404e89070bd619644208237111a15b401586cb10222064163898d0f42076c1dc86990c36184c16542378406261c47741e7811e240404e89070bd6036c46180b1000614ac66680d901c21f6419488db18c229644d0408f81f2196404e890701b6230c05880030a56119c20c84131bf212840478a07046e03842ef834f04ce095a07cc0030a560afc07c84190b4a11ec32c80030a5608dc2ea85330b1233e406c81e70fb108de001852b0b7a08dc67c40f9888e02c400180f90a550c2606d88c3013a0aa448342c7813a241c06d88c3103a270c02942bf813a241c06d88c30162000c295864b0ce2175c46d8c6106260afc4808acd103a270c67442bf8162000c29585bd057b08dc5544269940e2e92133c0db11860274001852b17723184080826b089a078c3ec425794b20cda0f1c28502ae05441ba41db8162000c29587d90c02071e08084c28313052c1b640db84ce19641d280db11ee00041b9809d120e17cc05880030a5602ec48085a508ce062446d803307761c8c5ea82630c2608e412e41898006) (ReplayFast.packedGroup 6 0x2f7431780b906cd01a602785070d5e1e6c5ee82fb06cd00c60188132803f007433788b3003e188c333405783ae0502028c64b0942055a018c03100a204a40b2804f0bd6015c44581730136204202bc3af00ad014601880cf00d20e0c4458099065a0f2c126801d028603840284143831a050c0f4835c80a3013c0678311015a17ac1018dc709562b743a087490e8e25ec4e98b710e021b1c4c2881717c23504611867b07f239e419084f50d2e0f0c013805109be343a04cc031073601a602780cf055200c600e807d0062007403e81e9054a01a40c7407d92d20314203406981de033c6e3804f15ba0c443a08747138626343ac8985008e01f4445806900f3013c1018be1070200741dd8535147e03541db81190476136c0a085ed081239e404c80790de501f607780cf009e080c00e811512d224cc15281e915ba19643a3824f093e2fec36385a10b462d3c171819903960f5c03e40d18ce2055a02bc01d00ae042c1448217003e0a1406841a785f61b12068c01d0982034416a82b8833313043518cb482cb00740c6831e819f033c0b2852682872aa419f814282cb033c00e81651146228406b82a503d2002406d818f831a1a920b2c0c5017d036e027839b01b6014a0a1c055099205dc043814d07e1033e003801d019e03a408e80c506b2101a08ec35912d1045606289e2819f007407480cf01af000431440cf803a0c1c09480cf07360e0c0c6888b06b2035c088817700aa05340d84111820208ba06bc33f06be19cc338808900f5033e094804f159a20744e1898300a6038415e407d84f60b82017c04f00ee00bc132888f106222642f5812902c2138c07b8811103a20646f68c8f048e274c36687a1041607e42bd84050932126c03e81c90a0e2d2c3cd82c117b900be00380e906b200ba04bc4e700c606e45ba84e8805f001c0748077009e254c28b84e30bd60584408881b13a61f5c04b809f12a617ac0b0881b0fae28cc2718517102e1ec46de88190f421f8c408898d10be247401c831103762f7c01784e3019e323c6d685791285033e2bd85771bd901de00380e9003a01dc45088a30d3e02fe345866d02ca1a3a03bc00701d20d6403b40b580c606e405f4077800e03a400e8307009e247442f895312d2138c49883ff0b6a04540f7812901ee0c4405a850b0a2a02ec067888b00ee07b412081110742185406b4111809e16d400e824105be0e842f080d78eda132a067c489167a317c4f68d290a82018c05fc137089210da05dc0f71056208c4e1897f0fc2138459440b5809e03dc24485b507fe138c00e8a9d18d21eb43db87b30f62018c4c689d30d6e1e3c3d087d302be10b46db8214813f0d4c0944083815209ec1b640778116291c1e3807b11661a2c1f0833a80bb02fc498405980b224c2015ca3f148a02d200ec01d009e01742db80bb000e03a40158226803b001c07480bb06aa001c07480bb003a0a9402e82f1009e07fc094807703d2020c04f8b4f031a1c9423789750186044456e4083810601de02e80771bc2007402e809f01ad01de00e805d12662124484892900ee035a00ec00701d202ec113804f00ba16dc17881ff0bde374400e808389560c4402e804f0b6e02ec2f7893300420e4411b401d80ba013c2db81ff0bde020c2448a090536255400e87f88107017402785b7035624a202ec05d000e03a41aa80ba80bb08d4067808300ba0662069c007031e03a202ec00701d202ec152805c810702ec00380e9031e02ec00380e9019e12ac09480bf004204741ac888f1062020a067c1290176001c0748143031e013c00380e901760824067831101ae0e5c19a83590e8e034c44c40d78176001c07482a5031a1a3c2cf868b0cd6035c18e4143800e03a405d80bf0285066600380e90176063e1ac88a28287001c07480bb02520d640d58898823b02ec00380e9019f0d6444940bf86b202fa05dc04f0bde0afc08e814303fe0bc40c78129019e07444988067075e02ea0c7c219023905ae1828243051a169c170414384660476067800701d225a408e80c5054e1a3a08ec04f057e04740ff85ef05e2074200ec02100390476067896909560afc00380e9009e17bc3148129023a08240108311066a1d1c4c2816b0b0d035e56080d6823b24c4067896909560afc42f891d02520084041c04f09120c4410485ef09ce0cd400e87410e921d1c3e987f9104a263438089850106094c0f285870b02114c2018561047e1aba067c953019e0bc4027893103fe17bc34d40cf800e03a40f789531262013c094820903aa1fa44e181bc812b001c11380e880ef03ec02785ef03fe0e5c17882c70e760a8c03b829d05de06643ae85b716320c4458f82370e821d1c11e823b131a26142f480cf04fe1cc439a89ff0d6602541678367023a050c0d3818f0ddd0b1e4bd82fc8467001c07486290469035e23680d683e3001c1aa80e8835703dc271804f041217bc51782330e821d243a383e9131a274c38086c9130a1e8402382c682bb138c5e1840b06222b7458f87410e921d1c11e823b131a1c04364898503e206ac0ae42c797be072434c830d08a50a7e1ac88988533108c4d78783194600520a3c29f0a0e1c240a386ec84ab254c26f8d550985033e067804e847f177408c823f08961a7211ac04f087204a20b7c16f06d908be08387ea840317ac3fa87ff0fee))) (q (q (ReplayFast.packedGroup 6 0x10c17f82af0762116c24540138052122427383bb003a013c4c6875913a60ee451f8535148a27b462f8e7b0f3608e408c852d0c26004c3f7813918c6075c26d802b09aa03cc05a406991260d64498405984be19dc1e5898d13a628fc62f82390c26004c02c8d0080bb013c2da805c80c300a4013801d00ae012c1b08677079600c454a868f0d1a228432586410cda291c1838089011609a415b8211014609bc0888059057e124c12a84c702f612241fc813901ba318c26e875d08423712025c3cb111609cc337809d11660cfc13b8111067605441ed832f02f5011651f81d90d05010e014801d0a9a094c31b81b905fe012c424402d83f21ad437a4027804e047400e8069004e035c094804f0bd600b402180b70d96204440e898d0eb2274c4e180470199010e00e8043037e07140d080a904f60db40b68cf8808701140838101003a13ac17582d501d60fc4011828502960dbc15b402d809e17ac00e80d7025200a442f88a10086222c1dd86d30d96143440881870059010e00e84110222010c0df81c500a20f5c054855702d609ec03d836d0112053410f86248087007403e402780d2009c4b480310e3200740008009005203840f1402780d2009c094801d0212000442f80290062013c2f585b700de010c44583bb014e09541fc893100ce12a424484370e1e143428d87890f260bec4e982970ff5010e0df81c5015200740848061064601446d1804280df007418f402780d2009c03b4051837e07141b781a1015209ec0b782b6804f00a402785eb0b6e08041248203062202b4013850d0a3601446e68adc80a31d04037898d008d011600e817700aa053404382d50c4a01442634027809e16dc2f58203004e3604392804480ef0cb46ee4069806200a400e804f109e25544a9802f000200242f582030b6e0c4410080ad0492009c286851b00de02f42c78add166e1d3c392882300d2103c097823b02462642037c029009e1d043a389d3130a114c5f08286804f0c44056804f0b6e080c2f5809f0cf6360407280f3102e1d3c39287e3081e04bc611802680cb16dc12c40578cee00c400e8953040a200a01ec04f0b6e00a417d824900ca1ffc3968af4806300a4255803100ee013c2db801d00ae0004004820309c603dc5e183e9080a00f4037831306721d043a48747131a274c38086c9130a011c5228b3d04b62f7c5f0833280df001c074869f003a09ca01ec04f0052138c255803100ee16dc00e8057000200245e1840b080a0fa407b820310c60c440ae8add05d20bec01e405780ae013c01484ab006201dc5d8893080af0074255800701d200c44b4802900ee015c094806f1a4e0f84203406f8cde02341f0868a80af00a4255803100ee013c2db84e310be24741018039062205745e18add05d20bec202840b007b1d043a48747131a1c044c2840f17c2060c0cd4031805200740278031007a00040528008807b00a433b8ddb02c200a440e881109c6206c3eb80310a2e064402788170f6236f440c87a10fc6263442f891d0cee376c2db84d1030209246118451025a0b6a018c4ab005e00a600e8031000e03a40148953054a00f44018954807b00a40188953000e03a414f80310052254c00e80010012001c07482a5009e09340b482a911160e6c01e40298062001c03780e9054a0074014800100ae00f60c6808f07aa068404280b1032e01541b4803d0565023e0c6808f02fd015e018800701d201bc1ac805711160074000800902d2013a04fc04f0bd619ec40e881713861f8c17c8338811f023c1b7406f803a00c400380e9005201bc04f8129062203dc1b080570cee376c42f891d009e24c415f83ff09ca02ec06f81670a2214840de80fd017e1eb43ef8b28817f013c0fc80bf0abe31bc09287e30ff2026205fc507028e0d8c376409f831a0232037c0570cee376c445806f025203dc0db406f9116015c42f891d013e24c418c80ad009e139406f851100de1d3c3c583b901d901be27283ff0b6e01ba04fc0070c5203a2046c0b300fb01540bb8089010e05340a8807b01a21faa037c97f0fc201bc27c4057803a001c07480cf009e015c152835900fa34ac49982a50d1e1a2c33681f680fb02fc4514057803a001c03e80e8805300a400e804f00ae023400081710011023601480fb01e2148c027867b102e1ec43f184b91261015e014801d00ae000416c800880af001c07488a101b6027a014c01d000e03a40678057011a0934014809d1bd2013a014c029019d023600380e9011a0d6404e88a2811b001c074811512d1015e027888b011a015c08681710251043644580570712013c00e8001021a0624498410d80ae03ee2f5804e80af222c046804f000e03a400e80cf0406062c1c083130e821d1c3ac8b71130a03ec00682370b0210142af805681f7007400380e9019e0c4c5b88759003a001c0748143019f04a4000807c811b013c0678523021a04a407d89a106fa1d042f385f70eb2023402b410d800e07bc07440cf800e03a4067810d0239050e02785ed0bc2015e1898381003a0eec1b280d5058a015a086c01d000e03a41c08c2b0e8e2614189804f0e822dc43ac898d021a177c1b280d514e60b140eb82510d061c6c105840b13fe16142af827c823b047445140cf83de04a205cc1af177a13442a183328133013c0fc82130d5e141c28c86150f36) (ReplayFast.packedGroup 6 0x162406d8bcd012200b40278a670095001e0098007016200142558085025200844988017001a023400f81ed014e0cf43a0825f0b1200cc195888a801b04a400288a1001a07ec1788af103a1007e003801709ce1224255802110be0014042824d011a01e4045804907f2012c25080850b161624226888b077600cc2e587410f12108419e842f004a07d4031801f01aa1ab4138882b0eae1a0a00fc75d0eb61d4441183b90055007625083af0561000e0038002802704cc4b4801d004e004c0f683110125004e00e80270026014c4bd8817003d004e013801d062224c442f8399010a12ac2f98281012619f445081f5040e204440e881b011a012404589c30fae00d417b802f069e17242ea801305061f741f8804d0136222c0a6832b00e90136273848902b2127200ec969004e0cb400e80d306b900760138085009a0e6c029874112f6205c319867d0136177c44580bf01ba1fac195801c809b009c196804d06ba0044046830700de016a026c027065a0d74042808d009201343f54095810e015202dc08d0506275420d404d820202bc046806f00b60c1c0428049029e05dc0df81c5009a02a4121826c804f02540134001841a0002071c17d0001037e1a8800081bb047c000401380260e2a06dc10f0001035e116800081a7052400040d1877e0002067c2e70001031e1158000818706a400040c1884e0002039c073000102fe21d8000817b0de400040bb83e6000205bc62d000102d613a8000816309e400040af876a0002056c5370001029e70d8000814b115c00040a188860002002c0050001027e2ac8000813b0974000409988ba0002047c5ad000102362be800081170c54000408588ce0002040c5cf000101fe2de800080fb1694000407987a6000203bc0a1000101c6135800080df05d40004069815e0002032c12b0001018627f800080bf38c4000405d96da000202dcdf9000101661e0800080af2aec000404f9afe0002025ccdb00010126532800080870d2400040358b320002018c30b000100be2098000805b106400040298b360002013c969026603e40948001004e217c0068467095600a449880670d4e02440e7821b064a00b41ce85f305e235541d7802f11160eec01a821d17aa1ffc40e87230c2a069c292856304c604f40e68220805f0244192801c805b000404883250436073c081810b08ce083c016888b06320e241dd8035015a2074415825f0a4a27b43cd83af0a5a050426b875d022e0b0a016c001050a047c04083ab048a19cc0a981cb073e0dd41b783d90a060acc0618474805306cc28f802901c201c449840299262019c014800109ce0ab4233805b07821fac445848908320e2413a8812805324c417885f3001a0744273848903da1c3c0d18344804f04243538013004e003425585f305e200a412b888b07762f5430a893103a2019c24484e703fa0674387850d0a3607aa014c02705e204240068323068a07b40e8402780020424156805b077e36c43f5401f8be60e7433e401d8002119c1d78144802715cc000c01d0266009c018801f002600744a98001001200a4017804f109e031c494401f803e04a4009804f0622010c016804b00ae371c02c818b11161d043a389c3070208a44c68759130a012403c4059800e027202bc013005203bc0f1404b803e04a442f802d002600a402780c7126100b600f8129005a222c02583bb00260e0418880ef066e1d0427586a8809700a4099801f025200c4009802d11160eec1c08311036603bc4c18d5504be1d043a48a27131a1d644e9870100d2137c51f82c901aa34d40eb8162805b007c0948043005a034c099801d0d3e19bc1ac81a4805b004c00f812901de00a40d98133008625a442f804f00d20afc2738489005a1be43a087cf0fea04c409b85431a6a28bc4b78ad90232018c0fc8d290a0e1784317402d80520074244801301de06cc42f8007131a00b456780c10fb61f5403186b70f42057c2ef88b2805b274c4c680290912139c00980ef03660c44027851d0a1e22cc2ef802d0df61bfc38189750f421f4c1258a2f0c5e197c04c86910232202a016c98d00521224273801301de06cc188804f000e00c400e8131026e150c69a811900c60fb40af87ff138600b4517404381b6004a00fc01d0002010c4b48029026600740008629002606cc24f858b1262139c033801f0df21e243e78a97026a2e742108120803f127c2c5801f1116007400081330c5209342e380330c9219442b786230521007e1918611003d010e00e800110be00a4009851f009e12a4498403d80be10ca009c133003a004c013c91d004e1a7c54a8d0105e60a4c03f82f500360f9a013c01d00020024188804f07de0fa44908b710fbe0e3448440138052009c009801d00ae012c02783bb063202b4021812900ba177c17a834d00c226343ac89d300b2011c1dc8a3f0a6a39ec3cd803d047604640ad40618b6e1d043ef8add00ca23bc070864b07f2049a02ec02904be0eec1268a950d1a19242e38931008b172c01984e700ce038a021c057003a00040848407014e0f841334013802620c41ac885e80270074013805700960eec01480d700ba01841a682f50bbe04a4189804f0cee0f2c12f80690912004c3a087890f9e1f7c3fa824b04a6010c41587570089010e01484890c5e185431b825309ce00c400e8b3d1cf6)) (q (ReplayFast.packedGroup 6 0x44003800100060d6404c8421001203dc00688631242228c49985bb173a025c3c4879309a21b34073400d800e000c00480f70446222c00680d700ee35ec03f400d800e01f40068025006202241d98051029a008a008c001000e000c1ac80990842002403e8085121a25544948899173a1e243c9898d0eb2274c35b89c3002e163c00880d700fe004c0324011800224a40038b9d0f261cb403385bb121a01f4040802503da1fc4130853f01960dda005c00b000d003e0038003001200044aa831105020a7a006c00700fa0214006832b06520fc41f98010801b001c32c8085001a003c198801a801b001c03e8085001a19c433980bd033e0fc4008c0e30b7d00360038659067e1362003c011000e007c0c94007803a2284003800112a625a404280211262003401580c70186009c014852307f20052015c96911160eec18c82570be600ac51b84fd0969009e0038193002200340008021010a031c061809f00520aec1728d89031a00cc1ef81d2801b24c4010801d1142001c000895312d2064c48e885f002213cc015802d001a177c013402d8002254c00e88a1004224c4279802b09ca019c4458007032600440c6800d005a00cc0708b85022e004401981ad064a041401780850b160f34252850509ba008c2d182ab01bd00ce0688055010e2f32016c0c700020214030805d06820252015c5bb12d2222c1dd8319123a217c12b85f305e2152c56b84b5195a2044242848d06c618544e98c4c801b031c0064021803a228400389690002254c48e885f0022021449884e50042148c078801507f202d4013867b149606d200ac5bb01e2139403384bb0f5a1edc3d984d10d9a1e3c00a81af1bc9008600e88a11262019c0198193000e0c8c4b4800112a6247442f8011010a063401585bb0be60bc4016834501c203fc0d68105039e01b401b8035004201ec310846500ae008c09c814b015202ac06483df08ea11bc29684cd011e08e413187230e4a1cac4e989950e02061434980151c7d00860e785bb09ca019c2d5828f072a08e41d380ab04c62f5469b872b0c32046c0968791135e008201ac5bb031a139403383230002021404f8029006a0fe422384630e1e008c246814b0c4202a406483df08ea11bc266808f0472098c391872b09a21c043c88299086500de145824501bd00b6016805e806b000404283451ae200a2019c193000e007445089690002254c48e885f0022021422284f3006624c401385f3016a031c6b88af6804f16ec27280f10a4619ec0ca8d8110220fec37d87f71046134401380b8806719cc227844506460004008818d00560544011817703be00dc03580a4803b001c1a98192800f0d740038969025200044a9801d0be60e640bc401d818601ca003c969011a04a40c9800711160e0c094800112a60214294801d0e81001e2278445011a00044b48085000e0d3c0344007825200044a9800705b2004a00fc0c5003d00be19380ff01a100b607f813a804f10f42f186150f36069c20683c301e900960008085004d0086200803c803b162c0194011804200044a9819300220d4c00e88a105e224c426784890b762dec012888b005a177c0258637094a08743fa402d800a1a32012c193000a22cc0258151044a1a2a008c0250022079c4458931025200044a98085007214a43a087490b16263438087910066044c04688a0802324c40128001025200840c9895310be00b400888a103f61792016c3970381004600280010d1a012c0aa801102a2029c2268079007e00ec0bd4025816200860c98025004225a4450802d0002254c28b8931038617cc4ec402d8002254c48e80851262133c0168b7b0056222a016c4890b76019c2718517005a058405a83f9086e322c3c48497043900b628b8811102e206c4c687b10fae14d451f82a114660732015c0b300b1009e05d805c804b0d74010c35312d204a400089530aea04a44b4800112a6145c03985df0cf6205c3d8803909c636b41fc80ae803f0014345401d819e00143448001018e027c1ef80a0802f011c06688e6800f00040698307000e0302009c151067607140df81a1010500460ed815106e1003600080850052113c222803b00d60aec15c801106060a52003c03b057500060998007000201f434f82b4800f000403e81f10012001c00685df002e0e6433e8811003a0ad4009888a803b196403e80850065005e0f8800306b2177c03e8659049e002445181fb05e224cc2dd8dd0802701f40f880030012021400983d9051e2ccc187832b012611040f6802d0069004e1a7802f05d50036003800103e2196403e808500fe02dc020800b046207740f082b5013a199424f858900e2176c33a86210a02281c0518d1109ad002e1ac8002800f000403e865900060214003803100860d64005800d00e219cc03b819f05b9002e44581f10012000c1ac800700fa19641278085001624cc45183bb0089002e004888b0bbe002a006c00d06b2196403e8085070e16fc1f98331033d003601680d700ed002e32c807d010a1b2c0198810800f01f432c81f10006093c004808500fe02fc03980b703da02ec16e82d10c02108415a8665001a1624038888b000e002c0e3400d81b23332003c933114608741bd4001923a004c0028193000204fc00e804a8003004c0028085000e00340008588801b0014042858b093e) (q (ReplayFast.packedGroup 2 0xc00383550002001c005807d06b202642108019001a002449988a3173a112455c4009800e01f400c800907362e3c004400d801600044aa89291132147c0d986448017002c0998355000d002e003800300160a94056400b8002001c004800d001e0044499800b0132228c21085488023001c2ba8008801b) (ReplayFast.packedGroup 0 0x1c0018001000e001425e4001800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2376024 : (runProg 6 (evenMask 217) (s2376024,get4 s2376024 0) p2376024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h27 h43 h51 h56 h58 h60 h61 h63 h64 h92 h94 h100 h107 h110 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2376024 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R u1 Z6 1),(R u1 Z6 1)⟩,Z878,Z1727,Z2796⟩,⟨⟨(R Z269 u5 5),(R Z3975 u51 51),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1050,Z2011,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z473,Z4073,Z473,Z473⟩,Z1209,(R u101 Z2316 101),Z3437⟩,⟨(R u7 Z710 7),Z1506,(R Z2563 u58 58),Z3635⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,Z903,Z1765,(R (R Z2856 u120 120) u127 127)⟩,⟨⟨(R u71 Z328 71),(R Z3996 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1101,(R u121 Z2096 121),Z3306⟩,⟨⟨(R u12 Z547 12),Z4099,(R u12 Z547 12),(R u12 Z547 12)⟩,(R u57 Z1254 57),Z2346,Z3505⟩,⟨(R u71 Z749 71),Z1524,Z2626,Z3674⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3909,(R u65 Z71 65),(R u65 Z71 65)⟩,Z947,(R u101 Z1889 101),(R u121 Z2935 121)⟩,⟨⟨(R u71 Z363 71),Z4018,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1137 7),(R (R Z2164 u110 110) u122 122),Z3332⟩,⟨⟨Z609,(R Z4122 u51 51),Z609,Z609⟩,(R u92 Z1317 92),Z2439,Z3563⟩,⟨Z788,(R u63 (R u27 Z1571 27) 63),Z2677,Z3749⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z3934 u60 60),(R u12 Z158 12),(R u12 Z158 12)⟩,(R Z994 u28 28),Z1931,Z3095⟩,⟨⟨Z440,(R Z4053 u100 100),Z440,Z440⟩,Z1177,Z2234,Z3385⟩,⟨⟨Z668,(R Z4155 u60 60),Z668,Z668⟩,Z1447,(R u57 Z2497 57),Z3595⟩,⟨(R u65 Z845 65),(R u92 Z1651 92),(R u56 Z2754 56),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,Z882,Z1731,(R Z2800 u120 120)⟩,⟨⟨Z293,Z3981,Z293,Z293⟩,Z1058,(R u56 Z2028 56),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z485,(R Z4079 u100 100),Z485,Z485⟩,Z1220,(R Z2325 u110 110),Z3446⟩,⟨(R u7 Z720 7),Z1510,Z2574,Z3652⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R u1 Z41 1),(R u1 Z41 1)⟩,Z907,Z1830,(R u56 Z2866 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4002,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1109,(R u121 Z2109 121),(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u12 Z553 12),(R Z4105 u100 100),(R u12 Z553 12),(R u12 Z553 12)⟩,(R u121 Z1279 121),Z2353,Z3512⟩,⟨(R u12 Z764 12),(R u27 Z1554 27),Z2642,Z3703⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3915 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z967 u91 91),(R u101 Z1895 101),(R u121 Z2939 121)⟩,⟨⟨Z386,(R Z4022 u100 100),Z386,Z386⟩,(R u7 Z1145 7),(R (R Z2169 u110 110) u122 122),Z3337⟩,⟨⟨(R Z624 u5 5),Z4128,(R Z624 u5 5),(R Z624 u5 5)⟩,(R u27 Z1358 27),(R Z2458 u64 64),Z3569⟩,⟨Z800,(R (R Z1604 u91 91) u127 127),Z2700,Z3755⟩⟩,⟨⟨⟨Z164,Z3961,Z164,Z164⟩,(R u92 Z1011 92),(R u101 Z1937 101),(R Z3099 u122 122)⟩,⟨⟨Z446,Z4058,Z446,Z446⟩,(R u56 Z1189 56),(R u107 Z2250 107),Z3392⟩,⟨⟨Z675,(R Z4165 u60 60),Z675,Z675⟩,Z1487,(R u121 Z2519 121),Z3602⟩,⟨(R u65 Z856 65),(R u37 (R u1 Z1666 1) 37),Z2760,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R u65 Z22 65),(R u65 Z22 65)⟩,Z891,Z1737,(R Z2805 u120 120)⟩,⟨⟨(R u7 Z305 7),Z3986,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1072 u69 69),Z2033,(R u63 Z3231 63)⟩,⟨⟨(R Z489 u76 76),Z4089,(R Z489 u76 76),(R Z489 u76 76)⟩,(R u57 (R u27 Z1239 27) 57),Z2335,Z3463⟩,⟨Z728,Z1514,Z2586,Z3658⟩⟩,⟨⟨⟨Z61,Z3899,Z61,Z61⟩,Z911,Z1841,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u7 Z339 7),Z4006,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1121,Z2135,Z3321⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z4111 u60 60) u100 100),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,Z1305,(R u63 Z2392 63),Z3521⟩,⟨(R u12 Z770 12),(R u27 Z1559 27),Z2646,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3922,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z973,(R u101 (R Z1904 u69 69) 101),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z398 1),Z4027,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1163 71),(R u107 Z2211 107),Z3351⟩,⟨⟨Z635,(R Z4135 u51 51),Z635,Z635⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R Z2482 u110 110),Z3575⟩,⟨(R u1 Z814 1),(R (R Z1631 u28 28) u64 64),(R u37 Z2716 37),Z3759⟩⟩,⟨⟨⟨Z259,Z3966,Z259,Z259⟩,Z1025,(R u37 (R u7 Z1962 7) 37),(R u121 Z3149 121)⟩,⟨⟨(R u12 Z453 12),Z4063,(R u12 Z453 12),(R u12 Z453 12)⟩,(R u56 Z1195 56),(R (R Z2275 u76 76) u100 100),Z3401⟩,⟨Z683,(R Z1496 u94 94),(R u121 Z2532 121),Z3614⟩,⟨Z866,(R u101 (R u65 Z1692 65) 101),(R u56 Z2767 56),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,Z897,Z1758,(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨(R u71 Z320 71),Z3990,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1087,(R u57 Z2070 57),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u27 (R u12 Z496 12) 27),(R Z4093 u51 51),(R u27 (R u12 Z496 12) 27),(R u27 (R u12 Z496 12) 27)⟩,(R u57 (R u27 Z1248 27) 57),Z2342,Z3495⟩,⟨(R u71 Z740 71),Z1518,(R Z2591 u122 122),Z3665⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3903,(R u65 Z67 65),(R u65 Z67 65)⟩,Z917,(R u37 Z1875 37),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z344 7),Z4011,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1127 u94 94),(R Z2142 u58 58),Z3325⟩,⟨⟨Z599,Z4118,Z599,Z599⟩,(R (R Z1312 u28 28) u58 58),(R u107 Z2415 107),Z3528⟩,⟨(R u12 Z776 12),(R u27 Z1565 27),Z2663,Z3739⟩⟩,⟨⟨⟨Z153,Z3928,Z153,Z153⟩,Z982,(R u37 Z1908 37),(R u121 (R u107 Z3028 107) 121)⟩,⟨⟨(R u65 Z421 65),Z4032,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1171 71),(R u107 Z2220 107),Z3375⟩,⟨⟨(R Z651 u69 69),(R Z4148 u51 51),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u92 Z1438 92),Z2486,Z3589⟩,⟨(R u1 Z827 1),(R u92 Z1639 92),(R u101 Z2736 101),Z3763⟩⟩,⟨⟨⟨Z265,Z3970,Z265,Z265⟩,Z1041,(R u101 (R u71 Z1988 71) 101),Z3178⟩,⟨⟨Z457,Z4068,Z457,Z457⟩,(R u56 Z1200 56),(R u37 Z2285 37),Z3432⟩,⟨(R (R Z702 u94 94) u110 110),Z1502,Z2554,Z3618⟩,⟨Z873,Z1712,Z2771,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3835,(R u1 Z7 1),(R u1 Z7 1)⟩,Z879,Z1728,Z2797⟩,⟨⟨(R Z272 u5 5),(R Z3977 u60 60),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1051,Z2022,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z476,(R Z4074 u51 51),Z476,Z476⟩,Z1210,(R u101 Z2317 101),Z3439⟩,⟨(R u7 Z713 7),Z1507,(R Z2565 u58 58),Z3644⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,Z904,(R (R Z1791 u43 43) u51 51),(R u56 Z2860 56)⟩,⟨⟨(R u71 Z330 71),Z3997,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1102,(R u121 Z2100 121),Z3309⟩,⟨⟨(R u12 Z548 12),Z4100,(R u12 Z548 12),(R u12 Z548 12)⟩,(R u121 Z1268 121),Z2348,Z3508⟩,⟨(R u71 Z751 71),Z1525,Z2630,Z3675⟩⟩,⟨⟨⟨Z87,Z3910,Z87,Z87⟩,Z950,(R u101 Z1890 101),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z364 71),Z4019,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1139 7),(R (R Z2166 u110 110) u122 122),Z3333⟩,⟨⟨Z612,(R Z4123 u51 51),Z612,Z612⟩,(R u92 Z1328 92),Z2444,Z3564⟩,⟨Z794,(R u63 (R u27 Z1572 27) 63),Z2682,Z3752⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3935,(R u12 Z159 12),(R u12 Z159 12)⟩,(R Z995 u28 28),(R u101 Z1932 101),(R u92 Z3096 92)⟩,⟨⟨(R u12 Z441 12),Z4054,(R u12 Z441 12),(R u12 Z441 12)⟩,Z1182,(R u12 Z2236 12),Z3386⟩,⟨⟨Z671,Z4156,Z671,Z671⟩,(R Z1469 u61 61),(R u57 Z2506 57),Z3596⟩,⟨(R u65 Z847 65),Z1652,(R u56 Z2755 56),Z3778⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3861,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z884,Z1732,(R Z2801 u120 120)⟩,⟨⟨(R Z296 u69 69),Z3983,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1060,Z2029,(R (R (R Z3207 u94 94) u110 110) u122 122)⟩,⟨⟨Z486,(R Z4080 u100 100),Z486,Z486⟩,Z1222,Z2330,Z3449⟩,⟨(R u7 Z722 7),Z1511,Z2577,Z3653⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R u1 Z42 1),(R u1 Z42 1)⟩,Z908,Z1831,(R u56 Z2869 56)⟩,⟨⟨Z334,Z4003,Z334,Z334⟩,Z1112,Z2117,Z3317⟩,⟨⟨(R u12 Z557 12),(R Z4107 u100 100),(R u12 Z557 12),(R u12 Z557 12)⟩,(R u121 Z1280 121),Z2354,Z3514⟩,⟨(R u12 Z765 12),Z1556,Z2643,Z3706⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3916 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z968 u91 91),(R u101 Z1898 101),(R u121 Z2940 121)⟩,⟨⟨Z387,Z4023,Z387,Z387⟩,(R u7 Z1148 7),(R u107 Z2198 107),Z3338⟩,⟨⟨Z628,Z4129,Z628,Z628⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z2460 u64 64),Z3570⟩,⟨Z804,Z1606,(R u37 Z2703 37),Z3756⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3962,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u92 Z1014 92),(R u101 Z1938 101),(R u121 Z3136 121)⟩,⟨⟨Z450,Z4059,Z450,Z450⟩,(R u56 Z1191 56),(R u107 Z2252 107),Z3393⟩,⟨Z678,Z1489,(R u121 Z2523 121),Z3603⟩,⟨Z859,(R u37 (R u1 Z1672 1) 37),(R u56 Z2764 56),Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R u65 Z23 65),(R u65 Z23 65)⟩,Z892,Z1755,Z2806⟩,⟨⟨(R u7 Z306 7),(R Z3987 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1073 u69 69),Z2052,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z490 u76 76),Z4090,(R Z490 u76 76),(R Z490 u76 76)⟩,(R u57 Z1242 57),Z2339,Z3467⟩,⟨(R u71 Z733 71),Z1515,(R Z2588 u122 122),Z3660⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3900,(R u65 Z63 65),(R u65 Z63 65)⟩,Z913,Z1842,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u7 Z340 7),Z4007,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1123 u94 94),(R Z2138 u58 58),Z3322⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4112 u100 100),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,(R Z1309 u28 28),(R u63 Z2398 63),Z3522⟩,⟨(R u12 Z771 12),(R u63 (R u27 Z1560 27) 63),Z2647,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3925,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z974,Z1905,(R u121 Z2944 121)⟩,⟨⟨Z410,Z4028,Z410,Z410⟩,(R u71 Z1165 71),(R u107 Z2217 107),Z3352⟩,⟨⟨Z641,(R Z4137 u60 60),Z641,Z641⟩,(R u92 Z1431 92),(R Z2483 u110 110),Z3577⟩,⟨(R u1 Z817 1),(R (R Z1632 u28 28) u64 64),(R Z2722 u61 61),Z3760⟩⟩,⟨⟨⟨Z261,Z3967,Z261,Z261⟩,Z1028,(R u37 (R u7 Z1971 7) 37),(R u121 Z3150 121)⟩,⟨⟨(R u12 Z454 12),Z4065,(R u12 Z454 12),(R u12 Z454 12)⟩,(R u56 Z1197 56),Z2276,Z3403⟩,⟨Z689,(R Z1497 u94 94),Z2541,Z3615⟩,⟨Z868,(R u101 (R u65 Z1698 65) 101),(R u56 Z2768 56),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,Z899,(R Z1760 u100 100),(R u63 Z2821 63)⟩,⟨⟨(R u71 Z321 71),Z3992,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1095,(R u57 Z2074 57),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨(R u27 (R u12 Z499 12) 27),(R Z4094 u51 51),(R u27 (R u12 Z499 12) 27),(R u27 (R u12 Z499 12) 27)⟩,(R u57 (R u27 Z1250 27) 57),Z2343,Z3500⟩,⟨(R u71 Z742 71),Z1519,(R Z2592 u122 122),Z3666⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3904,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u27 Z919 27),(R u37 Z1882 37),(R u57 Z2927 57)⟩,⟨⟨Z360,(R Z4012 u51 51),Z360,Z360⟩,(R Z1128 u94 94),(R Z2143 u58 58),Z3327⟩,⟨⟨Z602,Z4119,Z602,Z602⟩,(R Z1313 u58 58),(R u107 Z2421 107),Z3530⟩,⟨(R u12 Z777 12),(R u63 (R u27 Z1566 27) 63),(R u56 Z2666 56),Z3742⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z3929 u51 51),(R u12 Z155 12),(R u12 Z155 12)⟩,Z986,(R u37 Z1910 37),(R u121 (R u107 Z3039 107) 121)⟩,⟨⟨(R u65 Z422 65),Z4050,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1172 71),(R u107 Z2221 107),Z3376⟩,⟨⟨Z652,(R Z4150 u60 60),Z652,Z652⟩,(R u92 (R (R Z1441 u76 76) u91 91) 92),(R Z2487 u110 110),Z3591⟩,⟨(R u1 Z830 1),Z1642,(R u101 Z2740 101),Z3764⟩⟩,⟨⟨⟨Z266,Z3971,Z266,Z266⟩,(R Z1044 u5 5),(R u101 (R u71 Z1997 71) 101),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z459,Z4069,Z459,Z459⟩,(R u56 Z1201 56),(R u37 Z2287 37),Z3433⟩,⟨(R (R Z703 u94 94) u110 110),Z1503,Z2557,Z3619⟩,⟨Z875,Z1723,Z2784,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R u1 Z15 1),(R u1 Z15 1)⟩,Z880,Z1729,Z2798⟩,⟨⟨Z287,Z3978,Z287,Z287⟩,Z1054,(R u56 Z2023 56),Z3186⟩,⟨⟨Z483,(R Z4076 u60 60),Z483,Z483⟩,Z1213,(R u101 Z2320 101),Z3443⟩,⟨(R u7 Z714 7),Z1508,(R Z2566 u58 58),Z3645⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,Z905,(R Z1814 u100 100),(R u56 Z2862 56)⟩,⟨⟨(R u71 Z331 71),Z3999,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1103,(R u121 (R u107 Z2102 107) 121),(R (R Z3311 u120 120) u127 127)⟩,⟨⟨(R u12 Z550 12),(R Z4103 u100 100),(R u12 Z550 12),(R u12 Z550 12)⟩,(R u121 Z1270 121),Z2349,Z3509⟩,⟨Z758,Z1526,Z2636,Z3679⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3913,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z956,(R u101 Z1891 101),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z367 71),Z4020,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1141 7),(R Z2167 u122 122),Z3334⟩,⟨⟨(R Z621 u5 5),(R Z4126 u60 60),(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1339 u94 94) u122 122),Z2450,Z3566⟩,⟨Z798,Z1581,Z2688,Z3753⟩⟩,⟨⟨⟨Z160,Z3936,Z160,Z160⟩,(R Z996 u28 28),(R u101 Z1934 101),(R u92 Z3097 92)⟩,⟨⟨(R u12 Z443 12),Z4055,(R u12 Z443 12),(R u12 Z443 12)⟩,Z1183,(R u12 Z2238 12),Z3388⟩,⟨⟨Z672,(R (R Z4159 u51 51) u60 60),Z672,Z672⟩,(R Z1470 u61 61),(R Z2511 u51 51),Z3599⟩,⟨(R u65 Z849 65),(R Z1656 u94 94),(R u56 Z2757 56),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,Z885,Z1734,(R Z2802 u120 120)⟩,⟨⟨(R u7 Z303 7),Z3984,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1064,(R u56 Z2030 56),(R (R (R Z3209 u94 94) u110 110) u122 122)⟩,⟨⟨(R Z487 u76 76),Z4085,(R Z487 u76 76),(R Z487 u76 76)⟩,(R Z1233 u120 120),Z2332,Z3452⟩,⟨(R u7 Z723 7),Z1512,Z2579,Z3654⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3897,(R u1 Z43 1),(R u1 Z43 1)⟩,Z909,Z1839,(R u56 Z2875 56)⟩,⟨⟨(R u7 Z335 7),Z4004,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1115,Z2124,Z3318⟩,⟨⟨(R u12 Z564 12),(R Z4108 u100 100),(R u12 Z564 12),(R u12 Z564 12)⟩,Z1288,Z2382,Z3515⟩,⟨Z768,(R u63 Z1557 63),Z2644,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3920,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z970,(R u101 Z1899 101),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z389 1),Z4024,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1158 71),(R u107 Z2201 107),Z3339⟩,⟨⟨Z631,Z4133,Z631,Z631⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z2461 u64 64),Z3572⟩,⟨(R Z809 u76 76),(R (R Z1628 u28 28) u64 64),(R u37 Z2710 37),Z3757⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3964,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1019,(R u101 Z1941 101),(R u121 Z3137 121)⟩,⟨⟨(R u12 Z451 12),(R Z4060 u51 51),(R u12 Z451 12),(R u12 Z451 12)⟩,Z1193,(R u107 Z2255 107),Z3395⟩,⟨Z679,(R Z1494 u94 94),(R u121 Z2525 121),Z3604⟩,⟨Z864,(R u37 (R u1 Z1677 1) 37),(R u56 Z2765 56),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,Z894,Z1756,(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3988,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1075 u69 69),(R (R Z2060 u100 100) u120 120),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z492 u76 76),Z4091,(R Z492 u76 76),(R Z492 u76 76)⟩,(R u57 Z1244 57),Z2340,Z3469⟩,⟨(R u71 Z736 71),Z1516,(R Z2589 u122 122),Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3901,(R u65 Z65 65),(R u65 Z65 65)⟩,Z914,Z1843,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u7 Z341 7),Z4008,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1124 u94 94),(R Z2140 u58 58),Z3323⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4114,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,(R (R Z1310 u28 28) u58 58),(R Z2404 u43 43),Z3524⟩,⟨Z774,(R u63 Z1562 63),(R u56 Z2659 56),Z3713⟩⟩,⟨⟨⟨Z141,Z3926,Z141,Z141⟩,Z977,(R u37 Z1906 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z415 65),(R Z4029 u51 51),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1167 71),(R u107 Z2218 107),Z3353⟩,⟨⟨Z644,Z4138,Z644,Z644⟩,(R u92 Z1433 92),(R Z2484 u110 110),Z3578⟩,⟨(R u1 Z821 1),(R u92 Z1637 92),(R u101 Z2729 101),Z3761⟩⟩,⟨⟨⟨Z263,(R Z3968 u100 100),Z263,Z263⟩,Z1032,(R u37 (R u7 Z1973 7) 37),(R Z3155 u127 127)⟩,⟨⟨(R u12 Z455 12),Z4066,(R u12 Z455 12),(R u12 Z455 12)⟩,(R u56 Z1198 56),(R u37 Z2278 37),Z3408⟩,⟨(R Z699 u94 94),(R Z1498 u94 94),Z2551,Z3616⟩,⟨Z869,(R u101 (R u65 Z1703 65) 101),(R u56 Z2769 56),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3879,(R u65 Z33 65),(R u65 Z33 65)⟩,Z901,(R Z1761 u100 100),Z2845⟩,⟨⟨(R u71 Z322 71),Z3993,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1098,(R Z2086 u43 43),Z3302⟩,⟨⟨(R u27 Z505 27),(R Z4097 u60 60),(R u27 Z505 27),(R u27 Z505 27)⟩,(R u57 (R u27 Z1251 27) 57),Z2344,Z3501⟩,⟨(R u71 Z745 71),Z1520,(R Z2593 u122 122),Z3668⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3907,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u27 Z922 27),(R u37 Z1885 37),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z361 71),(R Z4014 u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1129,Z2152,Z3328⟩,⟨⟨Z605,Z4120,Z605,Z605⟩,(R (R Z1314 u28 28) u58 58),(R Z2432 u127 127),Z3531⟩,⟨Z782,(R u63 Z1568 63),(R (R Z2671 u51 51) u60 60),Z3745⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z3930 u51 51),(R u12 Z156 12),(R u12 Z156 12)⟩,(R Z991 u28 28),(R u37 Z1913 37),(R u92 Z3085 92)⟩,⟨⟨(R u65 Z424 65),Z4051,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1174 71),(R u107 Z2222 107),Z3382⟩,⟨⟨Z656,Z4151,Z656,Z656⟩,(R u92 (R (R Z1444 u76 76) u91 91) 92),Z2488,Z3593⟩,⟨(R u65 Z840 65),(R u92 Z1649 92),Z2748,Z3774⟩⟩,⟨⟨⟨Z267,Z3973,Z267,Z267⟩,(R Z1046 u5 5),(R u101 (R u71 Z1999 71) 101),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z460,Z4070,Z460,Z460⟩,(R u56 Z1202 56),(R u37 Z2291 37),Z3434⟩,⟨(R (R Z704 u94 94) u110 110),Z1504,Z2560,Z3620⟩,⟨Z876,Z1724,Z2786,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3840,(R u1 Z16 1),(R u1 Z16 1)⟩,Z881,Z1730,Z2799⟩,⟨⟨Z290,Z3980,Z290,Z290⟩,Z1056,(R u56 Z2025 56),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z484,Z4077,Z484,Z484⟩,Z1219,(R u101 Z2322 101),Z3445⟩,⟨(R u7 Z716 7),Z1509,(R Z2567 u58 58),Z3651⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R u1 Z39 1),(R u1 Z39 1)⟩,Z906,Z1829,(R u56 Z2863 56)⟩,⟨⟨(R u71 Z332 71),Z4001,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1105,(R u121 (R u107 Z2106 107) 121),(R (R Z3314 u120 120) u127 127)⟩,⟨⟨(R u12 Z551 12),(R Z4104 u100 100),(R u12 Z551 12),(R u12 Z551 12)⟩,(R u121 Z1271 121),Z2351,Z3510⟩,⟨(R u12 Z759 12),Z1553,Z2641,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3914,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z964 u91 91),(R u101 Z1892 101),(R u121 Z2938 121)⟩,⟨⟨(R u71 Z368 71),Z4021,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1143 7),(R (R Z2168 u110 110) u122 122),Z3335⟩,⟨⟨(R Z623 u5 5),(R Z4127 u60 60),(R Z623 u5 5),(R Z623 u5 5)⟩,(R u27 Z1355 27),(R Z2456 u64 64),Z3568⟩,⟨Z799,Z1582,(R (R Z2699 u100 100) u120 120),Z3754⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3960,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u92 Z998 92),(R u101 Z1935 101),(R u92 Z3098 92)⟩,⟨⟨(R u12 Z444 12),Z4056,(R u12 Z444 12),(R u12 Z444 12)⟩,Z1187,(R u12 Z2241 12),Z3390⟩,⟨⟨Z673,(R Z4160 u51 51),Z673,Z673⟩,(R Z1473 u61 61),(R u121 Z2516 121),Z3601⟩,⟨(R u65 Z851 65),Z1659,Z2758,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,Z887,Z1735,(R Z2803 u120 120)⟩,⟨⟨(R u7 Z304 7),Z3985,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1067,(R u56 Z2031 56),(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨⟨(R Z488 u76 76),Z4086,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1235,Z2333,Z3454⟩,⟨(R u7 Z725 7),Z1513,Z2580,Z3656⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3898,(R u1 Z45 1),(R u1 Z45 1)⟩,Z910,Z1840,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u7 Z338 7),(R Z4005 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1118,Z2126,Z3319⟩,⟨⟨(R (R u12 Z567 12) u28 28),(R (R Z4109 u51 51) u100 100),(R (R u12 Z567 12) u28 28),(R (R u12 Z567 12) u28 28)⟩,Z1293,(R u63 Z2385 63),Z3519⟩,⟨(R u12 Z769 12),(R u27 Z1558 27),Z2645,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3921,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z971,(R u101 Z1901 101),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z392 1),Z4025,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1161 71),(R u107 Z2207 107),Z3341⟩,⟨⟨Z632,Z4134,Z632,Z632⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2471,Z3574⟩,⟨Z811,(R (R Z1629 u28 28) u64 64),(R u37 Z2712 37),Z3758⟩⟩,⟨⟨⟨Z247,Z3965,Z247,Z247⟩,Z1023,(R Z1957 u110 110),(R u121 Z3138 121)⟩,⟨⟨(R u12 Z452 12),(R Z4062 u60 60),(R u12 Z452 12),(R u12 Z452 12)⟩,Z1194,Z2261,Z3397⟩,⟨Z680,(R Z1495 u94 94),(R u121 Z2529 121),Z3613⟩,⟨Z865,(R u37 (R u1 Z1678 1) 37),(R u56 Z2766 56),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,(R u65 Z26 65),(R u65 Z26 65)⟩,Z895,Z1757,(R u56 Z2810 56)⟩,⟨⟨(R u71 Z319 71),Z3989,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1076,Z2064,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z493,Z4092,Z493,Z493⟩,(R u57 Z1245 57),Z2341,Z3488⟩,⟨(R u71 Z739 71),Z1517,Z2590,Z3663⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3902,(R u65 Z66 65),(R u65 Z66 65)⟩,Z915,Z1844,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u7 Z343 7),Z4010,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1126 u94 94),(R Z2141 u58 58),Z3324⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4115,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,(R (R Z1311 u28 28) u58 58),(R u107 Z2409 107),Z3525⟩,⟨(R u12 Z775 12),(R u27 Z1564 27),(R u56 Z2660 56),Z3715⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3927,(R u12 Z152 12),(R u12 Z152 12)⟩,Z980,(R u37 Z1907 37),(R u121 Z3027 121)⟩,⟨⟨(R u65 Z418 65),(R Z4031 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1169 71),(R u107 Z2219 107),Z3372⟩,⟨⟨(R Z647 u69 69),Z4147,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u92 Z1435 92),(R Z2485 u110 110),Z3579⟩,⟨(R u1 Z823 1),(R u92 Z1638 92),(R u101 Z2734 101),Z3762⟩⟩,⟨⟨⟨Z264,Z3969,Z264,Z264⟩,Z1038,(R u37 (R u7 Z1974 7) 37),Z3158⟩,⟨⟨(R u12 Z456 12),(R Z4067 u100 100),(R u12 Z456 12),(R u12 Z456 12)⟩,Z1199,(R u37 Z2281 37),Z3410⟩,⟨(R (R Z701 u94 94) u110 110),Z1501,Z2553,Z3617⟩,⟨Z871,(R u101 (R u65 Z1704 65) 101),Z2770,Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3880,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z902,(R Z1762 u100 100),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨(R u71 Z327 71),(R Z3994 u51 51),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1100,(R u121 (R u107 Z2093 107) 121),Z3303⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4098 u60 60),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,(R u57 Z1253 57),Z2345,Z3503⟩,⟨(R u71 Z746 71),Z1521,Z2623,Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3908,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z940 u51 51),(R u37 (R Z1888 u5 5) 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z362 71),Z4015,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1135 7),Z2158,Z3331⟩,⟨⟨Z606,Z4121,Z606,Z606⟩,(R u92 Z1316 92),Z2435,Z3545⟩,⟨Z787,(R u63 Z1569 63),Z2675,Z3746⟩⟩,⟨⟨⟨Z157,(R Z3933 u60 60),Z157,Z157⟩,(R Z992 u28 28),(R u37 Z1915 37),(R u92 Z3087 92)⟩,⟨⟨Z436,Z4052,Z436,Z436⟩,(R u71 Z1175 71),Z2223,Z3384⟩,⟨⟨Z664,(R Z4153 u51 51),Z664,Z664⟩,(R u92 (R (R Z1445 u76 76) u91 91) 92),(R u57 Z2493 57),Z3594⟩,⟨(R u65 Z843 65),(R u92 Z1650 92),Z2753,Z3775⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3974,(R Z268 u5 5),(R Z268 u5 5)⟩,(R Z1049 u5 5),(R u101 (R u71 Z2000 71) 101),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z472,Z4072,Z472,Z472⟩,Z1203,(R Z2299 u61 61),Z3436⟩,⟨Z705,Z1505,(R Z2562 u58 58),Z3632⟩,⟨Z877,Z1726,Z2788,Z3832⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2376024 ok2376024)
