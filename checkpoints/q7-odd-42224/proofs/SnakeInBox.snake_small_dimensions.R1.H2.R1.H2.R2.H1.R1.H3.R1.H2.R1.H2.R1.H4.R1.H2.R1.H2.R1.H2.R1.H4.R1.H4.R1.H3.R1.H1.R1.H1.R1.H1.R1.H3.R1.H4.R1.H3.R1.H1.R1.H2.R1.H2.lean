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
private def s2376024 : Store4 := (node (node (node (node (node (lf 286725) (lf 1387141674136010772) (lf 3195139) (lf 286725)) (node (lf 1204243) (lf 125907840311429) (lf 3342663) (lf 1204243)) (node (lf 14966579355) (lf 117112082825364) (lf 15033491552) (lf 14966579355)) (node (lf 127004935774371) (lf 9076843046387410583718) (lf 13087801408) (lf 127004935774371))) (node (node (lf 2483101701) (lf 16711590057) (lf 3162383) (lf 2483101701)) (node (lf 46732801122309) (lf 1695949) (lf 3473749) (lf 46732801122309)) (node (lf 123708011454623) (lf 15101272277) (lf 12483625000) (lf 123708011454623)) (node (lf 102816082649251) (lf 1941613) (lf 15301640259) (lf 102816082649251))) (node (node (lf 1140924421) (lf 4362592303) (lf 3408169) (lf 1140924421)) (node (lf 5972877333) (lf 13758931085) (lf 3539301) (lf 5972877333)) (node (lf 29140078338083) (lf 1008928926708908190) (lf 11543371820) (lf 29140078338083)) (node (lf 3288719399) (lf 7449747505) (lf 15033172047) (lf 3288719399))) (node (node (lf 1187975) (lf 565315) (lf 3506487) (lf 1187975)) (node (lf 88521223397525) (lf 114912791199888) (lf 3506559) (lf 88521223397525)) (node (lf 99517413531813) (lf 1603340847951945764) (lf 123157382692916) (lf 99517413531813)) (node (lf 4362477609) (lf 17249018073) (lf 16644833376) (lf 4362477609)))) (node (node (node (lf 9518817198302440767492) (lf 1387141674136010772) (lf 3326211) (lf 9518817198302440767492)) (node (lf 12013707411) (lf 1026937276495052932) (lf 3490121) (lf 12013707411)) (node (lf 2214846493) (lf 14967005383) (lf 2064391) (lf 2214846493)) (node (lf 26940786663461) (lf 7047258185) (lf 116561118134336) (lf 26940786663461))) (node (node (lf 10000343173) (lf 16644571304) (lf 3326223) (lf 10000343173)) (node (lf 99516339626117) (lf 1925315) (lf 3342685) (lf 99516339626117)) (node (lf 123708011454609) (lf 14967070875) (lf 11274879016) (lf 123708011454609)) (node (lf 1417261) (lf 130307900350637) (lf 2064451) (lf 1417261))) (node (node (lf 2751602697) (lf 106115691405471) (lf 3522857) (lf 2751602697)) (node (lf 1261056275651919880) (lf 778319) (lf 3441009) (lf 1261056275651919880)) (node (lf 55528357437477) (lf 12986944728738332016672) (lf 125355869110316) (lf 55528357437477)) (node (lf 16040452267) (lf 1657385142991847472) (lf 1884367) (lf 16040452267))) (node (node (lf 1695903) (lf 1728707) (lf 3326269) (lf 1695903)) (node (lf 86321998758028) (lf 1794259) (lf 12080021511) (lf 86321998758028)) (node (lf 125906229469349) (lf 130307766132933) (lf 16912908340) (lf 125906229469349)) (node (lf 97318524526761) (lf 2072812) (lf 2031846) (lf 97318524526761)))) (node (node (node (lf 1597573) (lf 12148056213) (lf 3482023) (lf 1597573)) (node (lf 5704425491) (lf 44535120437257) (lf 3244363) (lf 5704425491)) (node (lf 4362346525) (lf 1108004269683425430) (lf 105563585773596) (lf 4362346525)) (node (lf 10920940888539839889416) (lf 1621353596925313064) (lf 16644571200) (lf 10920940888539839889416))) (node (node (lf 73735) (lf 102816283967642) (lf 3424537) (lf 73735)) (node (lf 810733704834072708) (lf 6241755205) (lf 3473761) (lf 810733704834072708)) (node (lf 11476967587) (lf 53332555767837) (lf 123156577386536) (lf 11476967587)) (node (lf 130303739125901) (lf 130307497500845) (lf 14227767368) (lf 130303739125901))) (node (node (lf 9887652997286160605188) (lf 1441187619047702560) (lf 3391797) (lf 9887652997286160605188)) (node (lf 102815008792731) (lf 1827023) (lf 3252619) (lf 102815008792731)) (node (lf 55528894341157) (lf 15504023779) (lf 12483723316) (lf 55528894341157)) (node (lf 8781505959783715651750) (lf 1859795) (lf 2064591) (lf 8781505959783715651750))) (node (node (lf 2214731785) (lf 55530505183301) (lf 3440961) (lf 2214731785)) (node (lf 2080595991) (lf 51132995510293) (lf 12885426183) (lf 2080595991)) (node (lf 125905692565637) (lf 1044961022799544484) (lf 1523791) (lf 125905692565637)) (node (lf 106114751766673) (lf 210014103650366) (lf 106114751766673) (lf 106114751766673)))) (node (node (node (lf 1597587) (lf 20804255766) (lf 3211529) (lf 1597587)) (node (lf 3556941829) (lf 99135754527523827993837576) (lf 3178833) (lf 3556941829)) (node (lf 6509830161) (lf 53332287332425) (lf 16644276252) (lf 6509830161)) (node (lf 8560081976655523119240) (lf 136904835899561) (lf 14227767363) (lf 8560081976655523119240))) (node (node (lf 1237127) (lf 1423172670715166748) (lf 3195163) (lf 1237127)) (node (lf 253975) (lf 14027432133) (lf 3375461) (lf 253975)) (node (lf 15235113123) (lf 1826911) (lf 98967589650476) (lf 15235113123)) (node (lf 1062946280693907596) (lf 909359) (lf 2031688) (lf 1062946280693907596))) (node (node (lf 112711552966797) (lf 17248559295) (lf 3522869) (lf 112711552966797)) (node (lf 120409073868947) (lf 53331750363153) (lf 3416479) (lf 120409073868947)) (node (lf 125905424130211) (lf 15772442787) (lf 12080185396) (lf 125905424130211)) (node (lf 35737416605737) (lf 16712130791) (lf 16644735060) (lf 35737416605737))) (node (node (lf 10805715085) (lf 55531042086981) (lf 3547567) (lf 10805715085)) (node (lf 12819112095) (lf 12544200349672429617172) (lf 1695879) (lf 12819112095)) (node (lf 1368103) (lf 128108608413863) (lf 1884346) (lf 1368103)) (node (lf 12550824099) (lf 141303956119745) (lf 12550824099) (lf 12550824099))))) (node (node (node (node (lf 548869) (lf 169328817643556) (lf 3227907) (lf 548869)) (node (lf 1234000593027235859) (lf 125908377182341) (lf 3375433) (lf 1234000593027235859)) (node (lf 14966579351) (lf 118761551593620) (lf 15301927012) (lf 14966579351)) (node (lf 127005338443943) (lf 9076870068535266164902) (lf 12885491776) (lf 127005338443943))) (node (node (lf 4630585349) (lf 16711688361) (lf 3211535) (lf 4630585349)) (node (lf 99516339626131) (lf 1794253) (lf 3490133) (lf 99516339626131)) (node (lf 106113677893777) (lf 16711885013) (lf 105564391079976) (lf 106113677893777)) (node (lf 129205167055019) (lf 7315693645) (lf 15302418532) (lf 129205167055019))) (node (node (lf 22541129293829) (lf 516143) (lf 3424553) (lf 22541129293829)) (node (lf 5972959255) (lf 15906480269) (lf 3228009) (lf 5972959255)) (node (lf 55528357404707) (lf 1843297) (lf 13892943916) (lf 55528357404707)) (node (lf 7449468967) (lf 1657385143260479568) (lf 15034081376) (lf 7449468967))) (node (node (lf 1695889) (lf 581699) (lf 3522871) (lf 1695889)) (node (lf 720662262378037388) (lf 1745107) (lf 3539327) (lf 720662262378037388)) (node (lf 95119098552453) (lf 1603338648727093284) (lf 125356405981236) (lf 95119098552453)) (node (lf 3288670225) (lf 1153058410315186392) (lf 16913268832) (lf 3288670225)))) (node (node (node (lf 1106053) (lf 1387141674136010772) (lf 3350935) (lf 1106053)) (node (lf 10403111059) (lf 1630279) (lf 3539273) (lf 10403111059)) (node (lf 4362346527) (lf 1108007568621060294) (lf 2064519) (lf 4362346527)) (node (lf 26940786647049) (lf 7047258153) (lf 123158187999296) (lf 26940786647049))) (node (node (lf 13221601413) (lf 104466155454634) (lf 3391763) (lf 13221601413)) (node (lf 117108525670533) (lf 1925339) (lf 3375457) (lf 117108525670533)) (node (lf 1008911880453079184) (lf 14698569883) (lf 11274936360) (lf 1008911880453079184)) (node (lf 33538393350181) (lf 139104127639725) (lf 2064579) (lf 33538393350181))) (node (node (lf 4899086345) (lf 105565935485086) (lf 3457325) (lf 4899086345)) (node (lf 1261056276323024904) (lf 909391) (lf 3457393) (lf 1261056276323024904)) (node (lf 29139809902597) (lf 12986944727638820388896) (lf 15436447788) (lf 29139809902597)) (node (lf 12819226791) (lf 1657384043480219696) (lf 2031695) (lf 12819226791))) (node (node (lf 1695919) (lf 1859779) (lf 3350935) (lf 1695919)) (node (lf 87971467526284) (lf 1728659) (lf 12080701492) (lf 87971467526284)) (node (lf 125905424130181) (lf 130307497435301) (lf 12886425664) (lf 125905424130181)) (node (lf 106114751783085) (lf 17181941996) (lf 2064614) (lf 106114751783085)))) (node (node (node (lf 1204359) (lf 99517749035156) (lf 3514795) (lf 1204359)) (node (lf 46732801122323) (lf 99135754527527676485877828) (lf 3260747) (lf 46732801122323)) (node (lf 6509830173) (lf 1108007568620961942) (lf 10469629980) (lf 6509830173)) (node (lf 10920940892388331929608) (lf 136904835916005) (lf 16913006656) (lf 10920940892388331929608))) (node (node (lf 188423) (lf 35738221977645) (lf 3473689) (lf 188423)) (node (lf 954862087049461892) (lf 5167947789) (lf 3490145) (lf 954862087049461892)) (node (lf 12013838499) (lf 53332555702301) (lf 125355600674856) (lf 12013838499)) (node (lf 130303739076749) (lf 139104127393965) (lf 15033172040) (lf 130303739076749))) (node (node (lf 9887797112474236461060) (lf 1441187619047604256) (lf 3424565) (lf 9887797112474236461060)) (node (lf 102814874558611) (lf 1958095) (lf 3449251) (lf 102814874558611)) (node (lf 55528894275589) (lf 15772459235) (lf 105565196386356) (lf 55528894275589)) (node (lf 1450033) (lf 1859763) (lf 123159530176596) (lf 1450033))) (node (node (lf 3288473609) (lf 55531042054213) (lf 3473729) (lf 3288473609)) (node (lf 4228112407) (lf 1531274456747122756) (lf 12886007872) (lf 4228112407)) (node (lf 125906229436549) (lf 1062977070777794724) (lf 14228602964) (lf 125906229436549)) (node (lf 12550840499) (lf 141304224751841) (lf 12550840499) (lf 12550840499)))) (node (node (node (lf 1597603) (lf 170428463366166) (lf 3326217) (lf 1597603)) (node (lf 5704425477) (lf 99135754527527676485877768) (lf 3375445) (lf 5704425477)) (node (lf 6510092321) (lf 6510288981) (lf 16912711708) (lf 6510092321)) (node (lf 102816082665643) (lf 16040960235) (lf 14228676692) (lf 102816082665643))) (node (node (lf 1368199) (lf 1423171020843745308) (lf 3522847) (lf 1368199)) (node (lf 86871553228934) (lf 15906513101) (lf 3391845) (lf 86871553228934)) (node (lf 8338730055520019054755) (lf 6510338079) (lf 12483657772) (lf 8338730055520019054755)) (node (lf 1062944631225090188) (lf 131407344681134) (lf 2064456) (lf 1062944631225090188))) (node (node (lf 918828891648401540) (lf 141300197744801) (lf 3359031) (lf 918828891648401540)) (node (lf 981871590655615122) (lf 5436416017) (lf 3359103) (lf 981871590655615122)) (node (lf 99517413499043) (lf 57731139018789) (lf 12080242740) (lf 99517413499043)) (node (lf 3288703017) (lf 2040055) (lf 16913170516) (lf 3288703017))) (node (node (lf 11879456909) (lf 55531042021381) (lf 3178821) (lf 11879456909)) (node (lf 14966595743) (lf 118761551708356) (lf 14227767303) (lf 14966595743)) (node (lf 2751782947) (lf 127008828350631) (lf 2031802) (lf 2751782947)) (node (lf 12550824083) (lf 141304157438144) (lf 12550824083) (lf 12550824083))))) (node (node (node (node (lf 548883) (lf 169328817643540) (lf 3252619) (lf 548883)) (node (lf 10134659219) (lf 954875284410613892) (lf 3424585) (lf 10134659219)) (node (lf 14966841503) (lf 14564352199) (lf 2031623) (lf 14966841503)) (node (lf 783718705347707014) (lf 9076870067985174806694) (lf 12885549120) (lf 783718705347707014))) (node (node (lf 4630618117) (lf 12886376616) (lf 3244303) (lf 4630618117)) (node (lf 117108525670547) (lf 1925325) (lf 3539285) (lf 117108525670547)) (node (lf 123705863938193) (lf 16711950553) (lf 11274838056) (lf 123705863938193)) (node (lf 129205167022243) (lf 7315693613) (lf 2031683) (lf 129205167022243))) (node (node (lf 2751537157) (lf 516127) (lf 3457321) (lf 2751537157)) (node (lf 2214764553) (lf 663631) (lf 3285391) (lf 2214764553)) (node (lf 55528894275619) (lf 53332690051153) (lf 116559775957036) (lf 55528894275619)) (node (lf 12819243183) (lf 1657385143260479536) (lf 15301640271) (lf 12819243183))) (node (node (lf 1302663) (lf 1614019) (lf 3195197) (lf 1302663)) (node (lf 87971467575444) (lf 14698586323) (lf 11274616839) (lf 87971467575444)) (node (lf 125905692598437) (lf 1603340847750348836) (lf 15436513332) (lf 125905692598437)) (node (lf 4362477585) (lf 17181941996) (lf 16644866148) (lf 4362477585)))) (node (node (node (lf 1204357) (lf 12148170917) (lf 3416479) (lf 1204357)) (node (lf 7748434236364146507923) (lf 1468216364241534982) (lf 3162443) (lf 7748434236364146507923)) (node (lf 6509830175) (lf 999917878626533526) (lf 92369446043676) (lf 6509830175)) (node (lf 10920688686960707141640) (lf 57731139051561) (lf 125357211287616) (lf 10920688686960707141640))) (node (node (lf 13221666949) (lf 104466155454618) (lf 3375385) (lf 13221666949)) (node (lf 117110136348821) (lf 1053962173398220994) (lf 3408225) (lf 117110136348821)) (node (lf 2617548835) (lf 122060489244826) (lf 13892911144) (lf 2617548835)) (node (lf 90673421238059478307602444) (lf 139104127590605) (lf 647240) (lf 90673421238059478307602444))) (node (node (lf 4899282953) (lf 1581121) (lf 3178801) (lf 4899282953)) (node (lf 1261056276323008520) (lf 1712335) (lf 3482023) (lf 1261056276323008520)) (node (lf 55528894308389) (lf 1013431976446263456) (lf 16644407340) (lf 55528894308389)) (node (lf 16040452263) (lf 2023635) (lf 2031823) (lf 16040452263))) (node (node (lf 927837191354318982) (lf 1613893) (lf 3375425) (lf 927837191354318982)) (node (lf 2214846487) (lf 14698569875) (lf 1523719) (lf 2214846487)) (node (lf 99517413499013) (lf 1062977070778040516) (lf 1523779) (lf 99517413499013)) (node (lf 106114751766697) (lf 909407) (lf 2064632) (lf 106114751766697)))) (node (node (node (lf 1335431) (lf 4228177943) (lf 3547567) (lf 1335431)) (node (lf 3557007381) (lf 99135164195684672269221896) (lf 3342667) (lf 3557007381)) (node (lf 53330676293661) (lf 1108007568218308758) (lf 116558702215196) (lf 53330676293661)) (node (lf 10920940892388331913224) (lf 128108608659625) (lf 589891) (lf 10920940892388331913224))) (node (node (lf 319495) (lf 35738221977629) (lf 3490073) (lf 319495)) (node (lf 1237015) (lf 7315628109) (lf 3514795) (lf 1237015)) (node (lf 15235063971) (lf 1567305453124812828) (lf 16644374568) (lf 15235063971)) (node (lf 792728653582860428) (lf 1067481769849749676) (lf 15301640264) (lf 792728653582860428))) (node (node (lf 95118293082253) (lf 1441187618913386528) (lf 3473717) (lf 95118293082253)) (node (lf 120407060603027) (lf 6510223437) (lf 3187075) (lf 120407060603027)) (node (lf 95119098552483) (lf 15369789603) (lf 12080144436) (lf 95119098552483)) (node (lf 3288719401) (lf 1728691) (lf 125358553464916) (lf 3288719401))) (node (node (lf 5435957257) (lf 46734143692805) (lf 3506497) (lf 5435957257)) (node (lf 86441664369572614550798358) (lf 1531274456747122708) (lf 1597575) (lf 86441664369572614550798358)) (node (lf 6641602578041397330052) (lf 128108608643271) (lf 15033909344) (lf 6641602578041397330052)) (node (lf 12148170915) (lf 141304224751809) (lf 12148170915) (lf 12148170915)))) (node (node (node (lf 873787397950718084) (lf 12953493673) (lf 3260685) (lf 873787397950718084)) (node (lf 5704687637) (lf 99135754527527676485861384) (lf 3391829) (lf 5704687637)) (node (lf 106113677910173) (lf 5973385289) (lf 94569274638376) (lf 106113677910173)) (node (lf 102815948431523) (lf 15906726059) (lf 15033172035) (lf 102815948431523))) (node (node (lf 1630343) (lf 1564735) (lf 3211559) (lf 1630343)) (node (lf 2214780949) (lf 14027432077) (lf 3457381) (lf 2214780949)) (node (lf 1351717) (lf 15101321435) (lf 105564659515436) (lf 1351717)) (node (lf 1062946280693858444) (lf 7449976881) (lf 14227767375) (lf 1062946280693858444))) (node (node (lf 385041) (lf 17248559265) (lf 3408183) (lf 385041)) (node (lf 981886983952621714) (lf 6510223377) (lf 3383707) (lf 981886983952621714)) (node (lf 125905692565667) (lf 59930162274341) (lf 13893009460) (lf 125905692565667)) (node (lf 4362477613) (lf 2023655) (lf 125359358771296) (lf 4362477613))) (node (node (lf 14026940557) (lf 97926681079912863791333380) (lf 3211591) (lf 14026940557)) (node (lf 10671579287) (lf 118761551708308) (lf 14228185172) (lf 10671579287)) (node (lf 3154452519) (lf 9076870068535266394310) (lf 2064570) (lf 3154452519)) (node (lf 1482805) (lf 141303889002688) (lf 1482805) (lf 1482805))))) (node (node (node (node (lf 548899) (lf 169328347742228) (lf 3285391) (lf 548899)) (node (lf 10403094675) (lf 1026932878448541828) (lf 3457353) (lf 10403094675)) (node (lf 1318945) (lf 14967054535) (lf 2031751) (lf 1318945)) (node (lf 1384489) (lf 1908841) (lf 13893107776) (lf 1384489))) (node (node (lf 4630814725) (lf 16644473000) (lf 3260687) (lf 4630814725)) (node (lf 117110136283283) (lf 1794243) (lf 3244381) (lf 117110136283283)) (node (lf 123708011454621) (lf 136904298930389) (lf 13087604776) (lf 123708011454621)) (node (lf 1053937981860438178) (lf 139104127639781) (lf 2031811) (lf 1053937981860438178))) (node (node (lf 4899020805) (lf 106115691405487) (lf 3506473) (lf 4899020805)) (node (lf 1261056276323024916) (lf 647239) (lf 3408241) (lf 1261056276323024916)) (node (lf 29140078370853) (lf 12986944728738600517664) (lf 123156845821996) (lf 29140078370853)) (node (lf 12819226795) (lf 1657385143260282928) (lf 15302516836) (lf 12819226795))) (node (node (lf 1433735) (lf 1630403) (lf 3277117) (lf 1433735)) (node (lf 87971467575436) (lf 14295916691) (lf 11275395112) (lf 87971467575436)) (node (lf 99517145063557) (lf 13134568226422339960868) (lf 16644472884) (lf 99517145063557)) (node (lf 91880723694654925561987088) (lf 2097405) (lf 16913301604) (lf 91880723694654925561987088)))) (node (node (node (lf 1335429) (lf 12148170901) (lf 3449251) (lf 1335429)) (node (lf 1220629) (lf 1035941177349128326) (lf 3195211) (lf 1220629)) (node (lf 53330676293663) (lf 1108007568621060246) (lf 98966515908636) (lf 53330676293663)) (node (lf 10920940892388331929636) (lf 7047028777) (lf 15436611648) (lf 10920940892388331929636))) (node (node (lf 13221798021) (lf 104466155389082) (lf 3408153) (lf 13221798021)) (node (lf 117110136283269) (lf 1679437) (lf 3440993) (lf 117110136283269)) (node (lf 11208532131) (lf 53332555767885) (lf 116559507521576) (lf 11208532131)) (node (lf 95119232770189) (lf 139104127590573) (lf 1695816) (lf 95119232770189))) (node (node (lf 79791760605864921497911300) (lf 1441187619047702576) (lf 3375413) (lf 79791760605864921497911300)) (node (lf 155033153011739) (lf 1695943) (lf 3539313) (lf 155033153011739)) (node (lf 55528088969221) (lf 1153045214162190496) (lf 16912842796) (lf 55528088969221)) (node (lf 16040583343) (lf 2023603) (lf 2064463) (lf 16040583343))) (node (node (lf 1187857) (lf 46734412161093) (lf 3408193) (lf 1187857)) (node (lf 4228128799) (lf 1744981) (lf 1523847) (lf 4228128799)) (node (lf 125906229502117) (lf 1062977070778040484) (lf 1523784) (lf 125906229502117)) (node (lf 97318390276241) (lf 7449862207) (lf 97318390276241) (lf 97318390276241)))) (node (node (node (lf 1335443) (lf 20804255782) (lf 3178761) (lf 1335443)) (node (lf 5704491029) (lf 99135754491495030974873608) (lf 3457357) (lf 5704491029)) (node (lf 4362346513) (lf 1777753) (lf 123155772080156) (lf 4362346513)) (node (lf 11342766245) (lf 136904835915945) (lf 1597512) (lf 11342766245))) (node (node (lf 581639) (lf 33538661785629) (lf 3522841) (lf 581639)) (node (lf 188435) (lf 100344827939109294114897932) (lf 3539297) (lf 188435)) (node (lf 11476983971) (lf 1567303803253391388) (lf 16912810024) (lf 11476983971)) (node (lf 1062946280693907620) (lf 1957999) (lf 1884232) (lf 1062946280693907620))) (node (node (lf 95118293049477) (lf 12953575585) (lf 3506485) (lf 95118293049477)) (node (lf 120409073885339) (lf 6510223433) (lf 3219847) (lf 120409073885339)) (node (lf 99517145063587) (lf 15504007331) (lf 13087703092) (lf 99517145063587)) (node (lf 4362477615) (lf 135255098540210) (lf 15436775508) (lf 4362477615))) (node (node (lf 9731940489) (lf 55530236715013) (lf 3522881) (lf 9731940489)) (node (lf 10805829783) (lf 1531272257522401300) (lf 1105992) (lf 10805829783)) (node (lf 8412490009117514285188) (lf 131407277777095) (lf 15302344804) (lf 8412490009117514285188)) (node (lf 12148170899) (lf 141304224555201) (lf 12148170899) (lf 12148170899)))) (node (node (node (lf 1089541) (lf 16711688373) (lf 3326221) (lf 1089541)) (node (lf 46732801187861) (lf 181424653697090) (lf 3424597) (lf 46732801187861)) (node (lf 123705863954589) (lf 6510288969) (lf 98967321215016) (lf 123705863954589)) (node (lf 129205167038635) (lf 1071986469458690218) (lf 15033983072) (lf 129205167038635))) (node (node (lf 1122313) (lf 532543) (lf 3375401) (lf 1122313)) (node (lf 1543675913) (lf 15906480325) (lf 3506533) (lf 1543675913)) (node (lf 29139809902627) (lf 14967070879) (lf 11543273516) (lf 29139809902627)) (node (lf 1433647) (lf 7449944113) (lf 14228774996) (lf 1433647))) (node (node (lf 9961593105864873607174) (lf 141300197630113) (lf 3473719) (lf 9961593105864873607174)) (node (lf 1286173) (lf 101553310987325458780586000) (lf 3408255) (lf 1286173)) (node (lf 125906229436579) (lf 1603340847951945796) (lf 116560312827956) (lf 125906229436579)) (node (lf 35737416572945) (lf 17249018103) (lf 15436873824) (lf 35737416572945))) (node (node (lf 11879587985) (lf 125908377247941) (lf 3227975) (lf 11879587985)) (node (lf 12819095707) (lf 972894631594852500) (lf 15033171975) (lf 12819095707)) (node (lf 10846892702916925472774) (lf 9076870068535266394278) (lf 12885450816) (lf 10846892702916925472774)) (node (lf 33538661720085) (lf 3187075) (lf 33538661720085) (lf 33538661720085))))))
set_option maxRecDepth 524288 in
private def p2376024 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7341dd462983b60e9416b86288d6b0cbc14f43b7876e0f1232bc6570af91ace04e820708ae115421a842b08220c6c356804d071e197c0c88653021a05f421446578cae15ac2bd86b187ea0f9a2d1c0110b451abe19d86188d5b012408c80cc8d5701341c781948d530e3c2dc46a7819a031c024862a8d4b01140c846a380360064008848e8d43006c00c8011092d1a7e224848a8d3b0e3c2c146778cee033234dc32f0695195e32b8699849a08a234bc0a9014612d234ac32507c5192e2f9846f0c951a4e126869183fa089232bc6570af91a3e1d286648cdb01340f0838f0cd919de20484328caf15cc1f383f30aea046c11f81e10cad19ce16a86188cab046c32a465784a611c423a8437087612cc2b78655863601341c782d70cbe0a74178c2f1069516ae1d083ca8b03044c198831b0b02191a2d3c04d063e194a262c01b0989166e0be859a8b47006c00c84b48b3f087c29a459b82f618aa2cbc21f0aa1160616b84370ced155e0ed83ca8a4f0f2c22184c888530b1c214828c8a070e4c1a8837106de0afc14244fd8cae033227cc17d042d13de2958525080913d62ee81450b3a170427f840489e7086410285f308b913ae06c833d06590c3e186830f07ba0a3a26cc1fb03f20a9a26bc2bf060107c6266822c83d707ac0f8824900da034411744d189a2134e0fc823089a30a9c26681fb0461133606c82a6898b006426244cb84ca0c0200ec5010039130e28584c2896b141c25a449789e6125a247c4eb091d131627e859a8913140c244448789ce121a235c4f708d50ab627c82ac84cf00f4133428f859e0a3a146c2c704c60a32156c4f50559006e00d82ac80230044156401980320ab200ec59f0039130e2d5801c896b169c00e44978b020072247c557003912262d1801c890f149c00e446b8b2e0072153c2a70039099e133801c84d309a400e426584ca0072135c26b00390026235800888d311ac234441f88d6107a20dc46b08351076262841c890b1344261447f89a211fa23cc4d7091d100626b840088cb135c23240f588f203d2224c479089110ee269848481071364041442b896a122215bc4cd056d109626684ca8813133424342b7892e0ada07ac43b01e9020e215808280bf109402f400988120022315c0330c55191e18c867283930b4c0e4460980621822319c2e5065918b61d5865485c307d4319417f806a05fa13ec26104f9013e018804e851b00dc14642df858a0b7a142c26505090b3616682e0817700e405d4185807606121a0c2d106810a1e13282868513099414443bb85a60eea147c267051d17d61688646811700e40454427884e017a0c1c18303a11006200800880ff01fc31644dd833a08aa1e6c27306bd0c4e26e85f4861b0c341e68312884f1314213468d840e11140c7468b811e0812344c35106f91a1e05a8339061d1a160aa819d03691a0e0ce813a8d03034c072467f83820f1224ac0b701910a7e24a829e8cfb07cc109467b829a0e2c0ca460d819a1834102467987420fa216cc2d9053519de257834a8ceb0b7403983ca8c5702e405b8404889b053410344458c5611120f3c1e7089a017a32ec113069510c621884d3095e135618f866889330c7c32e443789a610c220ac415086d108e211805e88231044222442180be126426a84208887134c2214673812e1972338c617069519be0ca85ff84a617fc221466d85ae046c14e82530cd717fc242466985ae0d2a248c491053d185630a86608ccf033422284cd08651996139838906cd198e18d811b018d198618c827305f11976089865c8cbf0c7432ec04d0199196e1ca836e8cb3023c0754493813a0bda203c29f080e124a21ac4b50869195e2ff84308cab067c0dd4653871e0b5c14d4651813a082a327c2e5060119360b5828306e1192e11f824e891b0b9417d43ff87fe123414f464983ca0b741e541c987360eec0e781c9045501c6039807104a5191e08083290681191604e82048bf717ec101449f89a6127a247c48f053d190e0ce82308c830b8c17e4249848e092231bc22d046203e431b463f83d201b231ec2330a7518ee30582f68c7308cc2a74637838e01b231ac35106d918ce0ad82128c630954100c20108dd18be2fd836284930924036462d838a03e4036462b88221152225c4cd089518a61e58367098f131c25dc4d90975189e17282fc8873135c21c46158696127630a849c8c4b17cc237440d8976103426383ca8b37166c00e462389fa16fc03646218aa615a41fa85668c3f0f641c983e28c3b180421f461b818e116e22d84dd0859186602f829f0846135c247461788ea12ce25a84b28c2b136425644db85c60c42231c23f04a1114620a846281fb137426d408b81fa022c05d4201881a1144100461385ca0f5a308c11b04a5116620a84588c1f0b8c185460d88a21364217460b8826115a304c05f009e108426a84168c0f02b410944298902102e02f840b0851128e02a806c8827104c251460585da0f5a301c46d0c03137422d4177801a005c0bb45ff89a611c2202c00900be100426b84228807002420284028bfb0d842fdc455097b133425e4477882a11da2fcc4d90939114e004829f08061344248440f881e114a2fbc0d7046117d622d82188be71364228444d88421354226411f824a047c03642a9855200722f8c2d506660d2a2f7c1dd049d) (q (ReplayFast.packedGroup 6 0x68e12381a3045504fe0a5813f0805032e2dd838f03c2013418e82ef0b9e14242d4823f0196042c08b829b05b605f4205848108b609d42dd838f009a17ac23e86ab0892122c146829888b7166c064845b043111f609e801f029e140c2f342db832618c421f429b8122026c05e852081970e3c0f0804d063a094c2ff847102fa05ec21b843b019a032c04d84ef0c5611f416d829a8dab08fc32a4521880a14820aac1f906ae055434146738196116c10d45ff8bfe064a042c2e3010918a606b832c86330b1433941c3806a070a152c3d905490a760a4829c852b0c6414a40d980260362214c3590851070e36a81c2853b0e3c314429587120a72144c29505110e0e1658382880b00d420246af85921aba2d1c1870cad13de27284f685ff0f6417f442983f21bba01bc037085113ae17584ea86f317342d1403b80760de2147c03d051d1c660cf82308e0b11c412941f185c6176206cc0d903f6005c00682ab03e21c641184701872a1c02152c35106fa1adc152839b0e0912fe25f84b302051cbe13683708e5b034c074472b805a0a1214ec27305ae0a7433045f7834e17da263c4c706c11ca60f9822c8e4f16240ee85448e4b163c0ee854a8e4716340ee85488e4316241fa85da8e370bf417d80a704c91c660e381a6808f026402380cc86f30de4147470b846a164a373c2e306421bc231ec5cd074e0eb42d1461b809a0c7c066457b838e072c09d408785da021c1964577828a100a2b9c14d06cd15be091856e8ae301d42bd456f823a01b212ac11b04a910160be817b080915b6171832307b6021604282fc80eb01d42be4551815a0bf2290c1930c3a086a277c09101361002276c09101910f1e04782fc87070ee430c42ff872e0e0a14ec6e705390a561428277875a0fa2081c2d7069101d6383857504ee15ac1f383e10ade08fc03a85510442148432a866d063e15cc136870b05c6023c17f407583fa0f9c13b856b047e1c1c2b7857505ae0f84276856d0ae2046c18f8225030e1c6c38e863d0e3215cc081826f016a0c3419c8023069212ac25b860108b2085c103812d00e909be30d8218820709dc2b5823f0ade1c1c2ba84ef05160a3c1e3857704e60e24137408586220c2c0818085017509be18f811b05ae0a54149826f087612bc1a4471984ee15ac383857507ce08fc38d871d0c7a07f411283df07c213bc1718719051e0bec17e802d078e0a1c38fc3b307d11c7630a86dc8e370f9c1f0808f013a19042b9471985c60c4430781030176021417e471786a20a941d387058d721896312836c877f12ac25b80fd08ee0fc41df8252878f0ebc38b42f184a61bec1e3429582360b5c0f2804b04a611c423a8437087612cc06682f1052909be2b8856d09da09bc16b833b0e0a11cc258834b065e0904357471782ca1ae2120c24103ae094a382c409084a0a4c1e481d7085109be16b833b077210a4357832f04de0d2c38282928e2b0b8c17d44658846119411d467385ba19ca388c0950931189601782848c2f185c12946158c4a08122cbc2d706320d2a13bc2770e2115e618f82d7012e044c198861484ef165c13b808f013a15cc29dc3230c8109de29d87070aea09dc2bc4713877a0d8213bc3870ada15c41c985770ade11340a682d7009a0c7c22b8455086a10ac20880c90d5a0a740c882770b3514ee1fa87070aea13b410f85510af20f641f182230a420c8c2b785730e1e15dc359813d028e1ae41d7853a8e23088c290469587261a52387c38d04e61a82279c09d09e5111622286aa8e1b130422486aa8c97192c10146a1813a1a82385c11b03c2013416b838f019a10cc21b842508e212bc1e4825307de0d22384c3f30d291c1e1f983e68cdb0c7c3364705881212c2381c1e10d551c061a883808dff0f5417e46fd86020dac1f4460b8c16081237dc42508e518c630082168c1f0f6c191860e89fb02643188255004213f2011c0990046033421785f30bf2081c01384928de7054c10340238042008c37944dd83f2137237cc1fb01a608b203ac11b016e100420c86f904a611c423a8437096603341a4807505ae013a37cc1c103ca18aa37bc23f04311bd62f986448de718ec10346a1829a1a82378c2fb05fa00b414346ef834a04ea376c437095d1bae1ec838106fa07360e681848d2b0f6c34a46e9812e044432f46e788121282372c1f703ea12d214dc28d053503b607680c88dc7015c07546e1897609ec0a783628dbf043405c80ca8d97145c05180a9003911e613082f280a7014c36786188843085c2cd8218878b01140a7819485bf1b2c1d1847883870f141e581c308420b7a2e8c5d10036004400c84c28dbb046c12844c58b7e131236dc3ab0d451b660ed81e10a79045608a82508daf00cc01880ca8dab0b1416583c884d709a413583d68da70b1416483488da30bd415882f68d9f098417b46cd875e0fa2365c36704f211e232bc6570a411b261d184908d8f003c05943c186920f041f846c5874e0fa2262c01109891a861b184c10cf7116410342b38b0e1a82029c03300620322012c493004a0acc02946678cce19ea323c0970662191c21785f90cc11b0e1d683a70d47157435146c182920d8235fc11b0222145a32ac1e10236195412946bd8bf20be235dc31b012e0cc417a46b986a20e4c1b7465588ea12cc238843b086e195235bc37d0702) (ReplayFast.packedGroup 6 0xbe2001c11b0636027400184e309be138423b8459082a11442fc84b30482094c33180cd056a1b4c039800500420dcc10b4005813a081a001c09d0636046c00282c90006079416e825308de11c423984750be617e421b842509660ad406686ad0696012c020832f07d20e841e58491090a0e44103814506b6024c20140038592027418d811b000a000c0964005806609ba001c11b063602741318003000a001c13086cf04de02e424d84a50942180423b8459082a102410b824104a6081c06681790312182427b81d3027a00fc0cc82d7070e0a4a096c2c902360c6c2e382c902360c6c04e85f30bf2081c0a5826f016e02e42db846d08e211d430084370966085c066812d004210040048419009e1ad42cb45b78592046c12085b70b9b0c6c205414b859207840a586110c0610822e3c46f095a171a2e4c32f05aa0d2a1a2c3830c3215940eb834505e10f0612082530c320cec1e045c78482094c1e0833b0b87186418c869a8b7f134c25645b7865e186207cc0d7039a03a402a81b1025603e411745b58be6081a2d7c2f30bd905fe300817f042d070611f844f08ae103c300843508e2085c0668253038201c430c459b8cf612921b9c12d0c550ad613084930b310ac615882b506cd0a261cc83af02ca0a221a9c39506e10a26144837285970d4c1d3836e8143028413d863b0595043e19d810e85970284379409381260bda164c2cb05920fc20ddc3a503ba06ec34740db8456036c1184587857e0ed22bdc3570adf07e41eb456587060fc206dc0ff01b515760fd86048a9707ec06987190031152611a809f0a871854128452d83c2185c08145218702163226ec02b050d0e061ec839309b90df607c824a839b035c072412f87020df409781cc89df07cc1eb44dd86a21bac1c0800f025e140a251c16d04250ff61fe821285d70bac25144cb84d2132a269c5f304090ff60af8173092d0bce1fe83e6854b09cc2fc82f2821f043c1a3416787260a920abc15702ce12d2135c0a7015e09aa251c0d3011905660b58159096911861cb828e855b0b8c1e440f787560de203cc0e501d203dc03c812a803b0064008801b003909fe141827f055a006400d826486ab0d541eb445b8d9a14f2188c039007a0c42206c5e70e1e176a1e8c35102ca0dc212ac1dd04a901ae18e806a87930fa416182fb07660a1a01bc0370b6901fe01b807e877700dc2b74011806e004200cc0370031006e01b801a861b00dc31b4249806e0922036c03700d9047e01b811e861717f410142ff8c72164a169c70b0a350b46174863c859f031c343810285870bec01682fc854300b401580e883d70c742d941a5867a04ee1748628816b0e2c1b040b38a76176a035c273092500de2e683db027616bc19280370b8501a60d28252806f0b5c16782d10c1e16fc18d806b0b0e046c1ed806905a6172405982ff072e171c0bc837d04e60e2411f83d1062a02d410d867308be1184300804b081212cc23682930206090419d8036839f0e8c35741af846617ba0c2c02f050d04de010860880d7088c034c52d0b9a01a42e1806b0b0e0b3c168860f0b7e1b542d74069859e0b441ed832500d20c2a035c1af00d502ee09b818480d30b3c03482d1017506be16782d10c1e16fc2d7870f0b8e02cc2e441a58df60f22059c3930165068600483a3053d04ee167806905a20c2c05dc30d05d602ea09cc1470415045611a811481c705bc33e40d1835e038a059c2cf05a60f64344406b843e1572031c13b00c6088c2c74063834204ec03183df07cd018e1f4870701661c1c2e182210aba01ac034806305420934007824b047e13742a1805b046604ac32c871c816707e412680b30272069411584d301a20d6403f822107420e9c0f5824b0af604f40e7824d0a921c8c2b182330c9507ae059813903f20d641cf40b380fe0f9c1f983e905860afc05941cf849a152c2b287250bae177c2db81510cca06ee1c482d7081902ce11083e101660c0c047854b0aca177c11f82330e3902ce0078017016603a42fa808b051e0c3209cc07f044207e400780170036035c118847d0272184c05941a18bd604ee1ab815507b206041cb837f044608840dd854f0b2615a40ee823303f2192c09e813b085206841dd41bb83f207241f441b981e6031a0adc09d0ba9032e06880e680ff073c2518015001e116c0dc85b5033a01fc0da815b0d0a14dc2b481bb09de179a03fc00f002a116c0ce81cf094606e42da85ed03d6032c29b859b01a208bc03f80e68197176c065859289df176c0e2c70f0b7506e60ce8015039e06e40f581f9045607142778230894714840aa84a2839f073c26e4155830205522cdc0150d0a07bc31f44a383f2166c25182268a43128c2f441bb82ba14840dd463183c214c22ffc6ab05ae149a251c2e30646128a299c481071214ca290c3a90a410e7e17183d6839f067400a800f08b607e402c8055003609241ac84d301fe092c2bd81cf03660e7a2dac3b30756006a2cdc15b0c0d14861d8801a8947067400a800f08b607e426e852102ba0d542bd82fb04fe006c1d484d3037603fc251452189ba0bec0ce8015001e0a1c15f82c1037201fc0e281eb01ce13be07f824a89030e2c1c785b488fb0394074807900b5116e06b84d90c85102e04e82f485b7078c0ea86ae853b09cc14e429b81ae039a13ac0570379))) (q (ReplayFast.packedGroup 6 0x1be03784ad0bf21aea037c33101e50016001856100de147c002811b0ab6155427480fb065e045425584b7095a03f423b84bb04a609040ee81e50c3214e419d86cd077e0fc43898562822b000c2ac80030ac2001408d831b02060ce40418563037614e403a83e902761c7c36d4083867201d409d808281f7046c18d80f3096e12b423b825303a6077429c855901f60a241d7816504e903ee152856281e7046c067c31b0cd21562061c11b0dba094c12081dd08c9020e36183e880e3094c0f283c080df000c2b08051847e19542ac40058ace000e00180050b2500961398582803f0e84012400580e20014001801f0ad6162c2c4831b013a014428881130662052c041858d02a6030c2c2842f095a031c066834b01e601ba061c31b013a0172041c33102260c6c04e808309a608dc22d40838b0a10bc25680c7019a0d2c079802100df0b7416b82430c1101462c5823d0b120c6c04e84f10afe161406f86f90296148c02880630b1a125c0a2815302a20fa429e83ab0766015c15980d705360914121822d020e0f5431480fb025601bc211862b0872100406380cf010610ba040c3b3056501c6002823d0006162c2c48071066214442c880810a4615ac028858d013a0fa41d0820708aa12f408a4081800616242c584f10d66160a038c003000a162c2c4809d063616d4256803f0a46050411e859100e2163404e859b025901c62b580518df2018c24b816b00e20fa2002c0030b1600142c4801f00a2052c2b5852301860cc4288813d013a018c1f483a100e216340a8853d0e3e0eac159860b02a214f40a981450662144418d809d09e215fc2c28205092601ac35a845506b6106c00484250102125c02b829b020e183433a804e81870274305807280a3007c00180050b12052c291856b0b1601441988511065e04f42bf858507d2018c038858d02a2030a0a5c14d028e116c2c6405180a215aa096c6610b0501462c5812d0a460c6c04e857f0b0a052c252849f082a12bc0288511022603341a585f100420b7416b817f809e0ffc20b40518b1604f42bf858501be018c1f483a100e216340a981510472119c234841d053e127c25784a106360b5413c834b056e0464028407187320e9c36683ad0566035c06c849700e20f4c150837080e30e9c1d682b301ae1b341188071038e08b20adc3990595052e2e6858a82831444089834b05ae160a096c13d029a051c2c6853d075e009635c858e803f000c2c840058006162400280250a46162c04e85910ca2115c259844f01fa104c03983310a220cbc18d8455097a15fc2c2856b07d2018c096853d09e602e400f412d8ca2115425e83e90d9a0e842c681158cca160a012c58b013a194422b841300e60cc418d8455097a112c21a857f0b0a1ab435a83e9083e0e8401280b50b1a0ebc29e86d9035900160018589007e148c002844f08ae115430080fd082612cc25e82190172162c04e859100e60cc4288832f063615fc2c2856b07d2018c08a81a9003f04b4249801f07fe11ea096c68f0b05007e278857f0b1a1b141d682b301ae0364174832d092e0ce400f856504fa046408141158afe1614061c2390183101c233407386360bd2038c6c5075a17dc159403f830e1a42001c003007e176a020c045019900fe2d78075047e000c2f1804105a616bc00183fb00820bfc0118537013a046c18d826f017202dc2e785090b5201c4103813d00e6179c37981450802002401f846f0bf216ec35a8660807f10f408d8241007e108a039c3db07320f8c2f586b902ce140c1d483b1060e0c14314801080e3027408d831b04de02e422b841308160cbc0e040238caa16ea001c0030046174c11f8515022a11bc2f98235012a0812011c23f0b5e01d400185d300e21b7423785f300461c7c1f483ab098a035c174832d067e1a2c0394071800601c42d8407381ae07340748055025501c600180230ba601c40f281d7023616f42cc84fb063e1b342ea80c104de01cc0a281530c5501ce18f8207089e03f403940c187120c7c0f281d7023607fc03984df09c212ec25981030cd20ac4357407387120b5c03983bd07da12fc1b0407387e2073c26383c280e3174c08d825308e610942d882d70d9a17541f483890b55008e2d780750006151411985d304aa11bc2f9846d0c021c9c37b8205018208cc12a846d0c021bdc08d84fd016e11d4259846f0be6166427d820302820544201815b094e16c406f81030cd20ce419b86c5055e04ec2624003847e000c0388073004615d2039c5170d7e1522011c0230c8a103c2388251018613ca011c0df00e6151c37a846f08ba008a039c1af0dea11ba038c0030b5e08d4119854700ea01c4237845d03d6008e28b871f0a021bdc05b80b90046041c08b812d01ae0a6c03983e8825b01fc280859d0b8200742a5812d055214c400f84208047027427f859d0b82090412981e50c321b34368802309ea166a096c07f0a0200742a5812d02c60aa2038c00303d601c2096c07f0a0200742a5862d00ae0aa2049c3ab033e06da038c5af000608cc2a3823500ea027428b871f0a0201c4137810707d20eac00e80d7053601ce02b81b109a101c604e85f3040e17e427f859d016e017436685dd028a1b4419a8153001212a202ec5f905e9000e11f80028083027438e403f80ba046c18d8071019a05fc216400784f2) (q (ReplayFast.packedGroup 6 0x742f3839306a216ec0b3831d071e0134381828b027a1cbc14c401d83c2093c004c0750012146c0f0838b08e2110c1e2846d0c02173c2d481f3003a0e942a7807f0046084c09e819500921082011c51b014600ca00ec5bb071611bc25d83cc801311c421b86e90b75001600485e1049a0bbc00180090ac200141108530800b00242f08009000a008c0a485dd049a0bbc0018561027a061c2f185df07b21ae41c98351074e0eb400e807503e613bc0e4832b06fe1ca411881cb0175008e004824d05de000c2b08005027a008c33e80748047008c17785a2804700242a3824d05de000c2b081870c62008c06f807f0d95008e004823f0a2e1afc0968252800b09341778009000a178a010c0d300f21cb4046805905da152a004c24d05de000c0138567049a0bbc00180270636046c2ad855509d215a4011823f00a200d4018846d08e211d407e843709661724067867900120334010804f00961562027c34506760ffc0818417009d002612682ef0006009c04d809102360c6c0118569047e00d401884750966033c037850f0ab61554274805d05ba0d2404186b50ac6050c004405d849a0bbc001802702360c6c011823f006a00c423684750966033c2e480fd0ab6155427483450676040c2ac403580e2009c12682ef000614e40118569047e0144037831b0236156c2aa84e9006a0cbc1f486cd0742158c02e846f08e211cc2fc8437084a033417b802104e60d6c324817e80bb030436e40358636046c02e803500e6030a038c027049a0bbc0018539011e01d4013824d05de000c2b4806f0a1e1c7c1f483ab01f21a8a028c027049a0bbc00180508083084c0f985708063046c36e81ab04a5009e12685af00ea08fc11080270a6e0c6c08d8023027a07cc109808f008204540ee825308e200c421b80fb01990106295852509ca0c6c198812b05ea127408d831b00e600d412085970b9201c42718415026e0332013c07500820c6c11f8023027a07cc109808f0262009c01886dd0c2206ac06840278636046c05f8027019a098435e842e808301d411f811b063616a42e78023027a09340f98213011e04c401383310a36010405e86dd0c2206ac2a740278636046c05f8035019a1844216842f0c0203f42fc80e3004e0be2019c0330a3500ae0158284827707cc109810f8a9a043c28c40bf831600d43084023849a0bbc0018005017e15a4110823f000a008c29b4041863611b4238813b086e0102071c1df01c502f603f80bd00fe07cc33e816d0986034c03c82ea8083026c020413b8c021082087c07f0d2d02fe00285ec817b028c019c0a9098500160028033017e02f411f8221021d04b6088809708e210dc32f85b2821f14c40888631025902f605f8005047e08840198005017e000c08781eb0cae17042ce853103b204b408b810b017a177c298859d0b8204ec2ee838b074a050435583c5031e108422e845f0bf2109436881c2828310fc22086010dc2108209dc3d906a213bc13b839305d21c5c00e410f83d614c4318859d0b8204b408b810b017a04ec087824e827714c427f859d0b82030411d86d108ce126c21380c58c0213e205ec09b0122031405e8405043618740c6412d84a6043e23884430d5616ca05fc5e100670bcc0028033047e02fc18d811b044207741298471086e0334018813101f7012c294403182360c6c2388437018e02e423a84b30b9211b407e82c908de17e4018803507d20e84367834481c70b2421040bf8442046c18d81dd04a611d425983e9074202fc16e80e305e102fe05f831b0236094c23a84b30b9211c421b86d708da03f4164860101f614941a280b9043103ee08d825308da03f416486010136195409640bf8636046c12984750966172423884370dae11b42218073021e165c29480fd0592180405f85950c3100ce11f80fb006504c608d86ad03be10dc38240fb87d20e8408d831b03ca0b7412982f108ea12cc071c3ed069100ce001800505e600cc07d807507d20e84198811b06360344129846d08e203f421b86d7018e038c09882c9065e046c32a80b90b2a0d12071c11b0636038c068c075066203440f0813184420456286851d00fe028c054848681f7000c00282f30066046c18d808f022a038e129846d08de11c430080fd097610dc36b82c9065e046c03a83e90742086405c83450a7e038c07d412d8b2a108208ac08f01a30884198807503e60fa410981e10a1a147403f81b302da1cb4243407383ca0b743388252806701d418d80d100660174039822103c2139202ec05d021d01ce068803304420c6c039805d80ba12b2039c11b06360d2c0f0852503ae0c6201ac46f0bf201ca019c11b063604ac01881e5022900c60198031006a19ca095c10f01720c4c2554115812e045425584b701fa11dc16480c2822b07cc04782210426025c08d831b068e0ce40f0851d0a1a0b840b6871f0276152c24340d182360c6c129846d08de11c423a860101fa17e421b84430966043c1a582dd06361b5c16481f300e6023c04b809b01a2084c23c8729045608840458131084207cc28e850d02da0bac24340ff85921862068c31b059207cc04780970426088423c85c3011e06fc125837d01fe08c405f851d01a2143205fc17d031a02fc10d40fb84c20d942d040f383e60bac0ab82128183030411d4005847e000c2b080050a1e) (ReplayFast.packedGroup 6 0x148a037c35107b2193404182e300de15aa041c35107b21c0435b819702b501e6147856c80d7018c2b5401f8b16160c18f832305c60f6c026856d0ad60a2c329848b082a01e4041851100d60fec00f4083878e126203cc18706a201e41124021828e063a00fc187044a0b5c1c78187010604f407185a70876132401086d90176007c1e540e38106061c145856d0b1e0e0401080ba81070b5c1c78187004214f436c86ab088e110c21584c90b4e0f2c14583a50ada14842c740218ad60f6c0f980210b1215b419182e3051e0f8c1ba83d6804307cc1a185810a2201fc041849701460082040c3ab01010386317820881bf078c0ea861881a30fe434a40b580fe02d40558496819f0fcc001407987b201e2065c32307c5030613680c081870a8c15583b481830c8c38a40bf8156029424b40b5814a02d205ec0050a9a0fd429e40bb8b1a14f40a48522816b07ec01040a7876603da050c31f059d025e0a98576811b05443324007865e001a042c0ef0371020e05484a2805703a407280550619009e160802a804718941b74009811e1902002c005004e002412682f2800b009c0048507000a17640f8832105f6008c362827f067a18cc045830e80470024013800503e2176419082fb0dce0afc1f44009804600241ed82e30ada0a3c230808306a219342b8806f8af601ba041c027001201ce19182e30e2a0fa416182bf050d01a61ec839707c500260118027049a01a400480830e120e5c2eb40698442008e1268225004601a400480730a5d01a61268225004601a4039c57105c60f6c277856d06a20a3a034c02700461c1c11f80850012174c039828b02ce175a011c24d044a01a427380090a5e15c4171832307b607cc04b802309dd01a611f808d0ae2093411283db03e601a419182e309de0c4404b802380460bf204bc32307b60b8c18881f3042615b4135857b051d01a62408085009a00140f085d509f616642e9861102360c7c16b866d08e619bc296806904e20d74212833b0c920e0a046c707004d021600285b08107000c2af406f87ae07ec133406b85c60c44156807107d21c542b783590b0d009e01385ec80bb02bc05384b4804f009c02e8083073209341ed80090bb60c8c035405d804e00242ed808307320f6c02e828f06a219340378570810700242ed8027049a0f6c2f58351044a01e62b881f3073d01be1cf81fb03f2099a02ec32700b900de1ed84da804f00dc0418537004e093419183db00dd009e2b880270bce00dc041853700f205442a78327047e142c042851b00fe0b8c03840858222025411a854280f315c4193850b00f2146c171806300e101e611f823500f1020e01381870d2501e6088809504020942013c56900f200dc2b4856d051e179c2dd838d009a08fc19182e30aa2146c0f0811104a611c401384430a9e1c0c0c9813d02f215c40f9867d015e029c26183570d0501e6110853680df01bc2b6407585861c6a039c1e10b4e19ac308407185fa0bec16180a504c901be230806b87f60f8a02ec3db010900de00485da806700bc1324031806e0fa2014c2bf05f5009e1d2814908de11c423984bb088610941b3819505220f2a011c13504d500162b8823f0052009c019824d000a00242b38519013a008c018854d035e08cc30a40318a0e01fc02e84b500ae00c40f781e900da047c065405d8a0e07ec06986f90462071c0cf811f0496039c340810500b2021c1bc40318a0e058c02b8093036a06f40cd83b3023e0a6c1bc4029812e009c01482350c2a009c01482350222118a014c0090acd009e02e8033001214d4002806b005215c428c850703e6009c1f481a9039200c4092830d0116038407940318062055c108868080630fa403781f307ba084c34b8357030213bc1c2842906120c141da82bb069900a62b8806b0012001402e8535006600a403780310bc901be1ee8351072a05a427782d106dd00a60e981dd0a9a0584049867d02aa0f7428383e907660de4275833d05d20cb415384ef011600a418a837b06ea0662018c03307d20444004823f04a611bc25d83a1006216e2035c0090bd1009e013854c80bb061c01140518c0203c410c404f86a20d4a01ac2c109b900ce00485ec804f058409d40238d320026004802307320014384800900460e64002824d004e17ac019863905a615f40b283d10d720afc1d481a50ba100ce00480230bd608fc013809d073208142dd8457081e0c742098471092606bc13683d10a9d009e00482210ad1008e0118026806309cc1c4835e804f009c2f385090b52173c2b4823f0b76027418e8273071201ac050849b094a12843008459097a0864103835f016e05140d0402784420022011c707000900260028707001100760b6867c8013093434885eb05de15a411f8009004611c42218027003a01d2013c537027a1c0c2dd40238a6e078412981070222195c28d85e7003a08440b9815f0d02130a00ec1f30bce0d441c98371042600b428140098a6e15a411f81e1003a0024129401d8a6e00742b4823f03c2173c2d4850905de044408b802708ba117c25d84110062008c32b40318716078408b810b031e05f416f8422804f01d41c585690b9e16a40118027088212ec05a83a3074a0302013c3c50841008e0f9851b027a0524109854f00fe008a00ec5eb0a6e15a411f81e105de093c23884430876)))) (q (q (ReplayFast.packedGroup 6 0x6a436c40e385c202f202ac055017903760d880bc81ab0ea405e405780ae02f2068c19d0179033e0f680bc818706a40ba40bf8352069a02cc059017902be1d880bc815b0ecc05e40a1837a02f2048c16d0179022e0b880bc8103024424a407b833602f2001c003051901de1d2855680db1b3405e406b82de02f202dc21f003d0126033814e803700142c6401982ba02f2008c01b00220064133403582920e340ed82d70069007e00f83e70ad1008610a80490102033a00fc0050c41000e23f8002801b00342dc800d0d62160a006c00d0bb200343588588801b007c358801f001a03d405e802107d209dc2b3863d015a02bc17286e50dfa181a010c0210a660b5c2b3813f0bca076c0a48035874a149c3554021843a159a006c01f01ea01ac1f483e707ea008400680ef08fa1b1401a827f01aa03ec1b5836900c203ac02d807b00ee07f4113812d0331018612e83e6806b03bc362864f0602059400d806080430b8c26b400d818602f41da800d05c60c02006c39b073a0f9c1fa826d006a0a1c07580e9001a0474036825b04be028406e81a303a20f3c1ea86ff02f2022c16b8317062a0a2c09a85330526122c22480210a6901ae00f86b1014a02ac25a857103f204ac015401f817a03442a981010b2202fc00f858d01c601ac291401f87ce16441f0801e82030b8c08082fc81a302b4068830302030f9c1f0859081a302b406881010c0e1bfc1f383e10451040601783e9057e0dac14340f582fe0f9c00585908173091c1164051821a091405c8051067603d2050c1010141060618084d7030a084a01ec08b007905fe00483e6817b02f42a74141823e050205ec0bd07cd05ce38a800f02d70ae4043414f807e0f8a05ec0bd0a9d04fe10e8534822b0b9c030405f827e017a057c0af01dd041e088836e8103053c352406f823e044408a4049809201ba03cc6df032a06440ea81e302f6033c27681068087078c0218194806f01e4040803682d300142c440a186520282009c0950025059e355869f0b4d059636282770031058e002852281e707cc0794131826216240b0c323003d04c62a982ef0147028c1f3406380c604c20a9c0050b21000e00186c881bf000c06f41438006114a09cc0030c3104a600181e6824f000c248412180061ad2083c00308090416001842080a7000c029405f8006017a07bc0030d4d033e001862a816b02742ec40a980120faa051c3f5019d027e18e809f05ae16fc07b401383b6051c222801280ff02d400280a30152125c03f856a81a308842c840b5800a14f2007c2e30de1000e00780030ab6087c2e540b1863e04e2046c3a5011902861a18340810f0d3c0a940818252054a03cc12102a501c619e815280d30c840a9406787f2054a031c32502a500fe1938152802f049c0a9400b87e6054a004c3f702a5000e2e5800f001614ac2d680030b7a027438785c50222047c06881530012122c22c8415040e126430d813d028e144c08383710286150401686e28013002c29585ad000616f438785c501a2054c16385a68007002c29585ad009a000c1ed82c7058a0c8c1f183870012030414b4009801614ac001832302621714245845900121132001c0170006173a00bc5cb07f2003e002858480170014111858480070fd4002803f001616441fd80030a460c8c034400b8ae21644001800b07aa07ec0fc849706460b0a005c591000602d400783e707c2002c00f80710a7a163403180e30a45003e1f480b5000616440fe8511010201e41f383e10c4e0b0c00780b100ce021c1168231038e005a040c59100060c8c0a98113012a02042c88003003e16340a8820b08ae0f6c21a84b30142160a05ac2e3000502062c88003010208dc2b8851107ce0f8400f858d01c6148c03180bf0a7502062c880030a7a020436682e507ce0f841e4408180f20fa2005c0b507d2002c0404017820a092a007c017001e02c200ec0af0039057e1ed812b0c26036a0adc70d0cc9054e0a985e082af090c1dc867f042d055601c822c8043076c01041538bc60014358858a8273012c16c40db802e067403f80da80570b8c08d83d68017002c0154033801600ca038c00b00e101d6005807481f7002c26540f1801609aa036c00b0775019e00584cc80cb002c26c4061801609a201ec00b061d00e60058248806f002c03640158222047c1b84013846e04e2005c0fb0016141c01e8039064600da005c0150026002c030806700ca188c0028497090e141c10f848f01e21224387846a81e3141c01e810a81a303440784083810603c2034c06901e1013e02780f0829715ec078412f825e03c20a1c50301e1050631a80f082771bac07841378d7203c209ac18301e104c630f80f0825b0604078412b86ae03c2092c37701e1047e1c980f082370f740784117872a03c208ac37f01e104461a880f082170e0407840fb802a002c00980fb0446141a084c2bd0599026604c86f281f7001424b40f384b208b2078c0f10bd603cc1f340c58486031207cc0b90212031a07bc3310cb903ce1fa85e881e300142c740ef8d8a0a0c327801081c70e941c586c1098211240a381db0d56160a041c3510cb500ae06b80e90056015c26c4079810214f2037c1e30325007e037801f07e60f941d683a706d21234159401f80de0e6400f406f80de1c1c00f406f80de01e200fc079003e) (q (ReplayFast.packedGroup 6 0x2cc0048001003e003c04780ac80a7001c2ed4041800e176405e83e6800f0104003803f800a002a003c01b001e0c6c1778003071600240208001003e1a8413d827904c202740a68509000e11340ea81e3007d0106020801b001e0bbc00186470b71010600482ef000a01542f6800f0006014c00f85a300c20102029c00f05de000c00d838b063614142d2814d016a001c350844d03aa078c13c827b007f113c22b8601086a04140428138801f003c0028055007e176403383e70bb50106064809b01c2015c06980d7019612d201fc009000a015401f8053030e010400581c500350106048803e806f001401b8054807f007c00080368077010429b4021803600760a28142801f003c02f401780120fa400e80f10301003e0048037004200dc01f8067001e005a01bc17f0bd9003e2b8809500a6006c0a6800902fe17b42dd8067007e11341ed845500920b8c2b68411024a00ec35581d300b200dc12b800e80b30bec0b586f080a7014c0b1805302fe14da00bc01702e5014e002805502fe010611185ec80270294029400f80f60742006c31f0096046433b80b08007001402a80030a6a1ac429b4003800a0154111800500aa0024067801b0b4a14142ec85ed0b7215e403c801f013a000c2b8800d027a006c1c4800900d608e423481208007006c04e82d7071209cc18d80090cc20a5424d84a50942012c300805108121094022800305250036020809306f20fa41f3825d0071002600280550012087c00280550012016c033800f03b6006c0a4801f00de00fc00680130d56005c22080870be601f402c844c801b0034037c00f00de103402d80d080df016c06885ba80b7001402a800900b6006c007838b03b605241d285ff00de0036177800f00360e2c00483a50b760034060807280df003c00d814900de0b5c14e80770bb60284264406f801e006c1c580ab0b61003e007800500aa087c0044025800a01bc02a400f8012001402a806f0012001402a802505de007c007808c81a30024002805500ce0f9a012c00500aa0024007802480df088c29b4025800a0154004801f044602ac297400f84460092004c06f000a01542f680d10012003c1f540d18036028c0688149074a076c04040a1801a0282068c00500aa04fc03785ed05de028c00f808d801a006c0a883a5061501be2ec806f03b6006c2dc8149074a056a037c00500aa01e42ec85b90036007c0a8808d0982116403740bf800a087c02a40ab813a006c0a883a50bfa081a003c31b0d4209ec226868d08ae05f40bd84350826001c08680f680a702ac25a40078d5a001c0294079843a01e2056c5bb0036113422b842b0b4e0a2c2b640818bfe16e2037c01f016a081a02fc00500a90166047809a80ab008c2c8402580361204012401b8036179a026c31b009a01bc359808100bd006e00d83e707ea1792014c1f90051010605680588073035c02a8041007202ee06e822e814717941c485b8801f01a400740a1881e080a03ac2ab01ae03640aa823101be02fc36380e080171ac4005405580aa0102039c14d0bf615ca014c0d10196035c11840238b26002e0118169001601ca007c2e30052003a01ac31f009a025408987110cce01d421b8333095e0b6c081400b8262008c0b4816107ce002c2c1858d0002088401a852280df0c7402680ed0cbd008e17780230aa6028c2c9405980b20282011c02304220884000852301de02ec01182ef023e041c00a82bf0e55008e00082ef01ca0884109852303ee07d4077849701ce047c01180150b06042c34e83a104da0c74026828b0532122c21d84490992064c0bc83b700dd039e000852301de02ee2c680bb01cd039610680e504420ff42c68523000204f407780e7874a056c2c140e5844204f41ed800101ea047c088812f05160394031800b0b250396000852301de059c2c1404181ce0102071c0e900810386072804080ab0154020405780ae0102055c0ab0081037e0918040814b0294020405980b2010206bc0d70081034e069804081b707e407d4077871601da065c1f901b50326000810e803b07cc00e406f87b601ba05ec0050e4101f603e8108813703ac020409183fa089a03fc0050d3a1aa41c786b10b7501c61ed80ca807b01c401e832c80470f4c1b68281004501e62cf816280d709cc070400d846608dc0068040802f005c020c0410a3101160ab81290795010e0fa8354803b0b9400e4041800a1444358851a80630c7c21880cc804b0e242944021803e0006018821f0442000405e800502d2148c03f85110b02160a000c21f000a00c405e857f09e216241108523008204f4035801b0716000424d84a50942105422484bd00a2009403c8367078a0e8c06f4001806201ac00d80bd0716162409e831b09e215fc04884b9098203f40628051082a112403c8001008a026c02180070192008407f40918716162409e802506c501e618d857f00f201342c1407589aa1bb430d403181c60f9c1f08031041e1bfa018c0e307ce0f7c1f0803100ea03c4048403181c60f9c1ef80310256184a071c005043e164a00ec01d01b60452048c0e30426024408a40bd800a02f410f83e70b2502f60058067000a164a006c1a90019007600e80bc81f7057c05e40db81b602f207ac1a902ed00c601880bc817706a405d40a7814e02f2049c093017903660d480d881df) (ReplayFast.packedGroup 4 0x2e00e80250042002c007801d005601942b8402385ca01a401e4005800a008a000c043000100fe045800080330064000403b8282000201cc06d000100d6031800080630564000402982160002012c117000100860418000803b0444000401b826e000200bc11f00010056027800080270054000400f8c7a0002005c64d0001002606a8000800f02bc00040038506000602f8029000e004c00580090bb2000400f800f0006006c27d80350b61004e00b801f0026007401f800b001e0254056401d802e007c28280130016003c00d80350b71004e009803f0049004e0058017003e0254007811300be17b4282801b0026028c18f8021085a113c25580c7008e081c2f880b700390086007800905ae002c04a81130a0a0014300802109aa00c425b84b100960144212867900890086300800f05ae0c7c00580950226006c19983e9074200e42178433086e17cc21284af0132081c1e1810300420fbc05b82188073180400782d7063e002c04a81130036001400480c7019a03e405b804b008a133c22c8053040d005e00480010bda0b8c08d857103e6052c00b400b8016017a014c5a50d6216a2005c0090076002c02040138a52088c2dc400b849a15c41f3800b07d200a405380130072035c12d80bb01c5014e04b8126807700ec02985ed000e))) (q (ReplayFast.packedGroup 3 0x36400180d70062019400a802d004e038a003c0390bd9000e03a80d70171000602f80030002005c1fa8070800700040018007017e001411183a1002e0f6c024801f0a6e051c0ed85bb071e17fa003c003000202fc00e801b007600bc00380c3026600aa003c2230009000e00080050016001c00485710006088c1ed8017003a036c09d82670aba0042001c003007e004a005c017003a006c01d8019006601c41f0802b01121bfa000c5ed02a600040548023001d00062f6800b003a046c171802b00021b9402e800307d2193c007400b8bda00e400e8021001600c401581fb0ae1008600f853500fe051c0ed86790101) (q (ReplayFast.packedGroup 2 0x1c0018001000a088c014828b003e027428485a90a6e16ec1c785a7001a120c24580c5082a0132003c0010bb5000e01b85ed000217640a98003043a14d42dc85810ae2054c1f4800f01ae03cc1f340038ae216e40038001003e17b40a985d90a0a00240018535028e1aca004c237013d000e00083e9001e) (ReplayFast.packedGroup 1 0x6001400086b100050006000805f043e000a000c003000a000403380348003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2376024 : (runProg 5 (evenMask 217) (s2376024,get4 s2376024 0) p2376024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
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
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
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
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u63 (R u61 (R u57 Z3106 57) 61) 63)
  have u53 := (R u63 (R u61 (R u57 Z3116 57) 61) 63)
  have u45 := (R u63 (R u61 (R u57 Z3117 57) 61) 63)
  have u29 := (R u63 (R u61 (R u57 Z3118 57) 61) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2376024 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z1309 u25 25) u28 28),Z3319,(R u1 Z6 1)⟩,⟨Z387,Z1757,Z3651,Z387⟩,⟨(R u71 Z746 71),(R (R Z2168 u110 110) u122 122),Z3926,(R u71 Z746 71)⟩,⟨Z947,Z2644,Z4066,Z947⟩⟩,⟨⟨(R u1 Z38 1),(R u92 Z1435 92),Z3382,(R u1 Z38 1)⟩,⟨Z460,(R u101 Z1889 101),Z3712,Z460⟩,⟨Z794,(R u107 Z2250 107),(R Z3983 u29 29),Z794⟩,⟨Z1060,Z2753,Z4091,Z1060⟩⟩,⟨⟨(R u12 Z152 12),(R u63 Z1562 63),Z3509,(R u12 Z152 12)⟩,⟨(R u12 Z550 12),(R u101 Z1938 101),Z3783,(R u12 Z550 12)⟩,⟨Z869,(R Z2432 u127 127),Z4006,Z869⟩,⟨(R u7 Z1135 7),(R u56 Z2869 56),Z4118,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z319 71),(R u37 (R u1 Z1666 1) 37),Z3578,(R u71 Z319 71)⟩,⟨Z679,(R (R Z2060 u100 100) u120 120),Z3885,Z679⟩,⟨Z901,(R (R Z2563 u49 49) u58 58),Z4027,Z901⟩,⟨(R u56 Z1200 56),(R u92 Z3097 92),(R Z4150 u60 60),(R u56 Z1200 56)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1313 u25 25) u58 58),Z3327,(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z421 65),(R Z1762 u100 100),Z3658,(R u65 Z421 65)⟩,⟨(R u12 Z759 12),(R u107 Z2207 107),(R Z3935 u62 62),(R u12 Z759 12)⟩,⟨Z971,(R u56 Z2659 56),Z4070,Z971⟩⟩,⟨⟨(R u65 Z63 65),(R u92 (R (R Z1445 u76 76) u91 91) 92),Z3390,(R u65 Z63 65)⟩,⟨Z483,(R u101 Z1899 101),Z3749,Z483⟩,⟨Z804,(R u101 Z2317 101),(R Z3987 u100 100),Z804⟩,⟨Z1076,Z2786,(R Z4099 u62 62),Z1076⟩⟩,⟨⟨(R u12 Z158 12),Z1582,Z3515,(R u12 Z158 12)⟩,⟨(R (R u12 Z570 12) u28 28),(R u37 (R u7 Z1973 7) 37),Z3828,(R (R u12 Z570 12) u28 28)⟩,⟨Z877,(R Z2460 u64 64),Z4011,Z877⟩,⟨(R u71 Z1171 71),(R (R u56 Z2884 56) u64 64),(R Z4123 u51 51),(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z331 71),(R u101 (R u65 Z1703 65) 101),Z3604,(R u71 Z331 71)⟩,⟨(R (R Z703 u94 94) u110 110),(R u121 (R u107 Z2102 107) 121),Z3903,(R (R Z703 u94 94) u110 110)⟩,⟨Z905,Z2579,(R Z4032 u62 62),Z905⟩,⟨Z1209,(R (R (R (R Z3209 u94 94) u110 110) u122 122) u125 125),(R (R Z4159 u51 51) u60 60),Z1209⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u92 Z1328 92),Z3335,(R u65 Z23 65)⟩,⟨(R u12 Z444 12),Z1831,Z3665,(R u12 Z444 12)⟩,⟨(R u12 Z770 12),(R u107 Z2220 107),Z3965,(R u12 Z770 12)⟩,⟨(R Z994 u28 28),(R (R Z2671 u51 51) u60 60),(R Z4076 u60 60),(R Z994 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1498 u94 94) u125 125),Z3434,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z487 u76 76),(R u37 Z1910 37),Z3761,(R Z487 u76 76)⟩,⟨(R u65 Z843 65),Z2342,Z3992,(R u65 Z843 65)⟩,⟨Z1112,Z2798,(R Z4105 u100 100),Z1112⟩⟩,⟨⟨(R Z268 u5 5),(R (R Z1629 u28 28) u64 64),Z3564,(R Z268 u5 5)⟩,⟨Z628,(R u101 (R u71 Z1999 71) 101),Z3854,Z628⟩,⟨Z882,(R u121 Z2516 121),(R Z4018 u29 29),Z882⟩,⟨Z1177,(R u121 Z2942 121),(R Z4129 u62 62),Z1177⟩⟩,⟨⟨(R u7 Z339 7),Z1724,Z3616,(R u7 Z339 7)⟩,⟨(R u7 Z716 7),Z2135,Z3909,(R u7 Z716 7)⟩,⟨Z909,(R Z2591 u122 122),(R Z4054 u29 29),Z909⟩,⟨Z1222,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z1222,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),Z3352,(R u65 Z32 65)⟩,⟨(R u12 Z454 12),Z1842,Z3689,(R u12 Z454 12)⟩,⟨(R u12 Z776 12),Z2234,(R Z3977 u60 60),(R u12 Z776 12)⟩,⟨Z1019,Z2688,Z4085,Z1019⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1524 u29 29) u62 62),Z3443,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 (R u12 Z499 12) 27),(R u101 Z1932 101),Z3775,(R u27 (R u12 Z499 12) 27)⟩,⟨(R u65 Z856 65),Z2382,Z3999,(R u65 Z856 65)⟩,⟨(R Z1126 u94 94),(R u63 (R u56 Z2815 56) 63),(R (R Z4111 u60 60) u100 100),(R Z1126 u94 94)⟩⟩,⟨⟨Z293,(R u92 Z1639 92),Z3570,Z293⟩,⟨Z644,Z2029,Z3875,Z644⟩,⟨Z894,(R u121 Z2532 121),(R Z4022 u100 100),Z894⟩,⟨Z1193,(R u121 Z3027 121),(R Z4137 u60 60),Z1193⟩⟩,⟨⟨(R u71 Z362 71),Z1729,Z3620,(R u71 Z362 71)⟩,⟨(R u71 Z739 71),(R Z2143 u58 58),Z3920,(R u71 Z739 71)⟩,⟨Z917,Z2630,(R (R Z4060 u29 29) u51 51),Z917⟩,⟨(R u121 Z1279 121),Z3309,(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z1310 u25 25) u28 28) u58 58),Z3321,(R u1 Z7 1)⟩,⟨(R (R Z410 u25 25) u41 41),Z1758,Z3652,(R (R Z410 u25 25) u41 41)⟩,⟨(R u71 Z749 71),(R (R Z2169 u110 110) u122 122),Z3928,(R u71 Z749 71)⟩,⟨Z950,Z2645,(R Z4067 u100 100),Z950⟩⟩,⟨⟨(R u1 Z39 1),(R u92 Z1438 92),Z3384,(R u1 Z39 1)⟩,⟨Z472,(R u101 Z1891 101),Z3713,Z472⟩,⟨Z798,(R u107 Z2252 107),Z3984,Z798⟩,⟨Z1064,(R u56 Z2765 56),Z4092,Z1064⟩⟩,⟨⟨Z153,(R u63 (R u27 Z1571 27) 63),Z3510,Z153⟩,⟨(R u12 Z553 12),(R u101 Z1941 101),Z3795,(R u12 Z553 12)⟩,⟨Z871,Z2435,Z4007,Z871⟩,⟨(R u7 Z1148 7),(R (R u56 Z2880 56) u64 64),Z4119,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z322 71),(R u37 (R u1 Z1672 1) 37),Z3579,(R u71 Z322 71)⟩,⟨(R Z699 u94 94),(R u121 (R u107 Z2093 107) 121),Z3886,(R Z699 u94 94)⟩,⟨Z902,(R (R Z2565 u49 49) u58 58),Z4028,Z902⟩,⟨(R u56 Z1201 56),(R Z3099 u122 122),(R Z4151 u62 62),(R u56 Z1201 56)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R Z1314 u28 28) u58 58),Z3328,(R u65 Z19 65)⟩,⟨(R u65 Z424 65),Z1765,Z3660,(R u65 Z424 65)⟩,⟨(R u12 Z764 12),(R u107 Z2217 107),(R Z3936 u62 62),(R u12 Z764 12)⟩,⟨Z982,(R u56 Z2660 56),Z4072,Z982⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1495 u94 94) u125 125),Z3403,(R u65 Z68 65)⟩,⟨Z484,(R u101 Z1901 101),Z3758,Z484⟩,⟨(R Z809 u76 76),(R u101 Z2320 101),Z3988,(R Z809 u76 76)⟩,⟨Z1087,Z2788,(R Z4100 u62 62),Z1087⟩⟩,⟨⟨(R u12 Z159 12),(R (R Z1604 u91 91) u127 127),Z3531,(R u12 Z159 12)⟩,⟨(R (R u12 Z571 12) u28 28),(R u37 (R u7 Z1974 7) 37),Z3829,(R (R u12 Z571 12) u28 28)⟩,⟨Z878,(R Z2461 u64 64),(R Z4012 u51 51),Z878⟩,⟨(R u71 Z1172 71),(R (R u56 Z2885 56) u64 64),(R Z4126 u60 60),(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z332 71),(R u101 (R u65 Z1704 65) 101),Z3613,(R u71 Z332 71)⟩,⟨(R (R Z704 u94 94) u110 110),(R u121 (R u107 Z2106 107) 121),Z3904,(R (R Z704 u94 94) u110 110)⟩,⟨Z906,Z2586,(R Z4050 u29 29),Z906⟩,⟨Z1210,(R (R (R Z3210 u94 94) u110 110) u122 122),(R (R Z4160 u51 51) u62 62),Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1339 u94 94) u122 122),Z3337,(R u65 Z25 65)⟩,⟨Z450,Z1839,Z3666,Z450⟩,⟨(R u12 Z771 12),(R u107 Z2221 107),Z3969,(R u12 Z771 12)⟩,⟨(R Z995 u28 28),Z2675,(R Z4077 u62 62),(R Z995 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1511,Z3436,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z490 u76 76),(R u37 Z1912 37),Z3762,(R Z490 u76 76)⟩,⟨(R u65 Z845 65),Z2344,Z3993,(R u65 Z845 65)⟩,⟨Z1121,Z2799,(R Z4107 u100 100),Z1121⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1631 u28 28) u64 64),Z3566,(R Z269 u5 5)⟩,⟨Z631,(R u101 (R u71 Z2000 71) 101),Z3861,Z631⟩,⟨Z884,(R u121 Z2519 121),Z4019,Z884⟩,⟨Z1182,(R u121 Z2943 121),Z4133,Z1182⟩⟩,⟨⟨(R u7 Z340 7),Z1726,Z3617,(R u7 Z340 7)⟩,⟨(R u7 Z722 7),(R (R Z2138 u41 41) u58 58),Z3910,(R u7 Z722 7)⟩,⟨Z910,(R Z2593 u122 122),(R Z4056 u29 29),Z910⟩,⟨(R u121 Z1268 121),Z3302,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R u27 Z1366 27) u28 28) u59 59),Z3359,(R u65 Z33 65)⟩,⟨(R u12 Z455 12),Z1843,Z3707,(R u12 Z455 12)⟩,⟨(R u12 Z777 12),(R u12 Z2236 12),(R Z3978 u62 62),(R u12 Z777 12)⟩,⟨Z1051,(R u101 Z2729 101),Z4086,Z1051⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1525 u29 29) u62 62),Z3467,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z540 u76 76) u91 91),(R u101 Z1934 101),Z3776,(R (R Z540 u76 76) u91 91)⟩,⟨Z859,(R u63 Z2392 63),(R Z4001 u29 29),Z859⟩,⟨(R Z1127 u94 94),(R (R Z2856 u120 120) u127 127),(R (R Z4112 u62 62) u100 100),(R Z1127 u94 94)⟩⟩,⟨⟨(R Z296 u69 69),Z1642,Z3572,(R Z296 u69 69)⟩,⟨(R Z647 u69 69),(R u56 Z2030 56),Z3880,(R Z647 u69 69)⟩,⟨Z895,Z2557,Z4023,Z895⟩,⟨(R u56 Z1195 56),(R u121 (R u107 Z3028 107) 121),(R Z4138 u62 62),(R u56 Z1195 56)⟩⟩,⟨⟨(R u71 Z363 71),Z1732,Z3632,(R u71 Z363 71)⟩,⟨(R u71 Z740 71),(R (R Z2164 u110 110) u122 122),Z3921,(R u71 Z740 71)⟩,⟨(R u27 Z919 27),Z2636,(R (R Z4062 u29 29) u60 60),(R u27 Z919 27)⟩,⟨(R u121 Z1280 121),(R (R Z3314 u120 120) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z1311 u25 25) u28 28) u58 58),Z3322,(R u1 Z16 1)⟩,⟨(R u65 Z415 65),(R Z1760 u100 100),Z3654,(R u65 Z415 65)⟩,⟨(R u71 Z751 71),(R u107 Z2198 107),(R Z3933 u60 60),(R u71 Z751 71)⟩,⟨(R Z964 u91 91),Z2646,Z4068,(R Z964 u91 91)⟩⟩,⟨⟨(R u1 Z42 1),(R u92 (R (R Z1441 u76 76) u91 91) 92),Z3385,(R u1 Z42 1)⟩,⟨Z473,(R u101 Z1892 101),Z3715,Z473⟩,⟨Z799,(R u107 Z2255 107),Z3985,Z799⟩,⟨Z1067,(R u56 Z2766 56),(R Z4097 u60 60),Z1067⟩⟩,⟨⟨(R u12 Z155 12),(R u63 (R u27 Z1572 27) 63),Z3512,(R u12 Z155 12)⟩,⟨(R u12 Z557 12),(R u37 (R u7 Z1962 7) 37),Z3823,(R u12 Z557 12)⟩,⟨Z873,Z2437,Z4008,Z873⟩,⟨(R u71 Z1163 71),(R (R u56 Z2881 56) u64 64),Z4120,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z327 71),(R u101 (R u65 Z1692 65) 101),Z3599,(R u71 Z327 71)⟩,⟨(R (R Z701 u94 94) u110 110),(R u121 Z2096 121),Z3899,(R (R Z701 u94 94) u110 110)⟩,⟨Z903,(R (R Z2566 u49 49) u58 58),(R Z4029 u51 51),Z903⟩,⟨(R u56 Z1202 56),(R (R (R Z3205 u110 110) u122 122) u125 125),(R Z4155 u60 60),(R u56 Z1202 56)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u92 Z1316 92),Z3331,(R u65 Z21 65)⟩,⟨Z436,(R (R Z1791 u43 43) u51 51),Z3661,Z436⟩,⟨(R u12 Z765 12),(R u107 Z2218 107),Z3960,(R u12 Z765 12)⟩,⟨(R Z991 u28 28),Z2663,Z4073,(R Z991 u28 28)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1496 u94 94) u125 125),Z3432,(R u65 Z70 65)⟩,⟨Z485,(R u101 (R Z1904 u69 69) 101),Z3759,Z485⟩,⟨(R u1 Z814 1),(R (R Z2325 u110 110) u125 125),Z3989,(R u1 Z814 1)⟩,⟨Z1102,Z2796,(R Z4103 u100 100),Z1102⟩⟩,⟨⟨(R u12 Z161 12),Z1606,Z3545,(R u12 Z161 12)⟩,⟨(R (R u12 Z572 12) u28 28),(R u101 (R u71 Z1988 71) 101),Z3830,(R (R u12 Z572 12) u28 28)⟩,⟨Z879,(R Z2483 u110 110),(R Z4014 u60 60),Z879⟩,⟨(R u71 Z1174 71),(R u121 Z2937 121),(R Z4127 u60 60),(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1712,Z3614,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z710 7),(R u121 Z2109 121),(R Z3907 u29 29),(R u7 Z710 7)⟩,⟨Z907,(R Z2588 u122 122),(R Z4051 u29 29),Z907⟩,⟨Z1219,(R u63 (R u61 Z3225 61) 63),(R (R Z4165 u60 60) u62 62),Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u27 Z1358 27),Z3339,(R u65 Z26 65)⟩,⟨(R u12 Z452 12),Z1840,Z3670,(R u12 Z452 12)⟩,⟨Z774,(R u107 Z2222 107),Z3971,Z774⟩,⟨(R Z996 u28 28),Z2677,(R Z4079 u100 100),(R Z996 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1512,Z3437,(R u7 (R u1 Z100 1) 7)⟩,⟨Z493,(R u37 Z1913 37),Z3763,Z493⟩,⟨(R u65 Z847 65),(R (R Z2353 u45 45) u62 62),(R Z3996 u60 60),(R u65 Z847 65)⟩,⟨(R Z1123 u94 94),(R Z2802 u120 120),(R Z4108 u100 100),(R Z1123 u94 94)⟩⟩,⟨⟨Z287,(R (R Z1632 u28 28) u64 64),Z3568,Z287⟩,⟨Z632,(R u56 Z2025 56),Z3866,Z632⟩,⟨Z891,(R u121 Z2523 121),Z4020,Z891⟩,⟨(R u56 Z1189 56),(R u121 Z2944 121),Z4134,(R u56 Z1189 56)⟩⟩,⟨⟨(R u7 Z341 7),Z1727,Z3618,(R u7 Z341 7)⟩,⟨Z728,(R (R Z2140 u41 41) u58 58),Z3914,Z728⟩,⟨Z911,Z2623,(R Z4058 u29 29),Z911⟩,⟨(R u121 Z1270 121),Z3303,(R u121 Z1270 121),(R u121 Z1270 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u92 Z1431 92),Z3376,(R (R u65 Z34 65) u69 69)⟩,⟨(R u12 Z456 12),Z1844,Z3708,(R u12 Z456 12)⟩,⟨Z787,(R u12 Z2238 12),Z3980,Z787⟩,⟨Z1054,(R u101 Z2736 101),Z4089,Z1054⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1553,Z3500,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u12 Z547 12),(R u101 Z1935 101),Z3780,(R u12 Z547 12)⟩,⟨Z864,(R u107 Z2409 107),Z4002,Z864⟩,⟨(R Z1128 u94 94),(R u56 Z2863 56),Z4114,(R Z1128 u94 94)⟩⟩,⟨⟨(R u7 Z305 7),(R u92 Z1651 92),Z3574,(R u7 Z305 7)⟩,⟨(R Z651 u69 69),(R u56 Z2031 56),Z3881,(R Z651 u69 69)⟩,⟨Z897,Z2560,Z4024,Z897⟩,⟨(R u56 Z1197 56),(R u121 (R u107 Z3039 107) 121),Z4147,(R u56 Z1197 56)⟩⟩,⟨⟨(R u71 Z364 71),Z1735,Z3644,(R u71 Z364 71)⟩,⟨(R u71 Z742 71),(R (R Z2166 u110 110) u122 122),Z3922,(R u71 Z742 71)⟩,⟨(R u27 Z922 27),Z2641,(R (R Z4063 u29 29) u62 62),(R u27 Z922 27)⟩,⟨Z1288,(R (R Z3315 u120 120) u127 127),Z1288,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z1312 u25 25) u28 28) u58 58),Z3324,(R u1 Z17 1)⟩,⟨(R u65 Z418 65),(R Z1761 u100 100),Z3656,(R u65 Z418 65)⟩,⟨Z758,(R u107 Z2201 107),(R Z3934 u60 60),Z758⟩,⟨Z970,Z2647,Z4069,Z970⟩⟩,⟨⟨(R u1 Z45 1),(R u92 (R (R Z1444 u76 76) u91 91) 92),Z3386,(R u1 Z45 1)⟩,⟨Z476,(R u101 Z1898 101),Z3745,Z476⟩,⟨Z800,Z2261,Z3986,Z800⟩,⟨(R Z1072 u69 69),Z2784,(R Z4098 u60 60),(R Z1072 u69 69)⟩⟩,⟨⟨(R u12 Z156 12),Z1581,Z3514,(R u12 Z156 12)⟩,⟨(R (R u12 Z569 12) u28 28),(R u37 (R u7 Z1971 7) 37),Z3827,(R (R u12 Z569 12) u28 28)⟩,⟨Z875,(R Z2458 u64 64),Z4010,Z875⟩,⟨(R u71 Z1169 71),(R (R u56 Z2883 56) u64 64),Z4121,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z328 71),(R u101 (R u65 Z1698 65) 101),Z3602,(R u71 Z328 71)⟩,⟨(R (R Z702 u94 94) u110 110),(R u121 Z2100 121),Z3900,(R (R Z702 u94 94) u110 110)⟩,⟨Z904,(R Z2567 u58 58),(R Z4031 u60 60),Z904⟩,⟨Z1203,(R (R (R (R Z3207 u94 94) u110 110) u122 122) u125 125),(R Z4156 u62 62),Z1203⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u92 Z1317 92),Z3333,(R u65 Z22 65)⟩,⟨Z440,(R Z1814 u100 100),Z3663,Z440⟩,⟨Z768,(R u107 Z2219 107),Z3962,Z768⟩,⟨(R Z992 u28 28),(R u56 Z2666 56),(R Z4074 u51 51),(R Z992 u28 28)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1497 u94 94) u125 125),Z3433,(R u65 Z71 65)⟩,⟨Z486,Z1905,Z3760,Z486⟩,⟨(R u65 Z840 65),Z2340,Z3990,(R u65 Z840 65)⟩,⟨Z1108,Z2797,(R Z4104 u100 100),Z1108⟩⟩,⟨⟨Z164,(R (R Z1628 u28 28) u64 64),Z3563,Z164⟩,⟨(R (R (R Z623 u5 5) u29 29) u45 45),(R u101 (R u71 Z1997 71) 101),Z3832,(R (R (R Z623 u5 5) u29 29) u45 45)⟩,⟨Z880,(R Z2487 u110 110),(R Z4015 u62 62),Z880⟩,⟨(R u71 Z1175 71),(R u121 Z2938 121),(R Z4128 u62 62),(R u71 Z1175 71)⟩⟩,⟨⟨Z334,Z1723,Z3615,Z334⟩,⟨(R u7 Z713 7),Z2117,(R Z3908 u29 29),(R u7 Z713 7)⟩,⟨Z908,(R Z2589 u122 122),(R (R Z4053 u29 29) u100 100),Z908⟩,⟨Z1220,(R u63 Z3231 63),Z1220,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),Z3351,(R u65 Z31 65)⟩,⟨(R u12 Z453 12),Z1841,Z3675,(R u12 Z453 12)⟩,⟨(R u12 Z775 12),Z2223,Z3973,(R u12 Z775 12)⟩,⟨(R u92 Z998 92),Z2682,(R Z4080 u100 100),(R u92 Z998 92)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1517,Z3439,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 (R u12 Z496 12) 27),Z1931,Z3764,(R u27 (R u12 Z496 12) 27)⟩,⟨(R u65 Z849 65),(R (R Z2354 u45 45) u62 62),(R Z3997 u62 62),(R u65 Z849 65)⟩,⟨(R Z1124 u94 94),Z2806,(R (R Z4109 u51 51) u100 100),(R Z1124 u94 94)⟩⟩,⟨⟨Z290,(R u92 Z1638 92),Z3569,Z290⟩,⟨Z635,(R u56 Z2028 56),Z3868,Z635⟩,⟨Z892,(R u121 Z2529 121),Z4021,Z892⟩,⟨(R u56 Z1191 56),(R (R (R u121 Z2945 121) u122 122) u125 125),(R Z4135 u51 51),(R u56 Z1191 56)⟩⟩,⟨⟨(R u71 Z361 71),Z1728,Z3619,(R u71 Z361 71)⟩,⟨(R u71 Z736 71),(R (R Z2141 u41 41) u58 58),(R Z3916 u100 100),(R u71 Z736 71)⟩,⟨Z913,Z2626,(R Z4059 u29 29),Z913⟩,⟨(R u121 Z1271 121),Z3306,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨Z35,(R u92 Z1433 92),Z3380,Z35⟩,⟨Z459,(R (R (R u37 (R Z1888 u5 5) 37) u45 45) u53 53),Z3710,Z459⟩,⟨Z788,(R u12 Z2241 12),Z3981,Z788⟩,⟨Z1058,(R Z2748 u125 125),Z4090,Z1058⟩⟩,⟨⟨Z141,(R u63 (R u27 Z1560 27) 63),Z3508,Z141⟩,⟨(R u12 Z548 12),(R u101 Z1937 101),Z3782,(R u12 Z548 12)⟩,⟨Z866,(R u107 Z2421 107),Z4003,Z866⟩,⟨Z1129,(R u56 Z2866 56),Z4115,Z1129⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1652,Z3577,(R u7 (R Z317 u5 5) 7)⟩,⟨Z652,Z2033,Z3882,Z652⟩,⟨Z899,(R (R Z2562 u49 49) u58 58),Z4025,Z899⟩,⟨Z1199,(R u92 Z3085 92),(R Z4148 u51 51),Z1199⟩⟩,⟨⟨(R u71 Z368 71),Z1755,Z3645,(R u71 Z368 71)⟩,⟨(R u71 Z745 71),(R Z2167 u122 122),Z3925,(R u71 Z745 71)⟩,⟨(R Z940 u51 51),Z2642,Z4065,(R Z940 u51 51)⟩,⟨Z1305,Z3318,Z1305,Z1305⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2376024 ok2376024)
