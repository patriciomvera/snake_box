import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2479771 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178861) (lf 155653) (lf 155653)) (lf 1351717) (lf 468414498119122952) (lf 61029942616103)) (node (node (lf 647185) (lf 10469531676) (lf 647185) (lf 647185)) (lf 7449485359) (lf 14027432137) (lf 139104127590605)) (node (node (lf 954862087519223940) (lf 138551351017536) (lf 954862087519223940) (lf 954862087519223940)) (lf 135801968320663) (lf 1794139) (lf 16980599019)) (node (lf 1302559) (lf 4362592289) (lf 123710025195679) (lf 3211535))) (node (node (node (lf 9463472261) (lf 12080021511) (lf 9463472261) (lf 9463472261)) (lf 30239724199971) (lf 876621) (lf 9076870068535266394310)) (node (node (lf 1140957193) (lf 1597612) (lf 1140957193) (lf 1140957193)) (lf 1450033) (lf 102157552558725185994768402) (lf 9372022478413690945710)) (node (node (lf 118209782161559) (lf 16912449603) (lf 118209782161559) (lf 118209782161559)) (lf 12953526425) (lf 53332555816989) (lf 140754468946140)) (node (lf 12819095707) (lf 1597507) (lf 53332622934048) (lf 3260709))) (node (node (node (lf 1237127) (lf 14362402902) (lf 1237127) (lf 1237127)) (lf 15637815461) (lf 6241787981) (lf 15638241481)) (node (node (lf 7674638256168252833928) (lf 12080242740) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1581233) (lf 14564368581) (lf 1007715)) (node (node (lf 12416393367) (lf 15033172047) (lf 12416393367) (lf 12416393367)) (lf 173727132581916) (lf 139103322218715) (lf 9445881521099734106334)) (node (lf 35736342700049) (lf 55531042021381) (lf 1859683) (lf 3277119))) (node (node (node (lf 13490069641) (lf 10201096216) (lf 13490069641) (lf 13490069641)) (lf 15772016811) (lf 8707854109071898083468) (lf 68726792478821)) (node (node (lf 14295474323) (lf 117659958689846) (lf 14295474323) (lf 14295474323)) (lf 3557187621) (lf 9076798001593970114710) (lf 1728691)) (node (node (lf 14698143899) (lf 123159664394326) (lf 14698143899) (lf 14698143899)) (lf 12953575583) (lf 8265136760400524181660) (lf 1157564759124213952)) (node (lf 106113677893777) (lf 1630279) (lf 59930162274341) (lf 3342667)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (lf 1315106069256880132) (lf 128107668906183) (lf 495453140528414790)) (node (node (lf 9961593105864873607174) (lf 13892812828) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4058562945784431853606) (lf 15101206729) (lf 9298226494919463764140)) (node (node (lf 30238650343447) (lf 1597519) (lf 30238650343447) (lf 30238650343447)) (lf 9076626847213796245654) (lf 14967087323) (lf 17114816731)) (node (lf 6375612447) (lf 141300197744825) (lf 140202699612375) (lf 3326223))) (node (node (node (lf 1155205) (lf 12885426183) (lf 1155205) (lf 1155205)) (lf 10847144907794593103878) (lf 1695949) (lf 9076870068535266164902)) (node (node (lf 3288604689) (lf 14228488276) (lf 3288604689) (lf 3288604689)) (lf 106114751783085) (lf 14698602707) (lf 16040960177)) (node (node (lf 118209782210711) (lf 13422420040) (lf 118209782210711) (lf 118209782210711)) (lf 12013887643) (lf 68725987057749) (lf 69827243663455)) (node (lf 14966841503) (lf 811075) (lf 123710025212065) (lf 3227943))) (node (node (node (lf 13745036271621) (lf 15301927012) (lf 13745036271621) (lf 13745036271621)) (lf 1044936280432230564) (lf 7315628109) (lf 1925227)) (node (node (lf 5570224147) (lf 123157382692916) (lf 5570224147) (lf 5570224147)) (lf 3691421747) (lf 47834326425623) (lf 811059)) (node (node (lf 119307280507017) (lf 15435874383) (lf 119307280507017) (lf 119307280507017)) (lf 1564735) (lf 139103053766813) (lf 9445881518900173848766)) (node (lf 87045020344130017658339344) (lf 117111747322053) (lf 7181492323) (lf 3195205))) (node (node (node (lf 1207006482650996740) (lf 13892780056) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 130304007577771) (lf 778319) (lf 15906726117)) (node (node (lf 14295474329) (lf 138550679928886) (lf 14295474329) (lf 14295474329)) (lf 34638307680279) (lf 123709622509769) (lf 17114783927)) (node (node (lf 2214830107) (lf 139652339056726) (lf 2214830107) (lf 2214830107)) (lf 140200686117047) (lf 1826911) (lf 3227907)) (node (lf 123705863905425) (lf 98531217821735768159698950) (lf 486444291670442020) (lf 3227987)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (lf 12148056197) (lf 128107668906121) (lf 495452590436827174)) (node (node (lf 1695889) (lf 125354795368476) (lf 1695889) (lf 1695889)) (lf 16040468655) (lf 8265082710607389065360) (lf 69826438291503)) (node (node (lf 47832446984211) (lf 14362001475) (lf 47832446984211) (lf 47832446984211)) (lf 12416639157) (lf 14967070931) (lf 2072701)) (node (lf 6375596055) (lf 141300197695649) (lf 8265145767599913156766) (lf 3326231))) (node (node (node (lf 1613957) (lf 1597575) (lf 1613957) (lf 1613957)) (lf 1035927981531652230) (lf 1794255) (lf 57731273498697)) (node (node (lf 10805715085) (lf 15436447846) (lf 10805715085) (lf 10805715085)) (lf 12953460911) (lf 1744981) (lf 17248919761)) (node (node (lf 1253401) (lf 123158724870216) (lf 1253401) (lf 1253401)) (lf 137451705614490) (lf 68725987057693) (lf 69827176546398)) (node (lf 35736342749209) (lf 1859779) (lf 141302345474209) (lf 3244331))) (node (node (node (lf 9739988966106397196292) (lf 16912539772) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1044936280432214152) (lf 15906513101) (lf 16040960235)) (node (node (lf 1466515) (lf 139650057355316) (lf 1466515) (lf 1466515)) (lf 3691405331) (lf 51682885550102) (lf 2023651)) (node (node (lf 119309428072601) (lf 17046683727) (lf 119309428072601) (lf 119309428072601)) (lf 69823350956079) (lf 139103322218701) (lf 141304359002305)) (node (lf 106113677910173) (lf 117111478853765) (lf 15772459235) (lf 3227975))) (node (node (node (lf 112711552868493) (lf 125354526933016) (lf 112711552868493) (lf 112711552868493)) (lf 130303739076749) (lf 1827023) (lf 130307900350637)) (node (node (lf 12147990661) (lf 109964048269376) (lf 12147990661) (lf 12147990661)) (lf 34088551858198) (lf 123709622493337) (lf 1144050110474928310)) (node (node (lf 10805813403) (lf 139653010145376) (lf 10805813403) (lf 10805813403)) (lf 12819292319) (lf 53332690001951) (lf 3293443)) (node (lf 8265006124671624773776) (lf 8486466157489704943750) (lf 130307497435301) (lf 3277149)))) (node (node (node (node (lf 2483101701) (lf 10469212167) (lf 2483101701) (lf 2483101701)) (lf 125906229502117) (lf 8560262138234951729288) (lf 131407143526567)) (node (node (lf 1695903) (lf 12081004596) (lf 1695903) (lf 1695903)) (lf 12819226791) (lf 5704933395) (lf 17114718439)) (node (node (lf 100615582834835) (lf 15301640259) (lf 100615582834835) (lf 100615582834835)) (lf 12416639129) (lf 9224371956933029675162) (lf 68727664902236)) (node (lf 10805829783) (lf 1153027620231119008) (lf 53332690051105) (lf 3277089))) (node (node (node (lf 188423) (lf 1695879) (lf 188423) (lf 188423)) (lf 12416589991) (lf 1925339) (lf 15638257893)) (node (node (lf 14026940553) (lf 105565196386356) (lf 14026940553) (lf 14026940553)) (lf 106114751766673) (lf 5704925252) (lf 1071986469257216176)) (node (node (lf 17593863946248) (lf 14227767375) (lf 17593863946248) (lf 17593863946248)) (lf 4362510365) (lf 105180088500219139439820828) (lf 572024230268092478)) (node (lf 35736342732825) (lf 55531042054213) (lf 9445746397716005191840) (lf 3244349))) (node (node (node (lf 110511187370117) (lf 11543969816) (lf 110511187370117) (lf 110511187370117)) (lf 163834346455083) (lf 13758931085) (lf 15772442795)) (node (node (lf 10537345171) (lf 109963377180726) (lf 10537345171) (lf 10537345171)) (lf 1499315) (lf 8191327264458147414166) (lf 2056403)) (node (node (lf 10671595675) (lf 125358553464916) (lf 10671595675) (lf 10671595675)) (lf 11732417495893667069982) (lf 121510330736797) (lf 17249050849)) (node (lf 123708011454623) (lf 7822338331541218279556) (lf 57731139264549) (lf 3195211))) (node (node (node (lf 918820095555379332) (lf 11544002588) (lf 918820095555379332) (lf 918820095555379332)) (lf 1062946280693907596) (lf 53331750395921) (lf 15906676909)) (node (node (lf 810733705035399300) (lf 117660629778496) (lf 810733705035399300) (lf 810733705035399300)) (lf 135802505339063) (lf 1008925627905638552) (lf 8389615707)) (node (node (lf 14832345243) (lf 138553901154406) (lf 14832345243) (lf 14832345243)) (lf 140200551833775) (lf 105784551419033653416149022) (lf 3211529)) (node (lf 6644080675) (lf 57729259986953) (lf 1062975421309026468) (lf 3277151))))) (node (node (node (node (node (lf 286725) (lf 3309933) (lf 286725) (lf 286725)) (lf 55528894275619) (lf 468418346611163144) (lf 61029808365639)) (node (node (lf 385055) (lf 13087506460) (lf 385055) (lf 385055)) (lf 4228243495) (lf 15101206733) (lf 139104127590573)) (node (node (lf 954862087519273092) (lf 139650862661696) (lf 954862087519273092) (lf 954862087519273092)) (lf 7010591510958326464662) (lf 6376104027) (lf 16980599003)) (node (lf 2214846491) (lf 35738289045536) (lf 140202833862871) (lf 3244303))) (node (node (node (lf 1122437) (lf 12080701492) (lf 1122437) (lf 1122437)) (lf 56628540137507) (lf 745551) (lf 9076870068535266394278)) (node (node (lf 2214731785) (lf 13423181896) (lf 2214731785) (lf 2214731785)) (lf 167129056133136) (lf 14430150867) (lf 16040960233)) (node (node (lf 100615985488019) (lf 16913031292) (lf 100615985488019) (lf 100615985488019)) (lf 864792845495992472) (lf 68725718605909) (lf 139105000063196)) (node (lf 14966579355) (lf 565315) (lf 53332622835744) (lf 3309861))) (node (node (node (lf 1368199) (lf 15033171975) (lf 1368199) (lf 1368199)) (lf 12416491657) (lf 7315529805) (lf 1908965)) (node (node (lf 1204243) (lf 13893009460) (lf 1204243) (lf 1204243)) (lf 1450129) (lf 990910679573217476) (lf 1007699)) (node (node (lf 14563877015) (lf 15034081376) (lf 14563877015) (lf 14563877015)) (lf 1423205656265392156) (lf 123709890977949) (lf 9445881521099734106302)) (node (lf 53328528744465) (lf 97926090784102505085681668) (lf 6913040483) (lf 3326271))) (node (node (node (lf 13490135177) (lf 13087473688) (lf 13490135177) (lf 13490135177)) (lf 128654538801323) (lf 1695823) (lf 68726792429645)) (node (node (lf 14295670931) (lf 123157516910646) (lf 14295670931) (lf 14295670931)) (lf 3557179428) (lf 123709622509781) (lf 1126035161941164210)) (node (node (lf 14698111123) (lf 125358687682646) (lf 14698111123) (lf 14698111123)) (lf 17114341567) (lf 9298167940976811344028) (lf 3162371)) (node (lf 123705863938193) (lf 56630687899719) (lf 486445941139456068) (lf 3178833)))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 1204357) (lf 1204357)) (lf 12148121765) (lf 119310502125705) (lf 495453140528414758)) (node (node (lf 1187975) (lf 116558702215196) (lf 1187975) (lf 1187975)) (lf 11879702699) (lf 123709085524113) (lf 1957999)) (node (node (lf 47830836387863) (lf 1695939) (lf 47830836387863) (lf 47830836387863)) (lf 9076653869361651826838) (lf 14832853203) (lf 2089211)) (node (lf 2080595991) (lf 141300197744817) (lf 122610245099679) (lf 3211543))) (node (node (node (lf 11074117765) (lf 12886007872) (lf 11074117765) (lf 11074117765)) (lf 12282355879) (lf 1679555) (lf 9076870067985174806694)) (node (node (lf 5436088337) (lf 14362706006) (lf 5436088337) (lf 5436088337)) (lf 11879702701) (lf 14430134419) (lf 16040927441)) (node (node (lf 6715326495144419672198) (lf 13893173320) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16845725851) (lf 53332555767837) (lf 69827243663423)) (node (lf 8191210140627843104918) (lf 1614019) (lf 141302345490641) (lf 3309863))) (node (node (node (lf 40133315338245) (lf 15435874311) (lf 40133315338245) (lf 40133315338245)) (lf 1044931881714614408) (lf 3984911095072614285324) (lf 7449976939)) (node (node (lf 369322658980085779) (lf 125356405981236) (lf 369322658980085779) (lf 369322658980085779)) (lf 3557187619) (lf 51682885648454) (lf 679987)) (node (node (lf 10805780617) (lf 15436734566) (lf 10805780617) (lf 10805780617)) (lf 35738356211759) (lf 123709890928845) (lf 9408965512754617893054)) (node (lf 87046200935750735069642768) (lf 125907840344261) (lf 6913024035) (lf 3227973))) (node (node (node (lf 95117487743109) (lf 116558433779736) (lf 95117487743109) (lf 95117487743109)) (lf 95119232770189) (lf 909391) (lf 16980484331)) (node (node (lf 12147957893) (lf 139650191573046) (lf 12147957893) (lf 12147957893)) (lf 30239992635415) (lf 123709622509721) (lf 16577781975)) (node (node (lf 6241361947) (lf 125359358771296) (lf 6241361947) (lf 6241361947)) (lf 140200686117039) (lf 53332690034775) (lf 3252619)) (node (lf 123708011454617) (lf 127008023060679) (lf 486445941139210276) (lf 3277139)))) (node (node (node (node (lf 106662426886276) (lf 3219847) (lf 106662426886276) (lf 106662426886276)) (lf 15369412773) (lf 8560262142083443769540) (lf 131407277777095)) (node (node (lf 1302663) (lf 126454307012636) (lf 1302663) (lf 1302663)) (lf 11745452199) (lf 1728595) (lf 13503516619794991923246)) (node (node (lf 47832447049751) (lf 14362894422) (lf 47832447049751) (lf 47832447049751)) (lf 101717107974297) (lf 16846151899) (lf 8389615725)) (node (lf 6375858207) (lf 141300197630113) (lf 9371954918371161129118) (lf 3277083))) (node (node (node (lf 13221798021) (lf 13422878792) (lf 13221798021) (lf 13221798021)) (lf 11879637157) (lf 1925327) (lf 7047274569)) (node (node (lf 14026940557) (lf 16912842876) (lf 14026940557) (lf 14026940557)) (lf 12953460909) (lf 51132995625029) (lf 17248886961)) (node (node (lf 18143619768329) (lf 125357748158536) (lf 18143619768329) (lf 18143619768329)) (lf 137451705548954) (lf 68725718556749) (lf 69827176546366)) (node (lf 53328528793625) (lf 1613893) (lf 141302345441441) (lf 3178801))) (node (node (node (lf 9740205138888510980100) (lf 17046683655) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1400875) (lf 14027432077) (lf 15906726115)) (node (node (lf 1728659) (lf 105565330604086) (lf 1728659) (lf 1728659)) (lf 12282405043) (lf 122610110881991) (lf 2023635)) (node (node (lf 7969822190145161576584) (lf 17047347326) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 69823350956063) (lf 123709890863261) (lf 17249067233)) (node (lf 123705863954589) (lf 125907571875973) (lf 15772475619) (lf 3260743))) (node (node (node (lf 95118293049477) (lf 126454038577176) (lf 95118293049477) (lf 95118293049477)) (lf 792728653582860428) (lf 1958095) (lf 139104127639725)) (node (node (lf 14295474309) (lf 12885549120) (lf 14295474309) (lf 14295474309)) (lf 30239925518358) (lf 119311307448473) (lf 2056315)) (node (node (lf 88521223397517) (lf 126459138850916) (lf 88521223397517) (lf 88521223397517)) (lf 17114325175) (lf 69825498701855) (lf 3326211)) (node (lf 8265006124671624741008) (lf 1646665) (lf 1062977070778040516) (lf 3162463)))) (node (node (node (node (lf 4630585349) (lf 10470088732) (lf 4630585349) (lf 4630585349)) (lf 125905692565637) (lf 8560262142083443769480) (lf 135805726941383)) (node (node (lf 1695919) (lf 12215222326) (lf 1695919) (lf 1695919)) (lf 16040452263) (lf 6107619411) (lf 16040911023)) (node (node (lf 118207768879251) (lf 15302418532) (lf 118207768879251) (lf 118207768879251)) (lf 12953526453) (lf 1810525) (lf 141304224653533)) (node (lf 12819112095) (lf 1153027620231053472) (lf 53332689952801) (lf 3326241))) (node (node (node (lf 319495) (lf 14227767303) (lf 319495) (lf 319495)) (lf 11879637129) (lf 1053962173398220994) (lf 15638257865)) (node (node (lf 11879587985) (lf 12080144436) (lf 11879587985) (lf 11879587985)) (lf 12953460909) (lf 6174711876) (lf 1153052362329948336)) (node (node (lf 2147688456) (lf 14228774996) (lf 2147688456) (lf 2147688456)) (lf 8389140533) (lf 105181121531399715726917660) (lf 141304358756543)) (node (lf 53328528777241) (lf 46734143692805) (lf 9445746397716005126304) (lf 3277117))) (node (node (node (lf 13490004101) (lf 98966247473176) (lf 13490004101) (lf 13490004101)) (lf 11745468587) (lf 15906611405) (lf 16846250155)) (node (node (lf 12147957907) (lf 12214460470) (lf 12147957907) (lf 12147957907)) (lf 12282388627) (lf 9076798002144061571222) (lf 2056371)) (node (node (lf 10537361555) (lf 126458065109076) (lf 10537361555) (lf 10537361555)) (lf 11732696719620923834398) (lf 139103053717661) (lf 17249050817)) (node (lf 88521223381137) (lf 8412634141899923931268) (lf 59930162520101) (lf 3244363))) (node (node (node (lf 918828891648401540) (lf 98966515908636) (lf 918828891648401540) (lf 918828891648401540)) (lf 1062944631225090188) (lf 53331750363153) (lf 16980484301)) (node (node (lf 954848893111255172) (lf 123158187999296) (lf 954848893111255172) (lf 954848893111255172)) (lf 100617327796375) (lf 977398781112287384) (lf 8523833451)) (node (node (lf 121506572230797) (lf 139653412798566) (lf 121506572230797) (lf 121506572230797)) (lf 140200551833759) (lf 105785658223678075989245982) (lf 3326217)) (node (lf 2886000675) (lf 44535120437257) (lf 1062977070777794724) (lf 3318163))))) (node (node (node (node (node (lf 286739) (lf 3211631) (lf 286739) (lf 286739)) (lf 55528894275589) (lf 468418346611146760) (lf 61029808365607)) (node (node (lf 647199) (lf 109961632350236) (lf 647199) (lf 647199)) (lf 7449468967) (lf 123709085556881) (lf 130307497500845)) (node (node (lf 1237015) (lf 13423370312) (lf 1237015) (lf 1237015)) (lf 9076653869361651925158) (lf 6241869907) (lf 2072827)) (node (lf 2214846487) (lf 106115691389105) (lf 123710025162911) (lf 3260687))) (node (node (node (lf 11074084997) (lf 12214255623) (lf 11074084997) (lf 11074084997)) (lf 56628540203047) (lf 876623) (lf 8781695141208057757862)) (node (node (lf 3288473609) (lf 1409103) (lf 3288473609) (lf 3288473609)) (lf 167130062790672) (lf 14698586323) (lf 17248936173)) (node (node (lf 118208171532435) (lf 17046683715) (lf 118208171532435) (lf 118208171532435)) (lf 12819194011) (lf 51133398294557) (lf 140754468831452)) (node (lf 12819095703) (lf 581699) (lf 53332488618016) (lf 3326245))) (node (node (node (lf 1630343) (lf 15033491552) (lf 1630343) (lf 1630343)) (lf 15637880997) (lf 6241755205) (lf 15638241481)) (node (node (lf 1812127763) (lf 116560312827956) (lf 1812127763) (lf 1812127763)) (lf 12953460881) (lf 1761367) (lf 1007667)) (node (node (lf 88520954929289) (lf 15301640271) (lf 88520954929289) (lf 88520954929289)) (lf 173731159212060) (lf 139103053766869) (lf 9445881521099733975230)) (node (lf 53330676293657) (lf 97926681079912863791333380) (lf 7181475939) (lf 3350935))) (node (node (node (lf 7379382255801213173892) (lf 109961363914776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 97318390292645) (lf 663631) (lf 1639370194860933196)) (node (node (lf 10537345157) (lf 125356540198966) (lf 10537345157) (lf 10537345157)) (lf 101167217918116) (lf 119311441764553) (lf 17114783975)) (node (node (lf 981871590655615122) (lf 126458199326806) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115691372719) (lf 9298154428528259072156) (lf 3187075)) (node (lf 123708011454621) (lf 98530627489893313900199942) (lf 486445941139456036) (lf 3211601)))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 1597573) (lf 1597573)) (lf 11611185285) (lf 128106595147913) (lf 468430992672604198)) (node (node (lf 1302673) (lf 117658213859356) (lf 1302673) (lf 1302673)) (lf 11879702695) (lf 14027399313) (lf 69826438324327)) (node (node (lf 47832447000599) (lf 14227767363) (lf 47832447000599) (lf 47832447000599)) (lf 9076653868811560468630) (lf 16846135515) (lf 2056427)) (node (lf 6375596059) (lf 141300197744801) (lf 140202699612319) (lf 3227927))) (node (node (node (lf 13221601413) (lf 1597447) (lf 13221601413) (lf 13221601413)) (lf 15503581351) (lf 1794253) (lf 1908841)) (node (node (lf 5436219409) (lf 15033794656) (lf 5436219409) (lf 5436219409)) (lf 12953460911) (lf 14698569875) (lf 17248936113)) (node (node (lf 7895918115861830975622) (lf 116561655005256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 104465551409306) (lf 68725987057741) (lf 69827243532351)) (node (lf 1318945) (lf 1630403) (lf 141302345474265) (lf 3326247))) (node (node (node (lf 40133852209157) (lf 15436144742) (lf 40133852209157) (lf 40133852209157)) (lf 1044936279761125512) (lf 14027432133) (lf 7449960547)) (node (node (lf 1237139) (lf 126455917625396) (lf 1237139) (lf 1237139)) (lf 3557187603) (lf 51682885648406) (lf 67076786634802)) (node (node (lf 14563877001) (lf 16912449615) (lf 14563877001) (lf 14563877001)) (lf 35738356211743) (lf 139103322218709) (lf 17249067261)) (node (lf 87046201075363972919820304) (lf 112713432342661) (lf 106993846205060452603936802) (lf 3342661))) (node (node (node (lf 95118293082253) (lf 117657945423896) (lf 95118293082253) (lf 95118293082253)) (lf 130303739125925) (lf 1712335) (lf 15906726061)) (node (node (lf 14295441541) (lf 12885450816) (lf 14295441541) (lf 14295441541)) (lf 34638307581975) (lf 119311441666201) (lf 16577781943)) (node (node (lf 6241394717) (lf 126458870415456) (lf 6241394717) (lf 6241394717)) (lf 140200686117023) (lf 69825498701915) (lf 3260675)) (node (lf 123708011454609) (lf 7896134315035445444742) (lf 130307497681093) (lf 3342675)))) (node (node (node (node (lf 1089541) (lf 10200743943) (lf 1089541) (lf 1089541)) (lf 15369281669) (lf 7969930299079227113608) (lf 128108608413863)) (node (node (lf 1433735) (lf 138548935098396) (lf 1433735) (lf 1433735)) (lf 12819226795) (lf 5839167571) (lf 16040943847)) (node (node (lf 84023517438318590189256710) (lf 15033172035) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12953526455) (lf 14967070875) (lf 8389615709)) (node (lf 3468267126628559306774) (lf 869299194036617376) (lf 9371950412022486253726) (lf 3326235))) (node (node (node (lf 1105927) (lf 1695751) (lf 1105927) (lf 1105927)) (lf 11208532105) (lf 1794243) (lf 7047258185)) (node (node (lf 10805715081) (lf 17047060606) (lf 10805715081) (lf 10805715081)) (lf 11879686289) (lf 50583239802948) (lf 1153052362330144976)) (node (node (lf 2147688470) (lf 126457259802696) (lf 2147688470) (lf 2147688470)) (lf 137450900242586) (lf 51132995575837) (lf 69827176415294)) (node (lf 53330676293663) (lf 46734412161093) (lf 9445746397716005191888) (lf 3326257))) (node (node (node (lf 9731907717) (lf 17046757502) (lf 9731907717) (lf 9731907717)) (lf 58827026554915) (lf 14832738501) (lf 15906726059)) (node (node (lf 10403111059) (lf 12214362166) (lf 10403111059) (lf 10403111059)) (lf 1482931) (lf 135804653084887) (lf 2023603)) (node (node (lf 1269787) (lf 117661971955796) (lf 1269787) (lf 1269787)) (lf 69823216672815) (lf 139103322218653) (lf 17249067201)) (node (lf 106113677910169) (lf 125908377247941) (lf 1053968771944571074) (lf 3342663))) (node (node (node (lf 112711552835717) (lf 138548666662936) (lf 112711552835717) (lf 112711552835717)) (lf 1062946280693907620) (lf 1712209) (lf 16980484325)) (node (node (lf 14295670941) (lf 13893107776) (lf 14295670941) (lf 14295670941)) (lf 34088551759894) (lf 123709622395033) (lf 8523849851)) (node (node (lf 121506840682651) (lf 138553766936676) (lf 121506840682651) (lf 121506840682651)) (lf 17114325167) (lf 69825364451415) (lf 3350935)) (node (lf 2617548835) (lf 44535120453701) (lf 1062977070778040484) (lf 3211615)))) (node (node (node (node (lf 4630618117) (lf 1409031) (lf 4630618117) (lf 4630618117)) (lf 1026919682631049348) (lf 8560262142083443753096) (lf 135805726941351)) (node (node (lf 927837191354318982) (lf 12886310976) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040583343) (lf 5839151123) (lf 17114718383)) (node (node (lf 100615985504407) (lf 15435874371) (lf 100615985504407) (lf 100615985504407)) (lf 106115288703129) (lf 53332555817045) (lf 1153060609606910172)) (node (lf 14966595743) (lf 9445602264933327044768) (lf 53332622934096) (lf 3178789))) (node (node (node (lf 581639) (lf 14228185172) (lf 581639) (lf 581639)) (lf 15637880999) (lf 1679437) (lf 1908967)) (node (node (lf 14027071633) (lf 13087703092) (lf 14027071633) (lf 14027071633)) (lf 11879686289) (lf 121510330785989) (lf 1153052362061512880)) (node (node (lf 10805780631) (lf 14362001487) (lf 10805780631) (lf 10805780631)) (lf 8389140509) (lf 105181121517887267174711324) (lf 140204578824415)) (node (lf 53328528777233) (lf 55530236715013) (lf 9445746397715736690848) (lf 3309885))) (node (node (node (lf 10268844169) (lf 100065759117336) (lf 10268844169) (lf 10268844169)) (lf 129204361732267) (lf 14832738445) (lf 9224444023324234498218)) (node (node (lf 14295441555) (lf 13893025846) (lf 14295441555) (lf 14295441555)) (lf 1466515) (lf 9076770979996205891734) (lf 1859795)) (node (node (lf 14698127515) (lf 138552693194836) (lf 14698127515) (lf 14698127515)) (lf 12953575607) (lf 139103053652125) (lf 141304224555201)) (node (lf 106113677893785) (lf 8412670170696942895236) (lf 55531981545509) (lf 3260747))) (node (node (node (lf 253969) (lf 100066027552796) (lf 253969) (lf 253969)) (lf 1062946280693858444) (lf 12396576851988690042896) (lf 16980484269)) (node (node (lf 954862087519273106) (lf 125357211287616) (lf 954862087519273106) (lf 954862087519273106)) (lf 105015642742935) (lf 1008925627905540248) (lf 8523833435)) (node (node (lf 14832345229) (lf 139654889193596) (lf 14832345229) (lf 14832345229)) (lf 9371810785588483047582) (lf 123710025195735) (lf 3195149)) (node (lf 6644097059) (lf 468418346611163204) (lf 1892455) (lf 3342687))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3244399) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1315079680977813508) (lf 110514274869385) (lf 61029808136231)) (node (node (lf 647215) (lf 10469629980) (lf 647215) (lf 647215)) (lf 7449600047) (lf 14027432081) (lf 139104127393965)) (node (node (lf 30238247673875) (lf 1695811) (lf 30238247673875) (lf 30238247673875)) (lf 9076653869361651925142) (lf 4501428942933745877018) (lf 17114816747)) (node (lf 4228128799) (lf 106115691389089) (lf 140202833862815) (lf 3293455))) (node (node (node (lf 13221568645) (lf 12214919222) (lf 13221568645) (lf 13221568645)) (lf 10846928735012479320070) (lf 12175328519692063703106) (lf 9076843046387410583718)) (node (node (lf 5435957257) (lf 1695916) (lf 5435957257) (lf 5435957257)) (lf 11879702701) (lf 14295916691) (lf 16040960209)) (node (node (lf 118209782145171) (lf 17047249022) (lf 118209782145171) (lf 118209782145171)) (lf 16845889707) (lf 53332555767885) (lf 2089087)) (node (lf 14966579351) (lf 680003) (lf 123710025212113) (lf 3211559))) (node (node (node (lf 1122313) (lf 15301640199) (lf 1122313) (lf 1122313)) (lf 828759099600830600) (lf 7315497029) (lf 1908937)) (node (node (lf 3422740499) (lf 117659824472116) (lf 3422740499) (lf 3422740499)) (lf 1466419) (lf 52232641470487) (lf 811091)) (node (node (lf 119307817394327) (lf 15302516836) (lf 119307817394327) (lf 119307817394327)) (lf 173731159113756) (lf 121510733455517) (lf 9445881521099197104318)) (node (lf 53330676293649) (lf 97926681115943859833552900) (lf 6778806307) (lf 3178821))) (node (node (node (lf 1155085) (lf 10201194520) (lf 1155085) (lf 1155085)) (lf 97318390292621) (lf 647239) (lf 1639378441399517260)) (node (node (lf 12147990681) (lf 126456051843126) (lf 12147990681) (lf 12147990681)) (lf 1499191) (lf 119311441764505) (lf 17114783959)) (node (node (lf 1286173) (lf 138552827412566) (lf 1286173) (lf 1286173)) (lf 106115691372703) (lf 9298167940976408625308) (lf 3195139)) (node (lf 106113677861009) (lf 98531217785703672605851654) (lf 468429893160960036) (lf 3342673)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 15369347237) (lf 114912455598217) (lf 495453140528185382)) (node (node (lf 1433745) (lf 123155772080156) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 15101206673) (lf 69826438324271)) (node (node (lf 30238650327059) (lf 14228676692) (lf 30238650327059) (lf 30238650327059)) (lf 106115288719541) (lf 14832853147) (lf 2056411)) (node (lf 4228112407) (lf 141300197695665) (lf 140202699579551) (lf 3277079))) (node (node (node (lf 1351813) (lf 1105987) (lf 1351813) (lf 1351813)) (lf 15503646887) (lf 1925325) (lf 7047274597)) (node (node (lf 9731940489) (lf 15302230116) (lf 9731940489) (lf 9731940489)) (lf 1450159) (lf 8043744303020015894674) (lf 17248919785)) (node (node (lf 7896026202252887867526) (lf 117661166649416) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 137451705614506) (lf 53332555702301) (lf 69826438225983)) (node (lf 18144022470681) (lf 1728707) (lf 123709890961569) (lf 3195179))) (node (node (node (lf 40133852274697) (lf 16912449543) (lf 40133852274697) (lf 40133852274697)) (lf 1044936280432230536) (lf 14832771277) (lf 4501501009324950700074)) (node (node (lf 1269907) (lf 138550545711156) (lf 1269907) (lf 1269907)) (lf 3691405347) (lf 47834259308566) (lf 2056439)) (node (node (lf 14564139161) (lf 16913129596) (lf 14564139161) (lf 14564139161)) (lf 69823350956087) (lf 123709890928797) (lf 141304359002337)) (node (lf 88521357631641) (lf 125908377215173) (lf 15504023779) (lf 3211591))) (node (node (node (lf 112710479126669) (lf 123155503644696) (lf 112710479126669) (lf 112710479126669)) (lf 130303739125901) (lf 1695943) (lf 139104127639781)) (node (node (lf 14295670937) (lf 13087801408) (lf 14295670937) (lf 14295670937)) (lf 34088551858214) (lf 123709622493385) (lf 16577650871)) (node (node (lf 414348759850500108) (lf 138553498501216) (lf 414348759850500108) (lf 414348759850500108)) (lf 12819292335) (lf 69825498701911) (lf 3285391)) (node (lf 8264866511433774596240) (lf 8486430125394151096454) (lf 125909316706469) (lf 3244381)))) (node (node (node (node (lf 872488965) (lf 10201653272) (lf 872488965) (lf 872488965)) (lf 99517413499013) (lf 8560226109437932765320) (lf 131407143526599)) (node (node (lf 1433759) (lf 139648446742556) (lf 1433759) (lf 1433759)) (lf 16040452267) (lf 6107603027) (lf 17114718443)) (node (node (lf 84023517546408279781031942) (lf 15033983072) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106115288719513) (lf 14698569883) (lf 8389501021)) (node (lf 10805829787) (lf 1153027620231119024) (lf 1843297) (lf 3178785))) (node (node (node (lf 73735) (lf 1105999) (lf 73735) (lf 73735)) (lf 15637733541) (lf 1925315) (lf 15638257893)) (node (node (lf 11879456905) (lf 100067638165556) (lf 11879456905) (lf 11879456905)) (lf 1450157) (lf 6174711890) (lf 1153052362330144944)) (node (node (lf 1677901832) (lf 138551887888456) (lf 1677901832) (lf 1677901832)) (lf 1126004372394033306) (lf 68725718556701) (lf 69826371108926)) (node (lf 18143888220177) (lf 55530505183301) (lf 8302034753247350751392) (lf 3195197))) (node (node (node (lf 10268778629) (lf 85772107743256) (lf 10268778629) (lf 10268778629)) (lf 163830319898658) (lf 15906480325) (lf 16040943787)) (node (node (lf 14161240211) (lf 13087719478) (lf 14161240211) (lf 14161240211)) (lf 12148170899) (lf 9076798002144061571270) (lf 2056419)) (node (node (lf 1270064574955225115) (lf 123159530176596) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 69823216672799) (lf 139103053717709) (lf 141304358772929)) (node (lf 123705863954585) (lf 125908377182341) (lf 1876069) (lf 3162443))) (node (node (node (lf 112711552966797) (lf 139648178307096) (lf 112711552966797) (lf 112711552966797)) (lf 8707655931444491223180) (lf 53331750395977) (lf 15906676941)) (node (node (lf 14295670917) (lf 116561118134336) (lf 14295670917) (lf 14295670917)) (lf 101717107957927) (lf 1008925627905638600) (lf 8389615723)) (node (node (lf 10537361549) (lf 139653278580836) (lf 10537361549) (lf 10537361549)) (lf 17114325151) (lf 69825364418591) (lf 3178761)) (node (lf 3422855203) (lf 40136939708425) (lf 1044961022799544484) (lf 3244383)))) (node (node (node (node (lf 4630814725) (lf 1409159) (lf 4630814725) (lf 4630814725)) (lf 1368103) (lf 647245) (lf 131407143297191)) (node (node (lf 1187857) (lf 1409091) (lf 1187857) (lf 1187857)) (lf 8781505959783715651750) (lf 6107586579) (lf 140203773485287)) (node (node (lf 118208171548823) (lf 15436636262) (lf 118208171548823) (lf 118208171548823)) (lf 12416622745) (lf 68725987057755) (lf 140754468946156)) (node (lf 10671579287) (lf 1153027619828400288) (lf 436900847076114464) (lf 3227941))) (node (node (node (lf 1122439) (lf 14362001415) (lf 1122439) (lf 1122439)) (lf 11879620745) (lf 5436448837) (lf 15638257865)) (node (node (lf 14027202705) (lf 109963242962996) (lf 14027202705) (lf 14027202705)) (lf 12953460881) (lf 14832836821) (lf 1153051262549885104)) (node (node (lf 10268893321) (lf 14362992726) (lf 10268893321) (lf 10268893321)) (lf 8389042205) (lf 123709890978005) (lf 140203773386943)) (node (lf 53330676293661) (lf 55531042086981) (lf 9445746396616225063072) (lf 3326269))) (node (node (node (lf 110511187435657) (lf 105563317338136) (lf 110511187435657) (lf 110511187435657)) (lf 15772000427) (lf 15906480269) (lf 1941613)) (node (node (lf 12147990675) (lf 116560447045686) (lf 12147990675) (lf 12147990675)) (lf 1482805) (lf 9076798002144061472918) (lf 1859763)) (node (node (lf 10671579283) (lf 139652204838996) (lf 10671579283) (lf 10671579283)) (lf 12953575599) (lf 9298167940976811344076) (lf 17248821441)) (node (lf 123705863938201) (lf 8412670172895966150788) (lf 59930430971941) (lf 3293515))) (node (node (node (lf 385041) (lf 105563585773596) (lf 385041) (lf 385041)) (lf 3288719399) (lf 123709085556937) (lf 15906480301)) (node (node (lf 954862087250788484) (lf 126456722931776) (lf 954862087250788484) (lf 954862087250788484)) (lf 135802505322663) (lf 1008925627771322520) (lf 17114833147)) (node (lf 990879889489084556) (lf 1581121) (lf 140202833862875) (lf 3162383)) (node (lf 3615787041520735256611) (lf 360328107062231048) (lf 61029942616135) (lf 3342691))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25fe06d80eb0025 0x16824c0c3cf0985 0xbc24c1c5210ad6 0xd344c2c4cd0d96) (w 0x4a2b8c1130ae2 0x261e1318437886e 0x262631e822f049d 0xe6a4c5c2110025)) (q (w 0x74c04e498d83ca 0xc9413c498f83c6 0x264e10582e49323 0x1eca4cac20b04f9) (w 0x224151877f1022 0x266615b86b6932f 0x92a4cdc3770139 0x1dd43b9499d8172))) (q (q (w 0xb0c35e4773800e 0x8c4127499f891e 0x268e0f3839e9343 0x109c3b4880f0fb5) (w 0x269e1df89a5800e 0x26a6390851b096d 0x26ae2a085510875 0x1c7a4d6c2c905c5)) (q (w 0x41417849af8cea 0x1c3b587689363 0x1d9c40987808ed3 0x1afa3b5c0070112) (w 0x190c16182510172 0x26d625686e29367 0x9f24dbc31b072d 0x26ee16189b980da)))) (q (q (q (w 0x93a4dec48f0b75 0x17d24dfc2c300ba 0x26824e0c6790432 0xdb4160809d00ba) (w 0x128c27049a18642 0x7640f6809c9387 0x271e0cb809c938b 0x3024e4c15f0025)) (q (w 0x14c42d049cb80da 0x2243ba8788939b 0x1e2608681348eeb 0x1dda4e7c1590661) (w 0x224029877f1022 0x274e023813893a3 0x275616081d50739 0x275e24a8537096d))) (q (q (w 0x2724d0c3691341 0xb5417249d983d2 0x135a4eec21313b7 0x150c21d49df8946) (w 0x2cc35f49e18aa6 0x278e33c82bd04fa 0x136a4f2c55b0e45 0x15a439849e78946)) (q (w 0x27ae2b785a093d3 0x27b60cf80d50255 0x1b8a4f7c2d70025 0x6fc2d049f18e0a) (w 0x128c26e49f38a56 0x27de37f871e93eb 0x1f624fcc55b0e41 0x22421387811026))))) (q (q (q (q (w 0x27f60d1816493f7 0x9324ffc2c10d79 0x2806322831f0426 0x16fa501c2c10d6d) (w 0x7ac0a94a058eba 0x3740094a0789ea 0x20f449d809c9413 0x283636e84c29417)) (q (w 0x283e2e1862f0bcd 0x4a508c4890835 0xc8445c4a13921e 0x82c4574a15863e) (w 0xc841598246942f 0x1ebe40987ae9433 0x92a50dc52b0975 0x12e250ec20f0c8a))) (q (q (w 0xb0444e4a1f8926 0xc6c1234a21856e 0x136a511c2b30416 0x75c0a94a258dce) (w 0x12243af86be944f 0x28ae33c82bb1453 0xf7a516c4950971 0x28be20d8419089a)) (q (w 0xcc2518c67d0e3d 0x8741284a3386c6 0x28de50d88c4946b 0x22fa51cc2ad0139) (w 0x28ee482883312fe 0x28f6236846f0835 0x28fe156822b049d 0x272520c3650605)))) (q (q (q (w 0x29161478a438336 0xc2a523c2df1475 0x29041b2830b8daa 0xd8404e4a418456) (w 0x9d422f80789493 0xb4c172445f84e6 0x293616482ee9497 0x1062527c9ad11bd)) (q (w 0x4c528c3ab075a 0x295627980dd14a7 0x295e1b486e90e85 0x289a52cc7050661) (w 0x942513c8fb09ea 0x82c3238a5b9442 0x26b44694a5d9172 0x289a530c22b14bf))) (q (q (w 0x29841274a279436 0x23d4513809d054e 0x23da513ca5d1056 0x191c4158a2714aa) (w 0x29561e785f6944f 0x94252eca5f1429 0x2164530c2b30416 0x2172531c6470636)) (q (w 0x299e51f8a65935a 0xc1c534c6cf0661 0x299618a8a6494d7 0x29b64878a1b122d) (w 0x28dc4644a6f92fe 0x137251bc4f509e6 0x233a538c3eb0dd6 0xe0c19e834914b2)))))) (q (q (q (q (q (w 0x11bc1ef841494e7 0x1f4a53ac42908da 0x1a643a147d39012 0x29e637f871c94ef) (w 0x94253dc5190875 0x1afa53ec20b056e 0x1c7253fc2b70cfa 0x17d2540c65f0a36)) (q (w 0x296443a4a838cea 0x27bc1c1833d0692 0x17d2542c81710c6 0x173c2f94a878d06) (w 0x2a2e14a809c9513 0x4a546c3350662 0x2a461988a8f85ba 0x2a4e15b820f04a1))) (q (q (w 0x4a54ac33b1165 0xcec43a4a9781b2 0x2a6e115809c9533 0xc1a54ec1dd11ed) (w 0xdb404e4a9f86ba 0x28b44634aa186d6 0x13d42df4aa3918a 0x15540ef8aa58912)) (q (w 0x54c0748a9c954f 0x206c504888a953b 0x20f454b4aa99106 0x2aa454e84f3121e) (w 0x21d43828a90953b 0x218c1c1833b0692 0x1c0c21d4a91902e 0xb92555c7011553)))) (q (q (q (w 0x205c43189ef1316 0xdbc181498b81be 0xdcc1834aad8456 0x33c0eb8a8c955f) (w 0x12c450d81011192 0xcf446787051186 0x2ac6153809c951b 0x2a34559ca091189)) (q (w 0x2a3c51b8153117a 0x28de19c8823117a 0xcc419a819b1515 0x2a3606780129517) (w 0x2ad654781531516 0x13b44458a2d1119 0x1c1455a8ab789e6 0x206c441833b112a))) (q (q (w 0x28de51b887b1112 0x22f44118a8f14e5 0xce445e8823151a 0x2ae60cb8a8a94e7) (w 0x29cc43d89ad10f9 0x227251bca370632 0x1cd2539c89b153e 0x191c5284abb8ade)) (q (w 0x96c1af832c957b 0x1c1448081d5013a 0x2af45478ab5151a 0x24043828ab8956b) (w 0x286c4ae41f183e2 0xd7c197870512de 0x7c40ea809d04b6 0x7c45368a8e83e3))))) (q (q (q (q (w 0x7c655a84f509e6 0xd7c156875b072d 0x227445981d5013a 0xd7c52441f183e2) (w 0x289c15983951493 0x28843ad839e944f 0x7c4513889d1166 0x191c3ad8a7e83e3)) (q (w 0x11b445388f5129e 0x41451b833f03e2 0x6404f80a3014a 0x7c600a80470036) (w 0xacc513c647049d 0x7c4021882b103e 0x28c0528105146e 0x11c00d8019013e))) (q (q (w 0x286c55941f1802a 0x281c4648823117a 0x11c00d81051172 0x13b45514a6d802a) (w 0x28dc0f88a6c9547 0x27c05180a5020a 0x54023801b0032 0xc641908a5c83e3)) (q (w 0x2940828a3703e2 0x6c00c809f0146 0x21f20f8c015008e 0x7544d6809d1482) (w 0xc84444881b02a6 0x6c0238ab710fe 0x21ec082809f0032 0x11c00a8a3703e2)))) (q (q (q (w 0x28c04f80190036 0x29d20f8c105014a 0x2a5a51bca3d0c8a 0x26b44704a5d957a) (w 0x13b42798a4f145a 0x5641b88a6a949f 0x28b449f4a6d85b2 0x29b4505809d14eb)) (q (w 0x13b452782d9155a 0xcc2527ca5d09e6 0x1b5437786e706fa 0x12e4420849309ba) (w 0x2540498045145a 0x54c0748171107a 0x20f451688409567 0x2acc2798ab589da))) (q (q (w 0xcec52788510e0a 0x1c2c4be4a4f86fe 0xd3c1988ab38e0a 0x235c0094ab78692) (w 0xc6406c89ad157f 0x26b44134ac1949e 0x293e52783191582 0x272560c5290975)) (q (w 0x208c54b4ac382b2 0x7c45278ac5917a 0x6c00c809f020a 0x1d12527c015008e) (w 0x1d3c563c5830dce 0xc641908a5e9593 0x11c00a8a5c94bf 0x2b2e51688f894bb))))))) (q (q (q (q (q (q (w 0xe52566c1dd11ee 0x2b465248acf8582 0x266a53acacb14ea 0x2b3453a499b86ea) (w 0x13b42798167153a 0x6c04f810514ba 0x6452f8015008e 0x3a455a815294bb)) (q (w 0x2974415832103ba 0x2976082801b008e 0x7740748aa302a5 0x293c52e8a151172) (w 0x41400d804703e2 0x24144198a9683e3 0x271a527c339110a 0xcbc198839504b6))) (q (q (w 0x24dc45187050566 0x24145478a49067e 0x23c419088331256 0x7741908ad0938f) (w 0x293c47889c7110a 0x7c44958833117e 0x7c6025809f002a 0x2a2a4e3c90b146d)) (q (w 0xb543828ab902ca 0xcf44bf84351246 0x28de18f80db02a6 0x28dc527c88312fd) (w 0x297610589da946f 0x544e38a37103e 0x7c418f80ef013e 0xc1a4e3c047020a)))) (q (q (q (w 0x286c4224a378dd2 0x293a52fc81b107a 0x271c27a8a5f14de 0x271e0f880ef0036) (w 0x271a487c90f12fd 0x12c52381f101ce 0x18fc47f49c783e2 0x29be55e897e94bf)) (q (w 0x2112527ca1b149d 0x20ac41e8a1b140e 0x13d45374a079036 0x29bc48b897e94df) (w 0x25fc527890e92ff 0xc7c0778a0701de 0x7c44e380e7148e 0x414025801b008e))) (q (q (w 0x243e1b7832e83e3 0x27412d89ad10ba 0x2a3c3828a9102b2 0x215c19d887510b2) (w 0x21a440b88630672 0x271e3ec842692ff 0x1c8c28c86870875 0x97c04e89ab0352)) (q (w 0x2a34198833504b6 0x21bc38280fb01a6 0x21a442b8a1b10b2 0x12c440b886313de) (w 0x281e06f801293df 0x27ba523c7590e41 0x216c40b8863140e 0x28c052801b12fe))))) (q (q (q (q (w 0x7c400a8019013e 0x2a3454249ef8092 0x3d4431881710ae 0x25fc42d89ef10d6) (w 0x6404f80a3014a 0x27be02481f1002a 0x21d419e8a0710ad 0x544bf885b13de)) (q (w 0x294051809f0032 0x1240f8881710c6 0x27264e4809c92ff 0x8c44f7c3eb09c1) (w 0x21b41ca83670352 0x299c04e8a2d03a2 0x281e4348817049e 0x281c37786eb0461))) (q (q (w 0x299c5168a1f10da 0x281e40b82b3049e 0xc1a4fbc75113ed 0x3840094a1f8dde) (w 0x2722527c81710c6 0x1c14197833104b6 0x218c42c8a8f1492 0x25fc42f8869102e)) (q (w 0x1240f88015013e 0xcfc531885a9393 0x293c503886a94c7 0x216c531885710b2) (w 0x217c4e4887514ca 0x414025886512fe 0x11c00d8019013e 0x1240f8885b002a)))) (q (q (q (w 0x293e1e785f2940f 0x12c4328647140d 0x2982503c04903e2 0xa641274a618636) (w 0x281c18d898a94cb 0x21d442f8a6310ae 0x54023897f1392 0x1240f8804b10ca)) (q (w 0x12e12d8ac28093 0xcc20f8c25b121d 0x274487c15906e2 0x124c26d497f83e2) (w 0x272634687309317 0x1af2503c7591461 0x1cd2531c69d055e 0x12542664a678d8a))) (q (q (w 0x68c28a859294df 0x192c32685e294eb 0x2940518382950b 0x19ac33d8aa89517) (w 0xfb2546c7250e42 0x1d9a548c3f10c7e 0x88c3b54a9d9026 0xbc41778111044a)) (q (w 0x2aa62e185e49547 0x1d963b287d7084d 0xa4605d82910139 0xe7255ac48d0139) (w 0xb1451c4abd8642 0x2b0e32386be9473 0x1d0a53bc6ff14ed 0xf4420c4acb8dae)))))) (q (q (q (q (q (w 0x17442f9405980b2 0x272568c669159b 0x12a426b4ad3855e 0xd8c3a14ad58afa) (w 0x2b6608f84da95af 0x2b6e10a83d70bed 0x27256ec3d50985 0x2b860ce8adf8176)) (q (w 0x1f02571c2150499 0x2af23e0c7851012 0x59255ec1e7057e 0x2b9e0678ae58a1e) (w 0x2ba622d86550875 0x2bae16c835d0661 0x2a3438f84551555 0x1c3c0cf8164951b))) (q (q (w 0xbca555c32f065a 0xc22576c0390076 0x75c4ec4aef8242 0x115c01383d893b3) (w 0x85412685f50bee 0x97c13d4af195b6 0x2bd6082813495e7 0x1c7257bc3d30bed)) (q (w 0x26ae36b85d11356 0x183257cc07704f9 0x1dbc3ee4afb843e 0x1f763f8876f884e) (w 0x91a57ec75912e1 0xc641834aff828a 0x18e42fa4b018242 0x2c161d984ba9607)))) (q (q (q (w 0x28b2583c3b90975 0x1b1c25c4b098772 0x14ac5834b0b8bce 0x2c3e0e28134961b) (w 0x1372588c5990269 0x170c2f14b138242 0x2c5e24a84b4962b 0xc223edc7db084d)) (q (w 0xc6c1724b19824e 0x125425b4b1b8426 0x2c7e1178304963b 0x1822590c68715f1) (w 0x1e040444b238b86 0x2c9634586ba8f03 0x272593c1bb0b49 0x1832594c2b90552))) (q (q (w 0x4341784b2b87c6 0x1c34387843a965b 0x2cc62b484e0965f 0xb8c599c6cb096d) (w 0x2c561dc8b14966b 0x2cde08481070ed5 0x12da59cc6c3096d 0x18c20c4b3b8a52)) (q (w 0x2cfe1dc84b8967b 0x290254bc0e5152d 0x8041234b4195ea 0x2d0e09d82e3008e) (w 0x13825a2c70d15d5 0x1ae2205c4db0816 0xa645214b478cae 0x100a521c309060e))))) (q (q (q (q (w 0x1b4c2614b4988f6 0x2d3616482f29697 0x240a5a7c65f0e45 0x1f842134b518676) (w 0x2d4e023813a8fc3 0x1925aac45d00f1 0x52e05a80230296 0x137426f84a90b25)) (q (w 0x290618a8a4096af 0x1c8438f850b15d1 0x1882574c6d9075e 0x93a5acc6e50d32) (w 0x203c3e54b5b80c6 0x20443b180068f97 0x2d7e37a873496bb 0x15ae24d856b0995))) (q (q (w 0x2d861618061049d 0x17d25b1c2011359 0x195c1314b65842a 0x173c2e886a096cf) (w 0x4142b484da96d3 0x2db62e78b5896d7 0x2b8a5b7c10509b5 0x10b42b14ae380b6)) (q (w 0x19042f945638ace 0x190422784908acf 0x27434e86b70d76 0x2dce36184b496e3) (w 0xe725bac2d90661 0x11b435e4b7786c6 0x17442fa4b7988e6 0x2dee32186698cd2)))) (q (q (q (w 0x1d1a5bec321073d 0x3023a3c7490d9e 0xf8c267474980ba 0xafc1cf4b7f892a) (w 0x2e0e09081529703 0xdee1bc837b0139 0x28e455085870e8d 0xeac1d68412970b)) (q (w 0xd9c1b2809c970f 0x2e2e34589e89713 0x2e3622a844f0825 0x135a5c7c1050999) (w 0x158a5c8c50b0a12 0x10ea5c9c1dd03d6 0x1af435f845b0ca2 0x2e5e1158304972b))) (q (q (w 0x8045ccc6430bf5 0xc1408e8a9a9737 0xd741ca4a9b860e 0x2e7e59c8718973b) (w 0x136a5d0c65f0a36 0x1b0c38c4ba38236 0x12ec25b85e1174b 0x2a3c19a4ba7935a)) (q (w 0x9ea0bdc07302f6 0x17ea5d4c073041a 0x2e9c25d88fd0766 0x10ea5d5c9ad0402) (w 0x146c5d54bad8e1a 0x2e8632388d31742 0x2a845b881d10735 0x12342b1884512e2)))))))) (q (q (q (q (q (q (q (w 0x190435f8b791456 0x106a5b8c2bb0cf2 0x1a743a34bab808e 0x16a40f689c51542) (w 0x2ec63238b94975f 0x2de25d9c0610181 0x15925dac2bb0c8e 0x6b41cd4bb782ce)) (q (w 0x229c4508bb09773 0x2ec41628b849763 0x22842a189e10d2e 0x2e1624488a7103e) (w 0x2ec631d86990d79 0x22425ddc3630735 0x1c641b185e1131a 0x12dc25d833f0d86))) (q (q (w 0x1c9c5b8851b166a 0xaec38884b10b2e 0xcfc43c498d8ebe 0x1d7c4c68b8516e3) (w 0x2e161a4839a931b 0x15a42c287351472 0x2c7445584e90b7a 0x146c19f887903ca)) (q (w 0x229c40f84890ebe 0x2ef64c688b50dea 0x18645dfca8f0dc5 0x10d4285850d0c3a) (w 0x9c403585650496 0x18435080c100da 0x116c045808f03da 0x2e1c1ef841c84e3)))) (q (q (q (w 0x185c30d8bbe8acb 0x2e541f8850b0a1a 0x185e35e83ad008a 0x105a1efc3ab07bd) (w 0x159427483df0c2e 0x191c35f845b0962 0x29240d545658912 0x2742de84e9025e)) (q (w 0x142414d8321138a 0x2e5412582510a1e 0x2c004800d041a 0x28ac33682710aca) (w 0x2ed432386bf0d7a 0x12c43af84890576 0x29241cd412f8e22 0xa5c19945658b5e))) (q (q (w 0x14242de89c5053a 0x2e1c5ca850d0a1e 0x12243af86bd0aca 0x19b4138812f007e) (w 0x122432386bf0d7a 0x12c43af8bb50576 0x2e1c5ca412f8e22 0x2d7c42a8a4884e3)) (q (w 0x4bc5de45658692 0x12344e5412f931a 0x143428783308b5f 0x18661f084168c2f) (w 0x1c6230dc45b0abd 0x1b0c4c6c27d0cbe 0x5f459a84b70402 0x1b6c19649cb8a36))))) (q (q (q (q (w 0x272c2b143338666 0x2d62515c7110962 0x2cd2565c6991596 0xaec5154b878402) (w 0x19042fd412f825e 0x1c6432f85e1115e 0x12dc25d86c30766 0x4bc44d89ad0402)) (q (w 0x20243c2412f8a36 0x1f063e080888f0b 0xc841ca435b86b6 0x1bac1f584de972b) (w 0x136436984de976b 0x137e106827289b3 0x2ef6008800d01fd 0x1ada097c12f1741))) (q (q (w 0x83c2fd4ba18d16 0x28845154bbf8cf2 0x1dfc40887969457 0x72604481c90f2f) (w 0x2f06420856909b1 0x2f0e2ce83f50995 0x93a3cbc7970111 0x190c177805d043e)) (q (w 0xc841ca83491492 0x1b545b38742978b 0x28e40ac83330662 0x1c2c1b182b10eaa) (w 0x2f2632f8b98978f 0x22bc59d86c30e32 0xecc4d68201174e 0x28ac456889b0976)))) (q (q (q (w 0x19b413d4a2b8a36 0x97c386817b170e 0x20ac19f887f13c2 0x28ac28d88ef11ea) (w 0x9ee15989ca82f7 0x27862bb857513f5 0xee438c8bc91121 0x12ec10086c30766)) (q (w 0xcfc4428b35096e 0x146c097817b04f6 0x5ee1b18746825f 0x2eea13dc6d5065d) (w 0x123c5924b87978e 0xe6c1a48a490e66 0x1c6432f8a210ebe 0x146c5c388b50dea))) (q (q (w 0x1d7c45381e5103e 0x28ae097889d1456 0x194432a827b0e85 0x28ac5b8427b8e1a) (w 0x19e42fd412f825e 0x272e51089ca9457 0x1d0a592c3150729 0x97c1974bc78d2e)) (q (w 0xb645e5c70d1793 0x2f3e1ae8b24979b 0xb6402080430605 0x2f4e19f887e97a3) (w 0x16c41cb4bd59396 0x12c42b18315072a 0xc322b1c35d0e22 0x10402188550dd2)))))) (q (q (q (q (q (w 0x116c22e82788b63 0x1434284874497af 0x2f6e36d874497b3 0x2f763778129060d) (w 0x272c5ea82b30ac5 0xc541cb4563825e 0xc5c1ca49cb86ba 0x1c442588b9317ab)) (q (w 0x2d0404e4b9386ba 0xe540d681e103a2 0x15a426b4b41862a 0x2e4c5a0885897bf) (w 0xb041ae88a7103e 0x4845394b4196e2 0x227418b82e70dde 0x2d0444e4a7385b2))) (q (q (w 0x16e2097c12f0ac6 0xc941394563829e 0x20125b8c17f1683 0x109c34987d91026) (w 0x2a3c5978334900b 0x5fc03b826700e6 0x272597c19b0342 0x12d2597cb2f056a)) (q (w 0x17c2d74b938766 0x2f86386832e8b5f 0x12e0bf804b04e5 0xccc197815d1759) (w 0x2eb6039826f151e 0x2a5a558c2bd1561 0x8a25f1c82b11de 0x1ea43ec84270d1a)))) (q (q (q (w 0x1fdc3fa880f1026 0x7d429185330af2 0x97c53d47d9850a 0x124c13a8325064e) (w 0xc9e38c84b70cbe 0x15a419385290fb1 0x240c37a873316be 0x2dc403b806d1336)) (q (w 0xbc44d681090402 0x20a40978b2d05de 0x23d447988ed11de 0x217c1a482c91056) (w 0xbbc10f8b42864f 0x217c19381ad0592 0xa3c59743278692 0x23d4477812f064e))) (q (q (w 0x1c3c198428f9056 0x4c21d8a8f02b6 0x2be413e825f00e6 0x1144060432784ea) (w 0x195407f843b0046 0x5fc139815d02b6 0x1dc5d6404b8096 0x14a45d28b3a94f7)) (q (w 0x96c4c788fb151f 0x197c53d82730096 0xb7c4d68201064e 0x23d4477812f0962) (w 0xa3e14782b71056 0x160c24484e90b69 0x2f8c191828e965f 0xa3e5e988d305be))))) (q (q (q (q (w 0x20ac4778a9717a5 0x20444008664952f 0x1e72332c4270fae 0x1c10487631022) (w 0xbc0ad80fe8ec7 0x1b45b887d782fe 0xdbc1b8809d1003 0x23d409784b105be)) (q (w 0x2d0e54b828f1056 0x12e1938a7b0095 0x9ac21d815d0659 0x2f3402587d700ee) (w 0x49c183426b85b2 0x21fc5a1826a8faf 0x4bc25882df067e 0xa3c41588f511de))) (q (q (w 0x8044c6426b952e 0x2c447d8529166a 0x240c04e898f0dea 0x20ac47a837306de) (w 0x66c19f887f051e 0x1bd438c498d84d6 0x1c2c0b8833094f7 0xc9c32f8a7b1206)) (q (w 0x23d44778b350402 0x263416c826b1056 0xc9e147833f10fe 0x9e254bc6c90bc9) (w 0x10ec0b98b438cfe 0x25fc12d870f065a 0x14a447d81e3131e 0x23bc16c8bcd064e)))) (q (q (q (w 0x9ac147882b11ea 0x9ae4c6833f10fe 0x2912147c6d70c45 0x288413543278176) (w 0x1d24358839e84d7 0x14a459a432d8642 0x5fc19689908e93 0xff2196ca4900da)) (q (w 0x4bc196498d8772 0x8043a4432d84d6 0x2dc62948718948b 0xd5c178819116bd) (w 0x9ac1968b94974b 0x2e7618b8b9c865b 0x9243218ba7128d 0xe541a482ef043e))) (q (q (w 0x14a4164832116c6 0x1d7c2dd4bad9286 0x11b42388bad17a7 0x2eb45ce88dc975b) (w 0xcb6135812f065a 0x12a400c8011491 0xb7c5de82df16c6 0x29140254bad8962)) (q (w 0x12c416f88d711c6 0x12c416f8801175a 0x235e02a82468097 0xcb4135812f0095) (w 0x29163af839a8097 0x4bc25882df1002 0x12e025832d04d6 0xa7a196c767000d))))))) (q (q (q (q (q (q (w 0x1b442fc4767845a 0x4c06684e11003 0x178413e894700e6 0xecc5b8893f0cbe) (w 0x12ec24986c3092a 0x242c23885291676 0x2f4a5d6c20108de 0x2eb44a1847108da)) (q (w 0x2374135812f135a 0x1f64399404b8096 0xd2459682ef16be 0x12c5e7826a8fb3) (w 0x1f063e083588097 0x2eb6374870b0e95 0x22425ddc7551775 0x223c5e28529174e))) (q (q (w 0xb24190839f0ebe 0x1c54e878a974f 0x1e163c28088953b 0x1d7c4474bbd8f1e) (w 0x21f419f8ba6978b 0xfac59e4ba7867e 0x12c5d3826a967b 0xe6a5cec26b173a)) (q (w 0x14a4447875f0fb2 0xb2444388811032 0x2e6444847d98dea 0x12ec32f83b30bc2) (w 0x225c5d287d914f6 0x804164833f1776 0x13323ecc857135a 0x2e9e24a8ba5821a)))) (q (q (q (w 0x2f4e37583eb0c41 0x12c1358b9d0fb1 0x12c19f887d067e 0x2222135c26b179e) (w 0x12e025826b067e 0x1d5c135c5830b71 0x2e762e1860a8fb3 0x2f3e1b487550739)) (q (w 0x29d24f6c04113d9 0x5e45734a7588e2 0x52e01f814a95cf 0xfba5b3c29716cd) (w 0x11cc35043ef875a 0xfb61d683ec8d43 0x16421f8c3ad07e1 0x11c42ca459188e2))) (q (q (w 0x17561d885d48b2b 0xf6a1eec3ab07b9 0xebc25743db8756 0x164e2388592895f) (w 0x8c25f2c0430461 0x10409542318526 0x4b6020812c8257 0x192248c46d0921)) (q (w 0xeac1ec4065807e 0x2b862388ae087b3 0x2eb2148c4730521 0x11cc5b44bad86e6) (w 0x45601c811496d3 0xf9208bc039022d 0xf41f343e5807a 0xfa601e83e887cf))))) (q (q (q (q (w 0x14a028c03700a1 0xe8c1e14053806e 0xf1e1d183c68787 0x15ea2bcc4690af1) (w 0x11ac349457b88d2 0xf161d183c48d27 0x173223ec46508f9 0xe9c25045cd8752)) (q (w 0x8a601d82288943 0x2802113c03b044d 0xc5451f4a0180c6 0x2a4e3218a92947f) (w 0x7c2556c2d91559 0xeb454841f185b2 0x2aa63178aa89523 0x162579c67315e5))) (q (q (w 0x191c5b0405989e6 0x2eee15d8bba96c3 0x29aa4eac32113a9 0xec44d54a6b85b2) (w 0x274601b89d09357 0x2822517ca51145d 0x26455c4a098762 0x2a361d58a8c94a3)) (q (w 0x2eba402c46b1009 0xb644bf4ab98ebe 0x2bc60068af092ff 0x9c259bc039166d) (w 0xc6454d427196f2 0x2e1e5dd8b869537 0x1a3b6c76d000d 0x1e0c04440078ee2)))) (q (q (q (w 0x1dfe3bf80888ee3 0x109a044c7870111 0x1fac25044278fbe 0x1e1e3f684a08f07) (w 0x1732250c7e90941 0x20443f945cd8ffe 0x1dfe408877e8fbf 0x1eda3bec8130ef9)) (q (w 0x204c3e447b79026 0xcb6409832c8f93 0x1f423f4c813138d 0x203c3c647d1901e) (w 0x1e7e407879e8f1b 0x12823d4c80f0f51 0x20243d044a1901e 0x1db6404876c8f43))) (q (q (w 0x222003c7fb000d 0x1fec21340898ff6 0x1dee3e2877a884f 0x1e523c8c7c50f21) (w 0x1f143cd47958f8a 0x1e963e287a48f37 0x1ed23d6c7c50f59 0x1f143df47b58f8a)) (q (w 0x1f0e3e287c28f7f 0x4a1d8c3b10025 0x10ac00943ab8756 0xebe1d780128857) (w 0x4a1d0c3a10025 0x10d400943ad875a 0x1f164168012886b 0x4a3f5c9090025)))))) (q (q (q (q (q (w 0x241400947ed9216 0x1fee45080128fe7 0x4a3ffc9270025 0x220c00948099236) (w 0x204648f8012901f 0x4a409c9130025 0x23bc009482d917a 0x218e43180129107)) (q (w 0x4a450c9230025 0x4421d4013922e 0x36006843a8023 0xf9221dc8310875) (w 0xe941f343e5874a 0xfa61d283e887cf 0xf9a1f2c46707c9 0x119c1f443e788ce))) (q (q (w 0x1fb641c87ec87d3 0xfb21f7c46f07dd 0x11bc1f843ed88de 0x8c6021823087e3) (w 0xeb21d0c82f0741 0xd43e243ad808a 0x1fae41b87ea8f8b 0x2a4221dc8390875)) (q (w 0x20cc3f9483188de 0x1fee40f87fa8fe7 0x20223ffc8550ffd 0x206c40748099092) (w 0x20464268810901f 0x284a409c8411025 0x208c416481b907a 0x20f64158882905b)))) (q (q (q (w 0x218a441c827157d 0x21444504863902e 0x4e42280129143 0x2e1a45ec09314a1) (w 0xdac4d048ef8eaa 0x2426008883c920b 0x97c00688f504be 0xb403c490b91ea)) (q (w 0x96c3f6809c9227 0x246e008881a922f 0x24ec12f891f801a 0x249e0b184349247) (w 0x189631286d10c51 0xcca4d0c2c905e1 0x271e524809d02b2 0x1e0c3b985c70d99))) (q (q (w 0x15b42b787e10ede 0x294636a8a689427 0xae615482b9138d 0x302519c70b1465) (w 0x1c2c1974a6980aa 0x2afe16c83731523 0x2e1e38789270661 0x2ebe387816115d5)) (q (w 0x2eee16582cd0ed1 0x17e02f848d0181 0x1b8a5f3c2dd0869 0x1bac1f74be98ba2) (w 0x14625f5c4d909b6 0x2fb638781630afa 0x130a5f7c70f0a31 0x2f2c0084bf1894e))))) (q (q (q (q (w 0xaec5224bf385ba 0x2e561598b94948b 0x1dae1d087eb0ed5 0x16fa5fac7750ff9) (w 0x9ca5fbc48f0ea6 0x115c1ec4bf980da 0x16825fdc5f70bea 0x1a1c48d4bfd8ad2)) (q (w 0x1c8439287010e06 0x262e2b4898a9237 0x218a5ffc011101d 0x1b7426b4c018022) (w 0x301600887fa9807 0x1c0438186870019 0x1a4a603c7210e4a 0x2422604c0891016))) (q (q (w 0x1a1c33988f5180e 0x242639087030e4a 0x302e008800d1079 0x3036008800d1059) (w 0x1c84335867b0e06 0x12da607c8c30e4a 0x444044c118932 0x30160068c049827)) (q (w 0x246a60ac8a70cf6 0x32a48dc93b180e 0x27ea065c499020e 0x1c92603c56d0ae6) (w 0xee45854c178cfa 0x1dc43e883e69617 0x11ec23b8c069833 0x147429387e09837)))) (q (q (q (w 0x307e29584b6983b 0x237400680111105 0x7140dc888e9843 0x309608281369847) (w 0x1f8a606c8c31819 0x1dc2613c47d0eca 0x45a614c35106a6 0xdc09b4c2b8ae6)) (q (w 0x120c35f4c2d8072 0x2ffe0068bfe985f 0x302a618c495183d 0x4141864c0b91ea) (w 0x30d661889649867 0x12da2b3c3cb0acd 0x168a61bc4970a3a 0x33c07f4c3988ea))) (q (q (w 0x30f60cf817e9877 0x30fe1d383a90d99 0x310623584690e61 0x1cd23cbc7970399) (w 0x45a621c1870312 0x125424c8a9d953a 0x311e2b78116988b 0x312624b8503096d)) (q (w 0x312e0d881910269 0xcb4626c7f50af1 0x31463418722989f 0x314e3ad874d1205) (w 0x12e262ac7591281 0x15e262bc3a70746 0x5b425b4c599892 0x1dbc3f8853a98b7))))))))) (q (q (q (q (q (q (q (q (w 0x12dc22284b898bb 0x318622384ba98bf 0x318e23284690b45 0x1b8a632c0070f79) (w 0x12ea633c3af0762 0x2bf2634c441087e 0xdc09c4afd8e9a 0x14742d04c6b8072)) (q (w 0x31be140873298db 0x31c606f80f110c5 0x12dc62ecc5f18b9 0x1c0c6004c739892) (w 0x4ea600c8690e02 0x6e409a4c758382 0x31e60c7813498ef 0x31ee169830f05c9))) (q (q (w 0x31f61ab83550f01 0x227263fc105060d 0x1c0c60649099212 0x19d44574c818e02) (w 0x321624485ba9907 0x251c33d800d1825 0x321e24185ba9827 0x304a644c67b1815)) (q (w 0x1c0c6054c138cea 0x19d438e4c8b8e02 0x21a40068c00991b 0x247a600c7030e02) (w 0x15a439a491f9276 0x3400888a0991f 0x1dc2304c91929e 0x325662f89a49927)))) (q (q (q (w 0x27ba63aca8b18e9 0x12a437149ef8dd6 0x246442389fa992f 0x2bb44124c99928a) (w 0xe9c1d184b49937 0x327e16b8882993b 0x328623284690b39 0x223c06f80f10025)) (q (w 0x28de1b48a369947 0x1cca29cc7dd0a71 0x125c25a47dd8d1e 0x329e2138802994b) (w 0x4d2654c21905c9 0x12a655cc430212 0x22044fd4cad8576 0x171c3b44caf9032))) (q (q (w 0x3c43f54cb18fb6 0x1c1c3a04cb381be 0x17142f14cb58d2e 0x32e61408804996f) (w 0x206a65dc4990d99 0x168265ec0f101be 0x2d7a65fc1850322 0x126425c4cc18ad2)) (q (w 0x33162e789c09987 0x331e44980df1021 0x29c2664c64d0d99 0x220a665c1270956) (w 0x331a666c87d01e2 0x1fea663c89301e2 0x334643c8ccf81be 0x334e2f186c70969))))) (q (q (q (q (w 0x1cc266ac2bb073d 0xd3c39a4cd78ade 0x336e2c189de99b3 0x337616782d10659) (w 0xc2266fc2db0755 0x1cca670c2d30626 0x120c2df4ce38d8a 0xc41ed4ce58a96)) (q (w 0x33a6244841c99cf 0x1682675c1990255 0x1f6a676c13516d6 0x33c61f28cef8fa2) (w 0x1a6034877d0f01 0x3ea3bec2d9153d 0xd3c1784a9f805e 0xb0c5694cf38592))) (q (q (w 0xb740ad833095a7 0xb8a67bc8a119eb 0xa4c1314cf9840a 0x1206240846099f7) (w 0x183419687cf07c9 0x2a0a67ec4950932 0x173c3134a838c86 0x340622a85fa99ff)) (q (w 0x1c7c54686d70be5 0x6ec09a4d038cea 0x341e63283449a0b 0x2e02684c7010e3d) (w 0x2c0814b8183c2 0x151439040fd81fa 0x1822685c7030207 0xf842684d0d87c6)))) (q (q (q (w 0x2cb436584cc9a1f 0x1bf43984d11821a 0x345636386089a27 0x345e02382a1048d) (w 0x130a68cc6fd13f5 0x299c1774d1b8946 0x347e24a84ca9a3b 0x2f7268cc6fb1a31)) (q (w 0x13745ab86e10352 0x3340954d2189b2 0x348e26e84d7034e 0x349639186d70be9) (w 0xc1a693c0c30659 0x6b40a94bdb97b6 0x1b0438c4d29820a 0x183e10f860e9a57))) (q (q (w 0x932696c1bb1399 0x2cea697c023005e 0xd4c4fd4d31892a 0x1b3269ac3511a67) (w 0x34ac2f14d379776 0x6640ce8bda9a73 0xd240d6839497b7 0x34f62e78be49a77)) (q (w 0x2dfa69fc21f1499 0x1b2c2674d41821a 0x351629485a09a87 0x13426a3c1a70255) (w 0x18420b4d4987c6 0x353632386bc9a97 0x353e05380a30b45 0x1b943a081a90e85)))))) (q (q (q (q (q (w 0x1d4c3a04d518d32 0x18dc5b64d538b06 0xe5c5ed829096db 0xa461b486e90732) (w 0x2e8632786471741 0x2ad65d88d511569 0x173c33c820f0be9 0x355627289de97b7)) (q (w 0x2be26abc1d10139 0x174c3114d59856e 0xc6c1244d5b8d2a 0x174c5e94d5d8582) (w 0x7846ab4d5f8d2a 0x358633d87229aaf 0x18dc6624d638aba 0x2a2631b8a88998b))) (q (q (w 0x359637f874d0e41 0x29fa6b3c2030ed1 0x1b9453b4a7f8eb2 0x9fc3054d698e9a) (w 0xc644c44d6b8502 0xc6408e81529adb 0x2d743e383c29adf 0x28e41b58ab49ae3)) (q (w 0x1bfc6a886e514ee 0x2ad628d872494ef 0x48437784e713e9 0x32c62e28cb09ae7) (w 0x1b326bac21f048d 0x35de3ed87830df6 0x14846bcc56d0b41 0x12e436385e28a43)))) (q (q (q (w 0x1d541b483969af7 0x4400680f89afb 0x135c275812a9aff 0x204c2c186e709c2) (w 0x10ec00883af075a 0x1c243738c969b03 0x360e34189f6992f 0x3616382870f1921)) (q (w 0x124c3618c8f0a31 0x18fc1f586289b0f 0x65c56f46298dd6 0x1824360873095bf) (w 0xc0a6c4c3e30ade 0x22245ff43038616 0x222616a83308617 0x173c10a83ad0c4d))) (q (q (w 0x2c6616d8b1897ff 0x362e19f83391201 0x2de12480b70499 0xfba013c02707bd) (w 0x8c0a946158c2a 0x15fc38487449b1b 0x3646026813a9b1f 0x17e26c9c19f0259)) (q (w 0x19d4546871f0dae 0x36560308250951b 0xc1a6cbc06304a1 0x9c20941238246) (w 0x3666214846d08de 0x1d026cdc6510d41 0x2726cec47308e2 0x48e16d8b890246))))) (q (q (q (q (w 0x1e046cfc5730e69 0x1a743a14da198fa 0xd741cb4da386d6 0x369e14a82629b4b) (w 0x36a626180e30755 0xe526d5c3eb0831 0x1a2c3124dad9aae 0x36c622b83de9b5f)) (q (w 0x1c826d9c04704a1 0x1c144444db58a36 0x202406f88909b6f 0x38c10887fe9b73) (w 0x36f629585a09b77 0x16c6dfc21504a1 0xd4434887329b83 0x67c5a282629b87))) (q (q (w 0xacc15f809d138e 0xc1c182822b1b5a 0x364a0cfc2d906ba 0x123420b49c781aa) (w 0x364e1068250968b 0x93a6e2c2b500aa 0xc126e3c249004a 0x16921bcc22b06f2)) (q (w 0xc226e4c1bb0a62 0x36e26e5c0410086 0x1cc26e6c89101e2 0xcec42f4dcf8dea) (w 0xc126e8c87510b6 0x132a6e9c309034a 0x37562b78abb0d86 0x375e1db83bd1349)))) (q (q (q (w 0x18c4595c5c31655 0x376e23d85a29bb3 0x377623d81c70b49 0x377e255812709c1) (w 0xe5c1cc82ad1aad 0xafc02a82509bc3 0x379637084d69bc7 0x130c01880cd0761)) (q (w 0x8ac1b783049bcf 0x2f7404e4de985b2 0x19451f4bdd9712 0x1141f64deb811e) (w 0x37ac012824887db 0x37ae51f822b055a 0x1c7a6f6c51b160d 0x18e467f4def8cde))) (q (q (w 0x3cc070882c99ff 0x2b363228acc9be3 0x2b8a6f9c6f30e45 0x15b46784ae38c8a) (w 0x102426d4cf18ade 0x1bbc4e3440989c2 0x37de10688d69beb 0x37e61ae82d90609)) (q (w 0x365246bc2bf11ad 0x1b442fa4dfb857e 0x345668a84ce9bfb 0x10e45c38da70669) (w 0x2e1e0b182dd0016 0x369e1af82630669 0x37fe0d485110b25 0x304230817502c9))))))) (q (q (q (q (q (q (w 0x94132826d0662 0x5d6035800b0066 0x38064a980110ffd 0xef61de82050bcd) (w 0x1c7a701c10d1a09 0x97c19a4e058ce6 0x38263688bfa9c0f 0x170c31883b90bcd)) (q (w 0x1c7c32f8b149c17 0xa541be4e0d8d9e 0x384627a8ce89c1f 0x38064a9800d1c01) (w 0x1b44016802b0bf1 0xfbe02283ee9c27 0x20c21f8c04507e1 0x11644894831808a))) (q (q (w 0x36163868d849227 0x301230ac0430c29 0x1d6c60b4c05914e 0x320e33e8c829c2b) (w 0x32f2638c0e718e1 0x19d45444cbd81ea 0x357e31d8d5e9513 0x2c626efc6ef1bbd)) (q (w 0x23445e4b198dde 0x305633e8c14917b 0x159a5f6c4ab17d9 0x173c58145678cee) (w 0x2c4e3778b129607 0xde26a9c6e71aa5 0x1d546d143798dd2 0x37063228dc09b47)))) (q (q (q (w 0x2c5251ecd991479 0xad46fb4b158c62 0x2e1e3878b869b33 0x2b2a065c2d10195) (w 0x19fc6ac4acb8dca 0x37ae18a8dea9ab3 0x2bc25ffc63917fd 0x372c5214ae395c6)) (q (w 0x2bc64438cae9487 0x29da622c0391889 0xe8c6b84a778e9a 0x2f6e31b8bda995f) (w 0x67a091c00f0245 0x1b746f3419f862a 0x33c62348cf09ae3 0x1daa603c469180d))) (q (q (w 0x11a44f0476b8f8a 0x306e2348c1a93c3 0x33f26ebc3a31bad 0x11a46394cfd8d8e) (w 0x284e2348a1298e7 0x379e23784730c49 0x37de02180450c49 0x31125c3c00f170d)) (q (w 0xe946784c45874e 0x33f61d38cfc99e3 0x284a639cc5718e5 0x151438e4a13987e) (w 0x5745f74e178e0a 0x19b434a865c9c33 0x19b46484e1b84be 0x6a47074e1d8cfe))))) (q (q (q (q (w 0x128c6914e0f866a 0x388618b83069c3f 0x2e8a711c0a70275 0x19ac38f4ba38956) (w 0x389e2a487209c4b 0xcc25f0c65517c1 0x38ae3878e2982ba 0x23a2716c25b04e5)) (q (w 0x237c13e867d025e 0x3c4079802f116e 0x38be15d817d06fe 0x220c06f812f116d) (w 0x23a4610854711be 0x38c633e845b0cda 0x38445b8b3511bd 0x9f4100888301be))) (q (q (w 0x5f428d837f1c62 0x2cd2717ce2f0576 0x226a718c2010a36 0xb041cf4e2f9c5e) (w 0x2f1e3838bc69c67 0x2a8271ac31b073d 0x38de1cf8399058a 0x9861af8261065d)) (q (w 0x38e639a82870e61 0x1c9271dc07304f9 0xb041cd4e3d8cd6 0x390618d88b69c7f) (w 0x35ea721c15d02fd 0x391e31a8e458772 0x39262b4834916bd 0x392e33f866d1841)))) (q (q (q (w 0x1b40bf899102ba 0x38bc41388dd1492 0x220a726c89b0576 0x12c46f80f301c2) (w 0x39341ca8e41104e 0x226c15d8e1511d2 0x9e2717ce2f06fe 0xccc0ae81731c96)) (q (w 0x114435b4e4184b6 0x1c2c6d14e4b8d7a 0x393e06f8ccc9c9b 0x28e46ab8e411135) (w 0x38bc46e882703a2 0x394636d8da29c83 0x3902729ccf10c11 0x237471781e11492))) (q (q (w 0x124c25b4e2f904e 0x395638287209c83 0xd7c1994e578aaa 0x2a461b18a909cb3) (w 0xb8a5e4c2d51791 0x116c3904e5b952e 0x15642614e5d8e3e 0x2a6442d4e5f8792)) (q (w 0xb245964e61838a 0x398673083829cc7 0x27e2732c6f51575 0x8042f24e678e0a) (w 0x39a613c82730cbe 0x1cd2735c33b11a5 0x1b241774b6b96d6 0x39be2c183ec9cdb)))))) (q (q (q (q (q (w 0xbba738c12f11ed 0x2ac45a14e738d8a 0x374c6f4809c9687 0x2e045248de09ceb) (w 0x1abc0a58cd49bc3 0x357418d8a230c8e 0x39de31e8de68297 0x250c73cc5310615)) (q (w 0x10cc21481eb03ba 0x5fc73c4e7b8862 0xe6c2dd83251286 0x10cc23684710852) (w 0xc2a73cc51b0862 0xcec19e88c301ea 0x39f621884330852 0x39cc5b88e7f9276))) (q (q (w 0x1d2c47a89430692 0x1c2c3aa86e50ea6 0x379c10f847108e6 0x293407a88c29ce7) (w 0x2dc4298893b0616 0x1bd421884330852 0x24fc08688689d03 0x11c42db84d903be)) (q (w 0x3a0e082846f08da 0x56c742c0f10fd9 0x3a0c17a4e8782fe 0x230c1858e870b66) (w 0x1d7c47a833b067a 0x10cc2148e811286 0x1bd438c851b0862 0x56c07987ec9d03)))) (q (q (q (w 0x1bac4e14e8382fe 0x4e4082810d127e 0x39ec1288869008e 0xc2c74181ad0722) (w 0x250c5b885311276 0x3a041a788f50ebe 0x11c421487190a36 0x87c23784310866)) (q (w 0x39cc4a986f51bce 0x18f4239846d0d7a 0x1a24136826904de 0x197c21984290bae) (w 0x1a2646e894f1296 0x19e431b8cfb1bcd 0x8bc6f349c38866 0x270c4a386890c7a))) (q (q (w 0x2c5473f46899296 0x251c4e1c6471256 0x39ce4e588f49bcf 0x41c1794de79bce) (w 0x11cc0bd4e7f85a2 0x1db46bb417b88e2 0x4d4083810d0942 0x14140d68e7b10d2)) (q (w 0x1c6410183b71cf2 0x2aa458a85e3077a 0x24ac46182c90d9a 0x254c37a86470296) (w 0x241c41a846302f6 0x18b44a385c304de 0x17f46f388dd0462 0x9b413486790d5e))))) (q (q (q (q (w 0x3dc3f6417b8cbe 0x270c47a450581c6 0x251c344865f02f6 0xc2a0bdc94f0cf2) (w 0x2dc474386c3183e 0x10a44a1861b03e6 0x10c404c80910866 0x7ce49d894f0cbe)) (q (w 0x3a1c53d85370615 0x1d4c2d985ad12a6 0x10c4219842903e6 0x7ce49d894f0cbe) (w 0x7cc2d6c33b1185 0xecc51e841700c6 0x18bc58a85e31256 0x253c32f846f08da))) (q (q (w 0x24ec47a89470b86 0x9bc47a8e7d0cf2 0x7ce1348b79129e 0x39ec4348db30275) (w 0xc2c74181ad0722 0x230c38c833f0a36 0x1bd45b8893b0a0a 0x1d543af89531286)) (q (w 0x9bc0bd8b7903e6 0x10cc214826d04d2 0x1a244a7865f0862 0x10c42198c15114e) (w 0x1bfc3a68d9c82f7 0x190c1098d5c83e7 0xb241a782ee84d3 0x8f411c8b788b67)))) (q (q (q (w 0x1a2618d89da8c37 0xcec47a4a3d8426 0x2e544344b798eaa 0x1dcc0b981071b3b) (w 0x804101820504e6 0xb8c6d9c907106a 0xadc48384630fc2 0x14b428f833b11ea)) (q (w 0xccc16486f50e32 0x197c19f830b02f6 0x19f470e8679128e 0x10a42188433114e) (w 0x105c02d87ec9cf3 0x17a431a83b31256 0x39ee237846d0bca 0x1e1c0b9810d1b39))) (q (q (w 0x39ec1008db304e6 0x39e42e286cd0192 0xbcc1a4833302b6 0xadc0bd82c9149a) (w 0x10cc19f830b0d5e 0x250c294851f0852 0x1c6419d88f50ebe 0x251c5bc89530dea)) (q (w 0x229c33e8e1d0cf2 0x39a25bcc65f0862 0xccc2e1862f02e6 0xc541ae894b072a) (w 0x2de446e4d9d845e 0xcfc47a830b1b3a 0x5ec21984290676 0x10c433e8e1d056e)))))))) (q (q (q (q (q (q (q (w 0x87c4538679128e 0x36ce1888a5c9b3b 0xcd4199870b06fa 0x39a616a809b0132) (w 0x82c3448e7982ee 0x5945308e689cf7 0x39ec22f800b0042 0x10c404c809104e6)) (q (w 0x230c35782b70416 0x3676453817b1b3a 0x2f92734c6ef13bd 0x8dc30d809b1496) (w 0x11cc23686bd0c7a 0xe5c47a4e7b856e 0x237452683491386 0x18f44a5861b043e))) (q (q (w 0xadc239846d0d7a 0x11b46f386bc8c37 0x39ec461861b08e6 0x367435e863d1296) (w 0xadc32f846d08e6 0x251c218867d1c3a 0x39ca30dc8a70cf2 0x39c22f4d9d8676)) (q (w 0xc44123802300ca 0x2446ce88c30416 0x11b423986bd0c8e 0x16b447a4d9d856e) (w 0x80412483150622 0x197c6ce86af1552 0x252c33c8947056e 0x70c59b4d9d9cee)))) (q (q (q (w 0x250c43481370276 0x23d4112875f0642 0x118c19d820316f2 0x5ec6ce88dd120e) (w 0x19f470e85e3003e 0x18bc32f85c30862 0x19e44a38e771296 0x1abc12580470492)) (q (w 0x80445382b70c36 0x230c6ae8e7891bb 0x92c010845f11ba 0x9cc30d80910d5e) (w 0x5ec45382b70402 0x11b44e186bc8043 0x1fb222fc2b708e6 0xcfc185807301c2))) (q (q (w 0x117c47a814b1186 0x191c4958b151276 0x80413980210d7a 0x11b421484731552) (w 0x252c15b865f0866 0x186c33c89471cee 0x229c218867d1c3a 0x34ec2d0402182f6)) (q (w 0x31ea0a5c56f1576 0x85c3f6417b953e 0x186e264860c88bf 0x9f246ec529160d) (w 0xc2a4a5c20d0052 0x252c3f680e1067e 0x270e21884330852 0x229a54fc20d1c75))))) (q (q (q (q (w 0x24ec28288c31386 0x1d6c4a1894f11ba 0x251c49586bb0ebe 0x23d432186470582) (w 0x1416010846d08e6 0x3a1246ec1c70ee9 0xadc35d48f581be 0x1d943d982a29257)) (q (w 0x251e601862a8f67 0x141419e88f50615 0x16b421984310852 0x2b9c19845ad8a0a) (w 0xc2a47ac2d50132 0x7140df886901ce 0x270e21884330852 0x9d413e8029122d))) (q (q (w 0x15bc49f8ddf08be 0x1acc28d89c30b42 0x11c4382871f0e46 0x20e423780990122) (w 0x117e4a789430042 0x254a0f9c6e903e5 0x117e4a781f308be 0x1c7a4e1c073122d)) (q (w 0x270c13e4b798d66 0xce418582b704ea 0x10cc23884291bbe 0x11bc21880990122) (w 0x27ea048c0211072 0x168c1408441015a 0x71408583830b42 0x118e483883508c6)))) (q (q (q (w 0x133423180d910d1 0x1cdc36186fb0dfa 0x1fb467a83491576 0x9f42b7870500e6) (w 0xce418544638042 0x10cc214846308df 0x24449f8b790862 0x7cc4a987050042)) (q (w 0x146c39140919286 0x24ec2ad846e83e7 0x10c42198429166a 0x24410087230a36) (w 0x8422f88c30e0a 0x2a7c3f64091929e 0x1acc3a6837d19ea 0xdfc010809b0132))) (q (q (w 0xce418588a70122 0x10cc28285ad129e 0x11cc49584290862 0x1c14453802108da) (w 0x1c8a214c5ad129e 0xdf4010870511ea 0xdfc04d80990e4e 0x1bfc3a6871e8133)) (q (w 0x10a4461809912a6 0x141401088a70122 0x1c92048c5ad129e 0x1c1438f40998aaa) (w 0x24401087590137 0x229a048c5ad129e 0x11b423986b9056e 0xc22010c0910042)))))) (q (q (q (q (q (w 0x41426840918232 0x7fe2e381fe8853 0x1c8a218c56f13e5 0x7741ca44338e0a) (w 0xc0a231c31708bf 0x2d3a236c3051bea 0x369c198446f8a36 0x11ce1f184ca88e3)) (q (w 0x81a282c065048d 0x2e522d6c0070f46 0x1dcc3ea47ed83ba 0x20e657a84d8906b) (w 0x2c02434c7bf0689 0x2742453c6ef05b2 0xb6418448c38036 0x15142ab830a91eb))) (q (q (w 0x151c64849078ab6 0x24ae4ae88950ab2 0x24ee2d084410b45 0x23a446f855b10f9) (w 0x320c33c88b2927f 0x253e082877c9287 0x150c4a9c4a91c31 0x2c0627289809387)) (q (w 0x2d3e2e9870d1c35 0x2de605c80bf049d 0x92a601c0310985 0x21e269dc20d0046) (w 0x36762ad890704be 0x21fa5a8cb5112f9 0x369e6c588950676 0x137a6f3ca951139)))) (q (q (q (w 0x19cc70044df80ee 0x39ac4744df58a92 0x16c1e68daa9c37 0x25e419d88fe879b) (w 0x263e010898e9b57 0x241204ec0210139 0x8452449058042 0x25fe010897e9493)) (q (w 0x27624e2c0211389 0x844d549d98042 0x28e60108a389357 0x2d5a574c02115d1) (w 0x845214b578042 0x2ac60108ab09487 0x159254dc0211535 0x8447745658042))) (q (q (w 0x2ae60108ab891df 0x266a550c0211541 0x841bd499b8042 0xc9e010832686f7) (w 0xae25c4c0211711 0x8459442b98042 0x2fce0108bf29653 0x32008c0210021)) (q (w 0x84569400d8042 0x340e0108d0295a7 0x355a53bc02114ed 0x846904d578042) (w 0x2f760108bdc9a43 0x67a091c0210245 0x846c0419f8042 0x35fe0108d7e9b03))))) (q (q (q (q (w 0x2b7a546c0211519 0x846d64adf8042 0x38de0108e369b5b 0x39d25a1c0211685) (w 0x846f04e3b8042 0x2c062518b008043 0x351c26b4de18a9e 0x1b7425e85f89a8f)) (q (w 0x39ae2ab8c0a897b 0xc0a739c9c70661 0x17da73ac21f0692 0x247a73bc5cf041e) (w 0x39e639086730a92 0x39ee4b88555112d 0x272148c29114ad 0x11426e4a578d3a))) (q (q (w 0x1d346464e7d8082 0x32263358c889d03 0x3a0e38582d90dc5 0x3a1634c863b0d69) (w 0x3a12743c0470829 0xb645574e858912 0x3a2634c8d52955f 0x3a2e1ea86850bf5)) (q (w 0x2042746c75113f1 0xeaa747c011001a 0x3a4e21d8e918022 0x167274ac3d707aa) (w 0x340094e9788fa 0x444094e998022 0x13a42de4e9b801a 0x441d689de9d3b)))) (q (q (q (w 0x3a7e2a584e3001a 0x397a750c2db0759 0x2c2a72fc4a309ca 0x8ac04e4ea38c6a) (w 0x12c4483892a9d4b 0xdcc16c830c9257 0x3aa622283fc9d4f 0x3a62755c15d1d31)) (q (w 0x371c7504ead8aae 0x371e36f822f0c4e 0x37e2757c66f0bf1 0x67e18a819f0086) (w 0x3ac615a86871371 0x3ace47b833b12b9 0x21f275ac68704c5 0x1bfc1484e2f9c5e))) (q (q (w 0xa3c6a942918ea2 0x3ade1018772851f 0x3ae631e86990c49 0x188a74fc53f1d3d) (w 0xa3a418c62b1062 0x1d02147c6990c7a 0x1f6275dc6ff0e9e 0x1f6627181e50a9e)) (q (w 0x240c19c80e9112d 0x2a6654c885e9d7b 0x1c7c44b8df51169 0x37d619c87211cba) (w 0x36be10f83e11b5d 0x3afe35b85ab0d71 0x3634193802f048d 0x8bc6974d8d80ae))))))) (q (q (q (q (q (q (w 0x2fa474a4ec18632 0x372c1bd8a9a97d3 0x1ad405f86b69d87 0x16be0ed85ae817f) (w 0x360235acad31311 0x444044d81801a 0x76c04e4ec5801a 0x3b2600888629d8f)) (q (w 0x2a1a765c3cb0bed 0x8b404e4a87841e 0x266631e89989d9b 0x3b3e0f381d50139) (w 0x3b4627087030b25 0x3b4e1eb821b0bf1 0x27276ac70b19e9 0x12345d84ed78b1e))) (q (q (w 0xc6411783029db3 0x33fc75083089db7 0x33fe18c822f1d82 0x1682760c0b90d71) (w 0x1a1c74d4edd8a36 0x3b260068ec89dbf 0x3b5c3a24ee18aae 0xa6456c809c9daf)) (q (w 0xa3c4cf87470db2 0x1a6431e87531d12 0xcb256cc4eb0b06 0x3dc6334ee38406) (w 0xcc20b4ee581c6 0x129470c4025804a 0x364072881a9dcf 0x36407288129dd3)))) (q (q (q (w 0x36407288a09dd7 0x38e440287309ddb 0x258c21888909ddf 0xf640198b028863) (w 0x1682778ca890cea 0x2a5444c4ef3836a 0x3bd633e8722952b 0x33ba22ac4551de1)) (q (w 0x1bec37e83e7087e 0x2aec6ea8b170b3a 0x37544884cef8ade 0x119c60c4ef7874a) (w 0x3be62b78d1e9833 0x1ad26edc1bd1bb5 0x23d46e58dd30292 0xc6411786ed05b2))) (q (q (w 0xc1436f88308293 0x2aec39883490d16 0x20c62b7822f0dda 0x20c43618b8f11e9) (w 0x23e42b7822f0dda 0x36c0758c669063 0xc4c1698dcb0e0a 0x3bee19c8878971f)) (q (w 0x1a0c77ecab104f9 0x203c19c882c9dff 0x19d432085f49e03 0x3c163c68c289e07) (w 0x3462783c67b1819 0x1b3c77a4f0998be 0x3c3619c888c9e17 0xf42684f0f918e))))) (q (q (q (q (w 0xf8c4424f118072 0x1c8a78ac8931e27 0x180c3664f178cea 0x1a4468c4f1999ae) (w 0x1cd439b81b508ee 0x3c6e6ee85a10b3a 0xe9c488856f0995 0xe042d043a5874a)) (q (w 0x2ac0e44f1d96be 0x16842ce8c431e3f 0x14a478e4f219c72 0x3c8e2a48e989e3b) (w 0x3c82792c3e31df1 0x164a62dc5a118b6 0xebc21a84e106e2 0xb643778dcb060e))) (q (q (w 0xc64790c0d901ca 0x12c427b812107de 0x3ca619c88929e4f 0xce44424f2b919a) (w 0x1a346034f2d917e 0x1382797c7331b86 0x3cc624986c3191e 0x2244799c7051e2d)) (q (w 0x12e428d852b0772 0xfbc7968f31096e 0x48437783070692 0x524793831909ee) (w 0x319a793c2d90962 0x3cb606c80e50e0a 0x1a443d94f359b96 0xe0c49d86fb0dfa)))) (q (q (q (w 0x220444387350e6e 0x191c5a247b38ade 0xdc404e8a2d0766 0xc2414c8f351e1e) (w 0x18c18c8dcb060e 0xc0a5a2c4ed07e2 0x2d12752cbd11d4a 0x2d16793814905b2)) (q (w 0x168428d8f0b0ff5 0x3c00488130ade 0x93279acaad013a 0x299c17182010c8e) (w 0x5e47854f37905a 0x10dc197833119f6 0x1b3c36a804305fe 0x3cdc2b7881285ff))) (q (q (w 0x3645a284ed05fe 0xc64793806301ca 0x33d407282fe9e6f 0xd2418c83030d9e) (w 0xe0a17fcb451e6e 0x14ac3d98f37815a 0x3ce62b785a10b46 0x1cd439b86911e11)) (q (w 0x6fc4408819110e 0x15bc79c81b5038e 0x146c7854f09892a 0x3ce62b785a11df6) (w 0x15bc79c8dbd10f5 0x3c241c08dbd9e1e 0x52417f8f0f1e56 0xbfe5a28f2709da)))))) (q (q (q (q (q (w 0x17c128802b1025 0x17e031864715a6 0x37a404e4b4594de 0x2725a2c319168a) (w 0x15bc18c8de900be 0x50c17f405f968a 0x2d1619e88ce85ff 0x20b2784cda710f6)) (q (w 0x3bb40728f278676 0x3b1e0e78ec69e73 0x225279cc0d91e71 0x2d1279dc87b0676) (w 0x3cee79d8b458672 0x3cf6463833b12cd 0x3cea79fc10514dd 0x3ba217fc2ff1e72))) (q (q (w 0xf8c2004f3b89ce 0x3cec07484f69e83 0xce44454f4385fe 0x139c7a3c8c51e8b) (w 0x376c49d8d329e93 0x1a343488dd50ad6 0xf8c31981bf1b12 0x230445f887b118e)) (q (w 0x2232699c8211176 0x21e23d9c3390f66 0x362619c87230cfa 0x13dc6998705097e) (w 0x3d2e17f8f431e92 0x23344ad80e91e51 0x3d2e17f81491e96 0x3d0c2b78f491e1d)))) (q (q (q (w 0x3d127a1c2ff1e96 0x3d2e4628f459dd2 0x3d0e17f8f4309e6 0x13447a6c3391e29) (w 0x3c367958d331e1a 0x3d227a7c56f1e1d 0x369c6994f3b9e76 0x233419d89789e93)) (q (w 0x3cf27a4c0e91e92 0x3cec27b8f490ade 0x3cee7a182ff0292 0x3cf62798eb31189) (w 0x3cea7a4c33b126d 0xbfe17f8f431e7a 0x2f8c79dcc1f10fd 0x13b41f786ef1e62))) (q (q (w 0xd244534f3d8292 0x19d435c4f3d9e7a 0x2742d78a35091a 0x191c0728a6d15a6) (w 0x2d7c3458901155a 0x18c41583190e6e 0x28d617f8be28b5f 0x29b62738f3d11ed)) (q (w 0x183279ecc3111f1 0x1b0c36387351cea 0x18cc1f18e758996 0x3cf447b84f311e2) (w 0x28d443f8a6d11f2 0xbfc0a488ff0632 0x29b653788f8946b 0x23dc2798d4911e1))))) (q (q (q (q (w 0x41409088f914da 0xbfc0a488ff146a 0xebc0728f3a946b 0xfbc2708ddf0926) (w 0x48427384ed11ee 0x15a42b788f90dde 0x52417f882b146a 0x22542958f1a85ff)) (q (w 0x2d7c490884f126e 0x28d65c7873708d6 0x1cd437a8b8f12f1 0x2e3c4ae4a35946a) (w 0x20ec49c8f1b0a62 0x256c496888b121a 0xeba51ac349146a 0x15a42708ddf01d6))) (q (q (w 0xc1c1f780e7146a 0x1bbc27384ed1b96 0x28d616983190292 0x28d4536c0ef09ed) (w 0x27cc40d4b8f85fe 0x39c06d80eb101e 0x3ac4094f1b89e6 0x28d478d856f01b6)) (q (w 0x204a51ac2ff171e 0x84440d4b8f8422 0x28d60a18a349e37 0x21fc2958f31096d) (w 0x23dc1f7834901ce 0x1bbc27384ed060e 0x3cf60a482d30632 0x23dc24a80e71e75)))) (q (q (q (w 0x3cf447c8a6d09e6 0x20f217fca3505fe 0x50c17f4a358422 0xbfe19c888e8287) (w 0x3cee07280d90025 0x23ec46482ff85fe 0x3ac0094f3d8286 0x4a7a8c0db1e87)) (q (w 0x50c7a84f538422 0x10c44ac41439e7a 0x22fc79288c48863 0x15bc78e4f25918e) (w 0xce479088969e3b 0x3c86090831911a2 0x377c79ec0eb0ffd 0x39c44b89f30ad2))) (q (q (w 0x13b44af83ef1e42 0x2a6a790c97109ce 0xbf417d8025091a 0xc64569824f04a2) (w 0x1ffa012c11d00c6 0x225c17dc0e501b2 0x50c54dc9030672 0x3d5e19c88969eab)) (q (w 0x12540738c1f112d 0x234453684f312be 0x3c844b489711eaa 0x50e0a181491206) (w 0x5263708ea11625 0x168a536c56d18d9 0x2b42d14b139e6e 0x1c8c33e889898db)))))))))) (q (q (q (q (q (w 0xf3c32084129d43 0x1bbc6e58c669e43 0x27ea79bc70505b2 0x23da4c1c93b1306) (w 0x39c077887f1862 0x37fe6ff83309eab 0x3d6624a8bc3162d 0xeb2257c517095d)) (q (w 0x348406d851781d6 0x3d6e18986ed0242 0x3482735c5451cd5 0x123420d4d218242) (w 0x10a62148e749ebb 0x39d64458f151df1 0x1c7c2a4866f1809 0x3d7e38287211cba))) (q (q (w 0x54c10a811918cd 0x2b4c02e81db04a2 0x1c146e5890f013a 0x190c18c82d91bd2) (w 0xf8c2144f618286 0x3d962b78f638c66 0x258c4b98f679266 0xfbc6908f611ed3)) (q (w 0x23d27b0c3190286 0x294a7b5c0410086 0x18c06c864501ca 0x348407283ac9edb) (w 0x41402f4f6f8632 0x76c074815312b2 0x37a4382890f013a 0x3647b68f6f05b2)))) (q (q (q (w 0x3dac0a18f6100c6 0xce473a405f8632 0x39d67878f2b1e4a 0xc1c1a48f4d1ba9) (w 0xb642b78f0d020a 0x34cc4664dd58632 0x3c3c6ea8d338ade 0xc640a183ef1a42)) (q (w 0x17bc06986e29e1b 0x3704128841d0202 0x229c5218327017a 0x4840a982d90e0a) (w 0x17be322831900c6 0x8ac26d8ae11b81 0xc1c18186e10292 0xc64031812102a6))) (q (q (w 0x370406e8f368293 0x3dac0a483270bde 0xc64031812102a6 0x224419c88ca8293) (w 0x2b860a181490bdf 0x4640a980bd1485 0x10641e98a5319be 0x18c18c86450836)) (q (w 0x2b841f885ef19bf 0x3dac0a1805f1e1a 0xb64796405f8632 0xf8c2b7842895c3) (w 0x22fc4638f0d8c5e 0x3dac5704f25919a 0x37547874ae18632 0xfbc6908f2515c2))))) (q (q (q (q (w 0x2b8602f83190286 0x175c0728647145d 0x17aa6eac3f100c6 0x3a46ea4f258766) (w 0x17c0a180d91ede 0x18bc3064dd595c2 0xf847958f2d8b86 0x23d410f805f1a42)) (q (w 0xc646ea81210286 0x27c1a487b280bf 0x54c5218307035a 0x29bc16c81050f67) (w 0x15bc79583391116 0x23144f9887a9e6f 0x3cde787856f1e6e 0x374323802514a5))) (q (q (w 0x18c18c82d90f66 0x3d72012c3f11e52 0x3dac01247b38c8e 0x18c6ea805f1e6e) (w 0x960a1831915c2 0x168c23a86470835 0x21ec2b781bf1e6f 0x17c1f88025118e)) (q (w 0x50c57080631baa 0x190c5b28812804b 0x15242ae8e9b0cde 0x24b202fc9631e2e) (w 0x2b8653784d107c6 0x1b3c36a890f1e69 0x54c0ed81ad0dde 0x4146eac3190286)))) (q (q (w 0x36402f856f15c2 0x3cd637786cf0da2 0x243c04e813f1559 0xfc36786d50632) (w 0x3cd679a813f80ba 0x15bc7ac851b1e2d 0x256c4b98965126a 0x9437786cf1e6a)) (q (w 0x2d941ec85f29e6b 0x3cd60748f349e9b 0x191433a8b6514a5 0x4140208a6f12b2) (w 0x18c06c86d11baa 0x1b4402f856f0286 0x36407486ef0d9e 0x2fc0251e6a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14942159955973048942596),(6,128657491853445),(8,128657491853459),(9,123155101286496),(16,1153027619828244614),(18,2832539046847139507950236923229566219085160513),(19,1026937276964839561),(36,12645524643845),(37,435807185773713844138603446325),(40,1188963496839159812),(41,1188989885118226436),(44,8560248627436069265541),(47,23204159849992697796132049381432448386194714927169),(50,900803498022609028),(52,193141617416327572405648146436),(68,14942214005766452543494),(72,74355727132375418844422291),(76,1153060608667295901),(77,17181941996),(78,95668115996806),(91,1044936279761125521),(95,1153052362330144913),(101,382836206641291283),(126,116560313417880),(129,1153060609606770901),(138,10256777031044749778962),(139,10256777044239291965458),(145,74356059178275094559613072),(149,819742003801809042),(150,963857191877664914),(151,995364242830393397),(159,1112489723811799177),(161,9371954915070881226905),(164,42041825406502290711475821022018764953),(165,477900472245684997228256264279),(186,2787889910604369205879684645435629663971057797),(189,64080189707046046227693714),(207,135252883726493),(228,1582186419313723367543556622385158),(248,137451235827885),(249,139105000063069),(255,3726467505962992566307),(275,1324087980348203042),(276,1324114368627269666),(280,126456052408487),(304,1126029112412356783),(308,125907034874022),(309,77380661308244735987212448),(312,633895425966095133300089233584),(317,1153061708246114494),(327,9408947490108898730150),(328,9408978994412817670278),(348,7121240444705097097350),(381,139648514072702),(383,1008890435613499445),(385,855785096552431766),(389,1053962173263609884),(403,105015240040582),(406,14499438098204019703812),(409,12752076954),(429,311984466314865308045613858822),(444,1148519072331612335),(445,1148522920622030982),(464,9798975555),(466,117656267792451),(469,108311694327940),(470,13355860100),(471,116008275722372),(472,124804368744580),(478,3837377684774920298501),(481,11953868503918762827780),(482,11953940561512800755716),(483,11953940565911115702276),(486,70126220906306276716781701),(492,954875284611965060),(493,1026932878649892996),(494,1026937276696404100),(495,1026937276964839556),(498,179226167279687),(499,179227241021511),(500,179227241136199),(502,14362935495),(503,15436677319),(504,15436792007),(516,74357535088955371766227094),(517,74357129229057803381031049),(531,14942340130748496445506),(532,455617247499208736162250940486),(533,112709740839044),(536,564565343267604906635267153985),(537,16980476124),(538,120406322233476),(539,129202415255684),(541,128657491853447),(554,76473081517833174044442821),(559,7121298997547969519769),(561,7121298996998213705881),(566,57430765657770610398552216),(567,139104999022685),(568,9224425985282399371418),(569,463922444504809545),(574,1513254010118275088),(576,8707854107422362206348),(584,1008921229187940496),(592,14647120165776485146642),(599,963886882651070610),(606,8707894648615906992292),(620,999917878962077846),(623,7563957798874498965637),(642,495231632795855984555747049604),(651,109413554921618),(656,572010485097168925),(668,2150173130585465956269840052797468),(689,77379554490089512451178649),(690,9371815289185559879774),(691,125909249663177),(693,53332421566534),(696,436896996973273119),(700,12913153249393756520478),(701,12913288357382577635358),(712,1008928926708973726),(713,1144037465621479582),(714,1144036915530088606),(726,19949194651676926294409220),(727,273618928188460025943885099396418673049662),(728,855784546460819582),(729,571992890495377446),(742,15053020601789300105250),(746,128658297356515),(759,1026919681556774977),(775,752161617890566214),(778,128106528039079),(779,121510733267122),(780,8560226109437798056007),(781,31435871780660140518457367),(786,1071984270166769830),(788,1071983719337238694),(818,32947139744651717431099458),(820,129208187396260),(836,12953493668),(841,1648378493627318318),(848,1144045712696983726),(858,8523224525001167274118),(931,1153061708313116862),(932,563003285439946788),(945,30225580627235338146856964),(946,14352044320389790793794),(947,8781690615065086386346),(948,14647012050793696116740),(949,361518387720631916695801430020),(950,14794586003383372529668),(951,14794766178158820032578),(952,14610172612439680614406),(953,15089733908562725355524),(954,15089787958356128956422),(957,3350793),(958,1107991623554752662),(959,14351918195407746891782),(960,14462598659850004201478),(961,14757800630218742456338),(962,14794640053176776130566),(963,15052948535398095282194),(964,47832447057945),(966,3252503),(968,3350807),(970,3350811),(971,1947304459941199242945950717706246),(973,3350817),(975,3252517),(976,3285285),(978,3350821),(980,3252519),(982,3350823),(983,3219755),(985,972888033719361672),(986,3350833),(987,3219773),(991,3350845),(992,193137991266166129909121024006),(993,3350847),(994,9798975495),(996,3219781),(997,3252549),(1000,3252551),(1001,3285319),(1003,74356870862036485904154771),(1004,9408852905719825440925),(1005,14610298737421724516418),(1006,572024230066503727),(1007,3187039),(1008,15053020595190753755202),(1012,14499618272979467206722),(1013,9798975567),(1014,869299193298264217),(1017,109960961753160),(1021,11543920772),(1023,139647775703166),(1024,1112518865702125732),(1026,33551602663466231138893870),(1028,125354124542052),(1031,85771705942044),(1032,126453636169830),(1033,117657543147606),(1037,116558031519828),(1046,98965845475380),(1048,571992982765573556913983725632),(1050,12064467880474358890500),(1052,8191327264457340747801),(1054,105562915242048),(1073,83572682686488),(1076,224858449903644),(1089,100065357103158),(1092,137451705639066),(1104,138548264075388),(1107,118210252169369),(1118,137450900168863),(1121,23576710124405548151603209),(1131,7121271966053795242117),(1134,1012664271464551554390421651462),(1143,1148524018590261382),(1146,1107986675685179542),(1154,77077581325616841105809542),(1155,1139539363417989148),(1156,1153060607593283648),(1157,8043699256026075586624),(1159,1126000524103245981),(1161,108312365498509),(1163,52292351196454935610835076),(1165,9445872497405522714708),(1167,1053962173800874068),(1169,8043735291420164317268),(1171,120406926213252),(1173,1053963823134769180),(1181,53332622811168),(1183,8154280603887161753628),(1185,130307496837220),(1187,609138438938069845619039060134),(1189,129754184654981),(1191,1107991623554752535),(1193,999920078253908125),(1215,9224196290704877682822),(1216,8449599696438547857609),(1217,1182071540700682063872091161532213784660279302),(1218,423386197889835030),(1219,6420241650804874854532),(1220,1040432681274704008),(1221,9076770979992178516051),(1222,3837377677628564643910),(1223,1013405584475791494),(1224,8707723487088370475148),(1225,101167217918125),(1226,1062949029674328204),(1227,2877912777171212042246),(1228,1153052362330136749),(1229,140200551514246),(1230,8560230599291517042833),(1231,1153052362061652113),(1232,34088551882774),(1233,9445602261634255102097),(1234,2150158270771006118228631549427716),(1235,144296506903552030783294527340900364894212),(1236,1153060609605673042),(1237,9445872506202757030113),(1238,3691421732),(1239,140754468946149),(1240,83017289097266),(1241,9445795941157780619409),(1242,9224480046622621188243),(1243,1153027620231094448),(1244,8707655931444088512657),(1245,1062944630822379665),(1246,9445746397716004733073),(1247,1044936279761035409),(1248,1044961022799421613),(1249,1013431976647647389),(1250,1013416030708703366),(1251,117658147291287),(1252,572024230066839646),(1253,140750441865392),(1254,563003286043754525),(1255,1126004372393943197),(1256,23576710020813959689478148),(1257,75318694191126),(1258,1153027620230914201),(1259,68725315903517),(1260,1013405584475758726),(1261,12349513892),(1262,15369437365),(1263,9076798002144061595846),(1264,2576128491667288936085706539925510),(1265,9445777926758532939921),(1266,1139548160517644445),(1267,9076798002144061595798),(1268,122604070322286),(1269,572010485164728352),(1270,100065961246871),(1271,8523395679382683590806),(1272,1139545960823275698),(1273,436900846606229533),(1274,9076770979996407218326),(1275,140204713017537),(1276,1153060609606721693),(1277,2150158270771006118235229424582662),(1278,1004422574141300882),(1279,1153052362061512897),(1280,1031434827734499481),(1281,1153052362330144961),(1282,76472860116369143835926688),(1283,139104999973037),(1284,1022434223670214788),(1285,954858789118541908),(1286,1022438076189417668),(1287,56631627382820),(1288,8560302678878136615048),(1289,1416263395516071695166875080784786096824303620),(1290,101715093749812),(1291,125356473622628),(1292,7121222426457894232200),(1293,53332018757661),(1294,8449514106052710547592),(1295,7932955736791659724950),(1296,1450048),(1297,869294245496012936),(1298,9408839395470833500310),(1299,905324691983745160),(1300,8707908161613006905520),(1301,1044961020786090148),(1302,5839167556),(1303,574473094970082794893887996036),(1304,140754468946093),(1305,140200686010522),(1306,864790645331607616),(1307,9408708773487305965718),(1308,106114751643782),(1309,109961431023668),(1310,15369511093),(1311,1044941228704391304),(1312,106115154436246),(1313,74355727132375418508853392),(1314,1013416031782543520),(1315,139104999973084),(1316,106115691053190),(1317,101167352160420),(1318,34088551882790),(1319,8707908163813708046537),(1320,16577446042),(1321,70125667436392133237457028),(1322,8560320698775009566884),(1323,1148549307223376006),(1324,139100973056154),(1325,1044936279626678336),(1326,12349513901),(1327,1049449226981654592),(1328,1044941228570157192),(1329,1153061707910348975),(1330,8560149538896942063752),(1331,69825297104947),(1332,7674638256168252833925),(1333,855785096552333462),(1334,572010485097603104),(1335,51682885672982),(1336,8523368657784919367830),(1337,968374536742576192),(1338,139653010940059),(1339,9408979015304679530630),(1340,1153061709319864540),(1341,69827377856604),(1342,1044936280767832200),(1343,1139538264174756013),(1344,1153060609605869661),(1345,139103590695076),(1346,499958389490360388),(1347,1139538264443338925),(1348,139103724937412),(1349,35738288791561),(1350,140754468774052),(1351,68726725288021),(1352,140200686010538),(1353,125906430828680),(1354,138550546104385),(1355,486445941139071012),(1356,1135012669414613016),(1357,1144019868737060917),(1358,1744450650320982405170890815881220),(1359,1062946280693801093),(1360,1148524020670529670),(1361,140210792108072183817423701499176711929860),(1362,9445746396615218036889),(1363,9445872500153563455641),(1364,59380540940324),(1365,7010564482212260143250),(1366,101167352111254),(1367,1148553157259223190),(1368,97318390186118),(1369,16845357180),(1370,140754468831325),(1371,6567734512757298946103),(1372,9408852909017017884806),(1373,572024229395619902),(1374,1153027620230865041),(1375,17114259626),(1376,68725986992196),(1377,1153051260939215024),(1378,810734254858207284),(1379,9445881521098324631742),(1380,9408979025751650787518),(1381,9445881511203122495678),(1382,1062978720045277380),(1383,106115624272032),(1384,129208187396292),(1385,11879563398),(1386,9076811514592278274246),(1387,9445881521099734106305),(1388,77078097838972098397282438),(1389,1044961022799683717),(1390,8449599696438547857613),(1391,797232802361991302),(1392,7822320263809481760790),(1393,8560320698773063123077),(1394,995382389537726610),(1395,14832353435),(1396,140754468626603),(1397,137451906982042),(1398,3691397127),(1399,74356870835014338048475289),(1400,386269332112014665571836854288),(1401,1139539909952176268),(1402,10133700633),(1403,8560320698774203957381),(1404,8707786537483153735837),(1405,752158319288533062),(1406,141304223744096),(1407,55617081703874596701413527),(1408,1031445275377049801),(1409,129757876101284),(1410,13221199957),(1411,55531511914569),(1412,55531176370249),(1413,468429892288585764),(1414,454916894383218717),(1415,53330676228118),(1416,436901396898586646),(1417,3579091724402914754577),(1418,486445391383535689),(1419,50583374045252),(1420,968375087236694163),(1421,125907034874034),(1422,6174728277),(1423,9076838520244976148658),(1424,9334975835989278490781),(1425,495453140528439366),(1426,869299193969508512),(1427,436899746758762521),(1428,869292046472691846),(1429,3837386693624382169126),(1430,391847256133091353),(1431,9445881507354093740233),(1432,9076766473646993752159),(1433,6174711859),(1434,50583239565348),(1435,1582191373794443236556237485244420),(1436,8255144021),(1437,68725986992210),(1438,70126220906306276448305305),(1439,55531042127945),(1440,7047448964810228850828),(1441,7563944286425543966854),(1442,138550545227805),(1443,8707921676260649337003),(1444,3837359656632313847816),(1445,1112510068736827588),(1446,30240126844950),(1447,15772475565),(1448,1144052856703139893),(1449,9194176537),(1450,995381289220677764),(1451,628947897159993720095179522198),(1452,1148545463832297670),(1453,8560194574893215695001),(1454,14351864145614343290884),(1455,69827377741886),(1456,110513267982481),(1457,11073413173),(1459,16040427691),(1460,1144045712361414830),(1461,609131789255712062669834403863),(1462,140203236565190),(1463,9076798002144061571095),(1464,563017030879158357),(1465,67626139820100),(1466,137451705655450),(1467,9445881489759491457184),(1468,1044950024864448657),(1469,15772459172),(1470,1153027619291398297),(1471,463918596079820822),(1472,1153027619828244625),(1473,65289927187904618030112904),(1474,1153027619291398207),(1475,14698250387),(1476,869299743725060230),(1477,131406605836410),(1478,8560284664479895593158),(1479,963869837133758550),(1480,9076793500193768792262),(1481,108308070047826),(1482,869299193298288793),(1483,9076653869361651925167),(1484,129757741613220),(1485,129757741613093),(1486,495453140528439334),(1487,68726725247061),(1488,5192881226988386567067845855559722),(1489,9076798002144061104275),(1490,423386199232012313),(1491,423386199433338905),(1492,1062944631225032837),(1493,8560262142083443769353),(1494,140203706269879),(1495,120409476751519),(1496,9445881510651823202480),(1497,7674750854956036792460),(1498,8523395679932774949014),(1499,9298154428528259072029),(1500,1153027620231053345),(1501,14647012061241271173124),(1502,10293634499191645536262),(1503,127558718357677),(1504,7969885235041178214486),(1505,29319919527919614859747397),(1506,1157531217576067100),(1507,1153061708850094270),(1508,1126029112211054765),(1509,129205368406189),(1510,129205368447149),(1511,9408708773487305949344),(1512,104465954168967),(1513,8781695141208057897161),(1514,7121298996998213730457),(1515,995408229403304106),(1516,9445881518899032973502),(1517,15504023725),(1518,532372554352735999789439778950),(1519,9076770979996205891679),(1520,130307900031154),(1521,105563653611584),(1522,126456052433063),(1523,120408536825988),(1524,619044377030187124733630783666),(1525,67103352950441143751065734),(1526,1013430877136019603),(1527,999920078253867162),(1528,990910679573102739),(1529,981896881704902803),(1530,12949965645805820968966),(1531,9408852908468805566609),(1532,6494033130150792765585),(1533,70126147164364328548991108),(1534,122602056810528),(1535,9076838541684244783250),(1536,1139548708125474840),(1537,990910679573217413),(1538,128657491853484),(1539,2576128492272046993798200480104454),(1540,274854729019061305799199555590),(1541,1053962173263904832),(1542,1053962173263806516),(1543,1153060607593185332),(1544,6174711827),(1545,1139541013557887076),(1546,139104127631578),(1547,140754468700333),(1548,30830265051100522454581254),(1549,2576128492272047016320048250077190),(1550,123314344747336099095494722),(1551,53332018872349),(1552,1053962173263822902),(1553,1008892082800304153),(1554,10133643272),(1555,262470492148165809933201719312),(1556,119688341966159519812812806),(1557,688333048816540436867087261714),(1558,204807),(1559,9445795942809799860400),(1560,53332153114653),(1561,9076653868811560468503),(1562,8486466100308254302237),(1563,6510305365),(1564,114905475432480),(1565,954862087452164228),(1566,8117288055794293727372),(1567,8187830322),(1568,8523825231),(1569,69827175915551),(1570,25692736069540179337207812),(1571,688333048816540419273290604562),(1572,6376087637),(1573,52231164649497),(1574,14462679751585358856222),(1575,15952663001186538795149480332208685060),(1576,1139548160047939757),(1577,141304223744064),(1578,141304223498319),(1579,696387),(1580,12913153249393488076830),(1581,172883715090398951496483933214628271816710),(1582,20605184107796781495969785073182982172),(1583,5704925261),(1584,59929558425677),(1585,6510207008),(1586,11695532999000167858180),(1587,9224480020229442814084),(1588,5704917069),(1589,2147688455),(1590,436900844190040081),(1591,572024227046498351),(1592,12147990552),(1593,37480611550194927575646236),(1594,35738288857105),(1595,35736074264598),(1596,34636764012569),(1597,106115154485412),(1598,118479416146543790589607942),(1599,9076653869361651925015),(1600,1139548708125704244),(1601,16980484196),(1602,9445746397716005068960),(1603,9445746397716005101728),(1604,1139541012483932224),(1605,1139548708125802560),(1606,1153060609606852828),(1607,122604070322238),(1608,1135035763589218428),(1609,71334740861516989100040349),(1610,17614096571489056502119677199265087492),(1611,1148542164492017842),(1612,564532698138107373520033136656),(1613,12214222855),(1614,6174711875),(1615,819754649997312054),(1616,6510313551),(1617,123157449801756),(1618,50583642480708),(1619,13466600604851732316226),(1620,1031425481885761709),(1621,572024226576588825),(1622,477897147109416773485173669941),(1623,207996898847158477818741964804),(1624,2048768509300306193827614299308036),(1625,12147990607),(1626,1153061708850094302),(1627,486447590608248900),(1628,33551602663466231138893873),(1629,549493036313624595),(1630,12147990612),(1631,53332488216599),(1632,122604070346814),(1633,5704810515),(1634,127008962420909),(1635,126455984734236),(1636,549500184615862322),(1637,8523368657784315240595),(1638,819754647782080540),(1639,99517346324612),(1640,99517346119708),(1641,3984965149814021595204),(1642,1153027619828375712),(1643,572024230268117079),(1644,572024229194113079),(1645,77078097811945552831226054),(1646,14499438109751106387972),(1647,609135718301478805002182140038),(1648,9076622342513851834518),(1649,69826370846771),(1650,9445746394417000456352),(1651,125358017413317),(1652,8560302678878136598664),(1653,819743653069250706),(1654,609131789255712046175146475545),(1655,21103563479053288078062407182604320830),(1656,38387305919409498479984711),(1657,571992890495377430),(1658,137451705442451),(1659,9298285017520598450300),(1660,55528894382085),(1661,128654404575399),(1662,2109625640120602663034315274764292),(1663,74357498236007315762520214),(1664,8707908163813372436644),(1665,140754468798693),(1666,53328260309014),(1667,307029079380134328772889460740),(1668,140754468831467),(1669,140754468692181),(1670,4058752127208774099017),(1671,109407715909654),(1672,423386197889835033),(1673,69826371108955),(1674,4058752127208035762198),(1675,828753601907531785),(1676,2576170576490284032236265043787782),(1677,990910679707459780),(1678,572008833883758630),(1679,51682885673030),(1680,5152341173534668555019712390946969),(1681,74356907868128918665347224),(1682,9335115478367811109028),(1683,14499802907367096500228),(1684,7969822186295729070103),(1685,68726725304412),(1686,563003286043729945),(1687,127555698212997),(1688,68725987008597),(1689,38219645809701935935446107449555689524),(1690,21103644591356310488466182758950109190),(1691,982961267046021354363690205188),(1692,4612172464368527310916),(1693,1044931882184392837),(1694,1031449121452834983),(1695,91813382119477),(1696,3800421139085892444185),(1697,47833453846550),(1698,563003286044188704),(1699,4990007617582793537179848369430674),(1700,463922444504735766),(1701,8560226109437932765329),(1702,1153052360450842800),(1703,53332622319625),(1704,1153061709118496927),(1705,1148555359906701527),(1706,9076798001594171465926),(1707,869290396399935622),(1708,112711553024157),(1709,1108014716520554662),(1710,1044941228570099876),(1711,129208120172745),(1712,139104999932109),(1713,139104999809181),(1714,17114833116),(1715,982954919004746136508650536964),(1716,140204712976574),(1717,468430992672432175),(1718,1040432131048939656),(1719,7969817686545936883848),(1720,8375812720143709167750),(1721,968391031162069145),(1722,828759099466383399),(1723,4460688068078809726915169061851819083729092626),(1724,572010485164761120),(1725,486445941139349572),(1726,1148524020201087152),(1727,8634058123377103831192),(1728,631420150498008126055739801686),(1729,1148557008569901229),(1730,16845996156),(1731,75565981279679744934830142),(1732,9335178522160624312373),(1733,138551350435869),(1734,534847829968320378085479334021),(1735,9445881518899301408958),(1736,40134322102277),(1737,8560118009301302313093),(1738,8560194574893215678609),(1739,8560194574893215678617),(1740,828757450333233285),(1741,1144045712898310318),(1742,1139532216055193628),(1743,572024229395415071),(1744,7951019038277249810684646955024390),(1745,1148555360443310255),(1746,1153027619828457648),(1747,138551351279669),(1748,66498890031626628633772164),(1749,1135033562820296757),(1750,58337681387912967446831238),(1751,1044962114592628775),(1752,1067478470241067140),(1753,12282405037),(1754,140754468946013),(1755,139100973080730),(1756,1026920229701976092),(1757,1144031415488520318),(1758,42041845651762810675159190704195379232),(1759,8560320675682781823109),(1760,1031434827935907973),(1761,572024229798092847),(1762,1044936280230731909),(1763,74357498235982576751108272),(1764,563003285104205849),(1765,1107986675685277831),(1766,125356473090076),(1767,69827377872990),(1768,1135012671294472216),(1769,9076626847213796245663),(1770,2832539047013171233734845940609237237426544737),(1771,2150185509078721673959301611405318),(1772,463926292795432998),(1773,436900845800628241),(1774,436899746289295377),(1775,999917328065290387),(1776,8449622213886928822429),(1777,8560158546095391252613),(1778,9076798002144061472947),(1779,138551351410741),(1780,135252279746735),(1781,8560190076241860485272),(1782,121502813560905),(1783,1153060609606901989),(1784,117110069239860),(1785,139104060407931),(1786,77380624540873864767873077),(1787,130857454854279),(1788,1107991623554752678),(1789,8560194579841554874513),(1790,1112518865903722660),(1791,76776013926494733608566938),(1792,1144042962843959422),(1793,436896996301971481),(1794,1153060609606901933),(1795,1126029111405682842),(1796,74659729681894429093560452),(1797,463926292661215268),(1798,633901773785365329449044320329),(1799,628949106048811746990665121946),(1800,8560302670631463493768),(1801,1112518865701675141),(1802,139102986444973),(1803,1153060608667246805),(1804,999920078253867165),(1805,1135012671427887157),(1806,1135037412856406140),(1807,74356907868130567932788888),(1808,74356059205296692592320662),(1809,44532368613393),(1810,140754468946155),(1811,1153060609606770845),(1812,1126020316118007965),(1813,120409275383965),(1814,792729753295814796),(1815,106115086336028),(1816,121507108528181),(1817,140750441873568),(1818,1153027619627073696),(1819,9445881489759491326086),(1820,69827176415279),(1821,74355727132375418844348550),(1822,140754468823260),(1823,140750441922720),(1824,14160724053),(1825,990912325283455116),(1826,486445941139349577),(1827,59380406591561),(1828,122608365330557),(1829,1153052362061488304),(1830,140204242903215),(1831,819754648520278044),(1832,1148553157863170223),(1833,21103725760616665366375855197088481352),(1834,17181941980),(1835,140754468741277),(1836,106114617524378),(1837,486445941139087396),(1838,140754468946125),(1839,968391031631978653),(1840,76168968148188647481917488),(1841,391847256133115929),(1842,572025878663061566),(1843,140754468642973),(1844,8191327264458348740791),(1845,9335106465120168443968),(1846,54429986775078),(1847,1148541615004516551),(1848,8154415749262129758261),(1849,9224335911640584355991),(1850,4665484111257146288204058058301505),(1851,1044962122512498861),(1852,5192923331761314468430139832377428),(1853,9372085521654668328988),(1854,1108004270019068039),(1855,30239120105491),(1856,1148557009979482332),(1857,1148553160078016695),(1858,9445881513402145972425),(1859,7969930299079227113481),(1860,1148555359436939479),(1861,8560320691627646886052),(1862,9408979025750845300893),(1863,1053968771273293926),(1864,8634058123378244501636),(1865,1053962173263945860),(1866,1053968221517553861),(1867,101553347939368097936900112),(1868,1053965472738410592),(1869,1053962173935091798),(1870,77379554490086765215948960),(1871,74357571995958167096451285),(1872,1139548159443632180),(1873,55531042054180),(1874,7010591510956984156304),(1875,1148553157191975062),(1876,3837341646082565283910),(1877,8634085144973324542048),(1878,76473192175779618567659616),(1879,9335110973118714773668),(1880,9334975834339407011985),(1881,1135023667215499317),(1882,9335119983065339117739),(1883,1012665479947595263106229518340),(1884,140203236311206),(1885,9408979023553500029150),(1886,9371905361728467091509),(1887,8781713156156256149680),(1888,8781713156152967176329),(1889,77078097627279823683657872),(1890,1053967671761666148),(1891,783714856385847430),(1892,1053962173263577112),(1893,8560320698774472695972),(1894,1040423333747884166),(1895,869290396399902854),(1896,42208120937321059761590064915854639254),(1897,8707894651364685750405),(1898,140200484511891),(1899,5192928283521803664847668568522886),(1900,9445881510651353235601),(1901,1040435979809398934),(1902,121502545199136),(1903,76473302901278407562469462),(1904,76473192162267170082062360),(1905,973051398690463094309457543172),(1906,9224480039473245470854),(1907,999920078253891741),(1908,116558769889364),(1909,117658281517142),(1910,138549002444924),(1911,314473646127153998485709750338),(1912,9335092958719265833160),(1913,436900847075991583),(1914,139104999932077),(1915,963840145755758654),(1916,572010484829167686),(1917,94568469504053),(1918,8707642415697001283718),(1919,76473007478623960367726726),(1920,810733704632631361),(1921,1139536614974365860),(1922,84327261742431616452657158),(1923,9335119983066211582004),(1924,1135012671294505025),(1925,139104798605485),(1926,455617247499204231463313268809),(1927,963869286773473345),(1928,6308945927),(1929,7379400247656378327068),(1930,8486403079599613861916),(1931,139105000005852),(1932,314473646016451012196487979058),(1933,954862637879017556),(1934,4686035998007800537153),(1935,1643068315886424186586741948481542),(1936,8449581680390435315910),(1937,76473192175779617627676768),(1938,887268507200036900),(1939,810728206134911041),(1940,1035913683047817269),(1941,1035926880811532353),(1942,56631627399206),(1943,172883715212100837664991919292865285586950),(1944,74356870898046587466571838),(1945,16980418780),(1947,65289410742095106194260000),(1948,1135006072681209921),(1949,123155839656032),(1950,1144013821423272062),(1951,83019436843093),(1952,3837386685926861209608),(1953,1008905832602157152),(1954,954847239279747125),(1955,954862087518715969),(1956,1135017062092513333),(1957,954862087317389377),(1958,71335183677961896250147016),(1959,64684172879880563653861441),(1960,123157450268768),(1961,1008905833407463520),(1962,7084364959956171677760),(1963,1144000075715321909),(1964,3579091739247999885385),(1965,628943363688170165234767929497),(1967,1153060608197099677),(1969,55617339782617703566205001),(1970,55617339782617703767531593),(1971,4624884621265634791387636911841367),(1972,4665518774182709206688311737614433),(1973,135252279746695),(1975,5152341173534668555011464241553554)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479771,get4 s2479771 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479771 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37525b2c6ef1dd5 0x15bc5708105027e 0x2c2449a413f96ca 0x2d964ad896515c3) (w 0x93a09fc6ef027e 0x104180864715a6 0x1b5418c8dd5121e 0x17c09f80630d9e)) (q (w 0x3d1a02fc02501d2 0x4640a981ad1b7a 0x191420c83d31e02 0x50c2188e7500c6) (w 0x9437783f10632 0x1bbc787413f80be 0x3c5431984288603 0x15bc19c8431910a))) (q (q (w 0x375679483190602 0x1bbc6ea8d33118d 0xf3c32284189bab 0x375403185ef1e03) (w 0x1bbc1f88143027e 0x3c0209fc05f004a 0x34a45374dd580c6 0x3c3c2b781431b7a)) (q (w 0x17c18c8e7500c6 0x17c7a380250dde 0x17c18080249a53 0x168428d8d888603) (w 0x18c18c8153035a 0x191c02c8a529b13 0x362402081191b7b 0xf8c19c888500c6)))) (q (q (q (w 0x15bc18c862f0852 0x3cda214c3f11e52 0x21ec69981bf00c6 0x34a4180856f0852) (w 0x1bbc1f886cf0286 0x9609f805f004a 0x3dba02fc0631b79 0x36341d6413f81b2)) (q (w 0x4846908b191db6 0xc0611786ed0632 0x38ec6e9805d0d69 0x8bc376831905b2) (w 0x9418c86ed1ed6 0x52479688fc804b 0x23d410f8d2107c2 0xc6437781210286))) (q (q (w 0x1bbc690813f07de 0x52647f83190286 0x73c75283490b5d 0x23c4031815303b6) (w 0x10a618c856f1ec6 0x15bc07488f71e7e 0x3b406e883c8b5f 0x21fc61888f71a53)) (q (w 0x23fc0a488f90b5e 0xc0441841498286 0x9441581490603 0xeb2012c3190286) (w 0x3ce20a4c0dd01da 0x16be0128f09004a 0x4fa699c33b1141 0x14a462d413f8dde))))) (q (q (q (q (w 0x316e2b786f5092a 0x23c462d805f11ed 0x15bc2148f630232 0x4c409f83f111f2) (w 0x20a447983190286 0x22e46d388ff1056 0x16bc41583011202 0x9618c8143004a)) (q (w 0xce447d405f9e76 0x94464805f111e 0x17e7b38962804b 0x24bc0738b0d1119) (w 0x382c78d413f92aa 0xc0610f82470402 0x10a6670821f1655 0x4746ec8ad30601))) (q (q (w 0xc0618c80db0852 0xc0444289f31259 0x17c09f856f01ce 0x17e321862d0632) (w 0x25ca180cae112b5 0x17e321805f16ca 0xb0c08e8a431add 0x1fca214c31915a6)) (q (w 0x2e3c40888091e1a 0x10a412882110426 0xc6406d82d300be 0x16be10982e480bf) (w 0x92570c2d30632 0xfbc6908f6b00be 0x36c7a181430632 0x190c704405f804a)))) (q (q (q (w 0x2e3c09f896301d6 0x2fea595c6ef01b6 0x2d96109864301d6 0x2e3e2b783191ec5) (w 0x24b44f980e70861 0xc64218cb8f0ade 0x2fec180897297f7 0xc063688b2b16ca)) (q (w 0x2cae07389f31109 0x17c1808f5305c9 0xc6401280db05a6 0xc6428b8d2080bf) (w 0x28bc10882508603 0xb4c18c86470852 0xc041f8842999be 0xc6401280db1ed6))) (q (q (w 0xeaa28bc05f0286 0x28bc50083d30086 0x3ac32380db0832 0x17c28b86ef07e2) (w 0x1ad202fc143004a 0x1bb41178f6b1ba6 0xb4c18c80ef00be 0x15c409405f804a)) (q (w 0xc647b18b2a8a2f 0x24b2595c8110ade 0xc64595895b1ec6 0x18c02b85170ade) (w 0xf8c1dc84008a2f 0x24c44b0896b0c5e 0x145c4b0c96d12ae 0x3484023802515c2)))))) (q (q (q (q (q (w 0xc6402f806307de 0x145e01280db0286 0x2b86368806316c9 0x3da409f84311021) (w 0x11c57089610632 0x36c377806300ae 0x4fe02f80250a2e 0x4fc376822f1c75)) (q (w 0x17c01f805d01de 0x17e01282d30632 0x15bc7b1842911e1 0x20ac18083f111f2) (w 0x36c02f88ff11f6 0x4fe0a18319004a 0x4fc3778f5511f1 0x4fe02f88fb004a))) (q (q (w 0x3d9447c86ef1a41 0x4fc03188f107de 0x23ec18c814311fe 0x3d6c418413f80be) (w 0xc640128143027e 0x94077805f11f6 0x234202fca9b004b 0x1bbc180413f81ce)) (q (w 0xc0458e89688603 0x25c409f88970a56 0x17c468814301b6 0x10341f7405f804a) (w 0x9402f895e827f 0x3bc75e88d080bf 0x1cda012c02500be 0x7cc2d0405f8c0e)))) (q (q (q (w 0x1b34395860a8287 0x22bc1dc88a283e7 0x3274608832c8603 0x326c2358c08881b) (w 0x336453387370df6 0x10c666e82ee8853 0x33bc3e785270fd1 0x119c1f386fb0dfa)) (q (w 0x131477b8ef91576 0x1a2c10f86248a2f 0xa143d482289063 0x171c73687db0e66) (w 0x112428e86c10b8a 0xee42f58b070bce 0x2a60548c6c8b8f 0x1fca2f3c6830135))) (q (q (w 0x19cc2f5c011001a 0x27c616a89f092c3 0x10343c680010229 0x377465f87810ee2) (w 0x2cae21f84b495c3 0x2d962d08f1f0b39 0x171a5fdcf331201 0xb41ed4c09941e)) (q (w 0x316e3828ef487b7 0x31b601c803b05e9 0x3ab246ec1b511b9 0x1b546f24cdf8a8a) (w 0x329e653866699c3 0x33be5548a0f077e 0x29c453a86e11bfd 0x1a2c4a34d21976a))))) (q (q (q (q (w 0x1b1453387330ad2 0x1bac17a82f1043e 0x251e1f58bb5020a 0x2ed651780330831) (w 0x12d421f88dd0fc1 0xa1428d859d0b42 0x1bec37e82ef1e2e 0x299c39b86f30d86)) (q (w 0x394a6c4c34f0e6a 0x33ba394c6fb0e52 0xefc39487330d1a 0x18bc2b68a0f0772) (w 0x11ac6c44cef8b86 0x36261a78c6d0e6e 0xbba6c6c0ad132d 0x36f613f828119c6))) (q (q (w 0x2fea6e9c5731b1a 0x325fdc51b0a52 0x1574039821b15e6 0x37963828c510a92) (w 0xb740ad8e070021 0x38263358c149bff 0x293477c8daf0e6d 0x1524335891e9b5f)) (q (w 0x394e3908e5d0e3e 0x34620d0c1a102c9 0xb2436685b3044a 0x125424c81149ceb) (w 0x329e2218ca69d4b 0x201440684790ee9 0xa1430384798d26 0x15c426587370b46)))) (q (q (q (w 0x1b0c37d86fd05de 0x15bc1a78cd90d8a 0xcbc0d083349d5b 0x248437a8c3e8343) (w 0x129c07983ae987f 0x141e24d85069d7b 0x268276dc2dd1079 0x3a46d34b6b96d6)) (q (w 0x393e727887c9e03 0x3c2607580db1105 0x220a153c2a71c59 0xce443e80d901ca) (w 0x22da716c02511a6 0x38b60128e2d1e12 0x30226fec20f1bf9 0x11bc5704c098c6a))) (q (q (w 0x3012237c225162a 0x1bac6b1863d1ab6 0x207444e846f1162 0x2b86262821f114a) (w 0x15bc77c805f0a2d 0x356e27b88ab07e6 0x1e141128ef11161 0x30446ee81150f1e)) (q (w 0x3c5c2b9851b0aba 0x1c142d98cf31b12 0x21e4452881d113e 0x3bc6451889d0672) (w 0x134c31e86a50c49 0x152470c87230e42 0x11bc57088b10952 0x22bc1808c090406))))))) (q (q (q (q (q (q (w 0x227c3828cf31de2 0xce443c88a5103a 0x16cc6ad84c5043e 0x13b4451889d069e) (w 0x22741a785b31ab6 0x23fa237ce2d0262 0x293439b8daf0c0e 0x181c52f44d38ade)) (q (w 0x15bc526873709a6 0x11be23788a894bf 0x1692570c6431a49 0x1e2a692c3831b1a) (w 0x12ec08a801f081a 0x2b8428d8c11197e 0x83c4d681f518da 0x16cc679834f0d06))) (q (q (w 0x1dc45458b48881b 0x1f4c110822307d2 0x1e2c3c7878d065a 0x1ed460e4d5b822a) (w 0x33641c186fb0546 0x1f42b981b5197e 0xd3c6368d5b0106 0x356e106824a836b)) (q (w 0x36be23584690e6d 0x1c31a87a30411 0xd3c6d78c6d036a 0x36440447a383ea) (w 0xb7c00a82050bde 0x17bc07288089e13 0x30c24c84b90772 0xb7c0988c570f46)))) (q (q (q (w 0x1fca3d1c5b319e6 0x1e8c44280d901ca 0xce420689ad1e12 0x1314716846f0262) (w 0x15bc6c447a389da 0x71c5514d89881a 0x2a8e75685170ae2 0xb7c775ceeb1e1d)) (q (w 0x36244d68f091546 0x11bc0988ef71b5e 0x38b41a782c915da 0x13de3d184f707e6) (w 0x302c3d1c5d11505 0x83c57085490aba 0xecc5cc4aa38d06 0x1a0c551887f1436))) (q (q (w 0x368437d8c1c95db 0x454041807d197e 0x1dcc3b6832d0f1e 0x3686510827c9b13) (w 0x2c5441e865f00e6 0xbcc1aa822901b2 0x1c6c487ab1342 0x80c102887f1986)) (q (w 0x2bb447e83b9161a 0x13b447882e30402 0x23cc1648131098a 0x21fa003c82911da) (w 0x23e46188f0d97c6 0x11bc71684f7000e 0x11be774888a800f 0x1e0038f4511ed))))) (q (q (q (q (w 0x1ccc3c782850f09 0x36bc25b86c31d4a 0x16be18f85ae89ef 0x14ac4074ee985aa) (w 0x3ac36580db096e 0x84406d87fa9e37 0x226478fc31f13b6 0xbba796c0071e53)) (q (w 0x3be439b8a670c0e 0x3cd61a7856f0a2e 0x15242ae87a31819 0x1e8e341820f15c2) (w 0x1c79bc0e51589 0xe0c6e985a49e73 0x21ec0df852b13e6 0x36bc63680071e72))) (q (q (w 0x29726e9ce2d069e 0x3cb46e98f39863e 0x36c075883c9ba7 0x374c79dc8b91e5b) (w 0x3ac40d4dd3800e 0x3d0e4628f3f81b6 0x6d2003c0071ba6 0x18d46618c09040a)) (q (w 0x22bc180889f1146 0x36bc2d98cf31de2 0x2c1456641b5869e 0x146c2a4855d180a) (w 0x1c147af8f170e36 0x1ca4589471b90f2 0x317c73a86cd038e 0x33e46c48499021e)))) (q (q (q (w 0x22c431785c30446 0x22bc44f87051a42 0x4c40da83f30e36 0x31b419c82c9000e) (w 0x4141a78daf0b66 0x43e2628e2d19e6 0x16920dacf091359 0x2b60e38383015a)) (q (w 0x36243c782210f0a 0x32746088cbf022a 0x36bc2d98cf318da 0x1bcc5b5471b869e) (w 0x146c7858ef50db2 0x43c20681b50e36 0x38b41a780070262 0x2a4151410f898a))) (q (q (w 0x30743da88dd0706 0xa1421440a99b5e 0x3be439b81c707c6 0x15bc7568f350ae2) (w 0x6d61a78daf18da 0x16cc0878ef71dd6 0x43e716834f004a 0x362408a82211779)) (q (w 0x88613f8d8c838f 0xe0c2d282811b19 0x10362b98ef28547 0x10a617784f705e1) (w 0x233227bc51b1e65 0x6d468e4571928e 0x16920dac34f0ade 0x10a2110c3830442)))))) (q (q (q (q (q (w 0xd3c214c0ad081a 0x1ca64108b330e37 0x171466c898b0d99 0x15cc05448dd8df6) (w 0xa1405449478106 0x33bc2b840a98e6e 0xee445f80a90ad2 0x1400082070972)) (q (w 0x1e944a381151d4a 0x41446e8c1d0f22 0x20841a782ef05e2 0x646388c11176) (w 0x2b1400a8c65068d 0x232c00082cf05a2 0x14ac785887b0f46 0x6d444c87290a36))) (q (q (w 0x4c408788211176 0x38b40038711004a 0x1e0738f1a8003 0x2a61a78c6d0851) (w 0x43e407821113b5 0x10a618f80db01ce 0x4c400380a90a56 0xb8a000ce2d0002)) (q (w 0x3072003c2c903ea 0x1b3437d83450f7e 0x304466189ad0bba 0x23f467c8d890932) (w 0x23cc388887f1546 0x2274164882911da 0x286c00f8d888ae3 0x15c42958c11135a)))) (q (q (q (w 0x23b44798131000e 0x1e4d08a4d1052 0x171c2b8c1f50451 0x18e460e88fd0f5a) (w 0x23c431688ff16ca 0x134c30386fb050a 0x2aec089873714be 0x1c2b78c311df2)) (q (w 0x23cc0988a4d1342 0x2c8a003c82911da 0x39443f44d38c5e 0x1c1443f8cf5107a) (w 0x193e346864e8b8f 0x1ec43d382570452 0x1da419682f30fc2 0xefc2f08d890ee6))) (q (q (w 0x1b1c57688fd0406 0x12dc100801f0d86 0x30444d68a1b186e 0x4c444e85c70a56) (w 0xb2441488ed11e6 0x38b400383550692 0x30c42e342578002 0x38b4003834904ae)) (q (w 0x60008f3b0002 0x447b8f3f1e95 0xcec07388b68003 0x39406c8d32800f) (w 0x171e79b887a84af 0x1ca6039820d1b41 0x379c32f80d9107a 0x240437a887f16e2))))) (q (q (q (q (w 0x2ccc05447a79e76 0x3cea054c52b0262 0x1c47447b1867e 0x1c19e887c800f) (w 0x2252003c8d311d2 0x39c43c48dd81ce 0x95e12b8da69317 0x2cec29486cb0e35)) (q (w 0x31b412b85c711ba 0x2a4003834f0262 0x1ec43d34007800e 0x401280071202) (w 0xcec07388c4800f 0x23dc4ae833d1116 0x316a000c001000e 0xdf45f940078ab6))) (q (q (w 0x2d54407808f011a 0xadc13a8279041a 0x155c6ce89070ce6 0x21e43828ef50a8a) (w 0x4012833901d2 0x2a66738d1a804b 0x9d410680dd086d 0x3034339825f056e)) (q (w 0x226475085450aae 0x9407788230e0a 0x478080258002 0xcf4074887a8e37) (w 0x4012871b119e 0x1e1a012c00101de 0x18d4542471b8ee6 0x9469480008f4f)))) (q (q (q (w 0x962e88eae8003 0xbfe00082ff11f5 0xbfc3d8cf511191 0x39c46440018002) (w 0xbfe19e888f0676 0x282246ec0011535 0x36c79e4a0981da 0x446e88d114bf)) (q (w 0xe458788148003 0x2a6e37d873491bb 0xe9c1d184b91219 0x1bf42b687349547) (w 0x17441008a82958b 0x17ea541cc05166a 0x190c1078aed960a 0x15742a48a830d06))) (q (q (w 0x3112541c7051e2e 0x2cd425b80190406 0x22bc0e2813b161e 0x97c5d44b1390b2) (w 0x3b2443186731647 0x1c142ae85491bfe 0x2cce38280011dea 0x80c3c587c90789)) (q (w 0x3114634811707f6 0x169400c8b1d0976 0x4ec5878b35096e 0x2a0c5898b33038a) (w 0x1f2620680011822 0x247c491867304f1 0x1b477a855d0a92 0x22a40f88a0b056a)))))))) (q (q (q (q (q (q (q (w 0x1c1416c890f0f92 0x311410188e48f93 0x2cd425b8a830032 0x237c0e2813b161e) (w 0x420687c910ba 0x21c467c81c68f93 0x8820e3c2c91942 0x71a110c40d1942)) (q (w 0x21ac60881b51506 0x33cc0568221038a 0x1f24173834f0b66 0x455188dd081a) (w 0x477a8858836b 0x353a0e3c51b0e0a 0x1e2c029807d188e 0x12e41e0832d0ef2))) (q (q (w 0x1b2c16582cd167e 0x1b3437d87e880fb 0x12e402985dd0ef2 0x367c6224221967e) (w 0x4ec54582210d86 0x33e40e28c63161e 0x1b323e4c2e30406 0x8842ee8d4f0e5a)) (q (w 0x1f241a98c450972 0x1f467c82e30406 0x7146318b0f0276 0x168c77c8c2a8443) (w 0x1f1c1e283fb07ee 0x6c1968b5d0f16 0x1b2c16582cd0972 0x1e44623873687ef)))) (q (q (q (w 0x1bec68c8c1d0502 0xa045de472d8a4e 0x1cb455d8733022e 0x1cc33e827c8e5b) (w 0x22bc39680c31012 0x1cb61c182a10402 0x1cb42b98a9b128d 0x3b12396cc631516)) (q (w 0xc340ae82391642 0xb645e68331060e 0x1cb41a488e50e0a 0x3c2c1fb82e30402) (w 0x2c3c0828221115e 0x149c0e381c50276 0x146c3828f170a3a 0x640fa8b368e5b))) (q (q (w 0xe0c54589ad04fe 0x36bc0e381c50276 0x1cb41a785b319e6 0x83c3418ae0838f) (w 0x71c62d88a88e5b 0x2a8c46e81b50a36 0x370c79541b58002 0x3c3c44289d113de)) (q (w 0x1b0c05383fb0ad2 0x2c7425d80190926 0x2cd425b85a50b42 0x71409d8887081a) (w 0xb7c4458b0f020a 0x7d413f8b36838f 0xe0c5458cf90f93 0xd3c16485b3135a))))) (q (q (q (q (w 0x149c39685ef0442 0x2c3c53681c70a36 0x221c43c81c50276 0xce40da88571116) (w 0x416f8aa311ba 0x1f603e83f6836b 0x30a439a8c4b0af1 0x25ac10187690fee)) (q (w 0x25fc04f806d1dfe 0x443782d9121e 0x211442189151282 0x22b419c888f0e0a) (w 0x7d462741c78402 0x16cc679810919b2 0x125c00f81c711c6 0x12dc58e84bb0d86))) (q (q (w 0x210c48a8c11166a 0x1cd20e3c00110de 0x1fbc614853b0a06 0x12e404f83c11776) (w 0x1b14365897f18be 0x25044d682e311c6 0x223c4228843122a 0x17be33e89b887ef)) (q (w 0x1c14422897f056a 0x345c1c1472d8402 0x1bec63948dd8276 0xa1439987370d86) (w 0x87c46e81c1166e 0x238c1a785b319e6 0x814101872d0646 0x3c5c4b583f70402)))) (q (q (q (w 0x223c45681c70a36 0x250438882df0672 0x44378705122a 0x1cca0dac1b512ae) (w 0x1de402941c78546 0xb2c1668b3f065a 0x149c03e42a38d96 0x2c3c4d68b3505c6)) (q (w 0x71a03ec1c50276 0x71425b840d0d86 0x25fc4a189b887ef 0x2be2396c97510a2) (w 0x25d43968d850d0a 0xa841fb85270442 0x213c49082df1cc2 0x23a41008c37129a))) (q (q (w 0x29c4e843f78676 0x6425d85a507f6 0x45c24a86cc8e5b 0x1e7c104800503f2) (w 0xd4c6148d190f1a 0x1914765492386a2 0x25fc7a486d71b0a 0x25d4491809f009e)) (q (w 0xd4439685270442 0x214447483f706a6 0xb841008c37161e 0x213c4a6807d0032) (w 0x71409d833b1242 0x398454587c88443 0x64110834f05de 0x2c3c09d807d05c2)))))) (q (q (q (q (q (w 0x2484427894d038a 0xcec6d38de712de 0x6d416f80011532 0x1c8a03ec1b51d66) (w 0x3b220dac55d0d0e 0xefc25d422182ba 0x1cb667d8c3287ef 0x15823e4c19d1c31)) (q (w 0x152472149238c2e 0x19cc12f8274928f 0x2bcc03984369507 0x1c144228e991bfe) (w 0x1da43f7853a9537 0x1c8472e892295c3 0x323422a8a889247 0x2c4e3828e5288ab))) (q (q (w 0x87c590c0470495 0x26ee4dd897e9667 0x4e25aac33d111d 0x6c54e4b5d9a9e) (w 0x15cc2cc813b026a 0xb345338abb0972 0x26b436286cb0596 0x20a44768b3505c6)) (q (w 0x23f41e08bba953b 0x22741a28c510f72 0x1c14388882911da 0x217c54e88fa96cb) (w 0x2a7603e88f70002 0x2ea62ae85491815 0x23f44d3c203134d 0x23b44798649004a)))) (q (q (q (w 0x7c1d982011052 0x30263dc8344977b 0x30ae47e82031a0d 0x2ea2619c0731079) (w 0x3c5c6154ba9977a 0x20a447681671752 0x2ea6382801f0e22 0x11f4029877b0fcd)) (q (w 0x4ec0538c6907f6 0x21fa5dec4bb0b4a 0x7c5de81bb1752 0x23ec61b84bb1822) (w 0x30ae000885f1753 0x234c3b481071341 0xd1433e89bb0f72 0x23f41018205113a))) (q (q (w 0x442f870517f6 0x1c44415882911da 0x23ec295887f0402 0x1f447b8a9d1856) (w 0x2fee34586b8953b 0xb8c3658b650971 0x23ec59a851b0a56 0x182a5b2c07d11ee)) (q (w 0x30cc13e4c2b8506 0x33d444e8a210cfa 0x1c145d4852b10fe 0x80454e834910be) (w 0x23ec47b800116ca 0x1f9c74b4a9d80fa 0x24023f3c775180e 0x2f7a5b2c8fb0e92))))) (q (q (q (q (w 0x19046e784ff07de 0x17ec400864b0c6e 0x178422388fd0cca 0x12ec47c84930766) (w 0x197c6988c371676 0x1bd447688f316e2 0x80447d88f70a52 0x23dc54e890116ca)) (q (w 0x215a03ec00100fa 0x16940df844798e2 0x2a244398f2f18d2 0x12ec1d9881510c2) (w 0x200625b86c30e6a 0x33bc32f8df30e69 0x218a54ec7111552 0xbbc42e4b658422))) (q (q (w 0x21cc314821f045e 0x2c1c677868b10ca 0x21c439a873310da 0x200436586c3092a) (w 0x219c38880ad096e 0x14ac223480190c2 0x33c5b248019002 0xb4c1888db705ca)) (q (w 0x20041a4834f10ba 0x403e885b10de 0x218633d87249003 0x2c1c46587a31131) (w 0x3ccc75188ca8f47 0x2e4a3d1c7a30a36 0x30343998acd0d86 0x1ae42ae85490d16)))) (q (q (q (w 0x2b3632386751e66 0x30324a9c54912a5 0x2d9638289531ac6 0x232c67788cd1abe) (w 0x15bc23a88c7159a 0x1c442d085a50ad2 0xe0c15088c11176 0x1b7c19a4acd9192)) (q (w 0x18a45e9815d19f6 0x233433586a5181a 0x303c3918d631dea 0x230445d88c9153a) (w 0x329a54ec7050c8e 0x33bc2d187370c96 0x231a5c9ca6d1552 0x232c5c98517153a))) (q (q (w 0x1c44566851b1e66 0x22fc46488c11176 0x2a763358b468a2f 0x15bc23a88c716ca) (w 0x2b4c32385a10b4a 0x208c16c8705121e 0x2d943358722959b 0x106a5a3c51b0e0a)) (q (w 0xf84416847500b6 0x13e42b78ef90b46 0x29d45668b47118e 0x1c1467a832f0662) (w 0xd241a788b705b2 0x1e8c45f86470a2e 0x232440081c50002 0x6c5de451780fa))))))) (q (q (q (q (q (q (w 0x14ac50d813b0f47 0x71428b887b159b 0x145e03e88c91002 0x1fa43bf86fb0fb9) (w 0x1f9623e87e50fc6 0x1bf41a387bf0fc1 0x31bc4cb4b478df6 0xe0c64e8b65968e)) (q (w 0x10346d781670e22 0x1f42d284771bba 0x2e4e40081c518d6 0x36bc64e8c690fc9) (w 0x7142d2840d14da 0x2e4c0e28c6b015a 0x3bd444f4b939002 0x2ea638886f3168e))) (q (q (w 0x265c5e9ca8b0275 0x1cd439985730502 0x149c28d8c6b1752 0x1f40e283831b5e) (w 0x2e4e4008b9302ce 0x2d1a5a9cb530495 0x71c64e86c31656 0x7142d2840d1b5e)) (q (w 0x4ec1fd87e49657 0x16940568a1b18d2 0x36bc64e8b2b081a 0x21e23f2c1c514da) (w 0x1f9428d852b18b6 0x31ac5c9871100fa 0xd1a536c801038a 0x3c12595c7850f76)))) (q (q (q (w 0x4d409d8117014e 0x318c2d085a50ade 0xd4c1a781c51822 0x20040e28c6b14da) (w 0x12e42e283c49727 0x45c06384990d9a 0x13c6a780490ade 0x315c09a813b183a)) (q (w 0x1ee43df87cb0f1a 0x149c1a783471752 0x14ac28d8c631656 0xd4c1a88c6b1726) (w 0x1c4440081c514da 0x18cc1f4404980fa 0x4ea063c3ff080a 0x45c5874347814a))) (q (q (w 0xd461a78c290f1a 0xd4c60885a10ade 0x169471181c518c6 0x2d921ffc1c518d6) (w 0x1e8c25d4a6d9b5e 0xc4463f47a38276 0x145a587c6ef026a 0x2ce2595c0491946)) (q (w 0xa145fa4b6598ba 0xbbc54587330af2 0x238c1a7810919b2 0x2c7436584971b66) (w 0x3bd428d84b71672 0x4d409d88431282 0x22b42bcc7050372 0x12440085171656))))) (q (q (q (q (w 0x71e20681c68093 0x190c45f8b071195 0x11d415b86bf0c8e 0x2dc454a865f0b4a) (w 0x233c0e286f50a52 0x149c5a3451790b6 0x200637a89210fca 0x1c62595c6630e31)) (q (w 0xcf42234b938cc2 0x29b25efc8751753 0x1cd41c18573068e 0x1f9429585271002) (w 0x7146358921129a 0x1cd423481c6868f 0xd1c37a8529038f 0xd1e5ef81c518d6))) (q (q (w 0x225406f80f11141 0xffe1ff852b0fcb 0x388c608835306a1 0x310478e81c50b4a) (w 0x31ac1ff85290dea 0x145c1a38bdf038a 0x403e80490ec2 0x12ac09384da8093)) (q (w 0xd4633c86be868f 0x1ae413a825b16d1 0xd4e10c86791382 0xb940178a5d19a1) (w 0x12c402443ff867a 0x4d2024c72706fe 0x8044ed451798fe 0x2ea25efc0491003)))) (q (q (q (w 0x3076393837f0002 0xd3c614c3111c9d 0x31ac0e38bdf067a 0x14a437a8c1d038a) (w 0x35647158c0c97bf 0xf6260ec2d9179a 0x307443d4c33805a 0xd3c45b833d152a)) (q (w 0x1c4402482010692 0x1c9c258807d17be 0x20840e281c706fe 0x1bd42948bdf10b6) (w 0xdfc258807d0002 0xc4442e4bdf8e4e 0x23a260ec37f0002 0x7145de4c458622))) (q (q (w 0x311c2958ccc988f 0x33c188813b0032 0x30740e28c451b6e 0x2f7c400834f0692) (w 0x12ea400c7270092 0x2ce40e34c1d803e 0x20540df852b038f 0x111c1bf87270002)) (q (w 0xdfc39380011002 0x1cd42b98a6c902b 0x71c2958527168e 0x7141c1813b1516) (w 0x31ac0e3cdaf18ae 0x2f7c4008815038a 0x1c9c1bf84b100fa 0x20563bb80529003)))))) (q (q (q (q (q (w 0x5744bf8eb11819 0x311a536c7051046 0x14ac0b78a1b003a 0x2f34536401d838a) (w 0x226438282d90662 0xcc40aa801d10f6 0xd3c45b870505b2 0x233c02482010692)) (q (w 0x1f4000885b17be 0x2004393837f0962 0x200442d8821038e 0x12c403e800117be) (w 0x1e0200ec72706fe 0xcf465140498382 0xdfc258807d1192 0x265a0e3c01d0e4e))) (q (q (w 0x15e465148018502 0x21bc45681c712de 0x12c403e88c90002 0x71e00e872706fe) (w 0x15e610582110ff5 0x203a536c6ed163d 0x191c7084b1f8422 0x39c4484b4780c6)) (q (w 0x28463238a1097bf 0x1052623c65f1551 0x1fc0e5441588ea 0x72e24183d880ff) (w 0x190c33a89ab0be5 0x36c2bc43d98eb2 0x2b4c6ca809c989f 0x8ac1244c518c8e)))) (q (q (q (w 0x31763238ad318a2 0x1af435f866b0d41 0x42632c22b0466 0x154c634cdff0e1a) (w 0x38a46484c6f8a86 0x263c0bf4c7f9b0a 0x178a673c25b19a3 0x2012677c3a30752)) (q (w 0x12b470c4d17850a 0x34862a08c0c9a3b 0x26c72a8e5d0ce6 0x3012694c8990e0a) (w 0x1c8472e866f0a82 0x15041854d318e3e 0x19ac2a08ec89b13 0x1c1438f87211cba))) (q (q (w 0x143c32a8c209b1b 0xcbc390871f1cba 0xd2438282d51b6e 0x154434387249b2b) (w 0x1c04381830a9b3f 0x25864b088a29b43 0x3012698c7051a61 0x6c402446818d02)) (q (w 0x386403b8c0c8093 0x374e32985d48363 0x26d26f9c67d0135 0x1c3c411882d17ce) (w 0x36c075880e936b 0xcf42148ba89bff 0x2bbe3778aee9753 0x2d92595c5331655))))) (q (q (q (q (w 0x2d9637d86fd0d86 0x292a714c44710b5 0x38a418c85c7189e 0x390e18883fe9c5b) (w 0x2f341854e7585aa 0x15542a8854110f2 0x313e62789da9d2f 0x173c5434ea18626)) (q (w 0x327e1698c9e950f 0x38721edc45907b5 0x175c4a14e1d8cfa 0x2abe3748aae9287) (w 0x337a752c6e91d4d 0x1bbc1a34cdf8a9a 0x3a9e0738f36868f 0x39da6b8c0411ae1))) (q (q (w 0x1ba47414e778c72 0x3a163a98e849d07 0x243a3d9c0610f65 0xf460c490f85b2) (w 0x38de3aa8e369833 0x2cf21e6c63f0799 0x1b9c1474b3d89da 0x371e36a8dc6851f)) (q (w 0x2c4a756c3191d85 0xc4c5254b139cce 0x38ee6e58e3a9497 0x2b6267fc63919fd) (w 0xea46584ad98dce 0x329e2328ca69963 0x34c26c6c7591b19 0x11ac23c4d318bce)))) (q (q (q (w 0x31961178c6488f3 0x5d25b2c6f516c9 0xdc1514175811a 0x260e63189828547) (w 0x3a323f3cca10fcd 0xb546544e8d8dfe 0x3abe3ad8d029953 0x3ab259ec63f1679)) (q (w 0xb6471d4ead8dd2 0x33fe3768cfe9c77 0x3832632c23718c9 0x10b40ba4e0d8c62) (w 0x2a1e31c8a8682eb 0xbc2627c31f189d 0x62e0c6818b14ce 0x61462186c505e1))) (q (q (w 0x6360068c66830b 0x2cb2257c0d7095d 0x33ec1814ce399c6 0x287a758cdb30622) (w 0x33c21b4a1f8622 0x3ac41728bd1005e 0xb541978db70622 0x19642ea4eb18e0a)) (q (w 0x49c0178c668cb3 0x287c37782e517a2 0x7044614a1f8622 0x1bb4117830c8383) (w 0x38a619e8e289187 0xec3064ec390ea 0x2ea43f24ecb807a 0x36c10888a09de3))))))))) (q (q (q (q (q (q (q (q (w 0x3b0c778833d1496 0x18cc31789329497 0x3dc07188629267 0x3bce33d8c009de3) (w 0x3bde07080f310c5 0xeaa77fc67d0131 0x1d646464f018066 0x19145048a54991b)) (q (w 0x29fe3238a7e9413 0x434671883105e9 0x120c33f8c929063 0x140c24d84ca9927) (w 0x3c1624d84cc99c7 0x130c60180e10755 0x36a66018da89e13 0x22826a1cd431659))) (q (q (w 0x4a785c0e301ee 0x100a78dc0e101e6 0x1afa01bc03d006e 0x4346a1403d8cfe) (w 0x3dc07180129a87 0x17ce33b85f29e3b 0x334233bc21f05e9 0x3cbe12d8f2b80ee)) (q (w 0x146279acdc3132d 0x337a79bc4e113da 0x195419a4f3d8e02 0x31606281349e8b) (w 0x3e276ec5691db9 0x3a4a7a3c41d0046 0x3a4e60184c30792 0xbd2688c56f1a21)))) (q (q (q (w 0x36d42d04f498c0e 0x88c59b4db58e0a 0x3d2e17782f1044a 0xb7c1a78a4b11d1) (w 0xcf416f8e2c9497 0x292c19e8e4f1496 0x31347774a4b869e 0x171a626cc410fd2)) (q (w 0x95c716c8cf067a 0x95e1bf8a4b1ba2 0x21aa525c06314f9 0x1c9c1bf8001038e) (w 0x3d4612b8d8d1ba3 0x249c758811d02c9 0x39c6db80db01d6 0x303a189c31317a2))) (q (q (w 0x97c3ac8d9f1a42 0x374419c832f1132 0x348616c87050692 0x19f460a8e2b10f1) (w 0x1d64758ce3d0e4a 0xd246e88d211d2e 0x1d645534d2185b2 0x3d441898d20954f)) (q (w 0x3652189c34904ae 0x395c43e4d21869e 0x1d6469088b70672 0x95c1a78dd10626) (w 0x3c004886284af 0x21d419d8ec28627 0x36563358d889a43 0x3a5e38f8e5d0e42))))) (q (q (q (q (w 0x1d644428eff1145 0x1c9404c8d889d87 0x12ea04ccd9f1506 0x391c32f87250a36) (w 0x20126c4c7590772 0x38a2041cc4d0106 0x36346904c4d8676 0x3bcc3924d8d9ba2)) (q (w 0x1fc1c14e298e42 0x1dbc65c88050f32 0x1fe6d785750aee 0x20a3ccc5231949) (w 0x33ba03fc73300fe 0x1e6403f8c9d0e2e 0x2cac5af83b9150a 0x22fa03fc6f50e66))) (q (q (w 0x233a041c88501ce 0xcf44598f390672 0x2a1638b84ba8f33 0x2262652c3b9162a) (w 0x934125831f056e 0x1834507821f0402 0x284470883e10766 0x20c27a864700c6)) (q (w 0x93619d85c3194a 0xc7c0738a7d10f1 0x284671680630c8e 0x165c126807f0106) (w 0xcec508407f8676 0xcec03f86350106 0x20e776889480ff 0x36346e8879900fe)))) (q (q (q (w 0x1504138407f84ae 0x22fc2448a7e849b 0x2264607851b160e 0x374419c8759189e) (w 0x386212bc07f1b1a 0xf7c5a347999c1e 0x2646c4820d1d86 0x21e433e82b71b3e)) (q (w 0x1fc12b8d8d0eb2 0x1fc3ac8e571ba2 0x1c04762407f9ba2 0x305c5038d9f0a82) (w 0x22bc19e89750eb2 0x232a12bc07f1ba2 0x2846438833b17be 0x1d642aa8c17115d))) (q (q (w 0x95c4488a1112ea 0x1ae203fcdd100fe 0x284624482578c8e 0x292e18f86471495) (w 0x1fc43583391e85 0x1fe03f886b08de 0x29fe38185411919 0x3d325a3c6411a05)) (q (w 0x11646194bdf985e 0xadc13e8a2b185f 0x2a543218679041e 0x313e3ac8d309867) (w 0x3c43fd4c8d838e 0x32e643c80df194b 0xd4c4a584890395 0x86432182b71456)))))) (q (q (q (q (q (w 0x1c9c2588cb90cf2 0xc4411841cb838e 0x2974662824b04ea 0x11c3218213056e) (w 0xcf409d89431166 0x72e64681cb0372 0x31a44b3851b17d9 0xf2c51684bb1142)) (q (w 0x190451583b307a6 0x294428b88b686a7 0x145e1a4834f0702 0x38ac25689bb0f31) (w 0xb740ad8c6f0e1e 0xf4c1e5882d18d2 0x208c33c86411456 0xd4c6d343d390f6))) (q (q (w 0x30cc10783d30676 0x32340e58a95168a 0x71c39384b106fe 0x5fc06981b08397) (w 0xa5466841b198de 0x26d4715833500e6 0xd4e36e86e10da6 0x96c0ad898f0361)) (q (w 0x1dc0198279105a 0x30342a98c931ab2 0x22dc16c8bcd1c56 0x1cc41a4834f0ad2) (w 0x6c641182b70e66 0x324c241825707b9 0x20b40698e1918d2 0x8f418640d3856e)))) (q (q (q (w 0xd2428b88b714a2 0x15a475f8b5f19b2 0x56c63780d3019a 0x1a2c54f882d05ba) (w 0x34e37a82b70362 0x1c3c0ae882306a5 0x8f616c8e2a8363 0x2d7c66c8349116e)) (q (w 0x146c0d88e190ad2 0x19b433f8719181a 0x21ec37a80d30cbe 0x2b82069ca95119e) (w 0xb2c25c8c5f0782 0x2a8c59a82e30d96 0x347464842578962 0x80413a8d5904be))) (q (q (w 0x30c2b48c4904ae 0x95e15b8a9f1142 0x38ac1998f2f17e5 0x31bc12b87350692) (w 0x2a7c45082dd02b6 0x25345b28851056e 0x95e2cb84b11546 0x14ec2e28d370fdd)) (q (w 0x12dc62f8c730782 0x2a8c39a8d870972 0x386a165c5010962 0xd241a78e2b05b2) (w 0x150c0ae870f0596 0x25d45b282571c3a 0x369c5518c2d129a 0xdfc54a80d30676))))) (q (q (q (q (w 0x72c0e385970962 0x95e3ac8d2881a7 0x38c404c42cb838e 0x1d6433e82b70e4a) (w 0x26472b88788133 0x71c06982cb0eb2 0xb2e3ac8c1681a7 0x34c19c82571689)) (q (w 0x85c77e40d3838e 0x333212bc00900e6 0xb541a780df1c86 0xee45428e4486a7) (w 0x1fcc1eec63507a7 0x37c40482b71422 0x3c41a987330d16 0x72c3f286f5038e))) (q (q (w 0x9bc673435381a6 0x145e71583330876 0x20446a1810d1e91 0xa64270862b1d36) (w 0xeb4098809d0256 0xa6621d868b0692 0x4d417a82850091 0x2cb408683c119ba)) (q (w 0x6942708e9b145a 0xffc61483110532 0x1b5c36c86cf0e1e 0x3104137806d066a) (w 0x72c40483ad0f8a 0x1ccc06f80f10742 0xd245af85690dea 0x197c53d851b0a2e)))) (q (q (q (w 0x1260e380d305aa 0x312c14080a5132d 0x5fc0d683830276 0xd245af87330092) (w 0x3c406f85170f8a 0x310406982d5038e 0x197c53d851b0dea 0x18472387f28093)) (q (w 0x245c4c7848f0182 0x15e40bb827304b6 0x34762843b1562 0x1240ae815902b6) (w 0x197c336867f0fca 0x34c0e581c706a6 0xa663868e068093 0x22121a9c2b71295))) (q (q (w 0x15a46288bef1bda 0xd241be8b5f0622 0x23438784ad1112 0x82c39380790616) (w 0x29479a4517801e 0x18f41c1813b1126 0x1a2c0d586b9035a 0xd3c66c87330ad2)) (q (w 0x221c16a83ff1852 0x60415b86f51032 0x221431683d2814b 0x1ccc3458a110d72) (w 0x27406680a50692 0x3c28b848300e2 0xdfc098835301f6 0x72c44881c70962))))))) (q (q (q (q (q (q (w 0x97c12d827d0dea 0xadc069820b04ea 0x2740b0830a814b 0x1d6004806b00ea) (w 0x58c04e80710615 0x1d407d800f02be 0x9d412d825f014a 0x4c410582b704fa)) (q (w 0x12444a80d30962 0x191c30c8d42814b 0x2c2444284891852 0x3ec44680310046) (w 0x2fbc25684a905ca 0xd241368b5f0ad2 0x12c40988889066a 0x224406982d5038e))) (q (q (w 0x197c53d851b0396 0x19b433f830b0e1e 0xd3c73a887c86a7 0xffe625880087a7) (w 0xf4c5af87330706 0x27c2478a69035a 0xa4139825b013a 0x3ec00482171562)) (q (w 0xc2c1a9816302c2 0x1bd4052866d0cfe 0x12444a88871032 0x34c0e384b10262) (w 0x12466780d28093 0x3d12052c0d301e2 0xc4462e43538e1a 0x124052887887a7)))) (q (q (q (w 0x71c3ac8e568093 0x1d6474b40a58092 0x71c0248705014a 0x2962aa82ca8093) (w 0xb2e1a78c4514b9 0xffe39983ff0e69 0x1d941dc83c11029 0x1bec37e84b918be)) (q (w 0xe0c54583ff0d86 0x4ec63580d30596 0x25d44a68c570372 0x12419e88b30396) (w 0x1c7c2a08e088093 0x1c143ac80d38e42 0x3652024c1c70092 0x1c7c3908e5d1cae))) (q (q (w 0x25320e5c7590e0a 0x2232165cc410dea 0x225c44788931d12 0xfc021824a87ff) (w 0x145e3a98ac6895b 0x2e9a12cc25903fd 0x195c67d453b8ad2 0x1d0c5b3832e8c33)) (q (w 0x3c43ff47998e16 0x1dc0bf80cf0f8b 0x22d444b8e010aa6 0x1c2c386870f12e2) (w 0x244441f89fa8fdf 0x20561888aae9003 0x20fe07885171025 0x222665187ef19ea))))) (q (q (q (q (w 0x319a48bccf51949 0x20fc65149b581e2 0xe043c48cf5067a 0xe0409a483f8692) (w 0x145c446810d1377 0xcf441f8349111e 0x16c44c78888907f 0x271c40a45b185aa)) (q (w 0x33342d884c5102b 0x124098891704b6 0xb541978331067a 0x16c619e8ca319ea) (w 0x21f444785171029 0xcf4098883f0b62 0x145e16a83490662 0x145c44b8cf50f89))) (q (q (w 0x145e19e83490092 0x263c12d81710665 0x21544b888b5112e 0x12428b870b0fde) (w 0x245a28bc33d0692 0x10ec04e45b18692 0x1ab42bc89b915f2 0x38ac3a587450d4a)) (q (w 0x97c198815919ea 0x1f1616a832f04b6 0x1fbe0788b1d1025 0x35142b487c50dce) (w 0x33d428b85290702 0x95a2d8c3490b62 0x2bd455742578cfe 0x1a94356827c8f8b)))) (q (q (q (w 0x35142b4874b0e8a 0xe04407821700ea 0x21e412d825f0662 0xb541a4832f067a) (w 0x16c428b8331019e 0x105240ac2d50692 0x4e42d28f15008e 0x43458b83b3099e)) (q (w 0x223427c83f1092a 0x4c440a86e70dca 0x165c19e83810962 0x10562d885170a52) (w 0x1d610b807504f9 0x1ab403a80cf101d 0x15a45d687450d4a 0x105443e86e91a8a))) (q (q (w 0x16c443c825f04b6 0xcc428b833d0702 0x1d616a8349065e 0x5643ff82571c01) (w 0x225c12f8e2b19ea 0xcc41978075116a 0xcf416a83490092 0x3c406f87fe80eb)) (q (w 0x1d4385889704af 0x27f203ac049067a 0x71463144158a2a 0x16c65698bb28a2f) (w 0x1d143a1858714ad 0x347c49e48158ea6 0x263a444c467107f 0x154c3a385bb0d3a)))))) (q (q (q (q (q (w 0x16c427d49178906 0x20024fec06f17ee 0xfe41f24801927a 0x321fcc6110c16) (w 0x245c36a86971c56 0x29bc2b487450e8e 0x1d4c56388c7021a 0x3b54416870b1046)) (q (w 0xd2419e887b116e 0x2a7a48bc33b00ea 0x1d143a586a50d5a 0x3a1c45f46ad952a) (w 0x2c5c6a081390766 0x13e41f888cd021a 0x4c437386e5118e 0x15a423a86ad0962))) (q (q (w 0x23242948d450b4a 0x1c2c76a882d122e 0xcf419d887b116e 0x1d438883490702) (w 0x245e0c38c788d5b 0x26e2444c4691111 0x121c33f8a1182ea 0x56c60682bd105a)) (q (w 0x21ec5e6897f02ba 0xcf454a8abf0662 0x1ab4388834905b2 0x4a356c0751046) (w 0x19fc67a8af902ea 0x121c42282bd1686 0xaf401e406f80de 0xcec356403d890e)))) (q (q (q (w 0x68c28a8590857b 0xaf638582bc8d5b 0x1d415e8b5111a1 0x1d6024837f0e22) (w 0x19ac15ec5411d35 0x259c72e871f1aca 0x295e3858753158e 0x3a6a1fbc52707ed)) (q (w 0x397438f86170cd6 0x231c3a682d51aca 0xaf2293c70b12ce 0x1c7c390832f0caa) (w 0xb544b3874f1cba 0x1c7c13d8c0c857b 0x254e2c48952950b 0x2bd644a855312dd))) (q (q (w 0x15825d9c0110319 0x2b243738e5d17b2 0x30a624b84b697db 0x33da62bc74f1cad) (w 0x154c4fe4c7981e2 0x1d0c6c786971922 0x1d4c04681e3091e 0x214426284b1102a)) (q (w 0x311418348158dd2 0x2ece21d8bb293fb 0x1c7c32a86171841 0x30861978d651cba) (w 0x3082622c51b1639 0x31dc0e54c218daa 0x2d9c3a34c8d821a 0x36dc19781590b22))))) (q (q (q (q (w 0x1c7c33e87210a92 0x1c1425889229927 0x33163288bb2994b 0x1c8472e871f0a92) (w 0x331438f4ccd8e86 0x1d0c3908bd91cba 0x19ec2ae8a7897b3 0x331600d84b894f3)) (q (w 0x1f9250fc2d3143d 0x1d4467816700ea 0x15ec0538bf4999f 0x2fd661b89f30b4a) (w 0x295e03a834914ad 0xd2c1a68bf50275 0x1d44a6884f0092 0x2c3c4744bf58a56))) (q (q (w 0xb5452b896f17ea 0xe041a48ccf112a 0x295e03a8967119e 0x205403a878911d1) (w 0x1d41c083490262 0x23a437489fc902b 0x31dc082810d05aa 0x1d41a48815112a)) (q (w 0x22541a48c78902b 0x125440a896f183e 0x295c03a88cf00ea 0x2b2415e48158e16) (w 0x1d3466642bd8e0a 0xd2440a870505aa 0x27f4373852693fb 0x248a293c34900ea)))) (q (q (q (w 0x12c41a487050e9a 0xd2403a82bd0a4e 0x1d1215ec2d5102a 0x149e3a68d651dba) (w 0x2b2446486e70702 0xd2440a8705118e 0x2fb439042bd857a 0xd243a68c9293fb)) (q (w 0xaf462b84c50e0a 0x32346104a57902a 0x1d345ec86e9194a 0xaf452b87050692) (w 0x2a1252bc2d5102a 0x1c14715874d14f2 0x29e61a4881514ae 0x315c46486d50a4d))) (q (q (w 0xe0440a870514f2 0x303a293ca570692 0x2c74464851b0e9e 0xaf424a8815183e) (w 0xaf652b852710f6 0x29a2293c10d18ed 0x356240ac485056a 0x97c4d68c7f0402)) (q (w 0xd241bf8de7065e 0x369c03a88e9057a 0x356252bc2bd06fe 0x33dc5e68c7f041a) (w 0xaf41a4837f1bce 0xdfc6d3807514ae 0x187c6974a57857a 0x136c27483ef0c26)))))))) (q (q (q (q (q (q (w 0x184e2c1874b09c2 0xfe44ba8bdb12f1 0x2cdc3ea820303f2 0x15a43458d4f0eea) (w 0x253442787450e86 0x9423eac10d1242 0x1f5415b827d0d5e 0x414039861312de)) (q (w 0x80400a810d12ce 0x26b409d8da7008e 0xb7445083811bce 0xd2c1a689bb05da) (w 0xdfc09888e90646 0x1d415e82df0692 0xb6452b86e10daa 0x28423eac70b14ae))) (q (q (w 0x38ac70e8ab1090e 0x564197825b013a 0x254c54d49bb8662 0x22b44d68201036a) (w 0xaf44718339111e 0xd243ea87051592 0x38ac0378e9892a7 0x243c4bf8bcd05b2)) (q (w 0x254c19c888f115a 0x1c1456482bd108a 0xb8a037c3490faa 0x27404f8b370406) (w 0x2adc197815904b6 0x2116164834b0692 0xc1c7528239153d 0x305455a423985b2)))) (q (q (q (w 0x15a42c486970b42 0x1b9c3a687450e86 0x1f54382806f0692 0x15243e4894680df) (w 0x6d404f8e9b013a 0x1b845798b37054e 0x26b442282010406 0x24488893d0696)) (q (w 0x37944b18073002a 0x1f261a48cf51026 0x2f3411c8e2b1dbd 0x1f2447086e905b2) (w 0x33d44098135020a 0xd240378f0f1156 0x1c1415e82df00ea 0x1642037c3810faa))) (q (q (w 0x347a11cc7430e9e 0x305a3e4c46708d2 0x1f5444d88458e9a 0x3ac2470cb1d0a36) (w 0x146c47082d90e9a 0xce409a8b1d021a 0xaf403787d50692 0x2f84700406f8702)) (q (w 0x397438f8541057b 0x23423eac2d50e42 0xd2438287d50672 0x1d44be8e57112e) (w 0x1c7a3eac06f0092 0x248c0ae8e5d057a 0x234215ec2d51b6e 0x12c43ea82bd1bea))))) (q (q (q (q (w 0x1d44be87050692 0x380215ec04900de 0x19f445a47d58d0e 0x38045e488b491c3) (w 0x1c8c4b885410aa2 0x28400b80689223 0x15840b7843d0276 0x185c0aa8179112e)) (q (w 0xd2c1a68db705aa 0x214c1a484b111d6 0xe0403a897d12a2 0x287c03780490a36) (w 0x24442cb872312d2 0x1bc03a897d0e0a 0x1ffa00bc0490692 0x152467a8e011646))) (q (q (w 0x1c8c44b88b50aba 0xd2400b88d10672 0x12403a897d0e0a 0x1bc4be88e100de) (w 0x22d200bc04900ea 0x1c8a034c7051dea 0x307c57e40a1988a 0x380411e88ea82ab)) (q (w 0x22d43398687021a 0xd2444b80a1026a 0xe0403a897d0e0a 0x5540378049002e) (w 0x1d4037897d057a 0x5e00b84950092 0x1a5c5d98553190d 0x11744ca406f8e82)))) (q (q (q (w 0x92a03ac4830b76 0x190c4a58079015e 0x325c2ea821904fa 0x1a5c5f280751b02) (w 0x160c3a082d51d12 0x13ec2dc40758dce 0x191c4cf40a1990a 0xb4c1888dca82ab)) (q (w 0x1bc2a189bc82df 0x5e61b9830480df 0x86607880df1025 0x1a744cd898f00dd) (w 0x1c2c16a87410e8a 0x13c0268f4a80df 0x12242c18e9c847b 0x1d4c59742bd8ea6))) (q (q (w 0xd362c687448697 0xee47228a810975 0x19ac609458d8c6a 0x214e3358e988bab) (w 0x238625485891e6d 0x4ea2f6c5ed1ba5 0x12a41384911847a 0xd2c2748647144a)) (q (w 0x31dc0828911126e 0x25342c181b9002e 0xbac63b49239242 0x254e36486330c16) (w 0x9c420e85ed192d 0x13a432380610d7e 0xb1c4a989370696 0x1a2c1bb8ad31246)))))) (q (q (q (q (w 0x123c74489791aa6 0x1c2c56388511336 0x138420483ee8bdb 0x248e2468ac28813) (w 0x254e451868712c1 0x22d20aac73f02a9 0x6c470c473f94ba 0x3caa0d8c57f0a86)) (q (w 0x31bc67a8c6906ea 0x29a24b0c70b02b6 0xad454f845102e2 0x30340ac8073013a) (w 0xcc4416825b04be 0x208c67a832f1c56 0x265611185ac92d3 0x1fea4dec74d1461))) (q (q (w 0x2421d85791ab2 0x270c0378cb5001e 0x243fd4a118b06 0x2fdc4cd4a1f801e) (w 0x1e641ba8a1f131e 0x1d0435585b49463 0xfc02185690496 0xadc72789b5174e)) (q (w 0x36cc105821901be 0x284416a81671462 0xd4c25786e28d57 0xadc50f46538ca6) (w 0x295e35d8a3195a6 0x1a5c2c385a70ca6 0x154c2a18bb3196a 0x266c0aa806e8ca7)))) (q (q (q (w 0x1be16a8799143e 0x37c15b84ad1369 0x13ec323806f0416 0x4c450886530d56) (w 0x1d2a037c2d50962 0x5561ba832f052e 0x1ba256c9cf0139 0x8940e0406f8ea6)) (q (w 0x4d409b8c4b145a 0x4345d382f51a82 0x5c10c8cc71966 0x1ba43728e4f02ce) (w 0x1be0b3806f0dce 0x1fbc6a284931661 0x1040e28529096e 0x319c00983ad1142))) (w 0x70616a80f101be 0x4c45085290fdd 0x70437380f101be 0x6f80de))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139653010686105),(3,139102516519069),(6,128657491853445),(8,128657491853459),(9,123155101286496),(11,46733606772761),(14,1008876142029611073),(16,1153027619828244614),(18,1139539913710534820),(19,1026937276964839561),(27,57179973951495),(30,1153049061714403473),(36,69824693149721),(37,435807185773713844138603446325),(40,1188963496839159812),(41,1188989885118226436),(44,8560248627436069265541),(47,4685936917165657014311),(50,900803498022609028),(52,139654957072510),(55,631425591586366936541257277465),(58,1569466270339034991162589662435024856987800341741793673302),(62,9371954912322101698613),(63,1026937271796375576),(65,138548733771804),(68,14942214005766452543494),(72,74355727132375418844422291),(76,9335065906326651969564),(77,17181941996),(78,95668115996806),(80,633893310382813301946463813784),(82,139103321825437),(84,68916889258322026468835528),(86,436899745752399889),(91,1044936279761125521),(95,1153052362330144913),(98,17593998188563),(99,12027664489611946131464),(101,382836206641291283),(105,140754468946145),(126,116560313417880),(129,1153060609606770901),(135,828761847708663836),(138,10256777031044749778962),(139,10256777044239291965458),(145,74356059178275094559613072),(149,819742003801809042),(150,963857191877664914),(151,995364242830393397),(159,128108541304969),(161,9335178530952758149152),(164,14295818393),(165,477900472245684997228256264279),(170,9408965512753543790767),(183,135252212621447),(186,41542594117089027226949866251921531013),(188,9408947464267556602022),(189,64080189707046046227693714),(194,571991241227771935),(197,571991241227755547),(198,619044377214654560520776073350),(207,135252883726493),(208,9224353919441487233170),(216,77077323021653065237504052),(218,1139548158436941981),(227,123153825833025),(228,1582186419313723367543556622385158),(229,16980385820),(248,137451235827885),(249,314468205850267247214774861862),(255,3726467505962992566307),(272,8633995047142119637016),(275,1324087980348203042),(276,1324114368627269666),(280,126456052408487),(284,42374274434318294683677147508598358174),(286,2089281329887582030427580067422217),(294,5192923326320705598845535582232752),(299,139650124718206),(300,737844303674773939675023573027),(304,1126029112412356783),(308,125907034874022),(309,77380661308244735987212448),(312,633895425966095133300089233584),(317,1153061708246114494),(327,1148544913673740454),(328,9408978994412817670278),(332,129204563058842),(337,250089580044522562948117372932),(339,96218878607500),(348,7121240444705097097350),(350,1148541614467653792),(357,16912474191),(381,139648514072702),(383,1008890437559910465),(384,1026930677746671685),(385,855785096552431766),(389,1053962173263609884),(393,10201653272),(403,105015240040582),(406,14499438098204019703812),(409,12752076954),(419,999917878961954963),(421,1148541614803312841),(422,77380661420849020523757727),(424,9445777926760881848493),(425,130307899932826),(429,311984466314865308045613858822),(444,1148519072331612335),(445,1148522920622030982),(464,9798975555),(466,117656267792451),(469,108311694327940),(470,13355860100),(471,116008275722372),(472,124804368744580),(478,3837377684774920298501),(481,11953868503918762827780),(482,11953940561512800755716),(483,11953940565911115702276),(486,8523368657784583823493),(489,7416415375879858012294),(492,139103590686916),(493,125357748953229),(494,68726255427657),(495,1026937276964839556),(498,179226167279687),(499,179227241021511),(500,179227241136199),(502,14362935495),(503,15436677319),(504,15436792007),(507,55531847458893),(508,98531513046213137300504585),(511,75563619677574955384094748),(516,74357535124988017411506326),(517,74357129229057803381031049),(518,572010485164548127),(522,122606016749714),(531,14942340130748496445506),(532,12147957788),(533,112709740839044),(536,118779397026608462092615684),(537,16980476124),(538,120406322233476),(539,129202415255684),(541,128657491853447),(547,99516003090456),(554,77380587633864480019611848),(559,7121298997547969519769),(561,7121298996998213705881),(566,57430765657770610398552216),(567,116558500888604),(568,9224425985282399371418),(569,463922444504809545),(572,18445188629502782599727253331441336326),(574,1513254010118275088),(576,8707854107422362206348),(584,1008921229187940496),(592,14647120165776485146642),(598,75564874290398734769586310),(599,117661972979867),(606,8707894648615906992292),(617,60480052568134),(620,999917878962077846),(623,7563957798874498965637),(635,16980418653),(642,495231632795855984555747049604),(643,4501428942933745917978),(651,53331616079897),(656,572010485097168925),(659,391848905400360985),(668,2150173130585465956269840052797468),(669,1004350551364132889),(689,77379554490089512451178649),(690,9371815289185559879774),(691,125909249663177),(693,53332421566534),(696,1324114368627269669),(700,12148056210),(701,12913288357382577635358),(710,9445872513890747326537),(712,1008928926708973726),(713,1144037465621479582),(714,1144036915530088606),(726,19949194651676926294409220),(727,125906229543065),(728,62871558931741159854276742),(729,571992890495377446),(739,98966314582044),(742,15053020601789300105250),(746,139104127500388),(755,140754468774061),(757,1053962173263970376),(758,348491517981130988902181754476893269368857),(759,9334845229950213267601),(761,1044961022799618244),(775,752161617890566214),(777,42374213577179615705221067083512725637),(778,128106528039079),(779,121510733267122),(780,131403183644839),(781,31435871780660140518457367),(786,1071984270166769830),(788,1071983719337238694),(807,38387896264766051968630826),(812,126459139874987),(818,32947139744651717431099458),(820,129208187396260),(827,91813382119446),(832,9335119983066950090924),(836,12953493668),(841,1648378493627318318),(848,1144045712696983726),(854,123160269340827),(858,8523224525001167274118),(909,1825629815405912092242252031639556),(916,1062944630352420928),(918,609137228499441555666606841879),(927,139650326241406),(931,1153061708313116862),(932,563003285439946788),(945,30225580627235338146856964),(946,14352044320389790793794),(947,8781690615065086386346),(948,14647012050793696116740),(949,361518387720631916695801430020),(950,14794586003383372529668),(951,14794766178158820032578),(952,14610172612439680614406),(953,15089733908562725355524),(954,15089787958356128956422),(957,3350793),(958,1107991623554752662),(959,14351918195407746891782),(960,14462598659850004201478),(961,14757800630218742456338),(962,14794640053176776130566),(963,15052948535398095282194),(964,47832447057945),(966,3252503),(968,3350807),(970,3350811),(971,1947304459941199242945950717706246),(973,3350817),(975,3252517),(976,3285285),(977,436899747094331417),(978,3350821),(979,499958389288804420),(980,3252519),(982,3350823),(983,3219755),(984,123155570753588),(985,118760746303633),(986,3350833),(987,3219773),(991,3350845),(992,193137991266166129909121024006),(993,3350847),(994,1148519072330416153),(996,5839167567),(997,3252549),(1000,3252551),(1001,3285319),(1002,76776124665512018805366910),(1003,74356870862036485904154771),(1004,9408852905719825440925),(1005,14610298737421724516418),(1006,572024230066503727),(1007,3187039),(1008,15053020595190753755202),(1010,138550612819996),(1011,172881056634402425068398018199786461724678),(1012,14499618272979467206722),(1013,9798975567),(1014,869299193298264217),(1017,109960961753160),(1021,11543920772),(1023,139647775703166),(1024,529870376669163829950157144080),(1026,33551602663466231138893870),(1028,125354124542052),(1031,85771705942044),(1032,126453636169830),(1033,117657543147606),(1034,68009641297603818190635141),(1037,116558031519828),(1046,98965845475380),(1048,574474000999981850562608422937),(1050,12064467880474358890500),(1052,8191327264457340747801),(1054,105562915242048),(1055,963822003008692294),(1058,140204712886445),(1065,9335119977568653639776),(1072,140754468700365),(1073,83572682686488),(1076,224858449903644),(1089,100065357103158),(1092,14361993295),(1104,138548264075388),(1107,118210252169369),(1118,137450900168863),(1121,1040435979809603734),(1131,7121271966053795242117),(1134,55616712759931490785296409),(1136,5172633493307874108342654270357656),(1143,1148524018590261382),(1146,1107986675685179542),(1154,77077581325616841105809542),(1155,1139539363417989148),(1156,1153060607593283648),(1157,8043699256026075586624),(1159,137451235696797),(1160,2089281329887582030427580067479577),(1161,108312365498509),(1163,4228112409),(1165,9445872497405522714708),(1167,1053962173800874068),(1169,1153051260469248145),(1171,120406926213252),(1173,1053963823134769180),(1177,125357748199527),(1181,53332622811168),(1183,8154280603887161753628),(1185,15906676860),(1187,1139531112986681484),(1189,129754184654981),(1191,1107991623554752535),(1193,1139541012483997768),(1200,77077323017145616245612678),(1204,75564874299408134121431092),(1215,9224196290704877682822),(1216,8449599696438547857609),(1217,144295842370688724872495736458395047297030),(1218,423386197889835030),(1219,6420241650804874854532),(1220,1040432681274704008),(1221,99517346291740),(1222,3837377677628564643910),(1223,1013405584475791494),(1224,8707723487088370475148),(1225,101167217918125),(1226,2089251613885956380608398153007108),(1227,2877912777171212042246),(1228,1153052362330136749),(1229,140200551514246),(1230,8560230599291517042833),(1231,1153052362061652113),(1232,34088551882774),(1233,9445602261634255102097),(1234,2150158270771006118228631549427716),(1235,1182076984553898236176748768062234628299210756),(1236,1153060609605673042),(1237,9445872506202757030113),(1238,3691421732),(1239,140754468946149),(1240,83017289097266),(1241,9445795941157780619409),(1243,1153027620231094448),(1244,8707655931444088512657),(1245,5071110013759568863693704052908156),(1246,140204713132205),(1247,1044936279761035409),(1248,1044961022799421613),(1249,1013431976647647389),(1250,1013416030708703366),(1251,117658147291287),(1252,572024230066839646),(1253,140750441865392),(1254,563003286043754525),(1256,23576710020813959689478148),(1257,75318694191126),(1258,1153027620230914201),(1259,68725315903517),(1260,1013405584475758726),(1261,12349513892),(1262,15369437365),(1263,9076798002144061595846),(1264,2576128491667288936085706539925510),(1265,9445777926758532939921),(1266,1139548160517644445),(1267,9076798002144061595798),(1268,122604070322286),(1269,572010485164728352),(1270,100065961246871),(1271,8523395679382683590806),(1272,1139545960823275701),(1273,436900846606229533),(1274,9076770979996407218326),(1275,140204713017537),(1276,1153060609606721693),(1277,2150158270771006118235229424582662),(1278,633902378470293652773843484828),(1279,1153052362061512897),(1280,1031434827734499481),(1281,1153052362330144961),(1282,76472860116369143835926688),(1283,139104999973037),(1284,8449568162991530254470),(1285,954858789118541908),(1286,1022438076189417668),(1287,56631627382820),(1289,1416263395516071695166875080784786096824303620),(1290,101715093749812),(1291,125356473622628),(1292,7121222426457894232200),(1293,53332018757661),(1294,8449514106052710547592),(1296,1450048),(1297,869294245496012936),(1298,9408839395470833500310),(1299,905324691983745160),(1300,8707908161613006905520),(1301,1044961020786090148),(1302,5839167556),(1303,574473094970082794893887996036),(1304,1450142),(1305,140200686010522),(1306,864790645331607616),(1307,9408708773487305965718),(1308,106114751643782),(1309,109961431023668),(1310,15369511093),(1311,1044941228704391304),(1312,106115154436246),(1313,74355727132375418508853392),(1314,1013416031782543520),(1315,139104999973084),(1316,106115691053190),(1317,110513066713241),(1318,34088551882790),(1319,8707908163813708046537),(1320,16577446042),(1321,70125667436392133237457028),(1322,8560320698775009566884),(1323,1153052362329948318),(1324,139100973056154),(1325,1044936279626678336),(1326,12349513901),(1327,139650124685438),(1328,1044941228570157192),(1329,1153061707910348975),(1330,8560149538896942063752),(1331,69825297104947),(1332,7674638256168252833925),(1333,855785096552333462),(1334,1040435979876753586),(1335,51682885672982),(1336,8523368657784919367830),(1337,968374536742576192),(1338,139653010940059),(1339,9408979015304679530630),(1341,69827377856604),(1342,1044936280767832200),(1343,139103590686939),(1345,1139539910153576612),(1347,139103724937389),(1348,139103724937412),(1349,35738288791561),(1350,140754468774052),(1351,68726725288021),(1352,140200686010538),(1353,125906430828680),(1354,138550546104385),(1355,486445941139071012),(1356,1135012669414613016),(1357,626465367768000083912851431520),(1358,9335110974766774091947),(1359,1062946280693801093),(1360,1148524020670529670),(1361,1736771),(1362,9445746396615218036889),(1363,1139534414273028249),(1364,59380540940324),(1365,7010564482212260143250),(1366,101167352111254),(1367,140200082071702),(1369,16845357180),(1370,140754468831325),(1372,9408852909017017884806),(1373,572024229395619902),(1374,1153027620230865041),(1375,17114259626),(1376,68725986992196),(1377,1153051260939215024),(1378,69825498669118),(1379,9445881521098324631742),(1381,9445881511203122495678),(1382,436895895246839833),(1383,106115624272032),(1384,129208187396292),(1386,9076811514592278274246),(1387,9445881521099734106305),(1388,9408879932815281692806),(1389,1044961022799683717),(1390,8449599696438547857613),(1391,797232802361991302),(1392,168796006615221842187011064880922290601988),(1393,8560320698773063123077),(1394,995382389537726610),(1395,14832353435),(1396,140754468626603),(1397,137451906982042),(1398,8707908163809546305621),(1399,7932928714643804045465),(1400,386269332112014665571836854288),(1401,1139539909952176268),(1402,9298154421375527026716),(1403,8560320698774203957381),(1404,8707786537483153735837),(1405,752158319288533062),(1406,141304223744096),(1407,55617081703874596701413527),(1408,1031445275377049801),(1409,129757876101284),(1410,13221199957),(1411,55531511914569),(1412,55531176370249),(1413,468429892288585764),(1414,454916894383218717),(1416,436901396898586646),(1417,140754468184148),(1418,486445391383535689),(1419,50583374045252),(1420,968375087236694163),(1421,125907034874034),(1422,6174728277),(1423,815242252733530140),(1424,1044931881714614281),(1426,869299193969508512),(1427,436899746758762521),(1428,869292046472691846),(1429,563017030409297997),(1430,391847256133091353),(1433,1044931881579372553),(1434,50583239565348),(1435,1582191373794443236556237485244420),(1436,8255144021),(1437,68725986992210),(1438,1040449724913057945),(1439,55531042127945),(1440,7047448964810228850828),(1441,7563944286425543966854),(1442,138550545227805),(1443,140754468774089),(1444,3837359656632313847816),(1445,1112510068736827588),(1446,30240126844950),(1447,15772475565),(1448,1144052856703139893),(1449,8560081975006120378393),(1450,1008892086827352129),(1451,628947897159993720095179522198),(1452,1148545463832297670),(1453,8560194574893215695001),(1454,3579091706258489786385),(1455,69827377741886),(1456,110513267982481),(1457,11073413173),(1458,38387933104198907553398812),(1459,16040427691),(1460,1144045712361414830),(1461,4990007617582793217391283436707893),(1462,140203236565190),(1463,9076798002144061571095),(1464,563017030879158357),(1465,67626139820100),(1466,137451705655450),(1467,9445881489759491457184),(1468,1044950024864448657),(1469,15772459172),(1470,1153027619291398297),(1471,463918596079820822),(1472,1153027619828244625),(1473,65289927187904618030112904),(1474,1153027619291398207),(1475,14698250387),(1476,869299743725060230),(1477,131406605836410),(1478,8560284664479895593158),(1479,55314001523069623900758089),(1480,9076793500193768792262),(1481,563017030812082268),(1482,869299193298288793),(1483,9076653869361651925167),(1484,129757741613220),(1485,129757741613093),(1486,495453140528439334),(1487,68726725247061),(1488,5192881226988386567067845855559722),(1489,9076798002144061104275),(1490,423386199232012313),(1491,423386199433338905),(1492,99514191454232),(1493,8560262142083443769353),(1494,140203706269879),(1495,120409476751519),(1496,9445881510651823202480),(1497,9224480051020600803506),(1498,574473094970082794893888233608),(1499,9298154428528259072029),(1500,1153027620231053345),(1501,14647012061241271173124),(1502,3579082728196762968068),(1503,127558718357677),(1504,7969885235041178214486),(1505,29319919527919614859747397),(1506,1157531217576067100),(1507,1153061708850094270),(1509,129205368406189),(1510,129205368447149),(1511,9408708773487305949344),(1512,104465954168967),(1513,292768062787231761),(1514,7121298996998213730457),(1515,995408229403304106),(1517,15504023725),(1518,532372554352735999789439778950),(1519,5192881236359517492391724896026800),(1520,130307900031154),(1521,105563653611584),(1522,126456052433063),(1523,120408536825988),(1524,619044377030187124733630783666),(1525,67103352950441143751065734),(1527,999920078253867162),(1528,990910679573102739),(1529,981896881704902803),(1532,6494033130150792765585),(1533,1062977069368344687),(1534,122602056810528),(1535,9076838541684244783250),(1536,1139548708125474840),(1537,990910679573217413),(1538,128657491853484),(1539,2576128492272046993798200480104454),(1540,217711624323100),(1541,1053962173263904832),(1542,1053962173263806516),(1543,1153060607593185332),(1544,6174711827),(1548,3763460089245669244944),(1549,2576128492272047016320048250077190),(1550,50583239434245),(1551,53332018872349),(1553,1008892082800304153),(1554,10133643272),(1555,262470492148165809933201719312),(1556,6174761045),(1557,4058752127208773902383),(1558,204807),(1559,116561655931021),(1560,53332153114653),(1561,9298190454025937649729),(1562,8486466100308254302237),(1563,6510305365),(1564,114905475432480),(1565,954862087452164228),(1566,8117288055794293727372),(1567,138546988474418),(1568,8523825231),(1569,69827175915551),(1570,14831771733),(1571,130299040931876),(1572,6376087637),(1574,83571272851480),(1575,16980418785),(1576,7416419875631194685574),(1577,141304223744064),(1578,141304223498319),(1579,140204712927389),(1580,12913153249393488076830),(1581,16980345005),(1582,7416419880578997010566),(1583,5704925261),(1584,59929558425677),(1585,6510207008),(1586,77380624540850778849730725),(1588,981896880563921043),(1589,2147688455),(1590,4161200135),(1592,12147990552),(1593,37480611550194927575646236),(1594,35738288857105),(1595,35736074264598),(1597,106115154485412),(1598,118479416146543790589607942),(1600,1139548708125704244),(1601,16980484196),(1604,1139541012483932224),(1605,1139548708125802560),(1607,122604070322238),(1608,1135035763589218428),(1610,17614096571489056502119677199265087492),(1612,564532698138107373520033136656),(1613,12214222855),(1614,6174711875),(1615,99517815881782),(1616,6510313551),(1617,123157449801756),(1619,4575283480919508918338),(1620,125906430894253),(1621,572024226576588825),(1622,477897147109416773485173669941),(1623,207996898847158477818741964804),(1624,250093812170447533423001124868),(1626,1153061708850094302),(1627,486447590608248900),(1628,12148113436),(1629,549493036313624595),(1630,12147990612),(1631,53332488216599),(1632,122604070346814),(1633,5704810515),(1634,46734747181061),(1635,126455984734236),(1636,549500184615862322),(1637,8523368657784315240595),(1641,3984965149814021595204),(1642,1153027619828375712),(1643,572024230268117079),(1644,572024229194113079),(1645,77078097811945552831226054),(1646,14499438109751106387972),(1647,1139539363417989216),(1648,999917878962077875),(1649,51133398310982),(1650,9445746394417000456352),(1652,8560302678878136598664),(1653,819743653069250706),(1654,609131789255712046175146475545),(1656,38387305919409498479984711),(1657,571992890495377430),(1658,137451705442451),(1659,9298285017520598450300),(1660,55528894382085),(1661,128654404575399),(1662,2109625640120602663034315274764292),(1663,1040457420286140566),(1664,8707908163813372436644),(1665,140754468798693),(1666,53328260309014),(1667,307029079380134328772889460740),(1668,140754468831467),(1669,140754468692181),(1670,4058752127208774099017),(1671,109407715909654),(1672,4685909891718998056985),(1673,69826371108955),(1674,4058752127208035762198),(1675,33551602663466231138893863),(1676,2576170576490284032236265043787782),(1677,990910679707459780),(1679,51682885673030),(1680,138548666179608),(1681,74356907868128918665347224),(1682,1967621536097892379556783774220294),(1683,14499802907367096500228),(1685,68726725304412),(1686,563003286043729945),(1689,1134987379305095221),(1690,21103644591356310488466182758950109190),(1692,4612172464368527310916),(1693,1044931882184392837),(1694,1031449121452834983),(1695,91813382119477),(1696,3800421139085892444185),(1697,391851654649405465),(1699,4990007617582793537179848369430674),(1700,463922444504735766),(1701,8560226109437932765329),(1702,1153052360450842800),(1703,53332622319625),(1704,1153061709118496927),(1706,9076798001594171465926),(1707,869290396399935622),(1708,112711553024157),(1709,8560081978854546145413),(1710,1044941228570099876),(1711,129208120172745),(1712,139104999932109),(1713,139104999809181),(1714,17114833116),(1715,982954919004746136508650536964),(1716,140204712976574),(1717,468430992672432175),(1718,1040432131048939656),(1719,7969817686545936883848),(1720,1022438076189417623),(1721,968391031162069145),(1722,828759099466383399),(1723,4460688068078809726915169061851819083729092626),(1724,572010485164761120),(1725,486445941139349572),(1726,1148524020201087152),(1727,8634058123377103831192),(1729,1148557008569901229),(1730,16845996156),(1731,75565981279679744934830142),(1733,138551350435869),(1734,954846692409614360),(1736,40134322102277),(1737,8560118009301302313093),(1739,8560194574893215678617),(1740,828757450333233285),(1741,1144045712898310318),(1742,1139532216055193628),(1743,1153060607928934573),(1744,1139548708125507612),(1745,1148555360443310255),(1746,1153027619828457648),(1747,138551351279669),(1748,8117540287063797440646),(1749,1135033562820296757),(1750,58337681387912967446831238),(1751,8523472958),(1752,1067478470241067140),(1753,12282405037),(1754,1153060599338090528),(1755,139100973080730),(1756,1026920229701976092),(1757,1144031415488520318),(1758,571991241227903023),(1759,8560320675682781823109),(1760,1031434827935907973),(1761,572024229798092847),(1762,1044936280230731909),(1763,8560329682882506678448),(1764,563003285104205849),(1766,125356473090076),(1767,69827377872990),(1768,1008922873286893592),(1770,8449581680389965529241),(1771,2150185509078721673959301611405318),(1772,463926292795432998),(1773,436900845800628241),(1774,436899746289295377),(1775,999917328065290387),(1776,8449622213886928822429),(1777,8560158546095391252613),(1779,138551351410741),(1780,135252279746735),(1781,8560190076241860485272),(1782,121502813560905),(1783,1153060609606901989),(1784,117110069239860),(1785,17181941933),(1787,130857454854279),(1788,1107991623554752678),(1789,8560194579841554874513),(1790,1112518865903722669),(1791,99516272549916),(1792,1144042962843959422),(1793,436896996301971481),(1794,1153060609606901933),(1796,16980484314),(1797,463926292661215268),(1798,77380587620283303802347593),(1801,1112518865701675141),(1802,139102986444973),(1803,1153060608667246805),(1804,999920078253867165),(1805,1135012671427887157),(1806,130306759041148),(1807,74356907868130567932788888),(1808,74356059205296692592320662),(1809,44532368613393),(1810,140754468946155),(1811,1153060609606770845),(1812,1153060607592955928),(1813,120409275383965),(1815,106115086336028),(1817,140750441873568),(1818,1153027619627073696),(1819,1148524020200898694),(1820,69827176415279),(1821,1107986675685179536),(1822,140754468823260),(1823,140750441922720),(1824,14160724053),(1826,486445941139349577),(1827,59380406591561),(1828,122608365330557),(1829,1153052362061488304),(1830,140204242903215),(1832,1148553157863170223),(1833,9445872513898197000276),(1834,17181941980),(1835,140754468741277),(1836,106114617524378),(1837,486445941139087396),(1838,140754468946125),(1839,968391031631978653),(1840,76168968148188647481917488),(1841,391847256133115929),(1842,572025878663061566),(1843,140754468642973),(1844,8191327264458348740791),(1845,9335106465120168443968),(1846,54429986775078),(1847,1148541615004516551),(1848,8154415749262129758261),(1849,9224335911640584355991),(1851,127008962543789),(1852,5192923331761314468430139832377428),(1853,9372085521654668328988),(1854,1108004270019068039),(1855,30239120105491),(1856,1148557009979482332),(1857,140202900865207),(1858,1148547662855545033),(1861,8560320691627646886052),(1862,1148557007496159389),(1863,1053968771273293926),(1864,8634058123378244501636),(1865,70730277996751719241498825),(1866,1053968221517553861),(1871,74357571995958167096451285),(1872,12282405017),(1873,55531042054180),(1874,140200014823574),(1875,10537345076),(1876,3837341646082565283910),(1877,8634085144973324542048),(1878,1148518522240049296),(1879,139103792046273),(1881,1135023667215499317),(1882,9335119983065339117739),(1883,1012665479947595263106229518340),(1884,140203236311206),(1885,9408979023553500029150),(1886,117112149614726),(1888,8781713156152967176329),(1890,1053967671761666148),(1891,783714856385847430),(1892,1053962173263577112),(1893,57181517660167),(1894,1040423333747884166),(1895,869290396399902854),(1896,42208120937321059761590064915854639254),(1897,8707894651364685750405),(1898,140200484511891),(1899,5192928283521803664847668568522886),(1900,9445881510651353235601),(1901,105565129834560),(1904,76473192162267170082062360),(1905,973051398690463094309457543172),(1906,9224480039473245470854),(1907,999920078253891741),(1908,15369412761),(1909,963869286572146753),(1910,138549002444924),(1911,314473646127153998485709750338),(1912,117110136307736),(1914,139104999932077),(1915,117108525695000),(1916,572010484829167686),(1917,94568469504053),(1920,108312969494662),(1921,1139536614974365860),(1922,51683154124822),(1923,9335119983066211582004),(1924,8117540287063797244038),(1925,138552760770684),(1926,105563384447004),(1928,6308945927),(1929,7379400247656378327068),(1930,8486403079599613861916),(1931,139105000005852),(1932,314473646016451012196487979058),(1933,123159597785184),(1934,123159597981792),(1935,12148113561),(1936,8449581680390435315910),(1937,76473192175779617627676768),(1938,887268507200036900),(1939,810728206134911041),(1940,11543978036),(1942,105565264224320),(1944,74356870898046587466571838),(1945,16980418780),(1949,105563384447028),(1950,1139548709266825312),(1951,116560380502100),(1952,3837386685926861209608),(1953,116558500888628),(1955,4706053881015717916517360525836434),(1957,2089281327771814240621441486815236),(1959,64684172879880563653861441),(1961,1008905833407463520),(1963,1144000075715321909),(1964,3579091739247999885385),(1969,55617339782617703566205001),(1970,55617339782617703767531593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479771 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fe432a84851819 0x1cc15a89b914d2 0x26c40d541c1841a 0x22dc2c38159058e) (w 0x266c4bf809d12d2 0x834153898f0382 0x208c4b0882d00e6 0x1bc54a80170362)) (q (w 0x6c629487a28357 0x6ac46488cf038a 0x150c21d406f80de 0x1b8425641ab8aa6) (w 0x87c37386131b32 0x398c526810512ce 0x1cc15388511342 0xcec00b8cf7041a))) (q (q (w 0x4c41918e1b1bce 0x70603782df06fe 0x270c6cc896101fd 0x29344b3821f0b06) (w 0x266c16f81311cc6 0x386c19181c110a2 0xb7c00b84b10262 0x1bc19d837f1bce)) (q (w 0x3403688148383 0x25fc7158cf7131e 0xb641b981f1179a 0x21441bf8de70382) (w 0x23720e0c06f0676 0x29344d6821f0402 0x4c470d83230433 0x121616f801706fe)))) (q (q (q (w 0x38ac67b89bb0019 0x121416c8373179a 0x379c0e0896f038a 0x1bc19d885106fe) (w 0xb3c2d68a9680df 0x12e400d8cdc8383 0xbbc1fc86cb0f9e 0x265c140827f1cda)) (q (w 0x221c40c888107fe 0x4d45458109021a 0xe0c2cb80490276 0x224213fc33d002e) (w 0x18cc32f86791c8a 0x554442837700ea 0x1b9c2c182bd158e 0xb54086888d07fe))) (q (q (w 0x1d63a9859710fa 0x18b432181c11121 0x12e412587170036 0x1b2c1688047096e) (w 0xbd41788137043e 0x206444082b700ea 0x21ec43c820b10fa 0x9fc0d680170092)) (q (w 0x223a03ac33d10fa 0xcf403a8c230362 0xcf443d88791b66 0x4342f6896680eb) (w 0x369c03a8753112a 0x225463b806f06fe 0xdfc6d3807511d2 0x2b344b7415580de))))) (q (q (q (q (w 0x1d444a81b902aa 0x556037837f1b4e 0x55446783110f89 0x369c03a88950372) (w 0x1be385837f00de 0x152403ace090e3d 0x1bc3828d650e9a 0x70667c8bbc82ab)) (q (w 0x34a13fc01900a5 0x34e03787050e9e 0x26f44568acd10f1 0x34c03781550e0a) (w 0xa0677d889881a7 0x34c0dc81cb1845 0x95c037c06f02aa 0x2acc50340d38092))) (q (q (w 0x225c19e897d116a 0x556024806f01a6 0x1bc4b881b91599 0x34c44b81550092) (w 0x359a069c06f0092 0x5c10c4155840a 0x12403788eb11a2 0x34c1bf81310646)) (q (w 0x71404c8970802f 0xdfc5a88339002e 0x12406988d1116a 0x2bcc3ea401780de) (w 0x56c3ff820d153e 0x39ec0f1817f128e 0xad444b806d12e2 0x1b2c66282a28133)))) (q (q (q (w 0x80410782e312ee 0x27c09d85ef124a 0x215400b897f056a 0xce445a8705112e) (w 0xdfc06988d116a2 0x2640e2804900de 0x1c1442a801712fe 0xce444b837f16a2)) (q (w 0x1bc06988d1116a 0x138c66d40178092 0x1be37f8e808093 0x134204cc5471809) (w 0x8bc75c40d39e2a 0xa8e74a85f28433 0x191c10783cf1455 0x9ae271826a856b))) (q (q (w 0x223217ac2db0fad 0x38c2bc40d381a6 0x6d473c871e87f3 0x123c766828e836b) (w 0xd2c2da819907de 0x12465a8e9f04d6 0x128c51286e71cfa 0x178a024c4e30b06)) (q (w 0xc3c182426b888a 0x18cc306428f85a6 0x3b3c00043ff87c6 0x6444d0448583d2) (w 0x84c32182508323 0x4b60cc812c895b 0x31ea2a9c6ff0e45 0xd245ba43f987f2)))))) (q (q (q (q (q (w 0x1bec66c87351136 0x24ec29e87f10ede 0x57470c85690b42 0x1c8c7048501094a) (w 0x1c44452889f0e0a 0x22a42ad8167038a 0xd4632183508a7b 0x16b607980e11079)) (q (w 0x133426581131831 0x17be0718a348bdb 0xd6a2f9c4e31a35 0x1c340d046138506) (w 0x15142ab890a8ca7 0x1c1419a826d0e46 0x33c06880e11b4e 0x17bc45c802f107a))) (q (q (w 0x1956107889c84db 0x17bc32a802f0439 0x15fc75d421d84da 0x355c12d8e5884db) (w 0x19563ad8a8c8bdf 0x3b82355c0f510ad 0x1ba40bc47998a8a 0x1e003885882f3)) (q (w 0xce442b837f1532 0xcf435547a39b1a 0x1f562b784d08f8b 0x1af23ebc4a31b51) (w 0x32f444547ef891a 0x205637b8b928fe3 0xcc246ec0df1079 0x1f448148eb819e)))) (q (q (q (w 0x237607888dc924b 0x4e24b0c20114b5 0x35224b4c04f0386 0xebc26149718ad2) (w 0x10ec00680110756 0x2bf42a68e5492ef 0xcec428497f8b2e 0x3a424c7c82b1046)) (q (w 0x33aa1e8c3d10792 0x45209ec13d019a 0x26c617982ef031e 0x29224dac7511ca9) (w 0x26e61cf839703ce 0x26ee255811b09b9 0x270e31e8dc714d9 0xf7e016845907bd))) (q (q (w 0x5060a7814109b9 0x135c56a85890001 0x5246b9414f8952 0x116669585e48293) (w 0x2c4a4e7c75b0e3d 0x14fc6bf4a118eb2 0x1c3c3868e8e943f 0x28d6070895a944b)) (q (w 0x25e252dc5ef02fd 0x153c2a68893067e 0x3cc070881094db 0x25e419f889314f3) (w 0x256c00b88729503 0x2042542c0f501ce 0x2a5e06d8a8b81d6 0x2a7e00b8a9990e6))))) (q (q (q (q (w 0x2ac607b80e31021 0x23fc5588a9f12b5 0xe6415889c4953f 0xd9c51c4ab3872e) (w 0x1c8255bc39f0732 0x2a2a564c75d0a9a 0xb4c181846d0232 0x2a7c575835d061e)) (q (w 0x84406789869517 0x8ac18789db1b66 0x2134575832f1516 0x84654f835d05a6) (w 0xc1c01780cd1021 0xd7410886cf13b6 0x8461698a9f061e 0x98e132828b04c5))) (q (q (w 0x2c9a132c3c10ed1 0x1d7c4b649878a56 0x2a7e65488b09517 0x1d0a569c2b1072d) (w 0x1d7c0f74b0f8dce 0x331a591c097011e 0x2a5c5678b2302ce 0xf045de4b23872e)) (q (w 0x224c4b6852b0976 0x21345918d57138a 0x2ac44ad8acf035a 0x2a5e1608a9710e6) (w 0x21344e2875f15a5 0x15ec1aa87dc95a7 0x1f1c3ef877f0eca 0x42400d843f078a)))) (q (q (q (w 0x16844c383fb014e 0x4d450d8c371672 0x13141e2c52b0276 0x212c569896d186a) (w 0x8444738949123a 0x2ac44ad8acf035a 0xfee54c8a97198e 0x1d9637a836312f5)) (q (w 0x2d823e3c84d1491 0xee41778935043e 0x1f1c25b84bb0d96 0x84447383fb0692) (w 0x205468b47c78a6e 0x102412747dd8e66 0x28e45c080610e76 0x25ec1b686e71542))) (q (q (w 0x24d4082821f0fba 0xefc1dc82f105de 0x259424986cb092e 0x213458e84b70976) (w 0xfec3b28349123a 0x84447387c71126 0x22c43af8cd48e77 0x1cec294896d03ca)) (q (w 0x256a39dc7c71126 0x389239dc73b1562 0x19ec74747658e02 0x1c8439287030e02) (w 0x2b9c1a984708f8f 0x25e21a9c2d506c2 0x87c51147c78f8e 0x12dc02386cb05de))))))) (q (q (q (q (q (q (w 0x14ac10888e70276 0x1c0474742118376 0x19cc74747dd8e06 0x1f74390871f0a82) (w 0x8444b6875d1b3e 0x22c46638ab112b6 0xfec1a4873b12f2 0x19ac74742119532)) (q (w 0x84454f897287f7 0xaf455c834a8423 0x1c2c3ab8ac6857b 0x6bc09a434b86c6) (w 0x6244c241af8212 0x6260848135122e 0x3c8239dc65f14f5 0x3a3a3efc48909de))) (q (q (w 0x15442a087dd1bde 0x245e16a8a908fbb 0x261e047809703dd 0x2a5e37c851f0e31) (w 0x293a108c31b0421 0x11242d24a4f8c82 0xcf454288929533 0x22c2542c21111fe)) (q (w 0x2a144bc8705140e 0x71c4de897a953f 0x23fc54f8ab192b6 0x2a144bc87050422) (w 0x3bd445842119162 0x2a7e54289790e0a 0x22c412f80e30341 0x15142ab855b1d1e)))) (q (q (q (w 0x1c1416a8211153e 0x2ac2108ca8512f2 0x22c4382867d13ca 0x23346d583391126) (w 0x1c7a542c37f0422 0xfee2a4855d07f6 0x9e2542c5971509 0x355c2f7825b02e6)) (q (w 0x384025895a953f 0x233413e821b1022 0x19e415d8a9f0422 0x33d2558c84d11fe) (w 0x1dc5248811144a 0x2ac4512c06d00e6 0x213419f88931162 0x2a1447f8211119a))) (q (q (w 0x19d43ad809a9563 0x2a1447f8ab112f2 0x2ae602b8dbe9563 0x3ab2558cab112e5) (w 0x1ba455e8ecf1ca2 0xc541608755179e 0x1af46cd8922958f 0x2b4e246808f0c8e)) (q (w 0x28d2591c2c11af9 0x21340ad85ef195a 0x22c419f889311fe 0x256a51ac211119a) (w 0x1ca432f8b7101e6 0x224c4588a351022 0x1bd410888cd067e 0x1d544bd875b12f2))))) (q (q (q (q (w 0x3b5a394ca8511fe 0x22c24bdc6e71542 0x224c19f89791be6 0x8444668d57146b) (w 0x213454288ff0e52 0x1c141fd8e54964f 0x256c32f8a8e87f7 0x25e44588a79153e)) (q (w 0x23fc39482c107f6 0x2c9c4c3884d150a 0x2a1447f83210b2e 0x1c7c2a28e0887f7) (w 0x2cbe3828b278e42 0x256a598c3211371 0xcfc5868979165e 0x1ca410888cd1562))) (q (q (w 0x5542948c0896eb 0xee47518b071986 0x2dd44498a7912b6 0x2a14558891d1096) (w 0x292253cc211119a 0xfec1cd88ef15a6 0xb0453c89350042 0x213454288ff0e52)) (q (w 0x8444668729146a 0xfee1628a488043 0x1ca637783150ef9 0x204606c80e51021) (w 0xe6a49ac1710bdd 0x3fc594802f1682 0x24d4067815902ee 0x13b45c140fd81fa)))) (q (q (q (w 0x29e60aa87da946b 0x31f2542c1550f71 0x942558c9ad1dc6 0x37525a0c0630642) (w 0x51c5204b7589e6 0x213451241479d9e 0xd7416c832e944b 0x9ee1b1827a9703)) (q (w 0x48451a8a411d9d 0x3f452d4b8380c6 0xe7c1af89c481fb 0x25b442682c11566) (w 0x21cc00b88ff0042 0x23fc0108a8a9567 0x2a2e5598873002e 0x19d44d58a2917bd))) (q (q (w 0x2a2e545895a9357 0x25b4559c759165d 0x2a2a5c9ca8b0042 0x2e4c10888cd1502) (w 0x843ee896c9517 0x304410289a68fbb 0x269e59a84bb1852 0x3a3c32487dd12e6)) (q (w 0x212c28d85510a82 0x8444668949123a 0x21cc00b88ff0eba 0x32a3eec02112da) (w 0x1bec5b289a502d6 0x239a425c4b30d9a 0x385445848e7862a 0x1f74439801711fe)))))) (q (q (q (q (q (w 0x213451280fc8fbb 0xcfc449812f0962 0x84446687dd12f2 0x3f6439801711fe) (w 0x22c407e838f0095 0x213419f889303ca 0x2334545802112da 0x21cc00b88ff0422)) (q (w 0x233207ec7dd12f2 0x3f44ad821114da 0x239a1c7c02112da 0x21cc10888cd1cc6) (w 0x1f764b28a8b0692 0x15f47478e3d1501 0x1f742718ce50b72 0x256c3af8211119a))) (q (q (w 0x38fc010896d01fa 0x1f76010896d0ebe 0x1f1c108833f1199 0xe3c3ee81e51126) (w 0xe3e010896d0ebe 0xe3c47f833b1199 0x2acc4bc438f8422 0x25b407e895b071e)) (q (w 0x27642dd40fd8042 0x15fc136869d0d4e 0x281c4b6426d8a82 0x8645887050042) (w 0xcbc19982dd0829 0x1c2c3a1874516ce 0x3f640880fc871f 0xc844dc83fb0731)))) (q (q (q (w 0xcfc07e889287f7 0x844bc8211119a 0x15602a8d5a8043 0x1f6426c8cc110a9) (w 0x104596884109c6 0x2f8421d40fd808a 0x1f1e62d881e8423 0x205a108c6170421)) (q (w 0x10ea3eccbd10632 0xcbc7158be11d6a 0x263c3eec09513ca 0x25404980171416) (w 0x3c004883d0116 0x21ce19c880e9023 0x2441e88231022 0x1b3c16c8311001e))) (q (q (w 0x395a3ecc7d917a2 0xc543ec48118eba 0x1fa3ecc82717a2 0x206c00b8893989e) (w 0x291a458c009001e 0x207a466c8b10a9a 0x197c0a148e79952 0x80447388491552)) (q (w 0x6fc19c882313b6 0x8446680130ade 0x3c004883d1082 0x156c3e3414390aa) (w 0x22c0e387c79416 0x2441e80950126 0x203c0e58855001e 0x3c00486cf0286))))) (q (q (q (q (w 0xc4c00b8cbc8287 0x72e19d882301ce 0x72c466c33d101d 0x50c4288009001e) (w 0x1f641ae82f9107a 0x2400786ed0dde 0x209c02080431d4a 0x1c440b7898e8287)) (q (w 0x104021830d06ba 0xc6447a41cb85b2 0x1f1a17cc0410086 0x20f417c8313002e) (w 0x104021830d06ba 0x24c007800905b2 0x72c428808b012a 0xce40b788228397))) (q (q (w 0xd7441e81cb101e 0x3c00482d9061a 0x209c0a180410086 0x5be335843a8287) (w 0x72e42686391bed 0xcfc41589b510a1 0x381421d42f98672 0x1fec2ab85450ea2)) (q (w 0xbe441588510e16 0x3a44078339067e 0xbe64118009001e 0x26b41008a190ff5) (w 0x10c01f8009001e 0x3a440746398286 0xbe431c80008f8f 0x210217cc0ef1046)))) (q (q (q (w 0x14ac2b48b1d09b2 0x20f4753880f13e6 0x206c00980450082 0xb7c007800905f2) (w 0x2c745e085a08fb3 0x14ac413c0450082 0x54c0d681dd101e 0xfc02087d9063a)) (q (w 0x2417c881b0026 0x21143fd47d9801e 0x2116000800f0012 0x14a4407885103ba) (w 0x206c009851b0a56 0x209c007800905f2 0xbe440d8013035a 0x722473c00f0012))) (q (q (w 0x2ac00e8c431c72 0x15a4373859d10aa 0x210424984d90282 0x209c58e84b71672) (w 0x4c0228837006a 0x59c0a9881b0262 0xfc02088e70202 0x2417c87d9001e)) (q (w 0x21441908844803b 0x54c00e851b0a52 0x10417c881b11ce 0x240078013007e) (w 0x4240d98134803b 0x2e9c0868b108203 0x2d5c3a887208283 0x11402086d30db2)))))))) (q (q (q (q (q (q (q (w 0x7d43b542f98126 0x32f441189ad0032 0x1b2c24e82f30506 0x28c2cc84cd130a) (w 0x50409b8135101e 0x3c0868e030312 0x29420a0c1430012 0x1b3c6c387d98692)) (q (w 0x19d42f18848904f 0x1b0421986010cbe 0x1cd439b885105de 0x29d43ec8b5f14ce) (w 0x1b9c1d9802110aa 0x50c4fa8d1b0dd6 0x11402084d90ad2 0x19d63ad87208c03))) (q (q (w 0x214417c8e7d0d9e 0x206c00b85291056 0x2400780130c02 0x1d543a242f98a36) (w 0xbe40a088408fb3 0xc4c004800f0026 0x18dc4244141803a 0x37dc1fa87a705f3)) (q (w 0x181c42684791832 0x1b0c24d8cd70d16 0x27ac2ce84cd0386 0xd42b787d506ae) (w 0xb241798283105e 0xfd60a18e63021a 0x206a422c1c30b49 0x27d426e88e79c82)))) (q (q (q (w 0x1140048041001e 0x164c284860091ff 0x21541fa884109b2 0x4c04980450082) (w 0x741898009001e 0x1b9c47f43f58282 0x28c0e2835a8c03 0xbcc09b81350506)) (q (w 0x210408681891cc6 0xb241fa87270c02 0x20dc01a882301fe 0xc4c004800f0026) (w 0xfd60a08143003a 0x380c58e8cbd101d 0x18060a18009001e 0x3c4fa88e71a45))) (q (q (w 0xb9c02280090082 0x142441348e78286 0x215453a8593096e 0x239c40786e7197a) (w 0x13642b485a10376 0x1041fa86011082 0x3c0098093008a 0x50400e83130012)) (q (w 0x50630382f2803b 0x1a2c426863f1bed 0x1b0c1798cd70c0e 0x15bc3ea84cd0d96) (w 0x178a1fac143021a 0x2d72300caa9003e 0x288c3fd463f8386 0x398c30982f2904f))))) (q (q (q (q (w 0x71465e88230592 0x62409a880f0386 0x13e425883f51c06 0xd4262810d09fa) (w 0x240078013106e 0x6260a18313003a 0x640fa81550411 0x20bc1a08b35026e)) (q (w 0x1eec3b881bb038a 0xa0c3bf879d0f0a 0x6cc41b81c3006a 0x26b21fac5291822) (w 0x1ddc0a1813704fe 0xd0c41b80350efe 0xfcc272881b07ea 0x7140c48841003a))) (q (q (w 0xa0c3c287bb0376 0xc4c0e180350366 0x20dc004800f0026 0xd0e07a880e84ff) (w 0x3c00983f58376 0x1c9c1ad44f98012 0x239e09b83128c27 0x184e41b80350c25)) (q (w 0x1fec12f8d590875 0x1b54367832f1c56 0x112a47fc009001e 0x11dc29683b70cc6) (w 0x8246e7868d13f6 0x14040bf8067068a 0x15a453a8593097e 0x184c42a88ff09c2)))) (q (q (q (w 0x26b410081f50ae2 0x13e441188e7009a 0x9fc41984ff0946 0x2243dd879d0f56) (w 0xd2414187850efe 0xd402082f105e6 0x24c022882f106e 0x6244208143003a)) (q (w 0x7140d981c3035a 0x4c18981bb101e 0x17e2033c009001e 0xccc03d86df04de) (w 0x10b4289817f0662 0x164c42484bf0982 0x1dc4309815514ea 0x20bc41b80350012))) (q (q (w 0xd2410080930116 0xacc3aa839a80f7 0x1ec1aa87ff0ff6 0x20ac004800f0692) (w 0x50c18989ad020e 0x18f4426407b803a 0x190c4248cf91e96 0x9fe0a1882f106e)) (q (w 0x9fc225c2c10495 0x6b4021803f00f6 0x71441581b30386 0x3c00981bb101e) (w 0x19c4d682010012 0x17a03dc1430626 0x7c20284010b36 0x20bc41b8a4d1e96)))))) (q (q (q (q (q (w 0x23fa02fc1c30286 0x2154319805f0692 0x138437586e70042 0x128c272883300f6) (w 0x210400e80450082 0x4c0dd880f0312 0x8040998009001e 0x50c1898067135a)) (q (w 0xfc323844a80bf 0x17c27f80678086 0x50c00e89ad0402 0x3c00981c51056) (w 0x289a02fc3130012 0x10c01f831b0582 0x4c0e2807b9056 0x208c1898009001e))) (q (q (w 0x3d427f413380be 0x4c0dd880f003a 0x4cc1898009001e 0x91a02fc05f1046) (w 0x8f401041338582 0xe5412783490c7a 0x20dc09d831b0582 0x17c021803f105e)) (q (w 0x210400e84e51066 0x9fe0a183130312 0x22c13f80f503dd 0x1b9c470427f8126) (w 0x3c1a787ff0e16 0x50c17380450012 0x130609d83128897 0x8f4426863d0495)))) (q (q (q (w 0x10c01f882f106e 0x139441984c10286 0xa840c48841003a 0x20f4189805f0706) (w 0x212211ec00f0012 0x3c2bc44c18426 0x9fc41e844b047a 0x6244208009001e)) (q (w 0xd0a11ec01d097e 0x35941a1c8511a5a 0x112e27085690b26 0x24c02280410dd6) (w 0x128c004800f0026 0x21541a7891089f3 0x50c41788370dce 0x10427c80210896))) (q (q (w 0x3c0098093008a 0xc4c25f84a30012 0x74272883300be 0x20f411e81891082) (w 0x8f613f800f0012 0x50c11e8b631045 0x97c15d827484ff 0x151c2ac843b0cda)) (q (w 0x9d412f843a8897 0x3b9c27cc2bb15f2 0x140622585a10ad2 0x27ec315868d0041) (w 0x38e436f83570d16 0x38ac23d8b5f1b9e 0x16242b285a310aa 0xd4773856909aa))))) (q (q (q (q (w 0x114021882f106e 0x22c27288330286 0x147c38a84f909ab 0x7422585010a5a) (w 0x3c00981891082 0x1c5426a44f98012 0x3b9c2b485a11276 0x2a5c336867f0876)) (q (w 0x1fec22584f90cbe 0x624420801d131e 0x208c428833f101e 0x112e004800f0026) (w 0x112a26ac6e709c1 0x8f613f805f047a 0x154c39186cf1da1 0x9fe04980450082))) (q (q (w 0x1b9c528875b06f9 0x15a438084e10e3e 0x155c2d081650876 0x9fc28d85450ab6) (w 0x25404980450082 0x24007801305ce 0x62442084a30286 0x9fc33e881e84ff)) (q (w 0xd4a11ec05f047a 0x1c14021803f1446 0x1c8404d8e5d0422 0x20ac3ad870505aa) (w 0xc4c11e881b002e 0x1ffa108c009001e 0x9fe004800f136a 0xfc3238b05082d)))) (q (q (q (w 0x169423a8529008a 0x17c10888510a52 0x8f440d801d09fe 0x17e004800f0026) (w 0x5c415820100cd 0x17c4118143135a 0x3c11e881b09fe 0x17e189801d0012)) (q (w 0x12c427f801700f5 0xb244118313003a 0x1daa033c14300be 0x13402787330d22) (w 0x3c09a813b05d2 0xb4416786c50012 0x1bac01083f50286 0x128c27284e11066))) (q (q (w 0x15a42b980671416 0x3c00980450082 0x2104189801d0012 0x17c16488230312) (w 0x24c04580950286 0x12e42728a0a80cf 0x4dc026801b1066 0x1dac04a80930116)) (q (w 0x1cd41ab82e90c7e 0x3c00980671c72 0x2104189801d0012 0xb3c36586c50312) (w 0x19e0a1805f05a2 0x214203dc51b1ac9 0x2cec415851b04fe 0x1052108c017096e))))))) (q (q (q (q (q (q (w 0x168211eca331d1a 0x8f441e81c500f6 0xd0c2b48009001e 0x128c2708569058e) (w 0x21043ff86e70082 0x84450580450312 0x4c18986cb00ce 0xb244118009001e)) (q (w 0x22c04a814300be 0x19e077805f8126 0x24007855b10e5 0x20f403388231aca) (w 0x17c000800f0012 0x17a03dc067131e 0x1ec03388230c72 0x10c01f8a1880cf))) (q (q (w 0x26b4100813280f7 0x50c7538043007e 0x203c02f832100be 0x26f2099c009001e) (w 0x17c00081898dfe 0x20f2099c133103e 0x3c00482118676 0x203c073805e847b)) (q (w 0x4cc428823d1046 0x1fea11ec009001e 0x1fea03dc20100f6 0x24007880f0fda) (w 0x31a13fc23d00be 0x306c1da85a50146 0x20cc3f487d30f0a 0x1e2c3c782850c96)))) (q (q (q (w 0x210408a873309da 0x399437a8a7b0ada 0x293442a8565197e 0x9fc1a483631342) (w 0x14a411e8ea71822 0xd4407813310a2 0x50c045882f106e 0x17c098801d0026)) (q (w 0x3c00480671036 0x125426a8840822b 0x12dc02280410926 0x20f400089f30ad2) (w 0x4c08a852b00be 0x3c00480671036 0x20cc58684c08267 0xb9458e884109da))) (q (q (w 0x206c08a852b003a 0x4cc02f831d00ce 0xb54004800f0026 0x208c03d89ac803b) (w 0x2402f8143003a 0x395200ec133001e 0x12dc428851b0eba 0x17e24a801d13ae)) (q (w 0x105a033c6950c49 0x1ee022803f0912 0x20cc6a080671099 0x50c022804300f6) (w 0xee417c884c80cf 0x20ca03dc1431a82 0xecc033807b0c8e 0xc4c28d81ab162e))))) (q (q (q (q (w 0x24007880f1d4e 0x19e00e82df00be 0x131425880a10039 0x50c1898ba70ad2) (w 0x3a9c03381e50ebe 0x3c02f880f05be 0x203a02fc01d0012 0x20f400b833d18e2)) (q (w 0x19e007800900be 0x1c8472e854102dd 0x1ffc382874f0e3e 0x21440078009003a) (w 0x19c42888b100ce 0x24007805f107a 0x54a02fc4b1003a 0x10427581eb063a))) (q (q (w 0x59c07d4067807e 0x19c00484b1001e 0x1ee00e805f1082 0x7943af831b0731) (w 0x74004800f101e 0x1a340e540a180f6 0xed41dc87e91092 0x13c09d80ab018e)) (q (w 0x1a2c624882f106e 0x15a426c84e91066 0x7442080450082 0x31e3fb87d10fea) (w 0x4ec142804d0861 0x1e6c06381cd0f0a 0x31643fa87f90ffa 0x2d940a18733006a)))) (q (q (q (w 0x20cc2cb8837105e 0x1042b484d909d2 0x32ac00e8841008a 0x20441a4885116be) (w 0x20bc41b8b650142 0x210403383130b2e 0x203c0a1801d00be 0x20ac004800f00f6)) (q (w 0x19c1a587fe80cf 0x3c00e805f1082 0x2142033c82b0012 0x21541a78b5f1162) (w 0x13ac26c85690b06 0x21040338017102e 0x11402084b100be 0x214202fc01d0286))) (q (q (w 0x33641be86f51b6e 0x15a40a182e706fe 0x11402084d9082a 0x1b9c42a800f01ea) (w 0x282c27184a31cfa 0x22c04a809300be 0x15945284067803a 0x19c4158ac910a2)) (q (w 0x1b3c3738569082a 0x128c2718e7d09b2 0x114020800f01ea 0x24c02f8a0b003a) (w 0x2cb2020c08b012a 0x10c41340678692 0x20ac004800f007e 0x1f7463b880e807f)))))) (q (q (q (q (q (w 0x1c1472a874f06fa 0x24c004800f0a9a 0xdfc0a182e7012a 0x28665e88cc80f7) (w 0xb5403d8851001e 0x104420810d0012 0x17c505803f0286 0x7404580950126)) (q (w 0xfc0778816807f 0x254049805f1416 0x148c614403f8116 0x20ac3af801c8083) (w 0x15a42b1839880bf 0x1ee39987310692 0x18dc4198e471091 0x192c4268625154a))) (q (q (w 0x2d9403d868b0d1a 0x114021882f106e 0x20ac0f281670b2e 0x12c4007800901fe) (w 0x19240d5805f007e 0xc841cc4043803a 0x1ffc03dc363008b 0x7441581e50086)) (q (w 0x12c4007800901fe 0x1ea021c05f007e 0x3fc00e882b03ca 0xfc258800f0012) (w 0x794022407b80be 0x3c00480ff1056 0xfc00e805f0962 0x4441dd8c94808b)))) (q (q (q (w 0x21044198495145a 0x31242dc84eb09ea 0x293439a81f50ad2 0xd402283491342) (w 0x2407f882b03ca 0x17c4d684b1001e 0x1ec42a8b650086 0x742cb8837105e)) (q (w 0x59c0a1803f1046 0x4bc2aa8850806b 0xfc411801d006a 0x3f41a48a44806b) (w 0x21443fd80e90626 0x79401a8a0b1022 0x24c0458009001e 0x208c164801d012a))) (q (q (w 0xd64158143007e 0x2bcc21d85411c29 0x8043ae8d9f00f2 0xcfc4d688510ff6) (w 0x3c4158035101e 0x208c00e808b0012 0x21ca01ac143007e 0xfc4118009001e)) (q (w 0x2943fd4043806a 0xdfc004800f131e 0x7401f80350086 0x3e1a483968013) (w 0x2c3a00ec2d51465 0x1bc201ac3630e16 0x18dc010403f8bfa 0x1164c480208087))))) (q (q (q (q (w 0x1a8202fc5fd07dd 0x17f41f8407b8bfa 0x24e2e780208117 0x8204ac5d30041) (w 0x1a6401040c78c3a 0x446310802081fb 0x8208ac6270041 0x189401041338c46)) (q (w 0x5be2fe8be48287 0x820d5c5fd0461 0x1bb401041cb8c76 0x8c631e8020839b) (w 0x8211ec5fd1209 0x1b94010427f8dd6 0x8be117802085f3 0x82189c6950041))) (q (q (w 0x1a6c01043438d3e 0xd4e1f580208697 0x821dac61f0041 0x29c4010422d845a) (w 0xfae5ac80208777 0x821f7cbb10041 0x332c01043f18ece 0x10565b6802087eb)) (q (w 0x82218ca770041 0x2a24010443b9aa2 0x13066b480208897 0x8226acb030041) (w 0x2b2c01044d99abe 0x14065ed802089f3 0x82289cbff0041 0x27bc01045238c52)))) (q (q (q (w 0x158e5a780208aa7 0x821e6c3cd0041 0x2cf4010456599fe 0x174e73b80208b9f) (w 0x82309cad90041 0x1ad4010461d9d0a 0x18864cc80208c3f 0x82311ced90041)) (q (w 0x17f409f46259b8e 0x115622a8020827f 0x82313ca870041 0x20c401046299186) (w 0x18de6b680208c57 0x82069c5fd01a5 0x17f420442198432 0x864e180208813))) (q (q (w 0x2b4a31cc5fd0cb1 0xdac3a345fd8bfa 0x351c26e463b8d3a 0x73411781148c7b) (w 0x12346a546598462 0x10d470446958c8e 0x361421b892b0e46 0x5c40d842b0e22)) (q (w 0x20f419c8009107a 0x337c4bb4699905a 0xe6a34dc59709e2 0x1d140f285871472) (w 0x1b5416a836301f2 0x1ffc00487570db6 0x3e462b8d328d3f 0x1a7c41e82d5105a))))))))) (q (q (q (q (q (q (q (q (w 0x1d3c733469f8ffe 0x206c07a882d1a66 0x204a350c863002e 0x3a0c37388830f12) (w 0x203c07c81b91dca 0xebc1d8870b0d42 0x5c40d869f0ffe 0x2820dcc00910c6)) (q (w 0x3c9c45080a1802e 0x12fc41c469f9142 0x16844f585691026 0x10dc1d68cdf038a) (w 0x12fe00480171036 0x2421a8e090865 0x1a8428d84be8d43 0x380c40944bf8d3e))) (q (q (w 0x1b9c4418013101e 0x27c474181b9197a 0x1ffc09883af0762 0xdfc34c8009002e) (w 0x28441641b9897e 0x6e445040a18676 0x1a6c44940a18142 0x42158435086e)) (q (w 0xdfc05088630e4e 0x139426b41b98012 0x15cc62185a0875f 0x1a6e71788d28d33) (w 0xcac19481750139 0x137c13e899104b6 0x116c03981591652 0x17ca0bac009089e)))) (q (q (q (w 0xc546fc43298a9a 0x113e0048a388657 0x8f204ec0090139 0x24524423d8012) (w 0x1a7e00489c48be7 0x2a82350c00911dd 0x244cd46b58012 0xdee004837a8d8b)) (q (w 0x2e22193c009064d 0x2402546e58012 0x1bae0048bea8097 0xae2215c0090855) (w 0x2421b42b98012 0x1bb60048a52886f 0xec221ac0090869 0x241d543b18012))) (q (q (w 0x1bc60048b288757 0x249a38ac00917cd 0x2421847678012 0x1dae0048d568863) (w 0x2b7a3c5c00917b9 0x246d6478f8012 0x1e760048e368f37 0x3b923e9c0091685)) (q (w 0x2430947dd8012 0x187e004861e8c27 0xa423f6c0091d9d 0x2475e42918012) (w 0x1ff60048c5c8ff3 0x3142408c0091b51 0x2450448178012 0xf4e00483d2903f))))) (q (q (q (q (w 0x3c222d8c0090b61 0x240c648238012 0x209e0048cac831b 0x3c02415c0091371) (w 0x24763482f8012 0xf4600483d09063 0x17ba3ebc0090fad 0x2424245ef8012)) (q (w 0x20ce0048a5a890b 0x2a7a15ec0090579 0x2456348378012 0x2106004897a9073) (w 0x24d2424c0091661 0x240a3484d8012 0x21460048b82828f 0xfea136c00904d9))) (q (q (w 0x2455b43fb8012 0x27445e83948013 0x73418648558be6 0x66405d809c90e7) (w 0x2d2205dc399051a 0x71c57e4893809e 0x113a0e3c95712de 0x22c61ca833102b2)) (q (w 0x113c461c11d0605 0x23ea1c5c3210716 0x71e4b781c70eb6 0x20e2466cf230e41) (w 0xb04415483986d2 0x1e3a470c3211057 0x2e8449848e78516 0x94c2e283b90bc2)))) (q (q (q (w 0x9d44d384bb1672 0x22b470a867d0a36 0x26b41008a8d12d6 0xb0442189151282) (w 0x23be2f983309087 0x11418480471849 0x11611781cd0c4a 0xb0442189cb11c5)) (q (w 0x18964ab81c712de 0x1b12421cab51669 0x233205fc743017e 0x23364b786730d0e) (w 0x2fe07e8231017d 0x36454d820d0025 0x223c45685490aba 0x5c43787250672))) (q (q (w 0x22b2009c95711f6 0x1c1419c888f119a 0x71c312801311f6 0xbe405f401392de) (w 0x71e38289e4817f 0x22b433e8339111e 0x1c7a312c01312de 0x1d6c33e8e151e7a)) (q (w 0x2cda471c8fb119b 0x6de09d8137036e 0x4c4b7862511c5 0x18963f681528027) (w 0x1ada471c44f0729 0x1d6c160866b0626 0x4c45648ff8462 0x241666f8e928027)))))) (q (q (q (q (q (w 0x2bac1cc82ad0f1d 0x1c146d2835d055b 0x1c0c33a4911862a 0x1ad41a6809c922b) (w 0x1ec600987b0869b 0x235c48ec16f0461 0x5ec07d8f531bc6 0x1ec465181671e3a)) (q (w 0x5ee00988c90636 0x5bc7058b611261 0x19ec5c38852924f 0x1d6c49382310d7e) (w 0xc22429c09d0582 0x17f463289311c1a 0x80442982910c3e 0xb5c066899305ca))) (q (q (w 0x2f4256896b02f6 0x261c0cd809d016a 0x1d6c1608e35072e 0x255c65181670f62) (w 0x4c464831b1e3a 0x3c7446440b592de 0x21bc00b89570026 0xeea009c0b511f6)) (q (w 0x8c40a140b589ca 0x4a148c60702f7 0x3f43a040138f62 0x12b61a989ba8613) (w 0x20ca3d8c1d5089d 0xae4378826702b2 0x214e1908b5a84cf 0x207c10a80dd0dd9)))) (q (q (q (w 0x1b94010481f80c6 0x8bc18a82c116c2 0x249e3b586a08043 0xfb218bc31710a1) (w 0xc6410c861f00c6 0xe5c0f386b48c3f 0x191457b41e78f3a 0x3934493838e90a3)) (q (w 0x7346fc438f8eaa 0x3c6c5aa8012924f 0x242498c01712ae 0x191c6cb409185b6) (w 0x24ee08c8aae926b 0x24c443782ff0025 0x9d414b86b685ff 0x21be10786790c86))) (q (q (w 0x17bc33f866d1d55 0x255a498c8ad106e 0x4c498804b1e36 0x232445688fb0566) (w 0x24c617f81671946 0x250613f83531a45 0x4c498833f111d 0x6640cb8a6a8027)) (q (w 0x23241058688911f 0xbfc47d88ad0026 0xbfe384834c8027 0x21021a6c2b3136d) (w 0x311c31146899b46 0x2bfc52048419246 0x79a456c7ed0456 0xd7c1cb41e78eaa))))) (q (q (q (q (w 0x33540e8876b0de2 0xae615c82728de3 0x1992464c7111b4d 0x16b449248fb94f2) (w 0x131c36645ad9192 0x16b619d85ac9193 0x374419c800710ad 0x16b4000887510ee)) (q (w 0x1c00b853c800f 0x1f42ad8c5b0026 0x257c2ad80688a7b 0x1a600380170a7a) (w 0x257407080f3097d 0x1a4003897d002e 0x33c14c40698b5a 0x349214cc2d90ca6))) (q (q (w 0x24fc2d9834f044a 0x367420685630532 0x316c28d8545120e 0x1f46d382810672) (w 0x31ac00b85ad05be 0x4c00381c518c6 0x1e0348f5700d2 0x1c2d687051201)) (q (w 0x1a477a889c80d3 0x1a600385ad1202 0x26b410082b71505 0x2274485829911a6) (w 0x155c2ad85451cd6 0x1c480892500d2 0x14b42d240078b5a 0x1fe4411406988ee)))) (q (q (q (w 0x119c235860880fb 0x2c046f08a1e8533 0xf3c3ef8ad10116 0x152c68d808a881b) (w 0x10341e787df09de 0x12fe00b8939081b 0x221a29ec34f1b5d 0xcec19c894d154e)) (q (w 0x28a42f88b408b5b 0x33a42d688f30582 0x16b632184f500c6 0x22922d9c2c110a5) (w 0x22922f8c063143a 0x17c62f88609856e 0x6b40dd86a1110d 0x194e23484650b46))) (q (q (w 0x23cc4a888670026 0x4c2f888670a2e 0x222415e88f28be3 0x219c2068939002e) (w 0xb7c4a885f10b5a 0x12fc00342bd8c86 0xb7c4338eaf11e6 0x16b42d98000881b)) (q (w 0xaf439382cb081a 0x1844319821f1252 0x190c23584670532 0x251431782988003) (w 0x190c68140018002 0x42e18945057b 0x43608c40881b 0x16b66c1894c897f))))))) (q (q (q (q (q (q (w 0xcec47981e50d41 0x23ca052c0a5129a 0x221c19c833f0b5a 0x12fc4a888a5014a) (w 0x29600085c3128a 0x207a2d6c0171271 0x19e445245f189e6 0x170c4a285c1149e)) (q (w 0x1d3420646118002 0x1672206c4bf12a2 0x24e4206894d0a52 0x4c23484650c22) (w 0x824171440d814a 0x14a41e387cd0f4a 0x107c23484650b3a 0x146c03742098036))) (q (q (w 0x100c104894d0b3a 0x1034494863307fa 0x12fc4a880a50026 0x1b242e185cb128a) (w 0x11a423384650002 0x1be36382988003 0x18c44c640a58996 0x221a104c46708ca)) (q (w 0xf1e631816d01d2 0x103623484650b3a 0x253225fc5291941 0x172e00084bf0896) (w 0x2514308c6351319 0x172e23384650b96 0x23cc28b840d10cd 0x24e40b688870d42)))) (q (q (q (w 0x11942ce89510b96 0x5b663181ad08d2 0xecc233846507f9 0x1404452416d82da) (w 0x5b431a8945081b 0xd245dc416d8002 0xb2c6d78c630eb6 0x1c9c00382c10b97)) (q (w 0x3a520b6c59702da 0xb044d583d914fe 0x24e446688a487b3 0x251431a83fd0772) (w 0x119c23288ff07b2 0x5b400982cb0462 0xc407c43d98002 0x5c49c8a110652))) (q (q (w 0x229c3148867024e 0xd24265893d05b2 0x236c6208daf0d86 0x31541ec88f30a7a) (w 0x11a423382df0596 0xca60b680130002 0x3f427c8e6f0e8d 0x16b443343d98ea6)) (q (w 0x1263a986130092 0x1b5c116843b0139 0x1241f683eb0286 0x267c1ec86b511e6) (w 0xca44a880fd0ea6 0x4c1f980010462 0x4218404982da 0x5b6024892912a2))))) (q (q (q (q (w 0x9b433d800d1b61 0x18c30e8ce90cd6 0x23cc00b886709ea 0x417c81cb02da) (w 0x25fc49c89510e9e 0x4520b6c0491252 0x241208ac27f06a6 0x9b636c87010e06)) (q (w 0xca63ae81eb07f5 0xccc72a82dd15c9 0x367c6c285f3065e 0x1a7c0f288a504b6) (w 0x1d7438881d903da 0xb041268a0487b3 0x24a40e583d90912 0x9363ae80010092))) (q (q (w 0x12449480010041 0x24f45d3893887b3 0x236c12684e909de 0x11a4194886707b2) (w 0x632126c0491252 0x2b5404a87eb079a 0xd4c274811507ea 0x8bc265893d05b2)) (q (w 0x236c37986c3039a 0x934479853d1882 0x72c234846702da 0x25600080491252) (w 0x45621885cb12a1 0x4520b6c75b11c1 0x4c02489290002 0x28c208ac2c1012a)))) (q (q (q (w 0x1b120c6c4c106ee 0x634260874d0c46 0x25408a8001000e 0x1faa04ac0491252) (w 0x229208ac011001a 0x404a818d8c4e 0x1bfc3988950812b 0x936234846b0de6)) (q (w 0x1e3a68759000d 0x1ab2194c45b1a01 0x784477869d006a 0x18ec3858da30daa) (w 0x1a840f287550ed6 0xf362778012806b 0x4a0f2c1e50025 0x1d6400943d98eae))) (q (q (w 0xfd62a6801287d7 0x4a1fdc4f10025 0x155400944318ebe 0x78e0f180128983) (w 0x4a0efc1df0025 0x1d4c00944ef8a9e 0x11fe23f801289e3 0x4a2a6c5510025)) (q (w 0x120c009454b8a96 0x153e2c180128907 0x4a2a8c57f0025 0x161c00945558b02) (w 0x16062d580128aff 0x4a2c1c5850025 0x16a400945858b4e 0x122624480128b0f)))))) (q (q (q (q (q (w 0x4a245c48b0025 0x13d4009448f891e 0x13a6274801289eb 0x4a275c4eb0025) (w 0x7ac00944e389c6 0x14fe29f801283d7 0x4a2a0c5410025 0x15f400945438a86)) (q (w 0x7660ec80128afb 0x4a0ebc1d70025 0x7b400941d383a6 0x7a60f4801283db) (w 0x4a2d3c5bf0025 0x16e400945a98b6a 0x16b62dd80128b57 0x4a2dac5b70025))) (q (q (w 0x165c2c840138b7a 0x164e2cb85928b23 0x13f2248c5970921 0x165c2af44fd8b2e) (w 0x15862cb85608abf 0x13fa0f7c59703dd 0x165c3b044ff8b2e 0x1e3ad80068b2f)) (q (w 0x12122dbc643177d 0x1d5431d4485811e 0x9b61e6826c8b73 0x12b22ddc3150011) (w 0x66c44744ad89da 0x16ce32385b28b7b 0xe3a2d8c08d0b61 0xc84456438f86c6)))) (q (q (q (w 0xa8e21682a28b7f 0x209a0c2c1870309 0x8c4022418786fe 0xf160dd83c4808b) (w 0x10b627a81eb0b4d 0x274227834b0d79 0x169c0ce81ed0b97 0xfd439046138b52)) (q (w 0x1d6c3b2426d84da 0x188e2a081148c3b 0x2182318c7211cba 0x18c438181150a9a) (w 0x218230ec75b0c3a 0x1c0c08a859d0a36 0x18c623484650e02 0x18c4390851b0b39))) (q (q (w 0x11a430e84650eb6 0x187428b88f28c3b 0x18c43a6826c8c63 0x18ee077895110ce) (w 0x106c20c844d0019 0x19ee07587ea8833 0x5c433869f81b6 0x1874479863b1272)) (q (w 0x2004256882e8c77 0x219c0498f030896 0x12c400b807f0f92 0x107c04380850102) (w 0x187447984250846 0x3dc07180a08897 0x24e407788670d43 0x1874479863b0896))))) (q (q (q (q (w 0x254429e88da8897 0x187447982f9039a 0x254460444b8896 0x63464c40958896) (w 0x107c04380850102 0x1f720c6c4250846 0xee4400893904fe 0x119c23283fd0996)) (q (w 0x21c042808108d2 0x23042128423083e 0x25449486350092 0x63662086c3031a) (w 0x112e02482d51181 0x24a4225824d0319 0x19ac08a418d812a 0x1194308424d8a8a))) (q (q (w 0x1bfc22a444b88ce 0x112c64c818d12a2 0x21404a89291272 0x204043841f0846) (w 0x6344a8874d084a 0x6343a68950812b 0x1c7c126872088ab 0x1bfc04a84551cba)) (q (w 0x11ca04ac18d12a2 0x24f4037c46900de 0x122435f418d8c66 0x11a423380a4849b) (w 0x1be319806e814b 0x254000869f1181 0x2543188866812b 0x11562a68724812b)))) (q (q (q (w 0x14f604a854d0c45 0x187604a8c551ca9 0x315430e87650a79 0x2f42d44095812a) (w 0xd4c1d7453d8b56 0x3dc07187ea8c3b 0x18c616589508c47 0x1be0378095082a)) (q (w 0x236a052c6350149 0xb2c08689510432 0x1bc4a280a509a2 0x24f4433892907da) (w 0x119c27183fb079a 0x2302037c09508d2 0x16a2052c0490c46 0x24a210cc4830a96))) (q (q (w 0x1d1c31840a5814a 0x4541388313064e 0x12242d480130a7e 0x1bc10c80a50396) (w 0x170c14c4415812a 0x1054311c62f0533 0x2541654415928a 0x2b4429f81148597)) (q (w 0x12241e786410b52 0x105620a806f0432 0x18ee252853f1021 0x32d417c86e70319) (w 0xb2c4a8863b022a 0x1054494806f0432 0x636109866880df 0x24a4024806f1181)))))))) (q (q (q (q (q (q (q (w 0x1444261406f882a 0x28342b344158a12 0x2b4420a81150a96 0x2941e683cf0c82) (w 0x28c41f7456780de 0xb2c4a8857f0532 0x1bc2b389450912 0xf4420940a5814a)) (q (w 0xf342be835309b2 0x8ec0a142998912 0x155408a463b8d7a 0x18ec1a58313013a) (w 0x1ecc209841b0792 0xf2624483cd00de 0x67408a854b0b4d 0x184203809d082a))) (q (q (w 0x2042203c3cd00de 0x10741e885090a22 0xf34037834b080e 0x107220ac3c90912) (w 0xabc2aa840707a2 0x1bc20a86bd1462 0xabe1e48489079a 0x1af4518857f0c61)) (q (w 0x24a424482af0626 0x29431686350c5e 0x1bc2b38945012a 0xb0415b8de680df) (w 0xfbc31840a5812a 0x44948489014a 0x25403788c10092 0xb2c27889508093)))) (q (q (q (w 0x3284024c04900df 0xabe1e38048814b 0x12428b865311e5 0x292024c2cb12a2) (w 0x1260248867055e 0x253402484bf1271 0x1be03780a5812a 0xabe1a984e90825)) (q (w 0x2514024844b1271 0x18241f743c7881a 0xf1c494863100de 0x29424443c7812a) (w 0x184449443c7878e 0x24e42338465078e 0xf1e20689450092 0x23021e4c4890025))) (q (q (w 0xfbe1e380010cf6 0x101e24581ed0025 0x1e2c372822b051d 0x219c00b88f3080e) (w 0x1bbc1a3831107de 0x1bc024893905a6 0x13a41e380011182 0x11fc0ec8012851f)) (q (w 0x1c2426d81150256 0x25443a286d90e0e 0xa3c274806f0596 0xe7408f844e822b) (w 0x13a403181eb02a6 0x103634e809c87df 0x45436c84db024a 0x254437387450e8e))))) (q (q (q (q (w 0x230418d83ef0596 0x13a420383c70002 0x1ad4318411580de 0x1bc04a8407022a) (w 0xa340b7406f89d2 0x84c3228a0104a2 0x219c18f8063051e 0x23040248939002e)) (q (w 0x1bc47983c70002 0x45631183c680df 0x20408a806f1931 0x108c20f8087010a) (w 0x33842d7406f884a 0x17c00b886709d6 0x1bc49482091932 0x108c04280491272))) (q (q (w 0x10940408087083e 0x4561e380011182 0x11ac233860f04d1 0x326431980011182) (w 0x12449c83c70412 0x21c20f8423010a 0x45447984250102 0x18c2000c06f1252)) (q (w 0x20fc04a80010a9e 0x119c23480491272 0x1260ec809c8003 0x2c8a000c0a50001) (w 0x8c441406f8636 0x6ac44d8a23019e 0x1be037801d122e 0x2272040c213142d)))) (q (q (q (w 0x1832042c859002e 0x3e2043c6c905d6 0x340dc409582ce 0x1152052cc0b0022) (w 0x377c45b41158eb6 0x44e841258ad2 0x9a60008b368413 0x1f6a147c0010ee1)) (q (w 0x43bf42cb8002 0x226000808885d7 0x1e121e3c0010f01 0x43ba43ef8002) (w 0x107e00087e0882b 0x1dba211c0010fd1 0x421344258002 0x112e0008538884f))) (q (q (w 0x27ea22ac0010cc9 0x463e44658002 0x11a6000879688cf 0x375a1adc00106b5) (w 0x46bb446b8002 0x72600081c888ff 0x32c225fc0010f81 0x468c45118002)) (q (w 0x14e600089968a2f 0x3d2a2aac0011a69 0x44d245678002 0x183e0008c268c13) (w 0xf12308c0011095 0x455843c58002 0x6de00081b68c47 0x11a2000c00111f5)))))) (q (q (q (q (q (w 0x1f2c16540a38146 0x128c30e44698786 0xbe4184461d84fe 0x7b4162839a8613) (w 0xebc0e582988c63 0xa66251827f06a6 0xebe252853f1301 0x10c40f681d90b95)) (q (w 0x106c5c680268b97 0xd4c2e582af0b4e 0x9e24481cb09d2 0x247a31dc5150b25) (w 0x1a4a329c70d0e1e 0x7b42f94665900e 0x1a7e66a83970cf7 0x92a356ca310d79))) (q (q (w 0x153c3a246c980c2 0x191c126474f8dce 0x1d4e14a809c849b 0x1d5e33f866d123d) (w 0x106a3acc48f0025 0x191c35b475d8912 0x1c1400381b48ebf 0xdfc65e88c51d66)) (q (w 0x206a3b0c8a9036b 0x247a3b2c0f11daa 0x257438f8e5d0ce6 0x33c65e81648ce7) (w 0x19ca3b7c5150346 0x257a339c95d0e0a 0x763b7801d1c92 0x257433985091235)))) (q (q (q (w 0x7640f6809c8ce7 0x19cc00e834c8edf 0x1dc619e888a803b 0x23dc19e81b51115) (w 0x257200ec673003a 0x32f43b841b5937a 0x6d41b188f70ce7 0x149c43541b58e16)) (q (w 0xd32293c8df1e7e 0x1d944454771836a 0x25543b888f70a4e 0x6d43a286e90dce) (w 0x257200ec01d0e16 0x149e33981b59be6 0x149c47b831b0de1 0x9f405885f28ce7))) (q (q (w 0xc6c105834d19aa 0x149c47b82bb0cbe 0x1bc627485a8869b 0xc6c34f853114f5) (w 0xaec339888b069a 0x257c29388f7036a 0xd4c5c8401d803a 0x66c3a941b584fe)) (q (w 0x66e13e82750162 0x2b0a1a6c54f09ad 0xadc1244527856e 0x82c188822f0462) (w 0xe640ec844e8623 0x1a7e18d8673872e 0x1d4e37281ed0b75 0x1ad422781ed073d))))) (q (q (q (q (w 0x98c4ed476586da 0x22f40cb870d0666 0xb541cb8399089e 0xb040f347718636) (w 0x1dd604f856683cf 0xb04138477f8692 0x191c53147818c8e 0x1e5e37283968f0b)) (q (w 0x4a2fec2c30bf9 0x153c20385b90092 0xd841cd40498912 0x7445447a583a2) (w 0x1262748048803b 0x34323d9c1e30139 0x121452147c18c66 0x33523e4ca350242))) (q (q (w 0xc6c39f47cd8862 0x297c43b80171206 0x1f6e70183c48e7f 0x257a3efcdbb13b5) (w 0x297c43b873f0d42 0x1f7e18d87de8fc3 0x257c3ef87e11205 0x2e5c3c5473f8e7e)) (q (w 0x29523c5c6ef0dca 0x118c23647df8c8a 0x257a231c35d15d6 0x151c3f0c97d025e) (w 0x15743f047e9928e 0x23443f48e010ab2 0x95e481883304ae 0x169a3f0c34b07e1)))) (q (q (q (w 0x1fa624481df09ea 0x1ffa3f5c73f11a1 0x574700815b02ea 0xdfc0be825682eb) (w 0x2720bac1750bde 0x9f412d84510182 0x1ffc01784df0046 0x1dc0bf815b02b2)) (q (w 0x1cc38a88ee84af 0x1c3c0ae883300da 0x99c42682571c02 0x83415c417582ea) (w 0x97c63487ff00e6 0x5d60ba842f0872 0x293410f8b63048d 0x27212bc32100ba))) (q (q (w 0xae616e88ef02be 0xcfc45a8175112d 0xc54117892682eb 0x137e2188a0288a3) (w 0x28e09a80a3026d 0x1fe600b8bc510fd 0xe5c199870d04c5 0x1fe4719867b0662)) (q (w 0x301a131c01710fe 0xbbc04f864b050a 0xd242f98b5f0e66 0x1fe621887528cf7) (w 0xdfc2948a210295 0x10c41cb48018dea 0xc5416087f9100f 0x76422783968ff3))))))) (q (q (w 0xc543ad85bb0ea6 0x179e00385e68ea7 0xfd2408c0071be5 0xe721fac51b1bba) (w 0xffa40fc43103d6 0x1b0c3638abb05da 0x13141f9847301a6 0x1f4433240d38ade)) (w 0x1b0c37d84cb07ce 0x19962b78abb0e6e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2211045117289995720523604235010054),(3,17249050677),(4,1153027619828457632),(6,128657491853445),(7,1153027619828400191),(8,128657491853459),(9,9445732883617782431840),(11,5704785945),(14,140751716917332),(16,110513872101478),(18,1139539913710534820),(19,633894216818887559941291032672),(26,17114341533),(27,57179973951495),(30,1153049061714403473),(31,1144050109400924263),(32,8389353557),(33,15638241382),(34,828762948562108441),(36,9445881501855260352608),(37,53199119357137852752724021),(40,1188963496839159812),(41,1188989885118226436),(42,8560081978854546219141),(44,8560248627436069265541),(47,13423403111),(50,900803498022609028),(51,860235361274970137),(52,563003284903239712),(55,1148524019999105078),(58,140754468946138),(61,1144045712696524903),(62,120960776315037),(63,1026937271796375576),(64,12148056164),(65,138548733771804),(66,105564660236373),(67,3837386676579804274711),(68,1823983139865886726),(69,14362927207),(72,9076626847212990832787),(73,15369789542),(74,810731505609375773),(76,8634071639125399011485),(77,17181941996),(78,11678236816),(80,80273207730201),(81,237703832053142425012367704070),(82,9335106463470297022591),(84,68916889258322026468835528),(86,436899745752399889),(90,7933059333877948137574),(91,1044936279761125521),(93,77378373754333815217905815),(95,1153061709118537830),(98,17593998188563),(99,135805726416998),(101,382836206641291283),(105,386275679452277586426501455900),(126,17114718310),(128,53330005188633),(129,1153060609606770901),(135,828761847708663836),(136,9076870068534930620518),(138,1139540461855711328),(139,10256777044239291965458),(145,74356059178275094559613072),(146,64987068525668260530012212),(149,819742003801809042),(150,963858841145106578),(151,995364242830393397),(153,9076870068534930358374),(158,12215132311),(159,128106460422247),(160,4095641094161493803030),(161,1071984267951915110),(163,977387234293719193),(164,118211795673241),(165,477900472245684997228256264279),(167,74357018553099709329178777),(170,119989614136321549866778630),(182,16980123801),(183,100067236438119),(186,1144020416680927285),(188,1148519072331612326),(189,130855172620390),(194,69822679621663),(195,7121222423156741546037),(196,17114833069),(197,571991241227755547),(198,129208187396277),(200,427876053152079903),(205,8707723487088370548897),(207,135252883726493),(208,9224353919441487233170),(213,100067035111527),(215,30238650376217),(216,563003285439774745),(218,8154447287659701805158),(219,163424709612943490551042342916),(220,1139490978932973633),(224,250093207781356214958407548953),(227,139104060350621),(228,158470228893074475671022075910),(229,15638012006),(230,16577388646),(233,88521357631584),(235,88521357598816),(236,106113677910112),(239,88521223381088),(241,88521223315552),(242,106113677893728),(243,140200686059673),(244,88520954880096),(245,106113677860960),(246,106113677795424),(247,5940563246247708852321),(248,137451235827885),(249,314468205850267247214774861862),(255,3726467505962992566307),(260,2656538328690782707716),(264,864771401663356981),(268,9445732883618118344800),(270,117110874611776),(272,8633995047142119637016),(275,1324087980348203042),(276,1324114368627269666),(278,11745419366),(279,12282290278),(280,1908838),(284,42374274434318294683677147508598358174),(286,9408884418821112406119),(294,1153051260469248096),(299,58337164739450265183641653),(300,737844303674773939675023573027),(304,1126029112412356783),(305,3732404123599839090245734039257113),(306,982954919705794484847643869190),(307,990898032773275805),(308,163424709612943488351884935172),(309,3984965149814424313933),(310,1153060607123595360),(312,633895425966095133300089233584),(317,1153061708246114497),(319,16577650790),(320,98967590502465),(327,1783450743219552262),(328,8781541983078880698407),(332,968391031362732128),(337,8634121187518869840077),(339,96218878607500),(342,77380476696672315993678001),(343,70125630574459423805980768),(346,125908377215149),(348,1126006021392851088),(350,17181941989),(357,1783483732595408962),(373,1751925545827958790),(378,9076766462650938220691),(380,17114783846),(381,139648514072702),(383,77380661402819776862339216),(384,1026930677746671685),(385,855785096552431766),(388,1153061709118423142),(389,1053962173263609884),(392,100617462063206),(393,16040943718),(395,968384433756758169),(403,12819243169),(404,1044961022464073892),(405,135252883726502),(406,14499438098204019703812),(409,12752076954),(417,140203773485158),(419,999917878961954963),(421,16040452198),(422,77078097771412606093410400),(424,1153047412648313005),(425,118210990497894),(429,38083524784854321131028486),(444,1148519072331612335),(445,140200551833744),(453,9482495749231985606809),(455,140204242903212),(464,9798975555),(466,117656267792451),(469,13221642372),(470,13355860100),(471,8449595192838920413280),(472,15234908292),(474,131404995551334),(477,7969961829224621981798),(478,3837377684774920298501),(481,11953868503918762827780),(482,2028481146727829771642927361236998),(483,1765436344710070278),(484,9445732883617312669792),(486,119311307448416),(488,1053962173867958469),(489,905324142563459230),(492,141304358510688),(493,125357748953229),(494,68726255427657),(495,125358554259597),(498,179226167279687),(499,179227241021511),(500,179227241136199),(501,17249050720),(502,14362935495),(503,1805968741356404742),(504,8781505959783715651686),(506,9335047913917569835025),(507,55531847458893),(508,117110941868213),(509,119311307055200),(511,463924643527991334),(515,77379443782593027605930080),(516,74357535088955371765809255),(517,74357129229057803381031049),(518,140203772854416),(522,1841997538375368710),(524,579426064126848921316006887557),(527,1837526928123854914),(529,1769972933713297474),(530,1806001730732261442),(531,1824016129241743426),(532,12147957788),(533,13758513284),(534,77379369959587935748825184),(536,17248559200),(537,16980476124),(538,14698037380),(539,15771779204),(541,1153061709117907046),(547,99516003090456),(549,262472305979671137239836409884),(551,12953460894),(552,12953509990),(554,4021867644610805334082),(556,4612172464368527310884),(559,7121298997547969519769),(561,619028357102712619032512872605),(562,262470491963644309505084358662),(563,14462819345579271913478),(564,262470492258837264976979705860),(565,262473817026188621641226010630),(566,57430765657770610398552216),(567,116558500888604),(568,9224425985282399371418),(569,463922444504809545),(572,18445188629502782599727253331441336326),(574,1513254010118275088),(575,544517586435401577992574348369483201396754),(576,8707854107422362206348),(577,14027432032),(578,139648782508177),(580,14027399264),(581,114912455172192),(583,14026940512),(584,941364485729419361),(592,14647120165776485146642),(598,9076766468696171503718),(599,117661972979867),(606,8707894648615906992292),(607,19345137646807024857645062),(608,139103053258848),(617,60480052568134),(618,129757741351014),(620,129207046316134),(623,1071986469257093216),(625,119311441764448),(628,119311441666144),(629,119311441272928),(631,121510330343520),(632,17249067104),(634,119310501748832),(635,16980418653),(636,9445881511200907837542),(638,977398780306587745),(639,977397680794959969),(640,15369347174),(642,495231632795855984555747049604),(643,4501428942933745917978),(648,30529029805961730265759748),(649,9076829499850306502758),(651,314473947251642101741538902022),(656,572010485097168925),(657,1071974922304405606),(659,1153051260939215021),(668,220701672521990150),(669,1004350551364132889),(670,9445732885817342435424),(671,121510733455456),(672,139103053766752),(673,121510732996704),(677,121510330736736),(678,139103053652064),(679,140202699579488),(680,140202699612256),(681,8191322758109136601190),(682,2576128490155725788161253572739078),(687,9298154428528259072097),(688,8154442781860312612961),(689,15772000358),(690,1031424930250670182),(691,255035597656455968619560566788),(693,53332421566534),(696,1324114368627269669),(700,12148056210),(701,12913288357382577635358),(702,122610245099616),(703,140202699120736),(704,141302211158112),(705,122609976205408),(706,122610379268192),(707,122610378874976),(710,9445872513890747326537),(712,1004422578033639521),(713,1144036915529629793),(714,1144036915530088606),(715,1157564759123951713),(723,9445723876418527690848),(724,9445732885817342951520),(725,9445732885817342558304),(726,9445732885816805687392),(727,125906229543065),(728,936859234150260876),(729,110513871962265),(730,8191345279406278180960),(731,15369535661),(732,140202632290479),(733,140750441865376),(734,101167351996575),(735,7121267467951726141593),(739,98966314582044),(741,8560226105037402456160),(742,15053020601789300105250),(743,968384433957838950),(745,125907236135014),(746,139104127500388),(755,139103590260789),(757,1053962173263970376),(758,252568180981081323446043262992),(759,869289846644121754),(760,1044961021927170201),(761,12953575568),(766,1153061156073644135),(768,3984965150914137309189),(772,262470491963644302907209203716),(775,32039854998554296940249104),(776,778581075836073186583789941707760974910677008429558579204),(777,633895425929192633554361434208),(778,128106528039079),(779,121510733267122),(780,131403183644839),(781,31435871780660140518457367),(782,999917329072070758),(783,9408803348528047005798),(784,1153052362329661542),(785,21103543119882636097770431235496132612),(786,65289115531160426537730184),(787,139103590260838),(788,855784546460942438),(789,574464024742419781414476505113),(792,1153027620230799456),(795,824255499100815462),(796,125359560679527),(797,1144036911503073377),(798,609131789255712101706524459154),(799,436900842579345425),(807,38387896264766051968630826),(809,138002938036308),(810,139103590424740),(812,124258102992998),(818,38387158345452510488543278),(820,129208187396260),(825,1153027620231118944),(826,139104999932097),(827,91813382119446),(829,2152281908490562766520595165889521123907223558),(832,9335119983066950090924),(836,77380661420849020255346832),(841,1648378493627318318),(842,110514207752337),(844,572024229395660831),(845,100059853537308),(847,1153027620231094368),(848,117110135595033),(853,959366236633006104),(854,1153052362061512862),(858,140200686117008),(866,17114325136),(868,8560194570494498078865),(882,106115691372688),(885,8191327264458147430550),(886,8560262138231461576836),(888,77379443800615123703898208),(906,14698307716),(909,1825629815405912092242252031639556),(916,118210453495958),(918,609137228499441555666606841879),(925,130300651741276),(927,17047134334),(931,1153061708313116862),(932,563003285439946788),(935,9445881521097653338208),(937,139101174423648),(939,1067472972682731604),(940,9445732883614561083488),(942,8560262138234951237728),(943,1153052362329890992),(944,116558769324097),(945,30225580627235338146856964),(946,9445881489759961284704),(947,14698111108),(948,14647012050793696116740),(949,106114550341789),(950,14794586003383372529668),(951,106114550341728),(952,140750441922741),(953,15089733908562725355524),(954,359033743667864827568477904900),(957,3350793),(958,1107991623554752662),(959,472936922368302842318548049924),(960,77379406898120326785867969),(961,14757800630218742456338),(962,1153061706299678895),(963,15052948535398095282194),(964,47832447057945),(965,7932969247590541836432),(966,3252503),(967,97318457319579),(968,3350807),(970,3350811),(971,9445602261634725052560),(972,9335106465120168116248),(973,7121298997547969659037),(974,140200686059680),(975,3252517),(976,3285285),(977,684616966711189528),(978,1153027619291390109),(979,499958389288804420),(980,3252519),(982,3350823),(983,3219755),(984,106114751668377),(985,783714856452989024),(986,3350833),(987,3219773),(991,3350845),(992,495452590436966473),(993,3350847),(994,7859128210504095899672),(995,959350843068416028),(996,5152341170814031918944750272716936),(997,3252549),(998,869295894763405408),(1000,3252551),(1001,923333042776555660),(1002,572010484829044758),(1003,990910679707459765),(1004,9408965512753543913662),(1005,247617327444445470081857822726),(1006,1126035161068511410),(1007,1031448573777617060),(1008,855780697969082470),(1010,138550612819996),(1011,172881056634402425068398018199786461724678),(1012,9445723868168767873120),(1013,17046683700),(1014,106114550341785),(1015,9445804950007443751057),(1016,116560379936796),(1017,109960961753160),(1020,12953509984),(1021,11543920772),(1022,905324692453490846),(1023,139647775703166),(1024,58337459770250861457629269),(1026,33551602663466231138893870),(1027,869299194036617312),(1028,125354124542052),(1031,85771705942044),(1032,16979959861),(1033,117657543147606),(1034,68726658211932),(1035,905324691849511070),(1037,116558031519828),(1039,7121298997547969486944),(1041,990910679573217437),(1045,140750441873561),(1046,98965845475380),(1048,95668317429913),(1050,12064467880474358890500),(1051,8707732494287625265309),(1052,140200686051481),(1054,105562915242048),(1056,77380661200134150908846116),(1057,9445872506193091928100),(1058,436899746758729745),(1060,140750441808025),(1064,1031448572972007557),(1066,75564984997886975089688720),(1072,140754468700365),(1073,83572682686488),(1076,224858449903644),(1079,1153047410500821165),(1081,7010587004609114587238),(1089,100065357103158),(1097,3837359656632313913361),(1104,138548264075388),(1107,118210252169369),(1112,75564985024911871522898077),(1121,7010591510957521100953),(1124,4501446958981254103063),(1131,7121271966053795242117),(1134,105565264257088),(1136,17181450393),(1137,869299194036486302),(1139,97318255992987),(1141,137451705614483),(1143,1126006021661343888),(1146,1107986675685179542),(1156,1153060607593283648),(1159,137451235696797),(1160,140754468479159),(1161,108312365498509),(1162,139102986657985),(1166,128105319874727),(1167,1053962173800874068),(1173,1053963823134769180),(1177,125357748199527),(1178,905324691983728793),(1181,1148519072331407507),(1184,65289927305008105422782566),(1185,15906676860),(1187,1139531112986681484),(1189,129754184654981),(1191,1107991623554752535),(1193,1139541012483997768),(1200,1044936277747040293),(1204,436889297707253777),(1208,1004359347591520278),(1216,8449599696438547857609),(1217,144295842370688724872495736458395047297030),(1218,423386197889835030),(1221,99517346291740),(1226,2089251613885956380608398153007108),(1230,8560230599291517042833),(1232,34088551882774),(1233,9445602261634255102097),(1236,1153060609605673042),(1238,3691421732),(1239,140754468946149),(1240,84023517550922875531362322),(1241,9445795941157780619409),(1242,140204712886465),(1246,140204713132205),(1247,1044936279761035409),(1248,1044961022799421613),(1251,117658147291287),(1252,572024230066839646),(1254,563003286043754525),(1255,139105000063169),(1257,75318694191126),(1258,1153027620230914201),(1259,68725315903517),(1261,12349513892),(1262,15369437365),(1263,9076798002144061595846),(1264,2576128491667288936085706539925510),(1265,9445777926758532939921),(1266,1139548160517644445),(1267,9076798002144061595798),(1268,122604070322286),(1269,572010485164728352),(1270,100065961246871),(1273,436900846606229533),(1274,9076770979996407218326),(1275,140204713017537),(1276,1153060609606721693),(1278,633902378470293652773843484828),(1279,1153052362061512897),(1287,56631627382820),(1289,1416263395516071695166875080784786096824303620),(1290,101715093749812),(1293,53332018757661),(1296,1450048),(1301,1044961020786090148),(1302,5839167556),(1303,574473094970082794893887996036),(1304,1450142),(1307,9408708773487305965718),(1309,109961431023668),(1310,15369511093),(1311,1044941228704391304),(1312,106115154436246),(1317,110513066713241),(1318,34088551882790),(1320,16577446042),(1322,8560320698775009566884),(1323,1153052362329948318),(1324,139100973056154),(1326,12349513901),(1328,1044941228570157192),(1330,8560149538896942063752),(1331,69825297104947),(1332,7674638256168252833925),(1333,855785096552333462),(1335,51682885672982),(1337,968374536742576192),(1341,69827377856604),(1342,1044936280767832200),(1346,95811097744028966372655110),(1350,140754468774052),(1351,68726725288021),(1352,140200686010538),(1353,125906430828680),(1354,138550546104385),(1355,68726725288027),(1356,490945691066671136),(1358,9335110974766774091947),(1361,1736771),(1364,59380540940324),(1365,7010564482212260143250),(1366,101167352111254),(1367,140200082071702),(1370,140754468831325),(1372,8560320675682781962373),(1373,572024229395619902),(1374,1153027620230865041),(1375,17114259626),(1376,68725986992196),(1378,69825498669118),(1382,436895895246839833),(1383,106115624272032),(1384,129208187396292),(1387,9445881521099734106305),(1389,1044961022799683717),(1390,8449599696438547857613),(1392,168796006615221842187011064880922290601988),(1393,8560320698773063123077),(1395,14832353435),(1396,140754468626603),(1397,137451906982042),(1398,8707908163809546305621),(1399,7932928714643804045465),(1400,386269332112014665571836854288),(1402,9298154421375527026716),(1405,752158319288533062),(1408,1031445275377049801),(1410,13221199957),(1411,55531511914569),(1412,55531176370249),(1413,468429892288585764),(1414,454916894383218717),(1416,436901396898586646),(1417,140754468184148),(1418,486445391383535689),(1419,50583374045252),(1420,968375087236694163),(1421,125907034874034),(1422,6174728277),(1423,815242252733530140),(1424,1044931881714614281),(1426,869299193969508512),(1427,140754468946133),(1429,563017030409297997),(1430,391847256133091353),(1431,17181941973),(1433,1044931881579372553),(1434,50583239565348),(1437,68725986992210),(1439,55531042127945),(1440,8560194579841018003609),(1442,138550545227805),(1443,140754468774089),(1445,1112510068736827588),(1446,30240126844950),(1448,1144052856703139893),(1449,8560081975006120378393),(1455,69827377741886),(1457,11073413173),(1460,1144045712361414830),(1461,4990007617582793217391283436707893),(1463,9076798002144061571095),(1464,563017030879158357),(1465,67626139820100),(1466,1031441426146705561),(1467,9445881489759491457184),(1468,1044950024864448657),(1469,15772459172),(1470,1153027619291398297),(1471,463918596079820822),(1472,137451906982058),(1474,1153027619291398207),(1477,131406605836410),(1479,55314001523069623900758089),(1482,869299193298288793),(1484,129757741613220),(1485,129757741613093),(1486,495453140528439334),(1487,68726725247061),(1489,9076798002144061104275),(1490,423386199232012313),(1491,423386199433338905),(1492,99514191454232),(1493,8560262142083443769353),(1494,140203706269879),(1495,120409476751519),(1497,9224480051020600803506),(1498,574473094970082794893888233608),(1499,9298154428528259072029),(1501,14647012061241271173124),(1502,3579082728196762968068),(1505,29319919527919614859747397),(1507,1153061708850094270),(1509,129205368406189),(1510,129205368447149),(1513,292768062787231761),(1514,7121298996998213730457),(1515,995408229403304106),(1521,105563653611584),(1524,619044377030187124733630783666),(1527,999920078253867162),(1528,990910679573102739),(1529,981896881704902803),(1533,1062977069368344687),(1534,122602056810528),(1536,1139548708125474840),(1537,990910679573217413),(1538,128657491853484),(1539,2576128492272046993798200480104454),(1540,217711624323100),(1541,1053962173263904832),(1542,1053962173263806516),(1543,1153060607593185332),(1544,6174711827),(1548,3763460089245669244944),(1549,2576128492272047016320048250077190),(1550,50583239434245),(1551,53332018872349),(1557,4058752127208773902383),(1558,204807),(1559,116561655931021),(1560,53332153114653),(1561,9298190454025937649729),(1563,6510305365),(1564,114905475432480),(1565,954862087452164228),(1566,8117288055794293727372),(1567,138546988474418),(1569,69827175915551),(1570,14831771733),(1574,83571272851480),(1577,141304223744064),(1580,12913153249393488076830),(1583,5704925261),(1584,59929558425677),(1589,2147688455),(1590,4161200135),(1593,37480611550194927575646236),(1594,35738288857105),(1597,106115154485412),(1600,1139548708125704244),(1601,16980484196),(1604,1139541012483932224),(1605,1139548708125802560),(1607,122604070322238),(1608,1135035763589218428),(1613,12214222855),(1614,6174711875),(1615,99517815881782),(1619,4575283480919508918338),(1620,125906430894253),(1623,207996898847158477818741964804),(1627,486447590608248900),(1628,12148113436),(1629,549493036313624595),(1630,12147990612),(1631,53332488216599),(1633,5704810515),(1636,549500184615862322),(1641,3984965149814021595204),(1643,572024230268117079),(1644,572024229194113079),(1649,51133398310982),(1654,609131789255712046175146475545),(1656,38387305919409498479984711),(1657,571992890495377430),(1658,137451705442451),(1660,55528894382085),(1661,128654404575399),(1662,2109625640120602663034315274764292),(1665,140754468798693),(1666,53328260309014),(1667,307029079380134328772889460740),(1668,140754468831467),(1669,140754468692181),(1671,109407715909654),(1672,4685909891718998056985),(1673,69826371108955),(1674,4058752127208035762198),(1677,990910679707459780),(1679,51682885673030),(1680,138548666179608),(1681,74356907868128918665347224),(1683,14499802907367096500228),(1686,563003286043729945),(1689,1134987379305095221),(1692,4612172464368527310916),(1693,1044931882184392837),(1694,1031449121452834983),(1695,91813382119477),(1697,391851654649405465),(1700,463922444504735766),(1702,1153052360450842800),(1703,53332622319625),(1706,9076798001594171465926),(1710,1044941228570099876),(1712,139104999932109),(1713,139104999809181),(1714,17114833116),(1717,468430992672432175),(1719,7969817686545936883848),(1720,1022438076189417623),(1721,968391031162069145),(1722,828759099466383399),(1724,572010485164761120),(1725,486445941139349572),(1730,16845996156),(1733,138551350435869),(1734,954846692409614360),(1736,40134322102277),(1737,8560118009301302313093),(1744,1139548708125507612),(1746,1153027619828457648),(1747,138551351279669),(1753,12282405037),(1754,1153060599338090528),(1755,139100973080730),(1756,1026920229701976092),(1758,571991241227903023),(1760,1031434827935907973),(1761,572024229798092847),(1762,1044936280230731909),(1764,563003285104205849),(1766,125356473090076),(1767,69827377872990),(1772,463926292795432998),(1773,436900845800628241),(1777,8560158546095391252613),(1779,138551351410741),(1780,135252279746735),(1781,8560190076241860485272),(1782,121502813560905),(1784,117110069239860),(1785,17181941933),(1788,1107991623554752678),(1789,8560194579841554874513),(1790,1112518865903722669),(1791,99516272549916),(1793,436896996301971481),(1796,16980484314),(1797,463926292661215268),(1801,1112518865701675141),(1802,139102986444973),(1803,1153060608667246805),(1804,999920078253867165),(1806,130306759041148),(1807,74356907868130567932788888),(1808,74356059205296692592320662),(1809,44532368613393),(1811,1153060609606770845),(1812,1153060607592955928),(1813,120409275383965),(1815,106115086336028),(1817,140750441873568),(1818,1153027619627073696),(1820,69827176415279),(1821,1107986675685179536),(1823,140750441922720),(1827,59380406591561),(1829,1153052362061488304),(1832,1148553157863170223),(1833,9445872513898197000276),(1834,17181941980),(1837,486445941139087396),(1838,140754468946125),(1839,968391031631978653),(1840,76168968148188647481917488),(1841,391847256133115929),(1842,572025878663061566),(1844,8191327264458348740791),(1845,9335106465120168443968),(1848,8154415749262129758261),(1849,9224335911640584355991),(1855,30239120105491),(1861,8560320691627646886052),(1872,12282405017),(1873,55531042054180),(1875,10537345076),(1876,3837341646082565283910),(1878,1148518522240049296),(1883,1012665479947595263106229518340),(1888,8781713156152967176329),(1890,1053967671761666148),(1892,1053962173263577112),(1893,57181517660167),(1897,8707894651364685750405),(1901,105565129834560),(1908,15369412761),(1909,963869286572146753),(1910,138549002444924),(1911,314473646127153998485709750338),(1912,117110136307736),(1915,117108525695000),(1916,572010484829167686),(1917,94568469504053),(1922,51683154124822),(1923,9335119983066211582004),(1925,138552760770684),(1926,105563384447004),(1928,6308945927),(1929,7379400247656378327068),(1931,139105000005852),(1932,314473646016451012196487979058),(1935,12148113561),(1936,8449581680390435315910),(1938,887268507200036900),(1940,11543978036),(1942,105565264224320),(1944,74356870898046587466571838),(1945,16980418780),(1949,105563384447028),(1952,3837386685926861209608),(1953,116558500888628),(1955,4706053881015717916517360525836434),(1959,64684172879880563653861441),(1964,3579091739247999885385),(1969,55617339782617703566205001),(1970,55617339782617703767531593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2479771 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2012413c0ab0b39 0x19946a78405088a 0x1a2c1f081430c5a 0x181c23c859d043e) (w 0xbbc14286c30996 0x1bec4c2811314ce 0x31b426283a50e6e 0x19962b78abb0dfa)) (q (w 0x101402880030451 0x145c3bb87ab088a 0x199417580890bda 0x50c23c862d0b3a) (w 0x87c14283e10c0e 0x1bec34582ef0996 0x299c08986c30dfa 0xe944c28abb0e6e))) (q (q (w 0x34442b784c518da 0x1467748a948007 0x44e07780f710c5 0x232a223c429088d) (w 0x231442d88bf16ea 0x25d40b688708ccb 0x199431789dd11fa 0x256237ec6330c5e)) (q (w 0x1c144ed82130fba 0xc7c42f421385aa 0x22e2109c2130636 0x84c39bc85b02da) (w 0x35c08984ae8427 0x36dc19786390dc6 0x1cdc089c70505aa 0xfc1a482130bae)))) (q (q (q (w 0xd3c39382e7098a 0x37cc44e42138006 0x19ac3cc44af800e 0x21ac3ad809b1caa) (w 0xd3c10984af02da 0x180c66b42138006 0x340c47e46038d82 0x340c4384639800e)) (q (w 0x18e631c875b02da 0x44c2d78b1b10bd 0x18bc31c873705aa 0xbb430181f30c5a) (w 0x15bc5378ef905d2 0xfc001834f0692 0x125439382e7098a 0x186c0f9403f8426))) (q (q (w 0x1b1c30184ca8227 0x44c17941f38ade 0x1b2c17484cc8227 0x1b0c3038cd68427) (w 0x84c26684d105e6 0xc2b7803f021a 0x335c345817a807f 0x87c01f84cd0d86)) (q (w 0xf84001821305e6 0xfe2b7810d09a2 0x50a174c64b0d25 0x50e10f82ed1a1e) (w 0x214230dc8270b41 0x3444754639842a 0xe6c0d68db481a3 0x1b8e42f875b0582))))) (q (q (q (q (w 0x125425a8bc30bd9 0x5b437145ed8c36 0xc1a4834f007e 0x12bc79d47378ade) (w 0xd3c01f86e30e6e 0xfe2b780030692 0x12be1e785d31131 0x84c268814119ad)) (q (w 0x13140458665021a 0x233c37a80030ade 0x146c39d4141807e 0x12c40a084ae8ba7) (w 0x2b3a0a0c5d707e6 0x186c60c44af942a 0x84c77c8f191a3e 0xd5c2b784950a52))) (q (q (w 0x199637a800306aa 0x29ec30d86630fcd 0x3a442d46e3902a 0x72c0a182f3021a) (w 0x1cde34582130d1a 0x44c176860709a1 0xc10981f30c5e 0x1cdc402473b8ade)) (q (w 0x21ec39d88bb06aa 0x1b8c298851f0a5a 0xd541ab856f19ae 0x50446586f50006) (w 0x233c1f98665118a 0x50645d8821007e 0x192c23b850708c9 0x376c53d859d02d2)))) (q (q (q (w 0x1bd42b78531139a 0x434782846482d3 0x167432581c908ee 0x15bc53d85a10c36) (w 0xc1aa8357069e 0xbcc11881428a0f 0x724232810d0d1a 0x22ec1aa8357069e)) (q (w 0x50e34582131042 0x50c0e184af10b5 0xd3c45c8349035a 0x141c296851f0ade) (w 0xc1ab835502d2 0x50445f86f519ae 0xfc46788bb1042 0x22e40ee84ae8287))) (q (q (w 0x7243c4885a8393 0x21ec1a783490286 0xc1ab835502d2 0x50445f86f519ae) (w 0xfc46788bb1042 0x50e18e845e8283 0x113c0a18ba510e9 0x225416a833102b2)) (q (w 0x373c37986c31202 0xfc1a4856f19ae 0x23720a1c003069e 0xd3c43f8003069e) (w 0x117e18d81c98006 0x12be5d3852910e9 0xb040ee814b197a 0xfc1a4856f159e)))))) (q (q (q (q (q (w 0x72400181430e56 0x38c087414388be 0x2254400888b021f 0xfc0e4845f0286) (w 0x38c2bc82e48287 0x5a46e7414b85aa 0x2b3c0d689cc82d3 0x15bc0a588f712ba)) (q (w 0xfc001834f0692 0xe940b4414b8286 0x5a62b78f11098a 0xd3c0b4831b1201) (w 0xfc001835506ae 0x14ac7ac41698286 0x5a40a1856f0296 0x10fc28b86cc8287))) (q (q (w 0x12d430d859d0c06 0x12542958d1f0bda 0x13141d2835506ae 0x15bc00182131e22) (w 0x17fc30381128297 0xd541ab8c1903e6 0x1bf2089c56f0426 0x18344808875063a)) (q (w 0x110c23c8a7b0116 0xbb4363847d0842 0x44c3ea84cb0ad6 0xe940a1803f069e) (w 0x6ec2ce814b098a 0x186c17587e30b42 0x15bc0a08f1106aa 0x25720b4c00306ae)))) (q (q (q (w 0x5a46e7887501de 0xfc2b785a10376 0x21d20b4c1410296 0x14c44ae80ef1c06) (w 0x50401f814b02d2 0x225407a895c8297 0x18fc08984d082d3 0xd020e4c56f021a)) (q (w 0x181c1f387cf0f6e 0x1f4416542eb85e6 0x1b34301864d07ce 0x14b428f82eb0992) (w 0x50c1a781130c36 0xe9437a814b0282 0x373c0018213098a 0x1aac43541138ade))) (q (q (w 0x39c077888a8287 0x43408987d48427 0xfc0b482130286 0x21d20a1c14b0282) (w 0x347c089889501ce 0x2e9c0a0814b007e 0x26b2089c56f0286 0x1eac66b86070ae2)) (q (w 0x133426880890d86 0x21d4086863f169a 0xc1aa83570ade 0xb9c1648c9b007e) (w 0x13419641438226 0x18fc0e4813708ce 0x52e2b784cd093a 0x2d320b4cef710ad))))) (q (q (q (q (w 0x5a4086814b03ea 0xfc61f8003135a 0x373c17382c91936 0x44c0a1833f0ade) (w 0x12bc7ac86648297 0x7260a1803f0ade 0x134410f83e10521 0x724435810d169a)) (q (w 0x50c6e7868b0296 0x11ba0a1c1130ade 0xfc61f85070a52 0x50c17382c91936) (w 0x44c19f856f1b9e 0x7261908ace8297 0x23dc445821383ba 0xd2419f814b0cca))) (q (q (w 0x50c0898003069e 0xa461a481c88297 0x2574618889503ba 0xc1a7814b1202) (w 0x24020a5c143007e 0xc1a7803f0522 0x8b412442eb8286 0x80415883210462)) (q (w 0xffc17687d4874b 0xc8449a893707c6 0x80415883a503e6 0x50c08987ed135a) (w 0xfc001834f1202 0xa440a141f385d6 0xc1a78f0d0006 0x44c0a181f3067e)))) (q (q (q (w 0x23f439d83f08523 0x20c415b886f04b6 0x1c9c2cb887f1bce 0xa446e7868b0692) (w 0x50c0f9856f067e 0xc1a78113007e 0x22145ba8890807f 0xfc404580d30e76)) (q (w 0xac43458349098a 0x373c43c87ed04b6 0xfc0ee856f0296 0xcfc00181430522) (w 0x3322001c11303e6 0x37cc43c403f8df6 0x95c2f940d3800e 0x21e41598b950692))) (q (q (w 0xc0698da703d6 0x10c4719887e81a7 0xc18e81eb06fe 0x1fa089c0d310f6) (w 0xc7c09880ef1952 0x21ec089887f10f2 0x98c44540d381a6 0x276c58f80e3019e)) (q (w 0xc16a88570636 0x222a089c0d310fe 0x215c08980170d42 0x10c471f411381a6) (w 0x95e434841e83e7 0x26841ab83550145 0x434089887b19e6 0xc40c80d310ae))))))) (q (q (q (q (q (q (w 0x384079843481a7 0x17cc24785ad0b2a 0x79416081f30f4a 0xc089c4ef0862) (w 0x169a131c727098a 0xac61e682918912 0x13ea159c48f0be5 0xbae2d685ab0912)) (q (w 0x1fa176c48b0139 0xe9600b84b1135e 0x2721f3c3731c55 0xd320ebc1e903ae) (w 0xd3627184a30dce 0x10864ae80ed1141 0xf8c1ff86c7099d 0x1fcc7b287fe88bf))) (q (q (w 0x17c6b980dd1026 0x11f61ae81c888f3 0x1746ba4147828e 0x12be37283948917) (w 0x16fc12384c980ba 0x12ba1c5c3190716 0x51c0a9805d0476 0xe2c11587ed0632)) (q (w 0x1fb417e83948477 0x8ec18c811d089e 0x16fa11dc38b0456 0x8ee11d85bb0f62) (w 0x232a17ec6c10c15 0x1b94181438b8c86 0x8ec18c823500ba 0x12be5208624846b)))) (q (q (q (w 0x1fca265c16d126d 0x24b411d802f01ba 0x133e017823a899b 0x1b9227dcb8f08a1) (w 0x7ac40f84310eb2 0xfec6b784350b2a 0x90418c84fb03d6 0x114402f8d730476)) (q (w 0x1334409872701ba 0x374228805f1ae6 0x20e43ff4241899e 0x90606e84cf0482) (w 0x25544af8f650ff1 0xb6c08c8b19146e 0x206a27dc4510632 0x133412084fb005e))) (q (q (w 0x12ba120c23b046e 0x191c12044af8632 0x13cc02c86ec8483 0x11440a4808b01ba) (w 0x204c10f845e80b3 0x414227824f0fe6 0x1fb418c84af1ade 0x3742288149147e)) (q (w 0x20e423c44cd80b2 0x13341fd84510632 0xd9c461405980b2 0x8ec017805888f3) (w 0x8ce1198bd480b3 0x4641ae83030476 0x1fb402c84cf1036 0x16618c8241147e))))) (q (q (q (q (w 0x8ec11587ed0465 0x191c3f9423386ba 0x19145bf87f28483 0x11e4227824f08a2) (w 0x46408282330632 0x133602c823b005e 0x13344048e0b0481 0x93c02c82011026)) (q (w 0x11441198479089e 0xc6401784af0232 0xa7a02cc23b028e 0x164a0a3c7ed071a) (w 0xbc2758369086a 0x12bc18186e109c2 0x1bbc5778b1900be 0x11e402c83170242))) (q (q (w 0x8ec22883190466 0x8d40a284c880b3 0x8ec02c823f0632 0x51602b8d9280b3) (w 0x1fa119c3710139 0x123c060423581d2 0x23e47508eea8477 0x6e417d423f80b2)) (q (w 0x90606c80e51dda 0x1c1417dc0070749 0x90444a888b112e 0x4840a48aaf0b8e) (w 0x2a4c03f42418632 0x59c19c828111a2 0x171c19d8240862f 0x27402e8149062e)))) (q (q (q (w 0x229c5578de906e2 0xc6437781210262 0x1fc557873e8483 0x90416985af01de) (w 0x90609083190262 0x12dc47e84f71201 0x13ac7988b3f1676 0x1f240a9805f11e2)) (q (w 0x52402e848511ee 0xd24481822f013a 0x2abc6f488f506e2 0x16418c82d9114e) (w 0x48612086ef0242 0x8fa0a4c3e10c19 0x39414041218242 0x8fe6f8887a82a7))) (q (q (w 0x90607680dd1059 0x2312169c62f1739 0x23142958121163a 0x20b218bc5c70482) (w 0xdc618c8a311572 0x1d721d2c3eb1a05 0x30ca23cc06309ea 0x20b423c80dd074a)) (q (w 0x22c2eb83170716 0xe9609084c50aca 0x46408e838b06e1 0x54a08ec5d7074a) (w 0x47402b83191526 0x54e3d6841e823b 0x13c21b8c2011e49 0x90403f88d1062e)))))) (q (q (q (q (q (w 0x10321d2c11d0262 0x1b6c3a187450afe 0x1ba418b8ead06f6 0x4c4120807f11a2) (w 0x2421bdc3a5023a 0xa46ec882d043e 0x1a5445f81210632 0x123c04580c107be)) (q (w 0x232c262861f1462 0x1fc46886e90242 0x23408e81310482 0xc5c1bd81e900ba) (w 0x47615b89348183 0x37e418bc46d14a1 0x138c4fa437b85b2 0x4b418343a5824e))) (q (q (w 0x1b8436984a70946 0x11b624685b0825b 0x11e6218876f0739 0x107620e84e50115) (w 0x1216064810d0941 0x2262246c05910b1 0x19bc34044a19972 0x38c07b87fa895f)) (q (w 0x277c0d385928993 0x22ca266c3530776 0x133e1bf812f0ea6 0x2164217872d1a09) (w 0x185c53986ef0ac2 0x1c141ae8b811156 0x59c2678b1d05b2 0xdfc09788b30a36)))) (q (q (q (w 0x554165442f9152 0xecc01288af07ee 0x2cd461b84bb0402 0x3044324889f103a) (w 0x15242ae84c1180a 0x22cc28d842f10f2 0x2264454837f025e 0x22647508084804b)) (q (w 0x133e2648898885f 0x10be21784f39152 0x22d227bc5571809 0x22741408131046a) (w 0x8e45d6423585be 0xdcc0bc83e70c32 0x243c11a86e9157e 0x22746f382810e0a))) (q (q (w 0xc6416c842f05be 0x5e62eb8121098a 0x24471d8513016d 0xc640e68043045e) (w 0x2dc10a87fa839b 0x24618c80911c76 0xc0a05bc319137d 0x1fea10acaad0466)) (q (w 0x2b8c05b82150232 0x22bc18c80910da2 0x5e4457864302f2 0x5e432188ae8123) (w 0x37456d87fa816f 0xce419d8c728233 0x17042e481191152 0x3d947b184c707fe))))) (q (q (q (q (w 0x48418c842f08be 0x87c0bc88af039a 0x24644e80b70122 0x228c6f38007168d) (w 0x5e4457842f0122 0x1fec1618ab88123 0x24445a893b1d5a 0xc640bc88af016e)) (q (w 0x2c4c77d409185b2 0x10bc44e8de7000e 0x8ba048c091010a 0x2c4a05bc21f173a) (w 0x1dbc2d64119800e 0x29420bcc7550b72 0xc540cf8acf02e2 0x5c619f88790122))) (q (q (w 0x13320cfc0f30ff5 0x9320e6c4a309ca 0x244404842158862 0x5c60b888b3000e) (w 0x5c4119c35d0121 0x31ec048417189e6 0xe64146876a846b 0x8e60488007072e)) (q (w 0xe5c1cc828b0ed5 0x1dac14984628503 0x22c45c082d90726 0x24416c8b810502) (w 0xa2e3ad88b28503 0xa3643c8091067e 0xa4e57588e71701 0xa0414682ad072d)))) (q (q (q (w 0xe5a146c0911132 0x341443c40bb8176 0x1fb43b5876f10b2 0xab604881050456) (w 0x113c07f80291879 0x33ea07fc39500b2 0x9407f42c38cb6 0xc1c15681710962)) (q (w 0x1b6c36783050122 0xb0c5558235051a 0x1b6c3678305060e 0x22ca07fc235051a) (w 0xa0443c833f0cea 0xcca11ac0911132 0xc1418382c301aa 0x31ec01282350d9e))) (q (q (w 0x12c404880ff05b6 0x113c1cf402582e2 0x2441ae802481ff 0x8d62188672804b) (w 0x10c407f42818122 0xa041b283670ede 0xbc3fd40ff8122 0x8cc01286ef05ea)) (q (w 0x22cc3828aea8503 0xa360b880910e92 0xa3444c80cd0af1 0x3fc0128201138e) (w 0x21e2146c1310502 0xc0c59a852b0472 0x1d244598233051a 0x94100817101fe)))))))) (q (q (q (q (q (q (q (w 0x9460f84a0804b 0xa04455849501fe 0x96048848d02e2 0x9207fc53318c1) (w 0x26b2012c091062a 0x197c012889b1736 0x3012048c661115e 0x16e4247848305fe)) (q (w 0x5c6373854f02f2 0x24444c80811731 0x24633088af0cbe 0x2bb2040c08109a9) (w 0x22644d687170402 0x22bc32f80430102 0xd02021c0251136 0x17845de89ad0376))) (q (q (w 0x5c56085290782 0x9444d84270f7a 0x20607f889f08aa 0x20410a83dd1145) (w 0x197c44f84551442 0x3fc0988085002e 0x16b42418c048103 0x10c443c81e51c32)) (q (w 0x15a4249851b0a6e 0x1cc425c84bb1582 0x5c20bcc131010a 0x28b425d88ab0a36) (w 0x2b0409880850eaa 0x2441d98179116a 0x24632486f70c96 0x20604880410101)))) (q (q (q (w 0x288419081eb16ed 0x246278833b113a 0x5c60f5831d0f39 0xb3c16882650971) (w 0xcf44c541798d96 0x24444c8171113a 0x24645a808110b2 0x87c11180fd0a45)) (q (w 0x1da44d880251136 0x1264455878d1146 0x11541dc83c10d96 0x2b0459d8b1d0596) (w 0x227c40e804101fe 0x22d404080251136 0xe7a048c0910a52 0xc04560843103d6))) (q (q (w 0x227442c83211442 0x3fc22a85d700fe 0x12c40408041113e 0x12644d841718122) (w 0x16cc0a58b3b043e 0x197c5108171042a 0xb2c0bc878d10b2 0x175c03f889d103a)) (q (w 0x10444f80ff08aa 0x12c404080251136 0xb4465d40418122 0x122427a80128123) (w 0x104330804281ff 0x275420686b68087 0x1d5411e82c1157a 0x2b3c1a487328297))))) (q (q (q (q (w 0x22d419f887903ba 0xcec44e83210296 0x190c0218f1f1132 0x1bdc04088590cbe) (w 0x10433088af0c96 0xd601a8de68083 0xe3a021c44f1709 0x77c43c40818dce)) (q (w 0x2e7c28d85370b56 0x153c040808509d6 0xc02040c4f10082 0x28b443c87e900a2) (w 0x2145cf851b0a6e 0x13c40208711113a 0x2df20a5c0811156 0x5c60a582c109e2))) (q (q (w 0x2c7428d853b05d5 0x9444d817110b2 0x20445584f10962 0x21642b48ba482e3) (w 0x5c43b781eb0b72 0x20445584950296 0x29ea040c0251136 0x52e0f288790a6e)) (q (w 0x2d7c2b482b30b59 0x146c1cd81718692 0x52c21882c114f6 0x52e04088b50082) (w 0x21400b805100fd 0x20445a814b113a 0x10454784b10e22 0x1bdc37c82ca8083)))) (q (q (q (w 0x2061a5829e80a3 0x7ca01ac0351131 0x153c1f6414b8692 0x3f4118874709f2) (w 0xd443c417989e2 0xd638882df067e 0x22d2119c4311139 0xd46f3887904c6)) (q (w 0x22cc012889b067e 0x8f60868d488473 0x98e19f8a3d1131 0x9961318f331165) (w 0x2274799833d1165 0x3843fd426584ca 0x996132887901e6 0xa3a140c0f51131))) (q (q (w 0x14471c428d8f52 0x5542cd88b504d2 0x26b409d80350406 0xb2467c889f103a) (w 0x146012889b020e 0x1e1a156c51108fd 0x144436685e51d6e 0xace37a8a7b0a5a)) (q (w 0xb2467c804f0c45 0x1c64331841e8587 0x1a346e742db902a 0xb6c296859908ca) (w 0x8a42e186cd093e 0x2241ad87ab0dea 0x26844b48283082a 0x41c080833b026a)))))) (q (q (q (q (q (w 0x40616480051cfe 0xace28f87170565 0x14417482231699 0xf1c161880d065a) (w 0x38e45af8dcf082a 0x198c509861b0b3a 0xacc40a87190d32 0x33e431a80030dea)) (q (w 0x226c02081010592 0x14640e889f004a 0x1da4235804d0801 0x39fc17783e9059e) (w 0xb2c14286910fa2 0x301c1aa856d0e66 0x18ea026c6350006 0xd2447141018346))) (q (q (w 0xa0445442c39342 0xbfe00b807e85d7 0xc0e1e1801b0275 0x4240c585730329) (w 0x14e40df8bd2860b 0x21641c18dbd060a 0x3d443c81bf103a 0x226c3a688b5069e)) (q (w 0xfac0038899004a 0x226407788a9165e 0xc1e4548b2f000e 0xc1c1bf8f290109) (w 0xc76003871e810b 0x1c444a18705010a 0x1c147138e0886cb 0x5c03f88b50e9a)))) (q (q (q (w 0xd9419c88790962 0x1c1438f8085060e 0xd9403f88b50e9a 0x21618384b1002e) (w 0x1ebc196815504b1 0x29340c783c7051e 0x26b20c7c2c9169a 0x966608832d183a)) (q (w 0xc1e25785411ca9 0x21e21b2c3cd075d 0x190c568438f867a 0x2141c788b28727) (w 0xe3c07a8a94871f 0x21445980411152 0x128c13f8b6a810b 0xebe21c8e08871f))) (q (q (w 0x1d7a0e6c27f0399 0x15fc17643e79442 0xbb63b785ab0b4e 0x1642200c2eb10f1) (w 0x9b20d1c5150346 0x6b409a426d8eb6 0x227421882b1081b 0x226c455810d010a)) (q (w 0x1c0427b442f804a 0x1d6c704871f0e4a 0x26a22ac085113a 0x21444e875b060e) (w 0x15043808c048137 0x1d6c08a87250e3e 0x265208ac085113a 0xb1c17882ef020e))))) (q (q (q (q (w 0x178c100801f05ca 0xc6c34f83491552 0x227c40e862f0b86 0x226c16f8085113a) (w 0x172c71a4307804a 0xc1c0e58a210912 0x26c45781150cbe 0xc1e042889d0eb6)) (q (w 0x197c1838e471145 0x22a404d88af022a 0x117e3818e08860f 0x1574602870100e9) (w 0x286a03ace550a92 0xc12180c5d70602 0x22ca0d9c1b306ae 0x101c35a43058082))) (q (q (w 0x101e274854f0e9e 0x262119c0850465 0xf3c4c08e5f15a2 0x98c43c40998946) (w 0x191c042889d0132 0x98e19f84ce8133 0x1e6a231c0411152 0x198c38682610cf6)) (q (w 0x146c2ac8a7b180a 0x227437a889f103a 0x226c02088a9010a 0x1dfc42a446b804a) (w 0x98638682610f36 0x11ac13083d11a35 0x2884393889f039a 0x226c14082c919f2)))) (q (q (q (w 0x216404c88af004a 0x22a4231887901d2 0x22743ad88b30082 0x11c204cc233010a) (w 0x26421c870f02ba 0x1d6c459846310f2 0x67a04cc085113a 0x33d43fd419f85ba)) (q (w 0x397c602870d039b 0x8ce0cf8e2b01e6 0x21e40cf80990712 0x22cc02088a908c6) (w 0x266042889d0eb6 0x227404c87551169 0x2c9c4594099810a 0x21e42678099067e))) (q (q (w 0x1c1423188b2833f 0xe3a0cfc879033e 0x226c14080990bfa 0x22d437a819f004a) (w 0x22cc1a483630be6 0x67c1198085113a 0x1c0c72f8c048467 0x67c11989f90e02)) (q (w 0x26403a419f8132 0x214470889c8467 0x2d1c45742618132 0x12ac57481a08503) (w 0x68638286e10952 0xb744778061145d 0xeec31e89ed0016 0xd4c0e587050342))))))) (q (q (q (q (q (q (w 0x21444e802504fe 0x8cc13082810bae 0x2dba0d0c099033e 0x158436a81350a12) (w 0x1c8472e82e50376 0x21444e831b060e 0x191c590438990f2 0x87c1128a21036e)) (q (w 0x21444f881d19fa 0x6de012889b07e6 0x101c29286111169 0x80c0db8c1f096e) (w 0x20741c488990592 0xefc042889d113e 0x179410085e30782 0x170c31780251136))) (q (q (w 0x98442c82810342 0x22a404c823310f2 0x68632f845f033e 0x146c08a81bb1779) (w 0x146c25d83c10e4a 0x21e414081a10e4a 0x67c45480990466 0x26a208ac26110b2)) (q (w 0x26408a84930db2 0x22a4182819f1152 0x60c0ab4099833e 0x107c0658795018a) (w 0x7041e240c58c12 0x4560dd852b0592 0x1d4437f836313f9 0x1044598085113a)))) (q (q (q (w 0x60e04c84e51152 0x154c10483550acd 0x124c3658569014e 0x16842d281050036) (w 0x4d409d8c1f1436 0x6ec0c188b50366 0xfcc44f88790a56 0x216427288a909d2)) (q (w 0x9444d809909da 0x2274020828a8037 0x22cc00d8075010a 0x26427288a90082) (w 0x1d470188788037 0xc1c00188b50ea2 0x226c78f84c910b2 0x22ac042889d004a))) (q (q (w 0x9ec60240998036 0x27dc3908e5d0a8a 0xc45a87510dfe 0x2274012889b04da) (w 0x60e00d88ab010a 0x21444e89b51169 0x22ac0c188a9188a 0x10340a5419f8036)) (q (w 0x21444e8e63021a 0x21620a5c0251136 0x2264244814b085a 0x21444e875b0132) (w 0x9444d819f0006 0x22a4622801b1156 0x26600d88ab0306 0x12243c0414b860a))))) (q (q (q (q (w 0x22a429f83cd0862 0x60e042889d0296 0x22a400d82391155 0x21620cfc0990296) (w 0x67c44c80ef085e 0x60c0a588a90036 0x22a411c88988307 0x26400d88ab0296)) (q (w 0x216470184008133 0x60c0a588a901de 0x6c45580251136 0x40a00dc09905be) (w 0x21444e84550eb6 0x21e413188b30e0a 0x26c2c688ae8133 0x22cc042889d0eb6))) (q (q (w 0x26e00d88a30082 0x26c1808c83139d 0x22cc3828085113a 0x22a443c801b0082) (w 0x10417540998132 0x73404c409b8132 0x15a429e41038e1a 0xd242f98b5f09c6)) (q (w 0xd40f988b50226 0x22740f2809b0862 0x10445484ef010a 0x22a2089c0991166) (w 0x52e459804104ca 0x22bc02880351169 0x10445480e910b2 0x26c04c801b1146)))) (q (q (q (w 0xe4a00dc8b30226 0x151c602810307ae 0x22a404c814b0ab2 0xd600d88b30082) (w 0xfc30281fd0b99 0xa1420a87870d9a 0x1bd45af87330ada 0x22d404f81070212)) (q (w 0x17cc5968a4d05e2 0x175c01a834906c6 0x26c16481130036 0x10445480e910b2) (w 0x9444d881d1166 0x6e04c8085113a 0x1c92012c75b00e9 0x9444e40359bda))) (q (q (w 0x6e00d8099010a 0x1eca012c141116d 0xa0c113404183a6 0x1d61438c2a80a3) (w 0x344a042c51d0969 0x1aac42d40998ada 0x138c4ef409b90d6 0x126c08584648207)) (q (w 0x4261f1847309a2 0x13c20180ab0271 0x44e3ad89108157 0xaba0a0c41100c9) (w 0x1f9a0a5c4890396 0x6a0c1c61b1c72 0xdd4197403d807a 0x6863358f06833f)))))) (q (q (q (q (q (w 0x216a0dbc2bb0035 0x1c2c56b41c1802e 0x7f6515801a839b 0x89e71c861b078d) (w 0xd62119c4a31281 0x22fa11cc41f0f86 0x4a130c8cb0c6a 0xf641ce426383ae)) (q (w 0xc2a132c32103d6 0x2bd2136cc910982 0x5ba136c26d0a9a 0x392c2488b79011e) (w 0x83c00d427b8d7a 0xa0e4e0801a8503 0xeb2145c01710e1 0x4a157c00d0022))) (q (q (w 0x6140ca42bb8a12 0x15cc1ab8cbf0316 0x15a461c86bc830b 0x3f421d83091462) (w 0x197c41b804a8317 0x6560978b7104ce 0x83e322820f1681 0x22da175c6431bf9)) (q (w 0x122413143018182 0xc164f1801a84c7 0x272183c6790035 0x3bc442d430994d2) (w 0xe266c687a306b3 0xe3e1df8b731655 0x134a1c9c54d1d91 0x15041c943bf87c6)))) (q (q (q (w 0x30041f5871e8727 0x38a41c9866b0a9a 0x72c2e5439387d6 0x1d9434f44018912) (w 0x210410086c88807 0x25c0f744078c8e 0xe2442f440d811e 0x100e1ec84028823)) (q (w 0x6a20fc01d1189 0x13bc03e442d8f9a 0x215c086888c80fb 0x2a5c2968af0885f) (w 0x10c39a4439912a 0x10e21885690b06 0x5d6388817516a1 0x6a090c12111a5))) (q (q (w 0x19142f8427384e6 0x6460c981908877 0x64e14282871499 0x346c06e8c030755) (w 0x96c00d42858946 0xa16273828484b7 0x6a22ac363072d 0x47c1614187830e)) (q (w 0x7c062411f820a 0x1b0c37d84b918be 0x4ec00c8bbc818b 0x2de2161c7490a52) (w 0xc6c201445f843e 0x45600181148807 0x118e1a487750be5 0x18aa235ca5d0035))))) (q (q (q (q (w 0x1df2238cd4307c2 0x2ee1ae8df90176 0x6a105c20b0035 0x86c00d42b7856e) (w 0x85e10b801a8437 0x6a106c20d0035 0x19f400d448d8d06 0x128633f801a892b)) (q (w 0x6a254c66d0035 0x9d400d427d84fa 0x12be343801a84eb 0x6a25ac6850035) (w 0x1dc00d407180e2 0x9e613c801a80ef 0x6a13bc2770035 0x19c400d407380e6))) (q (q (w 0x97e12f801a898f 0x6a154c2a90035 0x9bc00d42ab8556 0x97612e801a84df) (w 0x6a035c06b0035 0x29f400d406d80da 0x1336530801a8993 0x6a267ca930035)) (q (w 0x2f3400d41f183e2 0x12e025801a89e7 0x6a27bcbd70035 0x2fcc00d44f99c2a) (w 0x141e6e2801a89f7 0x6a289ce1d0035 0x252c00d45179a76 0x14ee3e9801a8a3b)))) (q (q (q (w 0x6a280c5010035 0x36cc00d453d9d16 0x154e313801a8a9b 0x6a2b2ca4b0035) (w 0x16dc00d42b5856a 0x15c64de801a8ad7 0x6a153c2a70035 0x17bc00d435186a2)) (q (w 0x15e6310801a8ae7 0x6a2b1c5630035 0x2f2c00d458d906e 0x15602a801a8b23) (w 0x6a133c2670035 0xc4400d419b8336 0x16566f9801a8623 0x6a2d5c8110035))) (q (q (w 0x3b4c00d45af8bce 0x149e293801a8b63 0x6a2dbc7570035 0x51400d411d823a) (w 0x6560ca801a828b 0x6a107c20f0035 0x62400d42eb85d6 0x115c22d84c28037)) (q (w 0xa2e14588fc8313 0x4400680a110c5 0x115e0e184668023 0x2172145c28b12b1) (w 0x16ee46988df002e 0x93a2dfc59309c1 0x5c49645c782de 0x5c4ae45c990ca))))))))) (q (q (q (q (q (q (q (q (w 0x2da435c45cb90ea 0x17cc0f68e328b9b 0xdfc164869a8bcf 0x138c29f80a88bdb) (w 0x17c632b82748bdf 0x11e22fec02901f1 0xb0432183151bd6 0x180e24a871e8bff)) (q (w 0x1fac0ba85ab12f9 0xc4e18984de8c0b 0x137e16083150089 0x1af4725809f0921) (w 0x184671c84be8c0f 0x12a425082210ae5 0x6dc0c381dd0b1a 0x9e401582748443))) (q (q (w 0xa144458b710cbe 0x1a6c37a8003111a 0x16e40f8843502ea 0x1454387850f02c6) (w 0x7ac19f81b706fe 0x1fb412d835f0666 0x51c30a86b8850b 0x13b4415805f0696)) (q (w 0x22345d184e102a2 0x114c710869b0006 0x12840ba81010d9e 0x35c548832f0a76) (w 0x59416e80d509f6 0x96c1af8333050a 0xdfc0f587ed03aa 0x72406ac33f036e)))) (q (q (q (w 0x139c2d986ea81af 0x22342b4888b0946 0x4140698b5f030e 0x29341788175043e) (w 0x1a6c2f6834906c6 0xcfc1bf80d508fa 0x2fc47a340d581ae 0x18bc2e185e30766)) (q (w 0xc2206bc0a90466 0x1d9c2fe8101854e 0x4020a3c16102c6 0x2fbc13787150b16) (w 0x8040a383330662 0x139444286351cb6 0xb9c0a1888d01ae 0x1c3c183889105be))) (q (q (w 0x222c25286b10d5e 0x12a4250830b030e 0x3542188a7b0a36 0xe6c3aa81750cbe) (w 0x1a6a06bc33f036e 0xdfc1ca80d7062a 0x141a06bc33f036e 0xc54080c3970d5e)) (q (w 0x2ebc0f88767013a 0xc2c38781b715d6 0x50e254833f0942 0x9a2080c1b70201) (w 0x159c09a820300ea 0x18b41188aa90b86 0x31c270842e828f 0x87c0b783b5169a))))) (q (q (q (q (w 0xe440a386bd00aa 0x7bc04f80bd0202 0x6dc0cb89ed0a2a 0xdfc34d865f1102) (w 0x22440a185ed19f2 0xb0c44584a5060e 0x35442b80d7035a 0x12a419f84a10616)) (q (w 0x138437a89e8818f 0x1a2c1da842f02ea 0x5bc35e8b4d0316 0x1540958391043e) (w 0x6dc04680bd0202 0xdfc0a1869b0e1e 0xb0c44584a50016 0x35442b80d7035a))) (q (q (w 0x12a419f84a10616 0x5d2080c0c714a2 0x14643ec851b14f6 0x1284185870f0cbe) (w 0x4ae52884a9067e 0x7bc04f81470201 0x2204063812b033a 0x33e41bf869b0cbe)) (q (w 0xc1c44881430bda 0x6b4161888b094a 0xc2c06a885701ae 0x1034254833f0942) (w 0xa9a063c0d701aa 0x834063876f0bfa 0x2c06b80d505be 0x1d9c38a83308017)))) (q (q (q (w 0x1284185870f0016 0x284a005c33f0952 0x108c1138001166a 0x31e1658bbb0d32) (w 0x202c0c782230d25 0x186c044832d097e 0x15b404c8287044e 0x31e34c80c7158a)) (q (w 0xfa434880750e65 0x166c0298af107fa 0x1dec3e782270386 0xb6c2118135026e) (w 0x1b3424e849f0192 0xb8c2ed85df0bc2 0x220434c80c7059a 0x198438987171032))) (q (q (w 0xab203ac33f0cc6 0x34c08381550eda 0x1c6454b869b0a5a 0x94403a8203062a) (w 0xdfc15a86471122 0x6dc37a88191102 0x222c09a82e10402 0x4ec00c80470586)) (q (w 0x35e19f80d510ae 0x7d41aa868f0511 0x109408b82a504aa 0x1e443da8773082a) (w 0x32606487870f06 0x4060fc85110ec5 0x40408387290d35 0xdfc44680c90d9a)))))) (q (q (q (q (q (w 0x32608288191102 0xc2b786111cc9 0x147c6bc41018dea 0x1a402781010192) (w 0x4ec00c80d7110a 0x20641bf82c3026a 0xcfc06a88570dea 0x109c401406985c2)) (q (w 0x1d6c2ca40c98cce 0x35c06a889481af 0x80400582748203 0x96c520887d135a) (w 0x4d408281b706be 0x61c0808857035a 0x1dba08bc0d7112a 0x40442b81170586))) (q (q (w 0x35c44a8187035a 0x404201887a8203 0x40418d887a822f 0x2bc0a084dc8257) (w 0x91c12480cd027e 0x9f428e81ab101e 0x124c32f86e704ea 0x2c7425b8b9f111a)) (q (w 0x40443d81b70416 0xb9c098812b0a52 0x35c44a8897022e 0x225c080887b00de) (w 0x4ac0f3889680df 0x203a037c06f10ae 0x37fc43d411781b6 0xb9209fc1010257)))) (q (q (q (w 0x9f401480fb05ae 0x82c0db887b0962 0x4fc32f810110f6 0x1bd45b882348053) (w 0xa406b889500de 0x80440b888480df 0x2aa458a835f06c2 0xb5458d889100de)) (q (w 0xc6c014810110f6 0x215a014c10110f6 0xa443f80170256 0x1be014887f0676) (w 0x21ea07dc2b70499 0x40600b84470b56 0xa443f806f112a 0x1be18d846a8053))) (q (q (w 0x92c057849504f9 0x87c17182010462 0xd242f98a4d057e 0x2a12095c2c90052) (w 0x6b409a8345020e 0x1954160839b1122 0x215c17182010eb6 0xb2438888811032)) (q (w 0x21fc037887b0256 0x272095c87f02da 0x5843b38a3100aa 0x1c24a80be80ab) (w 0x12c42eb82ff112e 0x111c43d87050052 0x224205fc12b002e 0x2fe01480bf0aa6))))) (q (q (q (q (w 0x21f4080845110fd 0x369a05fc029017e 0x17cc11a410181aa 0x4ae21886bd091e) (w 0xd2c399834908f1 0x8c409586f50d16 0x2fc44a82c10052 0xd2c12d83f08257)) (q (w 0x21ec0c383870ede 0xb04014812b0636 0x12a095c0bf112a 0x21ea0a0c2c3035a) (w 0xdfc095814100de 0x4ae05f88950582 0x4ae095813f10ad 0xbe407e87550399))) (q (q (w 0x4ae014812b112e 0x8c415b8145022d 0x5c42b831f0052 0x21ea014c12b10fe) (w 0x5c42b80290202 0x2fc44a812b10fe 0x18c25686ec8053 0x6dc10740bf8396)) (q (w 0x2d625180b4822f 0x38c07b80a11de1 0xa4445812b81de 0xc1c26a413f90fe) (w 0x21ec2d58da68287 0x1104754413f827e 0x9f20a3cce30896 0x27427d8a3100e2)))) (q (q (q (w 0xcc412d816302be 0x9d20a8c2dd065e 0x1d542e6415f8cbe 0x244c18285f50166) (w 0x6dc13e856b0c86 0x6dc140827504b6 0x8d20b0c307027e 0x225a0b1c4310bce)) (q (w 0x4fc1a4836316be 0xd34024805e82eb 0x61e160813e8093 0xc5423c8e5106f1) (w 0x4fc0c386e906d2 0x3c4c1e683c8830f 0x3f42698049111a 0x16e43a3876f0d16))) (q (q (w 0x58444880291116 0xbb2024c13f0eaa 0xf3424487850f02 0x3c4c0bc418b8eaa) (w 0x223421784d10316 0x1242b485510a9e 0x21f4014888b04ca 0xd8c09f82c1030e)) (q (w 0xc6c0874049827e 0x5e61b1813e821f 0x61e37381cd027d 0x62e09f870b0fb1) (w 0xf4038824504f9 0x1a2418584550942 0x61c0c5873d0b12 0x1b9c3aa8179178e))))))) (q (q (q (q (q (q (w 0xcc201ec13f0582 0x7343a386d50346 0x4fc3aa870b06c6 0x1dc20bcc049007a) (w 0x61e09f875506c6 0x6041ad81c30269 0x10bc5968407013a 0x89416085b310ae)) (q (w 0x1c9c1bf88190592 0x1a74024813f0eaa 0x182c10f84d31e26 0x1a2c01e888d0b86) (w 0x22440bc80fd0c5e 0xf60c3887b02c2 0xf443e86e90655 0x170c305821f027e))) (q (q (w 0x5e407e862f0d16 0x222a01ec1611122 0x12609f8029021e 0x1c046d0892b10c1) (w 0x22543ad80291116 0x19ac495410f827e 0x222c087871f0e42 0x4fc44a875b0052)) (q (w 0x10e4242803e821f 0xb6c080871710ae 0x22440148881158a 0x26842f6871102c2) (w 0x1ccc0c9828f082a 0x64440c86f50692 0xf444b810f02ea 0x17cc04f835d10fa)))) (q (q (q (w 0x7b43ac403f827e 0x223401f843109c6 0x5d443e856901a6 0xa4445835d0be6) (w 0xf444b810f027e 0x96c5b182748053 0x43c0f9876f0016 0x21ec014813f036e)) (q (w 0x35409f403f8092 0x34e024887b021e 0x119c28e8d2701f1 0x1a40e1859916be) (w 0x1d438c89ad0406 0x215c67c81b30016 0x2064164803f01a6 0x584448837f1102))) (q (q (w 0xf444b810f0dea 0x21ec014813f036e 0x8dc35c403f8092 0x2c405e800b04fa) (w 0x16f411581ef00f6 0x1642798acf06f6 0x21f43fc8451062a 0x12443d8029007e)) (q (w 0x4fc0db803d021e 0xa63b78e3e8017 0x794005403d8862 0xf342008290807f) (w 0x1a6277800a8093 0x13b403ac27f017d 0x2fe074800a817b 0x1f46d340d38a62))))) (q (q (q (q (w 0x3560ef800a80fb 0xd4c03a814f0831 0x18c32384d904fe 0x2c34005407589da) (w 0x11ec02640e781ce 0x3d607a800a81f3 0x43e518820d04e5 0x4fe27783fb1045)) (q (w 0x58645c8e711201 0xcec41e83630425 0x20b436d85711142 0x5d616e80e505aa) (w 0xc8408f83610b7d 0x1b8436a81dd0426 0xeb421a82d91106 0xb5416e80e5105a))) (q (q (w 0x20f40528d32823f 0x18140018813023e 0x10ac21b843502ea 0x39441682d91106) (w 0x12a08fc2d505ba 0x13e4052417984ce 0x10d40b388a104da 0x5e20c0c42b086e)) (q (w 0x206c0ef837f025e 0xb5441686e1027e 0x5d4302811f0302 0x60410882dd01ca) (w 0x20b408f81750c0a 0x47e16a82dd01ca 0x2df209fc3eb0b29 0x197c723417583d6)))) (q (q (q (w 0x6062be86f082f3 0x61e24782c50d75 0xa20c5c5cb1201 0x152c56e402984b6) (w 0x64618a878a831f 0x2a0c9c5470015 0x24da0d1c4ef067a 0x1bd466b41cd827e)) (q (w 0x77e2a4800a83ab 0x105a024c4310091 0x88408041e5883a 0x4a080c1310e22) (w 0x9a009c4e90afa 0x10c40ba40278862 0x65400541758582 0x29ec32f8186832b))) (q (q (w 0x16b4399851b0d16 0x7b431880430692 0x10e37a8431091e 0x6520c3c5d50e3d) (w 0x6561bf86f5067e 0x2eaa0f3c54f0c09 0x4142d1813908ea 0x18741a983bb0ad2)) (q (w 0x7e627284a30396 0xabc15186dd031d 0x12243208f2115a2 0x63e1b283cd079e) (w 0x1812107c2d90c51 0xcf44ae421189e2 0x231465e800b027e 0x8860038e548427)))))) (q (q (q (q (q (w 0x6e4046837d02a1 0x147422e807904b6 0x1254391827d04ea 0x231415b854d0416) (w 0x1c14393837f0672 0x32f4111c00b12ba 0x23140038e52846f 0x25743828223046e)) (q (w 0x107c2cb82128447 0xdfc11187110e4e 0x2a109c2230676 0x2572111c33d0ec2) (w 0x84c30282230036 0xadc11881448427 0x67e12d819e8447 0x9da11bc33f1189))) (q (q (w 0x3a9c42d42458356 0xcf419d800b04ab 0x952132c213002e 0x9f212ac213002e) (w 0x123422e83290d66 0x92a133c7051e2e 0x1e40b780af0716 0xa8413e80c10aa6)) (q (w 0x1c5430b83490706 0xaf414082670ac2 0x5c42d848d1e2e 0x6fc13288cf0e0a) (w 0x175c10982550016 0x18142048f4e815f 0x24c19886c5034a 0x17e42fd809d0dbe)))) (q (q (q (w 0x15a4016806b1c26 0x1acc2fa40938436 0xe0c1a483310dbe 0x142c049827d0542) (w 0x86c13385610a1e 0x123478b82bd015e 0x2c4f981bf0e0a 0x994467821304aa)) (q (w 0x9d401580788127 0x23c155827909ee 0x24c12d848d1e2e 0x95413288cf0e0a) (w 0x1ac106827c8057 0x9f2035c08d1462 0x1c6038846106e2 0x1814132801b119d))) (q (q (w 0x84c00b802b00fe 0x1c1417d86048057 0x21d419c80828127 0x9940158213002e) (w 0x20c00d80928107 0x209200dc2130056 0xae01c803b169a 0x172c07980e11141)) (q (w 0x3bb419c800b0676 0xe619c800b0676 0x1fc06e80f30f8d 0x296436286050b5e) (w 0x2c08f80390262 0x358c052403b8672 0x2740cf80938c0a 0xdfc01d815d02b2))))) (q (q (q (q (w 0x2c08f80390e0a 0x16bc03f403b8672 0xebc36281c70c0a 0x2c08f803b0b22) (w 0xee09880390672 0x130203fcd650071 0x2c01c807f0036 0x2c07482df0672)) (q (w 0x1c141bf80930672 0x76c0368039128e 0x1fe19c800b0076 0x97c1d78a3104f1) (w 0xec046806d00fe 0xee01c83390016 0x84c00b801b0725 0x1c2c24a89e500ff))) (q (q (w 0xb7c19c800b0076 0x5c08c40938072 0xce4005803b0712 0xe604986050072) (w 0xc7201dc5571ac1 0x1c38e4093875e 0x442578557015f 0x125405740938126)) (q (w 0x42049c0930a8a 0x136a057c4b5098e 0x30637781290b06 0x16c2074c5510c09) (w 0x5c1098131015e 0x106020800a815f 0x23da08cc13f1201 0xbfc109411f8426)))) (q (q (q (w 0x67e37782f48253 0xbaa0d2c27f0959 0x150448a41c7860e 0x95602c8dea8437) (w 0x66a132c2b706a1 0x190c0c6419b864e 0x8561608214831b 0x1cca05dc30f0175)) (q (w 0xd741bd42678dea 0x21624b808484d3 0x11a2131c4f504c5 0xa64013426d8746) (w 0x9de5f18da6804f 0x17fa142c533071d 0xd546de428780b2 0xa462e186008513))) (q (q (w 0x89a051cc2d0145 0x3c4408442278d32 0xa8637f86048213 0x1812151c4e513cd) (w 0x1ba430242a58e16 0xab637386048557 0x181215ec7070c09 0xbe430242c38e12)) (q (w 0xb363a68604858b 0x1812170c7550c09 0x3f430242eb86e6 0xbb634b860481fb) (w 0x181217ac69d0c09 0x163c30242f986c6 0xbfe2c4860485f7 0x1812182c36b0c09)))))))) (q (q (q (q (q (q (w 0xddc302430986da 0xc3e1ba86048617 0x181218ec3430c09 0x15fc302432787b2) (w 0xcae3a386048653 0x181219cc7430c09 0x1d0430243438e8a 0xd363a586048697)) (q (w 0x164a03dc72700f5 0x1c9c2cb43518e4e 0x56e0ad800a86a7 0x2a0b9c1730015) (w 0x5dc005415982b2 0x5760ae800a82ef 0x2a1adc55d0015 0x1dc005435f8ab2))) (q (q (w 0x37e06f800a80ef 0x2a070c0e10015 0x156c00540d981b2 0x7760ee800a86c7) (w 0x2a0edc1db0015 0x3c400541e183c2 0x3ce079800a81e3 0x2a072c0e50015)) (q (w 0x5f4005407380e6 0x1b6036800a82fb 0x2a0e8c1d10015 0x150c00541cf839e) (w 0x78e0f1800a86cb 0x2a0e9c1d30015 0x59c0b2400b82fe 0x1e60b3807882cb)))) (q (q (q (w 0x3f20b3c16703dd 0xce20bfc68b077e 0x12a452b41ef85ea 0xdae5188d4c86d3) (w 0xdb60f183650b59 0x302a1b8c1d30139 0x37c41e437383be 0x28c4364437581e2)) (q (w 0xa540d5830b013a 0xa5615283350662 0xdca1bbc07704f9 0x69c1a8435b86b6) (w 0x128c0c480a8834f 0xd46079883c8313 0x1b4005437381c2 0x79c15186ea86f3))) (q (q (w 0xdee25184e3055a 0x1cc4463834f0249 0x233c37a87c104ce 0x14fc2c08bee824b) (w 0x1a2c35c86b706a6 0xeac3b385c1024a 0xf5c2fa88bf00be 0x15ac18382b7056a)) (q (w 0x19a460684a506fe 0xa040a182810a7a 0x4942a28f32824b 0xa0429e8669181a) (w 0x50e0e587ee824b 0xe7a059c0b30921 0x1c7a1bec32103ba 0x155c2a28c810342))))) (q (q (q (q (w 0x69c30e41a1981e 0x139411941a7816a 0xaf415781108467 0x44616286d70586) (w 0x3b120b1c31b02c5 0x302a157c2c3057a 0xbd419543878022 0x16140d486ac871f)) (q (w 0x8c4162834b0672 0x122421889fe8723 0xc1404e43a38c8e 0xfc1cf43b58612) (w 0x171c02e83b48777 0x10b21dfc29d00f6 0xaec5db43c98ede 0x13240778429029a))) (q (q (w 0x1a94351845b027e 0x24020a6c1d70d4e 0x82c12441d794f6 0x1a8c0a6829b0577) (w 0xb4c07e414d8d52 0xb4e345890114f6 0xb4c1ecc33d0b95 0xe1c29f83650516)) (q (w 0xaec10f829b0792 0x197c28d813f029a 0x1aa432886a308b6 0x5c0eb414d860e) (w 0x2e7c0c542bb8822 0x4fc1c3853f003a 0x1a9422d865f0a36 0xc1c09442d38ca2)))) (q (q (q (w 0x53418f82d287d7 0xe8c0a6c14d0636 0x25d4723893685a7 0x161c1c7876e863f) (w 0x58c605438f8862 0x144c19f833d181a 0x1a429f845b0952 0x79c156834a87e3)) (q (w 0x18d41dc8cd28697 0xfee49b897512ba 0x16dc201c33f06c9 0x146c6698407883e) (w 0xee420344098cbe 0xfc41fd82110812 0x101e09f851b0cbe 0xaf616182bd0bd5))) (q (q (w 0x5342f58403117d 0x197c1fd845b0ca2 0xfc4203813f0a36 0x24bc622892c8813) (w 0x116c15e84090696 0xaf61f884070422 0x24cc07e81110721 0x84422d82bd0c5a)) (q (w 0xd2c58e8962857b 0xfc44ac82110a36 0xabe22d82bd055e 0x53476284031195) (w 0xfec15e82af0ca2 0x197c28d813f07e2 0x259a157c30708b6 0xc141c742bd963a)))))) (q (q (q (q (q (w 0xc2c19543058ede 0x1224108836b0652 0x440974329855e 0x30341e684f5123e) (w 0x116c09f8c9104e2 0x1a8c15784890422 0xca40a686a90ca2 0xdae58e88c68023)) (q (w 0x146c15e851b025e 0x107c19f895c871f 0x5841828013071e 0x14fc09f814d0912) (w 0xca4157801106ca 0xd9413183d90422 0xbd400885090a7e 0x4fc10882af0652))) (q (q (w 0x53600b82128023 0x4c15e42138712 0x29ec09f84890ede 0x98e008865f0a36) (w 0x41419b86d509b5 0x13a400981ad026a 0x98c14e8297057a 0x143c2868509027e)) (q (w 0x146c53d84890a16 0x98e1d180110cbe 0x21d409782d310b5 0x146c09f82bb04c6) (w 0x4429f82130cbe 0x4bc53d895c825f 0x4432f851b027e 0xc1c1fd412f8a7e)))) (q (q (q (w 0x4fc0978a7b04c7 0x14fc008865f0a36 0x146c09f8262825f 0x146c53d853f0cbe) (w 0x3fa131c0110cbe 0x4fc480826303d6 0x4429f83eb0a12 0x197c28d8a7b025e)) (q (w 0x10c40eb40ff8022 0x4fc29f83eb01fe 0x3fe008865f0a36 0x144c097c5d30021) (w 0x4ac09440ff81fe 0x1f5c0da81a683af 0xe446541b589ca 0x3b406e81b883d7))) (q (q (w 0x125421940ed8252 0x231c4f5851b0373 0x9b2131c039038a 0x329c2f18291087e) (w 0x148431785c30c92 0xd8c2d281a7014a 0xec0dc851b0a8a 0x12c41bf870504c6)) (q (w 0xe445d81c507e6 0x3b41c480391196 0x3b609f812903ae 0xd241a7820f116d) (w 0x6262718188834f 0xe0a107c3630865 0x301c2aa85c31ad6 0x29423b86490ac6))))) (q (q (q (w 0x15141fa85a10b4a 0x1c140dc803b0a36 0x6fc290813f06fe 0x4fc41088bb041e) (w 0x9844658495117e 0x75c09480ed0072 0x29601c88ce8077 0xe5201dc1d70076)) (q (w 0x41423c8d0503c2 0x6443be8de9057e 0x21d418a835d05b2 0xf92076c6ef00b2) (w 0x23a42e1860d0006 0x24dc40b87fd045a 0x293447441d7843e 0x7441ca834906ce))) (q (q (w 0x191c124821f03ae 0x75e0db8201126e 0x228416e815b11dd 0x23a2107c06d00e6) (w 0x37a2131c059135a 0xabe16c822b062e 0xafe07980e11141 0xb4e047809702ce)) (q (w 0x17c100823104a1 0xa8c27089ad00ca 0x344152800312ce 0x74416f8095094e) (w 0x16f44748199033a 0xb4c04e819714a2 0x199872a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2211045117289995720523604235010054),(1,69825498636343),(3,17249050677),(4,1153027619828457632),(5,990879889287643164),(6,128657491853445),(7,1153027619828400191),(8,130306959982688),(9,77379333097628834548940896),(11,5704785945),(13,116560312934465),(14,140751716917332),(16,110513872101478),(18,6715425560588702113844),(19,8412683682045311631456),(20,1153027620231012448),(21,12214247431),(26,9445872506194165932105),(27,57179973951495),(28,532533),(29,125352849408065),(30,106115624190048),(31,106113677393948),(32,95668316930076),(33,7932969226146306564192),(34,828762948562108441),(36,8117526769666704064608),(37,6493974558611322961973),(38,11602029736067659326807038243826720089420366741510),(40,1324092928687398946),(41,1188989885118226436),(42,1044955521751498907),(44,12953510041),(47,13423403111),(50,900803498022609028),(51,860235361274970137),(52,121510329843740),(53,15838879877),(54,9731940380),(55,1581237),(56,4787193422950786365116701177872485),(57,9463439388),(58,968384433689403494),(59,13758472220),(60,918813498284212253),(61,1076488965479981159),(62,9298131907780000088117),(63,1139527266038120513),(64,7010555477762724118630),(65,1135023666410299457),(66,53332421550148),(67,3837386676579804274711),(68,1823983139865886726),(69,14362927207),(72,549493036313665555),(73,9335178518312065179701),(74,810731505609375773),(76,69826371133531),(77,684593326338572312),(78,11678236816),(80,80273207730201),(81,29016581061174612428267542),(82,138550545711169),(84,68916889258322026468835528),(85,3837251568588969656337),(86,436899745752399889),(87,8449626719130453811225),(89,941364485729394785),(90,968391031363125350),(91,824250548412547173),(93,1153056757490573493),(94,968384431071985766),(95,14295441436),(96,7969961829223414095968),(98,172883881101899266605574381552244751540230),(99,95043827631324189314992213101654527203831805208739844),(100,4575283480919508877378),(101,382836206641291283),(104,16778772627),(105,959350841658843229),(106,88520954478620),(107,2072769),(108,10268860444),(111,12147908636),(112,14295392284),(114,10268745756),(115,6678410460957692829769),(116,122610244370528),(118,1135025316550860924),(120,12147793948),(121,14295277596),(122,14295670812),(124,11602029736067659326807039755094706603395811319814),(125,140753327693920),(126,16040050790),(127,15906611296),(128,869278849111334965),(129,9076798001594171441248),(132,17614360265098335764491118244803059728),(135,93469092708485),(136,9261337509270549151846),(137,16980123831),(138,2576106205723492392370349476618246),(139,125907571843225),(140,105561438552128),(142,110513267966105),(143,14228652116),(144,864775246866546742),(145,74356059178275094559613072),(146,70126147105799936307372084),(148,125358553686081),(149,14295670849),(150,64383085276263205536276632),(151,130306959974496),(153,9076870068534930358374),(158,12215132311),(159,2072672),(160,53197348185958008469495833),(161,9445804932963335544934),(162,1044936280432124037),(163,17614380552461513367910398302825758748),(164,896273507364388902),(165,968384433957421152),(166,14227611673),(167,74357018553099709329178777),(168,1126029661966729363),(169,1328620170230988866),(170,119989614136321549866778630),(172,10671579164),(173,10403078172),(174,14698111004),(175,96768433094765),(176,9298154425228381814848),(177,12953493600),(178,981871590588432413),(179,5940563244048148340765),(180,117108189134872),(182,16980123801),(183,100067236438119),(184,633891798155496993303129202784),(185,88521089064988),(186,12953264224),(187,10403029020),(188,130298906583113),(189,130855172620390),(190,14832214044),(191,1076429586952806473),(192,77379370009135229238321248),(193,172883715272948066174305816511253284372486),(194,572010485164466207),(195,1153060609606762596),(196,71637267518374519974199392),(197,1135023667216056444),(198,15772459189),(199,125908377215072),(200,968380035039117456),(201,121510733455388),(202,7121015238330549968949),(204,2810183847662954667155293350245894899976904757),(205,129755191214241),(207,968378385838825619),(208,1153060607123423284),(209,995412624026632257),(210,968384431072108646),(211,54407196477893657858924596),(213,100067035111527),(215,30238650376217),(216,563003285439774745),(217,572010482681241625),(218,64987622022584757836890209),(219,1581233),(220,2072796),(224,810731501515186228),(227,2023653),(228,106115624075417),(229,15638012006),(230,109959485063240),(231,88521357598748),(232,106113677910044),(233,88521357131804),(234,572025879535558743),(235,29780906017240723899956519055201512040224484794396),(236,106113677910112),(237,88520954880028),(238,106113677860892),(239,139103053766684),(240,106113677795356),(241,88520417607708),(242,70125556787483128968052839),(243,122609975935072),(244,88520954880096),(245,125356405981249),(246,106113677795424),(247,9445859000898815385726),(248,16778715311),(249,106115624075360),(252,64987622022541325113753625),(254,127558718357668),(255,3726467505962992566307),(260,2656538328690782707716),(261,1482917),(262,1351813),(263,9298285019168792084508),(264,17248010336),(265,116558434132033),(266,129755862540384),(267,12148056197),(268,9445732883618118344800),(269,139102919336032),(270,117110874611776),(272,16980344885),(273,101165338501222),(275,118479416344720868509450246),(276,1324114368627269666),(278,11745419366),(279,12282290278),(280,1908838),(281,7933059328928870760550),(282,106115624271968),(283,954862085438341149),(284,2150158270166174264548588851150878),(285,6493974569610130817120),(286,3800452665382795665433),(287,117110068379676),(288,117110069207092),(290,71333338764831306229579879),(294,1153051260469248096),(298,1044945077666242735),(299,37480611523162883175743516),(300,973048679308403792887886921734),(301,1433771),(302,15772016811),(303,1925291),(304,1026930678283706420),(305,9298028291998657978404),(306,17181745360),(307,69827377872958),(308,869295895434543256),(309,3984965149814424313933),(310,32039855012065095822385156),(311,15906201741),(312,633895425966095133300089233584),(313,96768433094796),(314,129754184630436),(315,1135012669481812021),(316,129754184630412),(317,5192886188118604533581723072258145),(318,129754184581260),(319,16577650790),(320,1876133),(321,127558718603445),(322,68726255427661),(323,8449509611800073003104),(324,69822679752751),(325,1026937276159164516),(326,1328587180855132166),(327,1783450743219552262),(328,486445941273698309),(329,1126006021997076641),(330,574464933466268656403460636775),(332,968391031362732128),(336,16980598910),(338,2056318),(339,11745394828),(340,12953460911),(341,16577388670),(342,16577650814),(343,855785096552505496),(344,9445723874768790487136),(345,95044101607122519550929257285716935364653846812999684),(346,15369674953),(347,177),(348,1126006021392851088),(349,76169410870062912071499861),(350,1135024762163789909),(351,138552760303644),(353,16846119038),(354,16576921702),(357,1783483732595408962),(358,17249050750),(361,76170185736915493952913505),(365,123315045836205289259089986),(368,17248559230),(372,1648378493828644910),(373,12819292286),(374,16040943742),(378,16040452222),(380,12953575550),(381,122609976205438),(382,554003234286264358),(383,122610245099646),(384,810732049928732724),(385,97926090784102505085403161),(387,1941733),(388,106115691176062),(389,12819095678),(391,12819226750),(392,12282404966),(393,8707921676259642097760),(398,131407411134566),(399,9298185943824139649109),(403,141300197212256),(405,1153052361390276734),(406,14499438098204019703812),(409,12752076954),(412,9445859000902036734078),(417,9445859000900962992254),(419,999917878961954963),(421,9445858996502446194784),(422,9224480053219892379774),(424,959372283544600604),(425,1157563655585259617),(428,117108189331480),(429,9335106465118758109212),(431,121510330736668),(433,139103053717532),(436,1153052362262839454),(437,963869282478497844),(438,77379443796107671557111836),(440,783714855512965148),(441,117110873784348),(442,105565263495196),(443,1062962223813787676),(444,990879889287684124),(445,968391027940376672),(446,1153027619291340828),(451,1053962173263904920),(452,83571407069208),(453,128105185050676),(457,139098422247448),(464,9798975555),(465,130855374168160),(466,74356870965626973914816608),(469,13221642372),(470,13355860100),(471,16980484331),(472,15234908292),(474,106115691053182),(477,9445602261634254635036),(478,3837377684774920298501),(479,39715433032384132140578291549404864615),(481,11953868503918762827780),(482,2028481146727829771642927361236998),(483,1765436344710070278),(484,106115221536864),(486,119311307448416),(488,1053962173867958469),(489,905324142563459230),(493,125357748953229),(494,68726255427657),(495,125358554259597),(498,179226167279687),(499,1153052362329890880),(500,179227241136199),(502,14362935495),(503,1805968741356404742),(507,55531847458893),(508,117110941868213),(511,463924643527991334),(512,905329638778912864),(517,74357129229057803381031049),(520,105563317854232),(522,1841997538375368710),(527,140751716122676),(528,1134991228535799892),(529,1769972933713297474),(530,1806001730732261442),(532,12147957788),(533,13758513284),(534,106115221422176),(536,17248559200),(541,125908377215129),(551,12953460894),(552,12953509990),(555,970583377773463007312172228614),(556,4612172464368527310884),(559,1044950024864276519),(561,477902585172369931653653667844),(562,262470491963644309505084358662),(563,14462819345579271913478),(566,110511657197708),(567,116558500888604),(568,70122383470058209267867673),(569,463922444504809545),(575,544517586435401577992574348369483201396754),(576,8707854107422362206348),(577,14027432032),(578,119989208389033215431745559),(580,14027399264),(581,6789194542829754523687),(583,14026940512),(584,941364485729419361),(586,2072813),(592,1941709),(596,1941739),(599,16980484301),(606,8707894648615906992292),(613,900826038614851656),(614,127556302315656),(615,15369437320),(617,60480052568134),(623,106115153838105),(625,119311441764448),(628,119311441666144),(629,119311441272928),(633,15772139703),(634,119310501748832),(636,16980345025),(638,977398780306587745),(639,977397680794959969),(640,1876070),(642,495231632795855984555747049604),(648,30529029805961730265759748),(649,15906586748),(651,127555161342085),(654,15839133829),(656,572010485097168925),(657,1071974922304405606),(659,140753327751369),(668,220701672521990150),(670,1044961021927202980),(677,121510330736736),(678,1499317),(682,2576128490155725788161253572739078),(687,9298154428528259072097),(689,1925222),(690,13490364569),(691,255035597656455968619560566788),(693,1876164),(700,140753462198374),(701,12913288357382577635358),(702,122610245099616),(714,2097405),(723,9445723876418527690848),(724,9445732885817342951520),(725,2072629),(726,9445732885816805687392),(729,110513871962265),(730,8191345279406278180960),(731,130306759360596),(733,954868686333870134),(734,101167351996575),(739,70124486759219518130684007),(740,954873082366459969),(743,968384433957838950),(755,1153027620298227808),(759,68916852360329179306721376),(760,1076490069085651108),(761,12953575568),(769,17181942010),(771,77380034150460429452451857),(772,262470491963644302907209203716),(775,32039854998554296940249104),(777,633895425929192633554361434208),(781,53332622934033),(782,999917329072070758),(788,855784546460942438),(789,574464024742419781414476505113),(795,824255499100815462),(796,125909249630341),(807,38387896264766051968630826),(809,138002938036308),(812,124258102992998),(820,129208187396260),(827,91813382119446),(844,572024229395660831),(845,100059853537308),(847,1153027620231094368),(868,8560194570494498078865),(882,106115691372688),(885,8191327264458147430550),(906,14698307716),(909,1825629815405912092242252031639556),(940,9445732883614561083488),(948,14647012050793696116740),(950,14794586003383372529668),(952,140750441922741),(954,359033743667864827568477904900),(958,1107991623554752662),(959,472936922368302842318548049924),(963,15052948535398095282194),(967,97318457319579),(971,9445602261634725052560),(975,3252517),(976,3285285),(979,499958389288804420),(980,3252519),(984,106114751668377),(987,3219773),(991,3350845),(992,495452590436966473),(994,7859128210504095899672),(997,3252549),(1000,3252551),(1005,247617327444445470081857822726),(1007,1031448573777617060),(1008,855780697969082470),(1010,138550612819996),(1011,172881056634402425068398018199786461724678),(1014,106114550341785),(1016,116560379936796),(1017,109960961753160),(1020,12953509984),(1022,905324692453490846),(1027,869299194036617312),(1028,125354124542052),(1034,68726658211932),(1035,905324691849511070),(1037,116558031519828),(1045,140750441873561),(1046,98965845475380),(1050,12064467880474358890500),(1054,105562915242048),(1057,9445872506193091928100),(1058,436899746758729745),(1060,140750441808025),(1073,83572682686488),(1081,7010587004609114587238),(1097,3837359656632313913361),(1104,138548264075388),(1124,4501446958981254103063),(1131,7121271966053795242117),(1143,1126006021661343888),(1156,1153060607593283648),(1166,128105319874727),(1167,1053962173800874068),(1178,905324691983728793),(1185,15906676860),(1191,1107991623554752535),(1193,1139541012483997768),(1200,1044936277747040293),(1204,436889297707253777),(1208,1004359347591520278),(1217,144295842370688724872495736458395047297030),(1230,8560230599291517042833),(1232,34088551882774),(1233,9445602261634255102097),(1238,3691421732),(1241,9445795941157780619409),(1252,572024230066839646),(1254,563003286043754525),(1257,75318694191126),(1259,68725315903517),(1261,12349513892),(1264,2576128491667288936085706539925510),(1268,122604070322286),(1269,572010485164728352),(1270,100065961246871),(1274,9076770979996407218326),(1287,56631627382820),(1293,53332018757661),(1296,1450048),(1302,5839167556),(1309,109961431023668),(1318,34088551882790),(1320,16577446042),(1322,8560320698775009566884),(1323,1153052362329948318),(1330,8560149538896942063752),(1333,855785096552333462),(1341,69827377856604),(1350,140754468774052),(1351,68726725288021),(1355,68726725288027),(1356,490945691066671136),(1358,9335110974766774091947),(1361,1736771),(1364,59380540940324),(1370,140754468831325),(1378,69825498669118),(1382,436895895246839833),(1383,106115624272032),(1392,168796006615221842187011064880922290601988),(1395,14832353435),(1405,752158319288533062),(1408,1031445275377049801),(1410,13221199957),(1411,55531511914569),(1412,55531176370249),(1413,468429892288585764),(1414,454916894383218717),(1416,436901396898586646),(1419,50583374045252),(1422,6174728277),(1426,869299193969508512),(1427,140754468946133),(1430,391847256133091353),(1433,1044931881579372553),(1434,50583239565348),(1437,68725986992210),(1439,55531042127945),(1440,8560194579841018003609),(1442,138550545227805),(1443,140754468774089),(1445,1112510068736827588),(1449,8560081975006120378393),(1455,69827377741886),(1457,11073413173),(1461,4990007617582793217391283436707893),(1464,563017030879158357),(1465,67626139820100),(1469,15772459172),(1477,131406605836410),(1487,68726725247061),(1492,99514191454232),(1497,9224480051020600803506),(1498,574473094970082794893888233608),(1501,14647012061241271173124),(1524,619044377030187124733630783666),(1533,1062977069368344687),(1534,122602056810528),(1539,2576128492272046993798200480104454),(1540,217711624323100),(1541,1053962173263904832),(1542,1053962173263806516),(1544,6174711827),(1549,2576128492272047016320048250077190),(1558,204807),(1559,116561655931021),(1563,6510305365),(1565,954862087452164228),(1567,138546988474418),(1569,69827175915551),(1574,83571272851480),(1577,141304223744064),(1580,12913153249393488076830),(1589,2147688455),(1594,35738288857105),(1597,106115154485412),(1601,16980484196),(1604,1139541012483932224),(1605,1139548708125802560),(1607,122604070322238),(1608,1135035763589218428),(1614,6174711875),(1615,99517815881782),(1619,4575283480919508918338),(1623,207996898847158477818741964804),(1627,486447590608248900),(1633,5704810515),(1644,572024229194113079),(1654,609131789255712046175146475545),(1656,38387305919409498479984711),(1660,55528894382085),(1666,53328260309014),(1667,307029079380134328772889460740),(1668,140754468831467),(1669,140754468692181),(1674,4058752127208035762198),(1680,138548666179608),(1681,74356907868128918665347224),(1686,563003286043729945),(1692,4612172464368527310916),(1694,1031449121452834983),(1695,91813382119477),(1697,391851654649405465),(1706,9076798001594171465926),(1710,1044941228570099876),(1720,1022438076189417623),(1725,486445941139349572),(1730,16845996156),(1733,138551350435869),(1736,40134322102277),(1746,1153027619828457648),(1756,1026920229701976092),(1760,1031434827935907973),(1761,572024229798092847),(1764,563003285104205849),(1766,125356473090076),(1767,69827377872990),(1777,8560158546095391252613),(1789,8560194579841554874513),(1793,436896996301971481),(1796,16980484314),(1803,1153060608667246805),(1807,74356907868130567932788888),(1809,44532368613393),(1815,106115086336028),(1817,140750441873568),(1820,69827176415279),(1823,140750441922720),(1827,59380406591561),(1829,1153052362061488304),(1834,17181941980),(1837,486445941139087396),(1840,76168968148188647481917488),(1841,391847256133115929),(1844,8191327264458348740791),(1845,9335106465120168443968),(1849,9224335911640584355991),(1855,30239120105491),(1873,55531042054180),(1888,8781713156152967176329),(1890,1053967671761666148),(1893,57181517660167),(1901,105565129834560),(1911,314473646127153998485709750338),(1925,138552760770684),(1931,139105000005852),(1942,105565264224320),(1949,105563384447028),(1952,3837386685926861209608),(1953,116558500888628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2479771 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94412381ab0461 0xccc0cc802f0046 0xb4c04e85bd032e 0xb9c48e4197872a) (w 0x130c3fe84fc8333 0x1df453586ef15ce 0x4140cc88e9025a 0xb4c43a81ad026a)) (q (w 0xc40178de311ae 0x2d8c13e402f811a 0x29ac6c288e90942 0x25406780d1019a) (w 0x65c05881e1005e 0x1082017c39505be 0x2574403802f01ba 0x257478588cf0582))) (q (q (w 0x2364a78d04805f 0x25602c831510ea 0xce2067c25b065d 0x231a068c0fd05c2) (w 0x395206ec8f90072 0xebc32e412d859a 0x342b3831d04be 0x146c2ab8545015a)) (q (w 0x1b6c36f837b025a 0x22ec1bf8017023e 0x2cb446382f1020a 0xb744168015058e) (w 0x1514057400d8072 0x3c5c1bf8017023e 0x1b6c36f800d0076 0x1c4401c82dd105a)))) (q (q (q (w 0x5616e882c801b 0xdfc00b80f3023d 0x2be01c8015168a 0x2c9c166834f0019) (w 0xdfc00b811f0db6 0xe416c88b7015e 0xb5c450400d85aa 0xed408880d0815f)) (q (w 0xba2068c2c501fa 0x1f9c40583f300be 0x1cc471c861b0112 0x128c4fa84db0ad2) (w 0x1a640c140898d32 0x198c13582da8223 0x15dc2ba89e1082a 0x138c5a58102825b))) (q (q (w 0x5c401f81f28207 0xa1c45b4171807e 0x99c08688cb0692 0x18cc1f18d1509a6) (w 0x60e45f813f119e 0x16520acc1590661 0x3d41454197859a 0xec0cb41998852)) (q (w 0xc3c067424792ea 0xc2c0ac40cf854a 0xcf41234159854a 0xf4a0ccc37f0332) (w 0x1b3c14940c18182 0xd746d280bb0732 0x6642f388fc8177 0x38c07b8808848f))))) (q (q (q (q (w 0x23f4123869e84d7 0x78404e42478332 0x25641e28db8850f 0x276c10b880901c6) (w 0x91c48c88470006 0x7842278796842f 0x2392004c00903a2 0x66447e82170176)) (q (w 0xb5415283308177 0xe5c1cc82a90f1e 0x2ec17c819911fa 0xbca05dc19911fa) (w 0x8640544217821a 0x2ea054c4e303ce 0x2ee0cc88fd0862 0x256210cc43111f9))) (q (q (w 0x211c1358dcd0fb6 0x31ea05dc0bb1232 0x66447e82478416 0x4d205dc0bb11ca) (w 0x33a135c0a31886 0x15b4088428b85aa 0x1aea149c6f50a3e 0x2ea151c5ad025e)) (q (w 0x2ee0cc88fd0636 0x21c407580db1011 0xb041dd40bb8176 0xaa622789a28333) (w 0x9f2163c7030e3d 0x13e40db820108ba 0x3b1405d88cb1086 0x155c39242d3858e)))) (q (q (q (w 0xb4c4ac82c71d8a 0xcca163cc831a12 0xde400585f304de 0x12bc1bb426f82ba) (w 0xb1e3ad82c685a7 0xec1508d0b030d 0x2ec09f801b0e22 0x232c00382c711fa)) (q (w 0xe1402541878176 0x25d405d88cb1c7e 0xb1e47e8e33030e 0x56c16bc0f31011) (w 0x17cc71f42df86f2 0x256403482df05d3 0xb7e47e803f058e 0xb7c0f5c0bb03d5))) (q (q (w 0x6dc59242198432 0x8660f5821885bf 0x2e7c12d820102bd 0x744227809d166a) (w 0x2ec46582c703c2 0x25d447e89590a52 0x23f41708219030e 0x2ec0ca88ca858f)) (q (w 0x2564163818712ea 0xb5a10cc8fd0432 0x13ca10cc21901c2 0x7ac10c42c785d6) (w 0x232c0c38975067e 0x4bc2d440bb8176 0x7ae32f8214830f 0x72c0a18e4b01a1)))))) (q (q (q (q (q (w 0xc3c0f740d185c2 0xc2c04e4143854a 0x56404e41ef853a 0x56c41642198516) (w 0x295c2508c0a8517 0x27407482f506d2 0xf340e981e30b52 0x1a410882b10912)) (q (w 0xde4079828a83a7 0x33c0ac809d03c6 0xb5e1c988748517 0x16a2179c4a108c1) (w 0x46008851301d2 0x3a41b683710b59 0x12a425082f51816 0x191c24480fb0d7a))) (q (q (w 0x1c440b083dd11e2 0x8620b0ca21023e 0xdd40b0421985aa 0x3f42bc41618176) (w 0x586108816085ab 0x23e2182c537160d 0x3a458e85a909d2 0x4bc25484a11816)) (q (w 0xc14478848901f6 0x47c0b085370176 0x4be05f80fb8422 0x1be430480c306a1) (w 0x20541018205076e 0x20a422c8d390e32 0x56c1a8416191da 0xa9417582d90662)))) (q (q (q (w 0x2a610880a8862f 0x87c195897102f5 0x2cb410b810d0692 0xc5c469431d8592) (w 0x23e41f6817f063a 0x8440e988f10152 0x22e405d812f10be 0x22e419f80fb00d2)) (q (w 0x3dc071883c8153 0x2a605480fb025f 0x462074c0e90685 0x7bc1a140a98152) (w 0x79c15682a50696 0x74e07a88b881f7 0x354036805d0475 0x33c04e41ef856e))) (q (q (w 0x39400a415982b2 0x10a40f7803902b2 0x441264015867a 0x4615b84f50912) (w 0x259c0088b09126d 0x1722008c11f002a 0x1b4236827d02f2 0x82c15b821903c6)) (q (w 0xcf400b803910b6 0x5608f801705ae 0x932008c2110022 0x1d62072c489030e) (w 0x13ac0f380fb03d2 0x2ec05480110422 0x4605480bb002a 0x4200ac06b1059))))) (q (q (q (q (w 0xcf405f8011827e 0x29605480a50152 0x29605280ef0021 0x216a07dc0390151) (w 0x21d400880fb0f8a 0xa2a052c0a9014a 0x3401c806901ea 0x29400880a9067a)) (q (w 0x3ee09588ce814b 0x2a405280110072 0xfc1cd4011827e 0xccc16e8164814b) (w 0xc9c1528029065e 0x237c731841e8153 0x61e17c801082cb 0x76436a80e90151))) (q (q (w 0xc9c0148e3f065e 0x5fc46340a9854a 0x5fe0db80a481d3 0x2a416083270149) (w 0xde2008c011030e 0x76c0ac40a59876 0x61e0ae83308153 0x28607080f30141)) (q (w 0x3822079c2ad0671 0x76638f872103be 0x216a0c3c2eb030d 0x342c64440938126) (w 0x2ff41a641df8e3e 0xa94054830f0daa 0x2740d689010a52 0x27417a81cf03b6)))) (q (q (q (w 0x22e402581db039e 0x22e419f89011442 0x2c1c47840a99202 0x2a40edc565039f) (w 0x23e2054c9010a52 0x2fc08f407580ea 0x22e419f885f0152 0x2a408f80ef1202)) (q (w 0xdd445c40a990be 0x78e08f8a210282 0x47c0f181bb0361 0x117c04e41b18022) (w 0xd24185830f05de 0x11d42ce8569069a 0xb1411880fd0d72 0x6ac28241e3854a))) (q (q (w 0x9f413a806d00e6 0x5643bf833080e7 0x83441e82dd02b6 0xb2467c81e300e6) (w 0x22e447688d30646 0x10aa0f3c2a50262 0x564605815b00d6 0xb1c16c81870662)) (q (w 0x58432f81e705d6 0xfcc45c833f054a 0x1b405c82f280d7 0xbfc1d9809d1816) (w 0x14441a685e305f6 0x85c73f834911f2 0x92410f822d149a 0xb14164882904a2))))))) (q (q (q (q (q (q (w 0xa942b180fd0462 0xbfc11e88f88173 0x12940ae85190ad2 0x1cc25084a9070e) (w 0xa9472d82010172 0xb2467c83f3067e 0x146c191813111a6 0x1ac38b851f0a5a)) (q (w 0x1c2039c8b90262 0x56460584a1090e 0x1cc16382d9030e 0xa94035851b0e2e) (w 0x562035c8b9067e 0x186030805b1db6 0xbdc1638187070d 0x9b41258323087a))) (q (q (w 0x116400f820112c2 0xa945108a971a72 0x205447880610c8e 0x20f416e80ce80e3) (w 0x93c0f1820d02de 0x234c19182c904a2 0xd7c24040739172 0x56460583d100da)) (q (w 0x1cc16382d9030e 0x288425880710cbe 0x23c40308647054a 0xc8c4b08e5a80e3) (w 0x1202039c1311172 0x302c1e8806d0942 0xb1c16c818702b2 0x1c5c03940b9854a)))) (q (q (q (w 0x184038851b0172 0x288403588f10c8e 0x1ae45c833f0262 0x2e4191821d04a1) (w 0x64c1c3406180c2 0x158c478806106be 0x1ac316862f0c6a 0x4c448088b9067e)) (q (w 0x6c40978a210152 0x4405d89010152 0x1ae547811e80c3 0x2fa038cba90105) (w 0xe404d4073867a 0x1c4258833d00e6 0x26e2b18c0c80e3 0x1c603080710021))) (q (q (w 0x10a42b28b0d126d 0x4405d811f0106 0x20e038887500c2 0x21d401c80ef119d) (w 0x1c603080710106 0x5c08f833d0141 0x47c07d806100e2 0x1840388039002e)) (q (w 0xf041028a0e802f 0x1c6629859480c3 0x23c200bc197002d 0xe445b407580ea) (w 0x2a653285c68107 0x14c2bd80a70b3d 0xed2029c7790fea 0xe62053c3090552))))) (q (q (q (q (w 0x29e05383970f62 0xe6c1a1819d050d 0xb8415282f90286 0xe7c0f083b48173) (w 0xb0406840cf872e 0x24da07dc0fd01a3 0xa1a068c0fd01a2 0x2d446340fd83a2)) (q (w 0x259a0a1c105021a 0x2d6082810d016a 0x5c150875b03b1 0x5860db837c82b7) (w 0x38fc12e81d10139 0x1b403b83b51922 0x61e289827d04ea 0x6c61a487750769))) (q (q (w 0x43417a80f312cd 0x7440f08135013a 0xb0c0d88e3f035a 0xb8c1008205030e) (w 0x23a416488751242 0x5e416a40f3919e 0x33c18a80f301a2 0x3022068c95d036e)) (q (w 0x58406840f39776 0x5c05d815b05c2 0xa843ad860281a3 0x80449a415b802e) (w 0x286c1dc8b35126e 0x233c0db83210a56 0x6bc61b805282f3 0xee410182590276)))) (q (q (q (w 0x2c740dd8a1b05c6 0x213c29582c919f2 0xaac04a40539242 0x2ec029818791d2) (w 0x5e443a8011002e 0x3440ad88cf12ba 0x14e00b80110176 0x5c3ad82a1164d)) (q (w 0x3e0078e6281a3 0x56e02980d1057d 0x29e43a8321014d 0x29a0bcc1cb1681) (w 0x5c02980d105c2 0x61e4d68186814f 0x59c28980b104f9 0xab41a1819d05fe))) (q (q (w 0xc544748e0312ce 0x4c40db83970736 0x80415282f905c2 0x5c00880a7030e) (w 0x14c068815b119e 0xb8417c877080a7 0x14e02980a7802e 0x38fc36a81e102b1)) (q (w 0x6dc17c82e10172 0xcfc42d40b1802e 0x2c400b83210173 0xb8441540d180a6) (w 0x2c406880b9002e 0x6dc06740d180a6 0x5cc19940cf85c2 0x14c19f80b082b3)))))) (q (q (q (q (q (w 0x5bc02a8a5082b7 0x15a418a8c0d0686 0xe5c25084a905ea 0xbe429386bd1a5a) (w 0x3ec2d28475054a 0x14c298815b0c8e 0x4406880b10376 0x15600b82e1036e)) (q (w 0xd0c19582ad01d1 0x34b42b482a505f2 0x34405d8055117e 0x14c00880b102b6) (w 0x46053801705c2 0x2b3a00bc3550411 0xc541ae82af01fa 0x5e401985ce80a7))) (q (q (w 0x2ec3178261017a 0x13408389688067 0x4405d8eef0c12 0x8a44b4828c80ab) (w 0x32a053ce7f020e 0x1094304879302ae 0x3460dd8acc8163 0x3a600e875b12b9)) (q (w 0x662051c3550145 0xac207dc4310636 0x3f6218803f00d2 0x1a2c3978d3f0a45) (w 0x56e2338b5e82af 0xc62e780310179 0xcb43d482291cfd 0x1ea0b9c3c7051e)))) (q (q (q (w 0x96c1994179852e 0x6a41ca4187813a 0x66640b840b033a 0xf8410f8bb50495) (w 0xf9c34584d30c16 0x1c031864709da 0x240447888f9092a 0x18bc2e180110252)) (q (w 0x1c131419d8176 0x191c0548961072e 0xb9c51084cb00c6 0x4a4510819d0642) (w 0x24da0cec0110006 0x35c1118967017a 0x4a40ce80750642 0x17c203ac0110006))) (q (q (w 0x2f6392835b0402 0x5520cec5ab10e9 0x3143dc85c50122 0x30dc10183450162) (w 0x4540d989ad07ee 0x4a403a8aa3033a 0x4467c82e70056 0xd203ac2c90176)) (q (w 0x391c05d4035800e 0x80c5518d068123 0xee45868ea31986 0xb240158cf900ea) (w 0x4409480bb05ce 0x87c17e873080eb 0x18dc127868b0c5e 0x191c18c856f07ce))))) (q (q (q (q (w 0x48424a800700c6 0x2ec48088f111a6 0x35c47440b18022 0x210a058c0b100b2) (w 0x1c06883e7017a 0x24044788411092a 0x95a05eca210022 0x20d2062c0110df6)) (q (w 0x1b3410181d70932 0x1c06280f305c6 0x18400485c30c5e 0x30b455183f7186e) (w 0x34434d831509be 0x2ec05880bd033a 0x1d400881291442 0x1c55a8b1680c3))) (q (q (w 0x1a6a058c9010242 0x24432f80b100b2 0x2c605d8b0d0772 0x2ec48084950069) (w 0x1a344f484d6806b 0x259c02f80010dde 0x2c2c1fb80c50926 0x24459f8a2d008a)) (q (w 0x24003884f10ea 0x2a8c01a869b062a 0x21466180b109fe 0xfcc31a83b9161a) (w 0x4a4510807500c2 0x233a000c0110176 0x3cec0b689370aca 0x322c0be87228013)))) (q (q (q (w 0x82c13e80d105a6 0x240445c8411092a 0xb9201aca210022 0xc6c2668023015e) (w 0x24dc46786470416 0x26004803501ae 0x3cec0b680e7119d 0x2c343f240458176)) (q (w 0x11401a80d7119e 0x4a400080bb0012 0x16ac20f40018022 0x44ae811f0eb6) (w 0x197c23a85268003 0x14a40088a7b0b4a 0x4438883530013 0x2ec02581cf035a))) (q (q (w 0x76c45c40358a52 0xd629480bb006a 0xf9c233868b04cd 0x19840e182930846) (w 0x29ec00482850cbe 0x2629480110176 0xf9c13a865700f5 0xf4c03580970cbe)) (q (w 0x23c400488d30622 0x1c441a9882911da 0x4a451080350822 0xd02004c20b0022) (w 0x214022c2db0f7e 0x241dc830500c3 0xd420881411172 0x2ec09488ed1442)))))))) (q (q (q (q (q (q (q (w 0x429480110dea 0x170c0a48bb48013 0x231c0d284ed0066 0x51410f8003105a) (w 0x18c2d9811d116e 0x4405d85650c8e 0xce02c8321036e 0xcc58381011475)) (q (w 0x429480bb0202 0x65400840338012 0x6ac0af8b70806b 0x662035c0110dea) (w 0x9fc11684ab019a 0x8c6ae806b10c6 0x21b4105831b099a 0xc17381b710b6))) (q (q (w 0x112011c6470022 0x1bd403040458526 0x2ec2948c9d0022 0x1bd4410804480c3) (w 0x4453d8661050a 0x11605d8529193a 0x94c30486cb03fd 0x30b461b8b3b043e)) (q (w 0x1141058d5d04ea 0x304403083c10bc2 0xa1432f8661193a 0x191c0118a7b01a2) (w 0x6dc29480110176 0x37c3f94023806a 0x22fc43280d101e2 0x2172011c0350046)))) (q (q (q (w 0x2112022c85b048e 0x1a4435c8c0708ea 0x44467884d30d16 0x19843318ecb193a) (w 0x170c3178b710cbe 0x14a400886f50176 0x16c64f82e480c3 0x22dc105831b099a)) (q (w 0x191c02280610042 0x91c46c4021836e 0xd40118021117e 0x4a400080090066) (w 0x14a405d8b070022 0xcfc23740098002 0x8600480011e86 0x1214269872f05e1))) (q (q (w 0xa4c08882cb19e2 0x1b3453d88150cc6 0x4437a80bb0b86 0x2c446e740238592) (w 0x9b4657868d020e 0x1c5c55485e30406 0x18bc011851f0a5a 0x2ec1648cf90b86)) (q (w 0x90c13940238022 0x145c007841b00f2 0xa6c14b89670116 0x16a403d81ed0afa) (w 0x128425480490b4e 0x8541d180ff0a26 0x122407e83cd0c8e 0x233c21881b70022))))) (q (q (q (q (w 0x4fc3fc88e91e16 0x9d407f8188801f 0x26b423182010052 0x2ec67c8431036e) (w 0x1cbc26840338592 0x4341f187c1165a 0x24842e1803312ce 0x23a400889370592)) (q (w 0x2ec09f88cf10ea 0x4fc2f78c908067 0x152c2418612806b 0x144c18940458862) (w 0x138c02285ef006a 0xa404040358462 0x85c1a4821f007a 0xcc01a8967165a))) (q (q (w 0x1fe447482c9001e 0x233c21881b710ea 0x4640ba813f1e16 0x5c2007c0110076) (w 0x44218833f00d2 0x17bc04d4033801e 0xd611884e3008a 0xd2401e80290fc1)) (q (w 0xd446383ed0c56 0x10c415b80110462 0x1b54367832e806b 0x10c2f980291c3e) (w 0xf6008843109c6 0x116268872f1a85 0x231c08683e30306 0x22fc01a805f007a)))) (q (q (q (w 0x1fe40b188b70022 0x3c019816310b6 0xe8c5c580e48067 0x3c37a8033079a) (w 0x5d421882b70022 0xd612d829e8067 0x49c1a381a7191d 0xd61b78034807b)) (q (w 0x22e4024cb450141 0x9aa030c0110822 0x15340308039067e 0x39a408285691c72) (w 0x1bd427186ef13ea 0x186008841100be 0x4241c0804f0275 0x1a3437a8dc316be))) (q (q (w 0x4405d85c30f82 0x1cbc63a812c80d7 0x51c53d866300d6 0xf8c3e0868d168a) (w 0x22e445d88bf1b86 0x442e18ecb0dea 0x8e2035c0bb0c5e 0x11cc268849b0216)) (q (w 0x232203ac3e316be 0x4b416580ab1776 0x29ec33180750aea 0xf8c348868d028e) (w 0x23c419f87c1077a 0x374035803911da 0x18bc76580610a9a 0x1bd405d84b10b86)))))) (q (q (q (q (q (w 0x18617380110822 0x22e428b803d1059 0x138c11780110dea 0x145c070883c807b) (w 0xadc01e8039067e 0xf611783110462 0x99c1a48e7310e5 0x5ec36b86df0d16)) (q (w 0x8bc01e83ed0cb2 0xcc007813f00c2 0x1f445c403d8022 0x1f04086804480c3) (w 0x23c447c88d307c6 0x4341aa826a808b 0x22e44698e63067e 0x1d600884110dea))) (q (q (w 0x1d4041834f0c55 0xfb4008841101ba 0x138c03040758462 0x27b409e800a80c3) (w 0xcf408186eb07b6 0x20c0d18cd90ad2 0x128c27186f500c2 0x20f2005c01100be)) (q (w 0x3d407b80e3067a 0x4fc030400b8016 0x35c433b813280c3 0x99c375868b020a) (w 0x68c66c834f0ad2 0x4437a80610106 0x9fc11884a309c6 0x4ba005c13f0016)))) (q (q (q (w 0x2e00580618256 0x3d2035c06b01b9 0xe40358081867a 0x2ec25885c3008a) (w 0x1d2022c0110822 0xf4005804500c2 0x2e019800f027e 0x3554209857d07a1)) (q (w 0x8ac01a403d879a 0x1a2c2b485b50082 0x4437a82670e6a 0x145c09383ac806b) (w 0xf84306821f061a 0xd41a484f3007a 0xcfc03482d9007b 0xf3424482b71172))) (q (q (w 0x18bc2e186ef0c8e 0xf2022c0bb0532 0x11400681a3168a 0x4420882b7027e) (w 0x1bbc32383cd0912 0x2ec14c862f0b86 0xf410580c0807b 0x14201ec3cd0946)) (q (w 0x1cc40fa857502a6 0x1ae434582670c16 0x178c32f86610cc6 0x22c20983b3141e) (w 0x1bd405d85c30c5e 0x33431440458022 0xd428b8349107a 0x22e416c833f00d2))))) (q (q (q (q (w 0x23e40228311045e 0xf3424482b711da 0x2c01e82e70c8e 0x12201ac00f0066) (w 0x104409f80350a9a 0x1f201ac0110066 0x4bc45c403d879a 0xf609f803d008b)) (q (w 0xa44281844504d9 0x1ae432f87190bc6 0xd3c133868b0d1a 0x170c37a808319b2) (w 0x20400880bb0c5e 0x12c414c803d0093 0x191c24483f3056e 0xcfc1ab80a2807b))) (q (q (w 0x44469810d1cc6 0x122022c8f9008a 0xd3c23840498962 0x14620880dd0106) (w 0xf402280490102 0xfcc2448647006a 0xcc15b84110016 0x22e2005c00f0022)) (q (w 0x4fc077803584ee 0x22e2019c0330016 0x1cc019403d81de 0x83a005c00b001e) (w 0x14445c400f9b0a 0x11634882668067 0x191c0a5807b0d71 0x96c12f88f90912)))) (q (q (q (w 0x9d44eb88f107be 0x197c510830504fa 0x14dc38880bb0576 0x2c094820b023e) (w 0x4409481190022 0xcfc08c40498016 0x4a402480519172 0x142024c0110016)) (q (w 0x4400581291e5a 0x122c52640498092 0x6dc0e483490be6 0x5d402440518642) (w 0x1ae09f88ce80d3 0x1fdc1a48c590e71 0x1da401481af0f4e 0x1b0c24c88e90c12))) (q (q (w 0x804102820304ea 0x2c2425c87f90cbe 0x213c490831f1616 0x6dc21886350772) (w 0x14d403581cd027e 0x12400880bb0a4a 0x732014c06905ae 0xa605d8029160e)) (q (w 0x32c36686fb0c11 0x35ec0b584b30bba 0x2ec72d82050406 0xb2429a85250022) (w 0x38fc033896680e7 0x1cc3178401004e 0x2ec3fc88e90592 0x2484427806905ae))))))) (q (q (q (q (q (q (w 0x1224293865f027e 0xa403580490862 0x144c0c082bc804f 0x10c4244852701fe) (w 0x1240148027027e 0xa6367830c804f 0x2ec19f8b07117d 0x7ac53d40678a6e)) (q (w 0x9c29b801100ce 0x13e449b40278092 0x197c0cd842c80cf 0x10c418f87710636) (w 0x18d4585813f0402 0x12401380bb00ce 0x66c1cf40678a36 0x82c0db831b0ee2))) (q (q (w 0xf2414e83a280d3 0x19c039c31b046a 0x1a2033c049004e 0x24dc3ad821b12a6) (w 0x2ec0338b0700e6 0x1a2033c049004e 0x4453d865f0862 0x19c29b80270092)) (q (w 0x124218801c804f 0x257411b80270016 0x76013800b027e 0x4a41ba402781f6) (w 0x9c005801d0022 0x125c24c8ae0804f 0x2c2c25c8203040a 0x85449b86350772)))) (q (q (q (w 0x2484427865f0892 0x4c1384049827e 0x13a424486470b4e 0x2c745838967039a) (w 0x1b42364013827e 0x12472382e9039a 0x1ac0db84310026 0x7401f80270176)) (q (w 0xa8c24782e88027 0x99c5af868b0ad2 0x6dc218839b0692 0x44009801d007e) (w 0x2c09481190027 0x25844d640498022 0x19e45c85bb0646 0x8ac0f8836f0051))) (q (q (w 0x11c082806705b2 0x23c4323813b026a 0x354020841107ba 0x2ec510804b035a) (w 0x4a400988b9003a 0x4402480270016 0x3e03b800e8027 0x5944aa80430be5)) (q (w 0x10c40f987f90692 0x257400e811f007e 0x44009800b027e 0x5d4009800b10d6) (w 0x2e0058013023e 0xde40528325021d 0x24005401380da 0x15b411340098962))))) (q (q (q (q (w 0x231c01888be803b 0x1edc00e8424804f 0x20541a086630f76 0x1bd400580bb14f6) (w 0x84005401d8022 0x21aa014c0bf0043 0xa6004802902d2 0x27412d815904f1)) (q (w 0x7440f0844f0be6 0x1474061881a8063 0x205432f8663018e 0x20ec00580bb14f6) (w 0xfe00886f50012 0x4e2f983610025 0x2ec2888caf0bc5 0x70c00b40438012))) (q (q (w 0x41c09a89a1026e 0x2c0088043002f 0xd5444981728087 0x124c6918b6b07c2) (w 0x15427f85c50d9a 0x2ec098804307e6 0xc4aa827f1076 0x237c16480110016)) (q (w 0x55c5af40498012 0x11fa02ac01104ce 0x4d408384850eda 0x1541aa81730386) (w 0x18d42ec892d0d9a 0x147c29687170092 0x1bd41718203007e 0x33e40d9800312aa)))) (q (q (q (w 0x237c41d80110592 0xdfc00480bb0016 0x2401481b712ba 0x1263f888c4807f) (w 0x9f201fc009007e 0x8040bb815d0b6e 0x13fc69189ad14a2 0xfcc249846300be)) (q (w 0xb2467c80230d9a 0x4400189550dea 0x170c0db81310016 0xa446f803f0176) (w 0x124004895d1076 0x80c021403f8012 0x4d422b89a08087 0x31c14981070846))) (q (q (w 0x1bd453d88150cc6 0x4400582c919f2 0x10c72d40498176 0x12428f852d0e2e) (w 0x2ec0058cf90366 0x2682021c2c90022 0x1408380a706aa 0x31a024c00b0022)) (q (w 0x1bd453d88150cc6 0x15605d80110016 0x2402180490566 0xb2467c81b30006) (w 0x10e05d80110016 0x4453d85df1359 0x5c38d40498176 0x26b410185d90d9a)))))) (q (q (q (q (q (w 0x6cc00186f50012 0x4400582c919f2 0x12428f80bb0c6a 0x119200bc00b0086) (w 0x39fc24f8969044a 0x205402a8663020e 0x8c67c81b314f6 0x2c2e186cd0012)) (q (w 0xb2400886f50176 0x16644e484648087 0x39fc09a8969044a 0x2aa4101871b020e) (w 0x10c28f852d0e2e 0x5c2e180230d9a 0xc0d982c919f2 0x2c37a80bb0012))) (q (q (w 0xac34d80178022 0xf0a011c02906fe 0x171465b85e5003e 0x1ee43dd87cb084a) (w 0x99a00fc0090176 0x224c1f784670d1e 0x7c3e8842507d2 0xd043dc87bb0f6e)) (q (w 0x4400581b30006 0x10e00c813a803f 0x147c2968717003d 0x1b3200fc00b003a) (w 0x81c00281f70f0e 0x2ec00483c30bd2 0x70c2cc815a800b 0x17a2024c00b0022)))) (q (q (q (w 0x1402483030086 0x1f2c3cf84250b8a 0x1ee43dd87b70f7e 0xc37a80090682) (w 0x7428f852d0022 0x2ec00f86350016 0x10e2428134800b 0x3d409a8143117d)) (q (w 0x143308eef0b32 0x147c296801f0c6a 0x2c05d86f5003a 0xdfc01480230022) (w 0x283c00c8138803f 0x241f28303010e 0x18bc008800b0006 0xb443b48d910176))) (q (q (w 0x12402186cd059e 0xb2c21187cb0fa2 0x170c00886f50012 0x2c296851f0176) (w 0xd043d087ba8033 0xa4430581fb040e 0x1984346864f1552 0x18bc2e180110dea)) (q (w 0x6400e40498176 0x8c1bf801f0092 0x3d4410401d8052 0x7c00e8e2e803f) (w 0x7601f82bf0046 0x74014813100a5 0x231c30e88be803b 0x8e1b184f8803f))))) (q (q (q (q (w 0x74388800b0002 0xb2407a823e803b 0x24341d483a70d9a 0x1bd400e88d50012) (w 0x16402940298022 0x8c00e89210052 0x76004801d121a 0x373c2b480f5003d)) (q (w 0x2c2bc868b03aa 0x44004801d023e 0x5c46940238cbe 0x234a00bc0390056) (w 0xfa4449804d0aaa 0x26401b82cb0fa2 0x11d413381d50e62 0x8c42bc86bf0d16))) (q (q (w 0x4437a800b056e 0x5c01180bb0c6a 0x7405d86610cc6 0xec48040238cbe) (w 0x2fc20840298022 0x2408f80230057 0xa4008800b06a6 0x144694023803a)) (q (w 0x1600e80171052 0xcc0fc86070a71 0x2c00882b70462 0x31ac0988009023e) (w 0x398413382890d16 0x3d445b834f0366 0x4c400b8005038a 0x2c1a98009023e)))) (q (q (q (w 0x8c00e80290022 0xce0698a7a800b 0xa40058009023e 0x142088011003a) (w 0x160118011003a 0x7400481d3023d 0x398405685388047 0x22dc1a780190366)) (q (w 0x3b2c0118dc301ea 0x2408f8131002e 0x170c00886f50016 0xa433080050c5e) (w 0x47c01580bb003a 0xae00e80110012 0xd3c00c868d04cd 0x29ec07a88b71042))) (q (q (w 0xa40088009023e 0x140158023003a 0x660198410800b 0x2c004811f000a) (w 0xac008801d0052 0x1400b8018800b 0x2c0088009023e 0x16015801d0052)) (q (w 0xec484800703a5 0x44002871106c6 0x16004801d023e 0x47a00bc0ef0601) (w 0x8c1c480090142 0x5a00cc01d0022 0x7408f801905ce 0x5e00280230012))))))))) (q (q (q (q (q (q (q (w 0x740048373023d 0x7401480170676 0x662a688b8802f 0xd8c01d8909000e) (w 0x4400280170e22 0x16004801d023e 0x47c01c80f51175 0x7400288ed0012)) (q (w 0x15a4037801e800b 0x440dd8d2d13d6 0x5e002800b0a62 0x3e400ec06f116d) (w 0x11dc3308c6b1a5a 0x6ec00b85a514f6 0x4437a80bb06b2 0x5e002800b0a62))) (q (q (w 0x7e00581b50021 0x6ec011ce230c1d 0x148407c800b000a 0x1bd40dd85a5139a) (w 0x2c76580050a62 0x2ec31780110b86 0xa4037885a8053 0x29ec3308663003a)) (q (w 0x14c400880bb002e 0x8a00bc0050016 0x198c696852101f2 0x6ec53d85a50cc2) (w 0x5c41d886b11be 0x4437a80bb0012 0x5e002800b0a62 0x34b400f80f911e1)))) (q (q (q (w 0x23e422186610052 0x6ec00185a514f6 0x20a420888b911a6 0x1bd42988017023e) (w 0x4405d80050012 0x3c2c46740178016 0x5e004801712ba 0x5a00ec75b0341)) (q (w 0x329c54c401f81ae 0x6ec00885210192 0x6e2011c00b000a 0x8c32480299cd6) (w 0x2a74014402b8e22 0xa422980b28053 0x1254118827d04ea 0x23e4119800b1442))) (q (q (w 0x4400588d30006 0x6ec3238b528053 0xce105800b000a 0x1b34305872b05dd) (w 0x10c10381f703ea 0x148400482cb0f3e 0x2c00281bb0022 0xde05d862f0b86)) (q (w 0xedc01b86fb0c9d 0x94c0d5803311e2 0x2aa414885e304ea 0x234c510802b092a) (w 0x170c45c820b0022 0x82c01480bb0c5e 0x7c20880171172 0x3a4462401f8022))))) (q (q (q (q (w 0x1c44004801f023e 0x67c00a4017802e 0x231c16c835d0322 0xc5453d89eb0cbe) (w 0x6ec1fc88cf0a62 0x5c008800b000a 0xfe400e401586b2 0x169200ac017002a)) (q (w 0x8c29785e3087e 0x5c00a8018803f 0x24123811e802b 0x2400a88c5002e) (w 0x13c2338a4c802b 0x2d41258937043e 0x5e023884f0462 0x1b3423f86fb003d))) (q (q (w 0x4ec00b85c30c5e 0x380c38d87690402 0x1db419680090a42 0xcfc42782e30406) (w 0x41c05d82c919f2 0x2c0dd8011026a 0xcfc47481b7000a 0xcfc43a4017800a)) (q (w 0x542d58005002e 0x662d58d8a802f 0x5e00a8005002e 0x27c34686911305) (w 0x59c05b856f0216 0x9a44b3862f0b7a 0xc54076845105be 0x2ec68281bb109e)))) (q (q (q (w 0x2c19f835d10ea 0x6408980050022 0x5e00a8005002e 0x2c002833f0001) (w 0x9a000c015002e 0x18bc0058011004a 0x22200ac0bb0c6a 0x88c13f882d0236)) (q (w 0x139c410800b0022 0x16cc6788afa802f 0x2c00888bf0222 0x6605d85c31042) (w 0x11ec60d84670089 0x14844e685a50846 0x4453d8663102a 0x2ec002800b0a62))) (q (q (w 0x99c3488464803f 0x6f40e48349158a 0x5c00c801f035a 0x205400188c71042) (w 0x1bd419080ef030a 0x14c40088a7b0cc6 0x5405d80050016 0x407788b7119e)) (q (w 0x4077801c8007 0xe000803d0006 0x2124028838d005d 0x2419f82630402) (w 0x2e19081b7000a 0x14005833f11d1 0x2e001800102da 0x240200ac33f0009)))))) (q (q (q (q (q (w 0xc00580150b56 0xc02c80008007 0x16ac6c580048007 0xc00080ef1172) (w 0xc01080008007 0x1419e803a8003 0x1bc47640038022 0x30fa005c0030002)) (q (w 0x2c45d82c90b56 0xc000801111aa 0x38c07b83a08017 0xcfc08989208023) (w 0x2c00888bb000a 0x44768009121a 0xe2eb80018006 0x2002c5010001))) (q (q (w 0x191400040099366 0x461e780008017 0x200ac3cb0001 0xc1c00040178c86) (w 0x7614180008033 0x200fc5d10001 0x17d400040218bf6 0x961eb80008047)) (q (w 0x2013c3d50001 0x133c00040298bee 0xbe0fe80008057 0x2019cdc10001) (w 0x29540004037951a 0xf64a180008077 0x201fcb010001 0xad40004043897a)))) (q (q (q (w 0x1262b58000808b 0x2026c6690001 0x994000404f97d2 0x15600183c480a3) (w 0x2033cb470001 0x18e400040698876 0xe001838a80d7 0x2039c18d0001)) (q (w 0x3c5c00040758fbe 0x1f629e800080ef 0x2040c1c70001 0xa040004083822e) (w 0x21e5bd8000810b 0x2044c18f0001 0x34f4000408b824a 0x24601c89008003))) (q (q (w 0xbe0178c2f04f9 0x7840e885f3030d 0x8204bc15d04de 0x2dcc5b84099802a) (w 0x8c1d9865f0a52 0x70445c409b8052 0x6dc00c86be813b 0xba04fc4310912)) (q (w 0x8dc4ae402f8032 0x233c19e88b88147 0x2ecc0c98096814b 0x8436886d70dbe) (w 0x21401d807d009a 0x48a010c00b0022 0x37ec1d8822b0da2 0x21401982490076))))) (q (q (q (q (w 0xce18a800b036e 0x1b5c36f801f1765 0x5404b891e803f 0x2c02680290046) (w 0xc40094015810a 0x4e0ae80970662 0x21400584a10131 0x1b7c009801e8053)) (q (w 0xa432980150da2 0x197c53d82948027 0x2c03580230e2a 0x1b2200ac005010a) (w 0xc619a88ef0356 0x157c28780150dbe 0xa432980130a36 0x257400581b7010a))) (q (q (w 0x1bc0108053000a 0x7c0ae80308027 0x26c36886d70dbe 0x21401480050016) (w 0x2282009c013036e 0x92c364805b0572 0xa41538d8502de 0x1400581b7010a)) (q (w 0x3e0298013001e 0x4e06f80f10761 0x18c0e482c10151 0x774002800b0642) (w 0x27a007c00f00b2 0x3e00780158016 0x216c4628055116d 0x11419f88bb1042)))) (q (q (q (w 0x216a010c00f098a 0xcfc18a86ef011a 0x860378021001e 0x21467686d100e9) (w 0x139425188750376 0xa6007803f0a36 0x23a4014805512b9 0x21d4490884f098a)) (q (w 0x2540074029801e 0x8601080290dde 0x11d408689d303c9 0xcfc6e488c7116e) (w 0x2e400280110376 0x2c00780210066 0x14c419f836a8017 0x3c010800b0146))) (q (q (w 0x114068895c8017 0x1bc0058875001e 0x1ea005c0150106 0x1d6c033400f8536) (w 0x194125400b8016 0x9413a806d0356 0x64024808504fa 0x4600282c10016)) (q (w 0x21c0bc40158006 0x6404286b904ea 0x216c00a8dc908ea 0x5600282c10006) (w 0x9f4015805d00f1 0x29ec32f808500fa 0xc840a280bf0a62 0x233c00182c1002a))))))) (q (q (q (q (q (q (w 0x5600b80108007 0xec46c8846302a1 0x9416481bb0dae 0x24dc47488750046) (w 0x6402480851242 0x54002800b067e 0x922001c003002e 0x6404282750356)) (q (w 0x5c1608015800a 0xba001c0030642 0x860db8085002e 0x35c00180298016) (w 0x19403d8ec08007 0xac00c8087004a 0x95400280850092 0x16418a80170582))) (q (q (w 0x2c010800b0006 0x8625880288007 0x5c008c0110051 0xbd4000899c8053) (w 0x1f435b80230922 0x6400b808500a2 0xa405182e1036e 0x33a000c00b0006)) (q (w 0xa60018001062a 0x144004807d0921 0x2c18a8017010a 0x405182e10032) (w 0x601080290006 0xe7413d82ed077d 0x2c19080170582 0x1fb2004c00505c2)))) (q (q (q (w 0xb04004827b05ea 0xb840058321002e 0x1640008003000a 0x42000c0d70002) (w 0x5c0b0817f0dca 0x42188051091e 0xc5414d816e8007 0x1014023802b0496)) (q (w 0x21435b83b308ea 0x10c400b804900a2 0x18cc00281b70032 0x4fc00589370013) (w 0x2445f4011800a 0x42004c0050016 0x40048003067e 0xe00780048003))) (q (q (w 0x23c2000c06f0001 0x2600088bf0072 0x2e0008091119d 0x1c1445c800703bd) (w 0x4615b8140801f 0xc8c00b82b70029 0x16ac00540158002 0x1244047807a8043)) (q (w 0x11401380870d6e 0x1440248085056e 0xa600280170032 0xae000871106a6) (w 0x3747a08b3307fd 0x8c1d585c1074a 0x21415b83b3004a 0x17c00c80490102))))) (q (q (q (q (w 0x5c04480090c66 0xac00a8001000a 0x3e007800a8013 0x22a004c0010012) (w 0x2600480170072 0x102008c0110041 0xadc025827504b6 0x400c8119010a)) (q (w 0x4408c833f002b 0x2408f8213013a 0x184004c0010822 0x103c24840118002) (w 0x1ec001808f0496 0xadc02886b7089a 0x1400b80190092 0xd4c004820b00e6))) (q (q (w 0x1da001c0010e22 0x344000870506b6 0x47c208800900e6 0x44001818b0426) (w 0x4c00e40038002 0x2600480170027 0x2429b8b050091 0x84c0018119023e)) (q (w 0xdca001c0010022 0x50400a40098002 0x12ec28d82210316 0xadc00983b31172) (w 0x2408f80170092 0x22e2004c00110be 0x2404000833f01c6 0xc012883d00e2)))) (q (q (q (w 0x4600080490012 0x286c25d85370231 0x1241d98011023e 0x284004c0010012) (w 0xcf4004401182d2 0x10c02740118022 0x385c04280490102 0x125400182cd1caa)) (q (w 0x243828093001a 0x3482005c0110016 0x24005814d00fe 0x36004812b0017) (w 0x24006814d1899 0x82c16680368013 0x2c00180090316 0x2fc001c001001a))) (q (q (w 0x43888d8b0013 0x11d45fd87c08017 0xecc01183fd0b82 0x5c15b8049010a) (w 0x141f186330032 0xcf400588b8801b 0x3bc00180bf0002 0xa40cb400b8006)) (q (w 0x2c45c8901000e 0x139c0a740118002 0x9c00f800d12ce 0x20402480850046) (w 0x2c01e8937002e 0xc000806900be 0x904001400d800a 0x169423a80508027)))))) (q (q (q (w 0x4c11080070a36 0x2400881bf001a 0x4005800e800f 0xc07780068013) (w 0x2fc5a28008800f 0x3bc003813f0006 0x91412540078006 0x140428057005a)) (q (w 0xadc02483ab0006 0xeaa002c019002e 0xadc0248319028a 0x160028003002e) (w 0x4fc00d85ab1171 0x401a80028013 0xe405280d88017 0x2c00280010006))) (q (w 0x600380010012 0xa002c0db0005 0x1402483ab01d6 0x2) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  intro h22 h28 h30 h44 h56 h58 h59 h60 h64 h74 h81 h84 h93 h94 h120 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u151 := (R Z3536 u205 205)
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
  have good : Claims4 f s2479771 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3810,(R u1 Z5 1),(R u1 Z5 1)⟩,Z864,(R (R Z1842 u44 44) u164 164),Z2601⟩,⟨⟨(R u7 Z306 7),Z3966,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1139 7),(R u120 Z2049 120),Z2796⟩,⟨⟨(R u74 Z491 74),Z4077,(R u74 Z491 74),(R u74 Z491 74)⟩,Z1387,Z2276,(R u121 Z3136 121)⟩,⟨Z705,(R u30 Z1609 30),Z2412,Z3384⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3903,(R u65 Z62 65),(R u65 Z62 65)⟩,Z928,(R u37 Z1876 37),Z2641⟩,⟨⟨(R u7 Z335 7),(R Z4004 u22 22),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1182,Z2086,Z2858⟩,⟨⟨Z529,Z4099,Z529,Z529⟩,(R u84 Z1437 84),Z2333,(R (R Z3207 u94 94) u122 122)⟩,⟨(R u71 Z745 71),Z1659,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3493⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3924,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1009 84),(R u37 Z1907 37),(R u120 Z2685 120)⟩,⟨⟨Z386,Z4023,Z386,Z386⟩,(R u120 (R u84 Z1226 84) 120),(R u74 Z2158 74),(R u57 Z2923 57)⟩,⟨⟨(R u74 Z575 74),Z4118,(R u74 Z575 74),(R u74 Z575 74)⟩,(R u30 (R (R Z1521 u22 22) u29 29) 30),Z2358,Z3258⟩,⟨Z775,Z1732,Z2488,Z3610⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3946,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u93 Z1064 93),Z1957,Z2758⟩,⟨⟨(R u74 Z473 74),Z4042,(R u74 Z473 74),(R u74 Z473 74)⟩,(R u30 Z1293 30),Z2222,(R u121 Z2944 121)⟩,⟨⟨(R u93 Z641 93),Z4140,(R u93 Z641 93),(R u93 Z641 93)⟩,(R u93 Z1582 93),Z2377,(R Z3313 u124 124)⟩,⟨Z798,Z1765,Z2560,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z887 u20 20) u22 22),Z1852,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3970,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1151 u151 151),(R u120 Z2054 120),Z2804⟩,⟨⟨Z499,Z4083,Z499,Z499⟩,Z1391,(R u101 Z2304 101),(R u121 Z3143 121)⟩,⟨(R u7 Z714 7),Z1639,Z2420,Z3390⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3909,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R Z940 u20 20),(R u101 Z1889 101),Z2645⟩,⟨⟨(R u7 Z342 7),(R Z4008 u22 22),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1210,(R u121 Z2102 121),(R u120 Z2889 120)⟩,⟨⟨Z538,Z4103,Z538,Z538⟩,(R u93 Z1490 93),Z2341,Z3225⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1678 1) 37),Z2465,Z3501⟩⟩,⟨⟨⟨Z152,Z3928,Z152,Z152⟩,(R u84 Z1018 84),(R u37 Z1913 37),Z2700⟩,⟨⟨(R u1 Z402 1),Z4027,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u57 Z1239 57),Z2185,(R u57 Z2927 57)⟩,⟨⟨Z581,Z4122,Z581,Z581⟩,Z1553,Z2365,Z3262⟩,⟨Z779,Z1749,(R u57 Z2499 57),Z3633⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3950,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z1106,(R u37 (R u7 Z1973 7) 37),(R u120 Z2780 120)⟩,⟨⟨(R u74 Z479 74),Z4048,(R u74 Z479 74),(R u74 Z479 74)⟩,Z1353,Z2254,(R u121 Z3038 121)⟩,⟨⟨(R u30 Z655 30),Z4146,(R u30 Z655 30),(R u30 Z655 30)⟩,Z1586,Z2382,Z3321⟩,⟨Z802,Z1791,(R (R Z2566 u58 58) u178 178),Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z904 84),Z1864,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u71 Z322 71),Z3974,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1165 71),Z2059,Z2824⟩,⟨⟨Z509,Z4087,Z509,Z509⟩,(R u84 Z1422 84),(R u101 Z2313 101),Z3158⟩,⟨(R u7 Z723 7),Z1651,Z2430,Z3430⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3914,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R Z969 u81 81),(R u101 Z1895 101),Z2650⟩,⟨⟨(R u71 Z362 71),(R Z4012 u22 22),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u120 Z1217 120),Z2117,(R u120 Z2899 120)⟩,⟨⟨Z546,Z4107,Z546,Z546⟩,(R (R u93 Z1496 93) u94 94),Z2345,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z764,(R u101 (R u65 Z1704 65) 101),Z2477,Z3521⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3936,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z1022 84),(R u101 Z1934 101),(R u101 Z2729 101)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4033,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,(R u57 Z1251 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2936 121)⟩,⟨⟨Z591,Z4130,Z591,Z591⟩,Z1562,Z2369,Z3294⟩,⟨Z787,Z1753,(R u121 Z2519 121),Z3645⟩⟩,⟨⟨⟨Z289,Z3954,Z289,Z289⟩,Z1121,(R u101 (R u71 Z1999 71) 101),Z2786⟩,⟨⟨(R u74 Z483 74),Z4067,(R u74 Z483 74),(R u74 Z483 74)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2262,(R Z3050 u124 124)⟩,⟨⟨(R u74 Z679 74),Z4152,(R u74 Z679 74),(R u74 Z679 74)⟩,(R u93 Z1591 93),Z2389,Z3325⟩,⟨Z808,Z1817,Z2586,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3897,(R u1 Z38 1),(R u1 Z38 1)⟩,Z908,Z1868,Z2633⟩,⟨⟨(R u71 Z331 71),(R Z3999 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1172 71),(R u57 Z2074 57),(R u120 Z2837 120)⟩,⟨⟨Z522,Z4091,Z522,Z522⟩,(R u84 Z1428 84),Z2325,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z736 71),(R Z1655 u94 94),Z2439,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3920,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z1001 84),(R u101 Z1901 101),(R u84 Z2677 84)⟩,⟨⟨(R u71 Z367 71),Z4019,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1222,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u120 Z2908 120)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4114,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u30 Z1512 30),Z2351,(R (R Z3237 u59 59) u191 191)⟩,⟨Z770,Z1726,Z2484,Z3601⟩⟩,⟨⟨⟨Z182,(R Z3941 u22 22),Z182,Z182⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),(R u101 Z1938 101),(R u101 Z2745 101)⟩,⟨⟨(R u74 Z467 74),Z4038,(R u74 Z467 74),(R u74 Z467 74)⟩,(R u121 (R u93 Z1274 93) 121),Z2218,(R u121 Z2940 121)⟩,⟨⟨(R u93 Z628 93),Z4134,(R u93 Z628 93),(R u93 Z628 93)⟩,(R Z1574 u29 29),Z2373,(R u120 Z3304 120)⟩,⟨Z794,Z1760,Z2545,Z3663⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z3961 u22 22),(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1126 u94 94),Z2026,(R u120 Z2792 120)⟩,⟨⟨(R u74 Z487 74),Z4071,(R u74 Z487 74),(R u74 Z487 74)⟩,Z1374,(R Z2272 u124 124),(R u57 Z3111 57)⟩,⟨⟨(R u74 Z685 74),Z4160,(R u74 Z685 74),(R u74 Z685 74)⟩,Z1597,Z2404,Z3352⟩,⟨(R u1 Z821 1),Z1828,(R Z2592 u122 122),Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3816,(R u1 Z6 1),(R u1 Z6 1)⟩,Z873,(R (R Z1843 u44 44) u164 164),Z2606⟩,⟨⟨(R u7 Z314 7),Z3967,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1146 7),(R u120 Z2051 120),Z2797⟩,⟨⟨(R u74 Z492 74),Z4078,(R u74 Z492 74),(R u74 Z492 74)⟩,Z1388,(R u37 Z2278 37),(R u121 Z3137 121)⟩,⟨(R u7 Z707 7),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2414,Z3385⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3904,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z932,(R u37 Z1879 37),Z2642⟩,⟨⟨(R u7 Z339 7),(R Z4005 u22 22),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R Z1205 u20 20) u22 22) u56 56),(R u121 Z2093 121),(R u120 Z2886 120)⟩,⟨⟨Z531,Z4100,Z531,Z531⟩,(R Z1443 u124 124),Z2335,(R (R Z3209 u94 94) u122 122)⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3925,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z1010 84),(R u37 Z1908 37),(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨Z387,Z4024,Z387,Z387⟩,(R u120 (R u84 Z1227 84) 120),(R Z2164 u122 122),(R u57 Z2924 57)⟩,⟨⟨(R u74 Z576 74),Z4119,(R u74 Z576 74),(R u74 Z576 74)⟩,(R u30 (R Z1523 u29 29) 30),Z2359,Z3259⟩,⟨Z776,Z1734,(R u57 Z2490 57),Z3612⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3947,(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R Z1072 u69 69) u81 81),Z1958,Z2770⟩,⟨⟨(R u74 Z476 74),Z4043,(R u74 Z476 74),(R u74 Z476 74)⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2250,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u93 Z644 93),Z4141,(R u93 Z644 93),(R u93 Z644 93)⟩,(R u93 Z1583 93),Z2378,Z3317⟩,⟨Z799,Z1773,(R (R Z2562 u58 58) u178 178),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z901 84),Z1853,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u71 Z319 71),Z3971,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1158 71),Z2055,Z2806⟩,⟨⟨Z500,Z4084,Z500,Z500⟩,Z1392,(R u101 Z2307 101),(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u7 Z716 7),Z1641,Z2421,Z3424⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3910,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z948 84),(R u101 Z1890 101),Z2646⟩,⟨⟨(R u7 Z343 7),(R Z4009 u22 22),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u120 Z1212 120),(R u121 Z2106 121),(R u120 Z2891 120)⟩,⟨⟨Z540,Z4104,Z540,Z540⟩,(R u93 Z1493 93),Z2342,Z3226⟩,⟨Z754,(R u101 (R u65 Z1692 65) 101),Z2469,Z3505⟩⟩,⟨⟨⟨Z154,Z3929,Z154,Z154⟩,(R u84 Z1019 84),(R Z1931 u166 166),(R u37 Z2703 37)⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z4028,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,(R u57 Z1244 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z2928 57)⟩,⟨⟨(R u74 Z583 74),Z4123,(R u74 Z583 74),(R u74 Z583 74)⟩,Z1558,Z2366,Z3263⟩,⟨Z780,Z1750,(R u57 Z2503 57),Z3635⟩⟩,⟨⟨⟨Z285,Z3951,Z285,Z285⟩,Z1108,(R u37 (R u7 Z1974 7) 37),(R u120 Z2781 120)⟩,⟨⟨(R u74 Z480 74),Z4049,(R u74 Z480 74),(R u74 Z480 74)⟩,Z1355,Z2256,(R u121 Z3039 121)⟩,⟨⟨(R u30 Z662 30),Z4147,(R u30 Z662 30),(R u30 Z662 30)⟩,Z1588,Z2383,Z3322⟩,⟨Z803,Z1799,(R (R Z2567 u58 58) u178 178),Z3703⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3868,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u84 Z905 84),Z1865,Z2626⟩,⟨⟨(R u71 Z327 71),Z3975,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1167 71),Z2064,(R Z2829 u56 56)⟩,⟨⟨Z512,Z4088,Z512,Z512⟩,Z1423,(R u101 Z2316 101),(R u30 Z3167 30)⟩,⟨(R u7 Z725 7),Z1652,Z2432,Z3446⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3916,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z997 84),(R u101 Z1896 101),(R u60 Z2655 60)⟩,⟨⟨(R u71 Z364 71),(R Z4015 u22 22),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u84 Z1219 84),Z2122,(R u120 Z2903 120)⟩,⟨⟨Z551,Z4108,Z551,Z551⟩,(R (R u93 Z1497 93) u94 94),Z2346,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z765,Z1712,Z2480,Z3545⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3937,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1023,(R u101 Z1935 101),(R u101 Z2732 101)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4035,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u121 Z1265 121),Z2201,(R u121 Z2937 121)⟩,⟨⟨Z597,Z4131,Z597,Z597⟩,Z1563,Z2370,(R u120 Z3298 120)⟩,⟨Z788,Z1754,(R u121 Z2525 121),Z3647⟩⟩,⟨⟨⟨Z290,Z3955,Z290,Z290⟩,(R Z1123 u94 94),(R u101 (R u71 Z2000 71) 101),Z2788⟩,⟨⟨(R u74 Z484 74),Z4068,(R u74 Z484 74),(R u74 Z484 74)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2264,Z3105⟩,⟨⟨Z680,Z4153,Z680,Z680⟩,(R u93 Z1592 93),Z2392,Z3327⟩,⟨Z809,Z1818,(R Z2588 u122 122),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3898,(R u1 Z39 1),(R u1 Z39 1)⟩,Z909,Z1869,Z2637⟩,⟨⟨(R u71 Z332 71),(R Z4000 u22 22),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1174 71),(R u57 Z2076 57),(R u120 Z2839 120)⟩,⟨⟨Z523,Z4092,Z523,Z523⟩,(R u84 Z1431 84),Z2329,Z3198⟩,⟨(R u71 Z739 71),(R Z1656 u94 94),Z2444,Z3475⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3921,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z1002 84),(R u101 (R Z1904 u69 69) 101),(R u120 Z2679 120)⟩,⟨⟨(R u71 Z368 71),Z4020,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u120 Z1223 120),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u120 Z2909 120)⟩,⟨⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z4115,(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140)⟩,(R u30 Z1513 30),Z2353,Z3247⟩,⟨Z771,Z1727,Z2485,Z3602⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3942,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u93 Z1051 93),(R u101 Z1939 101),(R u101 Z2746 101)⟩,⟨⟨(R u74 Z469 74),Z4039,(R u74 Z469 74),(R u74 Z469 74)⟩,(R u121 Z1277 121),Z2219,(R u121 Z2941 121)⟩,⟨⟨(R u93 Z631 93),Z4135,(R u93 Z631 93),(R u93 Z631 93)⟩,(R Z1577 u29 29),Z2374,(R u120 Z3305 120)⟩,⟨Z795,Z1761,Z2548,Z3665⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3962,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1127 u94 94),Z2029,(R u120 Z2793 120)⟩,⟨⟨(R u74 Z488 74),Z4072,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1381,(R Z2273 u124 124),(R u57 Z3116 57)⟩,⟨⟨Z687,Z4161,Z687,Z687⟩,Z1598,Z2408,Z3359⟩,⟨(R u1 Z823 1),Z1831,(R Z2593 u122 122),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3820,(R u1 Z15 1),(R u1 Z15 1)⟩,Z884,(R (R Z1844 u44 44) u164 164),Z2607⟩,⟨⟨(R u7 Z315 7),Z3968,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1148 7),Z2052,Z2798⟩,⟨⟨Z493,Z4080,Z493,Z493⟩,Z1389,(R u37 Z2281 37),(R u121 (R u93 Z3138 93) 121)⟩,⟨(R u7 Z710 7),Z1637,Z2415,Z3386⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3905,(R u65 Z64 65),(R u65 Z64 65)⟩,Z935,(R u37 Z1880 37),Z2643⟩,⟨⟨(R u7 Z340 7),(R Z4006 u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R Z1208 u20 20) u22 22) u56 56),(R u121 Z2096 121),(R u120 Z2887 120)⟩,⟨⟨Z532,Z4101,Z532,Z532⟩,(R u93 Z1487 93),Z2336,(R (R Z3210 u94 94) u122 122)⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3496⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3926,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1011 84),(R u37 Z1910 37),(R u84 Z2689 84)⟩,⟨⟨(R u1 Z398 1),Z4025,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u120 Z1228 120),Z2170,(R u57 Z2925 57)⟩,⟨⟨Z577,Z4120,Z577,Z577⟩,(R u30 (R (R Z1524 u22 22) u29 29) 30),Z2361,Z3260⟩,⟨Z777,Z1735,(R u57 Z2493 57),Z3613⟩⟩,⟨⟨⟨Z189,Z3948,Z189,Z189⟩,Z1103,(R u37 (R u7 Z1962 7) 37),(R (R Z2776 u22 22) u56 56)⟩,⟨⟨(R u74 Z477 74),Z4044,(R u74 Z477 74),(R u74 Z477 74)⟩,(R (R Z1336 u94 94) u122 122),Z2251,(R u121 Z3036 121)⟩,⟨⟨(R Z647 u69 69),Z4142,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1584,Z2380,Z3318⟩,⟨Z800,Z1787,(R (R Z2563 u58 58) u178 178),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z902 84),Z1854,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u71 Z320 71),Z3972,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1161 71),(R u120 Z2056 120),Z2817⟩,⟨⟨Z503,Z4085,Z503,Z503⟩,Z1393,(R u101 Z2310 101),(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u7 Z720 7),Z1642,Z2424,Z3425⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3912,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z950 84),(R u101 Z1891 101),Z2647⟩,⟨⟨(R u7 Z344 7),(R Z4010 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1213 84),(R u121 Z2109 121),(R u120 Z2894 120)⟩,⟨⟨Z541,Z4105,Z541,Z541⟩,(R (R u93 Z1494 93) u94 94),Z2343,Z3227⟩,⟨Z758,(R u101 (R u65 Z1698 65) 101),Z2473,Z3506⟩⟩,⟨⟨⟨Z156,Z3930,Z156,Z156⟩,(R u84 Z1020 84),(R u101 Z1932 101),(R u37 Z2712 37)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4029,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u57 Z1245 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u74 Z587 74),Z4128,(R u74 Z587 74),(R u74 Z587 74)⟩,Z1559,Z2367,(R u120 Z3292 120)⟩,⟨Z782,Z1751,Z2511,Z3641⟩⟩,⟨⟨⟨Z287,Z3952,Z287,Z287⟩,Z1109,(R u101 (R u71 Z1988 71) 101),(R u120 Z2783 120)⟩,⟨⟨(R u74 Z481 74),Z4065,(R u74 Z481 74),(R u74 Z481 74)⟩,Z1358,Z2258,(R u121 Z3040 121)⟩,⟨⟨(R u30 Z668 30),Z4148,(R u30 Z668 30),(R u30 Z668 30)⟩,Z1589,Z2385,Z3323⟩,⟨Z804,Z1813,Z2573,Z3706⟩⟩⟩,⟨⟨⟨⟨Z35,Z3895,Z35,Z35⟩,(R u84 Z906 84),Z1866,Z2630⟩,⟨⟨(R u71 Z328 71),Z3978,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1169 71),(R u57 Z2067 57),(R u120 Z2833 120)⟩,⟨⟨Z515,Z4089,Z515,Z515⟩,(R u84 Z1425 84),(R u101 Z2317 101),(R u30 Z3168 30)⟩,⟨(R Z728 u143 143),(R Z1653 u94 94),Z2434,Z3449⟩⟩,⟨⟨⟨Z88,Z3918,Z88,Z88⟩,(R u84 Z999 84),(R u101 Z1898 101),(R u60 Z2661 60)⟩,⟨⟨(R u71 Z365 71),(R Z4016 u22 22),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1220 84),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z2906 120)⟩,⟨⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z4109,(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140)⟩,(R (R u93 Z1498 93) u94 94),Z2347,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z768,Z1723,Z2482,Z3551⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3938,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1036,(R u101 Z1936 101),(R u101 Z2736 101)⟩,⟨⟨(R u65 Z424 65),Z4036,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 (R u93 Z1268 93) 121),Z2202,(R u121 Z2938 121)⟩,⟨⟨Z599,Z4132,Z599,Z599⟩,Z1571,Z2371,(R u120 Z3299 120)⟩,⟨Z790,Z1755,(R Z2537 u81 81),Z3651⟩⟩,⟨⟨⟨Z292,Z3958,Z292,Z292⟩,(R Z1124 u94 94),Z2011,(R u120 Z2790 120)⟩,⟨⟨(R u74 Z485 74),Z4069,(R u74 Z485 74),(R u74 Z485 74)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2267,(R u57 Z3106 57)⟩,⟨⟨Z682,Z4156,Z682,Z682⟩,(R u93 Z1594 93),Z2394,Z3328⟩,⟨(R u1 Z814 1),Z1819,(R Z2589 u122 122),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z3901 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z915 u81 81),Z1870,Z2638⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4002 u22 22),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1175 71),(R u57 Z2080 57),(R u120 Z2841 120)⟩,⟨⟨Z525,Z4093,Z525,Z525⟩,Z1432,Z2330,(R Z3205 u122 122)⟩,⟨(R u71 Z740 71),Z1657,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3922,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z1005 84),Z1905,(R u120 (R u84 Z2680 84) 120)⟩,⟨⟨(R u71 Z369 71),Z4021,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u120 Z1224 120),Z2148,(R u120 Z2910 120)⟩,⟨⟨(R u74 Z573 74),Z4116,(R u74 Z573 74),(R u74 Z573 74)⟩,(R u30 Z1516 30),Z2354,Z3251⟩,⟨Z773,Z1728,Z2486,Z3603⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3943,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1053,(R u101 Z1940 101),Z2748⟩,⟨⟨(R u74 Z470 74),Z4040,(R u74 Z470 74),(R u74 Z470 74)⟩,(R u121 (R u93 Z1280 93) 121),Z2220,(R u121 Z2942 121)⟩,⟨⟨(R u93 Z635 93),Z4138,(R u93 Z635 93),(R u93 Z635 93)⟩,(R u93 Z1580 93),Z2375,Z3306⟩,⟨Z796,Z1762,Z2551,Z3666⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3963,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1128 u94 94),(R Z2034 u56 56),(R u120 Z2794 120)⟩,⟨⟨(R u74 Z489 74),Z4073,(R u74 Z489 74),(R u74 Z489 74)⟩,Z1384,(R Z2274 u124 124),(R u57 Z3117 57)⟩,⟨⟨(R u74 Z696 74),Z4167,(R u74 Z696 74),(R u74 Z696 74)⟩,Z1604,Z2409,Z3373⟩,⟨(R u1 Z827 1),(R (R Z1839 u44 44) u164 164),Z2594,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3821,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z885 u20 20) u22 22),Z1848,Z2613⟩,⟨⟨(R u7 Z316 7),Z3969,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1149 7),(R u120 Z2053 120),Z2799⟩,⟨⟨Z496,Z4082,Z496,Z496⟩,Z1390,(R Z2299 u173 173),(R u121 Z3142 121)⟩,⟨(R u7 Z713 7),Z1638,Z2418,Z3388⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3906,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z938 u20 20),(R u37 (R Z1888 u5 5) 37),Z2644⟩,⟨⟨(R u7 Z341 7),(R Z4007 u22 22),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z1209 84),(R u121 Z2100 121),(R u120 Z2888 120)⟩,⟨⟨Z535,Z4102,Z535,Z535⟩,(R u93 Z1488 93),Z2340,Z3211⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1677 1) 37),Z2463,Z3500⟩⟩,⟨⟨⟨Z141,Z3927,Z141,Z141⟩,(R u84 Z1017 84),(R u37 Z1911 37),(R u120 (R u84 Z2692 84) 120)⟩,⟨⟨(R u1 Z401 1),Z4026,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1235,Z2183,(R u57 Z2926 57)⟩,⟨⟨Z579,Z4121,Z579,Z579⟩,(R u30 (R (R Z1525 u22 22) u29 29) 30),Z2362,Z3261⟩,⟨Z778,Z1737,(R u57 Z2497 57),Z3632⟩⟩,⟨⟨⟨Z247,Z3949,Z247,Z247⟩,Z1105,(R u37 (R u7 Z1971 7) 37),(R (R Z2777 u22 22) u56 56)⟩,⟨⟨(R u74 Z478 74),Z4045,(R u74 Z478 74),(R u74 Z478 74)⟩,Z1341,Z2253,(R u121 Z3037 121)⟩,⟨⟨Z652,Z4145,Z652,Z652⟩,Z1585,Z2381,Z3319⟩,⟨Z801,Z1788,(R (R Z2565 u58 58) u178 178),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z903 84),Z1857,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u71 Z321 71),Z3973,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1163 71),(R u120 Z2057 120),Z2821⟩,⟨⟨Z505,Z4086,Z505,Z505⟩,Z1421,(R u101 Z2311 101),(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u7 Z722 7),Z1650,Z2427,Z3427⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3913,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u84 Z952 84),(R u101 Z1892 101),(R u60 Z2649 60)⟩,⟨⟨(R u71 Z361 71),(R Z4011 u22 22),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u120 (R u84 Z1215 84) 120),Z2112,(R u120 Z2896 120)⟩,⟨⟨Z543,Z4106,Z543,Z543⟩,(R (R u93 Z1495 93) u94 94),Z2344,Z3231⟩,⟨Z759,(R u101 (R u65 Z1703 65) 101),Z2474,Z3519⟩⟩,⟨⟨⟨Z159,Z3935,Z159,Z159⟩,(R u84 Z1021 84),(R u101 Z1933 101),(R Z2722 u181 181)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4032,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u57 Z1250 57),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2935 121)⟩,⟨⟨(R u74 Z588 74),Z4129,(R u74 Z588 74),(R u74 Z588 74)⟩,Z1560,Z2368,Z3293⟩,⟨Z785,Z1752,(R u121 Z2516 121),Z3644⟩⟩,⟨⟨⟨Z288,Z3953,Z288,Z288⟩,Z1112,(R u101 (R u71 Z1997 71) 101),Z2784⟩,⟨⟨(R u74 Z482 74),Z4066,(R u74 Z482 74),(R u74 Z482 74)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2260,(R u121 Z3041 121)⟩,⟨⟨(R (R Z674 u10 10) u142 142),Z4151,(R (R Z674 u10 10) u142 142),(R (R Z674 u10 10) u142 142)⟩,(R u93 Z1590 93),Z2388,Z3324⟩,⟨Z806,Z1814,Z2577,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3896,(R u1 Z36 1),(R u1 Z36 1)⟩,Z907,Z1867,Z2632⟩,⟨⟨(R u71 Z330 71),Z3979,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1171 71),(R u57 Z2070 57),(R u120 Z2834 120)⟩,⟨⟨Z519,Z4090,Z519,Z519⟩,Z1426,(R u101 Z2320 101),(R u30 Z3178 30)⟩,⟨(R u71 Z733 71),(R Z1654 u94 94),Z2435,Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3919,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z1000 84),(R u101 Z1899 101),(R u120 Z2674 120)⟩,⟨⟨(R u71 Z366 71),Z4017,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u120 (R u84 Z1221 84) 120),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u120 Z2907 120)⟩,⟨⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z4112,(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140)⟩,(R u93 Z1499 93),Z2348,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z769,Z1724,Z2483,Z3599⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3939,(R u84 Z181 84),(R u84 Z181 84)⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),(R u101 Z1937 101),(R u101 Z2742 101)⟩,⟨⟨(R u65 Z431 65),Z4037,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1271 121),Z2217,(R u121 Z2939 121)⟩,⟨⟨(R (R Z623 u5 5) u29 29),Z4133,(R (R Z623 u5 5) u29 29),(R (R Z623 u5 5) u29 29)⟩,Z1572,Z2372,Z3300⟩,⟨Z791,Z1758,Z2541,Z3661⟩⟩,⟨⟨⟨Z293,Z3959,Z293,Z293⟩,Z1125,Z2022,(R u120 Z2791 120)⟩,⟨⟨(R u74 Z486 74),Z4070,(R u74 Z486 74),(R u74 Z486 74)⟩,Z1369,(R Z2270 u124 124),(R u57 Z3110 57)⟩,⟨⟨(R u74 Z683 74),Z4157,(R u74 Z683 74),(R u74 Z683 74)⟩,(R u93 Z1595 93),Z2401,Z3351⟩,⟨(R u1 Z819 1),Z1822,(R Z2591 u122 122),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3902 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,Z917,(R u37 Z1873 37),Z2639⟩,⟨⟨Z334,(R Z4003 u22 22),Z334,Z334⟩,Z1177,(R u57 Z2083 57),Z2843⟩,⟨⟨Z526,Z4094,Z526,Z526⟩,(R u84 Z1434 84),Z2332,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u71 Z742 71),(R Z1658 u94 94),(R (R Z2457 u44 44) u176 176),Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3923,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z1008 84),(R u37 Z1906 37),(R u84 Z2683 84)⟩,⟨⟨(R u71 Z370 71),Z4022,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u84 Z1225 84),(R u74 Z2156 74),(R u120 Z2911 120)⟩,⟨⟨(R u74 Z574 74),Z4117,(R u74 Z574 74),(R u74 Z574 74)⟩,(R u30 Z1519 30),Z2356,Z3257⟩,⟨Z774,Z1729,Z2487,Z3604⟩⟩,⟨⟨⟨Z185,Z3945,Z185,Z185⟩,(R u93 Z1058 93),(R u101 Z1941 101),Z2753⟩,⟨⟨(R u74 Z472 74),Z4041,(R u74 Z472 74),(R u74 Z472 74)⟩,Z1288,Z2221,(R u121 Z2943 121)⟩,⟨⟨(R u93 Z637 93),Z4139,(R u93 Z637 93),(R u93 Z637 93)⟩,(R u93 Z1581 93),Z2376,(R u120 Z3310 120)⟩,⟨Z797,Z1763,Z2554,Z3668⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3965,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1135 7),Z2048,(R u120 Z2795 120)⟩,⟨⟨(R u74 Z490 74),Z4074,(R u74 Z490 74),(R u74 Z490 74)⟩,Z1385,(R Z2275 u124 124),(R u121 Z3132 121)⟩,⟨(R Z702 u94 94),Z1606,Z2411,Z3382⟩,⟨(R Z833 u145 145),(R (R Z1840 u44 44) u164 164),Z2600,Z3774⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
