import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506545) (lf 286725) (lf 286725)) (lf 11879653543) (lf 1925327) (lf 9224444023324234498218)) (node (node (lf 2214731789) (lf 116558702215196) (lf 2214731789) (lf 2214731789)) (lf 26941055115281) (lf 121510599237843) (lf 1859795)) (node (node (lf 1286173) (lf 13893107776) (lf 1286173) (lf 1286173)) (lf 68723839311917) (lf 105181121531399715726917660) (lf 3547567)) (node (lf 6644097059) (lf 17248559265) (lf 55531981545509) (lf 3227973))) (node (node (node (lf 4630683653) (lf 3506557) (lf 4630683653) (lf 4630683653)) (lf 102815948431523) (lf 14027432077) (lf 130307900350637)) (node (node (lf 1204243) (lf 123156577386536) (lf 1204243) (lf 1204243)) (lf 417811) (lf 188022394601542) (lf 8389615723)) (node (node (lf 103914386137229) (lf 15302418532) (lf 103914386137229) (lf 103914386137229)) (lf 106115557138605) (lf 139103053652125) (lf 3473689)) (node (lf 55528088969221) (lf 55530236715013) (lf 1892455) (lf 3178833))) (node (node (node (lf 1122313) (lf 1474695) (lf 1122313) (lf 1122313)) (lf 130304007577765) (lf 1958095) (lf 131407344877774)) (node (node (lf 117110136283283) (lf 126455380754476) (lf 117110136283283) (lf 117110136283283)) (lf 170428463464486) (lf 136903762026697) (lf 1711436585126035516)) (node (node (lf 14966579355) (lf 15033172047) (lf 14966579355) (lf 14966579355)) (lf 4362592315) (lf 53332689952801) (lf 3457321)) (node (lf 125905692565637) (lf 8412670172895966150788) (lf 57731273498665) (lf 3440987))) (node (node (node (lf 95118293082253) (lf 15435874311) (lf 95118293082253) (lf 95118293082253)) (lf 11879702699) (lf 6107603027) (lf 1657385142991847472)) (node (node (lf 1261056276323008520) (lf 105565599039546) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 105015911211163) (lf 9224371956933029675162) (lf 210014103650366)) (node (node (lf 87046201075363972919820304) (lf 126458870415456) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 105565935583390) (lf 1859683) (lf 3359035)) (node (lf 127005338427555) (lf 128107668906181) (lf 128108474212521) (lf 3539301)))) (node (node (node (node (lf 1204357) (lf 3424627) (lf 1204357) (lf 1204357)) (lf 1400875) (lf 1053962173398220994) (lf 68726792478821)) (node (node (lf 5435957257) (lf 16644276252) (lf 5435957257) (lf 5435957257)) (lf 35737416572945) (lf 117112149942421) (lf 16712130791)) (node (node (lf 33537319477261) (lf 126456722931776) (lf 33537319477261) (lf 33537319477261)) (lf 11658900734477227884572) (lf 139103053766869) (lf 3326221)) (node (lf 15235063971) (lf 581699) (lf 13134550210374361710628) (lf 3342663))) (node (node (node (lf 11074117765) (lf 3408255) (lf 11074117765) (lf 11074117765)) (lf 129205167055019) (lf 15906611405) (lf 130307497500845)) (node (node (lf 12013707411) (lf 138549740404776) (lf 12013707411) (lf 12013707411)) (lf 12148170915) (lf 6510288981) (lf 1007707)) (node (node (lf 8117414157133615939724) (lf 2031811) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472877) (lf 1826911) (lf 3391773)) (node (lf 125905424130211) (lf 97926681079912863791333380) (lf 13208364209916567371814) (lf 3375445))) (node (node (node (lf 4899086345) (lf 12886007872) (lf 4899086345) (lf 4899086345)) (lf 6936768500368374268044) (lf 5436448785) (lf 7449976913)) (node (node (lf 117110136283269) (lf 12886376512) (lf 117110136283269) (lf 117110136283269)) (lf 170428463464486) (lf 6376104027) (lf 139104127525053)) (node (node (lf 2214846493) (lf 15435874383) (lf 2214846493) (lf 2214846493)) (lf 4362592303) (lf 12986944728738332016672) (lf 3244331)) (node (lf 8412526037914533249156) (lf 927851487757353094) (lf 7047258185) (lf 3408225))) (node (node (node (lf 918820095555379332) (lf 16912449543) (lf 918820095555379332) (lf 918820095555379332)) (lf 11745452199) (lf 14698586323) (lf 1007667)) (node (node (lf 50031738724379) (lf 12482895930) (lf 50031738724379) (lf 50031738724379)) (lf 9224227824150620029082) (lf 68725718605909) (lf 141303956119745)) (node (node (lf 106113677893777) (lf 16644866148) (lf 106113677893777) (lf 106113677893777)) (lf 11806208975238779502624) (lf 7181492323) (lf 3195197)) (node (lf 26940786663461) (lf 8560226109437932765320) (lf 1925227) (lf 3457383)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 5436448781) (lf 7315693613)) (node (node (lf 10805715085) (lf 102265856147496) (lf 10805715085) (lf 10805715085)) (lf 97318524526761) (lf 990910679573217428) (lf 16712130777)) (node (node (lf 88521223397517) (lf 13423370312) (lf 88521223397517) (lf 88521223397517)) (lf 106115557187741) (lf 139103322218709) (lf 3260687)) (node (lf 15235113123) (lf 1630403) (lf 130307766132901) (lf 3457353))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 1695823) (lf 1067481769849749676)) (node (node (lf 1220629) (lf 11543273516) (lf 1220629) (lf 1220629)) (lf 12148170917) (lf 794713) (lf 16980598971)) (node (node (lf 6375612447) (lf 116561655005256) (lf 6375612447) (lf 6375612447)) (lf 139100905971869) (lf 6510338079) (lf 3359011)) (node (lf 99517413531813) (lf 117111478853765) (lf 9076870068535266394278) (lf 3539285))) (node (node (node (lf 900799099506311300) (lf 13422878792) (lf 900799099506311300) (lf 900799099506311300)) (lf 8707709974640019669132) (lf 101553310987325458780586000) (lf 7449747505)) (node (node (lf 10134634630) (lf 1474639) (lf 10134634630) (lf 10134634630)) (lf 16711688361) (lf 14832853203) (lf 1139548160517701820)) (node (node (lf 2214830097) (lf 16912449615) (lf 2214830097) (lf 2214830097)) (lf 516155) (lf 141302345441441) (lf 3457325)) (node (lf 3154452519) (lf 44535120437257) (lf 136904835916005) (lf 3514795))) (node (node (node (lf 1433745) (lf 12080873500) (lf 1433745) (lf 1433745)) (lf 16040452263) (lf 1744981) (lf 1666398938913718322)) (node (node (lf 102814874558611) (lf 125356808634426) (lf 102814874558611) (lf 102814874558611)) (lf 1548349) (lf 53332555767837) (lf 3227907)) (node (node (lf 864779649745649808) (lf 16913465468) (lf 864779649745649808) (lf 864779649745649808)) (lf 1441187619047604256) (lf 15504023779) (lf 3375425)) (node (lf 57727112241161) (lf 745549) (lf 109412288176133265261609002) (lf 3457387)))) (node (node (node (node (lf 873787397950718084) (lf 3391869) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736881380318601250) (lf 7315628109) (lf 68726792429645)) (node (node (lf 11879587985) (lf 109962437656616) (lf 11879587985) (lf 11879587985)) (lf 864788446912512144) (lf 6376071239) (lf 16712016089)) (node (node (lf 121506572230805) (lf 14228676692) (lf 121506572230805) (lf 121506572230805)) (lf 139100906021045) (lf 139103322218653) (lf 3490067)) (node (lf 55528088969251) (lf 46734412161093) (lf 1062977070778040484) (lf 3244363))) (node (node (node (lf 1122439) (lf 11275395112) (lf 1122439) (lf 1122439)) (lf 90673421238059478307602444) (lf 909391) (lf 909419)) (node (node (lf 5704491029) (lf 13892943916) (lf 5704491029) (lf 5704491029)) (lf 12685058197) (lf 5973385289) (lf 2072701)) (node (node (lf 10805829783) (lf 16644636744) (lf 10805829783) (lf 10805829783)) (lf 9298023808194401632412) (lf 123710025195679) (lf 3309863)) (node (lf 125906229469349) (lf 125907840311429) (lf 9076870067985174806694) (lf 3473751))) (node (node (node (lf 24740957888517) (lf 15033171975) (lf 24740957888517) (lf 24740957888517)) (lf 4228259887) (lf 941365585509941392) (lf 1657385143260479568)) (node (node (lf 153933775536136) (lf 15302295652) (lf 153933775536136) (lf 153933775536136)) (lf 1531963) (lf 16846151899) (lf 7449862207)) (node (node (lf 4362346513) (lf 126458065109076) (lf 4362346513) (lf 4362346513)) (lf 516127) (lf 9445746397716005191840) (lf 3424567)) (node (lf 88859811084653856798556166) (lf 114912455614661) (lf 136904835915945) (lf 3391845))) (node (node (node (lf 1695919) (lf 13087506460) (lf 1695919) (lf 1695919)) (lf 35737416622121) (lf 12544200349672429731860) (lf 2023603)) (node (node (lf 120409073901723) (lf 12885450816) (lf 120409073901723) (lf 120409073901723)) (lf 33539064438813) (lf 68725718556749) (lf 3326211)) (node (lf 1335331) (lf 141300197744801) (lf 15504007331) (lf 3506497)) (node (lf 10920940888539839889416) (lf 1679555) (lf 15906726059) (lf 3408241))))) (node (node (node (node (node (lf 286739) (lf 3539313) (lf 286739) (lf 286739)) (lf 11342749833) (lf 1794243) (lf 1941613)) (node (node (lf 5435957261) (lf 123155772080156) (lf 5435957261) (lf 5435957261)) (lf 3288703017) (lf 119311307530437) (lf 1859763)) (node (node (lf 18143888236565) (lf 116561118134336) (lf 18143888236565) (lf 18143888236565)) (lf 68723839311901) (lf 123709890978005) (lf 3383707)) (node (lf 87650737709102135901454371) (lf 9445602264933595480224) (lf 59930162274341) (lf 3342661))) (node (node (node (lf 9463472261) (lf 3539325) (lf 9463472261) (lf 9463472261)) (lf 129204227498147) (lf 14832738501) (lf 139104127639725)) (node (node (lf 1812111379) (lf 125355600674856) (lf 1812111379) (lf 1812111379)) (lf 3959840803) (lf 188022797303878) (lf 8389615707)) (node (node (lf 121506572181645) (lf 15435874371) (lf 121506572181645) (lf 121506572181645)) (lf 106115557138589) (lf 9298167940976811344076) (lf 3490073)) (node (lf 10773096719422698307588) (lf 55531042086981) (lf 61029808365639) (lf 3211601))) (node (node (node (lf 2751537157) (lf 12482723847) (lf 2751537157) (lf 2751537157)) (lf 103915460010125) (lf 1712209) (lf 131407344681134)) (node (node (lf 99516339626117) (lf 16644407340) (lf 99516339626117) (lf 99516339626117)) (lf 20804255794) (lf 136904298930377) (lf 141304224768221)) (node (node (lf 12819095703) (lf 15034081376) (lf 12819095703) (lf 12819095703)) (lf 4362592303) (lf 53332555735073) (lf 3506473)) (node (lf 125906229436549) (lf 1630279) (lf 7047274569) (lf 3277149))) (node (node (node (lf 95118293049477) (lf 15436144742) (lf 95118293049477) (lf 95118293049477)) (lf 11879702695) (lf 5704933395) (lf 1657384043480219696)) (node (node (lf 1269787) (lf 12482797626) (lf 1269787) (lf 1269787)) (lf 138001528610971) (lf 1810525) (lf 141304224751841)) (node (node (lf 106113677910173) (lf 16644833376) (lf 106113677910173) (lf 106113677910173)) (lf 105565935485086) (lf 6913040483) (lf 3391803)) (node (lf 783718705347707014) (lf 128107668971721) (lf 136904835670185) (lf 3359079)))) (node (node (node (node (lf 1335429) (lf 3506547) (lf 1335429) (lf 1335429)) (lf 25841543503907) (lf 1679437) (lf 59930565189677)) (node (node (lf 3288604689) (lf 138548935098396) (lf 3288604689) (lf 3288604689)) (lf 4362477609) (lf 119311307415701) (lf 16645021926)) (node (node (lf 51131384569877) (lf 16644571200) (lf 51131384569877) (lf 51131384569877)) (lf 11658900736126696652828) (lf 121510733455517) (lf 3162383)) (node (lf 11476983971) (lf 680003) (lf 13134568224772871192612) (lf 3375433))) (node (node (node (lf 13221601413) (lf 3441023) (lf 13221601413) (lf 13221601413)) (lf 129205167022243) (lf 14832738445) (lf 139104127393965)) (node (node (lf 14161191059) (lf 12081004588) (lf 14161191059) (lf 14161191059)) (lf 12148170899) (lf 5973385289) (lf 1007675)) (node (node (lf 8117414155484147122316) (lf 16912449603) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139101174472861) (lf 6510338139) (lf 3522847)) (node (lf 99517413499043) (lf 117111747322053) (lf 13208337187768711561254) (lf 3391829))) (node (node (node (lf 4899282953) (lf 1105987) (lf 4899282953) (lf 4899282953)) (lf 8707709976289488486564) (lf 6510223433) (lf 7449976881)) (node (node (lf 810733704834072708) (lf 1474627) (lf 810733704834072708) (lf 810733704834072708)) (lf 12953493673) (lf 6241869851) (lf 1153060609606910172)) (node (node (lf 4362346527) (lf 15436734566) (lf 4362346527) (lf 4362346527)) (lf 4362592287) (lf 12986944727638820388896) (lf 3309867)) (node (lf 1368103) (lf 1035941177349128326) (lf 7047258153) (lf 3440993))) (node (node (node (lf 918828891648401540) (lf 16912539772) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226795) (lf 14295916691) (lf 811091)) (node (node (lf 50029859659795) (lf 13893058618) (lf 50029859659795) (lf 50029859659795)) (lf 9224227824150619963546) (lf 68725718605853) (lf 141304157438144)) (node (node (lf 123705863938193) (lf 138553766936676) (lf 123705863938193) (lf 123705863938193)) (lf 1441187619047702576) (lf 6913024035) (lf 3277117)) (node (lf 57727112241189) (lf 8560262138234951729288) (lf 7449976939) (lf 3506535)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (lf 58827831861283) (lf 6241755205) (lf 8389501005)) (node (node (lf 14026940557) (lf 105564391079976) (lf 14026940557) (lf 14026940557)) (lf 106114751783085) (lf 972894631594852500) (lf 141303956185305)) (node (node (lf 121506840682651) (lf 1695811) (lf 121506840682651) (lf 121506840682651)) (lf 139101174472891) (lf 123709890928797) (lf 3293455)) (node (lf 8338730055520019054755) (lf 1728707) (lf 128108474179749) (lf 3490121))) (node (node (node (lf 73735) (lf 10469212167) (lf 73735) (lf 73735)) (lf 90673421238059478307651620) (lf 663631) (lf 1135037413930401964)) (node (node (lf 1946329107) (lf 13087637548) (lf 1946329107) (lf 1946329107)) (lf 12148170901) (lf 729161) (lf 16846250171)) (node (node (lf 6375596059) (lf 123158724870216) (lf 6375596059) (lf 6375596059)) (lf 139100905906333) (lf 778331) (lf 3309861)) (node (lf 95119098552453) (lf 125907571875973) (lf 8781695141208057757862) (lf 3359063))) (node (node (node (lf 900812293645844612) (lf 1695879) (lf 900812293645844612) (lf 900812293645844612)) (lf 8707709976289488437388) (lf 123709085556937) (lf 7315726417)) (node (node (lf 10604437638) (lf 1695924) (lf 10604437638) (lf 10604437638)) (lf 12886376616) (lf 16846135515) (lf 1153060608667254972)) (node (node (lf 4362346525) (lf 16913129596) (lf 4362346525) (lf 4362346525)) (lf 4228341807) (lf 141302345375905) (lf 3522861)) (node (lf 56628003282983) (lf 99135754527523827993837576) (lf 128108608659657) (lf 3539297))) (node (node (node (lf 1695889) (lf 102265050841116) (lf 1695889) (lf 1695889)) (lf 16040583343) (lf 51132995625029) (lf 2056439)) (node (node (lf 120407060603027) (lf 126456320278586) (lf 120407060603027) (lf 120407060603027)) (lf 35738222026797) (lf 68725987057741) (lf 3252619)) (node (lf 1008911880453079196) (lf 1441187618913386528) (lf 15772459235) (lf 3408193)) (node (lf 10920688686960707141640) (lf 876621) (lf 16040960235) (lf 3539307)))) (node (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (lf 96218878664867) (lf 14027432133) (lf 68726792429613)) (node (node (lf 14027071633) (lf 11274936360) (lf 14027071633) (lf 14027071633)) (lf 1466419) (lf 6376022087) (lf 1153058410315186392)) (node (node (lf 121506572230797) (lf 15033172035) (lf 121506572230797) (lf 121506572230797)) (lf 103916399599773) (lf 139103053717709) (lf 3375385)) (node (lf 55528357404707) (lf 55530505183301) (lf 1044961022799544484) (lf 3260747))) (node (node (node (lf 1237127) (lf 11543085063) (lf 1237127) (lf 1237127)) (lf 95119232770189) (lf 1712335) (lf 909415)) (node (node (lf 5704425477) (lf 116559775957036) (lf 5704425477) (lf 5704425477)) (lf 12148056213) (lf 6510288969) (lf 1711436586065690716)) (node (node (lf 12819112095) (lf 138551887888456) (lf 12819112095) (lf 12819112095)) (lf 9298023808193998979228) (lf 122610177917086) (lf 3375401)) (node (lf 125905424130181) (lf 125908377182341) (lf 1908841) (lf 3490135))) (node (node (node (lf 42334217805837) (lf 15033491552) (lf 42334217805837) (lf 42334217805837)) (lf 7449485359) (lf 1008921229322190992) (lf 1657385143260479536)) (node (node (lf 153937533730836) (lf 15436513382) (lf 153937533730836) (lf 153937533730836)) (lf 94905178124558541550665770) (lf 14967070875) (lf 210014909087838)) (node (node (lf 6509830161) (lf 16644735060) (lf 6509830161) (lf 6509830161)) (lf 106115691405487) (lf 9445746397716005126304) (lf 3473719)) (node (lf 96218610196643) (lf 119310502125765) (lf 128108608430249) (lf 3424613))) (node (node (node (lf 927837191354318982) (lf 109961632350236) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719401) (lf 12544182333624451366932) (lf 2056419)) (node (node (lf 120409073868947) (lf 13087801408) (lf 120409073868947) (lf 120409073868947)) (lf 68723570860077) (lf 68725718556701) (lf 3350935)) (node (lf 2617548835) (lf 12953559201) (lf 15772442787) (lf 3522881)) (node (lf 10920940892388331929608) (lf 1794253) (lf 16846282987) (lf 3441009))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359091) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15637749925) (lf 1925315) (lf 7315742821)) (node (node (lf 2214731785) (lf 125354795368476) (lf 2214731785) (lf 2214731785)) (lf 35737416605713) (lf 121510330785989) (lf 1728691)) (node (node (lf 33537319477269) (lf 123158187999296) (lf 33537319477269) (lf 33537319477269)) (lf 68723570745373) (lf 139103322218715) (lf 3178761)) (node (lf 11208532131) (lf 1597507) (lf 13134568226422340206660) (lf 3211591))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (lf 129205167038635) (lf 15906480325) (lf 139104127590605)) (node (node (lf 10109185075051814354963) (lf 126455112319016) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 3959840787) (lf 188022797254726) (lf 8389615675)) (node (node (lf 6936696433977169445004) (lf 15436636262) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139101174472885) (lf 9298167940976811278492) (lf 3522841)) (node (lf 95119098552483) (lf 55531042021381) (lf 61029808136231) (lf 3244369))) (node (node (node (lf 4899020805) (lf 12483354682) (lf 4899020805) (lf 4899020805)) (lf 130304812884133) (lf 5436448841) (lf 131407076245678)) (node (node (lf 117108525670533) (lf 138550008840236) (lf 117108525670533) (lf 117108525670533)) (lf 20804157478) (lf 136354006204616) (lf 139105067180253)) (node (node (lf 8191210140627843104918) (lf 15301640271) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362592287) (lf 12986944728738600517712) (lf 3522857)) (node (lf 6641602578041397330052) (lf 6912811079) (lf 7047274537) (lf 3318163))) (node (node (node (lf 112710479093893) (lf 2031623) (lf 112710479093893) (lf 112710479093893)) (lf 12819243183) (lf 745555) (lf 1007715)) (node (node (lf 32437673631771) (lf 13087752250) (lf 32437673631771) (lf 32437673631771)) (lf 7010609527555859234970) (lf 53332555817045) (lf 141304224751809)) (node (node (lf 123705863954589) (lf 138553498501216) (lf 123705863954589) (lf 123705863954589)) (lf 1581121) (lf 7181475939) (lf 3473723)) (node (lf 1035923583082487942) (lf 8560262142083443769540) (lf 1049465172316979368) (lf 3408231)))) (node (node (node (node (lf 1597573) (lf 3539315) (lf 1597573) (lf 1597573)) (lf 32438747504683) (lf 5436448837) (lf 8389501029)) (node (node (lf 5436088337) (lf 94569274638376) (lf 5436088337) (lf 5436088337)) (lf 3288670225) (lf 121510330671253) (lf 17249018103)) (node (node (lf 85837127663781805736230924) (lf 138551351017536) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115557187765) (lf 139103053766813) (lf 3211535)) (node (lf 12013854883) (lf 811075) (lf 13134568226422339960868) (lf 3408201))) (node (node (node (lf 11074183301) (lf 3473791) (lf 11074183301) (lf 11074183301)) (lf 1053937981860438178) (lf 15906480269) (lf 1135037413930598604)) (node (node (lf 14161240211) (lf 102266124582956) (lf 14161240211) (lf 14161240211)) (lf 12550824099) (lf 729173) (lf 16980599019)) (node (node (lf 8117414157133615890572) (lf 16913031292) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103915996946589) (lf 794719) (lf 3178785)) (node (lf 125905692565667) (lf 125907840344261) (lf 135805324288167) (lf 3424597))) (node (node (node (lf 79791760605864921497911300) (lf 1597575) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8707655931444491223180) (lf 5436416017) (lf 7449944145)) (node (node (lf 954848892909928580) (lf 1597620) (lf 954848892909928580) (lf 954848892909928580)) (lf 16711688373) (lf 6376087579) (lf 1153060609606910140)) (node (node (lf 6509830175) (lf 2031695) (lf 6509830175) (lf 6509830175)) (lf 4228341807) (lf 141302345490653) (lf 3326251)) (node (lf 2751782947) (lf 1646665) (lf 57731139051561) (lf 3473761))) (node (node (node (lf 9961593105864873607174) (lf 92369446043676) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452267) (lf 14698569875) (lf 811059)) (node (node (lf 10404368998033204142098) (lf 116560715481146) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9224218816401005428890) (lf 53332555767885) (lf 141303889002688)) (node (node (lf 123708011454621) (lf 16644882534) (lf 123708011454621) (lf 123708011454621)) (lf 1441187619047702560) (lf 7181459491) (lf 3326269)) (node (lf 26940786663433) (lf 8560262142083443769480) (lf 7449960547) (lf 3539303)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (lf 10994520702001000833058) (lf 7315497029) (lf 8389500973)) (node (node (lf 11879456905) (lf 11274838056) (lf 11879456905) (lf 11879456905)) (lf 97318390276241) (lf 990909030104334484) (lf 17249018089)) (node (node (lf 86322065875085) (lf 1695939) (lf 86322065875085) (lf 86322065875085)) (lf 103916399665325) (lf 139103322218701) (lf 3326223)) (node (lf 1351717) (lf 1859779) (lf 130307497435301) (lf 3539273))) (node (node (node (lf 319495) (lf 10470088732) (lf 319495) (lf 319495)) (lf 90673421184014633310388236) (lf 647239) (lf 1135037413527748780)) (node (node (lf 5704425491) (lf 109962706092076) (lf 5704425491) (lf 5704425491)) (lf 99517816152213) (lf 53332287332425) (lf 16846119099)) (node (node (lf 10551960982613844549658) (lf 125357748158536) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 7084401006900703232156) (lf 6376087583) (lf 3211559)) (node (lf 125905692598437) (lf 125908377247941) (lf 9076843046387410583718) (lf 3408215))) (node (node (node (lf 24740152582149) (lf 14227767303) (lf 24740152582149) (lf 24740152582149)) (lf 1433647) (lf 123709085524113) (lf 7315529777)) (node (node (lf 2214764553) (lf 14228553812) (lf 2214764553) (lf 2214764553)) (lf 16644473000) (lf 14832853147) (lf 8255299679)) (node (node (lf 6509830173) (lf 123159530176596) (lf 6509830173) (lf 6509830173)) (lf 4228341791) (lf 9445746397716005191888) (lf 3359031)) (node (lf 6912548903) (lf 99135754527527676485877768) (lf 128108608659625) (lf 3342691))) (node (node (node (lf 1433759) (lf 105563585773596) (lf 1433759) (lf 1433759)) (lf 8781505959783715651750) (lf 51132995510293) (lf 2023651)) (node (node (lf 120409073885339) (lf 16644522042) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026781) (lf 53332555702301) (lf 3285391)) (node (lf 1008911880453079184) (lf 12953575585) (lf 15369789603) (lf 3440961)) (node (lf 10920940892388331929636) (lf 12175328519692063703106) (lf 15906726115) (lf 3285391)))) (node (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (lf 102816082665643) (lf 14832771277) (lf 59930162339885)) (node (node (lf 14027202705) (lf 13892911144) (lf 14027202705) (lf 14027202705)) (lf 483379) (lf 1540282755513466950) (lf 2056315)) (node (node (lf 88521223348365) (lf 15033983072) (lf 88521223348365) (lf 88521223348365)) (lf 139100906021037) (lf 121510330736797) (lf 3408153)) (node (lf 24741763391493) (lf 55531042054213) (lf 1062975421309026468) (lf 3293515))) (node (node (node (lf 1368199) (lf 11543830572) (lf 1368199) (lf 1368199)) (lf 130303739125925) (lf 1695943) (lf 7449927727)) (node (node (lf 99516339626131) (lf 123156845821996) (lf 99516339626131) (lf 99516339626131)) (lf 846776247694688404) (lf 123709622493385) (lf 1711436586065690684)) (node (node (lf 14966595743) (lf 14227767375) (lf 14966595743) (lf 14966595743)) (lf 1564735) (lf 1843297) (lf 3408169)) (node (lf 99517413499013) (lf 7822338331541218279556) (lf 7047274597) (lf 3539287))) (node (node (node (lf 9887797112474236461060) (lf 15301640199) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7449468967) (lf 1728595) (lf 13577299093589848621104)) (node (node (lf 153937533632520) (lf 2031796) (lf 153937533632520) (lf 153937533632520)) (lf 94905178124558541550665754) (lf 14698569883) (lf 210014909087806)) (node (node (lf 6510092321) (lf 138552693194836) (lf 6510092321) (lf 6510092321)) (lf 106115691405471) (lf 9445746397715736690848) (lf 3506487)) (node (lf 127004935774371) (lf 128107132035271) (lf 136904835899593) (lf 3457381))) (node (node (node (lf 1187857) (lf 10469629980) (lf 1187857) (lf 1187857)) (lf 4362477615) (lf 12544200348022960848916) (lf 2056403)) (node (node (lf 981871590655615122) (lf 109964048269376) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570860061) (lf 68725718491165) (lf 3449251)) (node (lf 2885984291) (lf 17248559293) (lf 8634112179769926238370) (lf 3547567)) (node (lf 10920940892388331913224) (lf 1925325) (lf 16040943787) (lf 3457393))))) (node (node (node (node (node (lf 1106053) (lf 3391859) (lf 1106053) (lf 1106053)) (lf 8560081976655523119240) (lf 1925339) (lf 8389501035)) (node (node (lf 3288473609) (lf 126454307012636) (lf 3288473609) (lf 3288473609)) (lf 4362477613) (lf 121510330785941) (lf 1126035161941164210)) (node (node (lf 51129505521685) (lf 125357211287616) (lf 51129505521685) (lf 51129505521685)) (lf 11658900736126696767516) (lf 123709890977949) (lf 3178765)) (node (lf 11476967587) (lf 565315) (lf 13134568226422340206628) (lf 3227975))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (lf 102816082649251) (lf 13758931085) (lf 139104127590573)) (node (node (lf 10403094675) (lf 16644374568) (lf 10403094675) (lf 10403094675)) (lf 12550840499) (lf 1777753) (lf 1007723)) (node (node (lf 8117414157133615939732) (lf 2031683) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557073053) (lf 9298154428528259072156) (lf 3277083)) (node (lf 99517145063587) (lf 97926090784102505085681668) (lf 13208364209916567371846) (lf 3293521))) (node (node (node (lf 2751602697) (lf 12885426183) (lf 2751602697) (lf 2751602697)) (lf 130303739076749) (lf 6510223437) (lf 7449976937)) (node (node (lf 117110136348821) (lf 12483723322) (lf 117110136348821) (lf 117110136348821)) (lf 20804255782) (lf 1794139) (lf 141304224522429)) (node (node (lf 1318945) (lf 15302516836) (lf 1318945) (lf 1318945)) (lf 532543) (lf 12986944728738600517664) (lf 3195179)) (node (lf 8412490009117514285188) (lf 98531217785703672605851654) (lf 57731273269289) (lf 3375457))) (node (node (node (lf 112711552966797) (lf 2031751) (lf 112711552966797) (lf 112711552966797)) (lf 16040468655) (lf 679955) (lf 1007699)) (node (node (lf 32437539397651) (lf 109963645616186) (lf 32437539397651) (lf 32437539397651)) (lf 9224227824150620029098) (lf 68725987057755) (lf 141304224555201)) (node (node (lf 123708011454623) (lf 126459138850916) (lf 123708011454623) (lf 123708011454623)) (lf 35738356260897) (lf 6778806307) (lf 3522875)) (node (lf 1384489) (lf 7969930299079227113608) (lf 1117020815994978472) (lf 3424615)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 32438613270563) (lf 6241787981) (lf 7315693645)) (node (node (lf 5436219409) (lf 12080971816) (lf 5436219409) (lf 5436219409)) (lf 4362477585) (lf 990910679573217476) (lf 16712130793)) (node (node (lf 88521223397525) (lf 13422362691) (lf 88521223397525) (lf 88521223397525)) (lf 106115557187757) (lf 123709890928845) (lf 3244303)) (node (lf 15235080355) (lf 1614019) (lf 130307766132933) (lf 3424585))) (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (lf 1053944579064422562) (lf 8707854109071898083468) (lf 1135037413930598572)) (node (node (lf 7748434236364146507923) (lf 105564659515436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824083) (lf 6510288969) (lf 16980599003)) (node (node (lf 4228128799) (lf 13893173320) (lf 4228128799) (lf 4228128799)) (lf 139100905971885) (lf 6510338079) (lf 3326241)) (node (lf 125906229436579) (lf 125908377215173) (lf 9076870068535266394310) (lf 3473749))) (node (node (node (lf 756683911430455428) (lf 13422362631) (lf 756683911430455428) (lf 756683911430455428)) (lf 8707709976289488486540) (lf 6510223377) (lf 7449944113)) (node (node (lf 954862087049461892) (lf 13423247432) (lf 954862087049461892) (lf 954862087049461892)) (lf 16711590057) (lf 104576584825608357357961242) (lf 1153060609606779068)) (node (node (lf 53330676293663) (lf 2031823) (lf 53330676293663) (lf 53330676293663)) (lf 4228341791) (lf 141302345474257) (lf 3391789)) (node (lf 56627600613411) (lf 44535120453641) (lf 7047028777) (lf 3490145))) (node (node (node (lf 1302673) (lf 94568469331996) (lf 1302673) (lf 1302673)) (lf 12819226791) (lf 981901281160872082) (lf 679987)) (node (node (lf 102815008792731) (lf 123157785346106) (lf 102815008792731) (lf 102815008792731)) (lf 9224227823600260169882) (lf 68725987057749) (lf 3195139)) (node (node (lf 123708011454609) (lf 138553901154406) (lf 123708011454609) (lf 123708011454609)) (lf 11806208975238779502624) (lf 106993846205060452603936802) (lf 3350935)) (node (lf 57727649128487) (lf 8560262142083443753096) (lf 7449960491) (lf 3391851)))) (node (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (lf 10994736874783114616866) (lf 5167947789) (lf 7315497005)) (node (node (lf 14026940553) (lf 13087604776) (lf 14026940553) (lf 14026940553)) (lf 106114751766673) (lf 990910679573102740) (lf 17249018073)) (node (node (lf 103914386186389) (lf 14227767363) (lf 103914386186389) (lf 103914386186389)) (lf 103916399665309) (lf 123709890863261) (lf 3358995)) (node (lf 24741763391523) (lf 1613893) (lf 1062977070778040516) (lf 3195211))) (node (node (node (lf 581639) (lf 11274616839) (lf 581639) (lf 581639)) (lf 90673421238059478307651596) (lf 778319) (lf 1957999)) (node (node (lf 1946329093) (lf 11543371820) (lf 1946329093) (lf 1946329093)) (lf 12685058213) (lf 6510288981) (lf 1135045110511911098)) (node (node (lf 10805829787) (lf 126457259802696) (lf 10805829787) (lf 10805829787)) (lf 9298023808194401697964) (lf 778271) (lf 3227943)) (node (lf 99517145063557) (lf 117111747289221) (lf 9076870068535266164902) (lf 3424599))) (node (node (node (lf 24740957921293) (lf 14228185172) (lf 24740957921293) (lf 24740957921293)) (lf 3288719399) (lf 1008921229322191048) (lf 7047094321)) (node (node (lf 5972959241) (lf 15033860192) (lf 5972959241) (lf 5972959241)) (lf 16644571304) (lf 14967070931) (lf 8255299647)) (node (node (lf 53330676293661) (lf 125358553464916) (lf 53330676293661) (lf 53330676293661)) (lf 516143) (lf 8302034753247350751392) (lf 3408183)) (node (lf 6912598055) (lf 99135754527527676485861384) (lf 136904835915977) (lf 3375461))) (node (node (node (lf 1695903) (lf 10469531676) (lf 1695903) (lf 1695903)) (lf 1450033) (lf 12544200349672429731908) (lf 2023635)) (node (node (lf 102815008776339) (lf 138550948364346) (lf 102815008776339) (lf 102815008776339)) (lf 68723839311931) (lf 68725987057693) (lf 3293443)) (node (lf 1008911880453062800) (lf 17248559295) (lf 15772475619) (lf 3473729)) (node (lf 89464347790445215167578120) (lf 1695949) (lf 16846266603) (lf 3375473)))) (node (node (node (node (lf 4630618117) (lf 3473789) (lf 4630618117) (lf 4630618117)) (lf 129204361732267) (lf 15906513101) (lf 139104127639781)) (node (node (lf 7674638256168252833928) (lf 116559507521576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 417827) (lf 188022797303890) (lf 1024123)) (node (node (lf 103914654638229) (lf 15301640259) (lf 103914654638229) (lf 103914654638229)) (lf 139100906021021) (lf 139103053717661) (lf 3424537)) (node (lf 55528357437477) (lf 46734143692805) (lf 1062977070777794724) (lf 3342667))) (node (node (node (lf 1630343) (lf 1474567) (lf 1630343) (lf 1630343)) (lf 130303739125901) (lf 1827023) (lf 909359)) (node (node (lf 117108525670547) (lf 125355869110316) (lf 117108525670547) (lf 117108525670547)) (lf 4228276263) (lf 136904298930389) (lf 1711436586065559612)) (node (node (lf 12819095707) (lf 14228774996) (lf 12819095707) (lf 12819095707)) (lf 4362592315) (lf 53332690051153) (lf 3424553)) (node (lf 125906229502117) (lf 8412634141899923931268) (lf 57731273498697) (lf 3359067))) (node (node (node (lf 86321394720901) (lf 15301927012) (lf 86321394720901) (lf 86321394720901)) (lf 7449600047) (lf 696403) (lf 1657385143260282928)) (node (node (lf 153937533730824) (lf 16912908412) (lf 153937533730824) (lf 153937533730824)) (lf 94905178124557991190806554) (lf 16846119067) (lf 210014908956734)) (node (node (lf 53330676293649) (lf 125359358771296) (lf 53330676293649) (lf 53330676293649)) (lf 105565935583406) (lf 9445746396616225063072) (lf 3522871)) (node (lf 127005338443943) (lf 128107132035269) (lf 136904835899561) (lf 3506533))) (node (node (node (lf 1140957193) (lf 13892812828) (lf 1140957193) (lf 1140957193)) (lf 35737416605737) (lf 12544200349672429617172) (lf 2056371)) (node (node (lf 981886983952621714) (lf 12885549120) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738221912093) (lf 105180088500219139439820828) (lf 3482023)) (node (lf 2886000675) (lf 17248559281) (lf 1876069) (lf 3178821)) (node (lf 11342766245) (lf 1794255) (lf 15772442795) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27ca396c72d00d92c5e31b85b88e5b1c2c409872c962b06d42cf47f5887e10ec2ae47118d3e1afa175c7f50e210b96175867f05c92c4e26984d505d12c4629688ee87830e3c1e045278202149a587c33d05cd2c3622f8478961718dc36e4b0988be1282583c44b0cc52c162b885ae960717f41164b01834a08841244aff8442064a57ec69f0dbd1e06407878095f7055424f87b78a8e1bf637e87b68f3f1e7c1fa4af9854e0c5415e4af7953a0dca548c5630b822a44560858695eb180c3684af38a2612f424b4af189262bbe34282bc95db1f2c2a54a1f88be12ac1ce847b143e1612575c4ef08f12ba619f8369853a0da4573c9a105852b963338478952f0bdc54b4abf873a2afa571c7b30e752b86534847895bf1af44f0866295bb0a5c149807a945316143eeca290fb92b1e25d8ac6955712ec55547258c1a1af238fc8110e3d1c0638087248e1b1c340364adb878a2b662b185a695af19f42af841b091d262e0a080fe8e071c0c4c54ad58eea1d6454c4ad38bae1a6a3a0c06704a11bfe37f87408f4301b43d088130e15107620f841d0da52b4633d86950b31266e4cd81fc8e7f204439f4acf837e0af2566c4270b392b2e05c8aaa9593279c2a5499b93361cfa563c44b0a952ad617a8ab48f331e641fa4ab582a60db2507ca0f15692b16145804b03fa03844ddc7410ffe1c823d5c9bb0f552b0e2c68ac18fb21cf255fc5630b092af61ce85c90b192aee25b815d01b52ae62c4866b08f52ad625a8ab4956f0e745094ab5873a11fa555c15515552ace3398ab189862abe2ee869a955b12e4555c04b01c12aa619486e50da52a9e3128598954b0ed42ce419d833a07f2551c2f306d51e6e3e186f587ea1bd43cd4aa180ce094a391c7d10e45265633d8573132a1b2a54fc3b30b352a764cd871e9537173c22583d4953307541604a478d4a0d4452386bc952f1a9419f86bd152b26ac1b54a938b0e199435e4a918b8207540fa49bd8cd226f24f4c15d13d21af2544c50915112a3e28884bf092d1ece41387b2951b029c26a80fc9517026403d4a8988d21252543c3250d9d2a162b883af0ba6166a541c1bb0776166a540c34706d526e64dc876094ff11a42474a7d8ae6165a53dc3ab091d29e631d852d0dc129de1e585db079129d634f86bc94e717cc321827304da0b9a0bbc3470c7617144c1417382e601bc0bb4a71810e02141b84a6f88be127a536c6ab05b529ae33486de94d320743d6c8110f59299e1a882c294cb19a435f4a63875e165a530c46109d211f252fc63b0cb1297633d86d094b715d42cc47978f2e0fd252cc31505d1295e4b28301117929560e5819294a708841764a5186c60ba2510c35b1441290629686de82770ba4176813b1481293e148807a949b0c7c3674a4b8d021242524c51f06561b3a523c6df13ae205a4fbc4ef0a951f8e4fb87e2948b08841254a43868e0dc2520c26b00f528fe31d85a8947b15c42cb4a3b865e28e60d582bc946f06fc51ac6270b311ca640d8728827b15542af813d02e128ce21284230d9528c634f861b0d7928be35286be945b1a241e54a2b8cea16623a8c2390ea21af2514c7ff103d289e1d7859a83b7069414881db040d28961c7839107d5288e124824b085a01a2510c35d00f5287e3ee87ff0f5d2876132813b00f5286e33187ab10361fe23a8c81f0ffe1d4250cc7f90fb3206c3ec4a1788d2124250ac3ed07d6106c1e046fd8dfa1f2a509c45f08f51d3e40d874e942303045024a0f8a9627964f287aa941b189c3664747902a1d1a29cc53909c1282e340859a941319fc368491992320062503c3af0b2e1a042474a0588d602ba3edc8110fb5239647288450031280e46488df0dca23724dec9bd06d5280634485d10d350dbe412836e93ff1b6c4fec9d70f8d27ee296849e93f3267c39d49f7904e1fda4fac3510dbd1d563aa88270e3527ce03683f50e1a20543cb44838d02120c2cd49f18a2612424f5c4bf13d527be35889ed8a3e1b3a4f5c511092127a64d5837293cf1de43e7c7d10f9d206640c89e590361f224f1c5bb13a127864d487f893bf1ddc37f87fd13a127764eb87f6937b1b74412c9bd10491f9e40887e68ebf1c043af49db89e2055c2a349d98fae275e413882493ab1f9c408882a93a71ac434349d18c76196a4e7c52d0a8d27360a983729397147c36849c990561d664088758938f20ac4e2c8110f6d270e23486868cbb180c221865c938307542d449bf82ba0dc24dec8270ee126ee40d871c9373209c40b480589f61afa382c8050ce10136036804d0e16204c38249b7818e0af24dac317057926ce2d4866d05891c5627186ba8df701b437d87149363018403d49af89ee151a4d6c36d13571dcc4d4c81b1031269e2368686934b158c0cf81d50b0e16a43eb89a3904e1f8a4d0c771133f209c3aa499d8012004c0e3499b90221dd2379c00500da1bbc40a870c8de3001437986f093331ffc3ee477b8e021dea4cbc81b0f55265628285150811264e00283f50de2203c3cc49918a221b2a4c7c3250d99263635286bc93171d54161498982d6059403d4987864e05b41c1498591ce23c4476839d08ed10162028018930707542d489818cda0b024bfc4b1094125f60eb863d0b5125ee24f89798cde0b0a27ac44709ea152a4bbc3af091d25d647a88c305e60cfc4b9c28706d5) (ReplayFast.packedGroup 6 0x1f3c5cf4ba3915a23bc13f815d068e2e861b88771133e275c1618b1114d52e7e25b804b0b9e112c55683d708ea152a5cec29d05852e6e5ca8b9996aa1dc25cbc5cf0c06198a5cacaa3117a2e4e0ae828b06e12e4602585cf05162af456081fc954709fc5514b59853a0d1c1614b47853a0bcc19f827f168d2cfe2568b3e968b2dbc27884a7168929ce0aa84f1096e2d645394b8f8d9e1b4c35686af0c562dc25c6ca9913f207d2573c29d067e2b9c1b64b818eea1c7c5bd4b7786ca2ddc16b8b8110e623dc4638153065e2e245c5c6e311de12dc278834705160dc43bc87cf1622151a5c4c6cf0da61ab4357862b170f005c00a88e497030a7419f8b4310e2222c1978b810dc62e16441815d05162e0e573837097031b3c36986ad0d5e18ac5bfc017002a1fa25becab5053a2b9a5bdc0b901b52de62eb893a96ef23b45a1888096eb012c25d8a9a96e71b3c36986ad0d5e18ac408c01710212d361668892968b117c5a2492d96c2129c5b1892d0986117c5a684f1168b14b457d492d8172129c5a2434d869a24b25b8c017002a1ff25b7c6e50dc624125b6c2cd114d083610686f296d71ea43e3847f0a960e5c22183ee96d318ec4d2c61113492d9e0cf8a9096cb012c5ab4b6390e20b3443a4b6191c22d7e16688c696bb243416688de96b71d743dd84a0968b2d5438d80dd00962d12555c0b90dca1b8c47e890509e205545558b5988962bb638f8aec96af037438d8b55933e28b25a9c2830cc52d463318b4f8e7e1fea5a6c8d716970b344824b4591fa0b344674a6794ce2ce42568b4496732ce443782f310e52d165a2886f10e621b413f8b49853a0cfc5a3cae706d52d165a28b4311212d1659f88ad16870a7419f8b4195ce2ad259fc153017209fc5988372967b17442b88b3b8b36166421283bc96730bd417f88ac966f0cfc55a80b902a62cc259ac20f14d92cce599833f115a239c13f804b06e62a740704b3386da2cc63ba871f01b5299e47688d514ce256a58dc19f03f9299e45d8a67113d2c4e166890295970be45024a6791020be41668903140b054c13f8ae8925b0a74494c1d10581249644d88950de5248618d80610491247633e8490923308845918016922b0abc58d801492230abc589851d01e2005435982e891f7115404f44e18d6a1382466c2af055a100a459c8791642093c44bc427092921e621484250929218e35a881305d114e623486b501f2140c29c4857861e0a4c14b8848909b0abc502484b8c1a228a424ca2100f603bc172483d8d821af427584fd0d421e6240ac4d50d6a205441ac2ad05d9209e33e849290371a1424a48158d6a100c40982af05d916ce2d986750b6d204e07d840290230054404480f871e1252406c21d04420f1c03d480b802a1fca00cc85b00311ffe43587fe8ffb219c3fe47f390921fca3f8c8410fe1202642b89188fdf218c3f747e9906a1fa23eac85f0fa91f4641c87d08f8b20f43e247a790a21e9a403c43d14cd10264298408872300fc1c8438590960e123b7c2731595116e21e845a879710f41e543c9887a0f221e3c8530edd0e2621a8389078d10264268408802f005c204400d801a102200ac0150811006648e80188fff24b400c47fd925200623f9c8fb00311fc646680188fdf249400c47e990f200623eac92100311f4644b80188f8b22cc00c47a7922200623b7c9150031100e201801887230e4400c4385870a00621c9c39300310fe61fc8018871f0e3c00c4395872a006237cc76f0df11db63b7876c8e9b1dbc3a6472f8ede1cba384c76f0e110fd63e283f480db1f1403640058f8a00123cbc7c50f4d1cde40787368f0f203c3c3477d902a1e5a377c8150ddd1da640a87688e17204c38541358efa04d23a2c77d0e891d4e3be87528e632044398478f90221e3a395c81b0e551c5e40d87168ec7206c3b1470f8fa21c3a3ddc7d10f751e4e3e887928e331ffc38c47c18ffe1ff23dfc7ff0fd11e463ff87908e27209c3894183904e060a052c827014919c640586708f3b20343384731901219c2395c8070ce117c63f985f08e331fc42f847178fde17c22b7c7d50add133e3e084ce8e271efc26743f58f3a0fd20c1c731030504d63958134814b1c5c052470f8e320292036c71300d91c2e385806c8def1c3c03640058dee001237cc6f900092b2e2f98642958b173c5624a73896a2b2a512c44114e528565128a14934b17044d2404d8066013256bc4ad14dd29de2878ad6932b0e544ca4a67872229da51dc2a9147528b614e8a6683b300d40ec456f871a15ba1d4c38707510e9e1c383a6878f00dc1e344518866114222dc39114590ef61c783bc809f00e402740518072014222cc43b08b1115e21d845a81a710ec22b403b8076034a0f2c03d03c9078e01e81e288df0e4c23743bf871e0efa320c4410c81190e22086428c8b1104322457d872a15f229dc43f0a750f2e1c883ca87930e441e440d180760342029c03900a52c0e1368b02951b04645464b2f8c762cb62b185a885d70bac03646ef8dde0012595c1d503f12ca6111824a8ecf1df43b34761904e1d8250ec09914392c9e2ba81928e0b209c3824b2584420b9a591c6b305cd0d86111819286bf0d8403a835e85c30b84124400381da000c10b4b21885210ac1274b1f95c21afa58ec6810cfa180258dc6b3044a0b9a58cc5370a66)) (q (ReplayFast.packedGroup 6 0x165a5fcc58703ea15840e585b097ef01d4037829897eb277432d4bf38d5a187c3684bf1856e16625f7c34115452046006881097db0d0455a4beb976a25625f4c3310d9d2f9e369860313a12dae4808b6a97cb23f42eb890897c7117c5e24b7f801a2dfa5f0c03301b92f7e1e18bdd8c6e16ba5edc77113ae1b825ecc34906961bda5ebc37317ab1dc44eb817c97a7189430f8b8991a62e225e8c19f0b0d2f3e0ae815311050c2e46986cf0d5e1ab436980650c560c2a5e6c28b02ba2e7c1b84bcb932e2f125e4c45f096e2aec24f8bc78f661c6a400c7cf10012f1625b80b909e211e25e1c5710ba216625e0c013001603325dfc6ab00052e7e3bc87cf0eea1e3c38f8b9e977b16bc2da82710c852eee36d89c709392ee627284ed0f3d2ede31b865a976b1aac1a08bb386d620940014bb18fb21fe44e84b5d8c721df2001c63b0db90006000800316ba25c25d7c6f70f0e0e225d6c78f0ff5000e000800316c223d25c3c00d170d2eae25b8ba782aa036a5d2c4a709721a6c2eb88e69747175c2d840038002000c1a8890b174a23745ac89630d56253c14e83250d9e1b4c35686af16e2107c2ad852917452dc60068b70971f253c0328b8e974b242c3738b5912c52e8e5cb86de974314ac29889f29737011c0ad80e0972f20c43af82c2972b012c2e781fc97271c6c06d40038002000a5c5c28100ae08e25c2c75705852dce49f832900ca2dca5c0c4b702aa2dea5a2c00d174d24b6231847880070d440018b85059a23545a2829d0d562d6446b82c3059a22ac141875b0eb21f0441586df0a5215642ad892d0986110c1958b81119d2e2600b8015001a1fc25c2c00316b224145a2829d0d56240c16188af050623243ad87590f8220ac36f85290ab2156c49684c308860cc447e8b81972e1b4a5b5c017002a00343f94b45853a2d145b74b59853a2d1635582c315571d644158a4080072aac1a8800295572324501880b91a60ca455486cf00ca188c31586af0617005c00a87f0800708c418586e50006240a185c32f059a028e36786af0da618ac311890100ca005c40540038dca2dbc25b86ab0616000c555829d0d562d1c47f88f9108e0b0c35584b7053a1d5c3ae875917021d8c391882b0e4e0b7436f8133099a028a001c29d0d562d1c47f884702aa05340ad82eb00da1c9c3a582c30d561d5c3ac876310560b7453686df0dba13342f7800286170a7437286ab168e2dbc25b88ff108e2d645c2830b15572aac05c8b4509e22d5c0208a2d133e1d645b5882b0bae1b7431d8908970b0a743558b47096e23fc47c88470ed60b0c5c0c75d0eb21f3c41586df0dba14c4295863905d61bd422784ed0a952d660aa814d02b60c2c3b4870c968f074431f82c113921b72000c00114cf0d9416b43a9818602f43fe402391d60ea2000c02311ee237c0008b471189085e3088abc80030cfc14e8a6712ba000419f829d042e0b0c253832d12ba1d7439187bb16b22594261893b15ae012c06e85290162156c096806100ce11625acc99f0ee20cfc5c9421780020cfc14e82c30eb220ac19f86ab042e1b7c4b285290ab1299e5a0888a80031a5c118800116b11dfe1b283f18a7a1baa000c7591056267c3b8875d0f761d6c3c886ff0eae265c3b1833f12a224ac43486ab0dba1b7c294821712ca155c221828b0c7e18ec31c837102960564385806d0df61dfc3a5878900021e7c256845f09420e2402585cf07320f5a10bc759105605f619f805f8d562902011c02300be0ccc0be88eb042e0ea60328b88842f1b8c477815d068e0a2c5d0417d8666299c371833f053a08c4161833f0eae1d6c3ae899f0eb21d8c4cb86ff0f221eec3b8882b17020cfc35586dd0dbe2e4c0be40a381da028c06d417d88721aac19f885912360a2c31f863b0c720dc40a581590e1601b437d877f0e961e24000879f095a117c25083890096173c1cc844507ad000614e83f10992133416f8217000207340be81f303ea012c06b80d50b960ea423f4b81972625525bbc44713e5299e36786d30d3a1ab435786030c56189c5bb806514cd2dde19f843f0876156c1458943167f057459bcb9906e1299e19f8015002e1f5414585cb173a1d6c4cf87590f821dc4415866306e21b7c221815d0a52156c00c405f8046017c43988eb11da231c0a98b77065e2e2c032445797020dc202fc05f0dc60cfc14e8b431709017e19f829d0046017c253845716ee01941978b4110e1115e49f8b3710fd017e011836500be2ddc032832f05a5019636786d30d5a1abc315800c80bf24fc43f87f5128612dc59b402394ce2cfc01188c70662030c0968029057a19fc36786e31745008e19f8b47117622ac19880c3025a017c0328029004600ac15e867f0d9e1b8c34b8695117a115c5ca83ef02ba2e9259fcb39173621cc4568b3f11d92ea63448ad297370cfc14e8b47168221ba533ca6717360fdc039807707fe234c0358331025a04a405e80fe97372e6c45688c7068e09fc5d486e311de05745d04ba9866209fc36786d30d3a1ab43578b87083e10b40968129017a03fc0a0855b11de05741b8877113ae2c4436f4b9b86ca2e6c19882d297370cfc5d486e317352e7e0ae8b9e97530cfc36786d30d3a1ab43578b59133e1d643b8882b15461b7c2948ba7083e156c5ca4ba7802a005c3e24ba5916a1dd43bc871f0f1e) (ReplayFast.packedGroup 6 0x23ac2848ce293432a644d0837099a71714145863b19a533de3dd87ea95ef2bdc64e4cf591d633d435786ad19d62e1c28a86d299eb1b3c366850519d533ce28886e30d9d33c62e6804b137707f44dd80de99df2fd465648018a96200433147cd8f221f32676c28b172933ae475861f0c4a2e1a674c2cd11c1339e2b885b49337266c1b94ce58d0a1242671c51b170d338624a85950da1337e17b88c699bb1f043bb4ae1817213ec5708c7699b7267c1604cd98e3e0382592c2ad1649335e15780f105d1326e1618c9b15ad33561a386e099a707541a383710b521efc3bb4cd18e361ecc667c4b9078a2c224bec28b03aa1c6c390899f13461bfc4be81fb008e0b141638cbb068a1c3251fc9a3147d33364cf89a302ed332e0a980b91962284a664c15509e212dc6588b0c998f1efc3ad4cc5891e1244661c02f077d33064138423123932fe33486dc98f7182c63d4cbd8456064a65dc29f05421bba65cc3af0b362d8634084928f6f12dc3db8ad6930b26145b04cb7864621ca65ac6db18db277432c4985930a31b44774c8b94ea27864f0865a98db0a2c2dd86950d3215642af8443173e1cec3fb86630c1a23c42ee85d111ce23cc02581d503f52e7e29489d7155b1a7c1a386de930b23b425b84ef02ba2e7c1788301118e22b44c288f10bba06fc4738c6d08962bb45564a1b8e3e1f2a4c2c8ed173e231c18088ad05e213bc25b828b0b7615fc3068c8b0cce32d447985d711ce26142258a1a996b18340ae84b705162a440ca8c6d190e32c63d8870101b52e7e0ae84ef05162e7c1b988e70ee617744d488f10c1a1b02645cc8b196232ce47385d711e532c63068301115a231c178815d09de12dc14586bb10462a44380819518da036a657cca90c36266440f86bc995b14b436d4cab8f66275c24e8bdf0db5320e05c84fb190631da654c61b17a1329e34485b50b5e329613881e2994711ec650c7ab01b9327e1ce85cd0b0a19ac23b4c9d8172054c5564adf8c2a0a0c56f4c9b8f761d724ffc9ff0a89326625684ef0d76205c646c7b3191931f644380c318f9284e2568a12992f0cb405e82bc992b12dc2778c830d75324e2198435184a2eb41ea4c918f221eba4e6c28b1399323e15582a90ff92c362568b0c93ef12dc227815b13ed322e25b860d0b96012c1ce8c8a991b117c4fd4b5986a22d62645c4ef08961aec1eb878f1039322646785d711b5321e25b8aea990b0a741a88a9913922efa4f4c28b13d1320e40e87ad08fd320640e87ad08ed31864a08c6098ff02f40964c7d910e02f43f74c7b8aca2f4263cc0c3017a2022152c2a508c61caa63bc6a505fa201263ac5810e090d3e14e834e98e71e642b386f098e320cc43b89f298df1df461b8a5d13e531b605880b9057a21cc15582a918d909e613c834906d531b661988e518d7018c0964c698fb2265c1d281a11571319614e8c6498cf0d4436e4c6586a20b7a631c46108ed318642c891b13e50a26144815906e5317e0a680de8f3718e436e44ff8f3613fa62ec883017a030c00c4c5b89f2184c35d438b87160e1c23b4c59886610e432c4c358ace30d262bc5710ba6166262ac8b7107622c44f94c5397e61abc3128c0898a30a1c4464c4f8d5e3022626c7b30941065e0cb86f1033b010c0ce4197832e07340fa4c4b82b21bda624c5750729311e2ba859c988b010c0d081fc82f707f40bd81fa985f30bc2d8434f869e0b0a27acc0109ea183c3be4605816a264a2c1c60f0c0a160c3cf86f908c602d423d425d8cb6198c12e87a18f421142621c953002e003400a87fe988305741b64811927e204261fc6ad0d5e2daa140c28103f930f602e823498771ab43578b888147028c4574c3985060a2c4574c3786b20d5c3864c358332161a619c0bd01862392618c04702b20382617c1cb032a07d25aec66316ba113c3864c2d85ea055c1b64aa183562a8400b4c17982e11e4280c4130a012df614e8b7c985713942a34c298066037a613c325066221d2612c43308721982611c40f081a11fa610c393072a1a1a60fc433086e15223e1c44709da1512209c479082611ea280c6f50f86140260ec38b070e11ea60dc6270da13066144815906e1305e23084c908f1305623084e50a561c4a097c12f02621b7a396c72d02c12f2621c84370db52df61c5838d0e092d76331865b088e2d721a9c6ab06a6297631f86dc89eb30042c683a30ef90cfe52e859c80030004448889f1152229c5e4833f09ea304c60a8b7d10da0cc436986cf0d5a1abc604862b111a0bcc5734c1582ba054c450886d06621b4c36786ad0d5e302420e842d0ab604a40a0c1410a75302644e8c0898270d941694bc991260b3444744f5912a20dc44d86e50dc6224c450815d111e13d44368ae705e6223460980b11791304e198889d024e04b451d806700c61f4415580f3057a005412386ad0da1304631b85b0981f06fc3138ad10da130365168755157517be0e58b1689eb1aac0ae84b7067e0a7417a80b909e22ad43b887730ef2267c3b089d70e521f3c1608a6d0dbe1b7408684f50a9609742f7808317412f262968bc898172e641b64c09801a005c00a87d0980f0d045df4b9f851605745cf8372960f173c5834c058c761b6a601c5490ca21b82600c6050aca161a5ffc46109ca11e22a0c6610a821b825fec6390c0a196a5fdc3ad0ba6))) (q (q (ReplayFast.packedGroup 6 0x53c0af863f0c721aa44f98b5d16ee10642a24d119a22344e1458cb095c71d743ac87bb10562b8a688c8ef02ba290c25887750ef21c7c3e7854908860fb402080de9a0b22b4143815d0962290c4f3854895a72f0c385cad30b2d1c1e385870700b9340e3e387d313ae1dec370864f06e1338e3138ce293cb279423b4bd997b227cc1c486a70c722eea665c6a719952f663c487870df62f6431f86e099d7117c24e4ce3836a2f0a1a4c34904fa0dc2665c6a913e532ce386876906112fc62bb868697c714242484b878d521b6a5bbc44f16ed25ee258897a966712c462087710f66275c571c49f0cce2902412c825137d2b4e01883bc8047008c6584ac593ce0dc2011c023118d169622585cf0cc1008e2d288ed00460bc45af88e1051604f4477833110e6055c1b98773132e2b1254dc44b15352b165f188ee94ef184432d45a580462d7c470813d11de16944788ac5115a184453b45a580462b1401182f116be2384145813d11de2b4c571851f19c621cc19a857302ae0dcc3ba87770e7e1e3c3e085a517e12b8e0118ad305e22d7c470828b027a23bc47586cb0cf61abc3568b8715020ed43ba87770b2e1cfc3c787c10b4b16ec2d24ad385e22d7c470828b027a23bc30186c919d611a40ae83730eee1f0456984c1160e239a569c49112ee02c447384bb1665008e5af88e1027a23bc01188ed1a0a340c3018a7711e233ac35785090d9d29de456828b0b96067c5b488f30f56239c22588018cc6200c3a28cec8f571a242608ad280472d7c470813d11de008c43985f588be02e45e287ab1575008e40088e7199604f44778cb311e217d401184a915c5008e47580230c5629da571cccb1002239c47885f516be2384145813d11de22b43188b69085223cc36786890bae19ec34e83470a5a117c6558771137d17d62e58b5f11c20a2c09e88ef0be6188c2fa88ad033e2da447986890bae16bc2d883c30396117c0fa8ae312fd2006665860316be2384145813d11de112c2e78801096a198c43987f91966265c3ec88f1193e2af4271819f1a17008c4564ccb96be2384145813d11de1b34665869d10e60d1c0ab83711a0f1dc467ac9d714812a6e25a854a8b4b17742e888e711e6112c25d804b0cc207ec2d28a9a8b4f169c3f587e70f7620ac24e8cd18cce32b2665c8eb0da61b3428685211a15283e25d844b017205542788a0e996732cc36786d30d5e33aa659c8eb0a1a14846758b870d5a1b325f3c64b0b0d2e9639180dc954b265c3da4a778a1a2e1a2c9c04b01b904f65af86e3027a29dc55288ed097e144434d85930cee1b3c4f582b9118d2a9653b86e3154a23cc344869b0986239c4708ba511e2332c1ce88c70dc62114344869b09860f2447384a708be0b3c448804b194602c405c88730a321b3c33d867f0b6a329c0c282bc974b1b8c53b8aa511e61a2434d884509860f2409e861f0ae22ef2552cbe70986239c09e86e30c062e944788cf511c22a946584ba58b7e2e925f3cbe70b8a32c25f3ca770dc61a6c4708673027a180c65986cf05e23344478862717ce22b2668c8c7059e0cbc44888ad04fe2d9a659c60311d6145428c8505170e188c4568b3917cf0a1c31d8d0715012e9625583c508be158c1ce8585189a1f5a53bc13d11c21b8c34c8a7719ea33ac2e885dd0b1e177c36488f311ce22445528a7f11d92a96463833110e6334464e4a77954a29dc562c32f118d29de5528a7711da23c4347813d0c06238437188ad118e0b3c198889110e6067c13f80b902a62a4456288f2954b2a9453b88ed11e21a642dd813d0c06238437188eb00461b3c45686af0d5a2e1c20f855f050e051c52187730eee1f643e08ba517ce0e746594ba5915a16ec6884aa594ee23b447885bb027a180c47088eb0a2a14642828873170e188c4568aa511ce0e745d287e11a2316340cf8cb0974b2e94658ccf911212e963808c9c954b178c2eb8ba5112129de67c88910dc6144409e86990b261b3c47885bb0c062384463832f057222b4547819f04fe0e5c548858d11e61f842eb8745172a239a2c9c8eb0cfa1abc356848f084a2e1a126c7e103931d145ca413d8dc623ac2c98aa5196223b425f85110d9619f433986af0d5a2474247869b170e0ae41db8427083629dc08f813d01960cd40388099002608bc1268205039132c63718aa50b2623c44708cb10d1e231c167832f066222444568873033e02e40a98ac5174b2da44794ac58bae2e9456288e6996323c4371845f154a332c47384c30d3619cc36584e30a3221cc25680b902a632c423c4ccb89560e746888ccb10e52a9647586cd0da61abc3568515170d164e37188eb132a164c4768d131122177c2cc81b9118d164e37188eb132a12fc28886cb0cfa19cc552848f0b261a6a56ac28b068e2b545404d1383ce1b8c475899519ea238468988e70bba166415b82d29a271b8c67a82f115ee21cc688c331118d343e0a3800095ef0a2c0a98af69a1b17742cb4d0b8d5a2e1a684c0c101922392683ccdd0cb5340625d8d00900313c422584b502ae2002682cd030046188c6714d038d9a1b4c3568ce299b3012c66c4d0182ba0a2c025844b0b9e0384390871f0f821dd43e5866106e21b642a44cff893e2f1c06d4cfd8b8a075431d82c5198e16a267dc575035e289a552c8eb0d5e1ab46758aa5170d33e616788c699c7) (ReplayFast.packedGroup 6 0x224042854891cf19a41614023804632c2472c15d06e5238e2de8d2a915b0b3c66f48738c1a29d2422c15b051a037c33187c10e411bce0e881cd0de5210e37484bf0d35008e01188c68b6f06542cd45ab872e01041f54023804633a22a6c5c702f712cc1e2817b094219bc33582c5198e16aa0bdc7bd0f721d7c3df82c50cda16aa011c3470045057e15482ab11c9008e0af88ed0b6e0f0c01188f71086238c474817b095a1a7c58482c70f7a1ed44e281d10ef626a44158c1918b61b7457e8639163105ee01188f70d3e057c476884311c623a43ab899f0eb226a43b8882b18b6306436e8afd0c7218fc58c415f8a9a079c1b288450b6e116c0af88e7098205ec169802311ee1a7c47783cb16220a2c61982c7039622b43b8877313ae26a436e8a070c6e0c0c2d888730d02290a456c02311ee05ec0af88e70b6e13040f3836505a615344778b11051630cc16381d1058614dc42188e311d230645408b5f0e1a0c0c4568cbb10e6268400d80c70356239423589f098671d5c4cf89a90ee2281c1b88303028e21cc28980c70aae0f6424b48ef804623dc34f85b707861b7c418882f0ebe1eec161866f094915362db83c3004623dc294854d08ba12944e28d108a9b14a40f38365108a16dc22d815f11ce13040bd82d30d36008c47b869f11de1b7c2a6883109221dec14580c715020c0c4394177906220b43af87bf02ed2f762b0858491e332ec38645b782f6008c47b869f051634d4479868917ba0b1c0e585b50b6e15c431b88f10c1a172c5fa4bdd83ce0d9401188f70d3e05ec0af88e711de34d4479868905a60a2c261884311c623a43ab899f0eb226a43b8882b18320dac36e8afd17ba0c0c31c863f0d0215e44398b19186627c462d88ec9a6b07545b0800291df008c47b869f11de2c44699ca41106220bc3af87bb12f5057e145815e9a63057452080df1a5f1c044184d2d8cde1282684c6df13fa151a666c6090332264a0afc5cf02bd327e36e8b6193920b1a0afc4b302bd290e06389f082bf0d1c64f88ed148612fc0af4a4383ce0d940bd804b193e23b45cf81d511e61a240e5802311ee1a7c1698a430f2a20c436e86370b6e16c41e1857907a634241cb8b609487012c3bd87010ebe1d141b580dd058633b417880b10536290a64fc17b068e327a5facbf50db9327e01188f70d3e012c1e6884507922e7c0e581d511e61a242da85b70ac215c431b88f10dba18341ce8bad90521f642c24b9f83f627e4163498581ba224605a80bb0ddd05ee1a3817a907b02d406e43cf89d227ca1a2c663175a0f5a0bdc34511e60a2c01188f70ba223c430685d711ce012c2dd884311c623a41e78ced02f631140ca819f118e22b444887730eea1ddc4cb87d913521c7c3e08663089623bc4c288ed097e26844398153060620f406c8aef81661bc24d0c32d12f9261601188f70c1a012c23884b9193e037c2718147130922461a288f30bae239c02585bb05160f3c4638ced032a07ec0e885d111e231140bd802311ee210c47188e918320dac1b889bf05e20c0c0a588ef0d3221cc38688910dde25f447684b9016a118c651497d818e2bbc4f843cf868a23cc145802311ee1744478860d0b761cec39f87750ff60dc44df8663028e23bc22186950d322e7c2ae436799760b121a2c1d50b760a2c1a288e7009607ec666873a868b0a2c0ea85bb004623dc42188e311d21774478860d0ac62a444638195034225f41e78343068a34b43ad881f058a0a6c3348cbb0d7a1c341788367008e0af405880d8879f17744788563004623dc306828b03aa16ec6978669153226843ab875b02ba1f6437f87bf0f8223bc0fd85ab079e198a697c02311ee1774478860d051616ec6954d2d8bba23c42b1802311ee183414581d50b761bfc4cc87bf0f8207ec2c285ab0cc601041cb83c308861a641f34d2b800618ec5fa4d298c1a163256ac34715aa18ec14589bc9a4f1aec4d487b495db2bb40704d258cca1aea503c69f0d7e29d427186030c1a281c478463d8b8a18f43304d238c0e1a8435e4d218c7e18e44f94d1f93ae2bf268ec36d1a372a7406f4d198896170c52f49af82aa26ba68ac5d90b6d344e3048a74992332441eb48198d7620642a24ad98b7a18ec56c4b2f8b7a2cba5eec0030dba2f744794adb8c762b6a682cd0515f934464158afc9a0b271c2514cf989ee1c4266aca75068e26b21e7c3c3008216ec22183cf11ce177426188f107ce0e5c2c24bd98c76322a5afc30106d5290e0ca82bc91230e5c1ce88ed097e031c2898496904b1a2434d44198da219ec2cc413d88961522011c13d16be2384011815f91de2c442578cf91122173c145884311c623a41a384190eb227144bd40239962008c5af88e1051604f4477815f10621dec0ae8b5f148623820afc13d16be23845888cd48047008c41285c511e6172c478857111ce1a3434a8b5f11c204f4477884311c623a431b863f0c9a16bc1e18b111a0a189c2cb8397075e23b4254845f093a1ed43d989c5132e1f1c41584770a921f0c272814f02be2f625bbc65116ee1a9c36e482596be238468988e7027a2c446888d1507862d7c470834716be238409e88ef1086238c4748419138a127433388250dbd345e3bd89be9a2b04f425888ee9a23008c09e8b110d2e1a545af8d1111c110663ba87cb0ff620ac1b886e11482)) (q (ReplayFast.packedGroup 6 0x169c48440d38016014c1568daf0442004418d82d306ea2884030824f01a6027a6dfc0110016294c18d86b10a3e1b446dec62b0c46005a069c41f01a536ee33b86910229341645088991152229429683c51a0936be0d58cb09b5b18a400b4ac3914222642d388a4822b0884008800b14a60c6c15689b11b5a005c48c857b106a1acc19e813f0d0e2b0c6d981151b6a093c0ca81ab0c462c0408a824f0c0636bc1cb86891b6e237c34f88d90b1a1f5c4eb8db98006236a67acdb711ae237c34f88d90b1a33d43eb4115823604542484db384ca36ca6dbcdb70b9617144b34db7914616f44524db584420c6c15680111a2209246d9c85706c536be247811909252b0e1d78db293630884008800b14a60c6c1568ac31b5e06b42ba8d111b660ed400b8621106a094409f89b09b6715d40d6848f0b3a147431080169b5f2b0c11080110016294c18d8d631b5e123c28e8119106a005a6d7c2210636004400583bf084a108c213824f143a099442b8129198304fc1b14ac3844200440058a5306362c9448c82e50d62330428e806701de031c2478397084a0ed43a0824f032a069413b8add1586237c4478daf1b63172c2e789349b5f36bc39e8ced119d36be3ec8d2911b12b0e47e890d120e224c2e6860d15862e52680c8cf1a02223a6d6c3ab0a3a123a424c1850316078449088489b571b3421486ce9413282415e4da9824e04ac048806a9b4f0ccc31386af0da1294e18d80f50d6a23345294da5898225da634c0bb18d124b605a892c9b47192431f854b0a8a056c5d04d5b8d5214ac6ad4da18776206a6cfc22b1069366630d819f0ea1365e0d782bc84bf1b7c12f86da9a3f056c663c04701bd08a6359835b04520b9a5d2c9971352331a41ac6b310692c8e2fc8b228eab310468f8770803724ec6cc85cf0516012c25c847112a221a449583471b36052c0ac81531b2e367c0e8870d0eaa075449d804b12de006c5ca8ba50e851d5665d80dd0eaa0b0a00dc1950036068459e896a9b3f07ec39d873d133e275c4cb82c10cd219bc5358d9d8dba18e460b4d97816a02ec6cb4d9b8516012c25c8d1b9a360dc26ccc3471799365e3798b9e9583067c58d861115822af26cac2ad0af2069457f4b1b8b9a2c6a6c9c0df0eaa0b1a608c1cb1821138607a84e09b231a042cb4b7788662dda12ec03504b921160238844982f307460b4ad38d122b4a07dc00f01f532f62bd8cbc807b00f401f85b28c6b10f422085b28c5f18bc1fe863498df2f24637425d984a0972422c44f1089305e21b8c16966714b459948f1806623c26b4c3871ad12bee25b8afa9a4310e469046f3806a1bca58cc43716312a861968aa0974310dc5d04aab8d562aaa638c87d18e1303e0f3800090930c444244925906e249248cc2ad123118f613d863c95b716f456d4b29865e303a55fc621165103ee35a80fa8b7f16fc55f4d158d12345265ec2ad1979325e1558c96982b1aa460a4bfb8ae22fea63cc0c718f12d1645c8b4496e3253c5b84d378d6634da0afc2a702bd201e01f880688b700fc22d43cb807e0f2a594c1ad165123ee03088fa9b1f171414581f491e3011c4784c3181ba30c4478c04311e13636161875f0f39362e33a85dd144d362611282ec9b0f025c0274d858c461b325d3c4b1174d360e0e382bc8a9b07542a64d818b4e233a6bfc41b08b135f619986230da5351e1ad82ed030e08b2431c52d193503ee07d82af0026002420388631a8e0bb2045c08d0116197a23dc39d08f531b663686e094fb0ebc2f08a7c9af7031405f87f099cf17546734c538da6314c3674d798d5a187c3664819889612ec34f860d103135de34f860d09e6139c6908cb496e72dcc45d4ad38ae216bc5de83fd0be62b4a1e4c03f0791206629688189923324423b4d7593521c526b9c52d027935c619585210da535be2868bd28b4f170c31d85a69adb15e40ee85b09ad70c6c078812a9ad30e6c1d089929acf00bc1de4d55910a030c6aa4d5985e20c5c6ac467189421eec3384d6588de1a1a6accd590d79358e249849108460efa6b0c2fd10e933de67b84a08fc71f8c32d4d5f8c2a29d2677c5bd0c7633ba471c69f0c1a238a6aec4a909de14b434f881d0f9620ac35d8d5b8a8a19246564d598d4a008a57dc45f15f5355e1a8805e963f02e427d8b1e97af0bc418c8bd7004535563ea80bd1109354e35882a706320ba26a8c3011461353e21283c09a9b242414388c09a97240c372895c9a93124424780c1071d351e135822c9a8b17e41164d438c1a34fa6a0cc370e1a14c436f4d3f8ac616f42c34d3d8d3e14b469e8cad0ca2192c40c4d3d905220bc4d487cf0d7619542a24cd18c1a1a7c6684aab86a22aac1644c9991aa235c46c860d1931334666886ba95f713c457d4cd18c76205c4d18bba8fd714b431d8bbb0fd61f9c3dd882b19a2127a164c29d06a20b225ddc5630b7a16a25bfc4ad0962255247ac319064a23d41a0890a961b13ec5864a59854e296243fc87f16fd27964f285448b4f0f14257852d0b4e19943358bba9a77253c30f862516e12a2e09b8a8a9a73012c25d80e09a6f1ac435a8c429a2309ac1378192959b10b45664ce987622bc2663cae50d7532c619689b698e711ec33585849867112c2a24c198aca31ca503c169140d2c4601188f4940f058c03d48ef824e0494215806a91d3) (ReplayFast.packedGroup 6 0x223c11081db0636004442b824903562374156822103b60c6c008800b14a63704028829510ae09240d589b106b6093c424857900261a2437489871442033c096812509c60b8c51289d91b62014c04f86870886117446c88d5119e012c25c839d192126c61ad801100a2002c00982210636076c42b82490356294c00d86b91362210a4ecc689174526c6590852286b70c6c008800b14a6088442b81db049206ac6e08051003605b4503835b164a1a7464c49818356069416949798442076c18d824f0022002c5298db3123115066d982e684cb06ac110801103b60c6c1278857034a2fdc13b85a100a2002c5298189032a006c6d98b2512321a7c35985410b62183420585bb107e232c46488d519120d1c55e8bf50fae1f843ed89d70ef61d1440e8afd06e207f435d813109920214690401b863600440058a530442076c1328dbd003609240d588de92430f0c47dc4ad1611210e067812c8037002c18d801114a608840ed8dc100a209946a78dbd12e2180c15688570482006c454820101de0b941768a1d1a6e1dbe2148128803724344b5895d0442237c57c80b1068e243400d82ad03ce210c4b7856303aa1dba421c90d0af2175c0c982630532025404e884307de1ef42618701157625923b7c2ad121a006c3b785cb04ee07ec02081e7058e1d5c3ad875d0fb21efc3dd8585072e210c597896e908715e42eb819304c60a6404e83e907de0f0c2538b088edf1cec4cf876f12de1e8e0ea82c68edf1cf43ec873b0f66267c2e581e70af2175c0c981cb04c60a6404a809d12f226042c2839707de0fa425383c30941099618d822103b609440d5826511bd1506133864284cb0c6c110801103b6093c42b86b1055a0b9c1328cc105d90f9e3ba87fb0a820dc21efc7a308a1076e008800b14a60c6c03381db12310a560ee8d94840300445808295149d045612782490c0606542c3411383ce0b52028c051055a36bc46e410f92d218344b840d38d3e000c695882905161f646a1890680a30ab46d782210022002c529831b1b7636fc02884c1022a1a0433e82e705da0cf40ed813f1b8208044908195030a26c4127860307ba034c089810f092e0e5c1f3869b07be14ec2aa8cf487cf36ec0288011055a36bc110831b0982045433e82e70d02076c1008921030a0bb409f89b1049e0f74069837905a50f762eb876f0b61034e008800b14a60ab46d78dbf00a2130408a867d04420c6c17382ed027e076c6e08681040224840ca89b1049e0f74069833d0a760f9c42188a1114622a4452859313b2350a421c051098200440058a53055a36bc6df81150cfa088418d82e705da04fc0ed8dc10d02080449081951362093c1ee80d30a760f9c020833d1b6e065446f869f1086164c0018960908720c43a28b2b11b50f9e289855681a7025c06943dd863601442608115055a088433e82e703b6210c00882ed027e26c41278603124206140ca8dbb0d0208040058a531b8236bc6df83e70886107c00b85f307ba0fac2dc85bb01a623ec19e8a5f12ca25bc296863b18d9297e46b869f148220b43e08a5f11b5034e3018a2101a623226e2c8a311c622921eec3dd0b620f2a4d8c4c1143a099403d8095013a210c1f3c3ef07ce175c1e549218636014426081150d020ab4110867d05ce076c1008daf0022092442b82d290871224242812c8403088415681a5160208040c9405184420c6c156801100a212fc4d886810cfa0b9c17681db027e210c0d28b01052a344403d4843863600440058a5304420ab402884bf136219f417381db1b8236bc34085131b7e36ec49088429b8306b46d6825092430ab411082e705da04fc008853b124228741328557013a01ea490c221055a093c12481851241210e2f288431192223c19e88db0516236447188de9a0f1a7c00140d3890223644478a9111b5014618d80110016294c0288919164a0ab46d7822105ca19f4077811501a61a744648dc111ae0d1c68389be9b830ab46d7805106362c9411082e50cfa0454008800b14a6246407780d31192019c13b8b01090122ce14588a089030a2c44740d395ba22cc0878697070501466df8221063600440ed805104ee287413288571b8204fc03d829501a609440ca81ad0902241447e890d120e224c30685c91a032e542258b5089030c6c0ed822101a609440c48051002228746e0813f04ca01ec14a82e310ae09dc6df8dbb055a36bc0058a530d0e0cf437588d7137e34043b887770162275c3e0812d0a3a120400b869b0c0216ec31b8661089624ec2c9c69f1481034e008800b14a636b4301805103b628746e0813f04ca01ec14a822110ae09dc19e82ad1b5e034c05885931b8a235a2c9c593120937164df87770f82233c2258dc30cc5164e46784af0896370c33188030e02164c4474dc39b6217244514dc1844200440058a53063604a441a851d002d36b63108dac81a708840088051143a076c18d8125027e36ca028c1db1b760ab4110831b00a2034c12782490b2206140c485e5124219f434c8114924328941e485b883b70884008800b14a60c6c156806700c2005c510857b106a1acc09f83631a2209cc123860081a70884008800b14a60c6c15681a51602248403380170af620d46888dc080a30884008800b14a60c6c06981a5160224840338051002e076c41a8dc1827e01ea1bac90511fa)))) (q (q (q (ReplayFast.packedGroup 6 0xcbc4a9860d00ed079603982cd12020a2c0b883ff08020fdc0f2895306621b8c43f894302ae2f5a0f2c919128e067c30885cb00e60bc4166890105161dbc21e84410d3e1af46578adf104620742b087450fb616e42d7858d0396175c0fb83d1125d01de03982f1059a2404145884280e70b34480828b00e622e403b8953060207944a589191226251a0f2c2cd120201cc03b8953117201e618087f480ef079448c894b0b8a05c4371894300e60b34480828b00f201dc1b18347190a2c44358822d0da205743018cd30cca34aa0f2c1710dc6250c03988b9059a240414581e7128e172c308834716ce252c31a85d7125e112c3318d17100501ce0b8807312a61b8c4a182cd12020a2c03c807706c60d1c0f2894b0b8a0754642863b16221ac452c83c7128e2eec3f3882b07cd0f1e5948a8d130107960b881e70d2a18d2039c2cd1202079c03c893f1232252c0f28ad5037e214c1ff807700e610041fb830305ee21fc5888c97054e260406183c7101a2c9a49fc2cd120205c435c828b00e6079c03c829910a60ffc03b840107ee251c316860d152e2c44489830310fe1a5431a894b1522065457c8c9712f1244e30688428feb18ec2e282830c2a322a3b7c68d02e108f611e82bc82e31dbc4808347051605c44a184318a5a10ea0b8c76f12020d1c1fb83ff080210c443f807700e605c40a987f5098612fc4978d9b127d10c621889430ede240421fc28b0a5a0d1c21dc9bf0ee2267c3d9897a88631dbc48081e70862130c34c892f0c6a15344a54431868e0a2c4898431087610fc2ae8555028e144c1b8893f0ee21dd4256899f0f661c7c16382c315ae037c0e8853711e1293e1ce860d08ee28fe53486ba8317062c0f14a0799ba198248cc5d1123127461a38754845b0a9c03c807708020b9c174822d151a061c15e4981837e2be24bcc24b0186203231ac43d00f2110434485af0c6a15e40f14919887a11043448b04920b0b3c4a7485782a62ba2421ca81106b26ac53a476f859a234a320c2a10589102e3b1875684cb1484286801684831b8c28c86ce83b701c41b140d38b7a184414389d0819f130c1e4409586022d7c4d58a3080fb0ab418d822103b6014400d80d3081606942bc8295019e02544498895106e227c44781ab049209440c982770c06072c1f7807d068e260204ac641034a033c3b78265012a0904464409581a60694320876f04ca107c005831b0022294c11081db1b8201446a78603055a0a540678579003606ac124819307de2be413b81cb012a02c441a89030b96297c47e85d706b60fa45bf89050786117c5758aa512fd20d60d286410ede0994120c34704811dbe0d280cf063600440058a530442076c6e08987120d19060d280cf052a0b5a13ac27511b115060a3812c84eb236c3068201976234fa0d2c0d307fa014418d8011001608840ed8013034a215c1248b21035619041008a2102d2210a100c2210636076c0088857049206ac0c280d316420144005801304ea281c42141a581a6006c18d80110016294c11081db1b82150441a8919143a25e40d2820104a203bc3b74979802220d418d81db0016294c1108dc10036150418d8aba92332c0455d48358a82006c18d80110016294c11081db1b820b94077820111260d1c5278b2b049115060f3831b002208840ed82ad106a06ac1248bf711c6064c33d854091c7098c0f2483580360c6c008800b14a608840ed8dc1106a31b446d828b11b20d1c4714835863600440058a530442076c6e0801b1232093c3018979051620d24bcc1e71b6e241c4848d3f0ac6075451f87d692330c6c008800b14a608840ed8dc1003609dc41ac8d911b6183454840d381a6088418d80110016294c00b883501de25e2069c2210022002c52980170af6034c0d5831b1232076c41a80ef1b69034e0ed82210022034c5d18c6d86360654124885711912e8e06988c90022002c52986030636076c1108919067a006c6e080cf174531862778cd0974723645d18d3f11b52e8e3eb89d71a0e236a069c0110016294c00b831b03b6088441a80ef040224642bd80d3111e06ac6da4abb95762cae0d5888e95770cf41108249149f09dc6e240d38022002c52980170636076c110883501de080448c857b055a293c55d831b03b60884008800b14a6005c41a80ef040237045278db700360d943018919067a06540d580d311b52aee0c98d1103c9293e008800b14a60c6c48c833d04810b8e2e581a1074a34a2120c0cf052a15e40ed822106360ab412082e307df09240c9826305310906005831b0022294c11081db00a2006c4c380cf055a01c40378363164a246434e840b0852107c1f7807d0af2090404c8193025a072c5274a5f809612e41ce81fb0e7a265c3ec8c72949f02c4306828b0b960b1c3ab875b133e1d644cb89a90dfe1f043b8882b0d7607ec331865b06e2150c0198bfd0c7e1b7c0978529099231842ab8d21094e307448b49b18c7e0baa4c3c0cf052a15e400d8051063600440058a530442076c6e082ad123e21744ab88d903560924128819304ee180c0e5826317ee0a6403e8db5068e24642058981858e212634f8757133e1d644d4877110561aec1b886dd09d204bc69042658d12076c110831b04a2061413243ef85c609221adc4c30bae0fba171c981019f08840ed831b00220a5442b82490356) (ReplayFast.packedGroup 6 0x275c3bd87d906e20a1c14788ab1a8e0b644c185310dc23424681863b0c96199446d858719c623625e6c15d096e273a4c1c15d18820dc41a48287196514fe1b8828f180510f646b815d03ce10f4178848106e61dc44eb8d47063e21c42788e1a887b237446b8e1b068e138c0f3848102ba12dc4df8bcd0ee21dd43d989d70e7e260c46d8c890d12387445c88d90b9607d40e585b30c6e10f429f86e09c3b0f0c5d74e1b91ae0d1c0f384811c33057425b89bf0ef21f3c4e746c38d86303a70bc62b16d5385631286d08833177c31384189c2714842868b6a949b1ac45264e0b8dba382c36f48e991d2037a708c883179e26b627d89ac930714b44c14e0f8c4608941254e0d89da111c2a54c0386920dc45ed85311805382e2988d209c131484703c62b0da1305e33386a7182d3816354852b0dbd31262ee859f0b320ecc624422d875e08b45424af1875e2bc4116c22d0925380e0ea8d8e9c032c243c283889bff186c66a4b018ae62c025f1c46917c537f61e285d512d937ee27184ae829f14c40a7491386e2152c12d8b76902b22ac0ab88708dab10e421b86e082af055c17f836c8a470a2c4894177868e1b540bb423b824a049c033823b102a148a6fcc2af0d0d12be29684af1865251e3758a0080a3014418d86850cfa11a4235839305ce251c112800c95330b9c54c82ec9bef10943184bef82ae13dc4d648f79b9e2fbc47b4df58ba215c43448ca5177a187c5e14df38766167a2d4c63b0b5137c60e884349bdf065469f4bdb9a42332c36e4a99827e03f24c1c28b0c762f6c1b846d58daa260c3348a98930718ec2e280030daa27544c14ded8d560b244e486de8dab1d64415875b0f7e07542e286d5000537ae4158db89bd30cc419988aa9bcf0f2459e4177868e18ec0bb86e09bcb0abc0788d890029378e0198035173d2cb60ea8b2c9bc307541644ddf997e0b02522c1ab1489276e29689da9bbb078c2d84a15942a00c41f54dc78342371a6edcdbf05790226044854a95d714245754ac58a5a0a2c562813c9bb3174c2b88a36935b0c0c4d687109baf00d41634dd599ea2fcc33e86af076a12526e9c02b077d2cf634485d11679068e0d183889ba31a7c62d8d209b9f09fc5af4ca58b6a16bc0c28ca493a70a9c4e94dcd8c46005400687a691d71ebc33288ea967b15c465385b50016061459e4dcb8c4e2eea6e4c637039616ca6e3c3a50b1137160788cd70cfa02ba6e0c06f06c5341e68382bc9b7f070c0d787fc9b7b358c01884929b7712a44ad45a99346275c2d48665180901de03b849e8bc30ebc2f083ea943b247450e4db59b02236a6d9c00d077936b62b9860093b712a44ed4d9b863a22aa52ac50914a9365610481929b2313742374d4f8c6e1b826a3c17d118d350e18a88c4985714ac6154d1785ea21c2407c393101d1b5633286d50b512eee3588bba9a230bfc4384d07835e070c3f94ceb863a306a5d7c52d19d510d621a8bae99eb1bb43674ce191be0c044554cdf918e0bcc455414f829e151a66eccdf11bd334e35886cc80bf14b402f8c2d938e29ba569c5d115a52f561a08bd51859330e0d381b70ff92fc63568bf096cf33845f98b66998303040648c20993300bc2cd4c918c4216720e0c3bb03821672640cb05111128d60da8a3498db18a43108b7086870d0c13e836a97af003400a80170fa92eee18e86cc9763143c5b84ba38b3a18a43108b710a0629fa5b3c6af07692cbe6408710900f16e440385b09657188c5b84b21801e001c3f74b058a1a14845b84b018c3e16721edc49107b61252575c51b15b905d6093812b027202440ba4ae3863e0ba256ec015001a005c00c4abb801a07121dac3bb076a2a862048a91802a005c1c749478a3a251a545c3b1092d2276277889c94d3255428c888094bf15c40da859a94b306140f14a558a362daa529c511120128ce2598936944329540fd4a1d892e163c3654265875e36446d2407380e6099203ec07300f9069603981a4930f01cc4c34a0780e636f24f7c0731b59006e039801a80a301cc02849df80e62a2a4cac07315410036039800c802b01cc00a406580e60192488c073122124560398914931301cc56e401780e6005a4bcc0731439254e0398994827701cc09d494f80e6288203dc07300f5252e039898889ab049409684d501fd251e06283b7092d250e1cb8496927f186427f492f863e27ba48cc48f005e1242482c5090a362dc2480c48f092228cc66148eb93321612469c02f005604aa45cc57117e62ef244eca3f190d112618e844889b3136434348538d5a1abc5b8480d80562b341de47f58b96161a3b7cb8f0a2a14145b887338d5a361231ac95b1112147c4b844498d621b42220c52d15c510f65038370809b0074026440180620efa0d1c6f90f1100160028733034501ce4698073120a2272039c073129d0ffe061806302550fde224866287cf1bcc16243c78c2a1af20fbcd4705d105c60ea8b2e8217042c082854680e701cc46940778cce3012039c17107fe10041fb82cd12020a2c03982f100ee252c0fb895306621b8c18c887f128623ac0ab834106df0dbc5df41f780ee252c2e2807305e20b34480828b07fe10041fb81f7062e0c5443f88b90c2a277c4e6422d835e070c235839283ef23ac03b894b00e60bc4166890103cb0a2c5da407780e624644a381e51172)) (q (ReplayFast.packedGroup 6 0x22f446b810100fa317415382bd037a0064078823b028e096c45e836504b60d1c238801d12ca384403e88d7020231744c0895f0d3e15241b887731352183435d454983ce22ca29fc6a70f3514061b281e705ad10f6311825280e7048c2868073140e088c128443793fa04f202ec05d11150b7e01583bc84bb0ea4444405f9186017c444425b868e097212bc25704b6327a12ec52d10c62b5c043c9c714d5017e03e83a880bb030c3ff405585ee2c4200ec05f003a015402e8347059e228404388bd04fe054c05c821f96fe084a043c8a102a622cc5bf808680bb015402f8347059e007402f8055043e2dfc4a0891b114209fc16f8159029603b435c817712c209740e8863f16c21b74370866900ba305a12ec8a110b2246c4a086f70e1a10dc4af85cb0c2210f45ca8c4503ea065c10584630eae1d6c4cb87c10826097221ec73b0e7a267c634820a886f228442c891b1bea0f0c1c58b0900861ef43af820a882b148470a438b96120bae5e380dc85bf0dc43b88775133e275c38f80df008e010c16182df0cd2297216fc77113ae267c42c891b12820b0c1058a6b0a6e1c3210fcb7f1142220c45e833102ee2584459891b1282021c0a38159029603b420a821f06d61dc43ba899f0e7e0e2a10fc689110622f445088591236250435c82df0dba18dc31f82eb0ed60c2416c80010a1a148456e86ad0c4615dc36686010d2a088c10f8ddc882b246c4a088310ebe1d141c5cb95126637644af85cb069307d40fe82c303a223c216fc6690cce1aac18f830908261dac3d482eb133e24a2076c0bb016a035437982c713f207ca043c17712c2216448d894106e21dc43b98775133e275c3ec871f0e7e2e544998dd912be172c63481f503fa30040e881cd008e036c44882c3016a1c343368a6b0de214d43fa8589082a1e6202ac01d12c501362808ae4803b017c00e804d0632008c1a082f102ba302a026c05f003a0cc4444832f118623d427880b902ba12dc02a401d803a0d1c026405582ae021c3bc87cf02ba14fa026c287086100761a3801d02ba12dc147844f06e21de43e7852d0a91007602f8055003a03b45ac804c848f21dc05e80c3070901360ae84b7009a084e5988370809b008c278804d05160b3c0a7c86d111a01f405e80c30fa103b602f8055003a1394276815d096e02c407683710ee21dcc3ba899f13ae1f6438f8c29029e1aac5be8e0a829f139427684e300461ac43688603058619a43368e0b1162260421e40ed81620b3c27284ed009a1aac1458837112a382c044c8310ebe28b2026c2cf09e2138c01186b1054e1b4415e828b10da223403e8247037a35ac3e8401d809a0072043c7750ef21c7c3e7808901c1013625b815d051e113c5648370803b057425b8657003a01346068022809b008c0ae804d17da0dc425b86ab1a1214c42958437017602d416780870f8e267c3b089d70dba096c175828b0e4e2494076829d059205fc16f4087896e057405a80bb004601345f68c410d72152c1b886ab1a1214c4295843704fa0a2c70686510caa1bec492889506921e7c2b6882904261c5a026c4b70ee21dcc3ba877913ae265c38f87cf18521aac684852b1c1a0e2c705401d82ba12dc70c85f5009a053c00e808f010e2bb20a7c2cf051620da026c531029e34243e4899715c9007670c85f5059e057425b804d0f8e1f4c3e4899f13ae1c044cb86d501c211fc5728387003901360ae84b7183e30ac2a5828b112a09f454d8b77106220a4380899701c2013423f401d803a1b7412d860584161c3229fc4b70a9630ac3b887730eea275c4cb871f0a7d17d60ae84b70c0a195c14785f48caf00cc01a8d928c0b0574298814f1a121f1c33487028beb02e416c86b9179a1f1c3e989d70ef61b544c1458b8daa2f6a29fc4b7185211fc5728c23070e382a105ccbb058501561a3805480ff1b3c3588d0a80ab01542fa888880bb336c3d4405580be1bb44a6892710ca01fc46182870202057425b83710ee21dcc3ba877913ae1d3c38f87cf1856383402e84e317d22934369869d1622180c70582f300a9017625b815d0ef21f3c7068c2b0ee6265c3a7877113ae0a1c0a7854b089e2f6c705869d0cce1a9c49686cd08f21e7c30180bb0e121be402e820b046901fe5c787331609015611c823300aa01fc108820f0c0a038221ec3870b16247a20cca7101bd0d260a789130dba0c7e35586a70d520c243b6879e80bf235c46e805f068e0bc40ae831f10e2276c4f3836c863f0bc40ae831f15ce008a02fc34711ae10f444788dd02ba12dc465883f00be21c405c84f113b61f1c3e987c913ae1dec4cb8371102a11fc1478397069223645e28bff0746199c70543498bbe189c58a405f91ae10f444788dd02ba2344465883f1806138c27684e500be1f1c3e987c913ae1dec3ec837106920a1c1478bdb1156382c29884190cca340c3708be711b1017e46b843d111e237460184e509da138c08084b719c6233c45c88d90a7e017c011453f91ae12dc46888cb107e1ae416c853f191a1dc229fc15d18820dc429f8287051e20a418489830fb21dac29886f50a92195c60048b9911e178c46b815d096e106465988ab050e0dc43b887b313ae1b8431d88db0d12387445c4ce391ae057425b8d72996714b446b4419836a1062601c10102ba12dc468883f0d722f343e387d30f92) (ReplayFast.packedGroup 6 0xd9401782d3003a0d1c3bc886d043e0bc418082f7111a008c153814f087220140db421f868e1de42d08247043e180c30a8bc3037e223210fc5710ba21a7c34486bd1086205c143899f13ae223436e81bf0c6e10e42d8821f0045091e3bc889b106e1a7c42588a30d7a205c411881d133e1d844eb877b0fb61b741b5836d0c7e193c143828f029601b439c82470872008c164829d02ff0b6c0bf81d8887322340a78af8848f06540db85870b1a02842b383a5124900be34f87d1051600bc21984391792244c414882d0b76172c4d487c1128a195c32f8571116e180c2cc81bf11a100be34f860105161f441b283470d7e0bc418082f70046091c2e8857105a60a9c01786030b2e2f0c2b681bf00620aec3e2886f01f603c442e8371028e0494093842b168a01ac359807100de2942017c36508e2007416985710ba21a7c14586890faa21741b88147107606fc4c08bc30b3602c43148621072e00bc1de8bbd09860f6442486bb09c6155c2948afd116323d44144849903a1eb4509483b82b2052c2e7828b0d3e22c441d84ad123e1c6c40b8c5b10920b1c16181eb03a203b4618491f895a20ec2d0899f0f660b1c6f88b0890bb15c42e8869f0d121dc44cf89d70dba18dc2d881cb058d1f562b8857f0d3e1804145801d0a7a2fd431b86390c7e16bc2d881cb0faa0dc40a5815910ba316c35d84e918aa31c44c381bf1302325c061839090bb208c40e881f0e8a1eb43e081fb13ba198a3eac771133e0b1a123c28b0d3e091c465883f11b218342e5885d17ea0dc431f814b02b227f46e884e90d75091e34f8601003a0e143068246870b0a9c44288bf00fa355457c81bd100a1f52123c69f0c020a2c2e58bf50c7218fc48f89fd18b61aec27184e910ba0dc40a3814b02b231c41238de31ba1091e03e824715f2049c0de80f1070921762e587710ee6267c3ec89e71bae0a2c2e5869f17ea18fc4fe86bb09d2316c31c885d0f3127f62e5828b003a14f4411881d103e1dec3a287ad0fb61f041b88663029627740fd803513f318144f3c387071a161248fc5cb051622c441d860518b61aec27487990f3e21741b8814b02b21bea42ec5cb0ee21dcc4cf87d905c630d437882a10585181640b8823133e1dec3a28371188a052c0ac86048d7f1a7c300828b06d61dc43b98775133e275c4d4873f0dba195c62d8d2314ea1afc31b86470c06183427489ab123e236445f8799102a221448f885d00fa355457c8195037a07d40fe87d5039a010c05086f093bf033c56949dd8066035c06a8c230f41276e03e812d024e018c07887f0935b03c445c812693571a242e88571185e2f0a3e8c7d1130722a40bb896e91eb265c5094895809607ea3e8c3650fa22294169889b112a20dc34f834700061de4418882910da1dec3ec89a90cae223419683cf05ee008c153814f159e2be44258def11450f3e34f8c5b068e2a041a1836d0d7e348c147814b079d201600788f48fa320143e849298b8a0a2c6c781fd03a61e86023804b0f41244e5e489dd1849201634f801d02ee1804443880505e20c0417b88c100460a9c0d2c1a5164231f457c81bd0fde23d607888b91ad6049c033806102761ad442b48b98a0e145c42bcde50d660052402c28b0a462a0442189670ee218544cf88c1100a20565168022900b221c0d28c7d13011f460bb88da8f371854421477982a626b2300c303139a26ac300476d85162eca1b7c34105ea0dba399c60d073a1af440e87ad0fb631ca393c28714ed1c5e2e1896c8deb06f40d587fc8dab186458c46578602357a300c303100913560cf861104010da618c8d42836f0da40d881a7036e1f121b4c88d037a06ac3e8423b859e235a10fc1cb0591007612d896304b6235c00e82cf1141007612d896304b6235c1a3801d043e22f413f82f10476259418c833100462f3c1b4423b84b6235c1a3801d043e22f413f8e1116be025418b87710ee6257c011899f1352356430182b7047509860ac870c84772f0c6f08960843f0cbc1968e1112c9007612d896304b6007410f819f12be235c0ca834703ce08ec4b2817712c21a245e185d10ae2187c3128add04c2008c3558aa30ee210f64cf89d70592304436e42618d5e0a9c4e98a2509ba16c46a982ed04de062a11dc27f068e096c1808b5f10861dc4301899f17861e8c4b0421f84b608ec4b288bd06ca11c446b801d032a0d1c0f3821f14762be415e8023053619fc15586011c120064459806304c2051c5c1426192ca079c60784d50a1a2fdc21e8adc843f096c11d88bd08e2235c1a381e70162195c1308bcf1166087a32bc25b0476259445e847111ae00740ca834703ce008c300810118ba22cc0398c0f0cab051c59b460183ce220c45983ff85ea215a130c1010036317211dc25b117a235c00e8195068e216c34f8e110202325c11d8c5d00322be4031802305ee17d438886bd09c6180c1ff812d04a2094c13089de8477096c1a38e11117a01f43008022803b096c1b28471003a259411d8023068e18065cc82f703ce22cc1b545f596aa205a11dc36504b60d1c238801d12ca1a7c11d8dcf06021dcc4d483c68adb06bc52d423b86ca11c412d88d7054e0d1c00e89651c22040445e807d18ba0af40de80190a92138c11d454981e205d46b580af00ce19f42368de4847711c412d885b06ca00741a389651c22))) (q (q (ReplayFast.packedGroup 6 0x6c066888f0dc608f40118341021a130c5d488a5180e0a745cb410d8dc608f4011834908de0434452423d8d620c6462986cd1b56141430f8c08821b2ed4143888d065e0f7a066c065111e019400e801b0dc60334011810d05e20bd4179886d111a146412086491afa313a086c01d00361b8c03280cd00460d04238829d16821ae44368ae70a32343a06bc00313aa2b6a066c6b1054a033418c86cd0d9e36ac28284ca819b1ac418e8bbb0c92188c36785051811019600e801b0dc60d9406b84c3175201945588ab30bba19d41698a37019a0bc418f82411671033637180cd06320cc4011810d140a1352066c6cf0d9a36ac282861f002e00540068ad50fdd019600d801d0dc6035c2618ba91b6e0f3423880cd00461aac1a0820105e20bd4179842b0a32090436986ad0d5e180c1458d2b118219240328a07002a1fba100c34105162e641b540cd8dc61ac415284110d9e1b346d5850504020a1415384cb0c4600540068a99019a08f2300cc3b0c56337a26ac1e511810c260f28308899718c42fc84ca8403180c118827f0c6217e426588d9033e172c100830889970a9c1768a990012004c0538d8288230c6418e88d9090222ac2e584d50613322441288da81af007400d86e308e2035c18588cf08de120446d830905e211f466f864918762832184c6e3176a2bdc184802286171b8c238834908de0c2c56a893686931b8c17883df063e008c59c82f30a3209045f986d30d5e18945a2431f85e21ac41528348861711c4371846f06160c7c01184cb021a14641208bf30da61abc3128015001a005c1458bb50fdd0f7e31381bf0c9228344a9859d0d5a1abc6d9431f8d620a9436686cf1b56187c2828af710fd0c2e19883190046132c086c1e5110d035e00e801b0dc6035c467810d05e20c2c01182f505e621ec45a85190482192403286d31afa1abc50380150f4d0c2e17886b1054a1b3c3668dab10f6141417f88b5140e3732086c28b126a36c400e801b0dc60d1c54087710ee61dd43bb899f0e521cfc3e08c45102a0a2c427890f0a7a1ac418c82a50d9e1b3443d84e30c06054c05c8663021a020c208820b07bd035e6d8801b003a035c18588d881af007400d86e3063e035c178860100460bd41798885117e146412086491afa1abc5eb460185e21ac415286cf0d9a36ac442850505fe2f5c31188be81af0a2c00e86e315ee2a0444287710a32293406b431f863e0bc41a3801d00361b8c35c84710516180401182f50856146432a800088570bc459c86490e1e1b3c21586cc8e1f1ab4357887e8c93145431586d28c0312e4025839d0d620a9c36786cd09c6180c5c88195057a02c42c0cca108fd132e64e8a9d17d90c7e1a3828b06d6192439c430b8dc6120418582f108fa008c18f8cde88fb0bc41528d1105090c2e02586b908e22bdc4388519149a00040a3899b033e22ac6f4830a88df277c500442b8c46141443f43498d9a1b3c6d5861f0a0a21fc17f8b44863f345c28c82410da618ac61d428591560b643588bbb00fe36ac3118284861321c4152c51914990a162828b8884af0a745168d8d0eb215844158b0b0b5d02561a3869f012a354412b8285102e091e37b899f0e6e087e16182c7053e0762076c86d111a0cb421c814f01da06da0d2c1bd15f103b645c8d6b00ce215a02ec2a7110e0694460402f8296312a00dc02f0fa21a2400e847111be0d1c12382f1003625ac2e880ed0ee2267c3d9821f054a01745ce8022854b15c44908ca4843f11c400e87d1005e237c4548347048e0bc400d80ed0ee2267c05c860081db25ac454828b06e2051c0a9888b01da23dc00088c50a0e145c0df8c430c422f0a076c88b12d60d9402e81bf0576070c0d787ff01e20494093842b00d634dc038806f06c6335a02ec2a7111625ac2b885d10d122f0c2cd82bd084a02f402e8d37130e1a1c319840708dd006e01787d11152237c1a3828b0036087c1b840d7933e205200dc02f1152172c12382f111be0d1c1458951125621a4238814702a6052c0ac83090eae1d6c3ae8759132e1f6437f882b188a035c0cc801b00460004355835309c61c3444886ef08c60a942c0847c81af172c1458c450e4605640a580ed03fa07d406b81d10de630c43868463125a1c3c26584f4861320542e582f111be2544495886905b2006c1a4873b0e7a275c3ec87c50c1e184418f83090dba26c43b547c58d7e1fd200dc2a7111606540cf82bd118a006c02e4247805e1f4445488df068e0a2c344824712d617442b8853586d61dc43d9899f095a0b0c5848bdf1379091e145836b043f1dc44cf8815048e222c3bb87c10516172c5fe87750e7e31143b889d7133e25444958869054e0c5c10f860f0c22231400d805d057a06540de81f503fa1ffc0e6804701420b0c37986f114d614d43cc405d911602f402e464985160dac3ba85cb0f1e1dc44cf84b900960e741eb8649137a0b0a10fc88b0eea1cfc14585cb0eee1f043b987d90d12196c31b821f118a006c39c893b0bae2fe40ca8af9192e017239cc5cb0ee61f643b8899f073a161435fc66d0585087e344819f043e2e445bc424782a602e4123460191ce1dd438f877113ae267c4a8892b10d21b7436f863f095a0b0c29b8c30848f1dd438f84ad01b5087e2e587770f821dd439f87730fb20a2c0cf87270c2218dc5fc402f8fa2) (ReplayFast.packedGroup 6 0x11f628889911202180c340865b07922c5a20cc0b112850fa6178847d0da6180436743df865e1bd415e43d18be606144ec43a9940e1b42147c1cb13b10a162a4851d0a161ce2123c611033e1dcc3ba87770fb21cfc3e0858d03fa0f4433141dd867a18dc5fa41a786661bd20bfc6190b090566002801b11b903562ff81910af9013639b817e803b135446140058036007429e8347050a229c4a6892710ca14d425680d50b42091c4448519009a2c4414e8a2d19361d5c3ad875d133e1d642998537132e1f643c887bb0ee220ac584815912ea0d4c11886490b1600dc4b4860f088a1724002404d91120cc435c82a70d621b443018a25009a0af40d88cc3034e03c466b82ed04d63512026c88908be12b44a6892701620ea40ee828f0bb616cc1e184a10f6a27144cb882b009a367436f428f92720f242d985bb0baa25a450f83df0479091e22f84ad068e054c05c841909c233fc147827d0e3614dc12340d5803625b41e583e901aa2c421f4c53500360074256834712da18ec424871b09c2222428c83310fae0a1445382a70d621b4430183e9057a06540dc8d3f12d10fa629a801b003a12b41a3896d0c76212438d84e11112146419886b10da2180c3fb87a90a7a253449380b100be013406e8287000634ac020865f116216ec38b8443072e0fa449c4849933e275c65f82c2850b079c142483b8436064a056c0ad1b2120be0068017184120b615e8c991675033630684b9149e13e406648258dea2be20bfc29d0d5605fc164481593ae267c31f81d11bbd185e4eb899f026629ac16143f381f636fa11bc3f30c2e016c10c8236900b088454c46498baa1922219c433125100ce21980328fff12a45d747d58c72368a026c69f00991e862588d30806700cc3d047d186ae2d1a18fcdcb063d1f1618d89da8f370d446f6438d871a30621eec68907b90cce18d89ac80e70ccc03945c18b822cb221ac2af1b890c7618e8e0e806f00dc21a476b862a291239cc31b10ad1cce3588ae284cb177413247298baa297a38cc50d1b4d1c3e2888aea8cab0f346e1464f855236ba134c4271ba5062e134818a8c9315c451a45ab8632366a29ac01b079f0f3c4b844e182a62dea0acc159051e0dc21e7c01b124e21944a684e116220bdc5aa8771102e0f3a270c34708ae006c46188dd0ef20a1426ac1b100be2be2237c0030ac62eb222bc301050e2a5432b404d8d4e1aa4333804c850b006c533425780ba23ca022c3030089033e0df8438808b23744618b1100be260200dc0cf0036011400e8471050a0b3c371825711b60f342374285819e006c02285df003a0d1c16788db11be1a242b8877910e20a1417888ad19c20a540da8a5f178610943108b890a0e03d446986b510821fc446689a688230a1c3cd42858036011406782cf11be236c2b88689068e177c22f84ad0a6a0a1c45581b51786180c3108a75177a205c1e18c4c83af189c4a98a34819f006c00e80cf0dc612b4167834708ae008c06ac089180d033e00e801b008a033c2d085df079612b41a380d5119620fc46888df119e1a7c2618db9106220bc3bd87010ebe1eec16182c715ae0a7c0eb8537082220c438084ad116216ac06e40cf80360d1c16785a111be1a7c66789c71b71011602280d511b1011600e804500360a1406782578dc60b3c46788db09862ea2067c01d00361b8c25c80d511b61a242ec869b019e0d1c22f845700461aac12b4457854a087c43882870833054c22b44119122098420c870c850b0a14022424186620902142c01b003a117c2b185a10dc60b3c31d85bd068e0a1433486ab0586008c4cf847d043e1dc44b94285868e1b8c6dc8d8d105a0a743e080230e4e087e6cd828483bf0b3c46f4115933e275c16386dd039618dc68a40958c3602540a58cd4819b12e41ce85c918e6161405a80bb1831011606a804519ba236406688de808b035446c88df05b2006c0f3801d0d3e183420880cd0602338446588d1068e01144188829105e20b43bd875f13521eec3e08c5b0d76138c274811504fa077c16182c70cda0a7c0ec87350e8e1df410a871883bf18e43be8735043d04561a3883f119618341b88147029605646e8865b0cbe172422188cf0986155c2948ad6808b03341a38411060621c4468883f11960c04178860d0d3e1b7457e86370c7218fc294804518b61aec27184e90efa1e141308115051e2c6208ac34711b6006c00e83710ee21dcc3bb87b30fb21f0408a85c9071223ea08ac5d90d12210433186550886155c4a581df052208742d885610d0215dc08a84e100ce2e22130c14b04c1011631f8347003620fc46581e7102e208c40e877b0f1e1eb43ed864906e20a3c3278651000a14dc26a400589720e7455e83d70b0a31cc0228567016a001232ac6890986033c46785af073a2f72324c81d0fb61eb440b88d1107e232c0a5815909aa1c3425c839d0b921614639856711210336208860d0d3e29d440b8823103a275c3bd878f068e1b741b5836d0c7e193c328828f0296033426ac7b3107e10d447d44118c1a1a7c00d801d0c7616f42b18347000620a441687d90f7e1f042df858515b2196446783970786110c2f184c307c90f7e3d4866d0e0508f62558ab6821b18ec306869f14ea205c4eb83470db90356167801a819b12e41ce873301aa0f5a032c84312dd006e0328471003a)) (q (ReplayFast.packedGroup 6 0x25543e2c15d15891cde44f86b1048222040a983cf8516346a13ec6e314a501761a3845712e1007602e834712e20074022893907922ccc4b188dd14ce06e41e7895b04fa230c0d9877106da051c0a988890a26031c658832d18d6323a0d9c4b3036637f411d41df854e077a11dc4b30366191c1e2896c834f032406087fc808b0bdc1808044803b01744b88969034e258c0ae823b068e13fc5f788dd003a1cdc58841a780ba25a44b8894d124e14f40d38b110682056414e82c305ee0d0434f8757133e1d643b189a90ee220ac16e8d1314ea1c445f68afd099a24fa39bc2f715cd15f60588ca2834f017411d88dd12e20a9c13e857d12b6069c00e85d58606043c66a457d868e25c43bc801c84fb0d1c22b423b80ba299a0a1c19f0285077e18b89b6834f230c0a381531112017c0d38cb0822b2d64588405d80ba077c08a41ff8bbe1a242b88ce7177a16bc0ff857c822b017408a88a912760f242a685d512dd017602e827d099208ec36ec69f068e14b40ba8a4084fb017408a827d06ca251c36e84c9896612c4499427d80ba132408a83c90e6e2c4417b88350baa0bdc1a0827d0b851cde1e48535094e1b761a386dd1a0914d634485d10ae216bc6528ca70b32166c24182ad0a691b761a3869f0b86197e2968d328b8724cc2a689608a6b17cc34382018d6a0ed20dac5c30b8a226202ec4c90d3e045402e85df04022c444568347059e14d43448571087a1dc45408287115606d45e1862107922ef229ac69f145a10463ac8dea84030b3c1008079860601e46704201897e177c1a385ef0d3e053c46d86890ae22a0c067877113ae1b7431b8d6d0fe211ac6fc40cf868e033a0a7c3470d3e000c418877b019f2a041b6828702a622ac03cc8710636053a032c15304250176264811506ca017458882d305ee0d0425f869f00ca033c45286890ba215c421e877115022fb4143886d00f22232067c34100062ed441882870ef622345f681bf134221b203cc1bf1341019617b820080bb132408a836500ca0c0418182d305e2033c02e817700f1033e25f86890ba215c4067886f12fa0f24652406586ca019416941b3933e1ecc0d94065897e019434485d10ae2033c29a8411111914d614584d4819f0a9c0df89810b36122424685350d0d019634f8065114a18ec1a386dd10621dec540836d050e054c03cc0cf11190196153828b00ca05dc49b88c10096173c0df89811502032406087750fde1cfc110857514410196145861500f201922f7c6b30d6a14d42878b88899304542648b1105ee192400d859385c2227a264c649087210ee00d889e8873006c46a82e106020c0c45d888100fa31e44c042e185162b5426a895884ff20dc2484115822a237c13f82cf115109fe08a893b0966237c264804b068e09fc4b2865f0882239a13fc93b068e012c2598869125625444b584bf051606dc1788d1b028e054c44580c70a2604b4130c269092d06de02585cd173e07441b58d1d0ee21dd4130899f0e7e3114105414384fe266a08ac11511b213240a182cf114506ce69682c2828724d434f804b02860bc417b830106062c441c281b2828724d4025869f028606ce32f895e828724d402584b3097e050c44280c70a26125c13483471a3a051c096832d08ae22fa0a1c153068e347208ac4c9022a0bdc588843b06060bc40a188cf111e338443884b3068e053c46b852d0b2605d622089c712f5053e03e8841097e144c425846b00a21fc406281b300c61f14095897905c1050e181830105e20d94167886d029e10e40db846b01e236f442684bf007605d40a189108877045417b8b11087613222a0c9191a9110ee0f383030d3e0f2421d8841119e3384438804b0b9a0d1c2a6807d0cbe236c46b8689097e212c24086810c1a2fd42f78b9e88770c0c34f85410e6e0a1429684b1068e07b632f8441087607b4163428585e20a9c4db80c706ca295c03e81bd050a006239bc87b1106012c32f454187920c0c18082f1097e1cdc02585cd0a9a12cc02e86890fd2031c4be8513092e065414582690a8226ea3f4c3470d3e20cc43b887d0c1a0a2c5fa8b9f0c6e18fc0e586050b721aec340857909c6124448c80c10fd11cde1538851116a21ec03e8cb10e6e290a425c51313e220de2478919017e0e3a08ac52309920f2408681150f4220d645088018a5a274208ac69f012a0b3c46d8347022a205c3924095897e223c44d8837012a212c4468cd502a621b452189a108d606da3d0c2cf0eab235c36ac34716650a263068835139909e614482790daa2bf239bc46b037a0e4a13ec52d0ea900be306884319aa09f401744c989921c5e00d88d489930b3c26444ff860237fa264c4c909fd197e1a387a089ff006c498895d12ae227c27f895508961954306828b10011326264864980360b3c46a4647933e21246e482c68993132400d84ff832a23544ae8957113e067c306828b1176148c54b830311da220457c807d18f1132629e801b127a245c498895d12ae227c32a869f0c1a33b439d873d13ae1f644d48c011a5229d435d839b060613fc2648aac8c33140c5d846018d6233aa2ffc031071d176e0ac895a8bab1a242e88571177a16bc652857d8be62f0a2a4c5110dc62ac433b8da48a6b19f435986b509c30ed424744d58d3e0d1c54087710eea275c39f86dd0c6e210c30186471355) (ReplayFast.packedGroup 6 0xd04178800506ca08c419c80c715e60e5c167828706d61dcc3ec89a90cae25ac45486110b96067c2c640d785e20c5c06b8157110a222c30d82871085035e18a82f102a6035c1b488bf0c1a335206bc2cf01ad047e34f8a31068e000c4b340d7800a0a1c1b987770f821dcc4d487d90cae25ac45486110b96067c0a186630e4e163402084430c760e5c1ad896e8137001426182f101ae2c4438b809b065e1b8c00d88bb17520a1c5f5409b8e2e0bc400d809b12ba0b8408f409b81ae2c441a082f10136006c4ae8881065a115c45d409b80360b3c04d40d781ae0c6438b40d781ae04840aec15710e20c6c4554157862e0c5443741218e2e035c1b4831511760d1c3bc40d781ae1c5c18b801b1101035e06b823106ca040419d801b12ba10e408fc2cf113d035e00d895d11aa255c18b84ff02a6220204dc95d113e0a244ab400580ca001446e401d876a10bc0908494800b035c588809b00ca007435c8365000a258c12d8bd512b6222431a8331018e3752002c01d0136019408f800512b614440ab88c30c4e06fc60d8a09067e122c130415780ca026c06b8b1106820f2449c82f3050e0dac3b881b314cd047e032801d066222240a9832f11860bc406b8b110682026c1e4893906da1dc408f81b3114d047e06b8a051621035e04d8065127212cc00e86b906ca1ac406b896304b60574296895b023e33d427189050c6a151c3e9877b068e0dc40ab88dd04ee230c0df831c823f019400e831911b9035e03288dd00ca0074358809b127212cc1538319000a256c28886010da2230c69d828701f636fc0ef82bd111202c40a982ff06e6035c3ba8cd9114d026e03288dd00ca24e4259809b12c602762968347010f1104161808712f5026e00e811f0a220274588834101360194103829d0586267c3b88ab512ea22240d8876f018e25f44db8551191e206c015812c840f019400e81d7865e0cc44618889050e0ffa08fc0650bb5027600e809b00ca25a449c84b30d620a9c18c800512b614443688347013a25b408f88c3050e035c0a381531112031c0ef812701e2330a08fc319054e219c0d882950c4618ac15e8b710192030420140d780ca0d1c49c84b307920dc41098771016208ec10282bc813b035c333831e8137299c032c24701360d1c13e80650bbe233c26483c911ae0f140ae86470f8e1792032c09b04fa177c123830b068e00741b286e3097e14440eb869b04c219dc679899113d6123c312859500ca2c4419a811f0ab2157c2948459012e027410381cb0f35019625f86e30bbe1a6c33b89eb01620a94467821f10e212cc143806484fb091c04d834704fa0f3a1f4c15d15cd0f3e26483c9078a233c2ec88d702ba14b409e86470f8d0f166da88d684fb091c185809b068e007437184bf06de09f41a48b1086df1a242ec869a86932e74355841084fb12fc37186b104fa117433b869b0bb2233c46c84b311b60c7e1e28cf715b50c2e38b8247859e026a120c5f905d903860bb895881370d1c00e80e1048e2c4404d830b0482223a185c89909662284561815d0d120fa2120c01b113e06dc120409b81360c2c26487c5119d0c2e04d86e30e2e12fc2888a0104c233cc4c882f10c0607941e7893684c319f435686af09c105f64418acb1179026e04d830b02fa026c130430b89921fa439b409b86160f2418f81b71bea026c0bb893681371aac025842b0516054c1b78a3301350c7e1e48ad3069207944ac4247848e006c44f831f111d0fa6450852d11320f24561813d0ba215c42d783e90f8d0c7e35883c9063233cc6fa8ac2848f091c38b831f119d0fa64eb8d4e863f0c7c26487c4863f1ac437184bf13220c7c50088cf0c060f3e2e7828b06d61ddc3e0865b0c76236a123c6b10632091c265824704c30f246fa85c2848f1b8c679830b0d9e36ac36685050c3e2042070c347003a098458880e1119e038412384c90fdd091e070888f01c2012c38b84b30a2212fc37186ab0516026c0a385590a521b7c418877b07d20daa070c24701c222640bec28b02fa2cfc499417d836e0ffc43d40e181c213241e788a10a5a05f40ae8436879f03842648247009636c41e78837032a0a2c0fe873b133e2e7241bc0c70662147c15e867f0d0a1b3c419c69709210f3e0258bcf079d038612381b704c20384120442b8a9a221a120cb4310d906de25f82410cfa290a070c4b30d5636c402586e30516324c04d8153110a20cc43b842b036d026e28884bf0dc60dc43b8877513ae1c7c36f80e10a5202c42ac8555151e106c04d8458848f1cdc1238836909b006c4aa483780362d644aa47e980361fa444f4737803624c2123c6e30a7a098435c801b113e255c6d8828b08fa220453482410662303c36986ad0d5e051c40883710c56091c45d447d85160ffa130c73704c211f426488cf0fdf1f143f788a08f8b1f1446b45e59ae6235a23ec6b10dc612fc679827d05e219dc34d85bb0bca233c358888f00960a2c1b587750eee1cfc3e081fb039611f2130c6b106321cdc67982611132132e4998431851610c2130c6b106321cdc67984c904c224bc6d586cd0d9e142426586230fde1c3a130c6b106321cdc67984c90fde2284459804b1a36051c5e7851f018e04b434b82608fdf0574296844112f61bf409e45c389922b0c3e285c28e6f1c5c00d889f126212cc02587370fd3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13e30a86c109c625dc340846b1b7e2a1451389e312d9009e00c88dd003225c40028033097a013c4618027114e06c44d0888902a6175202ac8670a8219dc33e846b19822092027c01900b900fe2b68dbf1be61ff2019c0190bb5009e2808019800a00cc013809b007e0064167834711ae00be258804e804f006402a800500660b3c3d5802711ae00bc1d781ff150a06ec0d4820307220d6c235854f1b4900be00c8033059e009c46b88df00f200ba02ac347010e015446d84b10a5a05d453c408780aa001404d8033010e00fc46b4087810e015446b8027804e237a043c005006613041e580190bc6021c1d785e107ca04841d784c10bc61a6c2a7820314163692043c03300aa236c02a88d900aa006446f810d00f301e44564055859e0062027c52d010d00ce3248018803715d4660401986ca0b4c00d809d068e10c4002809b009e130400d809d00aa0d1c019885b1166035c1b88147179e147c0638837022e12440968be3092e2474235802907561b4400c83d115b9035e4a0891b10b21dc401e899f1092257c16386370ae20a3a04ec8a1012f12c404e4055800a013c1e58095003601541a3828b02ee26fc4a4892310c200f44b3409589821774012405582ee2582027c43b003610fc426401b8066026c002801b007f130c2888cf30cfa1ab435780399232123c1d58aa0803700cc00284c30dc62ea400d80e1113d009e25886dc804b0ebc1f583e5012e013c0138025197100ce609800506ca015401980390dd61eaa01cc00500aa1304019809b0796035c04a8039007d035e4b288a912de12c40ea834708820b1a04ac69f05ee0c0c58883470cbe0a14441403f807e1b544b2403f906a00fc400895e807f0d1c36a8859123625843d18757133e1d644d487711056344c13c8a748067001402a84c101ae1a242eb8033150a15c415d8ca5007e08b2019c00500aa130404a803311520bdc180830301da2c42019c095000a035c2eb868901360154260803310d62544495886912d60a2c1a3803d06e2051c0a9888b12fa144c0638a43024e045c5798469194a0f640a08556807b172c08f4033800a14f404d869f05ee0c041818b11070a0a2c1a385cb0c1a244c5fa86370c7e00cc35d8817103a267c3ed8dd713f100ce2eb803d05161304271811713b2072c1638b9f0eb6267c3e087710cc60dc4207814b0065045e34085790a81025606b85a100aa045c45480951145045e08b8951125621a44b5828b0b960d1c540811f8ee21dd43bb899f13ae212440a873f0f820b0c31c8c45053e29ac15086f10a6614dc37b87990c1e0fda08bc28b022e2d2458841178516001434484c1054e0d1c2918a8110be1dc43b9899f109226a416182c70c6e29940e584e313b219ec2bc8cc11495035e002809b00aa13041e5811701ae00e62ee83af07d60f9401c809715e20324027411793061a7c17b830106062c4412b83471a6a03b641c888d10da03b4289864f08d209fa06bc98301ae228c08688a481af2b54291896680ab045c34f801b113e0d1c02a8b7f109a14b40f640558036227c145817712b2035c26a843900a9035e00284c30036227c0bb895917520a2c1a3891710aa24f434f895708ae183429185cb11762a5c5fa8303162218fc440860500fa1aec63c84e315f206f440483331ad6154c0b58067009e0f041ad409b81360bc43aa82cf05e2035c36a811e81af035c04d82f106320cbc1988b1107d205f4450411f8136235a08bc01b12b9035e04d800506ca056437580d70bba045c08f88d509821eac1d7869b07960fac090c2031b15047e1678117800a026c1b286eb01ae1774178811709821a6c6c582b70ea9045e0ac859312b9035e06b809b05e21e8206bc09b06ca1bac00282f1022e1eac26083cd023e2c440908143065a260c06b815712c2353447241438612223a090c34105e22f3c1b681571305047e6db811f02020c5c0ae88df11b2223c240819f04e9047e1788bcf02420c541a3836d0ee21dcc4eb89a91306047c43988be8243237c46c810d11b5045e0ac895d12ae255444f869f0c1a27a2067c5bd08dd026e04d8005019e1b8c3d5811711b6152446c863b0b7a0d1c1a4884916221fdc39385aa822f026c00280cf0dc61eac17882cf036e0c641978b1106ca035c6a683ff110d035e0f28c511769033e178809b01ae00bc46f869f108200141b280cf068e045c46d8db9029e20c4588875f1739045e1d784c3150a1ca40ff81bb03520cec1c8846b1095033e00282f10136035c01785dd11be1a7c29e8365111e045c28980cf1b4a099419b8681048a289a08bc481111e00141d788df0d3e20fc178836510e20cec4e6877113ae048446d8db90696045a090c3af150a091451e41178eee1f043ba873f0c76171432d86610c06184c2cf81950865033e26185ef075e1774178851315e6369413280c5022e02fc34086850fe2289c0c3818505de0cf41ee876d11b501364248816805f237c46c869f107e234439288171046267c3b0877b0242079c0868347019e0d0c017804d1621048646c8523111d035e00280d7056e177426182b91971035e09080d71622050c462832d11160b3c23e88a882870b3c0a141578d561dc43b989d71352301c392896682871aac1a082f11686050c145836b0ee626a439288bf065a22120a1c86d065a2232090c0d71622) (ReplayFast.packedGroup 6 0x14c4097854684eb0c640dd400f89de17241ce860d001e199c335827481ab168406a417782ee0cca1b7c36f0665135629a8332887b10f41994117822e0cca267c6470665132e5d48332845b08b419944c9994a0cca25acde70665122e6ec833289032b4c199447d967a0cca23acbf1066511be2d088e288b327641994457977a0cca220ca3d066510fe3d58332887732ac1994439994e0cca21bcbfb066510d662b833288672f0c199443197f20cca215ca8506651086500833283c3078419944198af20cca20bc5d1066510462d68332881f1a2419944098bae0cca201c5d306650ffe2dc833287ef16cc19943e98b620cca1f3c5b506650f762d7833287b3168432243d18aee0cca1e7c57106650f2e2d083ca870b1684345401183aa1faa007c39d096a13bc52788eb08ed001e0088007001e0e1443382cd1081041e08380de878f108422c43c58ac21fd21e0c1bf0ae632421c8c15b11d10e1600287f2814f029c10643758fba1c9219cc6a506710dce20c83d686e30ddc174436d889e0a34331436b865236121b4cd2119590d8e0ad814d1a410d6e2778a2e835334840d4865a86ab0c4c0dd43338666236a1a5c6b106261b943674347867a0b0a199c34706650d261558a10868f0b344b643438d46139c35d43418c2a2d4a19fc35710290cee35589f486730bec1e3420f82a2331a0c1c567039a083c0c143378d721b0a19ac2dd13721af2199c00512110c7e5f983bb1512003218ec9ef188d063e4d487d9033e063a18dc60d0b921612185c66b096227ea047c15b008e152c04781fc841b136c4c540e58d560b7453680e501ce0832184c731099d0c0e1d883ab15210c0616f88ae85eb0e9c10c874d0f050ae62048017001a00541c78393091d09ee30e8239082e1632101c67d0d5e1ab424a8879001a0efa03bc7b313ae01da0ffc28d03f507960f282030a221b8c13086cb03fe189430f858f0d9229fc5b5420383ca177c2ee82f483cb080c17f82f50a7a09ec0f282b911910bfe16788c88407080c340857314aa3692101c3af14c6289c30f820314aa125a17ac375079237d2179c6ab18cd0bbe314862116d50a8e2b181d505450b865a782a4809301240ad80de85bf188c70b42db853a0d3c1f342b788be2e045e5871c854b171c44a42a38f3a1d7c16242958dae1c12148cb5511c10a3e1548a388517095c43a4289814e0ba2143cb5911c10a16277869f0a5a117c01787b715ae0d641ab815b0f7a1ed4386875f132e321c05d80d684fb0c5c43a42018d66080213dc6e313d6144433b8a1d0d3509e60ca8af9030109d651486ba84cb0a3413d89f284b7185418286c084b31a8430486ba84af050c3d6881d19f1091e3c087a4848b14b425142418646031c096423b853a1d9c3af82c105b6072c6ca413386aa0b7409986de846f0c4c669421f929e2c8a109c67b0cfa1ab461f8a550c4a1254101859c840f130404a845b155d080e15d88c883ff1b3c3668dab0a12187c5b541ed8da61b3c3578a0683cb2dbc67984bf0ce61a6a0ecc689036624220ebc3fb080e18c20ddc6b10d9d0436141810c836f2dbc36641b39346267c0d8c63b0b8a07544d941a98db61b8412c8cca831f186c5494181920e22bc0cf889282fb070c0d78392826f04b409b80fe82ef2a140d781c3072105d6222844d0b15006e1538315037e260400d81df018233044e1880480370a9c00d898082af18ac5954153816e2bba0a7c4290c65052e2868b8881a713b4272847501a502460958091024d050e05c8b0c823f102408f4141831e004c6b2412188c211e208fc015105d04362e5819f03e9035e4488cbb01ae1caa076cc6d1185038606181c30579035e0c082c481a70e342c4409d85462cd204dc6b30481025e013838d0b1233342c240878d66362202ac0bd0869013e6b580670e7100f621382de80671c2c2cc402789d2318a002c0050032009c019803d12d20ebc02788c3010e2372027c033000a006401e8969075e0d1c23880270d72013c28489050a22147c31a8d3b0ae62c0453e8bcf05fe298c0ca88a706da174c3ba896d0e7e380a027c033000a006401e8969004e025c4b1809b097a013c4bb86d108d234ea01ec03300320d1c013803d0a22015201ec019068e00f402ac02f12c500f600c88dd004e00cc04e80050032013c36884bd06ca00f4069888905fe0bd44618b110c4618ac1538b7100aa0b5c29c800b03560884592836300e20a4451140d392fa290c16b846b198500f6013809d0066001400c804f0da212f41a3886706ca00f446186230c562dc42348a430a8222240a982d706da1dc44cf8849145a18ec588829512d900f60198005003212f41a38867129a2194493828715021dc43bb899f0f82034c4b68117109200f406b82c70c6e229c44481cb100e19dc52140d782a600641438a810ee61d3c3b889d7133e0d1c4a68865124e2ba442482c3007a0b1c31c863f0c760a7c53581d90a661cd43a382370ef9027600c809b91ba0064013831903ae2c42043c627065e06fc5808905067d017625889ce809f12f4288867d14f6214a022c6b106321b42013c019004e025c4b140278066006400284bd004e0ebc02e88dd008a230c0df8ba2808b006446e80050066009c4b88045097a0a1c54087730eee26a43e0804e80f303046df405d897a1a042b9861912ed)) (q (ReplayFast.packedGroup 6 0x2dac2ef8aa681a3232416888dc80fb1ac458880050d5e1ab433d807d17a62e2446488dd111e167421983ad0846233c55488ab0506223c0ea82a501972d5439d407d803a1abc358867b00fa0c941668d3b10a6229c2ce84230da60e0419b407d8d622c4400286af0d5a242c5b588930c4a3214219401d8d5e1ab433d83b5003a1674312800516d62f4c1668d3a803b1ab435783b50cfa064c065851b092a007446e8065835e03041fc401d8196146c130807d0b2200741e68065082e1a4c07f82130da60c946c040cb8d5a1abc1da819300fa164400a8017000a1fcc5c4832501961b4c166890481971b94429407d823a1ab435783b50cfa19ec2cb859b01a21b1415d8494803b047435686af076a19ec00e85970b36034431286c5032606bc00a82610f4e1304429401d8d5a1abc1da867d0cf605142ce8193003a01f43d380150a36125406088ce80fb051400e867b0d5a1abc1da859d035e233a00ec6ad0d5e0ed433d859d032611c433e85dd0af2059400981af002e146c130849507c6032c00e807c83271abc356867d005a003428d849482cb1abc33e86ad0af2177433d83b50b3a047423888530a360fe4130849507c6030421781c5048601f6369807d0ab9051635786ad0c4a005400b800d0f4e177469d4123800a2daa08ec6ad0d5e0ed433d811d0b2e166c0dc8bd2823b1ab435783b50cf608142ce8625002a005c00680050fe60b2c5e940ff8a2212fc13040d18d5e1ab433d85970b3618943138099802e2aea03ec6af0d5a1ae41b28b8911aa146c50186d280e7174c00285d904fe224c05e80c30fe601f447081ab02f223e442380b108e20d84068809900e6243435280ff096e13bc44e8ba5192a1aec23187570e3a0e5c40e834f069a2e6c18e87db0e1a241c17186ee81ff0cb405e80c30fe606ac03e8893013211c4068890b055204740b281230baa03fc1118299049503fe03e832d002e265403380fe824701f40918017085a107c094820d0ab61a5c2ab4123844615ec2fb8141032503fe5fb80ff0251047623881230a2e2dac111857b04a209240c985f708de103c0a0409981a20d8405e80c30fe606ac196811d00fa2384058809905be2434352845f1139047644980bd01861fcc03e88e1055206ac196811d190a1062039c07d00e61ae400040d187f60d8444980bd01861fcc03e88e1055206ac19680b108be07b42ba871909a62434352889d0a0e04740b284dd09ae04a4030823f032603441af814500f632140f0416591c2242c642840e823b04740b2816b00f6086c1f741ed921602f406187f300fa238448381ed121a1a9422f840707f6224c15481ab065a034414e862d05461344207841901321374094806106be135c0a2807b03c220ea26bc4d709b1137626e84df0d0d026608e8253013209420f6c0bd01861fcc03e88e103560cb403981ed12162d642e1436188e20d82269c7f308e2152462344d181621434091850709a613444868251190e064448587a903b21a1a2eac575083203542bd8741002d0d8630180bd01861fcc0d585d5121a18344838c4706c2108c2a4c3bd0a92242a1b0c1ab188e0d841fd83bd0a920b5a1b0c57500fa0aa40d5832d0bb62fdc14c80ff06c1176e1968abf13290d8600b8acd0e820264094429986c2088c131825100c20a622eac893017a030c3f9807d03560cb403981ed0da21ab43578337187e26543a0809997ee02642ea45d9800a175e167890a8bab086c03d45d3800a22ba1f5c45502de08b21f2c403097a05dc1d7842b07d60f940dc81c31b0d174620183cf14c509fe13f88d1059a25322dac5b5066b144436741a998b206a200ec51d0039066e352833482671aac09941838336060a2bcc4bd0af1012625d80488b6b12f42da453d8a2229a2292c53d0a49157629e86ec82e714f40b9422d8aba08b22abc5570459156e2ad822c8aab1554116455f8abe08b20b7c16f045905960b2822c82cf059c11645078a0e08b2282c5050459140e281822c88ab1154116450f8a1e08b228bc5170459145628a822c88a7114c11645138a2608b20b5c16b0459146628c822c8a23144411645c78dd208b225fc4bf045905b60b6822c8b871b8c11645b98dce08b225ec4bd045910de31284368b6b19f435686af0af116ce25884a28987130c116427f800a23fa028c07d00a209fa2d8c5a711f9084e35786ad076a084a11dc351047510f61a8843c834b03240d2413b8f5e19944cc831a8123024409d8126845b235c1168962881b065c0fd80470ded091e20683a7048e11422d7c1cb07cd16b62ba83948b431a7c2e28615050634aa2c9c28317b1163e27d8a3f0285162e207841913861542241c46b000e120a116c005169505de0bb80c10459085e0cf8216849b093455e45798e1e00e22bbc4e105d115c61d68d0c8ab300b40654553958e1f345ba45518026088403e8a9882fb08c43174007800e05f210fc007043d0c0e00383028a9f001c2ff401b800e006a13fc00704fd045e00381168a83001c2a04051800e0142116c007045915260038c488a73001c4074535800e3302291c0071a9114060038c2089ff001c40944ed800e26221c7c007071d0e560038394880b001c2024393800e0e4a1fcc00707f104ee003813a89c3001c4a7407b800e01ea17cc8790c59039617c80e486670f3c20b859a825f) (ReplayFast.packedGroup 6 0x147c006890b11ba24e419580c7010a0b2c2f7852d096200ac64789b7038e06240c38185026e0f6c248849507c20eac42989cb0d0e18c41c285f307ed04de195845d0cfa127c5f489c506ee20ac19d82e7162100ae063851f076200ac24a82410cfa0e045f44099898212fc47e832b013100560a888d4801b00344ad800d12060b3446a400d801a0cac19888c8801b0f340068015040602663728137018e35ec1e48d810131080e00a800d0b460b5c10140858002272c28f8bf3082a031c2ab80851b520ed42ca80f3136e0aa429c42d78002272c20a851f11ba34ec063855708d22a246478b67136d080e1018655089623741ba89690506067c160c61116a22e52101c2cb11b9021628f831f17e62a2424a8085002e0e4a09bc51f0bc61b4c1018a488133147c3728a490cfa1b4c35686af002e109424786730cf61a6422b40159192147c0638015092a125c33e89ed0d2e242a00ac0c70a3e0f342eb8015136e19fc67289ed0d2e0b5a00ac031002a272c2128595077d0056018851f0cfa1ac461f80010d5e0264213899d026d00360068015058227b220ec44d0cc5005628f8001002a0b062e1890a802b05fc25f890a801b147c08085b902da1784160867d0d5a1abc20e8017002a0ae400684bf0ff9107628f86d3083a21e4216855b017e083409443d18cf60f443668dab0c6104d60a68359026917e600086cc8a93267c3d98549058917be2dc85b481a312f406841358c2e14c409a4401892a21e420082bc8bdb0f3c319859c8bcb001c15e417f866a1b4c33e86ad1bee123a04bc17f012d178e00086ce8bc316e419a41338266125a08ec491123a125c235811d05cd177e1e783dd08ae13242f984328bb71a7c69e8cee8bb318342eac69f0b1d174e20b84408b47230c2d185d28b7b079c1e6854d096b108425f84b48b470b34455442383aa18342e5869f02e233444d187e709c61fdc41584228b23142435784691201160e22f84a90a5a10ea2bcc4b301b915c626184ca81070bec4398817104620743a987db0105027602c8057053a02721bac2cb114d03962de85630c1a1a941ba8584813b0274072455d8a5a16a229ec46b072504ce23583b1072500ae0638471001600a4015881b02650b06358853d0d9d0a564cf81cd0ace0a5416040f981f20b92233c467093d13d64eb84f5071232b43c286a7043513d636b870509ea17b41c48787038909f62ae830d04f9157665b88e08aaf032418f428981520a222a3c32b10e1137626e85468aab0f3c2cc45498cde127a27ac9d70f6614b4335849d0cca168c65644df86320c9447044dd811a15121fcc0c101920fe200ec0db003a037226cca1b0279135e06e80b301be05241a644d3855e15dc07b807a84b3096461a86bb0cca16146e383a307e9134620b83cf07d107fe02381fe83f3317c0fe81f9051a20f41a6446f81e2335c057835d007510be2738260848f1f044cc858d048e198a211c63b180a19641d3c5290886155209cc139098611f219bc4e105cd04ce1918c79057903a617d898c8107275c3b082fb0d3e18440cf82830b962b7c6578d9918f630d413d858d191619b4335808306a6007c0998d21066e039407384eb0db21c4a073c0e701d20fd20dcc1bf086905be1e78435101a16720b2c3fb080e18b20a8c00502ca240a06cc21b0532054402380d882cf059c0b7807a82cb0b344ad4159800a240a09cc4c30791024635a80f50121048e2828515024504760c3854e81a311a42818976819701bc09c88ee813336a444b812a810b00045f984150029006616b8019112501f615386b1064a0dc2011c3a70f02071200ec0850545000603e80cb003200040dc80d08003032c00c8001169a01f400081af013206fc0658019023a065400e867b02ca108c47e8c390b9e012c25c8023082e12042cb83c3072e0f4c0e487948047032c00c807d000206bc04c842311fa173c0df8c390d62008c0ca81588847000416680ca82cb00040658019003a2c4a000c01d11aa000416940998196047403e86af0d5a19ec2ee842f0b2e00542a740018196000408e8aa90dca30ec447842f1ae214544678a7310e1000635880cb0046006408e807d032a007435786ad0cf61ae404c8a03119222ac44780010b76059420b40018b2e108c00086d2885f032c08e867b0ae1032e065840d800a242a13fc27f08190a1613f828484cb09fc13242db84fe0b6a072c27f01c9034e13f80d2812f09fc04b43f584fe264a066c27f01990fbe13f8cca871b09fc1c643e384fe23c21bdc27f1ad10d8613f8bb886bf09fc6bb434f84fe35021a6c27f0de50cde13f870685bf09fc2c142a584fe2d72151c27f0e590a6613f8c3684c309fc4f9424384fe13d2111c27f07e9086e13f877c842709fc3cf420584fe1bea0f6c27f0e1901b613f806c838b09fc3cc419384fe1bda000c37b0001032e06588dc828b307422f84131631032e0c981450b7601f40df81b9032a229c461804b01960a0c0fe40cb8d62032c5884193828a16ec03e81bf037206543588b11114e230c49c840302cb0a0c0acc29d06a207545c64145864a01f40d781b9023a007435786ad0d6219ec35c85970a9e005421186d30702000208ec6ad0d5e01f43128015001a005c00e881102b21fcc5e982cd1b7d03fe3c8876480fb001435786ad0cf601f406882cb1216))) (q (q (ReplayFast.packedGroup 6 0x81c5ba8362840f001446483c306c6014422584bb079a232c41f81e70b9e3604017852d03120d6446c860d103221141af4189881e105c2ef41859436036a0c1c4ef0d7504861ac8299069a0d9a073c04b0972012406e8c5f017602d406bc34d058e0614162408580a2001446488cb107e14b41428ad711be1ecc1a587c71bf5014600288c9119620fc46780510982130c46a852d010a23641428ad711be280c3de87010ebe2e04516887116220d546b78236810b0014464818311be02145018051119e130446a84c30d3a039c35386a908be14b425388cb107e2b5c3de87b50f661c044cb87c708ee0e8c10d802f07220a62042c051119e130446a845f098614b425388cb107e2b5c3de87b50f662714380875f132e1f1c415802f0f8632b41c8825f06b20a6431c820504c20d840428121074a035a0c1c051119e130446a84c3119620fc142417581760b5a073c4e309e2151c3674027873a117c4cb87d9047a11dc013831b017602d427c838c814b110c2ad401f840e09042e488df003e129c25f88d508be0e7405284e30a0a145423b8c3b17121ebc0c4836b133216342d182d1033e223a052c01f097e235422f84a70482237c052847b0f5e0b444cc888f042e202c2d140a5816202e4438832b02da04b436786d3085a30ea00fc3650482237c0ba85110696231c052801f066a223a052c51106522aa43158c3b0bc1007e025829d0a2211c42e4857f119620fc2d1800d02fe1844141819f10e20bc458d873b0e7a267c0c1874f0fb209ec5c5823304721634108801f072e039c247849705b6117405880a482eb090446f88d502ea0a6c36786d318760cd4315888f0416168a14dc8df11aa0ca42d18335111e082e0258283158105d625c839d0482237c27185190a0a14544388c3b171202e40c4836b08fe168c3d789990b7e085c1b7888e82a7014419a888f00960a6c46c85c9119620fc306833b0c7e18e40a982a106e62bf425985370a660c3c0ba83d7068a1e2c146899f041607b21b9c83110521d7c3ec86bf06350a8646c88cb107e0e7446a839b072e183402585c906e614dc2998b1904ca11343318b9f10061d7c0e682c305420dea1b9c69f15fa34bc184415386762364306869f000a0d4436c8b11061e054c38d871d0f661f644d486bb09c60df41cb839d11aa123c22e837286fb236436c831b0cd60dce259849e861f012c2e481a1074234a43f087df0e8a1e4c622865109660f5a0a9c6d911b2183434f804b02a60e5c1ce88d5061312cc06e80b10926125c22e84e31a4e127a0a9c6d906b20cf431c863f11b2183434f804b0b922324465883f0966037c06e8147061e0d14221844d088a157c14c82610546054c2718cbb08ca040c2b3830886772364306869f0b920014465883f06761c7c39f87590f1e1f6c045430f84ee0a0c1c181e9861e168a045c5c9186a012c25980dd01be022c1618bf5058e19b40f48586811712cc02585c906ae0d640a9844d03fe0a3404583d5196a0f5c15f8b950fee126c63a41538546054c0c9433b8d3e20743fd882b0d76196436d84e3074d0cd600282d111910a6e14d88d900a2090430685c9001e235419a88c90d3e206427984e706760d8e168888e8677138c028844b119620fc296833b06c632d219dc04b0976112c09e87d30f961c043c783731a710cd612086b90efd0c7e255813b88be0e7423b813b149d0a6e2e3820684830014501405180a2081e00288c883631f8c2e0418599760a62028c8cf119620fc168888f030a07542e2805111b218ec0d88aaf040e116c46a84ad03661c6c39d87a903fe0a6c3ad875d0f7e1eec4e082410cda19942b585690fa2096214dc1d5058a1e8c14f835706b20a641f1898484b314dc2568145112207b20d8c1850c760b4444783651406171c34f81b10eb209620d8c69f0c7606c43f38259905632b211dc63b0b8a075430a82830b42196c1ab83590fee200c4cf87450c8209fa028c2d1111e06141b2805111be280c0ea81710fda1c043af87451bc2043458885a30b561ac41a5836b1b562e2428685050a1221c45c088d480a30b44447818516d2168c30685630b8a075412c88d505361f642c28397063e2c4411d85c706ee334427184f700a221c218fc9a90d4a0a74395845d0e2a123a14dc7e502e10966168888f030a075466884ef0b8e080a0d4c4ef132e1f644d4892d068609620c2c365081e322418f82d1119e232c41f869f035223641e784210bbe171c1be837707862d64296828509622c4446a84a3075e289c3de87b3138a1d7c3e3882b135e32b4438863708b2072c0c58185058a35ec14d882705cd0c7e501869a83533224168888f0b96103c465883f0c1a06a42e3869a85af02d41fa41a98d3e00bc29684b106ae0d64422803709461ed43dc89c513521f0441586bb068613cc0d44241812a2b5c46a423b82e21f9c415863b0d3e32b4211420383aa318421141898c06184436681518652168a09bc319066902662958b86810b139423b403988ee118c23083f480571aac11d40158cfa1ab43578303092900462608038801b005428f800d0056026404288fd03ca232448380c706620b3c248849719ca285c525891d112619dc23583b1136e0c0c5f489cb0a0217cc2e18695030a0fa42588010810b147c372834b05a20b34463888f119e321421f402b802a) (ReplayFast.packedGroup 6 0x8c4035425184a2168a127c24f0b45019e03385a28497092c2d1425384a6168a16bc6270b450b0618a85a2835706ac2d141bd837a168a14bc2970b450afe19385a285430cb42d1429b8642168a140c2a7136909964cb87d908f219ac5e842618d620b9a12fc0470501096668f80d68243048416342498ed6168a0a9c1530b45087610e85a2847309242d14211863a168a04cc09904c907c61548d9681ab0a9c4e980d505d907be3e78dfa83d70cbc2d141d3850629da0e8c6030c2a16740dfc1bf0b45070e0e18403153d06e625e897683470f042d1418f860a063a09ec5c50c76113c22387b313ae14b42d486db03a6199c09e83ee81f30d7407c413991223802028c8910f090086010820b00a1038609c842080a30754010840f03e2072c0f385cb0b9e039c26881890786001447e80fb1206117c256838b00a2128405880b90f7a21d4380875f01be28b40a388e104fa0a9c4c08d0701c2004c0788b0311de0b940388dc081f713040bb82d281e7172c073c005120d008601080cb8b9625a204ec45f058612b45ad40798ffa084457f405b8d3e0a741a882fb145a102c16e40578162031c10b895a806b141428a8b708043001448581f103de07ac2dd81d5006a0f3c01083fb080e015c35c85cf1272027411886150c66298c4ad805b11ba22242b68323007e097400482ab08da03cc05780cb0075016e11880051216249c27d805b11ba01e4588409d8d3e001448585a311ba06e40df809d0c0610ac444858f12b5027619383cf0b7606fc2cd842b072e0ecc4ad8c8f08be12b42be8ace81030c341f94079861a0fcc2aa405b85f60d44360881710461d843a9809d0471015e4b88021000a242c0f881d50b9e24e402b895b00f20ecc040852d1b762374192848b191e016c15e8ad701620baa040c97100020014040890a80f307540108971000200144858079010316e42828a8711b901e64b885bb079e165c313859b11ba016e4b8800512160c946df80fb0229015e2e7893912e2101c1e785bb08d2241451383af00f21252010c1d50042015c2e78971127234ec2e8405780ae00840ea85cf127223742e88c6d075e0f3c2dd8a270d72001448581af038636fc29e81a7191e125443c814f0a4a17dc1918b5900b5008602b892703aa073401a895b010213bc2e7852d1aba117c6dd87ad138a11e423b87ff08ce00840d1408192e234ec2dd81d508820e5c00080570b9e36ec4ad845f0a5a0014485892701020c4c36884e313ca11dc326844701ce1ea2040c95b1b7614b45888c2d1aad015e0f881ef03d607540e681d104be256c2e788dd0b7624e41308b710bd2117c002890b124e0a6c22081b9072e168c04082f1064a0c3419189711622222430a8a4709f6015c24c8b2e810324e40dc85a30b7600fc0508441072e15fc002890b124e02044b885b90bf10206256845f006a1a7c30a8ca3112202ec3c286f10df20e243a4856f161219c43de87b5138a0a7415f87010ea6265c415821915fa037c11a808104b10a6e2f483cf000a242c49385bb0396180c69d8c6d0be617dc4b885a307d20fdc33c86770786015c4448323095a0e2c58480b10f7a0af43af8dbf145a016e2378b1080af1a7c22f8035060a13ec12d8751102e016c02b87b316321292130c3cf000a242c1d6843712e21a7c46e84410b36180c21684291b7e09842c7888884c305b41918c7e84bf07542e7893907ca2372120c1b90b4506b60d685a2847b02e41c5407980f2237210bc4ad0715084620c83948363172c0d8420b859a003a103c1fb169e16920e7c19f0b9a0a0c22582c080ef00bc1ab83590a5a18ec2548ad700ee271438d87c710561f0c1c883ef1959054e0008a0c829718342ed413d8a5e127a073c52d13ae1ecc65680990dc219a433384f50939021600788dc8093097c26e81ec803f10f440b400f80a20f3400288c9001e171c02482d1096a014400288c9001e171c168888f0b9e20fc46c801f0d3e18340258153094e12fc46a831f0b1e0e7401384e310e21ed43c6816d07ae110c2ad852914dd0126028800511920b442a6888e801f00144648363010a1aac02488d500a212ec22583cd119620fc02585cf01ce13bc00788d9027a0f0c240863b13fe052c1eb8399073e073c3e487f913ee346431e820a839f13bc22584bb0c7627fc2958531132e26a449686bb0c0e09941fa81cf040d052e27786ab0f161e343c789d713521f2c1a98c5b0d7627dc105413d89de12ec5ba85530f1a1e3c0a689a90f961fec62d86bb1866181c3ea852b04ca1692073c13d10e2001446488df14060cac07388d91af200042f18dab0295039e02885cf0096012446a84bb0896232c41f839d07ae1e2c3ca899f0e02039a042cb110092021446a420b8c0e2e82103c4ef0d3e173c02584bb03f61cf43a1873f13521f3c3fd8c5b0d761f542d2413d809223540288005119229cc1b1404996b22c441038051089612ec1e680051192232c41f83c91b0200bc29682d106b2223c0c4804b0b9e2364024871b0e421c7c3d989d70f221f2c24f83d7027a199c232839b02b60da2024c051000a2324168888f0b9e012c22584bb119620fc02480df02aa21c449788df06be2062103c051000a232c41f8a030d3e081c3c587950f1e275c09a87010f9601240178cad095e0d5c31c84f3085d081e02880051192)) (q (ReplayFast.packedGroup 6 0x36415e8b1111fa1a0c3558c85087a0392067c2cd022e033c0d581bd037e0014001890d0576039c3f983f1023e138c27b8491092a21d4260826906aa0a1a08fc4b1029610fc40c88fc822f0014001811703be0c8416688750162243427b805d82aa017450d8ba6822f2c445ac800281cb1f1c56340d9819206f467440a5818e029441940cf837a06ac29e40a58542031c00f40918cfa0b040d2838b0a79007e147801f0579013e26085410d0a19f429e8535151500ae0998490803f06f429e401b8d5a0daa001c005059a0b3c0018893003e243434f801b0cea19e4339840f0d1e1a4464284230a9a2c440738d3511fa0b040df83670b360cf41d9828906ba1fca00dc2cd0006007c48682cf1126211c00d89030056013c25384c311fa16f402585cf01ce009c1ce87b50e3a1e3456b80df07ae14a40a380a4809f0b34001801f121a0b3c449804f155e15c421180e6809f000c166801f121a006c34d85bb0056240c1678893108e23f425c804b0b7a039c013839d0f6a1e3456b83a707ad00ae166801b1206000c00f890d059e224c27180910d36013c2dd802b01cd024626188fd063e16f4073408b990a2c42027c20309960c7c47e401f83d6028c09186ad062606da00dc2cd000612fc00d890d03d6054c2da85110b220c04369401b859a0ae443a84bf059e224c001804f01ce006c40b899f003e28b4588401f859a0b3c44982b910ea000c25f804f01ce006c40e87db0f1e208c3a28701102e267c211843f11fa1ae434d85bb054e0b040d2808b072e0efc1348d29084a143c0ca827904a2007c11085348117012c306869f097e211c47c808b09660c2436c820f061e135c163404f8d3616ec16682cf112600ae2108aaf03aa05ec47e401b8d3e1ae425f80030afe183421187250d760bc417e84e31622045c00f82a7034a1a1c1c6853c8007170c2e3802b16220a9c1608005121a1a7c0018903097e0ae4346823101ca006c34380e70ac2183402786bb09c61504247811706ba0e5c19e80ce809f0b3c44985cb00360b041538817103a268c3ed81710b0e0e3429a82788007170c2e38005121a1a7c0158b11059e224c42388f905820a9c34a868d00060da41908279051e039c0de860d0b961fcc050804f0d76205c40e89a30fb605c41718587180234a461a86f10ac219ac1d181c5095a14cc21d404f89c613ec43a8091009d000e238869f059e224c42388f9054e02c403982bb10ea2f0427d85d901ce047c1778561079e171431d89c10fda1f943f38701132e26a44158c5b0d76000c301860701b2167c1cb8a6085df1a1c2cc86b505dd047e34080ab19320e4a015c0050b86171c486869f023e0d442fa835f02b20ae406080c905760bdc3f987250552039c2ba802b10622efc20783a086bf31dc0398874823f0b3c2e38005053a0d442e1890d0d3e211c47c8893190a103c08f8195037e06f40d580e70fe618342e580a10d2a0d7c39286bb05ee0ae44818c5b09d21c0c3eb8c01186a0b8c1fa435f990a205c40e843d0fb60f1208fc5c7000a224c642829d06a2170c4868695023e0bc417b82bd051e0ae4341843912060f0c04e411f8d2a170c2e38005121a1a7c08f80e70bea1c9208fc40f0d3e0f3c219843d0c06205c35e40e58572171c340868508d211ac1d880e509c6143c242811f0346039c306835f0a7a06f40d282bd16220bc416786950d4a1b0440b899f000a224c6f0843c86bf1a1414783a905e20d7c58843b188d611a434282b90b8e14d424481ab0422039c1d48b1107620bde17b8d60876318341af43a98582088454c435f83561a941d886bc81cb11ac23486850d0212fc2e3849706be0af419082f116220b3c34a86a501ca0ea407387250763208c342868100550ea61b1859881cb0e5c340853d07620eec1e480e701ca10e21afc1ab0a9d0ae625f82a10572144c063835f0d0a11ac24b854f05790ae628980c7097e1242118c69d0b8e001443a8903097e08c41d080e70c1a007c27185030a1e1aec5b588170d662c4434e867b0d2a10f200fc0e70d3a19f433d8491091e246415d83a905720ff4359801e87531a7433d83fb0d6a007e1df8b1108120bf400f8872857319f4247854105721adc21284270582088412843a1859e0f9420b83c90bbd08c625f85c7000a19f41678893046217dc1cd8b6b0c5a03441cfc54d11f90e6e2128429091d08c631d867d0462039c30681d50362334413b84e30a8232141248b10846306fc568407980f2168a040c231010105fe118817e83af08c40eb439984620f42006c23100190e5611885ec8723381c2d141c18382168a027c04f0b4506960d285a2871b162c2d1438b8aa2168a1b5c36b0b45053e118814e870b08c44ce42ef85de168a1c1c23111dd0df61d485a2851f0a3c2d14181846206020abc1570b45006e00d85a2810f021c2d1437b87be168a1b9c6f50b450dbe22485a286d326042d14367959e168a1b1c9ef0b450d7e32785a286bb2c942d141f7846207da1aacd6b0b450d4e64b85a286772ca42d14335846230e2197c9150b450cb627685a286532e3c2d1432784622c0a190caf90b450c7651d85a28637288c2d1406180c2168a11fc23f0b450a4e14985a2844b08942d14315846218ca189c6230b450bae31085a285b708c4318406380c6168a110c2210b45071e11881c680d7) (ReplayFast.packedGroup 6 0xb40da83c9090100b61088013800e00142dd85c5005a242c4ad802108be12b40428013064a0c8c1868971027e2b84588401383ce242c02683cf0386323c4ad84ad079a004c6df87fd057a02c45e0810100ae0f0c1c483dd07ee1e24339818b0e5e01c43ae87230f76037406d8ad7008e04c4296816080e30b2405982c680af12b443289271612015c3de804700861d7c02ac6410241004e2568927079e079c009805503c60fa41fb867307862c243de875f05920b141638b11067a0d641ab8cd7024501561e781c3191e12b4038807500760154137826b0159015612a84ad124e079c055818b07ee0f0c58487bd0ebe0b2416282c716220d6402a812387c608f409f40ab80e20f3c0e18c8f095a02b413180ab0002048c1308d3b16222d642dc8505150d02b61f483f70ce60f0c19b8b0916221ef43af82c8809b0f3c0e18c8f12b618dc026807100ea09cc138826d04ce00ec04080ab00020c940918a2516220b244e482f2815712b422f8865124e25c434f828501560bc41918b1f027d02ae05581bf06a60c6a055c69f0c2a163c09f816d015502066478dbf010102ae05e805507062c44071805a809b18dc1e781c3191e256c2568865124e190c2fd85f30bfa15b401f8241086a048c4b8804d0d3e0a1430a8677015a02ac0b3858f099204fc1e18323024e2c242718d2682470c944c785b9155600bc059cb0f162101364b8869f0c2a163c09f825d064611bc5888351009a0ce2054c1e905cd020659387fc805b001410585c503ce00b40de890d05a61a7c0038005120612b442388f903ce000c19a86150312163c01083c3027e2c243de87010ebe1d1416482c5058e2c441ac835707c600740bd81f2805b082c00280071206171420783cf005a243400781c300cb14b45ac8afb005e2c440af813f067a274c0568732805b13bc34f85bb095214b42c187c7102e15143298182800f1714003400d90ca249c02e400784ee003409185cb12d210ac2e880070cfa17dc01683fb062a06fc042402d96e221e401680650109001e13b81230b9625a4040842b079e02a4343846b000e0212054c3cf010a070c647400d810209dc0918471000a172c4b483af079e10ac2e8800105ae34ec006846915121a1c05482b50ab1020600282770246171404080ca80bb13dc29684b100ba00bc4d780b701660d643e387d3133e1c0412c408181020f9404240818ba210ac485827912e20b5c69d8b591622020404242798ba210ac1d786770cf21ae404281bf035e069c5ac802f092a2c4419e814f061a2c8a13bc123000a079c2e285cb041605de2608907012a05dc464424b8b9e23f2091cdb1036a08440f3812284630bac0e042118b9e24e2101c2fb162106d60f381b48403143409f41ff8a1604fa0fcc5650c16161a0efc3590549064647e8191121900ce3418597077200ca063c0c7027d076e17d835a80330b3400c40cf875e034406741cd96da00620e2c4ef0d8106f62e18570836f0afc09f41b18a2604fa053c0a70ab506461418615160d05ee0588195050105c60b6813e82b70bf44c6413f827e22220a9c1e9188e08841568201066e0a5c125414b864a1782048c4690121051e4d487d91952186c692413f800a2d8a099c5c70ae1048e1e48188822f18ec2e2865b03661fda072c60d0e4a1f743fa40d381660372067c1ad042102ee06481c10d060d9a051c2ab01820d9a050c0b301b502661a382e880e72a9456b40398006003a008c1bf05ae1672001c011059a00e40588003000a05640398cc910e900e616680050022000c47c88471206033c14782cf112603940ca81bf037a039c3f985cb022e243401c87a90f621ebc4cf89d70e021d144cc8c01026a028c069858d188a183c32580988073004448181bf01ce000c06780a1120612dc01c87d70fc2267c09a870101a6010c05d80dc81a7028425b884711f20962051c0a1096e211c47c83a504b100e62e58903032a12dc42388f91802047c05187cb0ff620ac01c83a301a630d414f81230266090c2728d5a8267240c423829910c5048e14f81cd0b9612dc146844f02b607fc330854b0e7611cc14a40d3896e1bbc1fa8e051856056c14c40399802163455c85890c1e034c2b38038823f0e9405d8ab881471f9c0b889c50eb21cfc38f85cb032a240c25b88f903f2010402588fd145a102458886b101461a5c50a83c30ffd045e00180111206211c47c828481cb000c19081148147028c36683131c260adc43a40d58bba2a7a067c2f103d60a84145890c814b206c00f84948023001406781eb059a0394051869700220acc6724011859a033c00281eb01ca028c34686970022150433e8535003d00460018005059a033c0f580e50146029443a81550676039c3468695059e0064005831d035602c400886af08d2270c36884190322180c31d8c8503622c4413b80d504c20c6c09f81da8023045c1be867b0cfa1a743588011162223f4642843d0e3634e208bc4070d5a0df2072c2cd019e07ac00285090a3629541808c3f0d9a1a34072831d055215ec243868681cb039416680cf000a142418081eb0a3630fc366869703ca039c3468a55059e006429e87f3055611d4642817116221fb4197875f067a1e8a072c005059a033c284830103d6146c61f86cd0d1a1a5c34a80030a3e21d40aa84e3059e006406481bd034a)))) (q (q (q (ReplayFast.packedGroup 6 0x103a004c00900060cd4020890d0c2a045a004c1e700120564027824b0b9605da027c1e7001205640278065120e105c1e7807701f6025203bc003066a0104486861511fa0644025844b0976200c1a28745072e16dc5ca406580060cd4020890d0c2a0194004815900ee23f4025809880ef013c004815900820fc421f404f80060cd40f38041121a1854032800902b223e442380770096011c02188fd07ca241c0be81810d3e020c12388e1103e0a9c39286bb05e20c1427180c7092e013c50b8491057a0c0c0c3811d03ba2c7203bc003066a079c020890d0c2a0194004815901aa23f41f28907030201dc0fe40d580060cd40f38041121a1854032800902b20f3404c8907079205ca04ccb1b033e01de39e87d9028e063c2c684e3018e250a032c07700820194483800902b212fc26088fd010a000c0c88335033e07244014065813200240ac84c10792019425f84d5050d02660f38019010901de17f889280cb00240ac84bf098216c2020c8c90012056402081e5098212fc47e83c90b4e103c20b83cf09060f9c4e981cb15562382020c0410b8601944838003059e073c44940658082170c00189070c220194167889303020cd42e586b9108e14b4258802f16b20cf41ac8357108a238426f803705320a9c13082450ed208243de87b30e021d4c3e38233046a0c1c085810901b501964838003059e2da44494041920e010447e800902b210fc2b1806509621fac0ea801880cb00240ac843f0262238414e8cfd0031010648382cf1126012c00183350012056458d81cf0e7604c4148403381e2021a004c009119100761ab83590e020072004c2cf00ca0024178800300ee309c4868615038a205c3d9804104aa00ca03bc2b700cb00cc00482f10082000c23880e10b86243430a825914e900ce00189070c220b3c4498181066a00cc12688fc8067019405c8907008200cc16788930b96000c30884cb0ae2129c27882650e3a2e9a032c90711f2211c00182cf11260024613890d010609f2019c0090066309c483890d04fa000c47c8847059e020c4494033920e00241788041081e000c01988fd081201dc0de82cf121a224c0c0869f00ca03942b0809880ef0024178847104ae040448683190d8e303c00c4033801212e403b84df121a13ec09d400980120aec167803280ef0e745078c830b862432019c0090082000c44983350066241c0c08611049a23f420480d50ae2019448380090082103c001809900ee0e6448640d58082224c00183350c22093447e84090b9602c420780650132158420c8bd103b203543f0890d0e022eac2e140d58082000c20788930812026420c85d903b102661f383dd039618dc0868b4f031101de2e5861111f2211c25b81a900ee1cf40ec810d083216ba019c00901620104199839702e60f0c2568b0911ea1ed2004c041000611c400482cf057a224c34182ab05520cd43f9809901aa105c019833311fa11f41258603072e12e402583c307a61e543c787450ff607ec0e58bb701e502660018893066a010448381810c22093447e840900ca10e2004c2b100120b3c68389071126000c020840f032a0cd4308824d11fa102404c810d0396172c03284c907ee158431b8bd114320622032c003066a184402080648133224c2e5861101310196032892103121ee431b813e8133224c39d873d0f661f644908bd10ac21322032c7f70f662482004c2cf0082103c001847100120e1420b83cf09920f0c03280e10b86243430a82590d3e03a453a86bb11c20c1427180f1024e04ac0b5806b085a109c2e9406588be25fc3de87b50e021d7c4d48b8100820f3c1558009081e000c238809900ca243204cc61503b6060c47086690d3a03c404c41d9818602f43f940d5857a07c434182ab01aa1fca03bc30504ad010602088f9108e01da020c019000623e442380410b8608ec48640418b8a000c19a863b04c6130c0ea89a5120e1774557845b03b21cec3fb81f503f606540208a2b0cba0fb2131c2cf073e224a12cc8170f660b3c12ac92102e70f3c20b840f07ce0f7421c82710c8617cc2b6413f8b96103c37f8999172a2f942184101820205ca034c10100d103f608080fc824b049409f4129825204fa095c12b027d049e093813e847b0a8409f416b82d604fa118c519027d084628b813e83e7141c09f416382c604fa030c061027d018e031813e8233046409f40c5818a04fa061c0c3027d05a60b4813e83c7147c09f41d3862204fa0e1c331027d06d6195813e835b0c8c09f40bf817e04fa05ec0bd027d019e033813e831b147409f412f8a4204fa07ac0f5027d046e08d813e81df03bc09f4111822204fa078c0f1027d01260978048803b2f8400e40278956009a08ecce5023905fe2f1817e828306340a04153835a054a011c387004506262e581d281c30b3c070417b8d0a17920b6c3590c2d05865b9815882bf0ab41c54137879e070a098c6b1026d017e001805e825b14f429140ab8d5a02aa091c573046101c6282807081230a9c0484019859e0062090c00306e503ce20784d0819700146a540b381260f1a056c3f910f102ae30f8dac80eb146c1c840718b721abc54340578a860d8433085eb0cc5014618b813e803f1a1400f404d8922339400f4013825a04fa003c0070026032a016c3890ace0142009c085059a03cc003c0070026) (ReplayFast.packedGroup 6 0x2dc403682250d66021c3fe80a9066e03dc1bb853b07d5015600a809103d2036402b848f035608841d580550492094414b806880ab00540b2806d0c59005e0248015010a0a6c00b8058809b0d4414e804b09662d5c16187570eba1d8c39182dd0206037a00bc0e70c1a005c023cb11053a0d440ad8703102d005e00a800305b202440d280471ac601340d385030a1e01b400b4047808e079c2f38939009621944938db1094e0f2404180dd01be01ac069820f016e04140a48711069a205c4cf805481071534073860d0d3e005438d871d0e421c0419f84cf0fb226a43e08359186a1aec04181ed09fa13ac3a3821b1a4208542b285f08093005401c897102a216e4024406d8d66057a026c015009a032409681ab012208840364083851a1072036c015091e041c134825080b3005414d817101a9015e06c812c808f001402340498a220ca2023c015021602140018374808702fc0624037825e05da018c67707d10056042800502160b340738611002a039401880a716d2067c1418865000a051c49c81e70bce2e5439d873d0e7e0f2419f818f0ff6133c0a6834106b2023415140318062005449c8005021625c405380370b721444042832502622a1c369817f1622038425380b116c900de073801501ca029c0cf86110506051a018c95b02d60a0c07380151272067c308824c802b0054014c0050416042a00ac015079a039c308892710ca00a434f83050e4a208c40e881f0ea61f6c3e0803108e2029c0cf82830b96020c61a81891b3208cc63d858d04f618fc02c82f4806300a434f80e7002a0c14392881f0f8220743ed88230ea6205c4328927079a18444ad80a7033e0a0c2e5808315be2e2c1718c35031208cc13d81f90c7e08643a4874b0de21e5c036822301d630542284029806200140858971010a0c9401485ef01ce029c2e5828310ca249c00a83cd0c2214b42588155005e21141ab8359032600dc06d87bd0b6500c60c080a6805300140858971010a0c9405381e7002a015c2dc807100522c4435882a7037608dc09f821f013601bc54680fd070a0af2014c0a712b600540c08927079a1aac1a8829d01720072010c2cb01090076256845f01ce0b0c64d809d1b1a1d5c29983890aca265c3c2841304350056002810b01ce008400a82d1003a2da4099401d839a021200ac005021600840b8801501ce249c432801d097a06c40538083162202140e982a7018e0af4009811d06ee00c200ec0050216256c0428015124e219407380a701062c4415385cb033e2da40d6802102e20f34256845f008e0af400e881710461ecc19f874515ae128412f8537006d00760738083033e2da40f3869f0c22316c35d84e309d2004c01481c702f2007431f863902ea010a00ec4ad01ce062400e87f70f6604e2023c005095a249c43280e70106172c0cf8b690d3e1844058825d02f2007431f86390086205c411881d0f661d143d68ad704be0512021c4ad0506316c35d84e90436084c3c287090e9a0e2410c8b09042e1ef402380430ea630f200ec0e70b960a0c308818917ea00744014023842207cc08c8d9f16e10086002810b0416005407383cd0c22249c432804908e2029c14185cb004600840c4802f068618fc0ef4049802a2194493869f01ce18444ad84ef0306205c40e881f1042275c3ed87c10f9e029c0cf85cb068232a461a836d031207e4223866b0c7e2e8425b889d11220122053c00500ca042a030c20b12e10056002810b04160014085801502e225c40da85b9046201840b58113021a09d44298453085a029a0c0cb6901cd05ae002810b016b05f40424015800a042c04282cd000a042c04281ad016a031c23889710c6a00540b586d103ae00bc5ac833d16220a9c591838116e210b400940b5800a042c04282cd00af039c002810b010a06044ad817d096e0a0c432892701ce1844296845f005e27ec1ab83590f7a1ed43dc8845040a064c3a287c100ae02d40cb405788be12dc141861119fe015c13241818b9605f2010c0e7102e20743d987db00420c2c6544021804212c42968548814b031c0c683b70149044608882e4818b03143fe4159836e0a5c196829301de134c0ac812482fb0b2c0e64177840220420b9c1b70036320436741479a0224e2011c2830b9618440cf88030ff21d143ec89a9028e0674600858d068613cc011416b8d7218d4367415d817a030c202415980c61ff2053c2310026029c094413f846e36ac16d410787363312035c5790966041a018c4bd0abe339424b845508a60af4018806a804f172c256886512721314025839d004e1ed43c68ad707ae14a409f414d896633c209fc4430459045e002810a821b070c367410b8012242a04bc7d9132e19ac2318dc7012d04260a685311a1100661568018809f03d4027812909c2040611f82e480c308c403040e791b2039c4b440db8e8a1c04050819681ab031c06d81b1014a12f406a40fb831a019c00940f38aee03bc03d40e781ce0b3448340e982e202f42ad820d0251039e1b280e681cb25a42e4893881c319fc33e840081b7031c11e81b1009903561348012813303c40934095891a359a028c2af05da0d24293805080ef080c4b8406586ea0212030c1b50da501061a58040809f018409440098012232200cc15d0442057c07a82ec801300640018041121a23e442380090476)) (q (ReplayFast.packedGroup 6 0x1acc65e8411028100ee0b8830d054e00440268055003a007c20d8211006f04a4077807b013e0dfc29d855a8063089c0f080808047005c1418615032a01045ca803d1aea1cf200fc011009a0af46b3801c803702144b8869f0022256c0278047081a02141868029009a05c4011801b0422007c01e804080470214206805b005205c402c806b061a0a9c5b886b3045203cc0378455007614ec018809b164603c40208405057a008c1bb855a80632dc43598017008e0a9c026803f009200dc05e803d01e2014452c80af064e00c202dc40d010a25c4008895b009a0fec02d805d0baa185403a80871ace0c8202ec40d010a016c4b8869f0022256c027c58f0c061854027405b8d6a101c1fd830d054e00444ad802902e207cc00b80f50252049c2bb82e903ee02c4049805d06ee0e5c2ad852900e6284a02cc0850596103201ec0bd013100d602c8c80805300a4008895b081a021416588a7006a24e45398115081a000401e8027040203d403e810c807b24e4008895b096e0114271845f095e1bf44fd403580520214008895b008e14b45ac802f15f62c4419e8d5301ea03c4013803e805325c4008895b124e2194142401780be00d2005c011009a007420383fb007a0ef4129825100160a4c11740118052249c00b4009811201fc0048010802f005c206805b0152021202dc017081a029c000808506ea0c94003828300b624e40518195028e2e5457a81ef0e85028e206837500b624e402584bb064a14b45ac8b11054e0af405880c70af2055426c405b8032016c02380a3004e069c54440a98002052a053c0a7010e0212053c04d011201fc00e80850013022400081eb01221b441c7848d063900160028008802f00a400b40158b5a0052052c0ab002902060408014814733ec00a409781760052048c0a30029023e06780148023004400a408d86ce0052044c2d70029021e0df8014810703b400a407f8382005203cc1a3002901d60e8801480db06e400a406b826e0052034c5e30029019e0bd801480bb0e5400a405b8ba2005202ccd7900290006000801480af034400a405582de0052027c241002901361e78014809310d400a404788060052012c025002900fe01f8014808720b400a40419b7e005201bc56d002900d61b4801480672b3400a40279a76005200fc59b002900762ce801480370eb400a4019875e005200bc971022e0194042801500321a7c00b82f1061a2c4400f83e5009a24e200bc0150032007c1f28939003602c400e804b0af21c744d48016803b00540d382a9035e030406483e512721a7c00e8b1105fa013200ec0150442054c03c836303c2140c35a80f902ce0d74176832d06ee136c11c80b30ab5006e00a83e51272012c34f801b060a0a0c00e8b95032a0af4153804d1621007639e874313521c8c035825a803700540f880a306ce1ff405d8da10a0603b200cc015035a0064063801b036205c409380e300b62c4415380f11bb5006e00c8615022a005400c8283018e07c400382a7057a06546df814708d603c42e880ad01360c5200cc015018e07c405183670ffa048c6d080a50065005e30a830514e9005600d801d006a021400a8003022e0a6c00b801912e22d640178b11067a069435882a71aa6098403a835d09fe08945b84019802a000c08b8375002e006400fc86500b9006600c81168037009c4934019802e007c00a801b16b2078c0db8365162201fc358804106de00640ab8043009e03d41bc8101025500ce0ff8b70803f00dc00f8084805b0f0c63280ff07a5007e00a81b7002e00b408a816302d201ec00a80c7036e007c153804704520be2016c015002e045406380fb051e000c0d282a7005a1ff40ff803316e1011e0db816302d20cb4270807b043a04441274037803a00d200dc6b9003a00544ad80cb02c2006c01b403981e2354a00ec0150072007415b8016803b00542388005021600744b8815110ca249c0b58085008e2c4402484e3181e0e04194404981120124355829d0fa20d4400b8e0516aa039c0cc81a10b96005c25b87a90fee24b416f86ef06da0d3a024cb55002e12dc355835102120a743e880e70b961cec3d487c70fae023c496811f03da0d34121852b0f35011e0a886b1008e0e040b94047854e017c1bd802d0066320200ec0150072005c34f86b9021e060c00b8823102e12dc0b584ef026a039c40e87ad125a207c3e087db133e219449386b9021e172c171836d01ad005e00b801d006b009c4ad401d803a009e00a8038803b011c002810b002a009c00e808502e206dc153805f005a08440f98b710d6608941bb80a8803b0214588803510ca249c34f8055190a007414e869f06a2039c25c813b09d22e1425c839d0b96012202ac00506ea042a013c0050216011c0b88015036e029c0f3802705aa0a9c02f802d042207cc5b886b3044a01b4019808702b2048408d8238805b004c093806700c603c407a8b7100da1ff2013cb11014e219449380350d3e321401383cd003b0a741a880e708be007404e802d1b19009e053803501ce005c002810b008e05c40134049932e1f6404b80cc808f00d42ec80e6806b0054002810b010a000c14d89710b72006c01a8328802f005c08b402b825a03240154017802e0164042401781ce01243068047002a02140018049002e12f435c81e901b20a9c02a85030a1e) (ReplayFast.packedGroup 4 0xb34007800a802700d4034400b805210340058011810a00062dc800100e2009c4c7400b80b2229c042801112b625c4026801b004624e4005801f010e020c009801d09f60e5c018401f92e22c441a8829d00ee18540198a47099a066a009c085081a06b40148171004624e402c88a70016173c008895b0972012c00d8b1112e21a7c02680870106015400e825304a20e5c14b8209031635fc0098211012a2dc400f81250bfa19e4071802d07fd004e0d6817100260dfc074400b804624e400d8059114e0214008895b12e210342638033006e0a6c00586030ba900de008895b00b2229c00d80231272131c01984b900962c44042840d005205c40d681f3002602c45ab4013811a004c0318c8e8067173c4b88b1106a20a7434f892710ca01dc30a828306722b7c0cd8c8b102e1114226816d0c72275c637400b810e002a011c01b16220d4414e801112b6008c2998c9a80470f3400d8b1106a20a744b8869f0022256c49382c3013a1d5c3ac8389135220ac3c28c5b0a7e086a00dc059114e02144b8801112b6013400d8939004613ec018839700ea1752018c0b90972012c2c0402380b2229c00d893900b61034042830d054e25c434f8011005201340b8801700460af402180bd04ba030c0298031007600f45b8814f083e00cc01b403d8022))) (q (q (ReplayFast.packedGroup 3 0x241ba8283000e249c43281d50aba00bc38d873b06b20d5c13f84b10141002604480090122025c00a400b8032078c063800b0929005e0028155027a06142a5400d841625c4042800d12b6001400b82cb114e050c0d987a8801b001403283cb001a12f404282cb004a16ec02b8019002e0084271850f0c76007430a801e804300140068065079612f404282cb004a16ec00c801700da00ac340808f00ea0c142c9401f84b60a0c4f0401d80f22dc2006c20b12e2008400b800d114d005e00b82cd001e005e002808510ca249c4b883750476001400b808a80370a9c0d686b501ea0dc2005c46b00cd001600580050016) (ReplayFast.packedGroup 2 0x1c1668938801b001405a854d000a0214003890f109e24e411d8002800f001c166800f000f00340088085001a001c4ad84b7124e2194005815509e202e416588a7002e2e4a005c005064a05f40098c8516220a9c00d8027008a320411483d9014a08ac0ae82bd06ee00e40204007800a0034192800b02aa)) (q (ReplayFast.packedGroup 1 0xb340004003800a18ec042800700060b340028085064a075431d800b14e6256c004828305c21692001c0050b8a07544b8800300960a0c1034007810a) (ReplayFast.packedGroup 0 0x117001a021405a800300c2))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  intro h12 h26 h27 h43 h56 h58 h60 h63 h64 h92 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u43 (R u27 (R u12 Z503 12) 27) 43)
  have u76 := (R u12 Z546 12)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3831,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u92 Z1001 92),(R u101 Z1896 101),Z2748⟩,⟨⟨(R u7 Z336 7),Z3971,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1194,Z2144,(R u121 Z2942 121)⟩,⟨⟨Z652,Z4069,Z652,Z652⟩,Z1515,Z2353,Z3339⟩,⟨(R u1 Z827 1),(R u92 Z1651 92),Z2551,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1054,(R u101 Z1935 101),Z2786⟩,⟨⟨Z387,Z3992,Z387,Z387⟩,(R u57 (R u27 Z1251 27) 57),(R (R u43 (R Z2194 u11 11) 43) u59 59),(R u57 Z3110 57)⟩,⟨⟨Z695,Z4092,Z695,Z695⟩,Z1537,Z2375,Z3436⟩,⟨Z880,Z1728,Z2594,Z3689⟩⟩,⟨⟨⟨Z141,(R Z3904 u26 26),Z141,Z141⟩,Z1115,(R u101 (R u71 Z2000 71) 101),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨Z476,Z4012,Z476,Z476⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2263,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 Z746 71),Z4118,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u63 Z1557 63),Z2444,Z3512⟩,⟨Z909,Z1763,Z2651,Z3737⟩⟩,⟨⟨⟨Z287,Z3929,Z287,Z287⟩,(R u71 Z1158 71),(R u57 Z2070 57),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4050,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,Z1487,Z2325,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z782,Z4148,Z782,Z782⟩,(R (R Z1602 u91 91) u127 127),Z2488,Z3589⟩,⟨Z956,Z1858,Z2689,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3837,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1023,(R u101 (R Z1904 u69 69) 101),Z2758⟩,⟨⟨(R u7 Z341 7),(R Z3977 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1199,Z2152,(R u121 Z3027 121)⟩,⟨⟨Z666,Z4074,Z666,Z666⟩,(R Z1525 u26 26),Z2361,Z3380⟩,⟨(R u65 Z847 65),(R u37 (R u1 Z1672 1) 37),(R Z2565 u58 58),Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1064,(R u101 Z1939 101),Z2798⟩,⟨⟨(R u65 Z421 65),Z3997,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 Z1270 121),(R u43 Z2224 43),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z702,(R Z4098 u60 60),Z702,Z702⟩,Z1541,Z2382,Z3452⟩,⟨Z894,Z1735,(R Z2616 u59 59),Z3707⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3910,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1123,(R u56 Z2027 56),(R u56 Z2862 56)⟩,⟨⟨Z486,(R Z4019 u26 26),Z486,Z486⟩,(R (R u27 (R Z1367 u11 11) 27) u59 59),(R u37 Z2278 37),Z3204⟩,⟨⟨(R u12 Z759 12),Z4122,(R u12 Z759 12),(R u12 Z759 12)⟩,(R u63 Z1562 63),(R Z2460 u64 64),Z3521⟩,⟨Z914,(R Z1813 u107 107),(R u56 Z2659 56),Z3759⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3935,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1167 71),(R u121 Z2096 121),(R u57 Z2925 57)⟩,⟨⟨Z609,Z4054,Z609,Z609⟩,Z1496,Z2335,Z3309⟩,⟨⟨Z798,(R Z4155 u60 60),Z798,Z798⟩,(R Z1627 u28 28),(R u57 Z2499 57),Z3599⟩,⟨Z971,Z1867,Z2700,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,(R u37 Z1909 37),(R u56 Z2766 56)⟩,⟨⟨(R u71 Z362 71),Z3983,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1209,(R Z2166 u122 122),(R u92 Z3088 92)⟩,⟨⟨Z680,Z4080,Z680,Z680⟩,Z1529,Z2367,Z3386⟩,⟨(R u65 Z856 65),(R u101 (R u65 Z1698 65) 101),Z2580,Z3656⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,Z1958,(R Z2802 u120 120)⟩,⟨⟨Z440,Z4003,Z440,Z440⟩,(R u92 Z1316 92),(R u43 (R u12 Z2230 12) 43),(R u121 Z3138 121)⟩,⟨⟨(R u7 Z714 7),Z4105,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1545,(R u63 Z2392 63),Z3477⟩,⟨Z901,Z1753,Z2642,Z3715⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3916,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1127,Z2033,(R u56 Z2869 56)⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4023 u26 26),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,(R u92 Z1438 92),(R u101 Z2307 101),(R Z3209 u122 122)⟩,⟨⟨(R u12 Z769 12),Z4128,(R u12 Z769 12),(R u12 Z769 12)⟩,(R u63 (R u27 Z1566 27) 63),Z2480,Z3531⟩,⟨(R u27 Z922 27),Z1831,Z2675,Z3763⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z3962 u26 26),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1174 71),Z2117,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z631,Z4059,Z631,Z631⟩,Z1500,Z2342,Z3321⟩,⟨⟨(R Z805 u76 76),(R Z4165 u60 60),(R Z805 u76 76),(R Z805 u76 76)⟩,(R (R Z1631 u28 28) u64 64),(R u121 Z2516 121),Z3614⟩,⟨Z980,(R u37 Z1875 37),Z2722,Z3806⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3874,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1049 u5 5),(R u37 Z1913 37),Z2770⟩,⟨⟨(R u71 Z368 71),Z3987,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1233 u120 120),(R u43 Z2175 43),(R u92 Z3098 92)⟩,⟨⟨Z685,Z4086,Z685,Z685⟩,Z1533,Z2371,Z3408⟩,⟨Z868,Z1723,(R Z2589 u122 122),Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3900,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1102,(R u37 (R u7 Z1974 7) 37),(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨(R u12 Z453 12),Z4007,(R u12 Z453 12),(R u12 Z453 12)⟩,(R u92 Z1326 92),(R u12 Z2238 12),Z3158⟩,⟨⟨(R u71 Z736 71),(R Z4111 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1550,Z2412,Z3505⟩,⟨Z905,Z1757,Z2646,Z3721⟩⟩,⟨⟨⟨Z264,Z3925,Z264,Z264⟩,(R u7 Z1137 7),(R Z2060 u120 120),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R (R u12 (R Z567 u11 11) 12) u28 28),(R Z4028 u26 26),(R (R u12 (R Z567 u11 11) 12) u28 28),(R (R u12 (R Z567 u11 11) 12) u28 28)⟩,Z1447,(R u101 Z2316 101),(R u63 Z3231 63)⟩,⟨⟨(R u12 Z775 12),Z4135,(R u12 Z775 12),(R u12 Z775 12)⟩,(R u63 (R u27 Z1572 27) 63),Z2484,Z3575⟩,⟨Z940,Z1845,Z2682,Z3776⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3967,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1187,(R Z2140 u58 58),(R u121 Z2938 121)⟩,⟨⟨Z641,Z4065,Z641,Z641⟩,Z1508,Z2346,Z3327⟩,⟨Z811,Z1642,(R u121 Z2529 121),Z3618⟩,⟨(R Z994 u28 28),(R u101 Z1890 101),(R u101 Z2736 101),Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3832,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u92 Z1010 92),(R u101 Z1898 101),Z2753⟩,⟨⟨(R u7 Z338 7),Z3973,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u56 Z1195 56),Z2145,(R u121 Z2943 121)⟩,⟨⟨Z653,Z4070,Z653,Z653⟩,Z1516,Z2356,Z3341⟩,⟨Z833,Z1656,Z2560,Z3641⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1056,(R u101 Z1936 101),Z2788⟩,⟨⟨(R u1 Z392 1),Z3993,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1253 57),(R (R u43 (R Z2195 u11 11) 43) u59 59),(R u57 Z3111 57)⟩,⟨⟨Z696,Z4093,Z696,Z696⟩,Z1538,Z2376,Z3437⟩,⟨(R Z885 u26 26),Z1729,Z2606,Z3690⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3907,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1119,Z2011,(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z483,(R Z4014 u60 60),Z483,Z483⟩,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2266,Z3187⟩,⟨⟨(R u71 Z748 71),Z4119,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u27 Z1558 27),Z2450,Z3514⟩,⟨Z910,Z1765,(R u56 Z2653 56),Z3746⟩⟩,⟨⟨⟨Z290,Z3930,Z290,Z290⟩,(R u71 Z1161 71),(R u57 Z2074 57),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z599,Z4051,Z599,Z599⟩,Z1489,Z2329,Z3302⟩,⟨⟨Z787,(R Z4150 u60 60),Z787,Z787⟩,(R (R Z1604 u91 91) u127 127),(R u57 Z2490 57),Z3591⟩,⟨(R Z964 u91 91),Z1861,Z2693,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3840,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1024,Z1905,Z2760⟩,⟨⟨(R u7 Z342 7),Z3978,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u56 Z1200 56),Z2158,(R (R (R Z3050 u91 91) u107 107) u127 127)⟩,⟨⟨Z671,(R Z4076 u60 60),Z671,Z671⟩,(R Z1526 u26 26),Z2362,Z3382⟩,⟨(R u65 Z849 65),(R u37 (R u1 Z1677 1) 37),(R Z2566 u58 58),Z3652⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1067,(R u101 Z1940 101),Z2799⟩,⟨⟨(R u65 Z422 65),(R Z3999 u26 26),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u121 Z1271 121),(R u43 Z2225 43),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z703,Z4099,Z703,Z703⟩,Z1542,(R u63 Z2385 63),Z3467⟩,⟨Z895,Z1749,(R Z2618 u59 59),Z3708⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3913,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1124,(R u56 Z2028 56),(R u56 Z2863 56)⟩,⟨⟨(R Z487 u76 76),(R Z4020 u26 26),(R Z487 u76 76),(R Z487 u76 76)⟩,(R u92 Z1431 92),(R u37 Z2285 37),(R Z3205 u122 122)⟩,⟨⟨(R u12 Z764 12),Z4123,(R u12 Z764 12),(R u12 Z764 12)⟩,(R u63 Z1563 63),(R Z2461 u64 64),Z3524⟩,⟨Z917,(R Z1817 u107 107),(R u56 Z2660 56),Z3760⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3936,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1169 71),(R u121 Z2100 121),(R u57 Z2926 57)⟩,⟨⟨Z612,Z4055,Z612,Z612⟩,Z1497,Z2339,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z799,Z4156,Z799,Z799⟩,(R (R Z1628 u28 28) u64 64),(R u57 Z2503 57),Z3602⟩,⟨Z974,Z1868,(R u37 Z2703 37),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1041,(R u37 Z1910 37),(R u56 Z2767 56)⟩,⟨⟨(R u71 Z364 71),Z3984,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1210,(R Z2167 u122 122),Z3095⟩,⟨⟨Z682,Z4082,Z682,Z682⟩,Z1530,Z2368,Z3388⟩,⟨Z859,(R u101 (R u65 Z1703 65) 101),Z2583,Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3897,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1098,(R u37 (R u7 Z1962 7) 37),(R Z2803 u120 120)⟩,⟨⟨(R u12 Z441 12),Z4004,(R u12 Z441 12),(R u12 Z441 12)⟩,(R u92 Z1317 92),(R u43 (R u12 Z2232 12) 43),(R u121 Z3149 121)⟩,⟨⟨(R u7 Z720 7),Z4107,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1546,(R u63 (R u43 Z2394 43) 63),Z3495⟩,⟨Z902,Z1754,Z2643,Z3716⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3920,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1128,Z2048,(R u56 Z2871 56)⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4024 u26 26),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,(R u92 (R (R Z1441 u76 76) u91 91) 92),(R u101 Z2310 101),(R Z3210 u122 122)⟩,⟨⟨(R u12 Z770 12),Z4129,(R u12 Z770 12),(R u12 Z770 12)⟩,(R u63 Z1568 63),Z2481,Z3534⟩,⟨Z924,Z1842,Z2676,Z3764⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3964,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1175 71),Z2122,(R u121 Z2935 121)⟩,⟨⟨Z632,Z4060,Z632,Z632⟩,Z1502,Z2343,Z3322⟩,⟨(R Z807 u76 76),(R (R Z1632 u28 28) u64 64),(R u121 Z2519 121),Z3615⟩,⟨(R Z991 u28 28),(R u37 Z1876 37),(R u101 Z2729 101),Z3809⟩⟩⟩,⟨⟨⟨⟨Z35,Z3875,Z35,Z35⟩,Z1050,(R u101 Z1932 101),Z2771⟩,⟨⟨(R u71 Z369 71),Z3988,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1235,(R u43 Z2181 43),(R Z3099 u122 122)⟩,⟨⟨Z687,Z4089,Z687,Z687⟩,Z1534,Z2372,Z3432⟩,⟨Z871,Z1724,(R Z2591 u122 122),Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3901,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1108,(R u101 (R u71 Z1988 71) 101),(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨(R u12 Z455 12),Z4008,(R u12 Z455 12),(R u12 Z455 12)⟩,(R u92 Z1328 92),(R u12 Z2241 12),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z739 71),Z4112,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1552,(R (R Z2434 u107 107) u127 127),Z3508⟩,⟨Z906,Z1758,Z2647,Z3722⟩⟩,⟨⟨⟨Z267,Z3926,Z267,Z267⟩,(R u7 Z1139 7),(R Z2061 u120 120),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R (R u12 (R Z569 u11 11) 12) u28 28),(R Z4029 u26 26),(R (R u12 (R Z569 u11 11) 12) u28 28),(R (R u12 (R Z569 u11 11) 12) u28 28)⟩,Z1469,(R u101 Z2317 101),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u12 Z776 12),(R Z4137 u60 60),(R u12 Z776 12),(R u12 Z776 12)⟩,Z1581,Z2485,Z3577⟩,⟨Z944,Z1846,Z2683,Z3778⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3968,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u56 Z1189 56),(R Z2141 u58 58),(R u121 Z2939 121)⟩,⟨⟨Z644,Z4066,Z644,Z644⟩,Z1509,Z2348,Z3328⟩,⟨(R u1 Z814 1),(R u92 Z1644 92),(R u121 Z2532 121),Z3619⟩,⟨(R Z995 u28 28),(R u101 Z1891 101),(R u101 Z2740 101),Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3833,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u92 Z1011 92),(R u101 Z1899 101),(R u56 Z2754 56)⟩,⟨⟨(R u7 Z339 7),Z3974,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1196,Z2148,(R u121 Z2944 121)⟩,⟨⟨Z664,Z4072,Z664,Z664⟩,Z1520,Z2358,Z3351⟩,⟨(R u65 Z840 65),Z1659,(R Z2562 u58 58),Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1058,(R u101 Z1937 101),Z2796⟩,⟨⟨(R Z410 u11 11),Z3994,(R Z410 u11 11),(R Z410 u11 11)⟩,(R u57 Z1254 57),(R (R u43 (R Z2196 u11 11) 43) u59 59),(R u57 Z3112 57)⟩,⟨⟨Z699,Z4094,Z699,Z699⟩,Z1539,Z2379,Z3439⟩,⟨Z891,Z1732,Z2613,Z3691⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3908,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1120,(R u56 Z2023 56),(R (R Z2857 u120 120) u127 127)⟩,⟨⟨Z484,Z4015,Z484,Z484⟩,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R (R Z2273 u76 76) u107 107),Z3192⟩,⟨⟨Z754,Z4120,Z754,Z754⟩,(R u27 Z1559 27),(R Z2456 u64 64),Z3515⟩,⟨Z911,(R u43 Z1773 43),(R u56 Z2654 56),Z3756⟩⟩,⟨⟨⟨Z291,(R Z3933 u60 60),Z291,Z291⟩,(R u71 Z1163 71),(R u57 (R u43 Z2076 43) 57),(R u57 Z2923 57)⟩,⟨⟨Z602,Z4052,Z602,Z602⟩,Z1494,Z2330,Z3303⟩,⟨⟨Z788,Z4151,Z788,Z788⟩,Z1606,(R u57 Z2493 57),Z3594⟩,⟨(R Z968 u91 91),Z1865,(R Z2696 u120 120),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3841,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1025,(R u37 Z1906 37),(R u56 Z2764 56)⟩,⟨⟨(R u7 Z343 7),Z3980,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u56 Z1201 56),Z2161,(R u92 Z3085 92)⟩,⟨⟨Z678,Z4077,Z678,Z678⟩,Z1527,Z2365,Z3384⟩,⟨(R u65 Z851 65),(R u37 (R u1 Z1678 1) 37),(R Z2567 u58 58),Z3653⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1072 u69 69),(R u101 Z1941 101),(R Z2800 u120 120)⟩,⟨⟨(R u65 Z431 65),Z4001,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1279 121),(R u43 (R u12 Z2227 12) 43),(R u121 Z3136 121)⟩,⟨⟨Z704,Z4100,Z704,Z704⟩,Z1543,(R u63 (R u43 Z2388 43) 63),Z3469⟩,⟨Z897,Z1750,Z2629,Z3710⟩⟩,⟨⟨⟨Z164,Z3914,Z164,Z164⟩,Z1125,(R u56 Z2030 56),(R u56 Z2865 56)⟩,⟨⟨(R Z488 u76 76),(R Z4021 u26 26),(R Z488 u76 76),(R Z488 u76 76)⟩,(R u92 Z1433 92),(R u37 Z2291 37),(R Z3206 u122 122)⟩,⟨⟨(R u12 Z765 12),(R Z4126 u60 60),(R u12 Z765 12),(R u12 Z765 12)⟩,(R u27 Z1564 27),Z2464,Z3525⟩,⟨(R u27 Z919 27),Z1818,Z2663,Z3761⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3960,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1171 71),(R u121 Z2109 121),(R u57 Z2927 57)⟩,⟨⟨(R Z621 u5 5),Z4056,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1498,Z2340,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z800,(R Z4159 u60 60),Z800,Z800⟩,(R (R Z1629 u28 28) u64 64),(R u57 Z2506 57),Z3604⟩,⟨Z976,Z1869,(R u37 Z2712 37),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1044 u5 5),(R u37 Z1911 37),(R u56 Z2768 56)⟩,⟨⟨(R u71 Z366 71),Z3985,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1220,(R Z2168 u122 122),(R u92 Z3096 92)⟩,⟨⟨Z683,Z4084,Z683,Z683⟩,Z1531,Z2369,Z3390⟩,⟨Z864,(R u101 (R u65 Z1704 65) 101),Z2586,Z3660⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3898,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1099,(R u37 (R u7 Z1971 7) 37),(R Z2805 u120 120)⟩,⟨⟨(R u12 Z444 12),Z4005,(R u12 Z444 12),(R u12 Z444 12)⟩,Z1322,Z2234,(R u121 Z3150 121)⟩,⟨⟨(R Z728 u11 11),Z4108,(R Z728 u11 11),(R Z728 u11 11)⟩,Z1547,(R u63 Z2398 63),Z3500⟩,⟨Z903,Z1755,Z2644,Z3718⟩⟩,⟨⟨⟨Z259,Z3921,Z259,Z259⟩,Z1129,Z2055,(R u56 Z2875 56)⟩,⟨⟨(R u12 Z557 12),(R Z4025 u26 26),(R u12 Z557 12),(R u12 Z557 12)⟩,(R u92 (R (R Z1444 u76 76) u91 91) 92),(R u101 Z2311 101),(R u63 Z3225 63)⟩,⟨⟨(R u12 Z771 12),Z4133,(R u12 Z771 12),(R u12 Z771 12)⟩,(R u63 Z1569 63),Z2482,Z3572⟩,⟨(R u27 Z926 27),Z1843,Z2677,Z3774⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3965,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1177,Z2135,(R u121 Z2936 121)⟩,⟨⟨Z635,(R Z4062 u60 60),Z635,Z635⟩,Z1503,Z2344,Z3324⟩,⟨(R Z809 u76 76),(R u92 Z1638 92),(R u121 Z2523 121),Z3616⟩,⟨(R Z992 u28 28),(R u37 (R Z1888 u5 5) 37),(R u101 Z2732 101),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1051,(R u101 Z1933 101),Z2772⟩,⟨⟨(R u71 Z370 71),Z3989,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 (R u27 Z1248 27) 57),(R (R u43 Z2191 43) u59 59),Z3105⟩,⟨⟨Z689,Z4090,Z689,Z689⟩,Z1535,Z2373,Z3433⟩,⟨Z876,Z1726,(R Z2592 u122 122),Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3902,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1109,(R u101 (R u71 Z1997 71) 101),(R u56 Z2813 56)⟩,⟨⟨Z472,Z4010,Z472,Z472⟩,(R Z1339 u122 122),Z2260,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u71 Z740 71),Z4114,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1553,Z2435,Z3509⟩,⟨Z907,Z1760,(R u56 Z2648 56),Z3724⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3927,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1148 7),Z2064,(R u56 Z2882 56)⟩,⟨⟨(R (R u12 (R Z570 u11 11) 12) u28 28),(R (R Z4031 u26 26) u60 60),(R (R u12 (R Z570 u11 11) 12) u28 28),(R (R u12 (R Z570 u11 11) 12) u28 28)⟩,Z1470,(R u101 Z2320 101),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u12 Z777 12),Z4138,(R u12 Z777 12),(R u12 Z777 12)⟩,Z1582,Z2486,Z3578⟩,⟨Z947,Z1850,Z2687,Z3780⟩⟩,⟨⟨⟨Z334,Z3969,Z334,Z334⟩,(R u56 Z1191 56),(R Z2142 u58 58),(R u121 Z2940 121)⟩,⟨⟨(R Z647 u69 69),Z4067,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1510,Z2349,Z3333⟩,⟨(R u1 Z817 1),(R u92 Z1645 92),Z2537,Z3620⟩,⟨(R Z996 u28 28),(R u101 Z1892 101),(R u101 Z2742 101),Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3835,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1019,(R u101 Z1901 101),(R u56 Z2755 56)⟩,⟨⟨(R u7 Z340 7),Z3975,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u56 Z1197 56),Z2150,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z665,Z4073,Z665,Z665⟩,(R Z1523 u26 26),Z2359,Z3372⟩,⟨(R u65 Z843 65),(R u37 (R u1 Z1666 1) 37),(R Z2563 u58 58),Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1060,(R u101 Z1938 101),Z2797⟩,⟨⟨(R u65 Z418 65),(R Z3996 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 Z1268 121),Z2223,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z701,(R Z4097 u60 60),Z701,Z701⟩,Z1540,Z2380,Z3446⟩,⟨Z892,Z1734,(R Z2615 u59 59),Z3694⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3909,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1121,(R u56 Z2025 56),(R u56 Z2860 56)⟩,⟨⟨Z485,(R Z4018 u26 26),Z485,Z485⟩,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2276,Z3200⟩,⟨⟨Z758,Z4121,Z758,Z758⟩,(R u63 (R u27 Z1560 27) 63),(R Z2458 u64 64),Z3519⟩,⟨Z913,Z1788,Z2657,Z3758⟩⟩,⟨⟨⟨Z293,(R Z3934 u60 60),Z293,Z293⟩,(R u71 Z1165 71),(R u57 (R u43 Z2080 43) 57),(R u57 Z2924 57)⟩,⟨⟨Z605,Z4053,Z605,Z605⟩,Z1495,Z2332,Z3306⟩,⟨⟨Z794,Z4153,Z794,Z794⟩,Z1609,(R u57 Z2497 57),Z3596⟩,⟨Z970,Z1866,(R Z2699 u120 120),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1028,(R u37 Z1907 37),(R u56 Z2765 56)⟩,⟨⟨(R u7 Z344 7),(R Z3981 u26 26),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u56 Z1202 56),(R Z2164 u122 122),(R u92 Z3087 92)⟩,⟨⟨Z679,Z4079,Z679,Z679⟩,Z1528,Z2366,Z3385⟩,⟨(R u65 Z853 65),(R u101 (R u65 Z1692 65) 101),Z2579,Z3654⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1075 u69 69),Z1957,(R Z2801 u120 120)⟩,⟨⟨Z436,Z4002,Z436,Z436⟩,(R u121 Z1280 121),(R u43 Z2228 43),(R u121 Z3137 121)⟩,⟨⟨(R u7 Z713 7),Z4104,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1544,(R u43 Z2389 43),Z3475⟩,⟨Z899,Z1752,Z2641,Z3712⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3915,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1126,(R u56 Z2031 56),(R u56 Z2866 56)⟩,⟨⟨(R Z490 u76 76),(R Z4022 u26 26),(R Z490 u76 76),(R Z490 u76 76)⟩,(R u92 Z1435 92),Z2299,(R Z3207 u122 122)⟩,⟨⟨Z768,(R Z4127 u60 60),Z768,Z768⟩,(R u27 Z1565 27),Z2475,Z3528⟩,⟨Z921,Z1825,(R u56 Z2666 56),Z3762⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3961,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1172 71),(R Z2112 u107 107),(R u57 Z2928 57)⟩,⟨⟨Z628,Z4058,Z628,Z628⟩,Z1499,Z2341,Z3319⟩,⟨⟨Z804,Z4160,Z804,Z804⟩,(R Z1630 u64 64),Z2511,Z3613⟩,⟨Z977,Z1870,(R u37 Z2716 37),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1046 u5 5),(R u37 Z1912 37),(R u56 Z2769 56)⟩,⟨⟨(R u71 Z367 71),Z3986,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1222,(R Z2169 u122 122),(R u92 Z3097 92)⟩,⟨⟨Z684,Z4085,Z684,Z684⟩,Z1532,Z2370,Z3401⟩,⟨Z865,Z1712,(R Z2588 u122 122),Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3899,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1100,(R u37 (R u7 Z1973 7) 37),Z2806⟩,⟨⟨(R u12 Z451 12),Z4006,(R u12 Z451 12),(R u12 Z451 12)⟩,(R u92 Z1325 92),(R u12 Z2236 12),(R Z3155 u127 127)⟩,⟨⟨(R u71 Z733 71),Z4109,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1548,(R u63 (R u43 Z2401 43) 63),Z3501⟩,⟨Z904,Z1756,Z2645,Z3719⟩⟩,⟨⟨⟨Z261,Z3922,Z261,Z261⟩,(R u7 Z1135 7),(R Z2058 u120 120),(R u56 Z2878 56)⟩,⟨⟨(R u12 Z564 12),(R Z4027 u26 26),(R u12 Z564 12),(R u12 Z564 12)⟩,(R u92 (R (R Z1445 u76 76) u91 91) 92),(R u101 Z2313 101),(R u63 Z3226 63)⟩,⟨⟨Z774,Z4134,Z774,Z774⟩,(R u63 (R u27 Z1571 27) 63),Z2483,Z3574⟩,⟨(R u27 Z935 27),Z1844,Z2681,Z3775⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3966,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1182,(R Z2138 u58 58),(R u121 Z2937 121)⟩,⟨⟨Z637,Z4063,Z637,Z637⟩,Z1504,Z2345,Z3325⟩,⟨(R Z810 u76 76),(R u92 Z1639 92),(R u121 Z2525 121),Z3617⟩,⟨Z993,(R u101 Z1889 101),(R u101 Z2734 101),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3877,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1053,(R u101 Z1934 101),Z2784⟩,⟨⟨Z386,Z3990,Z386,Z386⟩,(R u57 (R u27 Z1250 27) 57),(R (R u43 (R Z2193 u11 11) 43) u59 59),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z690,Z4091,Z690,Z690⟩,Z1536,Z2374,Z3434⟩,⟨Z877,Z1727,(R Z2593 u122 122),Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3903 u26 26),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1112,(R u101 (R u71 Z1999 71) 101),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨Z473,Z4011,Z473,Z473⟩,(R u27 Z1352 27),Z2261,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u71 Z745 71),Z4115,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u27 Z1554 27),Z2437,Z3510⟩,⟨Z908,Z1761,Z2650,Z3733⟩⟩,⟨⟨⟨Z284,Z3928,Z284,Z284⟩,(R u7 Z1149 7),(R u57 (R u43 Z2067 43) 57),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R (R u12 (R Z571 u11 11) 12) u28 28),(R Z4032 u26 26),(R (R u12 (R Z571 u11 11) 12) u28 28),(R (R u12 (R Z571 u11 11) 12) u28 28)⟩,Z1473,(R u101 Z2322 101),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z778,Z4147,Z778,Z778⟩,(R (R Z1601 u91 91) u127 127),Z2487,Z3579⟩,⟨Z950,Z1856,Z2688,Z3782⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3970,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1193,(R Z2143 u58 58),(R u121 Z2941 121)⟩,⟨⟨(R Z651 u69 69),Z4068,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1514,Z2351,Z3335⟩,⟨(R u1 Z823 1),(R u92 Z1650 92),Z2541,Z3632⟩,⟨(R u92 Z998 92),(R u101 Z1895 101),(R u101 Z2745 101),Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
