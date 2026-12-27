import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2463453 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3506553) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8338730055520019054755) (lf 105015911309471) (lf 68726792478821)) (node (node (lf 1302673) (lf 139648178307096) (lf 1302673) (lf 1302673)) (lf 129205167038635) (lf 876623) (lf 2023651)) (node (node (lf 47832447000599) (lf 117660227125306) (lf 47832447000599) (lf 47832447000599)) (lf 12953460881) (lf 794649) (lf 141304358772929)) (node (node (lf 2214846491) (lf 138553901154406) (lf 2214846491) (lf 2214846491)) (lf 106115288719513) (lf 15772442787) (lf 3424567))) (node (node (node (lf 4630814725) (lf 10200743943) (lf 4630814725) (lf 4630814725)) (lf 125906229436579) (lf 106115691421857) (lf 139104396091597)) (node (node (lf 10805715081) (lf 139648446742556) (lf 10805715081) (lf 10805715081)) (lf 11068532859376786292772) (lf 1712333) (lf 3080296)) (node (node (lf 7896026205551489900678) (lf 138551351017536) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12148170915) (lf 1794205) (lf 3326211)) (node (lf 14966579355) (lf 9224218816401005428890) (lf 1062977070778040484) (lf 3211591))) (node (node (node (lf 581639) (lf 1105999) (lf 581639) (lf 581639)) (lf 15503515811) (lf 811075) (lf 132507192090799)) (node (node (lf 12013707411) (lf 100067638165556) (lf 12013707411) (lf 12013707411)) (lf 4228259887) (lf 1712209) (lf 16846119099)) (node (node (lf 828750302635262088) (lf 17046683715) (lf 828750302635262088) (lf 828750302635262088)) (lf 101716973740181) (lf 69825364418591) (lf 3326223)) (node (lf 87046200935750735069642768) (lf 139101174472861) (lf 8781695141208057757862) (lf 3318163))) (node (node (node (lf 1253513) (lf 85772107743256) (lf 1253513) (lf 1253513)) (lf 15637881009) (lf 15503909063) (lf 132507191877809)) (node (node (lf 10537312403) (lf 12214362166) (lf 10537312403) (lf 10537312403)) (lf 1450033) (lf 1728661) (lf 1720444884832075838)) (node (node (lf 15944730714125) (lf 123159664394326) (lf 15944730714125) (lf 15944730714125)) (lf 1396149973036613654) (lf 6510338081) (lf 3227943)) (node (lf 8264866511433774596240) (lf 69823350956079) (lf 1974505) (lf 3211631)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (lf 55528894275619) (lf 140200551833775) (lf 59930162339885)) (node (node (lf 1433735) (lf 102265050841116) (lf 1433735) (lf 1433735)) (lf 837765199746654370) (lf 1679555) (lf 2056403)) (node (node (lf 87421443301523) (lf 16107651130) (lf 87421443301523) (lf 87421443301523)) (lf 8855301943827497320592) (lf 1827035) (lf 141303419248833)) (node (node (lf 2080595991) (lf 139654889193596) (lf 2080595991) (lf 2080595991)) (lf 12416622745) (lf 57731139264549) (lf 3440955))) (node (node (node (lf 11074084997) (lf 11543085063) (lf 11074084997) (lf 11074084997)) (lf 12148056197) (lf 141300197744801) (lf 139104127590573)) (node (node (lf 14027071633) (lf 105564659515436) (lf 14027071633) (lf 14027071633)) (lf 103915460059277) (lf 13758931085) (lf 8389615707)) (node (node (lf 2214797335) (lf 14362001475) (lf 2214797335) (lf 2214797335)) (lf 12282388627) (lf 1843357) (lf 3482023)) (node (lf 8191210140627843104918) (lf 106115557187741) (lf 1892455) (lf 3195211))) (node (node (node (lf 1630343) (lf 15033171975) (lf 1630343) (lf 1630343)) (lf 127005875298467) (lf 1859779) (lf 140203773485287)) (node (node (lf 7748434236364146507923) (lf 13087703092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449468967) (lf 15101206673) (lf 25502392442)) (node (node (lf 50031738724379) (lf 15033172047) (lf 50031738724379) (lf 50031738724379)) (lf 103916265447573) (lf 140202833862875) (lf 3408153)) (node (lf 106113677910169) (lf 139100905906333) (lf 1908841) (lf 3514795))) (node (node (node (lf 95117487743109) (lf 102264782405656) (lf 95117487743109) (lf 95117487743109)) (lf 1044936279761125512) (lf 13356277897) (lf 141303419314353)) (node (node (lf 10537345173) (lf 117659958689846) (lf 10537345173) (lf 10537345173)) (lf 11879702701) (lf 6376054867) (lf 140203773386943)) (node (node (lf 1279039888305635340) (lf 138552827412566) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 135802505322647) (lf 15101321377) (lf 3457325)) (node (lf 2885984291) (lf 69823216705567) (lf 7449960491) (lf 3309935)))) (node (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (lf 55528894275589) (lf 9371810785588483047582) (lf 139104396091627)) (node (node (lf 927837191354318982) (lf 10469629980) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053944579064422562) (lf 1925327) (lf 1728691)) (node (node (lf 118208171548823) (lf 13087801408) (lf 118208171548823) (lf 118208171548823)) (lf 3557187619) (lf 14967070931) (lf 1157564758318907584)) (node (lf 6375596055) (lf 11585104751532957909018) (lf 59930430971941) (lf 3408193))) (node (node (node (lf 13221601413) (lf 12214255623) (lf 13221601413) (lf 13221601413)) (lf 125906229436549) (lf 9445602264933595545776) (lf 9298226494919463764140)) (node (node (lf 1543675923) (lf 13892943916) (lf 1543675923) (lf 1543675923)) (lf 6936768500368374268044) (lf 663631) (lf 17114833147)) (node (node (lf 84122774184073) (lf 15301640259) (lf 84122774184073) (lf 84122774184073)) (lf 1482805) (lf 1679517) (lf 3383707)) (node (lf 53330676293663) (lf 139100906021045) (lf 13208337187768711561254) (lf 3195219))) (node (node (node (lf 9731907717) (lf 15435874311) (lf 9731907717) (lf 9731907717)) (lf 11208532105) (lf 15369609413) (lf 9372022478413690945710)) (node (node (lf 29139004497941) (lf 123157382692916) (lf 29139004497941) (lf 29139004497941)) (lf 16040468655) (lf 12470404365078690807826) (lf 139105067180221)) (node (node (lf 102814874558611) (lf 15435874383) (lf 102814874558611) (lf 102814874558611)) (lf 828761849185206420) (lf 140202699612375) (lf 3326235)) (node (lf 106113677893785) (lf 9298023808193998979228) (lf 15638257893) (lf 3424613))) (node (node (node (lf 918820095555379332) (lf 10201194520) (lf 918820095555379332) (lf 918820095555379332)) (lf 32438747504683) (lf 1044949476048404616) (lf 9445818464107209818288)) (node (node (lf 99516339626117) (lf 16107618358) (lf 99516339626117) (lf 99516339626117)) (lf 16174686383) (lf 1108007568553951430) (lf 9445881521099197104318)) (node (node (lf 10537361549) (lf 16107962464) (lf 10537361549) (lf 10537361549)) (lf 9076653869361651925142) (lf 1153045214564843680) (lf 3375413)) (node (lf 11476967587) (lf 106115691405471) (lf 15906726059) (lf 3424627)))) (node (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (lf 12148056227) (lf 175926223028256) (lf 139104127639725)) (node (node (lf 3288604689) (lf 125354795368476) (lf 3288604689) (lf 3288604689)) (lf 59926403964965) (lf 1053962173398220994) (lf 17114783927)) (node (node (lf 118209782145171) (lf 123158187999296) (lf 118209782145171) (lf 118209782145171)) (lf 3691405331) (lf 16846119067) (lf 3227907)) (node (lf 12819112095) (lf 7010609527555859234970) (lf 13134568224772871192612) (lf 3547567))) (node (node (node (lf 7231862348606289805445) (lf 12885426183) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540203047) (lf 9445602263833815416992) (lf 13503516619794991923246)) (node (node (lf 1812127763) (lf 126455380754476) (lf 1812127763) (lf 1812127763)) (lf 8707709974640019669132) (lf 1712335) (lf 17114816747)) (node (node (lf 720660063086346376) (lf 1966147) (lf 720660063086346376) (lf 720660063086346376)) (lf 1387137825643986964) (lf 69825498701915) (lf 3211535)) (node (lf 53330676293661) (lf 106115557138589) (lf 131407143297191) (lf 3342681))) (node (node (node (lf 1122437) (lf 16912449543) (lf 1122437) (lf 1122437)) (lf 12416508041) (lf 15369609413) (lf 132507192107185)) (node (node (lf 86321931657363) (lf 138550545711156) (lf 86321931657363) (lf 86321931657363)) (lf 12819226791) (lf 14698602707) (lf 16980484285)) (node (node (lf 981871590655615122) (lf 16912449615) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638307581975) (lf 9371954918371161129118) (lf 3178785)) (node (lf 106113677861009) (lf 69823350956091) (lf 1908967) (lf 3408231))) (node (node (node (lf 647185) (lf 125354526933016) (lf 647185) (lf 647185)) (lf 102816082665643) (lf 647245) (lf 1007667)) (node (node (lf 6641530511650192507012) (lf 12482797626) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16174686381) (lf 1108007568553853078) (lf 141304359002337)) (node (node (lf 10537312397) (lf 16107995236) (lf 10537312397) (lf 10537312397)) (lf 106115288719541) (lf 15772459235) (lf 3506485)) (node (lf 12013854883) (lf 140200686117047) (lf 15772442795) (lf 3408249))))) (node (node (node (node (node (lf 1106053) (lf 3539321) (lf 1106053) (lf 1106053)) (lf 1351717) (lf 140200551866551) (lf 68726792478765)) (node (node (lf 1433745) (lf 94568469331996) (lf 1433745) (lf 1433745)) (lf 129204361715875) (lf 876635) (lf 2023635)) (node (node (lf 47832447049751) (lf 123157785346106) (lf 47832447049751) (lf 47832447049751)) (lf 16174817457) (lf 189122443132952) (lf 141304224686305)) (node (node (lf 2214846487) (lf 139653412798566) (lf 2214846487) (lf 2214846487)) (lf 12416639129) (lf 8634112179769926238370) (lf 3522871))) (node (node (node (lf 78582687194285503361908741) (lf 10201653272) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12148121765) (lf 141300197744829) (lf 139104396091565)) (node (node (lf 11879456905) (lf 98967589650476) (lf 11879456905) (lf 11879456905)) (lf 11068532859376786243596) (lf 15906513101) (lf 2056315)) (node (node (lf 7896026205551422750854) (lf 139650862661696) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12148170899) (lf 16980336797) (lf 3350935)) (node (lf 12819095703) (lf 9224227823600260169882) (lf 1044961022799544484) (lf 3227975))) (node (node (node (lf 1122439) (lf 1695879) (lf 1122439) (lf 1122439)) (lf 12282355879) (lf 1614019) (lf 140203907735783)) (node (node (lf 14161191059) (lf 102266661453876) (lf 14161191059) (lf 14161191059)) (lf 7449485359) (lf 16174948557) (lf 2072701)) (node (node (lf 1269787) (lf 17047249022) (lf 1269787) (lf 1269787)) (lf 103915996995749) (lf 105784551419033653416149022) (lf 3178773)) (node (lf 88521357631641) (lf 103915996946589) (lf 9076843046387410583718) (lf 3342687))) (node (node (node (lf 1155085) (lf 94568200896536) (lf 1155085) (lf 1155085)) (lf 828759099600830600) (lf 8486466157489704943750) (lf 141303419347177)) (node (node (lf 12147925139) (lf 13087719478) (lf 12147925139) (lf 12147925139)) (lf 35737416622125) (lf 1613973) (lf 1720444884831944766)) (node (node (lf 18143888187405) (lf 125358687682646) (lf 18143888187405) (lf 18143888187405)) (lf 105015777091735) (lf 1585320401457250336) (lf 3326247)) (node (lf 8265006124671624773776) (lf 69823350956063) (lf 1925227) (lf 3244399)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (lf 29140078338053) (lf 140200551833759) (lf 68726792233005)) (node (node (lf 1433759) (lf 105563585773596) (lf 1433759) (lf 1433759)) (lf 1053937981860438178) (lf 1794253) (lf 2056371)) (node (node (lf 100615582834835) (lf 138550948364346) (lf 100615582834835) (lf 100615582834835)) (lf 1466419) (lf 1794259) (lf 1157564759124345056)) (node (lf 4228112411) (lf 12953526425) (lf 59930162520133) (lf 3522875))) (node (node (node (lf 13221568645) (lf 11543830572) (lf 13221568645) (lf 13221568645)) (lf 15369412773) (lf 106115557105825) (lf 130307497500845)) (node (node (lf 14027202705) (lf 11543273516) (lf 14027202705) (lf 14027202705)) (lf 103915460010125) (lf 1941709) (lf 8389615675)) (node (node (lf 2214797333) (lf 14362894422) (lf 2214797333) (lf 2214797333)) (lf 12550824099) (lf 16980385997) (lf 3490053)) (node (lf 1318945) (lf 139101174472891) (lf 61029942616103) (lf 3244363))) (node (node (node (lf 1122313) (lf 15033491552) (lf 1122313) (lf 1122313)) (lf 8486322024707295297670) (lf 1613893) (lf 140203773485231)) (node (node (lf 1220629) (lf 12080242740) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 16174948497) (lf 208915598884972)) (node (node (lf 10404369013426501148690) (lf 15034081376) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103915996881045) (lf 140202833862871) (lf 3424537)) (node (lf 123705863954585) (lf 7084401006900703232156) (lf 7047274597) (lf 3539297))) (node (node (node (lf 95118293082253) (lf 105563317338136) (lf 95118293082253) (lf 95118293082253)) (lf 1044936280432230536) (lf 14027382921) (lf 9445818464107210014928)) (node (node (lf 99516071190661) (lf 123157516910646) (lf 99516071190661) (lf 99516071190661)) (lf 106114751783085) (lf 6376054807) (lf 9445881521099734106334)) (node (node (lf 1279039888305586188) (lf 139652339056726) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 135801968320663) (lf 17248821457) (lf 3522861)) (node (lf 3422855203) (lf 69823216672815) (lf 16040960235) (lf 3342703)))) (node (node (node (node (lf 1597603) (lf 3506557) (lf 1597603) (lf 1597603)) (lf 10773132750418740527108) (lf 1581121) (lf 132507057873069)) (node (node (lf 1187857) (lf 13892812828) (lf 1187857) (lf 1187857)) (lf 1417261) (lf 1794243) (lf 1126035161941164210)) (node (node (lf 118209782161559) (lf 12885549120) (lf 118209782161559) (lf 118209782161559)) (lf 3557187603) (lf 16846151899) (lf 1157563658807279808)) (node (lf 6375858207) (lf 105016045559979) (lf 13134568226422340206660) (lf 3440961))) (node (node (node (lf 11074183301) (lf 12214919222) (lf 11074183301) (lf 11074183301)) (lf 8412526040113556504708) (lf 9445602264933595545760) (lf 9298240007367613317292)) (node (node (lf 1812111379) (lf 117659287601196) (lf 1812111379) (lf 1812111379)) (lf 8707709976289488486564) (lf 647239) (lf 16980599019)) (node (node (lf 101715094462613) (lf 15302418532) (lf 101715094462613) (lf 101715094462613)) (lf 29140480991253) (lf 2072733) (lf 3178761)) (node (lf 35736342732825) (lf 103916399599773) (lf 13208364209366475784230) (lf 3342675))) (node (node (node (lf 9731907717) (lf 15436144742) (lf 9731907717) (lf 9731907717)) (lf 15637733541) (lf 1876165) (lf 132507192107241)) (node (node (lf 29138736029701) (lf 125356405981236) (lf 29138736029701) (lf 29138736029701)) (lf 11745452199) (lf 1761491) (lf 17249050861)) (node (node (lf 120409073885339) (lf 15436734566) (lf 120409073885339) (lf 120409073885339)) (lf 846776247694688404) (lf 140202699612319) (lf 3391773)) (node (lf 123705863938201) (lf 1564735) (lf 15638257893) (lf 3457381))) (node (node (node (lf 918828892453732493) (lf 13892780056) (lf 918828892453732493) (lf 918828892453732493)) (lf 32438613270563) (lf 127556637982856) (lf 9445818464106941382832)) (node (node (lf 10537312389) (lf 138550679928886) (lf 10537312389) (lf 10537312389)) (lf 132504104607919) (lf 999917328870719638) (lf 9445881518900173848766)) (node (node (lf 12684861595) (lf 138553498501216) (lf 12684861595) (lf 12684861595)) (lf 9076626847213796245654) (lf 1859683) (lf 3391797)) (node (lf 12013838499) (lf 140200686117051) (lf 16040943843) (lf 3539315)))) (node (node (node (node (lf 2483134469) (lf 3408255) (lf 2483134469) (lf 2483134469)) (lf 15369281699) (lf 1441187619047604256) (lf 139104396091621)) (node (node (lf 5436219409) (lf 126454307012636) (lf 5436219409) (lf 5436219409)) (lf 26941055082509) (lf 7315497029) (lf 16577781975)) (node (node (lf 118209782210711) (lf 125357211287616) (lf 118209782210711) (lf 118209782210711)) (lf 3959840803) (lf 1843419) (lf 3252619)) (node (lf 14966595743) (lf 9224227824150620029098) (lf 13134568226422339960868) (lf 3178821))) (node (node (node (lf 73735) (lf 12886007872) (lf 73735) (lf 73735)) (lf 10846928735012479320070) (lf 565315) (lf 13503584176538449985582)) (node (node (lf 5570224147) (lf 16107536428) (lf 5570224147) (lf 5570224147)) (lf 8707709976289488437388) (lf 1695943) (lf 17114816731)) (node (node (lf 828750302635278484) (lf 1966275) (lf 828750302635278484) (lf 828750302635278484)) (lf 1387137825643986964) (lf 69825498701911) (lf 3244303)) (node (lf 35736342700049) (lf 139101174472885) (lf 135805189808295) (lf 3211615))) (node (node (node (lf 10268844169) (lf 16912539772) (lf 10268844169) (lf 10268844169)) (lf 15637880999) (lf 15369543813) (lf 141303419363561)) (node (node (lf 99516071190675) (lf 139650057355316) (lf 99516071190675) (lf 99516071190675)) (lf 16040452263) (lf 14430134419) (lf 1153060609606910140)) (node (node (lf 981886983952629915) (lf 16913129596) (lf 981886983952629915) (lf 981886983952629915)) (lf 1396149973036711974) (lf 9371950412022486253726) (lf 3178789)) (node (lf 123705863905425) (lf 35738356211759) (lf 16175145189) (lf 3424615))) (node (node (node (lf 647199) (lf 126454038577176) (lf 647199) (lf 647199)) (lf 129204361732267) (lf 745549) (lf 811059)) (node (node (lf 1237015) (lf 13087752250) (lf 1237015) (lf 1237015)) (lf 106114751766673) (lf 9076798001593970114710) (lf 141304359002305)) (node (node (lf 12684861589) (lf 138553766936676) (lf 12684861589) (lf 12684861589)) (lf 12416639157) (lf 15369789603) (lf 3522869)) (node (lf 15235080355) (lf 140200686117039) (lf 16846250155) (lf 3424633))))) (node (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (lf 29140078338083) (lf 140200551866543) (lf 68726792429645)) (node (node (lf 1695889) (lf 98966515908636) (lf 1695889) (lf 1695889)) (lf 129205167055019) (lf 12175328519692063703106) (lf 2023603)) (node (node (lf 84023517438318590189256710) (lf 125356808634426) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16174686353) (lf 1794139) (lf 141304224686273)) (node (node (lf 4228128799) (lf 16913399932) (lf 4228128799) (lf 4228128799)) (lf 12953526453) (lf 1876069) (lf 3359035))) (node (node (node (lf 9463472261) (lf 10469212167) (lf 9463472261) (lf 9463472261)) (lf 11611185285) (lf 106115691389105) (lf 132507057627309)) (node (node (lf 14026940553) (lf 100067101294636) (lf 14026940553) (lf 14026940553)) (lf 103915728511147) (lf 1679557) (lf 8523849851)) (node (node (lf 1253401) (lf 1597519) (lf 1253401) (lf 1253401)) (lf 12550856883) (lf 1843405) (lf 3416479)) (node (lf 14966579351) (lf 106115557187765) (lf 1062975421309026468) (lf 3342663))) (node (node (node (lf 1237127) (lf 14362001415) (lf 1237127) (lf 1237127)) (lf 15503581351) (lf 1630403) (lf 132507192058031)) (node (node (lf 10403111059) (lf 105565196386356) (lf 10403111059) (lf 10403111059)) (lf 7449468971) (lf 132505178579089) (lf 208915598884972)) (node (node (lf 32437673631771) (lf 14362001487) (lf 32437673631771) (lf 32437673631771)) (lf 103915996995733) (lf 105785658223678075989245982) (lf 3211543)) (node (lf 106113677910173) (lf 139100905971885) (lf 9076870068535266164902) (lf 3408225))) (node (node (node (lf 24740957921293) (lf 98966247473176) (lf 24740957921293) (lf 24740957921293)) (lf 1044936280432230564) (lf 14027382981) (lf 132507057856721)) (node (node (lf 86321931657349) (lf 12214460470) (lf 86321931657349) (lf 86321931657349)) (lf 35737416605713) (lf 14094467220) (lf 1720444884026638398)) (node (node (lf 10477894764999764770828) (lf 126458199326806) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 101717107859607) (lf 15101321425) (lf 3195179)) (node (lf 1335331) (lf 69823216705591) (lf 7449960547) (lf 3260783)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (lf 55528894341157) (lf 7084410014100092207262) (lf 13429720636300764741676)) (node (node (lf 1695903) (lf 10469531676) (lf 1695903) (lf 1695903)) (lf 1053944579064430763) (lf 1925325) (lf 1859795)) (node (node (lf 118207768879251) (lf 139650460008506) (lf 118207768879251) (lf 118207768879251)) (lf 3691421747) (lf 2056411) (lf 1157564759124345024)) (node (lf 6375596059) (lf 864792845495992472) (lf 59930162520101) (lf 3350935))) (node (node (node (lf 10000375941) (lf 12080021511) (lf 10000375941) (lf 10000375941)) (lf 15369281669) (lf 141300197630113) (lf 139104127393965)) (node (node (lf 7674638256168252833928) (lf 13087637548) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 130304812884133) (lf 1679501) (lf 8523833451)) (node (node (lf 10330320810210796666888) (lf 15033172035) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12550824083) (lf 15101173917) (lf 3514795)) (node (lf 35736342749213) (lf 103916399665325) (lf 13208364209916567371846) (lf 3342667))) (node (node (node (lf 1188959098322862084) (lf 15301640199) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11879637157) (lf 1459208065340948484) (lf 140203773452463)) (node (node (lf 29138736029715) (lf 13893009460) (lf 29138736029715) (lf 29138736029715)) (lf 11879702695) (lf 132506252353681) (lf 25502392428)) (node (node (lf 87421711769747) (lf 15301640271) (lf 87421711769747) (lf 87421711769747)) (lf 846777897163571364) (lf 123710025162911) (lf 3522841)) (node (lf 123708011454623) (lf 9298023808194401632412) (lf 197919140266084) (lf 3375461))) (node (node (node (lf 95118293049477) (lf 10201096216) (lf 95118293049477) (lf 95118293049477)) (lf 1044936280432214152) (lf 127557309087940) (lf 9445818464107210014896)) (node (node (lf 10268876933) (lf 125356540198966) (lf 10268876933) (lf 10268876933)) (lf 132503030849709) (lf 47834326425623) (lf 9445881521099734106302)) (node (node (lf 10805813403) (lf 125359358771296) (lf 10805813403) (lf 10805813403)) (lf 7010591510958326464662) (lf 15101206689) (lf 3178801)) (node (lf 2886000675) (lf 106115691405495) (lf 15906726115) (lf 3482023)))) (node (node (node (node (lf 873787397950718084) (lf 3539325) (lf 873787397950718084) (lf 873787397950718084)) (lf 10773348923200854310916) (lf 35738356162593) (lf 139104127639781)) (node (node (lf 3288473613) (lf 117658213859356) (lf 3288473613) (lf 3288473613)) (lf 26941055131685) (lf 1925315) (lf 17114783975)) (node (node (lf 100615985488019) (lf 13893107776) (lf 100615985488019) (lf 100615985488019)) (lf 3959873587) (lf 14967070875) (lf 3162371)) (node (lf 10805829787) (lf 138001528627387) (lf 13134568226422340206628) (lf 3506497))) (node (node (node (lf 13221666949) (lf 12482723847) (lf 13221666949) (lf 13221666949)) (lf 1368103) (lf 9445602264933595480224) (lf 1957999)) (node (node (lf 3422724115) (lf 123156845821996) (lf 3422724115) (lf 3422724115)) (lf 8707655931444491223180) (lf 778319) (lf 16980599003)) (node (node (lf 101715631349911) (lf 15435874371) (lf 101715631349911) (lf 101715631349911)) (lf 169328347856932) (lf 1135030266031079580) (lf 3211529)) (node (lf 53328528777241) (lf 139100906021037) (lf 131407143526599) (lf 3211609))) (node (node (node (lf 10268778629) (lf 1966087) (lf 10268778629) (lf 10268778629)) (lf 12416589991) (lf 1613957) (lf 141303419363565)) (node (node (lf 29139004465157) (lf 126455917625396) (lf 29139004465157) (lf 29139004465157)) (lf 12819226795) (lf 1794259) (lf 141304224653501)) (node (node (lf 102815008776339) (lf 1966159) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163456660) (lf 140202699579551) (lf 3490077)) (node (lf 106113677893777) (lf 35738356244535) (lf 16175145191) (lf 3539301))) (node (node (node (lf 918828892453707908) (lf 117657945423896) (lf 918828892453707908) (lf 918828892453707908)) (lf 58827831877675) (lf 127557309087880) (lf 9445818463007429755056)) (node (node (lf 12147990677) (lf 139650191573046) (lf 12147990677) (lf 12147990677)) (lf 12953460909) (lf 1108007568553951382) (lf 9408965512754617893054)) (node (node (lf 10805813389) (lf 139653010145376) (lf 10805813389) (lf 10805813389)) (lf 9076653869361651826838) (lf 6913040483) (lf 3424565)) (node (lf 15235063971) (lf 106115691372719) (lf 16846282987) (lf 3252619)))) (node (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (lf 99517413499043) (lf 175926222913568) (lf 132507057823949)) (node (node (lf 10805715085) (lf 16107405340) (lf 10805715085) (lf 10805715085)) (lf 59926672416805) (lf 12249124497688531337228) (lf 16577781943)) (node (node (lf 6715326495144419672198) (lf 126456722931776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282405043) (lf 16980386011) (lf 3260675)) (node (lf 10671579287) (lf 9224227824150620029082) (lf 130307497435301) (lf 3227973))) (node (node (node (lf 188423) (lf 548871) (lf 188423) (lf 188423)) (lf 10847144907794593103878) (lf 581699) (lf 132507192090855)) (node (node (lf 10134659219) (lf 138550008840236) (lf 10134659219) (lf 10134659219)) (lf 3288719403) (lf 1827023) (lf 17114816699)) (node (node (lf 828746454143238280) (lf 16912449603) (lf 828746454143238280) (lf 828746454143238280)) (lf 169328347742228) (lf 69825498701855) (lf 3260687)) (node (lf 53330676293657) (lf 106115557073053) (lf 9076870068535266394310) (lf 3244383))) (node (node (node (lf 10268844169) (lf 17046683655) (lf 10268844169) (lf 10268844169)) (lf 11879620745) (lf 1630279) (lf 132507192074417)) (node (node (lf 10268876947) (lf 102266795671606) (lf 10268876947) (lf 10268876947)) (lf 16040583343) (lf 14698569875) (lf 2089087)) (node (node (lf 1286173) (lf 17046683727) (lf 1286173) (lf 1286173)) (lf 1396149973036711958) (lf 1843297) (lf 3309861)) (node (lf 123708011454617) (lf 35738356211743) (lf 16175145189) (lf 3178857))) (node (node (node (lf 647215) (lf 16107372568) (lf 647215) (lf 647215)) (lf 102815948431523) (lf 876621) (lf 1666398938913718322)) (node (node (lf 30238247673875) (lf 12482895930) (lf 30238247673875) (lf 30238247673875)) (lf 132504104607917) (lf 794711) (lf 141304358904033)) (node (node (lf 6936696433977169445004) (lf 139653278580836) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 101717107974297) (lf 15772475619) (lf 3359031)) (node (lf 12013887651) (lf 140200686117023) (lf 9224444023324234498218) (lf 3449251))))) (node (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (lf 55528357404707) (lf 140200551866527) (lf 68726792429613)) (node (node (lf 1302663) (lf 100066027552796) (lf 1302663) (lf 1302663)) (lf 129205167022243) (lf 1695949) (lf 2056419)) (node (node (lf 84023517546408279781031942) (lf 126456320278586) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 132504104607889) (lf 6376087635) (lf 141304224555201)) (node (node (lf 6375612447) (lf 17047617662) (lf 6375612447) (lf 6375612447)) (lf 106115288703129) (lf 59930430972003) (lf 3391803))) (node (node (node (lf 10000343173) (lf 10470088732) (lf 10000343173) (lf 10000343173)) (lf 15369347237) (lf 141300197744825) (lf 139104127590605)) (node (node (lf 11879587985) (lf 102266124582956) (lf 11879587985) (lf 11879587985)) (lf 103915460059301) (lf 15906480325) (lf 8389615723)) (node (node (lf 1677910037) (lf 1695939) (lf 1677910037) (lf 1677910037)) (lf 12282388643) (lf 2072801) (lf 3449251)) (node (lf 14966841503) (lf 106115557187757) (lf 1062977070777794724) (lf 3162443))) (node (node (node (lf 1368199) (lf 14362402902) (lf 1368199) (lf 1368199)) (lf 15503646887) (lf 1728707) (lf 140203907735727)) (node (node (lf 12013723795) (lf 12080144436) (lf 12013723795) (lf 12013723795)) (lf 4228243495) (lf 16175079633) (lf 208915598884972)) (node (node (lf 32437539397651) (lf 14362992726) (lf 32437539397651) (lf 32437539397651)) (lf 103916265447589) (lf 123710025195735) (lf 3277079)) (node (lf 123705863954589) (lf 139100905971869) (lf 9076870067985174806694) (lf 3490145))) (node (node (node (lf 24740957888517) (lf 100065759117336) (lf 24740957888517) (lf 24740957888517)) (lf 1044931881714614408) (lf 15637995717) (lf 141303419347121)) (node (node (lf 99516339658901) (lf 13893025846) (lf 99516339658901) (lf 99516339658901)) (lf 1369121227842879504) (lf 1761367) (lf 141304358756543)) (node (node (lf 1279039888305635348) (lf 16107880534) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 105015642742935) (lf 17248821471) (lf 3309867)) (node (lf 2617548835) (lf 69823216705583) (lf 8255299691) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (lf 55528357404677) (lf 9371810785588751483038) (lf 132507057873125)) (node (node (lf 1695919) (lf 13087506460) (lf 1695919) (lf 1695919)) (lf 1053944578930204834) (lf 1794255) (lf 1859763)) (node (node (lf 100615985504407) (lf 12885450816) (lf 100615985504407) (lf 100615985504407)) (lf 3959857203) (lf 1794203) (lf 1157564759124213952)) (node (lf 4228112407) (lf 11585104751532957909034) (lf 59930430971973) (lf 3375425))) (node (node (node (lf 11074117765) (lf 12080701492) (lf 11074117765) (lf 11074117765)) (lf 99517413499013) (lf 7121298999747529801888) (lf 9298240007368016167084)) (node (node (lf 1204243) (lf 11543371820) (lf 1204243) (lf 1204243)) (lf 130303739076749) (lf 15906480269) (lf 8523833403)) (node (node (lf 88520954929301) (lf 15033983072) (lf 88520954929301) (lf 88520954929301)) (lf 6863008549520194945170) (lf 2072781) (lf 3547567)) (node (lf 35736342749209) (lf 103916399665309) (lf 13208364209916567371814) (lf 3539277))) (node (node (node (lf 84122371432581) (lf 15301927012) (lf 84122371432581) (lf 84122371432581)) (lf 12416508069) (lf 1679557) (lf 8855513644349823500462)) (node (node (lf 29139004465171) (lf 117659824472116) (lf 29139004465171) (lf 29139004465171)) (lf 12819243183) (lf 8855446076609906966672) (lf 16980599021)) (node (node (lf 102815008792731) (lf 15302516836) (lf 102815008792731) (lf 102815008792731)) (lf 846777897163571348) (lf 140202833862815) (lf 3244315)) (node (lf 88521223381137) (lf 9298010295745849426076) (lf 132506789404901) (lf 3391845))) (node (node (node (lf 112711552966797) (lf 13087473688) (lf 112711552966797) (lf 112711552966797)) (lf 1400875) (lf 114362498449544) (lf 8892402629997261095088)) (node (node (lf 12147957909) (lf 126456051843126) (lf 12147957909) (lf 12147957909)) (lf 12953460911) (lf 122609976533143) (lf 9445881521099733975230)) (node (node (lf 10537361557) (lf 126458870415456) (lf 10537361557) (lf 10537361557)) (lf 9076653869361651925158) (lf 17248821409) (lf 3326257)) (node (lf 11208532131) (lf 106115691405487) (lf 16846266603) (lf 3359091)))) (node (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (lf 11611185315) (lf 175926223028272) (lf 130307900350637)) (node (node (lf 3288473609) (lf 123155772080156) (lf 3288473609) (lf 3288473609)) (lf 59926672416811) (lf 1925339) (lf 17114783959)) (node (node (lf 118208171532435) (lf 117660629778496) (lf 118208171532435) (lf 118208171532435)) (lf 3691405347) (lf 14698569883) (lf 3195139)) (node (lf 10805829783) (lf 105015911211163) (lf 13134550210374361710628) (lf 3522881))) (node (node (node (lf 13221798021) (lf 12483354682) (lf 13221798021) (lf 13221798021)) (lf 56628540137507) (lf 9445602264933327044768) (lf 69826438291503)) (node (node (lf 5570207763) (lf 125355869110316) (lf 5570207763) (lf 5570207763)) (lf 8707709976289488486540) (lf 909391) (lf 16980598971)) (node (node (lf 6789122479188201341064) (lf 15436636262) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 169328347856916) (lf 1826911) (lf 3162383)) (node (lf 35736342732817) (lf 106115557138605) (lf 127008828350631) (lf 3227993))) (node (node (node (lf 10268778629) (lf 1966215) (lf 10268778629) (lf 10268778629)) (lf 11879637129) (lf 15369543813) (lf 132507192107217)) (node (node (lf 10182728842672787832836) (lf 16107601972) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 16040452267) (lf 1728659) (lf 17249050813)) (node (node (lf 120409073868947) (lf 1966287) (lf 120409073868947) (lf 120409073868947)) (lf 1499191) (lf 8265145767599913156766) (lf 3522845)) (node (lf 123705863938193) (lf 35738356244511) (lf 16175145191) (lf 3359079))) (node (node (node (lf 139271) (lf 123155503644696) (lf 139271) (lf 139271)) (lf 10994736874783114616866) (lf 127557309071496) (lf 1007715)) (node (node (lf 12147925125) (lf 105565599039546) (lf 12147925125) (lf 12147925125)) (lf 11879686289) (lf 1108003719927611542) (lf 141304359002353)) (node (node (lf 12684894365) (lf 126459138850916) (lf 12684894365) (lf 12684894365)) (lf 9076653868811560468630) (lf 15504023779) (lf 3473717)) (node (lf 11476983971) (lf 106115691372703) (lf 16040943787) (lf 3375481)))) (node (node (node (node (lf 4630683653) (lf 3539327) (lf 4630683653) (lf 4630683653)) (lf 125905692565667) (lf 106115691421873) (lf 132507057823917)) (node (node (lf 14026940557) (lf 138548935098396) (lf 14026940557) (lf 14026940557)) (lf 59926672416781) (lf 14027432133) (lf 16577650871)) (node (node (lf 7895918115861830975622) (lf 16107700288) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550840499) (lf 2072795) (lf 3293443)) (node (lf 12819095707) (lf 9224227824150619963546) (lf 1062977070778040516) (lf 3342661))) (node (node (node (lf 319495) (lf 1597575) (lf 319495) (lf 319495)) (lf 12282290339) (lf 680003) (lf 140203907735787)) (node (node (lf 10403094675) (lf 139649520484396) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 1958095) (lf 16846250171)) (node (node (lf 828750302635278472) (lf 16913031292) (lf 828750302635278472) (lf 828750302635278472)) (lf 103916265447603) (lf 69825364451415) (lf 3293455)) (node (lf 53330676293649) (lf 139101174472877) (lf 9076870068535266394278) (lf 3277151))) (node (node (node (lf 1187977) (lf 17046757502) (lf 1187977) (lf 1187977)) (lf 15637880997) (lf 12027664488512300269574) (lf 141303419363537)) (node (node (lf 99516339626131) (lf 105565330604086) (lf 99516339626131) (lf 99516339626131)) (lf 8781505959783715651750) (lf 1728709) (lf 1720444884832075870)) (node (node (lf 18143888236565) (lf 17047347326) (lf 18143888236565) (lf 18143888236565)) (lf 1396146124410372118) (lf 6510338129) (lf 3211559)) (node (lf 123708011454609) (lf 69823350956087) (lf 1908965) (lf 3178861))) (node (node (node (lf 9961593105864873607174) (lf 138548666662936) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129204227498147) (lf 745551) (lf 2056439)) (node (node (lf 30238650343447) (lf 13893058618) (lf 30238650343447) (lf 30238650343447)) (lf 132503030833297) (lf 712729) (lf 141304358904001)) (node (node (lf 1302559) (lf 16108011622) (lf 1302559) (lf 1302559)) (lf 12953526455) (lf 15504007331) (lf 3408183)) (node (lf 15235113123) (lf 105015911309487) (lf 1941613) (lf 3473785))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x262e4bc85cb12fd 0x263647484fd11d5 0x13f44c7c50110e9 0x125624a80149323) (w 0x264e2eb824704d5 0x265610c82290029 0xb9c39b88050ed9 0xbe4336499780fe)) (q (w 0x266e40687729333 0x20343fc499d8ff2 0x1a844d0c80b133f 0x1c824d2c6c71347) (w 0x19ca390c0010e46 0x1b1a4d3c4cd060a 0x1c9c3ba49a98d56 0x9b40f7824a9357))) (q (q (w 0xeec36d49ad84d6 0x1c643fa87aa935f 0x10324d8c001090a 0x12624d9c0810106) (w 0x1e5a4dac51f0a5e 0xc3419b49b78e5e 0x26ee3f687d29373 0x1c6c38c49bd8eee)) (q (w 0x1ce238dc0010e33 0x403f8717100e 0x1fec3fe8792937f 0x160a4e1c4191383) (w 0x20643be49c583ea 0xd6c4e4c78f138f 0x1f5e40c87d69397 0xd424e6c3850861)))) (q (q (q (w 0x203440549cf8456 0x10644e9c79113a3 0x146c292849893ab 0xadc0f8829093af) (w 0xc3c19b49d98576 0x27764d5880e93b7 0x277e182805b04d5 0x26b24f0c61f0b41)) (q (w 0xff4181809100b6 0x1b1c14b8416935b 0xe2c4d649e3871e 0x27963978802935b) (w 0x9924f3c7f70d41 0x2424f4c3030716 0x99a4f5c1cd03be 0x7dc12549ed846a))) (q (q (w 0x27c6106833493df 0x1a824f9c06b0159 0x27d63b987250ff2 0x1c8e03f87230e81) (w 0xd723a0c0f506a5 0x10da4fbc31507aa 0x19f24fcc3030392 0xfe44d647ef8fde)) (q (w 0x27ee0ed8090935b 0x1d224fec8191011 0x13c24ffc773101a 0x1cbc3bd4a0189a6) (w 0xaec04f86748ef7 0x1e3a501c61f05fe 0x1ff43c04a059032 0x134c27a4781903a))))) (q (q (q (q (w 0x282629b86de940f 0x282e0ce80c50239 0x28362bb85d30b7d 0x205a3fdc7fd0ff5) (w 0x1cbc3c14a0f9032 0x1f6e3fe87da8f07 0xd3a502ca05102d 0x13da508c32301c6)) (q (w 0x20343e24a1389a6 0x1f243e347c59016 0x105a50ac7950f8f 0x285e1ef89cb9396) (w 0x139250cc9d30839 0x27241ae459d8b3a 0x139250ec4191437 0x28862698a1f8896))) (q (q (w 0xdbc1b981a3023d 0x289624b85349447 0x121439c88070f51 0xf943714a2780fe) (w 0x3bc342834e9453 0x28b60d081589457 0x19ca517c5810d25 0x3bc09e4a318606)) (q (w 0x234c2ed88d69467 0x28de2d586e0946b 0x19b251cc4eb0dc5 0x7744b64a3b8606) (w 0x20dc00a4a3d9236 0x1ff43e848fb91f6 0x28fe26b80c88fa3 0x1a82520c0dd0029)))) (q (q (q (w 0x172c2cb4a438b92 0x131c23a4a458aea 0x29262e586a0948f 0x2312525c31f0699) (w 0x1d92526c3890716 0x37409e4765900e 0x29464cd8790949f 0x22ea529c6290db5)) (q (w 0x247a52ac8a90606 0x295652a82f505f2 0xbd4111838504c5 0x178417c826694af) (w 0x296e06d834e94b3 0xeec1a74a5d8646 0x29862f088d694bf 0x1a82531c4610b85))) (q (q (w 0x13d23cbc79713ca 0x118423a49e58d2e 0x1c943fc8a4894cb 0x1c2433a4a678f9e) (w 0x29042724a69898e 0xe72520c68d0af6 0x11142394a6b87e6 0x8641a64a6d8886)) (q (w 0x9ac0f7823294df 0x20343e74a7184da 0x29d6177809094e7 0x29de2298a410b45) (w 0x22ea3e7c99f0f9d 0x3bc1a8499f8bc2 0x29ee122809094f3 0x1d5a3b4c7ed0ed1)))))) (q (q (q (q (q (w 0x12ec23a47578e5e 0x90c1354a7d8972 0xfd41b64a7f85de 0x2a0e0cc80909503) (w 0xc9c1b64a85859e 0x1a141ba4a87847e 0x90c54083f51513 0x2a2e1f880909503)) (q (w 0xac415984af00e1 0x2a36186835a895f 0x52547c9bd0b2d 0x1a643764a6d94da) (w 0x29541364a9187f2 0x2a562f0891e9527 0x2a5e11f832706e5 0x246a54cc4530b45))) (q (q (w 0x2a7648e8a9b948a 0x2a7e17a822304d9 0xe723f6c7ed1021 0x2a861b888118cfe) (w 0x1072551c6ab0d91 0x299c52247978f2e 0x2a9626b84e494cf 0x86c00a8aa781ba)) (q (w 0x1b1a53bc45314ee 0x1072554c6a50c0e 0x13da555c7250f22 0xe72556c4610d36) (w 0xe8a153c3a3054e 0x1ca43ff4aaf8d7a 0x1bb2394c7d30d42 0x2ac634a87ff8c86)))) (q (q (q (w 0xcf43b9caab0ee5 0x2ace32380909557 0x9a255ac3c50699 0xbe41364ab7848e) (w 0x188c33a4ab98446 0x186c2d04abb85f2 0x2afe2ff866e957b 0x1d4a560ca510679)) (q (w 0x18a42d04753901a 0x2b162bb859e9587 0x9b2563c21b04d1 0x9aa564c2f9044e) (w 0x9f41594acb85e2 0x2b3e1218090959b 0xdc2568c23f06e5 0x7bc1364ad387da))) (q (q (w 0xff40484ad584d6 0x283c4044ad787f6 0x29de2ef8a7695b3 0x126256dc4d31559) (w 0x4e256ec6b30d6a 0xffc1b64adf81d2 0x100c1b84ae18486 0x2b96174809095c7)) (q (w 0x2422573c53b0dc5 0xfbc5454ae98e0a 0x1adc35e89889517 0x2bb613e83a095d7) (w 0x1bba577c5e112ad 0x247a578c54b0d2e 0x242579c91b0c36 0xdc257ac405080e))))) (q (q (q (q (w 0x1cb43aa4af78d32 0x1d561ff839a8e5b 0x169a3d4c7a90909 0x15ec2d04af988a6) (w 0x2bf60a88a3e95f7 0x167a57fc46109f5 0xe1454f4b0188a6 0x2c0e16c826a953f)) (q (w 0xe723aac2790ea9 0x1d54048814f0802 0x2c1e33c86c8960b 0x9aa584c3e506b9) (w 0x2462585c2db05a2 0x19ca586c1d103a6 0xcd2587c64705e2 0x19e437149bd937a))) (q (q (w 0x2c4e357838e9623 0x2c560d085150ab1 0x1184556868d0b85 0x2c663fe880e962f) (w 0x1b1a58dc9dd0d8d 0x1a944504b1d8d4a 0x2c7e38186fd113e 0x2c861ce85150de9)) (q (w 0x1c5a591c5d908c5 0x15d42ca4b25900e 0x2ca61878334964f 0x2cae05382d10121) (w 0x242596c4cd0ae1 0xe2c21b4b2f8996 0xc1c17980909663 0x2cd62f086749667)))) (q (q (q (w 0x16fa3ffc6b10ffd 0x11ca59bc643048e 0x170a59cc05708aa 0x2ce400a857f0482) (w 0x118434d8aad021a 0x134c2e4888f104e 0x2cf607684e49677 0x226453b8b3f88a6)) (q (w 0x134c59d889b0b96 0x140427e8861112a 0x29de350888f104e 0x183c59dc5790b3d) (w 0x2d0e22989d71683 0x20225a2c2f10121 0x20643b84b47938e 0x86c2d04b49902e))) (q (q (w 0x224c4478b429697 0x22742e588990b92 0x114c2364b43912e 0x2d0e5a1889a969b) (w 0x114c2cf860f13ad 0x277458e4b4f8aee 0x2654442830d13e2 0x184c100889f1106)) (q (w 0x209c2ff85f10c22 0x27f43c24995911e 0xf7c18a8b13163a 0x222c44188890c0e) (w 0xbe41378287113e 0x19bc2fe87030e12 0x228444389950cd6 0x19fc34286950d3a))))))) (q (q (q (q (q (q (w 0x209c00a82410b7e 0x2424cac63d111e 0xc1417881390212 0x27f6335866f0ade) (w 0x9ac13383890465 0x2d4e1ef841696a3 0x2d4417083031116 0x1b1440587250f22)) (q (w 0x1a944fe85ff0c26 0x22844438527113e 0x209c34a869d0b76 0x374007863d1126) (w 0x2440e581408e4b 0xd82405c30504aa 0x1df63be88171472 0x17fc44f88090d8d))) (q (q (w 0x1df433787030e62 0x2c7c450888b07be 0x202c33986fd0e12 0x8d41238245110e) (w 0x265406e87250b7e 0x226444988270c7a 0x1cc60d584188e4b 0x11d45a7872513ad)) (q (w 0x2184030847708aa 0x224c44b84c709fe 0x15f44eb4725911e 0x1724449888f0e4a) (w 0x1c9644e8b43112e 0x1df62a384d909e1 0x126431e857d0b79 0x131c236877d089e)))) (q (q (q (w 0x2254230869b113a 0x224c4478b430e4a 0x19aa392c8970b92 0x29dc392480b8c22) (w 0x18f433547258d42 0x18fc40548178c22 0x8b422d85a29017 0x114c2e885a2932b)) (q (w 0x20143a149d78aee 0x35e00080d70e2a 0x66c3a1c0a70121 0x28e61d28a4a93fb) (w 0x292e0ec83011661 0x2fc53bc50f02b1 0xc941f6839c963f 0x2d0e4ce83349663))) (q (q (w 0x129456e4b4f8e4a 0xc3450b4add8db6 0x2d4633b86c6942f 0x2b643644b558b2a) (w 0xfc1af4b578dc6 0x174c1324b59807a 0x27ee0e589fa96b7 0x2d761da82810571)) (q (w 0xa4616981f70521 0x16c25afc06f0575 0x1c0c4c34b61846a 0x8fc1b74b6392ea) (w 0x257c35989b496cb 0xdc24dac6b11286 0x2ca25b3c1130706 0x174c2d04a8f951e))))) (q (q (q (q (w 0x2dae1e9836e96d3 0x12125b6c1b30831 0x4641b947ab8f56 0x2dc62e785a096df) (w 0x2dce11583850699 0xdba5bac705130d 0x1e4c5b64b77848e 0x322393c74b0e4e)) (q (w 0x3d41a7474b821a 0x2dee077834e96f3 0x15d42d64b7d8776 0x2e06280888096ff) (w 0x106239cc73900fd 0x1cbc3a64b838f22 0x1d364fa83368e5f 0x164c3e9c7ed0fa5))) (q (q (w 0xbec17580908fdb 0x2e16080835c85d7 0x13ea511c23f1445 0x26fa5c3c0fb0a6e) (w 0xcd207fc0ff01fa 0x1842394b89861a 0x2e363e985949717 0xd525c7c67f06dd)) (q (w 0x1a442724b918772 0x1a441a94b9386a2 0x1afc5984b9589ca 0xdc416c8a82972f) (w 0x34419b4a8386e6 0x2e6e30889869733 0x1b325cec30d06bd 0xeb41a94b9f8bfe)))) (q (q (q (w 0x272420c4ba1863e 0x4b25d2cb851747 0x25d24ffc33713fe 0x13fc4b54ba78a02) (w 0x2eae26984e49753 0xd523d6c7ad0909 0xbd42184bad870a 0x13e426c8558975f)) (q (w 0x3444ff4bb189ee 0xdfc5404bb3861a 0x1a5432185bc9503 0x2ede030826a976b) (w 0x1fd43ce4bb9848e 0x201438a80008f3b 0x2ef635286e29777 0xc145dfc05f04d5))) (q (q (w 0x2f0e13e82009783 0x2f1610b827d0561 0xa2a5e3c22d0b41 0x1a7c3494bc98bee) (w 0x15dc2bc86509797 0x3ec29b84f4979b 0x1dd458c86c8979f 0x2f4e41b809097a3)) (q (w 0x13d25eac5771769 0x2f4419b4bd781f6 0x2f6e181897097b3 0x2f76122864d0b7d) (w 0x19ca5efc60712f1 0x5025f0c4bf0972 0x203c5cf4be380b6 0x131c2a5857097cb)))))) (q (q (q (q (q (w 0x1bcc33f86f097cf 0x1bce02d80ac8de3 0x1262532c06114c9 0x44c09f4be99276) (w 0x1024205809097d7 0xdbc123864e97db 0x1bbc25f868b0bea 0x29d22fac6990de2)) (q (w 0x11142364a758602 0x1a243754bef8886 0x19ac2b286f097e3 0x2fd61d4888697e7) (w 0x2fde1fb83f50121 0x11b2504c6351411 0x4fa5fcc4a50942 0x14242784bfb80c2))) (q (q (w 0x17ac24c450b8a16 0x2ff633986750956 0xdba5ffc6a517a1 0x17742d34c018486) (w 0x43c5674c038406 0x13d2567c37106de 0xe2c21c4c05821a 0x2b5c32386f0980f)) (q (w 0x30262b481df13d6 0x302e31f86130ce1 0x30362ea86430ce5 0xe9c607c3f30869) (w 0x2fbe5f78bfc9823 0x2f66352830d17b1 0x27ca5fec06b02f9 0x14ec48049f38996)))) (q (q (q (w 0xe72609c903121a 0x2a8a60ac50d0a1e 0x80c1334b199632 0x30662ff86c4982f) (w 0xe661cf868b0731 0x10ba1cfc7e70e79 0x118427c473d8716 0x1a943644c1b8d36)) (q (w 0x13cc34184f8983b 0x13e632486ec89e7 0x307e30f82270b4d 0x1d6639b88050eb1) (w 0x1fa610c0cb0271 0x190c33647598eb2 0x8d41354c238dfe 0xcac5e486ec984b))) (q (q (w 0x53c1cc839d0d0a 0xea417986ff1666 0x289a613c6bd07e6 0x14fe36f85410a7e) (w 0x4da2a0c6850735 0x309c6074c2980b6 0x15043764c0f8752 0x150635f85eb0be2)) (q (w 0x246a613c61f0b4d 0xdfc2174c2b8b96 0x12842558670985b 0x30c631f86ec985f) (w 0xe6a3bacb190ee9 0xc9458cc6bf0502 0x30d603081409867 0xdb25e9c8ff17a5))))) (q (q (q (q (w 0x2441928045008e 0x277419e4c3797a6 0x12b415b4c398d92 0x14243774c3b8956) (w 0x1a2c3774c3d8a1a 0x1a7c08d8370987f 0x310e29b84f09883 0x504256802d00e9)) (q (w 0x1d3a016c05b0de6 0x242379c0010e32 0x1744f9471985ee 0x27ce35f839a8e9f) (w 0x242622c27d0735 0x1fba623c2ff05da 0x198437847ef9032 0x20143ef860c8cc3))) (q (q (w 0x1d6a242c4850f4e 0x410a8715100a 0x1c5608c83708c1b 0x2b923d3c67b0b29) (w 0x29c54247df85ee 0x1e1640c8784950b 0xe443c5c7990f15 0x20665518143102a)) (q (w 0xaca572c27f0565 0x2624c26f0bfe 0x91416f47178e2e 0x1a6435e86f49897) (w 0x313e37f8c10989b 0x2c960008b250e89 0xe7c03f4c51820a 0x2e2e2308b8a873f)))) (q (q (q (w 0x314e34d84610b79 0x31561fc86ff086d 0x2c52505c0451415 0x5bc58f4b15897a) (w 0x2f2616b8bc8963f 0x118a328c4bf0ca1 0x12f42ab4463888a 0x156e25e855a8aaf)) (q (w 0x27122c1c4490b05 0x12f42ac49c58892 0x92e023824a8ab3 0x27ba327c4bf0c9d) (w 0x11409049ef85a6 0x476022811c8243 0x47a091c0450245 0x12e4267411f808a))) (q (q (w 0x27f625e89fc899f 0x3132595c4bf1655 0x12fc5e64c4d8806 0x41601e8104979b) (w 0x117a083c03d020d 0xec026445f8082 0x13621d844c8077 0x1512226c4b50a85)) (q (w 0x12dc31c4543896a 0x18e625b863a8a8b 0x8f2268c43f09a1 0xfc11d423d807e) (w 0x18ee1bf8a7e8477 0x2c2253fc5dd1591 0xc945704ac9862a 0x1d56192875495c3)))))))) (q (q (q (q (q (q (q (w 0x2c9a584c4451645 0x1bdc4054b238b96 0x2c9e30c8b5c9017 0x2f025aec69517b9) (w 0xbf46274bc18bc2 0x27e61c589f897bb 0x2c5a550c3251541 0x11245204b178d36)) (q (w 0x2c863608b209483 0x302256ec44315b9 0xc945824c098e12 0x3fe01e80fe960b) (w 0x2b3a5f7cbe117dd 0x2f746074acf8706 0x1c7638e800097bb 0x8a000c71f0001))) (q (q (w 0x1cec03f40238e56 0x1cae39b807e8e3f 0x127203fc73f00fd 0x1ec4268449d8f5e) (w 0x13463d984d08e6f 0x19f239dc7f10cf9 0x1f24011467d8fe6 0x1cfe40687868047)) (q (w 0x1daa39dc7fd0e75 0x2014395476b8f32 0x1c5e40387168e57 0x1cda3c3c8070f51) (w 0x1fd43d14737900e 0x1d863fa87608f33 0x1f923d1c7f50f6d 0x1f9c38e47a98fce)))) (q (q (q (w 0x63e080008e3b 0x1d4203fc7c100fd 0x1e343b147518f1a 0x1dbe3c6876e8ec7) (w 0x52224c4490029 0x122400a44438886 0x111e22380148913 0x52222c4450029)) (q (w 0x249400a44938926 0x1ebe49380148f1b 0x523d8c8ad0029 0x24cc00a47b39286) (w 0x1f0644780148f6f 0x523e4c9370029 0x232400a47e59256 0x1fc648880148fcf))) (q (q (w 0x523f9c8e30029 0x24fc00a47f590de 0x201649780148ffb 0x126200ac93b0029) (w 0x2424c40118022 0x4e00984988013 0x117a24cc83f0931 0x1eba22fc4b3087a)) (q (w 0x12ec23147af9086 0x201e02389ee88c7 0x1e32222c0490889 0x210c24c478d9082) (w 0x203625d8b088933 0x1eca3d8c82b0f61 0x213c3db47b390be 0x1f0641387c08f6f))))) (q (q (q (q (w 0x1f923e4c8530f91 0x20bc3f347e5908e 0x1fc641d87f08fcf 0x1fd23f9c8330fe5) (w 0x216c3fe47f59046 0x201642588048ffb 0x2c1200ac8570029 0x1bfc5ee48238766)) (q (w 0x20ae1fd89ac904f 0x9f414080110fe1 0x24541408009122a 0x1eac3028214907f) (w 0x8565dd871b0eb6 0x124a018c03100e1 0x1a042e2475b82ae 0xc341ae45c18b82))) (q (q (w 0x210e34484e49083 0xe62427c32b0741 0x216e5458091029e 0x135c08481550191) (w 0xcb451f486f865a 0x20463428810911f 0x2b2456c6bd14d5 0x1af41cd48c980a2)) (q (w 0x2446192840311c7 0x2496360875b0739 0x249e18883130e35 0x2b23a5c0dd0e95) (w 0x124a495c05d0996 0x2aba497c32d0656 0x1a4a499c3250806 0x13f44b549378af2)))) (q (q (q (w 0x1dfa49fc9751277 0xc3442083371336 0x258427f88769287 0x14043fa49ad9322) (w 0x2e9c44049ef900a 0x23ac280886694d7 0x1fd427f87e4955f 0x252c2808872960b)) (q (w 0xcb458c80109297 0x9f44f980129613 0x1cf617a873c93e7 0x4dc570805b0121) (w 0x2c6606e810b10de 0x24402d82f704c5 0xdcc1b7810f07fe 0x85c11f82010d02))) (q (q (w 0x30da5d3c32504fa 0x30825eec2f705d2 0x1dec420833701f6 0xc343fb8803138e) (w 0x30864e886c8981f 0x4ea61bc6a50ff2 0x3ec627c13904b2 0x26fa62bc23506be)) (q (w 0x316649689491092 0xac262dc96d0412 0x48a62ec3b300d6 0x16f262fc19d018a) (w 0x26fa630c6950c92 0x443e0427184e2 0x4447d4c638026 0x443fa4c658026)))))) (q (q (q (q (q (w 0x1a342784c678026 0x4400987b098d3 0x304e6098b1098d7 0x1d9e000876704ed) (w 0x37c1a74c6d8bd2 0x1a3427a4c6f8646 0x31ce19087fc98e3 0x31d6190821d0699)) (q (w 0x1fc63bc7e90a89 0x31ee3a887c298f3 0x1fc263ec7810dc1 0x31fe00980110012) (w 0x4c00880090fcd 0x320e00887b69903 0x1884635c00918d5 0x3192642c8b11176))) (q (q (w 0x7d43494c658012 0x46c2ac84f0990f 0x2400887f29913 0x225a645c8e70026) (w 0x47a646c1bd0366 0x23346404c8f817a 0x1abc1ec8ae69903 0x189c30a8c809923)) (q (w 0xf841f1871e9927 0x322664484f6992b 0x276a64bca510831 0x2463147738ee6) (w 0x3266528841698c7 0x325e4ed83d9192d 0x2db263fc91518fd 0xf643714c9b87b2)))) (q (q (q (w 0x327e1178354993b 0x1fba650c6350b7d 0x1b7a651c43f0882 0x1b8a652c4b7096a) (w 0x41a653c185030e 0x1eec2264ca9964a 0x2dd637d8b749957 0x2dd449186f7123d)) (q (w 0x1c1c3828970995b 0x111c22486928e0f 0x32c63148978995f 0x32ce1e283c71105) (w 0x32d637c86f712e1 0xde41a74b6396c6 0xf1c4454cb7863a 0xc544704cb98776))) (q (q (w 0x3c43fa4cbb9946 0x6e420c4cbd81be 0x33061878390997f 0x21cc35986b518cd) (w 0xc741bc834c98cf 0x1acc35a8c809987 0x227430d8898998b 0x22ec30d88b6998f)) (q (w 0x332e11a85ae9993 0x320a658c6231961 0x253c31080130012 0x255c5f44c8392f2) (w 0x189e30d862717d3 0x18b6311862d17d1 0x333663f8621123d 0x319a641c6271905))))) (q (q (q (q (w 0x1ad435988730012 0x333e0de841898cf 0x4c00480110ff9 0x6bc20c4cd192b6) (w 0x33560dd871e99a7 0x2bfa66bc31506b9 0x21345134aff8d36 0x1fca66cc94d1262)) (q (w 0x3c44024cdb8646 0x220a66ec89701be 0x2bda66fc3b9076e 0x1bf44be4af787f2) (w 0x1b82670c97912da 0x9242df4ce387ca 0x1754672c69d0afe 0x20944468a2699cf))) (q (q (w 0x18fc35c86ea99d3 0x6060c0839099d7 0x11342a287a90f7d 0x1d943f085448f53) (w 0xf5c0c084188ecb 0x1efe23089608303 0x1fba676c4650cd5 0x136c55645e58bca)) (q (w 0x3c43f94cef8232 0xef44514cf1910e 0xedc21c4cf3910a 0x277419a4cf585fa) (w 0x33e632586ec99ef 0x1b3267dc3b91111 0x1a342724a199432 0x33fe2a58a0099fb)))) (q (q (q (w 0x34062298cfd0b45 0x110a681c0ef1741 0x284a682c3270652 0xdca683c69f0226) (w 0x1b82684c31d06fa 0xf7c1ae8d0b8cf2 0x343e25288429a1b 0x1a1434785d90b79)) (q (w 0x344e06381229a23 0x47268ac4c708ed 0xc945694d17832e 0xc7c1d6834c95a7) (w 0xf7c1ae4d198446 0xc145a24d1b861a 0x7de0fb828a968b 0x347619681510739))) (q (q (w 0xce2622c32b1889 0xb4c0fb43398422 0xb6416d86ec83ef 0x34860d884189a3f) (w 0x1cec4074d2387ba 0x349622d84428e77 0x319255ec5dd1579 0x15dc2e14d278a5e)) (q (w 0x34ae3eb85b09a53 0x2e4c19183211a49 0x86447d4d2586a2 0x1a1c2cf4d2d8452) (w 0x2b7630d86db15ba 0x349e47f851f1a4d 0x34be190837b1445 0x34c636d86b31a4d))))))) (q (q (q (q (q (q (w 0x34ce69886191a4d 0x34d622d80330b4d 0x34de07680dd11f5 0x34e60ea83010871) (w 0x349e69886111a4d 0x2cf2698c1b90ac5 0xac09e4b3d88aa 0x1a4a69dc0ed09ca)) (q (w 0x88c55a4d3d8afa 0x1a440d38c40956b 0x2ec627984f71762 0x69469fc0bd0239) (w 0xdc26a0c4f709e2 0xedc6614c3f987e 0x35160778b929a87 0x351e58e83df13a9))) (q (q (w 0x3526015803704d1 0x352e013803304d1 0x332a6a6c0cb0679 0x2a42374ccb8c6a) (w 0x2d465a885929a9f 0x30fe0cb819b187d 0xcda3d3c7a70669 0x1c7c38b8927019a)) (q (w 0x34c4934d518e72 0x289a6a9c33d066a 0x107469183db037e 0x1aa43644d55882e) (w 0x356634184e49aaf 0x8d431a8c7d1519 0x319263ec5c30b7a 0xc8c47d4d5b889e)))) (q (q (q (w 0x69408e4d5d8642 0x229c30389049abf 0x358e612835e9ac3 0x1aa4513860b05cd) (w 0x1db436486cd0d4e 0x180c363476d8e56 0xf743b64d658d4e 0x17c238476d87b6)) (q (w 0x359e2f0867288e3 0x23fc292851b18c9 0x1bac0d386ec9ad3 0x35b632186951ad7) (w 0x2caa5eac5cf17a9 0x1a642198431187e 0x7446034b2b87f2 0x30346b68b2e987f))) (q (q (w 0x1c242638672965f 0x35c60e280909adf 0xd526b9c3031211 0xbe45af4d758712) (w 0x18f42be85be96bf 0xc0c1c282649aef 0x34345c386e49af3 0x190c346890d07be)) (q (w 0x1a6c2e085c30c6a 0x18f42be8c52970f 0x35c60ea8d709a1b 0x1c6a6bdc20d05cd) (w 0x19ec2cb4d7d8412 0xcda6c0c3351aff 0x249c38b8d83819e 0x2aea6c2c2090422))))) (q (q (q (q (w 0x16345a84abb8e06 0x1dec53989d1066a 0x19ec35088030ff2 0xcd42c486a096a3) (w 0x2054407877b0ff6 0x162c5a84d878cf6 0x19dc6c386c70b0e 0x240453288688b0f)) (q (w 0x242a2c5c4fd0a02 0x242a532c5870a3a 0x31925a8c5870a56 0x1c0c5328b51102e) (w 0x242c2ba890711fe 0x161e48484c70b0e 0x205e37b86950ffd 0x2ce4120810d11f5))) (q (q (w 0x1a6c23085c31426 0x13f4280890110d2 0x241c2b985871206 0x15d448385d90aea) (w 0x29963fd86a08b0f 0x16ba5a8c8030d41 0x360a6c3c2c3057e 0x361c38f871b124e)) (q (w 0x1dec20c81ad036e 0x1fdc40187d7136e 0x1a5c2784d838d42 0x2540b54d898a96) (w 0x1d8438f4d8b836e 0x165424d804c9b1b 0x1fe453985971b1f 0x43c5a245978d42)))) (q (q (q (w 0x18434e837304d6 0x241c4848383048e 0x1e6c2cb85c90b96 0x35446e8bbb10d2) (w 0xc34188831301a2 0x23e419a833d0616 0x161c47f8837106a 0x4f40cb8b448b2f)) (q (w 0xe0c123826b0282 0x5040cb813c9b23 0x14240d285569b27 0x1a1c23086f51ad2) (w 0x1a542df85c51aee 0xf4c1ef890d0c86 0x4e462b80fb06ba 0x23fc0308d9111ba))) (q (q (w 0x1a6c5004d95906e 0x13f448084611b2f 0x36660e5819b1206 0x240c0f184cb0b15) (w 0x2afc2cc4d9b8826 0x34544fd844b0c8a 0x20dc5a28d9b098e 0x172c48385c911fe)) (q (w 0x264a6cdc0611212 0x36646cd4d9d8706 0x4fa6cdc5cb120e 0x34526cfc383021e) (w 0x44458b4da189c6 0x368448184fd1202 0x3740768a6d0482 0x367c46e830d1b2a)))))) (q (q (q (q (q (w 0x1843b889c7106e 0x23741228b869b43 0x11842658d0717a6 0x271c27e89010b16) (w 0x14fa5c3c771141e 0x180437083e10126 0x243404886a50c0a 0x1bf431a86451216)) (q (w 0x17fc33a866f0e06 0x112c23085991202 0x240c2638d1508ea 0x366c6d08b45170e) (w 0x20d447c88fd00c2 0x1dc450788ff106e 0x241c2e487771376 0x356a29fc9090b96))) (q (q (w 0x343434d846d0efa 0x2f4e26388ff08c2 0x2f4c6adc4ff1201 0x366e280890297a7) (w 0x242429f886917a6 0x5742e485cb120e 0x165c4fa85970b0e 0x2a1c07688fa8a7f)) (q (w 0xe0c089813d149e 0x17844f6459780c2 0x414484835f11f7 0xcdc067871d0e8e) (w 0x165c46e830d1a46 0x21a403084fd1202 0x10741e982e10a02 0x271c4db877b0832)))) (q (q (q (w 0x6e452487f71006 0x824101883511f2 0x315a4f6c53f0422 0x1bf41338b0f13f6) (w 0xb8448484c70bc2 0x1c6c38f81b7083a 0xcdc48680cb019e 0xc341ee83df07b6)) (q (w 0x20dc41a88f911fa 0x5026d1c06111fe 0x90c11f89fb1a6e 0x34de1c188ff106e) (w 0xba45ee89fb1b3d 0x23741c18d3704c6 0x23fc41b83d31b46 0x360c20b4bdd80c2))) (q (q (w 0x34de3508803136e 0xec6a8818f0259 0x361c38b87351b16 0x6cc19b841d0626) (w 0x34dc5ee886901a2 0x26dc3bd872f0eae 0x1fdc40189c70fae 0x172c4f689030d42)) (q (w 0x161c41a88f911fa 0x229c10882090406 0x24222c3c53f041a 0x161c48385d917a6) (w 0xe0c55b47359b36 0x17646cc8da093db 0x240c37e89a6956f 0x190c55b8b870122))))) (q (q (q (q (w 0x91454683df121a 0x242417c8267046a 0x23fc41b8771138e 0x176403089ed11ba) (w 0x1b345a38d94934f 0x2aec122890b13f6 0x242417c84c704ce 0x80c47f88370b22)) (q (w 0x303a55bc0610bb2 0x271c4db8bdd0e62 0x2adc35087f71006 0x229c4d383370196) (w 0x27b446e830d041a 0x176439a886900c2 0x8441018587120e 0x29ea4d3c53f0412))) (q (q (w 0x28045098267034a 0x132c230869b05f2 0x13f42c589011212 0x21a403089a71206) (w 0x161c48385d90e6a 0x14fc101820d114e 0x1bb229fc8ff106e 0x2c722c3c64d07f6)) (q (w 0x1e6c026458b9342 0xfec59747359776 0x35b434a87ff1666 0x18fc548479b8d62) (w 0x188428e8c648fff 0xc0c6b78a690c7a 0x17242e589071212 0xcd433c86c69343)))) (q (q (q (w 0xcd24d3c20d0c0e 0x355c3d54a7b960e 0x1b343028601156f 0x2c1c19b80cf0e36) (w 0x242c53d82090422 0x1fe43bd89d10a4e 0x20d447c88fd1006 0x29a43098d689577)) (q (w 0x2e1e47b85c91212 0x2e1c31e84ab0c61 0x24241818a691ade 0x1a842e485cb120e) (w 0x2aec29f88f70b0a 0x23fc4d086a094d3 0x14fc47b8abb14d2 0x161e34a85869343))) (q (q (w 0x2432534cb8d1551 0x1b242ff86a51846 0x2e2446e4abb8d9a 0x18413689930406) (w 0x21a25c3c3030716 0x1dec5c38bbb8a02 0x24241818abb102a 0x23dc2e485cb120e)) (q (w 0x2f4e4d089030a7e 0x2aee2eb89a31575 0x165c09f81d917ed 0x292c4fc8ab28b2f) (w 0x243437f882b0cda 0x1b3436485ff0d4a 0x2aec4d188ff106e 0x84406782149057))))))))) (q (q (q (q (q (q (q (q (w 0x17844154ab38412 0x240c280886917a6 0x242429f88f71342 0x20ae29f88f71ae6) (w 0x240403081130b2d 0x165e47f883709fa 0x782379c6f30295 0x2fdc21b8375032e)) (q (w 0x1a744c98bc100c2 0x2aee181837f048e 0xf4c52589f90121 0x8d412289c7151a) (w 0x1845c3826b0ee2 0x237428088690716 0x242438283031576 0x20dc2e485cb120e))) (q (q (w 0x14fc47b815d11fe 0x20ac48589a11206 0xefc5748d32906f 0xc3419a820d114e) (w 0x200c3bd882b1216 0x14fc47b88370d42 0x20de0858a4e9057 0xe2c415859711b9)) (q (w 0x14fc47b89a11206 0x24408783748a7f 0xe2c18082ef17ee 0x240c29f8bba86eb) (w 0x8d4131453f9342 0x1a9c30086c68b2f 0x26861e187409057 0x3e255dc61315c9)))) (q (q (q (w 0x296a572c0110012 0x13ea52dc323070e 0x12f425f869717e2 0xb6410044fb8976) (w 0x1b046684ae985aa 0x11842e24b878d6e 0x1d0a2e2c69b0bb2 0x1c145184743832a)) (q (w 0xdb6544836c97a7 0x170a449c89318c5 0x15dc116821b088a 0x2dbe1948b6e9513) (w 0x9a238cc2cf0e31 0x1112051c2650146 0x14dc5ab4bdd864e 0x4ec013813e97e3))) (q (q (w 0xc9c1248372981f 0x152435d86ee98c7 0x34de0ce811e9a67 0xe3c0f482bd137d) (w 0x9b26b4c1bf082a 0x1841364d6f80be 0x19462f586509ae7 0x360e25f84bd0dd5)) (q (w 0x19d26c5c3c306a9 0x191c3764d958bfe 0xfb42184d9987f6 0x10c023826a9b43) (w 0x369616a828a9b47 0x1c8c30086050f59 0x36a63b787ac9b4f 0x36ae1d48d71085d))))) (q (q (q (q (w 0x29ba6d6c3b9196d 0x8a43d94a6f8642 0x36c65088daf8432 0x36ce02c822d04d9) (w 0x18de1f086370dc1 0x11846298a0909e1 0x6745cb828a9413 0xbd4180809110b6)) (q (w 0xdbc121823f1b56 0xc941f683a906e2 0x9ac02f8bf690b7 0x34da5cbcda306de) (w 0x81438d4d37818a 0x36ae12383729b47 0x288a5b2c32716c9 0xa41354a23864e))) (q (q (w 0x80c1a8402984ca 0x90c204836e9b6b 0x99405183089b6f 0x11402383728613) (w 0x164c3e986cc9b73 0x226ddc4e50896 0x26542bc85310a42 0x223e0a8888e9b7b)) (q (w 0x36fe10c8229088d 0x135c6df869106a1 0x1bac0d385569b83 0x83419d4dc38dda) (w 0xdcc0d1836e8677 0x371e4e886cc9b8b 0x16fa511c00f1445 0x35c26e4c57f0482)))) (q (q (q (w 0x372e218843305de 0x146180805104d9 0x13c25d7c3bf175d 0xffc1b74dcd8d22) (w 0x2426e7c3250486 0x1a3c6e8cbf71882 0x34a62e98d289ba7 0x34e66e58d3917ed)) (q (w 0x114c59dc5df1675 0x375e2ef859e9bab 0x1a0412385d9172d 0x91c2ec8a630d1e) (w 0xc041778dd294c7 0x91c2308a630b86 0x34da531c5d90d3a 0xc941b74b978d3e))) (q (q (w 0x18a415d4d3787da 0x374e1808d6e8c53 0xe826ecc6810b41 0x1424b89251b4a) (w 0x55e0ab832d001e 0x257c00980110f65 0x146c2928012924b 0x16c091813e9b4b)) (q (w 0x27743664ddb8102 0x2e8e5d18a8c9bbb 0x1b6a6efc2f90cdd 0x2a423a4de18c32) (w 0x379622984e49bc7 0x48a6f3c2810741 0x37ae69d8de99b26 0x3ac6f6c22906a1)))))) (q (q (q (q (q (w 0x9b4166824a9bdf 0x257c0048924859b 0xb5416e85fc924b 0x118a6f8c67f0d02) (w 0x12440644638092 0xc62548030901b 0x2e1a254c31f1ab9 0x3744374b878d7e)) (q (w 0x319647f8c6490df 0x3182635c8b118d5 0x32c46644c618afa 0x189e30a86269963) (w 0x32f2316c6190c59 0x337c6794cbd81ce 0x337e2ea8d0c9993 0x32125b7c69f16dd))) (q (q (w 0x136c3a54c858c5a 0x2dc62bb8b708e97 0x3662679c6991b6d 0x177c6d94d0d8dfe) (w 0x55e36081569abb 0x2d7a5ccc30f1731 0x345114b5f8c4a 0x2a262e98a889447)) (q (w 0x27ca541cdb91505 0xe0c5d349f38656 0x322634f8c88974f 0x34ba674c89119d1) (w 0x1bdc3cd4d2f801e 0x1cd621d87348f37 0x216a69cc37f1a71 0xdfc531485b86fe)))) (q (q (q (w 0x2c661c18b1894c7 0x28226c8c5d71b21 0x12343194a098d36 0x12fc2e0462f8c5e) (w 0x1aec63246338976 0x55a632c6bd0d72 0x345d341578016 0x34be0068d2e974f)) (q (w 0x30a258cc00b1631 0x83445f4c298716 0x2c042298cfc9b33 0x36de67e859e9b67) (w 0x17f26f9c68d0b3d 0xa043098df58c7a 0x18943098cd09bef 0x328611a8ca09bf3))) (q (q (w 0x2e1a6fdc6470cd9 0x85c5e14dfd9a1e 0x7025e1c32b0afe 0x183c66841c18eb2) (w 0xb5420747598c3a 0x37fe6e2836f0402 0x23b2700c6050d99 0x1d1c0834e0387be)) (q (w 0x136c602439f873e 0x381630886da980b 0xac2703c22906a9 0x14846454e0984f2) (w 0x337c4774e0b8a62 0x383e30785a09c1b 0x23ca427c6bf109d 0xa141cc4e118a66))))) (q (q (q (q (w 0x38563078dd49c27 0x337c47785cb11da 0x203c3fd86a1131a 0x23d435287090d92) (w 0x38467088e0b0dfe 0x38442948c3f155d 0x1ae46184c3f8606 0x384611487f29863)) (q (w 0x385e1f782850735 0x336a70cc07f0fd1 0x1b415d4cdb8642 0xcee187833a9c37) (w 0x2aa270ec80f1639 0xcf470fc9ab101e 0x388e143884e9c43 0x2c72712c9bb1645))) (q (q (w 0x128c3364cf799ee 0x1af468644a38ce6 0x38a63458d0c9c4f 0xd541a6832119e1) (w 0x238e1f988e299e3 0x2bb261fcc3f11e1 0xecc0a986c1125e 0x249e06a892695db)) (q (w 0x322e28f852f1915 0xd3a512c48d1449 0x2c1c19b4e2b863e 0xd6a716c99b13a2) (w 0x12ac36d4e2f87ca 0x115407984e49c63 0x5be0b784e49c67 0x2ba416e82af0bf9)))) (q (q (q (w 0x1afc0cf88230822 0x2a2c57a8581109e 0xcac037806b0026 0x340038aed0766) (w 0xc345c2482384fa 0x213c298801295d3 0x340038aed0766 0x1a945734e3584fa)) (q (w 0x67c38c8bc495cf 0x208c1d9800d1c6a 0x26764ce833c8e33 0x53c00687df1789) (w 0x27cc1cc806f0fbf 0x1c57683b30e32 0x2d0a38cc27d001a 0x2f0a5a1c6a1061a))) (q (q (w 0x208c4f94bc38482 0x1c57683b300de 0x2f3c3714823801a 0x26ec4078b5493e7) (w 0x213a5aac7771356 0x9f441180130fbe 0xecc006800715da 0x208e52889b88fbf)) (q (w 0x213e20b89d31551 0x2bb66e28dcf0121 0x1dfa5e2c38514dd 0x175c3194bcf8e7e) (w 0x251a71ac9530c67 0x18443984ff1b2e 0x12ec25e85d714fa 0x1eba6cbc95312ae))))))) (q (q (q (q (q (q (w 0x1eba71bc0db01d6 0x38ee0718e3981ee 0x1a8471ecdc70ff1 0x17fc720c5cb1c7f) (w 0x187c4a7895b1c87 0x164c225846c9c8b 0x391e25d84b90fa2 0x365e6cb8e4512ad)) (q (w 0x7fc722c5dd1531 0x365c145863103e2 0x255c0478491090e 0x23407a81589b2f) (w 0x13fc4a34e49891e 0xe7420886f709f6 0xe24439811d1c92 0xec41a6835306f6))) (q (q (w 0x29cc591820d119a 0x2342e586a10ff2 0x3c35b85ff011e 0x13ee25c84bf17a6) (w 0x13ea724c7291645 0x7f40f88e350bc2 0x320c146828b03ee 0x12446cb862d190a)) (q (w 0x7f64ab848f011e 0x834145c7290b29 0x23458f8352851b 0x13ec101828a89f7) (w 0xa34466831f0742 0xa2e35b85750b96 0x1dda146c5cb1c91 0x83414644fb9c4a)))) (q (q (q (w 0x17fc1d888cd0e53 0x1652145c5ff0516 0x2f43d749bd937a 0x12fc2f08bd2963f) (w 0x1dec5944bd38972 0x1654712c7d51b2f 0x38d62ba820d0b96 0xe3c20b82951645)) (q (w 0x1e144db8e4994e6 0x1a843fb88030ff2 0x1034378895f0d5e 0x12fc1ab831507aa) (w 0x2454047808d097a 0x360a725c5cb11fe 0x1846474e4d8d32 0x29f2647c26906a2))) (q (q (w 0x17845f08c8f04ba 0x103c1b7836d0d3e 0x239c1bd831d1c9a 0x1b4471a88cd1c96) (w 0x17fc047808d0daa 0x23fc5e9863312a6 0x1b461bd834c84bb 0xa34101820d119a)) (q (w 0xcc58f46d58d0a 0xd3c537834d06e6 0x360a58fc37b063a 0x2332647c6b10dee) (w 0x17fc36a8b1f1c6a 0x97447f863312a6 0x1e4c3c48e4884bb 0x172c3508e470ff2))))) (q (q (q (q (w 0x1bdc331895f0d5e 0xf5418a85750bfe 0x9744738e4b11ce 0xa2c47f8bd3122a) (w 0x17fc24784911906 0x255c319895303fa 0x12ec25c8b4c84bb 0xb8c17287388dab)) (q (w 0x177436a4b1f8f0e 0x97424884870c62 0xd6a12ec8b112ae 0x21ca5a6c30d07be) (w 0x8fc4a384ff1c6e 0xc544e54bd38d3e 0x2f4c47383d51397 0xd341a883b111fe))) (q (q (w 0x93417082350d0a 0xdc405e8e3897a7 0xf644e588e7047e 0xd441d888ff081e) (w 0x8d4047808d069a 0x92a4e5c95f0826 0x1a3c18e83210b7a 0x272c25d808f097e)) (q (w 0xb841268bd3191e 0x38c3d749cb97c2 0x8fc71d83508f5f 0xa2c72588e7063a) (w 0x17fc2eb825312a6 0x285a4e5c9cb0826 0x91c5f088e705c2 0x8d414689530bae)))) (q (q (q (w 0xa2c4a94a17841a 0x1bc47268695081a 0x12fc4af89b5191e 0xa2e047808d097a) (w 0x95612d825517c1 0xa2c4e58a171199 0x124424385850c62 0x104c12a88b10bfe)) (q (w 0x2f8412b8a7c84ab 0x7f412a894f0bba 0x359a12ac95704ba 0x12fc12a89150606) (w 0x349212ac9570972 0xb94513425781de 0x1b0c36a863084b7 0x9763318491090e))) (q (q (w 0x252c145c06114f9 0x256c248c703090f 0x255c12a866304ba 0x976058835e84ab) (w 0x9543168e3d1bf1 0x1b562ff8957091e 0x1af4208837b1a31 0x23c04683a10732)) (q (w 0x2682047c3ad063e 0x23a4e5c31f0446 0x140128159153e 0xeb415889cb095e) (w 0x88c247808d010a 0x944d488fe804b 0x274433182f90bfe 0x2d345a38b1c804b)))))) (q (q (q (q (q (w 0x1c2437e891512be 0x254a042c235090e 0x21447382471492 0x18b46fc85ff0daa) (w 0x95430f894f091e 0xd42042c9570cc6 0x344402c82590f5e 0x29244a9824114fa)) (q (w 0x88c4a784bb097e 0x21446680250ff2 0x18b46fc81fd0cc6 0x255c12a861f091e) (w 0x2165218672804b 0x2364a3869f1401 0xbe425f84b91acd 0x964ab8255004a))) (q (q (w 0x253c3198e4312a5 0x18b46fc80250c3e 0x964ab8255091e 0x12ec25e84ff0119) (w 0x23e07a8dac811b 0x2eb20fec3151c5d 0x89470d42558446 0x121e30389a484b3)) (q (w 0x1bc2247cc690b8d 0xf4c1ef895f0dfa 0x26c225ec4bd097e 0xec41a746338412) (w 0x1b561ea8cbe8cc7 0x8023d7c2231741 0x124433548cd8d02 0x255c25f84b9004a)))) (q (q (q (w 0xdf41a7449195de 0x42c1b948ff863a 0x12e425f8dde928f 0x254e4ab8aef004a) (w 0xd42145caef0515 0x253a4e5c31d06fa 0x12f4236884f08a6 0x12ec25c808d11ce)) (q (w 0x24544af89531162 0x19bc17087090dfa 0x944ab8aef0cd6 0x12444ad84bf0972) (w 0xa2c4a5828b10e6 0x2361158abc804b 0xd52145c0e71721 0x135c223449181d6))) (q (q (w 0x139225cc2210462 0xcf225dc4d301de 0x74421744bd924e 0x2e5c1b644bf8702) (w 0x79c4df487386de 0x43ae82129163 0x33406987208427 0x239e11484908ebb)) (q (w 0x117a48ac1d10e79 0xc945b349278f32 0xf5420b494b8d3e 0x254e1928372929f) (w 0x224a4abc3d90831 0x256e299851f0a5e 0x227c298852119a1 0x22f430f898492bf))))) (q (q (q (q (w 0x1afc6fb49bf9962 0x2ffc19a4a178afa 0x2a7e289869294fb 0x2bbe060832b0fe5) (w 0x32ba5adca8916b5 0x305400880090932 0x2c5427a4b67804a 0x2460128090962b)) (q (w 0x27aa545c0251515 0x944fd49eb804a 0x2cce0128b3293f7 0x311a541c0251505) (w 0x945674b97804a 0x209e0128826959f 0x2b5a5e9c0251811 0x9457a4ad7804a))) (q (q (w 0x2f860128bec95eb 0x2fda542c0251509 0x940094bed804a 0x2e9e0128ba68027) (w 0x2c62175c02505d5 0x945844b19804a 0x4601280109613 0x2d12004c0250011)) (q (w 0x9456e4b45804a 0x1e6e012879a95bb 0x36425fbc0251ae1 0x945d84bff804a) (w 0x2cbe0128b2e9763 0x36f2604c0251a71 0x946e84c47804a 0x216e012885a98d3)))) (q (q (q (w 0x372a572c02515c9 0x941ba4c8f804a 0x1d0e012874286eb 0x369238cc0250e31) (w 0x9453a4d11804a 0x298e0128a6294eb 0x2bb23efc0250fbd 0x17ec1004025804a)) (q (w 0x89c2bb89e08bf7 0x2bb66af84f093c3 0x2012621c4611885 0x137c2d24d39865a) (w 0x14bc63f44df8d1a 0x35c61e98af09abf 0xdb26c1c6430b7d 0x2a426c8c045008e))) (q (q (w 0x191c0484a919656 0x1bbc37685551657 0x12427b4da597c2 0x18446664dad808a) (w 0xc943494ccd923e 0x19aa6e5c6bd1b7b 0x26126e8c6430baa 0xcd237cc6f90dfa)) (q (w 0xc945714b5596aa 0x377e2658bee95c7 0x18ac2d34e1b860e 0x243e44e2f88b2) (w 0x110a71ac0110026 0x126471bc0110026 0x2a8a22cc45b08b2 0x38ee3fc8e3993a2)))))))) (q (q (q (q (q (q (q (w 0x201271ec4430b45 0x390e00880090026 0x2400880130fc9 0x392600880149c8f) (w 0x2802725cae509c9 0x34440048011088a 0xca45ee4e4d8a4a 0x393e26d869297bb)) (q (w 0x14bc728c51f1249 0x395622c85a29ca7 0x34a272bc95b12bd 0xdda72cc24717ba) (w 0x390a72dc403064a 0x39643494e5d8a5e 0x397e2e98577132a 0x2f72730c6b9126d))) (q (q (w 0x1a3c12385c30052 0x399630a85a49cc7 0xdfc42d80471a6d 0x399e1e08c0890b7) (w 0x2a4261fcc3f110d 0x1702548c6fb0d62 0x3932734c5d70c86 0x20342df4e4d8a36)) (q (w 0x146c5f745c78b8e 0x39ae2a886ee901b 0x98a736c1ab12ad 0x303c09e8a850066) (w 0x174c4ca4c0f80aa 0x352c54281369cdf 0x91c1b683731cc6 0x1bd26a5c0550706)))) (q (q (q (w 0x73c0a04e718aae 0x39d602e80909ce7 0x39ca6b4c1b11ad1 0x13c0a0405d80ba) (w 0x39ce49b8458809f 0x2b1a73bc08303c5 0x2f845674ac7847e 0x2f846204e799b72)) (q (w 0x9242e14e7b8122 0x19ac055866c9cfb 0xbfc0e7874e8157 0x1d3e32685c685ff) (w 0x1fa24c9cb451325 0xed436d40018002 0x3a0629084589cff 0x2400880130f6d))) (q (q (w 0x3a160e780909d07 0x4ec0a081111ce9 0x3a2600887f49d0f 0x4f2561c2271585) (w 0x15443754e8b821a 0x175c4cc4e8d8d76 0x7640e480909333 0x347635e8d1c9d1f)) (q (w 0x3a4635d85510de9 0x9aa5c6cb8d0d8d 0x2421bac24706ea 0x1ae427c4e938aaa) (w 0x39ae35d8e6a89f3 0xdb274ac4cb1819 0xdca74bc383048e 0x91c6a58d2917ba))))) (q (q (q (q (w 0x1aec0094e998706 0x4c7444e9b8d72 0xef444f4e898012 0x14bc7444e9d917a) (w 0x35a60598d689d3f 0x39663478e6f1cb1 0x44c6838d3b0889 0x3a4e74986ee9cdf)) (q (w 0x1f22750c1510191 0x4f40768bdd15a2 0x44c6838061149e 0x1bf44bf4ad18706) (w 0x38c07b8cae9d47 0x39f62bf8e7c9d4b 0x37fa753c6b31a79 0x91c18e857f0432))) (q (q (w 0x2c540644ea986f6 0x2c5619484db0232 0x2bf6192810b15f9 0x281665f8a051921) (w 0x1b6a528ca511651 0x1a746314c918d6e 0x12f625e833498c7 0x25b2690c3e31a41)) (q (w 0x6dc38f4eab8c3e 0x14fc4824ead835a 0x171e16e85c69d5f 0x242758c6211901) (w 0x2ff6005815117fa 0x5f273ac0431ce9 0x1adc73f4eb38386 0x34ae11a8d2a9cff)))) (q (q (q (w 0x3a1264ec6af1939 0x3ad609b8e858386 0x3ade02d81cf026d 0xe444ab8d69082d) (w 0x1fdc4018785136e 0x7418783d90d5e 0x1540728eb49ad3 0x86411487e49d6b)) (q (w 0x86411487f09d73 0x3af606c88049d77 0x25c275fc401150d 0x2a1c20080911782) (w 0xe0c570884b047e 0x3960728ebc9d83 0x201275ec5e112e1 0x98a761c2190452))) (q (q (w 0x39dc2074ec58486 0xbdc0484e778332 0x3b1e10b826305d2 0x255a764c7e10c71) (w 0x158420c4a5194a2 0x3b360d581389d97 0xe2767c5f11c8d 0x1adc3494ed188aa)) (q (w 0x126e24d87349da7 0x2a0a76ac5db1b65 0x44c09e813b0142 0x15c5ee4ed78d3e) (w 0x3b661d8834c80af 0x11b276dcc1d12d1 0x4f276ec4530bb6 0x44c5d88ed700ae)))))) (q (q (q (q (q (w 0x53c75940578d3e 0x276c6b48b289d67 0x25926b4c8030ef6 0x147c6af4edf89fa) (w 0x35366a684e49abf 0x11d25d8c1131761 0x2c4419a4ee18996 0x1e3c3c88a0f1336)) (q (w 0xed44514ee38832 0x19e433b89bc9dcb 0x3b9e27e8966937b 0x103a774c4fd12c5) (w 0x21c0448d9112a6 0x39ba023c045008e 0x2a5c08984d3149e 0x1841c181130113))) (q (q (w 0x4fc0548a82881f 0x115c5368d050216 0x177c563847508e6 0x3ba46c8c0610706) (w 0xe0c023840f08c6 0x254c73b836c9cdf 0x44c030808892a7 0x39de56a8a6c8113)) (q (w 0x24c2d889271929 0xf4c1b78acf046a 0x6e429f8419064a 0x211449488951ad2) (w 0x1f5c4db84fd128a 0x172c52487f71006 0x249e76f83830aea 0x249a76fc5e11dc1)))) (q (q (q (w 0x39bc299840f008e 0x13f446749278706 0x103e20789271cdf 0x1f92493c5e112cd) (w 0xe0c09e8a8701ba 0x114c2ef84729dc3 0x118c0308ee91dd7 0x3baa776c40f0d3e)) (q (w 0x34ec7704eef80c2 0x249c1354d3b8706 0xb840308d3b06d6 0x26dc20c841d07a6) (w 0x172c0dc86a11006 0x1a0c1c18965112a 0x3bb4299840f0d3e 0x2d1459c8e7686d7))) (q (q (w 0x13f41b5440f8bc2 0x103e030840e86d7 0x3a5c54b8c0f0889 0xe0c0898bb116de) (w 0x2daa5d8c2470d3a 0x26dc4808419064a 0x21144a288031ad2 0x29c0a04b6b9252)) (q (w 0x24040658325004a 0x80c1708a511556 0x172403089ed04d6 0x233c0dc8b6b0d42) (w 0x91c34e8383112a 0x171e2bf85c696d7 0x2ec45b5c4fd16d5 0x303e1c1869d008e))))) (q (q (q (q (w 0x1a742e98a8913d9 0x303c1b54d3b848e 0x1a7c044436b8a66 0x3b43f840898706) (w 0x39de27e8916981f 0xdae1b58ee18112 0x3bb652780ed0889 0x2a0c3488d0509c9)) (q (w 0x4f409d8eb700aa 0x2922541c0e90706 0x203c4b18d058ff6 0x259476d80611dd6) (w 0xdac044846309fa 0x373c528890086d7 0x50404882030356 0x1842ec805d13da))) (q (q (w 0x2a0c08784fd119e 0x2dac34e838301d2 0xdac34e80471762 0x240a023cee10706) (w 0x3b440289db1d82 0xe0c09e8a4f0196 0x103c4b8405d80c2 0x1dec02e810b021e)) (q (w 0x25b42e586a11006 0x22423180611dd6 0x25bc468884b0706 0x3b4402405d808e) (w 0xca4402436b81ba 0x103e34e8c6306e6 0x201404885c716c9 0x16c207810b021e)))) (q (q (q (w 0x1a74425838300aa 0x264c4b8440f848e 0x254c09f45c7821e 0x3a45ff897092a7) (w 0x171c4a94a839096 0x91c5d8840f1506 0x11c425805d0d3a 0x42c09e40478706)) (q (w 0xe4c100405d81b6 0x8fc5b2857b1bfe 0x36fc22184e48727 0xd446f780450432) (w 0x174207c0ef027a 0x11c18e83830b8f 0x1842e3404780c2 0x3b322e3c31d0706))) (q (q (w 0x83419e495381f6 0x740f380d69507 0x15c54b8eec96d7 0xe0c34f81131a0e) (w 0x11e023893f00c2 0x237202bc4db1d41 0x8f25d8c3df07b2 0x1a8c3704c638ec2)) (q (w 0x15e08680569a0f 0x15a331c31f0cc5 0xfc1b04057865a 0x275460e4dff807a) (w 0x397628f8e5c9d43 0x373206cc0d900ad 0x18d42474dcd8d0a 0x19e458886e10a6e))))))) (q (q (q (q (q (q (w 0x1a6c1b0835d046a 0x118460d848f81f6 0x1a445eb835c9837 0x271c60d4bd78616) (w 0xdc2394c1b941e 0x2f5e3428bd69d83 0x2b32766c8230831 0x342c1ad421d843a)) (q (w 0x42566c2bf0586 0x342e19681511bce 0x1abc0fe87810dc5 0x327e0758c9e8f03) (w 0x169a6f3c19f02b1 0x1a3c5b3445788ae 0x2ab4230848e9db7 0x3a860dc8ea0891f))) (q (q (w 0x15fc770c32b1da5 0xe6c6f383a09ddb 0x24f43528ca29bcf 0x36438c87f09947) (w 0x3bce247891c9de3 0x247277ac69b1dd9 0x247277bc48f148a 0x16047704ef98d36)) (q (w 0x283c4f988409df7 0x37460749f3938e 0x24840658bd8981f 0x3bfe10d87f29dfb) (w 0x221c1e38c6f19e1 0x384610c8e1099e3 0x221c67883c718de 0x38261748e0899e3)))) (q (q (q (w 0x36c08680610279 0x3762781c3891e03 0x8b477f4f05844e 0x8d41708c169dff) (w 0x1dec5a684171712 0x1fdc40189c7136e 0x12d43724c1787be 0x239c3f84f07896e)) (q (w 0x2e22784ca6f14ba 0x172c5bf4f0b8406 0x3c362bd8abc96ff 0x29c082817f03c5) (w 0x4e438b82670e8a 0x740f380cb0b92 0x1a8407d80b10406 0x1fec68d8b891372))) (q (q (w 0x1e4c11a89c71336 0x32fc5d1878f0f22 0xf7c092815d0372 0x5fe02a813c814f) (w 0x283c4db8ecb1779 0x1b24765c809102a 0x3c4652488ee9e1f 0x11d4680846111da)) (q (w 0x80c19b84c10196 0x2c467718b110ac6 0x23c44768cdf1e21 0x134c27284531916) (w 0x59c00d86f29dc7 0x2c4429c853d02d6 0x1e3c50788e11062 0x1f1c3c987fb0ea6))))) (q (q (q (q (w 0x6e464b833d0f2a 0x266c19b83130622 0x3b8c0658cbf0f22 0x1e4c3fd86a10b92) (w 0x361425e401b997e 0xada29cc7390e3e 0x23c445286110502 0x14e404982e50062)) (q (w 0x26dc3bd841d05c2 0x221c47288e11062 0x14f44018ee28a7b 0x13942298c8b11da) (w 0x14f644381b909a6 0x1fcc1cd82871915 0x1adc29e80dd15de 0xf4c1f183e11762))) (q (q (w 0x221c0308b3d0036 0x263402384d30a66 0x114c520453d808e 0x12f44768203157a) (w 0xb9438f853911e2 0x20c44db877b083a 0x1bce41988e511c2 0x1e5677f857b1531)) (q (w 0x23b42e58ef511dd 0x3b8c06e87f30f2a 0x1bcc40186a10b92 0xf845d883b5114a) (w 0x18459e801b07c6 0x134c29988870372 0x6e023853d131a 0x346c4dc80b116d5)))) (q (q (q (w 0x200c4e3877b169a 0x22343928b4f0fee 0x29a29ec30d104a 0x24c2379c4e700c2) (w 0x123c68089351492 0x80c06585c90de6 0x1fec5c489b90d42 0xfc4e38a0f1336)) (q (w 0x2e8c3c787910f26 0x49429e81b9197e 0x14cc269801b07be 0x29c299853c8de7) (w 0x13f4422892900c2 0x6e379801b024a 0x29046eb851f1925 0x235452488d308a6))) (q (q (w 0x283c3fd8b3d091e 0x1e3c3c984d3138e 0x6e427e8419119e 0x20bc1ef8533110a) (w 0x6e023801b1182 0x2cf40868cdb081d 0xe2426980611466 0x3bc61a46f3931a)) (q (w 0x18420747958712 0x2cf4221440f8712 0x103c34283211b5a 0x3bc26984e51e06) (w 0xd745648c12905f 0x10643c789c7141e 0x28cc0a080fb0356 0x11c37983df00c2)))))) (q (q (q (q (q (w 0x3bc1c48663105e 0x3834478401b8036 0x307440787fb1492 0x3072379c8ed1c16) (w 0x37943794aef9d96 0x310a379c4d301d2 0x26c47785630d36 0x238441885391492)) (q (w 0x168a588c1b911ca 0x2cfc06e8a411dfe 0x2c444768de508a6 0x1f1c20e86a10b92) (w 0xf844db877b0ff6 0x2054407881307c6 0x221c0dc8c1d1d42 0x134c41988f30de6))) (q (q (w 0x20ce2e58b428de7 0x22f434d820d1302 0xcac3ef85810d26 0x15e02b8b870ffa) (w 0x29244c28cdf1301 0x25ec02b890b1ad2 0x2cf4272895f08a6 0x14f407484d30a62)) (q (w 0x256442c893d024a 0x3ec0d58ade80af 0xf7c57780568a7b 0x24f442c80a680af) (w 0x139c03080571d42 0x11c00d86f307be 0x1a941ef8f0e80af 0x6c02b88d91182)))) (q (q (q (w 0x13f44b44057808e 0x13f45778968814f 0x15c379c98d07be 0x110a02bc01b008e) (w 0x29bc11486851b5a 0x13941aa834f1422 0x2cf4222498d89a6 0x3c0c20783211b9a)) (q (w 0x26340bb85350a12 0x134c2728795094a 0x1bcc4c6c38901de 0x6e023801b00ae) (w 0x271c50789bb1ded 0xc3419a87710eee 0xacc17b807080af 0x18641da8281164e))) (q (q (w 0x141c39084d08de7 0x1fbc42086e30176 0x1a843fb89c7141e 0x2ee18685cb0aea) (w 0x1a6c230857d18f9 0x1abc54a80bb123a 0x83445486f311ee 0x15c10182110412)) (q (w 0x2b7e2738839121e 0x1a6c230857d0b85 0x1ddc4dd8a45123a 0x80c127825f066a) (w 0x247466f891e95df 0xcd43bb89bb148a 0x2bbc37988a9041a 0x246c56f83e511ee))))) (q (q (q (q (w 0x14bc63f8b3d08a6 0xc34272844b0a3e 0x6c46f853309a6 0x15ec5a54aef808e) (w 0x17242e5891b15e6 0x1fe455686a1123a 0x4cc3f889b91336 0x2bbc06580dd01da)) (q (w 0x11c00d88df09a6 0xa1c19583a295df 0x1fc41e983e511ee 0x246c086815915be) (w 0x2cf4229813d1b26 0x14bc63f86b300c2 0x237c272844b0a3e 0x6c29984d3008e))) (q (q (w 0x86c48d4adf95de 0x8d448e82690b96 0x123e2e48a8d091e 0x246c77085cb1df1) (w 0x2bce269821b03ea 0x7ec48e8a991855 0x23dc57982690482 0x1a842e4848f07ca)) (q (w 0x271c50787f900c2 0x1fc44dc87711336 0x2b7c06580dd01da 0x11c00d88df15de) (w 0x123e00d8e7709a6 0x2b7e454820d00ad 0x82460d80bb1239 0x15c28488090422)))) (q (q (q (w 0x20e44878535183a 0x2bbe49089170d4a 0x271c50780bb1de5 0x15c40482110412) (w 0x2bbc77888f71546 0x114c227891b15be 0x243c2728b3d0896 0x134c77e86a51072)) (q (w 0x29f202bc921122e 0x248445480bb841a 0xe8c13e844295bf 0x143c286892f0e96) (w 0x246c56f8ef10a6a 0x139459e8453089e 0xf9447b84d31076 0xc3448b805707a6))) (q (q (w 0x231424784fd1dfa 0x15e023801b11be 0x15c00d882f1ced 0x29746f788048037) (w 0x15e1d8831f14de 0x123e2bc8615178d 0x201241dc5791cc9 0x36c1a84adf94ba)) (q (w 0xe2402b40db8646 0x2bbe761835480af 0x3162579c533112d 0xafc0d6809901aa) (w 0x106419b80b103ce 0x1dec4208b4d082e 0x1fdc40189c7136e 0xc341ef86a11686)))))))))) (q (q (q (q (q (w 0x186c6ea8e5c9623 0x93c6c94b2792e2 0x1cc12280390122 0x39746fb84cb1aee) (w 0x33f423b86830a5e 0x212c0768455167a 0x8f2039c6b700c2 0x1c7c119876103ca)) (q (w 0xafc17281ad04ce 0x105c20c823505c2 0x26ac4e38793169a 0x22d41068b890ee2) (w 0xcc41ef88491292 0xa046fa4b4b92da 0x2d2c3118e5d0afa 0x172c4b8896f00e6))) (q (q (w 0x2c442e48b2712da 0x23ac35b8533112e 0x18400d8919008e 0x2d345e78b1280e7) (w 0x18f42fe823504de 0x1a0c72e8d770c22 0x115459e8cfd1086 0x2c4618683df01da)) (q (w 0x4243c78e6d0271 0x2014048878501ba 0x9fc13d84cb1626 0x18f42fe866f04de) (w 0x99a13fc84b0afa 0x9fa5a7c2170482 0xbe43118e5d0d66 0x14cc44b8b111696)))) (q (q (q (w 0x25b42e5897112de 0x3af460b86a1164e 0xf7c03080731206 0x6c4758919061a) (w 0x1546f54073808e 0x37041918321100a 0x9fe1c4884b01de 0x4f40d580fb1439)) (q (w 0x3bc1ef80610282 0x240c18a89190712 0x23ac03988d100ae 0x2d3202bc0470036) (w 0xf7c4e38a0f146e 0x287661b86a080e7 0x25b251bc6a500e6 0x17242e585ff1b66))) (q (q (w 0x26e43508b1d0196 0x28dc3b887f71012 0x2b6c2758960946f 0x283c4208bbd01f6) (w 0x22d256dc3df138e 0xa744b8896d13c2 0x1a8458e85c90b22 0x1fdc4048b8916a6)) (q (w 0x25bc56d87710f1e 0x246402388eb146e 0x278600d805712e6 0x206c51bc9d11839) (w 0x2b6e3038d469037 0x25b411181ab116a 0x18422983510282 0x3704475827f09ca))))) (q (q (q (w 0x26341c4884b01de 0x15c4b989e111a2 0x6e023801b1232 0x2a3404c82bf1161) (w 0x25f202bc4170832 0x2ab468089831492 0x3ec10180cb0b92 0x21045c489b90d42)) (q (w 0x271c4cd87fb09a6 0x1e3c3c88793127e 0x3662425c975197e 0x114c492897d0de6) (w 0x32c28f84e5089e 0x22c65c489b90406 0x29244c38cdf1305 0x113c229892512fa))) (q (q (w 0x2786269851f09ca 0x25f44c3821b1e19 0x4cc55689831492 0x278406e8a6d15aa) (w 0x107435082e10b92 0x26ac4cd87930ff2 0x134c0308b3d1162 0x243445081b910be)) (q (w 0x2284425893f07aa 0x23d449189750a66 0x2902099c0470036 0x12e427248b181da) (w 0x25cc453172a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,13540207406371123019780),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,131952268165252),(13,1144037463540572287),(17,129659803073003585993244677),(18,609123023399700154888886550662),(20,1044936280432230533),(22,515038673424449088353142513809),(24,108312365498509),(29,145136608681988),(35,1144037463540818073),(38,178125984538628),(39,6789122479188067098757),(40,8560158546095391252613),(43,29233489468302896539468806274097760749414357450756),(46,6789226077372994969736),(57,1022576860345975360118189383733),(63,14942214005766452543494),(66,13873104597441314422960),(68,14429905049),(70,1139543212245663925),(71,106115154485405),(72,95668115996806),(81,1044936279761125521),(83,138552827412577),(85,9445818464107210014865),(93,4686036000204541804589),(107,163418362088262686699541282820),(108,968376734759198867),(109,828761848245592211),(114,8264871014483444801632),(127,1582191373794443236556237485244420),(130,10256777031044749778962),(131,10256777044239291965458),(142,819742003801809042),(143,963857191877664914),(144,963870386419859607),(145,963870386419851410),(153,9372085523308365422645),(171,986391685037916307),(183,115461875540123),(191,828746454143238277),(192,96725650673923516201844767),(224,1947304454500553425822304321011718),(251,128654404575399),(254,1396185707433091110),(265,163423802844805316831514509316),(266,1393944955634238029669111417706056277599240196),(270,71333560175307484032245923),(285,1324087980348203042),(286,1324114368627269666),(293,1035927981531652258),(298,869298094323638420),(299,8449437547607220232326),(300,8707709976289488380037),(301,144294678971646624732516993322805295824902),(302,11437229051169768382483),(312,106179065807071620372715647736749119029252),(319,67707741924637431469121632),(325,7121271974300132548761),(326,59380540940324),(328,128655344099495),(339,75564874330933331513090202),(358,574473698252265854808263770248),(373,869292046472691846),(383,1085462628489437329),(388,594281343638898662748672278692),(412,11363649242107861958661),(413,11363649245406598373396),(437,1008895387241717856),(438,855785096552431766),(442,4990047236499126695458810755088518),(457,42207978905968150681363856102809436323),(460,855787295844155546),(463,1744480360882367976155257424183302),(519,99517748945042),(545,887298196832829572),(546,109412279795844),(547,950348591616016516),(548,1022406185653944452),(550,12913153249393756520478),(555,1062977070777532549),(556,128658230165701),(559,21878194247),(561,15436792007),(568,1044949476048404625),(578,269902968788186869195566759980),(579,563017030610755629),(580,923326993851793540),(583,1139539913912131717),(584,6936804533563036999813),(585,986377388634980484),(586,1058434982672908420),(588,128657491853447),(589,4021700975135876497412),(590,15938473312430441660428),(593,9445818464106941358256),(596,99517815881786),(599,465518653890705178656339263620),(604,1031427680908771462),(605,118210654806169),(606,119997251088368065554128902),(607,58337681405931214381228185),(615,1080987069898653840),(616,1837518131762454546),(623,129757741736100),(633,122060220711062),(636,9445881518899972595902),(637,1391671665398423588),(645,135254628819142),(668,51177326554227825285614408649511403526),(670,707149263263768599),(671,837725059920863261),(672,77380661362296176107815099),(673,12913288357382577635358),(674,1648378493627318318),(683,1008928926708973726),(684,1144037465621479582),(685,1144036915530088606),(705,1053968771944571042),(707,9445881521098727104687),(709,207266465685612),(715,828759099466383399),(718,1067479019862401172),(736,1071984270166769830),(738,130857387614374),(739,12282405017),(754,15237560105068705497138),(762,633902377990552192322054316206),(765,75868766168444007664091299),(774,247607956756579826726766428164),(787,139104127590618),(788,76473007546184552854880396),(790,139104127500461),(791,1135039063399366828),(793,144296506903534699018170883200149044117508),(795,14093884496543895527471),(796,1648386740300103726),(797,1044941228704391304),(807,1080995317913796782),(808,1144045712898310318),(816,77380661380303429066801329),(817,1139513522411446420),(830,1945622115810689074),(872,846777347407757476),(874,11806353092076055748637),(888,1153061708313116862),(889,626468691797418628885549121668),(892,141304358772860),(899,141304224292960),(906,74356870862036485904154771),(907,14499438098204019703812),(908,102815948365981),(909,14647012050793696116740),(910,14794586003383372529668),(911,14610172612439680614406),(912,15089733908562725355524),(913,15089787958356128956422),(914,25234210844),(915,1265547233579999257),(916,486445391383273517),(917,14351918195407746891782),(918,3514653),(919,3547417),(920,175932665503806),(922,2804215866271046090756),(923,1769964137351897106),(924,14462598659850004201478),(925,1715938534814793778),(926,7121298999746791473305),(927,3416379),(928,846776247694688413),(929,797232802361991302),(933,968371786755547283),(934,57178161823764),(935,77078097838972648086167718),(936,3350811),(937,3416349),(938,9224218816401341014189),(939,3547421),(940,9298244510967307911292),(941,8080516166485946712196),(942,123615100264523036400721926),(944,3252519),(945,3350823),(946,1346637318593495086),(947,2150098839976533167854894152990724),(948,3481901),(949,3547437),(950,63140865294122556224637279633997430790),(951,3350833),(953,2398342471100536193044),(954,20737663035),(957,3547445),(958,1108009218089869510),(960,4685896367176019271718),(961,3547447),(962,3383611),(963,14499618272979467206722),(965,3547451),(966,89070240825423),(970,12148015257),(971,57178967113760),(972,3252551),(973,9408979020804250935430),(974,3252549),(977,3252569),(979,107605761626497342771732516),(980,2251609940124814520603068091187230),(981,14610298737421724516418),(982,15053020595190753755202),(983,102816485318804),(984,774708206148550700),(985,1144003375592931454),(987,1026909785281298532),(991,1040454672580345942),(992,729668911339962396),(994,3121505),(995,3514721),(996,1035916984536039526),(999,3088741),(1000,3449189),(1001,3121509),(1003,3383655),(1005,3449191),(1007,918837139931947165),(1010,963859390498111574),(1011,810737003167514676),(1014,14056905430107817787460),(1015,1860053722890649650),(1016,864780198695960640),(1017,819744202422255670),(1018,729666712316706840),(1021,3449209),(1022,1134996176338190460),(1023,77380661420846272818454711),(1026,1008895386771816544),(1027,126456052408487),(1029,9408979020804519690448),(1030,9445818460807936737456),(1032,1112493574183149722),(1035,1148557009375518910),(1036,5719053679877752840242),(1037,25703735421),(1041,176475307679764),(1043,77077913200373681049804934),(1045,208915598762085),(1047,14429888665),(1049,463926290647785508),(1051,828762947018973320),(1053,1139539913710534820),(1055,65893984305373307922112576),(1056,1396149973036736534),(1057,16845930644),(1061,628941244451743873521676623901),(1063,38388006913682204338290733),(1069,1107991623756079261),(1079,102815008759955),(1081,57430765657770610398552216),(1095,842259452048605331),(1097,1053962173263609884),(1110,9408708775686597656730),(1112,8449631210636796141702),(1124,7674638256168252833925),(1126,9113493306615820222627),(1137,9408708775686597656746),(1139,846777897163366533),(1149,1085464278226501671),(1151,846777347407552660),(1160,1148521271623344298),(1162,7121298999746791448729),(1170,1144042962843959422),(1171,15638118486),(1173,8892123365033620152460),(1175,986391134744920196),(1177,1148520721598988442),(1179,9224480051571094864050),(1181,139652339056737),(1183,139653010866302),(1185,279253417023684628),(1187,74355727132375418844422291),(1189,968378386040152217),(1191,1441187618846335024),(1193,689132115975217175),(1195,1441221704109482016),(1197,16980459548),(1199,138554169589788),(1221,131956832239721),(1222,1135030265829564569),(1223,117657945514070),(1224,14362542177),(1225,72846303856306408943321222),(1226,127558718603397),(1227,23575861470594266571079686),(1228,9445818464107210006701),(1229,3416373),(1230,207261498900500),(1231,15637774380),(1232,815249400700108957),(1233,3121256),(1234,68727664902248),(1235,14020912673430744506413),(1236,208915598770235),(1237,3449141),(1238,15034138776),(1239,9445872513899807908021),(1240,2150158270771006118228631549427716),(1241,864796144299327633),(1242,16980598910),(1243,3547457),(1244,169328482099220),(1245,3481957),(1246,4538385488073688784932),(1247,1067479014090506284),(1248,3088705),(1249,207262304419872),(1250,1053968771944571045),(1251,3383607),(1252,2629943),(1253,824258248618221716),(1254,9445602264933595521200),(1255,1031425481885761684),(1256,3416445),(1257,3121473),(1258,209461327675424),(1259,15504023716),(1260,584378427639960483573290868876),(1261,169328750534676),(1262,3121461),(1263,8892375579807764914321),(1265,63144820948320800601846590331817443373),(1266,1148539965200285846),(1267,3375208),(1268,8892375584755567329433),(1269,1013416030708703366),(1270,8560329682331475583112),(1271,1008895387174584452),(1272,1387164214124494893),(1273,8377244297794979301006968348926005),(1274,2531432),(1275,1396151622572630038),(1276,9445818439365110784153),(1277,1013405584475758726),(1278,1004400035360940166),(1279,16020111928430140967780360),(1280,135254830145734),(1281,633898146455067160037731631249),(1282,38386973832963681820303389),(1283,135254830145686),(1284,945856316234981872296256331898),(1285,100065961246871),(1286,1108016365720871078),(1287,3383679),(1288,103366442524819),(1289,135254360244374),(1290,2892097),(1291,1085496718316232877),(1292,563009331411681312),(1293,1445689568937787414),(1294,8523849832),(1295,14094073925),(1296,14429618245),(1297,9076761955752708694168),(1298,138554237517980),(1299,2150158270771006118235229424582662),(1300,14093884496543291498551),(1301,1112492474403037337),(1302,1004422574141300882),(1303,9224480051569819533475),(1304,9445818464106941382849),(1305,828761847507370120),(1306,128105185050676),(1307,27985436797),(1308,869297544769216676),(1309,9445818464107210014913),(1310,8412440461270913384512),(1311,801725406134829203),(1312,8449631210636796018820),(1313,3080425),(1314,1603338098971279396),(1315,1085495068646228104),(1316,25233776741),(1317,1153027620230865041),(1318,101715093749812),(1319,828746454143230088),(1320,4685765761137155276832),(1321,9445872513899338105005),(1322,11878793260),(1323,869294245496012936),(1324,1085462629093507208),(1325,869298094323474579),(1326,846777897163366547),(1327,9334921797192333541524),(1328,15637839924),(1329,1040449724376080518),(1330,3448936),(1331,56631627382820),(1332,314474552895314696800511041572),(1333,139653010358398),(1334,8560018913614342701188),(1335,103366442524835),(1336,574473093789347045242760659076),(1337,3416421),(1338,106114751643782),(1339,86871888846994),(1340,828761849185206425),(1341,1711537191580508196),(1342,572025875709968420),(1343,1085493416627118216),(1344,106115154436246),(1345,1387164214124453908),(1346,105015240040582),(1347,855785096552407190),(1348,9076838541684244783250),(1349,869299743993495686),(1350,1396149973036736550),(1351,31435797993673398709297188),(1352,77078355922232001445683334),(1353,8560118002701748928556),(1354,15637938240),(1355,1107986675685154966),(1356,127558718603428),(1357,107602810525747365972279332),(1358,107602884474902175663259684),(1359,9076816020391130185906),(1360,57430913249740898260172950),(1361,25502392379),(1362,13154549907),(1363,13154590867),(1364,1711437685778587693),(1365,2398315446753187594260),(1366,127008023134358),(1367,123157517369398),(1368,9445881521099398504638),(1369,11419197076557505870962197447618498712027799920646),(1370,1139511872942653613),(1371,119697676230352540327837762),(1372,8892375579808771711112),(1373,72846451448269549845381283),(1374,1139543212245663908),(1375,8892402627796626964589),(1376,176475173322772),(1377,1139538264443338925),(1378,1062977070912282820),(1379,8560320675683251806344),(1380,1396185707433091094),(1381,8892375579808369000584),(1382,115463853326514027334344751),(1383,74355948493304302486552710),(1384,9076834030389176770662),(1385,9076667381809868628118),(1386,1044936280432205960),(1387,1148524020670529670),(1388,3137917),(1389,38388006913682203868504096),(1390,9445872508951737442492),(1391,554653963902589310454398484576),(1392,842274297670394006),(1393,9408947465916891193494),(1394,70730204146705234585125013),(1395,14093884498192760496190),(1396,11437373172956055117849),(1397,138001259675772),(1398,609131486839735705318500524178),(1399,67706782702952795746746464),(1400,9445881521098324631742),(1401,139103254085660),(1402,1148522920890466438),(1403,9408708773487305965718),(1404,129757943210148),(1405,1062977070777532579),(1406,6899906528621112754323),(1407,1040453574143393942),(1408,129757943210210),(1409,8560149538896942063752),(1410,963859390900879492),(1411,25502392371),(1412,65893984296366659362726035),(1413,1076487866639835272),(1414,725165861937872960),(1415,9445881516150992011439),(1417,11585127269531094761514),(1418,76775866352537744006348947),(1419,1044962121572728982),(1420,842273746370896019),(1421,169882936098924),(1422,208915733127276),(1423,17614096554156082120668578286408024070),(1424,631423777755086811763161129138),(1425,1603340847884836900),(1426,10293580449398241935364),(1428,169328750534692),(1429,9408924976504311513222),(1430,9445818456959444320401),(1431,633902378359572664728616812678),(1432,9224241334949502181530),(1433,1085473624947933318),(1434,1153054011597390000),(1435,77078097884011944036024503),(1436,127556637630597),(1437,129758144536772),(1438,14094114949),(1439,125908175495301),(1440,1085496718383685828),(1441,57178296066084),(1442,132503030710406),(1443,3121463),(1444,3137845),(1446,11437553318590417379366),(1447,8560329678483788947592),(1448,3539048),(1449,1441221704109449264),(1450,37782916828106973113630756),(1451,572025880340840510),(1452,170427993702407),(1453,74357461333487229607395474),(1454,1148545463832297647),(1455,8892253984817319018653),(1456,13208620915095327490118),(1457,141304223744096),(1458,1107989974287311011),(1459,5071211538141933587907239252213922),(1460,1062976521022226596),(1462,1441187619047448601),(1463,968375087236694163),(1464,1085497268072390820),(1465,1031430430157873330),(1466,141304224292990),(1467,9076838520244976148658),(1468,846777897163571357),(1469,846777897163571353),(1470,9334921797192333541529),(1471,1612349146651205702),(1472,139648178307169),(1473,228702781161504),(1474,11437373172956055093273),(1475,138002401026172),(1476,169328482099236),(1477,1044962121572974745),(1478,37783433354957087979618340),(1479,9261121310098747441318),(1480,7121271974300132548756),(1481,882806694182420628),(1483,1085464828586475654),(1484,1387141124380139545),(1485,1144053409479745662),(1486,1396146124611698710),(1487,25503309949),(1488,842272647731773588),(1489,2398355982999265525792),(1490,26296534932601183614009369),(1491,842273747243393177),(1492,139652339056665),(1493,14430011540),(1494,869298094323564692),(1495,9445872482560639434925),(1496,837769594772398143),(1497,16624685518704097037041672),(1498,9408924972660920434886),(1499,1044936280432230553),(1500,8560329682882506653849),(1501,102264782725178),(1502,1720444885033271358),(1503,1044936280432230545),(1504,132503500538001),(1505,127006143783075),(1506,106115490029731),(1508,131403183644834),(1509,9224389968582155886770),(1510,1144045712361414830),(1512,20737663098),(1513,9408924968810079068294),(1514,1148550411634647238),(1515,11437981243026711232567),(1516,572025875844210708),(1517,123158255771744),(1518,109413689352324),(1519,1080989263283986477),(1520,1148522920622030982),(1521,828750302635262097),(1522,28187664509),(1523,9445881516150522306720),(1524,131957100593356),(1525,7932928714642595979400),(1526,869299743725060230),(1527,9445818460807466975408),(1528,1004372544281591870),(1529,633902378027517763355500355774),(1530,7121294495598011400220),(1531,869290396399935622),(1532,15570936006),(1533,101165808427158),(1534,3813556047655863219273580453986451),(1535,72846303851786315970445446),(1536,9076653869361651925167),(1537,1085497267937902629),(1538,1108007568553484435),(1539,9445602263833278415001),(1540,9445602263833748152454),(1541,77380661380310575825158317),(1542,9445881516150924902576),(1543,864780199165861952),(1544,77380661164111403284799648),(1546,986392784616775858),(1548,208923115102330),(1550,25502408829),(1551,1085495068914647213),(1552,27985420410),(1553,77077913394053208803385520),(1554,1044936280431984679),(1555,8892375604548789969060),(1556,7121163872514973270161),(1558,7121298999747462693024),(1559,1153054011731583152),(1560,9445881518900375281854),(1561,8670825501939333521581),(1562,101165808427156),(1563,25301082237),(1564,563017027187671060),(1565,923341289516540074),(1566,1153061708849963198),(1567,869298094389772316),(1568,7932955736791659724959),(1570,9224227824150619988131),(1571,127558718038149),(1572,6936768500367971164203),(1573,8781690615065086386346),(1574,1148548761762881719),(1575,752189108969980052),(1576,1744450644276205706123557501714436),(1577,1071984270166999255),(1578,77077913200372033326022816),(1579,93697912953314442981335090),(1581,37887541377321827859103476480848560132),(1582,56523776100114064710279313),(1583,117659959255191),(1584,1148547113166889158),(1585,1787985130246430754),(1586,140204578537530),(1587,1139548708125474840),(1588,532372554352735999789439778950),(1589,1053962173263740972),(1590,2251510887994791519974630409420804),(1591,846777897163399315),(1592,1108010317802823830),(1593,9297974263098257735804),(1594,846777897163530403),(1595,1819515279467397166),(1596,274854729019061305799199555590),(1597,2875675),(1599,1053962173263904832),(1600,1053962173263806516),(1601,1139541013557887076),(1602,1139541013557887020),(1603,9224480037823776596131),(1604,76775054668776904834203831),(1605,139103925878838),(1606,1008892082800304153),(1607,77378373754336014710841478),(1608,1153060608666992827),(1610,119688341966159519812812806),(1611,4685765761137155244052),(1612,169878909075504),(1613,11806488200064876650521),(1614,1720444882952659003),(1615,6936804533563640979589),(1616,9076843046387409870887),(1617,1860125193092489266),(1618,210015244730447),(1619,1720444884831445023),(1620,1744450650320982405170890815881220),(1621,14462679751585358856222),(1622,141304223744064),(1623,75566940325728392431321220),(1624,139104126533676),(1625,1139514621720625180),(1626,141304359002208),(1627,869298094457921684),(1628,1139514621720789020),(1629,1860086709849972795),(1630,815240603533221912),(1631,1441205211435089949),(1632,11585104751532957933594),(1633,869298094457921700),(1634,1139548708125704244),(1635,1139541008322428956),(1636,869298635421351964),(1637,13208945208903181590626),(1638,1139541012483932224),(1639,1441205211435089945),(1640,1135035763589218428),(1641,1441187619047464985),(1642,980472087565787576298069237766),(1643,1396149973305188374),(1644,564532698138107373520033136656),(1645,819754649997312054),(1646,8264956585624875040796),(1647,132506923622615),(1648,1157550457016320096),(1649,14093884496544365240375),(1650,1071984270166646947),(1651,1085498367583641763),(1652,386269332112014665571836854288),(1653,9445881518900375281886),(1654,77380144857966264442216645),(1655,127008022913171),(1656,9334881263696174563356),(1657,1148519072331612335),(1658,77380144655275690485457056),(1659,4686036004052832501796),(1660,77380661420849021597499567),(1661,7121294495048188510236),(1662,15235317908),(1663,1148553160010948806),(1664,127558718095508),(1665,842272647731773593),(1666,28253675621),(1667,1720513054888542270),(1668,9076622342513851834518),(1669,619035913626977496358974627987),(1670,9408965512754818982063),(1671,16846004372),(1672,15705317539),(1673,963870387829194903),(1674,1085495068646211720),(1675,819743653069250706),(1676,102816686710957),(1677,11437553318590417379350),(1678,9408695264887715373203),(1679,9445881521099733590183),(1680,1441221706257014815),(1681,1441205211435032607),(1682,8449437547607220191366),(1683,9445872508948784300090),(1684,1108012517295702182),(1685,15237762763203378167878),(1686,837769047567384634),(1687,9076761955202818662552),(1688,12986944728737795022877),(1689,9445881518899301408958),(1690,1062977070777409669),(1691,9076667381809868628134),(1692,8264983616569360810080),(1693,8523427186984063484040),(1694,9224480051571229081778),(1695,819742003801809045),(1696,74356870952116174965637269),(1697,869295345544568996),(1698,882806694182420633),(1699,4686036004053637849120),(1700,1044943427794681989),(1701,609136625549164748650830676101),(1702,1387224147104800804),(1703,891820489164595336),(1704,419240837358325359305714266051415610802180),(1705,119997251088368065554096134),(1706,435579043897361967706576557386363226685446),(1707,25502392411),(1708,16577495188),(1709,117660226895897),(1710,125906430853253),(1711,139103925960768),(1712,8412553061708635938874),(1713,767592948843667946359604264982),(1714,208915598762029),(1715,1153054011731607728),(1716,7646782886665987351421507783270406),(1717,9445881521099734106271),(1718,9445881521099398504607),(1719,1044936280432214161),(1720,9445881521098324631615),(1721,1044936280432214169),(1722,846776246755074196),(1723,9076883580983483097254),(1724,8892375584756573978788),(1725,91882088771732427979923472),(1726,982954919004746136508650536964),(1727,13134550210372348305444),(1728,107605761608481292780216356),(1729,77078097884011944036024486),(1731,13208337187768711389231),(1732,1148541614467727558),(1733,6789217065776431997076),(1734,10883930309550351187974),(1735,881511234799957225465979371524),(1736,9076829517443700564102),(1737,828749752879448200),(1738,9445818460806795624557),(1739,238048227270692),(1741,123157785034777),(1742,8892371075659052818568),(1743,824246703410585736),(1744,77378373745328265700499632),(1745,982944340424173133789904551940),(1746,5192928283521803781955003379482758),(1747,20771398466877200190775678618201882630),(1748,11252991316006586122306),(1749,9076838516946374115478),(1750,135254360342663),(1751,1144013822228578430),(1752,9371792767341615685758),(1754,828761849185075237),(1755,1062977070777794708),(1756,1107986675685277831),(1757,63474066329023183728713826),(1758,9224480046622017282231),(1759,950359038251647110),(1760,950360688592846982),(1761,633902378359595186578265948374),(1762,9076626847213796245663),(1763,27985420396),(1764,1108016365787996323),(1765,9408947487359112798391),(1767,1107988325019869359),(1768,9445881516151260635344),(1769,1044941228771410065),(1770,15839617253),(1772,1112518865903722660),(1773,64684320570944889342279825),(1774,20737663084),(1775,9445818460807466713233),(1776,9445872513899740758189),(1777,1044943976006819976),(1778,15369650324),(1779,619035913036677177452637946002),(1780,529893954117149007195187331208),(1782,828761849185075333),(1783,828761849185116293),(1784,1112518866104737967),(1785,1062977070777917636),(1788,9298244510966569345148),(1789,77380661380311127191584943),(1790,138001259855996),(1791,170428463505415),(1792,208915598712909),(1793,8412535022569436749887),(1794,9445872513900143796412),(1795,846777897163325573),(1796,6936818041063988297868),(1799,8892389116999154548900),(1800,819754649057902646),(1801,8670825501939333456026),(1802,16175161573),(1803,75566534564927061634728111),(1804,13540261456164526620678),(1805,9445818460807466852497),(1806,230905965682796),(1807,1391682112235282477),(1808,38388006913675606127575060),(1809,1058449279075770522),(1810,196266785415204),(1811,9408947495604309156015),(1812,9408947495604309090479),(1813,846779546632364180),(1814,229256563433492),(1815,1044961021390069924),(1816,1153060609606656188),(1817,14094147717),(1818,1053968771273293926),(1819,8634058123378244501636),(1820,27985420347),(1821,25301065787),(1822,574473397570256385799292502148),(1823,8389492840),(1824,68726725337189),(1825,1053965472738410592),(1826,132506520928420),(1827,1053962173935091798),(1828,8855491117553848434820),(1829,579421832591278318989027279000),(1830,1108014166294905047),(1831,9224480046622352752787),(1832,1144053409278165118),(1833,139654957187198),(1834,8634121187518869880996),(1835,15704490012),(1836,1108012517295579315),(1837,9408947465916823945366),(1838,139103926222944),(1839,9224480049372071608503),(1840,9408947492308190380210),(1841,74357498235982576751108272),(1843,9445872482560169451654),(1844,1148550411634393254),(1845,9445881518898898723006),(1847,117659824562228),(1848,5172633493308538213648956292317342),(1849,75566940555442764048277682),(1850,95668116070537),(1851,117660629868608),(1852,77078097627279823683657872),(1853,631414406587574302241830600838),(1854,9076843046385531412643),(1855,1153060608666984621),(1856,128658229993629),(1857,1053967671761666148),(1858,783714856385847430),(1859,64986551989819749617008774),(1860,1053962173263577112),(1861,7932928698149116207240),(1862,9445881518900173824215),(1863,869290396399902854),(1864,9408947493956786774206),(1865,5192928283521803664847668568522886),(1866,9445881516150924640401),(1867,1040435979809398934),(1868,609136625549371930726565593222),(1869,140204578537635),(1870,9298028311789867204636),(1871,1139539363216162840),(1872,4686035998006323953693),(1873,1157565307403640934),(1874,75566940339247988480319622),(1875,9335160516013486391474),(1876,628947897418140034792131305635),(1877,8892398119796603650144),(1878,119686534126683053747314694),(1879,1026922973514604573),(1880,76473450488750592482508852),(1881,56826413320329801267052684),(1882,55617007876359857164566661),(1883,6789108968389319229585),(1884,963869837133758550),(1885,864790645331607616),(1887,6899911046515062464662),(1888,1044943976275181701),(1889,1008905833407463520),(1890,6789226074625692434568),(1891,55616971023409604486824070),(1892,1765480330611736622),(1894,2398355982999265476628),(1895,8744738593318530015318),(1896,738671712145571973),(1897,9335160511064274591922),(1898,132506990715028),(1899,7932928714643803938964),(1900,9334894775594569318564),(1901,5071211538142782201186124253585570),(1902,132506520780998),(1903,132504439890056),(1906,9334903784443023360044),(1907,16107880545),(1908,125358687682657),(1909,15369552008),(1910,9335160513813053661347),(1911,15369552025),(1917,9335160516012076916899),(1920,968375087102369939),(1922,1112518865903722669),(1923,210015244378174),(1924,7084396502201631187008),(1925,169335864090677)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2463453,get4 s2463453 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2463453 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29746d784910f65 0x25aa248c38914de 0x236c4ba84fd105e 0x15a099c01b0266) (w 0x15e00e88410162 0x168c06e821b0f65 0x177c2298a4109ca 0x217c49f84d3167e)) (q (w 0x359412d8d54905f 0x181c6ee485f9a46 0x2a8c48649e193e2 0x1dfc3ef89d11623) (w 0x3ec08688410f66 0x6ac07485310272 0x2cf465f84191142 0x2bc3d947df89a6))) (q (q (w 0x1aa410a8c45164f 0x20ac10882090d46 0x27445c486c90d9a 0x25744a0885d1336) (w 0xf4c18689e1117e 0x1eca5a5c3d5121a 0x260c5e18aad021a 0x24345a587f91492)) (q (w 0x22fc2698b3d07aa 0x1a825a5c30d13c2 0x2dae5c486cd0b22 0x1e4c4cd89d10ff6) (w 0x22fc5a587df0f22 0x25d449f806113c2 0x1f7e417897d061a 0x266c4e887f716d5)))) (q (q (q (w 0x22825a5c77f138e 0x212c20c88410a7a 0x1fec52489828a7b 0x14f407d8793155a) (w 0x2aca29ec4d31082 0x2e24366882b1aae 0x1fe43bd89d11c5a 0x212e18689e11006)) (q (w 0x2ab408684550f65 0x17244c18bc31716 0x228442586a11492 0x14f41ea890d0766) (w 0x27845a588bf00c2 0x24fc269882f12fa 0xc344ae894110ba 0x23d409989890fbe))) (q (q (w 0x11e00d8923008e 0x11c46d898d127d 0x355200dc01b0266 0x39c6c54047963e) (w 0x11e69180468267 0x168229ec6111d11 0xa0415947df8af2 0x359412d482f8c32)) (q (w 0x54c497839c84b7 0x1a7c58a484b8d82 0x86411487f4927f 0xf1c5378cbc931b) (w 0xc741bd8ab49567 0xc741bd834e962b 0x2d2e19187b0963f 0x2dae6e28b4504c5))))) (q (q (q (q (w 0x2e5611482190029 0x12b461782d713b1 0x2b6436249d99876 0x2f3e31a8abe978f) (w 0x304e26d811909e9 0xe7a60bc61f0ce9 0xc7c76c439f807a 0x30ae1bd88f29837)) (q (w 0x1b8257dc22115f5 0x271c50781fd1942 0x6ee0dd8738985f 0x1ec261dcc8d0831) (w 0x310e11182190452 0x316643483ad10c5 0x1f025bbc69d16ed 0x1f4c5914c7d8452))) (q (q (w 0x16b23e9caa90c0e 0x4ca649c43d0882 0x226445b81338446 0x2d8622e8b609943) (w 0x106a523c5e1148d 0x1a042fe441b85ca 0x106e0db841a997b 0x2c8a6c2c2190ff9)) (q (w 0x37bc6574d8b8bfe 0x39d26ccc6870afe 0x36ce09d8141021e 0x35226e6ca4712fd) (w 0x118c52342cd859a 0x375e11f82649a93 0x17845a28d6f0121 0x4540a680c89adf)))) (q (q (q (w 0x35bc1218264822b 0x15a0a6c5e1168a 0x1afc0084deb8306 0x11042c94d0b9a16) (w 0x7b411e443b8876 0x33526fbc38f1beb 0x61c0e04cd5835e 0x7061178ba0830f)) (q (w 0x160a0d7c1af0375 0x188c73f41bb8bda 0x2996532881c845f 0x4ca62ccc5910c9) (w 0x1a741b741338712 0x383617480909c17 0x10644dc8deb1711 0x271c4db877b1a36))) (q (q (w 0x2426f5c7f71006 0xcda732c0450236 0xec47724e6d8626 0x3b2e02d82629d7b) (w 0x262a76cc5771585 0x2ee61c185c91772 0x1d6266dc31d19b5 0x188c6fc47598c36)) (q (w 0xa2e1c3828a9bf3 0x2f1212ac3b704a9 0x16144df4bc58776 0x39f634e8e7c937f) (w 0x2b8a27cc69509f1 0x1a6472d4ae38d32 0x3a3634b8e8c9cb7 0x3972748c6971d21)))))) (q (q (q (q (q (w 0x1a7c6094e5d8a4e 0x30a60ec8c289827 0x39626e5c6991b95 0xe246f74e598d0a) (w 0x342e1d98d0a9bdf 0x17210ec3ad0439 0x17c76f405d86fa 0x2bf60708afc9dbf)) (q (w 0x452417c3b5105d 0x1a7c56841158652 0x398e3428e6295a3 0x3b1a73cc3831cf1) (w 0xc75a4ec7801a 0x28161ec8a049d6b 0x3282770c3891e11 0x36e40124ca18712))) (q (q (w 0x3a662e98e98804b 0x36926a5c0031a95 0x1a7472f4da58d32 0x3aa634e8ea89cbf) (w 0x1e025fec3b317f9 0x1234379478187ca 0xdd61bf83748de7 0x36625b5cdb916d5)) (q (w 0xc9c1c94d998d02 0x2e2e2ec8b8a8727 0x9273cc6991cf1 0x1a7474c4025864a) (w 0x352e34e8d4a9d33 0x36621bac69d06e9 0x86c1c94d998712 0x9fe18e827e8727)))) (q (q (q (w 0x61a12dc2e304b5 0x61e20c84170132 0x5a22e9c5d31db1 0x37dc0fe4ed98286) (w 0xd726fbc3150d5e 0x329e0c18ca70cf2 0xd52771ca6f0f81 0x4c6574ee59886)) (q (w 0x7fc2c14caf8012 0x1a746d54ef18bf2 0xdec5bb4dab86f6 0x23e43578cba9de7) (w 0x62405c839e9977 0x1a7412383768173 0xe7e0308a468313 0x37dc2a287630fd5))) (q (q (w 0x2c4c37082c90bd2 0x271c3c28a0f03fa 0xfc2d84763862a 0x8a46c240418082) (w 0x3dc07187f49b0b 0x3bd62ba8dba9bef 0x3bde29885211a15 0x3be607080f30fe9)) (q (w 0x35fe19a844b1afd 0x13a77ec8090d91 0x3b400a404f81da 0x252c5bb8d489dff) (w 0x110a6a4c38300c2 0x2d1456a4f03806e 0x22c46804f098bc2 0x114c2ef88b19532))))) (q (q (q (q (w 0x383e2bc8e0e9e1b 0xd52534c60714d1 0x14a444e4f0f81ea 0x3dc07180149e23) (w 0x2b6656c8aa89e27 0x2de278ac3df1d41 0x1ff25bcc31f075e 0x106278bca1101ee)) (q (w 0x2b060d980d11582 0x3c6607080f31009 0x20ac6ab83130429 0x266c4e88337163a) (w 0x3c6e1048211041a 0x205438f877b1aa5 0x3b3278ecaa905ca 0x250a766c1b301a2))) (q (q (w 0x34464b4f1f81a2 0x38c4024f218366 0x18742cf4f2381ee 0x3c9e1d787409e4b) (w 0x1dec20e8d5319a9 0x83440a8f1d136e 0x3ca61f083e31552 0x334a534c20d14d1)) (q (w 0x20541718f1d136e 0x213e554820d109e 0x1eb278ec6bf126d 0x3c9a795c60b0c06) (w 0x18742d34f27863e 0x3cbe101833c9e5b 0x3cc6769832d0889 0x3cc2799c6b31cb9)))) (q (q (q (w 0xf844cb4f319dda 0xeb44414f3587c6 0xecc4514f37875e 0x26e279bcf37110a) (w 0xecc4554f398196 0x342c3f94f3b911a 0x1f2279ec8a50e32 0x342e45c87191a16)) (q (w 0x3a92427cf29109d 0x340434086870af6 0x114c2ef822b0b46 0x3cfe34f8ed29e53) (w 0x3fa7a0c67b0b31 0xd6c1ae8239046e 0x3d160308ab89e87 0x6dc0d68acd132d))) (q (q (w 0x3c1c6ff84170832 0x271c50787931bff 0x3c1e4dc87711356 0x3d1e46a8461119d) (w 0x3d161c485e11e89 0x3cb27a4c5911639 0x2f3c3704f2d88a2 0x1a9440a881f163a)) (q (w 0x3d3638c87c89e97 0x2c4a7a7c37b0299 0x2562139c31b04e6 0x36a218dcca50d4a) (w 0x20f64cb82e7107a 0x7da652c60b0d99 0x21145134da98bee 0x2c845164a279252))))))) (q (q (q (q (q (q (w 0xd4a590c699189a 0x14545164c4d8446 0x1bb42a78b2a945b 0x3922595c6fd0dde) (w 0x1ae435d80091d36 0x289e4a28a269c93 0x32ba7a8ce2d0f21 0x193a7a9c4990022)) (q (w 0x1a4a2fbc5f705ae 0x314c4c04f558b06 0x23aa7abc5c90b96 0x262a7acc90307aa) (w 0x36bc1a64f5b88c2 0xc7458f837b01be 0x1bf44784f5d878e 0x1be637c89729ebf))) (q (q (w 0x1b427b0c37b06dd 0x310c1a646d18446 0x1b4618e86d09ec7 0xdba4eac9d50d8d) (w 0x1bf45f34f658806 0x154e2a986ee97cf 0x189c641861112f1 0x390c30889709907)) (q (w 0xc3418788dc9ecf 0x1a645f08b2a9ed3 0x3db62658b349ed7 0x13d27b7cf510831) (w 0x22ea7b8c4d90aa2 0x32163168c850c22 0x2bea109c3190425 0x2c54441426184c2)))) (q (q (q (w 0x90c2048376962b 0x37c3d94f738d32 0x8446be40df81e2 0x10644e4884081e3) (w 0x2e241058d509393 0xa866fa82a09aa3 0x1cfc4e8878f13c5 0x1cfe355877f138e)) (q (w 0x278e5c482051aa1 0x390a6a8c20d1711 0x9926bec5310a42 0x12845f74f758436) (w 0x2a8c4ee89da9eef 0x3dee1298b6e9ef3 0x3c92734c2471cd1 0x274c65f4f2588b2))) (q (q (w 0x9924e9c3d51546 0x26e2051c0a31c1a 0x114c6134e0d81a2 0x3a927bec5e1044e) (w 0x1af418f8ba11786 0x1647684f7f8446 0x3e062a185629da3 0x1c527c1c3d51391)) (q (w 0x112471e47158652 0x1f7a623c227188e 0x3a0427247df8c2e 0x3a060368ed09c7b) (w 0x26542494ed1844a 0x310a7c2c68f0652 0x147c3164f879422 0x1af46b8462d9cfe))))) (q (q (q (q (w 0x1a5c6758e4c9ae3 0x16d43274f898a96 0x1bac34984050be6 0x1a5c35e831f15e2) (w 0xb7404845b58a96 0x2bc437589b30346 0x33fc2da8e4d0d72 0x134c4f286971b5a)) (q (w 0x35c44e445b58a96 0x3ec478890911ae 0x16d42a584d313ca 0x6cc78849b38826) (w 0x23c47c188d69ae3 0x279407d8d711366 0x104c2da854b09a6 0x30344b245b59f12))) (q (q (w 0x258c20e85cb05c2 0xc7c44a8f290366 0x211c48084c70a52 0x26dc3fd86a109fe) (w 0x22524d9c815101e 0x34cc22c4e4d89fe 0x17747078dd90b4e 0x182c6ab8cd90456)) (q (w 0x359436685ff0c0e 0x1a542e5896499b3 0x3ca43508b2b12c6 0x1e4c27f87fb108e) (w 0x1af404982e5083a 0xf7466c4b2b863e 0x2ac44b24cd987b6 0x211c79489630b96)))) (q (q (q (w 0x1e4c3fd86a109fe 0xc7c5958cd90832 0x26ce4d98d5b0d7a 0x2d1459784631dbd) (w 0x1af4203840515ea 0x2ac627f88471202 0x26cc595c4ff11d1 0xb8c20b49b39562)) (q (w 0x14a47264ab187b6 0x26ce4d98cd98366 0x1064610cc210f21 0x34ce59586ab07aa) (w 0xf5439f812906b9 0x34cc595873f862a 0x13fc45949b39366 0x259a4d9c9b31a67))) (q (q (w 0x16d44d98d5b89fe 0xb846ca86cc9367 0x26ac3c9880f083a 0x14a444a80d11372) (w 0x13fc46784c70bc2 0x26cc6ad8b2b19b2 0x13fc4b445b58b6a 0x26cc7c489849367)) (q (w 0x28b41d145b58b6a 0x25ba595c00f03fe 0x3c9c5954cd98a02 0x190c31f89c50b06) (w 0x1bb437786931e52 0xf4c7ac86bd063e 0x160e26986971b5a 0x25b4595c6070d99)))))) (q (q (q (q (q (w 0x1a5c6d6831f1e52 0x2a8c4814d9589a6 0x36563c889d11b2a 0x3b0c2658af51a39) (w 0xebc793852117de 0x30ec170873f1b36 0x160c6ca84170832 0x14046d688b50bc2)) (q (w 0x160e26986970b6a 0x160c6cdc50112e1 0x113c23b45838b6a 0x244721805f098a) (w 0x18fc32385510aaa 0x3d6435e86ed0dde 0x134c34b8dad07a6 0x49c41144c58bc2))) (q (q (w 0x250a411c9c90832 0x208e41181290256 0x366c28088d1098a 0x334a262c5b50b06) (w 0x4944d6458387ba 0x2abc2da84c519a7 0x25ca262c5b5024a 0x13162da84c50a02)) (q (w 0x24e44aa89e311ad 0x7fc5e445b590aa 0xc7c37a86930746 0xf4c1ea89090d7a) (w 0x3ca47ad41ff8832 0x1a844fb8909063e 0x1e3c3c989c70ff6 0x1a5c6d68cff03fe)))) (q (q (q (w 0x134c2a589e501f6 0x2f427241ff9ae2 0x99410d8453002a 0x8d42e4898b0052) (w 0x271c3fc835f0d42 0xc343b8899b08c2 0xb8417288d70b6a 0xf741ed80fb09a6)) (q (w 0x16d60658d008053 0x26e44bc89f78406 0x172446b8d511712 0x1e4c4cd87fb0d42) (w 0xa46b8841d0f22 0x7fc1c6869719fe 0x134c2a589e51416 0x235a014c413024a))) (q (q (w 0x282c0ff80291046 0x49437e854b13ca 0x386431c402989a6 0x2fe47a941ff896e) (w 0x190c3df8c611d22 0x4b23dfc69709ce 0x32c01d80ff0e5e 0x36ec10782071006)) (q (w 0x33642e5828d0d42 0x15cc4b686070f7e 0x1cac3498f290e66 0x3d6417286bd063e) (w 0x36b420c841d07a6 0x252449684d30d2e 0x160c55885e11092 0x17e41d0403b9b2a))))) (q (q (q (q (w 0x1a4c7618f5302a2 0x319479383af0a42 0x38cc29889030952 0x140401d8c8d0e7e) (w 0xee01484d30d2e 0x20144ca89e112d9 0x3fe349832d0656 0x139402580cb13fd)) (q (w 0x8d41ac845304d6 0xc342e585b319c2 0xd644f085cc86b3 0x10746b282e103fe) (w 0x1f5c3c9880f08be 0x1dc44d587dd0f4a 0x1b744f1872b0e46 0x21244a4892d09ce))) (q (q (w 0x3fc2b983dd07b6 0x1a5c269830d0d7a 0x26e44fb8ce083ff 0x7fa1accd511712) (w 0x26ac3c9841d05ca 0xd644cd87f90d42 0x14847a941ff8dba 0x16ce29884d31e3a)) (q (w 0x181c10685cb0541 0xd7c3b085b312da 0x3234094841519aa 0x1a8407f868f03fe) (w 0x266c4e387690ff2 0x1af41ac87710eee 0xc3441183db1eb2 0x252442488d10bc2)))) (q (q (q (w 0x1c4c01d838d0a02 0x1b7420981250052 0xa62698697098a 0x22d201dc6fd1175) (w 0x1314014803b0a02 0x334c37e8d5a8053 0x2aba014c029098a 0x13140148f5f024a)) (q (w 0xee28086f88053 0x2f8207fcc2b06a1 0x3bcc12381299782 0x3a3c00d41ff8646) (w 0x64442042a183b6 0x3dac3458cf286b3 0xc0c62a81df13d6 0xaf414b89968b9b))) (q (q (w 0x26dc1c78181082e 0x26943fb88030f0a 0x3d5214bc6ab0d42 0x144e2ab8513092e) (w 0x1ae434985f30de9 0xc7451f801106c6 0x1ae469e43638d32 0x21c08a84428bf3)) (q (w 0x47e0cb811e8df3 0x321a395c0f5163d 0x17cc37547339d36 0x2eec48147138e26) (w 0xd5c10180fe8e7f 0x25ec4c08a67063a 0x3b7c38940ff8896 0x24434984630a26)))))))) (q (q (q (q (q (q (q (w 0x28fc67986b90232 0x36e437c84430022 0xc741a38733006e 0x14a42998699011e) (w 0x1cac0b985310a42 0x155a289c0f509ca 0x45451f83630232 0x1484294831d01ea)) (q (w 0x5ce39581730a62 0x1b2436686ab1ac1 0x1be6280887a86c7 0x139407f89a306c5) (w 0x3d439583af0786 0x110c42140ff8a66 0x3d4c00484990026 0x14c407f85f90022))) (q (q (w 0x3d418e86990a42 0x11145da8e4881ff 0x3d4c00480130d0e 0xd8e2e485f90022) (w 0x2474185cb0f91 0x1eda24cc6b91d36 0x37b2389c7c90b96 0x3d4395c31d06f6)) (q (w 0x1c4c5178f528e67 0xd4224cc3630932 0x1ccc24c81730a26 0x148429880ff06c6) (w 0x3fe07a831d0d32 0x3d407f8e611c79 0x370207fc699063a 0xc7407f80f51b72)))) (q (q (q (w 0x111a07fc37b0d32 0x1d3a0b9c2310442 0x37a409e4363848a 0xae01582cc8933) (w 0xb361788d1f04c5 0xee014803b0989 0x330a262c93f1359 0x2fc42b845139f0e)) (q (w 0x175c59b4713899a 0x177460b47338d32 0x1da611f8ec68e9f 0xe723dfc0e31741) (w 0x3aea154c3a30552 0x125c31847dd81c6 0x1afc6f3493f8916 0x26764ce86a09347))) (q (q (w 0x245a4f1caad122d 0x1bf47c489f789fe 0x2cdc60e8922966f 0x140448c85271242) (w 0xcf44d5880f123e 0x86c3f880dd10d6 0x231401980cb0406 0x1a546c14bb58fba)) (q (w 0x24745f8c5d71777 0x2aa44904c179492 0x305c491801b0a4e 0x26ac4cd880f0ff2) (w 0x85c0fa88a9067a 0x80c06e87f103de 0x246c48f80330196 0x7be3ee88c5176a))))) (q (q (q (q (w 0x305e4548e211241 0x149c62ac5011231 0x246c0658203182e 0x21ac3ee88c5176a) (w 0x278c54e4c1783de 0x2c74350858f09fe 0x140448c85271242 0x30c4dd880f0ff2)) (q (w 0x1ddc4d5899b017a 0x305c10b833d0fe2 0x246c01980cb0406 0x21ac3ee88c5176a) (w 0x2cdc62a40c383de 0x248c0f7886b123e 0xb1437040c38186 0x21aa0f7c3e7071e))) (q (q (w 0x4a41b742c58a02 0x91c2e241298d32 0x13f443d88750c86 0xe0c43b83831492) (w 0xa045cf82b887cf 0x14c403685210012 0x21841d987190fea 0x1fe44e880af019e)) (q (w 0xae410a86cc8573 0x84410486c90d52 0x21c419a83370406 0x21a44d388631056) (w 0x2744401877b1546 0x2c1c410886d0ff2 0xcd215cc7f913a2 0x203c3bd87d11e82)))) (q (q (q (w 0x163e3038aa9102a 0x273a262c5270989 0x10723eec31d06f6 0xc3c4f849cf8372) (w 0x2a76793886093c7 0x324259bc51f1d3d 0x6343714bb58756 0x3d920c6c3e90722)) (q (w 0xc9470543e98d32 0x315670a887c982f 0x219c1ef8d511bfd 0x21e443e8d770d3a) (w 0x283c4db877b18aa 0x1b244048815138e 0x149443f8e890d4a 0x31562e4851b0a4e))) (q (q (w 0x21d2632c3df1e0d 0x14242ac4c8789fa 0x2ab450081a51923 0x26b434d84d308c2) (w 0x37aa669c6dd1987 0xf7c438886d1042 0x20247a4833499b3 0x13ac5de4cff8ee2)) (q (w 0xf7c4e38a0f06ba 0x34f62938cd29a3f 0xd8418b8c631d59 0x10642758d1f1562) (w 0x283c4db88751bfe 0x202440a8cdf138e 0x14943648e8910c2 0x21c4410851b0a52)))))) (q (q (q (q (q (w 0x1a941ef8cd30b52 0x1a941ef8b5710fa 0xd862948860862f 0x219c69e831710fd) (w 0x2640d68c78862f 0x26dc20b84190586 0x1b2474488150bc6 0x21c4410851b0a4a)) (q (w 0x2d5e66985a90d4a 0x1a945ab881b0dc1 0x2d5c1e98ef296af 0x334c1b08317063a) (w 0x1a841238c5486c3 0x1b24430880f0ff6 0x1a941b088650a52 0x149c18b8cd310fe))) (q (q (w 0x1afc349431799a6 0x2d5e265867286c3 0x222a62ac9dd13e1 0x2fc1ce4c63875e) (w 0x31e62618476817f 0x347e1ce82a50745 0x2a4a56ec5db15b9 0x338a549c203041a)) (q (w 0x19ec5c64ce38d5e 0x164a4decb55137a 0x13fc4b147cf8f9e 0x1724101899c96ab) (w 0x26762298b010b4a 0x22e23e7c7cf0d41 0x2a325c6c8b714ce 0x40478f4d3d846a)))) (q (q (q (w 0x265410d84449ac3 0x35c678685df1dde 0x33e26c1ca2d0731 0x113c71b4cf98d72) (w 0x2f468b4d9588aa 0x79c6364d17825e 0x7f458986e10162 0x7bc00e83e51592)) (q (w 0x7a4059876698db 0x2c4c1c886e10bd2 0x21ea3b3c1ef003a 0x63c0824317862e) (w 0x10e26cdc35f06b6 0x51c1384dad83b2 0x1abc1c88b13028a 0x10c40ec8a8a828b))) (q (q (w 0x43427b42718872 0x398c5bb4db989b6 0x8b402845d78bae 0xc3c35787ee80a3) (w 0x115e2ef84569bd3 0x13c43be85510035 0xc8451744d989b2 0x13942338db90886)) (q (w 0x1df62698b3d01de 0x8543fc80cf1c59 0x164410882090d42 0x181c36486a71aae) (w 0x15dc5b44a2f8d9a 0x1842ec826896d3 0x3360668e6c9bd7 0x3d0a6f6c6950bf1))))) (q (q (q (q (w 0x29cc2c980210426 0x1a843fb87f9138e 0x84e2e58575051a 0x3dba6a9c0f11aa5) (w 0x392a6ffc1b301a2 0x3c742928e0b8a36 0x259434f84d308a6 0x23bc192812509fe)) (q (w 0x3c844838dff07be 0x37fe19885291136 0x260270ac52712dd 0x6c3528e198a4e) (w 0x1afc71a4e219306 0x38744c14e378d82 0x38d419a86bb1356 0x2a642ff85ef0406))) (q (q (w 0xc3c2ee86871602 0x12ac2cf4e1d92fe 0x25fc2ee8f249c7b 0x1a1c70e848b091a) (w 0x1a1c792897e8917 0x38742ee897e9c3b 0x241c36086bf1c6e 0x1a8c5e8448b8916)) (q (w 0x25bc00d86f89c3b 0x4b404a80b89c97 0xb041ef816b02ce 0x139420e84190196) (w 0x21ec27384d30366 0x11b4025806108c6 0x345626389511a2a 0x304c34985810885)))) (q (q (q (w 0x38dc2b383250d3e 0x241c22a8bef11de 0x326c68a82e107be 0x1cbc3ab841d0832) (w 0x226c40a81b3136e 0x146c29486c91c6a 0x1a9426988530a4a 0x25922b3c5e1098e)) (q (w 0x3445ec4d1589fe 0x149c44d89811cc3 0x14a444d4e638a52 0x9de3b282769cdb) (w 0xcda3b2c4d7081d 0x1dec0c08b8900ae 0x200c4e38785136e 0x37d274dc3150fee))) (q (q (w 0x60415f80991b1a 0x253c20c835b071e 0xc544db87830f16 0x20543644d8d87aa) (w 0x3a7e3558d8d1beb 0x36363558d8d1005 0x3aee4a888511d3d 0x131c236851b1b29)) (q (w 0x120c22684e708c6 0x1f0c3f585450bc6 0x2ef437082c30e46 0x25fc60e8809141e) (w 0x17244a8885310a2 0x6b40db86a512de 0x104c00d855d082a 0xc946a441b78dba))))))) (q (q (q (q (q (q (w 0x3a4432a86ee8f87 0x184c3128e350aa2 0x369c50c4d498d2e 0x114c0dc8977132e) (w 0x24c17f84771136 0x24473a83dd07b6 0x3dc4089811111de 0x254449a885310a2)) (q (w 0x191c28282930d2e 0x26044bf83d31d22 0x1bbc32d865f0dee 0xf4c4bf85511d22) (w 0x3d3232dc6bd0d2e 0x3b2c73c40d981b2 0x197e1c18327047e 0x369e6f782190f91))) (q (q (w 0x372c0628ef11265 0x284426b83cd15c6 0x88c10c82290f92 0x24ce1bd80ff0456) (w 0x1f2411f8b6b12fd 0x37bc1be86991b4e 0x17418e8e7900b6 0x260c37c8e7900b6)) (q (w 0x1b74725405d863a 0x1762ae805d06fb 0x13fc4b2856712fd 0x24744c1805d12de) (w 0x159e02e896f1c32 0x159c6e5c5c710f5 0x13fc27a89648acf 0x17602e8e149bdf)))) (q (q (q (w 0x371402f87690799 0x34bc11f8e7b07d2 0x3dc07780e30f92 0x33cc499834d06a2) (w 0x214c07f805d06f6 0x1762b38699063a 0xde418e80ef1dad 0x11a4056456780ba)) (q (w 0x2fb420f842108ca 0x11a634f83711426 0x11a408c82191e05 0xedc01b84a500ea) (w 0x214c65b835109ca 0x1740478379063a 0x8fc2fd403789a6 0x25bc68885810d26))) (q (q (w 0x1a7c18e834b0a02 0x1f24269856710f6 0x1d601b80f701c6 0x1f2402e837914dd) (w 0x1d401b80f701c6 0x259427f8dca806f 0xfdc53a4037806e 0x25fa02ec4390866)) (q (w 0x1c244bf40758606 0x3dc1aa408f92de 0x29bc3e4822908d3 0x1a5c37645679422) (w 0x24ce17784308bf7 0x1a9448383f31305 0x2f4c5f34dcb8d56 0x1d8c4048aa897a7))))) (q (q (q (q (w 0x260a5f3c6ab07ca 0x214c68a8be717a6 0xeec4c083b71172 0x23bc2b383a5120e) (w 0x198421b4bd3806e 0x1c242b884cd15ae 0x13941a28f288cc3 0x13fc4b284d308a6)) (q (w 0x214c4b78bd312ee 0x19d21a2c5010ace 0x1bbc2338465083e 0x260c37f86971402) (w 0x25dc286850917ce 0x114c2528d950c62 0x3bc26984e5144a 0x23bc42984fd12ca))) (q (q (w 0x22e41d28907006e 0x15741a2887b076e 0x159c1dd89810772 0x119e2638edc883f) (w 0xdc4778be712ee 0xeec4c083a5120e 0x25bc2b383b71172 0x2f4e2738463083e)) (q (w 0x10dc56b84cd0059 0x774330854f1666 0x21ec20f896f0e12 0x159c1dc83b7068a) (w 0x2f4e5e9898310a6 0x1ea2330c54b0cc1 0x2ef437082750292 0x2c4c0c681ef0722)))) (q (q (q (w 0x6363558785141e 0x19844c183e51dfa 0x25bc0ee8bd312ca 0x214c1a2887b083e) (w 0xedc45c83b91136 0x1aac01b88ef062a 0xe9448383bb1302 0x2bc21a2c97f0ace)) (q (w 0x1a946e589830e02 0x146c71a441f8d46 0x19862928e368acf 0xd123d4c6af1451) (w 0x11945094345870a 0xd744bf80fb1016 0x36543c7877d138e 0x147c44d84e5197e))) (q (q (w 0x3bc34b853309a6 0x13f443d86b112ca 0x214c2ae85011c96 0x3aec4c083d5062a) (w 0x247401b88ef120e 0x3aec70c477d868a 0xd1448e803711de 0x1df6483877d12de)) (q (w 0x28ca514c5db1601 0x3c044b24af1821a 0x3bc1a88da709fa 0x1df418f850110f6) (w 0x369e1c486f897a7 0x2f4e37c838917a5 0xa4c56d80291305 0xd1448e803711de)))))) (q (q (q (q (q (w 0x2aec68840378d86 0x25fc17c8bd312de 0x1efc5d080f70f92 0x6cc01b88b90446) (w 0x1df418f8f2912ee 0xeb41a2891d10a6 0x25dc0d980371172 0x214c3be831f1e52)) (q (w 0x118a01bc345123a 0xe24030840f1d16 0xdc43d839f01de 0x2f4c4b7877d063e) (w 0x14a44b7403792fe 0xdc44d8bd3068b 0x149c6d3896e806f 0x1df401b89810cc6))) (q (q (w 0x379c14387c895b7 0x38d456d80f701c6 0xc7c28f852f0a66 0xdc4c086b70762) (w 0x184c71a40378efa 0x3acc5cb82bb0c4a 0xecc07488530a42 0x342c57a884a8efb)) (q (w 0x214c036806b00de 0x2592037c8b90766 0x1df427e822501b2 0x2782037c8b900de) (w 0x167476a40d9861a 0x259426980d912ee 0x167601b88d509fa 0x25da3bec5dd1a01)))) (q (q (q (w 0x1bc2ce877d01b2 0x241c01b88d501d2 0x14d2037c6f91d76 0xad401884770986) (w 0x1840498267100e 0x254442889970bc2 0x140443d82e10aba 0x3b643a5459d9172)) (q (w 0x1de43e4872d065a 0xcd41128217012a 0x196c2ce8203132e 0xc341ab88b91a92) (w 0x140443d89070d7a 0x13f44b283db07a6 0x260475d889b0372 0x21444a8803711aa))) (q (q (w 0x3c343bd8f0a8b3b 0x27843b68977102a 0x32fc43d859d05ca 0x1bc44d89cf0a02) (w 0x24d442988511302 0x2354691830d12a2 0x365463c406f806e 0x1bbc31f85511c6a)) (q (w 0x1a5c2fd85e100c2 0x140427e887b12ca 0x1ac465f83d310a6 0x226a2cec06f0dee) (w 0x260c037859d0a66 0x104c2ae837c80df 0xf740588c5086fb 0x99c11a835b06be))))) (q (q (q (q (w 0x82445c82f900c2 0x340443d89771aa2 0x7410185010b92 0x2e2427e86a10196) (w 0x271c4cd87fb1372 0x1bc3c787910f26 0x24d4428830d06fa 0x21ea037c03711aa)) (q (w 0x13f4280896515a2 0x1be2037c06f11de 0xdf6037891d0716 0x18ec0858e8f027d) (w 0x293a2cec06110a6 0x23bc2fdc35f01f6 0xcd43b889c70b3a 0x9b4101803711aa))) (q (q (w 0x8d46ae8ad50f92 0x140443d806104d6 0x1bc48e830306fa 0x3a3c21b459d8bb6) (w 0x23bc483863b07da 0x1842ce830d061e 0x214c1be850110f6 0xc0c2ed803711aa)) (q (w 0x35321bec06f123a 0x1dec22984d30406 0x13f440a8f0d12ca 0x1a9428086c910f6) (w 0x1c1437f89811306 0x1bc48e885306fa 0x22c21bec03711aa 0x2f942cf459d88a6)))) (q (q (q (w 0x3b419e8a411356 0xdf44bb465b8196 0x1cb61018a7c86fb 0x1d2e0e8838b1869) (w 0x36823e4c23f1ee9 0xbc11948078756 0x367c04842ab8556 0x3a3c21782ab1256)) (q (w 0x17841368ad50c76 0xdf42c2803700c2 0x1bc48e837f0606 0xd9c09f42ab90a6) (w 0xfd4150805b1782 0x214c15583f917da 0x1be4037891d06fe 0x19cc3288f6c8557))) (q (q (w 0xd9e26580830bc2 0x19463fb8cff0d41 0x2a4a37cc3e50ec5 0x29f403085e10716) (w 0xc341be850110f6 0x1bfc4c187051302 0xdc46a806f123a 0x35ca3b1c2ab11de)) (q (w 0xcd435082030b92 0x2054407877b0ff6 0x9c2425c03711aa 0x212c5518907074e) (w 0x21ec4f0838b1172 0xc0c1be88530a02 0x1d8c186806f123a 0xaac477803711aa))))))))) (q (q (q (q (q (q (q (q (w 0x80c2e482649097 0x1dc43fb83350d42 0xb644c186af0df2 0x241c0ec8e8f15ae) (w 0x214c13884310872 0xe2c01b88d5061a 0x18459e8a709163 0x13f42e4896509a6)) (q (w 0x278c4cd87f90d42 0xeac1df89071172 0x140443d838b1162 0x2474181837d0b0a) (w 0xdc46a876300de 0x212c4c082ab11de 0x1a5c56b8e9280df 0xdf628f8c848557))) (q (q (w 0x2a2a3b1c38b04e1 0xbee21c843305f6 0x9b2425c0f10f55 0x25fa458c0610716) (w 0xefc6f0406f80de 0xfb4192839a95b7 0x2f96271814097a7 0x31b23b3c6af0ecd)) (q (w 0x2a047474c518d5e 0x2fae030811317d6 0x3452047c06f011d 0x214c4f58dcf0d3e) (w 0x23bc43d806f12de 0x23541878907061a 0x1d421b49eb806e 0x23bc48383ed13d6)))) (q (q (q (w 0xdc46a830d061e 0x15346f74075811e 0x1a7c037896f0236 0x23e43d84ff12ca) (w 0x1b224f5c06f1c29 0x25944f58981083e 0xcdc4d584ff101e 0x21ec037896f00ea)) (q (w 0x39b203ac03711aa 0x25bc03a841f81a2 0xdc46a887b00de 0x31e67c48d1480eb) (w 0x37fc67fc9830dfa 0x21ec037896f1a17 0xcf2688c03711aa 0x21ec037896f083e))) (q (q (w 0x41a20fc03711aa 0x26e420c812d031e 0x39b406680d10366 0x1d1417c826d0096) (w 0x82410687171172 0x13fc20f82030422 0x26dc3bd872f019a 0x1b1c4d288150b92)) (q (w 0x25bc43d893510a2 0x260401b88d500de 0x41e03a891d13d6 0x1fe21a2c06f0689) (w 0xcf42c886a11c5a 0x226c5e8841f81a2 0x235443d8107068a 0x25fc4f58981006e))))) (q (q (q (q (w 0x41c3528cfe820f 0x2604037896f10f6 0x25da083c97f13d6 0x21ec4bf81071a16) (w 0x27ac4c08075123a 0xdc46a806f12de 0x41e1bf88ee80eb 0x25bc3848c7910f5)) (q (w 0x398c0834c7980de 0x1bc4b7803711aa 0x31e44c1807510f6 0x344448e410792fe) (w 0x203263cc97f020e 0x23c5a284c70bc2 0x25fc03a838d10a6 0x2594269806f12de))) (q (q (w 0xdc43d810709fe 0xe8c08c8a76901b 0x90c1ff827906ee 0xdde192869f0122) (w 0x3c478d8c951705 0x6cc06880cd067a 0x3d2c79a841c9707 0x2e0c4d5877b0f26)) (q (w 0x178433083770126 0x23c45c8b45098e 0x260c64b884f120e 0x2594269880d0dfa) (w 0x6cc63c897709fe 0x25fc1a2889b01a2 0x254449a885310a2 0x235443d806f12de)))) (q (q (q (w 0x1d4083838d123a 0x27ac4c04075806e 0xbb46fd407580ea 0x41e0ed8b2c811f) (w 0x15c428d8a8517dd 0x30dc35085c9098e 0x26044298af51306 0x25bc03a810713d6)) (q (w 0x29dc1cc42ed80de 0x72c28d82791612 0xbb4263857113f6 0x1bc4b7897f10a6) (w 0xa046c142ed80ea 0x25bc28d8e351612 0x131c4bf434580de 0x2121bbc06f12de))) (q (q (w 0x2444c182dd186e 0x27ac4c0885315ea 0x260c7108712810b 0x76c28d8e351816) (w 0xf4c0d38b97010a 0x104c4f5898110a6 0xd1403a806f12de 0x2164bf82ed06ee)) (q (w 0x1d420c81b7082d 0x27ac4c08c370d42 0x6dc51b8790836f 0x27ac4c08983036f) (w 0x1bc4b78ea305bb 0x3a8c4b742ed87a6 0x30cc2b3434580de 0x260c16e83df11de)))))) (q (q (q (q (q (w 0x25bc04282ed068a 0x25ba042c89b00de 0x216042806f0a4a 0x6de4f581b71301) (w 0x18fc2ee860f0cd9 0x25dc4bf86fd060a 0x2604037896f13c2 0x38d401b88d513d6)) (q (w 0x23bc18685250a36 0x6dc4c1840315ea 0x1bc4b7885307a6 0x2fca0dbc03711aa) (w 0x1bf431f85dd0c1e 0x383c396898285bb 0x25dc4bf85dd05ba 0x146c71a830d13c2))) (q (q (w 0x2354037896f0a4a 0xb764f58981006e 0x1d403787c312dd 0xb74477834592fe) (w 0x226c04288b9036e 0xcac516839c810b 0xcb451641b7801e 0x6dc5e4839b0732)) (q (w 0x6de35e86ed0dde 0x1e1a16eca2f1711 0x139c28187b51c02 0x355c415839f08c6) (w 0x1bc4b78951126a 0x27ac4c08075024a 0x1ee4273850286ef 0x8241cf872108c6)))) (q (q (q (w 0x26e45c480d5019e 0x21441bb88150ef6 0x494037896f126a 0xdde01b88d500ea) (w 0x168428d868f1ce5 0x122c61384df1bb2 0x25dc11385dd0c3e 0x2604037896f06ee)) (q (w 0xdde01b88d513d6 0x226c4bf834511de 0x27ac01b808507a2 0xddc4bf43458826) (w 0x27ac01b83d11136 0x25fa042c0850826 0x24435282ed0e26 0xffc200898313f6))) (q (q (w 0xf4c04288ef0806 0x25bc429889b068a 0x27ac4c0807500de 0xbb6106858e810b) (w 0x1bc4b785290109 0x2242318dcc810b 0x241c0308ebb11de 0x25bc4f58981010a)) (q (w 0x2a2a042c07500de 0xeac13884330602 0x156c08343458716 0x17341fb8ad117da) (w 0xc0c1c5843710a6 0x25bc03a81dd0e12 0x41e042891d00de 0x1dec08389b911dd))))) (q (q (q (q (w 0x10dc6e586c9102a 0x1d40ee838b0606 0x1c2401b88d51302 0x146c042891d12fe) (w 0xdde065806f12de 0x3ec3648b471081 0x4ec47783d31b96 0xe2c1818107086e)) (q (w 0x1d40ee851b06ee 0x1c2401b88d51302 0x2474037896f12fe 0x1bc4b78527010a) (w 0x10c5238856806f 0xc343a640438092 0x13cc34b8c9080df 0x201427e88471426))) (q (q (w 0xc022800b0086 0xe0438049001a 0x1062005c0d30671 0xbd421a400d8306) (w 0x27c410684fa8087 0x173c01b4045861a 0x1d62d484628093 0xda042c577006d)) (q (w 0x16a44e240878afa 0xce62db8036820f 0x262a1bbc643006d 0x16f401b439f8b52) (w 0x118e2e1803687ff 0xda245c5bf006d 0x16a412544df8b82 0x13ce2d4864e8497)))) (q (q (q (w 0xda27dc5d5006d 0x1a7401b455b8ba2 0x15de2ec80368acf 0xda2bec69b006d) (w 0x16ec01b458f8d2a 0x91e12380368b6f 0xda2bfc57f006d 0x192401b45bb8c7a)) (q (w 0x16fe32680368b7b 0xda2e0c645006d 0x92401b446188c2 0x90612080368493) (w 0xda2dcc5b9006d 0x2ab401b4245848a 0x173658b80368b87 0xda2e7c9d7006d))) (q (q (w 0x2d7401b45d1981a 0x176662580368bab 0xda31ecc61006d 0x339c01b464399ca) (w 0x192661180368c8b 0xda326ccef006d 0x1e6c01b464f97aa 0x1a566b680368cc3)) (q (w 0xda34dc9ed006d 0x2dc401b469d902e 0x1e6e6bb80368e27 0xda3daccdf006d) (w 0x314c01b47b997fe 0x203659780368f87 0xda2c3c587006d 0x34a401b48179512))))))) (q (q (q (q (q (q (w 0x17162e28036908f 0xda428ca09006d 0x2bfc01b48539786 0x21ee50b803690af) (w 0xda44dca63006d 0x3a6401b48b996b6 0xdd61ba803691ab 0xda477cd4b006d)) (q (w 0x39f401b49079716 0x24d672f8036923b 0xda4a8cdd1006d 0x13e401b4965958a) (w 0x25be74b803689f3 0xda4bbc993006d 0x3a5401b497f9332 0x260e72c80369303))) (q (q (w 0xda4c5ca0d006d 0x3a9c01b49939d52 0x271669d80369333 0xda4ebceed006d) (w 0x174c01b49eb969e 0x27b65bb80368ba7 0xda4fdcef3006d 0x366401b4a099b56)) (q (w 0x6ee2d481ba941b 0xda50bcdc9006d 0x367401b41898312 0x28be6178036945b) (w 0xda51bcf31006d 0x3dfc01b4a479cd2 0xae2d4802a94c7 0x2e32544cbbb006d)))) (q (q (q (w 0x17e401b4aad8b52 0x2b165f880368bf3 0xda399c733006d 0x175c01b41ff83fe) (w 0x2b466f580368baf 0xda57fcded006d 0x330c01b4b1799a6 0x2cbe5b48036965b)) (q (w 0xda1b1c363006d 0x16a42fb4037982e 0x2d1e2d48ef08bef 0x1bc21b3c5a906cd) (w 0x27ba2d4c64707f6 0x2bb427b4b4f8a4e 0x1784265847095db 0x2d6e2ae8e5c88e3))) (q (q (w 0x11144f78d891609 0x4b2582c003088e 0x172405c8a6d0096 0x1a8416083df012a) (w 0x107420c816702d6 0x26dc39787570ff6 0x6cc3648815101e 0x1ecc06587c10d4a)) (q (w 0x27bc58284e50a52 0x111c3c6844309fe 0x1ff205cc003024a 0x2e609280b9169e) (w 0x125436e8b5b0035 0xc05c87f50826 0x27be61f88de82cf 0x21f25a7c03d1951))))) (q (q (q (q (w 0xc53a4b5b8a02 0x246001809094eb 0x2a2a520c0031481 0xc4fe4a8b8006) (w 0x2cce0018b3293fb 0x2b3a5aec003172d 0xc4134acf8006 0x2b5e0018ad6904f)) (q (w 0x2f8257ac00315e9 0xc5424b698006 0x2dc60018bec950b 0x111a244c0030911) (w 0xc24a44478006 0x29b60018a6c892b 0x1122249c0030925 0xc22144498006))) (q (q (w 0xbae00182ea8887 0x1d6a497c003125d 0xc692475b8006 0x2d160018b4496ef) (w 0x2fda330c0030cc1 0xc3dc4b838006 0x2036001880c8f73 0x31a25c5c0031811)) (q (w 0xc6df4b8d8006 0x2eee0018c8e972f 0x226a3a1c0030e85 0xc12b489b8006) (w 0x2f0e0018ea484af 0xdd246ac00311a9 0xc6d243758006 0x25de001897697ab)))) (q (q (q (w 0x3a3a5f0c0031d0d 0xc5484bed8006 0x2fc60018d909523 0x12e25f9c0031b81) (w 0xc50644b98006 0x536001814c941b 0x3c225fbc0031add 0xc7864bff8006)) (q (w 0x302e0018f4e9813 0x3ca2606c003195d 0xc5314c178006 0x308e0018f8494c7) (w 0x311a051c0030145 0xc1384c2f8006 0x30fe0018d7084e3 0x4a2623c0031e05))) (q (q (w 0xc0ff41298006 0x312e0018e8483ff 0x5ca629c0031b29 0xc15041738006) (w 0x1676001859c8543 0xaaa32dc0030cb5 0xc3b142ab8006 0xbee00182fa8ec7)) (q (w 0xd125f5c00317d5 0xc73343458006 0xe001805c98c3 0x176297851f17d1) (w 0x21f4280852712e1 0x31e622a84e498d3 0x323e195832d0029 0x1dec42081271371)))))) (q (q (q (q (q (w 0x2c744048815138e 0x134c2be86929923 0x2df61c38b7c9953 0x18ba657c05f04c5) (w 0x1c646f3462f8526 0xbaa661c00f04fa 0x9c617d82710392 0x242006c00d00ad)) (q (w 0x91c5684057821e 0xe0c4f642eb8706 0xe740a78a7485f7 0xcac69c4ad1885e) (w 0x10e41838b7099a7 0x1d8a183c3810866 0xfd45f64cdf8756 0x4fa672c3070862))) (q (q (w 0x33be5f68ce780b6 0x250c07d83fb15ae 0x192267fc38b07a6 0xe72685c5c90b96) (w 0x65c21a4d119516 0x103268ac11d0346 0x69c57a82cf16d2 0x1bb4375866d0156)) (q (w 0x17242e5858f059f 0xddc27d82ce9a4b 0x34e65a289809a53 0xf5e1eb81ad0831) (w 0x397269dc98115e9 0x24744024d498c22 0x352e2c78d28923b 0x1ed44d6801b196a)))) (q (q (q (w 0x104c6a48e5d0d66 0x21da6a4c97312e2 0x104c4ba801b1e42 0x35b62f0866c9a9b) (w 0x353465a8e5d0c7e 0x225c17c86231206 0xf4c5844d6f8a66 0x89410b8ac1100a)) (q (w 0x6c41788770406 0x1bdc72e852f0a3e 0x225c6b7862d076a 0x2b0620982f90a66) (w 0x27d62e589f51505 0x25b430d8dd51cb9 0x34456088b513ea 0x18fc1674d6f90ee))) (q (q (w 0x2cf41438a6c9ae3 0x1a04341886f0bfa 0x18433682cf168a 0x18446bbc63f0bc2) (w 0x104c00d8cb50d6e 0x39726b7cd6f1cba 0x353465a86b11c0a 0x5746b789030796)) (q (w 0x2bcc56084130662 0x2b064b989711a92 0x1c143118f330db5 0x2b0448c8971077e) (w 0xfd45674af392e6 0x1a0c3488bed03b2 0x16c5b88ace9a93 0x1a0c2708d490282))))) (q (q (q (q (w 0x10da270c38b0d22 0x4bc53a842f0dae 0x4be1c58a87021e 0xfd45b8836919dd) (w 0x16041938693025e 0x139406e80ed100a 0x4be2708e5d0716 0xc0c30885bb0cd9)) (q (w 0x190404843698e0a 0x17843368e1b13f2 0x39744b887070606 0x1854022896c89c3) (w 0x86c41d4cef8bfe 0x23ac67784e09077 0x138672e8f33025e 0x25c41b4c4fb06d1))) (q (q (w 0x138672e84e11a93 0x39726a6c6151ba9 0x37544b64d6f9a92 0x17846124d838b96) (w 0x271c4b88a8d0606 0x37544b689f10ee2 0x33bc186838b00c2 0x23ac27083d31ade)) (q (w 0x24647998e5d025e 0x2af44b8412f916a 0xcd44b682030af2 0x1a84401877b13e2) (w 0xc3445a8cef1b06 0xfd412182de89c3 0xc6c98bed14ea 0x17c436986d900c2)))) (q (q (q (w 0x25c21fac38b0bd6 0x10ac12182df0c82 0x1845f28bed0842 0x311c13146d38716) (w 0x10ac08582430506 0x1b4c5f2813d17da 0x1acc1c586db00c2 0x246438384e307ea)) (q (w 0xa0c27088ea8507 0x135c45c4283825e 0xfd62b38247126a 0xa0e48c82831a91) (w 0x13ec4818e251489 0x1c1c1818675176a 0x127c4b6820d12e2 0xa0c7218459094e))) (q (q (w 0x22d448c812f0896 0x21c2dd85fc825f 0x7ec1b742838d66 0x4bc4b941fb8d02) (w 0x16b2097caf31582 0x15d464484a788ba 0x19b44b68bd50c6a 0x18446ea8d831eda)) (q (w 0x397444d85e10d66 0x240c5cc87710fae 0xc0c6308807112e 0xdfc43b89710e0e) (w 0xbbc3a144e189a6 0x201c1f68b310866 0x1b4e1bf86b70756 0x138648c84e11359)))))))) (q (q (q (q (q (q (q (w 0x19b472e8d830b75 0x3972313c5c90c4e 0x189c4b685cb06d2 0x52439b46278606) (w 0x2b243d0839101fa 0x37a422f83e50d5e 0x18fc2ba85ad12ea 0x19b4481896d0c6a)) (q (w 0xda46778bb51baa 0x1f5c27f85e11cba 0x26e43b889c70f0a 0x189c299889701a2) (w 0x23ac18688770606 0x2592313c91912e2 0x189a39bc6150ab6 0x4bc27089190e0e))) (q (q (w 0x2bcc45a8ac112e6 0x2b5c2a98090825f 0x25cc28f812e89c3 0x20147618468825f) (w 0x3ac56f45539422 0x154a313c12f11a2 0x23441dd8385178a 0x25ca3a1c973025e)) (q (w 0x3dec6e14807898a 0x6ec24b863f059e 0x1ac434c8693020e 0x3b0c5f98807196a) (w 0x154c4b8834b0456 0x234418e89730e86 0x7fc40348b9825e 0x1cac1a888051172)))) (q (q (q (w 0x23447918971063a 0x341437c41ff825e 0x1abc64d878f0f26 0x397436c8d70900f) (w 0x25cc4d685e10d2e 0x2d8c4da88b98e86 0x8ac4b6880712ea 0x225c1d8890312e2)) (q (w 0x246443b8973078e 0x2af609788d10e86 0x1a7434a85d50819 0x2d8c45c45d589f6) (w 0x25b440388b992ea 0xd44347868b011a 0x3c8c0ff88eb157a 0xec41e38903112e))) (q (q (w 0x25cc09788d10aa6 0x25c43a1891910ee 0x1a4c2c08e5c83ff 0x234419084d30d2e) (w 0x2af64b986b1025e 0x532560c1ff135a 0x2b7e11f869f1b8a 0x25b4579c57b0119)) (q (w 0x26b456f88eb100e 0x240c44b8ac112ea 0xc8410c83b1078e 0x4bc46881ff14de) (w 0x1d0c48c887712e6 0x2af44ba41ff92e2 0x25b43a18919100e 0x4bc468897115e6))))) (q (q (q (q (w 0x281a55ec89712e6 0xe846f38a0b0a2a 0x1a04343857f168e 0xec45798321001e) (w 0x200c4db8c3a9583 0x172c4ba83df0d42 0x1adc7698ca90d2e 0x23ac55e89031582)) (q (w 0x21dc26981ff06f6 0x25b419087431232 0x4bc468897115e6 0xf1c3a04abd92e6) (w 0x25cc1908219157a 0x25ca3a0c12f11a2 0x147c7b34abd8a66 0x2b065b186db1c62))) (q (q (w 0x234481896d100e 0x1a3c345831f067e 0x25c43a1891912e6 0x4bc468837b11d6) (w 0x2b065608972867f 0x1fec35085cb1659 0x1b741ef84190f26 0x30944da8ac0984b)) (q (w 0x25cc1a9822b12da 0x1d04791837b11d6 0x2464646812f11a2 0x2af444b833f0e86) (w 0x25c219fc87703fe 0x1d064b9833f1172 0x25b42ee8e0f1cb9 0x21dc4b88741100e)))) (q (q (q (w 0x24641a38abd112e 0xcfc1d889030e86 0x7fc1bd88eb12e6 0x25b21a3c12f11a2) (w 0x1ac40468975100e 0xec448183470d0e 0x25cc55e8897067e 0x25c443b87431232)) (q (w 0x23440ff837b11d6 0x13ec26f41ff825e 0x7fe0ff89ac867f 0xf1c5598c6f15dd) (w 0xd1e4b9812f11a2 0x29bc52e862715dd 0x189e09788d10712 0x9a45a2865d1ad5))) (q (q (w 0xb342ea824b04c6 0x15400d8971196a 0x1a2c18e8321100a 0xec43a1868f0d0a) (w 0xe244b980db0c4e 0x29e409788d103fe 0x7fc09788d10712 0x1a4c26e8010859b)) (q (w 0x202c33a81070c42 0x4dc0548971196a 0x342402d824d04a6 0x6c35886991cf2) (w 0xe243a1810b1412 0xd0c761834b12e6 0xb3411581ff0c4e 0x137a054c12f11a2)))))) (q (q (q (q (q (w 0xb64587826b08d6 0xddc34a840d168a 0x25c435884fb0d3a 0x1d476f4107996a) (w 0x5046c9810d03c6 0x25c40838061027a 0xd2c0928389068e 0x189c1d882cd1d86)) (q (w 0x6c09788d112e6 0x2a63a181ff0152 0x36e2083c3770dd5 0x724599412f88c2) (w 0x2012126cce503ff 0x3c62129c3210646 0x3172166c8970e32 0x2ff41cb8805044a))) (q (q (w 0x1c6403582cd02fa 0x7541f883ef0752 0x1b32166c8971516 0x60c3918d571e56) (w 0x105c20c8ab10132 0xd1e55180a88687 0x1bb21cbc4a30c61 0x22c21f8c58f06ee)) (q (w 0x383c6be440d8606 0x34444b846b8bba 0x177420684dd90ee 0x27c44b6833712e2) (w 0x1dfc4cd83350406 0x1b32206c30d116a 0xcd44e88417053a 0x2464186877f1336)))) (q (q (q (w 0x1e3c45a80a9081a 0x214544440d938e 0x343440645d58092 0xd0c48c83030dfe) (w 0x27c44d58793101e 0x1754562896d0d0e 0x252449688490b1e 0x30722eac30d0152)) (q (w 0x27a400d4621901e 0xcdc101812710ee 0x25d431089ab066a 0x2a44b884fb0baa) (w 0x30222eac235061a 0xe2c5db46218406 0x389c7b682aa8c4f 0x1b344ba85ff0dfe))) (q (q (w 0xd1c4818e1d183a 0x26ac4078627135a 0xd1e05489710606 0x26b434b8a7d12e9) (w 0x25c418183470c4e 0xd1e4b885dd0152 0x390a3a0c6070089 0x1d0e67c86470946)) (q (w 0x2462405c6471d1a 0x1e4c4078343068e 0x24b44248b891356 0x1d044b682351292) (w 0x10341ae8a8d0baa 0xd0e05488b5061a 0x244344855509e9 0x2b5c40586970556))))) (q (q (q (q (w 0x390a1a3c6ff0d2e 0x169c28284511c1e 0x25d464885ff1e56 0x25843908093068e) (w 0x21dc57480fd1e86 0xc0c2ee82650716 0x3ec4a4892d1092 0x1d044b68237046a)) (q (w 0xc341ae8a8d0baa 0x16d419b40fd8152 0xe321a3c7911336 0xb84132826700c2) (w 0x3f448c8347082e 0x80c10589710bba 0x17543a0896d0686 0x10341ae8a8d046a))) (q (q (w 0xd5c05488b50662 0x15ec22440fd861a 0x25b406c80a88687 0x22c426e4347916a) (w 0xc345c483370406 0x246418183470bba 0x2f444b880fd07be 0x26b2206c0a90d4a)) (q (w 0x118410184e50cb6 0x201426b8a9908a6 0xddc2c78a17132a 0x21420689750c9e) (w 0x25c41a385dd0152 0x134c06e84e4881b 0x86c116807514da 0x114c0308c091dde)))) (q (q (q (w 0x130c35c8e4288a3 0x1d0c5f78e1b0556 0x246418186ff187a 0x30744ba86970052) (w 0xf4c1ab80a90d86 0x25c41a385dd01fa 0x32c4dc89ab101e 0x21dc4d684d309ca)) (q (w 0x25c42ee845308a2 0x11da07ec347081a 0x18e2155c4a50942 0x2dc42eb43478596) (w 0x91c1bf83031782 0x12865c18826881b 0x2d140a6836504cd 0x13d407c811b004e))) (q (q (w 0x16cc72185091826 0x2a642d386870c3a 0xc2c48182031e3a 0x32c19b89db067a) (w 0x1a7c198845309ca 0x291a013c5e109a6 0x213c146897508c2 0x34444b885b1232)) (q (w 0x8344f1833d1206 0x25c4013896d0c0e 0x2a44a4892d1092 0x25d2013c69f10ee) (w 0x118448c8a47109e 0x181c1068b23081a 0x2a44a4892d1092 0x24402f82aa86cb))))))) (q (q (q (w 0x3dc47b985551c86 0x7d458280bd1826 0x169c6ea8d350d1e 0x13942f0869f1452) (w 0x2e7c4d684d308a6 0xd944b68c1d12ea 0x1ddc4dd88770152 0x26b401389ab101e)) (q (w 0x3f447588b512e2 0x8342e589bc804f 0x2fc44b641f58c0e 0x22d4054807503ea) (w 0x3f44758699004e 0x13762ed845086cb 0xe045f545b392e2 0x1dec4f189028b6b))) (q (q (w 0x16541c187d515c6 0x181c10685cb0aea 0xd9408985b312da 0x3f447580a9116a) (w 0x1ccc4b84113804e 0xe0c12383730d1e 0x3f44758699004e 0x1844bb43658226)) (w 0x25c42eac3830b67 0x23ac0898365021e 0x89c02701fa 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,13540207406371123019780),(1,9445602263833815474336),(4,128657491853445),(5,11363649242107861999621),(6,3568541194861193425228125765881074309761507334),(8,128657491853459),(9,128657491853475),(10,131952268165252),(13,139653010686105),(17,129659803073003585993244677),(18,9076640358562769715344),(19,1008900884732313653),(20,77078318979195458072092697),(21,574463724614254032468170547303),(22,515038673424449088353142513809),(24,108312365498509),(27,7010605022307299934310),(29,9408974484765070073881),(32,1612345848116297735),(33,9445602264933595455648),(34,3984960646211910934573),(35,435579043897361967706576557386363226660870),(36,132506789388390),(38,178125984538628),(39,828750302635237509),(40,8560320680631121092741),(43,824254399589310608),(46,16980508906),(55,57178296066068),(57,1022576860345975360118189383733),(58,14362927207),(63,14942214005766452543494),(66,15369789542),(67,15772442726),(68,14429905049),(70,1139543212245663925),(71,77380661380311127191576749),(72,11678236816),(81,8560118007651565338782),(83,138552827412577),(84,15033401440),(85,9445818464107210014865),(92,729663412841750553),(93,4686036000204541804589),(95,75564874335441879278198931),(97,105564190449728),(102,169328347652115),(107,163418362088262686699541282820),(108,563005482449936429),(109,828761848245592211),(111,9371761230047985442942),(114,8264871014483444801632),(120,119989614136321549866778630),(126,1008900880973881397),(127,140200014946461),(130,10256777031044749778962),(131,77380661420849022000414822),(137,1148541061825298485),(138,7748456757111532191891),(142,819742003801809042),(143,963858841145106578),(144,963870386419859607),(145,963870386419851410),(148,9408924946269419749542),(151,1108003716101988454),(153,99517413433497),(162,28683385836118142332270315980964047803659843584004),(166,1085468677548310686),(171,986391685037916307),(179,9334782164709875376193),(183,115461875540123),(185,1031440325292630162),(191,828746454143238277),(192,96725650673923516201844767),(195,53171067177950769392573696896862978054),(196,855784546460942438),(198,562167574183377196422843009971242949517341),(215,118477608307068424572575750),(219,633902378211769004919182688412),(221,1067478471247413351),(224,842272647731642501),(247,115464000900499602628034607),(250,563006585048571949),(251,128654404575399),(253,8375677594560688963747),(254,1396185707433091110),(255,1085473624947957913),(265,9866284677848356572777258909820419691067195129862),(266,1393944955634238029669111417706056277599240196),(270,8707705475438841536675),(279,1153060609002528941),(285,1324087980348203042),(286,1324114368627269666),(288,11208515686),(290,11745419366),(291,12282290278),(292,100616522457190),(293,819750800901554279),(294,633898145016036472505312223385),(297,1008905834346872928),(298,106115020202132),(299,1031425481885647001),(300,8707709976289488380037),(301,517249968732870609721648218416342255255558),(302,11437229051169768382483),(304,8707894628822549930147),(312,77378373745328265700417689),(313,11585127269531094720547),(315,33551602663442039735410722),(319,8265105214859952463968),(321,9335137998565373460582),(325,869294244891959449),(326,59380540940324),(328,128655344099495),(331,2535558715561082000561052422635526),(336,1144009973669503121),(339,75564874330933331513090202),(340,75564874330933331513000077),(341,15570935944),(348,13909529647446617399320),(354,105563317608512),(358,554655475318145275068488089628),(359,5192928283521803781967651320692928),(366,63144577091456966753701092542378123270),(373,100616321048678),(374,4686036000205548462125),(381,855784546460967014),(383,1085462628489437329),(387,77380144655277889642823833),(388,594281343638898662748672278692),(395,684616969194315800),(397,210023633379407),(412,124807925784678),(413,11363649245406598373396),(415,1085498365368909926),(417,125909316288644),(418,9445872482560437911705),(419,1648386740300103743),(428,11437409201753074081823),(432,9076856554436439793842),(433,9408947487359381135462),(435,9445877012547606028391),(436,1139543212648046694),(437,1008895387241717856),(438,855785096552431766),(442,8560158545544897167462),(443,140203907735654),(446,16980484140),(457,628947897344353060146627666083),(459,42540407629096466920499684383351242924),(460,855787295844155546),(463,131956697014375),(491,1441187618846138397),(499,931007987455945950895671123992),(500,9408681751889541742758),(504,9445881521099398168678),(506,9224403462336795770982),(511,9076870068534930620518),(518,132504104656998),(519,99517748945042),(525,11806208975237772714001),(527,93091900287292762117873689),(541,1603340847951945795),(545,108312768168068),(546,109412279795844),(547,116009349562500),(548,124805442584708),(550,12913153249393756520478),(552,127558718005351),(555,129757741351045),(556,128658230165701),(559,21878194247),(560,14430036070),(561,9076843043636752203878),(563,132506520920262),(564,846777897163456645),(565,8892362090998981173344),(568,132504440307857),(578,269902968788186869195566759980),(579,563017030610755629),(580,112710814679172),(581,9076870068534930358374),(583,1139539913912131717),(584,1144017671593074814),(585,120407396073604),(586,129203489095812),(588,64684320570941040716038280),(589,4021700975135876497412),(590,15938473312430441660428),(592,9408924951217490477213),(593,9445818464106941358256),(595,13208765033582005379170),(596,99517815881786),(599,465518653890705178656339263620),(604,125906699329684),(605,118210654806169),(606,119997251088368065554128902),(607,58337681405931214381228185),(610,9372085500765692657811),(615,1080987069898653840),(616,1837518131762454546),(620,9076784490794282647705),(622,132506520330343),(623,1071984267951915110),(624,633902378359595176130824749200),(633,1080995317913337959),(636,1153061708111528038),(637,16175145062),(645,135254628819142),(649,7121289990349184737324),(668,51177326554227825285614408649511403526),(670,76473450488741795449733144),(671,837725059920863261),(672,77380661362296176107815099),(673,12913288357382577635358),(674,1648378493627318318),(681,8264988122919042564192),(683,1008928926708973726),(684,1144037465621479582),(685,15638241382),(691,16577388646),(699,1908838),(702,16577650790),(703,15235047526),(705,1441187618577702937),(707,9445881521096176820326),(709,207266465685612),(711,17114783846),(715,828759099466383399),(718,127558718095513),(724,9445881516150320799919),(729,8892159406475358445670),(730,118210453495961),(731,135803042062438),(732,131404995551334),(733,132507192090726),(734,140203773485158),(735,140203772993638),(736,132507191599206),(737,118211594076262),(738,130856313471078),(739,12282405017),(742,1044953322191241318),(743,15369273446),(744,9445881516149381136486),(745,139103590260838),(746,1085468126114685030),(747,8892186428624556392550),(748,8781505959783715651686),(754,15237560105068705497138),(762,633902377990552192322054316206),(763,131957435752551),(764,9408947492306915049574),(765,767578440590003833850321846310),(774,247607956756579826726766428164),(784,15369183269),(787,1044941228234555545),(788,76473007546184552854880396),(790,140754468429997),(791,1135039063399366701),(793,144296506903534699018170883200149044117508),(795,14093884496543895527471),(796,1648386740300103726),(797,1044941228704391304),(798,1148547113166618726),(801,1071984266945257574),(802,1085498364362252390),(804,77077913394053206253109350),(806,118209782112358),(807,1148550411500175462),(808,15200689142615601750066),(813,574473396463402194632582799396),(815,9408663733091710558361),(816,1148557009375207526),(817,1139513522411446420),(830,1945622115810689074),(842,9445881521099397914726),(845,8560113499103262998630),(846,1148557009375182950),(872,103366375415981),(873,1153060605781303479),(874,11806353092076055748637),(888,1153061708313116862),(889,76473228902608187870642308),(892,15237582629113820569655),(899,141304224292960),(905,1085497267937640550),(906,9076766462650938220691),(907,14499438098204019703812),(908,102815948365981),(909,14647012050793696116740),(910,14794586003383372529668),(911,14610172612439680614406),(912,15089733908562725355524),(913,15089787958356128956422),(914,25234210844),(915,1265547233579999257),(916,486445391383273517),(917,100617461858437),(918,743163765893537842),(919,3547417),(920,175932665503806),(921,1148550411298725990),(922,2804215866271046090756),(923,1139539913710534758),(924,14462598659850004201478),(925,1715938534814793778),(926,7121298999746791473305),(927,123157785804858),(928,4612149944718035689517),(929,348491517859476150503153545326400474832992),(933,106113409425556),(934,57178161823764),(935,9445818459157528182957),(936,3350811),(937,3416349),(938,9224218816401341014189),(939,3547421),(940,1085497817693896828),(941,986391133604241540),(942,123615100264523036400721926),(944,3252519),(945,9445602263834016743577),(946,116010624893081),(947,520003631430057976609522833652068470923270),(948,6789226072975619637384),(949,3547437),(950,63140865294122556224637279633997430790),(951,3350833),(953,2398342471100536193044),(954,20737663035),(957,3547445),(958,132506520420500),(960,572008833682432038),(961,3547447),(962,3383611),(963,14499618272979467206722),(965,3547451),(966,89070240825423),(970,12148015257),(971,57178967113760),(972,3252551),(973,9076883580983482564710),(974,3252549),(977,3252569),(979,107605761626497342771732516),(980,1720444882952609847),(981,14610298737421724516418),(982,15053020595190753755202),(983,102816485318804),(984,774708206148550700),(985,1144003375592931454),(986,132506923491430),(987,1026909785281298532),(988,8892154886382385430630),(991,842272647731773587),(992,729668911339962396),(993,1071984269831364710),(994,3121505),(995,3514721),(996,8560320675683251912867),(999,486445941139456068),(1000,3449189),(1001,4686036001307274616868),(1003,3383655),(1005,3449191),(1006,125906363785364),(1007,1058473471150235812),(1010,963859390498111574),(1011,810737003167514676),(1014,14056905430107817787460),(1015,1860053722890649650),(1016,864780198695960640),(1017,819744202422255670),(1018,729666712316706840),(1021,3449209),(1022,1134996176338190460),(1023,77380661420846272818454711),(1026,1008895386771816544),(1027,38387121307833780689674265),(1032,1112493574183149722),(1035,9076829499850306502758),(1036,5719053679877752840242),(1037,25703735421),(1041,292768064330965017),(1045,208915598762085),(1047,9335110950025614958756),(1049,463926290647785508),(1051,828762947018973320),(1053,1139539913710534819),(1054,2150158270771006041674036698923024),(1055,65893984305373307922112576),(1056,1396149973036736534),(1057,16845930644),(1059,1108011415703437414),(1061,17614319690372888063741562890643193862),(1064,945856316050464889208910594150),(1065,102815948365926),(1067,999917328870326374),(1071,34714232175998011382568290275386300969195655241734),(1079,102815008759955),(1081,57430765657770610398552216),(1085,1085496715363328102),(1095,842259452048605331),(1097,1053962173263609884),(1101,118210453495910),(1110,9408708775686597656730),(1112,1044941228234539161),(1124,7674638256168252833925),(1126,9113493306615820222627),(1130,1031424930250670182),(1137,9408708775686597656746),(1139,846777897163366533),(1143,8560113493055747694694),(1149,1085464278226501671),(1151,846777347407552660),(1155,118210654576742),(1160,1148521271623344298),(1162,7121298999746791448729),(1166,574471885380049758980976459872),(1170,1144042962843959422),(1171,15638118486),(1173,8892123365033620152460),(1175,120409074065540),(1177,9445602264933595545775),(1178,1126025815018365030),(1179,9224480051571094864050),(1181,139652339056737),(1183,1135037413527871660),(1185,279253417023684628),(1187,74355727132375418844422291),(1189,968378386040152217),(1191,1441187618846335024),(1192,9445881516151260446822),(1193,689132115975217175),(1195,1441221704109482016),(1197,16980459548),(1199,138554169589788),(1202,1062977070777794662),(1207,855784544783220838),(1211,8892159406475358306406),(1215,9445818464107209531494),(1216,9445881516147233398886),(1217,125906363768934),(1221,1108016365586137190),(1222,815242252465094680),(1223,117657945514070),(1224,14362542177),(1225,76773873933023405214556262),(1226,127558718603397),(1227,23575861470594266571079686),(1228,9335160516012076843110),(1229,3416373),(1230,1062975421307854868),(1231,15637774380),(1232,815249400700108957),(1233,581897711858115769205664219282),(1234,68727664902248),(1235,14020912673430744506413),(1236,208915598770235),(1237,3449141),(1238,15034138776),(1239,9445872513899807908021),(1240,2150158270771006118228631549427716),(1241,138552827412505),(1242,16980598910),(1243,3547457),(1244,169328482099220),(1245,3481957),(1246,4612172464368526991396),(1247,130307496837164),(1248,3088705),(1249,207262304419872),(1250,8449433028613221974118),(1251,3383607),(1252,2398355982999265476630),(1253,824258248618221716),(1254,9445602264933595521200),(1255,1441205211434975261),(1256,3416445),(1257,4612122903329330618397),(1258,4612235516959917588512),(1259,9335160502266637869158),(1260,5192893616969020538653905272570029),(1261,169328750534676),(1262,3121461),(1263,8892375579807764914321),(1264,563005482315694125),(1265,1387164214527172653),(1266,1148539965200285846),(1267,3375208),(1269,8560081978854344818790),(1270,855785096552530022),(1271,846776789799190556),(1272,1387164214124494893),(1273,8377244297794979301006968348926005),(1274,463926290513502228),(1275,117660629598233),(1276,9445818439365110784153),(1277,855784546662498406),(1278,122607426191521),(1279,16020111928430140967780360),(1280,135254830145734),(1281,633898146455067160037731631249),(1282,4685909891719199416349),(1283,135254830145686),(1285,100065961246871),(1286,8375637058863494217830),(1287,3383679),(1288,103366442524819),(1289,135254360244374),(1290,2892097),(1291,1108016365787439206),(1292,563009331411681312),(1293,1445689568937787414),(1294,8523849832),(1295,14094073925),(1296,14429618245),(1297,9076761955752708694168),(1298,138554237517980),(1299,529870376669163829950157144080),(1300,132506990715106),(1301,1112492474403037337),(1302,8892154899027104694374),(1303,68626385329631267472830494568373248055),(1304,9445818464106941382849),(1305,828761847507370120),(1306,128105185050676),(1307,626472017155182905445623824486),(1308,869297544769216676),(1309,9445818464107210014913),(1310,8412440461270913384512),(1311,801725406134829203),(1312,1031449122392187012),(1313,3080425),(1314,1603338098971279396),(1316,25233776741),(1317,1153027620230865041),(1318,101715093749812),(1319,828746454143230088),(1320,4685765761137155276832),(1321,9445872513899338105005),(1322,11878793260),(1323,869294245496012936),(1324,1085462629093507208),(1325,869298094323474579),(1326,846777897163366547),(1327,9334921797192333541524),(1328,15637839924),(1329,9408947465916689784934),(1330,3137640),(1331,56631627382820),(1332,38388006927212796845662253),(1333,139653010358398),(1334,1044924183790813316),(1335,103366442524835),(1336,574473093789347045242760659076),(1337,3416421),(1338,12953460894),(1339,86871888846994),(1341,1711537191580508196),(1342,572025875709968420),(1343,1085493416627118216),(1344,106115154436246),(1345,1387164214124453908),(1346,12819243169),(1347,855785096552407190),(1349,106115691405456),(1350,1396149973036736550),(1351,31435797993673398709297188),(1352,9408978994413086113975),(1353,70124486552012696202944549),(1354,15637938240),(1355,1107986675685154966),(1356,127558718603428),(1357,107602810525747365972279332),(1358,6899897525270080618520),(1359,9076816020391130185906),(1360,57430913249740898260172950),(1361,25502392379),(1362,13154549907),(1363,13154590867),(1364,1711437685778587693),(1365,2398315446753187594260),(1366,8412489973376875855908),(1367,123157517369398),(1368,1441187618577834029),(1370,1139511872942653613),(1371,119697676230352540327837762),(1372,8892375579808771711112),(1373,72846451448269549845381283),(1375,8892402627796626964589),(1377,1139538264443338925),(1378,1148550411298586726),(1379,8560320675683251806344),(1380,1396185707433091094),(1381,8892375579808369000584),(1382,115463853326514027334344751),(1383,9076653868811560362128),(1384,5071080303198995012513821808132253),(1385,9076667381809868628118),(1386,1044936280432205960),(1387,140200686117008),(1388,1724948484660699181),(1389,9445872513899740799149),(1390,1153060609002873020),(1391,72845713560496051580076195),(1392,842274297670394006),(1393,1148520721666203798),(1394,70730204146705234585125013),(1395,14093884498192760496190),(1397,138001259675772),(1398,74356870952116174965637266),(1400,7932928713542614540424),(1401,1139543212245295267),(1402,140200551866512),(1403,9408708773487305965718),(1404,129757943210148),(1405,1062977070777671843),(1406,842273746169569427),(1407,1148547111690059878),(1408,129757943210210),(1409,8560149538896942063752),(1411,25502392371),(1412,65893984296366659362726035),(1413,1076487866639835272),(1414,725165861937872960),(1415,9445881516150992011439),(1416,1711507508860797053),(1417,11585127269531094761514),(1418,9334876759545113575452),(1419,123155503898726),(1420,842273746370896019),(1421,169882936098924),(1422,208915733127276),(1423,103366375415956),(1424,42373970049603903888242681691306680466),(1425,1603340847884836900),(1426,10293580449398241935364),(1427,1144003374653358099),(1428,169328750534692),(1429,208915598712877),(1430,139653010358374),(1431,129757741351014),(1432,9224241334949502181530),(1433,132504104607902),(1434,1153054011597390000),(1435,139103925633048),(1436,127556637630597),(1437,129758144536772),(1438,14094114949),(1439,125908175495301),(1440,1085496718383685828),(1441,57178296066084),(1442,16174686366),(1443,125359560679527),(1444,3137845),(1445,6678527593585029709868),(1446,11437553318590417379366),(1447,212945636025510547506212257796),(1448,3539048),(1449,1441221704109449264),(1450,125358687682585),(1451,9445818464106941120657),(1452,170427993702407),(1453,16107372641),(1454,132503030833310),(1455,8892253984817319018653),(1456,13208765064918086770786),(1457,141304223744096),(1458,1107989974287311011),(1459,5071211538141933587907239252213922),(1460,140200551833744),(1461,609139343898264952382745247880),(1462,1441187619047448601),(1463,968375087236694163),(1464,106115691372688),(1465,1031430430157873330),(1466,141304224292990),(1467,1031425481885646996),(1468,102816686710941),(1469,846777897163571353),(1470,1139516820744978585),(1471,1612349146651205702),(1472,139648178307169),(1473,106114550341789),(1474,11437373172956055093273),(1475,138002401026172),(1476,169328482099236),(1477,1153027620096893085),(1478,64986884076261718724296848),(1479,9261121310098747441318),(1480,7121271974300132548756),(1481,882806694182420628),(1482,131953543389330),(1483,116010624786578),(1484,1387141124380139545),(1485,1144053409479745662),(1486,1396146124611698710),(1487,25503309949),(1488,842272647731773588),(1489,2398355982999265525792),(1490,26296534932601183614009369),(1491,842273747243393177),(1492,139652339056665),(1493,14430011540),(1494,869298094323564692),(1495,9445872482560639434925),(1496,837769594772398143),(1497,16624685518704097037041672),(1498,1153060608667033787),(1500,8855464076712751603817),(1501,9445602264933595545757),(1502,1720444885033271358),(1503,1044936280432230545),(1504,132503500538001),(1505,9224480021880857968789),(1506,139101174407331),(1507,210564866326636),(1508,131403183644834),(1509,9224389968582155886770),(1510,1144045712361414830),(1511,8892375593002575192173),(1513,9224241334949502181546),(1514,77380661420846271476195472),(1515,11437981243026711232567),(1516,572025875844210708),(1517,123158255771744),(1518,109413689352324),(1519,1080989263283986477),(1520,7932928709694793654420),(1521,828750302635262097),(1522,887310292400414856),(1523,38388006918205594973691949),(1524,131957100593356),(1526,106114550341785),(1527,9445818460807466975408),(1528,1108011415703576729),(1529,116010826244244),(1530,7121294495598011400220),(1531,1085468676944330910),(1532,15570936006),(1533,101165808427158),(1535,1085468676206084232),(1536,9076653869361651925167),(1537,1085497267937902629),(1538,1108007568553484435),(1539,9445602263833278415001),(1540,15369273497),(1541,1085468127658279070),(1542,75566940577960761782321298),(1543,864780199165861952),(1544,77380661164111403284799648),(1545,122060220588179),(1546,986392784616775858),(1547,15369412786),(1548,208923115102330),(1549,1139513522411446436),(1550,25502408829),(1551,1085495068914647213),(1552,21542969466),(1553,8560320694924705423522),(1554,67705454280630323863019552),(1555,8892375604548789969060),(1556,869278850789572753),(1557,1135008823070654518),(1558,7121298999747462693024),(1559,8560320669634528518290),(1560,9445881518900375281854),(1561,8670825501939333521581),(1562,101165808427156),(1563,25301082237),(1564,563017027187671060),(1566,1153061708849963198),(1567,125909249237138),(1568,7932955736791659724959),(1569,99516876472364),(1570,9224227824150619988131),(1571,108312969625746),(1572,6936768500367971164203),(1573,95668317429913),(1574,846776247694762132),(1575,752189108969980052),(1576,4259869779082362584854504896625700583462051846),(1577,15705260229),(1578,1715926986922541101),(1579,93697912953314442981335090),(1580,6973553838894898053144),(1581,37887541377321827859103476480848560132),(1583,117659959255191),(1585,7084401007450525270044),(1586,38385793097221178055172116),(1587,1139548708125474840),(1588,16980508824),(1589,1053962173263740972),(1590,34896853230242715430960374287311592325429187485702),(1591,846777897163399315),(1592,1108010317802823830),(1593,9297974263098257735804),(1594,846777897163530403),(1595,1819515279467397166),(1596,14094073989),(1597,2875675),(1598,6678464537692285845532),(1599,1053962173263904832),(1600,1053962173263806516),(1601,139104127500388),(1602,139104127500332),(1603,117657945514008),(1605,139103925878838),(1606,1008892082800304153),(1607,131953946157188),(1609,1612349146718330947),(1610,119688341966159519812812806),(1611,4685765761137155244052),(1612,169878909075504),(1613,11806488200064876650521),(1614,1720444882952659003),(1615,6936804533563640979589),(1616,8412530533263460368412),(1617,1860125193092489266),(1618,208915598516269),(1619,115463853326514027334213663),(1620,1126024166086426726),(1621,14462679751585358856222),(1622,141304223744064),(1623,828759099600830609),(1624,139104126533676),(1625,1139514621720625180),(1627,869298094457921684),(1628,1139514621720789020),(1629,1860088912900251715),(1630,9224484556820459643050),(1631,1441205211435089949),(1632,11585104751532957933594),(1633,75565907353110007013286051),(1634,1139548708125704244),(1635,1139541008322428956),(1636,869298635421351964),(1637,13208945208903181590626),(1638,1139541012483932224),(1639,1441205211435089945),(1640,1135035763589218428),(1641,1008909132881756256),(1642,119686534126683053747281926),(1643,1396149973305188374),(1644,113946866880870097915125784),(1645,99517815881782),(1646,8264956585624875040796),(1647,9445872482560438042777),(1648,1157550457016320096),(1649,1720444884026351671),(1651,828750302635278481),(1652,386269332112014665571836854288),(1653,9445881518900375281886),(1654,77380144857966264442216645),(1656,9334881263696174563356),(1657,1148519072331612335),(1658,77380144655275690485457056),(1659,4686036004052832501796),(1661,7121294495048188510236),(1662,15235317908),(1663,77076142303916706933153812),(1664,127558718095508),(1665,842272647731773593),(1667,1720513054888542270),(1669,77077913394031764634935397),(1671,16846004372),(1672,75564985015906321535549584),(1673,963870387829194903),(1674,633883637721706630220229042322),(1675,100066363891861),(1676,102816686710957),(1677,11437553318590417379350),(1678,9408695264887715373203),(1679,75564874330933331781591194),(1680,1441221706257014815),(1681,1441205211435032607),(1682,5192928283521619301015012877607013),(1683,9445872508948784300090),(1684,633902378359595188228338483302),(1685,15237762763203378167878),(1686,837769047567384634),(1687,9076761955202818662552),(1688,12986944728737795022877),(1689,117659287257113),(1690,1062977070777409669),(1691,9076667381809868628134),(1692,9445881516146025439334),(1693,77380661380286385160061030),(1694,1396207697866973237),(1695,819742003801809045),(1696,74356870952116174965637269),(1697,869295345544568996),(1698,882806694182420633),(1699,4686036004053637849120),(1701,77380661420846272885555302),(1702,16980467941),(1703,891820489164595336),(1704,1387164214258737197),(1705,983017482207241834319828893702),(1706,435579043897361967706576557386363226685446),(1707,25502392411),(1708,16577495188),(1709,16107880473),(1710,125906430853253),(1711,139103925960768),(1712,3210012722242485723161),(1713,767592948843667946359604264982),(1714,208915598762029),(1715,1153054011731607728),(1716,7646782886665987351421507783270406),(1718,1153054011731837104),(1720,5192928283521803781966551741956288),(1721,1044936280432214169),(1722,846776246755074196),(1723,5192928283521619292007263867723929),(1724,8892375584756573978788),(1725,91882088771732427979923472),(1726,128657894121568),(1727,107605762027317709607706660),(1728,107605761608481292780216356),(1730,1135006622973837436),(1731,13208337187768711389231),(1733,1603411766384828452),(1734,933444572316526791981420437510),(1735,881511234799957225465979371524),(1737,828749752879448200),(1739,238048227270692),(1741,767606847874486693312988381202),(1743,824246703410585736),(1745,982944340424173133789904551940),(1748,131403183644839),(1750,77378373745326615895941265),(1751,1144013822228578430),(1752,9371792767341615685758),(1753,6789226073525174083732),(1754,828761849185075237),(1755,1062977070777794708),(1757,63474066329023183728713826),(1758,9224480046622017282231),(1762,9076626847213796245663),(1763,27985420396),(1767,1107988325019869359),(1769,1044941228771410065),(1770,15839617253),(1771,8560118013149794566307),(1772,1112518865903722660),(1773,64684320570944889342279825),(1774,20737663084),(1775,9445818460807466713233),(1777,1044943976006819976),(1778,15369650324),(1779,619035913036677177452637946002),(1784,1112518866104737967),(1785,1062977070777917636),(1786,28992053370),(1787,815240603197677592),(1788,1085497816955330684),(1790,138001259855996),(1792,208915598712909),(1793,8412535022569436749887),(1795,846777897163325573),(1796,6936818041063988297868),(1797,579423948211462644590083014808),(1798,1387138925356883993),(1799,1085496718383685796),(1800,819754649057902646),(1801,8670825501939333456026),(1803,75566534564927061634728111),(1806,20738695293),(1807,1391682112235282477),(1809,1058449279075770522),(1811,9408947495604309156015),(1812,9408947495604309090479),(1813,846779546632364180),(1814,229256563433492),(1815,1044961021390069924),(1816,1153060609606656188),(1817,14094147717),(1820,27985420347),(1821,25301065787),(1822,1044961022799618244),(1823,8389492840),(1824,68726725337189),(1825,1053965472738410592),(1826,132506520928420),(1827,1053962173935091798),(1828,140204578832588),(1830,117658213384217),(1831,9224480046622352752787),(1832,1144053409278165118),(1833,139654957187198),(1834,8634121187518869880996),(1835,15704490012),(1837,1148520721598955670),(1840,4686035974915774193689),(1842,968374536876777616),(1845,9445881518898898723006),(1847,117659824562228),(1848,5172633493308538213648956292317342),(1850,95668116070537),(1851,117660629868608),(1852,1148518522240049296),(1855,1153060608666984621),(1856,779212906025877637),(1857,1053967671761666148),(1860,1053962173263577112),(1862,1153061708313092311),(1869,62642343948474401817282578744437284870),(1870,9298028311789867204636),(1871,37782695350064707480772614),(1872,4686035998006323953693),(1877,8892398119796603650144),(1878,119686534126683053747314694),(1879,1026922973514604573),(1880,76473450488750592482508852),(1881,56826413320329801267052684),(1882,6789185531782209126533),(1883,6789108968389319229585),(1884,963869837133758550),(1886,1139514622123343916),(1887,6899911046515062464662),(1888,1044943976275181701),(1889,1008905833407463520),(1890,6789226074625692434568),(1891,6789181033131055235208),(1892,1765480330611736622),(1894,2398355982999265452057),(1895,8744738593318530015318),(1896,95118293106821),(1897,9335160511064274591922),(1899,7932928714643803938964),(1901,5071211538142782201186124253585570),(1902,132506520780998),(1903,16174858385),(1904,864794494696104000),(1905,56826302738944000586186780),(1906,6936804533561963200556),(1907,16107880545),(1908,125358687682657),(1909,15369552008),(1911,15369552025),(1914,63474066329023183728730213),(1915,102815948316819),(1916,729669461498568728),(1917,9335160516012076916899),(1918,27649876090),(1919,1080952981279645842),(1922,1112518865903722669),(1927,846777897163456669),(1929,131953543364757),(1930,4686035998006323896349),(1931,76169263440255200909238396),(1932,1008895387510153312),(1934,9076856556085707235506),(1936,4685765761137155219481),(1937,1008905833206161504),(1939,102816485245085),(1941,123315045777652445849600045),(1942,1085495068914720932),(1943,169335864074260),(1947,851283137400242204),(1948,169334790348853),(1949,851283138406875164),(1950,539803519245128170964003504172),(1951,76472896987335993173926066),(1954,132503299268761),(1955,896315288739037236),(1957,1069653040283426434609891483710),(1960,176480005300244),(1961,9224480051020600803506),(1963,76171108303832445361135717),(1964,8264979114614571147327),(1966,9372085500767638888574),(1968,9076653868811761893542),(1969,6936804533563976466476),(1972,102266795630643),(1974,1153054011597127825),(1976,1148553159608295574),(1979,9445818460807466950832),(1980,68723436593172),(1982,16175112365),(1984,7140274776597630147004231328202782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2463453 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd962bb806106e9 0xdd62e5857514d1 0x29d43e48d5d1009 0x25b41c085df0fab) (w 0x42c087836506ea 0x184527480b8152 0x6c4058381101b 0x9c08988eb12ea)) (q (w 0x1392413c8b501fa 0x213e22984d30cb6 0x6c1c088270fa9 0x9c08985df11d6) (w 0x1846cf47d581fa 0x44c00d87d50392 0x1f5607e88eb004e 0x240c61480cb0675))) (q (q (w 0x25bc3bd8ad316e2 0x2aa41ba88150ace 0xe0440587d512da 0x9c08989750036) (w 0x22d405480fd11d6 0x36a424b8e70804f 0x171c46840fd83ee 0x2f6c4584113804e)) (q (w 0x234400d822b0677 0x80c19d47d5804e 0x1f544b686071646 0x1b2440787d10036) (w 0x2a44ba86a5116a 0x1b2440787fb1486 0xcee05489750d4a 0xc7c48183e50319)))) (q (q (q (w 0x2a401388d10616 0x4bc207418d916a 0x202419d857d031a 0x44c47584e70d92) (w 0x9c46889750d4a 0x2c2c2ec418d8152 0x2fb421583a5051e 0xd3c512800f0842)) (q (w 0x3bc13f840f0282 0x6c1c386c30aee 0x2a40ae802711a2 0x25b213fc061031a) (w 0x22d4101822b0fa6 0xa3e054802711a2 0x9fc14780db0931 0x44c00d838700c2))) (q (q (w 0x23444ba818d01de 0x17744b8418d804e 0xa2c5088ec284ff 0x63444b83b9070e) (w 0x63601388d10036 0x2744145c6cd0151 0x358a210c77f0677 0x4f46c980fb168a)) (q (w 0x1a844b885c900c2 0x1b1c33c833b0ff2 0xe8a19dc0a90712 0x3b0c09780c501fa) (w 0x1064136826b07a6 0x5046c981ab168a 0x18435e831f027a 0x172c2c78e9f1206))))) (q (q (q (q (w 0x1fec35089710b92 0xcec40a880f136e 0x2a44a488491232 0xe240c6811311d6) (w 0x3f6210802711a2 0x91456b89f90121 0x1bfc181826b1302 0x17242e5897100c2)) (q (w 0x10860ec8be28677 0x1841c4857704d5 0x112c5c947d3848a 0x15d459185930406) (w 0x364c5f68a750fa6 0x1f441c480610282 0xe2407e833b101e 0xa2c01388d1031a))) (q (q (w 0x2d14333869481fb 0x1684136802b12e2 0x94c02a827f0b46 0xd44347868b0642) (w 0xe240c681130456 0x3f2015c02711a2 0x2a4015896d0c0e 0x9c46880ef116a)) (q (w 0x3f679183508057 0x1a842e58d0b1659 0x1fec51f81171666 0x25b4129893f0a1e) (w 0x11546298443101e 0x289427286cd08a6 0xac36189ad09a6 0x3c8c054815d12e2)))) (q (q (q (w 0x94a089c02711a2 0xe1407e868f132a 0x9c468822b0bba 0xff408e418d92e2) (w 0x1a5c61e8f7107f2 0x19c437484f484ff 0xfe41fe8b33023a 0x2cd208ec6970dfe)) (q (w 0x25c437f85551666 0x13c43ec84a68517 0x18d435186cb13a2 0x47414586f10dde) (w 0x12ac4a885cb0aea 0x1a5c13f85350986 0xac36189ad09a6 0x44c00780a902ba))) (q (q (w 0xd4208ec9710dfe 0x9fe1908219070a 0xa2e2bf82411589 0x121a08ec11d12d9) (w 0x1a9445a84a78b96 0x13ec6bc450f8152 0x143c2d1c2190482 0x23444b6811d12ea)) (q (w 0x4760898971004e 0x3912287c6a51349 0x44c08e82210af6 0x44e01388d112e2) (w 0x23442ee8afb0319 0x25b42ff8971004e 0x44c05488b50c0e 0xe1413f85528227)))))) (q (q (q (q (q (w 0x44c44b80f50772 0x6da089c02711a2 0x47637f8e270942 0x173a0c6c5671a6d) (w 0xac58b41b78456 0x1b0c12380288443 0x21dc08989190152 0x128611089750056)) (q (w 0x1b0c791823f0051 0x9c468802b10ee 0x199e05481131232 0x2a436187dd0051) (w 0xac43b81131232 0xa323e9c02711a2 0xc741bd86071b6a 0x199c3e9802912da))) (q (q (w 0x246405486c3116a 0x234401588770226 0xd42333c4a1004e 0x129a3e9c31d06f6) (w 0x1a3c60b44a78d4a 0x25c414787d59c8a 0x199c4ba84a712da 0x22d401388d10942)) (q (w 0x1f544b8428f8152 0x128601388d10456 0x240c18e837b07d1 0x26944ba86ab0052) (w 0x25b430385cb094e 0xac43b88b50942 0x2a436181131232 0x1286147802711a2)))) (q (q (q (w 0x882333c22112e9 0x100c7b042218942 0x8844ba858f0052 0x128414780a90d86) (w 0x246401388d1063e 0x88601588770226 0xa3e36180ff0051 0x154a333c4a10ccd)) (q (w 0xa2c147837b079a 0x128411086670052 0x21dc4b881131232 0x1b0c01388d10056) (w 0x17c3b440278152 0x2db2015cdc516d2 0x3d64089c6ab1842 0x88605488971206))) (q (q (w 0xac43a9806302c9 0x50c20c82f70f22 0x31141d083d315ea 0x1af40658f2304fa) (w 0x323418f83ad1742 0x18e0138223112e 0x3f411f802b16c9 0x88418e837b0d32)) (q (w 0xae013822300c6 0x3f44d68adf12e1 0x88c092831d06f6 0x98410e4063804e) (w 0x2e842ff896d1e46 0x8846a38c251a32 0x3234092806311d6 0x25d401382230152))))) (q (q (q (q (w 0x2cbc4b6402b8056 0x3447bc80a880c7 0x3f644b802b11a2 0x1b1c2ff841f00c5) (w 0x19e43a4899b13a2 0x2a464689ff025a 0x225c01588d101a2 0xba473289ac80c7)) (q (w 0x12c2bb826705ee 0x49401380fb00c6 0x17242e64063848e 0x25d461b86a1135a) (w 0x50e05481251cb6 0x201408c84ff12c1 0x214c0a18063044a 0x9c12380fd1206))) (q (q (w 0x265c04b8bb280c7 0x1e4c2e1841d01f6 0xf741ed89ab09a6 0x23ac76689b9135a) (w 0xa4c4a4884900c6 0x3446468125004e 0x18e44b802b11a2 0x1dec07ec41f1349)) (q (w 0x1a843a688030cf2 0x25c208cc0d10b96 0x4644b680271efa 0x225c01588d100c6) (w 0x89c235402b8152 0xac031c971004e 0xac42f88d7c8287 0x94c0b2c06d04b2)))) (q (q (q (w 0x88601383c31342 0xe3a0b2c165004d 0x1e1413783291eb2 0x2aec40482b3100a) (w 0x1aac6be8aa30c26 0x2a41858cd31206 0x9c4b882f902ca 0x271c42042538056)) (q (w 0x45440488eb1eb2 0x240c04880fb1546 0x1ac0b884d7147e 0x3c64402828104f6) (w 0x184c55d82b30576 0x45601380a91afa 0x9864758f591045 0x1c64147cef71009))) (q (q (w 0x94c08a446b804e 0xbe411088d102ca 0x456015802712e2 0x1184719864d1239) (w 0x26b42e485cb09a6 0x240c1308e3b0d42 0x25b405481150766 0xbe411088d10286)) (q (w 0x494015802712e2 0x26b42e5864c822b 0x240c1308e3b0d42 0x89440288d108d6) (w 0x25b408a82170446 0x2a4092802b0286 0xca44a3402b804e 0x50e3ba8b28822b))))))) (q (q (q (q (q (q (w 0x9c101822311a2 0x35ca0b2c0a91206 0xb6c12542218bc2 0x98617c822084a7) (w 0xac43b8165004e 0x9844b8446b92e2 0x12860158877004e 0x25c4326cf7d12d9)) (q (w 0x23ac74f86678b96 0x212425086a10706 0x59448180271292 0x59601588770152) (w 0x23444758f591d35 0x59423583890706 0x21dc4a4892d1092 0x2a448186ab0056))) (q (q (w 0x11ae0858ae282cb 0x18413582350bf5 0x2d0c3b885c9138e 0x11ac475830d1712) (w 0x80c10b8225100a 0x21dc00d8165004e 0xbe411084130056 0x11ae0158877004e)) (q (w 0xf6c05880010c71 0x2a341af85af1056 0x8244e387d713a2 0x1d343fb87f9003a) (w 0x172c2ba86a11686 0x24c4cb4001861a 0x312c0cd841d03c6 0x26ac3c98c570356)))) (q (q (q (w 0x9c14989491092 0x63c01588770826 0x2a341ed830d06be 0xb7406b44a1846a) (w 0x17ee5c48209003a 0x24c048819b18ad 0x12845c4801d18b6 0xd7c0c783db0162)) (q (w 0x4122830d151a 0x6c36e896d046a 0x2a4209802b10ee 0x63e0658849125a) (w 0xbfc62781a50121 0x274416e88971896 0x32c0c7877f1336 0x412280271292))) (q (q (w 0x11ac1c188eb046a 0xac43b801b0dba 0x212449680a90826 0xdac250418f92da) (w 0x63c19b8771138e 0xa2c1bb82450dea 0x212411a80010b1e 0x6c35e86dd125a)) (q (w 0xc3405481650826 0x25b4235838311d6 0x99a000c02b10ee 0x23220c7c5c900c2) (w 0x382433280911896 0x1b412c82671d66 0xecc68e880500aa 0x274416e88970e32))))) (q (q (q (q (w 0x200c3fc80cb0ef6 0x40c786a10e9a 0x5944a4892d1092 0x104c00d802705f2) (w 0xe0c475830d0152 0xac43b896d08d6 0x26dc006835c8003 0x1d343fb8803138e)) (q (w 0x3618686a11686 0x1dfc4cd89d105b9 0x8d417f8a8d112e 0xf4c57a800d031e) (w 0x252449688490002 0x6c01382f902ca 0xe0c47580a90826 0xac43b896d08d6))) (q (q (w 0x119455f86cc8003 0x203c26f80dd19fa 0x172c4d58377158a 0x93c5a18b89100a) (w 0x80c10b822504be 0x11ac1c188eb0002 0x2a401382f912da 0x104c01588770036)) (q (w 0x63e1138c088003 0xac43b8001004e 0xb761118d028003 0x21dc013800111a2) (w 0x64b881650056 0xc3c355881902f9 0x1e145078c6c8057 0x3de453e8809138e)))) (q (q (q (w 0x59618786ab1546 0x2b5c5b8897511d6 0x24b4424802b00d6 0xf4c01383bd0526) (w 0x31244d4402b8152 0x26ac3c2880f071e 0x3944ed82170ee2 0x1aac187802b0196)) (q (w 0x23441e982cd1206 0x2a45868133122a 0x24641de815d05ea 0x3de2072c0270002) (w 0x5f605481338196 0x172c166ce3b0d41 0x594475837f0bae 0x21244b886ff12ea))) (q (q (w 0x246417a8293125a 0xbfe05480270002 0x18e17f806312d9 0x5f403184290055) (w 0x3372031c0011232 0xe1412a815d18ea 0x9c0008919077a 0x234407a825482fb)) (q (w 0x9c000891900c6 0x276c065802a80c7 0x23441c787891356 0xb545c18439070a) (w 0x2a435582f504de 0x18c5c588eb062a 0x448c8027077a 0x172c37c402b87a6)))))) (q (q (q (q (q (w 0x1aac28782ff8ca2 0x49c4ed446b862a 0x20544e3877b06ba 0xacc2ff89a91012) (w 0xc54072887705ea 0xef40318b8b11d6 0xf4c0008919004e 0x2a4015817d11a2)) (q (w 0x25d431a8ce2824f 0x1ac1578ad70cda 0x15444ba42af804e 0x2c8c2358e4310ae) (w 0xadc2ff86250c26 0xbd44b885e1055e 0x26ec507822712da 0x136c1ae80fb0eee))) (q (q (w 0x1dc44e38b8512c2 0x5f446882031652 0xc541e980a90056 0xef40318b8b11d6) (w 0x39443b80011232 0x49c1128217100a 0xb5c336402b804e 0x89c30f85dd0566)) (q (w 0x24b44248164824f 0x23445c588eb0526 0xef40158bbb070a 0x448c8063004e) (w 0x1544721417d8152 0xacc276861312c2 0x1fbc2d8835f16be 0x172c2ba8235049e)))) (q (q (q (w 0xc5435585d905be 0x2e2c4758bbb0152 0x5f44ba86470b52 0x10d45c1812712da) (w 0xbd41de80630056 0x271c01380011232 0x97c5af42af8fae 0x1a5c2a88e430e86)) (q (w 0xabc13d89ad004e 0x2e0c2d48bbb01ca 0xef417a802b086a 0x25d40008919004e) (w 0x26a2072c06302fa 0x20242f0866d0bfe 0x10d45c1864701ca 0x18c01580a905ea))) (q (q (w 0x448c8027077a 0xae4b8817d12ea 0x18e01386131af9 0xbd40318259051d) (w 0x9c38c8919077a 0x4015890312e2 0xd744e386508057 0x30a453f80fb12da)) (q (w 0x448c802700b6 0x3d2a031c30d0152 0x1d343bd85c90996 0x2a443b80d11372) (w 0x18a072c8eb061a 0x1c2c47580e506d6 0xfcc1f68a8b12ea 0x2a436183d3084e))))) (q (q (q (q (w 0x9c000891905ea 0x9a031c02b112e 0x1a1c231417d8cce 0xd7c1968235073a) (w 0x118407d8a0b15da 0x17240be857d0b86 0x26b43a689c709a6 0x23ac4dc830d0ee2)) (q (w 0x10bc43b837f01a2 0xe9c17a80630e7a 0x225c0008919004e 0x3944b840638056) (w 0x25d41e983ed1516 0x18c3b18c11086a 0xe9c015889705ea 0x18e0008919004e))) (q (q (w 0x27fc0f0804b1bc5 0x170c23080fb032e 0x26b42e484d302fa 0x34418681ab0e9a) (w 0x23ac015889710ee 0x18453f40e580c6 0x1a842e5897112da 0x448c838b004e)) (q (w 0x12bc0028a7682fb 0xac17a83350406 0x448c83a7061a 0x1c2a12fc02704f2) (w 0x5f42ec85bf0b82 0xe6412f899b0ff2 0x2fb40ec842904f2 0x1b0c07287630392)))) (q (q (q (w 0x9c1d382f50152 0x23ac03180011232 0x1dec79782ba81cb 0x1a8428788030bfe) (w 0x1c2c53f896d0b96 0x246417a86c30dba 0x5f605480270002 0x22b427980c51641)) (q (w 0x5f44ba86ff15ee 0x28404e887701a2 0xac44b808303b2 0x10c419289ed1866) (w 0xe9c1bf82f507da 0x5f60008919004e 0x97e0cb81951541 0x244567867f0ea9))) (q (q (w 0xdfc0be825f03c2 0x18c07283ed064a 0x246401383a70056 0xe142a940638002) (w 0x9c1d3806311a2 0x25c2031c0011232 0x9c28785cb1d56 0xacc4ba80a90bfe)) (q (w 0x85c13e832b11c6 0xbd41d3806310a6 0x18e01380011232 0x27445948d570c65) (w 0x33c40187f90ef6 0x1a84302860101aa 0xc3c35589a50e9a 0xa4c1db851281cb)))))))) (q (q (q (q (q (q (q (w 0x3942e5840c82fb 0x2a44a4892d1092 0xac44b80011232 0x23444b880631206) (w 0x24641bf802702fa 0x29bc2a941e18002 0x246401383b7070a 0xbfc072425f8002)) (q (w 0x78447583150d56 0x240c4a4892d1092 0xac44b80a900c6 0x193412f88d112ea) (w 0x1382072c02712e2 0xa4413341e18d76 0x29604f80a5056a 0x127c31f8e4303c2))) (q (q (w 0x1d3c047866d1bb2 0x89c30f85dd184e 0x1bfc031802705ea 0x97e07280011232) (w 0x2940f084c31c85 0x23c33686750c7e 0x1bfc031802705ea 0x29607280011232)) (q (w 0x78617a83b71399 0x26b2052c5e10149 0x29434b82f50442 0x9c000891901ca) (w 0x9ec1c589ac84f7 0x448c80a50d2e 0x2c6c5cc40a581ca 0x17fc05486ab10ee)))) (q (q (q (w 0x2a41c582208153 0xbd456b81e111a2 0x18c481802b112e 0x29400089190dfe) (w 0x2fda052c0e5004e 0x9ee05280810106 0x99c2e585751995 0x17c26589810ce6)) (q (w 0x2e643b887d70bc2 0xe141c588d110ee 0x9c17a80a504f6 0x18c481802b112e) (w 0x39400089190dfe 0x2602052c25f12da 0x3dc213dcf6d1b16 0x26b408b8e430d2e))) (q (q (w 0x19d4048863f0986 0x9ec054808f0cda 0xac44b82f50bc2 0x39400089190dfe) (w 0x894402825f12da 0x2ca43bb89bb042e 0x80c013822311a2 0xae0318903014a)) (q (w 0xac1c5833b0d41 0x2344594899b0ff2 0x25b405282030446 0x9c000891904be) (w 0x25c407280631206 0xbdc17480908003 0xae07b81c0804f 0x1a3c22d8c190b49))))) (q (q (q (q (w 0x3c00380f880c7 0x23e2298a40800f 0x1392052c3a704e1 0x3df443140a988ca) (w 0x292443e82e510f2 0x1c7c4db87fb139e 0xc5c40a880f07c6 0x307475083e1097a)) (q (w 0x2084438886b10c2 0x6c2808a6b10da 0xa6c0b540e58002 0x3df468088630196) (w 0x26dc3ab8879139e 0xc5c40a8a4910fa 0x29ac4358c1d0372 0x1a8439285c90a02))) (q (q (w 0x45e10180010036 0x7062808c1d1101 0x70212fc50110c1 0x6c00087f913a2) (w 0x7044ee80e484e3 0x400d8271022e 0x45e425848481cb 0x9c600d82c50001)) (q (w 0x1cfa147c5010001 0x3be47448f791c46 0x139429080cb02f6 0x134c229853102de) (w 0x29220b7c0011322 0x2c5c0b788790572 0x6c072828f1102 0x394299887e81cb)))) (q (q (q (w 0xed4431416f8036 0x14e45a382e50736 0x1adc1e982c11da6 0x32fc4e783250d3e) (w 0x1dec557873f1a42 0x200c66c8d69136e 0x208443688791492 0x26442698b1710e2)) (q (w 0x15e44ce417b8002 0x2cdc0658615055f 0x21840bd845309ca 0x44c884d302de) (w 0x6c072887f1102 0x6e13880010a02 0x3942072c3e5145d 0x16b20b7ce310c32))) (q (q (w 0x382a0bdc4b3096e 0x2d0403a84d30a52 0xcc4292845308ce 0x9c614781250bba) (w 0x9c613884dd10e1 0x6a215ac3030c4d 0x6a60a785550222 0x255215cc50110e1)) (q (w 0x1f5c4f3427184e2 0x25342e5817b05af 0x2c6c19a427184e2 0x17fc30d820312b2) (w 0x15cc4aa8a291c8a 0x15d44a686770cf6 0x89c597427184e2 0x15f4230846285bf)))))) (q (q (q (q (q (w 0x3ec2e6894485ef 0xcee206895485ff 0x9c4201869d12a9 0x1a6a1b5c5270036) (w 0x1404101887100c2 0x15dc401877b1652 0xf9c5e0442784e2 0x14044a286f717aa)) (q (w 0x23f421384fd12aa 0x253400d86b106d6 0x9c412385270002 0x21c219dc2710676) (w 0x1e0428082350c4e 0x2554330830312ba 0x41388577096a 0xdae19d88e50a4e))) (q (q (w 0xeac38283030ec5 0xa3a213c95507cf 0x10a6438828f8a4e 0xdae1b588fd084e) (w 0x255434e84071689 0x1a7437b8d3a884f 0x9c400d842712aa 0xbfa213c52706d6)) (q (w 0x2a3442084fd046a 0xbfe138878f138e 0xbfc36a85331121 0x244c21388fd07aa) (w 0x15dc19d88e506d6 0xbfe293800104e2 0x4c00880090f19 0x147c39b80108677)))) (q (q (q (w 0x21c42298c3f0a5e 0x21429380010a02 0x2c0217fc2ff04e2 0x1c0c00d436b8c2a) (w 0x1c04000401b8dee 0x116e3818000884f 0x2232c5270001 0x75c00044678e12)) (q (w 0x74e0e9800083af 0x2235c5290001 0x14ac00044858dfa 0x12ce29680008943) (w 0x225bc5250001 0x152400044bd8a96 0x13762a7800089b7 0x226fc54d0001))) (q (q (w 0x15a400044e18aca 0x131e263800089e7 0x2264c4c90001 0x15b400044cd899a) (w 0x14962b580008a27 0x20eec1dd0001 0x15bc000451b8a36 0x147628e80008a4f)) (q (w 0x2294c5470001 0x72c00041cd839a 0x71e0e380008397 0x20efc1df0001) (w 0x15c400041db83b6 0x14ae2ae85568003 0x133a296c55d0ab1 0x157438844cf8aba))))) (q (q (q (q (w 0x14d62ae85348a8f 0x1c3a0f1c55d03c5 0x157438545498aba 0x6e382801a8a97) (w 0xa822a6c5dd183d 0x1bfc2d442a18106 0xe1bf80028a9f 0x5f2210c38b0841)) (q (w 0x178415a417d86f2 0x9361c0824c856b 0x329a08ec3f30239 0x1abc0f74185830a) (w 0x121e352848683df 0x24459985c10ce5 0x13940f98c468aa7 0xe1c52d84d306aa))) (q (q (w 0x21c451380ef16fa 0x1ec03c850109fa 0x120423f847900fa 0x232c23285578776) (w 0x314c272455985fe 0x157623084d30c7a 0x25142b2c4fd08c9 0x3bc28f855d0ad3)) (q (w 0x22214c95d0852 0x127e23a8473093e 0x15762bf824105ed 0x69428f852d08c9) (w 0x118426984f71402 0x21c227bc4290dba 0x13dc4a280ef09fe 0x15b634887648ad7)))) (q (q (q (w 0x314c50284a91331 0x139459e8ce908ca 0x1ec03c856d0a66 0x120423f847900fa) (w 0x244c27f88710a3e 0x13dc4a2856b0ab2 0x15f42b444298852 0x13dc2bb842889ef)) (q (w 0x10a417f88ca8853 0x10a6263867485ff 0x1b5227bc4fd1289 0x6e447e8563142a) (w 0xe2467488e50cc6 0x21c429980ef0112 0x1e425a84b10a02 0x11fc23c807d00f6))) (q (q (w 0xbfc13888cb0902 0x3ac5d644b18ad2 0x155c48944b58452 0xbfc13888cb0962) (w 0x1a5c25e8cea85ff 0xbfe17f84648963 0x15f42abc46109e1 0x2c022acc4d304e2)) (q (w 0xc6a2b4c55b010a 0x17fc4ae86a5178e 0x16ec542866b0de2 0x428d833b17de) (w 0x255425b84fb098e 0x359a2b5c2ff12b2 0xcec31f86f1150a 0x12dc26380010a36))))))) (q (q (q (q (q (q (w 0x207418d895d12aa 0x172c2ba817b0fb6 0x15ae17f856b129a 0x176c5a0851b0675) (w 0x15ac4aa84b708a6 0x15b61158e0e8ad7 0x15be17f8a650635 0xcee28484b70675)) (q (w 0x15ac22985db1682 0x15d40bd457192aa 0x5ec5a285d082f7 0x1fdc4ae87d709ba) (w 0x253426386a10ade 0x5ee4aa856b0ae2 0x11843da8c5308d9 0x15aa294c4c70a52))) (q (q (w 0x2b6418d433b8676 0xbe426e88af12ba 0xcec2dd8673168a 0x17242e58955098e) (w 0x253417f895902f6 0x25620bdc56b0ae2 0xbfe17f831b1036 0xbfc4ae848512a9)) (q (w 0xc843c6417b82f6 0x12ec43842ff8646 0x1e427e8501144e 0x11fc23c807d00f6) (w 0x39d218dc17b0902 0x170c16d84730222 0x13ec17b87c308c2 0x12ee280817a8677)))) (q (q (q (w 0x9c418dc31b1195 0x13f451384d30676 0x11e403e807b00f2 0x21c40bd848108fe) (w 0x314a19dc9550976 0x11843da84bb8a16 0x2bc4207456b8afa 0xbfe03082ff0712)) (q (w 0xbdc09782410f19 0xbfc46582710afa 0x289c43884550bc2 0x1ec03c84fd0a02) (w 0x120423f847900fa 0x1e64aa833b02f6 0x5ec15c845505fd 0x21c23084ba80f7))) (q (q (w 0x1a0403d88cb04e2 0x2f4606407b80f2 0x170c27d850917f2 0x9c42ac808708c2) (w 0x139434786870d02 0x1ec4aa831b0d1a 0x1e60bd84f700f2 0xd4203dc4c708d9)) (q (w 0x32ba03ec1351a2e 0x2d946e28b7114ea 0xdec18e8219047e 0x13240ef800082f7) (w 0xae625e84f084e3 0xbfe28b85190d25 0xc1a18dc511153d 0x1acc02e424d849a))))) (q (q (q (q (w 0x57407c43078bba 0xc1c367859e8677 0x1acc35a84590d0e 0x4c0048166860f) (w 0x262a207cc7f0022 0x1e410a4459848e 0x11e603c871e842b 0x1fa23fc0790f55)) (q (w 0x1e439c407f80f2 0x12ee03c87228903 0x1e1a27bc0790f59 0x1e464a451180f2) (w 0x146603c876c8a2f 0x3ab22acc0791aa9 0x1e46b4456f80f2 0x169603c885e8ae3))) (q (q (w 0x265a023c079008d 0x1e412d45a980f2 0x14e603c853884b7 0x33520c3c079030d) (w 0x1e40d745d780f2 0x186603c883c835f 0x3caa319c0791361 0x1e414b463d80f2)) (q (w 0x51603c8144852f 0x84a326c0791b19 0x1e474f421380f2 0x17ee03c85fa8ccb) (w 0x45a006c0790019 0x1e455b411780f2 0x199e38d847880f3 0x2eb2367ccf11181)))) (q (q (q (w 0x134c2ab46f98776 0x1bf629b85578afa 0x31ba083c58f020d 0x13ec29447018772) (w 0x134c2be846109e2 0x1c0e4b589870a53 0x1c2625b851b1249 0x3952385c4531682)) (q (w 0x7342a9470f9c1e 0x11622a9c46703be 0x2dc19b44598ace 0x3c42c683130fde) (w 0x16365a28672816f 0x1c4634b84bd0ddd 0x242214c5e10851 0x26414b42d585aa))) (q (q (w 0x200c4db894f0832 0xa5e18a86a107aa 0x11d238fc3bb15b9 0x181c1464723898e) (w 0x1ce62538be68e6f 0x24239ec3df1045 0x19c239fc1cd03be 0x1184285474396ba)) (q (w 0xb523a4c57d0a17 0xacc04e81998332 0xbe413242d58576 0x88c1bd824709f6) (w 0x1d4e1fe8a748e9f 0x51e0a381490c65 0x5265b881df0005 0x1d562f0830317dd)))))) (q (q (q (q (q (w 0x23b1c30506cd 0x28623b2c1cd09be 0x33b44b247698c0e 0x1261bb864f0092) (w 0x242327ca8b0735 0xf5400641d783ae 0x19c65a286708edb 0x271203dc5e100f5)) (q (w 0x1c6a3bac8d50216 0xaf40f485d7003a 0x106459489db019a 0x26dc3bd838f082e) (w 0xc3c3fb88030f0a 0x1e061068d8083d3 0xcf23c3c14d130d 0x95a010c021003e))) (q (q (w 0x1eca3c4c3890456 0x2fcc06d8321167a 0x1e361c480ef06a2 0x5044b584fd03b9) (w 0x1e346d78a33021a 0x1eae03080ef0712 0x261c53384fb17dd 0x149c4c4876905c2)) (q (w 0x78c232851b0a26 0x112c0d581770542 0x28cc08484e50282 0x3bc1c48bf300c2) (w 0x22fc6d782030922 0x1e244be878d0446 0x3b22084c7ab1246 0x91c3cd44918a22)))) (q (q (q (w 0x914565476989f6 0x50415080908f13 0x178426384768f1b 0x36bc06f8b908f57) (w 0xee41c2870114de 0x1c062338cf481bf 0x1b323d6c467130d 0x12ec4a08d570c7a)) (q (w 0x172c4be463d90ba 0x13fc3818c170fab 0x203c3ecc7fb0d42 0x160c55882e50c7a) (w 0x220428081b3083a 0x1e4a31ec8f50212 0x2204280863d0fb2 0x36c460d463d8212))) (q (q (w 0x18f44c447d98762 0x346445088bf0fb2 0x22023edcb79063e 0x2282089c3d50226) (w 0x1404089880588d6 0x2434084880b9102 0x22023edc8f50fb6 0x262440cc109051e)) (q (w 0x26223edc9230fb6 0x206e4408113051e 0x394c28f82871345 0x330c35f8924903b) (w 0x140445f84b70a36 0x243440e89890c7a 0x3dc45080b91036 0xd041a480f501c6))))) (q (q (q (q (w 0xd0647a81091102 0x2204280863d1009 0x2e6c36d43498212 0x262457583b11ca6) (w 0xc7c3d788bf0692 0x206440589888693 0x4241a08349121a 0xd063ed892311ea)) (q (w 0xebc45f863d1141 0x12ba1a4c31f075a 0x11a43d944af84fa 0x1f6e5088a6f1b5e) (w 0x202e263851b0ea9 0x261c40cc8810a02 0x2d8a1a0c1090682 0x42444083410a02))) (q (q (w 0x1eb4491481b9312 0x42444081b3036a 0x6f423541b58682 0x6d445080df1246) (w 0x2e9206fc1091102 0x1eca0dac3d5062a 0x88c3df8093095e 0x18f445f85a90056)) (q (w 0xf6c170831f0692 0x2db42c1841d121a 0x23d442e88a10226 0x206c084888101be) (w 0x1b0c2a4846a81bf 0xd261a084131036 0x1c0c45f8f7d0fa9 0xc7c350863d09fe)))) (q (q (q (w 0x44c3c9890d0ff6 0x1c341a488a101be 0x42444084130a92 0x206c361834111ea) (w 0x220428087ac81bf 0x4241a080df1246 0x44e0848b8081bf 0xd0623381091031)) (q (w 0x1a7c5b88c011719 0x44c1a089868693 0x37143c341139246 0xc7427f896b0d3e) (w 0x38c05c823f06f6 0x42444087d301ee 0x2ea21a0c0df0226 0xdec146824716de))) (q (q (w 0x80c084888101be 0x88c45f86071b5e 0xd061a0822b12fa 0x262439584c50171) (w 0x220408980df0682 0x26d45e144af8212 0xc742b38993095e 0xd044c487d90826)) (q (w 0x12be08980df06f6 0xb8413285e1130d 0x22840d985cb0f2e 0x12bc1a089891eba) (w 0x8fc1bd87db0696 0x220407b80e30172 0x12be06f81130212 0x12bc3e984c51b5d))))))))) (q (q (q (q (q (q (q (q (w 0x42406f83411312 0x2e45798986895f 0x25f43ee80f701c6 0x44c1a08989095e) (w 0x37e084888101be 0x2d1401388170611 0x260c6e284d705a2 0x24d422c855b07ea)) (q (w 0x2a62084c567048e 0x12fc43941138bbe 0x2492168c3ed1662 0x1ee2184c5210a62) (w 0x23d4440834180c2 0xcf418680cb01a2 0x261c1468ddd066a 0x21bc2e585b287eb))) (q (q (w 0x1fec44086a10706 0xc3440780d111ea 0xcd453d833d121a 0x1e3222cc9871652) (w 0x17042ec44af8f12 0x106404883d304f2 0x12fe17c81ab0542 0x4344b584fd0e11)) (q (w 0xe2c49184bf0272 0x172443d886f095e 0x18458880dd0d42 0x12fe27f8702895f) (w 0x172c25788810382 0x1e4c40787f90d42 0x261c22c89ab1336 0x7061fa8607117e)))) (q (q (q (w 0x18417b8ba91101 0x90612089eb0afe 0x11cc27e846112d5 0x116602c84550f56) (w 0x25f2120c2f90481 0x26e40678f7d0bf6 0x1dec45f894110ba 0x1a843fc89d11006)) (q (w 0x9b41018a7a895f 0x18425788f50706 0x22fc17c85e1024a 0x1fe44e888030ef6) (w 0x3f44be426d8d42 0x34419b8f7d0cf2 0x200c3bd826d1102 0x2ea207ec8bf0d42))) (q (q (w 0x25f42e585010a52 0x21bc221426d9efa 0x16e404884731672 0x914030866d1eda) (w 0x13162dc866e895f 0x12bc2a484c708ea 0xaa449544af80c2 0x28fc0488411026a)) (q (w 0x24bc3ad80dd10de 0x24ea154c6c10f66 0xaa422a87ab120e 0x9142578625124a) (w 0x21ec429822104ce 0xaa6030869b05f2 0x1046106860707e9 0x23d433282a91219))))) (q (q (q (q (w 0x172c44080610d36 0x217407e85e104da 0x80c20989890526 0x3f64c483f5130e) (w 0x45c18980cf0e99 0x1a843fc89d11aae 0x181430081178b22 0xaa64e88a7a84db)) (q (w 0x12be40187f90ef6 0x70422c82410f65 0x12bc35085c90b96 0x3f44c3826d0383) (w 0x250442e8411117e 0x70445f40fd9312 0x181408b89870822 0x10444a0885d0c02))) (q (q (w 0x220428084be822f 0x38fc2e485cb1162 0x45c1fa820305ea 0x248a08bc411117e) (w 0x3f6361811701fa 0x23d427e808912d5 0x70600d8546822f 0x122a120c0df11b5)) (q (w 0x8344de43f5810a 0x26d40b786da8823 0x11661918e4e82df 0x6361bf82470319) (w 0xd7a245c4671475 0x181c208435f8b2e 0x12fe23381488823 0xc0c25f84670861)))) (q (q (q (w 0x29d421844bf86fe 0x1c1c0018149039a 0x6c117414986fe 0x119c0ee8436839b) (w 0x1fd45e2886a8b07 0x94a2cbc0ef01ee 0xf9c46b425395aa 0xe141c4886a8b67)) (q (w 0x21942d988c48bf7 0x18963088b368b67 0x2fa31ec0850b41 0x3ec09e40bf8182) (w 0x1c0e1778bec8183 0x318a384ccfb11ed 0x2dca384c709074a 0x131c335470d874a))) (q (q (w 0x1e1e61b87248eb7 0x1e3627e8465113e 0x11aa3d6c5df1a01 0x133454547b389fa) (w 0x1f6638d856e8fab 0x354419a862112f1 0x11944c24621861a 0xf7c68d84eb177a)) (q (w 0x13f43b88a0f138e 0xafc04c85a88fb7 0x2a3408184170832 0x1e4c3b889c71082) (w 0x11441cf48179356 0x37477f48198b92 0x16fc13c85d89037 0x76c0e58091004e)))))) (q (q (q (q (q (w 0x89464782a68b7f 0x1a4459e8c8e854f 0x206c40c88528bb3 0x317c030881d8272) (w 0x10741e981ab1a3e 0x176435e82e1082e 0x2bd440c85be8bb3 0x18462f881d03b6)) (q (w 0x16fc62b8266904f 0x214c1e9881b054e 0x17241868819102e 0x209c2ec86bd00c2) (w 0x1dc44e38aa31212 0x21544d5880f0f26 0x13fc43e87db130e 0x266c3fc84fd0d42))) (q (q (w 0x26141ab88bb09ce 0x1732153c4fd08ca 0xe7a2dfc5c9073e 0x2fa42de85f31586) (w 0x26d4250851d0dd6 0x16a2250c9870b92 0x106404982bf0306 0x2bd44208a8d082e)) (q (w 0x2424351871107a6 0x12844c28aa30d92 0x1dc44e388bb10aa 0x1a844d5880f0f26) (w 0x12f434b899b0ff2 0x12861538967130e 0x29da28ec4d313c9 0xe8c1d980c5033a)))) (q (q (q (w 0x17dc22b8c8f0736 0x2fa2062c2df044e 0x6763a4846117f2 0x1bd4062839f0b7a) (w 0x147407d835d07a6 0x259c34b85c9061a 0x1b2448485ff0d46 0x2d8c4c28aa30d9a)) (q (w 0x1dc44e388bb0942 0x1fe435089ab101e 0x259c4c384bd1336 0x3ec5ce40c5854e) (w 0x31c2250c23508af 0x259c1138ac31bb2 0x15f41fa45bd8b92 0x8d42e486350b56))) (q (q (w 0x26144df85bc87eb 0x1b8437286a50a6e 0x3ec11a85bf07ea 0x3141ef8d1b169a) (w 0x1dc450789c71176 0x1fe435082a712ce 0x206c27240c59336 0x87e2ce8453043e)) (q (w 0x44400a802713d5 0x170c09780611672 0x87c1cf857d08c2 0x314280887d09a6) (w 0xa9c4b386a10b92 0x31645d899b0ff2 0x21f20cec0870339 0x132400a8501021a))))) (q (q (q (q (w 0x17c239847508aa 0xbdc3e182db0122 0x170c27881a5033a 0xe7c2ae84610afa) (w 0xa9e269821f8b92 0x13921fac2bf0b51 0x1a4464784551e72 0x3a0477b801489e3)) (q (w 0x26e419a80cb0406 0x14cc4c245bd861a 0x48c0d183a28b7f 0x2fa440e828118be) (w 0x1a4267851b0a26 0xaac01c84771086 0xe62e4800508aa 0xce451b86cd1309))) (q (q (w 0x13f426484750b6e 0x11e2034c77f13a2 0x2e74546810307b6 0x914048809300d2) (w 0x21bc0138267046a 0x13c401c801509ae 0x33c101859101e2 0x22744dc83350196)) (q (w 0x13fc43e80610b7a 0x24e442a835710a6 0x25e406288bb061a 0xa9c4b3839f0b92) (w 0x26142b289668073 0xe448488550cca 0x22ea01cc39f054e 0x20bc02e40698c5a)))) (q (q (q (w 0xf7c5b189cf05c2 0xc3419a800d0406 0x22ec3508803136e 0xe43b6890900d2) (w 0x1a606288551272 0x1a419cc5331139 0xe640a7802680d3 0x14845f482810562)) (q (w 0x347400a806d0a62 0x38fa23ac7190766 0x11d444e84f184da 0x344c3820307a6) (w 0x1a44c28c37066a 0xe4350876d1212 0xc3449c885512f2 0x21f201cc0c51176))) (q (q (w 0x31470680699812 0x144e44e80390406 0x16de38c8ef7185d 0x30dc1e98475130d) (w 0x16dc2e486a1001a 0x261401c893910aa 0x80c28988bb0a66 0x1db42e48d008a27)) (q (w 0x215410185131212 0xe606580391272 0x2e22289c5bf1139 0xe419b45b7818a) (w 0xe6062830d0b6e 0x31617282e308f1 0x521e5c2930795 0x24222dbc21b045a))))))) (q (q (q (q (q (q (w 0x2fa400a8aa31c46 0x146c59f84b714ee 0x118408881f512f2 0xf445008c0509ea) (w 0x104c36183310526 0x30744c345bd89a6 0x16f62de86970b7f 0x7d403a8eef12f1)) (q (w 0x2e7c58045cd8072 0x25e22ecc55b010a 0x17342ec85f793c2 0x16f601c830d0b7a) (w 0x17342ec830d0bed 0x12f42df45cd8072 0x18822dec5bd0b9a 0xe42de88150ef6))) (q (q (w 0xa8c0b1841c8b7b 0x2f7c10182e11506 0x1dd434d826b12f2 0x20640308383048e) (w 0x20543b5877b136e 0x203c3fd86a10b92 0x89410b801482c7 0x1841c1869b106e)) (q (w 0x111a151c5c91032 0xa8c45d45bf89ae 0x203c3fd86a102c6 0x58e2de88f1113a) (w 0x29ea2e6c81b19f9 0x1a84401877b09e2 0x13c40c7897889e3 0x24e442a88bb0546)))) (q (q (q (w 0x58c2de88f1113a 0x3bbc03a8774831f 0xda151c0610112 0x261c12389090806) (w 0x2f7c55481f51352 0x63c1c182a312f2 0x11ac2de88f102c6 0x58e0e58090806f)) (q (w 0x82c319418f83b6 0x15e425b8ae48397 0x80c28d81130f5a 0x3440ae8331067a) (w 0xdc43e811912f2 0x2b942ff8b3a8b7b 0x134c27284b70d9a 0x13fc4b3851b08a6))) (q (q (w 0x25e42de89ab101e 0xdc43e83310232 0x9442e745bd82ba 0x118410f8eeb108e) (w 0x13fc4b384d30afa 0x64306421f8d42 0x3ec20f829d025a 0xc2c33c81890d8e)) (q (w 0xcdc1e988f103d6 0x107470680cd067a 0x1dec39789d116da 0x87c40187f9136e) (w 0x215406881b30b7a 0x6601b887d1272 0x6600c846b1139 0x80c00c850100d1))))) (q (q (q (q (w 0x17244278966806f 0x266c3fc86a109fa 0x64280833510fa 0xa8c5ad4037806e) (w 0xdc18688f10032 0x13f41538966806f 0xdc00c80698d42 0x227413686cc8033)) (q (w 0x23c4101840308ea 0xe419a89871212 0x19e435286ab1176 0x1dec4e886c9134e) (w 0x25e400c88030ff2 0x6649c8855006e 0x2cf400a40378a26 0x24c73c86910652))) (q (q (w 0x261c2d482030cbe 0x15c41eb8b2910fa 0x1dec49c88551732 0xb04170803911e2) (w 0x26dc01b8cbf139e 0x30cc02e41899006 0xf4c0c48909076a 0xe44788037197e)) (q (w 0x26dc00c89851176 0x363c3c040379006 0x1c8443e879f1772 0x273c06a80d105c2) (w 0x29cc4db893910aa 0x19ec541820d0ff2 0x23c44f883130622 0x200c3bd80371aa2)))) (q (q (q (w 0x644c2833912f2 0x23c1b5403780d2 0x140443e8b3d00ba 0x261401b896709a6) (w 0xe627e85c90032 0x80c5a182a311e1 0x177c01c80370b3a 0xde280887d006e)) (q (w 0x6600c898508ca 0xe627e85b512cd 0x1ff2034c53f1111 0x1424295418981da) (w 0x87e27e870683d7 0x29d2128c0ed0fc9 0xa9e1c184371b3e 0x9420a2c2730289))) (q (q (w 0x2fb409b425181ba 0x42c06e83831502 0xe0c0ee8be4826f 0xa9a19cc5e10072) (w 0x7742648b710a4a 0xd942da807508de 0xe62f083390072 0x367c5368a7515a9)) (q (w 0x18ec5f683831672 0xd940448075026e 0x126a01cc0610072 0x1e045918311016a) (w 0x1dec10689f513e2 0x1a843fc8a731006 0x8344fa8a67003e 0x4de1938e78816b)))))) (q (q (q (q (q (w 0x242153c2e91d89 0x33020aac15515c2 0x4fa174c6af07b2 0x1a0c1b843398542) (w 0x55404880c90802 0x242064c32915c2 0x1f920aacae10802 0x4de02a805b026e)) (q (w 0x5fe3f2825102fd 0x32c4ed81551201 0x6ac09f813b00b6 0x5fc54383d30832) (w 0x57c4ed41558706 0x1fdc3c2895705d2 0x57e401877b136e 0x1f621b2c3831869))) (q (q (w 0x19e4189820b0c6e 0xd940658337067a 0x1f221b2c1e50356 0x6429c89630bba) (w 0xb8417282e307c6 0x22cc1b287970832 0x24a44228383174e 0x1dec4db87f7141e)) (q (w 0x1a840af89011006 0x98c6238d5885c7 0x24417082431b9e 0x5040d582a10f2e) (w 0xb8c3f2825100aa 0x26dc1c18155021e 0x57c48088030ef6 0x3220aac96b0d42)))) (q (q (q (w 0x37458c813d0142 0x24041c181550216 0x5564b586a102be 0x3ad40488ebf0fc9) (w 0x2b8457e80e91d6e 0x3afc0bf42e38706 0x4ec02d80c903c6 0xb8c01c8383027a)) (q (w 0x4ec02d81628193 0xe0c57080c9027a 0x24402d83388193 0x3241288a870802) (w 0x3261c18ae315c2 0x27d42e48ac712c5 0xe448b838302aa 0x58c4bb801882c7))) (q (q (w 0x2e9c44a83e91166 0x3a409888cf047e 0xe0c06580ef04a2 0x43c1928039122e) (w 0x172c0aa41318192 0xe448b80610f72 0x172c6cf897682ab 0xc3c64b874d0356)) (q (w 0x18406581311202 0x245c4b5838302aa 0xe448b80190072 0x55615189628263) (w 0x171c46741318262 0x148476741318262 0x14c411282590562 0x43c3f2802700da))))) (q (q (q (q (w 0x32457e83b30e32 0x1b8c0f781868193 0x1e1450789b70ae2 0xf6435787f71006) (w 0x14cc4b44163861e 0x240406488b30822 0x24a442286a102c6 0x25ac09285c7119e)) (q (w 0x4c444a8039122e 0x172c1a080188193 0x3a42e388cf0192 0x4c444a8039122e) (w 0x1d45f840c982aa 0x32434c80610eea 0x1ccc03a84728263 0x55603080c90d1e))) (q (q (w 0x4a42388075048d 0x3241c181551cf2 0x17544b3412992ce 0x4a6493812882ab) (w 0x22cc4b3838304c1 0x20da0bfc129188e 0x61e1948e7900b6 0x5fe064838302fe)) (q (w 0x61e1c181870191 0x311c1c1814d12cd 0x39e40408129030e 0x172c54740818192) (w 0xc944678901041a 0x91c2ba8081063a 0x4a4225813112c6 0x1a2c376408182fe)))) (q (q (q (w 0x2dac32e866916d2 0x9a41318699060a 0x45409b8c4712ce 0x32434c83830102) (w 0x37140aa40818252 0x8fc06483830d32 0x233a08ac081064e 0x2dac1018eb9151e)) (q (w 0x4542ba85cb12ce 0x8fc09b83e91202 0x112c040800f064e 0xe0c09889630252) (w 0x20604480c90d32 0x32602d81db027d 0x20208ac9c30d41 0xc1446b412989fa))) (q (q (w 0x2d1446b413184d6 0x4de121838304d6 0x4da0aac0610e45 0x76c09bc09114c2) (w 0x4a41c18d930282 0x2984135417f80c2 0xe0c09f836d150a 0x3b406e87e7047e)) (q (w 0x4da0c3c06102fe 0x4de0308187021e 0x3743f3823f0261 0x1841c1817f01da) (w 0xb2098ca61026e 0x16c056814102f2 0xd8c02b402d83b6 0x39e45b4868f06da)))))))) (q (q (q (q (q (q (w 0x159c04084e70706 0xa840f14057848e 0x4de659889e815b 0x13e22a8d4f009d) (w 0x2efa0aac5e102a9 0xdfc1fb8b7114ea 0x3c119814c82f3 0x10dc08f8197000a)) (q (w 0x2042002c37f06da 0xe9c69b811f90e6 0xefc314417f864a 0x146c5728d00830f) (w 0x76e2ef8e2f0fbe 0x9465b884230ec5 0x119c12cc73f086d 0x96621382588543))) (q (q (w 0x19c03283150289 0x19e01c886280cb 0x1ec20a2c1a703d5 0x14b2171ca1101ee) (w 0x223c6214339834a 0x3d420383890242 0x11aa07fc0ff16f2 0x7c45e486f503d6)) (q (w 0x3fc1ce839b029e 0xcc40ae8f37063e 0x17e463540ff8d7a 0x148407f84d30a62) (w 0x14b423540ff863e 0x11842e18a01034a 0x3fc3d988b309a6 0x288455640ff8a42)))) (q (q (q (w 0x80c25c87b31166 0xcc40ae8f3701ea 0x1ecc45940ff81fe 0x35642258aad0afa) (w 0x3d410180ff0972 0x3fe198815d1e6e 0x2802090c08706c1 0x7ae23085c30672)) (q (w 0xfc20f8c50110c5 0x302c45d4339890a 0xd862e388a28683 0x131c0db80751db9) (w 0x3c7425b8c6a836f 0xb8c58f43638a36 0x11aa171c37b14de 0x218c1e683658a02))) (q (q (w 0xdae45182e306c2 0x314c55685670241 0x80c272851b0896 0x305c1bd87d317e6) (w 0x37141a04371863a 0x8fc27f88b30d3e 0x3dc071834b0172 0xb8c1b5850106e2)) (q (w 0x218c451831d06f6 0x4521a0c8a906c2 0xf6408a434b8b96 0xdc62bd811286d7) (w 0x15721ebc28f10c5 0x14ec23243e98aee 0x15fc27d82f68823 0xdf436d42498492))))) (q (q (q (q (w 0x1ac445d86f705ef 0xd841eb834088df 0x3bc5118bc28683 0xc741bd8b9706a2) (w 0x1a2426984d70d06 0x11c617188a286c3 0x22ca07fc0ff1e4d 0x1a842e584ff0a52)) (q (w 0x139223ac8bb1c76 0x4ce22984d30266 0x229c23a88b71a66 0xa3c1a088bd0a02) (w 0x218c2b2808088eb 0xc1451644b988ea 0x15e2e588bb00ae 0x22ec59482030299))) (q (q (w 0x200c065877b1b26 0x18402b86a10e9a 0x229c1c18341061e 0x115432287b080af) (w 0x5543d5863500ea 0x283c45d8ae70dc2 0x20dc45f83d90ca2 0xd04187806100ae)) (q (w 0x22a404084e70706 0x22da02bc8a70d56 0x22f402b814d8546 0x15e23a88630972) (w 0x1ec445d85e11671 0x2042738075047e 0x11d60308383106e 0x9a423982031afd)))) (q (q (q (w 0xc4c010849a88e7 0xcd46c087a70622 0x11d44cf84728937 0x200c3fc877b14e6) (w 0xd042e580750d42 0x18404084e70706 0x944ef88ba88e7 0x11cc2b382470aee)) (q (w 0x5360a6838300ae 0x22cc269869f06c5 0x15c192850109fe 0x8ea02bc14d10c6) (w 0x117c2d685b10592 0xb2638b87a10ebe 0x22f445d81190a51 0x140423584651106))) (q (q (w 0x218c1a084ff1166 0x15e02b88b7029a 0x46616582c3082d 0x31aa0a6c4850ba1) (w 0x13f445942c38a5e 0x1bbc26d85510597 0x15c1fc86ff0d76 0x140403343418d32)) (q (w 0x1ffa033c057096e 0x31aa1b1c6ff0d72 0xd0402b836300ce 0xd0653a825880cf) (w 0x140445984270e21 0x19c45d436389fe 0x19c28788be80cf 0xe40f884be88e7)))))) (w 0x1a7c6e7447580ae 0x140427f82a11166 0xe452a837f10c6 0x12e645d80570826))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1153043564357484640),(1,1153027620096893088),(2,2854823455500970340222920360157337103136768152),(3,810737553594581141),(4,128657491853445),(5,11363649242107861999621),(6,31434506572966152534138886),(8,128657491853459),(9,128657491853475),(10,131952268165252),(12,16106659893),(13,141304224686133),(16,169329421623301),(17,129659803073003585993244677),(18,9076640358562769715344),(19,11879686302),(20,77078318979195458072092697),(21,102816485318789),(22,62870931814507944885756000),(24,108312365498509),(27,131947905425461),(28,12953510041),(29,9408974484765070073881),(32,1612345848116297735),(33,9445602264933595455648),(34,3984960646211910934573),(35,53171270007002193249724695823788646406),(36,9445881516151260618854),(38,178125984538628),(39,7305739399642790035589),(40,8560320680631121092741),(43,105565398597676),(46,16980508906),(49,114856402278410032751026298),(50,52174774864004437486456014873999548422),(51,140200014872620),(52,837755299376349237),(55,57178296066068),(57,1022576860345975360118189383733),(58,14362927207),(60,14611532742962956566594),(61,132504440307808),(62,55012803315551214738022551),(63,1823983139865886726),(64,12282175574),(66,15369789542),(67,15772442726),(68,14429905049),(70,1139543212245663925),(71,125909316345988),(72,11678236816),(81,8560118007651565338782),(82,9445602263284059578521),(83,138552827412577),(84,115462748299412),(85,9445818464107210014865),(86,76773873820419668957143137),(90,3837386693622100238342),(91,68629448161616872110954949991909859334),(92,729663412841750553),(93,4686036000204541804589),(95,9224227824150619791507),(96,828746454008922135),(97,105564190449728),(98,14610114067294798987270),(100,828746454143213664),(102,169328347652115),(107,163418362088262686699541282820),(108,563005482449936429),(109,828761848245592211),(111,17047134334),(114,8377244302933504330179503731466295),(120,119989614136321549866778630),(126,9371513511723756068893),(127,842272647664607276),(130,10256777031044749778962),(131,9445881521099398430822),(132,9224403466734909448294),(137,15369781412),(138,57178967228448),(139,1143998426448142390),(140,175929310060591),(142,77078097883990500673282220),(143,5010225646143304472153520015196312),(144,9076856545638803193958),(145,963870386419851410),(147,77380144817407475758522541),(148,12282175585),(151,1108003716101988454),(152,100617394790452),(153,1031442520556920885),(155,6973684497164993396764),(161,68723436593188),(162,122609909358689),(163,2150123604822501335320604474130436),(164,1139516821214781536),(166,9408924959463088898144),(170,132504439955552),(171,986391685037916307),(175,13909417024467765731357),(177,7646782877296332602530418688983046),(178,314474551345585507333889687558),(179,9334782164709875376193),(183,9445877019145481330814),(185,1031440325292630162),(188,1044941229241327782),(189,1107991623487627427),(190,106115154485421),(191,477902286040499527512594104472),(192,96725650673923516201844767),(194,14094708658021261910047),(195,76473007568702550991732876),(196,9297888680411887976572),(198,106115422937190),(199,95668317397088),(204,105014837387408),(206,1080991469153214566),(212,631414406808953235628243525785),(215,14462540113055049785350),(218,3210026235240525332505),(219,1085493418640449632),(221,1067478471247413351),(224,9482770507293168246837),(227,88521357631584),(229,17614096549201299169272596107070947334),(230,1139543209426657333),(233,88521223381088),(235,783714856452989024),(237,69217644780016961649311840),(238,106113677860960),(239,106113677795424),(240,1153027620231094445),(241,7084274890716363227233),(244,7646770497895939762241768792465414),(245,76775866325516148053688417),(247,14094726672420039966767),(248,94568201330732),(250,563006585048571949),(251,128654404575399),(253,8375677594560688963747),(254,1396185707433091110),(255,1085473624947957913),(265,1204380453838667315629469122786234045867098118),(266,170159296342070068353503555246717845684228),(270,8707705475438841536675),(271,141304224292951),(272,1085468677078548633),(279,1153060609002528941),(285,1324087980348203042),(286,1324114368627269666),(288,17046683700),(290,11745419366),(291,12282290278),(292,1085485719978532966),(293,819750800901554279),(294,9445818439364976763033),(296,76775681745472224725753959),(297,591805463265170990919442301031),(298,106115020202132),(299,1031425481885647001),(300,77076142299430157857177696),(301,63140865323836139518937934852383817734),(302,11437229051169768382483),(303,85772108308508),(304,1085468676877222041),(310,2535571101912835170095422731689990),(312,1153043563350728800),(313,11585127269531094720547),(315,33551602663442039735410722),(317,881490688632571033864180113444),(319,106115020120212),(321,9335137998565373460582),(325,140203907113062),(326,59380540940324),(327,2072601),(328,128655344099495),(331,4612154428526722211846),(336,72844901930778955745706080),(337,15369429145),(339,6789226074075802402952),(340,1878170377793216548),(341,15570935944),(343,1062978720044064788),(346,132504104517785),(348,9408947481311798935648),(353,1139539363216326700),(354,105563317608512),(356,487301631484059935004062510679852534775812),(357,117659287691308),(358,8389460027),(359,5192928283521803781967651320692928),(360,41542289838854104643231835454518378653),(362,71333670860272776936456353),(363,2941032),(366,102816485318809),(367,129757741424742),(369,846777347407708204),(372,11585127271180362227738),(373,100616321048678),(374,4686036000205548462125),(379,1153060609606516780),(381,855784546460967014),(383,1108009767845380251),(387,16980599013),(388,139653681487998),(395,684616969194315800),(397,1108009768114151602),(412,9408965510002616615008),(413,6641512495602214141981),(415,1085498365368909926),(416,77076142299430157722828896),(417,125909316288644),(418,9445872482560437911705),(419,1648386740300103743),(420,7932969247590541836432),(421,463926291318947872),(428,11437409201753074081823),(431,767578441438630622434626519062),(432,14161469621),(433,77078245241768657893556249),(434,1286169),(435,9445877012547606028391),(436,1139543212648046694),(437,572014331643256864),(438,855785096552431766),(440,15369273507),(442,4686036001307274682413),(443,140203907735654),(446,16980484140),(457,628947897344353060146627666083),(459,42540407629096466920499684383351242924),(460,855787295844155546),(463,131956697014375),(485,7084401006900703100973),(491,139099764883500),(499,1139543209829425305),(500,14429741158),(504,9445881521099398168678),(506,1807979099049630498822),(511,9076870068534930620518),(518,132504104656998),(519,9335106463470297022591),(520,139096744517719),(525,11806208975237772714001),(527,93091900287292762117873689),(528,106113140949137),(531,141304358510688),(532,1153054011597127776),(541,1603340847951945795),(545,108312768168068),(546,109412279795844),(547,116009349562500),(548,124805442584708),(550,12913153249393756520478),(552,127558718005351),(555,1396198901304172582),(556,9224480046622352777363),(557,141304224686176),(559,21878194247),(560,14430036070),(561,9076843043636752203878),(562,2072672),(563,141303418986592),(564,846777897163456645),(565,1286240),(567,1148557005818265644),(568,846777346802745388),(569,6752283018840328962092),(570,1085470876571631660),(572,1783450743219552262),(575,1783483732595408962),(576,1765436344710070278),(578,141304358903904),(579,572025879132938285),(580,112710814679172),(581,8892402629997260972128),(583,1139539913912131717),(584,38085258972476226149040174),(585,120407396073604),(586,129203489095812),(588,64684320570941040716038280),(589,107605761608481291773444102),(590,15938473312430441660428),(591,8634121181469676208261),(592,1396207703839662133),(593,9445818464106941358256),(595,572025879065829421),(596,99517815881786),(599,207266330877988),(600,9445881516151193395296),(601,13758603360),(602,869298094323474565),(603,1679456),(604,855786745819922476),(605,1841997538375368710),(606,140202699579488),(610,596758434119136663959630045286),(611,16174948448),(614,132505178087520),(615,1080978823225409633),(616,1837518131762454546),(620,9076784490794282647705),(621,140202699612256),(622,140202699120736),(623,122609976205408),(624,14966988896),(632,7707625165833253955718643559145478),(633,14966595680),(635,1837526928123854914),(636,1153061708111528038),(637,16175145062),(645,135254628819046),(647,69827377856616),(648,1769972933713297474),(651,14610393299268996825094),(652,7707625154347130490296660276674566),(653,1794144),(654,140202632470678),(658,17248690272),(659,17248297056),(660,132505580388448),(661,1004422578033639521),(662,1144036915529629793),(666,1135026966556278881),(670,76473450488741795449733144),(671,837725059920863261),(672,77380661362296176107815099),(673,12913288357382577635358),(674,1648378493627318318),(675,1157564758318645345),(676,1157564759123951713),(677,1157564759124344929),(678,132506520682669),(679,1148550411030372527),(681,72846340857886445178503264),(683,14899929190),(684,53171270007002193249724695823788670982),(685,15638241382),(686,127557778563174),(690,2072663),(691,16577388646),(692,15839567974),(693,132505581166694),(694,1085496718383685813),(695,14610114065644726231046),(696,933445176594915115363383812102),(699,1908838),(702,16577650790),(703,15235047526),(705,72844901930778955745534048),(707,9445881521096176820326),(709,207266465685612),(710,9445818464106941382814),(711,17114783846),(715,9334867734753001865240),(718,127558718095513),(721,1085473625216409702),(722,4237577169921632248848063414657918930960883718),(724,1807988108997664309254),(729,9334894773387693293592),(731,131956764614802),(732,131404995551334),(733,132507192090726),(735,14161297540),(736,132507191599206),(737,118211594076262),(738,130856313471078),(739,12282405017),(742,1080988718293336217),(743,15369273446),(745,139103590260838),(747,14610114065644726198278),(754,15237560105068705497138),(762,633902377990552192322054316206),(765,101716972797976),(774,247607956756579826726766428164),(780,262470491963567748312358699024),(786,1139543212781928472),(787,1044941228234555545),(790,140754468429997),(791,1135039063399366701),(793,262470491963644302907209203716),(795,14093884496543895527471),(796,1648386740300103726),(798,1062977070777532518),(801,1071984266945257574),(804,77077913394053206253109350),(806,113945870644100127183527942),(807,75564985015906321535680656),(808,15200689142615601750066),(813,574473396463402194632582799396),(816,1148557009375207526),(817,1139513522411446420),(818,4612145421327467470854),(819,163421989087109479419942584324),(824,9445818464107209818270),(830,1945622115810689074),(842,9445881521099397914726),(846,1148557009375182950),(871,9334881263687651721244),(872,103366375415981),(873,1153060605781303479),(874,11806353092076055748637),(888,1153061708313116862),(889,76473228902608187870642308),(892,1139516820744863892),(894,14429241439),(896,72844901903755708512600160),(897,106114751668377),(900,851279839670779932),(901,9372031484513366294624),(902,1031430430090764466),(903,8892375604550803603620),(904,9445881521097653338208),(905,1085497267937640550),(906,9076766462650938220691),(907,14499438098204019703812),(908,102815948365981),(909,14647012050793696116740),(910,14794586003383372529668),(911,9445872508951535820981),(912,15089733908562725355524),(914,25234210844),(915,1265547233579999257),(916,486445391383273517),(917,100617461858437),(918,743163765893537842),(919,3547417),(920,175932665503806),(921,1148550411298725990),(922,2804215866271046090756),(923,563006585048506404),(924,4686036000204944498733),(925,1715938534814793778),(926,571992890495377433),(927,106114550341728),(928,4612149944718035689517),(929,77380144857966262831390878),(932,14698602598),(933,106113409425556),(934,57178161823764),(935,1085468127658352742),(936,3350811),(937,140200686117041),(938,1153054010389430465),(939,3547421),(940,1085497817693896828),(941,9445818464107210014816),(942,123615100264523036400721926),(944,3252519),(945,1153061158757998695),(946,9445701354021337686112),(947,520003631430057976609522833652068470923270),(948,1108018015256371302),(950,31434506572964503266697222),(951,3350833),(953,2398342471100536193044),(957,3547445),(958,132506520420500),(961,3547447),(962,3383611),(963,85770430816284),(964,8892375579808368754790),(965,3547451),(966,85770430504988),(970,12148015257),(971,57178967113760),(972,3252551),(973,9076883580983482564710),(974,3252549),(977,3252569),(979,107605761626497342771732516),(980,1720444882952609847),(981,132504305598560),(982,15369273492),(983,102816485318804),(984,774708206148550700),(986,132506923491430),(987,1026909785281298532),(991,842272647731773587),(992,729668911339962396),(993,1071984269831364710),(994,3121505),(995,3514721),(996,8560320675683251912867),(999,486445941139456068),(1000,3449189),(1001,100617461989524),(1002,8892272001965815717984),(1003,3383655),(1006,125906363785364),(1007,1058473471150235812),(1010,963859390498111574),(1011,810737003167514676),(1014,14056905430107817787460),(1015,1860053722890649650),(1016,864780198695960640),(1017,819744202422255670),(1018,729666712316706840),(1021,3449209),(1022,1134996176338190460),(1026,139646433230876),(1027,38387121307833780689674265),(1029,140753663172704),(1030,101165338640531),(1035,765073240813297611071474204678),(1036,131951663849575),(1037,131952268222613),(1041,292768064330965017),(1045,208915598762085),(1047,9335110950025614958756),(1049,463926290647785508),(1051,828762947018973320),(1053,1139539913710534819),(1055,65893984305373307922112576),(1056,1396149973036736534),(1064,945856316050464889208910594150),(1065,102815948365926),(1081,57430765657770610398552216),(1085,1085496715363328102),(1097,1053962173263609884),(1101,118210453495910),(1112,1044941228234539161),(1126,9113493306615820222627),(1139,846777897163366533),(1143,8560113493055747694694),(1149,1085464278226501671),(1151,846777347407552660),(1155,118210654576742),(1160,1148521271623344298),(1175,120409074065540),(1177,9445602264933595545775),(1179,9224480051571094864050),(1183,1135037413527871660),(1185,279253417023684628),(1189,968378386040152217),(1191,1441187618846335024),(1193,689132115975217175),(1195,1441221704109482016),(1197,16980459548),(1199,138554169589788),(1211,8892159406475358306406),(1215,9445818464107209531494),(1222,815242252465094680),(1223,117657945514070),(1224,14362542177),(1226,127558718603397),(1228,9335160516012076843110),(1229,3416373),(1234,68727664902248),(1235,14020912673430744506413),(1236,208915598770235),(1237,3449141),(1239,9445872513899807908021),(1241,138552827412505),(1242,16980598910),(1243,3547457),(1244,169328482099220),(1245,3481957),(1248,3088705),(1251,3383607),(1252,2398355982999265476630),(1253,824258248618221716),(1255,1441205211434975261),(1256,3416445),(1257,4612122903329330618397),(1258,4612235516959917588512),(1259,9335160502266637869158),(1260,5192893616969020538653905272570029),(1265,1387164214527172653),(1270,855785096552530022),(1271,846776789799190556),(1272,1387164214124494893),(1273,8377244297794979301006968348926005),(1274,463926290513502228),(1275,117660629598233),(1276,9445818439365110784153),(1277,855784546662498406),(1278,122607426191521),(1281,633898146455067160037731631249),(1283,135254830145686),(1286,8375637058863494217830),(1287,3383679),(1288,103366442524819),(1289,135254360244374),(1291,1108016365787439206),(1292,563009331411681312),(1293,1445689568937787414),(1294,8523849832),(1295,14094073925),(1300,132506990715106),(1301,1112492474403037337),(1302,8892154899027104694374),(1304,9445818464106941382849),(1305,828761847507370120),(1306,128105185050676),(1308,869297544769216676),(1310,8412440461270913384512),(1311,801725406134829203),(1314,1603338098971279396),(1316,25233776741),(1317,1153027620230865041),(1318,101715093749812),(1320,4685765761137155276832),(1321,9445872513899338105005),(1322,11878793260),(1323,869294245496012936),(1324,1085462629093507208),(1325,869298094323474579),(1326,846777897163366547),(1327,9334921797192333541524),(1329,9408947465916689784934),(1331,56631627382820),(1334,1044924183790813316),(1335,103366442524835),(1336,574473093789347045242760659076),(1337,3416421),(1338,12953460894),(1342,572025875709968420),(1345,1387164214124453908),(1346,12819243169),(1349,106115691405456),(1350,1396149973036736550),(1352,9408978994413086113975),(1353,70124486552012696202944549),(1354,15637938240),(1355,1107986675685154966),(1357,107602810525747365972279332),(1358,6899897525270080618520),(1361,25502392379),(1362,13154549907),(1363,13154590867),(1364,1711437685778587693),(1365,2398315446753187594260),(1366,8412489973376875855908),(1368,1441187618577834029),(1370,1139511872942653613),(1372,8892375579808771711112),(1380,1396185707433091094),(1382,115463853326514027334344751),(1383,9076653868811560362128),(1384,5071080303198995012513821808132253),(1386,1044936280432205960),(1387,140200686117008),(1389,9445872513899740799149),(1390,1153060609002873020),(1400,7932928713542614540424),(1402,140200551866512),(1404,129757943210148),(1407,1148547111690059878),(1408,129757943210210),(1409,8560149538896942063752),(1411,25502392371),(1412,65893984296366659362726035),(1415,9445881516150992011439),(1417,11585127269531094761514),(1418,9334876759545113575452),(1420,842273746370896019),(1422,208915733127276),(1423,103366375415956),(1425,1603340847884836900),(1426,10293580449398241935364),(1427,1144003374653358099),(1428,169328750534692),(1429,208915598712877),(1431,129757741351014),(1432,9224241334949502181530),(1433,132504104607902),(1435,139103925633048),(1436,127556637630597),(1437,129758144536772),(1438,14094114949),(1440,1085496718383685828),(1441,57178296066084),(1442,16174686366),(1443,125359560679527),(1444,3137845),(1445,6678527593585029709868),(1447,212945636025510547506212257796),(1448,3539048),(1449,1441221704109449264),(1450,125358687682585),(1451,9445818464106941120657),(1452,170427993702407),(1453,16107372641),(1456,13208765064918086770786),(1458,1107989974287311011),(1459,5071211538141933587907239252213922),(1460,140200551833744),(1462,1441187619047448601),(1464,106115691372688),(1465,1031430430157873330),(1466,141304224292990),(1467,1031425481885646996),(1469,846777897163571353),(1471,1612349146651205702),(1473,106114550341789),(1475,138002401026172),(1476,169328482099236),(1479,9261121310098747441318),(1481,882806694182420628),(1482,131953543389330),(1484,1387141124380139545),(1486,1396146124611698710),(1488,842272647731773588),(1489,2398355982999265525792),(1491,842273747243393177),(1493,14430011540),(1494,869298094323564692),(1495,9445872482560639434925),(1496,837769594772398143),(1498,1153060608667033787),(1502,1720444885033271358),(1504,132503500538001),(1505,9224480021880857968789),(1506,139101174407331),(1508,131403183644834),(1509,9224389968582155886770),(1510,1144045712361414830),(1511,8892375593002575192173),(1513,9224241334949502181546),(1515,11437981243026711232567),(1516,572025875844210708),(1518,109413689352324),(1519,1080989263283986477),(1520,7932928709694793654420),(1521,828750302635262097),(1522,887310292400414856),(1523,38388006918205594973691949),(1524,131957100593356),(1526,106114550341785),(1527,9445818460807466975408),(1529,116010826244244),(1530,7121294495598011400220),(1531,1085468676944330910),(1533,101165808427158),(1535,1085468676206084232),(1537,1085497267937902629),(1538,1108007568553484435),(1539,9445602263833278415001),(1541,1085468127658279070),(1543,864780199165861952),(1545,122060220588179),(1546,986392784616775858),(1547,15369412786),(1550,25502408829),(1553,8560320694924705423522),(1557,1135008823070654518),(1558,7121298999747462693024),(1560,9445881518900375281854),(1561,8670825501939333521581),(1562,101165808427156),(1563,25301082237),(1564,563017027187671060),(1567,125909249237138),(1568,7932955736791659724959),(1570,9224227824150619988131),(1571,108312969625746),(1573,95668317429913),(1574,846776247694762132),(1575,752189108969980052),(1576,4259869779082362584854504896625700583462051846),(1577,15705260229),(1578,1715926986922541101),(1579,93697912953314442981335090),(1580,6973553838894898053144),(1583,117659959255191),(1586,38385793097221178055172116),(1587,1139548708125474840),(1588,16980508824),(1589,1053962173263740972),(1593,9297974263098257735804),(1595,1819515279467397166),(1596,14094073989),(1597,2875675),(1598,6678464537692285845532),(1599,1053962173263904832),(1600,1053962173263806516),(1601,139104127500388),(1602,139104127500332),(1603,117657945514008),(1605,139103925878838),(1607,131953946157188),(1609,1612349146718330947),(1611,4685765761137155244052),(1612,169878909075504),(1613,11806488200064876650521),(1614,1720444882952659003),(1615,6936804533563640979589),(1616,8412530533263460368412),(1617,1860125193092489266),(1618,208915598516269),(1620,1126024166086426726),(1621,14462679751585358856222),(1622,141304223744064),(1624,139104126533676),(1625,1139514621720625180),(1627,869298094457921684),(1628,1139514621720789020),(1629,1860088912900251715),(1630,9224484556820459643050),(1631,1441205211435089949),(1633,75565907353110007013286051),(1634,1139548708125704244),(1635,1139541008322428956),(1636,869298635421351964),(1638,1139541012483932224),(1639,1441205211435089945),(1640,1135035763589218428),(1643,1396149973305188374),(1645,99517815881782),(1647,9445872482560438042777),(1648,1157550457016320096),(1649,1720444884026351671),(1651,828750302635278481),(1653,9445881518900375281886),(1657,1148519072331612335),(1659,4686036004052832501796),(1663,77076142303916706933153812),(1664,127558718095508),(1665,842272647731773593),(1667,1720513054888542270),(1669,77077913394031764634935397),(1671,16846004372),(1672,75564985015906321535549584),(1673,963870387829194903),(1674,633883637721706630220229042322),(1676,102816686710957),(1677,11437553318590417379350),(1681,1441205211435032607),(1682,5192928283521619301015012877607013),(1683,9445872508948784300090),(1684,633902378359595188228338483302),(1685,15237762763203378167878),(1686,837769047567384634),(1687,9076761955202818662552),(1688,12986944728737795022877),(1689,117659287257113),(1690,1062977070777409669),(1692,9445881516146025439334),(1694,1396207697866973237),(1695,819742003801809045),(1696,74356870952116174965637269),(1697,869295345544568996),(1698,882806694182420633),(1699,4686036004053637849120),(1701,77380661420846272885555302),(1702,16980467941),(1704,1387164214258737197),(1705,983017482207241834319828893702),(1707,25502392411),(1709,16107880473),(1710,125906430853253),(1711,139103925960768),(1712,3210012722242485723161),(1713,767592948843667946359604264982),(1714,208915598762029),(1715,1153054011731607728),(1718,1153054011731837104),(1720,5192928283521803781966551741956288),(1722,846776246755074196),(1723,5192928283521619292007263867723929),(1724,8892375584756573978788),(1725,91882088771732427979923472),(1730,1135006622973837436),(1731,13208337187768711389231),(1737,828749752879448200),(1739,238048227270692),(1741,767606847874486693312988381202),(1743,824246703410585736),(1745,982944340424173133789904551940),(1750,77378373745326615895941265),(1753,6789226073525174083732),(1755,1062977070777794708),(1757,63474066329023183728713826),(1758,9224480046622017282231),(1762,9076626847213796245663),(1763,27985420396),(1767,1107988325019869359),(1769,1044941228771410065),(1770,15839617253),(1771,8560118013149794566307),(1773,64684320570944889342279825),(1775,9445818460807466713233),(1778,15369650324),(1779,619035913036677177452637946002),(1784,1112518866104737967),(1785,1062977070777917636),(1786,28992053370),(1787,815240603197677592),(1788,1085497816955330684),(1790,138001259855996),(1792,208915598712909),(1793,8412535022569436749887),(1795,846777897163325573),(1798,1387138925356883993),(1799,1085496718383685796),(1800,819754649057902646),(1801,8670825501939333456026),(1803,75566534564927061634728111),(1806,20738695293),(1807,1391682112235282477),(1812,9408947495604309090479),(1813,846779546632364180),(1814,229256563433492),(1815,1044961021390069924),(1816,1153060609606656188),(1820,27985420347),(1821,25301065787),(1822,1044961022799618244),(1823,8389492840),(1824,68726725337189),(1827,1053962173935091798),(1828,140204578832588),(1830,117658213384217),(1835,15704490012),(1840,4686035974915774193689),(1842,968374536876777616),(1845,9445881518898898723006),(1847,117659824562228),(1851,117660629868608),(1855,1153060608666984621),(1857,1053967671761666148),(1860,1053962173263577112),(1862,1153061708313092311),(1870,9298028311789867204636),(1879,1026922973514604573),(1880,76473450488750592482508852),(1886,1139514622123343916),(1888,1044943976275181701),(1891,6789181033131055235208),(1896,95118293106821),(1899,7932928714643803938964),(1901,5071211538142782201186124253585570),(1902,132506520780998),(1903,16174858385),(1904,864794494696104000),(1905,56826302738944000586186780),(1906,6936804533561963200556),(1907,16107880545),(1908,125358687682657),(1914,63474066329023183728730213),(1917,9335160516012076916899),(1918,27649876090),(1922,1112518865903722669),(1927,846777897163456669),(1929,131953543364757),(1930,4686035998006323896349),(1931,76169263440255200909238396),(1936,4685765761137155219481),(1942,1085495068914720932),(1949,851283138406875164),(1950,539803519245128170964003504172),(1951,76472896987335993173926066),(1954,132503299268761),(1955,896315288739037236),(1957,1069653040283426434609891483710),(1960,176480005300244),(1961,9224480051020600803506),(1963,76171108303832445361135717),(1969,6936804533563976466476),(1972,102266795630643),(1974,1153054011597127825),(1979,9445818460807466950832),(1980,68723436593172),(1982,16175112365),(1984,7140274776597630147004231328202782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2463453 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99428082430541 0xe452a837f10c6 0x80c45d80570826 0x26a440a877b1652) (w 0x11cc2e484b9114e 0x7ae26981ea88e7 0x140425cc4670851 0xe443185ff097f)) (q (w 0x15c2098a551176 0x2d04635447388e6 0x176c229852f0a3e 0x22f401c83d68993) (w 0x5e21ebc05708e6 0x11d20bcc2470aee 0x15c0bc88bb04a2 0x11c4033c06707ae))) (q (q (w 0x305c3b1839e84a3 0x2dc41fc831d02f2 0x15c35082510846 0x22f2128c0671146) (w 0x1fe44e883bb0d92 0x229c12882e30d5e 0x15c1fc88bf07da 0x22ea128c0671146)) (q (w 0x218c1bc85010542 0x19c45182510072 0x94602b83010106 0xde412883491a65) (w 0x228c18e803910c6 0xb4202bc05700ce 0xc942168b8305a6 0xeec65b406797a6)))) (q (q (q (w 0xb46263800084a3 0x11fa12ec31904b9 0x31aa169c6a70d52 0x1bc45142e38a36) (w 0x15c45280cb01de 0x85606782148603 0xc6637681a70a55 0x30d21bcc3211695)) (q (w 0x3fc45143d781d2 0x1b54299888281ff 0x108e02b88a508ca 0x17244318451116d) (w 0x19943b688230b96 0x108c45e88ab1052 0x108e02b88a507aa 0x14045b6846b1105))) (q (q (w 0x10640d5879510c6 0x229421188a307aa 0x38e43c8442380ae 0x22ec26488b6885b) (w 0x1fec35084718b96 0x108c21688bd0f26 0x11d6542800088e7 0x144e35886f71a95)) (q (w 0x2c4c2f481ed04ed 0x7b618a8ce303de 0x321426d8e8d0595 0x1bdc1bb81070a26) (w 0x22ec0f688bf0d62 0xd6c50787850826 0xf5418a878f138e 0x2294211842d117a))))) (q (q (q (q (w 0x11ba0f6c47300ae 0x35dc43141ef8db2 0x22dc692806f01a2 0x104c02b88a50992) (w 0x229c29988830d6e 0x147c161863f03da 0x229c2378ebd03de 0x1ed20f7c8bb03da)) (q (w 0x33c0f3860d1492 0x1fec632833501aa 0x1e443c982c31336 0x147c18688b31746) (w 0x3af427e81b9197e 0x22ac41486db08ca 0x229c29988830d6e 0x22fc1ef88bb03da))) (q (q (w 0xdf402b88a503de 0x22ec0f8845a83df 0x2ab43da41f183de 0x14bc635844b08a6) (w 0xd4c272851f0406 0x22cc26981f101de 0x228c75e84fd063e 0x7bc45d845b0036)) (q (w 0xd720f7c1ed114e 0x179c2f241f187ba 0x176c228874884ef 0x140427e88631166) (w 0x14d2161c51b1176 0xc0407485c91c7a 0x134c59e84e5011e 0x13f443188b308a6)))) (q (q (q (w 0xb2e16181ef0a02 0x12dc635860f1175 0x31ac59d82c30596 0x114c16582c3096e) (w 0xb2e24284b08587 0xa403a815510c5 0xf7c45f848507e2 0x7bc45e88bb07a6)) (q (w 0x371a180c057114a 0x2a345c4877f04da 0xafc3ca88a3102e 0x2640d688630b52) (w 0x105c20c8b6d0356 0x22dc45584fd0602 0x20a402b88a50586 0x220c45981ef117a))) (q (q (w 0x18fc242866a835b 0x1b3462988bf0bfe 0x1843d5851b183a 0x13fc2e484c710c6) (w 0x27443fd86a109fa 0x22ec0d687910f26 0x6b645981ef117a 0x1b0463584fd096d)) (q (w 0x7b445381ad0d7e 0x12dc17141ad9166 0x307445f426d8596 0x1a843fc89d104da) (w 0x22f445d85290b96 0x6b416188b703de 0x2ce450b87b085c7 0x172c230812f06ee)))))) (q (q (q (q (q (w 0x78a180c6970b92 0x1e541c48a33032e 0x13c404988a300c2 0xf741ed89d10b52) (w 0x1a8408a87970ff2 0x218c78a88bf0602 0x104c17181b90a02 0x22f445588831176)) (q (w 0x229416188b703de 0x6b60d6882900ae 0x6b40f680ff114d 0x3418088ba85c7) (w 0x13f443188b301fe 0x229445588290a02 0x22dc0f688a700ae 0xf4c23581ad0586))) (q (q (w 0x11ac0d6437d835a 0x2d1462581a887e3 0x97411a826705e2 0x271c2f0806101ae) (w 0x1fdc00e82030412 0xc04350806f1686 0x15c45288ab1052 0xdf40ae82c3116e)) (q (w 0x140443184fd1166 0x229c0d683f101fe 0x27ca07fc8bb03da 0x22ca0d4c4d30afa) (w 0x6a44208bbd09d6 0x19442e589c7141e 0x1a94171830d001a 0x22dc07f88bf07be)))) (q (q (q (w 0x20a40f788bd0586 0x3fe02b88a51156 0x131c214893f0ea9 0x22a445d84670606) (w 0x13f40d6c58501fe 0x1d240f541ed8d86 0x172c0d681eb8afa 0x1b740f688b3143a)) (q (w 0x17fc67b41ad8d86 0x2142e78b010406 0x31ac280851a83db 0x114c45d8b410c3a) (w 0x17240f6845110c6 0x229418681ad116e 0x295443184bf00ae 0x17240f688bb08a2))) (q (q (w 0x229418680ff1152 0x28740d688b700ae 0x7be24b8c84835b 0x385c086832b0f61) (w 0x364c048813d0756 0xe2c2108061114e 0x1dec59e833518a2 0x218c4e38785141e)) (q (w 0x134c3fb88030196 0x22cc350806f01a2 0x31ac27e88830d66 0x147c23285330a5e) (w 0x3fc45488ab1052 0x22f402b88a5061a 0x7ac45942c3835a 0x1b74238846509fa))))) (q (q (q (q (w 0x6b60d688bd0586 0xfcc2ce836310c5 0x26e445385c91c3a 0x1eb40658f7900de) (w 0x15c45280ff1152 0x218a0f5c1ad117e 0xfcc6db83630cb6 0x2a8c36688a70bfe)) (q (w 0x203c3fc86a10b92 0xcd44d5899b1c3a 0x22a422981eb0406 0x15c452830d01fe) (w 0xe5a0f5c1ad117e 0x172c68584f906ee 0x1fe413d86a115ae 0x266c37f85e11376))) (q (q (w 0xcd452a88bb0eee 0xc3407f88a90406 0x22dc3618057114a 0x13fc13688b284f7) (w 0x178445888630a02 0x3fc45488bb14aa 0x6b445f81eb04f6 0x29d407d835e83d7)) (q (w 0xe2c0308d93027a 0x1dec43183350406 0x200c06580d1138e 0xc34350806f0fee) (w 0x14cc4418057114a 0x3fc45481eb117a 0x172c33088ba80af 0x3fc45488b700ae)))) (q (q (q (w 0x7ac45e81ad117e 0x15c26488ba80af 0x35b202bc1eb117a 0x68429541ad94aa) (w 0x3dc27241a18a2a 0x1a441bc81eb88aa 0x15ac52288b684db 0x1394101844b08a6)) (q (w 0x218c1c380ef06a2 0x2a8c40787d10a02 0xeec1d288bd114e 0x228c13680ff1152) (w 0x28447b1427b89a6 0x22cc13d838504da 0x22ec07f88a909fa 0x2fba02bc0571146))) (q (q (w 0x9b6263851b0bb6 0x22a413dc4671015 0x15e45d805701fe 0x3bc07fc1dd1869) (w 0x134c09142c3870e 0x9c456b412389ae 0x189a138c4bd0e22 0x1c0c1a242e3848a)) (q (w 0x39635780e48603 0x2b421a2c20d0b35 0xdfc03383ed064a 0x86e10d837080cf) (w 0x75a1afc51f1999 0x9cc0a341c7838e 0x19220a3c6af0722 0x1ac434e8d29084a))))))) (q (q (q (q (q (q (w 0x19b20ebc6f70b1e 0xddc27d8d2914ea 0x33aa139c6950b1e 0x8ea18cc63f0632) (w 0x1b3c479423b858e 0x6c40df8480858f 0xb1c1c488c08363 0x16cc46142c790ce)) (q (w 0x440ac436391b2 0x20bc60a842f032a 0xc941f68b3100ce 0x61c2568a5306fe) (w 0x242a0c3c2f5044e 0x3cfa0cac3a7077e 0xde6192899109a6 0x310438a82ff02b1))) (q (q (w 0x2cc436980670d3e 0xdfc1f683250d6e 0x5660688a8280cf 0x6340a48b4706f1) (w 0xbfe01c86b717a6 0x15e4033821f131d 0x21cc17f818703ee 0xfb435b8bd31662)) (q (w 0xdfc01c83250da6 0x2e6475740678292 0x10cc3a984388293 0x31f423487c0830f) (w 0x278c02b41f79422 0xbfe65c83bf110a 0x7da1bcc3bf00ad 0x15840b541f794de)))) (q (q (q (w 0x2fb41fd893286fb 0x28620c3c38b030e 0x39fc02b43918372 0xfc626e8a74872f) (w 0x3ac21d3c3a700ad 0xbf402b44218c22 0xd0626e834085fb 0x18d42888cab0dbd)) (q (w 0x283c4e8866f1aae 0x1fdc3fc82e107c6 0x4542ff86010c0a 0x172c4d286a10f2e) (w 0x235c26385290bc2 0x233c28088c70366 0x108e46c86a509fe 0x235a212c52911ad))) (q (q (w 0x146c25b8c810596 0x116e27f88cf0a02 0x108c34f893711a5 0x230c46083250d7e) (w 0x26dc5b68c9b07be 0x12dc60e8c81102a 0x233c26985010a36 0x116c46d88d909fe)) (q (w 0x10962e584248847 0x1404211846b1109 0x143c2ff84b88847 0x119c26387651666) (w 0x233c280842511ae 0x236421188c509fe 0x177c5a088d6884b 0x114c28d84b71902))))) (q (q (q (q (w 0x1096280842511a6 0x1ae435d84b71901 0x109446d842704e2 0x233c2808423118a) (w 0x1096280846509fe 0x116e18a83e51625 0x1692234c6c911b1 0x11c6558846f994a)) (q (w 0x11ce2e5845111a5 0x15f2240c18f0001 0x1f9a256c5c908e6 0x4bc7a3855d1672) (w 0x109443284ad0b92 0x172423988cf0d42 0x11ce21288650d42 0x1bbc0008a850ce9))) (q (q (w 0x169424284c7097a 0x1aa434b8a3511ae 0x17fc303860b0d46 0x3074366846911b6) (w 0x2ac436188c7105a 0x200c3fc89b713a2 0x11ce46288cf08e6 0x106420e83dd04b5)) (q (w 0x12b603a815484b7 0x12140d7804910ca 0x234c46b851104b6 0x17fc303860b0d52) (w 0x3074366846911b6 0x1b0c40189b71562 0x231c23984fd09ce 0x1264628d65105a)))) (q (q (q (w 0x114c263807508d9 0x181c46988d70ad2 0x172436681af8bfe 0x13f427380490d42) (w 0x1d42a2404988e6 0x61403f81550fd2 0x1a943708d470836 0x26dc55889c707be)) (q (w 0x22142128865102a 0x146c64085e308d6 0x1a842e481af096e 0x13f44048a0f09ce) (w 0x12440787fb105a 0x61646b8473118a 0x105c46183d30a81 0x2fbc33582e1129e))) (q (q (w 0x61446d84850c7e 0x20544db88d7098e 0xa4c361846b07a2 0x172425b851b1902) (w 0x203c3fd84fd0d42 0x12623988c50092 0x6160ee8427086d 0x109c12c83f10ddd)) (q (w 0x6161c58184835f 0x15a12ccad50495 0x1284231425b844e 0x106e2bf844887e3) (w 0x4c00480110889 0x118e1868a7c8893 0x131c2a985090001 0x11b62ee8f0488d3)))))) (q (q (q (q (q (w 0x1202239c1311181 0x280c02b4481898e 0x12c649786928943 0x1ea25fc61f00ad) (w 0x287203dc0751322 0x37da264c3170b96 0x3a2426a8de506e2 0x8ac2b68af90c3a)) (q (w 0x1cc77e44d58bba 0xf7c26a8865001a 0x1a9418b882110da 0x1ce43e84c910f2) (w 0x139410180cb1871 0x13562ee85a71be6 0x32fc61183d316cd 0x21841e8800710d2))) (q (q (w 0x146c290850d1ef2 0x219426a861d1d12 0x17745a0854d0826 0x134c27280cb0d3e) (w 0x1ec3648815136e 0x21f4039886708a6 0x1a942648879062e 0xe4c537400790fe)) (q (w 0x13940038df706f6 0x114c03d84d30d3e 0x132443c807310ce 0x21f418b86dd0826) (w 0xf7c65f400790fe 0x1604349869f10ce 0x452039c4d30642 0x1f4c433839387be)))) (q (q (q (w 0x200c4db80731bee 0x319c53386a10406 0x14cc43081b90a5e 0x375443c85cb1322) (w 0x1c59b861108ca 0x1ca264c31710fa 0x21e42e586a11382 0x2cdc6fb8c671076)) (q (w 0x2184272852f08ca 0x112c03d853309a6 0x1c43e83170992 0x15c0e6886880e7) (w 0x172c52480b50ae2 0x21b43088dd510f2 0x1c43e83171042 0x1ce59b807310ca))) (q (q (w 0x1a03dc6b3166d 0x1e003846500e6 0x19ba039c15f02c5 0x379a05ac305099a) (w 0x12f4083415f850e 0x35c459b4107890a 0x172c106849a82c7 0x1fe453988030ef6)) (q (w 0x202455142879492 0xaf42d443178f0a 0xc5c1c78181057b 0x10b420c894f0132) (w 0x10b618a83d50d56 0x132625e84750e21 0x1ac4209861b02c5 0x58e00388810dee))))) (q (q (q (q (w 0x1a7434a8d3916d1 0x1bdc0b188790b96 0x172400388810d62 0x18fc744416390fa) (w 0x1bdc376851f0a5e 0x58c08a83d310fa 0x220435884650372 0x14cc4304163800e)) (q (w 0xeac033416382c6 0x2841b3897680cf 0x10c40018b7107ee 0x2a4443e83030036) (w 0xe0b1886b06fe 0xdfc1288a110b2d 0x1356382887c86cf 0x21ac1b3800310c9))) (q (q (w 0x123c3fa400382c6 0xc0c2ee87c9166e 0x58c435837f10fa 0x135c49b8b3686cf) (w 0xc1e18383670652 0x21d41b3c5cb1135 0x266c3fc84fd0d42 0x15c183887913c6)) (q (w 0xc1dd83bf10ca 0x21ac033886908ca 0xf1402b400382c6 0x58e003886a80cf) (w 0x3142183cadb166d 0x123e4e38785141e 0x28446fb898d0df1 0x13c61dd8385178a)))) (q (q (q (w 0x1abc4f889f30ee1 0x1b6a27cc3e5062a 0x13e443283bb0c4a 0x1ec269887d0e0a) (w 0x11940018867190e 0x15c26a830689f3 0xa26ac07b09f2 0x11944bd44f98d32)) (q (w 0x144e29988988a1b 0x5cc272451592f6 0x5ce1c380ef1726 0x23e3468b3d011d) (w 0x50229cc70100ad 0x225205ec13f017a 0x13d2080c8610202 0x14ee2698697097a))) (q (q (w 0x10f621e84410b61 0x237a2a0c42510c9 0x1a7c00145538102 0x158622184e48abb) (w 0x15dc1f48b3914d9 0x15f4097846100c2 0xac615880568ad3 0x23a4280856910cd)) (q (w 0x33c164456d89fa 0x15c3798f690e9a 0x80c10682090422 0x15d444388e11062) (w 0x172c35087f70fae 0x1fe43bd8a730936 0x23b42e586a11006 0x20c42998c8b1a9a)))))))) (q (q (q (q (q (q (q (w 0x1a82164c56d09fa 0x11422b8c5cb095e 0x15c447944518bbe 0x3cf22cbc45111da) (w 0x8522cdc5310a42 0x221c71f8e2d1aae 0x82410888dd0b36 0x20c42cb882b1546)) (q (w 0x274447981f511c2 0x23b42e586a10ff2 0x84410a459788a2 0x38b43668d570412) (w 0x27440fa85711056 0x8562e586a10ff2 0x140443382c90b2d 0x23a42698b3d0ada))) (q (q (w 0xb2627e850110ce 0x29cc401877b0935 0x8d452c449b8ff2 0x21b421e893900c2) (w 0x1aa42488b7e8adb 0x1e6405b823908be 0x35c50e807904ba 0x1f5c27e86050ada)) (q (w 0x271c5ac88030ef6 0x1d0402b830d0fee 0x20ac10882090406 0x1fe44e885011066) (w 0x274436685cb0d42 0x1e62e586a10ff2 0x61a0c9c19306b1 0xc0466f42398df6)))) (q (q (q (w 0x9e613c80568603 0x2cf409e810d0885 0x134c40d84e500c2 0x57c00943598716) (w 0xeac1ac800f0656 0x147c29786b707ce 0x43409d400f8a66 0x3c4c5ca86f88277)) (q (w 0x57e5e283bb1422 0xd421acca111729 0xd52248c22b063e 0x297400a456d972a) (w 0x74461a457194de 0x3c3a2cbc019123e 0x1845f2817706b2 0x165c46b8bf309ca))) (q (q (w 0x166e1158b768b2f 0x247a2cbc0e90b2d 0xe2c2cec8d70032 0x21f22cbc5970712) (w 0x4521b2c59706ca 0x11941e64597873e 0xa4c21645a586ca 0x16b64c283cd0b4f)) (q (w 0x21542e388f108ca 0x6446b890906ca 0xf4c2cb45b3923e 0xc740fd857b0836) (w 0x4520fdc01911ae 0x1a644c3457b8366 0x15ec1e983d916ca 0x80415282650b92))))) (q (q (q (q (w 0x38c789823f03f6 0x23c418e87d301ee 0xf141118985085a 0x21f40d985a50526) (w 0x227448488550b66 0x247c00c88d706ca 0x8063478a0c83f7 0x24241b288550b59)) (q (w 0xdec4788465123e 0x247c00c88d703f6 0xe24473857083f7 0x2844789856c878b) (w 0x169c014456d94de 0x21f42b6837b11e2 0x6446b8855078a 0x305a2b8c465130a))) (q (q (w 0x201c4b3897917ae 0x1b8c4788537036a 0x15b44e38a0f06f6 0x21f40d98b6d0f1e) (w 0x261c35783d9078a 0x227448481fb0ae2 0x247c00c88d706ca 0x21f41c48256836b)) (q (w 0x235c11581b50a02 0x235a0fdc91f0032 0x95e5ad80190b8e 0x13f443e856912cd) (w 0x23c41ea85970a02 0x6e448481fb04ae 0x247c1b2889d036a 0x5e60bc89ec836b)))) (q (q (q (w 0x17d20fdc37f073e 0xdfc1fc8cf30682 0x16ac6714257884e 0x259c26985c30e9a) (w 0x7f45648d6101f6 0x1dc450789c707ca 0xc541b2889d066e 0x12dc72443419212)) (q (w 0x9c627f896704e2 0xd044c381b5084e 0xbd423283ce8683 0x6122b8c427030e) (w 0x15c6198857119fe 0x261c56480fb17f5 0x21f41c581dd0ae2 0xcdc3b889c70682))) (q (q (w 0x24241b28315036a 0x21f41c580fe8683 0x22741a080cb01a2 0x166a07fc1b506ca) (w 0x3c4a1a0c1b5070a 0x8ac1a0857186e2 0x109c4c3873912f2 0x15c484815f130a)) (q (w 0x235c1c2856d076e 0x15c21a0c1b501fe 0x166c07f88d70456 0x6d407f88d7070a) (w 0xc8c0f580148ae3 0x6d413f838517e6 0x261a13fc0ff11ae 0x1f445918aff17ce)))))) (q (q (q (q (q (w 0x146c62986cb101e 0x25e448486ab09ca 0xedc02b857117be 0x2fcc0af89850ada) (w 0xe1413f83510406 0x9fe07f88d7036a 0x21f439c8271130d 0x15c44bc827f01de)) (q (w 0x26141db80570682 0x235c1c2815f0ada 0x3fe0da890901fe 0x3c4c0bd869f1ab5) (w 0x20543bd8b9911ae 0x22742328985183a 0x242401c887d06ca 0x3fc4788257130e))) (q (q (w 0xc3c3a64271836a 0x3de44c2427f9212 0x9c418e88d708ca 0x32c07f88f11212) (w 0x7ec5ef8ef484e3 0x2fcc4c2805712f2 0x9c4128817d182e 0x6d407f88f106fe)) (q (w 0x340426b85b682fb 0x9fc2e481fb1bca 0x22740be88d701a2 0x9c401c887d06ca) (w 0x5e40da80ff11e2 0x6d407f88f106fe 0xca463c801482f3 0x9c40bc8691064e)))) (q (q (q (w 0x2d6a07fc0ff11e2 0x3fc0da81798072 0x540f5832e82fb 0x259a00ac17d0d22) (w 0x72427e813f0222 0x21f4030826314ea 0x7e407f81b50a02 0xe2c5ad413f83e6)) (q (w 0x3fc0da813f02fb 0x7ce28080fe827f 0x7cc43e838b1019 0x6d409f8015018e) (w 0x2fb421582e2802b 0x2f7c59187950aee 0xd44101822b12f2 0x1f440f9887d01de))) (q (q (w 0x261402b8aa3101e 0xe142b6815f076e 0x31e00a81b51212 0x3fc09fc5691dcd) (w 0x17320afc0ff16b6 0x17452285810896 0x278c34987771376 0x25e42698697041a)) (q (w 0x242427e845112ce 0x31c46b801501fe 0x8e41df80570d62 0x2b2200ac87d036a) (w 0x32c4e380610182 0x261c350874d0fee 0x235c484830f002a 0x57c43e8819018e))))) (q (q (q (q (w 0x541668984802b 0x57c484887d1032 0x6d40be80ff0a02 0x5e4478401581fe) (w 0x560da80ff002a 0xdc202ec21d00ad 0x172457c40c18456 0x351c1ef85ff022a)) (q (w 0x1f744788029130e 0x540608f130f5e 0x306115828f130a 0x304063c70d123d) (w 0x23c2060c015063e 0x227406880ff97b2 0xd244b3415f86ca 0xcf410184ff1ba6))) (q (q (w 0xdfc60e88150ef6 0x227406885c902be 0x247c147898506ca 0x355c0e5415f8032) (w 0x180c3bd89d1067a 0x1fe418983110c16 0x1a843a6850f1006 0x215449c80d102be)) (q (w 0xa3c4c28365113a 0x1c446b0896682bf 0x95c21383f311e2 0x540af89870d7a) (w 0x247c1b2889d0a02 0x1c446ad415f8032 0x5435e842702f3 0x37920bec019123e)))) (q (q (q (w 0x134c38a805101f2 0x259c2ef869f0692 0xdfc092836509fe 0x3fc46b8019123e) (w 0x57c1e9817d130e 0x227446b80d10a02 0x3e6147898506ca 0x323c3a685c91329)) (q (w 0x5407c868f0616 0xd9444e88d701a2 0x140409281da81f3 0x3e402b822706ca) (w 0x3040d980c681f3 0xd9444e80f9063e 0xe141ac40c1802a 0xe1451c8015074a))) (q (q (w 0x3c4c3d740c7802a 0x261c35e8029188a 0x15b41bd88f107be 0x3e61e98985002a) (w 0xeb402b8bdf0d99 0x4543fc89d101f2 0x31c48f81b30d42 0x261400a8365113a)) (q (w 0x3e6060839f051e 0x1af421383f302f1 0x6448f8501130e 0x287400a80f911ae) (w 0xa3c4c280c1073e 0x21f422889788183 0x24e442a82150182 0x5207cc365113a))))))) (q (q (q (q (q (q (w 0x3bc24840ff85ba 0xe2407f805717be 0x21f400a80f911ae 0x21f440c8e3f0182) (w 0x3c4b340f98182 0x247c00a8301043e 0x30443e800f8032 0xf1207fc0f9130a)) (q (w 0x3fc46b815f8762 0x21f400a80f9130a 0x57c00a40c18182 0x25e42c88a7c81f3) (w 0x247c01c88f1061a 0x172406081ed0032 0xe4478830d143a 0x7b207fc019123e))) (q (q (w 0x57e50e85c90182 0xe2c4bc80611525 0x57c2e48019123e 0x2c7440a877b066a) (w 0x23c41868a1d01fe 0x261c00c891f0072 0x109c2c381ae81ff 0x30409f415f8b1e)) (q (w 0x3fc35e83f302be 0x247c1c5800f130a 0x3e06080150032 0xc7c1c483a516f5) (w 0x3fe00788d7002a 0x2f7c47881ab1a8d 0x12442e380610282 0x5468c80ef00ae)))) (q (q (q (w 0x235c07c89850712 0x146c62940f9801e 0x3bc5f984e50242 0x163c090c31f0712) (w 0x3fc48f80f9130e 0x54060800f11ae 0x3e06085691dce 0x31a207cc40313d9)) (q (w 0x298c01440ff801e 0x1bf45de413f8b1e 0x1e3c27f8a0f12ce 0x4fc4c383df16da) (w 0x2274060801506ae 0x235c07f898506ca 0x57e007887d0032 0x4243528bdf13a9))) (q (q (w 0xf4c1ca898700ae 0x27b407c8d190ada 0xc7c0af88f106f6 0x104c00c81b311ae) (w 0x30400a8365113a 0x3fc4c2800f10fa 0x3e4063891e81f3 0x170c0ce83f0818f)) (q (w 0x271c230857d09a6 0x13fc2e4877112ce 0x235c068806f1372 0x23c41b2889d018e) (w 0x30407c891f031a 0x3e007887d002a 0x15a00ac29307a1 0xf0c02b40c1876e))))) (q (q (q (q (w 0x3e61d98056818f 0x15a07fc3bd00ad 0xbe402b41098446 0x5e610b805682bf) (w 0x15a0bec22500ad 0xed402b419d875a 0x6d61568056835f 0x15a0e5c62300ad)) (q (w 0xa4c1e741db8c26 0x7ce14983cc83db 0x15a0fcc2bb00ad 0xa4c11941fb8566) (w 0x8763158056842f 0xa2210fc2b700ad 0xbd402b42238526 0x89e1e48056844b))) (q (q (w 0x15a119c27d00ad 0xa4c318406d80da 0x94630b80568473 0x15a12bc28100ad) (w 0x1ac02b4271854a 0x9f61498a7080d7 0x15a13fca5700ad 0x2e8402b42819572)) (q (w 0xa3e61980568513 0x15a152c2931791 0x2c2402b42ad974e 0xade41f80568567) (w 0x15a15dcd0300ad 0x2ebc02b42dd956a 0xbe66a1805685eb 0x15a0abc29302ad)))) (q (q (q (w 0x37e402b4301988a 0x95612a80568653 0x15a197c71900ad 0x3b1c02b43419c5e) (w 0xd962e9805686b3 0x15a1b8cf4500ad 0x153402b43959efa 0xeb63ef8056874b)) (q (w 0x15a051c0a300ad 0x1b4402b43b38c5a 0xede6268056876b 0xa21dec7bf00ad) (w 0xa4c01d40298526 0xefe149893e8077 0x15a021c04300ad 0x21ec02b43c392fe))) (q (q (w 0xf2656d8056878b 0x15a1e6c85300ad 0x78402b42df85be 0x49e093805683c3) (w 0x15a013c02700ad 0xac02b43cf9986 0xf4664f80568057 0x15a08ec2930239)) (q (w 0xb5402b40a5814a 0xfc63a7805685ab 0x15a117c22f00ad 0x3b4402b41cd839a) (w 0x5be0b78056884f 0x15a215c74300ad 0x276402b44d78f5e 0x1614980048a9b)))))) (q (q (q (q (q (w 0x15a130c26100ad 0x5fc02b42a7854e 0x6560ca805682ff 0x15a016c2930059) (w 0xc1c02b429388da 0xc1e35983c880af 0x1fd21e4c0ef1bed 0x44004846d8172)) (q (w 0x12541b88be88adb 0x383a244c4890926 0x4c2b644938bba 0xd1c11d85ae8adb) (w 0x361c04c8d7a8477 0x26dc2ba8417022a 0xd1e2e586a11006 0x7c212cc25904d5))) (q (q (w 0x2f3433741038206 0x1b2470082d283e3 0x3da45fa89ee85a7 0xb4a2b8c413061a) (w 0x15ee4cd89d11aa6 0xc342d48c550a31 0x15ea2c0c3dd07b6 0x20122bdc99b019a)) (q (w 0x14044be858781fa 0x165e28084651312 0x165c2cdc5db0e15 0x159c3b445978a02) (w 0x9062cb82408b4b 0x124a0c8c1910a85 0xe1416e44938406 0x103c0af854c85bb)))) (q (q (q (w 0x1ad44da868b05ba 0x72c03386db0d66 0xb7611a82b480cf 0x22222cbc5010e7d) (w 0x57c21445a78eda 0x36c1e88ee28b5b 0x9ca1e8c1090712 0x2252139c01b0396)) (q (w 0x163c2be88a10f1a 0x1b841e982a08b67 0x16d635286350b82 0x3ae07580550281) (w 0x1841f4812f14d9 0x10b444443e98aee 0xfc40ce85b7910e 0xfc644e8825026e))) (q (q (w 0x395a2dec4d30b85 0x271c1ad82350f36 0xf5418a87250fee 0x170e36184fb0b66) (w 0x221c2b387691cad 0x22240f986c30b86 0x222c0fb83f1113a 0x91c5e080248b87)) (q (w 0x962e1889d0ace 0x355c44c8e01008d 0x21845e181210922 0x359409f86bd0516) (w 0x30dc4db89d11142 0x16cc39288030ff2 0xec444f8025110e 0x22741f885c3063e))))) (q (q (q (q (w 0x222c446882503ee 0x3dc05c8df6804b 0xf34023c0ef01c6 0x2aa445040b989ae) (w 0x22644ad889f0052 0xd4c127822b0f36 0x11c39287f913a2 0x16cc1c4886109f6)) (q (w 0x333c232412186f6 0x19341ea889f027f 0x2094090831f1112 0x21843928803136e) (w 0x4861bd88870712 0xec444483d5027d 0x4fe3928803136e 0x227c01d8c371141))) (q (q (w 0x21844438121027e 0xee392838906f6 0x92090c1bd10c1 0xee445889d0076) (w 0x227c1bd80b90b6d 0xec012888b104a 0x1a3c07288a0827f 0x13ec1db888903ae)) (q (w 0x9439287f70172 0x72c659888b008e 0x16cc44e803b027e 0xf1472b41bd910e) (w 0x2c540de41d78d86 0x32a201dc03b027e 0x285c44a86351a0e 0x22842d983df0f1a)))) (q (q (q (w 0xdec27d828b110e 0x227401d857f0642 0x9439287f7141e 0x275c44440259116) (w 0x225431a84d319c6 0x30dc3c68a17113e 0x1c943fb8a0f0b66 0xee14588a109f6)) (q (w 0x4fe35783d903d1 0xec44382491129 0x104460e889e837b 0x1a9472b41e98dbe) (w 0x27443fb8a0f03d2 0x18d40de87250ff2 0x221c2b387690c86 0x13ec14588a10076))) (q (q (w 0x6f609f80728077 0x1c4a01dc03b1139 0x163c25841e9897e 0x26a445086a31112) (w 0x224c2df850f0d8e 0x26541a085ff113e 0x156c16f8365075a 0x1c943fc89d1010a)) (q (w 0x8f412e41f78076 0x227a078c76101e2 0x1c943fc81d70af6 0x57c132838310c2) (w 0x91c101889d09f6 0x227a124c88d104a 0x1ccc34382731c76 0x924444813f1142))))))))) (q (q (q (q (q (q (q (q (w 0x99444c838310c2 0x227427d815f03d2 0x1c944468825048e 0x80c4458025110a) (w 0x82407882d2827f 0x7dc006889907b6 0x1fdc4e3888d104a 0x26e410187f913a2)) (q (w 0x222c39288030ef6 0x169a078c025110a 0x22744468825039a 0x2214078889f03d3) (w 0x4fc443888b004a 0x164431e889881e3 0x4fe2e482030bfe 0x75e44f81d71139))) (q (q (w 0x20940de8889163a 0x1c943fc89d1111a 0x4fc4458025110a 0x1ac413941f781e2) (w 0x924366889e8493 0x1c943fc89d1113a 0x3c409f8025110a 0x1fe2078c1f71142)) (q (w 0x200c3bd80f10552 0x75c01288850e4a 0x1dec0788b291112 0x9444287251006) (w 0x4fe257872481e3 0x266406b80170b7d 0x227c232895b0a02 0xc2c1888313027e)))) (q (q (q (w 0x22344128335067a 0x16cc39288030ef6 0x55c4444017910a 0x1c3c44f80151c76) (w 0x2cbc392889d198e 0x156c4ca87c10406 0x5c1068899010a 0x9444280f10076)) (q (w 0x962498334802f 0x12dc28d8b071126 0x1fe44e888030ef6 0x2274232889f0e4a) (w 0x5c228825e8077 0x13f444a403b8076 0x3c635186c8810b 0x6dc26384c904d9))) (q (q (w 0x274445080f1090a 0x227460e80f18ff2 0x221439287f913a2 0x4fe232889f0076) (w 0x4fc0abc0ef04bd 0x22720dbc03b110a 0x4fa046c68f011a 0x2340f9413f8a02)) (q (w 0xe241aa849106a2 0x6dc09f88610456 0x227201dc03b110a 0x1d3201dc03b072a) (w 0x226400b85cb160e 0x1c943fc89d10076 0x22642e581e8811b 0x227c44580170076))))) (q (q (q (q (w 0x2240908418827f 0x395c618831907a6 0x147c4da84650d32 0x6c44481bd1142) (w 0x26dc4468825039a 0x227c44587251006 0x221444e813f110e 0x228424285ac8243)) (q (w 0x27442ff889d183a 0x1b3409087250ff2 0x1c943fc89d10242 0xd1c03c823a827f) (w 0x307458383350412 0x13dc288876f0fc2 0xb4c6ab8e010ec2 0x484046882b027e))) (q (q (w 0x1fe43eb877b13a2 0x221439287f71006 0x15d42e5888b111a 0x23601d8899002e) (w 0x1b2435584d71111 0x23439287f913a2 0x4fe08487d28243 0x48604681570241)) (q (w 0x221a09fc0ef027d 0xaec4e58889052e 0x22642e5888b104a 0x23407780170076) (w 0x23409b83d082af 0x486232812104be 0x1c9209bc3b5110d 0x6de090889f0b16)))) (q (q (q (w 0xf4c57a80930425 0x1af44888301110e 0x79411981b71142 0x55c1448861008e) (w 0xa344d482031112 0x226400b888d104a 0x1fe44e883310076 0x222c090889f0e4a)) (q (w 0x1740234157811a 0x2224084815f0512 0x172c4458825052e 0x22742ff808d002e) (w 0x227c01d889902ae 0x4de04681370242 0x4dc0ce8aa31111 0x1fe44e88121113e))) (q (q (w 0x3512046c08d0e4a 0x119444f41218712 0x1c943fc89d11656 0x4de046803b1132) (w 0x80c225812104bd 0x1ca42ca8593110a 0x29cc00b85750b96 0x23409b87250ff2)) (q (w 0x78a090c03b1132 0x1e5403080ab1b26 0x221407785e10712 0x18fc2808861050e) (w 0x17fc44e8e570dee 0x2744595889f0242 0x209409b87250ff2 0x23401d8899002e)))))) (q (q (q (q (q (w 0x1846c980ac8157 0x2ac07783890f2a 0x2344128287110a 0x97c01d8899002e) (w 0x2744554889f08ca 0x228404687250ff2 0x5e01d88990156 0x114c0778aa502e5)) (q (w 0x22140658e2c8077 0x114c01d84d309ca 0x140427e8861112a 0xee39287f9002e) (w 0x168404f86ff03e1 0xe942ee80310942 0x18a018c22503f2 0xc8419187c10462))) (q (q (w 0x18e39287f913a2 0x22745838c030669 0x2214401877b0bfe 0x1b3439287f913a2) (w 0x114c39287f913a2 0x2345518708811b 0x1fe44e880170826 0x18c5b9408d8e4a)) (q (w 0x1c9400b80f10d4a 0x28a2031c08d0076 0x27e00b811d0d02 0x274404f8c1d1141) (w 0x22242ff808d0ff2 0x27e392889d1c76 0xcd406582030ef9 0x1b1c4428679066e)))) (q (q (q (w 0x27c401877b00c6 0x227439287f913a2 0x96c093803080c7 0x227423382fd097e) (w 0x5c01d808d00c6 0x222418780248063 0x1c1438f8bb5110a 0x1c94401877b002e)) (q (w 0x2274018889f0c2a 0x96018889f12b6 0x33ca018c303002d 0xfe41bf82a11c52) (w 0xc600b80310d32 0x1bfc2a7873f05a1 0x12f4726403b802e 0xc0c0c288610076))) (q (q (w 0xe2c673403b802e 0x18c29d810080c7 0x1cfc18a835d01f6 0xfcc1fd8ad71112) (w 0xc4443803b07a6 0x1c943fb89c7002e 0xee2f08b568063 0x1bfc56b851d0dd2)) (q (w 0x242031c0170606 0x130c587847700be 0x155444985e118a6 0x3ec0318c310aa2) (w 0x13d400b86ff0d2e 0x18e34b84d301f6 0xfe44448cd7110d 0x271c00b83d307e6))))) (q (q (q (q (w 0x39aa046c7250fee 0x130c3aa409f8d2e 0x234618809f1126 0x1a5c00b86ff00c6) (w 0xb4a018c031010a 0x2ca435586c7016e 0x26a42c88a1c80c7 0x9bc22d40859652)) (q (w 0xbe40fd8887011b 0x2aa42ff82fd1992 0x1fdc3c280170d8e 0x228404288850d5e) (w 0x274401288990062 0x1c94401877b0ff2 0x2144428aa90212 0x9444c80311142))) (q (q (w 0x200c3bd87f913a2 0x1acc72b409f8e4a 0x184472b40ab913e 0x227c38280ab0db6) (w 0x227c17f80ab802e 0x1dec00b8413013e 0x9444c87251006 0xe9c554889e813f)) (q (w 0x1fe44e880170756 0x228401288990e4a 0x5e04f88890062 0x228400b87870155) (w 0x3a00bc89d0062 0x19a012c5cb06ee 0x9040074031845e 0x63c6d940679102)))) (q (q (q (w 0x2ae2358016813f 0xf5a056c2a311e9 0x25f407e801703a6 0x262447a8383015a) (w 0x119403380df11b6 0x15a2056c067022e 0x25f427e896b08a2 0x4062b4896a81e3)) (q (w 0x37c46d84fd03ea 0xcbc593411781e2 0x844104890d01ae 0x21745a1874d052e) (w 0x3f400b830d1282 0x47605680df11b6 0x10b448683c50611 0x109c08e85cb001e))) (q (q (w 0x5c092885d01d2 0x37c46d80f101fa 0x248a08bc117015a 0x5c07481170e96) (w 0x37c46d80f101fa 0xde45ba816e81fb 0x40208bc0fd1312 0x40635084fd0b96)) (q (w 0x5c0d786d51219 0x248c0e0853302de 0x236c18689f1022e 0x3f44c480ad01be) (w 0x404401877b136e 0x3f62998016815b 0x1194056c0ad01e1 0x4062be83e881e3))))))) (q (q (q (q (q (q (w 0x45e2298aa7187d 0x236c07885871311 0x25f206fc0ad01be 0x2b400780df0b36) (w 0x3fc00b406780ce 0x37e0748016815b 0x10e202ac0550889 0x344a074c22506f2)) (q (w 0x317c1d083990346 0x16c05e8dda81e3 0x40426c849e81ff 0x17843da857d08c2) (w 0x11a43aa411d80c2 0x49e263814c8243 0x2caa09bc4d31bc9 0x5a0a6c7f913a2))) (q (q (w 0x12446c40f581ea 0x5f415841579182 0x13843384027804e 0x15b4222815482df) (w 0x5ce00980090022 0x301a0c2c3811dad 0x63c5f041a383ba 0x2d1426f8480835f)) (q (w 0x9aa0dbc42905e2 0x55403086730b72 0x19ca0dec4fb098e 0x170433641c1898e) (w 0x137420586f083a7 0x3754307890883af 0x241428d84b70ada 0x1a820eec501024a)))) (q (q (q (w 0xdfc1a441e98936 0x89414882b083e3 0x148400b41f784fe 0x8be29180168427) (w 0x8c664187591309 0x8ee06082250561 0x1eda120c68b171d 0x926030822915e2)) (q (w 0x1dc409e89c708ad 0x234c13e8b890066 0x2b5411a82030492 0xc0c15a85e10442) (w 0x18401c88ed0716 0x61c37f8978849f 0x119c0d1418780ce 0xc0c39682208347))) (q (q (w 0x61c186838b12f2 0x61e01c88ed11a6 0x19a0d1c3030345 0x2f3c21d425b897a) (w 0x29cc0af85e11926 0x1a843fb87f90fae 0x14a426381f50b96 0x19a12fc9291272)) (q (w 0x16b4242826d983a 0x1fe44e885ff041a 0x1512137c5910d42 0xccc09642738232) (w 0xc4439a8b4f0b32 0x84011427f861a 0x8613f821101a6 0x175c20e8097012a))))) (q (q (q (q (w 0x1b841f083e30a2e 0x33423d848304e6 0x11f401040238fc6 0x25c04a86df0a8a) (w 0x19c1f18517089a 0x283c3e88501024e 0x1674404880f1026 0xcc420986790d8e)) (q (w 0x1cbc3f187bd1c82 0xb8420c877b019a 0x864db85d7083a 0x34e35287ef0ca1) (w 0xce2139c73b0d8d 0x9cc351859d0a02 0x1c8426880d300ce 0x8419a800b0412))) (q (q (w 0x33472083310826 0x175c20c83d30ef6 0x16244d2400b936e 0x8633d8677066a) (w 0xa2139c5291089 0x49c0af8b4503ae 0x963618025090a 0x2c283802301a5)) (q (w 0x390437086df07c2 0x26dc4048a0f1026 0x354c40787d10e5e 0x20543bd8021019a) (w 0x120c00540238d8e 0x19c01181190a8a 0x354c01080250fc6 0x20544db877b019a)))) (q (q (q (w 0x13fc13986c7134a 0x208c474400b9c82 0xce448083d30806 0x1a943558067020e) (w 0x390427f800b0d46 0x102005c5010032 0x9cc2e5857505ae 0x167413784ae8043)) (q (w 0x140420983310016 0x16ec298856c8047 0x141420e82e10cde 0x107c23f812b002e) (w 0x1dec0668d53067a 0x18142ff8125136e 0x8413784c70c02 0x104c198800b0b3a))) (q (q (w 0x172c2e4850109fe 0x9b2005c0230d42 0x172c0058815004a 0x14042ce80230d42) (w 0x97a005c3310826 0x2e280800b09fe 0x3b745a084b70891 0x146c22984c70bb6)) (q (w 0x8e24280668043 0x199a012c501000d 0x740c182bf03ce 0x210454680990162) (w 0x2d4c20c89b91712 0xf7c4db877b0f06 0xa63528df5003b 0x2c607d80cb1285)))))) (q (q (q (q (q (w 0xae2083c3af002d 0x5a08cc58f08c2 0x368c06240f981f2 0x1e3c6ab8470824f) (w 0x4ae3bf89c713a2 0xe3c40a82951b2d 0xc5418b894f1546 0x6c20c1c6ab07aa)) (q (w 0x6c65ac835b057e 0x41627e81051a35 0xf401f8b9d1061 0x83470f8b88807b) (w 0x3540678632807f 0x79e0e6801883af 0x3494167829310f1 0x13e4433876d0b92))) (q (q (w 0x104c410886d10d2 0xdc31f85010036 0xde0f781e708ca 0x1c790806903b9) (w 0x14cc00b803700ce 0x14bc2b6400783ce 0x15b2003c51f000e 0x1a8201bc21d04a2)) (q (w 0x203c16587fb073e 0x46425b86cd0ada 0x13fc4bd896309a6 0xde28d80370bfe) (w 0xdc00583291309 0x146c66840378a36 0x26141658069896e 0x15b208cc00b12d2)))) (q (q (q (w 0xb2c0eec4b70a36 0x4644b1801903cf 0x344157411989fe 0x11ac25b80170ada) (w 0xde01b81190a36 0x2414269869f1b79 0x3d2a08cc96311da 0x94620c821d936e)) (q (w 0x97e068875702d5 0x97c136c8151839 0xf8c16085a9012a 0x94603381b304a2) (w 0x97e09286b7000d 0xcf40968211169d 0x16a43bd872f012e 0xc4c16083e31006))) (q (q (w 0x1d3408a86a10622 0x14a403385cb0e7a 0x25a442c893d006e 0x344092801908ca) (w 0x13fc280800b0366 0x14a42328968812f 0x13fc04b89f50032 0x25e00580d10a02)) (q (w 0x97c00c852912d1 0x834280853f0b96 0x2aac3b984ff0f2e 0x2c0d980d1012e) (w 0x25e0f389788017 0x3341f1820b024d 0x1dec20c841d067a 0x25c033826d136e))))) (q (q (q (q (w 0x25ec28084ff12c6 0x21340d980d1024a 0x143204bc00b1262 0x25c361800b0a02) (w 0x4943588006812f 0x3342808036819b 0x107201bc097024a 0x17840af82511ea2)) (q (w 0x6cc0688979098e 0x3c84482825f12f6 0xdc280884d00ce 0x1404055800b012e) (w 0x46c26f84f48017 0x8400c40378d3e 0x19a005c00b0a02 0x1c6c062401989b6))) (q (q (w 0x3360e38016812f 0x2482047c08f022d 0x1eac48f411788ca 0xde474e411b8896) (w 0x71e18e89fa824f 0xa0a0f3c69f0e29 0x15f4097420b8c22 0x94607b872a825f)) (q (w 0x8c212fc5db1e59 0xc147b642318b0a 0x9be54282d484db 0x12e2139c4fb0f11) (w 0xcac1e7427f8606 0x3ae1c480ea8507 0x8ea01dc3050075 0x1a94370423b8212)))) (q (q (q (w 0x5fe1f6817e8513 0x27a027c053009d 0x12342a640538706 0xa2e1f58acc813f) (w 0x19a148c6bd00cd 0x1a5c03342938d32 0xa8e35c8066852b 0x19a154c6bb00cd)) (q (w 0x1bdc03342af8b1e 0xafe37f80668573 0x19a165c40300cd 0xddc03342cf8dd2) (w 0xb5631f806685a3 0x19a16bc64700cd 0xfe403342df8dce 0xbfe1f9806685f3))) (q (q (w 0x19a182c55100cd 0xfec03343098812 0xc5e1fe80668623 0x19a18cc40700cd) (w 0x192c033432f880a 0xce626e80668667 0x19a1a0c6f100cd 0x1bbc03343478dda)) (q (w 0xd6e37580668693 0x14b2033c6f500cd 0x1b742a443658dba 0xe0636e854a86ef) (w 0x5a1d2c6dd0a8d 0x53c00b415182a2 0x5c60b88016829f 0x5a0b6c16d002d)))))))) (q (q (q (q (q (q (w 0x14c400b415382a6 0x39e0738016875b 0x5a070c0e1002d 0xf0400b43af8772) (w 0xede1e380168763 0x5a1d4c3a9002d 0x73c00b41d183a2 0x7560ea8016839f)) (q (w 0x5a079c0f3002d 0x5dc00b406d80da 0x5d60ba801682ef 0x5a035c06b002d) (w 0x70c00b41c5838a 0xee625980168387 0x5a113c227002d 0x5740ad4017818e))) (q (q (w 0x1c60ae8070818f 0x14d20adc15d03d9 0x5740f141ed82ba 0x7ce0ae81f283c7) (w 0x521e0c15d0795 0x2744042401582ba 0x21640187f90ef6 0xd1a0aec2d70121)) (q (w 0x2d146b343c785ae 0xf360d283648797 0xe821e7cbab122d 0x3e4119828302a6) (w 0x8ce165834682a7 0xcfa1d0c4fb0eb5 0x2a141b6433f85a2 0xd64131810f1b3e)))) (q (q (q (w 0x9a21b6c23f00c2 0xe0c0618061152a 0x2192061cc0f047e 0x13ec5ab43d18a02) (w 0xe2c0e8843887af 0x349a1f5c30307d3 0x17fc5da853f0762 0x1b6a1f8c7050f4e)) (q (w 0x14bc28f8cc50842 0xfe627e8e4687e7 0x1194126850109a9 0x15a468a424d8e0a) (w 0x13f418187e50b7a 0x440048013049a 0x1adc3598d271d06 0x147c56e84650cfe))) (q (q (w 0x155a126c7050a5e 0xfe41e6c5bd079a 0x14bc12686db0c22 0x93623287050a3e) (w 0x147c29783690025 0x88c10583f886d3 0x9341bc83ab06d2 0x119428f83cd0a5e)) (q (w 0x88c17981d28447 0x93427d87050db2 0x88e1eb809083a7 0xd1c18b8b330622) (w 0xabc38289b505a2 0x11241ff424d83a6 0xabc34382a90546 0x131c27d847685e7))))) (q (q (q (q (w 0xaa41518e8286d3 0xfe62b68c7e8757 0xd1c27081a70b19 0xfee27d82af06b6) (w 0x178426384671461 0xc5c188809087fb 0x8ac11c81088623 0x100e39f853887ff)) (q (w 0x101632b86550001 0x3bc20281a5189d 0x194c140805b0122 0xffc13241a5831e) (w 0x12ac23281a50503 0x69632c85eb0ca6 0x11940d282db0501 0x19642f586530956))) (q (q (w 0xffe28d83f8834b 0x69414082db0806 0x17ac32984ab08ca 0x12ac1ff41a58cb2) (w 0x8ac38742818bd6 0x146c00480110686 0x12ac0d282390ca6 0x15820d2c5eb08ca)) (q (w 0x4c0088403888e 0x2628d80ef0012 0xe140d283890501 0x2f2a008c3fd034a) (w 0xa4c1194013863a 0x96c14a835a834b 0x5360a686a08467 0xf2c19c84750681)))) (q (q (q (w 0x8c33984c70046 0x2fba140c5e1098e 0x196432984c70046 0x63a140c51b0502) (w 0x1841c4879504e6 0x13fc6a388e8880b 0xa447644078366 0x112c01e82ed1262)) (q (w 0x184202836902ae 0x76c2d2840702c6 0x842ff846502e6 0x101402443698a52) (w 0x13fc46f8163007e 0x246c48b81db0b4a 0x271c294836918fe 0x17fc35286c51012))) (q (q (w 0x15bc6a3403f8042 0x22428188ed0f46 0x4940aa807509ce 0x4621b4c021109a) (w 0x6cc64d84ff1a8e 0x17b431b836902c6 0x172c741891b0bde 0x12ac010827b007e)) (q (w 0x26dc4048a0f0a36 0x203c3fd86a1102a 0xa042ff86a50d8a 0x1334016403f8156) (w 0xb62c1815b1516 0x1e4c68d89530831 0x35443b889ab138e 0x169446c88f307be)))))) (q (q (q (q (w 0x4660308465080a 0x4642e585750f9d 0x18423b844b09c6 0x178426384ab19a2) (w 0x8c44bd827b1242 0x17fc140851b0652 0x1c6a08cc03f08ca 0x11e40b4816b0166)) (q (w 0xf8c172829b0eae 0x81c107880307c2 0xa3435081150f2e 0x14a44d943698b96) (w 0x4640b181b306d2 0x25ec13d89210156 0x216449e82310652 0x17fc140851b007e))) (q (q (w 0x1494337411988ca 0x58a118c1190cda 0x3d5c4b4840509fe 0x1fec6a886a111b2) (w 0x105c3c887931336 0x23cc1ef823105c2 0x21c2dd84fb0b4a 0x119425b851b19a2)) (q (w 0x13ec24540878826 0x16ec08c80871242 0x119425b851b19a2 0x8c15183fa810f) (w 0x146c66885bb010e 0x32043c465096e 0xa1465e432987be 0xe0c02986411b9e)))) (q (q (q (w 0x242c5c3832911e6 0x24f442c86a100e6 0x8c2142c00b10fe 0x172c2dd808702be) (w 0x334446c82850b92 0x119408c84b70a36 0x14a44d9887e8463 0x15a443f4285880a)) (q (w 0xa1427e850112d2 0x6cc3ca887e850b 0xa1400743698356 0x2aa142c97b0b96) (w 0x30ac1ef83e1999e 0x3d418f8107069e 0x242c1ec83e0820f 0x200c4db887f020e))) (q (q (w 0x6ac1c941078d42 0x4942e38795058e 0x375a083c331020e 0x79c4d942c78432) (w 0x171c43f82c70ffa 0x30ac12889850bc2 0xf4c1ef82e111e6 0x41c1b481150f2e)) (w 0x20f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1153043564357484640),(1,1139545957937119256),(2,2854823455500970340222920360157337102734000173),(3,9335178484771121963052),(4,1053954475138687072),(5,4362510361),(6,31434506572966152534138886),(7,240),(8,1085497815277674592),(9,9224389968582155886773),(10,9298023808193997938717),(11,103915995889692),(12,122610244370528),(13,141304224686133),(14,130870905743551643613831174),(16,16175112288),(17,141303418437728),(18,83571407331393),(19,6936741470522259316780),(20,38388006756056216910602246),(21,102816484991020),(22,343044672764652042218604419901775644303389),(24,1153060609002479660),(27,968389380887797856),(28,12953510041),(29,140753663541393),(30,170436516552711),(31,132507056971872),(32,1612345848116297735),(33,9445602264933595349036),(34,3984960646211910934573),(35,99516675170369),(36,7084360440960562659373),(38,178125984538628),(39,891813891557957765),(40,8560320680631121092741),(41,824254399589285984),(42,896305396557430921),(43,77380587633843584129925144),(46,8707705475438841454636),(49,8377576093829897025343862163808262),(50,52174774864004437486456014873999548422),(51,9224480053219892379774),(52,138554169589856),(53,79724055724060),(54,77524495597596),(55,57178296066068),(56,918813498284212253),(57,933445175451212475894826467334),(58,14362927207),(60,309516143387879327719340867605),(61,139105066483736),(62,55012803315551214738022551),(63,1823983139865886726),(64,12282175574),(66,13909417057455933186101),(67,8891889145963669618733),(68,14429905049),(70,1414224299761819703),(71,1876121),(72,11678236816),(75,1338799980857118997800977933844484),(79,633898146602533026237223665708),(81,8560118003803140374572),(82,9445602263284059414572),(83,138552827412577),(84,115462748299412),(85,786460),(86,106115556016156),(88,680125461510414389),(90,8892402629997260578912),(91,68629448161616872110954949991909859334),(92,842272642966233132),(93,4686036000204541804589),(94,828750302635253896),(95,9224227824150619791507),(96,106115557138476),(97,864791744037953600),(98,14610114067294798987270),(99,981886983952621597),(100,828746454143213664),(102,95668316930076),(105,38388006913700347622367282),(107,163418362088262686699541282820),(108,563005482449936429),(109,828761848245592211),(111,10268876828),(112,10000424988),(114,1022612829947937540303772672055),(115,99516071190556),(116,9445872482560236585004),(117,99516540985477),(120,75565759779157417605283991),(121,10000310300),(122,12147925020),(124,103916398542876),(126,2072604),(127,7896035225945421062289),(128,118207768723558),(129,11437373174605322534943),(130,51513223661001394067337082204403728402),(131,9297974234509478789185),(132,12148056108),(137,15369781412),(138,57178967228448),(139,105561438552128),(140,16175177824),(141,864765901688840256),(142,1085485720582430822),(143,5010225646143304472153520015196312),(144,77380144830929270897164384),(145,116010691838103),(147,869298640253190172),(148,12282175585),(149,770036486946335111761843560454),(151,118207768846438),(152,100617394790452),(153,1031442520556920885),(155,15369691284),(157,7932928701997742456979),(159,100617461899308),(161,68723436593188),(162,122609909358689),(163,3501389877225516240667385718849260093448437764),(164,11364221272378262659097),(166,68726456885293),(167,102815008776220),(168,102814740275228),(169,9224214307852568068124),(170,132504439955552),(171,9298023804345707298861),(172,11363649242107526488089),(173,9298010295745848385565),(174,1085498912440189054),(175,16174686252),(177,105563317854232),(178,314474551345585507333889687558),(179,9334782164709875376193),(182,10805796892),(183,77380144857966263837900896),(184,10403029020),(185,8892384605701266997313),(186,10805682204),(187,12684894236),(188,11074297900),(189,1107991623487627427),(190,11074052140),(191,58337570707452372943306796),(192,96725650673923516201844767),(193,96718677547955176427921453),(194,7932969247040450273428),(195,68915893008022011106009188),(196,9297888680411887976572),(198,106115422937190),(199,95668317397088),(200,12913288357382577635351),(201,1396168114978594847),(202,869298640253304876),(204,105014837387408),(206,103916399665196),(208,122609909063777),(209,1085473625686089824),(210,9445858996500567613566),(212,1022603456898550883340836593717),(214,9445818464107208638508),(215,7932928709694323851360),(216,7951472116774661223595516512051233),(218,130304812818476),(219,9445818463006288453728),(221,1067478471247413351),(222,77380144614738893912981600),(224,9445818464106941120608),(225,88521357598748),(226,106113677910044),(227,104465887043686),(229,139104396091436),(230,1139543209425674284),(231,88520954880028),(232,106113677860892),(233,1139543209828933734),(234,106113677795356),(235,2150158270166174214993048353546246),(237,132507057872940),(238,128653061783617),(239,106113677795424),(240,1153027620231094316),(241,7084274890715557535773),(243,968378385838825619),(244,468429890140798982),(245,14094344325),(246,1135026966555795485),(247,139104127639596),(248,968380035039117456),(249,9298023808194400591901),(250,563006585048571949),(251,4746561748936031561914460931162156),(252,8707709976288884260908),(253,8707709976289287110700),(254,1396185707433091110),(255,1085473624947957913),(256,1022416631484268646),(261,1139543212647858278),(265,1794076),(266,37782732347136195682344966),(267,8412526036265064235053),(269,1876131),(270,794830351562072013582285905982),(271,8707709976289286914092),(272,1085468677078548633),(273,77380144857933275200733286),(274,12953460780),(275,139100904849436),(279,16980336668),(280,596741506058244221961442689089),(281,9445858996502446194784),(284,9298226494919463764013),(285,869294245294473260),(286,1324114368627269666),(288,1130507972424163494),(290,11745419366),(291,12282290278),(292,564565644466154753050392338532),(293,819750800901554279),(294,139104395731046),(295,72846193315459052356796461),(297,591805463265170990919442301031),(298,106115019997228),(299,129205167022124),(300,70124486759219518130684007),(301,122609975935072),(302,1396146123604926483),(303,132506520756388),(304,1085468676273152044),(310,140753663525009),(311,8707723493684836311084),(312,103915728494636),(313,1085468677011210342),(315,1860047676180676658),(316,102816082649132),(317,16174817376),(318,574473093789347045240344707117),(319,132506990420064),(320,132507056980064),(321,9224353924940186279980),(322,1135032462570651753),(323,463926290513502214),(324,1720444885033402430),(325,14094708658021262041135),(326,59380540940324),(327,8670825501939333521452),(328,16845856894),(329,16577388670),(330,16577650814),(331,4612154428526722211846),(336,72844901930778955745706080),(337,16846250110),(338,131403116462125),(339,6789226074075198193708),(340,16846119038),(341,15570935944),(342,842273746572222508),(343,16576921702),(344,6936768498718703976492),(345,65893984296366659362512940),(346,132504104517785),(347,65893984305373307787018284),(348,141304224686206),(349,842272647127703596),(350,1807979101248653754374),(351,141303418986622),(353,106115020038240),(354,105563317608512),(355,8560118013150130208931),(356,100062068129845),(357,105015911309438),(358,8389460027),(359,131406606360702),(360,132507191197798),(361,1783634368037429314),(362,132507192090750),(363,132507191599230),(366,132504104411175),(367,141302211010686),(369,8560158541698083004518),(372,11585127271180362227738),(373,100616321048678),(374,4686036000205548462125),(377,9261337509270549151846),(378,9445872482560639434796),(379,1153060609606516780),(380,106115691372670),(381,855784546460967014),(382,132504104607788),(383,106115691405438),(384,9224227824150619906092),(386,122610245099646),(387,1153060608599924780),(388,105015642808446),(392,106115691053182),(395,106115691176062),(396,105015911112830),(397,1108009768114151602),(404,38387231992805121109434374),(407,105015911243902),(409,131407411535998),(412,122606217838688),(413,6641512495602214141981),(415,1085476372988543078),(416,1153052361390276734),(417,125909316288644),(418,107598382910851808959569965),(419,9445859000902036734078),(420,9445859000900962992254),(421,463926291318947872),(428,6789149506284060475436),(429,9445859000902036996222),(431,139104127287360),(432,14161469621),(433,6641386348077497352216),(434,1004422574275289185),(435,968380035038519397),(437,572014331643256864),(438,6789226068027817271340),(440,132503299104812),(442,4686036001307274682413),(443,1157563655585259617),(444,139101174472748),(446,10478187535259628896268),(448,1157563658806485089),(456,4612172460517820334109),(458,16175112236),(459,1153060608666984492),(460,855787295844155546),(463,131956697014375),(464,9445818464107208949856),(466,1157557058515492961),(467,106115557187628),(468,106115557187612),(469,1130528864486801508),(470,1679388),(471,106115557138460),(472,139101174472732),(473,140754468429868),(474,103366375415852),(475,139100905971740),(476,13758103580),(478,842272647127654444),(479,1135037413527871533),(480,7084401006900702191645),(481,9445818464107208949804),(482,1085496715362746412),(483,77380476935391134193410174),(484,99516675170328),(485,1153054011731607710),(486,981902924790415457),(487,882811090013700160),(488,98966247841844),(491,9445818464103182770278),(499,1139543209829425305),(500,9445602263833278357532),(501,9445818439364976517148),(504,59156893421057185838655832784967737380),(505,9445872508948784250932),(506,1807979099049630498822),(508,1053962173263904920),(509,77380476912871482493550688),(510,132507124637792),(511,1053954475876876384),(513,89070375157892),(514,1085467026267095136),(515,529893347624971227337911935001),(518,132504104656998),(519,9335106463470297022591),(525,124804368728166),(529,1135006066506367001),(530,12080021529),(532,1153054011597127776),(533,77380144857966262831267884),(534,4611978784842451353606),(541,1603340847951945795),(542,1612345848116043814),(545,108312768168068),(548,128657491853511),(556,9224480046622352777363),(559,21878194247),(560,14430036070),(561,572025875844210724),(562,2072672),(563,141303418986592),(566,729666712316706881),(567,517282369375199249126591926656537263972358),(569,98966314598452),(576,9445818455306955595872),(579,572025879132938285),(580,6678451021944930205740),(583,68623971311841864571679445136055640070),(586,129203489095812),(588,64684320570941040716038280),(589,13909313461467142717446),(590,15938473312430441660428),(593,9445818464106941358256),(595,572025879065829421),(596,99517815881786),(598,1085485168208961632),(599,207266330877988),(602,869298094323474565),(603,1679456),(605,1841997538375368710),(610,596758434119136663959630045286),(611,16174948448),(615,1080978823225409633),(619,102816485113900),(620,9076784490794282647705),(632,1139516820744765464),(633,14966595680),(635,1837526928123854914),(637,16175145062),(645,135254628819046),(647,69827377856616),(648,1769972933713297474),(649,139103522553884),(650,125352647884828),(652,7707625154347130490296660276674566),(653,1794144),(659,17248297056),(660,132505580388448),(661,1004422578033639521),(670,76473450488741795449733144),(671,837725059920863261),(672,12080840756),(673,12913288357382577635358),(681,864775246866546742),(683,14899929190),(684,53171270007002193249724695823788670982),(686,1139528915506888728),(690,2072663),(691,16577388646),(692,14429659238),(693,132505581166694),(694,1053962173263577153),(696,869294787197820956),(699,1908838),(702,16577650790),(704,20771236120937011887611218407289126918),(705,72844901930778955745534048),(715,106114550341657),(718,16107700404),(721,1085473625216409702),(722,132506923229286),(724,1807988108997664309254),(726,1153054011596472364),(730,63475525451237889222131658162317344864),(733,132507192090726),(734,14429634662),(738,130856313471078),(739,12282405017),(765,101716972797976),(774,247607956756579826726766428164),(780,262470491963567748312358699024),(791,1135039063399366701),(793,262470491963644302907209203716),(796,1648386740300103726),(807,75564985015906321535680656),(808,15200689142615601750066),(817,1139513522411446420),(830,1945622115810689074),(874,11806353092076055748637),(907,14499438098204019703812),(909,14647012050793696116740),(910,14794586003383372529668),(915,1265547233579999257),(916,486445391383273517),(920,175932665503806),(923,563006585048506404),(927,106114550341728),(928,4612149944718035689517),(932,14698602598),(934,57178161823764),(936,3350811),(939,3547421),(942,123615100264523036400721926),(944,3252519),(947,520003631430057976609522833652068470923270),(951,3350833),(957,3547445),(961,3547447),(962,3383611),(965,3547451),(970,12148015257),(971,57178967113760),(974,3252549),(980,1720444882952609847),(981,132504305598560),(986,132506923491430),(987,1026909785281298532),(993,1071984269831364710),(994,3121505),(995,3514721),(1000,3449189),(1001,100617461989524),(1002,8892272001965815717984),(1003,3383655),(1011,810737003167514676),(1014,14056905430107817787460),(1016,864780198695960640),(1017,819744202422255670),(1018,729666712316706840),(1021,3449209),(1022,1134996176338190460),(1045,208915598762085),(1051,828762947018973320),(1056,1396149973036736534),(1064,945856316050464889208910594150),(1112,1044941228234539161),(1126,9113493306615820222627),(1143,8560113493055747694694),(1149,1085464278226501671),(1151,846777347407552660),(1155,118210654576742),(1175,120409074065540),(1189,968378386040152217),(1195,1441221704109482016),(1199,138554169589788),(1211,8892159406475358306406),(1224,14362542177),(1226,127558718603397),(1229,3416373),(1235,14020912673430744506413),(1237,3449141),(1239,9445872513899807908021),(1241,138552827412505),(1242,16980598910),(1243,3547457),(1244,169328482099220),(1245,3481957),(1251,3383607),(1252,2398355982999265476630),(1255,1441205211434975261),(1256,3416445),(1257,4612122903329330618397),(1258,4612235516959917588512),(1272,1387164214124494893),(1275,117660629598233),(1276,9445818439365110784153),(1278,122607426191521),(1283,135254830145686),(1287,3383679),(1288,103366442524819),(1289,135254360244374),(1291,1108016365787439206),(1293,1445689568937787414),(1294,8523849832),(1295,14094073925),(1301,1112492474403037337),(1302,8892154899027104694374),(1305,828761847507370120),(1308,869297544769216676),(1310,8412440461270913384512),(1311,801725406134829203),(1316,25233776741),(1317,1153027620230865041),(1318,101715093749812),(1320,4685765761137155276832),(1322,11878793260),(1325,869298094323474579),(1327,9334921797192333541524),(1331,56631627382820),(1335,103366442524835),(1337,3416421),(1346,12819243169),(1349,106115691405456),(1350,1396149973036736550),(1355,1107986675685154966),(1357,107602810525747365972279332),(1358,6899897525270080618520),(1361,25502392379),(1364,1711437685778587693),(1383,9076653868811560362128),(1386,1044936280432205960),(1409,8560149538896942063752),(1411,25502392371),(1417,11585127269531094761514),(1420,842273746370896019),(1422,208915733127276),(1423,103366375415956),(1425,1603340847884836900),(1426,10293580449398241935364),(1428,169328750534692),(1433,132504104607902),(1435,139103925633048),(1436,127556637630597),(1438,14094114949),(1440,1085496718383685828),(1441,57178296066084),(1442,16174686366),(1444,3137845),(1448,3539048),(1450,125358687682585),(1452,170427993702407),(1456,13208765064918086770786),(1458,1107989974287311011),(1462,1441187619047448601),(1466,141304224292990),(1469,846777897163571353),(1476,169328482099236),(1481,882806694182420628),(1486,1396146124611698710),(1489,2398355982999265525792),(1494,869298094323564692),(1496,837769594772398143),(1506,139101174407331),(1518,109413689352324),(1521,828750302635262097),(1522,887310292400414856),(1526,106114550341785),(1529,116010826244244),(1531,1085468676944330910),(1535,1085468676206084232),(1538,1108007568553484435),(1541,1085468127658279070),(1545,122060220588179),(1546,986392784616775858),(1547,15369412786),(1550,25502408829),(1558,7121298999747462693024),(1562,101165808427156),(1563,25301082237),(1571,108312969625746),(1575,752189108969980052),(1579,93697912953314442981335090),(1580,6973553838894898053144),(1593,9297974263098257735804),(1595,1819515279467397166),(1597,2875675),(1599,1053962173263904832),(1600,1053962173263806516),(1601,139104127500388),(1602,139104127500332),(1603,117657945514008),(1611,4685765761137155244052),(1612,169878909075504),(1613,11806488200064876650521),(1614,1720444882952659003),(1616,8412530533263460368412),(1617,1860125193092489266),(1622,141304223744064),(1624,139104126533676),(1629,1860088912900251715),(1631,1441205211435089949),(1638,1139541012483932224),(1645,99517815881782),(1648,1157550457016320096),(1671,16846004372),(1672,75564985015906321535549584),(1677,11437553318590417379350),(1681,1441205211435032607),(1685,15237762763203378167878),(1686,837769047567384634),(1687,9076761955202818662552),(1688,12986944728737795022877),(1690,1062977070777409669),(1694,1396207697866973237),(1695,819742003801809045),(1696,74356870952116174965637269),(1698,882806694182420633),(1702,16980467941),(1704,1387164214258737197),(1707,25502392411),(1710,125906430853253),(1711,139103925960768),(1712,3210012722242485723161),(1713,767592948843667946359604264982),(1718,1153054011731837104),(1722,846776246755074196),(1724,8892375584756573978788),(1730,1135006622973837436),(1737,828749752879448200),(1741,767606847874486693312988381202),(1750,77378373745326615895941265),(1757,63474066329023183728713826),(1762,9076626847213796245663),(1767,1107988325019869359),(1775,9445818460807466713233),(1784,1112518866104737967),(1790,138001259855996),(1793,8412535022569436749887),(1795,846777897163325573),(1798,1387138925356883993),(1800,819754649057902646),(1801,8670825501939333456026),(1813,846779546632364180),(1814,229256563433492),(1816,1153060609606656188),(1823,8389492840),(1824,68726725337189),(1840,4686035974915774193689),(1842,968374536876777616),(1847,117659824562228),(1851,117660629868608),(1857,1053967671761666148),(1860,1053962173263577112),(1888,1044943976275181701),(1901,5071211538142782201186124253585570),(1903,16174858385),(1904,864794494696104000),(1906,6936804533561963200556),(1908,125358687682657),(1917,9335160516012076916899),(1930,4686035998006323896349),(1931,76169263440255200909238396),(1949,851283138406875164),(1961,9224480051020600803506),(1979,9445818460807466950832),(1984,7140274776597630147004231328202782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2463453 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41a128ca6f008d 0xc040234107850a 0x11c7038166850b 0x3a0b3ca6f1422) (w 0x1b5c36c81e304da 0x1840b381771b26 0x58c1c480ef0f2a 0x41c23284130a02)) (q (w 0x59e14284d6820f 0x103a142ccbf08c9 0x14bc1cb851f03de 0x240404688e883df) (w 0x15a42ce84fd0416 0x4543c785cb0f0a 0x3f420781b90832 0x2ec4209852f0a3e))) (q (q (w 0x82e16488c0811b 0x1362046c1290119 0xd3e1e684610afa 0xa642af849d028d) (w 0x3274225816104ea 0x1394174838f0ece 0x32c06a8785141e 0x325c528878f136e)) (q (w 0x258c0dc8cbf09a6 0xf6435784fd0a2a 0x24c44698905061e 0x236083808d109a) (w 0x3540c98b250209 0x266c4dc86e5019e 0x1e3c3c889c7141e 0x2e8c65f85ab046e)))) (q (q (q (w 0x20447683df001a 0x6e4498884d024a 0x104c2738515069e 0x416774810711a6) (w 0x16744cd8d510399 0x23a41ef8cbf0f22 0x104c07e84fd0252 0x172c07d85bc828f)) (q (w 0xa1c0e6859c82c3 0x64e20981470ad2 0xf7c4e481610229 0x204418819282c3) (w 0x6e427e814702c2 0x6e41a5414781fa 0x51c46083df01fa 0x24bc20d831a82c3))) (q (q (w 0xf342ab812f0afa 0x5820c9c4d3167a 0x39bc27381930102 0x41c0468105028e) (w 0xaf2046c465004a 0x6044f88b130132 0x1dec3c58957082e 0xc3c35783d9136e)) (q (w 0xb8464c8334820b 0x18d433e866f0b12 0x327437084e90232 0x13f42638105103e) (w 0x172c2ce811d12d2 0xc3c03986a10b92 0x216420983d90d5e 0x2364005887f127a))))) (q (q (q (q (w 0xc942b38ace80e7 0x2d45a288f30802 0x13ac08c866f1a36 0x21fc37086e30c6a) (w 0x34f447940b58016 0x57c1018a2d04ce 0x2d433c89f1066a 0x1e3c3c889c71336)) (q (w 0x1b9205ac00b10fe 0xa2c275807f18ee 0x8c203fc10306ba 0x1dfc4cd89b90196) (w 0x104c2ce86ad00fe 0x464337407f861a 0x23cc03f86e10c6a 0x105c1708099145a))) (q (q (w 0x13f426380b50832 0x1724039890b10b2 0x21fc08e896900c2 0x172c209859d0016) (w 0xc9417d407f91b2 0x2d61e983df11e6 0x40c5468d5107e9 0x26451688f3061a)) (q (w 0x1e0c20c841705c2 0x1fc40f89b70ef6 0x18408e8969016a 0x216420985cb0b3a) (w 0x242c46c800b10fe 0xdb40c4407f80e6 0x126c61a8203041a 0x242c08a81ab1632)))) (q (q (q (w 0x23cc1c186a100e6 0x216449e807f0652 0x26646c800b10fe 0x1ff46c9804f0121) (w 0x20dc15382ad0312 0x126c0308203041a 0x2d403a838310b2 0x23cc04084e70132)) (q (w 0x242c03f86a10652 0x2364005887f00e6 0x23442c893d12f6 0x8844c2404f820e) (w 0x242a039c9210716 0x7541e98a8b0ece 0x24f442c84390862 0x1fe0938a0f0f0a))) (q (q (w 0x15d42d884fd08bd 0x23611a8bf7048a 0xf4c1fb8a8d11e5 0x8d404681c5085e) (w 0x80c1c085e104ca 0x2ac1068127044a 0x1fdc3eb89c700fe 0x200c3bd8337044a)) (q (w 0x344203fc20d0d42 0xc043fe832d02a2 0x49c035806d1516 0xac412b895e811b) (w 0x123c4858dfd011a 0x1e9403f837f11e6 0x21fc068875d024e 0x216419b80cb00e6)))))) (q (q (q (q (q (w 0x200c3bd87f7127a 0x89410482030d42 0x10ba039c921041a 0xfb4121887f0b2e) (w 0x23cc01c837f02fe 0xc3c186890b032a 0x2484106822500e6 0x1a8402788590936)) (q (w 0x29bc78b407392f6 0x90c08f8dce80ff 0x140443f408d864a 0x2d61718bec8133) (w 0xd1a068c2790735 0x1092081c2d1057e 0xb441a341058016 0x47e16a83f8820f))) (q (q (w 0x23b2093c42d11d9 0x11b20a3c97b052e 0x414191832103d6 0x18ba082c691024a) (w 0xc8c63941518232 0xa440ce816682c3 0x299c101807c82cf 0x13940f5844b02c2)) (q (w 0x3bc0cb897b0246 0x171c3ca808f1466 0xd5203ec38900c2 0xbcc081412381ce) (w 0x40e15782d10622 0x87c0fd802f00e1 0x269c1e288f6805f 0x2744401877b010a)))) (q (q (q (w 0x20447640718ff2 0xa42d288ec82c3 0x5fe027884d1262 0xbb40ed815f0cdd) (w 0x131c03087ab0896 0x6262e485bb0303 0xc3405d81db0785 0x6242d283770592)) (q (w 0x2c0b186c30b76 0x2ee02786a102fe 0x248427f818102c5 0x1ed448b84fd08ca) (w 0x246c2dd86a10b92 0x159449040bb8176 0x246c3da8071122e 0x30dc02740718176))) (q (q (w 0x242038c0bb00e2 0x14dc2b140bb80d6 0xe720bfc09b037e 0xc20c0c0f9029e) (w 0x13c4bc80318572 0xcbc068418992f6 0xc640c040d18522 0xf7c0b341818522)) (q (w 0xfc02e416787a6 0x59c08a839f02be 0x21e447681b30a02 0xef415d83b508da) (w 0x4240ce802b0172 0x23346e2402b8312 0x8fc16380a304e2 0xdec1da87d3008e))))) (q (q (q (q (w 0x49c02ec109063a 0x24140c4884d0b92 0xb843cb40a38056 0x59e1b58292824f) (w 0x3ec1e987270259 0x12c0b3837316ca 0x8fc0d9812704c6 0x32c077804710f2)) (q (w 0x51c18e837b0fa6 0x213401589050146 0xae08481890d86 0x32841a9810510f1) (w 0x424015801701ea 0xd540bb80ea8057 0xc8c3db83890452 0x3d408288790642))) (q (q (w 0x28e184836e8097 0x3ae11482190f6d 0x86427e824912c5 0x3d41c483510156) (w 0x1404055404b8096 0x12e025812790f2 0x28fc1a3819f018d 0x3ac36b85f30216)) (q (w 0x1f4c58f82930d26 0x198c4da8bf3063a 0x14bc741838901de 0x3ec51940c78a3e) (w 0x1e3c4e3806106ba 0x23b418a83d50daa 0x13c3318905018e 0x3bc1c4804b12f6)))) (q (q (q (w 0xd4410c8248818f 0x274c4b18905063e 0xe24077804b09fa 0x42c2e388ec8217) (w 0x140443c40c7818e 0x2d52063c0c70217 0x2db2096c879052a 0x258c4db869f1c06)) (q (w 0x4b460e84ff102a 0x17cc009412d90f2 0x172447686bf0cde 0x1a841ef890505c2) (w 0x134c5b68c9b083a 0x131c4b189b70ff6 0x13fc40a880f12f2 0x25ec0158151183a))) (q (q (w 0x146c25b8e8308ca 0x12c43c81b3018e 0x17cc67082328027 0x258c0a3c4d30d26) (w 0x4c1d5810509fe 0x25ec0258879025a 0x146c25b8e8308ca 0xce40b74013818e)) (q (w 0x12b4157412d86b6 0x25e467082d5025a 0x3a0c232802b02a2 0x12dc1d580130a36) (w 0x7cc6ba412d818e 0x51c190831f188e 0xa5412d8c0509ca 0xac209812d09a6))))))) (q (q (q (q (q (q (w 0x146c74184650096 0x12dc1d5801301de 0x1cc40a0402b818e 0x171c476806107be) (w 0x20544db80ef0712 0x25ec009802b183a 0x302a009c0c708ca 0x3dc5d6402b806e)) (q (w 0x284453780eb0f6e 0x24201bc0131236 0x54413f404b83aa 0x304009891b0d86) (w 0x4c48d8501006e 0x4c48d838512f2 0x31e1278962806f 0x246c01b887909fa))) (q (q (w 0xdc43c83710026 0x246c01b88790586 0x320a01bc9790026 0x1a2c07bc6db0a3e) (w 0x4c48d87050776 0x3aa096c03712f6 0xe1452f834d01c6 0x25ec009891b0776)) (q (w 0x4e4bc812d006e 0x3a0a01bcb331b59 0x19b2075c51f0a5e 0x18413e412d85aa) (w 0x134c0a3c5e1167a 0x25e418184fd12c6 0x3ac18384650716 0x3ae232810b0026)))) (q (q (q (w 0x25e20a9c32b02a5 0x35b2075c0eb0e0a 0x14bc74182d502be 0x13c4bc8cb10a3e) (w 0x59e075891b0d86 0x59c0b7c01b12f1 0x3a0a0b3c01311a6 0xd2416a83050556)) (q (w 0xa544bc89b5068e 0x1b0c075891b009e 0xec16784f48313 0xcbc4e4809101f6) (w 0x1840c483d30632 0x258c14a84d30bc2 0x21e407e81b909fa 0x1b0c02788d30016))) (q (q (w 0x246c4bc801308ca 0xf04289403b81d6 0x4c07b81670076 0x3ac48d804f136a) (w 0xa941d1403b8d86 0xe0c4a58b650342 0xc9416581a50692 0x23b414985130782)) (q (w 0x2c43c80f70076 0x1b0c02789b511a6 0x246c009846502ce 0x4c469816f01d6) (w 0x3ae1128c2c8077 0x4c48d80ad030d 0x2ac085803b12f6 0x9e40b6839881ef))))) (q (q (q (q (w 0x5be165828e82cf 0x16c2b480f10271 0xcbc0068091073e 0x24c442683d30632) (w 0x4c469800b10f2 0x9a02dc8ed0522 0xe643db814f02e2 0x3a0c12b80f90566)) (q (w 0x3a0c12b805b004f 0x2c43c80df075a 0x54c10980f911a6 0x16e07b80130522) (w 0xc6419780bb043d 0x16c0af802703b6 0xeb4741816f04ae 0x3e414881530426))) (q (q (w 0x2441978166804f 0x3e401381cf0386 0x4c469800b10f2 0x10b40b0402781ee) (w 0x2c43c884d09fa 0x3dc00980ab11a6 0xec4bd8027120a 0xa409488ec804f)) (q (w 0x25ec498884d004e 0x2c43c80ab0076 0x9e00988d301ee 0xc0c21b8be30621) (w 0x7444bc82bf0716 0x355c237405b81be 0x2e244d58793101e 0x2d141ed82670406)))) (q (q (q (w 0x4e407d81111082 0x2ee095830d18ae 0x130436687c50ac5 0x178433683cb0bfe) (w 0x384c48240f1968a 0x112440a89b70306 0xeb40bb816d0d9a 0x234c01d897b004e)) (q (w 0x2a433740f78026 0x3c416f80f70bfe 0x13d45098537060a 0x2d140d584d3052a) (w 0x70c0e7809105ae 0x37c2f080610176 0x258c4bc801311a6 0xec4bd884d09fa))) (q (q (w 0x9c02d891b1262 0x3ec09a8d628153 0x2ec0e18b450152 0x258c4bc85e100c2) (w 0x246c055812b09fa 0x24c442680df00b6 0xc3401d897b004e 0x49c00988d311da)) (q (w 0x2134014891a804f 0x234c01d897b1262 0x37c61a40298026 0xa402dc1d10716) (w 0x2ac08588ed004e 0x2c0948878804f 0x3c601c810a8153 0x9c00980a911a5)))))) (q (q (q (q (q (w 0x3c448d40a98156 0x9e01380ab0152 0x16b2054c3390901 0xb441fd40f1807e) (w 0x1d401f81b681ef 0x1eac22783ab01ee 0x25ec4bc806102aa 0x234c00588790076)) (q (w 0x9fa07dcce10026 0xec4bd8979007e 0x1eda07dc0fb1236 0x25e4110817902fa) (w 0xe2c51e8061017a 0x21e205ec2250826 0x25ec01380bd1cc2 0xa400988d30076))) (q (q (w 0x61a05ec0fb11da 0x25e4181838b005a 0x9c07d8029017a 0xec4bd88ed0026) (w 0x2c742ff827e805b 0x2f64d5880f12f2 0xa401688791c1a 0x4c469802711da)) (q (w 0xb607d803b12f6 0x25dc5ee810f06e5 0x1d422a8567048e 0x2244bc81550f56) (w 0x2c43c838300c2 0xb400988d31236 0x3ac046873e80eb 0xdfc01c83ed074e)))) (q (q (q (w 0x9c05e81488113 0x25ec07d801311a6 0x1d401c88790076 0x7c4002408d805a) (w 0xff415082db0106 0x2244bc830308ce 0xdfc046832507da 0x4c01680750072)) (q (w 0xf5c2518102800b 0xf1a016c2bf09f6 0x92a03ac291065e 0x80c306826703ca) (w 0x43459c87b68113 0x78c0338c4f09de 0x20c045832f05ae 0x1834044826703ca))) (q (q (w 0x241414880610406 0xa540af85e113a6 0x25e427e89630ad2 0x24c401d897b11da) (w 0x2c43c8005109a 0x35406780cb1236 0x22600988d3004e 0x281c033811102b9)) (q (w 0x14641e9809302fe 0x1e4c4078cbf139e 0x21e43bc89ab0f8e 0xa4442689310016) (w 0xa5401389d3120a 0x25ec4bc84fd12c6 0x4c469803b1236 0x2245c4408d800a))))) (q (q (q (q (w 0x4c469808d1372 0x27f427a408991da 0x9a4133813505e2 0x1c5c3a28d9b046a) (w 0x2361868203040a 0x273c65f82e50a31 0x2ea049c793101e 0x32c06780d5011a)) (q (w 0x24c4d589b91712 0x4ac4b1829509a6 0x25e42f0808909fa 0x25ec013806111da) (w 0x1442689310076 0x234c48d800b10f2 0x2c43c81290026 0x1400988d31236))) (q (q (w 0x172410188b08113 0xe9c48282cd0286 0x140443c8187044a 0xec4bd88d3000a) (w 0x1a0c0a3408d8026 0x292c4fc809100ea 0x56c18182bf05fe 0xe2c0c3808d12f2)) (q (w 0x4c013850110f2 0x224002803b12f6 0x23b40408878804f 0x246c014800b09fa) (w 0x4c4698005004e 0x13f406389788027 0x42c0098005011a 0xa440a94005800a)))) (q (q (q (w 0x5cc16a842a8027 0xce400c83b90232 0x601184c70002 0x2a200cc46510fd) (w 0xb5411940278116 0x12dc1ff80298546 0x2625b80088077 0x1a2044c6051c7d)) (q (w 0x1d32034c46505aa 0x20ac31981d70626 0x274410482111aae 0x1a8404487f9095e) (w 0x22e16883c28113 0x28a046c023001d 0xb440e040938486 0x22401185c90b96))) (q (q (w 0x2314055891f14aa 0x28e0028839121e 0x126448f85270051 0x36c030800917ca) (w 0xe2407785c71a8a 0x2a601d89f68053 0xa4435891f0046 0xa608b80a30212)) (q (w 0xd12051c23504b9 0x18408b86070236 0xc344f887771376 0x14526802911be) (w 0x2f601383ca8177 0x3c063c4c705a2 0x23400280bb0b96 0x9c5a281bc8177)))))))) (q (q (q (q (q (q (q (w 0x11944908741123e 0xccc1a0402791be 0x63c00484f3065e 0x11943ca8ee103e6) (w 0x2340558027118a 0x9e01480050176 0x50427985270691 0x90c184824100c2)) (q (w 0xa4c1c180c300a6 0x2a448f4027804e 0x24a013c02710d6 0x23401340298526) (w 0xe2400b8122804f 0x34404840538212 0x10a2049c0f90302 0x10a2054c15f0502))) (q (q (w 0x131c05e403f807e 0x2f614880f68177 0x23604680f1001d 0x2a600780230151) (w 0x2ea061c0d90009 0x8c061806980d2 0xd5c0548157001e 0x98c0a881b48177)) (q (w 0x2a1416c8df11456 0xa8c199834106b6 0x240c7852709e6 0xe2407780610282) (w 0x83439b80c68013 0x8c034800f0046 0x2ec23980a9001e 0x2f2004c0050012)))) (q (q (q (w 0x21a405580890b96 0x14007842d0046 0x2443f882110da 0x10b44344069804e) (w 0x11c28d82828153 0x21a462c829109ae 0x20840348865085a 0x1a6013800910fe)) (q (w 0x172c16881510741 0x2ee0078023029a 0x2443f800500d2 0x33416b867280d3) (w 0x1784263815f0046 0x772000c00f0002 0x22400785cb0b4a 0x6410886d0002))) (q (q (w 0x3714732805f06b1 0x11c11f8a971a5e 0xdec18e87d30052 0xa4c00088650212) (w 0xe8425582388003 0x3c16885a50046 0x1a4433800103ea 0x14013800910fe)) (q (w 0xdec1288b1e8053 0x11c2e58dba80bf 0x1a4c0e38b650ae6 0x17c0f982910596) (w 0xdec18e83610156 0x4303802910ca 0x21fc03488670526 0x601380050012))))) (q (q (q (q (w 0x232004c5cb0299 0x26ca013c0050176 0x9c00780230076 0x62328001024a) (w 0x8e0ef838b01fd 0x2013c53f1185 0x62000c00f04f6 0x23cc4b48d610046)) (q (w 0x6bc05880c88033 0x4bc59c841a8047 0xf3a014c4610f86 0x8bc642403b89fa) (w 0x219202fc2270db6 0xa4c0014007800e 0x1a615781068007 0xb44034814506b5))) (q (q (w 0x2c61af86da811b 0x243c41c806311ed 0x200c3bd87f71242 0x24a05dc7f913a2) (w 0x87c2fe806b0d1e 0xadc0ed82d5017b 0x3e41d6821318fe 0x30e52a800f0522)) (q (w 0x172c063c11d122d 0x30c05d86a109fa 0x2ee00788c510d6 0x172c16880291ced) (w 0x243c41c80890b92 0x2484462800f0176 0x2cf43f8402990d6 0xd4406d8bf30642)))) (q (q (q (w 0xa4084838901de 0x1404000402990d6 0x400280290177 0x30e29b8d308053) (w 0x1f4c434829710cd 0x32641080f5153a 0x1fca066c4150361 0x1ac0368093064a)) (q (w 0x4e00980f903f2 0x2f2036c06b0125 0x84c64082d504ae 0x230c14880f9075a) (w 0x57c4168473052e 0x219408480c8817b 0xf6c03c823c8193 0x35c006876104ba))) (q (q (w 0x8241088e2d05a6 0x2d64401877b066a 0x274458387f7138e 0x315a03cc6a10ff2) (w 0x17840fc826702ea 0x1e447c8f3b00c2 0x1fdc4e380df02be 0x2c1c19a82031546)) (q (w 0x200c3bd87f913a2 0x17fc02980bd0d42 0xe0c13040d19c7e 0x1b206fc8dd01ab) (w 0x3e400981f9065a 0xcd410180d101be 0x1dec0af8aa3160e 0x1a843fc89d11006)))))) (q (q (q (q (q (w 0x38fc2ff8053017a 0x24a421e811c80db 0x178413384fd046a 0x57c5ac808900c2) (w 0x1fdc3eb8783001e 0x274458383350406 0x2d443bd86a10ff2 0x1dbc03b82e6817b)) (q (w 0x238203bc4f70112 0x80c05e807701aa 0x27446ab8b07066a 0x1dec00786a10ff2) (w 0x26dc20e8cbf0582 0x150a03bc1b916a2 0x13f4059814b18f6 0x2542b1816b02d2))) (q (q (w 0x1f1c6ab86190136 0x348c3fc880113a2 0xb043ab86a113a6 0x2d444db841d197e) (w 0xdc423940bd8372 0x1b403b80bd01a3 0x3c71f86050c02 0x21a403c801280db)) (q (w 0x18cc05b80af0d56 0x8441048d5705a6 0x126c3bd89d10406 0x1a843fb88030ff2) (w 0x21b430286010bfe 0x2192009c0c91042 0x2f4044886700ba 0x21b441085e10026)))) (q (q (q (w 0x38fc300860500da 0x99a009c00f02be 0x97411a833f00aa 0xabc1688a17015e) (w 0x1b62b4892880ab 0x844104805501ae 0x26e45c484fd0406 0x20544e3877b007a)) (q (w 0x1b3402ac3571012 0x204164407782be 0x1de03b807989fa 0x15643dd80cd1f01) (w 0x13f4057c06d0a22 0x1f1c3c9803d1a46 0x1dc43bc89ab138e 0xc3402a8b891aae))) (q (q (w 0x1304302860106ae 0xb4403b85ff0cde 0x1dc2c8807902be 0x320202ac5cb0b92) (w 0x230c1d68213078a 0x1544168473085a 0x1562e5800f00a6 0x1604033809b0185)) (q (w 0x1f1c01e8cbf07a6 0x204c03689c7136e 0x1b3427e8809102a 0x3c16882af0722) (w 0x274c29f829106ae 0x348c6ab80ae80ef 0x1e4c40784fd007a 0x1de44d589c70f8e))))) (q (q (q (q (w 0x19bc5c484c10ee2 0x17fc30086050b22 0x17241ab830d00ee 0x1e400785cb05a2) (w 0x19c68782f280ef 0x34c40b585370196 0x6e4157809b012a 0x20b405c883480cf)) (q (w 0xb0403385a88137 0x32fc691806787a6 0x204c4db87570f8e 0x2be1c886cd102a) (w 0x5ac0b480b30295 0x348c20e8519012a 0x6e44db8757197e 0x286a04acd5713a6))) (q (q (w 0x150c0c88d2307ba 0x1eec04a87cb1a62 0x2c1c27b85110ea2 0x107204ac4fd1aae) (w 0x1f1c65f8d2300ce 0x205440989b70eae 0x130427e806d012a 0x17fc30086050cde)) (q (w 0x57c4e9809b015e 0x3440dc800f05a2 0x3c0af805500ee 0x35a02ac5cb0b92) (w 0x84410482650146 0x1dec4dc8b890406 0x19e4048815138e 0x21d42b683050aad)))) (q (q (q (w 0x17fc33784fd0986 0x21a41e280670d9a 0x57c1ab842d071a 0x2084436800f05a2) (w 0x17144c840678662 0x26e4338077848e 0x172c16885c900ce 0x219a033c055001e)) (q (w 0x208402e80b90152 0x26ac40780948147 0x16443378b890982 0x2bc2ff86010c0a) (w 0x26c2e582d10b92 0x2084051886500ce 0x17240af805510da 0x4c00785cb05a2))) (q (q (w 0x4e0148001000a 0x29a02ac1090575 0x25643f80678ad2 0x35c12e806111f5) (w 0x271c10182110412 0x172c3fb8b4300de 0x14c46c80951492 0x57c43f893d10b2)) (q (w 0x13b413b8638812b 0x2e746cd85b10b5e 0x1842f08267046a 0x1c6c38e87e30e8e) (w 0x84410480cf07b6 0x2d0c037800d0406 0x21fc49e8859061a 0x271c2e58575001e))))))) (q (q (q (q (q (q (w 0x3652487f70fae 0x242c006805511b1 0x292440189b70daa 0x57c43f809500ce) (w 0x4a4479400d801e 0x14009887f001a 0x3605d80290002 0x4e0e781c30121)) (q (w 0x72c6af82d50359 0xa60068cad001e 0x3c15c89b500bd 0x204164847280ab) (w 0x1b5428084fd000e 0xecc4018027136e 0xae404580551492 0xa400780310396))) (q (q (w 0x4002800d136a 0x360bb8794800f 0xa61ea86ab13a9 0x2dea02ac13102ad) (w 0x1e5459e8cdb02ee 0x19e27e80c680bf 0x154a045c607008a 0x22e045809189fa)) (q (w 0x14003800f118a 0x3b8204ac0011242 0x41628095001a 0x26e06c8078812b) (w 0x2164143811d014d 0x2dea02ac0550136 0x6ac01481770952 0x2fcc3038795167a)))) (q (q (q (w 0x25402a80e70712 0x140008007001e 0xe240738bf300be 0x4003800f00aa) (w 0x9cc0094029800a 0xe24030807d0f2a 0x1c00280550052 0x122009c001001e)) (q (w 0xb4403b402981b2 0x219c00588c08093 0x124394854080bf 0xa6303802900be) (w 0x126269856b09c9 0x134c2728e410ad5 0x1de30380f51322 0xa203ec0491321))) (q (q (w 0x254009809900ee 0x1c0008005001e 0x37145ff401381fa 0x3b8203bc23f064e) (w 0xf4c1424095876e 0x26ac2e5879300d2 0xae44da8b891686 0x28e03c809b841a)) (q (w 0xa7c026801f02d5 0x6e41468a670c12 0x7e52488030eae 0x1342d7847d0c71) (w 0xa741338593046a 0x1fac00f8203041e 0x29cc06284bb0f3a 0xf7417082e50fae))))) (q (q (q (q (w 0x1fe403085e107b6 0x292408a87970fee 0x1c0dc85750b96 0x3c00080050026) (w 0x88a00fc473105a 0x1a403a8319168a 0xf0400f82af05a2 0x4c00380a307e6)) (q (w 0xae44da8001000a 0xc02f401f801e 0x7c2a0800b0136 0x140098007001e) (w 0x21fc00588d8803f 0x3c00f80550052 0x7e0038001000a 0x78a014cb0304b1))) (q (q (w 0x377c0f1404d84da 0x1e5428f8d93168a 0x17841c4806101de 0x2cc04b40558572) (w 0x5ac020843b0316 0x1f5c3ab8a7302d2 0x1fe4103820f0536 0x45414687f71006)) (q (w 0x172c2ba81b91492 0x17e0dc85cb0f2e 0x69c024851f0a55 0x1a450b835b008e) (w 0x26d42f082af05a2 0x14bc08f40498572 0x17fc170851f0cda 0x1242e5805f0f2e)))) (q (q (q (w 0x17840dc82b900aa 0x9642624049801e 0x20c2658edf077e 0x2d140f181ed04d6) (w 0x1e542e38d930556 0x1841c485e101de 0x7c024800f00ab 0x1400080070026)) (q (w 0x26004809880bf 0xb4450b804700f9 0x17c2f08009055e 0x4c003800f0092) (w 0x260008005003e 0xec77d80dd0929 0xf0459e844b1abe 0x2c414a84d31536))) (q (q (w 0x13f43bb89171376 0x26d4106830d13e2 0x2314009800f0572 0x1400080070012) (w 0x4e00480010122 0x4c157811d0119 0x3c00089b50572 0x4c04589208027)) (q (w 0x1c0008005118a 0x110a003c00f0012 0xec0868b3d17fe 0x3bc51984d31b26) (w 0xe2403084fd122e 0x132009c0010012 0x1e5428f8d93199a 0xe24030800f01de)))))) (q (q (q (q (q (w 0x3c0098006803f 0x1e0048001058a 0xafc2f08029086d 0xa5422c40098606) (w 0x184760827c8027 0xa8c00984948077 0x8a41df82390a56 0x16c422e803b0776)) (q (w 0x172c59187cd0fae 0x128c1a085ff0376 0x80c21882d70cda 0x96456a82350392) (w 0xad400482210052 0x15d418182bf0bc2 0x1c030838b0072 0x2600780050002))) (q (q (w 0x4e18b80370621 0x4c21881ff0865 0xd240cd804a8027 0xbfc1d48075086a) (w 0x3a22014c2bf0522 0x14bc28f85e1025a 0xc0c43380450bfe 0x14040078b750006)) (q (w 0x1400080090a82 0x7d404c4003800e 0x400280030a82 0x75418840038012) (w 0x2428084f0806f 0xee00380030002 0xde21880370871 0x8646a08b611af1)))) (q (q (q (w 0x36ec3eb83c902f6 0xa5426988090bc2 0x21fc30389910d9a 0x3c28085cb0aea) (w 0xc00480070002 0xb2001c0050076 0x1c004c2d10606 0x2d2001c00f0006)) (q (w 0x15dc61a8bed05de 0x1161c280ef0077 0x11e056822507d1 0xb616882fd0059) (w 0xbda024c2bf1309 0x1c5ba89b506f2 0x1784129404b8006 0x17fc03082b5035a))) (q (q (w 0x26ec00780091646 0x2944858b290eee 0xe41c582250826 0x1c00280030092) (w 0x2612004c04b11b2 0x21fc1c5820304c2 0x17e2bb88b0809b 0x12c43f804d0011)) (q (w 0x428080070006 0xc018800e8013 0x8ec2f881f68063 0xc44137809d0142) (w 0x3040f0843905fe 0x12e0848225070a 0x2401880070092 0x89401b40098006))))) (q (q (q (q (w 0xafc0074031815a 0xb400740318062 0xc00380050b96 0x1261c58006806f) (w 0x10c34281d50125 0xbfc05682bf0052 0x27440318869001e 0x1fdc40187f90ef6)) (q (w 0x21b441082250d42 0x1401b804910ca 0xc400480070006 0x222014c003000e) (w 0xe2c432886d1042 0xa40038005006e 0x85401640318012 0xb6c0da81ac806f))) (q (q (w 0xad4110802d04b2 0xafc00980610bc2 0x3c01c82250826 0xda009c0070006) (w 0x2194007882110da 0x1401480310026 0x260048003000e 0x4e06e80ed0fcd)) (q (w 0x600085010011 0x12a004c0f504a9 0x4003800f057e 0xc141a440018006) (w 0x2482001c2950552 0x1e000804f01fa 0x1a84401877b13e1 0xe42b880050b96)))) (q (q (q (w 0x43c4774007800e 0x18403b821712ee 0xe0c2b384fb05d6 0x402780668053) (w 0x1c007805b005b 0xc0c1c581bc8063 0xc4232892108ce 0x3c000804f000e)) (q (w 0xc62808162800f 0x3f403940378002 0x10e00285cb0002 0x3c01b81d30131) (w 0x1e02180070002 0x10c00380870009 0x84c1e64007801e 0x1dec5c480788087))) (q (q (w 0x14554820d102a 0x14040b180498002 0x1034433404b8002 0xdd4007804b0092) (w 0x83440a877b1712 0x1c0028aa90a02 0xfca003c0ab0002 0x235c46c87050762)) (q (w 0x1c000804f118a 0x13f404085408093 0x16c025c6c302ae 0x1c2a080070092) (w 0x55c2338120809b 0x17242e584c70052 0x42878029800a 0x150400286070d86))))))))) (q (q (q (q (q (q (q (w 0x134024800711ae 0x142e5802c800f 0x83448f883903d2 0xb6000804f000a) (w 0xec13e80330441 0xce03083030716 0x12600285c90b96 0xb240c2884503d1)) (q (w 0x1dec19e80cb09fa 0xc2c18686a11006 0x1a84401877b13e2 0xb4002820d0092) (w 0x2ca41f8402d801e 0x200c3fc877b14e6 0x26412685cb0d42 0x834007802d0062))) (q (q (w 0xc2016c001000a 0xdd41648129081a 0x307440a877b1712 0x3c002820d0002) (w 0xb740fe402d805a 0x1a843fb89c706c6 0x235c46c824d0b96 0x494002804f118a)) (q (w 0x2302024c02d0002 0x13c46280490072 0xb42a0802d0002 0x129c2e480328093) (w 0x14000804b090e 0xb446b804907a2 0xfbc0118018805b 0x56c2c183d31516)))) (q (q (q (w 0xc0c1c5846511e6 0x1c00780390346 0xb4000804f022e 0x146c0b98c7e8033) (w 0x141ba8071096e 0x1f5433940238002 0x13ec0ad85b50b06 0x119c0d183030716)) (q (w 0x20240078a0f0046 0x6436183751552 0x1c002802d0002 0xce13d800e8033) (w 0x126000804f022e 0x634433404b805a 0x8345948159004e 0x3c3bd8b890046))) (q (q (w 0x12c1ba8aa9102a 0x14000820d0032 0x1a82003c02d000e 0x2aa440787fb0052) (w 0x14000846511b2 0xb400388d70a82 0x248404a8162800f 0x66000804f000e)) (q (w 0x8e1d7870507d5 0x13f44b4813b1b09 0x39c1c3835503a2 0x1c00c8023075e) (w 0x26bc117853c8047 0x21fc382807b1c62 0x1c00c83af0046 0x129c00040198a02))))) (q (q (q (q (w 0x311c2724023800a 0x40068030804f 0x34b40728e10801b 0x28ac1aa88090402) (w 0xe245548e2b1422 0x23fc000800509f6 0xdc006802301ea 0x9a006c019000e)) (q (w 0x2eb410c8bf31422 0x3407a83af070a 0x1b5c00f400d800e 0x3449081631dc2) (w 0x66000804f000e 0x4f40868d850441 0x3bc27e896900c2 0x402785fb10fe))) (q (q (w 0xf24201401f8606 0x2f1427884b51422 0x17ec00c801f0776 0x14040038001009e) (w 0x58c36180548033 0xdf200fc0010a02 0x219c1f287a900ca 0x32c1e485e1058e)) (q (w 0x28e46a28b9310d2 0x10ec2c982030896 0x15d42e58b230082 0x283c3eb87850c0e) (w 0x1f4440a87571012 0x140008c1d101e 0xf32013c303070a 0x11443a857d0a16)))) (q (q (q (w 0x7c01384fd0002 0x1c00680190a02 0x4413f400d801e 0x45c008c00d000e) (w 0x3c0068001009e 0x2aa422587ec8033 0x3400080610f56 0x15d400280190c0e)) (q (w 0x101200fc0050b96 0x58c003801f001a 0x2aa00fc0110002 0x8c00c4027801a) (w 0xf4c0e384068047 0x20544db89f716da 0x8c29480271552 0x14303800d000e))) (q (q (w 0x4400c8001003e 0xd401d4007801e 0x3652689070202 0xba008c569119d) (w 0xbd407481d90332 0x1c141f3809f008e 0xbf41c583790396 0x9541c2807e8033)) (q (w 0xfc024401f8182 0x3c233800702be 0x231404480aa8047 0x14a42e5890f1072) (w 0x2c2114027800a 0x58c23280270053 0x42401540278002 0x9e00384d3004e)))))) (q (q (q (q (q (w 0x401389f702c5 0x9e00780490046 0x9c005805d0a81 0x40118163000e) (w 0x2013c00f0bc2 0x14015c5cb143a 0x58a017c529005b 0x8745b640298052)) (q (w 0xa405c80ab1762 0x9c01789f7005a 0x11940b184c70bc2 0x8c003800f02be) (w 0x31fa013c0490002 0x231401680710a36 0x113c00383710002 0x99a014c0610f56))) (q (q (w 0x1a8410187f71a56 0xbe2ba85cb14ce 0x230c1e2851b1901 0x113c239882d085a) (w 0x112c0148371005e 0x124011815508ba 0x1c0af85e1000a 0x9c00780610f56)) (q (w 0x1c428d84488053 0x112c227802f0052 0x1840aa87ab08ba 0x57c01180270bc2) (w 0x3c0038001000a 0x9e35f82828047 0x3bc1c38a5b1dc9 0x89402f40298182)))) (q (q (q (w 0x3600688ce805f 0xd61d682131d11 0xee07980e10fe9 0x21d401180430001) (w 0xfe02d802309fa 0x1ac3fa832d0c9d 0x9c0fd821f02fa 0x125c0ed86bf04ae)) (q (w 0x21a401a8225015a 0x2194350808510fa 0x16c43f85cb0012 0x401f8005000e) (w 0x1404011400981fa 0x21b2004c009004f 0x8c27e850100da 0xe4280886c807f))) (q (q (w 0x13c49040418046 0x13f400840438002 0x46011800700a6 0xf7c5c48b490511) (w 0x11408e88e8808b 0xf0c31a84fd018e 0x40118377000e 0x3c2ff85910086)) (q (w 0x58c0088a1d000a 0x240218001004e 0x11e0338022808b 0x271c01e801d00f1) (w 0x458e8809102a 0x10c023801d8046 0x2401381630022 0x7448f80450002))))) (q (q (q (q (w 0x11401381630022 0xac00480430002 0x3f40048043000a 0x7609f84728023) (w 0xc2015c4fd0045 0xd5c00084fd0aa6 0xf600880090046 0x58c1ab80790045)) (q (w 0xd4a01ec03d0016 0x42407a8017063a 0x940048007118a 0x5e00080230022) (w 0x1c00b83570039 0xdc01140178022 0xf400b401d8012 0x4600880090002))) (q (q (w 0x5e00e800700a5 0x231c069830d00f1 0x243c027801d002e 0x24008843f0882) (w 0x260118001000a 0x219412a85a30791 0x8c003800f0a02 0x8c0008031005a)) (q (w 0x248400f88d88023 0x2192008c0070022 0xc4008802709e2 0x3052008c0010046) (w 0xf341d383d30d1e 0x283c43481a910a2 0x5942e485cb09a6 0x1a9404488750ca2)))) (q (q (q (w 0x21fc41084fd061a 0x1c002802710ce 0x5e01180010012 0x1ec02b801b10f9) (w 0x440038017004e 0x5e01180010062 0x21fc41083670111 0x2400285011322)) (q (w 0x15744c8401b8046 0x6e011801b0a02 0x760e683a503dd 0x400b801b0061) (w 0x287a008c0110046 0x80c0bc8a670026 0x141c5800d0442 0x235c17e88cf09a6))) (q (q (w 0x8c27e80070052 0x2cf4244400d8022 0x42406d83510642 0x231407780070712) (w 0x3427e891709a6 0xba006c0110046 0x15a44b484630406 0x401184fd000e)) (q (w 0x274460e80728027 0x4c2e586a10ff2 0x8c1648001000a 0x2ca4247806e8027) (w 0x1dec3fb830d000e 0x5e00086a11006 0x1c0098019001d 0x472009c00d0022))))))) (q (q (q (q (q (w 0x14044891f0b96 0x245c41c80110012 0x1c00e80008033 0x172c2b4401b8046) (w 0x248400d88f7002e 0x237c27e89170032 0x1400680131072 0x42006c0110046)) (q (w 0xd5c048800d0072 0x360088023001a 0x13c0048f150045 0x29243a440118002) (w 0x3bc27284a503da 0x58c40787fb0d86 0x23a426984130a02 0x1460e802b0022))) (q (q (w 0x40048023009e 0x20400880230416 0x104c28081630056 0x32004c0230002) (w 0x24e2008c009007e 0x1fdc65d8ca307ce 0xc3400885cb0d42 0x9c4368029118e)) (q (w 0x4002800711c2 0x104004800d121e 0x6004800d121e 0x177c0004005811e) (w 0x262298000800f 0x2006c22b0001 0x15e400040118c36 0x5e2cf80008027)))) (q (q (q (w 0x200cc22d0001 0x34d4000401b932a 0x7e6ae8000803b 0x2011cc170001) (w 0x1440004025872a 0xa65a08000804f 0x2015c1130001 0x86c000402d8266)) (q (w 0xde6a68000805f 0x201cc1370001 0x97c00040218042 0x61a18000807b) (w 0x3a01fc0210b39 0xec01c40418042 0xee01785011322 0x1a1c34780131ea5))) (q (q (w 0x1401d40138d02 0x26e416440338066 0xee60e88150ef6 0x281a021cf7703d9) (w 0xc18283171a7e 0xec14a82bf0086 0x32c01983030a82 0xe00780070072)) (q (w 0xfdc17c850906c9 0x133a01dc1e71826 0x9c25584770606 0xcec00e8059003e) (w 0x24003837f0076 0xe00180330072 0x38c000800d0055 0x626981eb0072))))) (q (q (q (w 0x144c880990006 0x147c00940038082 0x3c008852f002e 0xe0048003000e) (w 0xc46c800b1241 0x840018030801b 0xc1624011801e 0x4e001891f0042)) (q (w 0x1672006c00d10fd 0x150200bc003004a 0xd2005c0130016 0x167400380090052) (w 0x3b6a00ec0030a02 0x1fd400c801b007a 0xa4465f83d3017e 0xb471688690f22))) (q (q (w 0x4414a80390196 0x24014802f0026 0x219400780071322 0x1b0c00e8501002a) (w 0x2cda003c003002e 0x1c006800b006e 0x321a001c003007e 0x600185010002)) (q (w 0x4c08280230005 0xc010887c8007 0x50002 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h59 h60 h64 h84 h100 h106 h110 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2463453 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3863,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z859,Z1591,Z2758⟩,⟨⟨(R u71 Z320 71),Z3959,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1058,(R u37 Z1880 37),(R u121 Z2936 121)⟩,⟨⟨Z503,Z4057,Z503,Z503⟩,(R u84 Z1225 84),(R u60 (R u44 Z2242 44) 60),Z3300⟩,⟨⟨(R u7 Z707 7),Z4160,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1426,(R u121 Z2532 121),Z3575⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3895,(R u1 Z45 1),(R u1 Z45 1)⟩,Z899,Z1635,Z2793⟩,⟨⟨(R u71 Z365 71),Z3979,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1098 u30 30),(R u110 (R u101 Z1933 101) 110),(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64)⟩,⟨⟨Z544,Z4077,Z544,Z544⟩,(R u121 Z1270 121),(R u110 (R u106 Z2362 106) 110),Z3327⟩,⟨(R u71 Z746 71),Z1498,(R Z2589 u122 122),Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3919,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z947 84),(R u37 (R u1 Z1678 1) 37),Z2836⟩,⟨⟨(R u65 Z421 65),Z4017,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1137 7),Z2011,(R u121 Z3150 121)⟩,⟨⟨(R Z598 u108 108),Z4101,(R Z598 u108 108),(R Z598 u108 108)⟩,Z1317,Z2401,Z3390⟩,⟨Z780,Z1542,Z2643,Z3756⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3939,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,(R u84 Z1014 84),(R u100 Z1799 100),Z2895⟩,⟨⟨(R u106 Z473 106),Z4036,(R u106 Z473 106),(R u106 Z473 106)⟩,Z1182,(R u110 (R u106 Z2150 106) 110),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z657,Z4140,Z657,Z657⟩,(R (R Z1366 u28 28) u59 59),(R u44 Z2442 44),Z3501⟩,⟨Z806,Z1562,(R u100 (R u84 Z2692 84) 100),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,Z873,Z1597,Z2772⟩,⟨⟨(R u71 Z328 71),Z3964,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1070 u69 69),(R u101 Z1890 101),(R u121 Z2940 121)⟩,⟨⟨Z520,(R Z4061 u56 56),Z520,Z520⟩,Z1232,(R u110 (R u101 Z2304 101) 110),Z3310⟩,⟨⟨(R u7 Z716 7),Z4167,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u84 Z1434 84),Z2545,Z3593⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3901,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z904 84),Z1642,Z2797⟩,⟨⟨(R u71 Z369 71),Z4002,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1110,(R u101 Z1938 101),(R u57 Z3111 57)⟩,⟨⟨(R u44 Z553 44),Z4087,(R u44 Z553 44),(R u44 Z553 44)⟩,(R u121 Z1277 121),(R u110 (R u106 Z2368 106) 110),Z3335⟩,⟨Z754,Z1529,Z2594,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3925,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z958,(R u101 (R u65 Z1704 65) 101),Z2843⟩,⟨⟨Z436,Z4021,Z436,Z436⟩,(R u7 Z1148 7),(R u100 Z2055 100),(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64)⟩,⟨⟨Z609,Z4118,Z609,Z609⟩,Z1326,Z2411,Z3433⟩,⟨Z790,Z1546,Z2647,Z3763⟩⟩,⟨⟨⟨Z285,Z3944,Z285,Z285⟩,(R u84 Z1020 84),(R u100 Z1848 100),Z2903⟩,⟨⟨(R u106 Z479 106),Z4042,(R u106 Z479 106),(R u106 Z479 106)⟩,(R u84 Z1209 84),(R u44 Z2171 44),Z3257⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4145,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,Z1386,(R u110 Z2465 110),Z3531⟩,⟨(R u1 Z817 1),Z1569,(R u37 Z2716 37),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,Z884,Z1604,Z2781⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3969,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1075 u69 69),(R u101 Z1896 101),(R u121 Z2944 121)⟩,⟨⟨Z526,Z4066,Z526,Z526⟩,(R u57 Z1244 57),(R u101 Z2313 101),(R Z3315 u124 124)⟩,⟨(R u7 Z723 7),(R Z1470 u30 30),Z2554,Z3615⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3905,(R u65 Z68 65),(R u65 Z68 65)⟩,Z910,Z1654,Z2804⟩,⟨⟨(R u1 Z389 1),Z4007,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1123,(R u37 (R u7 Z1962 7) 37),(R u121 Z3132 121)⟩,⟨⟨Z574,Z4091,Z574,Z574⟩,Z1288,(R u110 (R u106 Z2373 106) 110),Z3341⟩,⟨Z768,Z1533,(R Z2618 u59 59),Z3699⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3929,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z999 84),(R u100 Z1750 100),Z2858⟩,⟨⟨Z452,Z4027,Z452,Z452⟩,(R u71 Z1165 71),(R Z2086 u42 42),Z3193⟩,⟨⟨Z631,Z4122,Z631,Z631⟩,(R Z1338 u122 122),Z2420,Z3449⟩,⟨Z796,Z1552,(R u100 Z2676 100),Z3778⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3949,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1025,(R u100 Z1867 100),Z2909⟩,⟨⟨Z483,(R Z4046 u56 56),Z483,Z483⟩,(R u84 Z1215 84),(R Z2217 u108 108),Z3261⟩,⟨⟨(R u110 Z687 110),(R Z4149 u56 56),(R u110 Z687 110),(R u110 Z687 110)⟩,Z1390,(R Z2486 u108 108),Z3563⟩,⟨(R u65 Z843 65),Z1582,(R u101 Z2736 101),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z892 84),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2788⟩,⟨⟨(R u7 Z342 7),Z3974,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1083,(R u101 (R Z1904 u69 69) 101),(R u121 Z3038 121)⟩,⟨⟨Z535,Z4072,Z535,Z535⟩,(R u57 Z1251 57),(R u101 Z2322 101),Z3321⟩,⟨(R u71 Z739 71),Z1494,(R Z2566 u58 58),Z3620⟩⟩,⟨⟨⟨Z87,Z3909,Z87,Z87⟩,Z935,Z1658,(R Z2829 u56 56)⟩,⟨⟨(R u1 Z398 1),Z4012,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1127,(R u101 (R u71 Z1988 71) 101),(R u121 Z3142 121)⟩,⟨⟨(R Z594 u108 108),(R Z4095 u56 56),(R Z594 u108 108),(R Z594 u108 108)⟩,(R (R Z1312 u28 28) u58 58),Z2385,Z3384⟩,⟨Z774,Z1538,Z2639,Z3732⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3935,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,(R u84 Z1004 84),(R u106 Z1755 106),Z2889⟩,⟨⟨Z467,Z4032,Z467,Z467⟩,(R u71 Z1172 71),(R u121 Z2102 121),(R u110 Z3204 110)⟩,⟨⟨(R Z647 u69 69),Z4128,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1358,Z2432,Z3469⟩,⟨Z801,Z1557,(R u100 (R u84 Z2683 84) 100),Z3786⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3954,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1051,(R u37 Z1873 37),(R u57 Z2925 57)⟩,⟨⟨Z487,Z4051,Z487,Z487⟩,(R u84 Z1221 84),(R Z2221 u108 108),Z3293⟩,⟨⟨(R u110 Z696 110),(R Z4154 u56 56),(R u110 Z696 110),(R u110 Z696 110)⟩,Z1421,(R u121 Z2519 121),Z3569⟩,⟨(R u65 Z851 65),Z1586,(R u101 Z2745 101),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R u65 Z19 65),(R u65 Z19 65)⟩,Z864,Z1592,Z2762⟩,⟨⟨(R u71 Z321 71),Z3961,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1062,(R u37 Z1885 37),(R u121 Z2937 121)⟩,⟨⟨Z512,Z4058,Z512,Z512⟩,(R u84 Z1226 84),(R u44 (R (R Z2245 u36 36) u42 42) 44),Z3304⟩,⟨⟨(R u7 Z710 7),Z4161,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u84 Z1428 84),Z2537,Z3579⟩⟩,⟨⟨⟨Z61,Z3896,Z61,Z61⟩,(R u84 Z901 84),Z1636,Z2794⟩,⟨⟨(R u71 Z366 71),Z3999,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1102 u30 30),(R u101 Z1934 101),Z3105⟩,⟨⟨Z545,Z4078,Z545,Z545⟩,(R u121 Z1271 121),(R u110 Z2365 110),Z3328⟩,⟨(R u71 Z748 71),Z1499,(R Z2591 u122 122),Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3920,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z948 84),(R u101 (R u65 Z1692 65) 101),Z2837⟩,⟨⟨(R u65 Z422 65),Z4018,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1139 7),(R u100 Z2049 100),Z3158⟩,⟨⟨Z599,Z4102,Z599,Z599⟩,Z1319,Z2404,Z3412⟩,⟨Z785,Z1543,Z2644,Z3757⟩⟩,⟨⟨⟨Z247,Z3941,Z247,Z247⟩,(R u84 Z1017 84),Z1817,Z2896⟩,⟨⟨(R u106 Z476 106),Z4037,(R u106 Z476 106),(R u106 Z476 106)⟩,Z1184,(R u110 (R u106 Z2161 106) 110),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z663,Z4141,Z663,Z663⟩,Z1373,(R (R Z2459 u46 46) u64 64),Z3506⟩,⟨Z808,Z1563,Z2700,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,Z881,Z1598,Z2773⟩,⟨⟨(R u71 Z330 71),Z3965,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1072 u69 69),(R u101 Z1891 101),(R u121 Z2941 121)⟩,⟨⟨Z522,Z4063,Z522,Z522⟩,Z1235,(R u110 (R u101 Z2307 101) 110),(R Z3311 u124 124)⟩,⟨(R u7 Z719 7),(R u84 Z1437 84),Z2547,Z3596⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3902,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z905 84),Z1646,Z2798⟩,⟨⟨(R u71 Z370 71),Z4003,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1119,(R u110 (R u101 Z1939 101) 110),(R u57 Z3112 57)⟩,⟨⟨(R u44 Z559 44),Z4088,(R u44 Z559 44),(R u44 Z559 44)⟩,(R u121 Z1279 121),(R u110 Z2369 110),Z3336⟩,⟨Z758,Z1530,Z2601,Z3665⟩⟩,⟨⟨⟨Z141,Z3926,Z141,Z141⟩,Z969,Z1712,Z2847⟩,⟨⟨Z440,Z4023,Z440,Z440⟩,(R u7 Z1149 7),(R u100 Z2056 100),(R (R (R Z3183 u30 30) u46 46) u58 58)⟩,⟨⟨(R Z625 u5 5),Z4119,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1331,Z2414,Z3434⟩,⟨Z791,Z1547,(R u60 Z2649 60),Z3764⟩⟩,⟨⟨⟨Z287,Z3945,Z287,Z287⟩,(R u84 Z1021 84),(R u100 Z1851 100),Z2906⟩,⟨⟨Z480,Z4043,Z480,Z480⟩,Z1210,(R u44 Z2177 44),Z3258⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4146,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1387,(R u110 Z2475 110),Z3534⟩,⟨(R u1 Z819 1),Z1571,(R u101 Z2729 101),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3878,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z885 u20 20),Z1606,Z2783⟩,⟨⟨Z334,Z3970,Z334,Z334⟩,Z1076,(R u101 Z1898 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z529,Z4068,Z529,Z529⟩,(R u57 Z1245 57),(R u101 Z2316 101),(R Z3316 u124 124)⟩,⟨(R u7 Z725 7),Z1475,(R Z2562 u58 58),Z3616⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3906,(R u65 Z69 65),(R u65 Z69 65)⟩,Z915,Z1655,Z2805⟩,⟨⟨(R u1 Z392 1),Z4009,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1124,(R u37 (R u7 Z1971 7) 37),(R u121 Z3136 121)⟩,⟨⟨Z575,Z4092,Z575,Z575⟩,Z1296,(R u110 (R u106 Z2374 106) 110),Z3351⟩,⟨Z770,Z1534,(R Z2620 u59 59),Z3706⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3930,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u84 Z1000 84),(R u106 (R u100 Z1752 100) 106),Z2886⟩,⟨⟨Z454,Z4028,Z454,Z454⟩,(R u71 Z1167 71),(R u121 (R u106 Z2093 106) 121),(R u110 Z3198 110)⟩,⟨⟨Z635,Z4123,Z635,Z635⟩,(R Z1339 u122 122),Z2424,Z3452⟩,⟨Z797,Z1553,(R u84 Z2677 84),Z3780⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3950,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1028,(R (R u100 Z1868 100) u108 108),Z2910⟩,⟨⟨(R u106 Z484 106),Z4048,(R u106 Z484 106),(R u106 Z484 106)⟩,Z1217,(R Z2218 u108 108),Z3262⟩,⟨⟨(R u110 Z688 110),Z4151,(R u110 Z688 110),(R u110 Z688 110)⟩,Z1391,Z2488,Z3564⟩,⟨(R u65 Z845 65),Z1583,(R u101 Z2738 101),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3882,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z894 84),(R (R Z1630 u30 30) u64 64),Z2790⟩,⟨⟨(R u7 Z344 7),Z3975,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1088,(R u37 Z1911 37),(R u121 Z3039 121)⟩,⟨⟨Z538,Z4073,Z538,Z538⟩,(R u57 Z1253 57),(R u110 (R u106 Z2356 106) 110),Z3322⟩,⟨(R u71 Z740 71),Z1495,(R Z2567 u58 58),Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3910,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z938 u20 20),(R u37 (R u1 Z1666 1) 37),(R Z2830 u56 56)⟩,⟨⟨(R u1 Z402 1),(R Z4013 u56 56),(R u1 Z402 1),(R u1 Z402 1)⟩,Z1128,(R u101 (R u71 Z1997 71) 101),(R u121 Z3143 121)⟩,⟨⟨(R Z595 u108 108),(R Z4096 u56 56),(R Z595 u108 108),(R Z595 u108 108)⟩,(R (R Z1313 u30 30) u58 58),Z2388,Z3385⟩,⟨Z775,Z1539,Z2640,Z3752⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3936,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1005 84),(R u106 Z1758 106),Z2890⟩,⟨⟨Z469,Z4033,Z469,Z469⟩,(R u71 Z1174 71),(R u121 Z2106 121),(R Z3206 u122 122)⟩,⟨⟨(R Z649 u69 69),Z4129,(R Z649 u69 69),(R Z649 u69 69)⟩,(R (R Z1363 u28 28) u59 59),Z2434,Z3488⟩,⟨Z802,Z1558,(R u100 Z2685 100),Z3787⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3955,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1053,(R u37 Z1875 37),(R u57 Z2927 57)⟩,⟨⟨Z493,Z4052,Z493,Z493⟩,Z1222,Z2222,Z3294⟩,⟨⟨(R u110 Z697 110),Z4156,(R u110 Z697 110),(R u110 Z697 110)⟩,(R u84 Z1422 84),(R u121 Z2523 121),Z3570⟩,⟨(R u65 Z853 65),Z1588,(R u101 Z2746 101),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,Z869,Z1594,Z2770⟩,⟨⟨(R u71 Z322 71),Z3962,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1064,(R u37 (R Z1888 u5 5) 37),(R u121 Z2938 121)⟩,⟨⟨Z515,Z4059,Z515,Z515⟩,(R u84 Z1227 84),Z2276,Z3305⟩,⟨⟨(R u7 Z713 7),(R Z4163 u56 56),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u84 Z1431 84),Z2541,Z3589⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3897,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u84 Z902 84),Z1637,Z2795⟩,⟨⟨(R u71 Z367 71),Z4000,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1104,(R u110 (R u101 Z1936 101) 110),(R u57 Z3106 57)⟩,⟨⟨Z546,Z4083,Z546,Z546⟩,(R u121 Z1274 121),(R u110 (R u106 Z2366 106) 110),Z3331⟩,⟨(R u71 Z749 71),Z1527,(R Z2592 u122 122),Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3923,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z950 84),(R u101 (R u65 Z1698 65) 101),Z2839⟩,⟨⟨(R u65 Z424 65),Z4019,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1145 7),Z2053,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z602,Z4116,Z602,Z602⟩,Z1320,Z2408,Z3424⟩,⟨Z787,Z1544,Z2645,Z3759⟩⟩,⟨⟨⟨Z261,Z3942,Z261,Z261⟩,(R u84 Z1018 84),(R u100 Z1845 100),Z2897⟩,⟨⟨Z477,Z4039,Z477,Z477⟩,Z1196,(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z673 u30 30),Z4142,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1375,(R u110 Z2463 110),Z3519⟩,⟨Z811,Z1566,(R u37 Z2712 37),Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,Z882,Z1600,(R Z2776 u56 56)⟩,⟨⟨(R u71 Z331 71),Z3966,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1073 u69 69),(R u101 Z1892 101),(R u121 Z2942 121)⟩,⟨⟨Z523,Z4064,Z523,Z523⟩,(R u57 Z1239 57),(R u110 (R u101 Z2310 101) 110),(R Z3312 u124 124)⟩,⟨(R u7 Z720 7),(R Z1443 u124 124),Z2548,Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3903,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z906 84),Z1652,Z2799⟩,⟨⟨Z386,Z4004,Z386,Z386⟩,Z1120,(R u110 (R u101 Z1940 101) 110),(R u57 Z3116 57)⟩,⟨⟨(R Z567 u28 28),Z4089,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u121 Z1280 121),(R u110 Z2370 110),Z3337⟩,⟨Z761,Z1531,(R Z2615 u59 59),Z3670⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3927,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u84 Z997 84),(R (R Z1734 u36 36) u42 42),Z2850⟩,⟨⟨Z443,Z4024,Z443,Z443⟩,(R u71 Z1161 71),Z2057,(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64)⟩,⟨⟨Z626,Z4120,Z626,Z626⟩,(R Z1336 u122 122),Z2415,Z3439⟩,⟨Z794,Z1550,(R (R (R Z2670 u20 20) u36 36) u56 56),Z3775⟩⟩,⟨⟨⟨Z290,Z3946,Z290,Z290⟩,(R u84 Z1022 84),(R (R u100 Z1865 100) u108 108),Z2907⟩,⟨⟨(R u106 Z481 106),Z4044,(R u106 Z481 106),(R u106 Z481 106)⟩,Z1212,Z2185,Z3259⟩,⟨⟨(R u110 Z682 110),Z4147,(R u110 Z682 110),(R u110 Z682 110)⟩,Z1388,(R u110 Z2476 110),Z3545⟩,⟨(R u1 Z823 1),Z1580,(R u101 Z2732 101),Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3879,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z887 u20 20),Z1614,Z2784⟩,⟨⟨(R u7 Z337 7),Z3972,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1077,(R u101 Z1899 101),(R u121 Z3036 121)⟩,⟨⟨Z531,Z4069,Z531,Z531⟩,(R u57 Z1248 57),(R u101 Z2317 101),Z3317⟩,⟨(R u71 Z733 71),Z1477,(R Z2563 u58 58),Z3618⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3907,(R u65 Z70 65),(R u65 Z70 65)⟩,Z917,Z1656,Z2806⟩,⟨⟨(R u1 Z395 1),Z4010,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1125,(R u37 (R u7 Z1973 7) 37),(R u121 Z3137 121)⟩,⟨⟨Z578,Z4093,Z578,Z578⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u110 Z2379 110),Z3352⟩,⟨Z771,Z1535,Z2632,Z3726⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z3931 u56 56),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1001 84),(R u106 (R u100 Z1753 100) 106),Z2887⟩,⟨⟨Z457,Z4029,Z457,Z457⟩,(R u71 Z1169 71),(R u121 (R u106 Z2096 106) 121),Z3199⟩,⟨⟨Z637,(R Z4124 u56 56),Z637,Z637⟩,(R Z1340 u122 122),Z2427,Z3456⟩,⟨Z798,Z1554,(R u100 Z2679 100),Z3783⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3952,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1032,(R (R u100 Z1869 100) u108 108),Z2911⟩,⟨⟨(R u106 Z485 106),Z4049,(R u106 Z485 106),(R u106 Z485 106)⟩,(R u84 Z1219 84),(R Z2219 u108 108),Z3263⟩,⟨⟨(R u110 Z693 110),Z4152,(R u110 Z693 110),(R u110 Z693 110)⟩,Z1392,(R u57 Z2490 57),Z3566⟩,⟨(R u65 Z847 65),Z1584,(R u101 Z2740 101),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,Z895,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2791⟩,⟨⟨(R u71 Z362 71),(R Z3976 u56 56),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1089,(R Z1931 u46 46),(R u121 Z3040 121)⟩,⟨⟨Z540,Z4074,Z540,Z540⟩,(R u121 Z1265 121),(R u110 Z2358 110),Z3323⟩,⟨(R u71 Z742 71),Z1496,Z2586,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3911,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z940 u20 20),(R u37 (R u1 Z1672 1) 37),Z2833⟩,⟨⟨(R u65 Z415 65),Z4015,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1132 7),(R u101 (R u71 Z1999 71) 101),(R u121 Z3144 121)⟩,⟨⟨(R Z596 u108 108),Z4099,(R Z596 u108 108),(R Z596 u108 108)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2392,Z3386⟩,⟨Z777,Z1540,Z2641,Z3753⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3937,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u84 Z1008 84),Z1765,Z2892⟩,⟨⟨(R u106 Z470 106),Z4034,(R u106 Z470 106),(R u106 Z470 106)⟩,(R u71 Z1175 71),(R u121 Z2109 121),Z3211⟩,⟨⟨Z652,Z4130,Z652,Z652⟩,(R (R Z1364 u28 28) u59 59),Z2435,Z3495⟩,⟨Z803,Z1559,(R u84 Z2686 84),Z3793⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z3956 u56 56),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1054,(R u37 Z1876 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z496,Z4054,Z496,Z496⟩,Z1223,(R u60 (R u44 Z2229 44) 60),Z3298⟩,⟨⟨Z699,Z4157,Z699,Z699⟩,Z1423,(R u121 Z2525 121),Z3572⟩,⟨(R u65 Z854 65),Z1589,Z2748,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,Z871,Z1595,Z2771⟩,⟨⟨(R u71 Z327 71),Z3963,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1067,(R u101 Z1889 101),(R u121 Z2939 121)⟩,⟨⟨Z519,Z4060,Z519,Z519⟩,Z1228,(R u37 Z2287 37),Z3306⟩,⟨⟨(R u7 Z714 7),(R Z4164 u56 56),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1432,Z2542,Z3591⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3898,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z903 84),Z1639,Z2796⟩,⟨⟨(R u71 Z368 71),Z4001,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1107,(R u101 Z1937 101),(R u57 Z3110 57)⟩,⟨⟨(R u44 Z550 44),Z4084,(R u44 Z550 44),(R u44 Z550 44)⟩,(R u121 Z1276 121),(R u110 (R u106 Z2367 106) 110),Z3333⟩,⟨(R u71 Z751 71),Z1528,(R Z2593 u122 122),Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3924,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z952 84),(R u101 (R u65 Z1703 65) 101),Z2841⟩,⟨⟨(R u65 Z427 65),Z4020,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u7 Z1146 7),(R u100 Z2054 100),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z605,Z4117,Z605,Z605⟩,Z1325,Z2409,Z3427⟩,⟨Z788,Z1545,Z2646,Z3762⟩⟩,⟨⟨⟨Z264,Z3943,Z264,Z264⟩,(R u84 Z1019 84),(R u100 Z1847 100),Z2900⟩,⟨⟨Z478,Z4040,Z478,Z478⟩,(R (R Z1205 u20 20) u56 56),Z2170,Z3247⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4143 u56 56),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1384,(R u110 Z2464 110),Z3524⟩,⟨(R u1 Z814 1),Z1568,(R u37 Z2714 37),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,Z883,Z1603,Z2780⟩,⟨⟨(R u71 Z332 71),Z3967,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1074 u69 69),(R u101 Z1895 101),(R u121 Z2943 121)⟩,⟨⟨Z525,Z4065,Z525,Z525⟩,(R u57 Z1242 57),(R u110 (R u101 Z2311 101) 110),(R Z3313 u124 124)⟩,⟨(R u7 Z722 7),(R Z1469 u30 30),Z2553,Z3614⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3904,(R u65 Z67 65),(R u65 Z67 65)⟩,Z907,Z1653,Z2801⟩,⟨⟨Z387,Z4006,Z387,Z387⟩,Z1121,(R u101 Z1941 101),(R u57 Z3118 57)⟩,⟨⟨Z573,Z4090,Z573,Z573⟩,Z1282,(R u110 (R u106 Z2372 106) 110),Z3339⟩,⟨Z764,Z1532,(R Z2616 u59 59),Z3679⟩⟩,⟨⟨⟨Z178,Z3928,Z178,Z178⟩,(R u84 Z998 84),(R u106 (R u100 Z1749 100) 106),Z2855⟩,⟨⟨Z446,Z4026,Z446,Z446⟩,(R u71 Z1163 71),Z2061,(R u110 Z3192 110)⟩,⟨⟨Z628,Z4121,Z628,Z628⟩,(R Z1337 u122 122),Z2418,Z3445⟩,⟨Z795,Z1551,Z2674,Z3776⟩⟩,⟨⟨⟨Z293,Z3947,Z293,Z293⟩,Z1023,(R (R u100 Z1866 100) u108 108),Z2908⟩,⟨⟨(R u106 Z482 106),Z4045,(R u106 Z482 106),(R u106 Z482 106)⟩,(R u84 Z1213 84),Z2214,Z3260⟩,⟨⟨(R u110 Z685 110),Z4148,(R u110 Z685 110),(R u110 Z685 110)⟩,Z1389,(R u110 Z2477 110),Z3551⟩,⟨(R u65 Z840 65),Z1581,(R u101 Z2734 101),Z3833⟩⟩⟩,⟨⟨⟨⟨Z35,Z3880,Z35,Z35⟩,(R u84 Z891 84),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2786⟩,⟨⟨(R u7 Z340 7),Z3973,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1080,(R u101 Z1901 101),(R u121 Z3037 121)⟩,⟨⟨Z532,Z4071,Z532,Z532⟩,(R u57 Z1250 57),(R u101 Z2320 101),Z3319⟩,⟨(R u71 Z736 71),Z1487,(R Z2565 u58 58),Z3619⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3908,(R u65 Z71 65),(R u65 Z71 65)⟩,Z932,Z1657,Z2824⟩,⟨⟨(R u1 Z396 1),Z4011,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1126,(R u37 (R u7 Z1974 7) 37),(R u121 Z3138 121)⟩,⟨⟨Z593,Z4094,Z593,Z593⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2382,Z3382⟩,⟨Z772,Z1537,Z2636,Z3727⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z3932 u56 56),(R u100 Z182 100),(R u100 Z182 100)⟩,(R u84 Z1002 84),(R u100 Z1754 100),Z2888⟩,⟨⟨(R Z462 u42 42),(R Z4030 u56 56),(R Z462 u42 42),(R Z462 u42 42)⟩,(R u71 Z1171 71),(R u121 (R u106 Z2100 106) 121),(R u110 Z3200 110)⟩,⟨⟨Z644,(R Z4125 u56 56),Z644,Z644⟩,Z1341,Z2430,Z3458⟩,⟨Z799,Z1556,(R u84 Z2680 84),Z3784⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3953,(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z1046 u5 5),(R (R u100 Z1870 100) u108 108),(R u57 Z2923 57)⟩,⟨⟨(R u106 Z486 106),Z4050,(R u106 Z486 106),(R u106 Z486 106)⟩,(R u84 Z1220 84),(R Z2220 u108 108),Z3292⟩,⟨⟨(R u110 Z694 110),Z4153,(R u110 Z694 110),(R u110 Z694 110)⟩,Z1393,(R u121 Z2516 121),Z3568⟩,⟨(R u65 Z849 65),Z1585,(R u101 Z2742 101),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3886,(R u1 Z44 1),(R u1 Z44 1)⟩,Z897,Z1634,Z2792⟩,⟨⟨(R u71 Z364 71),Z3978,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1092,(R u101 Z1932 101),(R u121 Z3041 121)⟩,⟨⟨Z541,(R Z4075 u56 56),Z541,Z541⟩,(R u121 Z1268 121),(R u110 (R u106 Z2361 106) 110),Z3325⟩,⟨(R u71 Z745 71),Z1497,(R Z2588 u122 122),Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3914,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z945 84),(R u37 (R u1 Z1677 1) 37),Z2834⟩,⟨⟨(R u65 Z418 65),Z4016,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1135 7),(R u101 (R u71 Z2000 71) 101),(R u121 Z3149 121)⟩,⟨⟨(R Z597 u108 108),Z4100,(R Z597 u108 108),(R Z597 u108 108)⟩,Z1315,Z2394,Z3388⟩,⟨Z778,Z1541,Z2642,Z3754⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3938,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R u84 Z1011 84),(R Z1787 u36 36),Z2893⟩,⟨⟨Z472,Z4035,Z472,Z472⟩,Z1177,(R u110 (R u106 Z2148 106) 110),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z653,Z4131,Z653,Z653⟩,(R (R Z1365 u28 28) u59 59),(R u44 Z2440 44),Z3500⟩,⟨Z804,Z1560,(R u100 (R u84 Z2689 84) 100),Z3810⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3958,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1056,(R u37 Z1879 37),(R u121 Z2935 121)⟩,⟨⟨Z499,Z4055,Z499,Z499⟩,Z1224,(R u60 (R u44 Z2233 44) 60),Z3299⟩,⟨⟨Z705,(R Z4158 u56 56),Z705,Z705⟩,(R u84 Z1425 84),(R u121 Z2529 121),Z3574⟩,⟨(R u65 Z856 65),Z1590,Z2753,Z3862⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
