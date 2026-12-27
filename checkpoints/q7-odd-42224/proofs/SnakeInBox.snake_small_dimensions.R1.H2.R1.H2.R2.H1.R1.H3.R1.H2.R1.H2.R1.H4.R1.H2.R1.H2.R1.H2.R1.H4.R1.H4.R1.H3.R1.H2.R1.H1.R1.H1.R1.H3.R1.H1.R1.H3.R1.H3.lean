import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2425680 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (lf 24741763391493) (lf 8560262138234951729288) (lf 7449960547)) (node (node (lf 24740957921293) (lf 10201194520) (lf 24740957921293) (lf 24740957921293)) (lf 129205167038635) (lf 48933972254741) (lf 2023635)) (node (node (lf 117108257235091) (lf 123157516910646) (lf 117108257235091) (lf 117108257235091)) (lf 169328146415636) (lf 1008925627905638600) (lf 3187075)) (node (node (lf 51131384569883) (lf 125358553464916) (lf 51131384569883) (lf 51131384569883)) (lf 12550856879) (lf 1013431976714764496) (lf 3473717))) (node (node (node (lf 872488965) (lf 3539321) (lf 872488965) (lf 872488965)) (lf 1026915284316102818) (lf 1053962173398220994) (lf 62129722662989)) (node (node (lf 1187975) (lf 109961632350236) (lf 1187975) (lf 1187975)) (lf 1433647) (lf 8117540287063797563540) (lf 8523800631)) (node (node (lf 47832447049751) (lf 12483166266) (lf 47832447049751) (lf 47832447049751)) (lf 9076626847213796245654) (lf 53332555817045) (lf 3383707)) (node (node (lf 2080595991) (lf 126459138850916) (lf 2080595991) (lf 2080595991)) (lf 1630403) (lf 15504007331) (lf 3178821))) (node (node (node (lf 7231862348606289805445) (lf 12214255623) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005338443943) (lf 647239) (lf 1067481769849749676)) (node (node (lf 11879456905) (lf 11274936360) (lf 11879456905) (lf 11879456905)) (lf 26941189365801) (lf 8191327264458147414166) (lf 8255266875)) (node (node (lf 10330573015638421454868) (lf 1597552) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12550758555) (lf 121510733455517) (lf 3293463)) (node (lf 88521357631641) (lf 125908377215173) (lf 128108474179749) (lf 3375445))) (node (node (node (lf 22541666230281) (lf 15301927012) (lf 22541666230281) (lf 22541666230281)) (lf 128105521160359) (lf 5839167571) (lf 13577312605488510795824)) (node (node (lf 7748434236364146507923) (lf 13892943916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 417827) (lf 48933972287513) (lf 1139544861982818492)) (node (node (lf 32437539397651) (lf 14228774996) (lf 32437539397651) (lf 32437539397651)) (lf 139100906021037) (lf 1826911) (lf 3260711)) (node (lf 2886000675) (lf 8486466157489704943750) (lf 9076870068535266394278) (lf 3342687)))) (node (node (node (node (lf 9518817198302440767492) (lf 3482023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528088969221) (lf 745549) (lf 109412288176133265261609002)) (node (node (lf 95117487743109) (lf 123155503644696) (lf 95117487743109) (lf 95117487743109)) (lf 59926403964965) (lf 12544182333624451366932) (lf 1728691)) (node (node (lf 117108257235077) (lf 138550679928886) (lf 117108257235077) (lf 117108257235077)) (lf 30239992635415) (lf 6376104027) (lf 3252619)) (node (node (lf 85837127663781805736280084) (lf 139652204838996) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1144016572148727966) (lf 1013431976446263456) (lf 3408183))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (lf 1368103) (lf 7315628109) (lf 68726792429613)) (node (node (lf 1433735) (lf 117658213859356) (lf 1433735) (lf 1433735)) (lf 7449468971) (lf 9003002018649834291348) (lf 17114783975)) (node (node (lf 118207768879251) (lf 647235) (lf 118207768879251) (lf 118207768879251)) (lf 12416524441) (lf 53332555767837) (lf 3195149)) (node (node (lf 1319071) (lf 15435956326) (lf 1319071) (lf 1319071)) (lf 46734412161093) (lf 55531981545509) (lf 3227975))) (node (node (node (lf 581639) (lf 1597575) (lf 581639) (lf 581639)) (lf 8486322024707295297670) (lf 1695943) (lf 69826572574823)) (node (node (lf 14027202705) (lf 123156577386536) (lf 14027202705) (lf 14027202705)) (lf 62125695639569) (lf 9076798001593970114710) (lf 68727732019261)) (node (node (lf 119307280507029) (lf 17047249022) (lf 119307280507029) (lf 119307280507029)) (lf 4094124061) (lf 123709890928797) (lf 3522841)) (node (lf 123705863954585) (lf 117111747289221) (lf 9003056068993060733092) (lf 3490133))) (node (node (node (lf 79791760605864921497911300) (lf 16912449543) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560081976655523119240) (lf 14430150867) (lf 1007715)) (node (node (lf 1946329107) (lf 125355869110316) (lf 1946329107) (lf 1946329107)) (lf 3691405331) (lf 6510288921) (lf 14093884496544902529118)) (node (node (lf 10404369013426501156891) (lf 15034081376) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 16980091037) (lf 123710025195679) (lf 3457321)) (node (lf 12013838499) (lf 12101460469257547055112) (lf 9076870067985174806694) (lf 3424613)))) (node (node (node (node (lf 1597573) (lf 3539315) (lf 1597573) (lf 1597573)) (lf 95119098552483) (lf 1695949) (lf 16040943787)) (node (node (lf 918820095555379332) (lf 138548666662936) (lf 918820095555379332) (lf 918820095555379332)) (lf 90673421238059478307602444) (lf 119311307530437) (lf 16443547861)) (node (node (lf 954846693886673028) (lf 109963645616186) (lf 954846693886673028) (lf 954846693886673028)) (lf 1396180759362289686) (lf 14967087323) (lf 3326211)) (node (node (lf 121508719730829) (lf 14362214486) (lf 121508719730829) (lf 121508719730829)) (lf 1515697) (lf 7181475939) (lf 3522871))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (lf 56628540137507) (lf 14027432077) (lf 139104127639781)) (node (node (lf 1140957193) (lf 10469900316) (lf 1140957193) (lf 1140957193)) (lf 16040468655) (lf 48934106488855) (lf 16577781943)) (node (node (lf 118209782145171) (lf 14228676692) (lf 118209782145171) (lf 118209782145171)) (lf 67624059232283) (lf 68725718556701) (lf 3260687)) (node (node (lf 14966579355) (lf 17046683760) (lf 14966579355) (lf 14966579355)) (lf 55531042086981) (lf 1603336999258325028) (lf 3457353))) (node (node (node (lf 1630343) (lf 1695879) (lf 1630343) (lf 1630343)) (lf 1333091880732508196) (lf 62127843418185) (lf 131407411994799)) (node (node (lf 1812127763) (lf 138549740404776) (lf 1812127763) (lf 1812127763)) (lf 11879702697) (lf 48934106603545) (lf 14020088513050138345532)) (node (node (lf 6789122479188201341064) (lf 117661166649416) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8389107757) (lf 139103053717709) (lf 3326235)) (node (lf 123705863938201) (lf 8412670172895966150788) (lf 13208400242012121219142) (lf 3473751))) (node (node (node (lf 110512261111941) (lf 85772107743256) (lf 110512261111941) (lf 110512261111941)) (lf 1400875) (lf 14430134419) (lf 811059)) (node (node (lf 1677893637) (lf 139649520484396) (lf 1677893637) (lf 1677893637)) (lf 12282388627) (lf 119311441764505) (lf 1040509)) (node (node (lf 102814874558611) (lf 917583) (lf 102814874558611) (lf 102814874558611)) (lf 1532079) (lf 140202699612375) (lf 3260715)) (node (lf 8338730055520019054755) (lf 119311039013063) (lf 128108474212521) (lf 3359079)))) (node (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (lf 125905692598437) (lf 1925327) (lf 62129722712109)) (node (node (lf 385041) (lf 100066027552796) (lf 385041) (lf 385041)) (lf 8707709976289488486564) (lf 121510599237829) (lf 974951)) (node (node (lf 30238247673875) (lf 117660227125306) (lf 30238247673875) (lf 30238247673875)) (lf 12282388631) (lf 14967070875) (lf 3482023)) (node (node (lf 8117414157133615939724) (lf 126458870415456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 581699) (lf 15504023779) (lf 3522875))) (node (node (node (lf 13221601413) (lf 10470088732) (lf 13221601413) (lf 13221601413)) (lf 96218610196643) (lf 15906611405) (lf 139104127590573)) (node (node (lf 9731940489) (lf 100066832859176) (lf 9731940489) (lf 9731940489)) (lf 1433767) (lf 103367511432038939215052822) (lf 8389615675)) (node (node (lf 7896026205551422750854) (lf 15301640259) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11585104750433446215706) (lf 123709890978005) (lf 3178773)) (node (lf 1318945) (lf 97926681079912863791333380) (lf 130307497681093) (lf 3244363))) (node (node (node (lf 40133315338245) (lf 14362402902) (lf 40133315338245) (lf 40133315338245)) (lf 97318121824421) (lf 1008921229322191048) (lf 1144045712428351662)) (node (node (lf 14161191059) (lf 11543273516) (lf 14161191059) (lf 14161191059)) (lf 11879653521) (lf 53332287332425) (lf 139104597410012)) (node (node (lf 7969822190145161576584) (lf 13422690376) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12685107373) (lf 8265136760400524181660) (lf 3178785)) (node (lf 10805780625) (lf 98531217785703672605851654) (lf 131407277777063) (lf 3178845))) (node (node (node (lf 110512261243017) (lf 102264782405656) (lf 110512261243017) (lf 110512261243017)) (lf 10994736874783114616866) (lf 48933972369477) (lf 2007267)) (node (node (lf 5704491029) (lf 12214460470) (lf 5704491029) (lf 5704491029)) (lf 4093943829) (lf 123709622493385) (lf 1024097)) (node (node (lf 981871590655615122) (lf 17046683727) (lf 981871590655615122) (lf 981871590655615122)) (lf 1499295) (lf 1843297) (lf 3309873)) (node (lf 55528088969251) (lf 128107668971721) (lf 128108407095464) (lf 3539303))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 155653) (lf 155653)) (lf 55528357437477) (lf 8560262142083443769480) (lf 8255299691)) (node (node (lf 24740957888517) (lf 13892780056) (lf 24740957888517) (lf 24740957888517)) (lf 837765199746654370) (lf 51132995510293) (lf 2023603)) (node (node (lf 117108525670547) (lf 125356540198966) (lf 117108525670547) (lf 117108525670547)) (lf 1387141673934684180) (lf 977398781112287384) (lf 3195139)) (node (node (lf 51131384602653) (lf 126458065109076) (lf 51131384602653) (lf 51131384602653)) (lf 17114292407) (lf 8302034753247350751392) (lf 3506485))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (lf 1026913085091496068) (lf 1679437) (lf 62129722662957)) (node (node (lf 1302673) (lf 10469629980) (lf 1302673) (lf 1302673)) (lf 3288719399) (lf 9003002018649834406036) (lf 7986798679)) (node (node (lf 84022336846697872777953286) (lf 138550948364346) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12416639145) (lf 68725718605909) (lf 3178761)) (node (node (lf 6375596055) (lf 15301738596) (lf 6375596055) (lf 6375596055)) (lf 1728707) (lf 15772442787) (lf 3195205))) (node (node (node (lf 73735) (lf 12214919222) (lf 73735) (lf 73735)) (lf 127005875314855) (lf 778319) (lf 1135037413930401964)) (node (node (lf 14026940553) (lf 13892911144) (lf 14026940553) (lf 14026940553)) (lf 62125695688745) (lf 9076798002144061571222) (lf 8255135803)) (node (node (lf 10330573011789929414664) (lf 16912449603) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 846779546229620890) (lf 139103053766813) (lf 3375385)) (node (lf 10805829789) (lf 117111478853765) (lf 9003074085041039229124) (lf 3391829))) (node (node (node (lf 40134926082057) (lf 15436144742) (lf 40134926082057) (lf 40134926082057)) (lf 101716168319113) (lf 6107603027) (lf 974947)) (node (node (lf 1220629) (lf 116559775957036) (lf 1220629) (lf 1220629)) (lf 417811) (lf 5973385241) (lf 1139544861982818492)) (node (node (lf 50031738724379) (lf 14362001487) (lf 50031738724379) (lf 50031738724379)) (lf 139100906021021) (lf 105785658228184424664121374) (lf 3309863)) (node (lf 87650737709102135901454371) (lf 1646665) (lf 8781695141208057757862) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (lf 3020201989) (lf 876621) (lf 16040960235)) (node (node (lf 95118293082253) (lf 125354526933016) (lf 95118293082253) (lf 95118293082253)) (lf 59927477755949) (lf 12544200348022960848916) (lf 1108019663920054450)) (node (node (lf 117108525670533) (lf 139650191573046) (lf 117108525670533) (lf 117108525670533)) (lf 65424633159703) (lf 6241869851) (lf 3285391)) (node (node (lf 85837127663781805736230924) (lf 123159664394326) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1548473) (lf 1013430876934635680) (lf 3424567))) (node (node (node (lf 4630814725) (lf 3441021) (lf 4630814725) (lf 4630814725)) (lf 30239321546787) (lf 14027432133) (lf 59930162339885)) (node (node (lf 1433759) (lf 123155772080156) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 1761367) (lf 17114783959)) (node (node (lf 100615985504407) (lf 1597519) (lf 100615985504407) (lf 100615985504407)) (lf 101717040758936) (lf 68725987057693) (lf 3162383)) (node (node (lf 14966595743) (lf 138553901154406) (lf 14966595743) (lf 14966595743)) (lf 55530505183301) (lf 59930162274341) (lf 3342663))) (node (node (node (lf 1122439) (lf 13422878792) (lf 1122439) (lf 1122439)) (lf 1384489) (lf 1827023) (lf 62129856897071)) (node (node (lf 7674638256168252833928) (lf 125355600674856) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11216124826914795126800) (lf 1777753) (lf 8389501021)) (node (node (lf 119307817394325) (lf 13422420040) (lf 119307817394325) (lf 119307817394325)) (lf 8389107771) (lf 139103322218701) (lf 3195163)) (node (lf 15100813471) (lf 125908377182341) (lf 9003074083391570215076) (lf 3539285))) (node (node (node (lf 92918464454789) (lf 16912539772) (lf 92918464454789) (lf 92918464454789)) (lf 8560118005452542083208) (lf 14698586323) (lf 1007699)) (node (node (lf 5704425491) (lf 126455380754476) (lf 5704425491) (lf 5704425491)) (lf 3959840803) (lf 5973286937) (lf 17114783967)) (node (node (lf 10404369013426501148690) (lf 15301640271) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139100905906333) (lf 140202833862871) (lf 3522857)) (node (lf 11476983971) (lf 12101460473106039095304) (lf 128108608659657) (lf 3457381)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 125905424130211) (lf 1679555) (lf 1071986469458690218)) (node (node (lf 918828891648401540) (lf 139648178307096) (lf 918828891648401540) (lf 918828891648401540)) (lf 130304007577741) (lf 121510330785989) (lf 138554908639444)) (node (node (lf 954848892909928580) (lf 12482895930) (lf 954848892909928580) (lf 954848892909928580)) (lf 11437512780695877238806) (lf 14832853203) (lf 3350935)) (node (node (lf 6936696433977169445004) (lf 138552827412566) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1515681) (lf 6778806307) (lf 3359035))) (node (node (node (lf 13221568645) (lf 10200743943) (lf 13221568645) (lf 13221568645)) (lf 56628540203047) (lf 14832738501) (lf 130307900350637)) (node (node (lf 2214731785) (lf 138548935098396) (lf 2214731785) (lf 2214731785)) (lf 11745452199) (lf 103367511432038939215151174) (lf 16577650871)) (node (node (lf 118209782210711) (lf 14362894422) (lf 118209782210711) (lf 118209782210711)) (lf 11584825526706189451290) (lf 105181121531399715726983244) (lf 3293455)) (node (node (lf 1302679) (lf 139654889193596) (lf 1302679) (lf 1302679)) (lf 55530505150469) (lf 13134568224772871192612) (lf 3490121))) (node (node (node (lf 1122313) (lf 14227767303) (lf 1122313) (lf 1122313)) (lf 1333088032240467976) (lf 123709085556937) (lf 140203773452463)) (node (node (lf 82814444134824463330082835) (lf 139649252048936) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879686313) (lf 6510288983) (lf 139104664527069)) (node (node (lf 7969714099905612644488) (lf 123158724870216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8389107741) (lf 121510330736797) (lf 3440925)) (node (lf 10805813393) (lf 1630279) (lf 13208400242012121219110) (lf 3490135))) (node (node (node (lf 92919001391241) (lf 92369177608216) (lf 92919001391241) (lf 92919001391241)) (lf 32438747504683) (lf 14698569875) (lf 679987)) (node (node (lf 46730922074117) (lf 102266795671606) (lf 46730922074117) (lf 46730922074117)) (lf 12550824099) (lf 123709622509769) (lf 1040497)) (node (node (lf 120407060603027) (lf 1695856) (lf 120407060603027) (lf 120407060603027)) (lf 1532063) (lf 8265145767599913156766) (lf 3309867)) (node (lf 1351717) (lf 128107132035271) (lf 128108541542600) (lf 3408231)))) (node (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (lf 125905424130181) (lf 1794243) (lf 68726792478821)) (node (node (lf 647185) (lf 102265050841116) (lf 647185) (lf 647185)) (lf 8707655931444491223180) (lf 121510599237781) (lf 974935)) (node (node (lf 30238650343447) (lf 123157785346106) (lf 30238650343447) (lf 30238650343447)) (lf 12282290327) (lf 14698569883) (lf 3490053)) (node (node (lf 8117414157133615890572) (lf 15033303136) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 680003) (lf 15772459235) (lf 3244349))) (node (node (node (lf 11074183301) (lf 11275395112) (lf 11074183301) (lf 11074183301)) (lf 100616656707747) (lf 14832738445) (lf 130307497500845)) (node (node (lf 11879456909) (lf 102265856147496) (lf 11879456909) (lf 11879456909)) (lf 16040452263) (lf 103367511432038389123694614) (lf 8523833451)) (node (node (lf 1253401) (lf 15302418532) (lf 1253401) (lf 1253401)) (lf 94905178115550791936065562) (lf 139103322218715) (lf 3211543)) (node (lf 53328528777241) (lf 97926681115943859833552900) (lf 130307497681061) (lf 3260747))) (node (node (node (lf 22541666164741) (lf 15033171975) (lf 22541666164741) (lf 22541666164741)) (lf 92919941079177) (lf 941365585509941392) (lf 62129856946225)) (node (node (lf 10403111059) (lf 13087637548) (lf 10403111059) (lf 10403111059)) (lf 1466419) (lf 6510288981) (lf 139104597409980)) (node (node (lf 7969822190145161560200) (lf 138551887888456) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12685107357) (lf 9298167940976811344028) (lf 3277089)) (node (lf 123705863905425) (lf 127008023060679) (lf 128108608413863) (lf 3244381))) (node (node (node (lf 7379382255801213173892) (lf 10201096216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10994736881380318601250) (lf 48933972369429) (lf 2007251)) (node (node (lf 5704425477) (lf 13893025846) (lf 5704425477) (lf 5704425477)) (lf 1387141673934684180) (lf 123709622493337) (lf 8389533793)) (node (node (lf 981886983952629915) (lf 17047347326) (lf 981886983952629915) (lf 981886983952629915)) (lf 2089143) (lf 123710025212113) (lf 3375413)) (node (lf 3020202019) (lf 8560262142083443769540) (lf 1925227) (lf 3441003))))) (node (node (node (node (node (lf 286725) (lf 3375473) (lf 286725) (lf 286725)) (lf 2751766533) (lf 8560262142083443753096) (lf 7449960491)) (node (node (lf 42334217805837) (lf 116558433779736) (lf 42334217805837) (lf 42334217805837)) (lf 1053944579064422562) (lf 12544200349672429731908) (lf 1859795)) (node (node (lf 86321931657349) (lf 126456051843126) (lf 86321931657349) (lf 86321931657349)) (lf 169328817504276) (lf 1008925627905540248) (lf 3219847)) (node (node (lf 85835946946058649289785356) (lf 14227996756) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 17114259631) (lf 1013431976714764448) (lf 3522869))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (lf 1026915284114751620) (lf 6241755205) (lf 68727060930605)) (node (node (lf 1433745) (lf 13892812828) (lf 1433745) (lf 1433745)) (lf 7449485359) (lf 9002984002601856041108) (lf 7986798647)) (node (node (lf 84023517438318590189256710) (lf 139650460008506) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12416639129) (lf 51133398294557) (lf 3211529)) (node (node (lf 10805829787) (lf 138553766936676) (lf 10805829787) (lf 10805829787)) (lf 1859779) (lf 1876069) (lf 3342661))) (node (node (node (lf 188423) (lf 12482723847) (lf 188423) (lf 188423)) (lf 127005875298467) (lf 909391) (lf 1957999)) (node (node (lf 11879587985) (lf 116559507521576) (lf 11879587985) (lf 11879587985)) (lf 26941055115281) (lf 9076770979996205891734) (lf 2072701)) (node (node (lf 10330573015638421438472) (lf 16913031292) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1548349) (lf 123709890928845) (lf 3408153)) (node (lf 123705863954589) (lf 125907571875973) (lf 9003074085041039229092) (lf 3424597))) (node (node (node (lf 79790579942186610048679940) (lf 917511) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 6789194545579406164104) (lf 5704933395) (lf 974931)) (node (node (lf 1677893651) (lf 117659287601196) (lf 1677893651) (lf 1677893651)) (lf 3959873587) (lf 6510288969) (lf 2089087)) (node (node (lf 10404224882845128286226) (lf 14362992726) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12684992669) (lf 123710025195735) (lf 3375401)) (node (lf 11208532131) (lf 44535120437257) (lf 9076843046387410583718) (lf 3375461)))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (lf 6778363941) (lf 876635) (lf 15906726115)) (node (node (lf 95118293049477) (lf 126454038577176) (lf 95118293049477) (lf 95118293049477)) (lf 90671650296583557193433100) (lf 12544200349672429617172) (lf 16980549861)) (node (node (lf 702645114753925252) (lf 12482797626) (lf 702645114753925252) (lf 702645114753925252)) (lf 1396146124410372118) (lf 6107586587) (lf 3293443)) (node (node (lf 103914654638229) (lf 125358687682646) (lf 103914654638229) (lf 103914654638229)) (lf 1548465) (lf 1859683) (lf 3473719))) (node (node (node (lf 78582687194285503361908741) (lf 3473789) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 30239724216359) (lf 14832771277) (lf 110016824881924623630630988)) (node (node (lf 927837191354318982) (lf 125354795368476) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702695) (lf 48934106587159) (lf 17114783927)) (node (node (lf 118208171548823) (lf 1695939) (lf 118208171548823) (lf 118208171548823)) (lf 1531963) (lf 68725718556749) (lf 3211535)) (node (node (lf 10671579287) (lf 139653412798566) (lf 10671579287) (lf 10671579287)) (lf 55531042054213) (lf 1603340847750594628) (lf 3375433))) (node (node (node (lf 1237127) (lf 647175) (lf 1237127) (lf 1237127)) (lf 22542605918217) (lf 1958095) (lf 110621361578709332567638062)) (node (node (lf 1543675923) (lf 126455112319016) (lf 1543675923) (lf 1543675923)) (lf 97318524526761) (lf 48934106603593) (lf 8389500989)) (node (node (lf 119307280490633) (lf 13893173320) (lf 119307280490633) (lf 119307280490633)) (lf 33539064438813) (lf 123709890863261) (lf 3244315)) (node (lf 88521223381137) (lf 7822338331541218279556) (lf 9003074085041038983332) (lf 3359063))) (node (node (node (lf 92919001325701) (lf 17046683655) (lf 92919001325701) (lf 92919001325701)) (lf 8560118009301034123400) (lf 14295916691) (lf 1007667)) (node (node (lf 1946361877) (lf 11543642156) (lf 1946361877) (lf 1946361877)) (lf 12550856883) (lf 123709622509781) (lf 17114718431)) (node (node (lf 87421711769747) (lf 15302516836) (lf 87421711769747) (lf 87421711769747)) (lf 1135011022429847708) (lf 123710025162911) (lf 3195179)) (node (lf 12013854883) (lf 12101460473106039078920) (lf 128108608659625) (lf 3506533)))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (lf 125905692565667) (lf 1794253) (lf 1941613)) (node (node (lf 918828892453707908) (lf 92369446043676) (lf 918828892453707908) (lf 918828892453707908)) (lf 130303739076749) (lf 121510330785941) (lf 2023543)) (node (node (lf 954848893111279748) (lf 13893058618) (lf 954848893111279748) (lf 954848893111279748)) (lf 1396180759362191382) (lf 14832853147) (lf 3416479)) (node (node (lf 8117288054694580748428) (lf 139652339056726) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 103366442483872) (lf 7181492323) (lf 3391803))) (node (node (node (lf 10000375941) (lf 10201653272) (lf 10000375941) (lf 10000375941)) (lf 88858040197222780681601030) (lf 15906480325) (lf 139104127639725)) (node (node (lf 3288473609) (lf 139648446742556) (lf 3288473609) (lf 3288473609)) (lf 1433771) (lf 103367511432038939215151126) (lf 25233899608)) (node (node (lf 6715326495144419672198) (lf 15033172035) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11585104750433446281258) (lf 105181121531399715726917660) (lf 3326223)) (node (lf 14966579351) (lf 55531042021381) (lf 1603340847750348836) (lf 3162443))) (node (node (node (lf 13745036271621) (lf 14228185172) (lf 13745036271621) (lf 13745036271621)) (lf 1333091880732508168) (lf 123709085556881) (lf 1076488969238724782)) (node (node (lf 10134659219) (lf 100067101294636) (lf 10134659219) (lf 10134659219)) (lf 97318390276241) (lf 5973401673) (lf 139104664395965)) (node (node (lf 7969822190145161576596) (lf 125357748158536) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 68723570745373) (lf 139103053717661) (lf 3473693)) (node (lf 123705863938193) (lf 56630687899719) (lf 13208400238163494748198) (lf 3539287))) (node (node (node (lf 110511187435657) (lf 94568200896536) (lf 110511187435657) (lf 110511187435657)) (lf 32438613270563) (lf 8043744303020015894674) (lf 13651140118577370775602)) (node (node (lf 5704458261) (lf 13087719478) (lf 5704458261) (lf 5704458261)) (lf 12550824083) (lf 123709622509721) (lf 1040481)) (node (node (lf 120409073885339) (lf 16912449615) (lf 120409073885339) (lf 120409073885339)) (lf 2089147) (lf 9371954918371161129118) (lf 3440941)) (node (lf 24741763391523) (lf 128107132035269) (lf 128108541542568) (lf 3424615)))) (node (node (node (node (lf 873787397950718084) (lf 3473785) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692565637) (lf 1925315) (lf 59930565189677)) (node (node (lf 647215) (lf 10469531676) (lf 647215) (lf 647215)) (lf 8707709976289488486540) (lf 121510330671253) (lf 974903)) (node (node (lf 47832447000599) (lf 125356808634426) (lf 47832447000599) (lf 47832447000599)) (lf 16577388711) (lf 999920078253867162) (lf 3514795)) (node (node (lf 2214846491) (lf 138553498501216) (lf 2214846491) (lf 2214846491)) (lf 811075) (lf 15369789603) (lf 3350935))) (node (node (node (lf 13221666949) (lf 11543085063) (lf 13221666949) (lf 13221666949)) (lf 127004935774371) (lf 15906480269) (lf 139104127393965)) (node (node (lf 14026940557) (lf 13087604776) (lf 14026940557) (lf 14026940557)) (lf 1958063) (lf 122609976533143) (lf 8523833435)) (node (node (lf 48929945346069) (lf 15436636262) (lf 48929945346069) (lf 48929945346069)) (lf 11585104749883086422042) (lf 123709890977949) (lf 3227927)) (node (lf 10625756950164884652048) (lf 117111747322053) (lf 130307766132933) (lf 3293515))) (node (node (node (lf 40133852209157) (lf 15033491552) (lf 40133852209157) (lf 40133852209157)) (lf 128104447402149) (lf 1008921229322190992) (lf 7584210993)) (node (node (lf 12013723795) (lf 109962706092076) (lf 12013723795) (lf 12013723795)) (lf 450611) (lf 53332287332377) (lf 139104597278908)) (node (node (lf 1269787) (lf 139651399532616) (lf 1269787) (lf 1269787)) (lf 16980091067) (lf 9298154428528259072156) (lf 3359011)) (node (lf 15100813465) (lf 7896134315035445444742) (lf 131407143297191) (lf 3277149))) (node (node (node (lf 7379454313395251101828) (lf 13087473688) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 102815948431523) (lf 51132995625029) (lf 2007219)) (node (node (lf 83418980732527781374738436) (lf 116560447045686) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 169328817618980) (lf 119311307448473) (lf 925793)) (node (node (lf 981886983952621714) (lf 117661971955796) (lf 981886983952621714) (lf 981886983952621714)) (lf 2089135) (lf 123709890961617) (lf 3391797)) (node (lf 6778298403) (lf 7969930299079227113608) (lf 7449976939) (lf 3178861))))) (node (node (node (node (node (lf 548869) (lf 3457393) (lf 548869) (lf 548869)) (lf 6778331173) (lf 647245) (lf 8255266859)) (node (node (lf 9887797112474236461060) (lf 117657945423896) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1417261) (lf 12544200349672429731860) (lf 1859763)) (node (node (lf 117108525703317) (lf 12214730806) (lf 117108525703317) (lf 117108525703317)) (lf 1499191) (lf 1794139) (lf 3227907)) (node (node (lf 85837127537679366701088780) (lf 138552693194836) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 17114259615) (lf 1013431976714698912) (lf 3359031))) (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (lf 1026915284316102788) (lf 7315497029) (lf 62129722466349)) (node (node (lf 1302663) (lf 116558702215196) (lf 1302663) (lf 1302663)) (lf 3154468903) (lf 9003002017000365523092) (lf 7986667575)) (node (node (lf 100615582834835) (lf 13423370312) (lf 100615582834835) (lf 100615582834835)) (lf 101717107875993) (lf 53332555767885) (lf 3326217)) (node (node (lf 10805829783) (lf 139653278580836) (lf 10805829783) (lf 10805829783)) (lf 1613893) (lf 59930162520133) (lf 3211591))) (node (node (node (lf 319495) (lf 12483354682) (lf 319495) (lf 319495)) (lf 6715398561535624495238) (lf 1712335) (lf 62129856929895)) (node (node (lf 14027071633) (lf 117659019165736) (lf 14027071633) (lf 14027071633)) (lf 62125695672361) (lf 9076798002144061472918) (lf 8389615709)) (node (node (lf 88520954929301) (lf 17046683715) (lf 88520954929301) (lf 88520954929301)) (lf 4094124077) (lf 139103322218709) (lf 3490073)) (node (lf 10805829785) (lf 125908377247941) (lf 8707908163813707907236) (lf 3473749))) (node (node (node (lf 79791760533807327459983364) (lf 1106032) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560118009301034123428) (lf 5839151123) (lf 974899)) (node (node (lf 46730922074131) (lf 123156845821996) (lf 46730922074131) (lf 46730922074131)) (lf 3691405347) (lf 53332287234073) (lf 8523735135)) (node (node (lf 10404368998033204142098) (lf 15033172047) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16980091053) (lf 140202833862875) (lf 3408169)) (node (lf 11476967587) (lf 12101460473106039095364) (lf 9076870068535266164902) (lf 3391845)))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 1335429) (lf 1335429)) (lf 6778298373) (lf 12175328519692063703106) (lf 15906726059)) (node (node (lf 112711552966797) (lf 10201464856) (lf 112711552966797) (lf 112711552966797)) (lf 90673421238059478307651620) (lf 121510599237843) (lf 16980549845)) (node (node (lf 954848893111279762) (lf 13087752250) (lf 954848893111279762) (lf 954848893111279762)) (lf 1396180759362289702) (lf 104576584825608357357961242) (lf 3318163)) (node (node (lf 121508719730837) (lf 126458199326806) (lf 121508719730837) (lf 121508719730837)) (lf 1548449) (lf 6913040483) (lf 3506487))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (lf 56628540153895) (lf 15906513101) (lf 110016824881924623630434348)) (node (node (lf 1187857) (lf 126454307012636) (lf 1187857) (lf 1187857)) (lf 1450159) (lf 52232775721031) (lf 16577781975)) (node (node (lf 118209782161559) (lf 14227767363) (lf 118209782161559) (lf 118209782161559)) (lf 67624059232299) (lf 51132995575837) (lf 3244303)) (node (node (lf 1302683) (lf 16912449648) (lf 1302683) (lf 1302683)) (lf 55530236715013) (lf 1603340847750594596) (lf 3408201))) (node (node (node (lf 1368199) (lf 1105999) (lf 1368199) (lf 1368199)) (lf 26940786647049) (lf 1712209) (lf 140203773485287)) (node (node (lf 1812111379) (lf 11275206696) (lf 1812111379) (lf 1812111379)) (lf 11879702701) (lf 5973401685) (lf 8389369917)) (node (node (lf 119309428007061) (lf 116561655005256) (lf 119309428007061) (lf 119309428007061)) (lf 4094009373) (lf 139103322218653) (lf 3277083)) (node (lf 10805813401) (lf 8412634141899923931268) (lf 1892455) (lf 3424599))) (node (node (node (lf 110511187370117) (lf 17046757502) (lf 110511187370117) (lf 110511187370117)) (lf 8560118009301034107016) (lf 14698602707) (lf 811091)) (node (node (lf 46731190542357) (lf 138550008840236) (lf 46731190542357) (lf 46731190542357)) (lf 12282388643) (lf 119311441764553) (lf 140204243271902)) (node (node (lf 120407194837147) (lf 15436734566) (lf 120407194837147) (lf 120407194837147)) (lf 1532087) (lf 140202833862815) (lf 3244331)) (node (lf 12013887651) (lf 114912455614661) (lf 128108608430249) (lf 3539301)))) (node (node (node (node (lf 1335443) (lf 3408249) (lf 1335443) (lf 1335443)) (lf 95119098552453) (lf 1925325) (lf 62129722712165)) (node (node (lf 253969) (lf 94568469331996) (lf 253969) (lf 253969)) (lf 6936768500368374268044) (lf 117112149942421) (lf 1040503)) (node (node (lf 1237015) (lf 116560715481146) (lf 1237015) (lf 1237015)) (lf 12282388647) (lf 14967070931) (lf 3449251)) (node (node (lf 8117414157133615939732) (lf 125359358771296) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 565315) (lf 6913024035) (lf 3440955))) (node (node (node (lf 11074117765) (lf 10469212167) (lf 11074117765) (lf 11074117765)) (lf 88859811084653856798556166) (lf 13758931085) (lf 139104127590605)) (node (node (lf 5435957257) (lf 94569274638376) (lf 5435957257) (lf 5435957257)) (lf 16040452267) (lf 103367511405016791359471638) (lf 8523849851)) (node (node (lf 7896026205551489900678) (lf 15033983072) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11585104750433446281242) (lf 105181121531399715324264476) (lf 3358995)) (node (lf 1826975) (lf 97926090784102505085681668) (lf 130307766132963) (lf 3195211))) (node (node (node (lf 22541129293829) (lf 14362001415) (lf 22541129293829) (lf 22541129293829)) (lf 1333091880732491784) (lf 123709085524113) (lf 1144045712696787118)) (node (node (lf 10403094675) (lf 102266124582956) (lf 10403094675) (lf 10403094675)) (lf 11879686289) (lf 5973401625) (lf 139104127525053)) (node (node (lf 7969822186296669536392) (lf 126457259802696) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11658900734477227884572) (lf 139103053652125) (lf 3490077)) (node (lf 15100813469) (lf 98530627489893313900199942) (lf 13208400242012120989734) (lf 3440987))) (node (node (node (lf 110512261177481) (lf 100065759117336) (lf 110512261177481) (lf 110512261177481)) (lf 58827831877675) (lf 1744981) (lf 2023669)) (node (node (lf 1946329093) (lf 109963377180726) (lf 1946329093) (lf 1946329093)) (lf 837769598262853778) (lf 119311441666201) (lf 1024113)) (node (node (lf 837756402579759250) (lf 16913129596) (lf 837756402579759250) (lf 837756402579759250)) (lf 1499311) (lf 9371950412022486253726) (lf 3457325)) (node (lf 2751766563) (lf 114912455598217) (lf 128108541313192) (lf 3457383)))) (node (node (node (node (lf 1089541) (lf 3506553) (lf 1089541) (lf 1089541)) (lf 774711505958748292) (lf 1925339) (lf 68727060930661)) (node (node (lf 9961593105864873607174) (lf 13087506460) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709976289488437388) (lf 9003002018649834406084) (lf 8523800679)) (node (node (lf 47832446984211) (lf 126456320278586) (lf 47832446984211) (lf 47832446984211)) (lf 16577388695) (lf 1810525) (lf 3547567)) (node (node (lf 2214846487) (lf 139653010145376) (lf 2214846487) (lf 2214846487)) (lf 1614019) (lf 15772475619) (lf 3547567))) (node (node (node (lf 13221798021) (lf 11543830572) (lf 13221798021) (lf 13221798021)) (lf 100617059377319) (lf 663631) (lf 1135037413930598604)) (node (node (lf 10805715081) (lf 109962437656616) (lf 10805715081) (lf 10805715081)) (lf 1450033) (lf 9076798002144061571270) (lf 8523833403)) (node (node (lf 48929945346057) (lf 917571) (lf 48929945346057) (lf 48929945346057)) (lf 12685107371) (lf 139103053766869) (lf 3277079)) (node (lf 10625756950164884619280) (lf 125907840344261) (lf 130307766132901) (lf 3342667))) (node (node (node (lf 40134925950981) (lf 15301640199) (lf 40134925950981) (lf 40134925950981)) (lf 101716705222823) (lf 1728595) (lf 7584194609)) (node (node (lf 12013756563) (lf 11543371820) (lf 12013756563) (lf 12013756563)) (lf 483379) (lf 5973385289) (lf 139104060407996)) (node (node (lf 32437673631771) (lf 14227767375) (lf 32437673631771) (lf 32437673631771)) (lf 103916399599773) (lf 9298167940976408625308) (lf 3211559)) (node (lf 15100813457) (lf 8486430125394151096454) (lf 9076870068535266394310) (lf 3318163))) (node (node (node (lf 1155085) (lf 109961363914776) (lf 1155085) (lf 1155085)) (lf 129204227498147) (lf 46734814781461) (lf 2023651)) (node (node (lf 86321931657363) (lf 117659958689846) (lf 86321931657363) (lf 86321931657363)) (lf 169328817618964) (lf 123709622395033) (lf 3162371)) (node (node (lf 1286173) (lf 123159530176596) (lf 1286173) (lf 1286173)) (lf 2089119) (lf 123709890896033) (lf 3424565)) (node (lf 3020234789) (lf 8560226109437932765320) (lf 7315742763) (lf 3195245))))))
set_option maxRecDepth 524288 in
private def p2425680 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9401180270042014c00f8a5b116e29a4180877d0efe1e043c187150e2e1c6438e88170ea61fac3e488cb02fe14ac4648a3709fe054c53588c5119e16d437b861514be2342535c4770226036452e88ce8a5728d429588c511a21a3c535452b86a614ac0c54a6b8b6a1be430a8a6511a129a602b88cf0dee2344533c68d0c7229961b386da94c707740a94a418d221a142ce8a4109492986230848894bb1ad437984cf11a6231c2b58a4f8d56130a4e8c0530042009c011802500aa016402b80b50452025c04c8a310612102452d89d110fe21d41698a4f11160c043c087830e321c743f587c914ba2214447861f8b6a185430f889114bf0d9c34786da94bb223c2da85b10c2a187c337889109160d9c523c51f0dbd28e62f785b10b1e22324e8c0530042009c0118025015e015402c8057022e08a404b809914620c2c00f80b50612102452d8a3906021df43c087830e2a1c6438e88170fd61f244e8832912b21ad426586fd02b207744a949d1865227424e9c68f13a527464e885ef0b62163c4d486b509961bf40ac81dd1331274613682d305a220fc47089d1015a238c522c1c709fa056251cc0530042008c012805500b2015c1148097013228c405a83090812296c18087830e3a1f24523801f00a602bc02c81170ffa008c0138a39065217c4135826d043220fc4708a4494b70d3c17d828d14b31dfc40d877494af1ef435a4a558f7a1232521ca530601276616988ec8813026402b840913b2025c02a8a310612009401183010132015c5218025004e294e3c087190fd616c2521c0050002163c2c8823704f224c43af49d188ee16940bf89d1044a005c089815102ae07742658a4294671c5c3a9818a93a3238441f826b04ca17bc16888eb015a163c0e385b102b21f9c26589d093b3102413880970132015402b8a31061208a40598059004a008c010801f146622f441d88bf116e232c4398a53118a1a4427e83c106021dfc38b875313b2062c28f849f0d0a1a24236801d042a07c24ecc8c3117a0d141a989d911a1294e180877f0e2e1d4c529851f0a622344371c68d0c720d9c3714a5383160d141a988d114a31a3431c86da94670154204822900b2014c519887f10ea222c1698a4f843217c41344a33881208a408b805900a6007c51987fd948e1ff4526ca4d0432084c47188db107e00741948a4989fa2922526c8e910c224ec4c083290422292e27e801d149304040ab4a338812025c04c805500ae28c4184822900b20094011805306021e0c38e87c91466291e4aa88dd06520b4c10c82649467045c0578023004e014c5198a390be2086441f88e1065209b4522c2d1015a071c0ac84cb09fe290e246852911cd28e6194840b146b14a426d848c9467014c3fec7fd0be20ca41354931904a1db23fec8e906520b4c13247d989121ef64eb881688130d3c204440d813200143b6840d146914ce498801c8813025c04c805500ae28c41848001000628e40928409016a02cc04d80250046009c0108007000a0bec519877f0f021e0c3da87b70f7a1c5c38c871d0e021c1438787530eea1fac3e487d90ffa1d7c3b9818b052208dc20685ff0a6618b62c785b08a6728fc31686250dfa14ca365c85512c202b2316c6cb0c592906080801c947f11842678488947b1dd43f4c81b0fd1243e487884700391dc64648a370ee1102e4cb840b0ee313fc0ac440b83ba265a204c0b50166026404b80250046008400280030812102c51e834d02d609ec3a788010ee128f617d877f0e2e1d4c3ba818b08520a4251dc4ff03ba056251cc0970132015402b8a31061202d4059809b004a008c01080070e761c143db8a32946f0774464440d881a058c13d4a358f6e1d2c04d8097000e000c0b58277081d28ce1a782fb0efe1c5c3a9877503160a44214850b0bfe103a518c0050006000409182350e7e20043b047438f0e20bc3a14a2f813e103c39688250f6d28b634284910b91276636d86dd0c6a2762515c5550db928a62a384a2944f11a426247f590361fd23c8c71f0f21206640d8818944b16642f685e0944727a440a4a21835a036c09a4a1f85e2007250ec46909851e2e40d878a8f9f206c3e74a1b889e198250cc22f0ba5285e2a6853d0841285626b895094270bfc508c71f0f09283e23484be941b1df43a2c8290e89282e4fa87829413040423684a2940f133c4a84a0583b602b2405c80b0ce9280e35285d30ce20c4a39ac08b053d1c4e04f87130e6928060ff82fc93ff083417e49fd83d609224fdc1cb03be02b24fcc7850d6a1c7c41049f7840e0bf24fac71d0f9127ce16f82fe93e30a7c14e81e70509209e414882693df279c40a49ed88e61a2a4f5c7e513d320bc3f849e7905e1e1a0c4c18b0312020c0b0815f13cb002404f8703104a1cb24f1c0090e0f1c2438349e18f02277e40487ea93bb11bc26449db85ba0bfa4ecc53f0aa210824ebc8290f852756004840f0e0e204c3dc49d38a8e1b624e8c715139f205c35a49cd8e2e1dfa388c0090e261c424e5c829102d272640b89c790521df24e2c1d5038a02b220ec41d0039270e11785d30ce20c3a4e0c5430aae10824dfc4b50ce60c424dec9bd09a613944a849bd931613544a949bb89a613a444349b992fa134c4bf49b7899626dc4c5897f09aa127c1e08952936f132c26984e512a225f44dac3c1093d) (q (ReplayFast.packedGroup 6 0x24600f8053004e008c01280af00b2045c091834506920d3c04881a9147608e64b486fd12e506a61b88a76830b071c1b880ac8123245446b82d3012202b40e38394812328ec48d837711e6102c3c1871d0f9228d448b809104722a2a091c01f00a600840138023004a02bc02c80b3016a045c0b2805700aa026404b8005000600040c287530eaa1c5c38c877f0f8a1ddc2058303024628c416d867305be1cec382876d083209ec185815902ae0e040d4801911b62a1c089847701210e061b788fa8617132c27e84890702238a0d4c1a90616132c2448381812224b20d4c1a911aa06941c041a9871e06a2185c3590615106648a88f306ee28ec056891b038e28d40ac84fd122d0c2e51b815902ae06a40d280d7015a00741668211083106a61a181a9061505ae0c2816b060914361b186dc87030e0405642fb830a0bec0b5c9cd0ea5059602b8055155221cc0b5889500b222fc08b8053039e2adc462850d0f921c743c18164956f13f4083815284f70a3414885ff04f52ad634284a295532aa402a816b10e205943c1871d0f9214344428ab5156e2ab255cc4530b152ade2a4868f155d2ad644486f911222ace3478ab18aaa2abe1b486dc955b2244555c6f7111d2aa60b5811700b202bc02981650f061c743e4850d0e7a0ca4553caa5153a1c2427e896110aa25fc37a8aa313112a9651d874b91561bf4458473d9142253c19481cf020e0542384c1cf02b105960b58055012e009401180030002102c180812305be1cf40b287090e9914360b58055012e008c0138003000228fc092873b0e0a1d2c0b3850d0a16122a551c37d06fe02b2550c26d03ca09ba54fca0b09112a7627f81d102b12a6e5058302946f0bd4179801c86170ad4056416b8616015c00f80530046009408b8059117e015443988cf146e05ac45b86fd0dee2324468854715331a3c54bc3670db92a562cc85c294bb27242054a3782fe231437e88c9146e1dc427f8153064a044c45c80d90d3a102c3be8715102e2972549c6150a3e1b62548c43508661b62547c24304d52a3626584ff09ee25fc530898a950b1a3436c496d8e3220723f8c3db0d5e1312204c7c510361d4a185c30b00b201540128023004e102443f896d0bde17c4447888d11161a642c7862d0fca1fac39087190fe21e042e9840b0c9221dc541c37b112525b602a840912da0c8c43b869d0616008c0128a8e94d31bcc449496d80aa102453482d300a6009c0118025015e0c2c441883504da09bc10c888b14f202b44b6837910ed29e6536824110ee2a0c4464a6f88be11c424484cf110d1f1e3e387c90e321c743f587830c5a102c446824310ed29a602a840902d621d2416c8091059296e34883c10b9108e610882cd047209a2525c23b05de0c82522ca110601106611c82648813296c185811700b202bc0128023004e014c00f832905a61024493894d109610644a7896d11ee0ddc05681c702a2040400e8211047609924b6c69d151d1066425894d0652106447b87fd86ee2a3220cc69d05ba0c04206877d12a61c540ee881702b2104626586b488170b7418044098652296c185817f022e02cc02c80af004a008c013802100a6007c51d892d0bde17c42048a81012317bc2f88a4b065228ec16987fd04ba024411d840b14d102464b689fd14f20d9c54284fd02b2071c05684110832024431f829a92db25b452247fd865228ec16982870ffa0994108840b150a29a61bc86ca94970ca451d80a906ee29a411c8a4b08162a12525c93b14962602534c32906ee02a451d82d3050e1ff41328a850422102e27e8a4914de0072204c329147629a4540840b081225a4546c37901592a0642e896f8dfa219a204c40915020d241b789150159102e51d840b151a28d454087c1015a1c844b788fb0f0e1a6453e4a69865228ec1bb840b14d22a364808a83133129a6204834906e2293637e89208817102c4d08699081924b619482d3050e09bc1368211009e24b45268a8b151a29a436584f712fa1a6c547837911f92a3e16e83010ef61c843c3830e951b29b41208a84951713f45248a89803a2a1e1cf83a108012a1647e898315070b7453dc58f148524b6169832904da013c1378219147611dc53d8a69099613dc49680ad1502262c23084890f921c743c1830506920dcc48d4a81881228d41a487c106f20dcc39088f30f0e29fe34e8a7d85ba0c3a496c411125a111c22483d107fd29ee19482b904d929e614b8299087a024253bc373015929d63f588090f8d29ce1578a71835202b2537c39f0742104c496845d07f928ce3118a3294d305640e38a69015929b6168823f04d929ae38c8780948b02b4522898094d3111c22484028813102451a4a5f90121dda52dc05914b605ac46e4a5b822e014c0b58a5a9397272c3f34a5b865228ec4738a3d8dfa23b24e8c2d101591d3e41487e6881b136c52b8a3482d70c2c05a80b300aa026c04b802500460084003800300020d3c182877b0efe1c8438b87870ea61dd40c58291051a142c21485ff081e10343dd87050e161cec3a78123024a05ac35389d0844b09bc13681e504490d561aa834d124528ce1488a3d0b692746172830e88131f142948a32861710244e8830a8e8311ac251470f8e1e1d02295c403080210ac1e8430b80ae01544398059117e025c04c8a3106120c2c08b80b50166) (ReplayFast.packedGroup 6 0xe3c36e47058de622d2380c5650c3f11bc25f460788d6127a2ffc59b0b85106608484a4870301bc1e1840086770cec1c088b086770cec45a84118de622c219dc6b509960cec45484d309ae133c4558871114e104420c85470b6722cc214c6f7116110660ee858488231ad419d88a909a622ac2b784cf114e135445084d710e2132c452883911621bdc45981dd0a8e162c22b837d0159102638c87eb04f50cee3a586ab0996229441c856b11621bdc45986ef057a0dfc05681df0b12161422b854706750e0637988b50d3a0dec44c433b914e137c450428d8e021ed4207427b8b1e16ba0c3c311061e047c119823113c906161f085ef07b905b60d7817682cb182c15e865682470f6c3f886850bc902de23084b481370fa405b83e6813303d427082ff012f19cc24440918d7e0cd202cc6690cda16c402bc9e105f9015615d82b104d9008e415881b0f8900861698380800f1a84188400583ba0e52001c4ff04f5000602b80911076230c057800111a2000c1a581848007008c048805700022344029811700b222fc012816500aa21cc00183251172102c3bd87210f260b74057883b1186061435c833680071be43b840018122015c02a887300b222fc41d88c302ca045c05980af0132025c0128023004e00840298005000600040b68123112a073c1b481a9064a2adc45d88b9118a0b7c34e840b0ef61dfc3c087830e421c5c38c871d0f0e1e4c3ba87eb0f9228fc092873f0e161d840038347116e0c3c11b862d14a2232a003c0550002000c04b80270046015c0488053022e016445f8873039e2adc4628a3f024a1cec38287b70eda02bc41d88c3035222ec0b280b5013602640128021000e00140c388b705220a342ff8429066d061e1438333066e181c13c41239076230c0918185835222ea0b6c83b118605b444a8a9d11922a8c37a88d282db20ec46181230ee222ec0c388c509fa06120b5c3c10b85024602a8091155a0154048802100460094059816502d60d741b48879024621c20b5c0550122007c0298027004600940578059022e220c41a887f02d606a443c82df02da17bc2f8888d14f6222a0b6c835110605b443881a910f20d1c43a82df0676221418087810e321fac2d9433b88ee05b4438888310fa0b7c1a388750eee0c8c18088770efa1e043c1869d0e2a1c6438e88170fd61f2451f8887125a1024208416d910620d41a4816c82d701540488027004600940578059110620d443f816b0be2222c51c87eb0e321e0418182df02db06a443c416b8122015400f8021004600940598165004e02d40b58871106a21f40b682db0cfa28dc20c830310f221dc3bd877d0efe1e043c187210e2a1c5c38c871d0f26205c3ba87eb0f920cec30f888482db024402a80210046009405780b302ca009c05a816b10e2220c41a81a910f20b7c181877b0efa1dfc3c087830e421c5438b87190e3a1e4c40b87750fd61f240b6832310ee0cec442868f0c3f155451885b38d1e220c43e8409111e187c445433b80aa024400f80530042009c011802500b202d434e888310fa21fc0b280970006000423b8a3f024a221c39d87050f6e24b419d84090f8e21d2204c21908110cee02a8027004628fc443847700b221fc04d802500a6007c003888b0e7a132c279848d0912222429085270cd619bc207833b0bfe16ca496c68d0823104439e416d80aa02440128023003e014c0108027015e016405980b5022e20d4441816502d621c40d4887905be0c0c3bf87170eea21fc496894d110a15540b68a3190ea0a4430a86e082db220c41a887d05a609bc550826d04320074445846d020629e4070816d015925360298021004e008c01280af00aa02d408b809100b221fc00f892d106a220c0d488790eee21d40108023004a02d416f83030efe1c5c3ba87c78522185436d4777906a21f4169826f154209b410c801d111629e43e38a3f14de221c3bb86b30d5e0922496c6770cf61a3c346888511161ddc16988751466223a3bbc883106a2a841368a790f8e02b451f888706f206dc12483db09911d5e3db840e8e7b21f4445852b0c5a0f6c44647098e3a1d5a0c3ca350a52061a048c165022e02cc02c80af004a008c013802100a602444a6884b06521c24450873d039e05640d48911125a0d141a3877711b924b626582df06061dec3c187210e3a1e4c3e484890cd60cda384c84b129a048c0d489108123024408b80250046009c02987090652073c55b815910aa13dc42c8a3f0f921c743c1840b108624b41b78846925b0b7c1818345068e20fc3bbc2d307291c261948053015e045c38484ff02fe2a9c518811700a6009c0118025015e1c2449681cf068a0e5416982d10eee1f2438e878308162a041bc80ad122a0d1c4704a8191e60d1c46a4a778dfa2762496c32909fe24b4518ca310dea06a41ba897a946325a40d44a1f8df2270637b899a925b13fc0bf8aa70eee1f2438e878306060b7c48a891b15461bd4492477789ee13f45468a3f0dea259455189948e130ca43844755845207c2384c053022e1c22214c66b0d86122c214840e88330bbc50f44098c7217142cd89c10dc10e061088264861709f41a142fb820e15543478469094509ee0e8815281230244029811706522a92048c3290121061e2048186830b06140ac409180a6045c0488a3b1501048e16f834905f5))) (q (q (ReplayFast.packedGroup 6 0x2c92381c70300112d16035826494e720744ef85b48f331e7c3cc4793905e1e4a062c0c514e52d0e33885ae968316bc3388300901720bc405474d822e08a4189470784fe07c20b3c16700121c1c3a6443b80e62bfc0ad843b006a0252535c4cf09c6221a312c6250f871ad43c2c821102e1e7c41487850f8629ac17f4b3f887210ec14e4b2180260134005804b02260542011cb2100452bf648a8afc96431bdc1bd8b0a95cb137c4ac4a1f80f2056a50bc2071345156e37b88ec80471bdc01188ed143e156c37b86f1142e2b944834b0d83da1a2a572c69d05ba2cfc57289591162137c07c8ace95cb0d4c1a5889a942f25cc4838959142e0b5c4338aa31361285e433836503ae0e5426f8b3f142e0ca4490888f069603d45904a1785ba1a7426f8b3f06ca24844a089b1119e0d2c50b8aa3161a1f2404581f315ca268a59fc37513612cf623f848496732ce404f4b3b89be136c4a94b398e56208c3ac4b37814a028c1c44b358896111c2c44b11809a012c51d44c7908e2c4448c44c189821a042634b3384520c3a400c6af07b6131a398c8010e612b0e34b8ac29663136c2718888965f081c4744b2d85ba1f32595c4db099e262a594c69b0d3a23fa593c79f05ba2c963c282fe87a30e7c1e8455b8dee241c37b80230ab623b2591c17f0ab92c462798b1096430b7434e8ace963f0ca41ca47c985ba1a7410387868ab71bc437b86f91362266c58f86c508ee1be437886f70f9226444d8899b1642219c4b9851f1646223c2ad87bd01f222c4551807501160b5c0654b2381ea1ef23e4c6f710ce25cc37c899b0de226c416e851f09e62c440ee81d7111e22c407a87c906a60bfa590c86712e611dc26584cf09c62644447855b16212c7e4338973161d295e52b8484963b0c0458dc76904a111fe337847f0b612c6609484c28b8f08642cc85c6962f1184243455b839e07742ad4b158076044a011c02316271bdc585c6f113612a960d980ac93a31a5c5524191872a06cc4e840238046287c0c8837b16122c2c37b88ce96170b7434e835103fe1bdc447897310ce0774586895909fe2c3c5854b118ad61624587c45715452c3626f8786961716242b58991099e1e1a584c6f7120d2c0e10681ff11952aae16e8a0083230dec0c8476d85b227421c3c385070e02b22bfc4570b110b4609781588323287c0118191155615f42bf82870d8a0b441948b0306522c2405180730ed92c262238aa28e731bdc4c842d18afa15fc19482d105b201cc1ca815b06ea063c1b642d1865210b42bf84470e72116c16880791476013409680ac8323008c5558a1f050e064416c8b0516022a8a583c22710292c1637b886696070134025815883231b140ee8329072a0dd41b6819115fe1ce4580c6f712e52bfe03980ca8e730ca41ca837506fa0dfc1b680ad031e1ce23bec6770ddd1ce6026804b02a117362e686790b8d157e23084b68ab7157c20a855a80e301c439c46258cce199457b402381ea138c28f80230efa1e0c41487e3102e18923e4c77d1052205c27180f50f061f8c312c7c9090e199435a402386a2147c17f89f30cda19cc16e80230c4a24841b7890695fb211c0564715875a137c38a4afb84fa07c257cc08b039a066a37fc8230dfe00223b6c15902b6035409c4513874619ec36e86db0a261db257bc2ff1416121a579c4a7094211a428247bf81da2bca207c7bf081d2bd610382568ecf163c3db87670b5d2bce0a28a0d05fd2bc616e831295df1a0424f4aed8aaa128a575c34905fd2ba629f851c95cf152427c84a094e30c8415c8a7095cb18cc14f44a981ea0512250c4a10cf612a23f5c66d0ce21b443f585ae95c701e42004ae18cd6121a56fc2dd0ee12b7608d811913c92b6e103840a93e70d2c4f94ad9860229ae33984868ed329ac3b440238da2008c2434aa7823a1a9c188482d87aa1752167c2d7059e02b23f5c82d0fd51d262738aa68e3f1c7c3a4472d8e5a027a56bca0d02892b562c785d095a727841814ad1841a1e1e3c386b4959f27e417f4acd836205f24b6c96d0ed11c6638c8768959727bc35a4ac98cde16ba3dec69b08c21ad43de8486958f10dc2e547e781de2a9a38ac7e70e2a205c35a86630cca16c453a8488958b04c41904ac38d3a242a3dcc7b9081d1f9e3e187e715751d163a287c28ecf1d3c3b34ac1825e131255fc3ad0b6928e606d8a38957b163c31185ae957716c43378488955313645544a61875a2982554c3ad09192a9e0dd806302892a9634c89ac953b03d42444a8d8d322a2e26f86b495030da40e786df087a066a53dc4ff157129e61e385ca8f77080412b470b881e1c2c3dd4a6f845a0c3a51cc1ad02f91d1e3f187468eff0f142e447178efe1e0438b871910561fac36886690b5d28de1a38a3585be2802519c73d043609ac2e285c9086a00cc1e64a0583922812518c12f064125364cf86fd136124b62cc86af07b617ac2f247cd8d4a08bc18747c78d3a139435a47c58bda099a3dbc22f04a11ed611782528f0f272417e474b8a7e1d2a3bbc0f50609089e41787cc8443088400782268ee30d4417e476d8872183c2104739843609aa07ec00901fa1bfc41187388ec30f1c24f474b88d6129a39fc599078217ac2e4473d8d22086c1e585c88e7704b426147218d1a166432786310bc2184c2e2823d04820dd410c82828e3b) (ReplayFast.packedGroup 6 0x188c3b342e785ce0ba43814bc58d220f042e48bc38cf21a142524bc18576091a5dfc7b30f1d2ef609884710fe12c5e2688b168c0318044054bbb8b0e0fe42c24bb992a60f6c4c5473585ae1cd25dbc59116e12ed63d283b885570aac1528250976716442d64a6f85ca29ba5d8c2e502360c425d7c66f0ba92eb63dc859313c52e8e2b58ba28ef31d3c4eb83b504122aea165c77905952eae432893f145d2ea6275894e974f068419e4ba58b3217ac2e24ba389e616125d0c46f0d152e7e32385d08f77016c3dd4b2b861e2cac1884b9d8b3a172a310c66b0d821b0c385840e8c2f188430b85ab081e1c4423280e709112d064bb801b00220064406481b92c2206a597c6df0dba1854346891d01ea2e445978b4097372e5c4d14b998c7a2e525cbc637172b25cc00d80110032007205bc69b016d2e4e16f8b5a9723185431c891d040e2d02284c509090e14d63858534971f09440128254971b165c2ea4b8b8c72268a3eec3a3074a1a2a385c487084a122229ac70b0fba14d25c4c7030ebd2dae1cd839709112ce635785eb16d514262318509090d06f659c81bc970f0e6c1ce880a970b0bac0fc859308fe202a461c8c30022006c00c87d696ef0d9c5bb4b8381ae04425c0c4630a42121a5bfc3bf0bd6170a5bec5af04a2163411485e096f718c4370481b8022206a5bcc5b10fde1fb450889f5060219cc54e4b77872a0de41674b5180222d42597c1ff165d010e0228043028504ce09984c496eb282c26e4b738e6e1e023d7c74f0f5d2dc610185ae96df182c32a480791f6006c0088019100d04ce0998575097d137626e80ef0a52121a5b6c5df0bca0aec32b4b6b87b6166449685df0576195c123860b03ca171214dc0bd05352d4e0088b5296d306bc0db851c96cf24dc1804b658c2a1b7a5b1c06304ad2d8602d825281a7119408c80d296bf0b14040829096ab00445aa4b5d88ca121a5adc0f505fd2d663118abe96af1304261805108de11c400d83a28c0b1814004c0090ee609e25aac01900361f4a5a9c01b0032243a5a8c01b00321fda40dc01b10352cae1168b2a968f09cc4f24b2b84562a1a56ec78f0f6612da55ac22b03ea094a50ac203157927f62e485c5086a0f32350c6a1061d06b6354864f0bbd036e0d680db027126d6327859f0c25252633c8ab4928b202426b87fe9283224c274899e927b26ec4c584d7111124ee16e882305fe24de4e387889267224c275895c925724ac50a887e925713542758886924f23d444484eb12a523d627484e510fd236e26084c30d5e0f7a45ec691113f166c345487d85ea0bcc20d48558d2226d2428c2e105c6278a427c69713a209143ef484980d6032a41dc2d7035120e62c8880a905f1a442e548298cfa1a242534825912a081c456482385ba0c422f1c5e30cfe179a40dc0190a65131e48a84c68e4317b439048118d4e2d1a00ec8670039203e42e8810901b21ac4074809906a2032403c843101114ce42a85328fff216440347fb90c61ffa3fbc8390ff51f8e43087f68fbf21bc3f147d790761f7a3e9c83f0fad112642587d2830b11240c2442190a210823cec84f0f390e8602883a09027013c4fe43e188920f821eec44907b90f7e22483de87b311041ec43d788820f5a1ecc39907b10f5e1cc83d688432124210401b80361082008c0110841006600c8420803b250400e4811926e0072407c9450039203643e801c901323d400e4807926600723ffc93d00391fee44f801c8fef24ec00e47e3929200723efc8bd00391f5e46d801c8fa7249c00e479d9256007220dc41b00390e861d0801c87470e8c00e4413882600721cfc39f00390e961d2801c8ea31e743a847278f3a1c9a04fc7df013d00263ef80088f53204c3d44757904a1d5a381c8250e051e8e41287fe8f3f20943d14729904a1ca238dc8230e351dae3cf876a8e5f206c397472b90521caa3cac8290f2900b63f1802c8f671f8c3e947b18fc61eca3aec809100d1cde40487f68e6720243d841e3905e078a069c82f01a519d640886748e5f203c33a472b901a19d2304c7fb0c11143e3eb850e83c71d740f140d38e6e034a04fc733013d1c6e395809e8e1b1cbc04f402d8e3600b2004c70d0011061e351818683130d340c44191809a0642543c04515b928ce0088a328e431aa439047e781ea1c5226cc4d90fcd1ef626787bc82cb11340b24a41874a2902295ca870a5526de59589b6968f13445a344a989c612a2091c6af02452a062ab8a808b8f17b42e34ae988d62ba21c0c4fd070106161d08184800f0b940034a6d864629b211ac047046908de02382368c9b111432643b9872e0ee22b1c4430ac50eee1cb83ba876f0e5c1db4069808601a2033c04300cd0196021806487b301241ec43d780920f5a092c04502491cfe348873e8e971a3c3a543cd873e0f3203ec04b00f901ee025807a88b7111c22d445d888e117222cc44708b104e60268138826b013409a4137809a04da4fec2b313f919562268654848f013c1234249809e09224dccb2b137115d6225857488eb0e8c23a43cf873e0f3a32bc44d0cad196622686588aef112c2bb4573889615ca1f0c3a107c10f761d083dc87bf0e841ef4a21809a28825a7c45701592d362c785d2969715ac2c24b498d5e0f6c2ef4b4788c2047425a4ae387b62b8a398c731013d2c96410879f01f2)) (q (ReplayFast.packedGroup 6 0x27ac2e846098c8e09dc3044c5d872a0df46144c5b80660992569c623041a2b4c13d4c598dde06dc2b94c57809a013c190403184ce00c41364c55975e12da627c34b068e23ba625cc4b04da01dc3fe4c4d843609ba625c04b009e09b2226c44d08961bba0a2c10709fa128202ec0f100ba0512514c4ed1451091617782450641312603e8158988f055401781588bb7176c1ef4c4585de0e8254fc4e1153d088e00680170445310e13380c104d530f607c80ed11092b161788ac4984f166410d8213074217925a8c8a516a1305637e8c0d8de6267a2f3c6af0bde0f6c2f34bdf856a0ae40f84ba18d562e82563c43d158d2f661a6833693bb106c3ff83a1009a1aac4ee4a9780362a5a5d6c47301ae14725a9c01900220432587c1ff11712b4616e869d0f0d2a5e00c801108420bdc3ee4a4d889a112c22388a50dde161c355851f0a8e2594513c961121b03e43de4847891219bc2d646178b56185c2318488908b199c3388c470d69060e0c18c268fcf1a7416e834f15a11c062c88bac8d3f0b643fe44c7825e1acc2788a268307293448a884703060b6462541839872060c5268c430d6a1a7c26381dd10f2138c4e98916898f312449289d3122e137c26784c712211a7e62186b5122a211c49086f3124a0df44fd869f0a8e1b5c48b839509c60ca443c469f908e24544fd84cb169e2d2c48884d51231060e61c882114221a7c43c80ed0306138c48b868f0a8e313454b8c1506091a7e40b874f10422844526800511ae0d3c10682fd060a19c407c85af122e18544e9400586520d9c16980048307205c4eb88211422293448a884701da2f7c10681fd041e235c1b38bd9122e1c040c182ff05ba23cc1918b7706ee27ea0c1c36717b2245c076881713ae060c34f89188e032454422890d1226147c2a5853b090e12345a9846508c60ec4606469f86ce2f6448b88170e9e275c40a89e9122a21144868913152e1b7c33b863d0c6a24845a987e70aca24442798b0f0e0224941e983db0d3e247a5efc8170e9e275c4108a11060a0c041a28c4d0ce219cc48b85af090e2e4630a8a46949b22ec1038bdf10f203b461289231886293435a8821102e28444eb874f060a0c041a2834f189a19cc46b89171722291c2434a4d9176081c5ef8879149a246c612892302fe132c27584e309ae244448b89190d1e151c6268469187a128c24f858f0786247c08680d50fe1310e34e869718892f7e45d8c431222313c48b8c49124a0dec4798c25124631343e484cb09aa139448c891b03ba2f7a629c25118a325b435a4c4f840e03e438a4c439886309a626c345069e2f6446b43b78dfe1e841db4c47939616ba621c4ff03ba24544238c47068a0d3c1a988d712462f6448b80f91886162c22b8c4b92422a8c379892498872f6448b81dd0a3e1ef46214c498de62482623c921184a248c27f81dd040e245442386f3124a311c3c089df189216bc33886630f0e131c26789170a8e0df45a74c498c2a188c4e988d7122e0d9c07c86df0a3e1ef42634c4793ee0dec4794c4591e60dec4924c4392421bcc2638924951f0c9c5474c41864e04ac0ac4c3f82b6069c0ab4c3d8d1e151c61dc4a3093e038c1d38a53060930e661289228ba70a9415185d2986f03a417f4c3585fa19c42d84c3383fa278a618c0f9185f0eb451f4c2d8b321a342e14c2b840e16d2614c1d3038602b2597c599125a2f045a44b178d1a1b720c1c4610d36138c1a28915108e2c5c26e851f0306246c35a8821102e284438f874f165e050445d811d05a623cc191837713f60e52587c915108e30a4587858698532454423837d13f52c7e0e78b1e984f293448d4bd98d1e2f6208ac511022a1bba5e4c3db179105ae348816a984b1bdc4904c23840627964f2827a9843288c2eb49e58e9e273a116c22d0456279209ac1b50269307e1d3849e983b07cc2e44c1b93ce27a418985d5022e0f4c26247d18d4a1f543e887910e6e0c4c33885d4983315ac25f84c108e206cc09a4c17820e128260ac20d11ad1ebe3d783e698271a042524ad795ae0c12608cb4305f92a7e1d68a9e981f081c1284c0d8bf62752605c02f007609aa604c217011a0a7c56ac2970c1e0a1234fc69f0c922b525bcc3a70b591f9e27583ad0fce07f454e866f08c62de2603c59d0b92171431b83cc97bf11a434785470b0a127c2518565007a1b645488bdf079d301626284bf036a035409a4bf397e6170a601c15b01aa04e2600c46109652ffe08b815897fb11a424f4bfb822e13025fcc59f0d152fde29f84a288330f0c20c4bf5840e09ea5f9c03f07992fc638887a493ef0b744fb4bef8a7e1b7208ac37d0ca9043e087800d02292fb60e9874385b20e520a1c3130e86050a5f5c2c716c52fa649b831297cf0af432a4be581ea24ea5f1c76916c52a7e07a8a9e97b31b6c36e8635122a14fc5ec4be1842a087420e4bdf922a18c431b8b5297bb16642f24bdb8d12128a5ecc55116a52f5e27e84a497ab199423084650baa2f4e38187a707ad2efe107830090232a9c5df88108133271c4eb809896f3185c2d64a9f840e2de4338866f153e0c025bcc20716f12f460d38134979f08bc3e685d70e6e1e325e6c4a3179700f41e74b4f8b0a162c2b78b4e976f14e42b3858495d703b4575461d8c3a2eda5e4c6b3025e289a5e3c2ef05e20e7a3b3c203058e) (ReplayFast.packedGroup 6 0x338645a8c79069e18d44784cdf92fe153c4534cd9933e153c45a4cd18a86206a65fc5990432172265ec0df0a3932ee0f28246996f0dac5284c99933a29944734a1381c6284a09ac135097d2cfe1b38b3e990711a45264239847232f2634c239196d0c2e11c830a954b08e45524c4b8472312a3b6c2390ed9319e11c8c9898bb08e462e47e184721f8234fc2390d3d2d4e11c8b52952f08e454b4c0984723022614c23918512dde11c8b76802308e4008401984720062167c239059d2d5e11c8b56907708e441d401b8472006a3fec2390ff9031611c80c4870f08e41c3419184720642519c2391465144e11c8512940b08e450249fb847227ea551c239154506a611c81a8815b08e405649c58472271259fc6630cce1b6c5288615134e081c20445158326066c28a817c89c3023c14b8b3f0076066a1e4c3c90941111e270844716b51f1661387c480e317b403844479416111a60ec36319452f2e24f803d09452cd624f84a315222f2a038c599184e01c4634497b8cce03d44bd866509c22d72580c34516c92296009800b02191d2645287489487198c333849f0946038c1d38a42949b13bc42a4a0d83fe0d1c163896892f7282c18049738cc625ca4bbc3c5185925ce3118b7092d3199c641825692cb128c01e8bc692c32d544d749158782128247dc98d0c722392452ca0d0601220e2aa853f0aa22d4238ec5a10d0a0f6c27787f1141e04cc026851118cd113640b89d710422844332866701ea2a7418083a71839111e1d68a9c847332fc4b989690472258422684471106112e27186b4888f2c044bb8973088e112c379897b19760774526423984722c044bb868f088e112c2a3871d0b0d1136668897b06f623ec40a89e706ea2454172844d0d5625945538883114a08e2513c34f13b5229658089770896111c65d88a5166a336427d851f144d337638887aa92d31bf44b44cdb81ca03c43884cd9888e112c0ee858697cb04745f24cd787aa12ca66aca11146d334e1038b6299a31bcc4b9487d90fa0c120f1c59303c507ae0f582468f7f06ec3df4ccf824e0c82666c1ff0609332e2a783630dbd3326117830c998f07fc56f46a185ca1a82662c3050a3e0d1436f42a38546094a65fc6970d3a25ec65f88fa94e7137c1d68a730d6930663558c18966b077459a4cc3840e094a660c9f915d532fe356844c8813015c2d742e988121e0208cc2e902320c4a65ec5570a86006a65dc1d70a9e161a65ccabd041a015a65bc35b17da06a265ac98101ea222a18ac20713410c3618a866706190c2e1858cb386ea2c4a658c6f7136132be5068140995b073c0cd4c9d875a256a64dc74f17e92e5e3388663061d0ac615886568617327413e8015001e0c2c1af8b97195a326c6574b9786be26bc5cb8caf90760a72656c6f306ea26ca655c6f3135d2bee11e8afa9953272c3164a17942e233a653c99d194b1bf44d74ca38d1e28aa650c3f30bc20f8253cc2150c7629e264cc6331931327e16e8aa6993b005404581a8993718f431a801a993318ec00d4c978db610e436e487d81ee2142185c35f02ea21f41854b63908a0c0230bc0f5177e185c1804b5d81ea121a3bcc0f30ef1039e0738b5c92db25b45b14c958a9e1b72414c3cb1051324e1d684df108d29165228820992305d40cc4803813e200a647c821102e284456cc9d715b12a960258395055e03045524b1988e22c62646c20503ee278a645c56b09ea161257dc2f30b42084457d4c6f8b1e1a941178adb16e617525eac68f0a7e1b625b5c32900e60542284cb6b0a110e6e1cd8bd498cf19e46334c078d1a301a069c0e701a528a62348a288a13110c2844bd58cde2f523e8c6a70fa11fb62268aa2875f1a8c3f64397872e0eba08ac41f022926fe35389be845b011c11649c38d4a270a5e7c6a5179d2d3e59a8b4e98970c8c6254c678d0a319a604c32318dd0ede1cb83b6980f003c6034bab801e3022538c971175504ce35981329467315c538407180e228ca613c5ed184d2cbe2f58b2e95d70b7c57540d385d2034a2ffc6910bfd28a63478a2895831acc5604b7f8b322dfa39ac3650e6902de26780b697332e5c476484f909e2b0a562c6b315892dee3468b7a972f18d45cc4b8b8c622e5a5aacb8b11d906b62cf81ac91c323845aa45db809e176a0c2c05103090f8602883e087bf01441ef4c898cfe0ad415e8612990f0d7c0cd8197011a05c43ef4c7992f6004463c4b9f88c6119438887ab081e0f5c5cf4b6785ba03d45b383128ceb2a9c3c88674990b14442bb4c838ed20bf23f6c4cd07aa11842c783ad0b621f943f682270f6227d425b83e90912045c02980e302ad30fe61f813899030a041a14c7f878212925d7c6350db51f4618987d10f1a12dc39b8bae98fb028c0398c7b827205623f0c5390a8a006a2b1c7e10ac531e64bd801b00321f7a63bc42b08b531d61b586350dbd31ce33f86770b8931c612186b117b92d1616c8b4496f318545bc4c4b8d3e312a038c5f100e1312e12185ef189517fe1e085f10bfd31be5f687fc97bb17b45ee4c6d8c621b6a30bc1fd0c2d31ae26e88b287bb01441ee4c69988601ec1354c67893e128c01e80d50749319634484be957b083455e406b85b201ac1374c63801e00bc605803d04de17241568599049131862d0823d0bc10ebe1d583af13a9317e01e83cc93d7)))) (q (q (q (ReplayFast.packedGroup 6 0x201a678c8ef06ca22ca675c37b0c4d2d5e37e888e95870d143468a510db61b7431888d519d60d3c44c48098022006c4044a058ad61bbc327856b149e13042378051140a322c2a5801116ad189e34b8ac30266224c4378627141b0ddc65346278d2e04cc449869b132a189c4a6c4f51299189e56186970266224c192869b132a04bc43781590c4e234c03987fc8c4f1a5c4d886970266224c56183250d362654097815900a60dbc492886f141a23c45bb8c4280630c9c121803117ba290c19040858c4e02141484cef84861a7c1364ced879608744174ca783b2071c05642fb89e20bea404c0191011315e0aa815b025a01cc0564c178022006400d87e2949b15ac377853b0a96193c54b49c591ce18d426c497b8aaa305a4b9ca050afd22f631c85ca8e8b315c1c34447917a2ac2062c075015900c6036832704860c840188c0b018a0542099c6990d3a1d14653869d0e8a0dec0998b09121104ce34a813b02661efc34e874512f627141bd897311ee1994333818d149a23f42238902938b0dec4e2890906960dd447949c58ad60dec676834510861bbc1be864f06ea2a8c47989c506922262676c18d192a24241a988988e8b1a5c3a28c43996226ca3a2c69718862624561874513a1310e34b813315861a544e8836f124a1a6c4ca886f189633b462189a712ba1994333844699db21bc1a28349181222d2621c32304862b142f68c2718861ff24b9c4f312e5325627681d70a922d2a5d4c4e317511ce639c8992830b17a40c285e0977b193c2cf85e88e8b1a5c34d899510de1efc09986950a8e1a3c27684690e8a2ff45e58b9b0b420e7c5de8b34938b153c64a89c50dbe1a342c38455019202f4320819b03322eac5c14ceb8a86155c4034caf86d23022653c37b120931ae31885ca98331a6434d898e8f7f329c34e87bf0d3a3064622c6fd120d30661bd8ca680631a1c12185e50062290a5cdc5ed0b321cf45cd868a9743154426c4b9b8486290c5ee4b758a861b725b6c551167f14fc63c4a4385e23112099c6970266234c34e837b11711f863f0864f0ddd1f862a284ed0fc2004400c83a1141d25a637b89a28cc71bdc4c241338d3a198c099837b1611213e2658af68cc72c4c099c133109e198c34e89690d3a04ec4bd856b031a0dec1bf837d120623f44218a9f13f602b447b845709e616224b9c3db1831198e099884f0d2e199433186671366269c34d8207132a290c4c480f509c60c043c1878113ea277c4d88b5d12e616bc28f8b7511e1290e2a3868f08d213b4521484f909e1a744b48a4d8d3a1a6434a868d089a25dc4bd856b0dde0dec1bf8375120a166432788070a7611bc5d0851d01be05da4bdc37b165125de346854b149925a61bd890892cb004400c801b0ffd213e34b89b30d1a113445a884f12ba018c4b28b3f11e207fc4b482c7136125961a2834f14a223c2427c9d10b321a6c4ca8ac30d2a13cc2f5892d07b62ef45b6884f0c6225da3a2c54708d213b4345896517f911361b48c9482671994333813301ea138c4bd844d0df222ac298835315ed113609984e301ea19943318667089a1d144ce8997040e0c044cd87830f0227d44ef8b5d12e616bc28f88e716eb18541b386de8e8b11344bd813301ea199433386fd142e22c45ba8300889b329c34e844d0f7d136600c80110036203a226c97b0266113437e86651162256426e874509b1113667085a512f604cc27180f50cca199c2cc85eb089a0cec29484dd15ee1f2c1a78a11060207cc37e8961174a1a344d7444d8cca205c22689d70d1a31aa4bdc97b13821be44bdccaf12f604cc27180f50cca198c333899d132e0da41038b9a995f32944bd813309c603d433286630cce0da437e89a3142e2e6e18087830f0227d44ef8b5d172216ba4bdc1330d322e6c4cc899d0b320da43468caf14a21b742f588e70a3e25ec4a94b9b994a16941b4868d0db61b7431885430dfa2e6a670c699145532be1b4868d14a21b6c36e8c970c62150c21080190022006c10f839f0b91329e34b894c9933004410f4133826625fc176c6fd130904ce09982ed13812ac61e583c70e93108400c801b073d0bb637c81338266329c33186670d1e2ac417688ab132e03b4103830113361e044ef89730b5e185464c42ed8d1e2ac417686fd116203b43338959142e1d22176c69905da28ae37e89a89283006400d80110ff50bb6274868f1562199c176846909de1fc408b86fd142e22c407681bb195e0c02176c69b0dfa2642099c1331282329c34e87bf09d228ac17647bf86f62402176c6910d3a1a6c34c86fd132211a44d486950b321a2c4ac890711620bb4031892106921efa5a9c6910aa2293631b86d894571a6c34c813b14561bf44d485990bd605ac4c88b8b08d214fc5264a2b9332262c2348a4d0a7e2d4a4a0c6911562329a099c6970266262238ec9cb0b6104ce34b899f02661be44d941338d2e1a6c4ca813b1282267c4e88ac30d2a1a3c099895d00c61c743df8ab111691c76347834514561b7464b86db0a7e3382099c68f08d21c7427783db0d162ef409982ef0a7e2f2c3ef4ce9878e18ec2e6418d8d1e15ac23484ed0a8e28a45278bcb0dba161406a818d0219339e1e184a099cb006c2244b5387b613bc234868f078229342f584a50aa215540d68b5299c70f7c25f47bf8cce1efa4bdc1ff12f5) (ReplayFast.packedGroup 6 0x1a046a142c985920952128c1ff04a112de1ea87d087b3047426b869d040e2c6c35a80e501e2205440b89e7044e1d3c189822b045e1c0c3d383d9096e19bc2d783b70b612c6e34e89f915b527ae099858f13d62fd2529ca530605251626584a3094211a423683c3128906ae2c081ab1aa91dc60ff82dd045e2c6c3b8433f97ce0cfa6bbc1ff0f0d35d61ae86da9a6b191c69a4d7385be08341a382fc9ae30a0441d829c9adf0dc4614433f8ace1bba15ac33f056a0a0a6b6c9c7102e35a26b5c4eb0d6935a627486b49acf135c35a4d658c7618cc00c465b8cb61eda6b1c76b0f6d337620a841f0c8130be26a86b494eb29d461740b7899e118405b84b3023e33726b0c6810cee151c24f4d41858e35026afc4eb0f0d30fe58386b482af30fc0ab4d5d88da11ac0be482d8346208a401c69b1059193622288030c99344e3198d129757029416a8baa9ab7147c03f818a986715c4574452789da2d2a290c9e71665120e1078c3285d7149c290848305d5356635a8d5793de2a9a696c0f513ae1d3c6968846813304cc27183ad0d6a026440b4a938d6a205c4eb874f1525355628b85769447288c35a4d538a3e1ef26a8c9c7102e353e099844a8a6b1b0436185349a9b25dc3188a96957f083455f4d158a4e34526a5c2dd05be23ca649cb8b13452a4e1d68c93152612324e5c6b51396324a6a4c54b0c7a1b62616ca910c6e30b26a3c20d0c2321143c342b78c220adc32a4d438842350a6a2c463090d350e00c87629a83080c1284d3f916615344ce4c0188861104600896285d71c042d8427585d609d404844c3886e130a5f9cbf30b891fee18587fa9a7b03ec10583049a77278c42881fb0ee134e653982f9108d1c76338871c84630c3c188823304622a1a3a4cbcb093e0ef43a440d181ca03440a04d3785ca2a9a56bc0ed15ad1dbe3b782789a6b16542e84d3381da24ea687c3c10be2296c6878bc499cf04246734d31879604242504d17807e0e7a505c0f9141529e62358ab1094204241d18a790035341e4fb8c23926e2cb25fdc10900391f763a78b708ec7004400d87dc8e1f03141fe41258ec61c3c092466588c219925cfc6a517f528163578a0497371a6461146198d222e6a018c6b10061182630c8608969b1a945a647458d5a1d12571c5ef15c5274610a89d094f31a4453c46b7885a10bc36f46658cca2e7a0c3cd01030d19ae35b866a8ceb1a9c33a4a4d8d5e2932502c4f5140933be1918cee966b1a3c59a4701873a1c025cdc6b1173500c62f68030990f0c2c64346098d821822631c21b18c524ee099893a8f0f04cc3c341c1801607023a2c3270e890e1e356838695c713dc5714be58d4e2f925b3c13316cd328665083dc8aff076c2bf4c9186c632421b0c3611a2d33ae2cc8cea883313f420c4cff86be341a5e4c4ef179128b63488a2c997f17b465f4b6b83b22daa53cc59d14f1208e099882282631acc0984b318af22cc25d0c547174131ae3468c6a977b1aa45de49618b4a2582159c43719fd07ae15981ea8917147c24547cb8d1a1f2a697c0eb14c30b8c17f46bd822e054a335c6bb0d7a14d6335853494631acc5184a0b899a276c5058a609a5b271c4eb86169a570b745ad4d298c6e2382672c01900223392693c54b0c7a1b7a403c63d100d34962a7850c9a47078411b4d2180c6095268fc07302b515fe27f857e9a3b0e641ce85d09a3711842678486898700e41e6413188e204c426149f1856e27c23e5c5571a3514d629a8ae08f331e643e54d1b8c6e1b8268cc79b06ad345e31a8281053132462a18c909a2b0ec42464d138b361712688c63d0dc12b664e38ad88f3f1e7c1dc4b3189d22cc44424d0f82122902686c211047a09a2635c59b18d52fde347846b17ed33ae2f68cea979b2f345fe462789b6189a685c0fb076a3424505848c9a1303ec5df49ed868606bc0bc42f585ea27b2683c2f502e2320400c4bfb845e175c50183d317f52d361178b4c9a0b08bc3504c65965a163c3c489c70e9e2b6c24085b096731a3459c46838d0631925d0c53f1741340e07c89da9a030114023830c99ff00e41e74cdd99ba0f6267ec5e50bbe07945e04cfb887a024a67cc8e9075a2372654ca8d075a32a267bc20d0609274634689d08e671ccc40e4aed8d1e2bb2547c2430d6217b46138a8e99eb01e461bc3c10be21002576c10715d910263368669081128ce2cd86128fc31f841718c36817f1acc097815702aa02fc51943b7884e0eda679c3450db931fe3488c7e99d71a342e440cd88ce033425b4ce193622af447841cd820a073211ac7030ebe08d20e6c0ff101d07060368105039a05440e080ac839b01cc0e68150976f150c26c4b3d8a522432594c55718f1031602580c493a318e45ce49738a2a06bc0c9487d830624723f0cc8d10fa0bf23dfc68f0a7e15442478bf90d161084008801b00320e9234ac5750991091635882448c4f0eb43a789d7167a2aa21f4c0ff020a2032099c69502661a6434e8627183227444468905025e0fa44cc856b09ea13041ef83878ad604bc27a84c100a21bbc15e8973070d0fa63138ce081370fa404d80648c3f15c430f46278c4e0dec67586270f7e1a740998695165221dc484856b09ea07745a5802311fa2edc3f04ceb8c4e1efc34e81330d2a33ac59488770ad613d40ee86ef0b121614327842d0a76)) (q (ReplayFast.packedGroup 6 0xe1c5a5838b1af90e1e0c68a2b133213d40ee8863135a15ac1c38589120a2a8c49d80c317fd1fee5158999031a07743788023191626b2200c40113061c5e5ac8403831a28ac4cc84fb03ba151c4e985850c6e18c44d489410de6159c4d6440189560f8423b871712ae100446681ff145626642018a37060a247c1a8834f1b1e26ac2a788ae8807133c18a4401945626640c684ff03ba0ca403c85f114761004201815b01aa26a401e84570dee044c0c8836913551c5e38b8ac9123e0b7c3fd84cd02662b3a564c18d10c61fac5ac4717899a04cc46681ff0d6a1ef4410851f14221c5c182488d83fe2b4238bc71713560d140998cf30dbe1a3430a8d9d14e6268238bc34500460d441a9834b11d622bc38b891e8ff706341948345145626640ee8863072a1db4169837311d60d1c48f47eb86520d7458882d903511c5e5158999031a07743fd8d7f033519ae31487170fd628021e4c109079106e62a386dc831b26a40c686f7135506360dc866b130626a46d188cd064624144468a2b13321a3c2a38cf3031a208450889db01da2abc457418d8cd606344c1466b96b22b244468b010cd61a346cd8d828cd72c046cb89a1159228ac4cc888d09c603d409989a90d6a205c3a78d510dbe18545b1820d11d612a46938677067f250419f8d6e8303275c23e872b0d7619ac4ea818101a5365e4d08b011592223427180f502661ad440b874f1352354436f86150c6a36626a8c34506ce2d0c4754b01911a2b2451589990a9e22bc575891f0a9614ec4a08b0106e21b4c33c851f09c603d409983750d6a19643c28613069e0a044754b01945626644468ac90a9e22bc575891f06ba2c044d084e301ea12a46ba88eb0c2a365a580ca2b13321a346be4ac99aa2223218ac13313f106e644681331b4e260c27186b516b220845088817160222346d3898309c603d40dc88cd1b3e0c5456c8ac90eed2c064468da71306138c07a81b9119a04cc6d489a1062a1a4c35a8821102e284456c8b630eee147c5804da98d1a2d626d3c1b9119a26a46d1ca2b13321bdc4d5868f0a8e0634410881714221d3c67984a911d628dc5a1891f1b2226820dccb591b46247c0dc888d1456266434785470dba0da44578aeb138e205c4d4818d9456266409986f3135a01640c6892b0d69369637989a89b4706e451589991b4226ac347854706ba1b720dcc98303722234271813313521bdc4d586b51b3f1a346cd888d09c603d441087851422147c6c1cb931b22247a5accda1135512a6515899906ce2ebc6938b588373268444684e301ea04cc6cf834513521ad44108a110e3e06e416988eb0c46365a0dcc88d01ea28ac4cc88631b060e5418081b913f607cc25482b900a609926c1c2dd05be360a6cfc88d09c604cc35a88211422367a6d0c6f71351367e4468d2b1726360e6c189049b3b07fc18a863911d52d665ac86dc9b3728ac4cc83451afa33ca564c51f19e512d656484b485a301e450682d0968727fc10686231685126624c849d02b52ebe1b38bae9aff218c6bf4d9991d6365e1068b629b2b0eec014802b060522f610c88bc99eb13f467a4d9380f20ca41374d9186ba2c5a6c7c34f06a222bc4d5868d0a190b4627b82d08ff703fc08287fa9b1b13f46874d8b85be0d2c17e4d8986522c426c3c369163d36164228d5e9b070dbc48f4d8185be08346af4c4d80da31326bfc08b03512b5e23484f10945139e273806315ad1eee16387ba9afb152c29d8c6d1281288651084c09af715ac431857f15452d6629d894094eb29d45ac4c7b8146030463d4d798d3e0e521c3c12f09ea15ac260838707bd2b5616780ad01162b5439a4d6f8de626b26b0c35f1ade06626a4cc67173935063548bf895cf0f045734a6181ca2982699c0790bde09aa566c51915991f5e01c843707a1073607f810501c614cc3eb81cd09b62c6a624cb3b09b61fc44cc4c478f822f464f38c9e94b304cc16f86bf101501ae10d806a852307fc163830314b20a425a3c47102521312588c39503b206a2577c6bf066e02440af8161168d2ae66238c48929327ec5a749458cee2bba0a3c14701aa2f42452cd4b05f90f0e3448d42877b343c2f88cf50e7a084c1d041ab823a34ca02cc1ab00b2151c34789d30dba13e42a38bf709420f041de8d490c2a1a3c1c7834509f212842c5845707ee2a8c0268015107e054c4a28d46877b21841be838f169d01664e984f90a8e06ac25083c30d1e128c23687df13620ef434487d107821a0422f89491452185431a860f0c1623c44d383a70dba04cc1a2835d041a249416f88a5135a163c55e87e500b2202a452c8f1134e08340f281f1045208f42da88d30fde1dac6a041ab8a8e13e434780e31af222944d889d30dba06ac30a834506ba0d9c5f3892511e21834318860f0c160b7c4d3820d06061e044e3871913be205c55e89ad0b6a0e9c6b0849f17fa1a242368995134e23c409986b509ae224c67387df03ca07c4114823d1a82234a0f2c22103ca06120d5c5470d1e13e45488ab908a6127c5fe81aa914b22942a3868f0dba0e2c27c81dd0a8e162c22b8b11154522962a3868f0dba13e4559837d071e22945a749e1957a27846b94d498a8e1a3c6a4863517cd35e62a384f908d62154347841f082a274c36e83670c812f9e210801b002200641cf83a3093d1f463478bf70946) (ReplayFast.packedGroup 6 0x31a2358c0030d611db6001876c9453000c62e469f80061a7a3f6c0030fd928960018c08940b000c61449fb80062f1a4eec00317c1274e0018b4e936b000c5bb42cf80060b3a1cfc003073d0e9600183a48837000c20d49ad80062a2220ec00308390e8e00183a29077000c41d44138006104a46dc00311b51ff600187fc9357000c4fd49a980062a8a0d4c003035126860018a40815b000c05649999322133c35a498f86ea24824c1c0f90a62133c2308af692df1be44d74957869a2bba4a4c3d7171925061a78ccc925b0d1c6c04423934626141d383bb0e9631ac2118b948d2b1acc560812f09ea1a522e7c0ed06a6276a09ac13509890ade5c8848c83cb173c15b418d83ca063248fcd4103192416699818c919b173c5b7486f985a0632435cc610319219e638818c90c733ac0c648619a1a06323dfc7bf03192176547818c90b333f40c6484f96720632425cbc903190916122818c90872fe40c6483f8b9e306241aca250319204e526818c900328140c647f7952a06323f8cbbd0319186630c818c8f8b32fc0c6473f95c60632390ccef031900c6018818c830b06140c6471790020632365c7c5031901c6038818c8d63312c0c646af95f606322f3c5e703191aa65ee818c8cb3309c0c641158b9e045232acb490319194e597818c8ca32ee40c6464f96fe06322fbcba5031917d65be818c8be726d40c641ad835a06322e3c5c7031917be39f818c8247048c0c645ed925a06322f5c721031917a63f8818c848309040c645dd8bba063211ec23d03190f6e1ed818c8bb317640c645e58ca606322f1c64f03191786328818c8b4316840c64243848606322efc6a90319167e357818c8b3317b40c6457f8bde063228ac6b1031912a62f5818c88bf173c40944218b9e1952124c5cf049110062f4818c87c3178c0c643df8bc206321c3c5e503190ba62ef818c8527173c32c40a98b3e0632050c599031901462e783e0809f173c2fa404d8b9e17ca00ac5cf07bd004e2e785f68007000c200400b85ba27fc10682e88007002c009801500061fdc2548051009e028416e88670de61f7c5de818d009a18d4318883f10c20d3c65c404d809a1b7c36c8367015220fa026c0150026002c4b7885d0a8e14cc28f80030fee12a4028804d10ce1bcc3ef82dd0d96243442c83750ad6243c22f84c10692213a050c0150016004c05088430a76152c21040a181421c5a054c00b0026005400187f709521a3c346853310c20d3c1c380a7841a2b42050c00b0026005400187f709521a7405480a701420a4c3478533070e1ad44108a111a060d241ba8afc870f132c267886310b10a4e43386fd10ba000c05380130dba1b641a2835d02ee0e2c1c7838708420a4c21786eb0b0d0e1e0058013002a000c3fb84a90ace277457481ab164220d2149c8670dba0e3c1b3883f0db218541ae834509521bf442e83070842353421788610b16012e2658d468007005400580131086000c005854f10d600540098549004614ca001c0a1002a002c00981d70006012c20a857f0fbe159c2c2858708b613e427f811080970e1c149804b0842349c2004387852631d420042938802219c02586df0c2a005400580130526243c41f81d700061bcc3ef8ca30dba14cc088868d19160d1c4308859099e351a149c83f0096075c00184a90d3a029c05080150016004c582886b0dbe307436e86150a6604443468861041a29cc4258a7b09fe024c431858519220dd42bb404b86d21002001c0a70142002c0098003082e107c582886b18ea024c0cd819506c605f2001c401070e0d940cb80a70026233456685870a2a12a418380a1009e012c02686df08620a4c14a800317760e54134832a870f0e1c05380a10016004c582886b06d21b7c67d8514870f0284005835b0336024c21e837519960e1c43748cd86be2332365c0e30152029c050804b009a03e407686cb106a13ec53148af8692340a431c051009a218a218c43108b5117e028804d08be1184457885891d7314c05a8252919b066c0cb808f02ea1082457c6ab09911ed603187b481e303c45df48638cee19ec262484392de203a38bc57f10dd12a642184a90aff1bcc43344a9802a002c009840386f61f7a200cb0510d50e1e378886a867f006c14241b181ae2b320c6ca2b133206c44758da113560d9c2548d270cee063436f89a90c6a0cfa0c6ca2b133206c44758da1135612a434789830a3e153c457890d131e24140c68a2b133213d40d888eb1b4226ac254867b0cee218c551856b0afe338a0d8cb5903620e1c201898301f222bc51589990a9e1a3455741b18806260c4d0871713422d6410683870806260c07c88af01c628ac4cc818d03ba04cc1b4854f0dbe065c0cd8615036213fc20041b1945626640c681dd10c6162c2c280bd0a3206c4056837d0aed100e1c380e3145626646d089ab080628a448f898e870f23344c78387123e260c4d0820d135229d44ab8d53145626640c684ff13521bcc4d6886306fa252248fc9a1041a28ac4cc8b590d1e151c67989a90c461bcc02c895709aa1842466c8cd13062d640c68a2b133207742a38c8b120b36944d648cd870e1c5c4d047fb89be2b4238bc18d1456266410681331352188c37989ad1af610065398956870f28ac4cc818d03ba10044c784f50e2e260c3fd89ab0d1a366c4d486f3135a))) (q (q (ReplayFast.packedGroup 6 0x239c2fe83290d1e1b6c1c7849900e61cd2020c8e70d1e01045d0855511560d3c18f8901091e10ec2fe8055093600544de8469094a038c49d81171aea236c26281b70d5632241c445ff8bfe265a21dc8e717421554455834f063e2404247855113360ca460a85e30bbe26a462c82d903b21cfc22c843a8bfb1854318800b132d126e2ff89970016188c4cd448f8996015218fc48f09e2262c27e89530936132c21e855511560d3c5d0868f0266216c49a896706f60dbc3fe899f123602bc5b582df022e0c7c09383190f7e1a2c1ea858d0b46203c00f84950f2e1f3c3fa84b90dce174224ac27512ad123e21e8ba106521a3c25281010212203c2d182ef0d160ddc3fe831f148201cc0ac443d8652123c24a8413941a056c0a4c0730ff90106473804109b2266c0a489b88297127c25384fd029604240838459012a2bec3fe41498d1e052424f84a70996041c455834f00a905263408148877b13f41de414988d211b43428149099626f44bd83bd19ce22ac4cb880f069e188c2fe800b182a178c43541498d1e33cc02ac1330d6a208450882dd15a227fc0f98c6b132d0106473868f02921a14340846d08d210f402a84130792042403684cb0e52240456881f3041a0104563899680ab266c55789970c4601542fe89b992020dec60645fd841a2b44005857f137901564cd80550bfa06cc09c45fd86521a7c1bb87fd1542290405c80c315fd01561948a4b00aa240221ec68f068a0d3c37088ab087a041c65640558c460ca46a3800b099626f4435807900aa0536520815882930ca4473868f093e129c26584fd029204040a68109020e104c455834f155e265c2fe820d044a2b444dc4aaf8c6e084c5ce45fd932e013410682450bf92a8e2d08a998a2a0bbc345497f810e26744bf8ba115312a7e34786dc94bb2acc455497f8d1e2eba32ec2df06920bf22fecad112010a4660e88aa810f17f4480808712fe03d4099829114ba112a2fec5fd1192021c4bf84e301ea04cc4ce844b10422844148865d14f50a462fe88c90522267253dc8211422205c6628ad88cbb185466989970c72239c51b865c8bfb021c4bf8133133a266c3948901182a0dfc4d4837d06ea17f4430ca291a5517f648d80af0eda0b7427180f50266216c49a8967068a0d1c1a485fd11ce22ac4cb844b102a208440b89e7142234b42058d09075a07cc1188953154615fc03b88609453271c40b844a938b0b7c32ec36f1235021e4ce8889010e197446449b98d3e240232ec65d05b21cd64d487348d9327e4681465d865225fc6c386c91156246c07c865d05be1ca44808d030ef6279c39a8973865204cc49d830f022e08a41be89a9148201cc0ac826509961e8e0f987868e6b30544cd472993360dec60a46c986ba2aba32ec345069229ec48d461f869e33da043c087133517ce30a8d74810f26740438291840e07fc4cb8a6711cd021e4ce86f3133e0dec4bf813311121b2441086b5167626e44808087115603e420587810e320a444cb8a6711ce0944114822f0bd90a464bf86c90266208435a84df099e22ac07c840b0f021c643bd89e713721fe4148865105ba1aac59d84cb02660c3c4118229022e312438b86850dda1002148c7b70cba2d3211cc251157a08a432887f081631a3431886d8810f2404099897f11121b2441086b513721aac1b480870162265c0e6c68d18d902c648082dd099e137c09980b10ef6279c632830f0152178c3288229080102c620f841712020b7426784df0d921fbc125837508160bf448d8481068e18b44e280a90bc619442f981eb0801021e1b4813312fe222436488210d6a26e43f78735132e187c20587810e3225fc1b48735132e222436487ef039a188c2da83b1058e04cc41086b51372187c0bf82dd09be08e412b8291004e02c403380870e521c9239ac68d0f962edc36e4239839a0d1c1ba891a839b0da4099897f0d92208435a89b90d56133c26f84cb0fde092c4738735039a08e436f86dd0c2a18f44e2867b04f615c432884be8e6b0da454087348c3f1aac26784df0996038c2408a810c5a1364328861e8d9328441ba891b05be28dc18082fd11ce038c07c83450bfa22ac0e78a810d921cd626c854315f226a2364c24b0c6a26a40458735044625ca128c2c704a118be114824314fe24022fec345068e294447345d391da27641b28a28884f089c4f48c54816b169450b88cf12e2219405a8a9f0ba502d646785a5142e02d4611840a816b233c2d28a17084e02d44fb8afd0ef5109e2c783ad0b621eac3f240b581f6233c117858f05ba169450b813316021c644ef87370f6e330c5968bf50b6211fc5a6828b016a1e242fe84270e56019c36487250f4618ba580c8cf0f1a2cb257ec8cf0f57279c59645d3845e163c16e813301ea2d9c2058c6f163a047408d877b0f020f5c4f487190f56174c66180610e252bee16c8afe95df005c13e830b13d9263e4c78aee95ef11a42cf868a95df26c456a86f503731a3c0dc899a95c7154429f8b9495ab2c4c4d74003800635e2564c003195d1fae00187ea85a3000c1684a0d80062832560c0031b192abe0018d889547000c56a4a9580063582547c0031ae12a260018d16877b000c1de4a7b80062c423b1c0030ec529e60018d0e949b000c53c4a418006329a51dc00318ad1c8600187208063000c0184a2b8006) (ReplayFast.packedGroup 6 0x77425e45fd826610fc22084d911020f8c3d687b113ce207c35a84cb09ca135426f804112c6257c23485fd11f2123c4bc856b11b618be08b88228bfb11a409788db0ad6123c4bc44d989d6018c1f587330d690eee5f883ba89771e043ae8660893727dc5b98b4c813b027421dc04108271bf44b8409d813a25c211ac43b160e30ba04ec4130b1e25ac2cb8671088a110409984bb1102126c40a882113d228442eb84d90bfa24a404e884d0bfe280417e8a61041608d226cc4410976220424d881f0f622084508848f12f2104c2c7896b0b2e19c44948407109a10fc26c88df0bfe276c5ad80e301da336c4af88a30f4a32545738d95129624ac1f345ff86a20d1c1a789751226228c3468d2489b325ac53385f28977104c2c7896b088a110409984d911f212ec19488c1045e175c3fc876b04a217f637b88df14ce25d225dc4d911f20774247897906fe12ea2f9c6f712e9174611785b9940214163b482508977141408b848f12f2104c337867108861114220813306fa2f3c41188c10f121e3c4f3876d138e1ecc40a839509761ad41a289630996276c0718a3a8a0b123c4bc84130ce2111422089a9179e23043b68b6b072a038c1a282ff126e25ca26cc48f06f625e2247c6f312e1104e4b88133091e25ac20989e9102a1fcc3a787f90ed611142208abd0936237c44086f70de61bf44ba8979008200141bd88c111f2081c4f5865f0f6d123e0998971082627a440287f91422111421f848f11821bdc4ba868d14ce237c1638a370cc217cc489448f92e204cc20989e9102a126c2478880897b151c293449b826635ac6b4844b0dee1bcc4a5804112be01644ba448f826625c420989e9102a1fe45088329091e23e416e86f70de61ad44ba89790996299c46f87eb12260d1c17f80e3052226a2247c37b0de625e2228c6f112e910ee26a8cd68827110422285d087e3325c36e8635167d0fbe1f883ef09490f2e1e084fd13410f2633b8c1285ab0d6441d8296859b0b5416680ac80832704020431f8b3e0f6c60242fb85e2333a158c5f10efd0a460ec8d1e851f07644d442718afe01e4390426787821a4403c8a7919ea084c10d8051135a11a412bc101094908e61a88629001506b634883c1178a28b4253416d81421a2a0a5c12b157103361ed8b46817f1f6435a408789e202fa020c99d010e25fc020853f0d1e1b6429f868f19e606b4464899b082a107c320846b0a7e1a3c11c814b120209c406684cb136e2bb45048c151b2205b2066c1ad083e2324473899b082a190412b823904e211644a9853f0a0e1a3c099885b126a259c35a8787102a208440f81f3041607ec4f3822713d228443d889db01c61d2c56b83a7079616f44c583dd04ce0f5469a83e7019a11444ea4267883e1054133899f15660df404a8a4115f626a2133c3290dca18bc13382b107c109c620a841f0c82095c0998889124e1ad44108a1113b603b452e414b882a107c320825708d614fc34781330296249c35a882114220bfc0718bf70e9614141e585b90d6627ec345414b82960f2c2dc89fb0d161ab4606423985ba08e212bc46b0a7e04cc42a83c109961d2c35a80e3104228444ed82ff0473271448041f18c2216d42658c1e835b266c47381ff08d614fc20f84150d1e06b40f88c150dba3644559834512360b7c3c384cb136e28240b6c16d186507c63478238835b239c16381ff0a7e107c20a868f026607c40d682398c821b620d6c1ff08d614fc09988550782132c3a586b501c620845088a370816246c1b78900808325fc4738087026626740208729120206b446481ff0522095c054899b058e08e44cb863103e212a40b541f19112254c49381f08473239c46481ff05ba222434782fb074e09c42aa88ab069e2aac5688d5f0f02135c60a871913be08e212bc1ad119207fc480868f02662e8426c8257132e09c41d3841284e30b74444847710b624d413883e307b2262c2778bfc84e3249c57980e31635095e444868f0c6e193c4cd8953124e0b1c0f8c96d0d6906b6480899b182a22240998ab311560d3c07689db0f02271c4ef88170d6a22242658927127a13ac26b846900aa06b455e85fd0bfd06b62bf8651035901563478ba10e910106394897f11ce267404380411192240416e8055133a021c4bf804111920a444cd88e7026623244e38817063e246c1a3878114be1c640ff868f058e094437986b504ae08a44cf84cb00a6177c1be8a4103e21b6c36c8ba10bc61fc41c58c590dde12f40ac41f191ce1a3c30a828f04e210ec5d084d9141210d41e48b53101e127c11085a10d1207c221dc5df015218c430587f118b21bbc1ef84bd08d217a42fc431f93361bcc1ba899e85230b744bf88e7133a021c02a877b13ce1f3202aca371402246c1a782908083239c02083a700aa136455884370856265c18f890108270bec4cd431f8d3e1ff40ec8afe80ab01041d3832911ce1a3c02a80a913360c7c480869f048614541b7891b05be0d1c21d8997041a188c2da87ef14220c0c07184131532210c17889fb1512316a209c3290922104a21dc5150486186423686ca863f266c1d382fb132e17ac60642fb85ba083431185b50fde28444ff8345069e328c45540558082239c394890100aa0d141a788ab0aaa041c17d81cf0336065c5bd82b301b601e455b405591ce1a3c2fe86d90082)) (q (ReplayFast.packedGroup 6 0xc3247cc10117f5239e0eb809d1411237e25c8a1e91931bdc45948c189fa215201ac197006a0662158c21b0561228e05085c48df7166446743ff80f213f40ad4341841a18a46c2430b823a046c33586510f52252205cc0bd01720ffa16ac3b10e610a061ac830b0682105c20f8cff0fbe02345478635136626c414088a30df6104a140c30b0682105c20f8cff0fbe0a0404682d506b22a3c4d88635136600ec64386fb00b10fc61f886da859308245b0406180c20b2245ec1d1097213fa455c4db0f0d1e162a18b2889c303b41a981330a62138c3c2844a86830c2c0d4808b06e228141b982cf06b222ac1a0817102ea1f7c2708c7891572a5445e8c790aa6155c45548bd99221504455c9b31147008c4c4489f8be2296a444c4691329220627a8c78855b0ab41244029805600a4182486b820a03fc3ef485d932a02742348b3490b71a3c04e86d8909b08a41ef40318062049c42e483b89aa1e1a0eac1d50159204e27a843f1035203e0578230900f14e42168040900b10fc36c4189837e0622400c7fd03be000a3f8c16102c61cc23f6c3dd05d11576219855c8fb3111425f47bf93e20a723dcc3db0bf10b060e581df0159018e11780630f6a348455a820105820b1432847b380ee09a23d7c4d712f905161e084130289052e051814a8f3b04bc19281dd02b201d43fe477f88d613cc42a458981da16223bec1b50aed1da6355889e853309fc31a82988eaf1df436d47498c6a201a0abcad71412055a39ac68d16a60274266c0b11a85125623084cd090d00160028494830300140c04733800a255a29ac0050a690bae00282ea8e6300144ea4231800a08c2380c0050e01199600286648c2f001430b4397800a0e5a116c005045918860028620837b00140de472d800a2caa394c005145d0a36002828c8e4300143ab440f800a103a389c0050e251c6e00287308e1b0014396409f800a027a356c0050e351a9e00287b88cd700143864651800a2a1a0c3c005030d06260028188843f03d4522844a802f003400b821e8c9f219c1218ac507b917fe34b8acb1a0917f64538b5b10e104360bf810c8be71bcc447458b8de625622c4c2c703fe2f8c4a0458780363262184c671061217522c2c45707f9160e1ca8379059d145e28b868a8a37146c345458188ae077c02043fb87b612f41fd457d88d22f32002c971000a17ca0b5c4a9014205aa063c539018e149a2bdc43f0dbd15e622286ee8aeb027436e45738972077427f4495869a125205bc6a7016d08c635282308a6b1ae429a456f83fe19aa11ac6a3046915b61a989828ad7188c6a34569840e3192133c4fd04cd015600880548acf1a8c66b45658d4630ba2acc623157d0a461948290819b13dc066454f83b22bea168c32505a1000e19180028a9b13f4673454b813a337a280c5790a0115262bc855888bb15e422e44598af211622a3c5790ae915162bc857280831624020453d8b06010229dc587008114e62c280408a4f160402044ff8b1601020edc1db0081077e0ef8040838b071402041c9839201020e5c1cb008113ee2b2804089f314f402044f58a760102279c539008107760ee804089db13b402044d989ea010225ec4f3008112e627f8040896715f4020445588aa010222bc4570081123e2bd804088cf15b402044538ade0102228c569008111362b38040888b15ac02044438a8a0102220c54d008110fe2a580408877114c02044138a9201020e8c1d1008107560ea8040880f153c02041d789f6010204ec547008101660eb8040802313e4020400580b200144a5809d0266104c02089710de625e42ef837d1356101c28f854b0a76153c00888a30bc62434377856b12c5101e4e98ba3099630fc6004059800a252c4af84130082123c02c43bb8c6205aa127c68d0c6e193a008c01b003200443ce405f8b3e0f6c1c34005813a110421f83e300be2304209804112e20eec4af84df049e22042038975000a237c21d844312d62afc1d687ae888702742098041080e25d44b886f312f20eec4af837d00be23041278881000a237c0ee87eb12260d1c26f83e302661a3422688a301f2110c1ee8c0110ce1f5459388f88887322c400812f102510ee30a862312d61664050868d12ee2fca203c6f712e1093e1dd895f026603d422588211422101c4ba845113e6093c4bc4407813a0eec4af84df087e1104099844b103e1ec41f383ad12d602841d38821142203d4209804100be230434688bd10c6237c0f985ff06090eee4b884130082017c460809d02661bcc37b897912ea177c559868f0a8e0df436e88a313560d74293891312c613541dd8cc111010eee4d58527065213ec50487ed06f631f2126c1330d69017e1f18441087e04cc26c88810bfa19441f586b507ce014c02f8815104220741d389e7044e28443ae83bb12be0eb4600896b087609344b886f3013a167c4bc856b0dde0af44008117025e208c47c424d92ea11444bc824d1b16093e1ba8912849b15ac27a809d026607cc127824d080e236c08b812f15e223e2203c0a1088a10fc33d85cb0c2a19844b843bb82661ad440a82271252101c4268443088211dc209804109f612f425984b90ce6119c08b86ad040e07dc1dd46ad82661ad44108a110602038c5314651826610fc22084d91102139426a84df0082257c25ec48f12f2258c4b886f712ea) (ReplayFast.packedGroup 6 0x5b6346816c844b0da436d86dd0a8607463188d28831b0164209818997fa15f421584fe82c714fc2358b34829b14fc303408383a2075c20985388103020c040814985ca0632093c51b0a39006631b863100310366226804d89ea14ea01fc16302be1ca201bc3330cda0ce2015c07303b60562002c6fd0971000e0a4802b000a0c9c06c837900060b4409786b314622b1400a8189029a292c34484c9007613641bd841b0a8d000e17780d9064e0de43b6826d005600141128213009a0c9c015803703ba056c0a68127007e11dc58a832703ba056c00187fd031e246a112c02b006e0c9c0ee815b00760534093800500a200fc0f98a890ffe08943f183af07ea1122112c03f099e00ac01d8127022e036419383790eda09b40028699043217c43e9844906de0f54487855f05be0d1c3ea8a1112e100de06c832706f21db41368005005628341128037024e0bec1bb818906f619fc33b80ff06de0a4c17784b9009a08642df82830c260c8421e42258056084c06c832706f21db41368005009a0bbc25c4037941a036419383790eda09b4002802b044a1ff410d803707f20132112c37b092a1f7a06cc31b01b100de01b884881b308fc52080030056062418e831706de0dec01d832704b2097411d803f08ee0c0c11280d910d61bc418c40d980562c5406c836d0d1a1a2c4b685bb0b360c8636c843f09ea0062181c23f14820c9c4da8974807f00fc28b83d100560c9c190803b031204ac18143d1864e1a7c550432187a2075c19086f508050f465368a41064e053462083038eda0c6c136403f860600fc1e882ef082911764d384338de6268a20ac00505a2014427e83f587fa115c3fe414d864e05321e8c4fd07ea0bbc1e8418585be06121e8c32703ba126427f403f864e0014015830305a217c401f89850dfa077423a84b908ba04ac4fd83f50fae0f442a7841508661d142bb853c88bb0c9c002802b06060b4401f805103ba11d425c812707fa14cc22b81e90e8a0faa01fc051007e00ec22e89850dfa077446f445d89fa15341f4829107fa10b422e43038606145e1bd83eb83462622181c32107d6145c18184028a2f0fac1908303092b1bcc00e43eb800a00ac10d804c87d307740eb815a860700ac10983028643049c08081888607013400241c18dea216a0a6c37702990626193837714820542015c1890056070437989908383062450683e9064e05240ac86f509b1068e3798984831300ac50683e9064e05240ac837b129a2652015c37b005626c40d1802b064e28341f482ef08ea0dbc490818912b1068e0158a0d064e0c841f4814902a208ec11f81c101fe00720c4c02b11621afc002832104520c9c1f48a0d02920564265800302a20bbc0d1846107d61d4c3cb80e300561ff4057834502760c0c338839d0b2e1654048833702c6057c0c482730de223b41b389ae8313219438686ad14e224c43ac852f031209e21f5c3d50d461f3c3fa85670dce175a181c4610d46200c3f982df0e55068e0158149064e28341f4815905de075c4c2418d84ea1cca015c149064e28341bd83e902b20bbc0eb851108c20c9c50683e905de11d40a48003000a06341bd832102a20564265838d04de01343fe80af063a0dbc35180e3047608a41a2813b04961bcc436894712ba21ac49283d505be22d434a89b50d1a23c40d1877b0f5a1f04181849509121c2c015851f0a4a0e9c36c8c6b0b6e18dc63c85170a76113c1f580650e4a1c9c39086210b2a1cbc30441a387aa1a8c3c9822713d2109c2b388030bae068c334864b066e1c4c0b185628a231bcc4c444b38de6257223ac079097205621f4c31b06432834001838d12cd0c661b483e885df0dec4b642718a2215120c6c32702921a7c18b8264830b0d1c569400584861a7c4b381490ffa076405280af006207cc1218515064e0bbc518832106f6049c0c282110b42063432b841f0c1600141388318887b0db4001431986de0c9c001836d020e056c4b681d684e314543478843087a1b62002c69f06de09c423a8aa30d260c644ac8921134626444c288ed05be0d1c6c38005116203ec54d8c308633361c3cc418584860c9c1778a3106f6145419081270ffa076405280af006207cc34f836f04e22a2418c801f007600dc10b884902b6061432b8417083e116451c81d70966065400287998a021bcc45a895d132a2624478845581f229d2002c865127e256449089a3132226c44c288ed11620b7c6188799000906160ec832702b600c4121851504e2061433c80a908aa190422c84b30db225d656a86958de6310a280c6f3134d11563428679085a11542538500863310741d2865703090bbe3fe81d901460c9c34482f105de0c64097815106f600ec521841b0d290c6617782f10d0e1ff40ec80a504861454193818506f60c6432b8151007610724b8c1f301c60c0a4b6c6fd12d71bd44d84967864e05241324963894210ac63b83cf0146030c348815b02a6282456b8325027106e61ae81b88fb313b423486ab0fb106b62f881ac8393076c0e480ac92bf23e45e1495788da0e8a4a9cb550db5252e347857492931adc22b8641015a182c22986ee927b115c056493591822642494c43f09ea2e52493c1db08ae010248dc45709fd230626787868a4f075c460845b0a4d244e2d0823d00bd240647c84a48e2f017c38b8229022e))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc40b866f13ae1d3c15b85ac81a700342ad88ef013203e41a280d3081a039e37e895281a7003446e855b11de137c16888d50d3a034454988e8801b0c0c17d800c81a302641a2868d03a10036068800d11ca034c47184cf05a2235434e86b5102a039c28f8407121a225a073c9e701a223c416888d505ba00344728aa710ea12e420140d181320d14068868d01ce1b7c66e815681cf034c47182d111aa003447288f101a22cf444b869d099e1ad440a89e705ba2a9c43a8099068a155c369854311c2039c59688b714ee361a073c5e306fe09c43ab40d191e202641a286db0dba03442a1815681a3034404c40d381320d144a586f511e22acc068c8970692034a006c00d097a026406888970692235c37a837511e103460bf800d099613bc471855b11de13dc43a84bd06f223a407a82d111aa0b742ad80990d3a236441e844b043e205440b820f03fa279c3c989d71a2a2e0406880e715c2120c3cd83571762059c37a88f105ba26a453f8311067a02bc153865081a30b4446a869d0896205c3a789d710421c7c16e821f03fa083c40a80f50ab623bc04c834511b220f428f86df0c2a211c2d4847d1016034435d86c111e2034e1ba88d681a31cc420780d30ea20cc4068819d02d1048e68580f50896087c40b81fd13ae35140738d150e610036181825d10ea0b4446a869d0922238c09188970892112c40b89d701de138c04c8345026a1b7c28f848d001a16ac53d41358c2a003624888e30246225c12e8875089200342c782d111aa1a7422588170e9e16bc2d683b50762275c40a80ef09c6026446c883d05ba07f409a84dd090e10d4292818111e104d616888d50d3a112c40a89e907c6236441e866511d9003618d88b70922048c44b825d0892169404c834505a2167c1ed857f0692235c24a8135001a06a403b852a892b1a2423784710a2627b218dc49111c6048c44b825d10ea112407784e30635112604c834511d21a3451e81d084bb048c44b809904ba1122240c0a90db6325c320425d8fd623b4091849101320d1412e868d0dfa074212ec8b7112e23a447180f904b90dde37e84f4824702641a283790246150c66e86de82470b4446a849105ba238c34e837710ea048c08b831113ce2054225412386ee21d404c8345024610d420388f1092a1b7a091c2d111aa0de4474849111c603d42718b1b116e0b7434e88d90dea23c46b4821f102a083c4f3830f0452048c11883af815e26a2091c57f02450dde0e78481075e0ca41bb8474875f073c04c8345075e2a040a9807500de024c0cd84070dea26a447844818922045c09684970652120445b44998dfa101a240c37911d20b4446a82dd11c602641a2869d062209743c489e70e9e205435a84db0902101c5b28c2a892f073c04c8345072a2a943b683af02b512563798b9889230f3c21e44498692235a21ec897087a0264347835311dd10f644b8099068a0d4c47786dd0db615d429f81578dfa2e6204cc2fb05a223540ab88e30d3a026447284cf0892055c471809911ca133c2ad88ef05a223541bc88e90f9222dc21e8d8717ca21d221ec15711c6026447284cf05a223542ad88ef11e20de447487c9116e089616c89a8813323c416888d502ae238c34e855b11de10f446e84df044a22dc1bf876d0132112636488968133089445b815711c60de46c388e9013221d2112c15711c6137c16888d50d3a1ad43e4882111d2284434682251a06225a21eca3d086b12f42228581135110362d282d111aa1a7467c840c83a3074436d442b897207740ad4415878212a43fb415785f623c40ab830311da1bf4008809d08070df4193c2c10a7213fc229893c82af0c0c46e832705a2235434e8ab3112e1ad44108a1113b603b443a8157147a02721fcc46909da128a1fac0110efd0f46301860083a3074427a8b16879f2acc18143b791d22c6c45b43af820e038c45b825d11d223b437b837911dd097616888d511c62b6c58d877b0996136c26784df0ad2279c47288dd10460f6c08b84c111da111412e43798d1a08921bbc36906521bd44788bed13510636276818c866719f45ed426192c613fa0abc15711d22c5c193834506ee0ccc130437785a2235434e80e313f2276a199c15711d21a3c23581d10db1098634788ed04c2128a0abc68f11da0f8c19983dd064e0b4446a869d0b4a0bec4788a9f068a0d7436c86150d6a208440b8a110e9e276c0718377074e2a442d683cf0c82163c006800f02ae0bdc248891e86ef1284130c6fd03ad055e59a86810d0a058c34782d1092e2a4447083cf0c1600cc20082e902ae09842fc433997321b7a199c3330d222b5c0718107112e0b4446a83270d3a1ad44108a1113b60d141a98b1711dd0cce19383e3060613c416888d50d3a1a3c56b8bfd0afa038c21a86b5104228444ed83450dc10c9e1f184cb09aa13ac27288e510ea11a4193855b11de2cd43478bfd08d20f1c42d81d109f6031c293432789ca0274181426b8be201e423a874d04d50c8634e8a23063b1a7450c431b85a22c6c46a43198c2a29ea18bc1dd09721e741ca837b06f21ff40648927190a13fa181c55b11dd0bee37988ec85a323b41bd825c852717e43f642838266129c24f80e309962b3a136c4ed17f9097637988f080530bf461a8c1105c20b8c01483b684b315fc489423f8b3a227a11dc4830d4d) (q (ReplayFast.packedGroup 6 0x26bc04e868f07f2038c56d449587ce120c4f482c908c5124634e86b488fb1a746b482c908fa2052164c6fd0592163c5a6876706420b9c00684eb0de612344ad8993086a1a52246c4e306ce252c4be8989086a2ea2164c69d134a0b2418e87f913d2284440a844b1302027434782e7131a0fe40718cf313b50b9e4f488150d3a359a164c671179e1a741e982c913ce205422586b51302140426b87d913190b261178b9683f30b2408c804907ae1e9c1738703062607e409f8252890f34845c78bd28907120c24d896889071bdc366847d0fca2fd44d1447d93d2118e5a689a287cf2ab4151cb57016d019e39280670e1a0a8c57a41cb8dc6003205bc88f039621dc05b8a68846f13ec29c40b7846e1a3c4428133016e1ad453584df086a21fa05bc2dd046e1a34445868f110a19ec33b8133102a207c4f387b1016e1bbc15e82c10622045c2318887086a293c264887f09960f4c00a83ad07ce178c227847d0a75118e11b868d111620845088677016e0dd443c8d73001a0d9c37782bd05820dfc4d4868f0956118c27a80d9018e119622b8502816f0b7411b868f110a1a3444588211422342440b874f102a089c447883310f615842268453088a221c05b800d06ce118a05bc623041a2af42ac85af0b2602da231c2dd046e1a3c44282cf08ca21c461e890d1a060c0428f834903e61b7c43c836108c511962038c750dbe118e31e8808839717cc541413189f611bc098851d0a72072c0bb423788c61b642318133111e20cc43d8465068a0da41ae836710e221e400682df0be6224c243888b0c6e18c42418809102a208440f844d13ce28443d8837b0cba0bfc51a887703e6082c0fd80e3187a03a443983f9035a1d2c5748703110e21fc49583a702ba1c943af809b006e0f5411b830e890f0d9c00683450ad60df426582c1064e14e4222892a8907118c23285f3112604cc31b86311012113423cc6b509960e3c29c44658dba118e447851f080e027423e8871110a2ebc61e800d069e118c379887906ea224a231c2df02660bfc3c189c713ea205c68d888708c62a2c43f4463886a29a211dc66f08f21194231823b14a50536347814c88fb13d421f88088893004442a423f88d211b44ab83dd0cb208fa01bc9e70f2629fc1538036887b263447f87c9118d10e625c8580843317c410c8d92881f177c0b641bf8e361d6c0df440d8152167c30584010f720f7a1f5c4f5182d0f9627c835887b312f402043cf88c2047455384d115b90ede10a800c875731fc48a868908da11ac21c8762874b16841d243978d4a306a1c1ca1112810de610c800c86b30d6421f8d3e86b32d042038b5086af0b94048433d8bc21002198c35d12950c6e4da800c80e3193c1218070855f08bc35289e713d2286450185970ca10a3e3d4866a844b0ca4147822483670e5459b81b3055e02b217dc34506ce32e400642d186ce0032118c58f075a0ec433240f1919222b419d8821142203c41b38d73001903c607888ac844b08941ca40f185a2226419d88211422205437988b505f621c440b89d713ce0b9434e889d106e35cc078800d05a60c6c453821f03e6026445089a9061e02bc11482310afe1eca18dc68f0dba2ebc44143038dfa252a17dc3291ae60034169828f07290b4619d8821142235cc006836705a10be6575887c85a30dec4b68800856f03b430f425d99c2269a0eac35906ce248a0e8c4ed141d06761a686bf17b209d43f84181838a07520b4c133151503961b480e482cf1bd44a54135842608fa072cca3130a0da4072894f001a04d40b48a2511fa1bcc1b481671302003431189890bbe0df437e8a0506d2059c4c0800d041a04cc2038435064e1b7c4be84cb0972252435a88850a76205440b811d0ac2089c3a784b482d300341b481671302188c106894f10a624bc46286f313120df44d486fd080e10d41938457117a25f42658885108a0f641bd88fc826b0da40b38981157a1fbc5088d73122e04d4462876711fa0e0c288413586d2059c4c08abd0fde28446b989170e9e205c0998a2b06521bcc37e86b5110a262426b843512f90396559800d01ca04d20b3cb170f9607346684135918a07fc09983e3026a19e433b868d130226142fc82c70c46059c35a8b9b18a6208440b881d04521dac3a7875d07be2bd4068864507ca19820b3c4cb09ca135420380590de625f429c8445131104d609a898482af0b7c6bb413582660da409a86b50dba139420341359042284451b891709321432072c0e5159223f2072c0e505da101a072c1350652221416e813306d2214c49786c50dbe2c5c30a8981041a24b46b589171042205c40c8a110e9e0c0407880d10b5e038c07283ab0cd219bc2c9859113c60e5c3ed89850dfa05fc02c85370336065c0d4815d017a143c2b0853a826b0da45f689a907d5039e16f82770d820cd2068c20d0b690266275861701a50036006830301a20f3c47188dd09be02641a282d111aa1a741bc88e919f21ad440b89d701ce185436f851f080e2aa417c862681cf137c35a88170e9e275c69c40d39ad6205c4eb84eb01ea272a068c00d087a238c2ad88ef112e03e404c834911ae034c43a80d1081a23a4346834501cd034600688dd0ab623bc26f82d111aa03443f583b681a703e400688dd0ab623bc26f8099068a0b4446a869d01a61a344748cf91ad6) (ReplayFast.packedGroup 6 0x3405384df09aa26140c68990851f1f1c40a89e71045099e1b486da81570ca405581c714750956278846917fa28245e5839e83cb17c41334145852e003209fc59f019a0f6c03c857f04b20e044d641158c920122048c399073a175203ec9b3131204fc34783f08067075c209810709fe12840a983f7018600cc03e4061992e2202024c2cb028a018414784d90d3a08bc12a81e5053a1e3439b85d707a61e2c418831d0cd20a6c3748561098204b43c489c7146e0cb402485950b2e34743ca86f105ba0c1c1c482a1022a0d1409f8cf101221f843b7411584aa079414e8789138e0a6c51b800d0de204544d18a51135d0a6e378828f022a092c14d429d8de20a3c08a824b1a0a0a6e4d7849112410956147811505ba0514117869d0f9a1e344f38737102a175c1e987d9086a25640b4898483cb26c408ac255045e04545a68c0f0fe6197c64d41158dee1bcc117825504a2003416e8145051e018426c81dd053a26cc4d286ab088a2c6429c8041022a10b45a0863313ba1bbc4d481e501920a6a14ec46314a2269c3558483088a26a41be83910dde010405e81e5119a0a7212ac2dd00c20a3c0a284d9045e1d944f389e90de62e7c5a6844509f61a544d384630d1a073464b8c78828b0a3c117814504aa0afc19383ab05ba118c23e876513d22d344c6868d162e073464b84f512c911f61288c0f05cd118e1b3813f0a0a00321e5c1dd03ae027442d894b09fe185409f844f09750eae0a28327051e0eac4a5836709290eae0a283ab079611f21d5c145064e0eac528849487571a741178463028a0f2c1d540d582b203540ad4327828a09544c98327092b00341e5c22f0d3a09443b283cb09290c9e030828f028a095437989b313261a74028822f050e118c1d5832703ba0e44241c39505ae26a215fc14504aa0a3c117869d058e0afc24184631325120e006846305ce0d9c4a5820709050afe0a282c7001a0afc379825500a20a3c03083ab064e29444a5847d84aa1a7459689e7102a0b2c35a82e7099e2602193c1dd12b626cc25c89a906fa0b2c22b843900ea032c19389a5089a0ff404583c10ab90eae0068255051e01841a2836703aa264c4ad8cf105ca12e416589a508fa340c4c38321075511f6117869d0ef6271c1e589ce87570f0434882fd13b607cc071882f079218cc1d542e7801a264c4c688fb0d1a299212ac6f7028b09544c8814508fa26120a2c0610d3a08bc23182cb13460a3c4ac84b905ba0f041fa814511620d4c1738321042a0034500877b0797279c4f4830d0962175a10ac49704290c86348868508320f2a10ac691105e33b410a895712010b9e19082e715a2163400681f3105e125e319863b172911f634e84cf0d6a1eac40a42e786a2223212ac255135d0b2e1738b4c84ab26441478061045e092c34e82dd08c625640ee84b90922248423e89b104aa0274347857510b614e41a2844d0936324a12ac69d130a0b2c26789a30d6a09544108cd5001912460dc835d130a02d44d18b17090f07344944483995225f223ec69d0bfe341435f878b179e20c425786e888c70f54610856487cf147c203890d11590b2e2c78321099e2612147c28f09a61bf44c882cb0dfa0a3c37c84db130a26bc16e8c230d2204fc0e68ae30db90b2e37e828f09b6261437e82cb022e33243c6873708c50b2e37a828f099608bc34e82cb0bae0b9e3fc879116590b2e234822f07a6131435589a7169a1fe43c88a7c8587352400642af9326256c6418986851f1264248425594ce26ba0e5c6fd134504fe1a2836714020032030c69d07ce04fc03084991ad104fe117869d023a135c1738acb140501861f3869d00c21bdc24c8b130896261409f8015086a014209fc7d9132104f604f82ca80c30f9c03084e308fa04f409f81cb175225f421a851083971a34265809d039624ac1e083f5089225143448b530999072e04e8c83002a1f643798932827f0f9c03084e309d611f409e822f0d3a264c4ad898707820fd4641869108d2110c5a081cb027e1fe42eb869507a61f6209fc59b0f221dac189813f04aa094c16381f3001a18cc2e541cb85b61da434a406188fa1a740e5894310d21ad41f3822f092a018434e881513ce27a41478119140634843da811b0586323433541cb87ce08bc24a8061027a092c34e868d03961ad440a89e9051e347418e83e31a421ed42c68013058607cc4fe801f055d0a3e11780610d3a279c4f481191a3a0c742eb8a030b2e012424383d702360b0c14741cb813a072c24183c107ea004442a89450d121cd2241c01512a21f6425941cb845e348416381ca88fb04f42d283e704960c1c2418495092e1a4423e83e30f6a00540f989af013a2644009846909da0fe46028c73192613ec5108ae8892f0f9c34e8497130e112c24cc81513ce27a44e1449787ce04f4241868d092e125409e83e7045e092c34e898512b224fc009844b0f6a205419081f313ce27a42c68a030b8a018c4b04497827a1a342d283e70d3a26144c8844b097a20544f389e9086a2e7c4d884fb0bfe324c6ba8920892b1a74628448389d6138c4c2847d83f226ba164c443168107e604e89911906256209ec3e7045e1a7424182c9092a1d9440a844b092213ac26b89a3169a1fe43c8847d125e07e4186813d18dd11f624a881509060f9c164847d0922135c4d1877b1322))) (q (q (ReplayFast.packedGroup 6 0x35c03689210f8e1ad44ac84cb09a607944c889a308d21aac1068d730b1e1a2c3c08c3b13be2b8c31685a3074e257a04dc88f044a0d9c00681230d1e008406b806d08ee248401a88b1049624fc4328821103e28443d889db0cba35cc07180e901ee07cc0fd89a30e221c0c56087a50e4a256421184e501360f544c8846915ae1da457140cf81ae01b437c896d135e064444780cf104228444ed80e301b9033e099806d02461f1c35a89590996134c06740dd806a22c4490865d03e6048c3478021049608941b3800d1ae6268c20786fb0bd621bc4318a2d09261f42010c03511622484099802112b203740af888e81af035c49040dd81ba045c036802112b206cc147890681bb01b416d81b3120e00844ac81b703da07a4490803511620d240a8807301b9054619482650eda071c3e38151142620820dbc06d024623e45b580dd8dea26a44d84021824600840db80dd0322223c1948079149106464908035116204cc092806c804304cc0368921006a22c4010832903210086343812303d2227c4d181b3120e248401a88b1069207b4099806d024a223c03c84fd00420994006876d014e071c2698159025a26420dbc2f7036704cc0368921006a22c40018191911e04962748cc080db01b4483812512b2000c4478921006a22c4099815f95d6271c40b8d6a824b01b4483837b00da241c001888f006a22c44908aeb138e205c3c089df13621a5c1f181230d6a135c09286b080db048c0af80e3006a22c4076888f03ba0ca41ff83e900da06cc0eb8291032106ce0ee81d7013a09820afc921006a22c41a482e502460bfc3bd89e702be223c0eb832903ba06cc4d88007022e00ac23a8ad50d1e027429c84ff18ee127c0db826d1aa906ce17f877b13ce25cc11281dd03ae0b4c3b6836d08a6027429c415f92420b9401a88b106920bfc34e815f136227e427584d704ce25620afc92105ca00d4458834905fe1e044ef877b13ce1a7409186e5000e06ac08b899109da11a456784eb12b217a4092c99108d213b456a81f90d1e02744d186d9093e163c5bc4123924200d4458898501fa2614490812305ca00d445880f906920bfc4e388170d3a266444789851242048c1728035116203e41a482ff0ef61e4c4f381b3049612ac14e89b10d7e1a840038357066e0a9c691815f02c2049214ec225071a25ca14dc4d90a7106ce0d989b10dea2614490803511620a6c07e888e8537248409182e5130a00d445881dd06520d2407c893b05fe045c4e38475102e0a6a124c9a906fa09245a2429b951a256214bc2bd084106ce4c281b309b600d445885291242048c34e8349051303e43e14267886a26420d9c98502461a7449080351162035c68189c7102e2a344ac84351331048e4c289070006223c4908035116203f60998a2915d5035e01a83491161033e09f89908127168c383403581ae033c4478123135e0da407e8059080e28ac5f68b17072a24844d182d30eda276449681af036e25640cc80350a7610ec04940fd81fa25aa091cb1301fb035c067888f01fa261427181331456174c490834713f22e4a07ecab3135e03f4067888f02661be420981b31322135c1bd89071596327a07ec37d1409035e1c98289135e0da41338921019e223c07e898509c604cc191890702fe035c4d88b3712da1afc20386df162e18544d180d312b2048c4c884bd0a72119c27d80ad17320ae415e83470016179a091c0f505ba118462388110cea164428440d7851226bc1b482671242033c44780fd130a138c191890705ba26a41bf8123162e035c4d1808b001a0d1c053412386d2138c099893f10ca147c20385570a862e542fd81cd0246268a06bc6df162e06640cd80d7022205f45d58cdc8513099c49080cf111e03f44c280f5026628a44f9426786b603f44c28133019e223c65989af07220dcc1c98375035225b420386df162e18544d180d312b201dc22b80cb09fe14ec04584bd19ba15da07ec0fd065a0d6c4c7418d996626ba07ec47701fa0394347828706d22dd45cc826681fb2484191890705ba033c44789af069603f407182ff0ef6279c37c8b13082601640d98aa7132103f64d786f9135e0e2c02c841312420634006834b019e223c0cd8197162606cc4c884d7007200444ac834113461a4407e80a3017a357429d84a70dd6113456680df088d00e625084ff007210dc05e8092836713b42228538831b0d9437c841300b2066c04580fc819f0ca406786f9135e0da40c680cf819e000c48382dd01c606cc1a28369071a0bfc4d7877b13ce25cc58541b3836626bc1128b128367033c00181cf0266041c4c28407044a1fac6c38b170dbe06cc4ec89a30c2a11d41068a7312b1033e0e780cf135e0da414484071b0e065c0d7876c8513033c4d78369031b08944b640cf819e00344ec8365163d033e37c83510006241c36281cf019e132c0eb84d911be2644589822505120a5c4d1869303190a5e11288df12b2000c48382dd071a26a40398b6b04ca09bc08b8229096e1662144c2dd0f45033e0e78291019e05520c8c9af01fb26a458940cf8006241c16e8117027605fc49f886503220d141b4836506b626bc0068921052e1e244e38795104e0bf40fd820b05fe1ae419a833704ee0a2406786d101fa34ec291852d0d4d0a5e0018823120d06460e78190831b25642d2834506ca) (ReplayFast.packedGroup 6 0x188c2b584cb0532262404e894b10b613fc1ae82f7085e24940588c7905be1e043058cb90e32277c28a804f0be90a6626584df099e25743ce8994809f132c19281dd0496013c2fc83170f3a0d744ca8925099e0b7c4c484630796027434788e70452191427f854d074a0fcc200429193621a540768941138e205c3c089df136216244ae834f03fe04cc4b686b50896135c4c48995013a1a3c42d8c8308d218540f889a680cf1c0c03342758dba07345b64085858e07fc042425f80b2002212cc43f059d086644889931a6e248a058c183040e1972004c0b1115a22c419d88170e9e20845088009114e09645a186f7068a086212cc8b1085222cc37e82d10012252c4534219860622ca058c5b31162002445386910676208450888150de61bf445a854b06322d4c1ba80b1068a2d4444d837b05be226417f80e304322fdc45481d717a221c20f7c1ef0521092614c825f012508662a583f883c7059410c40f18afe01e412c80cd1359002600485b281b31b3c5ae40658c2a334a004c8b10e0a0dd444d82df026600241a2847705a20cec06c8821113228440328aab0bfa0bfc45a889501c609d408b8b6b1351002644d82490d1a22b4004889501e222c2004c2df067620845088d73102a279c0998207043e0bf4180887103c6002416a88b5000e0cb216ac37b04ea22620f1c8170e9e20545c281e30d7e22641bd88b4801304cc16f833b102a081c40b874f10422844180847f05aa03ac6848d7308220022196c31b1131002619d88170e9e20543c989e7116a00241bd8a6f11310b5636088388013227441b82d5001109d619d881513ce0c42004c89d106e00245d3827485ab19a436182d50b61078e40b874f102a2e14115832f03c509d645a889d106e278c1d7866a84930924458406585ca019444e8837068e0cec40a882113ce1e4c50886a106ae09d45008d3d1a5e09cc5c48d228493092444d4319962e073464b84f516a1092638286db0dba22c412486fd0d8a13d41ac83470371092636286fd09ea0d640e6860b06f606e445680f1006a226444a88a905ca080c46041fb887613fa073c6f7001501962d983611136039c06c80651131039e006831881b30d1c16f84770676208450885fd146a000c44a4065916211dc1b0889b05be0c6400683470676208450885fd146a22541948837102a1e4c69e82fd03f6227469780e703e62d6c40f87b113ce0c1c34c86f3116a1bf40ee832d04d6228426f806516a231ac1e6800f0491019637f87230a0e0364398844f08b60ea41f680af00c90d8618c835d11621a346c881cd192e0ddc5a8431991620c6444a80f10e0a0dd444d4319915a0c6444c833b1042205c3b5874f040e012432d827a863322b418c8871063628543a7881706750c6e1928a0d06350c6612588ad0d32138c35a88170e9e209407a831917e90d7e15e81c885870edc161435b9ad62572014ca110e9e00a21a5c2dd120d06ee0ff81bb069e139a1a0c00b119d07d62d181f50c250cb6346863710090a1e34e8d5881e70ed40798aba80730a1c01c400d94ce003203ec07d00190c9e241800c842b0854006431d892e0032185c48d0019086610c800c85ef0a1c66e40e5850e039216dc287090107560ea800c84bb0a1c12e42818502003216bc287189d0b4e3a4800c859f344400642cd8f7e003214cc29900190b2e676800c857f0fc400642b995de003215ac2cd00190aae2c1800c854f0a1c2c34017850e005a150c7c500190a7e2e3800c853b1abc0064295975e0032148c28705690a3e6b2800c8127024c006427f9a26003213ecc810019099e526800c84c30d84006425393a20032110cce90019087665b800c842f319c006421193ba0032100c2cf001907e657c800c8117022c00640898112003204ac287012907d613f800c83d30a1c32141c7852a00320dcc635001906de319800c83670a1c320408d811a00320c8c27d001906361b5800c82cb0b4c006408f811e00320afc63b0019054631e800c824b0a1c1104123853e003208cc28706d9037631c800c81af085c00640d38422003205cc21d0019026e16b800c80c70d94006405b86be003201ac6ab0af1008634e822f089620544f388210ed627a402484e3004200d412988eb0556016c1858cc8806b08bc08c820103ea1c0c3d38b97061a175408e83d68043018c664400b8042002c1ba896c801700841b7890705ba03744478035116203b434e80d7135e0d740dc898509c6026c1b881a905820b640698d750dbe1a3428f89a3001625646b583ad14a9002e4c280dd111e1a74005857f00ee115c06587d707f6048c05c40d381ba223c06b89af004206e44c284e306de241c01a88b101a613d464987e71731034e30a802100160dbc48382dd01ba223c34e80d7135e0d7436e8b170cf219dc4d1816501a625642bf865505d2048e4c883d3079d037601080dd0319002e06b89af0016223c06ec7eb0041002e00589af01af32cc01040cf93ce0c32005c00b1362026e1ba802080171a64010893f00161a3c34689851346112c1b788151042241c4f38a1105ba3424036c80f0351002e37a802106de241c1ae803511621b6c36e861509ea324c5cc834f001500860368021120e1bd41bd89b0804304cc0368921006a22c4092806d12de033c036896d111e026c1128367001a048c34781330042)) (q (ReplayFast.packedGroup 6 0xfd41614125802a0912083c0d518f501b6168829504b20fac36e406380e6035463e406182ca0b441ca4053820e002201cc063001100ce01982dd0266251c4368039112626c402985a51886049407a84e30896087c58d88151042205c0f9820d041e234c4f38a1113ae059404c895d00c219e433b813105f20dc4130865700da29fc2bf884c8263018433d803305ba00e444989b100a604cc092821f01ea138c225881713ae1d3c43689471042284430b88470b5202644ae820d102a27a44f3820f03fa25b40048281124a14d455388230e56265408b8231097a17a2030c05300660b7401c88930266049410f820d18860b444b6829500c21b72092c12504a62622092c9b10d2a00e444989b100a6188c106898912da00cc16e868f013a04ac2b589ff09ae1e044ca89df01cb11a40f8405392da00e444989b1006604cc4d38695001a014c4c4812b01ca216c00486310c6e03b463c89db07ea271c49989ce80a700e444989b10d2a269c0298d91162e249403ec36901fa0022029c0391126138c07a89b10d2a269c006896d0a3e33641a78624807300e403e8989196226cc09888d3006604944d3805303720b4414a86df0cf6147c4b68cd901f2243458d899509be257456d80f91636132c16e81330ef6279c59685e9038f045c1884125807232c400689b280a701f44c48053001203e401c8cb1136604c446980331636132c26d84cf132a0b440ee812518f205442bd412589ea08da029c039196226cc03e89890262234c099818d043a1e144d386dd0dbe081c33c867d0c2a05445398c7912ba25b425c81dd117a14e422b851908a2065c0cc80ad10d6071c5ef4039996226cc0298345069e002409289a700722c5a092c053068e24941a78cb1136604c446981ff026601f44c489b10c4629cc4ae896d0012073c25c8cd909fe115c0d44053824a014c4d3412580fa262409888d303fe00cc16e82fd138e205c0b4895d0f021c6465889b3060e1e1c2678995047e213a029c07d131204c446981ff00660b7417e89c7102e05a44ae878113be1c642d288ab0f9212e4267899503ba014c29c84ff1362097423384fb0876115c31182510b5e167c1ed80ad18f208a42c6833c80a701f44c4813111a6271c40b816912ba12e43c0875d13be1c643bd89e7196226cc01984f5087e31e4596859f07b602a44d8862301a20b1c12883a715ea08a4029840107fa191450d407d92da00cc09888d300fa269c65889b308ee094c09589f70f02277c38c87c909960494103868f013a216c0ee861509fe07c4068842f0d0a1a2423583a718f2128430781091362255c3aa825084a732c44d9868f05a20afa03eccb113661a3c03e834504e901f665889b30d1e04c4469803305ba01f455589c7102e094c4ae8d770f8e132c26a809d132a216c136863103ba08dc55842538262234c019807d15561e0438c8cb113661a3c27e83c1029a094c318863718f1094e0198415047f08bc12889b080fb32c44d9868f01ba01f44ae84fd07820c8412982cb12ae095c3ef407d996226cc06e803300fa216c4e388170f8d01f6658813111a611dc01982dd00f904c60988c42832b0f1439f413f8d220f041de810108da2f5a098c24b068204fc4c4823f134e0654019813303ba0ca4098877b138e279c40b8a8b12ba18bc23a413f847e269c0ca803305ba02740eb829100f2252c42d81dd06520b4417d82f70a72056409f877c8523269c01982dd05222084508894b05a20d144ff429192ba04cc35a84d510b908fe0ca8033026608fc14880dd0c6218dc63c829903ae11ac1fa8bf715da25740718009069e276c4e3881703ba1ad429c84d509f6265214cc2910c6e08fc346819500660c1c0998989162e0d1419483690012340c4e388171516257403c85f1097210ac6318298859f0d3c681429980f20a64194842b162e0da4089429983ba0ca427f80d500e601e422d4291847e2a12078c4f70b3e03c211fc68d032a00cc28f8cd9013a13d421f898918f203e4318859b047e340c1a281cc847f26240ca8783138e27d440b8d1b132a08fc2f882b10b8a084c3ef812903ba0ca423a423f931225745f98a8d0b3106561258086826300cc3f589251ae605946c388af001104ae1a780e5001100e60e68784806700e401980878dfa0d02041c8670b32090c05085150c321cf411f404f8826002201cc039009e249401988d312162b24400800300120d14168889306822bac3c089c713be205c0418989013a1a3c42d8615010e269c106856b03e2135c4444087826618c431b8c7907ea0d6a041c90b0066234c0018d4f1125013e1b7890a807300cc34a83408067242c019836f124900ce4b6803305be310c09982d1063600344a58893134e2624103821e806725b4027800903fe04cc0198893136200e44c4869506d2336410f844b0dbe2c5c33888170c2a1f744d34059836214ea01cc9b115661a52019c04f0012016412583250262262408384130066075c04183330072021c09585770a320652098c04f03fe310c192800902660da466c86df062e2c5c30a895d14e6269a027c9b10522224c34a896d069e05fc02782991312075c0984299826603e414c89f9128104c6346809d10b6239c6988d910c6e18c43ef8925003628d423583f50262271c551895d132a205c2b2404f83ba0b1c1a781ff134e) (ReplayFast.packedGroup 6 0x234082819a804b003c60582ad18990016468895b134a17c400280250dfa00c2012c0a111a2256c2f8805f13262244358847b04922422002c9a5014223444ad85f1045208f412189090166264c00280f11122047406789870d2217bc1e0873d00d2096c202895707de038c01240f1800a090c484869d045217c409f8079130e133c35a881513ce0c3408b8031130e2cf40e7832902b100160028243121208a4448811d019e261c37e8010819f224434e80ce8167269405986fd097902ce121890901e22244050823d01660f6c34e822900d217a44c38117019f112c0678814816719ec23882b1074501a62f7825b186d009634e84d7023a0c343c787470f12275c4e382dd12b626940a1840b028207cc01280b314b601a44c3872508c22a74385879e81e30654078403180f200c448484b90652078c0ee842b08ea0354071811708fa08a411e830d101a1e2408289c7144d11f64828c0b0426203223dc2df05ba248c1b7890885670acc0ba43638d1e100c1b186dc85670acc0cd4467893a317a22ec33b00810ece62984cf132505260a483b3007d114e4e687e91821114634d846114ad113619d83d30065074619d83d303a1111e1728248888b2ea426f887e888323440248908886f0dfc1be80ac886b168458644318d1e2fba216c36906ae1b7a0bec329039e0e52004c0090246088c0be442986d20ff436f442786d21b7a185c46909da0f4c19d830b11b50c060458198812f271c4eb80970601108e53080f50eee2d6c10286730e2212243858bb4884314c4486434383ae014c02784a2812707d42ec80928573014c56b427d8216255a02bc20700ae30aa0bcc41f04fa06bc0bc423389e61d020dec2330379064619e874082eb014c02784a080b7016c0c882b902ea0d0a037c06f020a056a20ac0a907e200cc200833b07b9104e03b84570116032a208c45701950a5e14b8032838b14e406381c50159064e1ce819a82ff05fc2a4411982fe0462089c17f022502560bf809482f305fc0bc417b82fe05ea0bbc17f02ed043e0bf810e8013064c0044199833200220cbc197001106360c68008838b07140044407880e0022207c4410011103627c80088387070c004408b81160022046c08d0011041608280088217042c004418f831e00220e9c1d30011073e0e7800888071554004436386c600221b4c369001103fe07f80088207040c004408f811e00221ffc55300110ff62ab800882eb05d4004416f82de00220b9c173001105c60b8800887f71b9432b43f98dca15da019c6ef00650fce229803287e3178c019437f86fe00ca1bec37d00650e161c2803287db15c401943eb8bca00ca1bac37500650dee1bd803287d31bac01943e58dda00ca1ebc5df00650f4e3558032861713bc50e40998266026201fc34d007d08ee23d823a82930d340a44081869a0202143c4d70615092626b828681a7034c12443cf8c621032038c00300e10b6e33c82da879b1a8c21343cb86a215ba133c46d04cd02161a78084862f0c9418b40d18c460342184c667061102d600580b4878b1a646b543bd8d1a21ba098c69102610ae617982b8877712e43ce43b58b360eea1adc5a506b50ebe34788e6819b167c06643ab85a233c21d4c00b142d0cbe275832e873b02f4218439997320b4436f423f813a08fa1c4c13305f2135c4fc43818c6228ca1bbc6dd12961b6c0dc823e856b03b435a89c9144d04fe190813e8553047c646425792ae095a0c0c2a90c09035e0c08008808f11340194045808a011c18688408113028c15a808901ae048a02dc05b00110dce08b80e312750db609986b905be2e1a19dc445006508964d182250dca1402112c22500650c9e2728d76857b03b44a041f986ea117201ac45d13020cec16e869d06da002401a898d099e1ad46bb8821031a284417f80e3196a07e44d4403593020db4004833b05ba0c1c1258035088a0af40c08539099613646bb832b031a0c9a1b6c69d1a06271c40b86b515160db219dc9a3080e027421f84f50012260460b8d0307ce1dec4c689e70a022cb419d436d92aa133c21a898c86d70d1436f8407069e00221b3c46b03ae13cc25141db8972076a0cdc19b0011076e03a81db02b50d861a3836086cb1a8449b88ae86c327dc49b86a083d707ac309435b992626ba1acc35d090e36421abc543001108de11b8008867b1504004425990b618dc3188258865f0cbc2c5803280532084014881686671a442218760865f13ac27484cb065e11141998ba90fb2005419d833d09e6110c672433d818e26a219dc5e300690cce2748435065f13a4265813b1256100c26b831909d2027439c429b89f60a6a196cba901da1ad44108a11065a2504462432d869e2c0c3bb431989c61eba181c8fd0256276a0d3ca290eed051e0d3814707f204da0e4c1c909b228ea17ec9f905f10bee1018ca885ab23f447b88b91a960b0e26f8d76857f03e44ed89c915190a6649b8d048523092c140c8fd11fe352c58788c084eb243447f427389b219ec33b84670e7500fe19a8bd904e600fa12ec81b09be339212cc09d03ae1a3c5f34253841a1a6c26b8611108a087c095423f8d8a147c27a83591026243411f42458d32279211fc4f5087e259211bc17f07c908c64d780231309087637c8ca4841f1bdc1a041fd856a035c0a241f188d213bc63f41318782)))) (q (q (q (ReplayFast.packedGroup 6 0x1f244ef84cb020e261c4d78175074e0342033c20f00aa007c34e8375086e02bc022c2030c520c1c16e8adf07960d443bd87810d8e309402b89e70f26277c5c38337084a011453788230c3a0684285872880ab007c04f88d102fe019c02a40cf827a033c29c413d8676011c4c984d512b62d0422181fa80cf05fc10381dd128621a434e837506fe10dc1be89230162080405783490ef61e0c3c087c913ce1c2438c8a6f14fe208c1158117020e261c185899309aa048408f895b00ce06fc22b80c501ee15cc6ad80ca820f132c0ae84cf12b6264c19d858080ab007c4688207060e01544c381dd06fe10dc0a38201011608dc083843912b60eb426f8ca907e205ba083c51f0676123c4c980cb099e01d464e8450813f083c083801f0dee009e34e8375086e02bc1a982dd0162060c3bd87810d720db44f387930e32277c19b83351a0229fc4118a6f02c206840f0809f045a04f43b98af504f2009c0fe428588ae15ca083c30700aa041a0a3c03904be0dd41bf843706fa080407f8394820f1bdc01c825f060e0dd41bf843706fa08041ca832b046203fe045819b060203fc0a78acd0389036e276833b0616051c29c40c18182041a02ac25f00720154195807d07290156027825f03ae014c02a817509fe065c1fb80da83d30c940f44261808e14ea12dc0790972300c23a4225841a11520fec61b176507e62718065840e09344108a7b142201920e5c33b089a0d7c29c417f816e22420b7c51f08a211344c9415d840e0eb426f81690e3a1e1a0a9c3d70829036e29c81530676036a08dc1330b9e0cbc4fc407d86fe080202dc0e3032d015602781d700a60aca00fc01f12d2269201bc60d0c16195201ac2f300b5007e0e589a30de605fc01b835d06d20b4400f888b006a260416c82f700fa0e244c68469089a182c02a407d82660cbc15a4035803e222c01b835d00fa247200fc17f006e1b5c01a80030652077400f898103ae0ebc29c833b18fa10da00fc0350006240c0ee8329006e0d7448e82df02fe0b4417b8369068a04cc49c847701f20b246818313182e1e0c4e385250a5e17ec30589f5102e0a342268a8b0f4226344aa8a3f00f2237c25c83b901aa007c0894037806e00d411288011206222c099894b10c22602088c4bd00db0cec38b403783f200d4400890305ba0894445817f1272217c0dc8151182e10c427a806d130232d433d84e30866011c088851d13b60dd421b815d0ef61e0c49d891d015e00dc3c989f502361c4c31083368223011c28e8b6906ea10dc1be891d03be0d240b9808b03360444007c00f050a07f201ac133119605bc12d8b0306d6222c0d38981006a13a46b4878710420b7c508891d057a0d8a01ac9a3006a0ab20d3c133034d00d64d188cb06d6222c12d8b0302de05fc16e803515a2098419784d708c6263411786f307b607421b5c36b0396096c465839d06ba247451b87810eba2c0c0b782df0f0e132c0bf86d70c2a077427f853913460bdc227842f058e118c3798661182e08a4117833b0c8a18341eb8ca108010e76465825b160605bc0bf826106d7240c15589a284c32b4413084db0dfa26042188c9284c3252c01a425b82de05fc09982d116aa06e40a88c170862260412d888b196a112c4108a1113b60ab212dc2d102fe06e40a88c1708622d540b788cb0636240c37e803482df05bc0fcc34703f224720b7c16f120605fc1558b5482df04cc1a2817f0372054460b8431130205bc12d844b1042284409d846f16aa0c1c19586fd02fe06e40a88c1709ea07e417c8b6904be08041ca425b82fe06e40a88c1716aa222c37e822389ea077414d416f868a05fc0dc8151182e10c44c08b550266263426786b502de0ab416e8d5682df05fc5aa888b0dfa0d140bf81b902a2305c5aa84f500da077433d81f9123a0d2437980470a3a14e429d816f09720e74100819b029e0e520dac22f04a105fe0bf81cb10b505fe099898102fe0e8c0e581dd07fe088c11287eb00060ca436a891d120622bc3bd89c713ce205c5458955097201e423a853901aa045c0da8139000e0cea111c98103960ffc07c83a302fe19f44658223134626041a282d106ba00d448e890305be0c946bb8463099e08a4518898c8447072c46583a30dbe147c111836b006a0c4c48182df06de2472111c3a302fe072c4c088cb0dbe0f9c4c6827307fe19f412d831b0402240c01a8349123a05e411182608747268c37e83a307ff101c21343a39302222c1d186df06ba03f448e43a387460d2448e83ef8de60dd21d1c88b0a3e26042718cb50c4905fe4c0825b083e105c6ba82950db61b6448e834706d2147c0bf82df01f20c4c07e888a8627260409981dd05fe1e0c4e389f5102e346c4c68a8b12aa0eec4818035119624ec194811708e9096e18989810d1e096c60b85510db10c4e12d8c170866072c214857b068a0d7448e82c905b30dec48142c9887e04cc68189c7102e03f435a888b0996137c0ee81fb12a9096e0e5842d09ea216c4d186df13020d7448e825b055b240c155c6f306f5096e09988af138e205c379804708f1023e1ff808f0335090e34e84d7023a1ad44f7831283d30aac0e987fc832b077c3a1414385b210da0a0c4d908b90416379800a81e301cc21b40cf89e60b22059c3d707e207ac200406981420f5c45181e907e20ba422683dc8063) (ReplayFast.packedGroup 6 0x1bf40134085816a241a03fc18d0db61b741ab8b9880c3136c07c8529191e0932025c403153d010637c8027810a0104033838f004e0184025809d010a0104033801f05a20d140058437027a15aa030c027010a0104025801f0016019c168835d068a10dc06980e0809701040428027016e000c0ee804b03ae216c04e84ff085e14e41f9833b04b6011422d404b804e007c042804106fa10dc1bf80b70fd6019c1b4818303ba018400183450016012c11183d3067613640e4844d0396201c07186d5017a2a5a025c62303ba000c022825b0096132c3f388fd044a23da033c195086d016613d801e8083007c013805906ba0da40c182d1068a02141bd837f086e0df41c7838d0266010403f833b00ce330203fc01f0132216c04e8615027a094c21e404186ba0b441a280b700fe0cec26c84390082072c061809d02b2056c1b982d480ff02dc03f81d7013a0ebc27f81390186056203fc2d1068a01fc1a088c5118e133c2b5407f86ba0da40c182d1023a0b9405b8345040601fc14281070f0e0574503407f823a02dc09981830a3e02c4486807e80b3009c1ba843703be02141ca80c90176016404d801f03060d341bd894b0266022404c833b008212f4196409986320474223843c811303240ef8027016e050401380b70136007c0ef8085023a02640604059880e066c02c8198810b0e2c04280271296022419480b7003e0dd41c980a70dbe038419d844d0a76182c07940e18016188c09983190d6a20845088d7304a62462053c43706ea0214013894b01120ca405b800b003e101c0c1834d014e034e19d80670ad502f60c283f0814f0c642b54089804e021419480b7003e0b444a5808906760dd41bf843706fa0e4c05386df018e14ec0dc84cb017a003c065818302663302065c3011706066a053c375065202dc203818302660a1c660408985a2252c19480b706460dd41bf8437072604dc0658183021e047c053832905a2252c1ba84370726032c087832306fe04dc27a817b047e0ddc0dc867d0cf6022407080d30839047e21b837f06ea0b4402383e907ca05ec08f86df02a206e4169844712c9047e168843f023e19f433d86d301c2022411f81f50839032e2038063014f031c232853a810b0dec042409989961f9a042c32b004e0e2c4a58393086e0dd400f8085019610e4053822309b211340e58807080e060c1a682d501320b941f888c304ba35da053c085004e0e2c4a58375014e0476140834711e5029e21b80cb08720f7401385f9010a0e2c4a5839306ea007c04c83d705b60ba41f8811d014e060a08ec40707fe14ec079c6b70365032e0428133004e0e2c4a5839107260df421b837f06ea007c19d83e907ca03cc2038183069a032c14040f39296007c36e8679050a0a4c04c88b911fa0bec47b4099813203cc4f0898481e702644f080b4813324843b388ba810b009c1c5894b07220e4c1be843706fe0dd400f8099030603cc21c8085023a088c1e984d9089a072c4038041017a047c33d86d3097e0b3400a85dd02a5047e14a8a96823b252c0534085810a23f447b834902b9029e09982e5014e041e462897d129e081c1a4883a814f029c35a8a8b140d03ce4a5833b008e03cc47e82d3148e09d2079c94b0266060c065c0f301630b9409d80af118a25f4429892f01620d243bd87830f92279c38484cb09aa0c441878a6f129e047c09081bf018a115c11680cb09fe03dc6ad40f3830604cc03f84cf0d6a029e4108a11115d01fe0c182e5026604ec05788c710ae02c4103834901f21dec3c187870e2a24ec4f387090996254453780c508ae032c27f807f0a3e062c0cf81be8133101c07f402786f6007c01380f30132029c21b8195068a0dfc1be837512121a74083833b0056224403382fc805713640e483730055041e0ef8909132606ac0bf825b028e256c5058986814f10dc0ca834503be0df41ba89090756029c08e84cb008a0cec0b7409981e6242407980270652224400f869d06ea10dc1c98923023a026417c8349138e06ac40b89931ad60cec083895a823b248c4488d73125a1dec4ad89e708ae086419d83d881330e441c58393086e03cc01382dd0652224400f869d128621a4005824913260cec0b0806708ae1ad44ad88151042205c4f38a1113ae0c4404c811c82df13640e4818f03890586045853b0196103c1318123028a183c31f414783be075c022413d8996246c197404b83be221c025804481e7039c013406381160c040d8819a80ab13cc2358233175a05dc28e40458652018a013c37b00aa009c468801f1212011434e894306ea10dc49180af00ce0b9435a8249102a205c4c989e713ae1d3c3968311041203cc08ec1170616261a022c9090d3a158419d899309ae047435a881513ce089c4df4027841e009c00f86f706ea0dec21b80af120e1a740224027804e083a083c4bd0b01009e02a86f706f6009a04fc305138e205c04f824c81a30b7404f8786804f009c00f409f89ae2642013c43703be0dfc10083750276081c6a5832b072a0d1401c8787004e135c033833b11fd019e2658581065d015602a806706f62422042c37b1171019e02a837b1611015603389af00ce0dd449182e5086e02bc02a817f013e0d5400f88d1128621a4311820308a610243cb8775066a021413b803e813f007c4688375086e248c51b82d70f02)) (q (ReplayFast.packedGroup 6 0xfd40004155835a00020a8c3b50001052e1588000829307940004143849e00020a0c599000104f641a800081430284000413b877a000209cc5f7000104de3548000825f12a400041278bde0002092c6530001047e48a8000821f17b4000410b9b220002083c28f000101ae035800081f709fc00040f397e60002077c267000103ae635800081cb2ac400040e195860002069cc07000103365c58000819320bc00040c58e7a0002061c1b70001030631880008177172400040b58b7a0002055c213000102a610d80008137001c1dc409982be0002046c6370001021e2e080008103170c000407d8b960002038c5cd000101a62cd800080cb1a34000405f877e000202dc3c1000101662f8800080871a44000404180021454358832300e100de000813f0142166439e8691068600dc340895707ba08f435440378002167c278832900a6073c055815514761db409482410d9500d600080a10d22172c4518ab10166176c0a94031800207740eb869100a600e402781970062282401a8acd12c614f200fc0010d22011c279846b024d002600080a10d2217241e38068800f1694000c04100fa019400486f100be26bc021805f000e097c000803900b2002434b801f080e1b7c1d480370c2a2e64539822312b2264425c84cf0a722c6c28c805a8087007c02c817f013201640bf84e300121a5c35a881710421c7c0038943003e081c00486970002138c3bc80f5043e069c021809a800f01f4003806583460022003c0b5000e002434b801f02fe138c07780590896205c032820715b10196003817f00121a5c02c801f0896208450880ef09c6000428f805f19a603f430a81d50dbe26ba003c0b5003e016400080090de603e410380650e2a147c4ac890d000e00dc48483bb132500de18d8906800f03e400f8adb01821dec4f389af09720004004801f05a213d4494899117320a542cf83db019a00dc33e84c502f2045c003818280cb007c00080f9135e0b4403286df099e2e64111899080fb0024378805f000226bc168809d08620ce201ac035033612840cb808d02e20e7a02fc6f30011016600480578de60d0201fc1030216203201bc67b0db500a61fe802880030024379800080670d7454f402d8caa00dc02f82bb07f5000600486f1000202a41a7801f041a0104004869702fe0adc3c089c713be205c4d783410d6a021c42d84d70d1e027430a80e51321000600486f1008200240ee80a9069e007c106800b135e0d040008325005a25640ae89850d1e075c04e8163029614e41fc84c7025e049412a402d862e0eec1ae899103060b7c3c384cf130a027414287fc800301041a081dd01520d3c00f89070f92132c000895902ba13544c289910d1e02740c440018682007c054834f120e2aac3c089df0c3a297c3bd879305ba010449f8865041a00240198001130a216c19886150306102402b8b5f029100061a0801f01520d3c555878113be18743c189f50ef61f2426582dd008224fc43280f9099e26442cf83db00fa1854315823b0002060c1ae80590dbe0e9c2454001803e18ac3c989e705ba083400486bf000e296401f8081033a169c000802c80fb007c1a080a9069e1f24267899107b6167c555878113be187452f877b0f26279c26582dd008224fc432820d0812015c5af83a7076200fc0c1835d00b201f449483cf045229fa02cc35d1aea1b7c33d827306e212fc247870e8067007c02c80330c2a216a05ac6f1001102a600486f1003e0d0402080a9135e0da44a5808681530d0402089af06d2101c1ff807d1296261203ec6150496007c10680090d2e11dc5398959062e15cc1428907006610ec0d981a912420d1c1b087c90452133c1e7899080831bd40044027807201f405d40098082002200ec3d701520fc41ef400980120074652802681130dfc1be8823018a1af200ec68f003a0b4421886db01122e62004c009003e02d4013820700c20bb2060c0f918462b6a004c0270012329204dc2df10a23462042c80f086d01fe01c81e8809700e40b2817c8013009c00480b505da007c04c82a28013009c37e81cf003e02d4125801d0072009c4c2807f10ca0ea426d824d00ca205c07180fb01d6275c3a782eb08fe12141d8804b0da60d5c004404b90ca0e6436f85070c2a1c042d74009803a00e41ba837f086e08040458008806702144c2402986ae206a00ec01d043a009a00ec01f041a04cc013804b069e007437e834110ca223c0308d69037600a200ec04b069e026c00f820d07ae009c05a824b00c21bf44c2868f003a185436c8d7515c6060c05483f105be0dec1bf8033064e02cc13883db12b1007634783d70c22132c26984e5132225644258469019a0f6c483841905ba00741d28057086a0e9c2008bfd07e22b8a05ec8c5000623f2043c88f01322612025c0270dfa0da40258985004e021c26d824d1042284451b8375124102ee1ca81d3086d02d604380268137009c37e809b06820dec013834f188a341c00f409b804e1bf404d8027003e0dec48380bb016a0da402589848177163c106834b0176132c26d84d3188a08e44688987132608bc1e98469072e1d943bd87e50f6e27dc1458b708177083434c82450d6a1e1c3148821051623446b18908808b000c0ec804481630da40a1817c814f0f5c23783ed07b6132204dc0890015026607a81f88113) (ReplayFast.packedGroup 6 0xda031c25f009614e2030c14f0325012e01c825f00c610da01bc1eb0039003e02f810500620f5c030800702660dd4005800f0652012c6a586f7130e242401b892315160d1c40a882113ce284417f80e303920f745998136801f017c082800b06ea01840038133001e1bdc4c3817f006e248c545834713922e4a007c05f06ea00c406b800702ca066c01c808106fe10dc04c80c301160514007833f081a032a038c165082610da030c3e30496002c37b800480bf0874006800700121bf44c2834103fe0182004c0650d8a0da436e86db06ae002200dc12f0142049432a810f02ea0fc4114830d022e029c049801b00be01c201bc24b000a002a018c3d707d600da016c02d00610206003819b02ca02040c4402d814204bc01640818986048a018c59f014204bc1ed88590271001e01880070102021c0d682ef0101021e28a8007008611ac29f8aa302be0bc420d8109033d02060188007010e02040eb81dd0147037c0d640818062020404383d7014a028c1ba804308ee02840958d4b01720f74058808d01822a5c235853f050602d41c3843501a102c61eb80310086028436c8bd5016202cc2a88d4281730204018800700b613f40978127028605440a682a6814700c40408007014204fc0a080c501450296018808707ae001c02180a109e22bdc05280b1011a030454b853f07da282415c8ae906fe05da058c3d7010200c402180a10db22f5436d8551152e0fc40f78612814b021c1ba40a3816204ec22c80950a9e10da043c031000e010c04386f5013a075c0cb894b10b607740d684ff05360d140608233029a31dc1ee80e3016a02941fd83e10452352c17f877b0de6279c48386a11241021e018835d02cd020600680318062015603d837a806f090409e403180f6087402a8031006e001c0ee81d7010224244d788d1124607fc1a38a3715a21e04067871904a208a400ec153025e0072040cd4b06a2020437b890702660d044ac80331aee1dec26a89e71322071c185408182ba049c30a81f3114a273441580810a3e1b4435c8c248103001c033c285086d00de003803706520464033405580f60dd201ac13317d22b7a019c90715560d02018c07b000e010c050803100aa075c01980b903ba037c0498185006a02040ba808704ae2032049c09901862d0202acca5006301ec0184033800e075c1eb8043014204fc0a080c5033600cc0c180bb012611ac02384f300aa147405181a508b614f2019c04301420504062819b02d60a7405d82f5073d00c600380330df2075c0ee803106a60dd406f86f702fa036a06fc04709e614e206dc921017225646a5800703ae04cc02180db138e205c35a84d50e7211a4185833b036204b40948055172a062c01a40db800e010c32e82ff03e6038c1b3803481a302841c38bc105d102e61eb8007014213f40978127010221640ba80b908d60e84041c10102d900ce00383290282066c0b280f104dd007e04680c11a85001e00f837b000d007e003807b01060a8c34b80db0dea02740cb894b065e042c1b486b51042284415e8aeb1175002637e81a8800f03941eb80430142001c004809d1296216c04680c100660da454b8047003e2ba40d780de80131bf400680fb08ee0374483400781ca034444889090d3a0b740db811b12b60cbc00389af0d6a20843b5810311a200240f98d5f03770d1c0b9400781a2224408d832f12121a7435a88211422001c0f9819b08160cac0768026800f0344448890902360cbc34e86b51042284400381b995d605ce1ba892282370344448890905ba0f5c05083e302ba04bc0938159023606a4002824b10b205cc1ed834f1326135c6bb41b781a23292072c07b0dea036c05b810701ca065e04e804302ba0564008814302f703045f341078de6241a072c32f08ee1bcc06ec3410256223206dc0dd03810346362807b01ca1be40838b0901b60d440f98adf0ef6279c050812f02221bdc068888e82e70044027825f09fe115c21b40e5820e1be403d819b02360cac0728026823704bc0ac8080820f2c2408381270df201ec06dc0e506a2010c02780db12562b440ff820e8013049c0a08008820f1be403d8127000e039637b802481bf037c0bb4007824e0f5c0508043009e009c06d832b07ba0504062816b000e0e1c11e839e810302e40ba819b07ae028402188590742041c04080e507e207ac00e40fb899626ec47a8469063e0672077c0430192129406183c28127075c050804300a60d0c02783670d12255c07780bb02f6024a018c1d700a6013c08f80308177010c05d80fb01c9040e0ff8bea80f71bc46554025920e046c44740078206010c0b5814101f603940b280a1018a00e419e8173032e070c0e9807b015a09041344001804a0002002c007000906ce003842283630ccc00041ad84b200020d5c359000106a61ad800083430e04000419f90520002041c083000104fe09f8000833b07c400041318262000205cc0b90001066e1bc80008333078c000418f800e0b9a0c6c3210001062e108800081bb0374000400d801a00020c4c29f00010616165800083070884000417d863a00020bdc217000105e610a800082eb0edc0004171855e00020b7c449000105b663f800082d70a840004019803200020b1cb17000104d609a800082c309ac000415f82da00020aec16b0001056e0e6800082b3))) (q (q (ReplayFast.packedGroup 6 0xc033806502b2004404e817b10b50026002800f001a06ac483834112420a6415e40078006002400686fd000a1a641a0888f1ada0af2001c005003e006400d8699128621a410e800706f624240168987003a000c07c8993135e234422084cf08c2191c12680bf121a205441084250a4a279c50886a719920aa4205402d800a0b740a488d1135e08bc016834f0b7100b60c68159097204c4049818512ae020c4064003800600ca00cc01b1122001c00f802d000a006c00f88910d32087400380191326135c35a8031904228440dc401f9956006e00f86f100361bdc0184033800a08740ee84b9000e000602c83290001007610e81dd0972001c19d8539100e00745914031800e00c44c284211321006e003821d0972016c0ac818d00321bdc0028699068221940bc899106a60dec0ff89070066012416e8771111a08bc3bd8035058a0a9409084ad07a21932000c07911be000400d401f8dee007c003898509c2223a018c21d005f12f400b401f800a007c028821d02b2016c003820f0de200bc22183530dee001441f888f13222e5426b80ed00d21ad44108a11057a0c140be81f3019100be10e801100b6001c0b7811f08da04340178585086d007e10e86f10033004400bc33b0b0210da003c21d000e006412f8017130e00c401b89af007a234400f83bb062e0dd44c98345124600fe2678156803f001446882c703fe12e4484822f05ba094458e876501c6007a01ec005006e0874003801700621a6425c825f00060164194807911be0dd4484806f01aa038c4918d4b135a0b5c05589db126e058201bc017195500c6002821d000e00644c384b904be0664655807f12121104322837500c6147c226818f099e1ef412680e3102a007e4f38088802f087400384b904be083c00b801f0de20d4437b8023050a14e419d83f3132202b4267838500432234483401f8cc6006625c8053009e047a00bc21d000e006425c86f10dee08c46598062800f001410e83e30d32007c43489431122001c46889af006207fc01084e301ea112c10f8821102e19cc17082e30ed6275c04b87bb0e16005a010c3e31122001c46880211212261c027817109ae09344108a11146e0dbc4914021800a250c434802105ba08bc4c38243009e05c2018c01f043a26bc00382ab000a2344484832b0061001e4488037135e001c4c3803d0556242201ec0050d32112c4108a111a560d1c1f78922800f013c0038135007d00de12f8cab00e1007e10e820f003e1bdc1a881ff111e069c331804300b60044027811f04da038c04f401f87c6007c37886f706f6001434c8865120e223c49f834b045e138c225821f102a208440b820503ee27a450889d7073603640d9401f803e198a018c115004d007e021805b0022013c09884a104fa127a00cc1cf0072010c02d84fd00a606340b683c9011e0644344846d1a86062c077401797e2026a003c13500b6010c0aa84a70152255a002c0050032000c003801f00620dbc00b831b06f60d3c0d1803705be015c0ff86f315ca1e1a01bc0f9122222ec0b483831041005e1928003000e04bc006801705de12e43fe807508ae076c202803d022500c6002801f05de003a00cc00506f6007c00c800705461bd40d180370de600a607e89208033007c032800500820a8c003800f06d22cc4006815b02c6325c099851f06ae00a435a88c301ea205c0ff8ad8802f019428a82f1002e057c09c8473003100b64c380fd02e5007e02a8004803b011c21c8436800b017c002802d000e0034018801f06ea012c033800f001a0f5c099806500d60b3c3bd89c713ce205c53f8a8b08961ad4114887f099e0074026895080d70034007834f1a9600c403383d700ca1b1400388c5130a253c6bb858909aa05fc4be8223089a0fc454b406780ca0234402404d84462a5a00fc05f000a00b401883d700ca04bc0a18375086e0df40ef8457009a091c65d81ed0272007c27a8260809b0f5c03280a1003a0f7c54b83e5009900c6007800d07ae019400380a1028200c409d82c106ea0dfc21b876d00da019c07980c1152e13d402386dd071601ac20d8473197a057a036c14b012a01dc20840678156034a016c05f000a00340038105005a041c00781a30de60d044ac82dd069e0b0a016c00d00ca001c01680671172038401b829080cf003c00381a30de60d04030c991069e07fc2678ad08097038416a40378de606aa00dc0d50225003e032840706d21b72002c05f000e0284099800f00f6001401b89871212234416e801b069e2aac6bb877b0996137c26789e712b6264c097806c803700dc4848007130e012c681877b138e279c40b86b5099e05a44c9801b12b5012e1a48172806f2c2401b835305ba1bdc681856d0ef6271c4f38817014226440b48959025e044201bc0070cc5001603d800f0266039c4848007130e092c00580051516208450888af02e5003e03d800f000e04cc02f8037009601844c3890912b6234416e84df037635da030c3510cc6083c37b81ff120e1fec4ac404b800e0284097804b130e242446889af05ba07fc163821f1122019c04083f1003a195411483b2809704bc00380a106a2198c10786f703fe0d2c48380330ef6279c0888934806f017c12f800706ea00e4013832b006e020402580630a7612e40304081881a103c11b8023103500de05083f10186) (ReplayFast.packedGroup 5 0x352c1be80f10496077400080090042242447b8003028e23fc05e8b250ac9008600283290d3200ac02284cb0f0e1ad40f988150a420992004c005065206541a280af0002003c004894312b624240158739028e13542b289870f0e2054230820b13ce08d44168186803f075c0514003800a019c00a81d106760f4c26c8a3b018e0a5c5a3800308ce03aa00dc00112b20d044838005045e01243228019089a2642005c0070022005c37b80010016006c1a8801f11ee22e401188ff09aa0082011c005000200540e8837505a9007e00d8341000a308c663401b920e00141ba8d4b00360d4c3628699068208bc0248b2d18721e243c686b9138e1e5439b89f3114a0cd404880e901ee07dc432818080370774013803906ea10dc1be80ff0046013c4c24019800a1a642b283d509aa20541e689e713d20c241874011802e0dec0028007003205fc000801700221a6400d801f01da1ad44108a1115d6289c1ba88f2803f001400d8007003205fc0008017001a256c01883c4803700140038699002e0004008801902fe003c434894312b624241ba8d4b078a20544f388210e3e248c5d88005086e021418780af037a017200cc6f7002e0dec0028001000e005c00886990682092c35a882114220cac00c83510696280200cc001004a009a008c005002a24ac0e88010802f001c02b801b0de21bcc0008959003226bc00781ab069e248416f8d7709aa137c4c880171309006e02b86f10de60004003817f065e006400d83150579006e003800f135d006600689ae802f088c0d64011865e111444240078dfa001a004c00502ca066c1948039086e01cc045826508be0512003c6f506f625bc00b800d00020d044ac8907069e139444640038076044a000c0090022001c001800d00020eec18b834506ba0aac1a08985132200fc4904001800a1a6400480110006003c0068019005e006c1a7800106ea007408e82cf0f02271c38c88170d6a133c0da88c6803b001447e82dd0ba22312000c005000e00240ee84b90022000c000800e8037241c1a0806113090066001800900221bcc002800f0356241c1a08985124208bc1b2400985de002437e80050006003434c8017069e261426d85290511005e03283690dba1b6c1ab80cc8013001c001800d0dfa001402d84fd029a11dc0c68065120e0d0406680490db201f406e864515c6134c0d0899103ce23e40ce400780120dec0018007016e000c00886f3001e06ac01489848013001434c8003000e02dc007801101da003400480170d6a20845088303005e0064070827505fe147c0858d4a8033003c513800c802f004426580170631002637980088023)) (q (ReplayFast.packedGroup 2 0x74419d83d309b212fc34188070d0a19ec2378d4301e6182c226400d8002001c00b801103ba002c0018909001a03841ba801f05a9002600281dd00020b74004800d001e0d3c00f801d057e254445f84cf1aed0026002895b11a2264c11780188007001c00b8011001600141948437032a0d141bf876d06ea) (ReplayFast.packedGroup 0 0xb837b000a001c00881dd002e000400a800b0036000c009800d0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2425680 : (runProg 6 (evenMask 217) (s2425680,get4 s2425680 0) p2425680).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h26 h28 h52 h58 h60 h64 h90 h95 h96 h120 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2425680 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,Z876,Z1868,(R u37 Z2712 37)⟩,⟨⟨Z261,Z3949,Z261,Z261⟩,Z1058,Z2132,(R u121 Z2937 121)⟩,⟨⟨Z470,Z4043,Z470,Z470⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z2270 u124 124),Z3318⟩,⟨⟨Z662,Z4134,Z662,Z662⟩,(R u95 Z1590 95),(R Z2482 u128 128),Z3568⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3864,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z912 u90 90),(R u101 (R Z1904 u69 69) 101),Z2765⟩,⟨⟨(R u71 Z319 71),Z3968,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1129,Z2165,(R u57 Z3012 57)⟩,⟨⟨Z512,(R Z4061 u120 120),Z512,Z512⟩,Z1391,Z2330,Z3341⟩,⟨⟨(R u7 Z716 7),Z4153,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2529 121),Z3632⟩⟩,⟨⟨⟨Z87,Z3905,Z87,Z87⟩,Z950,(R u37 (R u7 Z1971 7) 37),(R Z2802 u120 120)⟩,⟨⟨(R u71 Z366 71),Z3988,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1183,Z2218,(R u57 Z3123 57)⟩,⟨⟨(R Z569 u28 28),(R Z4096 u120 120),(R Z569 u28 28),(R Z569 u28 28)⟩,(R u95 Z1487 95),Z2362,Z3428⟩,⟨Z785,Z1752,Z2583,Z3707⟩⟩,⟨⟨⟨Z158,Z3928,Z158,Z158⟩,Z1005,(R u57 Z2067 57),(R Z2882 u52 52)⟩,⟨⟨Z436,Z4007,Z436,Z436⟩,(R u57 (R u26 Z1244 26) 57),Z2238,(R Z3209 u125 125)⟩,⟨⟨Z605,Z4115,Z605,Z605⟩,Z1535,Z2382,Z3503⟩,⟨(R u1 Z823 1),Z1817,Z2642,Z3757⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3830,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z880,(R u37 Z1875 37),Z2722⟩,⟨⟨Z285,Z3953,Z285,Z285⟩,Z1083,(R Z2141 u58 58),(R u121 Z2944 121)⟩,⟨⟨Z481,Z4048,Z481,Z481⟩,Z1355,(R u37 Z2278 37),Z3322⟩,⟨⟨Z675,Z4139,Z675,Z675⟩,(R u95 Z1605 95),(R Z2486 u128 128),Z3574⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,Z917,(R u37 Z1913 37),Z2771⟩,⟨⟨(R u71 Z328 71),Z3972,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1145 7),Z2169,(R u121 Z3036 121)⟩,⟨⟨Z523,Z4081,Z523,Z523⟩,(R u96 Z1437 96),Z2342,Z3373⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z4158 u120 120),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,Z1723,Z2551,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3914,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z969,(R u101 (R u71 Z1997 71) 101),Z2811⟩,⟨⟨(R u71 Z370 71),Z3992,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1201,Z2222,Z3167⟩,⟨⟨Z576,Z4102,Z576,Z576⟩,(R u26 Z1506 26),Z2368,Z3439⟩,⟨Z791,Z1756,Z2591,Z3713⟩⟩,⟨⟨⟨Z164,Z3935,Z164,Z164⟩,Z1019,(R u121 Z2093 121),(R u57 Z2923 57)⟩,⟨⟨(R u26 Z446 26),Z4011,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u57 Z1251 57),(R u60 Z2242 60),(R Z3237 u31 31)⟩,⟨⟨(R Z623 u5 5),Z4119,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u96 Z1542 96),Z2412,Z3512⟩,⟨(R u65 Z845 65),(R Z1842 u52 52),Z2646,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3841,(R u65 Z23 65),(R u65 Z23 65)⟩,Z891,(R u101 Z1889 101),(R u101 Z2742 101)⟩,⟨⟨(R Z295 u69 69),Z3958,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1102,Z2145,(R u121 Z2980 121)⟩,⟨⟨(R Z490 u90 90),Z4053,(R Z490 u90 90),(R Z490 u90 90)⟩,(R (R Z1364 u28 28) u31 31),(R u101 Z2304 101),Z3327⟩,⟨⟨Z698,(R Z4143 u120 120),Z698,Z698⟩,(R u96 (R u95 Z1637 95) 96),(R u57 Z2493 57),Z3579⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,Z932,(R u101 Z1935 101),Z2784⟩,⟨⟨(R u7 Z335 7),(R Z3976 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1165 71),Z2179,(R u121 Z3040 121)⟩,⟨⟨Z535,Z4086,Z535,Z535⟩,Z1457,Z2348,Z3386⟩,⟨⟨(R u71 Z746 71),(R Z4164 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1729,(R (R Z2565 u52 52) u58 58),Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3920,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z992 u28 28) u52 52),Z2023,Z2845⟩,⟨⟨(R u1 Z398 1),Z3997,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u96 Z1213 96),Z2227,(R Z3183 u58 58)⟩,⟨⟨Z593,Z4106,Z593,Z593⟩,(R u26 Z1518 26),Z2372,Z3449⟩,⟨Z797,Z1763,(R Z2615 u52 52),Z3721⟩⟩,⟨⟨⟨Z183,Z3939,Z183,Z183⟩,Z1023,(R u121 Z2106 121),(R u57 Z2927 57)⟩,⟨⟨(R u26 Z454 26),Z4016,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u121 Z1277 121),Z2253,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨Z631,(R Z4124 u120 120),Z631,Z631⟩,(R u96 (R u95 Z1581 95) 96),Z2420,Z3522⟩,⟨Z859,Z1849,Z2689,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,Z903,(R u101 Z1896 101),Z2757⟩,⟨⟨(R u7 Z305 7),Z3963,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1124,Z2154,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z496,Z4057,Z496,Z496⟩,(R u95 Z1379 95),(R u101 Z2317 101),Z3335⟩,⟨⟨Z702,Z4148,Z702,Z702⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2516 121),Z3596⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3898,(R u65 Z68 65),(R u65 Z68 65)⟩,Z944,(R u101 Z1939 101),Z2797⟩,⟨⟨(R u71 Z361 71),Z3982,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u95 (R u71 Z1172 71) 95),Z2195,(R u57 Z3112 57)⟩,⟨⟨Z545,Z4091,Z545,Z545⟩,(R Z1471 u31 31),Z2356,Z3412⟩,⟨Z758,Z1735,Z2573,Z3665⟩⟩,⟨⟨⟨Z154,Z3924,Z154,Z154⟩,Z997,(R Z2058 u120 120),(R Z2857 u120 120)⟩,⟨⟨(R u65 Z422 65),Z4003,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u96 Z1225 96),Z2234,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z597,(R Z4110 u120 120),Z597,Z597⟩,(R u96 Z1528 96),Z2377,Z3469⟩,⟨(R u96 Z801 96),Z1788,Z2627,Z3742⟩⟩,⟨⟨⟨Z187,Z3944,Z187,Z187⟩,(R Z1046 u5 5),Z2119,(R u121 Z2932 121)⟩,⟨⟨(R u26 Z459 26),Z4039,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u26 Z1305 26),Z2260,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨(R Z647 u69 69),Z4130,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u96 (R u95 Z1585 95) 96),Z2435,Z3550⟩,⟨Z868,Z1861,(R (R Z2699 u120 120) u124 124),Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,(R u1 Z5 1),(R u1 Z5 1)⟩,Z877,Z1869,(R u37 Z2714 37)⟩,⟨⟨Z264,Z3950,Z264,Z264⟩,(R Z1070 u69 69),Z2135,(R u121 Z2938 121)⟩,⟨⟨Z473,Z4044,Z473,Z473⟩,(R (R u26 Z1313 26) u58 58),(R Z2273 u124 124),Z3319⟩,⟨⟨Z668,Z4135,Z668,Z668⟩,(R u95 Z1592 95),Z2483,Z3569⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z914 u90 90),Z1905,Z2766⟩,⟨⟨(R u71 Z320 71),Z3969,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1135 7),Z2166,(R u57 Z3013 57)⟩,⟨⟨Z514,Z4063,Z514,Z514⟩,(R u96 Z1425 96),Z2335,Z3351⟩,⟨⟨(R u7 Z723 7),(R Z4154 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2532 121),Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3906,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z952,(R u37 (R u7 Z1973 7) 37),(R Z2803 u120 120)⟩,⟨⟨(R u71 Z367 71),Z3989,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1189,Z2219,(R u57 Z3124 57)⟩,⟨⟨(R Z570 u28 28),Z4099,(R Z570 u28 28),(R Z570 u28 28)⟩,(R Z1498 u125 125),Z2365,Z3432⟩,⟨(R u96 Z787 96),Z1753,Z2588,Z3708⟩⟩,⟨⟨⟨Z161,Z3930,Z161,Z161⟩,Z1010,(R u57 Z2070 57),(R u57 Z2920 57)⟩,⟨⟨Z440,Z4008,Z440,Z440⟩,(R u57 (R u26 Z1245 26) 57),(R u60 Z2239 60),(R Z3210 u128 128)⟩,⟨⟨Z609,Z4116,Z609,Z609⟩,Z1536,Z2406,Z3505⟩,⟨Z833,Z1818,Z2643,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u26 Z881 26),(R u37 Z1876 37),(R u101 Z2729 101)⟩,⟨⟨Z287,Z3954,Z287,Z287⟩,Z1091,(R Z2142 u58 58),(R (R u121 Z2945 121) u125 125)⟩,⟨⟨Z484,Z4049,Z484,Z484⟩,Z1361,(R u37 Z2285 37),Z3324⟩,⟨⟨Z678,Z4140,Z678,Z678⟩,(R u96 (R u95 Z1633 95) 96),(R Z2487 u128 128),Z3575⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R u1 Z45 1),(R u1 Z45 1)⟩,Z919,(R u101 Z1932 101),Z2772⟩,⟨⟨(R u71 Z330 71),Z3973,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1148 7),Z2170,(R u121 Z3037 121)⟩,⟨⟨Z525,Z4083,Z525,Z525⟩,(R (R Z1444 u90 90) u124 124),Z2345,Z3382⟩,⟨⟨(R u71 Z740 71),Z4160,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1724,Z2560,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3916,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z970,(R u101 (R u71 Z1999 71) 101),Z2813⟩,⟨⟨Z386,Z3993,Z386,Z386⟩,(R Z1206 u32 32),Z2223,(R u64 Z3172 64)⟩,⟨⟨Z585,Z4103,Z585,Z585⟩,(R u26 Z1507 26),Z2369,Z3443⟩,⟨(R u96 Z794 96),Z1758,Z2592,Z3715⟩⟩,⟨⟨⟨Z179,Z3936,Z179,Z179⟩,Z1020,(R u121 Z2096 121),(R u57 Z2924 57)⟩,⟨⟨(R u26 Z450 26),Z4012,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u57 Z1253 57),(R u60 Z2243 60),(R u95 Z3256 95)⟩,⟨⟨(R Z625 u5 5),Z4120,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1546,Z2414,Z3515⟩,⟨(R u65 Z849 65),(R Z1843 u52 52),Z2676,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,Z894,(R u101 Z1890 101),(R Z2748 u125 125)⟩,⟨⟨(R Z296 u69 69),Z3959,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1118,Z2148,(R (R Z2998 u90 90) u124 124)⟩,⟨⟨(R Z491 u90 90),Z4054,(R Z491 u90 90),(R Z491 u90 90)⟩,(R Z1365 u28 28),(R u101 Z2307 101),Z3328⟩,⟨⟨Z699,Z4145,Z699,Z699⟩,(R u96 (R u95 Z1638 95) 96),(R u57 Z2497 57),Z3589⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3895,(R u65 Z65 65),(R u65 Z65 65)⟩,Z935,(R u101 Z1936 101),Z2786⟩,⟨⟨(R u7 Z339 7),Z3978,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1167 71),Z2191,(R u121 Z3041 121)⟩,⟨⟨Z538,Z4088,Z538,Z538⟩,(R Z1468 u31 31),Z2350,Z3388⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4167,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,Z1731,(R Z2566 u58 58),Z3658⟩⟩,⟨⟨⟨Z141,Z3921,Z141,Z141⟩,(R (R Z994 u28 28) u52 52),Z2048,Z2850⟩,⟨⟨Z410,Z3998,Z410,Z410⟩,(R u96 Z1219 96),(R u60 Z2229 60),Z3201⟩,⟨⟨Z594,Z4107,Z594,Z594⟩,(R u26 Z1519 26),Z2373,Z3454⟩,⟨(R u96 Z798 96),Z1765,(R Z2616 u52 52),Z3722⟩⟩,⟨⟨⟨Z184,Z3940,Z184,Z184⟩,Z1025,(R u121 Z2109 121),(R u57 Z2928 57)⟩,⟨⟨Z455,Z4034,Z455,Z455⟩,(R u121 Z1279 121),Z2254,(R u64 (R u60 Z3269 60) 64)⟩,⟨⟨Z632,(R Z4125 u120 120),Z632,Z632⟩,(R u96 (R u95 Z1582 95) 96),Z2430,Z3524⟩,⟨Z864,Z1850,(R (R Z2694 u120 120) u124 124),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3861,(R u65 Z33 65),(R u65 Z33 65)⟩,Z906,(R u101 Z1898 101),Z2758⟩,⟨⟨(R u7 Z306 7),Z3964,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1125,Z2156,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z499,Z4058,Z499,Z499⟩,(R u95 Z1384 95),(R u101 Z2320 101),Z3336⟩,⟨⟨Z704,(R Z4149 u120 120),Z704,Z704⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2519 121),Z3601⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3900,(R u65 Z69 65),(R u65 Z69 65)⟩,Z945,(R u101 Z1940 101),Z2798⟩,⟨⟨(R u71 Z363 71),Z3983,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1174 71),Z2196,(R u57 Z3116 57)⟩,⟨⟨Z546,Z4092,Z546,Z546⟩,Z1472,Z2358,Z3424⟩,⟨Z771,Z1737,Z2574,Z3666⟩⟩,⟨⟨⟨Z155,Z3925,Z155,Z155⟩,Z999,(R Z2060 u120 120),Z2863⟩,⟨⟨(R u65 Z424 65),Z4004,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1235,(R u60 Z2235 60),(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z598,Z4112,Z598,Z598⟩,(R u96 Z1529 96),Z2378,Z3472⟩,⟨Z802,Z1799,Z2630,Z3745⟩⟩,⟨⟨⟨Z189,Z3946,Z189,Z189⟩,(R Z1049 u5 5),Z2121,(R u121 Z2933 121)⟩,⟨⟨(R u26 Z460 26),Z4040,(R u26 Z460 26),(R u26 Z460 26)⟩,(R (R u26 Z1309 26) u28 28),Z2262,(R u64 Z3278 64)⟩,⟨⟨(R Z649 u69 69),Z4131,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u96 (R u95 Z1586 95) 96),Z2463,Z3563⟩,⟨(R u26 Z869 26),Z1865,Z2700,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3826,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u26 Z878 26),Z1870,(R u37 Z2716 37)⟩,⟨⟨Z267,Z3951,Z267,Z267⟩,(R Z1075 u69 69),(R Z2138 u58 58),(R u121 Z2942 121)⟩,⟨⟨Z477,Z4045,Z477,Z477⟩,(R (R (R u26 Z1314 26) u28 28) u58 58),(R Z2274 u124 124),Z3320⟩,⟨⟨Z673,(R Z4136 u120 120),Z673,Z673⟩,(R u95 Z1597 95),(R Z2484 u128 128),Z3570⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z915 u90 90),(R u37 Z1910 37),Z2768⟩,⟨⟨(R u71 Z321 71),Z3970,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1139 7),Z2167,(R u57 Z3014 57)⟩,⟨⟨Z515,Z4064,Z515,Z515⟩,(R u96 Z1426 96),Z2336,Z3352⟩,⟨⟨(R u71 Z733 71),Z4156,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u101 (R u65 Z1704 65) 101),Z2541,Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3907,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z958,(R u37 (R u7 Z1974 7) 37),Z2806⟩,⟨⟨(R u71 Z368 71),Z3990,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1194,Z2220,Z3158⟩,⟨⟨(R Z572 u28 28),Z4100,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1500,Z2366,Z3433⟩,⟨Z788,Z1754,Z2589,Z3710⟩⟩,⟨⟨⟨Z162,(R Z3931 u120 120),Z162,Z162⟩,Z1017,(R u57 Z2074 57),(R u57 Z2921 57)⟩,⟨⟨(R u26 Z443 26),Z4009,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u57 Z1248 57),(R u60 Z2240 60),Z3211⟩,⟨⟨(R Z620 u5 5),Z4117,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u96 Z1540 96),Z2409,Z3508⟩,⟨(R u65 Z840 65),Z1831,Z2644,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u26 Z882 26),(R u37 Z1885 37),(R u101 Z2732 101)⟩,⟨⟨Z290,Z3955,Z290,Z290⟩,Z1097,(R Z2143 u58 58),(R u121 Z2977 121)⟩,⟨⟨(R Z487 u90 90),Z4051,(R Z487 u90 90),(R Z487 u90 90)⟩,(R (R Z1362 u28 28) u31 31),(R u37 Z2294 37),Z3325⟩,⟨⟨Z690,Z4141,Z690,Z690⟩,(R u96 (R u95 Z1634 95) 96),Z2488,Z3577⟩⟩,⟨⟨⟨Z61,Z3877,Z61,Z61⟩,Z922,(R u101 Z1933 101),Z2774⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3974,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1161 71),Z2174,(R u121 Z3038 121)⟩,⟨⟨Z526,Z4084,Z526,Z526⟩,Z1447,Z2346,Z3384⟩,⟨⟨(R u71 Z742 71),Z4161,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1726,(R (R Z2562 u52 52) u58 58),Z3652⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3917,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z973,(R u101 (R u71 Z2000 71) 101),Z2830⟩,⟨⟨(R u1 Z389 1),Z3994,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1209,Z2225,(R u64 Z3173 64)⟩,⟨⟨Z587,Z4104,Z587,Z587⟩,Z1508,Z2370,Z3445⟩,⟨Z795,Z1760,Z2593,Z3716⟩⟩,⟨⟨⟨Z181,Z3937,Z181,Z181⟩,Z1021,(R u121 Z2100 121),(R u57 Z2925 57)⟩,⟨⟨(R u26 Z452 26),(R Z4013 u120 120),(R u26 Z452 26),(R u26 Z452 26)⟩,(R u121 Z1274 121),Z2250,(R u95 Z3257 95)⟩,⟨⟨Z626,Z4121,Z626,Z626⟩,(R Z1551 u90 90),Z2415,Z3519⟩,⟨(R u65 Z851 65),(R Z1844 u52 52),Z2677,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,Z897,(R u101 Z1891 101),Z2753⟩,⟨⟨(R Z298 u69 69),Z3960,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1121,Z2150,Z2999⟩,⟨⟨(R Z492 u90 90),Z4055,(R Z492 u90 90),(R Z492 u90 90)⟩,(R (R Z1366 u28 28) u31 31),(R u101 Z2311 101),Z3331⟩,⟨⟨Z700,Z4146,Z700,Z700⟩,(R (R u96 Z1658 96) u128 128),(R u57 Z2499 57),Z3591⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3896,(R u65 Z66 65),(R u65 Z66 65)⟩,Z938,(R u101 Z1937 101),Z2788⟩,⟨⟨(R u7 Z340 7),Z3979,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u95 (R u71 Z1169 71) 95),Z2193,(R u60 (R (R (R Z3076 u28 28) u52 52) u58 58) 60)⟩,⟨⟨Z540,Z4089,Z540,Z540⟩,(R Z1469 u31 31),Z2353,Z3390⟩,⟨(R u71 Z749 71),Z1732,(R (R Z2567 u52 52) u58 58),Z3661⟩⟩,⟨⟨⟨Z152,Z3922,Z152,Z152⟩,(R (R Z995 u28 28) u52 52),Z2052,(R Z2855 u120 120)⟩,⟨⟨(R u65 Z415 65),Z4000,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1220,(R u60 Z2231 60),Z3203⟩,⟨⟨Z595,Z4108,Z595,Z595⟩,Z1520,Z2374,Z3455⟩,⟨Z799,Z1773,(R Z2618 u52 52),Z3724⟩⟩,⟨⟨⟨Z185,Z3941,Z185,Z185⟩,Z1028,Z2112,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u26 Z456 26),Z4037,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u121 Z1280 121),Z2256,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z635,Z4128,Z635,Z635⟩,(R u96 (R u95 Z1583 95) 96),Z2432,Z3530⟩,⟨Z865,Z1856,(R (R Z2695 u120 120) u124 124),Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3862,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z909,(R u101 Z1899 101),Z2760⟩,⟨⟨(R u7 Z316 7),Z3966,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1126,Z2161,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z503,Z4059,Z503,Z503⟩,(R u95 Z1385 95),(R Z2325 u125 125),Z3337⟩,⟨⟨(R u7 Z707 7),Z4151,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2523 121),Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3901,(R u65 Z70 65),(R u65 Z70 65)⟩,Z947,(R u101 Z1941 101),Z2799⟩,⟨⟨(R u71 Z364 71),Z3986,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u95 (R u71 Z1175 71) 95),Z2214,(R u57 Z3117 57)⟩,⟨⟨Z550,Z4094,Z550,Z550⟩,(R Z1473 u31 31),Z2359,Z3425⟩,⟨(R Z782 u32 32),Z1749,Z2579,Z3668⟩⟩,⟨⟨⟨Z156,Z3926,Z156,Z156⟩,Z1000,(R Z2061 u120 120),(R u64 Z2868 64)⟩,⟨⟨(R u65 Z427 65),Z4005,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u57 (R u26 Z1239 26) 57),Z2236,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨Z599,Z4113,Z599,Z599⟩,(R u96 Z1530 96),Z2380,Z3477⟩,⟨(R u96 Z803 96),Z1813,Z2639,Z3746⟩⟩,⟨⟨⟨Z190,Z3947,Z190,Z190⟩,Z1054,Z2122,(R u121 Z2934 121)⟩,⟨⟨Z462,Z4041,Z462,Z462⟩,(R (R (R u26 Z1310 26) u28 28) u58 58),Z2264,(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨(R Z651 u69 69),Z4132,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u96 (R u95 Z1588 95) 96),Z2472,Z3564⟩,⟨(R u26 Z873 26),Z1866,(R u37 Z2703 37),Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3829,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u26 Z879 26),(R u37 Z1873 37),(R u37 Z2720 37)⟩,⟨⟨(R Z269 u5 5),Z3952,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1076,(R Z2140 u58 58),(R u121 Z2943 121)⟩,⟨⟨Z479,(R Z4046 u120 120),Z479,Z479⟩,Z1341,Z2276,Z3321⟩,⟨⟨Z674,Z4138,Z674,Z674⟩,(R u95 Z1598 95),(R Z2485 u128 128),Z3572⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z916 u90 90),(R u37 Z1911 37),Z2769⟩,⟨⟨(R u71 Z327 71),Z3971,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1141 7),Z2168,(R u57 Z3015 57)⟩,⟨⟨Z522,Z4080,Z522,Z522⟩,Z1428,Z2340,Z3359⟩,⟨⟨(R u71 Z736 71),Z4157,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1712,Z2547,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3908,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z964,(R u101 (R u71 Z1988 71) 101),Z2807⟩,⟨⟨(R u71 Z369 71),Z3991,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1195,Z2221,(R u64 Z3161 64)⟩,⟨⟨Z573,Z4101,Z573,Z573⟩,(R u26 Z1505 26),Z2367,Z3437⟩,⟨(R u96 Z790 96),Z1755,Z2590,Z3712⟩⟩,⟨⟨⟨Z163,(R Z3932 u120 120),Z163,Z163⟩,Z1018,(R u57 Z2080 57),(R u57 Z2922 57)⟩,⟨⟨Z444,Z4010,Z444,Z444⟩,(R u57 Z1250 57),Z2241,(R u64 Z3219 64)⟩,⟨⟨(R Z621 u5 5),Z4118,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u96 Z1541 96),Z2411,Z3509⟩,⟨(R u65 Z843 65),(R Z1839 u52 52),Z2645,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u26 Z884 26),(R u37 (R Z1888 u5 5) 37),(R u101 Z2736 101)⟩,⟨⟨Z293,(R Z3956 u120 120),Z293,Z293⟩,Z1098,Z2144,(R u121 Z2978 121)⟩,⟨⟨(R Z489 u90 90),Z4052,(R Z489 u90 90),(R Z489 u90 90)⟩,(R (R Z1363 u28 28) u31 31),Z2299,Z3326⟩,⟨⟨Z697,Z4142,Z697,Z697⟩,(R u96 (R u95 Z1635 95) 96),(R u57 Z2490 57),Z3578⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,Z926,(R u101 Z1934 101),Z2777⟩,⟨⟨Z334,Z3975,Z334,Z334⟩,(R u95 (R u71 Z1163 71) 95),Z2175,(R u121 Z3039 121)⟩,⟨⟨Z529,Z4085,Z529,Z529⟩,Z1456,Z2347,Z3385⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4163 u120 120),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,Z1728,(R (R Z2563 u52 52) u58 58),Z3653⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3919,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z982,Z2011,Z2843⟩,⟨⟨(R u1 Z392 1),(R Z3995 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u96 Z1210 96),(R u60 Z2226 60),(R u64 Z3174 64)⟩,⟨⟨Z588,Z4105,Z588,Z588⟩,(R u26 Z1517 26),Z2371,Z3446⟩,⟨(R u96 Z796 96),Z1761,Z2594,Z3719⟩⟩,⟨⟨⟨Z182,Z3938,Z182,Z182⟩,Z1022,(R u121 Z2102 121),(R u57 Z2926 57)⟩,⟨⟨Z453,Z4015,Z453,Z453⟩,(R u121 Z1276 121),Z2251,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z629,Z4123,Z629,Z629⟩,(R u96 (R u95 Z1580 95) 96),Z2418,Z3521⟩,⟨(R u65 Z854 65),Z1845,Z2683,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3859,(R u65 Z31 65),(R u65 Z31 65)⟩,Z902,(R u101 Z1892 101),Z2754⟩,⟨⟨(R u7 Z304 7),Z3961,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1123,Z2152,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z493,Z4056,Z493,Z493⟩,(R u95 Z1378 95),(R u101 Z2313 101),Z3333⟩,⟨⟨Z701,Z4147,Z701,Z701⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2503 57),Z3593⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3897,(R u65 Z67 65),(R u65 Z67 65)⟩,Z940,(R u101 Z1938 101),Z2796⟩,⟨⟨(R u7 Z341 7),Z3980,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1171 71),Z2194,(R u57 Z3106 57)⟩,⟨⟨Z544,Z4090,Z544,Z544⟩,(R Z1470 u31 31),Z2355,Z3401⟩,⟨(R u95 (R u71 Z751 71) 95),Z1734,Z2568,Z3663⟩⟩,⟨⟨⟨Z153,Z3923,Z153,Z153⟩,(R (R Z996 u28 28) u52 52),Z2055,(R Z2856 u120 120)⟩,⟨⟨(R u65 Z418 65),Z4001,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u96 Z1222 96),(R u60 Z2233 60),Z3204⟩,⟨⟨Z596,Z4109,Z596,Z596⟩,(R Z1524 u32 32),Z2375,Z3456⟩,⟨(R u96 Z800 96),Z1787,(R Z2619 u52 52),Z3737⟩⟩,⟨⟨⟨Z186,Z3943,Z186,Z186⟩,Z1032,Z2117,(R u121 Z2930 121)⟩,⟨⟨(R u26 Z457 26),Z4038,(R u26 Z457 26),(R u26 Z457 26)⟩,(R Z1282 u90 90),Z2258,(R u64 (R u60 Z3275 60) 64)⟩,⟨⟨(R Z646 u69 69),Z4129,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u96 (R u95 Z1584 95) 96),Z2434,Z3531⟩,⟨(R u26 Z866 26),Z1857,(R (R Z2698 u120 120) u124 124),Z3789⟩⟩⟩,⟨⟨⟨⟨Z35,Z3863,Z35,Z35⟩,(R Z911 u90 90),(R u101 Z1901 101),Z2764⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3967,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1128,Z2164,(R u57 Z3010 57)⟩,⟨⟨Z509,Z4060,Z509,Z509⟩,(R u95 Z1386 95),Z2329,Z3339⟩,⟨⟨(R u7 Z710 7),Z4152,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2525 121),Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3902,(R u65 Z71 65),(R u65 Z71 65)⟩,Z948,(R u37 (R u7 Z1962 7) 37),(R Z2800 u120 120)⟩,⟨⟨(R u71 Z365 71),Z3987,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1182,Z2217,(R u57 Z3118 57)⟩,⟨⟨Z555,(R Z4095 u120 120),Z555,Z555⟩,(R u95 Z1475 95),Z2361,Z3427⟩,⟨(R Z783 u32 32),Z1750,Z2580,Z3670⟩⟩,⟨⟨⟨Z157,Z3927,Z157,Z157⟩,Z1001,Z2064,(R u64 Z2874 64)⟩,⟨⟨(R u65 Z430 65),Z4006,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u57 (R u26 Z1242 26) 57),(R u60 Z2237 60),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z602,Z4114,Z602,Z602⟩,Z1534,Z2381,Z3500⟩,⟨(R u96 Z804 96),Z1814,Z2641,Z3756⟩⟩,⟨⟨⟨Z247,Z3948,Z247,Z247⟩,Z1056,Z2126,(R u121 Z2936 121)⟩,⟨⟨Z467,Z4042,Z467,Z467⟩,(R (R (R u26 Z1311 26) u28 28) u58 58),Z2267,Z3317⟩,⟨⟨Z652,Z4133,Z652,Z652⟩,(R u96 (R u95 Z1589 95) 96),Z2476,Z3566⟩,⟨(R u26 Z875 26),Z1867,(R u37 Z2710 37),Z3811⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2425680 ok2425680)
