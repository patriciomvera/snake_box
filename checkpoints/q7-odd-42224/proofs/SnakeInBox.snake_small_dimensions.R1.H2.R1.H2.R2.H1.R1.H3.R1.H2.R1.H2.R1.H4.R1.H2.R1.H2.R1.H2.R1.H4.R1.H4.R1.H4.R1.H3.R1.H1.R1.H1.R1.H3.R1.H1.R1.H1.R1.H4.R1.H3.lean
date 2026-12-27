import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2487343 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1277980) (lf 155653) (lf 155653)) (lf 15369347237) (lf 15705260236) (lf 62129722499121)) (node (lf 1812111379) (lf 7449468967) (lf 14832853147) (lf 141304359002305)) (node (lf 963870386419859607) (lf 11437260579116744491030) (lf 1013431976714698912) (lf 3227943)) (node (lf 12819095707) (lf 106115691405487) (lf 62129722712165) (lf 3211615))) (node (node (node (lf 78582687194285503361908741) (lf 1490998) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 15503646887) (lf 53331750395921) (lf 9445818464107209818288)) (node (lf 46732801122323) (lf 62126769446957) (lf 68725718556701) (lf 3260675)) (node (lf 1269787) (lf 11585104751532957909018) (lf 107598382910851810972958756) (lf 3424565)) (node (lf 35736342700049) (lf 1581121) (lf 110016824881924623630630988) (lf 3457383))) (node (node (node (lf 1253513) (lf 1835104) (lf 1253513) (lf 1253513)) (lf 32438613270563) (lf 1744981) (lf 139653413519542)) (node (lf 117110136283283) (lf 16174686353) (lf 139103053717661) (lf 3178765)) (node (lf 981871590655615122) (lf 16980074653) (lf 13208364209916567371814) (lf 3375425)) (node (lf 123708011454617) (lf 1153027620231053472) (lf 139104127590573) (lf 3424627))) (node (node (lf 11678236816) (lf 11068532859376786292772) (lf 12617996332616565440534) (lf 1711436586065690716)) (node (lf 30238247673875) (lf 1387139475112869908) (lf 140202833862815) (lf 3424537)) (node (lf 1302559) (lf 35738356244535) (lf 16175145189) (lf 3293515)) (node (lf 55528357404707) (lf 15503909063) (lf 13503584177088541573166) (lf 3441023)))) (node (node (node (node (lf 1204357) (lf 105564659515436) (lf 1204357) (lf 1204357)) (lf 125906229436549) (lf 7315628109) (lf 13577312605488510795824)) (node (lf 3422773267) (lf 16040468655) (lf 68725987057755) (lf 141304224686305)) (node (lf 2214797333) (lf 12282290327) (lf 1153045214430625952) (lf 3162411)) (node (lf 8191210140627843104918) (lf 106115691372703) (lf 59930565189677) (lf 3318163))) (node (node (node (lf 11074183301) (lf 125357211287616) (lf 11074183301) (lf 11074183301)) (lf 15637733541) (lf 15101206733) (lf 1007699)) (node (lf 29138736029701) (lf 11216124835161333678124) (lf 123709890978005) (lf 3326211)) (node (lf 50031738724379) (lf 12819325099) (lf 130307766132901) (lf 3359031)) (node (lf 88521357631641) (lf 11806208975238511067168) (lf 139104396091627) (lf 3178861))) (node (node (node (lf 42334217707533) (lf 1884262) (lf 42334217707533) (lf 42334217707533)) (lf 10994736881380318601250) (lf 12544200348022960848916) (lf 8389615675)) (node (lf 99516071190661) (lf 3959857203) (lf 69825498701915) (lf 3260687)) (node (lf 18143888236557) (lf 12953428125) (lf 16040911015) (lf 3506497)) (node (lf 1335331) (lf 55531042021381) (lf 9298240007368015970476) (lf 3187075))) (node (node (lf 2214731785) (lf 11879686309) (lf 6510272537) (lf 2089087)) (node (lf 47832447049751) (lf 12148056213) (lf 1843297) (lf 3277083)) (node (lf 6375612447) (lf 35738356211759) (lf 1925227) (lf 3195219)) (node (lf 55528357404677) (lf 15637979273) (lf 140203907735783) (lf 98966247473176)))) (node (node (node (node (lf 1089541) (lf 1409068) (lf 1089541) (lf 1089541)) (lf 56628540203047) (lf 14832738501) (lf 141303419363565)) (node (lf 10403111059) (lf 12819226791) (lf 53332555767885) (lf 1157564759124345024)) (node (lf 84122774184073) (lf 35737953558553) (lf 6913024035) (lf 3391789)) (node (lf 35736342749209) (lf 105015911309487) (lf 62129722662957) (lf 3342691))) (node (node (node (lf 13745036271621) (lf 123159530176596) (lf 13745036271621) (lf 13745036271621)) (lf 96768164659336) (lf 16174948497) (lf 679987)) (node (lf 46731190509573) (lf 16174686383) (lf 121510733455517) (lf 3449251)) (node (lf 87421711769747) (lf 12953542829) (lf 129757741613220) (lf 3522871)) (node (lf 123708011454623) (lf 11806208975238511067168) (lf 139104127639725) (lf 3309935))) (node (node (lf 774704907479523460) (lf 129204361715875) (lf 14295793812) (lf 8255266875)) (node (lf 117110136348821) (lf 3691405347) (lf 69825364418591) (lf 3490065)) (node (lf 10478164982626875817996) (lf 16980025517) (lf 1908841) (lf 3227973)) (node (lf 2886000675) (lf 15369674949) (lf 62129856929895) (lf 3416479))) (node (node (lf 5436088337) (lf 8707655931444491223180) (lf 189122443116568) (lf 1720444884831944766)) (node (lf 87421443301523) (lf 34638441930791) (lf 12986944728738600452128) (lf 3473693)) (node (lf 4228112407) (lf 69823350956063) (lf 7449960547) (lf 3424597)) (node (lf 11611185315) (lf 127557309087880) (lf 140203773452463) (lf 125354526933016)))) (node (node (node (node (lf 4630585349) (lf 125356405981236) (lf 4630585349) (lf 4630585349)) (lf 12282290339) (lf 15906480269) (lf 132507057660081)) (node (lf 29138736029715) (lf 35737416622125) (lf 53332555702301) (lf 3195139)) (node (lf 87971199107220) (lf 34638576050203) (lf 59930430971941) (lf 3178801)) (node (lf 53328528777241) (lf 140200551866527) (lf 68726792429645) (lf 3457381))) (node (node (node (lf 10268778629) (lf 138552693194836) (lf 10268778629) (lf 10268778629)) (lf 127555161342088) (lf 6107603027) (lf 2089143)) (node (lf 86321931657363) (lf 16174686381) (lf 139103322218701) (lf 3547567)) (node (lf 120407194820755) (lf 12550840477) (lf 61029942616103) (lf 3391803)) (node (lf 123705863938193) (lf 17248559295) (lf 139104396091597) (lf 3457393))) (node (node (lf 148437157003280) (lf 26941055131685) (lf 5839151127) (lf 1711436586065690716)) (node (lf 7822230220957885309074) (lf 1482805) (lf 140202833862875) (lf 3211543)) (node (lf 10805813397) (lf 1135012671697289372) (lf 15638257893) (lf 3162443)) (node (lf 11476983971) (lf 125908377182341) (lf 69826572574767) (lf 3539325))) (node (node (lf 11879587985) (lf 4228259887) (lf 6376087579) (lf 140203773386943)) (node (lf 118208171548823) (lf 34638307581975) (lf 141302345474257) (lf 3457315)) (node (lf 10805829783) (lf 69823216705567) (lf 15906726059) (lf 3211609)) (node (lf 125905692565667) (lf 181426532859980) (lf 62129856946257) (lf 138548666662936))))) (node (node (node (node (node (lf 286725) (lf 98967589650476) (lf 286725) (lf 286725)) (lf 12148056197) (lf 5436448837) (lf 13577312605488510992464)) (node (lf 5570207763) (lf 11879702699) (lf 122060556427418) (lf 141304358904033)) (node (lf 963870386419851410) (lf 105015642742935) (lf 1153045214564941984) (lf 3260711)) (node (lf 12819095703) (lf 106115691405471) (lf 68727060930667) (lf 3244383))) (node (node (node (lf 10000343173) (lf 1523770) (lf 10000343173) (lf 10000343173)) (lf 1035927981531652258) (lf 62127843418129) (lf 9445818464106941382832)) (node (lf 15944596496389) (lf 62125695672337) (lf 68725718491165) (lf 3285391)) (node (lf 32437673631771) (lf 11585104751532957843482) (lf 13134550210374361710628) (lf 3473717)) (node (lf 53330676293657) (lf 35738356228145) (lf 110016382146554406048989228) (lf 3228009))) (node (node (node (lf 1155085) (lf 126459138850916) (lf 1155085) (lf 1155085)) (lf 58827831877675) (lf 51132995624981) (lf 8523849851)) (node (lf 86321931657349) (lf 132504104607889) (lf 8265136760400524181660) (lf 3162383)) (node (lf 981886983952629915) (lf 12953493677) (lf 13208337187768711561254) (lf 3408193)) (node (lf 123708011454609) (lf 1613893) (lf 130307497500845) (lf 3539315))) (node (node (lf 1187857) (lf 90673421184014633310388236) (lf 14430036119) (lf 208915598770268)) (node (lf 30238650343447) (lf 11363446580124630417428) (lf 140202699612375) (lf 3490073)) (node (lf 2214846491) (lf 35738356244527) (lf 16175145189) (lf 3342667)) (node (lf 55528894275619) (lf 15436792007) (lf 132507192090855) (lf 3473791)))) (node (node (node (node (lf 1335429) (lf 116559775957036) (lf 1335429) (lf 1335429)) (lf 8412526040113556504708) (lf 7315496973) (lf 13577312605488242360368)) (node (lf 82814444134824463330082835) (lf 11745452199) (lf 68725718605909) (lf 141304224686273)) (node (lf 1677893641) (lf 104465886920854) (lf 6913040483) (lf 3195179)) (node (lf 1318945) (lf 140200686117047) (lf 68726792478765) (lf 3342687))) (node (node (node (lf 13221666949) (lf 131954281152576) (lf 13221666949) (lf 13221666949)) (lf 11879637129) (lf 16174948557) (lf 1007667)) (node (lf 46730922074117) (lf 11216124826914795126800) (lf 139103322218715) (lf 3350935)) (node (lf 10404224882845128286226) (lf 12819325083) (lf 129757943210180) (lf 3408183)) (node (lf 123705863954589) (lf 1441187619047669808) (lf 132507057873069) (lf 3309933))) (node (node (node (lf 24740957888517) (lf 1966192) (lf 24740957888517) (lf 24740957888517)) (lf 102815948431523) (lf 121510330671253) (lf 8523833451)) (node (lf 117108257235077) (lf 3557187619) (lf 69825498701911) (lf 3293455)) (node (lf 15944730714125) (lf 16980123821) (lf 131407143297191) (lf 3522881)) (node (lf 2617548835) (lf 1459212463857246212) (lf 9298226494919463764140) (lf 3219847))) (node (node (lf 3288473609) (lf 15906250925) (lf 6510256153) (lf 69826438225983)) (node (lf 10256632915856673923090) (lf 12148048020) (lf 6510338129) (lf 3326235)) (node (lf 2080595991) (lf 35738356211743) (lf 7449976939) (lf 3227987)) (node (lf 55528894275589) (lf 127557309087940) (lf 132507192058031) (lf 102264782405656)))) (node (node (node (node (lf 872488965) (lf 105565196386356) (lf 872488965) (lf 872488965)) (lf 1324087980348203042) (lf 15906480325) (lf 132507192107217)) (node (lf 84672462880915) (lf 16040452263) (lf 68725987057749) (lf 1157563658807279808)) (node (lf 88520954929289) (lf 35737953542169) (lf 13060772241828668530722) (lf 3440941)) (node (lf 53330676293663) (lf 105015911309471) (lf 68727060930637) (lf 3375461))) (node (node (node (lf 145136608681988) (lf 125358553464916) (lf 145136608681988) (lf 145136608681988)) (lf 127555161342116) (lf 132506252353681) (lf 1666398938913718322)) (node (lf 46732801187861) (lf 132504104607919) (lf 123709890928845) (lf 3482023)) (node (lf 102815008792731) (lf 12953542813) (lf 1062977070777794724) (lf 3178809)) (node (lf 88521223381137) (lf 1441187618644951072) (lf 139104396091621) (lf 3342703))) (node (node (lf 918828892453707908) (lf 129205167022243) (lf 120960574849172) (lf 8255135803)) (node (lf 117110136283269) (lf 3691405331) (lf 12913153249393756520478) (lf 3358995)) (node (lf 10478164980977407000588) (lf 16980025501) (lf 62129454243941) (lf 3211591)) (node (lf 6644097059) (lf 14295801989) (lf 69826572574827) (lf 3441021))) (node (node (lf 5436219409) (lf 1433647) (lf 6241869907) (lf 1720444884026638398)) (node (lf 100615582834835) (lf 34638441930775) (lf 123710025212113) (lf 3490077)) (node (lf 6375596055) (lf 34638576148511) (lf 7449960491) (lf 3490133)) (node (lf 12148056227) (lf 127557309071496) (lf 1080995317913796782) (lf 126454038577176)))) (node (node (node (node (lf 4630618117) (lf 131953475846196) (lf 4630618117) (lf 4630618117)) (lf 15503515811) (lf 8707854109071898083468) (lf 9445818464107210014928)) (node (lf 46730922074131) (lf 62125695688749) (lf 68725987057693) (lf 3219847)) (node (lf 84122707067016) (lf 67623924883483) (lf 59930162274341) (lf 3211569)) (node (lf 35736342732817) (lf 140200551833775) (lf 68726792429613) (lf 3539301))) (node (node (node (lf 1122437) (lf 1753174) (lf 1122437) (lf 1122437)) (lf 127555161325704) (lf 5704933395) (lf 1892567)) (node (lf 99516071190675) (lf 132504104607917) (lf 139103322218653) (lf 3383707)) (node (lf 120409073901723) (lf 16980074677) (lf 61029808365607) (lf 3440955)) (node (lf 123708011454621) (lf 141300197744817) (lf 139104396091565) (lf 3482023))) (node (node (lf 1302673) (lf 59926672416811) (lf 6376054855) (lf 208915598884972)) (node (lf 7822230220957683957892) (lf 31339638464533) (lf 123710025195679) (lf 3227927)) (node (lf 14832378013) (lf 1135009372759752860) (lf 16175145191) (lf 3195211)) (node (lf 93469629776035) (lf 1026937276964839556) (lf 69826438324327) (lf 3359103))) (node (node (lf 7674638256168252833928) (lf 7449485359) (lf 6107586587) (lf 1153061708313116862)) (node (lf 118209782161559) (lf 11437260579666835947558) (lf 123709890896033) (lf 3178789)) (node (lf 12819112095) (lf 69823216672815) (lf 16040943787) (lf 3342681)) (node (lf 125906229436579) (lf 1794253) (lf 62129856913489) (lf 125354795368476))))) (node (node (node (node (node (lf 286739) (lf 100067101294636) (lf 286739) (lf 286739)) (lf 15369412773) (lf 6241787981) (lf 13577312605488510992432)) (node (lf 1812127763) (lf 11879702695) (lf 1810525) (lf 141304358904001)) (node (lf 1253401) (lf 12819292327) (lf 9445746397716005126304) (lf 3309863)) (node (lf 14966579351) (lf 140200686117051) (lf 62129722712109) (lf 3277151))) (node (node (node (lf 13221568645) (lf 116561118134336) (lf 13221568645) (lf 13221568645)) (lf 11879637157) (lf 62128917192721) (lf 9445818463007429755056)) (node (lf 29139004497941) (lf 62126769446929) (lf 105181121531399715726983244) (lf 3293443)) (node (lf 32437539397651) (lf 11585104749883086422042) (lf 13134568224772871192612) (lf 3506485)) (node (lf 53330676293649) (lf 35738356228129) (lf 110016824881924623630434348) (lf 3359083))) (node (node (node (lf 24740957921293) (lf 1867876) (lf 24740957921293) (lf 24740957921293)) (lf 10994520702001000833058) (lf 46734814781461) (lf 8389615723)) (node (lf 99516339658901) (lf 8855301943827497320592) (lf 9298154428528259072156) (lf 3211535)) (node (lf 1286173) (lf 12953493661) (lf 13208364209366475784230) (lf 3440961)) (node (lf 7084274890716363292816) (lf 55531042086981) (lf 139104127393965) (lf 3252619))) (node (node (lf 2214731789) (lf 11068532859376786292748) (lf 6510272597) (lf 16980484317)) (node (lf 47832447000599) (lf 1387137825643986964) (lf 140202699612319) (lf 3195163)) (node (lf 2214846487) (lf 35738356244511) (lf 1908965) (lf 3244369)) (node (lf 29140078338053) (lf 14027382981) (lf 140203907735787) (lf 3539327)))) (node (node (node (node (lf 1335443) (lf 125355869110316) (lf 1335443) (lf 1335443)) (lf 1368103) (lf 14027432133) (lf 13577312604388730732592)) (node (lf 10134659219) (lf 12819226795) (lf 51133398294557) (lf 141304224555201)) (node (lf 2214797321) (lf 35737953558581) (lf 7181475939) (lf 3309867)) (node (lf 18144022470681) (lf 140200686117039) (lf 68727060930661) (lf 3490145))) (node (node (node (lf 13221798021) (lf 1572928) (lf 13221798021) (lf 13221798021)) (lf 15637815463) (lf 16175079633) (lf 811091)) (node (lf 46732801155093) (lf 11879702701) (lf 123709890977949) (lf 3416479)) (node (lf 10404368998033204142098) (lf 104466155389082) (lf 129757943210148) (lf 3424567)) (node (lf 106113677910169) (lf 1441187619047669792) (lf 139104127639781) (lf 3211631))) (node (node (node (lf 42334217805837) (lf 2064508) (lf 42334217805837) (lf 42334217805837)) (lf 129205167038635) (lf 14765695172) (lf 8523833435)) (node (lf 117110136316053) (lf 3557187603) (lf 69825498701855) (lf 3326223)) (node (lf 10477894764999764770828) (lf 16980123805) (lf 15503777959) (lf 3547567)) (node (lf 2885984291) (lf 14295867589) (lf 9298240007367613317292) (lf 3375485))) (node (node (lf 5435957257) (lf 15906218149) (lf 189121772027928) (lf 1720444884832075870)) (node (lf 10256777031044749778962) (lf 1499191) (lf 6510338081) (lf 3391773)) (node (lf 4228112411) (lf 69823350956087) (lf 7315742819) (lf 3277139)) (node (lf 10773132750418740527108) (lf 114362498449544) (lf 140203907735727) (lf 105563317338136)))) (node (node (node (node (lf 1409359877) (lf 116560312827956) (lf 1409359877) (lf 1409359877)) (lf 1324114368627269666) (lf 15906611405) (lf 132507192107185)) (node (lf 1220629) (lf 16040583343) (lf 53332555767837) (lf 3162371)) (node (lf 720660063086346376) (lf 1405154423445291032) (lf 1876069) (lf 3457325)) (node (lf 18143888220177) (lf 140200551866551) (lf 68727060930605) (lf 3391845))) (node (node (node (lf 145137145552900) (lf 131955623329876) (lf 145137145552900) (lf 145137145552900)) (lf 1044931881714614408) (lf 1080987069898653840) (lf 2089191)) (node (lf 46732801122309) (lf 12953460909) (lf 139103322218709) (lf 3490053)) (node (lf 102814874558611) (lf 16980123835) (lf 1892455) (lf 3277113)) (node (lf 106113677893785) (lf 12953575601) (lf 132507057823949) (lf 3375473))) (node (node (lf 253969) (lf 1053944579064430763) (lf 120960574849172) (lf 2072701)) (node (lf 6641530511650192507012) (lf 3959840803) (lf 12913288357932669026334) (lf 3178773)) (node (lf 10478164982626875768844) (lf 16979959965) (lf 197919610052710) (lf 3227975)) (node (lf 87650737709102135901454371) (lf 15369543813) (lf 69826572574823) (lf 3473789))) (node (node (lf 82209907429036952849055752) (lf 3288719403) (lf 6241869851) (lf 14093884496544365527102)) (node (lf 118207768879251) (lf 31339772698647) (lf 123710025212065) (lf 3522845)) (node (lf 6375858207) (lf 69823216705591) (lf 109412288176133265261609002) (lf 3359063)) (node (lf 15369281699) (lf 745549) (lf 1144045712696983726) (lf 131951596797976)))) (node (node (node (node (lf 2483200005) (lf 1474612) (lf 2483200005) (lf 2483200005)) (lf 12282355879) (lf 1712209) (lf 9445818464107210014896)) (node (lf 29139004465171) (lf 62126769446959) (lf 68725718556749) (lf 3227907)) (node (lf 87971199107208) (lf 11584834533905444192282) (lf 13134568226422340206660) (lf 3375413)) (node (lf 53328528777233) (lf 7084410014100092207262) (lf 59930162339885) (lf 3359079))) (node (node (node (lf 10268844169) (lf 125359358771296) (lf 10268844169) (lf 10268844169)) (lf 1400875) (lf 5839151123) (lf 1892535)) (node (lf 117108257235091) (lf 12953460881) (lf 139103053717709) (lf 3178761)) (node (lf 120409073868947) (lf 12550774941) (lf 61029808136231) (lf 3522875)) (node (lf 106113677861009) (lf 12953460897) (lf 132507057627309) (lf 3359091))) (node (node (lf 1433745) (lf 26941055082509) (lf 6376054807) (lf 208915598884956)) (node (lf 7822230220957885309060) (lf 11363446580124630417428) (lf 140202833862871) (lf 3277079)) (node (lf 121506572181645) (lf 1135012671294636188) (lf 16175145191) (lf 3244363)) (node (lf 1351717) (lf 1630279) (lf 69826438291503) (lf 3383707))) (node (node (lf 1204243) (lf 3154468903) (lf 8255135771) (lf 141304359002353)) (node (lf 100615985488019) (lf 11437260579666835947542) (lf 141302345474209) (lf 3309861)) (node (lf 14966595743) (lf 69823216672799) (lf 130857723322538) (lf 3178845)) (node (lf 12148121765) (lf 1925325) (lf 62129856913457) (lf 126454307012636))))) (node (node (node (node (node (lf 141839281831940) (lf 102266124582956) (lf 141839281831940) (lf 141839281831940)) (lf 15369281669) (lf 6241755205) (lf 111225344864161882050265136)) (node (lf 5570224147) (lf 12819243183) (lf 53332555817045) (lf 141304358772929)) (node (lf 2214797335) (lf 12819292311) (lf 1153045214564843680) (lf 3326247)) (node (lf 14966841503) (lf 106115691372719) (lf 68726792478821) (lf 3293535))) (node (node (node (lf 10000375941) (lf 123158187999296) (lf 10000375941) (lf 10000375941)) (lf 11208532105) (lf 1513262256791060496) (lf 1007715)) (node (lf 46731190542357) (lf 11215908654132681342992) (lf 105180088500219139439820828) (lf 3318163)) (node (lf 50029725442067) (lf 94905178124557991190806554) (lf 13134568226422339960868) (lf 3522869)) (node (lf 87046200935750735069642768) (lf 35738356162593) (lf 132507057873125) (lf 3441003))) (node (node (node (lf 42333143965709) (lf 138553766936676) (lf 42333143965709) (lf 42333143965709)) (lf 10994736874783114616866) (lf 6241820693) (lf 8389615707)) (node (lf 117108525703317) (lf 3691421747) (lf 1826911) (lf 3244303)) (node (lf 18143888236565) (lf 16980123829) (lf 16040911047) (lf 3473729)) (node (lf 8265006124671624773776) (lf 46734412128261) (lf 9298240007368016167084) (lf 3449251))) (node (node (lf 3288473613) (lf 11068532859376786243596) (lf 5839167513) (lf 140754468831452)) (node (lf 47832446984211) (lf 1387139475112755220) (lf 1008928926708973726) (lf 3244315)) (node (lf 4228128799) (lf 69823350956091) (lf 1974505) (lf 3342673)) (node (lf 55528894341157) (lf 14027366537) (lf 132507192090799) (lf 94568200896536)))) (node (node (node (node (lf 10872832132) (lf 131952938975276) (lf 10872832132) (lf 10872832132)) (lf 56628540137507) (lf 14832771277) (lf 132507192107241)) (node (lf 10403094675) (lf 16040452267) (lf 68725718605853) (lf 141303419248833)) (node (lf 84626873552489231146975240) (lf 31339772813337) (lf 7181492323) (lf 3326251)) (node (lf 35736342749213) (lf 140200686117023) (lf 62129722662989) (lf 3514795))) (node (node (node (lf 1122313) (lf 138551351017536) (lf 1122313) (lf 1122313)) (lf 11879620745) (lf 15101206673) (lf 811059)) (node (lf 29139004465157) (lf 12953460911) (lf 139103053766869) (lf 3424517)) (node (lf 10404369013426501148690) (lf 12953542837) (lf 127558718357668) (lf 3473719)) (node (lf 123705863954585) (lf 1441187619047604256) (lf 130307900350637) (lf 3285391))) (node (node (node (lf 9887797121270329483268) (lf 2080894) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 102816082649251) (lf 14765695124) (lf 8523833403)) (node (lf 117108525670533) (lf 3959873587) (lf 69825364451415) (lf 3457297)) (node (lf 10478164982626875818004) (lf 12148121757) (lf 1071984270166769830) (lf 3178821)) (node (lf 6644080675) (lf 15369609413) (lf 1957999) (lf 3391869))) (node (node (lf 3288604689) (lf 15906218125) (lf 189122443132952) (lf 1720444884832075838)) (node (lf 10256777044239291965458) (lf 34638441930803) (lf 6510321697) (lf 3440925)) (node (lf 6375596059) (lf 69823350956079) (lf 7315742763) (lf 3375445)) (node (lf 10773348923200854310916) (lf 127556637982856) (lf 140203773485231) (lf 116558433779736)))) (node (node (node (node (lf 2483101701) (lf 123157382692916) (lf 2483101701) (lf 2483101701)) (lf 11745419427) (lf 14832738445) (lf 132507191877809)) (node (lf 15944596496403) (lf 1450033) (lf 68725987057741) (lf 3187075)) (node (lf 720660063086346376) (lf 1531963) (lf 59930430971973) (lf 3522861)) (node (lf 35736342732825) (lf 140200551866543) (lf 62129722466349) (lf 3424613))) (node (node (node (lf 10268778629) (lf 1736788) (lf 10268778629) (lf 10268778629)) (lf 127554490237064) (lf 5839167571) (lf 2089175)) (node (lf 83418980732527781374738436) (lf 11879686289) (lf 123709890928797) (lf 3514795)) (node (lf 120409073885339) (lf 12550840493) (lf 57731273482279) (lf 3359035)) (node (lf 123705863938201) (lf 12953575585) (lf 132507057823917) (lf 3408241))) (node (node (lf 385041) (lf 1417261) (lf 1761367) (lf 68727732019293)) (node (lf 7822122132367603810436) (lf 3959840787) (lf 123710025195735) (lf 3162391)) (node (lf 10537361557) (lf 864793395117523100) (lf 15638257893) (lf 3342663)) (node (lf 11208532131) (lf 125908377247941) (lf 62129856897071) (lf 3506557))) (node (node (lf 14026940553) (lf 3288719399) (lf 8255168603) (lf 17114718399)) (node (lf 100615985504407) (lf 30239992635415) (lf 123710025113761) (lf 3178785)) (node (lf 10805829787) (lf 69823216705583) (lf 16040960235) (lf 3178841)) (node (lf 99517413499043) (lf 876635) (lf 1974385) (lf 1245208)))) (node (node (node (node (lf 4630814725) (lf 102266795671606) (lf 4630814725) (lf 4630814725)) (lf 15503581351) (lf 62128917192781) (lf 8892402629997261095088)) (node (lf 46731190509587) (lf 35737416605713) (lf 51132995575837) (lf 3252619)) (node (lf 87971199090824) (lf 11585104751532957909034) (lf 13134568226422340206628) (lf 3391797)) (node (lf 53330676293661) (lf 9371810785588751483038) (lf 68726792233005) (lf 3408231))) (node (node (node (lf 1187977) (lf 131956428636256) (lf 1187977) (lf 1187977)) (lf 32438747504683) (lf 12470404365078758055954) (lf 1761463)) (node (lf 117108525670547) (lf 16174817457) (lf 121510330736797) (lf 3211529)) (node (lf 837756402579759250) (lf 16980074669) (lf 13208364209916567371846) (lf 3350935)) (node (lf 123705863905425) (lf 17248559265) (lf 139104127590605) (lf 3391859))) (node (node (lf 1433759) (lf 11068262641749675245580) (lf 52232641372183) (lf 1711436586065690716)) (node (lf 1237015) (lf 1387139475112869924) (lf 123710025162911) (lf 3408153)) (node (lf 14832345237) (lf 1564735) (lf 1908967) (lf 3260747)) (node (lf 29140078338083) (lf 21878194247) (lf 13503521126143666995246) (lf 3408255))) (node (node (lf 1543675923) (lf 7449468971) (lf 14967087323) (lf 141304359002337)) (node (lf 963857191877664914) (lf 11437233557518980268054) (lf 1153045214564942032) (lf 3211559)) (node (lf 10671579287) (lf 106115691405495) (lf 1941613) (lf 3277149)) (node (lf 11611185285) (lf 1925339) (lf 62129856716849) (lf 131951865233436))))))
set_option maxRecDepth 524288 in
private def p2487343 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbe403580690f531e54356874307511c2615a81fd0461169602b88eb00aa00c438182f7002e005400c800300021c7439187250d761acc35b87bd0f321dcc29185250ade091c384870b0d2e1a6c3d486d90dfe03b410a84371136154c2248657093e1692475c0030a16143410a8247106a1bfa42ac85511d623de0fe881c91d708c415a882c90ab2024401885511c3218405d811a90ab20cc11847f9802a005c034806b00aa015c018870305f20bdc17a87f911aa0704106802f10aa1f9c3f887ed056a20fa46ac3a905ba234e433874291a3003c42fc0bd023521563fc81c100aa015c018870305ea0bdc17c820d00d601a400b801505c61c7c35687430752206a41fc2010461206e06f8063005e206c42285650402202441ec23910670abc03081ad0239206e017881b106520d63e5870a89b7136c24148339052203415a82308ff30704106802f0d4e1fe240dc565046d1fe623882368feb05541d487ef911e1bb23bec551046d1d6615c881a8d4f1a9c40c820110051a9e46d81fd101914de40e88df106d0c6e02b80030e16235446941c181be083402a805700621c0c17c82f705ea00043fc8257028a01ac0348017002a0064009802f0022000c0e083a107521d0c35686ed0e221c7c0aa826705ba11d42b788d307f21a6c3af86ff0d460854374812f062e0c6c29087f70a6e14ee2b3884a8a6f08dc08d835703e6217a18dc2570635129621683f086370e840a287f7063611c6475856510310c6e11b811b0636236c1ab431b90aa20620e0c0df041a015402b80310e060be417b82f5000211c407687f900da01ac0348063002e0054009802f0022000c3fa82dd11a21c7438f87210eb21d6c3af87610d761ab435886970d361a8c35387bd0f6e1bbc389877d0f521bfc374870d02aa099c10a88d50ade04bc18d81c10a16116431941c18a6a115c10680df0a6e07043f788f70fe1070612b8145038217dc2ca84a509d214ec11c811d10660b1402f81c690670abc2d0c1ad00c107062d0849b0381182e21685088383070429dc5651089070641e8239046e07d408e811b0382209405e800e83830afc0e0883e8a6f128421b85a10c6614ec29b860a8feb037c106805500ae00c438182f905ee0bd4000847101da1fe422b806b00d2005c00a8019002600bc001883508ea234c34d86ff042a14d447088330fea148628585910aa6099c478852090671fdc4198819102a23de1f188e387a215941f748e180ae000c06f820d00aa00c438182f905ee0bd4000847101da1fe401780130032005400b806900d620d423a88d30d361bfc10a8495086e238428588f30ade16441fc875f0d461ba4097831b0c661ef435d87930a4615443fb80df11c6046c05d8861046d23ce133852511e31c4c472c7c70f2d23863fb88f111b620f641e811c906b055437786f10d621acc3b8871504ce239447b85910feb1fd447988df104a238441a48f78afe1fdc4198819102a23d61e888ed8aca14aa41ec829038220f23fcc06b00d200c400b8015002600bc47a86ad0e860ea43fc82dd0e421ac4377871311d923d6376871111db055420482668ff323b413387150d661bc40aa8499093e128c47a87f90fda0d1c3f448f5906223c23fac7ed0fea23862b388e091e7206c2b388e29063237c41888ef104923c6409881711df070408e447180aa015c018870305ea0bdc0358069002e005400980030dae1b6434b869b0e161d6c46888d511a608340358069002e0054009802f08e2055437886b30e2a099c476c59d103a23ae46d884491d30afc30e48e78a7219ba472c4370891238e409881b11c30afc11c483391be236c41944718eee00c424c849f08e1237e066811a91bb070442048db8aca081411b48d9857e188a46bc53b0cdd23561fb81290491234e3ad86e500aa0004097824307f1234616e87210d621bbc389815504ce102423a856f07f11c0e001800101d6084c36e87af0e05233e45883ae919b175c2e888cb80b20fe436288c98f961d6a463c3c308a123161d6888505f9230e25b844e918312d422748bf91160eca3c6c78f0f1922f63a183b291771f3c3db47b5916a1ed245cc0c1001d22c645887da8e631ae439848b78f2622d63ee87da91671f84396c7c70e5922c63ee87408e4f1ae439348af8e3e1f4436f48ad8c6619743de88ab8fba1f32454c0bd089d229e250865c914b06fc03048a38f7a18ca35ec2bf035a0f02019c05900661b0c3e486bc8d9b016435586cc9143079c16f41d983b2088a44fc2bf0465227618f865b04b60eaa44dc4370c652266164866105c2225e43687d2912b1adc3b9489385920b82446c1a31119224644583ac911f1f443a1488d875a1974445c7430f9f1f443e74889840a0baa443c7930f3b1f743ce48858e82220e3ee8728910305540a7804b024a048c43fc00700b21a643e586c48d3f001c34ec69f0d3921f628f887b8e4621e63dd879890ef0b1c170474b8d721d2a43ac4af097a1002439c4ab09721002438c00707f21a743e2875c90df12d4333486d8d621c82435c6490cb521a600386ab0d51219e3e8871e90cb0ae430e486380b20aac0dcc6c30f921c620d5c1b903560182430c1f30406003a42fc0bb001d217610885d70a81216e1e8844c90b3208c408884b06c2215e15083aa90ab02ec064885383e6003a428c30d1039) (ReplayFast.packedGroup 6 0x15400082dd101613a40d78061055a08e410f83e308ae03b436b86970eee11ba405c11b05b2051406d800d0f2a1fd23f7c7ef0765097e00182f500620154000880b04be2042405c2d90022051406f802f0236036c00687f486330c3418c425f86320c3412f880b01d5209e1b083a8904b1ab445e481b8c86166c32d47bd8f7a149a40cc3d10f5207d43f4c00f017a114238ac1af00c10bde1af832c800701ac0348063002e005400c8013005e004417b80028b13192432e42f78aa2037c2b3855f0aca2124422881d0a6e142c17b852310221e5c35886ef023a1c5415685888e2b07f4118811d023602ec00782170b1301840d787e91081000e00180df002e006401780110b1220740fe823704760ae442586f1108a237c08d82dd01760f74007821b1092142c2a98543110e148a378c26b0a59167622486290cb910d621a82dc8b1300bc06f858911c220722c4c011005e004c00c801500c601a406f82f510320e84035803100aa005c0008237050a0b1437885151022207429b805711be213417580bb0676003c411821b0252212428588f30b3a16241fc875b0d361b64076845707c60b72378c811108a14dc296857f0b66099c426871509421acc37881549033206429088e10475206611d820510390bd601882f50fed1fc613387f10cb5205e3dd87d485eb0bd4416481383e20ab410b8234886b0fc41f783cd08691c0e43d852285eb00bc06f88ef05ea0ad403180110e06210440987f5023a07c40d68231042e0182409c069002e005400c80130de9202e3e586d88feb234441b47f391de1e5637a884087070e0c0304703805e0bd4036806b002e006438183bd8aa2159c2af856510922074422884b0a16148c1a38795109a1ab42c683bc8e070ad447b823a88e3087423846b984320c2a17ac81105ea20b2353c28702f6018212fc6e500d601a402a8017002a006400980010d7211d424f825e85eb004c00c801700d60bd42b3855f0aca0c6a238c38706150c6e17b884485eb00bc06f80110026006400a801700c601a403582f506361454353431b805e037c00880130032005400b806300d201ac17a847084bf0c6c097825f05921c5417286b30e4511c638188ef103a210423886f5892a1ae60aa86ef0d621c843b882e50c621122238c11d035a20dc030885f055e003c0fa823a85eb0bd440842f98d721bd217ac2f5108a11c417a82f910891fc63ea87ed8f761c523d4c3d10a5d1df615780608eb31edc389c7d10f290c66001806b00d200c402a8017002a004c00082e70e3a1c8435d86b10e521bbc389815504ce097c23a84090ade0fe418d875f0d361a8c36c86e901d60c64097470390521a9e08e81ad00c20abc290c23b0472075c10544718ace157c17b43bd8f6e183218cc2cf06320bea02bc59b0942015c13342f991c208dc11d82eb0176003c10d882d057e0bde425852110910bd62b2820511be0b64296857f04ce1c5435986f102aa0bd43be8831068e126c41c42f591b61594102823b050a128417a82c5077a047217ac2bf0b6620ba16ec3f107de10341ed41c18936055202bc1550e2a1eec37840038006015402b80310e060bd417b82f9041a037c035806900c6005c00a8019002600bc0e082dd0fee005400b806900d6015402b80310e060be417b82f511aa083406f80630032004c017801108e21a9c2a8855f1092142c3d446a7847208dc35382ad03fa07c40078061023a046c0d78817017a1fd424a88148d4f23844014471802a005c034806b00aa015c018870305f20bdc17a88d5041a00bc238802f041a005400b806900d6015402b80310e060be417b82f511aa1a9c11b42dd805e004c00c8015002e018c018806900d6037c106805500ae1c0c17c82f705ea000c0e082dd0eb21f9c3f682b5107e1fc417187230d661e643f982388ff3128433047f38aa2157c291850b0fe51d6601780130032005400b8063006201a406f820d00aa015c38182f5002201ac17c82f70006070416e875905c61c8439186b10d661bbc3cc87f90aa2157c29188098a1621223fcc237047220cc40481f1055a003c03087f910be20923fcc11d035e209c3f4c49502a91d6601780130032005400b8063006201a406f820d00aa015c38182f500d60be417b80030382206a388c6d90e131f2c37242dd90aa1f9c3f687090fd1070616e81c10752097c3a185a58fa21c4216ec2dd04be169439041c183821fda131c0c1012507060e0881d11c208c411b85510ace098c2c888331055098e29388f104c516963e387128383070440c88130aca20f20e0c8db105211c411b823910c20abc05d8061035a0452001c0310fee015c0e087f911d60154018870305ea0bdc17c820d01be01ac0348017002a006401780110b4a000c46a87588f7b223c3ca47598eb2202c3de8236901715443d4c7a90a45000e02b88eb041a005c00a8019005e0044001880b05c61c8c35987990a4614942a8856f048e1c2c34d86ff042a154c11c880f901e0ad415c882a901f202415f880e90171d643be82b504621ef60fe81f111a220523bec81311be20923acc80311be202a2d2c05703821fe4475805500621c0c17a82f7041a037c0318017002a006401780030b4a0b8c42a87bd0a4614942a8856f048e1c2c34d86ff042a1df42a98239102207f43ac47bd80aa015c018870305ea)) (q (ReplayFast.packedGroup 6 0xe6e167839a8517010446d41d985160762464c42f00c11ade2ea86b691471b74364c6c900b11e4625089268eb7134c1fc88c90f011a6634c80068e7b1f6c44947378e721f443ef470b8e9a1cf2372c3210e3a1a9e3ee8736856f01e43534011856e004234ac00703de1a543e486fa8d531f744514513800e144c354873f0f211a7609680070d3a1b9a20bc3f90bbe1d6c3e587ac80ab0fe402a870e804f00f4496811f082e009c02940058f961b94385812d000a091a390c65d112e0b9a376c6ed0e41251e26884cf11951bde37b8058928b025408b46f78d861f2437b45b78b6e080429949278166249a4a1c6430cb91b263d786c88ddb1bb42c444c5828a13124a0c5e5127f16ac310493d8afe14ca49dc3c3012a1122492c643124924e63118625082a15dc20049378052036a49ac0410239103e208840f07d524ce04a89318082047a1c3c389070e01823bec2bd0ef924be07d811c925b00f403d492392461492495c03d023d24a62b0852a924f0b84492c7210dda1972491c3c307e52486020823a923f0b0401f8238923b0b24172491b8c8619c248cc7c90d2a001a3a8c7c50ea1245e0208238922b126c32e47638ec60fe2457c2e1115e043a489c2c705fd24461648361054d243e2578482921b1e6428f490b80820fba288c50f0a2221c2484c31106c20b3c1d48885054d241e16382de920b0c4c17349038cb6205e45d860c854f039417e41b9854e06e402c4799902e1e62394c58d0cb51b863e386e08d8b1b1402c46bb8e521aec3a083ac9203142c29f48ff819a113a47ec87b05c91d763ae83f891f7065c1d648f985420eca47bc1a307591dfe2ac852c8227044c118475f8efe1a8e1fc86a30ebd1b8e3c786e291e70f5429748a5835e2292478c2a10b2a23ba41ec83d0cb523be32483610cb623ae44583aa91c3147c468c6270cb522f62578452915702b417347758fba1dd244dc1bd057a0f0236ac17d00f2018205bc007016e1a543e486d4911f0f442ab852e910f0f5c20043d9840e0f64297485589ae13fa419c0f700c120c61b683aa904b22ac39b47db8fb61f7438e47f5856201823f9c5a70a551fc606584508fdf00e41e983ee8587159c31242b385860acc030477385920b7a3b8c2fd05f6039c108820f10fd1cce1528715884a183237ac6430cb51bce16482e5112e196a376c7c70fa51b5e106822110921ade28585408d63193c18f46ad8c5619c2291c6270c56148c355c87b05bd1a5e2f682b10c451676249859c8c6319241b0865d11160eba2cec3bd05ca18ac318865d08921f4c29bc7c70ee10ef639087250d621adc3e987730b3901a615a806887370dd417e43918c561972148c29104710e0e1e8852a870310e424584488637175430140038062000c3fb4135826a024a179c59b0fe104ae3ad83f880db0b3c1b0832080d71adc379406983e208c202bc0c70982113a02ac6ab0ec500561c083828027132c3384011855a0182001c00301be01b4035806900c6005c00a8019002600bc008805510aa037c095880105b214dc4168343077a0d1c408884d00ae21141028833047504ae06f8801023602ec00780df029a04ac37686ad0e860ebc1af82f30fdd01560178055028a0c6c418415782ae0cb218dc055103a00bc06f869b108201ac0348063002e005400882f5061a208408e811b035202e4030800f0d720d7c1c8839b0c7e0ebc411884f10761d0432784cb0d761f6c33840eb843a0e44185405581be01ac0348063002e005400c8013005e004402a882501be20740758441023a20b43fa81ad00c20abc10b882b0462159c2af856503e20c6c40840eb81be20dc3f9882c80ab200400180df00d601a4018806300aa005c00a8019002600bc0088001029a04ac37686ad0e860ebc1af82f301d61b5c34b8733062a047408d888701b600343fa88210dea0c2c420821d0e29221e22087f50fdf1ae4410412b8fde0532001c0310fee00bc06f80030256200442ac0c5023520fe23c847509e120a606381148257000c06f8031005e04ac414483d8ce220e645a87cc9063037c412482f871a0e3c030482b8472075c11d48298fee2096400882d036a047240cc21d00c104ae01887f70006037c017812b02361e5e0638800825701ac0348017002a04ac3cb469b836e0472095c0030062015400b80150032000440e885101d61b6434d86e5025a04ac23d847505920b94392878f106e1dcc224480b83ea08da3cbc2f5103917062e0852c8f2b1f44376477791a60b9a38fc5b30a591bbe15c85bb0c491ace27f850902fa0712237c1fd086b0ae411d431988261044333425f844208da001c0310fee000c034803100aa005c00a80190026000412f85510abe159442488450a16148c3cb87990d621acc377872302aa0b9423a82c7059204bc38880ea85eb0b9c412871e84bf00bc00a801700d2000c17a801104be20641d0814501be01ac031811d11a211bc0e3817b086a1ae418c443583e208dc11d821904360ae421a83e310420b1c18688d50c6e0db4427446f802200bc06f825f11a2000c17a811d10320b6403181af00c2204c10b8521050e0c2c18cc8210632204212fc02f0026006400a801700d2000c06f8063023a097c2378201046e08ec1428061035e1e5441b446f84be037c01780130032005400b80690006004408e803100c6) (q (ReplayFast.packedGroup 6 0x7fc11d4a37811a114a51ac57b065928ce0ef869e9463165437a4a0b8122282a517c03f070d19ae33584f08bbb0dbc2ee866e945b00ec515c2070475262e2a9898a94530dd448f498b8b1a262a513c7d311ca1492209c41307b527962c689e5144128963ef87cf0cb122e645c844e94471f4c40d4a218b1a287250fc37b0d8a133433844458cb21f4c4728525088a22b250ec50b0aa6147a50dc58d0c86285432c4a198aee17d250bc7cf103528562ea87cd0f3a2842509c2cf06ea0c02508c50b0aa615023e2c03f047517fe3e285ff0d9d283e19d834710460d9c4164a0d8c7218fc42784cb1075282e0bf80fe94131f543b087cd116a154c2ea831b09d619b23e0c6430baa1bd44c587cd07461f0248ac6431229281e18983ac940b081c0fa800e8c5318a433646e58592192437282de940716b42df84008b7316e42d484009403023c24149ff8c8a161c32d49fd8c5a14724ebc90d1035246624789d68e9f24643a783ca93f703dc08e49f9823e05e408d49f7823e046c0bc87f493eb09ec13b854093e701041f849f183c607ac3c48699013a0b824f7c1e30d3d27b62b386228f5f0a5c11c47198e56220c3e78741075a0aae1b4836b0d9a1ad438c87af0912125c4e38763055627ae322858b0cb51ebe35a87190cba198c32286470f5e232c2cf82aa93d3068c1d949e78b1a1bd24f2c7990de9278e15287af8b261eba4e8c2e113a219724f0c72f0a85277e06888c28157026c055869893bb122c46547b58fa217543da49db818e11524ecc48913af191c32e49d58cba196c20484890eb9274e1d583b313360da40d288ca93a302544e7c485089d273648282df01521e224e5c6c50d5e1a643c4809905c1205e40b866293930dbc1b888ca938b160c4e249c7853a1ebc46589c58c8a196a4e1c3d10a6527060118029046d26fe242844c9203154c2ea89008d6f154c35b49bd812a113a4ddc867120926e63cc8662936f1bd41b68890936b033417549b387da26c61e1851c8edf124c331451b8c661aa4393876f0f9a0b94224851b0cc1267e4cf88f6882310441ed49af8fa2189c29f49ad823e023408149ab8c9626aa1d8c36f053a0ec24adc58112b503862ea87d10ce6192c07049ab8c9a232a012c0cb08a2009408d49a9895e113a4d3c64d0cd91fc61e987f08f8b10943e249a58c4a186c14485f49347067c27849a1833e02cc1d9899f91a60b8206ec5910c09036606c800901b922ee05687a08e3f158c38f465f8cbe22ec3044141865a0ccc0a0499d8da61f4a4cdc36b03260eb24ccc18b023d265e1508595075e222c32d42e383d60b8a4cac30d016626523fac2c10fe926561b687a093270b1c1b682fc932310b41f9472f8df21cba464c5030a121384464498f84a6076a4c6c2d105a61a6245fc8bf0cc5262e37a88bb0c09262643c87d50cb5261e32d88bb0c05261632d889705bd260e190808513030c7c190856f025b04b43758762831b048c0c6814e919b18343028425083e2332446c493111925f61b2897d07591eb63d685de92ff1924453497d82c60c824b0c2cf01c625824bdc8350d8915ae2b588ca8f570dd433745a38b460fe43d5475f8ba619ba253c75f094d25e60b5832092ef12742c9865892eb174429f497383421aba4b8c191075925be2b9824692c30dcc17e495592aa25842c7812a92db16cc333437b86fa0dec362496b8f121d724b4c19f0759259e0c8836507592596056889282cf059c0b4867086f3193c266837892c7193c1bb85d90cdd25864aa8527078a04aa4afc6d30fc12576056894a92b7163c3ae495986ce12424abc5d50cd925562c0850d0a3d0de61bc867092530f3c4944953879e155c29549518baa12443dac7b50c09253e46982de929b0d9c47d494b91260d9c46983ac92930dbc1b886ae928b193c1b38012924f1d64302491f8c9e004a248c64f0fa1121e24384910ec51f763278367075622c43e8c5d50cdd06060c081870905038626484cd1195022e21d80e101151f2e05682e08f9315cc02c87b10bbd1f1e06f839a8f8b107c465470d800e1c3412347c3848621c2388c12d0e2203b23e0c8b50cdd1efe23c869c8f7708fc43f47b982fe024408147af853a160c46547a78d9a1e2a3d2c0df12891e8e26c84828497092c0f8821903b51e86163876b05c21e3e433872a8f130b2c166869e89b704ec25484da8f0f1434354476d8cc6196c24784a30c8a1d723b5c2c705f91cfe16382fa8df704f400741ef92321a7c37d875d0b3207ba379c6490de51c3e39f870e8e0f1cfc38346eb8e7e1baa1fcc78907f101663c48058800f1e2400347698f121e1a350c7af0d4110fe3e2843e8eab1f143d147018f8a1c0236dc7c50db51d363e287548d8f1f2c363412b8f9604aa34cc7cb0d311ad63e486b48e2f1d3438b46d38f8e1b4a010c7c700411b463e886d08e731f4439c46c38f1e1b0a352c78f0d4907563dd81d480eb1eec03a47618f761ee237cc7bb0f411b3e3ee86ce81171f7404546338f8618ca369c7c10c651b463df86328aeb1e9c2ba46cf8f4a15d221fc76b087d1b2e3b6843e8d8f1da421f43f98ec20fe20eac6f903a9022e369808a80eb1b3c03a46c38da201d202cc6cb00b11ad636180588d5f1b1c02c40218d5e0082352c6b50041001e35280068d431a840034827861a209a46dc567123d) (ReplayFast.packedGroup 6 0x220c546820d10a2264c06f88b500820db4082856515562c3c1078a8310ee07740f28095014208d434c81170db206a407687f5099a212c2ea867291470eac4cd829f0532228c07642e3816a0b8a588c7730fb62512569c19f15a521fe186871d0e8221dc54183ab016a077c14f829910fd2c3e186836d0e3a21b4441874513262a344cd83ab041a084414b829f0d5e08d436d820703ea03b403e800e924f17544934b0b804a208257fc0bb01ea010408d4533833e126c50443d587aa14ca579c437087603b2569c837103a2ab60598a7f94fe0eb216ec2dd005a0fba104c1fb0412003a547c0b310ed2a1e0c98a8e941322444a1407180e2069a40fc36d06ce207a012c025109d217e020813510a500960208025026a217c429c0cd05d62984429485f8c7e217a4afc13507de2ab416e485f95f2210209ac0bb01e6046a012c841105a009431e884d0c86212431f83e31076132c09a8801033e245424d87cd0fae22d43c6895709e20104425841d0ace0fc209ac84d08ca20dc321813501e603dc02088e310be2c1453b884b14121bd209ac465106e2bcc09a87df10462b443e78588804b20b431e863f07c6257c585881d109220ec56b8041004a03cc07b830910be212c2ea87f1001e0e7c543881090bf010457f40258082217c012811d001e1ae4569817b0496071c4088afb10962c362ea8a8695ff159c3fa87ef15fd2c2e31f83e3108a20ec56b8b078082238a4afc63f00ae2c1c40e8849107620dc28584370682257a584c5670fea08e2583c63f07c6010457e8b05908a15941f78aad90162ab2581c33f10212bee2b38afa9603032c0074aff9056003a4afc8230c9e0b244af894495fb03cc05c811a90fb18ac313887c90070cfc40146ad875a1d043a188b510ce1ab416f4afb88620fc257ccad710752bde369873a954b2bb4552439f83e2004411842ad843207c41258231055a0e7a569c17b15a60e7a57ac3ad075601bc14c81a694fb283c42641b381920baa09ac0c7036603ac09a8a7d07260182579c0c70996251448d882306be04d453ec1b30d7220640d48115006e003a0d9c03d0365206640c830a92f7143c2ed86d114f90d8e35386a906420c94286836312f6091a578c18f03361aba533ca6705bd2bbe05d80c9001d2bb64698772930725a44588944826b03cc09a497992f2260a575c0c101a6003a574c037046106ce0d981169137226c0304ae781f21df2572c46510752436486865a95c700dc08f45a1837a1682432c55d10c916ae2d5881095c316d42d3840095bf03d408d4add86aa20022e0c2010b812b6e1b4829d07552b6606180b9001d2b5e232883695ab07fc00749db8982276a2e1c5310b8616bc20084a90899202e10c880a95a701740e34ad1890a126c567c797089d2b363e78942959702944004ac985722042563c33d10452b16233883a9587119c41b4a4f817e293a560caa310812afe2bf85950a5a2af610088108b6316c44084abb8692200255cc4850b112ade1a6880087af0f5c2e18532956b238416f48c9811a03521e9c3d308a906ae0d588c890fb21f416f44a78b32129a559c46b10812ac6226802b089d249649282de955f00ac1f64aad87aa003a4a7c94f07652aae424863b10752aa61e88454954f20dc40084c110992a961b383ac954711ac41b46fd8e0225222e6c1a5054a0eca0f6c0e50b99001e00386fd03d92a8632e832107562a7e23a89e2953b12244f14a9b839621fa54cc593152f128c3314a958b2a196a505ca0b0615299e53382e6919f233c2484a93840a1c7a548c36112d12a3e0d286cc94d30b3c5344a8d861a0b1c1b682fa913f158c102889e951704ac14c829f0d8924260cb8908911720c444586f49513025422a4a878542249a542c2c7061a1aae52281e70d55249e2c88a450aa6249a541c2c7061a0b7a540c3ab1116206a53fc8d310ed2386391886d10f21f4c4704a7d8fbe19ba53dc62f05f529e605687f694ef2114425858d109929d625b850094e7190c0094a6f8b5e29ba538c2c7054d29be2e1840094db02940cb82f494d7213c4208683109529a61ba82fa8723219c3e7839105c1299e05787888dcb079c3724a6583ca1e22511c86d1445298e2d3852c81df1b7407746f78b3216f624b8662834f1bdc0d345ab8b7a16ac2004a5d8af20cb209bc137090522ee25786668b9b0c3c45d409b86262592045c09b0115171e2e383fd0b99271e15289c6933f0c4c4cf4a2d861a29724aec31312b90c9e16a832681170b4c04549298aca28b23d1c5b5125115b625487a2864f19241208326851b0a3414a857c8a2715b42894975887210ec43487570ec60f7c4ba4a618192080c175410393f2040a52fc3d108a129761b087a08d771aec39f4a5b912e198a02dc05b007a040c08e4601895212cc20044d58f1613522ffc6010bfd296615a881094af292431f8a4294ab0af43e24a538aca08ea528c7e50e161ac2527c0cf001d293631f8a4894970cd44114a0b8c7e282a524c4691075291e4268847869620423acc595108d0c6e2c88a450eb20c6a522c1e70b222872521c81d061e2082520c1dd144120e641c8490942f285c3ef4a3f93fe27522bac5d1048615d247ec59103ce23f450e4a3d83ce0b9251dc4c709e112fe25f84b1080126e6228844f078612144dc851c931316344c48a209473)))) (q (q (ReplayFast.packedGroup 6 0x1f443ef87cf074a229c518831481bb0a8406e40eb8c7a10ec3fb8089135e2074424804109de213431f883b07c610dc252884b01d604443278823161a2c0a088c041094a212c3e887df0fc61be408840eb80820e844228b050aca00340798afd0b82096c075835682231c4c02084a51096175440e86690742142c2a98a450dae1b4440882c90222208c1838393055a03ac12d44ef80822124321880d0d36200431f88a707c61f3425288b509dd2036020884901f603cc1f18b05094a0e94425443b88761ffe31e884888771fdc04489af088210ec3ff47fb83361fea3ffc535109a0d4440887c10c7e010453082a107c604d44af833b160a1544411859112a11ff63278ac08ff70a7c1d7443b8a6a1fdc04489af08761f02252c56709491f0642580410ace10b41f887358c7e0f8a21dc6430fa21f7c3e788a714620bca1d2c5530b1a1f0218ac7fb069e2032179c81104970d3c400422189161972044c36d10420d9c04483a306be1fdc31f8221061618f407980f707c620744248041160a044440889271612212a088c30b01e6208c1258ad50221088631f89af0432088410e83e304b7229402089fb023e0474030808d085e2abc00741278baa262a088c30b01ee03cc411824b00222ba4007408994fa02241b688208113190c12d83a306e20dbc1b683670112077416c8823062a0ce440082050e6a2114364804505e502263fb865504b6095c1d0808906b2031417540898fee096c19c808905d60d7c06480bb001e086435c80f7022208c411b87f50aa21ff2044c7f704b60e941758643094219743ec82f906e20dbc04a8aef02aa053c0e4863d00960134022884912921b3434f843b024e02243b1850f11591ff63ff863d0b2a1f043fe47eb804600ac4c8425b86da0d9c12d87eb103e0cdc40247eb86ce0d7c3f3880703fa0bac05d80c9001e086435c80f702220e7a3f3c3371021096e3f583370fcd041e1d583ad04b61cac083839a84b7190c39c87cf0d62096c32d4ad183421b120fdc1fb0a592b36167882295830cec41149af8cd20e8422089ae944b190c31186250b9e15fc512866e8a97152c30f4a9b8ace186a3b4c4d30ed21c123d3c7a709a52a2e1a8881094cf190c3a08743116a1f3c1c8866f0dea122c24e85db0b4607ac4b54a65894228224eec43b0d5125ae433839105c2122c4b542f58c8602b418988ab05ea21b40d087d3128625dc4e289dc94470c4c04d836710da1d1442b49f18f96299445549db84ee218a4e8c62b05c926be0018ac10fed260e32684c90ce125ee373812e928b054404e812e91cf266c54589d291bf22842cd8a5a916700743b5807f1165235e3818a828007000c42748b3861a0eac1d6873f00de09dc54d48538b3626da1e3c3c7016211223b8c98d0ee114461868643058e1e441b6897b11661c743a087cd150621dc42986f512860074050848b093a07bc28881cb0c661cc454648b3858e0db444188b50d52235c54648a386da220c45a88e71519214e1b683ad15ea05940b388b3132520a618683ab075a2b6c0378779831e111a388c5d50f3a22d44d746ad83e2086c11a40258c9e25643ee87e5054a0a743a587270e160eb4170897d0049000e001884080af02ec17540258166069a009ca231141000e4168003004a004c3568057104221341b6883b14e62b4456687de8d5b20740018025002620841b6830d109a14cc40080c70d5a220c4c9804101be113c0ad88288d5b190c18682c70e3a1f344e8401380060094009882106da015c19d835310762004411819f06a2251440887e50e961cc41d782970542212c02088df0ace037c11c84ed841a284a02bcaff10a5011e0668930802720740018b0b06da0c3402b883b099613b40cf898312d21aec3a08743110622d43ca88671326004c33980e701d2192c32682810d5a21dc0e580af0d321a7c36286e70eba04bc24c804702a113b640089db06aa0f444088341108a208c0f38b1080af2c2c186836d0006041402b8801033e25a435d874310ce115c1868441150621dc0e5809d015e1a643bc846c888f1b1435789f114cd000e41b8003004a111c41644eb8236037c5094447888e1194410884d107620741b684930082250c27583790f9a1f6440888b50e960d3c48d880109da14cc1d78297047615442af85650ace21244258a770f81111e08282d908ca20ec410884d06da124c22388a309d61c44556c33d1021228e0cf81a889d701041b689430f9a1f6445a874b123613b41d683af10a213ac57f88608e230c3442686430926197441187110f9906a61868aac800720dc4168b0b06da06a41a9880106760d440cf88231022119441d804106f213ac1d787411106000a275c297054214ec11d437990c20ba456f4003808220ec167864f033e0db408286a7116a0c8435883790ce2049411f824109d62bfc430887f041a284c07686d90dba1a64364804b00060a7c3618749075d21fe31d82371092159c277c7d11095111e4288ad3100106a640e8ae516160db44288ad31002115c56e88110352111c2778a7e8e23193c163836d11061a9c45a899306420de4338808508f21c420d4c85106da06a438e874110ee266c050887e835321441b68105110622d44c981a9108a079c541872510da22543a283ab075a266c451829f053213b4050843b0ce211241e289aa8353) (ReplayFast.packedGroup 6 0x72c0e9884512aa193431943a5878a163c1d247118bee091400082ad07560a8438841359106175409a87d0804b17dc122802510fe1ed43a087430d4e22d443388cf0dfb0ab422d88230c9e0b2444987730ce20c7c19080b5039a1bf2467c5f7000220041a9881c8ab315642e047b5855a17dc12287b510fe00944d784e907560a9414e87be916722cc40347bf875a1efc41147b5804a17dc12282ad07560a843da48b38c9e05a4338487f804a207e2fb825b00011efe0d381690c9e0b2433887378e6e25f237ec16f0f7d00962fb86fd004a1d0445a882312b21ffa012c5f700021bf4156824507560a844d784e9104620441a88025103905a61d683ab00de05a2406c43712e91aee18686ba8b0b0c4c53645758b0a15d216dc2db1165200e18989cc8aeb19442ba431b8aa60c6a3f1c03f15f51f2e18689928dfb000412282ad0df91c4619d88028dfb0cec19f881d102202cc42b87410e8622d443382e10c56176222dc0a1059a0b82027c01b009d09161b380010fee208c122825b86822002122c36710460db4410863d1092175431f83e310760004507881d055a26bc1d080b3048a1d043a1879d116a219c17382e103ba18ac4ab845b0aa2010419f823707e208ec10e825a848b0d9c411836d1042283c40e82ad04891a46152845f83360eca122c63d109218fc1f18041067e20441508b0d07662c140c580f302390006000884c826b19cc388862b0c9a0bf422f84d28003212c1568001026a1a4412286f08d230ab400081350c8626bc274869110420b1c3c882cb0dea250c53b86fd0f96212237ec2ad135e13a428884430df91a4615680010ef2204409a89af09d21a444068823004b00943ff46918c861f3445a85d98fa21ffa000c36d026a19a41d08691055a26bc27485d90fee000437847cb8ab22afa378c467155517661b3882306da208415689af0c7e18f441d88490a1a21142ec881104021f2c40687e30aa20104378823a901b190c45387c48fc7175432187cd0fb21e7445a872708b6255a3e5c0b30f8b0cf4400445b85c218bc22d853e8bb3175432182a1146216543e687d90faa22d43a5876112ae0ecc30484c7031610742834135855a04d42ec869b0ef21ed6179881c8f5f1a6c39045d9826a0d9c32182ad103a208c2ec8721867220022ecc197114e1f643a583b305421f9a09ac2ad135e13a409a85d90e411e9e3e687d9116a1d2c33785fd07551de615088eb14611c86165872114622042390c801069e20722ecc643055a12844538a090f9a1f640cd818f110622d43a587d10cde0eac2ec82a1103a204435786db0e021ffc410833710460e6c53482cf15e608540e988ac88270104209413586da20743fb88210c7e1ffc29a850d00820f8c09a8b048dfb0db432187d10fb621da09bc4ad026d1be640d81e70fb21c9c48242458c8609143e887db12c9091605686430baa1f443f287df0e961f3c1c883ab048a0eb2370c19115a11b5e16387ca8d9f1d2c39383ab075a0a9414e87788a1b17542c686430dea279409387cd054a0a743ce88b50d6e19bc0e5836d0a19084e38082128cbf068443145838afe1bd20b4c169034d108e0c8897287eb0c7c17ac1d104290b2e32187cd0fb222d43a5866f12360eac1d685d902d20a940d3424592ee122c14e819104890006321836f06e2000415289490d9a1e2c07789e30dea1f3445a846709a6255a122c9e3054a1b1441a82a1138e04ac3e687d90a1e1b3c393824505961f2a077c0ad09161be4390400186e20dbc05685d50c8600041fa849d0b260e4432f84670fbe108c3d3895680030dc41b782f5015a160c0d083b30e861d143e786d707221b844e28001002e122c351846701de043a2c1c37106de0bd42ea864312921b343b386f91392160c4e287d50ec2109c30446f9815a122c32e87d90fa61c9c29b87cb0702007c3c446d78f9e27144b5469b832e2992012c2c906ce0092286c6fd04250c6618c83da89df0d9c4674023804608c2231c1fd05d510ee2b387f508760874119413181fa04c4049443b8ace1fd43e2806086f3019c43142ad81120c44143c82104e7119c088c63f107503ae14386228113022407581110fee0ab44d782730d360a2a139c821135e11044228463109a0d4c400833b06a2208c408864f059e157c020869b046e08e40ee886105ba0ba41bc829707ba13bc08d811f107609cc15880df087610dc42587410e8616443ba86a90b4a099c230850d009a01144a3469b8082087c10d88a515de047a277c8a5023e046401e80f100c1118e4d786430abe01042098801114e1f643a5843b023e02ec5778861043608da21dc18b114a0ebc10f87ae882706dc062811e874b27f4224411181d602243fb884902220ab64288820822326bc088884b055a0814020826b07270f8c25242ad8222212c4d7866908820ab442683158082159c21684a50d1226441f1826b0406104c1ed83fd134909ae2b3804104d608da156c041135e044432188451096142c2b384a508de26441f188110786206c2cd87cd0fa622d4472852503ba21fc135c23b050a1fd445280f981f20472088c3a1135e17dc0208111051608142b2823b050a2294111811d001a07ec13582c500b610bc23183f08223044442688450aa60ab2183c34f10210ab61a88811054216443fe87b484b710bc16241118c86)) (q (ReplayFast.packedGroup 6 0x166344896c805b026c40e866907421fdc00184e9109a190c016882106da21441638a83124a1c744368867110622d43a287d300de1cfc33783ad0dea066c0c7891909460a042b5402d805a1fdc0028169160d00b642688450fee19a41d0800302ce18f4425850d10910096016800e800b20dc000884b000a0094426805903ba1c7a02cc025109a001441b80011096026c40e866907421fdc00186890b6602241e3871d0e4a22d444a8561085a14ac312861b07860a242e788a50c16141c24284bb098e20040598629089100960028515106e0004425809b103a022433483a10fee000c27486430ac201640ee802504d62084163879100de219c3e7887708b61bd432e8443016a1b4428881cf0a2501be3a1872b0fbe20c41d6873f00de09dc326426b8082129412f826b07c50096012883680b31fdc04d881d0cd20e8400188370002212c274805902ce20820b4c63d0e69059e020863f0c7a0e4a02cc64301120db41638a830f221c744368883116a1d1439f86710cde0a040b44005906e0004425866907421fdc00180051092157402c8689085a0f6c30d86230b721fd425581af0c15016641b800110960014424855d108a026c40e80890cd20e843fb8003109a1ffc41083f503ba079c40882b900b215fc020842d094a152c11a4059858e0db432180890dea222c4db87cd0fa601bc44188b50e7e1f2c0b3827700b10fd6321800106da0b1c54189250e3a21b4245849d110622d43a287d30e7e19bc41889ff04ee105a1edc6890bc617ac45288730a11001642288370002212c04d881d0cd20e843fb80030a6a142c1fa884d0d12001441080410ace10b44c886ef078620440f38a830e3a1c8c44188790f96149406f857f0c3626941fe85e707b622943f5811687eb211441b80011096026c40e80890cd20e843fb80030c860014410836d0082159c252899107ba0f0c1fa88a30e3a1f3454185190de90fd628588d703ba079c40882b9046a08344f0873e800b14d40028836878f1dcc17388230166096a18ac85711a62a0a0e9c9a90d1216e4437409b85b2026c33483a10fee20dc066800303a6230442641d38fee0b6404d883703a620841b680cd111219a41d08003019a113c2428643108a010408f865d031613f427d87cd0fb222d43a5866f075e173c14b83151096289431085510aba21242bf850b13710c56321899708c620420e9c2d901361fdc42f8836826b10244c040598d92016436e870515e608540e986d281372074012809b104204d44268315135e000419d8823059e0d44408835310021ff427482ad078e1d043fd83ad0756063c14c86cd00b21e2c3d9870508261f94398870b07e9104e33786710bbe0fdc2b9857109a61ac421b8af6878f0b3c44186a7116a29a4358866f050215cc1fa85df0e0e1eca18ac9af0002212c3fb8669088214d45498314826b0f1c411809b10421fdc40e89af004a04d420982cf0c860ab40008a65114e063c0cd87cd0fb2220c35388b50e9629a4358866f106209dc3e44135813620843fb881d135e009409a8413882620021e3c09b104220740128317078e14d43908643135e13a4156800114ca1284453818f03361f343ec87d3116a1d2c17c85370cde19c4418827b0d92016436287850dd21ec42ef83f70ae2134c21b88ad05a6263409780b10892006c0a943c790921c8409ac6430fee000442589af055a299425088a7031e066c3e687d3110622d429b866f0ce217742ed813510762bfc430826a826b1b1421b8771078e251a04dc0050a6a1ffa012c36d104218f41b68821000b1fdc00087c1135d000609a85d900020094411809b12ba193c51182c90e3a065c0c886a7116a1ac419089630cde19c423c86e10ba6001209ac1351039176600083671045000640f8025014e04d42fe881d0dfa1d043a188b510ce0b8443b862b1042176409a881d004a17f437e874310ce1e54000831716060dc422d80a7032e27c43738949008a05340aa848d025d1bf601281970bfa0ecc00082a1160517f609a8025048b0c4c40e413580021c4437e8535048a115c09a8821135e13a41b68025062217f441182cf0c9e23ec3a088830d4e22d44b0832112c619c4094876907e91bf600086fd0e230d4c40046fd826a2124410836d004a0c442fe882312b222c447d45fd86760002122cac5004904d60888467004900062fb8000804b17dc0008245026a17f401287410e861a9c45a886710020d4c37e881c804b17f409a8025135e13a42fb824500020ab4319464d82ce069a319c80110ae0d541d583ad100e2014152829d059e193c0d38737116517f609a881e82cf05940b385598c560bf224fc8830d4e22d4578870112b20fd6167864f07ea29a209ac559004a17dc12282ad1042208c167864f026a1d043a188830d4e22d43ca8a6907360c7c190896312b219bc0e880850ae604a410a86ff0e0220d434c812b15e2091c025849f0162055209ac559004a20842fb824500020ab442c83ab075a095c09a8351103915662ac874310ce00941568821151e17dc000833b103915662fb8245055a1c4442b83ab075a04d60c7829d054a02cc01289af09d217dc1228001055a208440882c7132a21dc57886c50d9a1c7439187270db61c043c58883116a21e45798a8d026a17f4339866f0c9a11742694135916a04d442482150ab2) (q (ReplayFast.packedGroup 6 0x20040cb89b7075a15fc53b8741085a159c15c88b50c3e173c33740d3908a030440880ad015621340018107104607f41a78801129a18f424f80d2820f1f9c060c0ad109a02ac001881b0f9a22d4060882106da214c3bc891b0316065c42584c7100210b453a40c1909a206c3e988e50fb21d2c2cd80ad0156000c4ef863d100221240cb850b0a1a0ecc42582970ace03040ee82e901df231c29240ad815621340018311104202b440881fd0c7a212428680d39096159c15c80c0815b02ac4ef83a104ae0d6442680030156206c3e988e50fb20be43a587cd116a166c05683111042190c18b83391002065c3fd8997075e212c14b82990ace03040ee886105d201f42278451090a18041e185690a4a034c31d880881a720ec48d84cf09a21b343628709025e0544026876281830bac11980d30182086400740ad80060c4441080ab109a0d9c31e863f104621241f183370a161434408884b0b36206c2168567094a1f4c1f5803b11ca0f0c1e6852503ba0bac21d80c109b6003c2008219131d02ae42680ab106e000428a86430006042414388210622041c40e80ad01de07b443b883b0e3a21b445a87d30c7619bc4a186f51092176c245849d0b45041e41b810900060a1c4108311020e104c4084107909a20dc0848003050e2084188869b0c860b4441182cf020e1d043a188830d4e1f3c1cd832112861bd423a849d12f1041e143882105a2208c16780030622042408342d18212000c143882106221eba077c003015a03bc3a188670f9e0e444f889eb091612743ae40ef8006190c2338a07075610240c881a1053203bc357428784e6000a084c00306da0a1a055c845106e00044268643000602ac40e8313015a1be4168883b021220841b687a110ee038c38e886d0c7622d43a288490bba20c432f8a068213000c05686f90626190c31e884902121a6c40082d7140e0eac55681910342208c39e83fc85af000c056831300021d0c53389ba8213000c05686f91022190c1b8836f05ae042440042d7815a0c4c0cb88a709421f643a5872705f20ecc295844685a3119c001410986ce2b1a055c837108a2134001857108ae162c084882106221a6c400830700060c44000864310a6206c54082990322068437087cd0fb21f4c36688b50e9614dc3d9866f08120fdc24584390bbe142c45682d1131a02ac1c041098b16115c41b8845000618f4424850b055a1a6c400833910460c1c15686430006206c54082990f9a1f643e986a7116a1d2c29b891b075a1024370848b087211e4456832705ae042434c838187920e022c5c36d0c7e20822b8cac50005144e1b783710346144a16dc2c706da190c2c68729136e1f343ec87a70322220c3a58727156a0b6c43b456b814a21da2aec44d0a970f34200452b80ce0552289c0a5093624541c887d90e861c9c17c83b3088e019c0e04511885a1f8c35944a78592190c2c687290f9a1e9c35388b5156a1ac433781e312dd0ec632187290fb21c9c3a58313032e097c1d983b106e20a94223449f8c9e1d043a188b50f9e2564394884288c70004549884a88870d9c0f38aed10ad10d60ee82e6882f0a840f3858488272134001869b04951026321888d075a0eac0c881a105321b24366878507b6134c41e43fd8fa2177443143f589120f6a140c1e503be0a021edc59f0b161d8a1e9c3670c861cac441872d0e721f3c3a087e1064227fc37a8943129a246c23c84a684eb218c13d827514a219ba135c3131036079c54087d9053209ac3a58191140d097e12f8166878f0dbc1b883131036079c3ec826b0e961c9c1d9839f9006108a0b7c5b50a5504d609a8313032e02944a5413585920d9c18986430e821d0c35388b510ce1f3c190891b11261bd42c4816f08f2026409a4393814a1e82165c313032e029453f402d805a113a140c31306e20dbc4e5426b90360a7c3ec86af0e4e200a0e7c1e303d6079c0e7425f83c607ac0f38313032e02941d68743039f219c3e782e10dea27fc48c82cd03dd059e1898197014a1ddc1d640bd956222e204dc4b7118600b655880bf001d00162cd89d68007000c425802d03ba001404d83d10ac214ba04dc09b103a000c425802d03ba1fdc42281e7102201042b38434811302f45804003805a07743fb809b103a19a41d08003000a059c25a88a900de003c020819b108a079c04488111042214419f8823039e21242af86ad10260a5c45288310e821d0c441886707361e9443b41cf8136207433487f7000a059c01683a1000607740cd88450112079c408882106da214419f882309d225643ee87e5054a0a743a586cf0f7d059e2fb802d03ba1fdc04d881d0cd20e84001800509d22134020819b108a29dc28686f51092059c2af825f1041066e2b287a882cf1f64393874b06da214441482ca805b1fdc33483a10006001401684b5115201bc020800f02ce212c344860b035e05a20b3c09b103a059c410885106da00b433483a10fee000c274819b10461dcc552871d10da22d43a28963093e18ca0cdc02d013620740b3882110a20db4541886d0e8a215c58141678fee001433483a1000600b425a88a900de0104007816702d2212c04488450aca202a0b4c5670fea20aa044c7f70082001404d881d0cd20e8400184b5115201bc007821902ce0e7c0444167835e27ea044c811161a1ffa037c0cb07a5) (ReplayFast.packedGroup 6 0x192439588830e721f3c3a0889c80932084166884d102201243348339103a0b1c04d8a6b04d216540ab836908461c040858845150a079c450871d0e46220c3f682ff05ea0982085c1ed106e04bc420409b86722074408810b10960b4404d884485a32a1409bc6351091026e420881103da0b3441b8339103a042c425815706be04dc04d4253920e07944e5415785a2215a085c18b03da20dc42084b70c15026e25b88c3089a026c0ab8253110d0126024882303da20dc410884106c20b3425b82d5103a03442274075854203743ac860480932044410884d059a0b5c150859507661d0c3a388670f9e0ce4331881d05aa2a0c32d8877138a0da41b581df03ca191c0858099139621c4202804900e90b5e0f68841106e12dc334884b14d610b42b381ab8d2e06aa16ac3ad05a322143b542cd81ca0682161c1eb13dd04de26c8136855b1d043a188830f9e0bf43158728850f073418f428188620b0a13dc61309fd09d60aa840b0cc105ee0bd839c84d7224432d426990220a84535425f808a00ca126c57b051e17ca122c495029d0886537881083db07b40fcc001109d07b631b8ac482fb12740be41d38c72213a0e7c3111041071642781a18c6e20ea099c133100105f62cf866282cf191c110415985aa09043584135842e076a055c0ab020f02d4056c1e505cd02ae34f878903be0b7a001c567008211ba000c0010006211405580ad0002000c42d884480b3079c18a400380b220841b68001088202ac32a8003026a207408382cb154d041e02c8821026a2074163836d000600040838841137a267a083c135103a0164410836d0006041c1658800826b0164410836d00060c4400080ab0676208c32782cf026a21d425a8665108223dc3a086a7116a1ac4337823d0b9e15f209ac059104202ac19d8823059e0db40018311000204d442088f70e82113c05e88830d4e0ba453486b1041a08f40ed41358002016441080ab0676208c167835310020db40018311129a1d0444186a714d21ac4106823d118202f417481da80b302ac000805910b602b633288f480b302ac02c8801015a04261aa8810815b02b402c8801108a210400181a301560d4c1a0881d048a208c0f38aa4815b02ac32a8001088201645538801108a02b440e810780060c4c00080ab06820d5441188110886212c0e9868902b2182a056c0ab0e22016602c8841149a000a02cc003108a02ac00084b500b2212c0e98689085a0254437860b09fe15fc0be844d0786041c40e80ad120a1c8c43c85250a161ffa083c2e9087501660558003032e211402c881d0626029420b894b0183204419f882280b302ac001819700b20cec41184ef0ffd01661508a8a800320dc000884b018202ac0838801135e12ec02c4107906e000c55988370006029c0cb8145055a000442580c10ac202ac2d983a10d1210b4312861b0e3e1e8c14b81dd04d2041c40e835711561c94436805900d61d1424284ab0752053c200835f024228d2083c0ab0182118c41b40c1906e000442580ab00060424410831106da26bc344842d0182200425d8353103a02b40f68a83107621b43a2850909fe062c26b83a90b72041a060c001109620844d7842d01561a241b68003062205140cb80a70182207405682c71506235438e888305f608342168689020a0e8408385b911b612ac35940c18006065c000884b135e10b4055868906da0c443fe833b06a2208c40880c108ce20ec09a810707521d0445a86750b9e2a6a09ac6890b72199442a4109850e20da060c42d0d12065c26380c109fe1d0c33283a9020f0a5c16140c18f2a13a405384c709fe121425c84ab08ce06340a78155080204a402685690eb502b640e884503ce20442b386ee8157000c42680ab015a210406083d1020e2084188836d11ee1d0c42d87cf090a198c2bf88ec8183000c0568841034621344228109103a0914060881102ce281c29981350299059e001884d021220740608811015a210412283670a2605363e288228213213400180ad1082068c083882106220db4429853305e5041e00180ad149a2102056c0ad029a2072056c0ab015a0f440018109020e20442e181f903ba059c04d8800820f04240018313015602b41e8884d0c861de4083884b0f9a1f642b088b50e961c9c297866f140e0eac0ee827b073d042605580ad07a2042440882010b85053605680d30155042605580ad020e1f643a5872702122004097c4b710b504260018313032e02941d98905053e0a02083c0ab015a21344a1848510b5034e1e88565040a14ba056c4e9015611044268003108a02b440e831301822044069882106da0b1c16582db10020cf4411813507a6281c1d58967151a06844ed40d38006211442680ad103a030440883130c86034c12f8801067a208c09a82c9140e0eac4b381a104ea000c18981350756281c060829d0dc220d425340d38006211442680ad103a0304408831306be0d9c1b8836f10460cf44008197014a034c1d98585039e1d0a069c0030182204440083b110960ae42b3842d014a065c41183130c86041433483a110c6018c03380d30fb21f944a186f5090a15fc30f85cf0cda131c28081c502ee017c31e85f5049a0cb2069c72705f20b9c1708155029a07ac166848f0f1225ea060c3c704d502b642688450c86000c05680c11022034c410836d069e))))) (q (q (q (ReplayFast.packedGroup 6 0x7d410387e8882f21d42ae44138b5a23d21e6c39d0d160afc2d483cd0c390b460ac82d088170e1c1e043bb87761df4204c0f70615093e1638933147904d61278134857b0af4496440584ae171a1a8c53506a10cf629a833c849b14d412642db85b621221fec86510910fd64a9884887c71dfc42443e1911e212210fc21f1091086e10d884887b30f8442443d58bd621221e9c5f110910f362f18848878f153442443b18c7621221cfc55710910e762ad884883b314d40ec42238a6a088a1c9c54f10910e062f4884886ef152442443718a8e21221b7c53507c50db629a85f486cf14d4320435d8f321ca21aac64915290d4614a85f481f7010407d892f08e216820e6c64f03990d3e225811e868306d4498433f85861d7219ec43100ba159c3118a1905010ce601b8a2a84cb0864132433783ba2492192c2c906490cae33e8666811704940454195832a0552193c12306410c5619088250cb50bce45e840085cf19741fa865a85b701042af823682fb27ac0be81670eb90b5e2b283d485ab0b2432786a88493126c12442d18c9e0c843588123024a1eea166ca1714e50b2e53987df0f9e24520b8c2ff05f605c407641cd82f2007435883210cde15cc0e680810e190ab64e289191532232c4e3845e854b290c0728392853b291443d81aa84d3142c1344289802e213a13fcab510fa18bc486427b8c9e1eaa13cc6490d5109c60ee81e7101e08ea134c70305c9097e44b88a08497267433042498b2a198a117c7510ec907be218862283bf0a9414e81a68397181430685d700e1063e48c83ab075a063c4e341ab859222820cbc19f0765064600b87f682f30ddc18f827f0cdd05ce2c6898911c227420a6c3fb07fe172a05dc009001a03c410580bb0229040e336867304f226aa071c103023502a60bc80fe813305cc3b54049811a1142021c36b12e100ce2d7852c803314f4301401781c6005c33f81ca802f18e442680e30092208400b8669032e06440d1880114d60b3419e88230c920d84167834f103a07bc3b580a901321cac43387390f9e2a0c190831f0b12073423a869c802f208442680e30092095c00b8019103a06ac165814c8033208442683a1075a1d043a188830d4e1e543e7801910821a4c15c803304ae0cdc4118649059e0c8418f8081069e200424d80a30cc60bec2b781d104fa1c32019c1fd066e208c32482cf063e08f41a788010936055433180430afe09c200cc1ed106e0eb40fe88210cd213a41668a6b055a066c42240179042213400b88410092077c40e8361104600640248361104621dc392886d00d61d143e983b30556019c0e087c4802f012441081df103a0d84411836b06d2038c33484e9059a1a0c5358017003302943e24017858e21dc457871d0e4621b4017888310f21d1417f83b3041a0a5c1528239006615442b280170032211453b852681c718e407141ef85921924449810b0e3a21b435387450fa60c841d58a9f0cb506ae1648649075a1d043a186a710ce1f3c18f832111261dcc2c4865b039a15bc0408475015207ba071c04901c6208419f882306c20d54400835105962072071c821009218dc41d81ab01c6207442682c710960394024822f032e06444008249067a29c4411872b1106192439c87cf0e822a8432d422f909a212c16a836b04922004052887710da1d143e983b31232278c54b89c681c707b441b884d03fa212c410883b01ca092c0cb81df075a0ab442280e307a2159449e41df86c208ba0d5c637107607b441b80490742041431a83e303be097c2b3842d096e06aa12fc2b9085a14444a08600849301241b08ac6845f0cdc41141df88d221020b7c88702dd012631c80488217162444b88928093042c02488111002077c11781cb83962102117c2a10bee065c0f68837104219fc166886f0afe092419d881d058e029412f8269108a04bc0f38723115e1e843f6836906d608ba134c67f10de280c2d684d90ada0cac09e867b0c6a17cc1ec82930512003c132c1f50465097e2b28845150a094e2af8848849320844118637121220ea0efc8010396212c33e81ed106e208442082cd10de12d42dc84d90906077c411832b04f619ea0efc19706c20b3c4624157882a1722085c04910222084400884d032e042c422859b03be212c0ab881d014a0b1c09781e70ace1c74392872311061b8c3f682cd0ed6043c17f836906d600bc1068239052e08be133804b04bd077e2cd8197054223c41d988bf0e86128c24785a50f9e27fc1668763055a1c3c1b4836b0d9a0114133826503c209220abc04902ae072e23481a082af04dc29d866914d6210442581ed106e0e840828535085a18dc1f18511094a0fac254844b127208bc175410b80920e841ae81ed01a620da071c3ad0e821d0c44187cf0ab2196a024c639009220444108353103a042c09780e3108904be0f38a8282172074410871d11060d0431b8823122220ea071c14503da195455381ed10b620da04dc1cb0d29012602481a310222084426810b103a0b1c0ab829f05321c6409782fd075a038c3a188670135055e0d189e90e86219c3e7890710ee27ac0ef81e501321a7c43489d50c8e0f6c4388497117d04be1b58369053e0aac44b809a82170ce44118361059e068c1d6874111060a9c0d0409b920e077c129404990422134408804910460b3c1b082cd05fa) (ReplayFast.packedGroup 6 0x3be08880ef0fed072626784ef109e06164f2884a81df115c1b7881d03ce145412b865508d203bc42589e503a503be2778567085a149c31183eb029a15dc2a540d982ee1ffc31c884f01b207740fe820503e62044422850b030a20dc575832f068e208c426864f0b36273c33087d311ca03ba0c2c63f107606fc0bfc4670fed05861a3884c81b306fc06c8139862603fe41b80fd84e61fda06cc177068e18e40df800d001618fc0ed834305d60cbc1a280d701b2095402f80ff08e103660e4800d012605dc118884f0af2036451786b881b3204431f884d012608c411987ff037e0bb407f816107d214c42b3884510960d0422682a30536121435782131435024e0bb82970ffe06fc15f82b50efa212c408830902fe0864112822d068e20740c288450886003c07e852d0336280c09c8093069a03620c2c92703a505fe0df87ff06121df41c482b510220afc42582970ba60c2c0c2817f0c72213c1a3881d124e21142b28a050a5a280c33284828613074c3be8389057e0a5c3fb8309061608941da88450c7e0d7441d43b5909a049c425435d83362b0a184c2bf056a1df414b8309068303f4426884b024e21145028565046e00ec296800f0a5e076c1e785790b910c4e57582ea85730ae4277826d0c490a26000831305110c8e1b7831d8ace0c720dbc1b7100106fe0128177905a00040e9415d82ee024a013c1bf007a01ec08f802702ba1422141c28303b50c7602085a281631a7c0588880860704a409188ca84570c7431583228233154c285858d0c920d7428e4113806e28e207dc4330a1103de16488fc81e723744984027804e1422063c8dd023d009601281b5018e009408980f310c2207450288450ffe142c07d883b106e10dc07b8ad903ae07c42478811109629143c9811907160dfc42782d51045046601280f715b203ec41d83b50d7103de1a08025822603cc430881d140a21143ff850b01f620ec02081dd100200944118119106e24dc21b80b30776247438e82d5109e11941c580f68233044c0798861103a0b2450288450ffe110408c80950c1a075c0f8848f102223f44254119822603cc502884510c220743ff89310232237410e848f10961fc4007863903e2213c50688110c9e291445b8956804b03cc089822b004a003c181802908a10c0e08980f306fe218407d883b008220dc49b83bb08ca0c0a1ddc4710b4204521dacad70607010407bc8dd01ed08ae08980f3140a21140ee87ff03ae123c31c83351096213c4f2884c81e703cc23885a1126903de089811f005203dc3be80f303ba1ffc31485eb094e133c425884d109e003c4f281f51089044e0898303023a0ed408983bb007a08ac2054303876a08741dd8302876b0eec305877d076a1022181c0f70606226a089c5f1022518a631483c087770eec10e85a100820c2408e462993f61df208cc5a1087620cc08c43bb8776188602082308c3f13bc425461b88fe139a306c089106d182e1188113007a102a0bec1bf035e0182063c0c7126102ae3e780ab02f90d5e12b83568c0306fc21785068bfb10bc28445f9853e0a6435745f5885a14222f9c4b5115117c615785a08887081c22144639056118a2f5c4ef11ba0f022f4c0951479106603d86250832014a2f3c59b0cc5178e14282228bbf10742fc89b28bbb159c21683f28157116c05545d9830a045a2ebc4b50ccd10361f8840d07dd16f63fa862087b70f6c2de45d3871203f418544df8362137c283433d85820cf22e3c567057e24e22e1c4b90ccd16de092812910e116d60c285028b5f06c40e180608b4b135c27f45a3885a0fc22c5c4330a0d161627785068af7192444c45278ace149a2b9c7f50c4515c6541872310da21e43e988d10a490f5627781c303620f522b7c4a910b512960928097029d0bce1e884a505e515b61e587510eb9157e53c88368ab700044164559836201822abc04111ba047457383c08a9f10bc0e185068a9b10b41f54549840a015a2a3c8dd023114f610d82368a6b08145314533840a0f821cfc39f0705105e20b85a90ccd149e216862487ab018415983d50c45144e46e8508854b0b6415243158c920c520bcc64f02f105be1fd816e80b30c3402c4511861a2a3a021c3110085123e2b3848e857b06f415e450d861e1b5a274c5630b6d071e27481c6898713a426144e789d2139a283c5071081141628288408a07140c42044ff89fe2102284c509108106fe0df88408387070c42041af835e21020d8c1b11081135e26b8840895b12b442044ab8956210227ec4fd108112a6254884089f313e442044fb89f62102219c433108113de27b8840885f10bc420442d885a210227ac4f5108113ce279884089bf137c42044e189c2210226cc4d91081137626e8840896712cc42044b989722102214c429108114063418840896f12dc42041b7836e210225dc4bb108113be3478840896b12d442044db8d122102268c67f1081133e3438840837706ec42044a78d1a2102252c5ad07050fd62df83f487c708041f1449f8efa0f02247c2bf122d07e60fc882c88f30004144446f867e168a06ac00d00160352089c5a1043a044c23841638c9223bc18a826b02c6077a231c2930445117e2b3892088070b8416f809d058508be20183cb045e109a16dc21b05b5110e2b288f284f30b3c13c443b837a24aa21cc3d10336)) (q (ReplayFast.packedGroup 6 0x7e60bd81f88653136c2dc832886571c74353826486530afc29343038046290a146c31f064208fc1814273869a2b2c43b417b851a05ec25c832a82f705ec1398400851b16e4139c4d9095609ca0bdc5e509b6104433d817b07ee20ba0bdc4db082217942d4867b0afa0ca4146863902f610b4283441783da20b2208c5a90bca136c27085bd0b5213cc19540ab90ce02aa068c0d11001096609b884e82eb096426685fe80b700f4046805a81b305d406c42ad890a126c3cb8454831f1d143e98adb15320ab41b5818e86930d24400440b93361aba204c4b7100105ce2a981728197032c08f43fd866217d20ddc1bb10010fde0e1858a87cf159c0f743e3894e175a1edc3d1019a1142100ca5904010f5e0648ae287ab19443c343cf89de0c221ddca5704bf0b1c009415786d60da4163886304be0aaa07fca3f0dee03fa074c0e902ad0aee54382ba85730ae411c43b981061b2a015c44b0056104210cc3c904310c2e3e787130a1616344d88649137e1982100c2011021095e18588108227044c408402784ae009a008c01110210ed61f1881087170ff440840bb84ae02ea0a6c257029900ce0198810871313a44084003800620421c3c3d710210e0e2e0881080d301a4408437f8dde20421bdc2570a41014e12b805286bb095c2e4426f84de20421adc2570b95014612b8050858b095c16243598b8a20421aac25706b10d4612b835a869716ec408426d84da20420f8c1f1102107de0fb881083fb07f4408434986922042128c21704a2076a1a1c1e303d61c3204cc17501310d06325875e811b0474046811e867b0d0c4084255896a095219bc2a304cd0cc6216839d07a909a62168268840315941008920864b0c2423f850686270dd433a430b86ea0cc441142cd86ea0b32184c42d0a250c16321859b0cc10bce2ca898485cf165452d890685a71bb43b942bb93d60b9c32383db13a50ae64158222856b143c2ba4273885a140427f426982fa141a132c2cf06ea1ac212ac42d0b4a105a125c4930cb108b615d881084530cc440842278936268a112c49b033e22fa10ec69906f5086628583c51019084e1ba8254834b13244d3419383260694362420b85461c52101c1f5033507fe16c81cd94861fda0b6c2c907ee090c3288325063e05b434e41c9804620820c2c77d122d05de10f891682c31e74441885d04220da453d415786d60bf209cc7270e961b3c3488adb06d6111a098c04114a5044638086ae81ff1914323875c81b3181406c860281fb0b4c4ee40fb8ee6073444940ef89de149a06cc07303710356257844c810f021c072843e8127012c02282cf05a100b6016832108ea11ec125402d8e761a9c36987cd08e61982011c7ff012605dc011821d005a18e442780d50b5e03640ee81fd044e08a41028203108a05840e489e50782212c1c383450866106206cc023005a08640df813881ab06fc31f80ad94921fda03bcaa30fed00b6011821d02ee024c0df87f7005a0e2c31b883b08d2133c056402d837e1ffc049817700461fdc016821d00ee293427780ad8b5e0f0203bc38707720cf2016c1bf0ffe024c0bb802301fa086410e820d00ee21341a5820d043a086407e8077109a212c427802d069a0cd4408881d10021fdc0528a5701fa20dc411864f01ee211450689570fca1c9c21a819a805b0874182802c80ef212c42788370c8601dc1bf80a9108a0cc440885950cb61f3445a89570aca0f4431f883b06de132c2d783c110b613e41f540779096213c32a8837103a1fdc41180a9108a01dc40080a5015a1f64393891d1126077452b835b0aca0f5c019856f080102b6427884b0152211432188370cb60d542bf8811040215944e14077909e212c054884500ee20da054ca1513cd01de527881d0592159449483d1001e04c42298061090a12dc52a8a57066d00b625380770ab20f02011c1bf01fe03640bb80930ffe06fc3fb8023109a00b418587f70c7e20ec06a80ad015103561e08469094d02b6185808d015a08cc11883e908a102b6185808d001a0024056834b04160e0c2df82f2815b15941a5820a80ef070c25383c0805b213440e8387005a236c40e837f104621344258a5704261f94393870b108e0dfc411838b109e0e1c031835f109a2adc16480a5015a0b42016c37f10460e1c0e184a7096a0d341a58801102202940168231047203ec42580f7108a14a42eb402d896a01dc284402381b205dc04987ff037e00b4011835f070e0e2c1bf80ef01aa070c1dc85fc81ab204406a849b157503be1bf838b10220d7c24280d5090a0e2c427864306fe208c1c3835f096612a420085890f9a22d4109866f1096173c2778433127d0356411884f0b121f3445a891f0221008e40e802d10220cc441182c906161fdc31f86391076213c1a48801014a11a40118451078603541f383e907a208cc15c884503ba061206ac23104720774100855104d22112011c0d5011a003c0ff802280932ac4464844e805b195412b80ef108a00b41bf830b141601242b2838303360f4452e8a0502ae28da024c30b0ac60124119402d81de211431f883b104608941af83870716213c12a884b0ac608b41328a7305961f7c40087cf157200b2116c4ef0459095641c8354845b158c21986230c4a15dc1a8422581de2114185819b00930f440248a0484270d7c1c58491109d) (q (ReplayFast.packedGroup 6 0x222409880d6840f000c19e81ee840b15dc3078615009207f4119829306da0dda0c3c1810c2618542bb860f0046105402481cd040a17ac2008419030e0af401e826f04760d6c1038052830f0a5446e86130c22061a0c0c0230302087c102c82110a220b20c0c17b009210540c081fd073a117c20a8181073a0ac4200847f04d107f6102835b03f90e76011821f03dd0e3e2778407071a0dc42d7858a830f141c0c380608303169c011818086e30e3c1c680608303159c10f81ef030200aa10fc567085a13bc46c402b808224c401585dc83df015c3fb4181835e13f427d857282ff05fc41d40d58d160e741b880d50b7223a206ac371073a1a2c0c082b303de188c030843f01aa087a1e6c3b115f106061e68181089903561f280d4889b1a2c35e844c86e31a2c1e683710c26199a1b8c39d06e227cc226c3b1015a01221e6c43f095e12f41e68400887f0ec457c804888630dd435388b502f209940ac827b04861a643d64393858e0b921bfc347103907be1ce81ee83130e641cb8061072610c4141826106fe0e042bf85b3108a0cec40e81e70a1600fc2188821103a04bc39188791245047e3cb8409089d03662ea87cd0faa1e7445a876110ba255c06c87d0807300e4061811e81f71f343ec872701f504ce099818886af1fd44f64145828a0d5a1aac14506a9071e0a281c6886b05142614351828a0d4206bc14501ad036e0a280da80a705140294051828a01420a1c145028504fe0a2813e8213042440044298976200220cc4ad1001056e0ad88008187030c40040cf819e20020afc15f100106d60da8800881713044004333866620021a2c345100102e605c8800817f02fc40040c5818a20021b6c66906d9101e33d884e8807138442743fd899e213a1fbc4e5109d0f9e2f7884e872f0e5c42743998732213a1c7c38f109d0e361c6884e87ab138c42743d387a6213a1c2c385109d0ede2f6884e8757179442743818702213a1d1c677109d0e5633c884e87270e5442743538d0a213a1a1c67d109d0c3e340884e861718dc42741578746055a181c55306150bd6316880c85af17ec2ef402d8c8e00b209cc30d02710b060f38342854b0bb415242bb861e15aa0dfc2cf037d0a0e16083e68263081409840ef857e03ba140c5630a6909861608280839f0b641814165840e0b5a03ec27d05e9015e0e7882c808b01244258591105a0a841a98a610676200441182cf06c2015c0ee88610be620dc21b8a1d0f261e6c35383d50e2e011202bc057001e085c1418620808b0774430826704c201f4022804d00960904146865310e1026e24284a90af602cc41b4037858e0a241b0864901361d0401b83ad12fa059439d872d05f9026e3248361058e220c353809b05fa02140364065950621b43a28adb0fa61c8c3f682c705120a8442b8267129e0dac03282bb034d0da6541886d0fa61c743538883058e0d8432482d300da21ac17e84750b2625e204dc1bf11e2026a0c7c18f0a210d9656d840a84eb128c13a432786ca0c9a1b3c4d9109d0d362548400864b0a243fb4307906e0c160f687f685f7134442742d1815e027443842878a16147c29285510786153213bc1e7120e225c18240fb916a1a9c16480fa841305ec21688dd064907de020892101f31df40d680f883bf11940b841db820e116c51982de837f0d8417d41b385f609dc0c9418f90da063a0d0c501109d05be2b783d10ac21fcc0b78400832b267432d411989ba213a01bc6490e821f341d683ab0cba21ac54e81de803f20744108a4310ed00461678093032a0b42003c81d00072a2c42683070fce200441181fd136a20dc4bf8003151621343f38823037e20841678649067a20b41b087cd0d4e0c7c11e87d30a6e220c18388010022212c0fe82d9000e211401b89b5106e12841e185490ab6213c0d9888903b60254106801f060100de16c800310962a2c4268011060e200419e882d0fce208c0df882106c20b3c003884503fa1594297401f889211640d040078c92163408c89890e520c5400f87cd024a1a9c1438006802307f40fb8057001e07dc577803704a6044c4fc801083ef06fc4108a8b03ee213418388010fce208c167864905d60cf4066882d106e082445387cd0d4e0c7c11e83f684130d843f3882283b708240ed433194d21e3c54741db83b6003a195c4d70a0d0ca625f8800864713bc1fe42f3865a208a12ac4b11001016627f84290801005e16386550a2a0b642ad882d026e213c428884b14ee005c191882304aa079c48380590542237c17985710e460dac1b4894f0c8e191420387ed119601941334323858e0d8443581630d9e1f6212ac82d05b2214409b884b0caa145453b82c704aa1f645568801031e1db4436840284ab0b644288139048f2ab44004055863e0c84123812900a904de16c882d10a204da0c8c32b0ee504de2ad884f0c6e156c0c8884f064604da0c8c55b109e064441641f98952113a0bdc5f709de156c535404982f6213c12a87f7009220dc19484db095607e41a3881d06060d3441189650e3a25b4422842d0a120cc428582d5086e169441d434d866a07e210fc21f07250c2605380a51029095626d832909560c240fc404983f2136c19484ab0612136c19484ab03f20d1c0bd834d04aa17d402481b103860edc198881906cd104612087c287ef086c0ed43298652) (ReplayFast.packedGroup 6 0xafc2cd884b0aae20ec03e80c9065e208c0808047106d04063248437094219843e6827901d3142c12c40c987fa101c40e8351058e09641268a45065a1e6c3dc87270bd2151a03ec8dd00f902f641b84090a0501f6498815f0a0501ee00b803b07fa153c1b84053863e0c8411f807d02460442028c59b059e192405384a10cc21f343ec87d70d4e022c17c831f064206341208243047e220414686c502920f1434c81e9021a1a9201dc1d301d2041400b84030efa0d9c08c83fd0202014c03d83c1037616bc0e184f509ee20ec521833d065e050c233883704c6218406484050076085c05e403b846208cc01d83e900a222e420d8251080101ee02980e9020a100c08c8101002e1df41b3884507fa072441d80e500f6047c18b82cf02a6119c0a1883702c2098c1e08861031616bc27a80c904b2212c181872b0dbe0bfc1068231046600bc1f48a89021d058618b835082a7211400b811901d2047c2cd883b07fa06ec1a2881d08ce079c0d588370e46102443c85f51096287412c411f8b360724411832f103a0b1c0f388a10e4621e412c836f148a0a1c425407b8232211400b80e910760724072840306ce0ff419e8349103a029423382c705761c74391886d110621e43e982ff0452208c324807b00c20964285820f04f210f4064884b14ee154c50e857b0a3a07ac251874e81930edc10f407b838610bc28484850b8e29dc330405381d2041420181190202005c3be836707fa0e141b8838d023e032441d8a43068a050c233883704c621840e1842f007e2954284807b0462094c25982230016014a08fc01701d2032419e8a428193005c1c288230c920dc40e1839501d204641fe883b0392032421782830e56142453b87cf090a1982074c403002e0ff4074801703a604641b881c300b61fda074c49f11ba1fda071c6470c8a15b202cc4b300b103261af8385159a0a9a03ac4030a05013e00187f6802f072441680170fee00661888478802f006400b84b511fe005c00c882d0092212c03a8845009e207203ac2fb0bae1954084826f160616c41ac881d064a10041b38177121d005e0e48017105a0bb4022c7f703de11e200bc019108a008c19c8017103a03342278451023e0104134834f06aa05f427e832a80330c2c03a882d106e07b43fb802310420064024884b05f6211441d80e9103a0cec41182cf06c20104064831901c60964022882d106e07b403a87f705f6180400c8049109621140be8061058a24c449a82e901be060c3108407041a173c180872f14210116022882081c701040118403067e13dc10482588193002406480e281d32114027ca8504b1006603a882d106e211418581ed0fee008c0848003103a20844288049109620ec12c85110e3a0b1c21b850b0d52154c0b0888301d221b43a2869100321b3423b84d48033144438e82c7086e142c354855302c2220c07480b310da1d14391876110f21c9444a806b0eea1a4436686b50d5e1d9c36080190b02163c465848d08fa054c02784488033154c28584370a3e147416183c501ce109c2308019122501d64168837060a20dc183830b0046213403a884b14d610b40b1831d06ae0dbc1c04075905a211400b881d051e128402080750aa6096203ac8450bce1f543b087d311ca0a842cd881700ea0964285836f05ad0cfe02089ad12690c1e42283071059060621681810a4d0c1e1a6830682cf2a0c22d89ff02ce0cfa1a6c0230673000c40e8017909a005c410432b89ea0e5c1f38406857b1e5c4984177896a17cc0bb429587020e2a147c1b7018a24c2137ca8b109909a6259834c84130dbc1f6416380be058a0d7c7450fa6065c4b4829f055500ae01583ce8303001c27f4163880609a201bc36105121924164830d06d2058c01b8593016a224c516810b0e3a122c353897882ef140c0d7813e826f159c3f8804106f503ae231861c813723742c2402d90e216dc3298320804f002c4e085e3067100560bb85a0801b17ac1a880150866009a003c17b082a001c20085770136003421680eb005a101a075c39906ad00b62018356801b208c216857f090a0124426800715c221140fe882d0c9219843ec874b0f9a220c04d8415080215dc0bd800d0046159c12c83571042188c285805f08060b3c1b081bf052e09e4134802d05fa08441d487f701ae021c2114007800e026e0fe855a800f001c0e98820800f071423f817b0136001c203409b895220dc22b847f02f6184c1db850702fa05fa003c4a9106e11fc1d1809b071e04dc00380d6813712a441b841908fe05ec024884d001a15fc07581fd103a035c04d8823072e09a2075c17b07fe012420a835b03fa156c254883701ae11fc0c08407085a09a42b080ea840f21dc0e441fd80922134277800d0afe12142168187103a07f4570856102de11fc2408209106e157c3fb857b08ce208c41d832b0a9e137c2d780150566188c147832c83fb01244268187103a00342bf848503fa12a40a682090abe15ec102c229104507f620a84010aee087a0c3c21f030315dc20a8401095220dc0c080d70c2a15dc0248186830310542bb8401095220dc024861503021fdc0c3c1fd08bd06062bb84010c261844233883b040a0edc2d7832a81af105c3fb400d8302183c30a8049082a15dc0c381fd04660a4c011840109521064102838104460034005820706b6)))) (q (q (ReplayFast.packedGroup 6 0x71a005c84b0ace010400b80670106008c12c80450882039c07f82b10fea02ec111800b06320fcc21586170c32101c33383f7086902ee2b38041017608dc078886081ff159c020802308be0ae4430805d00be071c04640e78ace010401180c90fea0adc0c1811c81930a4415c40bb803601042b38239046e1fd4174886102ba02ea033c81d05121fdc022801b002e2114064884d00ce0722064c81d03ce067c0e4830d150621b43a288f9103a032441b814504b2212c04181e703922a0c39188790a1601042b3830b03120dbc1f7840d078614942bf88bb0cce100422583ab0c3a101c15887f50daa1762068c4651555032623281c4808b0114388882d103a0a243fb8045002e030c2058ace81872b5c0e240bd87aa2be205cc25b1045011600d8017108a20b442681c90046166c03380450fee07bc0d180b70e42208a05bc3610c9209aa022c845002e006c4168045109a072403380c5016e011c0ad844e816f20b442681c900ce0314425883709261c8441180410ace266431882970476218456b8adf10750206106830080cf2074428812f058e21b446f87450fa6125c24489ff11cd01160e4882d05da011403380b701a2006c416872110460d8442686490102265a05bc82d106e07b43fb883700ce20b400d82a1002e03143908823109a124c3188081831624c2033c01b103a019c0e4407387320cb2033c84503ce20b42c8830d00ca213200dc017003620b4033810910960d2c1a1829515922a2c0e4881d10a22c0c4118073106e199c43a83ab0ace187203fc4070616186a039c19f092a1444059871d0e4a21b4441806b0e8a06fc1228155104e0844091837880cf07244168017003621140338a8b1606208c1b0819f103a0c340d48969106e1d0c4338893012a01cc43a844e80e7067c1b0830d12d21d0c4338a830d7615a4039821104b101ce4b4874310ce224c057809d03c61a6437f82c30e8e1d843a086a70582085411585530252048c4ad8733088d019e084801a8077030c05c800e803720b400d80198032072200dc84d105a005c422803b0035013e24d86628037013c0e4881d10a20b1c0648837003601cc2c385990a320b7c38e872510da220c03587450fa6266c4ec87630256274c375810d075a0d84155882300ce091c24d8945038101ce2a8804f103a07243fb8073016e0ab41e1857080e71fdc020804f103a0724428884b1592198c3e687d90fae220c3a587270f1a2a0c43b81dd03d6078c088401b8192013c40e81c9058e214408f85870b32006c24d84890cae091c095882306c201cc3a1872b13a604341d6407390ce1ce4541887700da0204237401b8192047c2cc8587009e20740e488510fee006c3e687d90fae220c3a5872705f21e34541887703d6078c03f819f032e25a4168815700e602f200dc84b0ace01042cc858703920b1c564858913b2197407f882307f2189c3a687b1048e067c00d81dd03c611bc11a82d1041a0e443a1872b0f3e274c48980e70201006e16f85230e4a15b403580af0036070205ec0670179047e027881d039221443fb884b159209fc0ee81eb03c602dc33187cd0fb21f5c441874b0e4e1e34020856710ee044611a807f041a08944b4809d1226055c43480730ef6089c22e846c816f013c40e81e303d60724428849b016e1f343ec88830e4e01fc43b40b7893621ac087407f809e20740e48851016e01fc3b58361021f091c41140c9809e20740e482c710a21fdc4258ac90192043c2c385990a2e146416f859d0e3a21b405a80a111061f4c23289d901fe21c436d875502e2083c2aa410f8aa2124c0e482c70cc61f343ec88830e4e2a0c22d82e303ba078c35084650dba05c4106804104690326027881d03920b1c42887f710962b2402085670192161c2cc810f0f9a1f6444187271506116c17181dd03c61a8411a84650dba08340b8410f892607240b389d90cba03fc38e886d07f2189c3a6879d0e8a1ec44e98465020104361d381b2820320ec1ef83b10a7e27d42f040c989260b1c13f866303ba07ac0f187cd0fb208d44418727041a116c35086dd03bd00ee422882d009e207400b80c9009e20742c68101009e20742c6810d0392091c411803b06d104360e4858d0ede1f64393845b0e96173454182c306c9040624d86630fb204e40e440c9861a072205ec83f02a1020e1a1884a80f70ec4524403b83d6078c164864910d61f343ec86a70e961c9c4be85cd05c202dc041808106c5005e422801700760124425834700f6211c19a882303a60964521829d103901f6185805880f7005c01d884507fa1fdc19a8ab710462374423802506fe01ec41b84b50a06100c08c849f00b60dc203dc049109602cc07b825880b32b0c41d403b909a005c1fe88450076072403d840700fa02f4185883b01ca040419e832f0b36208c3248467106e0324425810d036216bc1f3810f00b21002087c4a903f2280409f8482821b0ff420385cf0782140c2838297090a107433087d504b21d842a9860682030ff420380230392207452182c7014a0aec080871d0e460d44441887914b2244c1e0820d031616bc45783d3076e00bc4258a41046104060e482bb0e4621e41fe82590192212c522822881930afc0c040bd802e00ec03e83fd03760c2c41d8467017901f603d8845002e00ec01181c907fa1fdc46e83c114b2) (ReplayFast.packedGroup 6 0xb641bf400580120054422881d0392008c1638005039a004a002c005103a002c00a800903920b1c000882d10960afc32a800d001200044168845122a1f64393803d809e28f2002c845103a002c00a80090c8607241638029106e212c32a8001105a0014022821f01de15dc003814d0ab9001615f8655000a0036277800c800b2114285881d0012190c1638029106e0afc2cd81e7122a126c00287cd0fb21f4c3eb855111061e7439388e50f1a01042478a3d0a4a0dec106809507861fbc065811b07e60f740c580df083a151433583008053166c05987f9112e28f200ac81d109a0024000882d002a0cd441182c90c9e211442580d50a1620dc024800b0392008c1ba80290fee0734052827303321e8438e87250d4e0b54035826501260c84121815502521264043875c80530024000882d10960afc09b4015909a21144258049103a002c0048001105a02cc0f381c90726119438e883b110601742b382bf00120cd4020848f03ee208c1bd820d005213aa005c009000220b4425801502f606ec0058837002f10242fa400b8012000441680150376212c40e800b109a07240118017039a24c40e6815f079d005e0048001105a211413b848b093a011c42281e7058e0b7c38e888300120dd41cd81910dca090c042816b0259005640e800b109a00240e482c7000220b4011884503ce004c40d81cd0fb206d43938a3d009602540048643108a166c24984450a160132005c00900022adc41640098016002419e881d002a017c004800b002e2114036849b007a163433187d90e4e0aec0e4403d8046073c052884b1042007c1a9871d0e4a21b403587d308d2081405281990936053c32484a50af604a413a857f0b0e0a54351850b04f211ac365401b819e003a00ac06d103a1fdc01e800b00120204004800b040a002c004801700be21141648015106e024441b82c9077e01040e4864914b2126c2c686630fa623943ec82f90f9a1e7444183a11262047404a808901be07c40348067041a142c2a18541060221741ee82d706e6240c0dc819d0a55005602f800b0012005c24d88450b1a198c3eb878d0fa623943e6879d1106072441b8091106e2964020801b031606f42d08371012e094c00a40978a1628840ee8231041a0a4c2a18541080e0f7416b8a3a80372964498808300350246005800914b221142a98067009a020e0f8808881030204425403d8fee0024005820500be005c422800900160204425858d0ede1f4c47285370f9a1e7405986f303c607ac0ee82c90c92126c52c89210aa20e94033850b05ea146a00dc3c106be0dc401e823100360472040c353045a008c020856708be096413682b9076e187203fc83700df06d415e406d80120d24005406784a6248202fc84d0012211c005405d88d61fda029c2cf00a60c0202bc07b0fed013e04a804d8082094c49889f90efa0052025c2bd106d011e19988228013002412c4045903a079c285884d0fee00b42cd849b03320294392872310da01ac43c87d302aa2a8c29286610096013422080e2805b20740e48023039a241a004c009002e1fdc23481c48037037c0404009908a002442585530b22005c005802d004a142c410801b103a0dfc42682490f9a1f4c3ce88e5143a14740ee81e1136a20dc10c827900870cbc411401b804a2084016804103ce2914163879b11ca1c9c3e982e504920254059884d106e0c3c498843b089e27e42d0837110ea0f9c03f4009908a002c0168041004a0afc2b3848f0036032415c81d9035a002c1a983b7080e0afc2b3861d002e00241a3814d0616139a004c00b06a60edc20382bf0ace1874020801706f600240218351029a0502021c6650b7201bc05e402d956e009402081b50036212c426802d068a2072016c1e7126605ca00dc2bf06a6159c06483c0801720b40058045002e006c422802d033e1fdc06b81c90046213402b859b009e126c11280b7035e1f643ea8299053e208c472874b05f223ec021835f0d5e1b1403d87510a16011c0a881550242028c04b832d131a1a7c11e81e1041e0752023c04b009a09741e58524805b002c03380450036005c422802d0b22011c41b80cd08a221341e182eb01d2013c0ee8a26808f006c01682a1002e21142c8800b008a067c0e4884d009e08943e687d90fa61f543ce874b11ca1d841d782ef06d603442c8850b0aa6288428e88cd03c208643238194805b0104033800b008a006c00b884b005a20dc066804713f20d540e387f511b61f8c02e83c6805b005c422801b001621342cd8045009e1f6417c874b0f9a1a9c24d81c91096159c0208067033e1104016806d10460f34425804113ee0176011884b0ace010422f82390572032443081d900ba017c19681c701220452036c6490c620b3c1b0831f00da0c9c14c829f0482049405885f8805b213424d80230392067c04a8aef048a07cc4158121046e0a5c10d81d90c620ebc17b88228017002c00cc0190fed002e00d800b0542005c422859100ce01140cf802d106e033419d81c908a2208c1e182eb06c2077412c83af0aa61ef2016c8450882072419d8823079a0a840cf8361075e1d1c3b087430e261e543a0879d0d4e0b3c24a85910a1628742a9885d0a3a07840f480dd04160f142e88881013e00b2005c0831096019c02280170082002c41b80cd008e26a44fc85b904c2)) (q (ReplayFast.packedGroup 6 0x15bc000408783360002042c2810001020e00286948103110c000407b8fe60002037c3f5000101b61f0800080d72aa4000406982ca0002019c0330001019e1c4800080ab034c000405383f60002028c8e30001013e1c18000809b216c0004045913e0002021c8f5000100f64768000806b280c000403195260002017c28b000100ae2d68000805307d400040218b7e000200dc563000100562d9800080230f44000400d8aca0002005c81d0a660002004c4390001001628a80018046002c0068821000a00242ad884700522074015884d108a002c00489150fb21c9c15d87cd116a1a9c3eb82c70936190c010850b115a000400880050036208c1ba817904ca247c13d87d10642260c2ed81250d8e1b2c00a86bf0e36287c35180af028e052c01a82a908421b0a010c02f0fee00242ad8005009a020c010402f80f6002a008c441001a002e0058837005e00440048001105a0014011833d039900be0048001105a00145238005000620740048001105a072401580b30036208c017804b109500be0048375058e21142c689e7062a1f343ec86a7116a1c9c132817906820052015c005001200041a4882c802300140048001105a0d24008801b800a0024000822910590046411884500221284014881d0166224c2bd871d0b0e1664353801b039100a60048001105a001419e401b85920024327800506ea0cc4132827d0035008652c80668037074402a4015923a0494160400b8016002400d855b00820014004884511ba24c45238089002a01a410680a8803700242ad800b000a002442287f70392008c19e881d1486291c2c68229104621ac1ba80fa802f02fc00d400b8012156c425800b11ba00aa005c84b09de001456481c900461fdc19e881d14860b1c216800b0ace03bc0c080a5000e16ac19185f509ae062c41d836f01ca0fc401788ae801b01dc0048011000220dc00681c9105a001400483b10692095c165883a801b072400688450a16002432180050b1a154c06c824a801b01040028003103a07241638493105a296400488451096123c2b3845f03ae250c0898271001e1f640468727001a06d200ac21b00d100460048001002220b2009c91d0fb609ea008c005148d003605982e4800b0044220800d0012190c002884500261ca43ec87170f9a22d43538883000220b42c881c9002e008400a805f065e1fdc4118375059e0c844b1809302b20ec4092883b01ca014c50982a3042a099c37f81e90d3100860048643000a211439487d311ca16442ea850b0aa6262409389870a3a07a4151822e802f072400680090c8600144228729000220b40228015065e208c1668aaa802b00340e480230012190c00288450e521f643938001105a207400a82c700790046009800d106e00243218845000220b40e4801700522074027805f0fee010c05384a10012190c00288450e521f6417c87cd0d4e1f4c1ba801100a2024c0f483c90062008202fc25311ba01041eb808d001e218429e404f8012190c00288450e521f3445a850b1312049c3e880fd03c207a4151821c80530b1c0144017839220dc00680090c860014422872908ca0114555400d909a0024000882d068e003401181c9109a004c0048001105a0014422881d058e005c2538335096a208c1ba804f00be0a94555405f8fee23741d889350b6a0cfa027c6ab01ee073404a80f2802f20740e4801700f6072440e801700120b1c42281e7000220b43fb83b1009a20ec04a82e50e3a22d45148a4a802f002400282c7108a0c6c4938a450d56109420f829b0f261e7445a86b705e20382006c009109a00044168347106e008c0e4884d00260024000882d000a211440e81e7058e02cc172871d0e46220c43c8a4504a6003400b81cd11ba010419a8931126a023441180db01be13b44e040178012072400b802d8de21fda00bc001105a237419a89350f8e208a00ac009108a20740e6825e80270024000882d068a0024000882d002606ec00280170c86211439487d90e4e20740f381c9049e00b2009c013002e0024000882d039200541a28009108a0eec40e404580121f543b087d311ca1f3445a879d000a190c42285910baa142c2a98a2112ae21743028603034a05d200bc009000220b455b884c802b01bc3fb4013801200044168345001b2a8c00982530019004e422881d03ce002400285910636175450e8927084a107c3c9829b0f3a22d448081a501c2004c1ef84cb02060df40e440138ea61d5c09586cd0c9613344ab400d95f20f643fb8009000220b40fb804105b900164258045000a005441b400b89de06ec00b4005801610b402284ef009e0414004800d0c8621142cd8005002612840bf866109be1f3415988b50392060410f84c7065e173c1898822809f01143fb800b00970f3c0fe80ee808b156c004401580160124002821f01de061c0a685770ab9002e4228009001a004c40d87d905f21f3445a86a700161fdc234849b03320004416800503920114197882306ea12944c1809302b2055405180150d42142c1dc8278808b002c02e401590460b3c2184013800a00240008345105900360048005109a00041a3882c8017212c0e4800b109a0024000882d000a0afc0048845001a20dc066832f10460b3441d8aff10c20baa006c4651076159c020845f105621845778ade80170024000882d000a) (q (ReplayFast.packedGroup 6 0x207441082c710a20024150807106c2215c3a087430e92220c35388670f1a06fc17e805d00d6010c02288690d3205b436c819300a2007404c816b09e20c84115841f0ca61042004c013000a20744108851021200640604007802200144258049007e0712002c01300222084428881d109a0024003807b00fe001441182470542165403a80650e861cac3db81dd15b6215c1d9835f06d6016402b80170c12018c00f8913006e037c0128015026a01842018132800f0024008800710950026410802100262134004881d10a201ec014400980262074163885100ea00243a187d90b9a266c56d872700ee1aba014c84d021e004c01c8851103a162408582d306c21f3401488830e7e00b40218082805700441854021909a212c410802b012a008401dc03f107500ae009803910a220741c888770e8621b402587d30786276432e866300ce19142cf88e68043212c01b8021009a01043fa80a300bd005601d8014801300ac004405b80b60052002c005001100060008354810b031400a407f836e005203ec001028901ee0c7800880ef076c004407581560022001c003002901c64d0800880df05f400a406d812e0052035c107001101a6288800880bf117c00a400b83b2002a00bc0170396002a02ec45b0011016600b807080af005c0d3405595de0052028c487001101364fc801480970ef4004402f805e0052023c43700110116108800a8087083c005404181ea005201fc465001100e62498008806f010400a403380020b12016c0a1001100a605a8008804f11240044025822e0052010c11b0029007e29c800a803b005c076401b81660022003c0150342058c00d87f5000e149a00dc01500160684216831d09fe04641b74009801220da00cc00b058e067c1b08a910d761d0c107886705be21dc00e809d010500260048014802f041400ac0190027000441640118ab600060088347003e0094005801f00262374010801100022ada009c011068e007c0128013002e030a009c81d002e2be4005801f0082003400a85d51042005c41b845703ee00dc0ee80a3036a16840d680f501660abc019811b002603240ec808f05e5005600f884b0016006c00880150d16010415f80eb091d007e00883470046002c40e801100520cd441182c9156e211c01088370092212c3fb8309039a208400f84670e3a1c8c436883b11061a9c45a808b0fda0ad41858a6912c2175432783750422083c33a8093064204a426987830f021e1434f812b0d9207942cb83368043004425380210112009c1f1402980ee005e00880bd10ea0132008c84d001600b400b801111ba010c0658029067a0cbc185883706de128401c884b0b2a208c41d8649086e19843e98537126224ec01f40298022010c0658003008a00a2021c011008600240084043804a002c01688dd002e00060068000807f00344854029801600b4425861f0072010c1b74001808224c40008028807300b400b83cf085a006c207809b08fe1312008c011106e1fdc562830b007200fc19e8045801607241978213104500fe01c802d007e212a021c01b085a137c159862503fa169405b403f80160214022821f05260db201cc011007201f43fb40398022005c01f87f7061200e201fc011002e128441b401180aa002c025836f008e013401684b307fa0224008800d00a20fac01f84f306e2101c20085770085012e1858055008f013424280a5012a00e64a187d90e4e1fdc011801e805b00b401c883b00122b5a01cc84d005a00e400b802d001220dc40e80b3001a07dc0e481dd058e0b9443687d3122a0c2a01cc04101f2025a016c0ad109a01dc02a802300ee029404a81cd002e207418589150fb21c9c1034017805a005c426803907fa0c2c0dd802312620cfc0af8074807302ec00581c90096212c1098046802f0d14016884d0fee0d2440e81c90072212c2ca8017106e143443687d30dea01f200bc40900d6027c00b4039837603340bd842d01de07f405b850509ae0162016c02d00fe06d423280378082003441d808d014607da019c00d030900b602e8837068a008c42681cd005a0034008881d006600dc03d884a806f027c0e4801700d6121404381dd05cd00ce04f8017065201aa016c00d017e02bc019840104aa0132005c02300160962007c3670832140a005c0370ab6003c1a3800b156e237401c400b80161fda007c00f0ab600dc005805f0fed002e00586f1106d003e016884d00ae190c2ad884d006e01a446e8039001d01a6410881d001620dc3fb80690b2a196c44b850c80d302a4058402d8ab6002c41b8069017600b2034c3ff07f6015c2fb881d001620dc426855b104200dc2ca835d0dea01a43ec87270a1a1fdc46e800f008200a406340578ab6212c15f80370c3e002c41b842d0a4e012c00380b70fee169456240218042170a01cc00b010201044988029811a036a007c1bb0082023401c800f00520b6a01bc00b079900ae2ca876e8017002401182590016015c048808900de009e015840080170024426800b03fe01b40ee8821120e21b43e98583012100060138000800b001401b40cd82de0002065c3db000102fe55e8000817b104c00040bb8402000205bcae1000102c61da8000815f0e1c00040a984420002053c8890001029652f800081472814000409f8406000204bc131000102461cf80008113) (ReplayFast.packedGroup 3 0x46000c00280010bee00bc0368285006600ac03c805a8003008c00280031096002400380310001001e00280111096001c29d805500a602dc017803702d2002c09d80728013001404280a6800f029c0024003800600160118011000a001c17d8009001a01f403f84290cce003c01a400d8026004440e8821000a001c12d80690e4a225400d800d090a199401e83c3004e011c0e2400d80220bec333803506ce140c241808100de04f437d80a302690026002800d009d001e01d8013000e207441082c710a200241508071000a115c05c8013000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2487343 : (runProg 6 (evenMask 217) (s2487343,get4 s2487343 0) p2487343).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h30 h44 h58 h60 h64 h84 h92 h94 h100 h122 h123 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2487343 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3977 u60 60) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u84 Z903 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2875⟩,⟨(R u1 Z392 1),(R u7 Z1148 7),(R u101 Z2311 101),Z3294⟩,⟨(R Z544 u67 67),(R Z1367 u59 59),(R Z2483 u108 108),Z3501⟩,⟨(R u71 Z745 71),Z1581,Z2754,Z3752⟩⟩,⟨⟨⟨Z61,(R (R Z4047 u60 60) u124 124),Z61,Z61⟩,(R u84 Z952 84),Z2026,Z2909⟩,⟨Z450,Z1197,Z2348,Z3323⟩,⟨Z599,(R Z1470 u30 30),Z2564,Z3566⟩,⟨Z775,Z1606,Z2774,Z3789⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R (R Z4150 u60 60) u124 124),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,Z1028,Z2117,(R (R u123 Z3050 123) u124 124)⟩,⟨Z476,(R u84 Z1227 84),Z2374,Z3372⟩,⟨(R Z647 u69 69),(R u94 Z1536 94),(R Z2616 u59 59),Z3614⟩,⟨Z803,(R Z1657 u92 92),Z2797,Z3837⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z1098 u30 30),(R Z2196 u59 59),(R (R Z3183 u30 30) u58 58)⟩,⟨Z496,(R (R Z1311 u30 30) u58 58),Z2418,Z3434⟩,⟨Z705,Z1554,(R u100 Z2685 100),Z3668⟩,⟨Z871,(R u100 Z1799 100),(R Z2830 u39 39),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4002,(R u65 Z21 65),(R u65 Z21 65)⟩,Z910,(R u37 Z1913 37),(R Z2883 u64 64)⟩,⟨(R u1 Z404 1),(R u71 Z1165 71),Z2332,Z3304⟩,⟨(R u44 Z559 44),(R u123 Z1387 123),(R Z2487 u108 108),Z3517⟩,⟨Z754,Z1585,Z2760,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4073,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z1000 84),(R u100 Z2048 100),(R u57 Z2924 57)⟩,⟨Z454,(R Z1204 u20 20),Z2356,Z3327⟩,⟨Z609,(R u94 Z1475 94),Z2580,Z3572⟩,⟨Z785,(R Z1627 u30 30),Z2781,Z3810⟩⟩,⟨⟨⟨Z263,(R (R Z4159 u60 60) u124 124),Z263,Z263⟩,(R Z1049 u5 5),(R Z2142 u58 58),(R u57 Z3112 57)⟩,⟨Z480,(R u57 Z1242 57),Z2385,Z3386⟩,⟨Z654,(R u94 Z1540 94),(R u123 Z2638 123),Z3618⟩,⟨Z811,Z1732,Z2803,Z3866⟩⟩,⟨⟨(R u7 Z339 7),(R u94 Z1113 94),(R u44 Z2230 44),Z3211⟩,⟨Z512,(R u94 Z1331 94),Z2435,Z3446⟩,⟨(R u7 Z714 7),Z1558,Z2700,Z3699⟩,⟨Z883,(R u100 Z1860 100),Z2837,Z3942⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4014 u60 60) u124 124),Z35,Z35⟩,Z935,(R u101 Z1936 101),Z2887⟩,⟨(R u65 Z424 65),(R u71 Z1172 71),Z2340,(R Z3312 u124 124)⟩,⟨Z574,Z1400,(R u57 Z2503 57),Z3528⟩,⟨Z764,Z1590,Z2766,Z3774⟩⟩,⟨⟨⟨Z152,Z4133,Z152,Z152⟩,(R (R u84 Z1017 84) u92 92),(R u100 Z2056 100),(R u57 Z2928 57)⟩,⟨Z458,(R u84 Z1215 84),Z2362,Z3333⟩,⟨Z626,(R u94 Z1528 94),(R (R Z2592 u113 113) u122 122),Z3579⟩,⟨Z794,(R Z1631 u64 64),Z2788,Z3824⟩⟩,⟨⟨(R Z294 u69 69),Z1062,(R (R (R Z2167 u105 105) u108 108) u122 122),(R u57 Z3123 57)⟩,⟨Z485,(R u57 Z1250 57),Z2401,Z3397⟩,⟨(R Z676 u30 30),(R u94 Z1544 94),Z2647,Z3635⟩,⟨(R u1 Z823 1),(R u100 Z1752 100),Z2807,Z3875⟩⟩,⟨⟨(R u7 Z343 7),Z1125,(R (R u44 (R Z2249 u36 36) 44) u60 60),(R (R Z3234 u59 59) u64 64)⟩,⟨Z520,Z1346,(R Z2459 u64 64),Z3455⟩,⟨(R u7 Z722 7),Z1563,(R u37 Z2712 37),Z3710⟩,⟨(R u84 Z891 84),(R (R u100 Z1869 100) u108 108),Z2850,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4028,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z945 84),(R u101 Z1941 101),Z2901⟩,⟨Z443,Z1184,Z2344,Z3319⟩,⟨(R (R Z595 u92 92) u108 108),Z1461,Z2554,Z3545⟩,⟨Z771,Z1595,Z2770,Z3780⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4138,(R u100 Z182 100),(R u100 Z182 100)⟩,(R (R u84 Z1021 84) u92 92),(R u57 Z2070 57),(R u123 (R u121 Z3038 121) 123)⟩,⟨Z467,(R u84 Z1221 84),Z2369,Z3339⟩,⟨Z638,(R u94 Z1532 94),Z2601,Z3591⟩,⟨Z799,(R u94 Z1636 94),Z2793,Z3829⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1077,(R u44 Z2174 44),(R (R Z3179 u58 58) u64 64)⟩,⟨Z489,Z1288,Z2411,Z3424⟩,⟨(R u94 Z690 94),(R u94 Z1550 94),(R u84 Z2677 84),Z3661⟩,⟨(R u65 Z849 65),Z1758,Z2815,Z3879⟩⟩,⟨⟨(R u71 Z368 71),(R u7 Z1137 7),(R u37 Z2291 37),Z3257⟩,⟨Z526,Z1358,Z2475,Z3483⟩,⟨(R u71 Z736 71),Z1569,(R u101 Z2736 101),Z3726⟩,⟨Z897,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2862,Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3999,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z904 84),(R u37 Z1906 37),(R Z2880 u64 64)⟩,⟨(R u1 Z396 1),(R u71 Z1158 71),(R (R Z2325 u105 105) u125 125),Z3298⟩,⟨(R Z545 u67 67),Z1384,(R Z2484 u108 108),Z3503⟩,⟨(R u71 Z748 71),Z1582,Z2755,Z3753⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4062 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z969 u67 67),Z2027,Z2910⟩,⟨Z451,Z1198,Z2349,Z3324⟩,⟨Z602,(R Z1471 u30 30),(R Z2565 u58 58),Z3568⟩,⟨Z777,Z1611,Z2776,Z3795⟩⟩,⟨⟨⟨Z247,Z4153,Z247,Z247⟩,Z1032,Z2124,(R u57 Z3106 57)⟩,⟨Z477,Z1228,Z2377,Z3382⟩,⟨(R Z649 u69 69),(R u94 Z1537 94),(R Z2618 u59 59),Z3615⟩,⟨Z804,Z1712,Z2798,Z3841⟩⟩,⟨⟨Z334,Z1099,(R u123 Z2216 123),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z499,(R Z1312 u58 58),Z2420,Z3437⟩,⟨(R u7 Z707 7),Z1555,(R u84 Z2686 84),Z3670⟩,⟨Z873,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2833,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4008,(R u65 Z22 65),(R u65 Z22 65)⟩,Z915,(R u37 Z1915 37),(R Z2884 u64 64)⟩,⟨Z410,(R u71 Z1167 71),Z2335,Z3305⟩,⟨(R u44 Z561 44),(R (R Z1388 u89 89) u92 92),(R u57 Z2490 57),Z3519⟩,⟨Z758,Z1586,Z2762,Z3757⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4075,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z1002 84),(R u100 Z2049 100),(R u57 Z2925 57)⟩,⟨Z455,(R Z1205 u20 20),Z2358,Z3328⟩,⟨(R Z620 u5 5),(R u94 Z1476 94),(R (R Z2588 u113 113) u122 122),Z3574⟩,⟨Z788,(R (R Z1628 u30 30) u64 64),Z2783,Z3816⟩⟩,⟨⟨⟨Z264,(R (R Z4162 u60 60) u124 124),Z264,Z264⟩,Z1054,Z2161,(R u57 Z3116 57)⟩,⟨Z481,(R u57 Z1244 57),Z2388,Z3388⟩,⟨Z657,(R u94 Z1541 94),Z2639,Z3619⟩,⟨(R u1 Z814 1),(R (R Z1734 u33 33) u36 36),Z2804,Z3868⟩⟩,⟨⟨(R u7 Z340 7),(R u94 Z1117 94),(R u44 Z2236 44),Z3231⟩,⟨(R Z514 u3 3),(R (R (R Z1338 u89 89) u92 92) u122 122),(R u44 Z2440 44),Z3449⟩,⟨(R u7 Z716 7),Z1559,(R u37 Z2703 37),Z3701⟩,⟨Z884,(R (R u100 Z1865 100) u108 108),Z2839,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4019,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z938 u3 3) u20 20),(R u101 Z1937 101),Z2888⟩,⟨(R (R Z436 u89 89) u105 105),(R u71 Z1174 71),Z2341,(R Z3316 u124 124)⟩,⟨Z577,Z1406,(R Z2511 u33 33),Z3530⟩,⟨Z768,Z1591,Z2767,Z3775⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z4134,(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,(R (R u84 Z1018 84) u92 92),Z2057,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z459,Z1217,Z2366,Z3335⟩,⟨Z628,(R u94 Z1529 94),(R Z2593 u122 122),Z3581⟩,⟨Z795,(R (R Z1632 u30 30) u64 64),Z2790,Z3825⟩⟩,⟨⟨(R Z298 u69 69),Z1067,(R (R Z2168 u105 105) u122 122),(R u57 Z3124 57)⟩,⟨Z486,(R u57 Z1251 57),(R Z2404 u39 39),Z3401⟩,⟨(R Z677 u30 30),(R u94 Z1545 94),Z2648,Z3644⟩,⟨(R u1 Z827 1),(R u100 Z1753 100),Z2808,Z3876⟩⟩,⟨⟨(R u7 Z344 7),Z1129,(R u37 Z2281 37),(R (R Z3236 u59 59) u64 64)⟩,⟨Z522,Z1347,Z2463,Z3456⟩,⟨(R u7 Z723 7),Z1565,(R u37 Z2716 37),Z3713⟩,⟨(R u84 Z892 84),(R (R u100 Z1870 100) u108 108),(R Z2855 u103 103),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4030,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 Z947 84),Z1957,Z2906⟩,⟨Z444,Z1186,Z2345,Z3320⟩,⟨(R (R Z596 u92 92) u108 108),Z1467,Z2560,Z3546⟩,⟨Z772,Z1597,Z2771,Z3783⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z4144 u60 60) u124 124),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,(R (R u84 Z1022 84) u92 92),(R u57 Z2074 57),(R u123 (R u121 Z3039 121) 123)⟩,⟨Z469,Z1223,Z2371,Z3341⟩,⟨Z641,(R u94 Z1533 94),Z2607,Z3593⟩,⟨Z800,Z1641,Z2794,Z3830⟩⟩,⟨⟨(R u71 Z320 71),Z1080,(R u44 Z2175 44),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z491,Z1302,Z2412,Z3425⟩,⟨(R u94 Z694 94),(R u94 Z1551 94),(R u100 Z2679 100),Z3663⟩,⟨(R (R Z859 u89 89) u113 113),(R Z1763 u97 97),Z2817,Z3880⟩⟩,⟨⟨Z386,(R u7 Z1139 7),(R u37 Z2294 37),(R Z3261 u125 125)⟩,⟨Z529,(R Z1363 u59 59),Z2476,Z3488⟩,⟨(R u71 Z739 71),Z1571,(R u101 Z2742 101),Z3732⟩,⟨Z899,(R u101 Z1891 101),Z2865,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4000,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z905 84),(R u37 Z1907 37),(R Z2881 u64 64)⟩,⟨(R u1 Z398 1),(R u71 Z1161 71),Z2329,Z3299⟩,⟨Z546,(R u123 Z1385 123),Z2485,Z3505⟩,⟨(R u71 Z749 71),Z1583,Z2757,Z3754⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4070,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z997 84),Z2031,Z2911⟩,⟨Z452,Z1202,Z2350,Z3325⟩,⟨Z605,(R Z1472 u30 30),(R Z2566 u58 58),Z3569⟩,⟨Z778,Z1612,Z2777,Z3801⟩⟩,⟨⟨⟨Z261,(R (R Z4155 u60 60) u124 124),Z261,Z261⟩,(R Z1044 u5 5),Z2126,(R u57 Z3110 57)⟩,⟨Z478,Z1232,Z2380,Z3384⟩,⟨Z652,(R u94 Z1538 94),(R Z2620 u59 59),Z3616⟩,⟨Z805,Z1729,Z2799,Z3854⟩⟩,⟨⟨(R u7 Z336 7),(R Z1100 u30 30),(R u44 Z2224 44),(R u94 Z3204 94)⟩,⟨Z503,(R (R Z1313 u30 30) u58 58),Z2424,Z3443⟩,⟨(R u7 Z710 7),Z1556,(R u100 (R u84 Z2689 84) 100),Z3691⟩,⟨Z881,(R u100 Z1845 100),Z2834,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4011,(R u65 Z31 65),(R u65 Z31 65)⟩,Z917,(R u101 Z1932 101),(R Z2885 u64 64)⟩,⟨(R u65 Z415 65),(R u71 Z1169 71),Z2336,Z3306⟩,⟨(R u44 Z564 44),Z1395,(R u57 Z2493 57),Z3524⟩,⟨Z759,Z1588,Z2764,Z3762⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4076 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1003 84),(R u100 Z2054 100),(R u57 Z2926 57)⟩,⟨Z456,(R u84 Z1209 84),Z2359,Z3331⟩,⟨(R Z621 u5 5),(R (R Z1499 u89 89) u125 125),(R (R Z2589 u113 113) u122 122),Z3575⟩,⟨Z790,(R (R Z1629 u30 30) u64 64),Z2784,Z3820⟩⟩,⟨⟨⟨Z267,(R (R Z4165 u60 60) u124 124),Z267,Z267⟩,Z1058,(R (R (R Z2164 u105 105) u108 108) u122 122),(R u57 Z3117 57)⟩,⟨Z482,(R u57 Z1245 57),Z2392,Z3390⟩,⟨(R Z673 u30 30),(R u94 Z1542 94),(R u123 Z2640 123),Z3620⟩,⟨(R u1 Z817 1),(R u100 Z1749 100),Z2805,Z3873⟩⟩,⟨⟨(R u7 Z341 7),(R u94 Z1120 94),(R (R u44 (R Z2247 u36 36) 44) u60 60),(R (R Z3232 u59 59) u64 64)⟩,⟨(R Z515 u3 3),Z1341,(R u44 Z2442 44),Z3452⟩,⟨(R u7 Z719 7),Z1560,(R u37 Z2706 37),Z3703⟩,⟨(R Z885 u20 20),(R (R u100 Z1866 100) u108 108),Z2841,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4025,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z940 u3 3) u20 20),(R u101 Z1939 101),Z2889⟩,⟨Z440,(R u71 Z1175 71),Z2342,Z3317⟩,⟨(R Z593 u92 92),(R (R Z1418 u20 20) u60 60),Z2541,Z3531⟩,⟨Z769,Z1592,Z2768,Z3776⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),Z4136,(R (R (R Z165 u3 3) u20 20) u36 36),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,(R u84 Z1019 84),(R Z2061 u103 103),(R u123 (R u121 Z3036 121) 123)⟩,⟨Z460,(R u84 Z1219 84),Z2367,Z3336⟩,⟨Z631,(R u94 Z1530 94),Z2594,Z3585⟩,⟨Z796,(R u94 Z1634 94),Z2791,Z3826⟩⟩,⟨⟨(R u7 Z304 7),(R Z1073 u69 69),(R (R Z2169 u108 108) u122 122),Z3158⟩,⟨Z487,(R u57 Z1253 57),(R Z2406 u39 39),Z3412⟩,⟨(R Z678 u30 30),(R u94 Z1546 94),(R (R (R Z2672 u20 20) u36 36) u60 60),Z3645⟩,⟨Z833,(R u100 Z1754 100),Z2811,Z3877⟩⟩,⟨⟨Z360,(R u7 Z1132 7),(R u37 Z2285 37),(R Z3237 u59 59)⟩,⟨Z523,Z1349,Z2465,Z3458⟩,⟨(R u7 Z725 7),Z1566,Z2722,Z3716⟩,⟨(R u84 Z894 84),(R u37 Z1875 37),(R Z2858 u103 103),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4031 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z948 84),Z2011,Z2907⟩,⟨Z446,Z1191,Z2346,Z3321⟩,⟨(R (R Z597 u92 92) u108 108),(R Z1468 u30 30),(R Z2562 u58 58),Z3563⟩,⟨Z773,Z1600,Z2772,Z3784⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4147,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1023,(R u57 Z2080 57),(R u123 (R u121 Z3040 121) 123)⟩,⟨Z470,(R u84 Z1225 84),Z2372,Z3351⟩,⟨Z644,(R u94 Z1534 94),Z2613,Z3596⟩,⟨Z801,(R u94 Z1646 94),Z2795,Z3833⟩⟩,⟨⟨(R u71 Z321 71),Z1088,(R u44 Z2177 44),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z492,(R Z1309 u30 30),Z2414,Z3427⟩,⟨Z696,(R u94 Z1552 94),(R u84 Z2680 84),Z3665⟩,⟨Z864,Z1765,Z2824,Z3881⟩⟩,⟨⟨Z387,(R u7 Z1141 7),(R u37 Z2296 37),Z3292⟩,⟨Z531,(R Z1364 u59 59),Z2477,Z3495⟩,⟨(R u71 Z740 71),Z1572,(R (R Z2748 u113 113) u125 125),Z3742⟩,⟨(R u84 Z901 84),(R u101 Z1892 101),Z2866,Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4001,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u84 Z906 84),(R u37 Z1910 37),Z2882⟩,⟨(R u1 Z402 1),(R u71 Z1163 71),Z2330,Z3300⟩,⟨(R u44 Z553 44),(R u123 Z1386 123),(R Z2486 u108 108),Z3506⟩,⟨(R u71 Z751 71),Z1584,Z2758,Z3755⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4072,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z999 84),(R (R Z2033 u36 36) u39 39),(R u57 Z2923 57)⟩,⟨Z453,(R Z1203 u20 20),Z2351,Z3326⟩,⟨Z606,Z1473,(R Z2567 u58 58),Z3570⟩,⟨Z780,Z1614,Z2780,Z3805⟩⟩,⟨⟨⟨Z262,Z4156,Z262,Z262⟩,(R Z1046 u5 5),(R u44 Z2130 44),(R u57 Z3111 57)⟩,⟨Z479,(R u57 Z1239 57),Z2382,Z3385⟩,⟨Z653,(R u94 Z1539 94),(R u123 Z2637 123),Z3617⟩,⟨Z808,Z1730,Z2801,Z3861⟩⟩,⟨⟨(R u7 Z337 7),(R Z1102 u30 30),(R u44 Z2227 44),(R (R Z3205 u122 122) u125 125)⟩,⟨Z509,(R (R Z1314 u30 30) u58 58),(R Z2430 u103 103),Z3445⟩,⟨(R u7 Z713 7),Z1557,(R u100 (R u84 Z2692 84) 100),Z3696⟩,⟨Z882,(R u100 Z1857 100),Z2836,Z3941⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4013,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z932,(R u101 Z1933 101),Z2886⟩,⟨(R u65 Z418 65),(R u71 Z1171 71),Z2339,Z3310⟩,⟨Z567,Z1397,(R u57 Z2499 57),Z3525⟩,⟨Z761,Z1589,Z2765,Z3763⟩⟩,⟨⟨⟨Z141,Z4077,Z141,Z141⟩,(R u84 Z1008 84),(R u100 Z2055 100),(R u57 Z2927 57)⟩,⟨Z457,(R u84 Z1213 84),Z2361,Z3332⟩,⟨(R Z625 u5 5),(R u94 Z1527 94),(R (R Z2591 u113 113) u122 122),Z3577⟩,⟨Z791,(R (R Z1630 u30 30) u64 64),Z2786,Z3823⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4166 u60 60) u124 124),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1060,(R (R (R Z2166 u105 105) u108 108) u122 122),(R u57 Z3118 57)⟩,⟨Z484,(R u57 Z1248 57),Z2394,Z3395⟩,⟨(R Z675 u30 30),(R u94 Z1543 94),(R Z2643 u113 113),Z3632⟩,⟨(R u1 Z821 1),(R u100 Z1750 100),Z2806,Z3874⟩⟩,⟨⟨(R u7 Z342 7),(R u94 Z1122 94),(R (R u44 (R Z2248 u36 36) 44) u60 60),(R (R Z3233 u59 59) u64 64)⟩,⟨(R Z519 u3 3),Z1342,(R u44 Z2448 44),Z3454⟩,⟨(R u7 Z720 7),Z1562,(R u37 Z2710 37),Z3707⟩,⟨(R Z887 u20 20),(R (R u100 Z1868 100) u108 108),Z2847,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4027,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z944 84),(R u101 Z1940 101),Z2895⟩,⟨Z441,Z1182,Z2343,Z3318⟩,⟨(R Z594 u108 108),Z1447,Z2553,Z3534⟩,⟨Z770,Z1594,Z2769,Z3778⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4137 u60 60) u124 124),(R u84 Z181 84),(R u84 Z181 84)⟩,(R (R u84 Z1020 84) u92 92),(R u57 Z2067 57),(R u123 (R u121 Z3037 121) 123)⟩,⟨Z462,(R u84 Z1220 84),Z2368,Z3337⟩,⟨Z635,(R u94 Z1531 94),Z2598,Z3589⟩,⟨Z797,(R u94 Z1635 94),Z2792,Z3827⟩⟩,⟨⟨(R u7 Z305 7),Z1076,Z2170,Z3166⟩,⟨Z488,(R u57 Z1254 57),Z2409,Z3422⟩,⟨(R u94 Z684 94),(R u94 Z1547 94),(R u100 Z2676 100),Z3651⟩,⟨(R u65 Z840 65),Z1755,Z2813,Z3878⟩⟩,⟨⟨(R u71 Z367 71),(R u7 Z1135 7),(R u37 Z2290 37),(R u123 Z3255 123)⟩,⟨Z525,Z1355,Z2470,Z3469⟩,⟨(R u71 Z733 71),Z1568,(R u101 Z2729 101),Z3725⟩,⟨Z895,(R u37 Z1885 37),Z2859,(R (R Z3957 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4034,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z950 84),Z2025,Z2908⟩,⟨Z447,Z1196,Z2347,Z3322⟩,⟨(R (R Z598 u92 92) u108 108),(R Z1469 u30 30),(R Z2563 u58 58),Z3564⟩,⟨Z774,Z1603,Z2773,Z3786⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4149,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,Z1025,(R Z2086 u33 33),(R u123 (R u121 Z3041 121) 123)⟩,⟨Z473,(R u84 Z1226 84),Z2373,Z3352⟩,⟨(R Z646 u69 69),(R u94 Z1535 94),(R Z2615 u59 59),Z3613⟩,⟨Z802,(R u94 Z1648 94),Z2796,Z3835⟩⟩,⟨⟨(R u71 Z330 71),(R Z1097 u30 30),Z2188,(R (R Z3182 u30 30) u64 64)⟩,⟨Z493,(R (R Z1310 u30 30) u58 58),Z2415,Z3433⟩,⟨(R u94 Z697 94),Z1553,(R u100 (R u84 Z2683 84) 100),Z3666⟩,⟨Z869,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R Z2829 u39 39),Z3882⟩⟩,⟨⟨(R u1 Z389 1),(R u7 Z1145 7),(R u101 Z2304 101),Z3293⟩,⟨(R Z541 u67 67),(R Z1365 u59 59),(R Z2482 u108 108),Z3500⟩,⟨(R u71 Z742 71),Z1580,Z2753,Z3746⟩,⟨(R u84 Z902 84),(R u101 Z1901 101),Z2869,Z3976⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2487343 ok2487343)
