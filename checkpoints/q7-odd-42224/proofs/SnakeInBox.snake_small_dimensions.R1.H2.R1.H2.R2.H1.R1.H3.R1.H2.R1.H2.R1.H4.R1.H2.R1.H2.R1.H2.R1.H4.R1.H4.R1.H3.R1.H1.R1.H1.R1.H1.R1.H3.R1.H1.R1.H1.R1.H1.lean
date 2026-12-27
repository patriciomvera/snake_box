import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s1314291 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 98967321215016) (lf 155653) (lf 155653)) (lf 11879702695) (lf 9076798002144061571222) (lf 16712130791)) (node (node (lf 2214731785) (lf 16912449603) (lf 2214731785) (lf 2214731785)) (lf 864791196094234776) (lf 6376054815) (lf 3293443)) (node (lf 14563942553) (lf 117111747322053) (lf 9076870067985174806694) (lf 3547567)) (node (lf 1335331) (lf 778319) (lf 132507057627309) (lf 3359091))) (node (node (node (lf 4630585349) (lf 116559775957036) (lf 4630585349) (lf 4630585349)) (lf 62125695672361) (lf 123709622509721) (lf 1007723)) (node (node (lf 1812111379) (lf 2031823) (lf 1812111379) (lf 1812111379)) (lf 106115557187757) (lf 12986944728738332016672) (lf 3490065)) (node (lf 10478164982626875817996) (lf 98531217821735768159698950) (lf 132506789404873) (lf 3178833)) (node (lf 8412526040113757855876) (lf 123709085556937) (lf 132507192090799) (lf 3383707))) (node (node (node (lf 1630343) (lf 1597622) (lf 1630343) (lf 1630343)) (lf 3557187619) (lf 6376104027) (lf 140754468946156)) (node (node (lf 86321931657363) (lf 126458870415456) (lf 86321931657363) (lf 86321931657363)) (lf 106115691405487) (lf 15504023779) (lf 3309863)) (node (lf 6375612447) (lf 110514274869385) (lf 16040960235) (lf 3375457)) (node (lf 1333122667527872550) (lf 14295916691) (lf 141303419347153) (lf 15435874311))) (node (node (node (lf 42333143965709) (lf 109964048269376) (lf 42333143965709) (lf 42333143965709)) (lf 12282388647) (lf 53332555767837) (lf 141304224751841)) (node (lf 100615985504407) (lf 581699) (lf 1062975421309026468) (lf 3375413)) (node (lf 53328528777233) (lf 1679437) (lf 62129722466349) (lf 3457383)) (node (lf 1417261) (lf 117112149942421) (lf 13651140118577370775602) (lf 1245263)))) (node (node (node (node (lf 1106053) (lf 109962437656616) (lf 1106053) (lf 1106053)) (lf 12819226795) (lf 1777753) (lf 16577781943)) (node (node (lf 5436219409) (lf 125357748158536) (lf 5436219409) (lf 5436219409)) (lf 1531963) (lf 1008928926708908190) (lf 3449251)) (node (lf 50031738724379) (lf 117111478853765) (lf 57731273498665) (lf 3342663)) (node (lf 11476967587) (lf 1827023) (lf 139104127393965) (lf 3252619))) (node (node (node (lf 13221601413) (lf 105565196386356) (lf 13221601413) (lf 13221601413)) (lf 62125695639569) (lf 123709622493385) (lf 16980599003)) (node (node (lf 10134659219) (lf 125358553464916) (lf 10134659219) (lf 10134659219)) (lf 139100906021037) (lf 1013431976446263456) (lf 3277079)) (node (lf 86322065875085) (lf 8486466157489704943750) (lf 136904835899593) (lf 3490133)) (node (lf 10847144907794593103878) (lf 132505178546321) (lf 1080995317645164718) (lf 3506559))) (node (node (node (lf 9740205138888510980100) (lf 14228570196) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12282388627) (lf 14967070931) (lf 140754468831420)) (node (node (lf 99516339658901) (lf 126459138850916) (lf 99516339658901) (lf 99516339658901)) (lf 864796144299262110) (lf 15772442787) (lf 3424553)) (node (lf 10805829783) (lf 128107132035269) (lf 9224444023324234498218) (lf 3514795)) (node (lf 11879653543) (lf 8043744303020015894674) (lf 9445818464106941382832) (lf 2031751))) (node (node (node (lf 112710479126669) (lf 126456722931776) (lf 112710479126669) (lf 112710479126669)) (lf 12282290327) (lf 68725718556749) (lf 141303956119745)) (node (lf 7895918115861830975622) (lf 1630403) (lf 61029942616103) (lf 3506485)) (node (lf 88521357631641) (lf 6241755205) (lf 110016824881924623630434348) (lf 3309933)) (node (lf 130303739125925) (lf 117112082825364) (lf 2023603) (lf 15033630816)))) (node (node (node (node (lf 1335431) (lf 125355600674856) (lf 1335431) (lf 1335431)) (lf 16040583343) (lf 53332287332425) (lf 17249018073)) (node (node (lf 10805715081) (lf 138551887888456) (lf 10805715081) (lf 10805715081)) (lf 105015911211163) (lf 53332690051105) (lf 3227913)) (node (lf 102814874558611) (lf 125908377182341) (lf 62129454227529) (lf 3457353)) (node (lf 8338730055520019054755) (lf 62127843418185) (lf 7584211051) (lf 3375485))) (node (node (node (lf 7231862348606289805445) (lf 123157382692916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132503030849709) (lf 119311307448473) (lf 1135045110511911098)) (node (node (lf 7748434236364146507923) (lf 138552693194836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7084401006900703232156) (lf 1153045214162190496) (lf 3326235)) (node (lf 846764701413228692) (lf 99135754527527676485877828) (lf 9150666052578913616040) (lf 3424599)) (node (lf 127005338427555) (lf 1728595) (lf 13577312605488510992464) (lf 10470088732))) (node (node (node (lf 110511187435657) (lf 15436529766) (lf 110511187435657) (lf 110511187435657)) (lf 1482805) (lf 53332555817045) (lf 7449862207)) (node (node (lf 117110136348821) (lf 131956831289446) (lf 117110136348821) (lf 117110136348821)) (lf 175926223028272) (lf 1603340847750594628) (lf 3195179)) (node (lf 12819095707) (lf 8560262142083443769480) (lf 62129722712109) (lf 3375461)) (node (lf 10994736881380318601250) (lf 51133264076821) (lf 974931) (lf 11543969836))) (node (node (node (lf 9961593105864873607174) (lf 14227767363) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12953510041) (lf 105180088500219139439820828) (lf 1157563658807279808)) (node (lf 119307817394327) (lf 46734412161093) (lf 108203214782563847118569510) (lf 3522875)) (node (lf 88521223381137) (lf 7315496973) (lf 139104127639781) (lf 3342703)) (node (lf 6936768500368374268044) (lf 103367511432038939215151126) (lf 1859795) (lf 2031768)))) (node (node (node (node (lf 873787397950718084) (lf 138549740404776) (lf 873787397950718084) (lf 873787397950718084)) (lf 62125695688745) (lf 136903762043093) (lf 1024123)) (node (node (lf 14027071633) (lf 15435874383) (lf 14027071633) (lf 14027071633)) (lf 9224227824150620029082) (lf 53332287299617) (lf 3244303)) (node (lf 1286173) (lf 1630279) (lf 132506789404901) (lf 3244363)) (node (lf 125905692565637) (lf 62127843385361) (lf 7449960551) (lf 3473789))) (node (node (node (lf 581639) (lf 16644472884) (lf 581639) (lf 581639)) (lf 7084346957107568115856) (lf 136904298930329) (lf 208915598884956)) (node (node (lf 29139004465157) (lf 131955757547606) (lf 29139004465157) (lf 29139004465157)) (lf 4362592315) (lf 6778806307) (lf 3522845)) (node (lf 1302559) (lf 99135754527527676485861384) (lf 7315742763) (lf 3359067)) (node (lf 8486285992611741450374) (lf 6107619411) (lf 13577312604388730732592) (lf 1695879))) (node (node (node (lf 7379454317793297612932) (lf 125356808634426) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 169328347856916) (lf 51133398294557) (lf 1720442135247568958)) (node (node (lf 10256777031044682629126) (lf 138554572243056) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12953575585) (lf 128108474179749) (lf 3391789)) (node (lf 1318945) (lf 1925325) (lf 62129722662989) (lf 3506533)) (node (lf 102816082649251) (lf 12544200349672429731860) (lf 1007667) (lf 12886147136))) (node (node (node (lf 927837191354318982) (lf 16107044931) (lf 927837191354318982) (lf 927837191354318982)) (lf 16711606425) (lf 6510338139) (lf 3227907)) (node (lf 10805780629) (lf 55531042086981) (lf 9076870068535266394278) (lf 3440961)) (node (lf 123705863938193) (lf 13758931085) (lf 132507057823949) (lf 3457393)) (node (lf 7449485359) (lf 119311441748167) (lf 2023543) (lf 116558702215196))))) (node (node (node (node (node (lf 286725) (lf 12215189544) (lf 286725) (lf 286725)) (lf 12819243183) (lf 9076770979996205891734) (lf 16712130775)) (node (node (lf 5435957257) (lf 16913031292) (lf 5435957257) (lf 5435957257)) (lf 1116992775226982552) (lf 105784551419033653416149022) (lf 3326211)) (node (lf 7969714099905612644488) (lf 125907840344261) (lf 1908841) (lf 3178821)) (node (lf 6644097059) (lf 909391) (lf 139104127590605) (lf 3391859))) (node (node (node (lf 1409392645) (lf 131952938975276) (lf 1409392645) (lf 1409392645)) (lf 62126769446957) (lf 136903762043081) (lf 1007707)) (node (node (lf 3422724115) (lf 16912449615) (lf 3422724115) (lf 3422724115)) (lf 106115557187741) (lf 12986944727638820388896) (lf 3178773)) (node (lf 10478164980977407000588) (lf 127008023060679) (lf 136904835915977) (lf 3391829)) (node (lf 1368103) (lf 132506252353741) (lf 132507192058031) (lf 3408255))) (node (node (node (lf 1122313) (lf 13423263816) (lf 1122313) (lf 1122313)) (lf 3557187603) (lf 6241869851) (lf 1153060609606910140)) (node (node (lf 117108257235091) (lf 131956428636256) (lf 117108257235091) (lf 117108257235091)) (lf 106115691405471) (lf 15369789603) (lf 3326247)) (node (lf 2080595991) (lf 128107132035271) (lf 15906726059) (lf 3408225)) (node (lf 1333122667058085896) (lf 14698602707) (lf 9445818464107210014928) (lf 16107044871))) (node (node (node (lf 9887797112474236461060) (lf 117660629778496) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12282388631) (lf 68725987057741) (lf 141304224751809)) (node (lf 118209782161559) (lf 680003) (lf 1062977070777794724) (lf 3391797)) (node (lf 53330676293661) (lf 5436448837) (lf 68726792429645) (lf 3506535)) (node (lf 1351106279510458380) (lf 118761551708356) (lf 2056439) (lf 1695896)))) (node (node (node (node (lf 1335429) (lf 116559507521576) (lf 1335429) (lf 1335429)) (lf 16040452267) (lf 53332287348821) (lf 16577650871)) (node (node (lf 82209907429036952849055752) (lf 126457259802696) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11585104751532957909034) (lf 1008928926440472734) (lf 3482023)) (node (lf 10404368998033204142098) (lf 125907571875973) (lf 62129454243913) (lf 3375433)) (node (lf 15235063971) (lf 1958095) (lf 8855504637150434525356) (lf 3449251))) (node (node (node (lf 11074183301) (lf 109963242962996) (lf 11074183301) (lf 11074183301)) (lf 62126769446929) (lf 136904298930389) (lf 16980598971)) (node (node (lf 12013707411) (lf 126458065109076) (lf 12013707411) (lf 12013707411)) (lf 139100906021021) (lf 1153045214564909216) (lf 3326231)) (node (lf 103914386186389) (lf 1646665) (lf 136905372803273) (lf 3539285)) (node (lf 96218610196643) (lf 132506252353681) (lf 1076488969238724782) (lf 3539327))) (node (node (node (lf 84122371432581) (lf 14362787926) (lf 84122371432581) (lf 84122371432581)) (lf 12550824099) (lf 16846151899) (lf 8255299647)) (node (node (lf 117108525703317) (lf 131956697071716) (lf 117108525703317) (lf 117108525703317)) (lf 864796144030826654) (lf 1876069) (lf 3457321)) (node (lf 12819112095) (lf 8560262142083443769540) (lf 1941613) (lf 3539297)) (node (lf 8560081976655523119240) (lf 1744981) (lf 9445818463007429755056) (lf 16912539772))) (node (node (node (lf 95118293049477) (lf 131954281152576) (lf 95118293049477) (lf 95118293049477)) (lf 9076653868811560468630) (lf 51132995575837) (lf 1157563659344281824)) (node (lf 7896026205551422750854) (lf 1728707) (lf 108203214782563847118798918) (lf 3522869)) (node (lf 106113677910173) (lf 7315497029) (lf 132507057873125) (lf 3211631)) (node (lf 103915728511141) (lf 118761551593620) (lf 2056419) (lf 15302066276)))) (node (node (node (node (lf 1335443) (lf 126455112319016) (lf 1335443) (lf 1335443)) (lf 8781505959783715651750) (lf 1549291054346977352) (lf 16712016089)) (node (node (lf 11879456905) (lf 14227767375) (lf 11879456905) (lf 11879456905)) (lf 138001528610971) (lf 53332690018385) (lf 3178765)) (node (lf 120409073885339) (lf 7822338331541218279556) (lf 62129454227497) (lf 3490121)) (node (lf 95119098552483) (lf 62128917192781) (lf 7584211047) (lf 3391869))) (node (node (node (lf 73735) (lf 125356405981236) (lf 73735) (lf 73735)) (lf 97318390276241) (lf 136903762026649) (lf 2072701)) (node (node (lf 1220629) (lf 123159664394326) (lf 1220629) (lf 1220629)) (lf 1564735) (lf 1859683) (lf 3391773)) (node (lf 846764701413228684) (lf 99135754491495030974873608) (lf 1925227) (lf 3490135)) (node (lf 127005875298467) (lf 5839167571) (lf 13577312605488510992432) (lf 1490951))) (node (node (node (lf 6198790635083801870468) (lf 16107618416) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 169328347856916) (lf 68725987057755) (lf 1720442135784570974)) (node (node (lf 7822230218758660702340) (lf 16644882534) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 175926223028256) (lf 1603340847951945796) (lf 3244331)) (node (lf 14966579355) (lf 8560262142083443753096) (lf 68726792478821) (lf 3391845)) (node (lf 102816082665643) (lf 48933972254741) (lf 974899) (lf 12080840756))) (node (node (node (lf 1302673) (lf 15033172035) (lf 1302673) (lf 1302673)) (lf 16711688375) (lf 105181121531399715726917660) (lf 1157561459784024256)) (node (lf 10268893321) (lf 55531042054213) (lf 108203214782563297027211302) (lf 3350935)) (node (lf 106113677893785) (lf 14027432133) (lf 130307900350637) (lf 3375473)) (node (lf 8707709976289488486540) (lf 103367511405016791359471638) (lf 1859763) (lf 16912679036)))) (node (node (node (node (lf 1089541) (lf 98967589650476) (lf 1089541) (lf 1089541)) (lf 62126769446959) (lf 119311441764505) (lf 8389615723)) (node (node (lf 14027202705) (lf 16107044943) (lf 14027202705) (lf 14027202705)) (lf 9224227824150619963546) (lf 12986944728738600517712) (lf 3260687)) (node (lf 51129505521691) (lf 56630687899719) (lf 136904835916005) (lf 3260747)) (node (lf 6641602578041397330052) (lf 62128917192721) (lf 7449927727) (lf 3506557))) (node (node (node (lf 1122439) (lf 12483739706) (lf 1122439) (lf 1122439)) (lf 8855301943827497287824) (lf 136903761928345) (lf 1711436586065690716)) (node (node (lf 46732801187861) (lf 16644751446) (lf 46732801187861) (lf 46732801187861)) (lf 4362592303) (lf 7181492323) (lf 3178785)) (node (lf 2214846491) (lf 114912455614661) (lf 7449960547) (lf 3277149)) (node (lf 8486322024707362447494) (lf 5839151123) (lf 141303419363565) (lf 14227767303))) (node (node (node (lf 1155085) (lf 131953878499386) (lf 1155085) (lf 1155085)) (lf 169328347856916) (lf 68725718605853) (lf 1720439936224313406)) (node (node (lf 1252047977422446598) (lf 16913465468) (lf 1252047977422446598) (lf 1252047977422446598)) (lf 141300197744801) (lf 1062977070778040516) (lf 3440941)) (node (lf 35736342749213) (lf 1794243) (lf 62129722662957) (lf 3539301)) (node (lf 129205167055019) (lf 12544182333624451366932) (lf 811091) (lf 1245251))) (node (node (node (lf 1187857) (lf 16107724912) (lf 1187857) (lf 1187857)) (lf 16711590041) (lf 6510338135) (lf 3252619)) (node (lf 10268876937) (lf 55531042021381) (lf 8781695141208057757862) (lf 3473729)) (node (lf 123708011454621) (lf 1062963875027648652) (lf 132507057823917) (lf 3482023)) (node (lf 4228243495) (lf 122609976631495) (lf 974951) (lf 126454307012636))))) (node (node (node (node (node (lf 286739) (lf 102265856147496) (lf 286739) (lf 286739)) (lf 16040468655) (lf 9076798002144061472918) (lf 16712130743)) (node (node (lf 3288604689) (lf 116561655005256) (lf 3288604689) (lf 3288604689)) (lf 1116998272919339160) (lf 123710025195735) (lf 3350935)) (node (lf 1269787) (lf 112713432342661) (lf 62129454243941) (lf 3211591)) (node (lf 6644129827) (lf 1712335) (lf 139104127590573) (lf 3424627))) (node (node (node (lf 13221568645) (lf 16644407340) (lf 13221568645) (lf 13221568645)) (lf 35737416572945) (lf 119311441666201) (lf 1007675)) (node (node (lf 1812127763) (lf 16913129596) (lf 1812127763) (lf 1812127763)) (lf 139100906021045) (lf 141302345490641) (lf 3211543)) (node (lf 88521223397525) (lf 7896134315035445444742) (lf 136905372803301) (lf 3424597)) (node (lf 56627600613411) (lf 132506252353737) (lf 1080995317913796814) (lf 3441023))) (node (node (node (lf 40134925950981) (lf 1491023) (lf 40134925950981) (lf 40134925950981)) (lf 12550856883) (lf 6376087579) (lf 140754468946108)) (node (node (lf 117108525670547) (lf 16644833376) (lf 117108525670547) (lf 117108525670547)) (lf 105015911309487) (lf 15772475619) (lf 3375401)) (node (lf 4228112407) (lf 114912455614601) (lf 16040943843) (lf 3473761)) (node (lf 10920940892388331929608) (lf 14430134419) (lf 9445818464107210014896) (lf 16107233392))) (node (node (node (lf 86321394720901) (lf 123158187999296) (lf 86321394720901) (lf 86321394720901)) (lf 12819292327) (lf 53332555702301) (lf 141304224686305)) (node (lf 118209782145171) (lf 811075) (lf 1892455) (lf 3424565)) (node (lf 53330676293649) (lf 6241787981) (lf 68726792429613) (lf 3539303)) (node (lf 1351139265060642858) (lf 118761551708308) (lf 2023651) (lf 14228324436)))) (node (node (node (node (lf 1597573) (lf 117659019165736) (lf 1597573) (lf 1597573)) (lf 12819226791) (lf 48934106603593) (lf 16712130777)) (node (node (lf 9731940489) (lf 131954818023496) (lf 9731940489) (lf 9731940489)) (lf 11585104751532957909018) (lf 1004422578034032798) (lf 3514795)) (node (lf 10404369013426501148690) (lf 125908377247941) (lf 62129454243881) (lf 3408201)) (node (lf 11476983971) (lf 1712209) (lf 1957999) (lf 3187075))) (node (node (node (lf 13221666949) (lf 116560312827956) (lf 13221666949) (lf 13221666949)) (lf 97318524526761) (lf 123709622493337) (lf 16846250171)) (node (node (lf 10403111059) (lf 131955623329876) (lf 10403111059) (lf 10403111059)) (lf 103915996946589) (lf 1153045214564843680) (lf 3195163)) (node (lf 103914654638221) (lf 44535120453701) (lf 9150666052579048063144) (lf 3359063)) (node (lf 127004935774371) (lf 8855446076609906966728) (lf 1974385) (lf 1245191))) (node (node (node (lf 110510650499205) (lf 15033876576) (lf 110510650499205) (lf 110510650499205)) (lf 12550824083) (lf 14967070875) (lf 8255168575)) (node (node (lf 117108257235077) (lf 16644866148) (lf 117108257235077) (lf 117108257235077)) (lf 1581121) (lf 1603340847951945826) (lf 3506473)) (node (lf 14966595743) (lf 7969930299079227113608) (lf 62129722712165) (lf 3228003)) (node (lf 1400875) (lf 48933972369429) (lf 1007735) (lf 10470227996))) (node (node (node (lf 112710479093893) (lf 16644571200) (lf 112710479093893) (lf 112710479093893)) (lf 12282405017) (lf 68725718556701) (lf 1157563659344281792)) (node (lf 10268893333) (lf 1859779) (lf 108203214782563847118798886) (lf 3359035)) (node (lf 123705863954589) (lf 5167947789) (lf 139104396091627) (lf 3285391)) (node (lf 130304007577765) (lf 1761367) (lf 2056403) (lf 15436284006)))) (node (node (node (node (lf 1597587) (lf 131952670539816) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 123709622509781) (lf 1153058410315186392)) (node (node (lf 14026940553) (lf 15033172047) (lf 14026940553) (lf 14026940553)) (lf 7010609527555859234970) (lf 53332690018337) (lf 3162383)) (node (lf 981871590655615122) (lf 8412634141899923931268) (lf 57731139051561) (lf 3539273)) (node (lf 99517413499043) (lf 62128917192777) (lf 62129856897071) (lf 3416479))) (node (node (node (lf 188423) (lf 126455917625396) (lf 188423) (lf 188423)) (lf 106114751766673) (lf 136904298930377) (lf 1711436586065690716)) (node (node (lf 29139004465171) (lf 125358687682646) (lf 29139004465171) (lf 29139004465171)) (lf 35738356244527) (lf 6913040483) (lf 3440925)) (node (lf 846763051944411276) (lf 99135754527523827993837576) (lf 7449976939) (lf 3539287)) (node (lf 127005875364007) (lf 6107603027) (lf 13577312605488510795824) (lf 1491079))) (node (node (node (lf 7379382255801213173892) (lf 2031798) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 20669964338) (lf 53332555816989) (lf 1720442135784570942)) (node (node (lf 1237015) (lf 138553901154406) (lf 1237015) (lf 1237015)) (lf 1441187619047604256) (lf 130307766132963) (lf 3309867)) (node (lf 14966841503) (lf 12175328519692063703106) (lf 68726792478765) (lf 3424613)) (node (lf 102815948431523) (lf 51132995510293) (lf 1007715) (lf 1491096))) (node (node (node (lf 1433745) (lf 15301640259) (lf 1433745) (lf 1433745)) (lf 12282306713) (lf 1826911) (lf 3162371)) (node (lf 119307280507017) (lf 46734143692805) (lf 127008828350631) (lf 3375425)) (node (lf 123705863938201) (lf 15906513101) (lf 139104127639725) (lf 3408241)) (node (lf 8707709974640019669132) (lf 103367511432038939215052822) (lf 1728691) (lf 94568469331996)))) (node (node (node (node (lf 872488965) (lf 12215222316) (lf 872488965) (lf 872488965)) (lf 35737416605737) (lf 123709622509769) (lf 8389615707)) (node (node (lf 7674638256168252833928) (lf 16107823216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 9224218816401005428890) (lf 12986944728738600517664) (lf 3293455)) (node (lf 18143888187405) (lf 98530627489893313900199942) (lf 128108608659657) (lf 3293515)) (node (lf 8412526040113757855906) (lf 101553310987325458780586000) (lf 110620845065368920025317422) (lf 3539325))) (node (node (node (lf 1237127) (lf 12886392896) (lf 1237127) (lf 1237127)) (lf 1466419) (lf 9150593986187843240136) (lf 208915598770268)) (node (node (lf 46732801122309) (lf 138552827412566) (lf 46732801122309) (lf 46732801122309)) (lf 4362592287) (lf 6913024035) (lf 3211559)) (node (lf 2214846487) (lf 119310502125765) (lf 7449960491) (lf 3277151)) (node (lf 1384489) (lf 14430150867) (lf 141303419363537) (lf 15033171975))) (node (node (node (lf 24740152582149) (lf 16644522042) (lf 24740152582149) (lf 24740152582149)) (lf 20669964308) (lf 53332555767885) (lf 14093861976347205419070)) (node (lf 100615582834835) (lf 9445602264933595480224) (lf 1062977070778040484) (lf 3457325)) (node (lf 53330676293663) (lf 1925315) (lf 68727060930637) (lf 3359079)) (node (lf 129205167022243) (lf 12544200348022960848916) (lf 811059) (lf 1597592))) (node (node (node (lf 1140957193) (lf 2031683) (lf 1140957193) (lf 1140957193)) (lf 16711688345) (lf 6510338079) (lf 3260675)) (node (lf 14563877013) (lf 97926090784102505085681668) (lf 9076843046387410583718) (lf 3506497)) (node (lf 123705863905425) (lf 663631) (lf 139104396091597) (lf 3506545)) (node (lf 7449468967) (lf 9076798002144061571270) (lf 974935) (lf 131951865233436))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 105564391079976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11745452199) (lf 9076798001593970114710) (lf 16577781975)) (node (node (lf 5436088337) (lf 123158724870216) (lf 5436088337) (lf 5436088337)) (lf 1116998272785121432) (lf 123710025162911) (lf 3416479)) (node (lf 32437539397651) (lf 125908377215173) (lf 57731273498697) (lf 3227975)) (node (lf 11208532131) (lf 1695943) (lf 130307497500845) (lf 3539315))) (node (node (node (lf 11074117765) (lf 12215287860) (lf 11074117765) (lf 11074117765)) (lf 62126769446953) (lf 136903762043033) (lf 16980599019)) (node (node (lf 3422740499) (lf 117661971955796) (lf 3422740499) (lf 3422740499)) (lf 103916399599773) (lf 1153045214564909264) (lf 3227927)) (node (lf 88521223397517) (lf 8486430125394151096454) (lf 132506789388489) (lf 3473749)) (node (lf 56628003282983) (lf 123709085524113) (lf 1080995317913600174) (lf 3473791))) (node (node (node (lf 40134926016521) (lf 1695926) (lf 40134926016521) (lf 40134926016521)) (lf 12282388643) (lf 104576584825608357357961242) (lf 139105000063164)) (node (node (lf 86321931657349) (lf 138553498501216) (lf 86321931657349) (lf 86321931657349)) (lf 105015911309471) (lf 15504007331) (lf 3408169)) (node (lf 10805829787) (lf 128106595147913) (lf 16040943787) (lf 3490145)) (node (lf 1333122667527872520) (lf 14698569875) (lf 8892402629997261095088) (lf 2031623))) (node (node (node (lf 95118293082253) (lf 125357211287616) (lf 95118293082253) (lf 95118293082253)) (lf 12819292311) (lf 68725987057693) (lf 141303956250849)) (node (lf 118209782210711) (lf 1614019) (lf 61029942616135) (lf 3473717)) (node (lf 10625756950164884652048) (lf 7315529805) (lf 110016382146554406048989228) (lf 3244397)) (node (lf 1351139265060642828) (lf 972894631594852500) (lf 2023635) (lf 14362542166)))) (node (node (node (node (lf 1204359) (lf 123156577386536) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 53332287348809) (lf 17249018089)) (node (node (lf 10805715085) (lf 16644636744) (lf 10805715085) (lf 10805715085)) (lf 94905178124557991190806554) (lf 1843297) (lf 3547567)) (node (lf 102815008792731) (lf 117111747289221) (lf 57731273269289) (lf 3424585)) (node (lf 15235080355) (lf 53331750395977) (lf 62129856929895) (lf 3219847))) (node (node (node (lf 13221798021) (lf 117659824472116) (lf 13221798021) (lf 13221798021)) (lf 106114751783085) (lf 136903762026697) (lf 16846119099)) (node (node (lf 14161240211) (lf 16644735060) (lf 14161240211) (lf 14161240211)) (lf 139100905906333) (lf 9445746397715736690848) (lf 3277083)) (node (lf 6936696433977169445004) (lf 44535120437257) (lf 8855486620552901755048) (lf 3408215)) (node (lf 100617059360931) (lf 8855446076609906966672) (lf 62129856946281) (lf 1245319))) (node (node (node (lf 110511187370117) (lf 15302312036) (lf 110511187370117) (lf 110511187370117)) (lf 6863008549520194945170) (lf 1126021967331868826) (lf 7986864191)) (node (node (lf 117108525670533) (lf 138553766936676) (lf 117108525670533) (lf 117108525670533)) (lf 1441187619047604256) (lf 1603338648727339076) (lf 3522857)) (node (lf 10671579287) (lf 8560262138234951729288) (lf 68727060930667) (lf 3309923)) (node (lf 10994736874783114616866) (lf 46734814781461) (lf 974947) (lf 11275534376))) (node (node (node (lf 112711552966797) (lf 138551351017536) (lf 112711552966797) (lf 112711552966797)) (lf 16711606453) (lf 68725718491165) (lf 1157563659344150720)) (node (lf 10805780631) (lf 1613893) (lf 108203214755541699262988326) (lf 3440955)) (node (lf 123705863954585) (lf 7315628109) (lf 132507057873069) (lf 3309935)) (node (lf 130303739076749) (lf 103367511432038939215151174) (lf 2056371) (lf 16107372656)))) (node (node (node (node (lf 1597603) (lf 16644374568) (lf 1597603) (lf 1597603)) (lf 35737416622121) (lf 119311441764553) (lf 2056315)) (node (node (lf 11879587985) (lf 15301640271) (lf 11879587985) (lf 11879587985)) (lf 9224227824150620029098) (lf 53332555800609) (lf 3211535)) (node (lf 981886983952621714) (lf 8412670172895966150788) (lf 62129453998121) (lf 3195211)) (node (lf 125905692565667) (lf 53331750363153) (lf 7584210991) (lf 3441021))) (node (node (node (lf 319495) (lf 131953475846196) (lf 319495) (lf 319495)) (lf 132503030833297) (lf 123709622395033) (lf 208915598884972)) (node (node (lf 46732801122323) (lf 126458199326806) (lf 46732801122323) (lf 46732801122323)) (lf 35738356244511) (lf 7181475939) (lf 3490077)) (node (lf 846764701413179532) (lf 99135754527527676485877768) (lf 7315742819) (lf 3227993)) (node (lf 6715398561535624495238) (lf 5704933395) (lf 13577312605488242360368) (lf 1597575))) (node (node (node (lf 7379454313395251101828) (lf 16912924796) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 169328347856916) (lf 68725718605909) (lf 1720442135784439870)) (node (node (lf 1252017190627065862) (lf 16644964464) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 175926222913568) (lf 130307766132901) (lf 3326251)) (node (lf 8191210140627843104918) (lf 1794253) (lf 68727060930661) (lf 3457381)) (node (lf 129205167038635) (lf 12544200349672429731908) (lf 1007699) (lf 12483493946))) (node (node (node (lf 1433759) (lf 15435874371) (lf 1433759) (lf 1433759)) (lf 16711606441) (lf 53332690034775) (lf 3195139)) (node (lf 14563877015) (lf 55530236715013) (lf 9076870068535266394310) (lf 3408193)) (node (lf 106113677893777) (lf 15906480325) (lf 139104396091621) (lf 3441009)) (node (lf 1433647) (lf 103367511432038389123694614) (lf 1126035161941164210) (lf 12215091228)))) (node (node (node (node (lf 1409359877) (lf 105564659515436) (lf 1409359877) (lf 1409359877)) (lf 26941055115281) (lf 136904298930391) (lf 8389615675)) (node (node (lf 1543675923) (lf 2031695) (lf 1543675923) (lf 1543675923)) (lf 9224227823600260169882) (lf 12986944728738600452128) (lf 3326223)) (node (lf 10478164982626875818004) (lf 98531217785703672605851654) (lf 136905372803303) (lf 3342667)) (node (lf 8412526037914533249156) (lf 101553901283135817486237712) (lf 132507192090855) (lf 3359103))) (node (node (node (lf 1368199) (lf 1491011) (lf 1368199) (lf 1368199)) (lf 3959857203) (lf 1794139) (lf 141304224768237)) (node (node (lf 10182981046450943836164) (lf 125359358771296) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 106115691405495) (lf 106993846205060452603936802) (lf 3227943)) (node (lf 4228128799) (lf 128106595147973) (lf 7181459499) (lf 3318163)) (node (lf 1333091880732508168) (lf 14698586323) (lf 141303419363505) (lf 15301640199))) (node (node (node (lf 24740957921293) (lf 138550948364346) (lf 24740957921293) (lf 24740957921293)) (lf 846776247694688404) (lf 68725987057749) (lf 141304224751857)) (node (lf 118207768879251) (lf 565315) (lf 1044961022799544484) (lf 3522861)) (node (lf 35736342732817) (lf 1053962173398220994) (lf 68727060930605) (lf 3424615)) (node (lf 1053937981860438178) (lf 12544200349672429617172) (lf 679987) (lf 13423018056))) (node (node (node (lf 2214731789) (lf 2031811) (lf 2214731789) (lf 2214731789)) (lf 16711491737) (lf 6376087639) (lf 3285391)) (node (lf 10805780617) (lf 97926681079912863791333380) (lf 9076870068535266164902) (lf 3522881)) (node (lf 8265006124671624741008) (lf 647239) (lf 139104396091565) (lf 3539313)) (node (lf 7449600047) (lf 8191327264458147414166) (lf 7986798679) (lf 16644276252))))))
set_option maxRecDepth 524288 in
private def p1314291 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc9617483248b570e2c2d5432785d20c9a02cc03b00b1082e10589fe82a70e240a94a2f8c0e0c8c27b429b853601c2202c46d080919de33b80068de31c043784a2d851a095437086ed8f421bb24a4c097129128ae077826a945317742664a278bba0962512c23300f11e063d08780846308dc11880789447075414b476b8c5a0a5a1d4c05107511c5e1aa859d0e2e1e3c3b54a21886e0e942544a1f8c72287647a825c9333266431c4a1b81c60ffa50bc245054e285a50cc245142f18b40eb8296942b120423f892894270f3c1eb46bb8d7601c2508c49b065a0fba4d3c58d0a011aee34a878d0d75101605d89a687ff0ffc2f3840491f3186431c469b8c0e0c8c20245ef8086040a14dc76d0d350a5614d85ef05290ea61d488f88f63019c097431785ce0c5a355c03d00761ec435587ae879f176c1e784ce941f037c2004a0d81c61002504c31914111b9630c86e4941717d42004a0985de0d2a503c5cf0999281631c85d707ad280e1d983f29403149c26d49a784ae1b9637289a70c7127fe2a381de93fb064c0ea81f093f707540c84477877211dc1f749f98c32195a4fbc06702e204da33ac78d0cea001a348c7890d2127d62f1857d0c8127ce2018405078612224f8c8eb0f211b1647586c49207095c48183d88e3f1c7c1aa49ef8a26071a4f6c1a304d527ae2a5864693d310a41f54337872e0cda4f3c20704d52796159826a8c7717642ee863b0397072c26644bd897612f4371494784b2177c1ec46cb928e1b2a4ccc99907b1278e31b891f0b7127860bb82c293bf0c6c2774757846a08bc03c41cb83961d5a34bc69700e127761b985ca93b70c6c4ecc4b509d5275e291861493ab01bc0fa468b8d161b2a4e9c8e9038d1b263c586c893a3146426e48e991d21b224e7c8e90e1d1c6638c8354939b17b42f189cb81c6100a4e4c2f30a22134a4e3c1a30381271605d846107bd270e26785db07b50f7e20883de92770bcc49d43df85e60f7a4e0c435137f14a430a49bd861a138238dc73b0cff0d5433f871a82fb17ac320416f82de05f24ddc4c10c0e0c8c28e84fc889b1804291844c925b13342ea86368e5b17642e9892c822b17dc14f83bf029e04520d0c7a10e5906760ce800b034105360a686a3812e01e205fc007017e19d43c686a293730efc1f44485890a0f0c1fe49b7819a0f9a4dac30107c526ce04b820500f126c60718323080526be2c9847b0cb126b611f8254935712d426649a98c3218da4d3c78b0f2d26962a085a70422082c14b49778c9219142b6857d12ed113619189570be213f20a9c153089a122232dc3b307e10cd619a80830661196632d85cd0cb1268e312828a9343174c2ec8656933f17542ec899d899e266e473825493331e5c392c78b0e491aae21b86aa932f0ec420049958bb218e24c9c6b700f2264608782c705311ade0e986b6931f0c1c26d498d8b2616c236dc1110db51c8e38b83548d6f0b1414b468d8d1a1ada343c6870e460f6a4c5c10f02ad19ae315866a9313075414e4987819626161de83e48d5705d408146858d560d54342871e85870b04161498388f6195a4b6c299053a052c4b6422d845a01e24c0c4310196040a4bfc1e303ce14e40e8497d8a5618524bdc30707d525e62f883e492ef18a41af497582ea25ce1d28437096125c625a84ce8ebb117c25145958b2a1d724b7c90307b5096e481825a92db082403c496b899e25a63ab868b0dce09724b3c4c109b51ace3ca86b292cb0b5c4b1c93504b9258613c880292bf0ddc320495b92b6257613b87d492b709fc4acc27510a91ae635c834f06a20c0c1d749578646181c20149558c32159431b49538c3e18e24a8c6010c060ca24a7c55f128b079c4a2863683971dec3cc41ab832608b40d581ca929b006417382e9069d252e12c88e7099d0b0e16180788e4f1d5c3bd87269293080c0a58078928f1a2c37346b9870a0e1c1a8468f8d1e1ae24a2c7990dbb1dec36e494383ce1b643ba49418b72134c3ba87538f2a1d4a49fc57f0c8524f61df83e492770ecc1ed49398ea61a1c37b82d48d5b1e3c35646d98f2a1b6249bc5850c85094e129893582f21bda368c78f0da124ce1d284b0926310ec21888ae8db70f0405844d183ce134436d87558f161d52497c43b084a22ea496c90705a124ae300851b0c2916563d087728b1f16542c7892980e20d5434b878f0e2d249e2928614924b18ac322463186b218c2491c8ef05ad1d1e3a487468f2712743c987950e8524861de8402923f23b43ba491d922e1dca483c6550f3f241c3cf475f8f161d7a48dc46102c6127248cc751122f1e843cf49158ebe1e2c3d249138c5617da488c5930b65243e23a8652921b1e94398c78b0e61242e1df85f69213152c32149078f421bd2375c68f0dd524161de83fc92071ca4374490181860f041f248ff88da18e20bec17d00f11e063c085e084bf034412f48fd8e121a7e03886850d3d23ee033807891f3019c04e48f78a4a15ec26e48f58d121e5a394c68d0e5123ce11f825691e318e4477c6f711db1e543c948eb8f421d72474c78b0df119ee00380710cee1e3c34b4679800e19ec33c48e78dce23963bd87568dff1a3c37f48e38dee23863ca87228dc7001c1aa86790f121c62344c6890dc905e63ca86e282db05e40b6807886bb0d7400c48df860e0f8a46ec22305a1) (q (ReplayFast.packedGroup 6 0x1e3e3f186270c521e3a544c39b0b6d28462dc8a1107361a5a543c16305a52a161be83830b6d2a0e17582ed0bed2a061c9845d093529fe1ec836907b529ee33b86bc890729ec24142e385c60b7c1ed46638c0e147433142b5842e0ad41684a7d8b0a191a53dc3b508820f62223c3b508a211e422342ff8d2a1a5c3818677076e0f641ed836905fd29e609f81410cad29de1c183810ca528462dc85b30726284253aca6d09a60be4380471d8f4e1c7427549a5857226922e2c5c50fe529ce139885694e31afc0d445c58b8a1fc2537c5930bf6194a536c54d096e1332535c5910a9a16ca500c303140129a6181851d09b5299e03b80730475299648e85b294c7189c2b8864694c3089c51d45c58b8a1f9252fc2b90f2929760bc825c94b724d41684a5991e605e437b8a5785720b4a073c0e70805295618c858d09ed294e37a89170cb1294615d82bd0d01293e3a984ce949b1bd448b8a46949712d428484cc949323942674a478c4a0ae44c14a3d844e28f2521c847002e003400a83ae8f6f180c3db40e781ce12241fe4a418c4a260a4e1c4c10a3613724d2c62513fd108e2f585ed09fa09a4201435d8a3613042118323137613dc01f8269036a06cc4ab85a7078a0d742a0830b09b51f7627b84fd041e169a331c323098226ec27b820f0b4e06dc2a0818709b917163eb87d51466198c4d287e714861fac52087ef13860ecc11f89ad0dc21b9c0bc891711ca1bdc2e287ed0bfe142425a84cd0f02152c30b86408b8b08fc28f82b90fba0b442bf82150c82171430b858d0bfa1952522c0b70dc702f43714a438fce0ecc11f860514821fbc29285770c2a1924320840904e617ac3ec84db057226b417787dd0dd20abc39487cd01760f6a520ca3713852436329890d07dd269630289a5138709cc3ec49418442156c1ca8940934b198c51b87ef134a1fac4d686e90dce1ca447289c30f0e18543f685030a5612d43ef8a3f85e6133a4e1c7e10f5a1f6c204841f08461fa43ef82f30a2a133c4e185db096e12e405b80bd07ae1a0c4eec45108ba1c7a4d2c23f0aee14944d286490c8217ac26e84db057200bc3ee831303d6277251ec2b905a128ee31282b914730b443cf89fe8cc7198c32f87d90fde28de15c822705a228d637b8179135928ce3ea826f0fa512b623a838d095928c63a98775122128462c887008e23130438887390b7216dc2a5858d09b613dc17783190661260e2fe898293ff17ec2c9865493671a04383831e934b108c4df49778a2a0bcc4e148838a4613e23c6c8a10c9215b42be828f0c521912357c57f0c910a3e006878c80e301c414d86d50d5e073c085828e90ff11e423e892890f7181c281851709ee0c8c447421f843e017c0f34841883e18523eec7d10f971e543e2c6f702f209523dcc55b13911ede29184230c291dbe29e80710ede16723d7c39312511e8630089d68f2b0874168478f802e005439b478d802e005437942e186fe23f4170478b8c02180c45b47898a36130426f84dd06ee0c4a3c3c6010cbe1e1628f861481d7053c05680ea8f070a9c03381f08ef717b41f2477983aa1dac00b476d874e0272227c62f089d0d6e126824b06b51d8612082430cf10a8615081f306f20fa2150c37707d108d608782c7052908be150822f046a1d323a7c8110aae20523a6c2c300f2043c14a44ff84960a7227dc4fb0bca13fa0cfc1f303e215bc2bd8017001a067a3a4c2a712ed00663e280188e7f1f2c3a447378f5e1cfa379c7c90e6d0ebe3da86f286bf1ee41af42e980820ba21c3c21113490ca61c383ae864f0e1c1944325870e0c92190c387064d0b861bf82e0863f0dfc18f431d86fe0c72170c2e106410c7e170831e863b0b8418e435f8f6e0d7a00bc01706bd0036006835e802b00541af401990f600623a4c88300311cfe3ee80188e6f21fc00c46f3908200621adc35b00310ba6174801885d70bac00c42e785ce0062176c2ed00311a0e37986828daf1bcc36b46c38de61b0a358c6f30d610d5639f835480e31cfc03840078e7e001a33ec76d0cf91a663c486988e471e2439b46bf8f121afa353c7890d4d1c1e3c487068e031e3c39146778f1e19da34ac78d0d291b3e38086ce8dbf1c0436f46a18f161a82387c78b0e1d1a763ca869c81171d2404547338e921cca389c7490e251ce63bd87788e3b1dec3b047118ef61c42223c7a1088d17863c385e08d431e142f0469d8f06178225fc74f097d1a663a684be888f1ce422343558e3a0d52045c6a1011501c634e80708d2b1a5403846818d3201c2003c681000d19f633e80068d071a0c00349a58a8216ec2d34993881e28424bbc24513251c5e1c18716897b0b9425e495185ce25da1c5c38b13491136211844c8d6f091435b41a9806e06a206bc03501ad12fe17284be873f0df41cf42ff85be0bfa2cec3830b39120e1c0848285fb0b7c17e404980660122190c03906410c7e01c831e863b00e418e439d86fa0e7206dc03501b5036601a80d887130e2c4d9414d871205321d7c2e912a10c4e173831280af00ec02b40538076014a02ac03b00a90e161c283ae875b0e141d640e9807a03a2075c03d01d506ee01f81ba837300fc0dc41b7807e06da244c38909110f2617583c8862b0b9c18a45a5871616922d3c38b0b4d16a61c585a8891b0e24246448b8712122a194c2e90651) (ReplayFast.packedGroup 6 0x2afa5c8c55716412e3e45783bd117511260aa844909112aee204840f08221fc445d8abb115d16d604380850b692e3612486f28b6316c432c409981320dea349c4c109ee1f741ac85410d250c96020832481530f8c1f2802d01520bb21fec5f507f92e2e2ad8b6a9713142c2c9875e970f0e5c0b284a2970b0e5c2504b83854e044409a49df8a0e12d44ef4b8196162cc25bfc47b1306175c1f74b7d8c32194a502c8e111da2812558c55715622db20a7c55f135102b6056814e923f155c22f85b3123e18d25bdc5fb0576166c32a4b7986ea0e1256fc16308c22b7a5a1c6190aae2d0a5bbc55715652dd62c684fa96e722c432f88ac96e3155c5928b6c8cd3199c334886a96df0c8c1a74b6d8aae2dae25a850509992b7e56f849c89db12d428284ec96d3182c23d88ba829f053c0744b67819610c41f54b65882a0f925b1c0cb16892d8600581b896bf091c1744b5d81761f92512c2031449151e2338792815f091430084c10a3613f43ee84f7036618b42a085470bee270c26d829f015e00bc1754b5b8c3217f42ab851114ca16442cb863716121e441c88399122e285432b475f863617f4207847b0ebe17542ed890c8d4722842b88583051d051e0a386a296b322842be856d051d24ce315862f0e7d10a6104820d0321093e00b8015001a0d7c1278a82855b10a4499425f855a097a5abc45508f21272599c39509352a6e25b8a9a964f038c305841b1241289e22d8b328e07097412a80b50172176412089950cf218dc22d846f164d19d61f183e505de02cc51384ce85fb19d438182fc92d70f941f180b305de25aa5aac25516a717742674b518a32259a0bbc57d0c8d05ae0bb816a969f167c2628a2e969b167c26284f890bb2b5c42e416b82d601e25a5c32315752d26041808109412d1e2c885b4968b0ef420c83e48c37186c2aa86369687141459c4b418cd210ac30a4b0d961a095a048c76509dd014e21a83a506960d44012805301222aa259fc20d036d2cf6333884094cb299432a4b3b88ae24a259cc9ff0b26299259bc0cb07d52cd648b89fe9657187423b8b2b0c712cce30e8638966318e431b836f08a61c623c2c6010f092cbe1128b2d82ca0b5a595c8ed0e5d25f6217897c9653155c4f786c702f228a63a98a2904a926ae2ab89aa95d32ba43954b278aa61c62592c75516471e5c4d44b2189a6267c5584b1f8a26070258ec96f04b92b56059825c87730ee423f85fd0b262b5258dc2bb16330af44944b178a9e186c31b4b158b2e16444944b13860e097405983ea8f271e4c31c4b118dd60952587c1a309e12c3605983e49617154c4d44adf95be1d0a584c5570a22278a48ac5930576069c4ff891509e127c62ab89db13e226a204fc09f01ad2c1e35380d693b314142fd859313b1276e2fe859313b52c162f885e513952c0e23388f896030bbc1f54ad38a562b4a57fc59315652bf61238609036609aa57dc6010c292be625a8aac95ef0e542504ae789820d642b8869393862b9c26d40638d2a1a4c0314aa78576165c10d8aa70cb12bce3108af294d70ecc1f748fd844e17ec2c984b505760af452888fd0e0e23ac18e87730b2a29ac3d740a7814e035a57ac3bd07c52bce311892895e313142fb4aef861226da3d7c39b0f5d0dce29284db06e62bb62e585c3040a16aa575c54b14952ba6375825c948b114422e8a4495cf00bc18947638a0e12d43b145958b2a16da572c2d50f3e26ba571c3950a2e16da129c1630176094c16b4ae18ab616ca4ebc601085e275a56fc8e107b1293e25a89110eea1d4c26645958b2a13aa3b1ca4f0e5d1d7e27587630ebe1ccc3d283ef0bae2aba56ec4190c291c9e39383d695b702ec12e4ad98f021b8256bc7d704f220ea015c3110056138a56ac31b12192b4e21a861495a319844204acf8aee190c4a885eb09b5274e4e982d6959b189c2fb4acb82ba0b4a564c60308322412562c2071589288e1258a22958f09340888298958b06340ef4ac38cce185428f852b064123f627684eb034e23f418e4ac1874a0d4a55fc0cb07c92af601683149577182c0718920957307740c84ab7848e09241734ab58be20f9a491c9230c79247630c85930bf6194c2d8c91d0b612ace4d4891f0b652ab65568565156323943cc8636955f17f423d865294ab155c31b88f591ea0952509c5fd0342245c1f78a550ca50f7e50983de955b15942664aab8c0213f427b820f841e06da420c60310812aa633383a5086a12c2358c28d014a042e145828d0a72042c358871e876b0ed422b8aa10c7108862af822113c52a9e48e85b68b1f03941e28956872716e42d9839b0726163a415c82b0a4620d2552c58d0b852a8e1bc813695431e5c39283d6856f0edc1ed413b856e04ec1694a9f83fa07e40e0439d873a16da09dc13b05192a760fc871695371c6425c8678953304140984217842e0aec1684a978c12131c0d984f8952b11d42544769844a24a22b3c5670e370d543b444718e3611c20a1c1430519225e234855d0c6921d625c84cc8f7f225c43a87bf12512a4e26184e08a7b14f40e74a75938e13e2452ca6d14ea1564380473f914a005c00680150e7d2a4611382d0951f0e34254478f8c52189c3f1800d0f1d22762bb8640803315fc2c4889d002e003400a8018903f0884113881e951b1d8438c49ed856627b2545c67914a1))) (q (ReplayFast.packedGroup 6 0x288c2f58587049618344da81d5052a02b40378617179614443c188628b0f065c2c389bc90c72134427885710a6210c430c39516111e0e57e826b04ee061c0fa854b09ae1e0c46388bf11862ac446047838f06224446c8b6511791e0e4ea87ed15fe1fba288c9b500aa0a9c51181d5052a02b42f681290022002c4c48779021e14443c1806f042a27f43e782270fdd1e0e431886115fa20f2288c7570542049430882dc80ab07540088055045e1f6415381ab03aa14440fa819700aa00444a4857302a208c41018079046608544da8bcb0496097c1598783177e02cc09b451180aa00440d589490ae60544118829303aa08bc10a82b3136a2f2c30682a70a96144444387e710e62182443c24b098e06cc0f7487385a21bdc47689a90fe51ef630c89828f071ef44398895110e231c45f88c316b622ca288c0110016262426b854b00aa06ac4a4857302a208c4101807904660754117821505661e0c288884c8f071e0c43249b5877a1064094451185a21bec39c87ef10860e5428885b88f07214c42183950a2216e43bf86ff05a220f2288c5ad111214444084573854e04ca26bc573176901560d5860d0496097c0ea801100162624153805500b207cc0f88bc509ae061c0c5852f03de17b4309812883df17dc1c58501077a0c920d5c1d50022002c4c482a7049601bc03380170586132427f862d02a21d241658429042207bc2a4405983aa00440058989054e092c0c989fd0f0601bc00b84c909fe10a41d6405583aa00440058989054e01640c989fd0f0601bc02a8017035613fc1d6c15100f101661598bcb0c1a092c12f81d50022002c4c482a700b22f1c11a82bf058a01e4033878303e62f140c38197031619c430a8419064a13f44da89d5075a0dd404e8159116a2f34463889111b22d965c488d4916b22d445e43ad83aa1e0c0cb80670022002c4c482a7002e0eb427f809d02b204945b28bcd116b22e445a8b71116d2f3643087ed15ca221c45f89f111852b963f7822715c92186432886b10c22e244344bc780160164125825f03aa00444c482a705020b64161806703e62f145e3809c979700440058989054e18ac3238bc98b1215d400b4bc786ea0eb2306c5e70c1a04a25e2c1f30b02067a12fc19504bd2ed62c38016936b203c404880d176a204a094c1d50022002c4c482a7049603444da80170ef2132427f862d02a217dc30288df111a04a40f985750ade27f409481f30a960f8c17786010c0a2f024b4c9d512d12f064ea8bc09787204440c881516e2204a5e0c857109e2c94269412982520f92446c203111927564ea8bc1119214344654bc18a12144c46849d590222054282881292d3203c4068811102a204c2698919135d23ee0ea82a70496004421481f1111b08bc16540d183aa00440058989054e092c068888d032e130c21483e3061a005c2b984ff03ea054447d488d81a20f8c0ea82a704960044005831506ee0de44ea81f303162524101822f02660a4c0a885f70c0a0b2a068c1d50022002c4c482a714461de414a862b0ef601bc08780b3019603441f182ef06ee0c344ea81f3032608c43f9888d1002202440888150a2225a45e0488d9786222644685130a2e2222446c8cb0a2a22325e1c7d30fd62e443f74bc18aae134a5dfc7f30fa62ef612e89650d1205740b286f90f2e1f6c3d687e10f9e1fac5ddc2170d752ee646388bf10622e4446141b1830e06340d8878305452ede213843b06490cde0238336976b2e2440a499582f223b44ca825697670b5c169825d04aa08945288bb181721d824c4c2a7022618bc1ad8988845310bc46f4219845208643a64baf8c56298c323858314851af635e81a892830bcc4a04bad81662d125d5c8f513512ea63b08b30974f15944a241ff8cae07fc3294ba58d9e071a5bfc8e1128d13fe31684fe8ed718bc08982988a87150c3b5406580ca04da507c3c5141d1aee30c8b0b135218e42b184531251059e35d816696cb27dc3f94b29822201bc09949fb8496131c0c989fa962b14540e3473f8b0215bc39f4ac382aa122255cc7f3156b09e442b444f8226113a4d8c5f109b5264e4c7830708622ad2349c6010d2515e62898b2886e715e41b948fd8c1626c230ec3290c391c961de8b64873f132455c4363807e010427d403588be186431c8791122e2abc20581a1076617f423d83ef0f2e1c941eb879b0e8e264c4c181ff0cb605141c18035093a126c04386810e0e0c7c1b186950e42164c1cf42ff8a1a23f2171c2e305fd0e4e542839286bb18241ae49158bf624524a0c517128128562fe8b7e93570e0c58a47af86fa1eba486c381142921fe2fe890c8e9b0e0443f40a98be202a217ec50d13550b7e16f82fc8773188c1dc40e78c16039a211c60b08450a8e151874c8ef3092c3bc49b1884a26c24edc50513b5014e29580528c3b010456143b58c3a0ed24e5c60b1395274626089d095a7199c5694ab984962ae2223c623088d29a62608a68940315e450042e180720b825c9c42d17252da63028b68969f14845a74b518aee2d4200cc57500310a3e450828e926718b4499432980820ca2193c041064d0c8602083208edb019c3b64ac1886e2b025d1c18d03712e862868227038124fe32f893e973f1b2c12a4b9d8eca1b3c0e04b9b8f021d425ccc1d705392e5e00f80be972b0bdc2674b938bce) (q (ReplayFast.packedGroup 6 0x1b1c3a98a4b099a235425981910366215a150c52309f213f41028323079217dc12fc62d0b4d03ae0758ab911b5072610285a681d70a9c068c62b0c8d02b65e4873e80b3070426681a30966064202aca7114a1008602a8bcb11b607540d582a7015a07cc2a5801100162624125825f00b206b45e2802101a2015426b82b3119a235c14180eb10d902b60ea805900420acc0d681ab01a22f2c02a82a70022002c4c484d7045e25242b98151046202b4466886d11ae0724141c51315221bdc3a988ed125908ce30c88f105a102b65e5805511b500865e5805511b6092c02a825f10720a9c008800b131207540d584d7052a043c3bc83611446185c02c81ad01a22f2c02a83cb030223343e380ad042a08c446b81c90a2629542bc89e31642090c010832f05bd02b602a82a714460044005898903aa17b414a877900b206b4125825f0542032c09280ad050d06ae008800b13120a9c03781ab0ef106b60d689fa81a3015440b405980aa0754008800b13120a9c02c8779052a01bc08780d103de205a116c59316ed07be00889fd046608b2094c1f30a961332056c0550496097c056828281a307541538059052a043c51185eb0022002c4c487790b0e17b45e580550496097c466883911a6236c28480d107d20a8417782311722235a068c055054e092c12f81bd03aa0a54065812501a20a1c056c1d5054e0a540878011001626243bc806f1446178c2f680550496097c3ab82dd03e607c45e2866b06ee061c1f1826b082a02b2068c1bd050501660d58bcb02520a9c008800b1312075426b80550496097c02c81f3178a152c068405980b200440ea81ab17960154125825f129208bc2b982930a2219b2094c1ab054e00444fe82331292080c1d6857280b306ac1538011124a01642b98151025228944fe41298496097c0d582a7124a01642b982930a220044005898903aa135c02a81290393233446b855711b504a6153892501a30344075c2bf10a901661538011001626240ea81ab09ae0154125825f129201640f98bc50a962784068c2b311b62f0c4ea88d711a6025630c89ff16721e8c113875316da219a02ac24b04be0754008800b13120a9c3068bcb136a015421781290be217b414b829d0a220acc0d5815109ae0344075818707c207cc2a581c913aa02540ac812507d60bbc0f7861505b20d2424688b5094e2ee45e0827912d216c41618ae505fa21aa161c8c9164220d20f7c60d00aa0044125825f17960754153842f025217b414b85110be206ac06880eb030e26d414e815107c207cc0e4809505b619c40ba816d058a0a020e4c52313ae0e1c27c40958022002c4c4824b04be2f2c4da8055085e04a42f681d5054e0a5c288829d02a206ac26b85f101a20f840f981ef012a0acc24684a90392203c40688111032205440987bd12322db20e4c055085e004400589890496097c5e589b5025217b40ea82a7052e144414e81510356135c2f880d107c207cc0e481ef012a123425480430a960acc16182bf0c7a22f445c88b70c3214bc4ff463d8b62214c30c852f0f7a27fc460452f8f461d4c4288b6d109d0b0e29788b4812b275404a82c28a5f27541598b670a5e16c646388d9119e23544d78919149514be3f782fd044e071c36486f915210bf6432886710d20bf43de41ef854e01542178129049607542f682970356072400889b5053a05441f081f30a9603ac0c3860d0be20344005898909ae0acc12f8511179607bc1c68375002e1504297834f0a02140c161876d0f4e0afc13c88b50c7a1fbc3e088650b6221a23e0c2270f811e9e159863d0f4e231c46c88bd11aa16c623d85930b611e9e425884d0c32260c3d187a70ea61ce4428898d1496232a31ec80f101a206440a881308f62472161c38d0a960acc21782c316f21d2424684ab0c7a2254401822710a5225642987c18b721dfc37f82d08a5f0d0c27c832687c310bc4a4820300f2024c04d81c903df0d4c1a68523064d03ae1538055085e04a42f8824b03aa17b414b81ab01a20a740a889b504be00440f88429032225241178079012603aa0e4c3e1026d03ae13280eb13020a02068c1d50496064c4fe81c9032101560ea82a70496004402a842b01a217c42f68297053a06ac0a881ef032627f4119842900f107be1538011001626240ea824b00aa10ac06885ed052e06ac26b825f0a2217c44da8bcb0c1a07bc29744d7832e135c0fa41ef8496075414b829d02a2004424681ef1292080c254809b00f107be0ea824b03e607c40c381ee8a5f0acc215852f13aa18545a0863d0f8220244068811103220544f888128f830acc3e0887790a621ce13c87ee8f83089c43988d51116232445b87c1113221dc5ad487395721e0e54886f50cd3245c30c89fe8c7b19a44378867100e21a430c89ff05fb246417e4055936a2f2c306824b04be0754008800b13120a9c02a80cb086603442f885ed052e0a740d581510a221e0c43181f303e2135c0c388728c7718f43ce86eb04aa18ec4274887906e089c4004873886607bc297861504fa19c2431c1511292080c03c80930206099c075478383560754153801113fa09d44464511849607541538297053a05440d5801100162624118805917890156125825f03aa00440058989054e01543bc829500de043c288823113fa2f12288c2a70022002c4c480550ef2) (ReplayFast.packedGroup 6 0x43c0f7881500b2135c465854b050620dc05682a191a22c945254283854e06ac0ea80110016262400b84ff021e1de4264819504de23ea075c0110016262400b856f054e06ac0ea84ff021e07bc3bc84c909ae016407581ed013602b4400819511f507b63198bc283930b340e440eb854e06ac0ea80110016262400b84ff021e07bc26b856f01d6275402c82cd0a961de415981c9812a0a0c46440eb8022002c4c480170ade03ac0568129035a131c0d581d5054e092c0e481ed047707c40c882010475072615381d5035603ac056809b039207c40f6c19503da20e20e4c097026e209c06487d481d7026c1538011001626240ea81ab09ae213a056c09b054e0044005898903aa06ac26b884f054e0754008800b131206ac26b802100b2026c0e480ad10aa03ac2a582870a26214a143c63b1642086412e83d510910866373868911ca1e5c49640eb8c0206ac0ea82a703ea061c07541ed830e04a430083e0815b04a40d6825103560754008800b13120a9c2888bc50bc618b410a8231002e043c2c0829503ea0acc4a48187025e02b4059886d14b609720e4c1ad1006026e0d684c700420a9c008800b131207541258013046a06cc30482190462026c0e482a1102d072615381d50022002c4c481ab09ae072414388cc83930a9c0ea823500220864118824b098e06cc0c881ed0c1203ac0e488d684bf0f5431c41c980b20a9c008800b131207540d5824b098e06cc0c88609043207b404d82350462085416d801703922a5c280833f06860dea04dc09b054e075411a8011043208c412584c7036606440f68021001626240d584d70c1206b402c825f01d60a1a160c619120e2a42143c2790fd5097e3a782c081370a9c0ea823500220864118824b098e06cc0c881ed042a008400589890356135c3048129035a0164319866d0a622a5c27e820503920e24192823b04be286404d85f705660fec1fc84af119a0a1c2ab82db05810a1e456886b1186117c11942198496075426381b3032206541538129035a01640108011001626240d584d703e62f1410c83ad064a0b742988a970716097c1088afd01c60a1a1d6c21903aa06ac15380110016262412584c7036606440ca81ad178a008426b860900b213f429882dd84f206b415381d50496131c0d98191032a07cc2a582c10fd60eb43f742c19022202c40a8809164a272210cc2a70022002c4c481d50496131c0d98191032a06b40d58bc503e6182411a812905ba08641918501071617b447e82868433086412581d5098e06cc0c881950c120a9c11a802103560044005898900260f242fb80e9058a0a4c03c813502e2034a074c01315fa03bc0744219854e0044005898903aa092c26381b3032206540d681ab178a07cc30482350042135c0098133026e034c0d882c5052601e41c58a970a0209e407d8531068602720d8c0ed15f904a601081ab03aa004400582a7002608bc0f881950252086413881b0843321540ea81ab054e00440058021045e07c40ca81290a5d06c6069813682f7180444141738f461952094c2a70022002c4c481d5045e06b40d581f1032a2f1426b8021036201640bd817302d60b041098a230ef2163430b83610fde1fa43e781f30a961eb43f587e50fb6144c22f891f0c6a1e443cb89170eaa29b409482190b9e194a297c013026e09f406943e1835601640ca80eb03da0eb42a58827054e0d2441e43ad8a960a9c13982fd04f21f641a4c51303aa0a0c1598a230c2e18dc52a87970bba1d5409442dd8026148c27c84fd0a820c8c2d3821115fa09e407440eb854e00440ea81ab00b207cc11780ad01d60b741a443878bfa20ba1a4c19505fb09e43e942dd90e6144c2ab82790fb20a0c1598a230c2e18dc52a87970bba1d5426642db8a26155c3168a190a920acc2c685b30c321dd45328753140d0b0e168872d0f8903ae0ea81ab054e07cc05680eb10a5064e0ea81ab054e07cc008800b131222343bc4125911a0a5a075c19503aa00440d582a703e608bc0c980ad14ce00840c58059111a288c31681c909f2148c28188271092210c1798b90815b0754008822f032606540c582a70a3e08c427c84fd046a16fc30a8bb7050101660d581d50022002c4c482a700b202b40fa81f3032a08c428882350c56215a02cc011001626240758bc911b629cc008800b131203ac5e481d5054e06ac02c89fd1032236426b88cf0a9621bc113812505b22352092c2a70496075409282c3052e0044005898901d62f240d5805903e2062c0c389fd09ae008446d88b10a960e2c30081590566206443788d9044e233c27c8523112224e44e442d98a2628c452542c3854e07540d5805903e20654008800b131203ac5e488db0042004c16141258022002c4c480eb1792075415381ab00b207c40ca88db0042004c09282c3826e2ad40694125854e06ac0108011001626240758bc903aa01640f8819505860a4c08781050c5a27f440c886f030e135c46788b10a9604943f988d9044e144c44088a3030200444fb817500f2231c0fb82130b1a16942d984e50ee61dfc3ba84470d9e1d4c45286bd03810b0e0058013026604d407c80d280b3002c1538011131207540d584d701d62f242a581ed00b220640f7810f052a25240994059842a233c46c851303aa092c16181c100b2068c3aa81910eee131c48888d48587)))) (q (q (ReplayFast.packedGroup 6 0xf8a288c51509d913fe372825489db10641de85cf0ba62d141f184d781660bbc4a54287850e0c8c20e44c9882e237a252c4f9062216ec26d441d924209a427e43fb807e13f215fc8cd1176234c44782bf0646107428e81b3090a163c37986a30616259a1d0c52516790bb6344854b164501362918841083e163c176852300990bb60dd841f0646121429184fb089a13f42a2803d098e0bb4006830507420d2a026c1bb0646108c2c7803f036609840da826915061a6c24384a500f201341a843e1864626ec13280ae87931c94016858f06460c043798485051e091c2638acc875b14841d2834a871309144f2437b8ba62e7c0e3436591a622ec42a8b8f115e223c4ab8323050e00f448280e7089617dc1f1834987ca00b455b43438b9a174c47a863885bb174c3e282d685b717342e98a54857f234c45d888f13762332151c42f12f50a8624e836509410a4e46d882511ae18ac2bf8646850f131c2f8841712ae02a601e80a8850b059411582d683e7088c0f9428386360fba11dc06b026908d61b2892884672ec412e422f80d6031c09b422d969224a2109cb1f10ea06a20fdc691009107d61e082ea83e7157c55941ef8ac2051a0e4c6770b2e1af20ddc8a10fc609e442341ad855619220d5c08102ba01243488680832b044456382670161064e0b2869e82d71bac4d64147843a0792094ca4b11ce26b207dcb8b0eaa1ddc282855b04462442075c435083e0c92064c2d111de255204bc523145d025600980ad0136209c04a827b0026026c3ea40958026026c09481ad098e06ac0ea82a7049602542d680eb032a07c411d8097026e032414240eb802602b441c4095802602b415381d5035603ac41c819503ea160446b4013854e0044005898903aa06ac26b80eb049603ec11a81ef0266275404a82b3144617ac0b58215002606540fa826f0322152c0d188d7027e02743b988eb11a623342fd84ec827f16cc04ec59311a5004e02c82a703aa03ec00881ab01d608d409983590b4a02740b580950566288c30b85e3052a002c4c484d703de0d84010824b042a27543198bc3037608540c981c9056600440098147026e02cc4b2825d027e1b9c344868b0f2e071c0e086370c722c5c04081fb0aae1efc22b88a8839307244194147828e080451541bb8326060444d87c310f2232c456883705760af400981bb12ca0b5c4e980b3003e02dc37b81370cf223b40ba8b81118506ee0ac813701660974373868904321a2c3cb8553038e18e40408b3a8027002c00980d3037607b60ac81368377064c0dd8833106e072611688348377259416b86f702f21d4c47682550c6e18e42ee87eb0aae133c1ea88ac8327219c43482db10d505ae153801103aa06ac07580fb046a04cc04a82b31446178c1ac85a5013a07bc02c86330042002c4c484d7049607c40c38195178609ac109807902d604dc4fb815902da1f640ea81f1032a07cc2a587ef044e248c0c9845f11520d24416419383aa07c40ca81f30a9622fc1a4883082d7002c00980ed01a504ce118858103e5025615381ab03aa03ec11a81ef01d60d841ac805900420044005898909ae27542d2809d012a06540f881f504de08542a588d70c322ce446940958c660a9c5e180950a9607cc10a813310ce21a45a1886a8267064c44d87c310f2232c45688370466154c22b871905a21bdc0bc825504ba049605e8760812b27543198bc3012a072415088ca813b0afc04e409590d2025443540fb81d60d6402c82a70022002c4c481d50356135c092822f03e616042d2809d0566214c1a1884e813b075415381ab002208bc0f88195030e03ac0f983750042002c0098213054605ac04e813701f6034a092c0eb00b20a9c008800b131207540d584d7024a06ec0f68949050607bc08781328507049440141ed83aa27f40f9858103d906ee09282a703aa06ac14a810f03de200a092c1d5054e0044092828303760a54087823110a50a0e09281bd01d6016401082a70022002c4c481d50356135c0f981f10a9616040ca89d511960a1c41b41bb824a03ac15381d5035606ec0fa858110a506ee0088949024a0a9c0d5819510a614441498132824b06f4153801103aa06ac12585ad050606540f88a67037606442f58124837708040dd42db8aae0b62141c059054e00440d5800b1312075426b8021104e06f42d689d5109e155c1434193837a16b44ea87830392155c46440eb854e0044005898903aa06ac00b8779099213fc316810f01d607cc2a48231040616a407581d5054e00440058989002e13fc087809b032503ae15381ab03aa00440058989002e13fc08781ef0ef20acc02c84d701d60a0c16d8811100e04a416e881285b7092c0ea80110016262400b84c905b606540c882a70ef206ac27f810f04ca23ea16dc2a703560754008800b1312005c27f810f03de15bc075828305b60a9c008800b131207540d584d713aa144c094886685b70a0c075854b054e004400589890ef20acc02c81d50356135c16d8829015a025443442db8506004400589890a960a9c0d581d50ef20acc02c84d702520afc16d434390a20b765b68619166a1d4216dc84f05b62dac42842db8ea219a4428428381d600440058989002e15bc153877910d60afc42940eb8022002c4c480170ade03ac46b80110016262400b856f01d60a9c0d581d509fe) (q (ReplayFast.packedGroup 6 0x234c3e4838905ba145c0ac888f095612c424383a6829b1fc42fe88bb01c617ec46985d30bf2053446682550dce239415f88d7069222bc1d68365111d0eb62e785c486cb19942108323169e12141d689cd12be0a3a1a4c6330bfa22ec2fd85f90f8a14541b242bf8a260e220a6c7f10bfa22ec21085fb11a61f242fc84cb0982107415f834911ae0cac332857716a214644e8802f06260e8c2e584b1094e170c102814c883b1fc42fe88bb01c617ec2fc84cb057e145c1c4c2270ba617e412a86e70d121a2c37c81c1147a2a440d1838910b90d261a48af50c4e18a41af4261805617f445d87f1118a107446d851108360982288c51104c3098445745118bfa22ec3f883bd0686108e23383e501961ffa026c4c1169e255c02683c31402003220ec02b118a17f445d886d102e1fc42e785d30a2210742df88cd04aa1b9c47285d10fe217f445d80e30bf6234c2e784230b7918fe0b18a5888470c8c4ab852108460f0c5ac86408b7f17ec46985d316a21af412a86890df20d743ff816305ba295c10e85b110b9107646285fd117617ec46988170fe2173c46b8227083a233428985bf081224bc20d888f0a6222bc1ca82f3099e1d6c3ac87550d9e1c4c3bb8b1f06622b8c0d1860f86322dd22dfc8d7083a23342898227118a1fc42fe88bb01c6174c2fc825505ba0dec373868902b2058c021868b0df21ffc0818b1f1522031c0d182b3048e09aa20ec8d7044e23142fe87f10ba616fc497841c8b7f235c11388c50bfa22ec2fd88d30fe2174c2fc85bf083b107444745bf81c60c8c28e804d0dca013c03986b88a2300ac2fe88bb0bf6234c43688170fe2173c2e986730a22233412a86e711ca16fc2e8c92f0836223c45785c58a2a28fa2dfc8bb0b9e17e42c785bd911e145426782ef05e62bd4457458f81c60c8c2c78b4f12ae148458284fd09ee0f0c0d985bd051e16fc37945118bfa22ec2fd88d30fe217442e9857716a214644e882ef005e095437486890e521be42888409020224bc20d80fd062622bc1bc83db01761ffc1ae81368a230bbc46287f10bfa22ec07185fb11a617442fc863f115e0134447831308220de41ed80b301761ffc1ae8647026a17b431e435d85560abc42e8a5f104901364dd858f03661bca015c5c50056173c2e985f904f21f3c3ec835d0fe617f43f3804d083e1f7c307892b0fd6145412a84ed0a21183e13c85fd0fce107c3d687db0fc2199c30787ef0a2e193c3f2876d844e174c1a1825505ba0dec22b84690d12020437c87971522085c58b8b188c9f0b6c3f584c1044e17f43f385f9077a1db437b8a3d15221f5c3278245156617dc2a5862f0c5a201a2e2c02b0b9e174c2fc827906ba17f43f3804d15a21f7c281851b0fd61f1412a85118fca1b9c1798a488057144401585f904f21fa41ae87f30bfa1f9c2e2851f0686117c56e87e48b8b09e440445118056173c2e982790f9e0d742fe87e70f6e1f7c404878708321f942e285110fd517162fe87e70f0e10643db86330aee2d444e8802f0626257c31585c490130d7401585fd0fce1edc3ef87d90fd21f3c2e987ef044e107612a86e70d121ce437c841c8e232a8447c451185e614544ce44a582e219a220ecae30c9e2a421aec5fb0fd900ae13c87d90fd20d743f9867100561f94130c45f068500ae13c85fd0fce17ec3f687e90f9e183c30885f9050e1f7c01585110fd500ae30882790bfa1f9c1de876d0dee17ec3f6860f04a217e4260841d04c217dc38889d10686119c5a287cd018a00ac3e784a50e6e06cc0cb8b4d0fa20d7c52f862f0fad1c462e9854b17551296260896709be15ec2dd8a97033509862608261094a1f8a1aec2790bfa1f9c2fd87ed0fb21f3c30786110b9e17e432f87ef044e20243f2880b0d1623941ae87eb0a2627bc267804305de0bcc5b787de86bb1f643f782270fd20d743ef8517072a1044388480b8ba61b9c12a480984f21f3c32f87ef0bfa1f9c2fd87ed0c1e18442fc82870fbe145c31f84ed0fd518fe1de84c1083a00b43f185f70c4e18a431f880786be259a19ec3e5067a0fa20a4c2470bed023e09881350292023c0bf480185560a623f1c24916bd105620a835f15e90e9e4dd83a7036a01e23e2c3bd082a0f221a4c3bd082a17dc1a48af486bf0c44186835f002a005c17347c3898617da3e0ca01051d1efe10c82548f4f1b040d4478386120faa123c2471719100e01e804108051de62a580d08edb174c0bc8b0c8eaf1d5c404850710251d5e28a85091115132618389b1045106ee1de84c8812b06ec04a40138376004a099c1bb026502b60dd80ac813706ec04d474f83762f223a4c1bb17891cfe0dd886280b306ec02c402183760082127c1bb049d1c960dd8ace801b06ec0064015837600520cfc1bb033d005e0dd8016846306ec11846e5837627ca35ec1bb12a105be0dd816e8cd706ec4b6466983761d2203cc1bb00f105b60dd816c8c7b054c2004635819e0c3c1f5460d89820c342fb862d0c5e0a3a2dfc305069516c615488248b5321742d2ca3514ad15ce1558924805b0f8c01683e48adf091431585f70982131c1f183e5005a1bcc18a80e506ae1004561826a8a8b0f8c1f2895f157914be31582ab14f902ae055824b075d135e15480d08793173c2e983e309ae0f921b2c8db07962e3c42a88bb11a6223c20b83650792) (ReplayFast.packedGroup 6 0x1b6a242caad0aca17743df43e98bda18b4317828f15460fa2233c21d0c3218e43c987910f3a059448b86ff0dd61b3c4fc811b04aa2944226c0450ec100a620484270836109441c88c510da205c457888f075a03f401443ad875a1ffc0b180bb08c2296442e83f911b60aa4222c825083b08744b243f98176186420285df13310eb61d683c991b60abc155882503aa21721d6c7c710fa227c1d64029884e20e44368817118a1094447841b115e1f1c43e889f081200a446d83ad88be186431c879d0f361bfc3a3821707532e1c1c4c61908be18e43ce86eb0f22245c12a825d0146090405e86770cf21a5c528847d13f10e1e30c845f0c7205ac3ce4029884e20e44368817118a106c4578029047a091c122885d042a1ffc0b180bb14b1085643682b91072189410a802704aa1b8434486ed0df20a34169810502b204ba10ac86d10720ae44d681d50dc21a2441286ed0df201ac4d182d1039a08540f842c982e201920eac9ad126a297a0a8c071132201e2038c609036a0b141354029884e20e44368425111e106c45788c501c6182401483c501620414038885d0c5604442fb87ff09820e9a038c625047e0ae45164029884e20e44368817118a109444787c710fa038c204807100521bcc26381b303222bf40e68209056604041c3882503aa21741648625047e0544098828b0ffe1bb437a8a86870f06cc2638609043a0b4416186f50dee1be42c689170db205e4364870f0a022a5c0f1814704aa0c6428183710a6a268419b8a9f0e9900a6213883910da2314212888f083622bc014882507121ffc0b180bb14b2217431583a70b0a0e1c49b43a7907202ec4668ae913890e262138839005220940358388870f27443394029884e21b4462841b115e08741d4842710da08744628425111e106c457860900522334179894111ae0d3c1c3838900b601b414786290bee191c259854b09a10d3e2f683c316b2191a014c4c1005215dc4e84029884e21b410e88c5084a223c46b83950a2e0e2402d802909c2152c4a1834e80e3109c41c886d102e2314212888f083622bc07180710de6009c1d38825043a0e241d4c7ff02c602ec4b243a7804e23140cc88cd07121ffc4e280bb15d10e260808136849326b442e40718c12102426381b315fa0acc0388825043a0b4416186f70b1a05e428089ad07f2244c42e40718f8e227c0cb88cd00e21ffc0b189c511c60b4a038c2f30a2a267c0f08181023202b442e823f135a1b8437486e70d121bb448b872911ca1be4146813b1346195c4bb84cf042e0b4c22280a10a7e0594038414382861ac2072c249078a039431e80b0870f189c57841b7898e06da1c2c02b070d0dee08880b086f302ec56f436580d204da16dc00d002e0b6a1a7c54b0b0a207c2dc4349818e012c1a1c17102050c1611b866885bb0c444db402b85ba1fc4015827110a90b76015827d04e709cc3ea42db802a1cda127c575049d0afe154864284c3031c06086f2846f08dc0b883a882930fb44578b8f0292106c2fb83e7019a091a129c3ed08be22bc5c7841b084505264578b8f06220522106c0c7150506de0d984fc829b014403c40f3844e2b8a015c02b10aa1f5413f81b7107a03cc0a68803041a174c281851b0a46213c42187c51092266c1d6420d900606dc41e80f3029a1f545688b3d10ae214c16d884f0cc6210c28b8227108a20fc3d985d30eda09541bd88490d12011c5a286f90f2e032c548821713522c5c3fb82bd0aba289c49441b78bf62142079c803036e21340a685030a36147c291884f10a6210c16d8227072a03cc42b87f704c225041d6881d0eb61d5415786ff0eee28f42dc877915ad06de0db884d10061f540a684270bf2185410685f90faa053442687b510a6089c129884f0a2601d4421839504c2104417983ad0eb21d5438987770662183c571426189da2122079c16305b901d62138323089a13ec27e80df01e61314263894d06a20d3c2d3830500ea0e12129c853044e05342fc884d098226ec27c88430b1a145c1ca85b70e72202a0dbc8030ba6068c0db85030a3e214c1138b9f038106de42687d5029a109c2fc8615036e083632f88570686117c233884916c61fda0dbc1a31006174c429822704c2213442981a3057e200c11387d5029a109c2fc86150ce2174c2608a3715ae18ac1a485f7049a092c0db83af040e0834016884904a61fdc155829502262eba1a4c84d077a0f0c4248ae71486094c2c187f70556034215fc80310a6089c0a685d30cc609864278b9f163d05362fe884a805700ac13b804d84ea1fc2015c5d300561fc443688170bf617f446988bb04c210840a688db009a233416d825511ae1b9c4728349057e22ba1a4c7f1084217342e985f9080a0eb43ff888f02ea163c4b942bf8fe20ef447e83c90a2a223a026c02b10da205c130814d11b6013415f411b85a227b40df404d8686174c12a86890f2e26a41b7854b0df21b8448b86ed0bf6234c2fe88bb0fe2038c210804d0a3216b4260887d04a2173426e8967005e091c08d88af0626101422b83a306f21ffc0ba84a908ea0d2416886590a6a2a721a4c2b305722bf442e819b0de603045c1411b8bfa22ec2fd88d30fe217342e985f9077a0f9430680cb10ba1ffc15c8a5702360a3215fc02b10da205c130814d0cda235c11387f10bfa22ec21080e30bf6))) (q (ReplayFast.packedGroup 6 0x32c07b84c50bc6129421e410188f6186410e86bd057a04041f783f50bbe0eec06b82550d4e1a243cb8b3082031cd439786eb0d9e23b412a81c7089a2cc207bc0cb098a0914469841b1176205c287875f0b36166423d87c710fa227c204810101ee10f4412821d0d7a119c15e846308a624a40b2858f808e274a21ec013054e10ee27d86f2875b09e4204889f10fa1f1c46988db0c3200d422f892f11f2223c3c8879b122e1d1c5bd83a881fb03f413c881681fb18cc014840901fa0eb4498843d02c6163c2138433087622ac44987bb10e222145c488ad16e61a7c410857f0ef20afe31582be8b1f058c4988409113e21f43e388af111e106c45d847b0d3e163c3bcc85d148e1e7c52b469f88f60e5a2c7c633104a0aa42c7443d8ffe10cc3fc43ad84f210243ff816308c202ec52c885d0c56109437b874305ae0b4c24e821d056620941d6847b125d0eb612283cb081210f4447860b01c60eb451186b0884b05e45bf40fd81fa109421d869f10ba189415c823f148e1eac37f86f114ae0a340ac810504f224c421e835d019604c234fc93104f20aac0ca843c887722ec21988a6884b03f41e58425087624bc1e484ed125e11ec014843b0f8e21f444f8409048a18ac11b88250d7a0acc5638297039a051c053801b002e1bca0a3c6d913d6051a18fc21d0f56245c18f40a788f61af415d82bd043a0ecc37b872f05ae196c0b2850114a21a7c3538761014e027c4ee890280b7087436c81e300b604da35ec21d05a2101e20386f4846f18ac46987c90cd208dc46b8673044e24dc3bc4425879609e421e44078dee245c0bc89a104a90d3e1038ba281fb00a420484270836109444788af075a03f442e82b90c4a10242138425111e106c45783ad11a60c84071860b0142269432b88d708ea0d3c20340fd884e106c45788d30f921f1c43e889f01c6182c122862b132203f4412821d05920acc1628795058601e437a86f70b3601ec48b817904aa09741208243134202f433b847d0d2d0b2631582450d7903f60718245020218ac213801301fa0b240334779919a242416c477793ee01e23b6c2d105a61d3e11281668e9b0eec5838a508e1f1aa406b470782d204ba36dc08102cd0216312823f14ae0ad409d81670572021416846bd802e1ac20c5c18b0d61005e155862b10020a5c08981dd002e19140bb8672829b00ec0a6400f801e04443d880788ba715dc29384dc8593174c30589910d620b1416446b98bee0f0c132c74f0c8d06362c28a92831709ac0c6829680d30aac31589910022182c13282c500f2062c1cf8131022601a409b418b855618ac0ce818b0bee0f0c09b8a6300d301a400b42c98556002416480788d6309ac14b820703711a4e10e82d682c305845c2464f844a29420adc15b02be1a02321c2a914f918f612a861b04ba14ee12082430dc5029e48b8621155e260c29d82bd014e1e02307c2bd159517ee23d8a6a8bf30dfc4d94233846609521efc2f30ea623841ef45d38c52189c006806d80da04da1efc4cf07be25dc25b84b914890f7e179875311c20f7a2e8cb510aee0c4c01789d0805309b413a8279005117161798b1c8a23058c28845a7830606a2268c717042e23a454f443183fe1c5c329420d8f561e8c375875316a9042e28d8692814305ac3d540658c56091430480950cd227dc060820c805300a42048839118a21b440b88bb08f6019405087ff02c603c4288843111b6223c2d3882505521712050c8bb08f620e443e889f02320f24218832509a22174312823f0572291c3d587a30dfe1bac37888ed06ba04ec14688db11e6254c4d480a108a6118c08544d181961f1c43e889f09ca0aac15384c509a2236c41286f30c32006c2e7c5cd0dee05e447682550c362ea22e6c21d042e0b4416b82bd02ca1a7c34087710ec209543708689122e1e5c5be89a90c36157c2ce43c9907222bc01a83c880cb231401488bb08f620e44368817081201943ff816301e210c444785110b4e163c2e2c85d0b7f0ae42deca4d150d169e23d87c710fa227c1cb458f8a8e1bf43a38af70525151e16b822705250e5e0b1821d05ae259437a86f70dfa02e448b81790e8e095425089a10ec20e5c52845118c32151a078c839115e0ecc1bc406581fa20e44368817118a00a445d80f111b601940ca885d0c4a08fc15c8a470f561bfc3788a57051a056454c4195848a249431586731322191c2458b59077e113a032c83910da231401488bb09da10f4462886d102e22ec23d88af01e2236c31581950f92019441289f70cd1019645788bb08f61f1c43e889f0812087403280d50cb61cd40d0831f8dfe2cb4280406581e2236c31582450f920404032419580ce065441240678f92025433486f302e2019c088812e832b03dc122832b07661f243e3887d113e1824272840902a201ec28081a1122e0fbc18c831f09a21c1c3798a51158e065432c82650be2269a280c21d0dc21bd412a825d05a2028e0518241017a2a2a078c8bb006a24c4457888f064a03c4276c85d07d308fc52380f596221eaa078c619098a134437983e901e203d4276882509f701ac09b44ed843a121446684ed004e04da242c515090913b6260831109c200c42a5805b12890fa612287c902020fa4032c06502a1134630484c7036602b428088250b1a087416182b301ee2bf2262c24501ba) (q (ReplayFast.packedGroup 6 0x4c412825d0d121be43ca82170566049c00b88da804f21b413684e5004e102c44f887d0f8e205c45d88390c16038c046885d01221ffc0b180bb08c204b420e8825026704cc46d88f9132a1e7437b81478dd62eca099c62b055204be122818a825b058c159896305a50246013802904da102c45d80e3011a217441c80910259023641c82b9011904b630588170f8e21f444f84e5048a09ac04988db0c32117c31c8791122e2dec093882500260a9c35881b90bda18bc03b84890801049e30c845f0c721e7437f8693022f05941c4409385560b22048c40b1176038c208888f04da20e43e482b300b62174046c16b0f56189441c8657092a1692039c49505a5016e16382c500f205341a1402784da1394013847b076601cc06a80ef04c6099c1f887350e5e068439886ff0e821e9448d8035148e236c40b88390ffe21741ae862b052e0734046888f046e016c4124073804e11ec13683cb00e603c43ff4073804e09b41e584e50052227c43e87c7102e0f2441c83e910ba0914039803511b6005c3158297158e0734379801b011a223c11b8825028e029a046c3e910ba091401a88db0c560a5c0e6880102262e2418d88d70bf605dc397828f142e051c412407390720f2c40b83c90f921f1c43e889f058e0b1403c807b02e2040c028808d0126223c0978b890636044c14888d70bf61d240d08501104900ee35281a50ced009e45d826d1072038c30584e5004e205c3ff8163017611841fc8a59084a236c42e86f70c56091434982d3104a0acc154818a804f182c01480e501c6139402b807302c2009c01d8043009e045c0998157102e1bcc42e82b903aa08fc41281550346063c096834109be233425a8509024e0242096c60b139a04b41c388da82ab1894305826b02aa10041ff85f107620d040c884df039a23344d184b50d421bba0abc02909ca015c01d804f0266045c03b805101fe182c07280e3058e043c1358157113e21f43e388170de62e8c23a8013002e0a7c11c88250cde185c4e6862d063e29bc1a285ab0b92235a099c5f50fc6272a096c2af0d71049e3758132822f00a427280570076182c07281168077009c01484e500ae182c07280e30796040c0ac816902e21b940208079007625343f181af04d60b1421485f10986100423a848906ae0c5c1a9838d09421d2c37f8a5710b900ee30586e5008201e40ac88170b520914162826b03460804103803b024e209201dc7c710fa227c00d8159043a1a4c37a86f70df223ac0bc88ed0d9209540e085d90bba1d8428484f3119a1664598803a824f01ac15381f080770c2c271835300620dd40968127126619aa013c02909ca015c30580e501c6009c01d804f022e05cc3f182e9030e09ac163815508020ec440b885d0c4a075411f89ad104a1b840cb8781096a23320b9c0e30c16272c1ff85f505d611240c3826a822f013c071860b00521b940a683450fc60ba40d7826b04060844162881710ba075451b882511ae171c2e4857f0cdd009e27280570c160394071826d020605640b481710b4a1b940208079102e217412282c504d6068c0d78201040e0ba401381170e961bfc3678ba111ae1a4c4128669054e18bc3a44117805e0d4c1c6875d0c1600bc0138353071a128423a84010be217b41e18173033a19a442f8117055e04d20b9c4db06ea2de42b5800c82c3139402b832b01c6182c01c831906fe0c744e589cd0dca0ffc38485f500ee04e423a8153089209ac5d1829f102e217431282b90cae1eac37f8a57042e064a099c9ad02662014284885880e700a427280570c16039407180730076013c1a389cb139a1b941ff85f507620bac03b847502a6112413581a317460a7c0b981610dc209220b0c50311d6245c0b084ef0baa12d432b82b910b6149c42c417383020cac18e87050da2205c42e86250572075411f81730cae1eac37f86f1056a073c4d141338d9e1bac4d681c3100901ce01484e500ae182c07280e304da040c0ac816902e21b94020807900e61f8c17481af04d60b142d440738c161b940208079067e05642728073099614b40998031025a049c2d2885d048a0b144f382948267132c03c8027033a08c42d2885d0cd20a9c0e9862f0266067a039c60b0dca0c6446685030a4e235c305807282c3164c30588eb122e13ac27885d5034627fc32982b308ea282c13540738b26205c51b822710ba0b5c12282c50dea09ac4758b0e80af038c305832113961b941ff85f500ee01cc0b48449020609ac5b08056805309d40144121921a29ba086c917034227e44488467117901860b1847b063601843d587a90dfe1ccc3a382d30c1e0fd41f781610e9901860b1847b0636126c1fa847707de28542eb83bb057a0aec55780d70b321a9435486ad0e020a6c086846500c20a84090868f0e95126e0b1847b0e6a068437f874105a6183c5ab816105420aec4948af30b322aba233c31b142900a61368028889b12d41798727099d00a6014827910d900a60148279118905ce25d85990d3a05ca1fcc46d07f10eb656c89ac871f197c3574029805203f613c883881ef0bcc3b14029805203f41d6827901ed040630c847b11f21e4c595879b02ba05943a38929071e126a07bc931081222bc46d888f083622ec23d85110ffe13b4204889f10fa1f1c40b88d30a1e106c45d831b0ebe166408088250f92) (ReplayFast.packedGroup 6 0x9e0658056802f089c4304013918a21b4136801311a6182440b87c710fa227c0148839002e0f2c01387ff02c604cc46d805b10ba189415c8a570dea245c523865711762e3c23a8a0c80bf1bfc375814680b709141e5860900b622ec5c780e312422d2c48984f50add016e23d883902c6024c37b81790c5618cc14487c710fa227c119804b104a0aa432286730b5a0a4a025c6d302f21b6410e86bd04aa0aec528824100be25fa013c3cb1072234c30480290232032c013885d057208fc03088db009622ec07a8a408097038c1de840108ea27e43d188ed00cd009e06581190796234c0148289098a012c46d8027117611ec02d882501960a9c4fb80dc80b7186446987c710fa227c35e82bd0576016c00d86f300d21bd437b86f9122e05e43648653011a16342818a9680d3087434981650d2e1b44034879d1352186c4aa855f017101a600186eb0dbe03c412e405b8c32173a013c0cb098a091430480e3004e209402d879d00cf094c47c404b930e024200bc8171072004c46987c710fa227c01488af002e236c01a845f11f222ec3ce879b0dfe1bac3a38217028e049c3ff882502d621741538069111e10441d440278f92091404a8071054e012c3794017902e20e400988d30f8e227c01480170ffe009c05980c701821bcc0d882b300ca209404d885d0c4a08fc52c88f302d605740b286e10d121eac37686f90caa0a2c10b8a3d0edd01964b18794802f22bc41c81630176107452c882510ba0aa4315806500d2005a032c8af111e29f41d34027902e20e400988d30c1200a4013885d0c4a0ae41f4823f03aa05ac45d88250f56038c07282af0cae055c23a84010786085413286f2804f205c41c87c90026234c01482450c56009c15588bb132211ec0328067104a1af41598801158e0a5c08986f303b20774074807906ca0a3a032c8af1176102c23d82ab0c5609143e4801b00ca1bd40d0865b01aa0d240a84065915e22ec20587c710fa227c0b08065104a1a4c053816502f229440b4c76104a9019615587c900c9058615587c90f2a019441241578bda18a42008153091205a409841558c120914071826b12420ef427a891280d30c8c4e680e3048a23f434d815308920a6202dc6cf0dfe016a025c06b069201e40878706804f0aac122862b132218cc30580e301ca009c3728071008201e40b8810300960ba457e805900d1004e00988c4828f08cc0a1c21702b60b4c32782d6825b0c1c293834a81bb1f243bd8668802f22ec23d80168027004c4364057855e1dec3234013802600a440b88af00ae217431282b901ba03b406587ff150e1bd448b8a470cae22ec5c7847516d2100206ec26d1072217411f82b90c4a22bc43e889f0052037446d8985117611ec52387ab0f4604b437f86f111da295c14689530c6e110c23184970a22050a06ec85d057222bc0308a870dea245c52389851175018645787ff130e1dec1f288bb077e291c3d586ff14be28f41ae88250032191a02bc013115e09b441c881700ae02cc06587ff02c6018446d8a1d1605018641c80b312c6024a02bc013115e09b441c88170f8e21f444f802900ae035407180dd01de22ec03088db025a04cc23d8b7d1072205c43e84e50ffe055437a86f70df210f40d081790d92051c412412d88f61e8c3d4875311da1ccc47c83eb05de055c09688cc82af0c1c211888f07620c6c1fb41558ffe20e430c847b102e1f1c43e889f09ca2df45378599087a20940aa8955017105563c8879d03421bac367814784aa02342ef84e707ed015e00988af04da20e440b87c710fa227c01489851176018446d80570267058c581879d0dfe051a02bc26d1072186423d8289115e1f2440b87c710fa227c3ff80570dea1bdc48b86d902f223b44fc8b7d16f623e415e859908c6114c598871f12521dec36b807b044a0594334882504aa1074120876101e3008c4bf4057915e1ffc262826d08f6205c07887a30ea60fac1778057025b12d428484ce80af22bc40b88cd060e223c2878b8900ae1d7a078c8af0ffe131430c87c9102e09b427289f916fa29bc1598057096a142455688250042285c21e86f302e218d4334862f0019015e2cc87ff107222bc40b87c710fa227c27288cd01721e7437586cf01e2209410e825500ae0974120824309d202fc00f81be81e3008421e86f301fe01ac1888199006102e630782170c3223e431b846308a6159c49481650d2501861448013115e09b440b802901221ffc0b180930dea1bdc48b81790ea6018205ac5271325018645d847b115e20e4030850f0a12223c07888cc80c322ec23d84e5064e22bc41c87c700c22aec44780f1119a12d4525825d04aa133c05a80b904820dac16f40f1860e26e41f386a31362149c12a88d70bb229ba030c7c710fa227c030888f07d60bbc18389711199024e31986930b62151a048c2ab0329023610e8255038e0974120824300662e5a02bc21d0d26015c0e3405b843a1a4c08d805782b217ba013c2ab048a18ac4c8860b00ae1b94049804100b5004e436802701da02cc13680291072004c42e862505720fa452c816b11761cac3d5860b0cae023423a8491132e0f62009c26d1072205c3e3887d113e009c07680b309ca004c3ff816308c21074096882502660f2c3058b691176005e20580f0802709143e3887d113e02cc06380c10de6))))) (q (q (q (ReplayFast.packedGroup 6 0x19545bd853c81e7092c48940df8986213c284867481b30d9c0c740318062004c41e4031802600c440140c187660edc06c40318062032400988490026211441f87b30182215c0998172818303040b940c7844e164c52982d48183058c05d8a59083a2b5c40e862b055224fc429822712c9025e32f892680ef0e34504400b864a002a03ac62b055603041268111158e0a740e9814b02610056126811117320052018c0c9002621243fb80350062004c03a817310ae117c30c8845107e1ecc31c879d0dfe2cbc30c845f0c721e7437f8217071101d623a847b1096180c507847d08f209ec413807708221254249884301e601d415980dd0ca218ac0e78853044e037c4278513012e16dc40e8773012a23ac1d781df018e045a079c2ab055e2b5c0ea881c80eb01d42d28ad680eb1ed4422883f0f660a2431581cf10a6089c05082d5103a1be437d852f0d921ce44278b1f0a26068c2db80750b26214203bc47b109609ec41384750c06283c23e8479108a20fc3d980770566037432882ab0c56073c429822701be213c28981251086025c40e8095075e031c08b816b06320c8c42884b505fe0e6c2ca40df844e037415d8845107e1ecc297881d01be1dfc07988430322214428683930b6e15443d7407780ee2b5c0ea881d055e28dc1c7885280ef212c3018a0f0f6a211441f87b305120aac31581cf10a6089c050881d0a5e025442783af0a26006c0638125108601dc3ad8765114a077c3828117063a27644288b3f00e901de4218853044e1ed442287b30d9e01dc58f81a3034e01d442841258a260f7c17983950e1a1dd419c85b70662011c2cb859305c10286113879500ca1f2c16186f7017a09043b085970b221b64369871903a207ba018c035002600c4050817310ae117c30c8845107e1ecc31c87910f3a245c37f81ff01a32cbc1c440a18822210c205884b04f6209c05082b301ba029c155862b039e214c11380d1109e025c40e8095075e006c0638117047a04943b281df02a6064a092c8530a261ed4422883f0f661bac3678b1f0346096405b83cd07a601d442884b505b20694267854d0ab21a0c3a8871f0c461e0203ac6030a4601d208bc62b05561ed414b880103a6043c3bb40978a26089c422883f0f66037c2ad875b0efe0b642d984cd10a21634259809681a3089c06e82bb057a211441f87b30a5e064440e8851063e037c2c9850d14de1dfc31086230f5e16da050c40b10961044422883f0f661af4050881d15ae0abc2978095014e18ac42783af039e006c42982270a26045c3ad87ab14da195c32c80d10baa188c2cb86f7099e0b5417c8170822f144c11386ff00ee0b5424c8aa681a31d4c0bc8657134217540ca825880ef089c37f86cf05aa06ac4f74031802601dc427819d022e05cc06e82ab0c56073c4298513044e0aec15e8845107e1ecc018845d08a2191c2a58a110efe1dd43be86cf0ea61d1c4f78a6d045900c606e82ab0c56073c4298513044e0acc56382bb057a211441f87b301a21d043a587430e8a1bac36780df11c21d4c39c894713de207453680b3016e02f41e78043012a0f5c1d782ef05f201ac0188125052a0a5c082823d088e1ebc54d85b70c961a720efc16b06320c8c4ec8850824b18ac15581e90c8d034606e82ab0c56073c42982270576211441f87b3093a03440b2881d14a2037c35f81250eb61b1c0e141cf8cbe19120e1c5130ab62e2c109419d833a05cc3da86bd0142207456b82af012a18ac32385890aea290c0898193075e0d6c0608ac7053a04c4104814a81a30254157849d01a205641d780c10373044409840d180d6031c15781ed093901de00980d100ee045e0b9885708be186415d8845107e1ecc08b8792833f0edc481407781ba0acc155862b033e2ebc53e8a630226200414a85f50496113c0ef80770915067e06e82ab0316214c13d88270c560aec15e82b3108a20fc3d986030a5e207410e831f01be1d2c3bf8a81033e11445d78a630c8e044c2a58801052a28442f9824b158a140c286820b09f221420cfc845107e1ecc24e816516662bcc4218a6f032221420c5c65f031504960bc8425024a0952068c0d1033b215c22f89f90f4623b447c40d184f6209c35e881d055e161405080d115ad028631280a10cad05c60b8871e832b0f4c2674193818e08ea0c8c3230c0e1474260866301ea174a0c7c71b0ad105ae2f483fc814f03040534035802605ac00980351099062e292872482ef08940af82d4806b004c41e80350026032421384090fee2124425847b07660de40b9c27b104d05c60ae8192806b00d4009816b886621520b0c10f0261055e1b784411535002e300851b0015037e37f86eb0d26095412e81650145029e12680df014d052e0a582ca82a3234c287888e806b004c01a884c824f044c09840f589fa13dc0c3820e81e3021c0b3403580260324213827b0c2220f4424884b104e00d41f488570ae62b5a005c4c1155613f400581870f1103a62c282be81cb0bec26740dd857220ea064c01310a9029e1e2837a8137090412180be8123187c02d403b897a035c01d84ee802709d413c8012810b26b437086890dda1be404240678c3208744aa8565128a03243ce82bd05761bfc16b807f02cd0186236805f0f3a23e202dc23f0759015e36284f08033032c1f283bf0032009a014c40705a5) (q (ReplayFast.packedGroup 6 0x64613782fc80af2ae402b80b192c21f3a02bc05710ed020e137885280af032405882790fda03240588279010500e601c8033006e015c0e24083844e14342c98ab30aba153c30c81310fa61eb43ed87e102e21bdc37d88ed0e7218e42db84571636021c04189d2819309ec06440b190a2209c42287b3107e01843fb85930a1a089c30c80110faa10e40ba81710dea1bec48b8739016229ba0b8c22700c2004424782d702a6021c04085b7174a1dfa0b5c21705a605043b64075847e0ae403a4153844e085c54882d7057a059a0a5c227029e2e943ce413b84320f5412e4131844e28e2093c22315c10496240847f07661c0448686a5066a027c343870c823f143c40b41178842286a079c227081a0c6c0828481122a03ca082c3b3081a0a0a079c31b0b26142c1dc85b70b6613ac1b38399097624a2058c5b708ea2a3a047c55b149d0056088808f170602c403785ed078e0052008c2cd07960042069c01d00c5034632f81cf0f1e15f4324408b808e071a008c0110116004c51940c984de1f52008c01300221f6205ac55d1355012e2c18646806300f409740118022004c3f240118022022c00987e90fe600c415d87d504ee117c47c879d0dfe1eb43ed87e101a21f3a018c45f11f21e6c3a3879d0dfe1e4448b86190f5a1f6c3f0865500960b4401881f90711026e22b8a8c8023004c3f280130fd2022c00980b50faa0ae456b801105520aac06987d080231f5415c8ad7048a18ac15987ad0fb61f8414c81050022286406487cd16ba058c230811f0d6a1acc34486f7028e026a064c62b0192044c16d40118faa1f4400880d38f9a2d740b1841d013500463e887d505722b5c31581cf0fde026c31587d5048a0acc14c8113158e264408c8105052e07343d687db0fc20944079801b017a034c39b841d002207740ec815905b60d9403c40f38446037c14286f50dee111c36c817903ca07bc12a85511519037e11182bb057a29443b082550dce1b740f181ef00c502d606f8013016a0abc15487cd022e1f5a05ac0df0116004c05a87d701e60e3c3f7411796ba18fa079ca37018502d600980df011618ac49f87ef016a25743f587ad0fb61f3c54882270dea1bdc37c891702f21b2412e8255163e02f405b85d904821cb40fe800713fe1e9a06fc08b00261f4407987cd01be0aac08b40df8026022c3e880df022f1f5c0ea80c281bf004c06f808a81e72d7403280c281bf18ac14487d1039e1fbc46e86f702f21bd448b87ad0fb61f8412a89a10faa11e4050809a8193162432340c392ba1f3a05ac62b14f9026e13b87ce8117004c3f8406b848600d2007c00f026e01ac39b408986d20dbc2694021816e096c01040758c4a269451d87ab0456086c37f86eb0de20b4c12b813b0176059a039c2330d01012e3c8879d122e1bfc03989f8804f02f417d896f004d00d605b819e8063059416a80890945009e05e8258804302dc15b40198556049a009c01304fe0322009c0190026213200cc013107a004c40180190192004c0b9400d80420a9c06585f50bda0efc1e0806905d618d4035800d03ae0a7439f81f1005e0faa00cc0190026009c3d9883f108a215c09987f6804f006401883cb006a004c08c80cb009601d415982b9057a0aec06e883f10ae212c30c847b0116207401386f50dee1be448b817911da1b245be808d0c3618e431b895508c6114c2a5855f109e1c5c42980b50a1e210a045c7b501960f94034c021054e17d42f683bf07820bac14b863503ae0032013c619108a20fc3d9881d004e01a434986e10d1217340b289170f2e29bc35d861b017101d602580310196006401a80130f6620fc4228857109618643de847b0f561e8c35e86ff11da0b443078217152218e431b822508c6114c35d83e507d6159c42783bf0a660d7a025c03101962d140644027908a20fc3d9881d04aa01a404d825c8033004c40180c9002605cc0458031019200d4009884b08f6006415980dd004e1fdc0b180750dee1bec37e87390e8e030c42887870096214a063c3eb01662592025c22702f2058c06e862b0572211441f87b304662944025839b103a127c154845508ca191c38c854b168d030e425847b01ba058c03a86fb0e721bdc0bc862b0572211441f87b3046629440258225103a0aa449f88530a1a164c54440758c561a4c16b881d044e0aa449f8852804f18ac3da8abf166e01d415585f5077e191c0e78baf0a860ddc2c54019909611ec3da82510d7a207400c88510c02030c3fb80cb157e009c03a877b077e162412740c3909611ec0b1802880eb2afc013802100ea0efc17585890aea003200cc0c315ae16f453080190fed030e315847b0f6a0aa449f8853018e2e240b188430fee2afc59b802100ea0c24175408b819209ec0098827002600d4018808b019102ae26380f28117261c3fb8163077a022c06e80ab109e030c428878710a6089c5d68964818712d4284896a815718ac30183bd05ba2d1406180ab0f860eba045c7b3108a261c3fb883f00be1dfc0b182d30dee1bf40bc823301be21443c38853044e00a423a847908fa2b24191884315c6145c1ca85910b2e284438c868106e2011c04540df907e261c3fb87b305a61bdc0bc82330da61bd4376884500be1eac3ad8603077a139401484751592283c1908aef075e060406f80f315ae189411f81d50516) (ReplayFast.packedGroup 6 0x6dc0cd40638fc21f6c3d68011007a0f2c3f5851505e6267c03186e10dd21b9c39488e509a6133c25985dd0bb612d43f686010f0e147c204841f00420f5c01387e702ae284a031c66104ba26b45ae80ef15ad015e008803d0cc20f2c043806300ae03fc21c827910a603a44214125855e1922074c51700eb0044330848f108a1ecc41f88510b2601d456b85730fee02ec074881d00ca0af415d82270022017c05d877f0f5625942d985b702b2057c2b0838d15e6243c25740ff8796004433080570fde1f7c07f87ec80af015c49540ff8a2e089c3f087db0f5a1984247859300ea2b5c092854b0b6603fc3bf41258c561902031c06304f2210c03182791112214c3308279091e21143d9883f109e0bcc01f8a370eb62b5c26987b90a960afc40e4063911219843f787ad0fb61f843ef87eb146e2b5c031875b01ff017c077c5730f99018e17984d30f72152c15f87d0807f089c37f86cf00be054c02389ee807b00f43f98ab5007b02c4043803d007e004421a8251059a018c14080d58c3a0e9421a852b06a203fc55440638c0a2b4a01fc087007a0044333803f083e2cf430e85030a3e14940318011083e186406a8279109e0bcc242820d14ee03bc23a89f9107e0492077c3ff01de12aa0b5c61909fe18e42ee87970eaa133a092c0dd0f66207403087f702ea029c1538095023708bc1d740d58c321fb43f584b505e6133c3ad87550dd61e5c12a825d11f2177c1e88194807f00fc031c7df04f2210a01fc3250c32004433383cb007e212c1d9840d00c6180428f800b0c2a10e40ca40638c320ecc20681250b5a004406a884f00c620fc08d412586fe0e0c1c0887e82371ecc20683f90c320044247810b135223e42348457033a159c29a86550f561ea437f873302d6041442840638a4a10341fc8667091e0acc06e87d510a221143d9883f0fee10e4287831b0c2a17942f18063103a0a9c04a88f7158e06641d74063857a0aec1fc8063033e1bdc3868693066a059a06ac6190eae0bcc590820d0ac6154c53b80d513f21954240883f0c320bcc1068a771642154c2b1840d0766171405b83b50e321344353831b01ae064a06ac2f3081a0ecc15d88510f6620fc18d80f707e604941f7403f8c320044247860504f21eb43ed87e10fce01841d9840d0f9a035428f81b7032a130427b84fd0b1a168c2cf803f04d205b408d86550f561ea437f873305a6085c0b5876d027a0fc208dc2790fc21eb43ed80610f9a181424782b305722b5c122811b0fa20a9c47b876b03320b6c594873682370af415d8061043a018c0cf86f70d8e1a4c36d811a833f0ed40bc88ed140a11a431e41958fc21f6c3d687eb0a2a0bcc2e28b21076a02f405b85630aa62a6c38c84cf0ec22e6a06ac7e10f5a1f6c03087cd0c3216b4008848f0fda143c18d81950996035408589a911f211a422b819d0ace166425d871d0ca9067603287cb0c3614ea06ac5250fda1f843ed87ad0c0a004433382b305722b5c12280d50fa20a9c2bd8a190ed62bb41d182da81ab143c10e80d50e6a0684367808b0a010356159831b0a1e10341d9810507e6194406a826b03462e742784063843a0af415d861905de0bd417884db0a9626a44a2879d00c61bfc03f8692832b0c6c287840d07661f843ed87ad0c321fac22682f301ee11a4590820d020a0fcc2a98b7b0249014e21a861d00a5064e07b83f2807b2ae401e887682171e443ce89170dfe05ac4fc40eb84f2214a02bc0eb021500f601e87e104f2211201ec0b100ae00f409d82270c320b4437a86f70df2245c47686c90caa26a42c685570b5e026c0c8c279109d026e300809a8277089c30c860105a21bd437b86f9122e23b43648655135216342ab85af0fd6026e28d84c114e900f601e87ad04f21eca043c19102e61f5201ec2bd0576089c30c80570c021394008848f007a1f5441f843904f6209c03087f702ea021c28d809b0a2e210c331884b027611a42ae8a1f124602f405b819502cd04ee1d984e50982026c15e82270022123c0c9813b017a02dc0ca845707a205a437b872f0d8e1dd416b8081037e068c27c84fd0b1a0c642da83f30a9e1a1406b41958576186431c84ff0f3a090437f86cf000e0b5c3608081035206fa09dc0110982089c30c825d12ca1b8437386890102245c3458797037e26a40d1854b0b5e13f44b3865306762a5204dc061057a0aec11386190022123c04d84690aba248c07889e2813706740cf4087904e213c2ab81950a2604ec31d403d857a0aec113861900ae1804008848f032209e43ed8061007a11a42ae889712461e743cc81670102021c36787390b6a15e44f1858d0fd6140c26084f9034606fa01ec01104f21f6c03087cd05722b5c12282b30c3218042478193034a144c28b87eb0fbe00f405980bd0d5602bc1f083190fce06ac0bc88ed04aa18e458b809a83570ecc05e82270dee1cbc363877505ae020408d80d507ee280c328847f07a216d427f854f151900f603d822712ca097404086e70d121a2c37c8245044e097408d8689007a1e5c0a789a90fa2152c50b866914d218bc16d41a58fb606940cec0bd0356115c0ce816982f223b458b81690e3106ae30c863911da06720d2c7db033f29740cec011091e064c11386f70d8e0b5c04081c6832b144c5c8419380c218640a986f711da18e458b84571635))) (q (ReplayFast.packedGroup 6 0x1f4a024c26d0091016641c8445102d015e13d88548003015c000802b00ea015c000802b00b2018e13c882680b309ec02bc0010faa00ac3e9804984de1fc200ec0950023098421d400180c6012413a8001014a0124008848f0016217440b87c7113e09b404288388003029402485ad0002015c005801d0c560a2431988170f8e21f444f87ff0a2609b415588cd1072298c02c804b104a0a3c21f80a0814b16b40524101881e04020a4c02b0b99003e04a800e8247182409140f1870203c2048c02b012101f6283844c806700cc03e4143832e0632080c5fd020100d61538034811f0a9c047400f854e003a09fc60b0291048e20b82868237114c59541138a0a293a02dc02b00b503c6172815681b30df407840d386fa036203ec07d01a504461728a9a820b106c0aa40ff843a0b0a079c2a7037103be332878c8043090c01040e98bfe041206fc0c50989036e2ff89de81ab14a426440c18986161a038c24500e102de30481b6803b029402b800100160124315863310fa1f1c40b87ff04da0aac41c8059003a209202cc7c900b219a413089f6803b089c16886f702f2007437c86c900ca1f2c16181c1017a09042c981c8814b000402482750016205c11382d10dee05e41368adb107101b630488d28093002c3f84035958e288c08d401d816e090c12b400180ae002c3f888550002001613a88168007057c16b400180161fc415c885d10aa09b441c82450c56227c3e3887d0f920acc008848f00021ffc4008175055604440878113052e0734001807900f6054c37b817904ba02cc05e89f701be2092001c1d903b60984379806d051d000600587f110aa09b441c80bb12c6002c3e3889f0fe22154136883910fa017c39580bb044e0af415d814702860b5c37486a702be1a3400080db01ae030400180a515e611ac1ee836d0245000600587f10572217442a826d10721f1c44f887d028e1b9c345822705ae057c0a1800100be1dfc39a872b0176091415e82bb05660044247803507661034001864d15e60fdc23585f907ba1394286836b027d000e0058001081a0ecc3e382bd0576227c11387f10572217442a826d10720b5c0af86970da221f40a386e70dba1a2c0a186bf0d221b8402f862b01aa143428988cd0092000c0d481bf003a25fc00240498d7e1a443b080490f02169c0df40d58016227c3e382bd05761a54390822701aa071c02480030352070206ac77f044e002c2728593027e03a41b385b6806b1c8c3f888bb0826038c3058517138e09aa000c00b0fe2215413688390176258c00040058c862092000c00b0f8e227c3f8885504da20e443e805f0efe1cac05d8227057a0aec0a3814305ae1b84353815f01aa03bc06b80c1000a0004121803514fe1e0422c8929135612dc29b82e30a2e16ca06ac5d701a903be15d800b0f8e227c15e82270572217442a826d10720b5c0af829b0e7a21f40a386e70d16017c3d5872b017609141598011091e03bc45d848301c6182c537865304d6234c2c681a3163e2334260887b038103be005889f0f8e0af415d86950e421dfc39a872b044e0ecc50183f114fe0f6c32880e90bf2145c19685b681d31dfc3b28735044e002c44f87c710fa0044247850d01e60e7206aca7f15e5015e02b800b0fe2002c4ac40b1848a186447f87ff02ea0a9c50b876b01a9023e04a87c9052e2b1c0e986f302da13ea007c161001d015e00588db00ae002c166866d11ae002c04788170c32002c008848f15220b0411386f50dee1be41c18597122e23b436489a911fe16bc43e87c7016229e4056c087038d023e0058817044e0af415d82b9056618640058011091e21f43e3889f0fe2217442a80610ffe023c46980b102ce01fc03d80ad129e2092056c1750f9219a405682a7142e18bc06ac28f00de098409b40b1844e186416b86f711da23e444b896508ae02f40b4408f80161fc4008887d113e1f1c03087ff02ea089c30c85930a1a05c437a86fb122e1ce453784ad0b6d021e01986da80eb01d441c40838fe201d6136885480af015c031c00b10a9015e00587f104da20e2028c6610fda1f7c21a87a08017256c005403d881a24ea005c0b1007a0044330800b086a1e841668057138214a42f2832900c60e94029818b0aee174c1a885c30b9601440f582050471018e30287d502e6214c03a850d10a1015e008800b086a015c06a805280af00f40088661001610d43d0832b00c62b5c02b8a3710ed015e56b8661086a1e84195808300ad018e4ea86610ae6018c0748087011e1fd43fe87fb057e089c2a582d8811f02ec12e86e711ca023c41188d115d60afa047c0bb04ba1a2437c86e70e722394345822713de2c7c4b28a85042e00cc0af815b0d221afc024800301ca12d40d44087843a021c3fe808f0ff5021e05d825d0dce1a2434588e50e721be404340e983221faa043c877006f08740e08037150a085c0a186bf0385020e0438a610105021e13d87ec80af20dc530805680c719843158645054a0aa44198837110e206c289808f00af20ac57d88348017004401e83cb00ae021c128800b00c610e413c8787108621442878661109e0bcc25a84cf0eb61bac12e89ad01762b5c2b987f680c70f2c008803d00ae021c128800b00c61f7a005c661031614942bb83a102fa0c9426e84db005e0c4c1ac83a306e627d42e5800b03d6) (q (ReplayFast.packedGroup 6 0x20c06187d3059a06f405080090fe60a04007802b00161f9430280970fde089c00b87e900621fb401981630f9a00b437b802302f2145c3ef8ad5054500b651e8a910fae0acc122862b005900ce30280970fde089c16b80230a2e1f7c18380c680471bec39c86f90d92008c2c6809a806300ac00587e5044e14342c98a610fae091431580230efe1bfc54882d70566058c3e6802d8556298c025806e80472b8c08085b2801f1fac00787870fde28dc3eb862b048a144c11380170fd200ac00587e50fc21f6c3d680230fbe148c01687cd0556191c1c58a9706c603141f583e5061207d2016c16300be0b5c4b2875b0dee02cc0bc83eb04aa0bbc5a940238fde28dc3eb862b0a26089c3f4839500461f3415586470a9616e43bf87750dd628a2011c7e90fde0e5428982270fc21f6c3d6816300be0b5c3bf80a50b72008c3e8400f8fda1fac284802b00161f94016865f001d00b63f587ef044e03ec51b81130fa21f5c011c54b09ad005e302802b00161f9433086150a06005c068851b0fde1fb453087d7048a18ac32084d50b0615c448582da802f00ac00587e50cc2054c24787e10fb61eb43f5800f0fda01443c389d70fde00fc51b875b0efe1f5c3158573055215143e687d10be2049c00ac0370d96051a007c7eb02a61f843ed87ad096a25ac2f686410a96292c094875b0fae1bfc37586df0ae60aa412e87cd0fa208cc10e821f03ce294408e82ce801302840de87d30056002c3f287e10fb61eb416686330502181400487e902661f3401880170fbe1e84291867102461f9c00784c1131e28042dd856b05b62a5c27b83bf018a0cf2007c7e908f613943d687db0fc204cc3e682cd0fd60fa43eb824500461f440198095002a00a4062809902b20b1400740238c3206f410e8955174e2ef43ce80230dfe052200bc7ad0fb61f8400487e902661f3431982cd0656005c4958671098224ac28d86050056002c3f280a900820c941de8b4515ea00b40628ab703662a5c2fb8b4d0b760d7c4e1862f032e1f5c0ea87d08153130405b84f7018a167c1f283eb077e0d7a00bc32b0f5a1f6c3f080090fd204cc3e686190c6600ac00587e50fd6005c28a84850fce1f441de860508061fac4b58b4515ea00b425980c5156e0c542fb809506ae18c2018c0090c0a18cc015800b0fca0b3408d80310fbe26fc33881bb01aa0c9c2e0812c806300ac00587e50c0a002408d84cb0fda1fa41958321006202bc05c83bd120a2484073844b04c602a42fb40b98a1e0cac319802b0fc21f6c3d687e708f6103c3af810d0b321bd43c880b8815f1fa4302800b0fca1f843ed87ad05721f5c12280af0fce0ef4482892101ce112c48580a9898602a2057c40f015d046e3f687ad0fb61f843f481330f9a18643f5850916e212d403a87ef0fa200cc4b583b1077a02443f387d70f7a025410680c5160100ce16682b305721f5c122801501310026302802b00161f9400480d1023600cc3ef813781aa0bb458940338fde00ac09d82b90fae091415d82bd0566130428d800b0fca18143f087db0f5a0cac05a87cd00661f4450b82a70fba1dac20a83248067145c11386190abe08840a58945072200ca05ac517057a089c02f80530f3a289c4d480b5026b057c2c7411b8056002c3f28605001203443f782270fda14342c98031156604063ef854b01a90346333892680631fb42878619037a1f843ed87ad0262164c53082b303e61f5c3e880530f9a025401880c507c9014e1138ab30a9e157402f877f0f3a16dc513839916350026015800b0fca18640de87e10fb61eb43f580c90fde014c33387df0f0a145424287ed0fa212d44b583b10bda0f0404887d7019e1f3415380950d6e1cdc062800902da003a018c2a70bda00c403440cf8a2a1864015805f0eb61e742f084cd172a289c58585631519032630c851314aa155c2ee81cb135102863e981bd0056002c3f282cd0856106421787e90fce1f7c14086110c2602843f980c90b7e291c3e687ab0dfe28f452f87ef0fa20abc06840c988f610243f087db0f5a1f5c31585730f9a191415483970fa10286015800b0fca10ac3f484190fce11ec20487e10f5a055c015800b0fca10ac20c87e7085e1f7c00b84cb0fd21eb43ed87e102661f3430c815d064a102415982b90fae028405787ed098213dc2c68aaf0f561e8c37f88ed0c6e02e42a5855512ce1f441868098815f0aec287831b0ebe046c2cc8463020102862178419064a10ac3f485ad01421fb426083fb015d005e3f487ad0fb61f8409987cd0c3211ec01582cd0fd6005c24283e90fde1f443eb8245002a032404cc245054e285c037c76b05b5005604a80c5054e16040378015026a04dc39b810f061e02640bf40c5818a033c39b411b86361d7c08d859916360cdc4e78b2e82bb18143ea415793f21eac3d486ff0dd61ccc597860f042e1a04353825d013e0fc42ef825481930acc4fc80290f561e8c0b2815d0dfe23b45dd40178c32005a041c0c90105055649e866516b21dec32041278df61ce437c86c90a26089c052812703821f7c2c681a302f5054e32286490bda1e3c1bb83e281fb09fc40140a58ab61bdc37c86fb0ea61b2439c84d3038e0cbc2dc40a1883210bc3f38b890fbd01b6302806c80eb142457c40578d861dc2008c0f30021012602487d500ae209a024c04901fa) (ReplayFast.packedGroup 6 0x11d4340807b00f200ee070898a805b00243f88959005900e618d83b30c3200ac17a802703421e0450180e90482090c240867d0e1d00b60048083107200ac16687f10026108445d8619115e1f1c43e8817023e00b42ee84bb04aa13fc37086e708d2068448b868b01d22dec4868225011500b60418009107222bc015840907f20b343f88013091e227c3e38817010a217443e811f0ffe05d421088bb0c3200b41da8021021626a431c836f001f06740074021863600ac01086e10e16097412a8335014500b618d83b30c3200ac17882f5004e06844758781140603a4121847f090200ea013c6e10f22097c12e40218636068447580e90ca213aa005c0090016205c00ac9590fe1002e004800b11a622bc00088d7010620e401582cd0fe2004c00a88db0cca006434486f90042223c21b83a50a42009c2e1857f104a25cc0ac8692804f19943e485a302de12c2010c00910aa0024466808310721fc401582cd002622bc00088d70a2a005446d82f3005a12e425b85dd00321b9c47284d30a96267c34486f90d161ba439487130dc2245c0d086ed0cca002c3e4889f0f8e21f40248021007a2094025885d05720a340138319007212dc2ed82f30a2a134c05d8109020e0f74069808906660114088404b8cca0afa01ec5150002087458a81c1008e00f41678159096212ac1d58475090e01e432e81f70b3a015c0d4403d85760152013c665139a1902010c4b9096e176c2ee82f309a600ac44f87c70fe221f445d840d007a00841eb8027017619e433e808901e21ffc38c86a90cb605d421f809f095604e424640498fe2235c28a88db05e600b425c84b70bb6177400c86e711ca134c34486f90dd21ca437081a100561f1c43e8409084200841ed83d7004e22ec33c867d011203c43b386a90cb615a404f821d028a04f416740158106002441c88cd115e00ac16687f10026123c44f87c710fa01843ff808500ce0052007c00f104900e609287fe805b133c47380188017002442a8009119a0134004885500121fc4041883900560b3400988af102e002c28484b509ca000446b802d11b6199400c86e10dce1a24376868b11ca1be40728a4b099e152c17782f905e6223c01c897500121fc4071860b00121ffc2a5800111ae020c41c802b059a1fc400988db0cca227c43e80ef0092078415f885d0572189411f828d0516042429c818e80931ffc44f87c7059a2094158821d048a071c0e081a3034e09ac15982cf02be07ec0ad40398106002441c802b059a1fc400988af0002235c1d2866511760c9c1d9834d0086071c10e8825006a0afc42e40358c4a016a00cc665135a097442e80b301761ffc0ba81ad00322d62016c083001220e401588af059a1fc4009848f113e1f1c43e861900c22ab43ff8085002b20940ba885d001f025415382610021002e28484b5113e1f1c43e8409086e108444788bb06360bcc1d980f7099e01f407487510eb211fc24088eb0e26036c2758331066a069c2cc82348013002413f80150016020c004802d04f2200c16680630056004c0078049059a018c0158013001e00d4330892b10a100d642982cd00c6003c01a813710ad00d642b803507da0c9442886010a3613043ee84f701ea15044e14035805621143c5884b077a2d1441f87b301961fdc076805f08021eac23a89f9016a210a016c0830012002c00a806300560b34009800f006a198413c802d100600e4429402d8cc200b201cc593044e1434530885d0c5619042a585830ae216cc521877f127a1bac56a403580122ad4004896101060024005801500c600ac1668013001e09e401a88530742212c01582cd002600d442980d11726179c33388450c3208a41f283e301f20bbc25584b108ea0e3441f87b30fee210c02f850f06361c543ce87ab066626a447c8a2713f2194c023853506de2c6a01ac02b108a186416680130b26089c2868131007207cc559883f0566037440e854b0066035442180530fee05d401a40338bda18b4317835f07c500b606885e31139005600a819100110056004827f010600240058063005a00cc13c8803059a003c00a802b059a004c42980498cce1e144284015859a00ac0098a3710ba144c1138845107e1ecc42888570cc218ac2b989d70c8a1fdc42182a900be20743ad877f014a005201bc22705a200fc37b86f90f5605e4364825504ba27bc0e08241048626843968045008e07f405f848100e500ce01680830012002c0318279006600dc401404180b60ec44b54037859a00ac009800f10a6199c28484b5006e21744b586250762016a01bc8570c5619044b5857d0ada0efc521403381060b340048063005a09e40158013100603ec1138a370226215c40e885d0a96198415f402d805a09fc004402d80120644041800900c600ac1668013001e00b401986670f0a09e44284033806609e407e403380c60324075403181921864015805f0f3a1eac4d48a270caa158c58584d0805b020c0048063005a09e440184b50c3201d42848009001600ac16680130cce09e4041800f103a25ac1d8809110ba00c42f3897d108500c61de83b10f6a1ecc41f8845019e00343fb402d96e203aa011c6190056017c3ad879d0f56292c585870313f22dec2b18689121a1be40bb40178be217b4034811480170024024802b001609e4424400f884e10e41c280128013)))) (q (q (ReplayFast.packedGroup 6 0x20c40b88db10721fc401582cd00260004216848f113e1f1c43e80c9044e145c46680050f3a26a458b814f0aba209401980070ffe032c0474007944e04d4494400585760af437f86cf00be02b416b40018012001446d800b115e000446b8083107200ac16687f1002619942bb87c9000e149c1d285cb0b8608140b78972800f002442a80070012223c04188390fe200ac1668013115e000446b800511b60064370891703421bb4332800b0aee132c247889f10fa00842ee85d5002219042f686270c5218ac007828f10ba22ec1b0828d05161034221853f030a1c6433f86a70d321cec074831b08e61204501810701ad00462ea888f0dc2245c33288af005600b445d8011001d00b62ed86e90e521b840d0889f0f8e103403583d705de0bc417a8b5111a603a423f84bc8043001c004808310721fc401582cd002622bc00088d7000a236c00c86e1122e199400585770c8217b430b862b001e217445d83b3006900462f6889c801f1084071860b0cca15dc4e58401064211d428c85d10cba0e8c55240078012020c41c87f100560b3400988af0002235c00288db0cca002c15c885d0c562272002c0090fe2215400280070012020c41c87c7113e00ac16687f10026123c4578855001e186400584cb0002235c3e4887d00c2021408587ff10ba26a431c845708d206744128567060a14cc2f5862f0f81001e004808310721f1c44f802b059a1fc4009848f115e215400088d70016003c01c887d05660ae442e8275102e008403080070bba1ffc22b846904aa004434488250f2e00f2010c2b910ba0aec15e82b30012020c41c87c7113e00ac16687f10026123c45788550002235c005800f0072091c21b87c910fa205c03087ff02ea2884010860b01c6029c243826b0de602540d7814d00f2040c03d80b302ce0162010c083001220e401582cd0fe2004c457800111ae003c43e889f0f8e01843ff8175001600e40038a2108ea11a422b82b910ba0acc42a85270c32132c45d80210766234c03684c1007600b430d8825007b0254058403b87661e443ce8a130dd60f4412e40398a4e013c1858ac08043002445788bb0766020c41c802b059a1fc4009887d113e1f1c03087ff02ea123c042885d10aa000446b800f074a002c29384370c32132c3e484e5064e0d441a5804f0606001c22b8469144211d4010802d0a66186c14788250c5e0c12016c9a905761864000802b0e321c7c58d85670dae089431e86e10dce1e0436e82410ec201744bf402180561e443ce89170f021bac3298241048609742cc86e2800f0aec0418009107200ac16687f1002622bc43e889f0f8e01843ff8175091e021442e88f909fe1e7412082430dfe1bac36f825d016602f400387610daa294411282d700fe25fc412809501e61bca007c0090c32020c41c800b099622bc000802b059a1fc4009848f113e1f1c43e8855001e1774202825509fe1a2422b84690f2e26a429b8567000a00462ee82550d121e5c4d4853706aa1b5437c86e70dba1a2c04287cb042e087434982bd1636021c03f81bf030625fa007c00f00120052007c00910aa002400788d3115e020c43e889f0f8e20e440b806100560b343f88013091e021442e87ff005a18643e4801101c6029c038802105660b1c0858079135218e41a4836f08ae1bcc0ce8027812a2092010c0e300e2029c0ba87c915fa1bcc1a48079090e00ea008c00f00da0024457800111ae002c46985190982020c41c802b059a1fc4009887d113e1f1c40b80610ffe05d4247808510ba223c45d8325016e13dc130858d0b46004400488af081a0ecc00088d7001614642608083107200ac16687f1002621f444f87c7102e01843ff8175091e021442e87c9004d003e0418009107200ac16687f1002622bc43e889f0f8e205c03087ff02ea123c042885d005a223c272811f0642215400788bb0c16038c08b80a7139a11d401086bd104a0076153801c80430024457808310fa227c3e38839102e018401582cd0fe2004c247808510ba09143ff81750c320acc15e82bb025e09ac15381a3069e209414f821d0256070408186c70d9a010c0bc88ed0e26274c12e863901b20f541e88338801f020c0048839113e21f401582cd0fe2004c45787c700c21ffc0ba848f010a21741d9840d00720ed40108711021611a4007402d8012223c041883900560b343f8801308420c944ac802d0012020c41c802b059a1fc400984211176186400584cb115e000444f87c710fa205c01e85dd04aa13fc37086e70d12115c23489170d161be43cb8217135214dc1aa8567086212fc10e8693121a060c04081be807b002442a8083001220e4457802b08120fe416687f10026123c44f87c7102e021442e800111ae002c01688d30a3213043ff817500da02dc27b82610b1a168c01e801181fe20941538010807b00b40368083001220e4457802b08120fe416687f10026123c44f87c7102e021442e800111ae002c469851909821ffc0ba842111760ecc3e4887d004f0acc15e82bb004e0ed43888469007a1b843c880b10c7a209201ec2bb057a0acc00487f1010620e4457802b07f21ffc130800111ae002c28c84c1059a004c0ba83b30c32123c3e4889f0f8e21f43c08a1308ea00ec03c807b14a2059c3b0801b017a1bcc0798058804f0ecc30c802b05ea009c3c08a130ec2) (q (ReplayFast.packedGroup 5 0x2dc37980cd12f20fac27e8025036a09a40b781028017223c469832100161d943ad89db1496235c2a586650c81001e15c885d05760af40418009102e000c41c802b059a1fc4009848f113e1f1c43e86ff00be00143a780928007002442a8015000e020c004883911b6000401582cd0fe2004c247889f0f8e205c00187ff010a032c42e89e901be0c1c18488cd0de6019c01340038106002440b800711b6186441c87f100560b340098001085a227c3e3887d0232017c3ce87ab135218e4513854b06de000c4668019060e237c15982b912020fac2f885f50bce17b442e80cd09c21bcc00dc18703120454135400380562c2c38186890df2085c0018b1b125227e40a082d280070894001401580120132007c0cd07d5001e0048015000d00362c9850b09d5001e00488db0c32020c41c87f100560b340098001085a0f2c24787c9113e1f1c43e8817000e003c46680190ffe021408580cb10ba26a431c83eb07ca0dbc18683bf171e0ef4147800d0a662094238847f0d79006630c802b00be1e743d589a90c72289c32a836f0a6a1c6411986890df22a443ca8566801f001c0418009102e223c46d86191072000401582cd0fe2004c247889f0f8e1214412800f0ffe02140ba80cb10ba03cc00e400f8012223c28a8001113e1f1c3f88083107221f401884e500460c8442a800b964e22ea003c009111e1fc4041883900560b340098001085a1f2415982b910ba2154122800b11ae003c48080330022001c3ff8175019625e41f583e5061a0c4417383bf051e15ac0ee829f0a92043c2d0848d00f20eac2544011848a0ef45938af50c16183419040078106002441c88db102e1f1c44f887d00be1e744d4854b002211bc22d87f10002003c01582cd002610b448084cb111e002c46b885505760af43e488bb064a006c4698151003212ec003401b898214644e884db016e00bc17340198106002441c88db102e1f1c44f887d00be1e744d48765002211bc22d800f0996223c00582bb057a00ac4698151063613ac2cc80078ace087400340118002003c15c885d0012215412282b30106205c41c88db0fe200ac1668013085a0f2c3e4889f0f8e21f447c84ff0f3a090412186eb0d9e017c12e87ff016602fc06f89790ef60fac00d813f011e0b9c1928825011a140c05b8150801f0ae442e800910aa09141598083102e223c46d861910721fc401582cd0026000421683cb113e1f1c43e88cd090a209400780110ffe032c3bd808e8023145415d82bd00be116c237879d16161da4003400f8a2a23e40b584ff0f3a0bdc12082430dd6017c05f825c80170ae442e800910aa091415d82bd0566) (ReplayFast.packedGroup 4 0x1c42e8a3711ae0554077801901960ac4313862901820a3a003c00700121fc40008083107200ac1668013000610b4480800b001e1bcc0c0888f102e227c3e3887d0c56004400c88bb11ae089c28b8a910dea1bdc37c891702f21b2412a81c1038e090c4d0872d03fa011402384810cf5001e0048817010620e401582cd0fe2004c001800100160ae442e862b0032235c113842d1202003c37982b300220c9400a815111760aec44780070eca1dfc3d5800c8033199444e4015836206cc05b893d07d613641cf835e801f0c44007400d8a2e1f1c43e88d3013a0c6c2db800d07220e642ea84bb0241002e004888f0106205c000883900560b343f88013000618cc216889f10fa233428a800b002a2174312823f146e26b402088d70dc21b9c25b815501de006437688e501960ac42f686270c520a343ff81e107c60a3c08482ef06c2063c26940158006002c00488cd111e0004041883900560b343f88013085a18ac00c88d70012205c28a80831072000401582cd0fe2004c21683cb091e227c3e3887d006e00fc5488b8f0eb61bdc0bc86748017020c0048839119a223c40b800100560b343f88013085a123c44f87c710fa0acc15c885d0c56006446b8531007e18ac0058105064a005200cc6650a8a19041df8b58802b182421689010f92))) (q (q (ReplayFast.packedGroup 3 0x6043e3887d15221bdc37c86ff02f21b24005825d04aa2c7c0e384e504861cb40fe81a9003e29ea002c2b910ba001c0008083001220e401582cd0fe2004c001842d000a235c332815501de0ab405982a902b20162002c003057221741598083001220e44668007102e000401582cd0fe2004c216848f113e1f1c43e82270a26001440b88cd0a26240400686f3048e1f243ad800b0c1202ac0d88afd077e0fac177830109a60a3c2ad81dd002e2092006c0cd0f05002e3bf87650eb6205c46685130b5a234c04e852d096a27642db8077099d001e00487f10002020c41c802b059a004c001842d1202002c00786f3102e) (ReplayFast.packedGroup 2 0x1c00682470de6001418388df09862cdc0a183eb0bce17b41df882501661a8c032864709c20acc00d82b0800b001404180091072001c000802b059a1fc40098003085a002c46b83a50cca0ab4253815908ea00a2005c005000e002440b88cd0a26089c04188390fe2000401582cd002610b4480800d0de6)) (q (ReplayFast.packedGroup 1 0x400282730fb1001613c827d1079000e42a800110da09c43f840018012215400487f104ea00243f88001010620e401582cd0026000c2168901102e) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1314291 : (runProg 6 (evenMask 217) (s1314291,get4 s1314291 0) p1314291).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h18 h27 h30 h58 h60 h63 h64 h92 h110 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1314291 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3981,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1161 71),Z2219,(R u121 Z3027 121)⟩,⟨⟨(R u7 Z339 7),Z4099,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u92 Z1441 92),(R u63 Z2401 63),Z3325⟩,⟨(R u92 Z591 92),Z1749,Z2646,Z3620⟩,⟨Z811,(R u37 (R u7 Z1973 7) 37),Z2795,Z3833⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4008,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1195,Z2256,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u1 Z392 1),(R Z4127 u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1528,(R Z2460 u64 64),Z3397⟩,⟨(R Z676 u30 30),Z1791,Z2679,Z3689⟩,⟨Z916,Z2048,Z2836,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4037 u27 27),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1244 57),(R u37 Z2278 37),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z467,Z4148,Z467,Z467⟩,Z1581,(R u121 Z2516 121),Z3505⟩,⟨(R u7 Z714 7),Z1848,(R u101 Z2729 101),Z3758⟩,⟨(R (R Z992 u18 18) u28 28),(R u121 Z2100 121),Z2899,Z3929⟩⟩,⟨⟨⟨Z262,Z4067,Z262,Z262⟩,(R u92 Z1369 92),Z2342,Z3302⟩,⟨Z525,(R u37 (R u1 Z1672 1) 37),(R Z2592 u122 122),Z3563⟩,⟨Z773,Z1905,Z2769,Z3789⟩,⟨Z1076,Z2152,(R (R u57 Z2929 57) u58 58),(R Z3949 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3987,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1169 71),Z2223,(R u121 Z3040 121)⟩,⟨⟨(R u7 Z344 7),Z4108,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1447,(R Z2432 u127 127),Z3333⟩,⟨Z609,Z1753,Z2651,Z3651⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z1999 71) 101),Z2799,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4019,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1201,Z2260,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z415 65),Z4134,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1535,(R Z2483 u110 110),Z3427⟩,⟨Z683,Z1817,Z2687,Z3713⟩,⟨(R Z943 u27 27),Z2056,(R Z2857 u127 127),Z3885⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4041 u27 27),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u121 Z1277 121),(R u101 Z2313 101),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z478,Z4153,Z478,Z478⟩,(R Z1603 u127 127),(R u121 Z2532 121),Z3510⟩,⟨(R u71 Z736 71),Z1856,Z2748,Z3763⟩,⟨(R u92 Z1001 92),Z2112,Z2910,(R Z3934 u60 60)⟩⟩,⟨⟨⟨Z288,Z4074,Z288,Z288⟩,(R u92 Z1375 92),Z2346,Z3309⟩,⟨Z541,(R u101 (R u65 Z1698 65) 101),Z2601,Z3569⟩,⟨Z785,(R u37 Z1910 37),Z2777,Z3816⟩,⟨Z1109,(R (R Z2168 u110 110) u122 122),(R u121 Z2938 121),(R Z3953 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3993,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1175 71),Z2234,(R u92 Z3097 92)⟩,⟨⟨(R u71 Z365 71),Z4112,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1487,Z2439,Z3353⟩,⟨Z631,Z1758,Z2659,Z3656⟩,⟨Z859,Z2023,(R u63 Z2808 63),Z3873⟩⟩,⟨⟨⟨Z87,Z4027,Z87,Z87⟩,Z1212,Z2264,(R Z3155 u127 127)⟩,⟨⟨Z436,Z4138,Z436,Z436⟩,Z1547,(R Z2487 u110 110),Z3449⟩,⟨(R Z701 u110 110),Z1839,Z2699,Z3719⟩,⟨Z956,Z2064,(R Z2880 u64 64),Z3898⟩⟩,⟨⟨⟨Z185,(R Z4045 u27 27),Z185,Z185⟩,Z1288,Z2330,(R u63 Z3231 63)⟩,⟨⟨Z485,Z4158,Z485,Z485⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z2566 u18 18) u58 58),Z3519⟩,⟨(R u71 Z745 71),Z1869,Z2757,Z3775⟩,⟨(R Z1049 u5 5),Z2130,(R u57 Z2921 57),(R Z3941 u12 12)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4085,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u92 Z1426 92),Z2351,(R Z3314 u127 127)⟩,⟨Z579,Z1723,Z2619,Z3596⟩,⟨Z795,(R u37 Z1915 37),Z2784,Z3825⟩,⟨Z1123,Z2193,(R u121 Z2942 121),(R (R Z3957 u12 12) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3997,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1189,Z2252,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u71 Z369 71),Z4122,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1496,Z2453,Z3385⟩,⟨Z652,Z1765,Z2674,Z3665⟩,⟨Z909,Z2030,(R u63 Z2817 63),Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4031 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1229,Z2268,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z457,Z4143,Z457,Z457⟩,(R u63 Z1557 63),(R u57 Z2497 57),Z3458⟩,⟨Z705,Z1844,(R u37 Z2710 37),Z3733⟩,⟨Z966,(R u57 Z2076 57),(R Z2885 u64 64),Z3920⟩⟩,⟨⟨⟨Z191,Z4059,Z191,Z191⟩,(R (R (R Z1312 u18 18) u28 28) u58 58),Z2336,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨(R Z515 u12 12),Z4163,(R Z515 u12 12),(R Z515 u12 12)⟩,(R u92 Z1638 92),Z2583,Z3528⟩,⟨Z758,(R u101 Z1892 101),Z2765,Z3782⟩,⟨Z1060,(R Z2140 u58 58),(R u57 Z2925 57),(R Z3945 u12 12)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4095,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u92 Z1430 92),(R u63 Z2385 63),Z3321⟩,⟨(R u92 Z584 92),Z1729,Z2642,Z3616⟩,⟨Z799,(R u101 Z1938 101),Z2791,Z3829⟩,⟨(R u7 Z1139 7),Z2198,Z2999,Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3982 u27 27),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1163 71),Z2220,(R u121 Z3028 121)⟩,⟨⟨(R u7 Z341 7),Z4100,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u92 Z1444 92),Z2404,Z3327⟩,⟨Z594,Z1750,Z2647,Z3632⟩,⟨(R u1 Z827 1),(R u37 (R u7 Z1974 7) 37),Z2796,Z3835⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4013,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1197,Z2257,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u1 Z395 1),Z4128,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1529,(R Z2461 u64 64),Z3412⟩,⟨(R Z677 u30 30),Z1799,Z2681,Z3708⟩,⟨Z917,Z2051,Z2839,Z3882⟩⟩,⟨⟨⟨Z141,(R Z4038 u27 27),Z141,Z141⟩,(R u57 Z1245 57),(R u37 Z2285 37),(R Z3206 u122 122)⟩,⟨⟨Z470,Z4149,Z470,Z470⟩,Z1582,(R u121 Z2523 121),Z3506⟩,⟨(R u7 Z716 7),Z1850,(R u101 Z2736 101),Z3759⟩,⟨(R (R Z994 u18 18) u28 28),(R u121 Z2102 121),Z2906,Z3931⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4071,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u92 Z1370 92),Z2343,Z3303⟩,⟨Z529,(R u37 (R u1 Z1677 1) 37),(R Z2593 u122 122),Z3564⟩,⟨Z774,(R u37 Z1906 37),Z2770,Z3791⟩,⟨(R (R Z1097 u18 18) u30 30),(R (R Z2164 u110 110) u122 122),(R u121 Z2935 121),(R Z3950 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3990,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1171 71),Z2224,(R u121 Z3041 121)⟩,⟨⟨Z360,Z4109,Z360,Z360⟩,(R Z1469 u30 30),(R Z2433 u127 127),Z3335⟩,⟨(R Z621 u5 5),Z1754,Z2653,Z3652⟩,⟨(R u65 Z847 65),(R u101 (R u71 Z2000 71) 101),Z2802,Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4022,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1202,Z2261,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z421 65),Z4135,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1536,(R Z2484 u110 110),Z3430⟩,⟨Z684,Z1818,Z2690,Z3715⟩,⟨Z944,Z2057,(R Z2858 u127 127),Z3886⟩⟩,⟨⟨⟨Z178,(R Z4042 u27 27),Z178,Z178⟩,(R u121 Z1279 121),(R u101 Z2316 101),(R u63 Z3226 63)⟩,⟨⟨Z479,Z4154,Z479,Z479⟩,(R Z1604 u127 127),Z2541,Z3512⟩,⟨(R u71 Z739 71),Z1865,Z2753,Z3764⟩,⟨Z1019,Z2117,Z2911,Z3936⟩⟩,⟨⟨⟨Z290,Z4075,Z290,Z290⟩,Z1393,Z2347,(R Z3311 u127 127)⟩,⟨Z545,(R u101 (R u65 Z1703 65) 101),Z2615,Z3570⟩,⟨Z787,(R u37 Z1911 37),Z2780,Z3820⟩,⟨Z1113,(R (R Z2169 u110 110) u122 122),(R u121 Z2939 121),(R Z3954 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3994,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1177,(R (R Z2248 u12 12) u60 60),(R u92 Z3098 92)⟩,⟨⟨(R u71 Z366 71),Z4114,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1489,Z2440,Z3372⟩,⟨Z635,Z1760,Z2660,Z3658⟩,⟨Z891,Z2025,(R u63 Z2811 63),Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4028,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1220,Z2265,Z3158⟩,⟨⟨Z440,Z4140,Z440,Z440⟩,Z1553,Z2488,Z3452⟩,⟨(R Z702 u110 110),Z1841,Z2700,Z3722⟩,⟨Z958,(R u57 Z2067 57),(R Z2881 u64 64),(R Z3905 u27 27)⟩⟩,⟨⟨⟨Z188,(R Z4046 u27 27),Z188,Z188⟩,(R (R (R Z1309 u18 18) u28 28) u30 30),Z2332,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z490,(R Z4159 u60 60),Z490,Z490⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z2567 u18 18) u58 58),Z3521⟩,⟨(R u71 Z746 71),Z1870,Z2758,Z3776⟩,⟨Z1051,Z2132,(R u57 Z2922 57),(R Z3942 u12 12)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4089,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u92 Z1427 92),Z2353,(R Z3315 u127 127)⟩,⟨(R u92 Z580 92),Z1726,Z2620,Z3613⟩,⟨Z796,(R u101 Z1932 101),Z2786,Z3826⟩,⟨Z1126,Z2194,(R u121 Z2943 121),(R Z3958 u12 12)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3999,Z35,Z35⟩,Z1191,Z2253,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z370 71),Z4124,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1497,(R Z2456 u64 64),Z3386⟩,⟨Z656,Z1773,Z2675,Z3666⟩,⟨Z911,Z2031,(R u63 Z2824 63),Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4034 u27 27),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1233,Z2269,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z459,(R Z4144 u60 60),Z459,Z459⟩,(R u63 Z1562 63),(R u57 Z2499 57),Z3469⟩,⟨(R u7 Z707 7),Z1845,(R u37 Z2712 37),Z3746⟩,⟨Z968,(R u57 Z2080 57),Z2887,Z3921⟩⟩,⟨⟨⟨Z247,Z4061,Z247,Z247⟩,(R (R (R Z1313 u18 18) u30 30) u58 58),Z2339,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z4165 u60 60),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,Z1642,(R Z2588 u122 122),Z3530⟩,⟨Z761,(R u101 Z1898 101),Z2766,Z3783⟩,⟨Z1064,(R Z2141 u58 58),(R u57 Z2926 57),(R Z3946 u12 12)⟩⟩,⟨⟨⟨Z334,Z4096,Z334,Z334⟩,(R u92 Z1436 92),(R u63 Z2388 63),Z3322⟩,⟨(R u92 Z586 92),Z1732,Z2643,Z3617⟩,⟨Z800,(R Z1957 u110 110),Z2792,Z3830⟩,⟨(R u7 Z1146 7),Z2207,(R u63 (R u57 Z3010 57) 63),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3983,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1165 71),Z2221,(R u121 Z3029 121)⟩,⟨⟨(R u7 Z342 7),Z4105,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u92 Z1445 92),Z2409,Z3328⟩,⟨Z599,Z1751,Z2648,Z3644⟩,⟨(R u1 Z830 1),(R u101 (R u71 Z1988 71) 101),Z2797,Z3837⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4014 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1199,Z2258,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u1 Z398 1),Z4129,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1533,Z2469,Z3424⟩,⟨Z679,Z1813,Z2684,Z3710⟩,⟨Z921,Z2054,(R Z2853 u127 127),Z3883⟩⟩,⟨⟨⟨Z157,(R Z4039 u27 27),Z157,Z157⟩,(R u121 Z1274 121),(R u37 Z2291 37),(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z473,(R Z4150 u60 60),Z473,Z473⟩,Z1590,(R u121 Z2525 121),Z3508⟩,⟨(R u7 Z722 7),Z1851,(R u101 Z2738 101),Z3761⟩,⟨(R Z995 u28 28),(R u121 Z2106 121),Z2907,Z3932⟩⟩,⟨⟨⟨Z284,Z4072,Z284,Z284⟩,(R u92 Z1372 92),Z2344,Z3304⟩,⟨Z535,(R u37 (R u1 Z1678 1) 37),Z2594,Z3566⟩,⟨Z778,(R u37 Z1907 37),Z2771,Z3792⟩,⟨(R (R Z1098 u18 18) u30 30),(R (R Z2166 u110 110) u122 122),(R u121 Z2936 121),(R Z3951 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3991,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1172 71),Z2225,(R u92 Z3088 92)⟩,⟨⟨(R u71 Z361 71),Z4110,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1470 u30 30),(R Z2434 u127 127),Z3337⟩,⟨(R Z625 u5 5),Z1755,Z2654,Z3653⟩,⟨(R u65 Z849 65),Z2011,Z2806,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4025,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1209,Z2262,(R u121 Z3149 121)⟩,⟨⟨(R u65 Z424 65),Z4136,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1543,(R Z2485 u110 110),Z3443⟩,⟨Z692,Z1819,Z2695,Z3716⟩,⟨Z947,Z2058,Z2859,(R Z3895 u12 12)⟩⟩,⟨⟨⟨Z180,(R Z4043 u27 27),Z180,Z180⟩,(R u121 Z1280 121),(R u101 Z2317 101),(R u63 Z3227 63)⟩,⟨⟨Z481,(R Z4155 u60 60),Z481,Z481⟩,Z1606,(R (R Z2563 u18 18) u58 58),Z3514⟩,⟨(R u71 Z740 71),Z1866,Z2754,Z3769⟩,⟨Z1023,Z2121,(R u57 Z2919 57),(R Z3939 u12 12)⟩⟩,⟨⟨⟨Z291,(R Z4076 u60 60),Z291,Z291⟩,(R u92 Z1423 92),Z2348,(R Z3312 u127 127)⟩,⟨(R u92 Z575 92),(R u101 (R u65 Z1704 65) 101),Z2616,Z3589⟩,⟨Z788,(R u37 Z1912 37),Z2781,Z3823⟩,⟨Z1115,Z2170,(R u121 Z2940 121),(R Z3955 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3995,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1182,Z2250,(R Z3099 u122 122)⟩,⟨⟨(R u71 Z367 71),Z4118,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1494,Z2442,Z3382⟩,⟨(R Z647 u69 69),Z1761,Z2663,Z3660⟩,⟨Z895,Z2028,Z2813,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4029,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1222,Z2266,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z446,Z4141,Z446,Z446⟩,Z1555,(R u57 Z2490 57),Z3454⟩,⟨(R Z703 u110 110),Z1842,(R u37 Z2703 37),Z3724⟩,⟨Z961,(R u57 Z2070 57),(R Z2883 u64 64),(R Z3906 u27 27)⟩⟩,⟨⟨⟨Z189,(R (R Z4047 u27 27) u60 60),Z189,Z189⟩,(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),Z2333,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨Z493,Z4160,Z493,Z493⟩,(R (R Z1631 u28 28) u64 64),Z2568,Z3524⟩,⟨(R u71 Z751 71),(R u37 (R Z1888 u5 5) 37),Z2762,Z3778⟩,⟨Z1054,Z2135,(R u57 Z2923 57),(R (R Z3943 u12 12) u27 27)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4091,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u92 Z1428 92),Z2382,Z3317⟩,⟨Z581,Z1727,Z2636,Z3614⟩,⟨Z797,(R u101 Z1934 101),Z2788,Z3827⟩,⟨Z1127,Z2195,(R u121 Z2944 121),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4000 u27 27),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1193,Z2254,(R u57 Z3111 57)⟩,⟨⟨Z386,Z4125,Z386,Z386⟩,Z1498,(R Z2458 u64 64),Z3388⟩,⟨Z663,Z1787,Z2676,Z3668⟩,⟨Z912,Z2033,Z2829,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4035 u27 27),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1235,Z2270,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z460,Z4145,Z460,Z460⟩,(R u63 Z1563 63),(R u57 Z2503 57),Z3500⟩,⟨(R u7 Z710 7),Z1846,(R u37 Z2716 37),Z3754⟩,⟨Z970,(R u121 Z2093 121),Z2893,Z3925⟩⟩,⟨⟨⟨Z259,(R Z4062 u60 60),Z259,Z259⟩,(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58),Z2340,(R u63 Z3237 63)⟩,⟨Z522,Z1656,(R Z2589 u122 122),Z3531⟩,⟨Z768,(R u101 Z1899 101),Z2767,Z3784⟩,⟨Z1067,(R Z2142 u58 58),(R u57 Z2927 57),(R Z3947 u12 12)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4097 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u92 Z1439 92),(R u63 Z2392 63),Z3323⟩,⟨(R u92 Z588 92),Z1734,Z2644,Z3618⟩,⟨Z802,(R u37 (R u7 Z1962 7) 37),Z2793,Z3831⟩,⟨(R u7 Z1148 7),Z2217,(R u63 (R u57 Z3011 57) 63),Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3984,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1167 71),Z2222,(R u121 Z3039 121)⟩,⟨⟨(R u7 Z343 7),Z4107,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u92 Z1446 92),Z2415,Z3331⟩,⟨Z605,Z1752,Z2650,Z3645⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z1997 71) 101),Z2798,Z3841⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4017 u27 27),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1200,Z2259,(R u121 Z3136 121)⟩,⟨⟨(R u1 Z401 1),Z4132,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1534,(R Z2482 u110 110),Z3425⟩,⟨Z680,Z1814,Z2685,Z3712⟩,⟨Z924,Z2055,(R Z2856 u127 127),Z3884⟩⟩,⟨⟨⟨Z160,(R Z4040 u27 27),Z160,Z160⟩,(R u121 Z1276 121),Z2299,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z477,Z4151,Z477,Z477⟩,Z1591,(R u121 Z2529 121),Z3509⟩,⟨(R u71 Z733 71),Z1854,(R u101 Z2742 101),Z3762⟩,⟨(R (R Z996 u18 18) u28 28),(R u121 Z2109 121),Z2908,(R Z3933 u60 60)⟩⟩,⟨⟨⟨Z287,Z4073,Z287,Z287⟩,(R u92 Z1373 92),Z2345,Z3307⟩,⟨Z538,(R u101 (R u65 Z1692 65) 101),Z2600,Z3568⟩,⟨(R Z780 u12 12),(R u37 Z1908 37),Z2776,Z3813⟩,⟨(R (R Z1102 u18 18) u30 30),(R Z2167 u122 122),(R u121 Z2937 121),(R Z3952 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3992,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1174 71),Z2228,(R u92 Z3096 92)⟩,⟨⟨(R u71 Z362 71),(R Z4111 u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1473,Z2435,Z3339⟩,⟨Z628,Z1756,Z2657,Z3654⟩,⟨(R u65 Z853 65),Z2022,Z2807,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4026,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1210,Z2263,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z431 65),(R Z4137 u60 60),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1546,Z2486,Z3446⟩,⟨Z699,Z1831,Z2696,Z3718⟩,⟨Z954,Z2061,Z2860,(R Z3896 u12 12)⟩⟩,⟨⟨⟨Z182,(R Z4044 u27 27),Z182,Z182⟩,Z1282,(R Z2325 u110 110),(R u63 Z3229 63)⟩,⟨⟨Z484,Z4156,Z484,Z484⟩,(R (R Z1627 u28 28) u30 30),(R (R Z2565 u18 18) u58 58),Z3515⟩,⟨(R u71 Z742 71),Z1868,Z2755,Z3773⟩,⟨(R Z1046 u5 5),Z2126,(R u57 Z2920 57),(R Z3940 u12 12)⟩⟩,⟨⟨⟨Z293,Z4077,Z293,Z293⟩,(R u92 Z1424 92),Z2349,(R Z3313 u127 127)⟩,⟨(R u92 Z578 92),Z1712,Z2618,Z3593⟩,⟨Z791,(R u37 Z1913 37),Z2783,Z3824⟩,⟨Z1121,Z2191,(R u121 Z2941 121),(R Z3956 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3996 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1187,Z2251,Z3105⟩,⟨⟨(R u71 Z368 71),Z4120,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1495,Z2448,Z3384⟩,⟨(R Z651 u69 69),Z1763,Z2666,Z3663⟩,⟨Z897,Z2029,(R u63 Z2815 63),Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4030,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1224,Z2267,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z450,Z4142,Z450,Z450⟩,Z1556,(R u57 Z2493 57),Z3456⟩,⟨(R Z704 u110 110),Z1843,(R u37 Z2706 37),Z3727⟩,⟨Z964,(R u57 Z2074 57),(R Z2884 u64 64),Z3914⟩⟩,⟨⟨⟨Z190,(R Z4048 u27 27),Z190,Z190⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2335,(R (R u63 Z3234 63) u64 64)⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z4162 u60 60),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2580,Z3525⟩,⟨Z754,(R u101 Z1891 101),Z2764,Z3780⟩,⟨Z1058,(R Z2138 u58 58),(R u57 Z2924 57),(R Z3944 u12 12)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4093,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u92 Z1429 92),Z2383,Z3319⟩,⟨(R u92 Z582 92),Z1728,Z2641,Z3615⟩,⟨Z798,(R u101 Z1937 101),Z2790,Z3828⟩,⟨Z1129,Z2196,(R (R u121 Z2945 121) u122 122),(R Z3963 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4002,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1194,Z2255,(R u57 Z3112 57)⟩,⟨⟨(R u1 Z389 1),(R Z4126 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1499,(R Z2459 u64 64),Z3390⟩,⟨(R Z675 u30 30),Z1788,Z2678,Z3670⟩,⟨Z914,Z2034,Z2833,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4036 u27 27),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1242 57),Z2276,Z3186⟩,⟨⟨(R Z462 u12 12),Z4147,(R Z462 u12 12),(R Z462 u12 12)⟩,Z1580,Z2511,Z3501⟩,⟨(R u7 Z713 7),Z1847,(R u37 Z2719 37),Z3756⟩,⟨(R (R Z991 u18 18) u28 28),(R u121 Z2096 121),Z2894,Z3927⟩⟩,⟨⟨⟨Z261,Z4063,Z261,Z261⟩,(R Z1339 u122 122),Z2341,Z3301⟩,⟨Z523,(R u37 (R u1 Z1666 1) 37),(R Z2591 u122 122),Z3534⟩,⟨Z772,(R u101 (R Z1904 u69 69) 101),Z2768,Z3787⟩,⟨(R Z1072 u69 69),(R Z2143 u58 58),(R u57 Z2928 57),(R Z3948 u12 12)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z4098 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u92 Z1440 92),(R u63 Z2394 63),Z3324⟩,⟨(R u92 Z589 92),Z1735,Z2645,Z3619⟩,⟨Z809,(R u37 (R u7 Z1971 7) 37),Z2794,Z3832⟩,⟨(R u7 Z1149 7),Z2218,(R u57 Z3013 57),(R Z3977 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1314291 ok1314291)
