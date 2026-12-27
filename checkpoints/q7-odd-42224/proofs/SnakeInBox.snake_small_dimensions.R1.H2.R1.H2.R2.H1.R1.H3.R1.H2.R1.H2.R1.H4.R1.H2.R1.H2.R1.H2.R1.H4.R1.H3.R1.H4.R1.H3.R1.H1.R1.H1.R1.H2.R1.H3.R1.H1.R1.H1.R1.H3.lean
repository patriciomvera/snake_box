import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2271731 : Store4 := (node (node (node (node (node (lf 1204357) (lf 16175177963) (lf 1204357) (lf 1204357)) (node (lf 15100813469) (lf 3350935) (lf 15100813469) (lf 15100813469)) (lf 12349530278) (lf 122060287959238)) (node (node (lf 1433759) (lf 1080995317913796782) (lf 1433759) (lf 1433759)) (node (lf 127005875298467) (lf 105563585773596) (lf 127005875298467) (lf 127005875298467)) (lf 1423172670715281436) (lf 15101305037)) (node (node (lf 12416376981) (lf 549504032302579762) (lf 12416376981) (lf 12416376981)) (node (lf 129754184630412) (lf 102266795671606) (lf 129754184630412) (lf 129754184630412)) (lf 13691846853) (lf 9445746397715736690848)) (node (node (lf 981871590655615122) (lf 572024230268092478) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16174686353) (lf 117660629778496) (lf 16174686353) (lf 16174686353)) (lf 62128917192777) (lf 860263))) (node (node (node (lf 9731907717) (lf 16175177933) (lf 9731907717) (lf 9731907717)) (node (lf 123708011454609) (lf 1490998) (lf 123708011454609) (lf 123708011454609)) (lf 12282282134) (lf 15101272279)) (node (node (lf 7674638256168252833928) (lf 9445818464107209818288) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1384489) (lf 126454307012636) (lf 1384489) (lf 1384489)) (lf 1581121) (lf 69825498701911)) (node (node (lf 14564139157) (lf 974903) (lf 14564139157) (lf 14564139157)) (node (lf 11745452199) (lf 123157516910646) (lf 11745452199) (lf 11745452199)) (lf 6979919940) (lf 59380608024644)) (node (node (lf 990879889489084564) (lf 17181958366) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 450611) (lf 139650862661696) (lf 450611) (lf 450611)) (lf 132505178546321) (lf 7584161833))) (node (node (node (lf 13490266249) (lf 132507192090855) (lf 13490266249) (lf 13490266249)) (node (lf 1351717) (lf 1753174) (lf 1351717) (lf 1351717)) (lf 12953526441) (lf 14832853147)) (node (node (lf 10537312403) (lf 974931) (lf 10537312403) (lf 10537312403)) (node (lf 6789194545579406164104) (lf 102265856147496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738289045536) (lf 140202833862815)) (node (node (lf 972865490509791368) (lf 8523833403) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12953460911) (lf 105565599039546) (lf 12953460911) (lf 12953460911)) (lf 8560262138234951729288) (lf 1892455)) (node (node (lf 14966579355) (lf 17249067201) (lf 14966579355) (lf 14966579355)) (node (lf 409636) (lf 126458199326806) (lf 409636) (lf 409636)) (lf 6174687300) (lf 132506789404873))) (node (node (node (lf 10537246853) (lf 132507192058031) (lf 10537246853) (lf 10537246853)) (node (lf 100616656707747) (lf 2080894) (lf 100616656707747) (lf 100616656707747)) (lf 12550750362) (lf 6510321755)) (node (node (lf 12282224791) (lf 1007667) (lf 12282224791) (lf 12282224791)) (node (lf 12550758563) (lf 123156577386536) (lf 12550758563) (lf 12550758563)) (lf 140750441808032) (lf 53332690051153)) (node (node (lf 972878685320413320) (lf 2089087) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 11879653521) (lf 126456320278586) (lf 11879653521) (lf 11879653521)) (lf 14027432133) (lf 131407143297191)) (node (node (lf 15100813471) (lf 17248952513) (lf 15100813471) (lf 15100813471)) (node (lf 64875347238962) (lf 139653010145376) (lf 64875347238962) (lf 64875347238962)) (lf 1761367) (lf 16040960235)))) (node (node (node (node (lf 10872832132) (lf 1941739) (lf 10872832132) (lf 10872832132)) (node (lf 12953329809) (lf 3342667) (lf 12953329809) (lf 12953329809)) (lf 12349530262) (lf 122060287959190)) (node (node (lf 11678236816) (lf 1974385) (lf 11678236816) (lf 11678236816)) (node (lf 127005875364007) (lf 109961632350236) (lf 127005875364007) (lf 127005875364007)) (lf 69823350956091) (lf 15101304989)) (node (node (lf 14563860629) (lf 1040503) (lf 14563860629) (lf 14563860629)) (node (lf 129753781928076) (lf 105565330604086) (lf 129753781928076) (lf 129753781928076)) (lf 127008023060679) (lf 9445746396616225063072)) (node (node (lf 981886983952621714) (lf 572022031244836926) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106114751733905) (lf 123158187999296) (lf 106114751733905) (lf 106114751733905)) (lf 132505178579145) (lf 7047274569))) (node (node (node (lf 13490004101) (lf 1941709) (lf 13490004101) (lf 13490004101)) (node (lf 11476967587) (lf 1523770) (lf 11476967587) (lf 11476967587)) (lf 106115288719529) (lf 14564384969)) (node (node (lf 10403094675) (lf 9445818463007429755056) (lf 10403094675) (lf 10403094675)) (node (lf 57177826205732) (lf 131951865233436) (lf 57177826205732) (lf 57177826205732)) (lf 35738356260913) (lf 123710025195735)) (node (node (lf 14564139169) (lf 8523800679) (lf 14564139169) (lf 14564139169)) (node (lf 1450033) (lf 126456051843126) (lf 1450033) (lf 1450033)) (lf 6979977289) (lf 59380608024612)) (node (node (lf 990878240020267148) (lf 17114710238) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 483379) (lf 123158724870216) (lf 483379) (lf 483379)) (lf 1080978823225868432) (lf 860233))) (node (node (node (lf 86321394720901) (lf 140203907735787) (lf 86321394720901) (lf 86321394720901)) (node (lf 335909) (lf 1835104) (lf 335909) (lf 335909)) (lf 105565532897448) (lf 14967070875)) (node (node (lf 10537312389) (lf 974899) (lf 10537312389) (lf 10537312389)) (node (lf 8560118005452542083208) (lf 105564391079976) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115221553312) (lf 140202699612375)) (node (node (lf 972878685320429716) (lf 2105565) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106114751783081) (lf 109963645616186) (lf 106114751783081) (lf 106114751783081)) (lf 8560262142083443769480) (lf 531485236149411938)) (node (node (lf 1318945) (lf 141304358904033) (lf 1318945) (lf 1318945)) (node (lf 491556) (lf 131955757547606) (lf 491556) (lf 491556)) (lf 753746) (lf 132506789404841))) (node (node (node (lf 112710479093893) (lf 140203907735727) (lf 112710479093893) (lf 112710479093893)) (node (lf 100617059377319) (lf 92369446043676) (lf 100617059377319) (lf 100617059377319)) (lf 4362575931) (lf 6510321693)) (node (node (lf 14429905047) (lf 811091) (lf 14429905047) (lf 14429905047)) (node (lf 15771984035) (lf 126455112319016) (lf 15771984035) (lf 15771984035)) (lf 1153027619828400288) (lf 123710025212121)) (node (node (lf 102815008792731) (lf 572024230805094494) (lf 102815008792731) (lf 102815008792731)) (node (lf 16174686377) (lf 131953878499386) (lf 16174686377) (lf 16174686377)) (lf 14832771277) (lf 130857454854342)) (node (node (lf 123708011454623) (lf 17248821441) (lf 123708011454623) (lf 123708011454623)) (node (lf 7919296562) (lf 139653412798566) (lf 7919296562) (lf 7919296562)) (lf 64877494984786) (lf 130857723322538)))) (node (node (node (node (lf 11074117765) (lf 16175177933) (lf 11074117765) (lf 11074117765)) (node (lf 15100813457) (lf 1277980) (lf 15100813457) (lf 15100813457)) (lf 101167352037526) (lf 118761685827734)) (node (node (lf 9731940489) (lf 9445818464107210014928) (lf 9731940489) (lf 9731940489)) (node (lf 819750800968704162) (lf 117658213859356) (lf 819750800968704162) (lf 819750800968704162)) (lf 69823350956087) (lf 14832738461)) (node (node (lf 12416458903) (lf 974951) (lf 12416458903) (lf 12416458903)) (node (lf 129754184581260) (lf 109963377180726) (lf 129754184581260) (lf 129754184581260)) (lf 15436677319) (lf 843875)) (node (node (lf 1286173) (lf 140754603065566) (lf 1286173) (lf 1286173)) (node (lf 132504104607913) (lf 126456722931776) (lf 132504104607913) (lf 132504104607913)) (lf 132506252353741) (lf 7047274537))) (node (node (node (lf 11342585993) (lf 1957999) (lf 11342585993) (lf 11342585993)) (node (lf 11476983971) (lf 1572928) (lf 11476983971) (lf 11476983971)) (lf 12953526455) (lf 15101272265)) (node (node (lf 10403111059) (lf 1007735) (lf 10403111059) (lf 10403111059)) (node (lf 6979657764) (lf 139648446742556) (lf 6979657764) (lf 6979657764)) (lf 35738289143856) (lf 140202833862875)) (node (node (lf 14564139145) (lf 8523800663) (lf 14564139145) (lf 14564139145)) (node (lf 62126769446953) (lf 131953610063926) (lf 62126769446953) (lf 62126769446953)) (lf 8560262142083443769540) (lf 57181181870116)) (node (node (lf 990879889489035404) (lf 17249067249) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4026941476) (lf 139651399532616) (lf 4026941476) (lf 4026941476)) (lf 712787) (lf 860201))) (node (node (node (lf 9731940485) (lf 132507192090799) (lf 9731940485) (lf 9731940485)) (node (lf 11342749859) (lf 1884262) (lf 11342749859) (lf 11342749859)) (lf 1532074) (lf 122060556427418)) (node (node (lf 12282159251) (lf 1007715) (lf 12282159251) (lf 12282159251)) (node (lf 8560118009301034123400) (lf 109962437656616) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140750441873584) (lf 1008928926708973726)) (node (node (lf 972878684649324680) (lf 1941725) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 132504104607919) (lf 117660227125306) (lf 132504104607919) (lf 132504104607919)) (lf 181426532859980) (lf 531485236149411938)) (node (node (lf 10805829789) (lf 141304358772929) (lf 10805829789) (lf 10805829789)) (node (lf 1499191) (lf 139652339056726) (lf 1499191) (lf 1499191)) (lf 671812) (lf 128108608430249))) (node (node (node (lf 13758603405) (lf 140203773485287) (lf 13758603405) (lf 13758603405)) (node (lf 127005338443943) (lf 100066027552796) (lf 127005338443943) (lf 127005338443943)) (lf 4094124061) (lf 15101305051)) (node (node (lf 118209782145171) (lf 811059) (lf 118209782145171) (lf 118209782145171)) (node (lf 15772115115) (lf 131952670539816) (lf 15772115115) (lf 15772115115)) (lf 598085) (lf 123709890896033)) (node (node (lf 102814874558611) (lf 572024230805094462) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953460881) (lf 139650460008506) (lf 12953460881) (lf 12953460881)) (lf 14832738501) (lf 130857454854310)) (node (node (lf 10805813393) (lf 1157564758318907584) (lf 10805813393) (lf 10805813393)) (node (lf 7919353911) (lf 139654083887216) (lf 7919353911) (lf 7919353911)) (lf 64877494984786) (lf 1941613)))) (node (node (node (node (lf 7231862348606289805445) (lf 1974509) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15101075617) (lf 1376296) (lf 15101075617) (lf 15101075617)) (lf 101167352037526) (lf 122060220711062)) (node (node (lf 10805715081) (lf 9445818464107210014896) (lf 10805715081) (lf 10805715081)) (node (lf 1035923583082487970) (lf 123155772080156) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 69823216705591) (lf 1826911)) (node (node (lf 14563942551) (lf 974935) (lf 14563942551) (lf 14563942551)) (node (lf 11879702695) (lf 117659958689846) (lf 11879702695) (lf 11879702695)) (lf 57179973951556) (lf 876643)) (node (node (lf 720662262378037388) (lf 17181958382) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 132504104607889) (lf 131954281152576) (lf 132504104607889) (lf 132504104607889)) (lf 132506252353737) (lf 925801))) (node (node (node (lf 13490069641) (lf 69826572574823) (lf 13490069641) (lf 13490069641)) (node (lf 93469629776035) (lf 1638472) (lf 93469629776035) (lf 93469629776035)) (lf 12416639145) (lf 123159866687688)) (node (node (lf 84672462880915) (lf 974947) (lf 84672462880915) (lf 84672462880915)) (node (lf 57177826205732) (lf 100066832859176) (lf 57177826205732) (lf 57177826205732)) (lf 35738289143840) (lf 140202833862871)) (node (node (lf 828750302433935496) (lf 8523800631) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11879702697) (lf 139650191573046) (lf 11879702697) (lf 11879702697)) (lf 8560226109437932765320) (lf 59380607778852)) (node (node (lf 10805829783) (lf 17249067233) (lf 10805829783) (lf 10805829783)) (node (lf 491570) (lf 123159664394326) (lf 491570) (lf 491570)) (lf 745555) (lf 7047028777))) (node (node (node (lf 10537279629) (lf 140203907735783) (lf 10537279629) (lf 10537279629)) (node (lf 11342749829) (lf 1966192) (lf 11342749829) (lf 11342749829)) (lf 1532058) (lf 1810525)) (node (node (lf 14429642899) (lf 1007699) (lf 14429642899) (lf 14429642899)) (node (lf 12550791339) (lf 117659019165736) (lf 12550791339) (lf 12550791339)) (lf 140750441873568) (lf 1144037465621479582)) (node (node (lf 972878685320429704) (lf 17181802716) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12953460905) (lf 123157785346106) (lf 12953460905) (lf 12953460905)) (lf 15705260236) (lf 64878166204514)) (node (node (lf 12953329823) (lf 17248952545) (lf 12953329823) (lf 12953329823)) (node (lf 4161200178) (lf 131956428636256) (lf 4161200178) (lf 4161200178)) (lf 753732) (lf 132506789159081))) (node (node (node (lf 1302673) (lf 140203773452463) (lf 1302673) (lf 1302673)) (node (lf 127005875314855) (lf 102265050841116) (lf 127005875314855) (lf 127005875314855)) (lf 4362575901) (lf 14832853149)) (node (node (lf 963870386419851410) (lf 679987) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 96768433094796) (lf 139649252048936) (lf 96768433094796) (lf 96768433094796)) (lf 630853) (lf 9445746397716005191840)) (node (node (lf 120409073885339) (lf 572024230804963390) (lf 120409073885339) (lf 120409073885339)) (node (lf 16174817457) (lf 109964048269376) (lf 16174817457) (lf 16174817457)) (lf 14832738445) (lf 7584161895)) (node (node (lf 12953329821) (lf 3326269) (lf 12953329821) (lf 12953329821)) (lf 101167352037526) (lf 7919558738) (lf 7584194667)))))
set_option maxRecDepth 524288 in
private def p2271731 : Prog := (q (ReplayFast.packedGroup 6 0xb7213ac18b0461099618082d4815703340554247856e05f60d4817c847b06a41b94233822e017c1ab823302ae088c150423b841609f2119c38d05e508c60bf8290842f0dfc180829e82d705ac10b422f86fe0ab210ec093062d085e1bf82a303920a6a0c4c2bf03920bb20b5c013020b00f40a08334807b09fc08d81c905a5004e0c7803b007a004c024803100660414001401380760dec01d824f0006041c009806d02d3067c0b0c1a502b70d5c0ab40c1840e03020a0c1ed01da08f407582d301260c8a00dc1a5003601b209dc0310066000a003c07d000d041e051831e800f0024009806d000e06940a040a381460422078c36500d100f60258102805f00f40178261047502e612280b906a20924165833b048a02e407882ba8173092411780f1020e05840b482af035e062405c8217043a044413a808706c607040ad813b02d508761248161058605a4083818904660874077416182c2027c199826482c3041c078822f048e0adc01d8358828f01740174107820e0924117816901e20abc05c8231058902e60c58143002207d41a780b902a605640ab81b30301041e132803b01e208bc0838315057a0ae40f38209056a058409e8146843f087c0ab430581220c92132c24701e20df415b421f834a0c4210ec22f04de092408f8345035e099410e821f065a0a741b28305037d0cb60d7832c868b09bc12382a503460d7411c836106e90a06019807d00a108be1238243068a0bd401d838b0486091c17a81ed012608bc09e8280871b00a4194438b820e0afa140c28105d9020e04180770045038603e80228053038403e802886b306bc1ac422f845e07321c4c03300120162007c00f07090e1e0078022870b01f402c4107821e041a150c20b034a09f208ec11d023e046c14f411d85a204741504351848a091c178434b83920b7a19ac301056109fe08d82b0844b08140b1822480c7019c036819100c5060e1308182846308c41a840f1812603c213ec27d04ad03c611980f0824309fc090406b803201aa186c10f06690a0e08f82828473068c12b41cf835208e407840fd861a0d2a07bc13d039d02b604980ac814303f411980f6808302841bd80410201098e15c80cd05ed05d60f5813d02e902fe05b80be8413062c131401d84120072197c0eb065d039e0f880e68707080c1ba430786e20c1a1c0c27906d9046603680690032017400140bd817a04621aec20304ad0cfe0cb833e8497069412b423b807a061a0f7c09b0201077e12581de820b028408241c983de0d720bac17504760722083c09f0209034e08880e301a6008c01c8106847f03c411e823f039605cc0fe830c86bf0d2c0cb835e8337066c049834a86ff047c0cd8282816b043c05a406f80b201bc02a437d813e043c080425f827a097a199c10f06650c561368314861708f4076427384ee0c2a10bc21704e5039e10880e683bb08440ee4365833e0d9200ec0db00390d960d2815684e706bc139826486bb04f41ae41df83be0d921bdc0a1021104ee071813a849f017408b40f9849e03a409280f886bb024c1ae809303990cbe08e80ee84bb0434080810301460cba10ac2150451049e093825c81f703ec144437981260c921bbc09301e50d7e1af825686eb082c0ab4373848e05f21afc1fd01260d7a1b8c27104f60be2183c30705d10dbe1b782fd04ee0be21b7c26f04da0bda0ffc0cd0261071e13d827905ed036607580d8833307fc0e381ca82df05bc0cc8172849b0944091824c83f307e41104323827a0732126c24d06450db6103825681b3024c07840b9843a076a04cc1ed0571025606c80cf0045023e05c80950132023a1b5c10d0266034401c810286d3035c088813286cf017c08b433781d203e2140c18b066d09fe140827e8633043c18c433784860cda061c20301850d9610781d286c709d40d781be869f050c1a74361835a09a21afc1cb06bb08f4078435b81720452014c00f00510d660c4818286af02f408a43558426099a1a2c243068905a61238249058d00a60b48028802f005c03343198206040401c8318829b05740ad814c861f038c187417f82da05fa188c01706210cae194832b062301f4036410b82160c421a4c0d702690a0e1a480ee82ab0a0c0aa41e9812607a4057435381d203ea1a8c13d02e90d3e0088150869b024c189434b81e20d2611f817281a30374068802283a707140e9434782da05ca1a2c249059d0d0e0cd833e8683073411d8174867f04f40bb433d8076040a19dc03b021e040a19cc0e504550cde122824905f6098c16743358132040200ec01d0189030e05e80c2860b01e4182433380760412198c201044906ae0d58180865f00e401140e78286076a06ac0e701aa008a196c03b0305098e01d818484c301c40c981b682fb05b40be425f81de08fc0ba422d84c608b41304239846608e412f432b802e0ca6190831e864f03ac0784325823603ca191c1a904bd0c8605b81148437086c133431f8606008a18ec1a301020c6e0b3818d03850c6604d80228617036c1854317823e03ca18ac21704cd06160a18184862703a40784311813603fa187c0d300450c360cb82568617081c115430981ae036c173430784de0b8a182c08500450c0e02d81168053005c01440ed812603b2180c0eb023603ba17fc0e901dd02d60f9809f016905c6169813d02e1) (q (ReplayFast.packedGroup 6 0xbe0888100805300bc129808b054e00a401e408b823e0c5c17f825f0122024c16482eb0572043c04f805c805f02e400982f904da094c01e8029054e047c18b82ff01260b2415c8321021e0d5c08b833d011600bc13540a5818e029205ec35b0581017602e8294817707440fc40b5816a0a5205bc0e7052902ce0ee82948163097414a409d813a0a52057c1d9052902b60a18294814f086414a40a384220a5204fc09f052902860f98294811f07c414a408b83a2088203ac1db052901ce088813680e3043409b406f83da08fa036c36b00d70c84041406981220c4a006c00d0631011e04180470215019e088813480c7039409a403180620c6202ec01103ea02ca000c0b9030206ac0d9800080b702e407582510481014e128812680970c0416d404985fe0b1a022c2ff05910106136836c807b0c0416b402f80e2064c0da402780960124013802f008a016c01e816700a6010414d405b84ee04f40ba81fd00b3095c0cb8176808b047c12f8059051d00be13b812901260c5c0e48045007a014c017811c807b09dc01e82a2808b07b413b804500b3059c0c68277025a04bc0658073063607040ce81a7045a08341c18228804f009c14b405586ce055a025c1230516012c024405384ee0c72025c027052e09dc017c02f06d90116049830b008a072c09e81fd04720a8a024c24300250116049830b0399010e05c8000808307dc139403d840e08e2013c0b9004e02840108288807707ac07b403781720d4a018c00d016100be0d0819d02b500a608b805d06b6000c019832a804f00a4010c01d050e03340f4401d867608c2009c25902520002007c20504ad001e1ad8157001e018c0614001803a001c17482f900020b3c074837f055a03bc174811b05ba0d6c1278003012e0064061800b02ae0694009401d8002001c15f834d059d001e00382e3000203e4164400b80be067c005401783c2074a009c01d0475001e1a980010586001c1bf829d06020b041ad824f0006025c019801901860d94036831100ea008c06780be800f001c01b400f80ba02f40ab4007800e00bc159400786fe03e4003400b806601aa003c00702f2000400b400780020b1c14e8013000e00940008007055e0084089802706b6000c005803300de003c1908022802700041638001055e0084089830105820d6c00980250006002c019801900de003c02c802300e602dc0ff8131059a032c060402580620092009c013055d00860108037857200041a682c88043000401082b3055e04940008337055d00be000834d058500a60928288804f04940094025806e051a010c021031600040be834d058d0086000834d0025005e0be82c6802707241624007824a048c1604001802e0df400082f9002e0bec19d82f502da001c00882ed03c605ec0a581b902e5001e0008013002e0ba417c837f055a043c003802100660c04001808f05b90086087805900de01f4011809b0652033c16e83050161005e0008017004205fc17a40218412062200bc001057e0bec0f280ac8003000419d801702fe0bba00bc01700020cec045401780020df400b800100260cec11e810f04ca07bc1818023001a01f41ad813b00b1005e07080ba800f00d4018805480030a4c00080e105ca022c15982090695000600380e1057600041bf80170535001e003800101c2009c0128020804f005c0344025812607b40e780f3025602ba00bc0410275001e01d800101c2001c10b80330062000c1bd8026800f038400b80bb06fe001a00bc03b000200cc01880a700050006000824700020c041588013004a0122000c2310002004c01d80e1002e009c0c28140804f0c0416c401782360b640c2803c80030dfc11e80e100020aa41528007841200ba000c0e1002600041818027006a0ca40788384800b016c0214001804a0bc41ad8001006a0114194800304660014003400186420d6c18180010006005c03e81068003000408380f105010096181803b0052028c011807d00a200940c18066804f0154029804b004e008a078c32906b60024001408b847a0b82002c11700be04540458003000a058403640e1838a07840eb40c980ea0382009c275002501a611e82f0802701a400940bb86fe0aa2034c33b031d004e009806905c20b8c11e82e880d30acc0c5834a808701d403340138526010c11780130076010c11e80208087004c023804300d20afc05d837905b902ee1ad8169023101a600980430076063c03483290622065c1a3823280270a4c009822f002609f410f832880530d6c014402186fe0a92009c021002601a6132824d0515004e0538012809703fc0648114802f017400b80228027004c014404986fe0a6a010c103031600840538104804300840098029066900860108049014e085a024c02100960124009818b028a029c0c381a704c201a4078819704aa02ec0fd820d045a096c091823702e1029e084808d022900860c58021043a00be0e482a280430124009818b028a00bc02580210606061c13081b7033e01a2010c04b00920084031c0190005008603181090042029a014c109022a0324053401386fa004c17182e90052004c1a582b28053062c0be82e0802705ac15c83770572047c08d82a705ae004c194802905ee098c0f44013823e0a9c08d801305ad087e08b83570206017c024821e82d709d40b5427d8602) (ReplayFast.packedGroup 6 0x4800b000600040088005000e0a5c001c003001e009c008800d000900460cd800a801f001407a80030016009c0078011047a004a008c0050006043401f813301ba077c058400f81260c9c005800303ce05bc0cc8027068204fc0aa812101e5002e0058009010e0d341b582888017002402b8037010e015415740098006009c1464001850e0a5c00480010006009c1848297008a000c16f82c30026081c0218011035200d405a820d03c200e400d4001852e0004004c17503fa010c04440018006030c0138009001e0002004c0450006009c16f8207008600d41068016800f00fc08680188007001c0048003050e044400f8348800f001c001801f0061001e0018287007e044400f81368003000416f400380060a32000c00105c1000e00180068013066c003c007010e001c1b8813900420342003c007003a002401280230012005400580488043008401440238012008c01282e08047002400ac347032e095c0178382800f00cc15980070012002c180825f05620ad419080a90052045c0118021002a013c016838700560142019c0090061001e00382b30012010412b82030416055c00a819500660cd2003c00703da024c0558066800f0174004804104ae07f41c180150126001c01d80a905bd00be00a8028804b0164014400f840e003c13c802f04ae064408b8046803309e409b400f807a003c13c808f00960094047808d015e006411281568097003c0478075001e023c13c80a3014e055c0b1820504ae05740a6814f0106013409b403d801e09e4047803d004b02cc012403d811e09e401e816302ae028c10080df044d00f6047827900a6055c102805f045600f4052402582ae058c10280df0455003e147802504f2081c0178343001d00be0258256804b09e402d80250402018401782b480c309e402d82010111017e050833880b7055c13c82050702037c0af80c5012203f2027c06500c101060348284807f01fc142403380be0a12014c2690531008604c8298803f09c414c401b8486096a00cc201005100560458298801701ac08f82850016000c02d806300e6055a005c203000601a401382570013016c14c4005851202e400f4003800601ac05c8129000a0104004400586fe0a1403580b902520d9400280098042006a002c04306a9000e18080b906fe04a400f8285058202f41278003064200cc00c800b063e03240028383002a002415781130392013c1c4803f0589007e07480fa802b007c04a8015012e0312035c0270531019e007801a80c7082c125405981020a62025c19f0509003e1038063001e02ec12b400f801e0804031806b00b2095c034804b06ae0474033400f80c6055c05f800e80cf019c14c802705a20acc07580ec80b301ac033829900da055c102805880db019c14c820100b3009c16f813d00c60162035c06b00c6080412b80df027201ec04f821480d7055c103807080cf018c033806b00da01dc10d802280d701ac0ab806300e5019e103806300de019c12b406f80c609a2035c21300c6099a01fc18b007d00060c5801103ee02dc0568001018101760358284803b02e400e4057810e0daa025c0db01390036146800d050d006e00d82e680270b0c00982b2802f091400b4039848a00e2023c32f051500d6111830903ee089a018c09300dd004e087833d0521003600680470062004c01a830d00b9004e087810b002500e611a81d4806300c404d804b021e00e418780830265012e02380310136020c087800d00ad00c608780d30061011e02380e30631011e023810f0265008e04280790045006e063802706de0dfc155804b049e0ca41ad835700fa000c1b381570066006a063c027018e0dfc15580cb0706095c0d2815706020d5c16d40cb86ce012a063c0c7032e01a414182aa818f0bf412b838300e7022c134405580aa01ca061c24902f9022619f825680f701ec0448022813b07dc04e40bf817601b40ab407780ee02fa038c055018500f601e8070818701b412b409d813a08aa060c15302a205640ab403d821a00f2021c2790085001e0df8006817f070c0034085810a001a044c089000d01e603c800680f701ec00340bb833a001a043c087000d02a60c68006813f06f4003409d82ce001a04cc1b1000d022e0d68006810306bc003407782ca001a036c1a1000d01ae040800680d3068c00340678376001a031c277000d016e137800680ab09ec003405381460cc2021c26d04ee010a022c27900a500f609a807701a900a605181fa804b028413c80e50402028c11340138106015a003c0b90052016c171801305f200f415c8007004a081c022810f020207bc13380bb013d0096014805b007a0ae400382e3023e046c153805505ad001e1718257032e0d1c1778025023e046c153800705ad009607780e906760b22003c35b033e0694012800700bb025c00140558406082c02a405b805200f415c8067061e01dc03940538222018a01ec02901520264049835e805f024c07e4029805e0364014802f05c60b5c049831300da0b22017c2b900520b8c0e38307017200bc107803d0592014c16b80d705c604440358132807b00a41718307038e00bc01e82ef02da071402d806d05ad00f6088833c805f0b8c017809d01060da2017c1e705c6044401782c900d20174175813d0291)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2271731 : (runProg 5 (evenMask 217) (s2271731,get4 s2271731 0) p2271731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h3 h10 h22 h26 h28 h42 h44 h50 h64 h94 h95 h122 h126 h188
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u86 := (R (R u3 Z3901 3) u22 22)
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u60 := (R (R u3 Z3933 3) u124 124)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u12 := (R (R (R (R (R (R Z570 u4 4) u10 10) u11 11) u28 28) u44 44) u140 140)
  have u76 := (R (R u3 Z3895 3) u12 12)
  have good : Claims4 f s2271731 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u126 Z2781 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z797 76),Z3613,(R u76 Z797 76),(R u76 Z797 76)⟩,(R (R (R Z1389 u89 89) u95 95) u123 123),(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u71 Z330 71),(R Z2855 u103 103),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z958,Z3965,Z958,Z958⟩,(R (R Z1524 u22 22) u62 62),(R u126 Z2369 126)⟩,⟨⟨(R u76 Z575 76),(R (R (R u57 Z2929 57) u58 58) u185 185),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R u86 Z1126 86) u94 94),Z4034,(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,(R (R (R Z1759 u97 97) u106 106) u114 114),Z2486⟩,⟨⟨(R Z647 u69 69),(R (R Z3235 u64 64) u191 191),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u86 Z1224 86),Z4071,(R u86 Z1224 86),(R u86 Z1224 86)⟩,Z2028,(R u60 (R u50 Z2649 50) 60)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R u86 Z2795 86),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z804,(R u3 Z3905 3),Z804,Z804⟩,(R (R (R Z1393 u89 89) u95 95) u123 123),(R u76 Z2256 76)⟩,⟨⟨Z386,Z2909,Z386,Z386⟩,⟨Z970,Z3975,Z970,Z970⟩,Z1606,Z2388⟩,⟨⟨(R u76 Z588 76),(R u60 (R u57 Z3003 57) 60),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u71 Z1167 71),Z4043,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R (R Z1842 u4 4) u35 35) u44 44) u164 164),(R (R (R u50 Z2562 50) u58 58) u178 178)⟩,⟨⟨(R Z701 u94 94),(R (R (R Z3260 u95 95) u123 123) u125 125),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z4078,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,Z2056,(R u50 Z2660 50)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z2833,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z864,(R u3 Z3923 3),Z864,Z864⟩,(R u76 Z1437 76),(R u101 Z2311 101)⟩,⟨⟨(R u76 Z467 76),(R u57 Z2921 57),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1017,Z3983,Z1017,Z1017⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2418⟩,⟨⟨(R u76 Z594 76),(R u57 Z3118 57),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u86 Z1210 86),Z4050,(R u86 Z1210 86),(R u86 Z1210 86)⟩,Z1868,Z2594⟩,⟨⟨(R u71 Z746 71),(R u126 Z3294 126),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58) u154 154),Z4142,(R (R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58) u154 154),(R (R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58) u154 154)⟩,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z2679⟩⟩,⟨⟨⟨(R u86 Z290 86),Z2839,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z945,(R u3 Z3937 3),Z945,Z945⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u42 Z2330 42)⟩,⟨⟨(R u76 Z525 76),(R u57 Z2925 57),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u86 Z1054 86),Z3992,(R u86 Z1054 86),(R u86 Z1054 86)⟩,(R (R Z1656 u94 94) u95 95),Z2437⟩,⟨⟨(R u76 Z598 76),Z3211,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u86 Z1220 86),Z4060,(R u86 Z1220 86),(R u86 Z1220 86)⟩,(R u101 Z1932 101),Z2639⟩,⟨⟨(R u76 Z791 76),(R u126 Z3305 126),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R (R Z1364 u11 11) u28 28) u155 155),Z4152,(R (R (R Z1364 u11 11) u28 28) u155 155),(R (R (R Z1364 u11 11) u28 28) u155 155)⟩,Z2170,(R u101 Z2729 101)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u126 (R u86 Z2788 86) 126),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u76 Z801 76),Z3670,(R u76 Z801 76),(R u76 Z801 76)⟩,(R (R (R Z1390 u89 89) u95 95) u123 123),(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z2859,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z961,Z3968,Z961,Z961⟩,Z1557,(R u126 Z2371 126)⟩,⟨⟨(R u76 Z576 76),(R u60 (R u57 Z3000 57) 60),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R u86 Z1127 86) u94 94),Z4035,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,Z1799,Z2487⟩,⟨⟨(R Z651 u69 69),(R (R Z3236 u64 64) u191 191),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1225,Z4072,Z1225,Z1225⟩,Z2049,(R u60 Z2655 60)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R u126 (R u86 Z2799 86) 126),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u65 Z843 65),(R u3 Z3907 3),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1425,(R u76 Z2258 76)⟩,⟨⟨(R u65 Z418 65),Z2911,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z992 u19 19) u28 28) u148 148),Z3976,(R (R (R Z992 u19 19) u28 28) u148 148),(R (R (R Z992 u19 19) u28 28) u148 148)⟩,Z1608,Z2409⟩,⟨⟨(R u76 Z591 76),(R u57 Z3010 57),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1182,Z4045,Z1182,Z1182⟩,(R (R (R (R Z1843 u4 4) u35 35) u44 44) u164 164),(R (R (R u50 Z2563 50) u58 58) u178 178)⟩,⟨⟨(R Z703 u94 94),(R (R (R Z3263 u95 95) u123 123) u125 125),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z4107,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R Z2060 u103 103),(R u60 (R u50 Z2661 50) 60)⟩⟩,⟨⟨⟨Z284,Z2834,Z284,Z284⟩,⟨(R u50 (R u26 Z879 26) 50),(R u3 Z3925 3),(R u50 (R u26 Z879 26) 50),(R u50 (R u26 Z879 26) 50)⟩,(R (R Z1442 u90 90) u124 124),(R u101 Z2317 101)⟩,⟨⟨(R u76 Z477 76),(R u57 Z2922 57),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1020,Z3984,Z1020,Z1020⟩,(R (R Z1653 u94 94) u95 95),Z2420⟩,⟨⟨(R u76 Z595 76),(R u126 (R u122 Z3196 122) 126),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1213,Z4053,Z1213,Z1213⟩,Z1869,(R (R Z2615 u35 35) u179 179)⟩,⟨⟨Z758,Z3298,Z758,Z758⟩,⟨(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u58 58) u154 154),Z4143,(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u58 58) u154 154),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u58 58) u154 154)⟩,(R (R (R (R u42 (R Z2140 u10 10) 42) u44 44) u58 58) u170 170),Z2680⟩⟩,⟨⟨⟨Z291,Z2841,Z291,Z291⟩,⟨Z948,Z3960,Z948,Z948⟩,(R u26 Z1501 26),(R u42 Z2342 42)⟩,⟨⟨(R u76 Z529 76),(R u57 Z2926 57),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u86 Z1056 86),Z3994,(R u86 Z1056 86),(R u86 Z1056 86)⟩,(R Z1658 u94 94),Z2462⟩,⟨⟨Z628,(R (R Z3232 u64 64) u191 191),Z628,Z628⟩,⟨(R u86 Z1221 86),Z4061,(R u86 Z1221 86),(R u86 Z1221 86)⟩,(R u101 Z1933 101),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z794,(R u126 Z3306 126),Z794,Z794⟩,⟨(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155),Z4161,(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155),(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155)⟩,(R (R (R Z2191 u35 35) u44 44) u171 171),(R (R Z2748 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R u126 Z2793 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u76 Z802 76),(R u3 Z3897 3),(R u76 Z802 76),(R u76 Z802 76)⟩,(R (R Z1391 u89 89) u123 123),(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u71 Z361 71),Z2906,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z964 u67 67),Z3972,(R Z964 u67 67),(R Z964 u67 67)⟩,Z1560,(R u126 Z2375 126)⟩,⟨⟨(R u76 Z578 76),(R u60 (R u57 Z3001 57) 60),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R u86 Z1128 86) u94 94),Z4038,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z652,(R (R Z3258 u123 123) u125 125),Z652,Z652⟩,⟨Z1226,Z4074,Z1226,Z1226⟩,Z2051,(R u60 Z2656 60)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z2806,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u65 Z849 65),(R u3 Z3909 3),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u76 Z1426 76),(R u76 Z2267 76)⟩,⟨⟨(R u65 Z424 65),(R u57 Z2919 57),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148),Z3979,(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148),(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148)⟩,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2411⟩,⟨⟨(R u76 Z592 76),(R u57 Z3011 57),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1200,Z4046,Z1200,Z1200⟩,Z1865,(R (R (R u50 Z2565 50) u58 58) u178 178)⟩,⟨⟨(R Z704 u94 94),(R u126 Z3292 126),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z4113,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154)⟩,(R u57 (R u42 Z2067 42) 57),(R u60 (R u50 Z2662 50) 60)⟩⟩,⟨⟨⟨(R u86 Z285 86),Z2836,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u86 Z891 86),(R u3 Z3929 3),(R u86 Z891 86),(R u86 Z891 86)⟩,(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u76 Z522 76),(R u57 Z2923 57),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1021,Z3987,Z1021,Z1021⟩,(R (R Z1654 u94 94) u95 95),(R Z2430 u103 103)⟩,⟨⟨(R u76 Z596 76),(R u126 (R u122 Z3201 122) 126),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1217,Z4057,Z1217,Z1217⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z2616 u19 19) u179 179)⟩,⟨⟨(R u76 Z785 76),Z3300,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1341,Z4146,Z1341,Z1341⟩,(R (R (R (R u42 (R Z2141 u10 10) 42) u44 44) u58 58) u170 170),Z2683⟩⟩,⟨⟨⟨(R u86 Z293 86),Z2843,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z950,Z3963,Z950,Z950⟩,(R u26 Z1506 26),(R u126 Z2358 126)⟩,⟨⟨Z535,(R u57 Z2927 57),Z535,Z535⟩,⟨(R u86 Z1058 86),Z3995,(R u86 Z1058 86),(R u86 Z1058 86)⟩,(R u50 (R u42 Z1726 42) 50),Z2476⟩,⟨⟨Z631,(R (R Z3233 u64 64) u191 191),Z631,Z631⟩,⟨(R u86 Z1222 86),Z4064,(R u86 Z1222 86),(R u86 Z1222 86)⟩,(R u101 Z1936 101),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u76 Z795 76),(R Z3315 u124 124),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155),Z4164,(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155),(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155)⟩,(R (R (R Z2193 u11 11) u44 44) u171 171),Z2753⟩⟩⟩,⟨⟨⟨⟨Z87,(R u126 (R u86 Z2794 86) 126),Z87,Z87⟩,⟨(R u76 Z803 76),(R u3 Z3899 3),(R u76 Z803 76),(R u76 Z803 76)⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u71 Z365 71),Z2907,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z966 u67 67),Z3973,(R Z966 u67 67),(R Z966 u67 67)⟩,Z1566,Z2382⟩,⟨⟨(R u76 Z579 76),(R u60 (R u57 Z3002 57) 60),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u71 Z1161 71),Z4042,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R (R Z1839 u35 35) u44 44) u164 164),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R Z699 u94 94),(R (R (R Z3259 u95 95) u123 123) u125 125),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1228,Z4075,Z1228,Z1228⟩,Z2054,(R u60 (R u50 Z2658 50) 60)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z2811,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R Z859 u89 89) u113 113),(R u3 Z3915 3),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,(R u76 Z1428 76),(R (R Z2270 u106 106) u124 124)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R u57 Z2920 57),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R (R (R Z996 u4 4) u28 28) u148 148),Z3982,(R (R (R Z996 u4 4) u28 28) u148 148),(R (R (R Z996 u4 4) u28 28) u148 148)⟩,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2414⟩,⟨⟨(R u76 Z593 76),(R u57 Z3012 57),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u86 Z1209 86),Z4049,(R u86 Z1209 86),(R u86 Z1209 86)⟩,Z1867,(R (R (R u50 Z2567 50) u58 58) u178 178)⟩,⟨⟨(R u71 Z736 71),(R u126 Z3293 126),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u58 58) u154 154),Z4140,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u58 58) u154 154),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u58 58) u154 154)⟩,(R u57 (R u42 Z2070 42) 57),(R u50 Z2663 50)⟩⟩,⟨⟨⟨(R u86 Z287 86),Z2837,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u86 Z902 86),(R u3 Z3931 3),(R u86 Z902 86),(R u86 Z902 86)⟩,(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),Z2329⟩,⟨⟨(R u76 Z523 76),(R u57 Z2924 57),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u86 Z1051 86),Z3991,(R u86 Z1051 86),(R u86 Z1051 86)⟩,(R (R Z1655 u94 94) u95 95),(R Z2432 u103 103)⟩,⟨⟨(R u76 Z597 76),(R u126 (R (R Z3208 u94 94) u125 125) 126),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u86 Z1219 86),Z4058,(R u86 Z1219 86),(R u86 Z1219 86)⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R (R Z2618 u19 19) u35 35) u179 179)⟩,⟨⟨(R u76 Z790 76),(R u126 Z3304 126),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R (R (R Z1362 u11 11) u19 19) u28 28) u155 155),Z4149,(R (R (R (R Z1362 u11 11) u19 19) u28 28) u155 155),(R (R (R (R Z1362 u11 11) u19 19) u28 28) u155 155)⟩,(R (R (R (R u42 (R Z2143 u10 10) 42) u44 44) u58 58) u170 170),Z2692⟩⟩,⟨⟨⟨(R u71 Z320 71),Z2850,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z952,Z3964,Z952,Z952⟩,(R u26 Z1512 26),(R u126 Z2365 126)⟩,⟨⟨(R Z545 u67 67),(R u57 Z2928 57),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R u86 Z1123 86) u94 94),Z3998,(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,(R u50 (R u42 Z1729 42) 50),Z2484⟩,⟨⟨Z635,(R (R Z3234 u64 64) u191 191),Z635,Z635⟩,⟨(R u86 Z1223 86),Z4067,(R u86 Z1223 86),(R u86 Z1223 86)⟩,(R u101 Z1940 101),(R u50 Z2648 50)⟩,⟨⟨(R u76 Z796 76),Z3604,(R u76 Z796 76),(R u76 Z796 76)⟩,(R (R Z1388 u89 89) u95 95),(R (R (R (R Z2194 u11 11) u35 35) u44 44) u171 171),(R u50 Z2754 50)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2271731 ok2271731)
