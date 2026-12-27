import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s1662441 : Store4 := (node (node (node (node (node (lf 286725) (lf 3959857203) (lf 486445941139456068) (lf 286725)) (node (lf 3556974613) (lf 35738356244535) (lf 1648386740300103726) (lf 3556974613)) (node (lf 14966595743) (lf 468418346611146760) (lf 141304359002337) (lf 14966595743)) (node (lf 15503515811) (lf 119311441666201) (lf 109962706092076) (lf 15503515811))) (node (node (lf 13221666949) (lf 6863008549520194945170) (lf 468430992672604198) (lf 13221666949)) (node (lf 100615582834835) (lf 106115691405495) (lf 2056403) (lf 100615582834835)) (node (lf 53330676293649) (lf 6241755205) (lf 3178765) (lf 53330676293649)) (node (lf 1044931881714614408) (lf 8389369933) (lf 125356808634426) (lf 1044931881714614408))) (node (node (lf 112159850864772) (lf 100617327796375) (lf 128108541542600) (lf 112159850864772)) (node (lf 119307280507029) (lf 12953575601) (lf 8523833451) (lf 119307280507029)) (node (lf 11476967587) (lf 114912656949392) (lf 3309867) (lf 11476967587)) (node (lf 26941055082509) (lf 140202833862875) (lf 1867876) (lf 26941055082509))) (node (node (lf 7674638256168252833928) (lf 12550758555) (lf 68726792429645) (lf 7674638256168252833928)) (node (lf 119857371898002) (lf 15369543813) (lf 17249050861) (lf 119857371898002)) (node (lf 11611185315) (lf 120960373522580) (lf 3342687) (lf 11611185315)) (node (lf 12819226791) (lf 9445746397716005191840) (lf 12819226791) (lf 12819226791)))) (node (node (node (lf 1335443) (lf 3691405347) (lf 130307766132963) (lf 1335443)) (node (lf 12147925139) (lf 35738356211759) (lf 1007715) (lf 12147925139)) (node (lf 14966579351) (lf 7969930299079227113608) (lf 141304291885280) (lf 14966579351)) (node (lf 127005875364007) (lf 123709622395033) (lf 100067638165556) (lf 127005875364007))) (node (node (lf 40133852209157) (lf 29140413874196) (lf 9076843046387410583718) (lf 40133852209157)) (node (lf 100615985488019) (lf 140200686117047) (lf 1728691) (lf 100615985488019)) (node (lf 106113677861009) (lf 14832771277) (lf 3260687) (lf 106113677861009)) (node (lf 1400875) (lf 16980386013) (lf 1572928) (lf 1400875))) (node (node (lf 11678236816) (lf 1107989974220161190) (lf 8255299691) (lf 11678236816)) (node (lf 88520954912905) (lf 17248559281) (lf 16980599019) (lf 88520954912905)) (node (lf 12013854883) (lf 5839151123) (lf 3178821) (lf 12013854883)) (node (lf 1433647) (lf 1008928926708973726) (lf 2064508) (lf 1433647))) (node (node (lf 3422724115) (lf 16980123835) (lf 139104127639781) (lf 3422724115)) (node (lf 17593931038732) (lf 179227241021511) (lf 69827243663423) (lf 17593931038732)) (node (lf 11611185285) (lf 51682885648406) (lf 3285391) (lf 11611185285)) (node (lf 1450033) (lf 6913040483) (lf 1450033) (lf 1450033)))) (node (node (node (lf 2483134469) (lf 12550840499) (lf 1062977070778040484) (lf 2483134469)) (node (lf 12147925125) (lf 69823350956063) (lf 811059) (lf 12147925125)) (node (lf 35736342749209) (lf 181426532859980) (lf 3227907) (lf 35736342749209)) (node (lf 15637815463) (lf 14967087323) (lf 138550545711156) (lf 15637815463))) (node (node (lf 10268778629) (lf 12148056213) (lf 7047274597) (lf 10268778629)) (node (lf 963870386419851410) (lf 140200551833775) (lf 17114783927) (lf 963870386419851410)) (node (lf 1335331) (lf 13758931085) (lf 3326231) (lf 1335331)) (node (lf 129205167038635) (lf 53332690034775) (lf 138551887888456) (lf 129205167038635))) (node (node (lf 5435957257) (lf 9076653868811560468630) (lf 15906726059) (lf 5435957257)) (node (lf 972865490711134356) (lf 55530236715013) (lf 17114816731) (lf 972865490711134356)) (node (lf 29140078338083) (lf 14564352197) (lf 3227975) (lf 29140078338083)) (node (lf 7449485359) (lf 53332622934096) (lf 7449485359) (lf 7449485359))) (node (node (lf 10403111059) (lf 12953493677) (lf 139104127393965) (lf 10403111059)) (node (lf 2214846487) (lf 15436677319) (lf 69827176415294) (lf 2214846487)) (node (lf 15369281669) (lf 8191327264458147414166) (lf 3187075) (lf 15369281669)) (node (lf 11879702701) (lf 15772459235) (lf 11879702701) (lf 11879702701)))) (node (node (node (lf 13221568645) (lf 12282388643) (lf 1892455) (lf 13221568645)) (node (lf 47832446984211) (lf 69823216672815) (lf 2023651) (lf 47832446984211)) (node (lf 6509830161) (lf 15705260236) (lf 3350935) (lf 6509830161)) (node (lf 15637717129) (lf 68725987057755) (lf 1490998) (lf 15637717129))) (node (node (lf 900803498022609028) (lf 34088551858198) (lf 128108608659657) (lf 900803498022609028)) (node (lf 17593863946260) (lf 35738356162593) (lf 8523849851) (lf 17593863946260)) (node (lf 6644080675) (lf 53331750363153) (lf 3211559) (lf 6644080675)) (node (lf 1053937981860438178) (lf 69825498701855) (lf 1753174) (lf 1053937981860438178))) (node (node (lf 10805715081) (lf 549471593488007194) (lf 1941613) (lf 10805715081)) (node (lf 3959644179) (lf 125907840344261) (lf 8389607532) (lf 3959644179)) (node (lf 55528894341157) (lf 14832672917) (lf 3342667) (lf 55528894341157)) (node (lf 12819243183) (lf 141302345474265) (lf 12819243183) (lf 12819243183))) (node (node (lf 1220629) (lf 138551351525548) (lf 1135037413527748780) (lf 1220629)) (node (lf 4228112407) (lf 468418346611163204) (lf 9445881521099733975230) (lf 4228112407)) (node (lf 1324087980348203042) (lf 15101272279) (lf 1245208) (lf 1324087980348203042)) (node (lf 12953460881) (lf 15772442787) (lf 12953460881) (lf 12953460881))))) (node (node (node (node (lf 141839281831940) (lf 3557187619) (lf 486445941139456036) (lf 141839281831940)) (node (lf 3556941829) (lf 35738356244527) (lf 140203773485287) (lf 3556941829)) (node (lf 10671579287) (lf 119310502125705) (lf 141304359002305) (lf 10671579287)) (node (lf 12282355879) (lf 15101272265) (lf 1409068) (lf 12282355879))) (node (node (lf 13221798021) (lf 1482805) (lf 495453140528185382) (lf 13221798021)) (node (lf 100615985504407) (lf 140200686117051) (lf 2056371) (lf 100615985504407)) (node (lf 106113677910169) (lf 7315497029) (lf 3162383) (lf 106113677910169)) (node (lf 127554490237064) (lf 15101305051) (lf 1523770) (lf 127554490237064))) (node (node (lf 112161729912964) (lf 105015642742935) (lf 1925227) (lf 112161729912964)) (node (lf 88520954929289) (lf 17248559295) (lf 8523833435) (lf 88520954929289)) (node (lf 12013838499) (lf 123159329734800) (lf 3178801) (lf 12013838499)) (node (lf 59926672416805) (lf 140202833862871) (lf 138553766936676) (lf 59926672416805))) (node (node (lf 1204243) (lf 9224227823600260169882) (lf 68726792429613) (lf 1204243)) (node (lf 119859250970779) (lf 1026932878649892996) (lf 17249050845) (lf 119859250970779)) (node (lf 12148056227) (lf 120960776175764) (lf 3178861) (lf 12148056227)) (node (lf 16040452263) (lf 9445746397716005126304) (lf 16040452263) (lf 16040452263)))) (node (node (node (lf 10872832132) (lf 3691405331) (lf 130307497681093) (lf 10872832132)) (node (lf 99516071190661) (lf 35738356211743) (lf 1007699) (lf 99516071190661)) (node (lf 14966841503) (lf 8560262138234951729288) (lf 141304157438144) (lf 14966841503)) (node (lf 11208532105) (lf 6376104027) (lf 117659824472116) (lf 11208532105))) (node (node (lf 40133852274697) (lf 29140413874196) (lf 9076870068535266164902) (lf 40133852274697)) (node (lf 118209782145171) (lf 140200686117039) (lf 1126035161941164210) (lf 118209782145171)) (node (lf 123705863905425) (lf 15906513101) (lf 3293455) (lf 123705863905425)) (node (lf 10994736874783114616866) (lf 16980353229) (lf 138551351017536) (lf 10994736874783114616866))) (node (node (lf 1187857) (lf 1107989974220161174) (lf 7449960491) (lf 1187857)) (node (lf 119307817394313) (lf 1153027620231053472) (lf 16980599003) (lf 119307817394313)) (node (lf 15235080355) (lf 1761491) (lf 3227973) (lf 15235080355)) (node (lf 3288719403) (lf 1144037465621479582) (lf 2080894) (lf 3288719403))) (node (node (lf 5570207763) (lf 12550840493) (lf 139104127639725) (lf 5570207763)) (node (lf 50579682574356) (lf 179227241136199) (lf 69826438225983) (lf 50579682574356)) (node (lf 15369347237) (lf 47834259308566) (lf 3309935) (lf 15369347237)) (node (lf 35737416622125) (lf 7181492323) (lf 35737416622125) (lf 35737416622125)))) (node (node (node (lf 2483200005) (lf 12148170915) (lf 1044961022799544484) (lf 2483200005)) (node (lf 810731505810817156) (lf 69823216705591) (lf 679987) (lf 810731505810817156)) (node (lf 53330676293663) (lf 1794253) (lf 3252619) (lf 53330676293663)) (node (lf 15637733513) (lf 14832853203) (lf 102266795671606) (lf 15637733513))) (node (node (lf 110511187370117) (lf 99517749035156) (lf 57731273498697) (lf 110511187370117)) (node (lf 1253401) (lf 140200551833759) (lf 16577781975) (lf 1253401)) (node (lf 2617548835) (lf 15906611405) (lf 3195163) (lf 2617548835)) (node (lf 102816082649251) (lf 53332690034719) (lf 139651399532616) (lf 102816082649251))) (node (node (lf 3288604689) (lf 1531963) (lf 16040943843) (lf 3288604689)) (node (lf 972861642219094152) (lf 1459208065542299652) (lf 17114816699) (lf 972861642219094152)) (node (lf 55528357404707) (lf 14832836805) (lf 3162443) (lf 55528357404707)) (node (lf 7449468971) (lf 53332622934048) (lf 7449468971) (lf 7449468971))) (node (node (lf 12013723795) (lf 16980123829) (lf 1135037413930598572) (lf 12013723795)) (node (lf 4228128799) (lf 15436792007) (lf 69826371108926) (lf 4228128799)) (node (lf 125906229436549) (lf 9076798002144061571222) (lf 3219847) (lf 125906229436549)) (node (lf 12953460911) (lf 15369789603) (lf 12953460911) (lf 12953460911)))) (node (node (node (lf 11074117765) (lf 12282388627) (lf 61029808136231) (lf 11074117765)) (node (lf 47832447049751) (lf 69823216672799) (lf 2023635) (lf 47832447049751)) (node (lf 6510092321) (lf 1679437) (lf 3178761) (lf 6510092321)) (node (lf 15637815433) (lf 8389369947) (lf 138550679928886) (lf 15637815433))) (node (node (lf 5167751181) (lf 30239925518358) (lf 15638257893) (lf 5167751181)) (node (lf 17593863946248) (lf 4362584112) (lf 8389615723) (lf 17593863946248)) (node (lf 2886000675) (lf 1513262256791060496) (lf 3227943) (lf 2886000675)) (node (lf 1053944579064422562) (lf 12913288357932669026334) (lf 138552827412566) (lf 1053944579064422562))) (node (node (lf 11879456905) (lf 12819325099) (lf 68726792478821) (lf 11879456905)) (node (lf 10404369013426501148690) (lf 15369576645) (lf 8389607516) (lf 10404369013426501148690)) (node (lf 55528357404677) (lf 120960776290500) (lf 3211601) (lf 55528357404677)) (node (lf 16040468655) (lf 141302345474257) (lf 16040468655) (lf 16040468655))) (node (node (lf 1677893651) (lf 138550948823212) (lf 1957999) (lf 1677893651)) (node (lf 6375596055) (lf 360328107062231048) (lf 9445881521099197104318) (lf 6375596055)) (node (lf 1324114368627269666) (lf 14564384969) (lf 138548666662936) (lf 1324114368627269666)) (node (lf 864788446912544912) (lf 1053968771944571042) (lf 864788446912544912) (lf 864788446912544912))))) (node (node (node (node (lf 1204357) (lf 3557187603) (lf 468429893160960036) (lf 1204357)) (node (lf 99516071190675) (lf 35738356244511) (lf 139654017663206) (lf 99516071190675)) (node (lf 14966579355) (lf 128107132035269) (lf 141304358772929) (lf 14966579355)) (node (lf 15503581351) (lf 15101272217) (lf 138550008840236) (lf 15503581351))) (node (node (lf 7231862348606289805445) (lf 3557179428) (lf 9076870068535266394278) (lf 7231862348606289805445)) (node (lf 118208171548823) (lf 106115691372719) (lf 1859795) (lf 118208171548823)) (node (lf 123705863954585) (lf 7315628109) (lf 3211535) (lf 123705863954585)) (node (lf 127555161342088) (lf 16980353243) (lf 138550948364346) (lf 127555161342088))) (node (node (lf 148437157003280) (lf 135801968320663) (lf 7449976939) (lf 148437157003280)) (node (lf 119307817394327) (lf 141300197744817) (lf 8523833403) (lf 119307817394327)) (node (lf 15235063971) (lf 1728595) (lf 3277119) (lf 15235063971)) (node (lf 486413501586505740) (lf 140202833862815) (lf 139653278580836) (lf 486413501586505740))) (node (node (lf 1543675923) (lf 12953542837) (lf 68726792233005) (lf 1543675923)) (node (lf 6241394715) (lf 1630279) (lf 1153060609606910172) (lf 6241394715)) (node (lf 15369281699) (lf 1761367) (lf 3211631) (lf 15369281699)) (node (lf 16040583343) (lf 9445746397715736690848) (lf 16040583343) (lf 16040583343)))) (node (node (node (lf 1409359877) (lf 3959840787) (lf 128108474179749) (lf 1409359877)) (node (lf 10268876933) (lf 69823350956087) (lf 1007667) (lf 10268876933)) (node (lf 1318945) (lf 8560262142083443753096) (lf 3162371) (lf 1318945)) (node (lf 15637733541) (lf 6241869907) (lf 125356405981236) (lf 15637733541))) (node (node (lf 1188963496839159812) (lf 3557064724) (lf 9076870067985174806694) (lf 1188963496839159812)) (node (lf 118209782210711) (lf 140200686117023) (lf 17114783975) (lf 118209782210711)) (node (lf 123708011454617) (lf 14832738501) (lf 3326223) (lf 123708011454617)) (node (lf 96218878664867) (lf 1135030266232520908) (lf 125357748158536) (lf 96218878664867))) (node (node (lf 2214731785) (lf 1107986125593821334) (lf 16040960235) (lf 2214731785)) (node (lf 720660063086346376) (lf 1613893) (lf 16980598971) (lf 720660063086346376)) (node (lf 8338730055520019054755) (lf 1794259) (lf 3342661) (lf 8338730055520019054755)) (node (lf 3288719399) (lf 1144036915530088606) (lf 139654889193596) (lf 3288719399))) (node (node (lf 5570256915) (lf 16980074677) (lf 139104127590605) (lf 5570256915)) (node (lf 50579682574348) (lf 127008023060679) (lf 69827176546398) (lf 50579682574348)) (node (lf 12148056197) (lf 51682885550102) (lf 3342703) (lf 12148056197)) (node (lf 35737416605713) (lf 6913024035) (lf 35737416605713) (lf 35737416605713)))) (node (node (node (lf 10000343173) (lf 12148170899) (lf 1062975421309026468) (lf 10000343173)) (node (lf 1237015) (lf 69823216705583) (lf 67076786634802) (lf 1237015)) (node (lf 4362346521) (lf 1925325) (lf 3293443) (lf 4362346521)) (node (lf 11879620745) (lf 14967070875) (lf 117659958689846) (lf 11879620745))) (node (node (lf 10268844169) (lf 1499191) (lf 7047274569) (lf 10268844169)) (node (lf 144128933447761928) (lf 9371810785588751483038) (lf 16577781943) (lf 144128933447761928)) (node (lf 2885984291) (lf 14832738445) (lf 3277083) (lf 2885984291)) (node (lf 129205167022243) (lf 69825498701911) (lf 123159664394326) (lf 129205167022243))) (node (node (lf 5436219409) (lf 549473243359494186) (lf 16846282987) (lf 5436219409)) (node (lf 972865490711134344) (lf 1459221259950268420) (lf 16846250171) (lf 972865490711134344)) (node (lf 55528894275619) (lf 14832836757) (lf 3195211) (lf 55528894275619)) (node (lf 7449468967) (lf 53332622835744) (lf 7449468967) (lf 7449468967))) (node (node (lf 14161240211) (lf 16980123821) (lf 1067481769849749676) (lf 14161240211)) (node (lf 4228112411) (lf 1646665) (lf 141304358953183) (lf 4228112411)) (node (lf 8412526040113556504708) (lf 9076770979996205891734) (lf 98966247473176) (lf 8412526040113556504708)) (node (lf 12953460909) (lf 15772475619) (lf 12953460909) (lf 12953460909)))) (node (node (node (lf 13221601413) (lf 12550824099) (lf 495453140528414790) (lf 13221601413)) (node (lf 10256777044239291965458) (lf 96111964126363120197550110) (lf 2023603) (lf 10256777044239291965458)) (node (lf 35736342700049) (lf 7315529805) (lf 3211529) (lf 35736342700049)) (node (lf 96768164659336) (lf 68725987057741) (lf 139650191573046) (lf 96768164659336))) (node (node (lf 9887797121270329483268) (lf 105015642841255) (lf 15638257865) (lf 9887797121270329483268)) (node (lf 17593863929864) (lf 4362584096) (lf 8389615707) (lf 17593863929864)) (node (lf 3422871587) (lf 123709085524113) (lf 3309863) (lf 3422871587)) (node (lf 1417261) (lf 12913288357382577635358) (lf 139652339056726) (lf 1417261))) (node (node (lf 14026940553) (lf 16845889723) (lf 59930565189677) (lf 14026940553)) (node (lf 102815008776339) (lf 13490495621) (lf 8389492828) (lf 102815008776339)) (node (lf 55528894275589) (lf 120960776290452) (lf 3277151) (lf 55528894275589)) (node (lf 11745452199) (lf 123709890896033) (lf 11745452199) (lf 11745452199))) (node (node (lf 29138736029715) (lf 138551351476396) (lf 69826438291503) (lf 29138736029715)) (node (lf 6375858207) (lf 468414498119122952) (lf 9445881518900173848766) (lf 6375858207)) (node (lf 11745419427) (lf 14564384921) (lf 139648178307096) (lf 11745419427)) (node (lf 1466419) (lf 1876069) (lf 1466419) (lf 1466419))))) (node (node (node (node (lf 1335429) (lf 3959873587) (lf 486444291670442020) (lf 1335429)) (node (lf 10268876947) (lf 69823350956091) (lf 131407344877742) (lf 10268876947)) (node (lf 12819095703) (lf 8560262142083443769540) (lf 141304224555201) (lf 12819095703)) (node (lf 15503646887) (lf 14564270233) (lf 139649520484396) (lf 15503646887))) (node (node (lf 1122313) (lf 3557179412) (lf 8781695141208057757862) (lf 1122313)) (node (lf 118209782161559) (lf 106115691372703) (lf 1859763) (lf 118209782161559)) (node (lf 123708011454623) (lf 14027432133) (lf 3244303) (lf 123708011454623)) (node (lf 127555161325704) (lf 15101305037) (lf 139650460008506) (lf 127555161325704))) (node (node (lf 1433759) (lf 855784546461073558) (lf 7449960547) (lf 1433759)) (node (lf 119307280507017) (lf 12953460897) (lf 17114833147) (lf 119307280507017)) (node (lf 11476983971) (lf 6107619411) (lf 3350935) (lf 11476983971)) (node (lf 8707655931444491223180) (lf 140202699612319) (lf 1884262) (lf 8707655931444491223180))) (node (node (lf 1812111379) (lf 12953542829) (lf 13429720636300764741676) (lf 1812111379)) (node (lf 6241345557) (lf 56630687899719) (lf 2089087) (lf 6241345557)) (node (lf 12148121765) (lf 51682885648454) (lf 3244399) (lf 12148121765)) (node (lf 8781505959783715651750) (lf 9445746396616225063072) (lf 8781505959783715651750) (lf 8781505959783715651750)))) (node (node (node (lf 2483101701) (lf 12282405043) (lf 1062977070778040516) (lf 2483101701)) (node (lf 12147957909) (lf 69823350956079) (lf 811091) (lf 12147957909)) (node (lf 4362346527) (lf 876635) (lf 3195139) (lf 4362346527)) (node (lf 11879637129) (lf 8255152219) (lf 1474612) (lf 11879637129))) (node (node (lf 9731907717) (lf 12148170901) (lf 1908841) (lf 9731907717)) (node (lf 963857191877664914) (lf 140200551866551) (lf 17114783959) (lf 963857191877664914)) (node (lf 123708011454609) (lf 15906480325) (lf 3211543) (lf 123708011454609)) (node (lf 102815948431523) (lf 1826911) (lf 1638472) (lf 102815948431523))) (node (node (lf 3288473609) (lf 1107989974220062870) (lf 15906726115) (lf 3288473609)) (node (lf 7969714099905612644488) (lf 55530505183301) (lf 17114816747) (lf 7969714099905612644488)) (node (lf 1351717) (lf 1728659) (lf 3211591) (lf 1351717)) (node (lf 4228259887) (lf 1843297) (lf 4228259887) (lf 4228259887))) (node (node (lf 10134659219) (lf 16980074669) (lf 139104127590573) (lf 10134659219)) (node (lf 2214846491) (lf 14362935495) (lf 69827176546366) (lf 2214846491)) (node (lf 15369412773) (lf 9076798002144061571270) (lf 3252619) (lf 15369412773)) (node (lf 1369121227842879504) (lf 15504023779) (lf 1369121227842879504) (lf 1369121227842879504)))) (node (node (node (lf 11074084997) (lf 12550856883) (lf 1062977070777794724) (lf 11074084997)) (node (lf 47832447000599) (lf 69823216705567) (lf 2056439) (lf 47832447000599)) (node (lf 6509830169) (lf 1925339) (lf 3326211) (lf 6509830169)) (node (lf 15637815461) (lf 1810525) (lf 123157516910646) (lf 15637815461))) (node (node (lf 13490135177) (lf 34088551858214) (lf 7047258185) (lf 13490135177)) (node (lf 144128933447761928) (lf 1581121) (lf 16577650871) (lf 144128933447761928)) (node (lf 3422855203) (lf 53331750395921) (lf 3178789) (lf 3422855203)) (node (lf 837765199746654370) (lf 53332690001951) (lf 125358687682646) (lf 837765199746654370))) (node (node (lf 9731940489) (lf 549473243359494170) (lf 9224444023324234498218) (lf 9731940489)) (node (lf 972865490711117960) (lf 13758963909) (lf 2072701) (lf 972865490711117960)) (node (lf 29140078338053) (lf 14564237461) (lf 3244363) (lf 29140078338053)) (node (lf 7449600047) (lf 53332488618016) (lf 7449600047) (lf 7449600047))) (node (node (lf 7748434236364146507923) (lf 16980025517) (lf 1135037413930401964) (lf 7748434236364146507923)) (node (lf 6375596059) (lf 44535120453701) (lf 9445881521099734106302) (lf 6375596059)) (node (lf 1368103) (lf 9076798002144061472918) (lf 117657945423896) (lf 1368103)) (node (lf 11879686289) (lf 15504007331) (lf 11879686289) (lf 11879686289)))) (node (node (node (lf 11074183301) (lf 12550824083) (lf 495453140528414758) (lf 11074183301)) (node (lf 87421443301523) (lf 96114251522628260181950494) (lf 2056419) (lf 87421443301523)) (node (lf 53330676293657) (lf 5436448781) (lf 3227913) (lf 53330676293657)) (node (lf 127555161342116) (lf 8389402717) (lf 117660227125306) (lf 127555161342116))) (node (node (lf 95117487743109) (lf 105015642841239) (lf 15638241481) (lf 95117487743109)) (node (lf 84122774184073) (lf 4362469408) (lf 8389615675) (lf 84122774184073)) (node (lf 11208532131) (lf 123159329734856) (lf 3326247) (lf 11208532131)) (node (lf 59926672416811) (lf 123710025195735) (lf 1835104) (lf 59926672416811))) (node (node (lf 11879587985) (lf 12550824091) (lf 68726792478765) (lf 11879587985)) (node (lf 120407194820755) (lf 15369609413) (lf 16980599021) (lf 120407194820755)) (node (lf 10773348923200854310916) (lf 118761350267028) (lf 3318163) (lf 10773348923200854310916)) (node (lf 12819226795) (lf 8302034753247350751392) (lf 12819226795) (lf 12819226795))) (node (node (lf 3556941843) (lf 1564735) (lf 1648378493627318318) (lf 3556941843)) (node (lf 12819112095) (lf 468418346611163144) (lf 9408965512754617893054) (lf 12819112095)) (node (lf 12282290339) (lf 123709622509721) (lf 100067101294636) (lf 12282290339)) (node (lf 3691421747) (lf 59930162520101) (lf 3691421747) (lf 3691421747))))))
set_option maxRecDepth 65536 in
private def p1662441 : Prog := (q (q (q (q (q (q (q (q (q (w 0x173e2e084310b8d 0x8e22e8c2db06b5 0xa2c2e9c3690926 0x150a1dbc09b076e) (w 0x1140f785230ae2 0x175e25f84d88bab 0x145e00185190a2d 0xc44288856f0aad)) (q (w 0x46c15e45d98006 0xe941d583188bb7 0x17760ff82268757 0x14422efc2010449) (w 0x1492288c0030a26 0xc022850f0ae6 0xfee0a283fa8a27 0xaf22f0c2810bb5))) (q (q (w 0x5bc11945e3822a 0x179e08f82bc8bcb 0x8922f4c201044d 0xe7c1e945eb82b2) (w 0x11428c852c8bdb 0x14b608a82be8a33 0xd722f7c3450929 0xdba2f8c087069e)) (q (w 0x10ec21245f38696 0x133425545f587de 0x17e608d83d28bef 0x104a2fdc34b06e9) (w 0x2ba1a8c4a506a2 0x17f6124824d020e 0xc4429285730aa9 0x41407045ff808a)))) (q (q (q (w 0x180e1a780768c03 0x1012302c0870015 0x34a303c3e90862 0x16a2304c387010e) (w 0x180a305c58303ea 0x15cc29946038112 0x183625783728a67 0x12941f9860506bd)) (q (w 0x18461a6835c8c1f 0x692309c1f30091 0x91a30ac1f30306 0x3fc0244617854a) (w 0x91a0ecc1d901ff 0x93a30cc17f0432 0x185c152861b893a 0x8da30ec1830c2f))) (q (q (w 0x5fc0ce461f83fe 0x188e30581a68c43 0x104a312c17d0339 0x12fc26d462785b6) (w 0x12e423184d88c53 0xbb425983748c57 0x18be26982628c5b 0x68a318c4c709c9)) (q (w 0xcb42724633830e 0xacc1254635865e 0x11bc20846378962 0x18ee1f7840e8c73) (w 0x93231ec1830091 0x4fc0d3463f82fe 0xab40244641834a 0xabc12542ab8556))))) (q (q (q (q (w 0x190e1da84f0855b 0x13e2322c1610339 0x8aa323c3c3095e 0x12c4125422b8402) (w 0x192e2aa83108c93 0x8e2326c48d09b5 0x7d4322464f8526 0x194624684f08c8b)) (q (w 0xbe2329c4c504a9 0x136217cc2fd00a2 0x10f417746558972 0x15cc287465785e6) (w 0x196e1f484028cb3 0xce01982dd0615 0x103a32ec08d06bd 0x594208465f87e2))) (q (q (w 0x198e05180488cc3 0x614151816b036d 0x13dc22b84110302 0xfbc2418469084a) (w 0xb8420941b7898e 0x10e4209445782e2 0xd8221cc3ef05b6 0x15a42a24483869a)) (q (w 0x11414f85458a52 0x4a40fc82ca853f 0x120e1d284828ccb 0x199e201848909b1) (w 0x932334c43b033d 0x10ec330466b814e 0x1224201466187de 0x7740a381ba8cdb)))) (q (q (q (w 0x19c60bf82488cdf 0xafa339c0c30339 0x29c125410d821a 0x19de21d84108ceb) (w 0xafa2abc5570621 0x5dc11b46798236 0x19f604082268cf7 0x5642ef467f8402)) (q (w 0x1a0e03c82268d03 0x112342c3e90839 0xa042f145258a4a 0x1a2617384208d0f) (w 0x17f2345c0970471 0x7fc11245fd82fe 0xfac1f685d88d1b 0x8cc254835e87db))) (q (q (w 0x91c0c582328d1f 0x1a4e14082bc8d23 0x93412581e101fd 0x1a5624d835a81ff) (w 0xc4234bc1ff0475 0xe7c26d45598ab2 0x10234dc4bf0d33 0x32401c4041866a)) (q (w 0x147a02cc059002a 0x2541b540c98ade 0x61c01b81a4866b 0x152e2b7854a8a3f) (w 0x1a762b8850d0005 0xd9a34fc4b909e1 0x5321d8c3470762 0x5c420841af835e)))))) (q (q (q (q (q (w 0x2541d783728d43 0x1a9632682268d47 0x1702353c4b909b5 0x125c27d46a988c6) (w 0xd403044fb89fa 0xf941e2804889fb 0x1ab605380d48d57 0xace15882b30091)) (q (w 0x11541248187090d 0x12c427d84f90946 0x184e0fc86128d5f 0xa9e15382a50091) (w 0xc1e1968329060d 0xe4e1c9839106dd 0x18f2358c1830491 0x18f612582490146))) (q (q (w 0x112294c5690a51 0x25406845458a8a 0xdc424d83768ad3 0xdde01a80cc86e3) (w 0xdc2359c03701ad 0x2b412546b5814e 0x15cc2b246b7896e 0x1556188847f0aaa)) (q (w 0x154c2b8856308cd 0x15c429b43118622 0x119e001815f0a1a 0x532286c4910805) (w 0x17c0ec455387e6 0x766287800280bf 0xa72287c4990829 0x134c27f429d8a8a)))) (q (q (q (w 0x196429745458962 0x14a4022452f8006 0x151615785448a53 0x196a2b1c2070c9d) (w 0xe1c019464f8862 0x6de25681b68067 0x112001c5150005 0x148c02245158a4e)) (q (w 0x11629580448a47 0x762291c5710a45 0x15cc32541d98ae6 0x14ae2b785508a4f) (w 0xa29dc56f0a75 0x157c02240038abe 0x14c62a38530808b 0x6da29fc5470a7d))) (q (q (w 0x11840af41b78876 0x1a7428885370aae 0x14de10e800a82bf 0x109e21384990855) (w 0xd82215c1ff0471 0x12841af45478952 0xe8425d85568aa3 0x157e26e84d90736)) (q (w 0xd3c04f80dd00ed 0xbc030409f843e 0xccc1978360805f 0x80c102851080c3) (w 0x14de10f853681bb 0x15be10b82af0c5d 0xbc22b8c3f10955 0xdc61b883730966))))) (q (q (q (q (w 0x1222b9c0350091 0x8ea0f8c1f703e2 0xd720fbc1770ad2 0x1c405845698942) (w 0x15040d5462f8206 0xfa421040038006 0x145429582e88357 0x192e26286428a83)) (q (w 0x145232cc44d090d 0x178a32dc28f0522 0xa5c27846b9850e 0x27235dc4c50772) (w 0x140c2e5452f8a5e 0xaf235fc5a90d7b 0x16fa360c111050a 0x11bc2e045078a0e))) (q (q (w 0x1b0e28085be88df 0x3e405c46c58b96 0x1b2608f82be8d8f 0xc62365c46d0631) (w 0x1b2c2e0447188e2 0x44608882bc8d9b 0x1922367c3f30829 0x47415f46498552)) (q (w 0x1b4e24784208da3 0x95a36ac1d10aa9 0x3be14282bd01de 0x13b2223c4470929) (w 0x12941af46d7876a 0x76236cc2db0826 0x2a104c2090416 0x532105c2190436)))) (q (q (q (w 0x62433141b5836a 0x1b6e15382490496 0xf061d183c107c1 0x51e0ee81470371) (w 0x6e60f081e309ed 0xa2c0eec1130579 0x386070826283c3 0x78e2c984bf0b35)) (q (w 0xdc236ec2e10015 0x10a21b8c095075e 0x84c36e46df87de 0x1a3e119868f042a) (w 0x2e2370c16d0015 0x23430246e3822e 0x1a2c24983688dcb 0xb7432e46e7812e))) (q (q (w 0xe961d2835c8cbb 0x2341af801901a5 0x1ba6247841c8033 0x17fa375c02705fd) (w 0xd2c1ad46ed8986 0x1bb626086ec8ddf 0x68a378c1170bd9 0x155a379c015003e)) (q (w 0x143411246f588b6 0x37403e82268a1b 0x1bde292851503b2 0xafa37cc39706b9) (w 0x4842ff46fb8242 0xaec15f81e10512 0x1bfe25e84da8dfb 0x124c1b547018732))))))) (q (q (q (q (q (q (w 0xe641ce85268927 0x1c16173836c8e07 0x12f42ff846503dd 0x150c26d84dd0976) (w 0x117c26c47078a46 0x15640f787098976 0x150c3838399073a 0xa2414585190a46)) (q (w 0x14402683d483df 0x1460aa8510809b 0xe6611284910809 0x9222a1c07f044d) (w 0x1c2e0c38707896a 0x864386c0310015 0x7440e6841e8e1f 0x1c46144851483a3))) (q (q (w 0xf4c02a80fd0a29 0xb4a389c1cf07ae 0x28c06a43238646 0x1c5e046800a8e2b) (w 0x152634e854905a5 0x1bd234ec4b50db5 0x144426c839b0742 0x20c24682030c9a)) (q (w 0x1936116822500fe 0x1a9236dc39b0dfd 0x17ea37ac39f0102 0x1bfe05384b706fa) (w 0x93a38cc0a10c11 0x7cc15380490146 0x12841b0424f83f2 0x1c760ff85ea8e37)))) (q (q (q (w 0x143623181590a19 0x1c7e25d845b09b1 0xbba123c61b048d 0x59400543038606) (w 0x12e434c461b82e2 0x67c02d81a28e43 0x34400a80d480b7 0x4d40e58512802b)) (q (w 0xae609082b904aa 0xaac165810109f1 0xee427841018092 0x1b860b186e08773) (w 0x13ba054c0a90c6d 0x93223ec28f08fa 0x1b4c1b54637830e 0x1c8e25283608da7))) (q (q (w 0x17f2338c2190ce1 0x114c25545fd8432 0x67c00b81a48e4b 0x60c15882488e4f) (w 0x67c02d81fa8563 0xd7419682e283f7 0x12a4119472986be 0x922395c34f0dc2)) (q (w 0x1762396c24d020e 0x1a22397c2cf05a2 0xf52344c43307d2 0x4841eb47318672) (w 0x242fe47338672 0x6ae21981aa8bfb 0xd74010806f0015 0xe40d1443386b6))))) (q (q (q (q (w 0x1adc024403980b6 0x10ec36f405b854e 0x197e21f865e8347 0x1ade15082170491) (w 0x68e0c384b50345 0xdaa36fc4990821 0x40c07046e98dd2 0xc9c1a040e184c6)) (q (w 0xc9e04b86e28207 0x8ca39ac2db06bd 0x1452045c08b02da 0xaec15f82830242) (w 0x27e043809e8243 0x1b2a237c46f0b05 0x11ac238473788d2 0x8740da446b8b06))) (q (q (w 0xac625882b0836b 0x10ca0dbc503036d 0xc5423c4433894a 0xfe40da447188e6) (w 0x13542288262836b 0xfdc0b081ae88a3 0x77c15a41af843a 0x77e3968249029a)) (q (w 0x13b215ac0450ad5 0x8b2239c4f103ae 0x564114447982b2 0x15ae04180dc89db) (w 0x6ba39cc1ff0d15 0x1a8c27841af8302 0x7ac0f685248d47 0xa3411b473b8a4e)))) (q (q (q (w 0xa0415d473d83fe 0x1d060f685fe8e7f 0x17ca3a1c1ed03dd 0x7b437d474586fa) (w 0xaf403382b88df7 0x131412b80130576 0x1aec2ef85e9050e 0x1542ff42b98402)) (q (w 0x1d1e25b86748d77 0xdb23a4c20f0465 0xd3c005474b812a 0x15ae2b5822c8e9b) (w 0xd9a3a7c1330a25 0x85c33a475185ce 0xb6c1b14675896e 0x11be23785c88ea7))) (q (q (w 0xd723aac37b0ba1 0x19a23abc35b0042 0xb341b146698c36 0xd2c3aa4407880e) (w 0x191e13f86468eab 0x1d660bb827f048d 0x2e23adc1cf0ded 0x85c255475d80f2)) (q (w 0xb741b1475f89a6 0xab610b82ac8ec3 0xc623b1c3f30955 0x85c12842df85be) (w 0x10dc2d74765855e 0x82c25547678b82 0x1da621d83ef08ae 0x82a3b5c4cf0ae1)))))) (q (q (q (q (q (w 0x1052393c1870e4e 0x195c212476d88d2 0x111436a4425885a 0x17c00f819c885b) (w 0x195e018801501a6 0x33236ac43b08ad 0x93439386f300be 0x1c9e0188187048e)) (q (w 0x9fc23d83af09f5 0xace159863c8edf 0x15ca3b8c4d105bd 0x15ce06880d7014a) (w 0xaf231cc16b0c71 0x48c024477384fe 0x93c0d247758252 0x61c1274777830e))) (q (q (w 0x1dee0c382468ef3 0x61c393820b0499 0x1dd40c486168e4f 0xdf400a820a8313) (w 0x1b541054617814e 0x6400546d5894e 0xb200cc0a706fa 0x2a17cc2fd05f2)) (q (w 0x34c046820b0c7e 0x244005463f8c12 0x5b439440898112 0xa1c2ed40918466) (w 0x15ae2b5822482db 0x150a3bec29103b9 0x4643984543840a 0x1cc60f682be8233)))) (q (q (q (w 0x108217ec2e705f9 0x122c24784f10eb2 0x14e40bc475986ce 0x6a40a6477f83b2) (w 0xb9c3a587588f03 0x1d661da874b886a 0xdc16d843f0615 0x10ec30d86328617)) (q (w 0x164639085908f07 0x1e1604280a101a5 0xfcc0ef825b0299 0x2a0efc17f0ce2) (w 0x23c119808b02c6 0x5bc3a6872884b7 0xc4047823302c6 0x1e1412d474d806e))) (q (q (w 0x14923a6c20f0e9a 0x1c0e38484db0e06 0xd7a1ccc1590731 0xb8a3c2c7290046) (w 0xcdc28c401d803a 0xcde23f85550ada 0xfdc2b6c21d0bed 0xdc61b884f08f0f)) (q (w 0x10aa1fcc3f90ad9 0x1e42ee456d8d46 0x3740a882248d47 0x76437d85248f13) (w 0x1a1621886848df7 0x20c18f81c10079 0x148406d80eb01da 0x15ac29485230a6a))))) (q (q (q (q (w 0xf61eb871300aa 0x242075c28d0579 0xd3c048c23302de 0xe92076c08f04b6) (w 0xfc43b6425b869a 0x8540428232863f 0x14c0418512810b 0x19409981cd021e)) (q (w 0x1cf415d82bd044e 0x7fc146868d0856 0x144e2538232874b 0x187c02981cd0e9d) (w 0x1bea0e6c2bb057a 0x234307452182a2 0x10ac03281cc8a6b 0x1d0437e41cd8026))) (q (q (w 0x1bf237dc1e10e12 0x89237ec1e10e76 0x3c37b471381ba 0x152c169473b809e) (w 0x1d06384874085a7 0xbec180843505d5 0xbee0f5874085d7 0x10d417384eb0845)) (q (w 0x13c17f44238e96 0xd406b42ff80aa 0xe637980388e83 0x122335c4b70cd5) (w 0x81411340ad815a 0x1d2e01a819c8de7 0x10bc2e7851f0ecd 0x76198801c8a3f)))) (q (q (q (w 0xab2198c3fd08dd 0x12c43b242ad8962 0xdde094837688df 0x19723a7c4b10ebd) (w 0x12d43bc465d870e 0x1c9e21d87268ebf 0x1da200cc34b0031 0x8640ef4765896a)) (q (w 0xf60e7803c83bf 0x1c9a159c4b10565 0x12d43bb4727896a 0x77e0b281de8ed3) (w 0x1622290c1570a41 0x12d431b458984da 0x12d40c382508c6f 0x16ec053857a84a3))) (q (q (w 0xdc01887288b77 0x1dde011800a8edb 0x1de6170808d06c5 0x1b62046c08d0ec1) (w 0x10fc29ac6270a6a 0xcbc0e346d985b6 0x1a2a00ec01d05c6 0xdc42b144938926)) (q (w 0x25c2494371898a 0x11141f5841c8927 0x119422f855887d7 0xc941c5842c8ab3) (w 0x8b2216c6550d4e 0x87c005468b829e 0x1b9a10fc7870bee 0x1e2428845f7876a)))))))) (q (q (q (q (q (q (q (w 0x1d8613785a28dcf 0x5f40a647878b06 0x1e2e23284dc8f13 0x18023c6c4b10ce1) (w 0x1b442ff4395872a 0x1b1a300c70905f6 0x14041e440f381e6 0x18d4236863a8a03)) (q (w 0x18d6157824888db 0xd02363c7370b81 0x17742cc46d18656 0x7fc10085928f1f) (w 0x1460ae80508f23 0x10aa3c9c1430441 0xccc23b4795812a 0x1e5e04085dc8667))) (q (q (w 0x179a16cc2d90631 0x47c15f81ed03de 0x191e269864683df 0xaf2381c6c10e05) (w 0x1662323c5a30c8e 0x191e08a86470d26 0xa24349c1eb0575 0x12f41dd83688513)) (q (w 0xe2c1b443bb8916 0x136c26c8559068e 0x14a428c855d0776 0xa2c2dc8347812e) (w 0xa2415f82bd03da 0xf3c27381150b32 0x172432385830777 0xafc3a185be8a53)))) (q (q (q (w 0x179c2df455d822a 0x157629485830aba 0x16d208ec11d0e61 0xa2c0884347868e) (w 0x4740f783468223 0x17b20f7c1110512 0x94c14f834781fa 0x78c38145b589ce)) (q (w 0x7b408f85b50b26 0x165c2f386c903d6 0x1724294855d0afe 0x4cc01d81c483c7) (w 0x18042ac823b0276 0x146436d820903b2 0x2e4006807b0a4a 0x444144811d0176))) (q (q (w 0xf0c3068095022a 0x1202006c3790696 0x34285403b856a 0x362c181e3056e) (w 0x3427383bb03dd 0x1d72006c5990b06 0x10d4210407b812a 0x6fc2ea40bb85ce)) (q (w 0x95407782bb0396 0x1682077c4bf09b2 0x1dc425541118c0e 0x199a09dc3610ed6) (w 0x3f435d41bf88c6 0x1bc41eb831d0976 0x73c36d84dd09b6 0x71608f839f0d92))))) (q (q (q (q (w 0xda41b3809b0a81 0x9540e984ee8397 0x83c2f241d3852a 0x7be391841483c7) (w 0xa5c12b80f709e1 0x9540bb878081ef 0xc4211dc207046e 0x136426d832507d6)) (q (w 0xa56258863484ab 0xaea14bc2170e0d 0x12e434f84ef085a 0x1e42488406856b) (w 0x12aa15dc22d044a 0x1dbc1b6431d89aa 0x25e04b84930dd2 0xda60a781590c45))) (q (q (w 0xdc2193c081064d 0xcd412643718526 0x1bda19ac4a9068a 0x96c18c43458026) (w 0xb6c34584148777 0x101e16b831887d7 0x10b6267872509ed 0x112c09a80670005)) (q (w 0x4c329825709de 0x144c20a400383a6 0x18fa033c2e102e6 0xdc1be84b7014e) (w 0x5ce1f78676826b 0x1bca225c38d0929 0x9fc215407d80fa 0x10d417380968857)))) (q (q (q (w 0x8b439d80bc812f 0xafc148828f0406 0x45404085e3044e 0x5fc3a582b2851f) (w 0x7142ed44938432 0x13562fe8088838b 0xf2273c2150c05 0xf61cf85430db6)) (q (w 0x3e4027800f0eb5 0x2e405e82bd057e 0x89c101822d023e 0xb6c1c38534809f) (w 0xd2c1be835c8173 0x13c61c386d8823f 0x155a1c0c3810d59 0xe1c185450b80a2))) (q (q (w 0x1dd4062861c8617 0x144e0b28620818b 0xd4e1a9835901ad 0x13e2001c4c50005) (w 0x12c426382a90a06 0xe0430e877486b3 0xa1c0c037014e 0xe6c3524003850e)) (q (w 0x8b4101815d0bb2 0x116c230807d044e 0x3c415e45298102 0xbc620c82f081e3) (w 0xbca220c4190881 0xfbc2e342f38832 0xfd61fa85c687df 0x173a1fdc41907f5)))))) (q (q (q (q (q (w 0x106424245358832 0x10a621485c6890b 0x121a213c4270b8d 0x12d42e344878832) (w 0x10f621e85c6896b 0x171a21dc43b0b8d 0x12b42e344b38966 0x61e0c385c6895b)) (q (w 0x171a1fbc3f70b8d 0x6042e342ed85da 0x6160c285c68303 0x171a2a0c62d0b8d) (w 0x10e42e341b7836e 0x157633085c68873 0x171a2bfc69d0b8d 0x18ec2e345978c66))) (q (q (w 0x6be0d785c68b6b 0x171a2e7c6690b8d 0x1c9c2e34425884a 0x179e3b485c68bcb) (w 0x171a2f6c7650b8d 0x1dec2e341898312 0x180e36a85c68c03 0x171a2fac5f50b8d)) (q (w 0x1e0c2e3460d8ebe 0x68e0d185c68c43 0x171a311c70b0b8d 0x9442e3462d8c6e) (w 0x87e10f85c684a3 0x1962236c46d0b8d 0x5cc2e344198832 0xa5e14b85c682e7)))) (q (q (q (w 0x1b8a2e3c26b0019 0xa0c34946338102 0x54411386c1068a 0xc62141c201044a) (w 0xb54241831f0636 0xa0a16ac5c1059a 0x1c4156411d823a 0x1c407082ac80e3)) (q (w 0x1c610b84d304c2 0x1c42b781470d6d 0x99c25884770626 0x1c4228414784d2) (w 0x16a410b8147062e 0x4b430982ca80e3 0x13d41e487970af2 0x163c2cc82a3095e))) (q (q (w 0x15c42d185a904ca 0x134c082839500ea 0x137203ac5a304be 0x14142df8105873e) (w 0x113403a84fb028f 0x11c4151807108b2 0x168c13485c904ce 0x1fc37340758b52)) (q (w 0x1a342ee855f02ae 0xccc03a845084bf 0x11c41c283c10ba2 0x51c24d849d04ce) (w 0x116408285bf025a 0x163c2e487970af2 0x1c42cc826504d2 0x1d62d485a30546))))) (q (q (q (q (w 0x7cc03083410d55 0x19942ee82cb00f2 0x16fc096838500ea 0x1e5c2bc8147020a) (w 0x1c42cc84590936 0x1724132858f0546 0x1d62d485a304d2 0xccc23b832b07cd)) (q (w 0x16fc226812d070a 0x51c082857909ee 0x99c26984590f2e 0x166403a82690b92) (w 0x9942c782a300e2 0x172a038c5a90b46 0x1e5c2c740758caa 0x51e0fc84fc820b))) (q (q (w 0x6ce10e81b30f11 0x91a078c0f10399 0xb1430981cd8146 0x98615382ca843b) (w 0x43e142810f0579 0x1a843bb834f043d 0x10ec0b985b50aba 0x87e1fa84ad08d2)) (q (w 0xa0e09a82f10dfd 0x12aa162c0790905 0xc6e1fb84b50432 0x1dd402b805d09f9) (w 0x93c15282a70c82 0x18f202bc17f0ce2 0x138c16542a5854e 0x17b41a785ce863f)))) (q (q (q (w 0x52c124432b830e 0x10ec2da414b8932 0xfbc255433388d2 0xd2c043835e868b) (w 0x5940b882f30016 0xe5616d86d90616 0xc321e0c683023d 0x1202196c32d0652)) (q (w 0x85c14a41d783ae 0x199a14ac42102ee 0x113623181590862 0x10f621e80370bcd) (w 0x332228c0370c11 0xddc3ba82a70d22 0x69a238c20f0c3a 0x8440764477806a))) (q (q (w 0x13d6094874089a7 0x13ee10981630465 0xad227ec4b50d6d 0x14a426c42b5851a) (w 0x15760408227091a 0xab20e3c66f038d 0x3c411c42ad8142 0x3c60ff868d044e)) (q (w 0x1dd40c186730c39 0x2400380928473 0xb6c1c3860e8adf 0x179e149823a8ae3) (w 0xee2285c50b0621 0x11cc14e43b981e6 0x14bc1da8643009a 0x1234101800f0772))))))) (q (q (q (q (q (q (w 0x89c05e822d0bba 0x18cc33f8081022e 0xe1c1ca40bd80fa 0xa760b58172822f) (w 0xe5625982ed0851 0x16fa1c1c3830b7d 0xea42df43b98a0a 0xe161c285be8753)) (q (w 0x16fa1ecc3d90b7d 0xf0c2df43a7874e 0xf161e285be8787 0x16fa19ec33d0b7d) (w 0xf6c2df43dd87ba 0xe261c485be87b7 0x16fa1bfc37f0b7d 0x4b42df437986f2))) (q (q (w 0xe8e1d185be825b 0x16fa1dfc3bf0b7d 0x4942df4127824e 0x4be09785be824b) (w 0x16fa095c12b0b7d 0xf842df43e787ce 0xf8e1f185be87c3 0x16fa1efc3df0b7d)) (q (w 0xf3c1e443e587ca 0xf2e1e783ca8793 0xd0a19fc3cf067d 0xf3c1d64343879e) (w 0xf3e1e78508875b 0x51a046c3870119 0x131407b41478252 0x74e26281d281ef)))) (q (q (q (w 0x6061fb81810729 0x96c1ae83cb0751 0xd7c1e483848797 0x4b406843f78906) (w 0x2160b7808488e7 0x188c0c382c1033d 0x120e107843b02de 0xb7c250860506c1)) (q (w 0xeaa282c4c90996 0x14142bc45098992 0x1e4411445058a12 0x128c049806f049a) (w 0x53c03c84cd092e 0xb7c25083610b1e 0x13241d584c90996 0x1bc059850480df))) (q (q (w 0x5c40b2818d02de 0x1bc26f841480df 0x132426582df093e 0x1bc365840e80df) (w 0x132426582df093e 0x125c25182a480df 0x8a60c385f48127 0x1742152c4af0ed5)) (q (w 0xc42207c34d0746 0x11fa188c325088a 0x12d411443258ace 0x125403582268453) (w 0x111602883ff040a 0x1a240bb86eb0339 0x14c077447f85ce 0x81c140873f057a))))) (q (q (q (q (w 0x3be231864e80a7 0x49e093812f0091 0x4be25982ed0725 0x772103c3c306dd) (w 0x2641b541dd850a 0x1c7c24584bd0e5e 0xfa4231840109b2 0x101204cc2e70862)) (q (w 0xf0a142c15b05a2 0x3c21b7c3af0bf2 0x28431040f18502 0xea427243938bca) (w 0x1e1434c8384875f 0x1afc2e6443185ea 0xa9c358805a892f 0x186c0fd405b896e))) (q (q (w 0x1cb41a781db03e2 0x8a421d832b0c06 0x76e25a81870bda 0x142a0fdc43f0c4d) (w 0x118422d86db0a86 0xc8439785488657 0x89c20084dd00fe 0x123424484bb097a)) (q (w 0x61c27e44c989b2 0xba429583248997 0x13cc24584c106ce 0x1552174c3b50c86) (w 0xba402683010642 0x11ec1728427085e 0x106c19b83d102ee 0x8dc0ea848b06ce)))) (q (q (q (w 0x13042e9809b0ca2 0xed432184c309e6 0xb4000817a809b 0x146c29e83210602) (w 0x148c02281cb0dda 0xcdc21783d1009a 0x754172841b084e 0x11ec11b836702ee)) (q (w 0x26c24584c30982 0x174c32184f30ca2 0x35a000c5f7076a 0x16a2016c037070e) (w 0xa342d1804d84d2 0x10420e5c0010526 0x254069423787de 0xba60f9877485cb))) (q (q (w 0x1692180c1cb0b21 0xa4c14685ab04ca 0xc0439081cb0002 0x72c193857a8603) (w 0x16c2192c7210602 0x170c28a84f10232 0x53c2f581510a22 0x8942c2807f0106)) (q (w 0x16ac2d28267044e 0xa6c149828d076a 0x7fc0e580010532 0x46639083250602) (w 0x17c214cc3890d65 0x14d214dc3850752 0x1b940d78301822e 0xc1c18c4325819e)))))) (q (q (q (q (q (w 0xfd4219812f05da 0xe540bb8696825f 0xd2c2a08095025e 0x10bc29a87670302) (w 0x15e2097c76706f6 0x1d9c1c38383064e 0xd7a0c0c12f0b72 0x12a429b82dd0d46)) (q (w 0x2c4083826285db 0xc6419281b10c5e 0xfc1a183a307ba 0xcb4012830d0aa2) (w 0x10bc002808d05ba 0x187c04d8710804b 0x614024804b0d2e 0x27c0f881a102ee))) (q (q (w 0x14417680250016 0x89403c807f029e 0x1e5c2bc80370bba 0x160c0ff8235035e) (w 0x1d9c29a842f0b82 0x960c0812f0b72 0x7a40868795019d 0xfc33d81a0807f)) (q (w 0xa0421781ff006e 0x177c0a785e900f2 0xfc39c8578807f 0x60401285a30502) (w 0x963b3812f0b72 0x132201fc0f10f0d 0x1460aa815d0656 0x9401f85c9044a)))) (q (q (q (w 0x2a012c1ff0b82 0xe1409885f10ef2 0x157c1cb839f0a22 0xdbc3a2403f89ba) (w 0x107c2dc8311095e 0x10d409c81330176 0x116414e82f10db6 0x13c42d783fd0b06)) (q (w 0x1e5c2bc803f029e 0xfe01283fd08ce 0xfc04dc26f0b91 0x1cf42e5403f8b06) (w 0x1fc233803f0266 0x4e009802507fa 0x4c012c0f10b45 0x4e0ff868d044e))) (q (q (w 0x10d41f882d90b5d 0x1cdc11b8411082e 0x7ac28a403f885e 0x11e43c340b183da) (w 0x2c409040cf8bd2 0x177c0ee81510a22 0x88c0de827c821b 0x48600982b709ae)) (q (w 0x1c640b481610015 0x10bc18080370b2e 0x146028864c825f 0x1442e0816b09e1) (w 0x4842cc8583025e 0xc2c1798392825f 0xa5a099c037026a 0x172c0c385a3055e))))) (q (q (q (q (w 0x1aa4315844d0bae 0x166409781330b82 0x143402841218242 0x14609085c10ece) (w 0x76c0bf82e70669 0x14c2d1412f8936 0x12209ac165036a 0x5f40fb812b024a)) (q (w 0x4bc2cc81ff026a 0x47c00582df0b72 0xd8c2b4835d0c22 0xe1415b87790be2) (w 0x49602881210b5e 0x1fc23286db0bb1 0x89c12f815702a2 0x110c00981ff0d1a))) (q (q (w 0x76c22a8228826b 0x122414a85a28273 0x1a9c26d86290b96 0x10d414185b905ce) (w 0xc6409a85990272 0xadc1cb83a70746 0x4d602881210b5e 0x1c2409cc1570bb1)) (q (w 0xe6c2468255045a 0x89c21a82e70742 0xbbc0d186a50a86 0x8640bf866b0b72) (w 0x1e3c09883fd0b5e 0x17c4092800b00f2 0x4841c281350ef2 0x14cc06d405180a2)))) (q (q (q (w 0x3a40bc80f90a72 0x3c008841f016a 0x7442f186db0622 0x13640e186a508ce) (w 0x1e5c2ae8115057e 0x8b409b867f00fa 0x2041138491091a 0xc641d385d08023)) (q (w 0x103c0fd84a507e2 0x4421a85af0706 0x1704040822d029e 0x4602885790aba) (w 0x70c05a800f08cd 0x94426c80950a52 0x166409b81fd091a 0x1f4116822704fe))) (q (q (w 0x442f182bf0f2e 0x1442bc8081022a 0x5c417081ee801f 0xd2c25782068023) (w 0x16e203ec37900a3 0xd1c01e40b585fa 0x136c15f85db097e 0x3e007839f0236)) (q (w 0x61a01ec32b09b9 0x16e42d7819d08fe 0x2c00c865d0062 0x15415984a90436) (w 0x53c28f84930096 0x177c2bc85cb0baa 0x166433f82b9021e 0x19e40e781e90026))))))))) (q (q (q (q (q (q (q (q (w 0x160c3b085c10bb6 0xc8a00cc00f0b92 0xe6420185b90d12 0x153428f86750c46) (w 0x9fc28b85790efe 0x20c04081e9039e 0x11e40ac86790bb6 0x12440fe86810b46)) (q (w 0x16642f582050406 0x662e080190e3a 0x1d541d584690cbd 0x9202ac5b905b6) (w 0x12ac22b85990a6e 0x10d41f784b30bda 0x16e41a580550b5e 0x3c2e4801900de))) (q (q (w 0xd3409d4025885e 0x87c01f85370756 0x172c0a785a3095a 0x72c346807901e2) (w 0x68c22b85990f1e 0xbd421a82ef07de 0x10bc00c800f0b92 0x8b2012c02506ca)) (q (w 0x16d40a786cd058a 0xb6c1fe84390666 0x13e040804e807f 0x13c2bc8301007d) (w 0x172421780250b5e 0x1662012c019001e 0x2e40a7868d0266 0x1df42e5403f8032)))) (q (q (q (w 0x16642d180b1055a 0x177c2b585830016 0x5ac0b881650d1a 0x15633c8019029e) (w 0x188c3bf80bb0b71 0x124410180830cea 0x8b42cc85a303fa 0x73c34685df044a)) (q (w 0x150c2ed827f0cf2 0x124c38681a680df 0x7842e58599055a 0x434058865b0b46) (w 0x7b40a881570a22 0x150c33c81e90bb6 0xfc2d7806f00aa 0x129c23b863c807f))) (q (q (w 0xcc431c85990dbe 0x15401f85830026 0x7a400c800f0b92 0xfe2ed827f0cf2) (w 0x68c0bd86970b31 0x89c17c806505ce 0x55c28880dd05aa 0x152c1fe814f02a2)) (q (w 0x16e202ac53b0192 0xa0c07c80fd0e0a 0x7840898599057a 0x17a403c805480cb) (w 0x16e43ac829f0bbe 0x3c2e482350506 0x2c40f681eb05e2 0x10ec21f85af00ca))))) (q (q (q (q (w 0x15e40128019007e 0x1fc2904055809e 0x7ac2cc878f0d1a 0x10ec21f85af00ca) (w 0x13c2bc8019007e 0x1bc02a85da80df 0xbfc2ea40558cf2 0xa0c2dc806505ce)) (q (w 0x73c21f843b0b5e 0x4c2cc86790bb6 0x13c2bc803f00aa 0x1b12009c019004a) (w 0x15a423583af0006 0x177c2f4807904b6 0x172400983a90402 0x3c2e48761001e))) (q (q (w 0xe00983850b06 0x662c1800f0135 0xc012c67f0af1 0xc00c85a28007) (w 0xea40ac82ba8007 0x3c2e480030026 0x55c3bf401988b2 0x81423e80bb045a)) (q (w 0x89c24684910406 0x1d3c25b85cb0b72 0x1e3c0018235096a 0x1e420585370956) (w 0x96c2d7835b0eae 0x1704363840f069a 0x133400983a90032 0xa7a00cc00f0b92)))) (q (q (q (w 0x17740f581ed01e6 0x204147852d0bc6 0xc00983850af2 0x16bc3bf80ba807f) (w 0x55c0b9813308fa 0x33c11685c1029e 0x15e424684910406 0xc2a1828f044e)) (q (w 0xfc00c83af0d8a 0x3c2e485a3099a 0xa62027c5990026 0x1d9c28f862300be) (w 0x17040ac83990c0e 0x2a02ac0030026 0xb3402a877903be 0xd8c2bc849b069e))) (q (q (w 0x13c03c808106ba 0xebc36183a9056e 0x4c266803f0032 0x166410b800f0b92) (w 0x101c178404f8b46 0xdcc18d83f9077e 0x133437f80a70dca 0xd2c1ae84b70dde)) (q (w 0xa3c2bc40558752 0x166402785b900aa 0xfc00c83af0d8a 0x3c2e485a3099a) (w 0xebc36283a50026 0x168c266803f0032 0x6600785c90026 0x474001403f81e2)))))) (q (q (q (q (q (w 0xea41e0404f8032 0x64100800f0b92 0x156009804f0af2 0x15c4363807907d5) (w 0xe141fe8753081e 0x170202fc3a9011a 0x64001805f0d02 0x1724009804f0af2)) (q (w 0x4bc005405f801e 0x15a42f585c10ef2 0x16bc113807906ba 0xa6c02a85b900be) (w 0x16640278579070a 0xc00c8201007e 0x3c2e480130752 0x17406b4003856e))) (q (q (w 0x2b2007c3630206 0x188c177803503ca 0xe4c11485e50c06 0x4e3b384350346) (w 0x19ac05381890c2d 0x8fc0664019830e 0x1e142a380c5063e 0x5a42c181bf0b92)) (q (w 0x6740a78777003e 0x86c10c800b0062 0x170430681870952 0x4c00c82ef0346) (w 0xe1427a40138b5e 0x10940a2800b003e 0x131432584ef08f6 0xd405085cb033a)))) (q (q (q (w 0x15fc126827f0552 0x642dc80130c46 0x61c265860d0b46 0xd41304013896a) (w 0x4a00cc19d0472 0x86c3874013887a 0x182c27685c0807f 0x83c2c781fd056e)) (q (w 0x129c10580210826 0x1e424e824f0322 0x48c01f80a3019a 0x84105404f8c26) (w 0x86410d87168043 0x67411c8241019a 0xe1201fc03f009e 0xf22027c649079e))) (q (q (w 0x15625584ff069a 0x133c26880610631 0xe141e780550942 0x6740c182450832) (w 0x13c05180c70182 0xb2400984e10812 0x15601f82c30e8e 0xb9c05d848f06d5)) (q (w 0x46008800a80bb 0x13fa02fc3910791 0x127c1f883cf090e 0xd4c20a805f063e) (w 0x60c12283850022 0x31c060819d0a26 0x31400980a10146 0xfc16187470592))))) (q (q (q (q (w 0xd5c066401180aa 0x92c123850f0326 0xb0c06280550022 0x13840274011807e) (w 0x31c31e86df009f 0xfc00881a7006a 0xeb2008c2c30592 0x13a02ac07701be)) (q (w 0xc540e3404f807e 0x10602480550082 0xb8c00e83150375 0x27c13d804106c2) (w 0x2d42d7401d8092 0xc7c1b08535059a 0x9c018800b003a 0x31423880cd06ee))) (q (q (w 0x18743a382c90026 0xfc125849b0c32 0x1b941c282c3048e 0x4402782c30c32) (w 0x31c22081a6803b 0xb240098011003a 0x1d642834011870e 0xd7200ec5af0b92)) (q (w 0x126c00e85bb063e 0x1562013c2b7092e 0x5e42eb838b0a7e 0x161c36984db06da) (w 0x5342d381ad097e 0x2c17381310366 0x1060e485bd0b66 0x126c25c86f909b5)))) (q (q (q (w 0x2cc00880270082 0x8e405f80a30092 0x126412380950142 0xd415982a70c7a) (w 0x10bc0ce80370062 0xfc335821d033e 0x342013c2350026 0x1063ba84f50cc6)) (q (w 0x44020817f0dc9 0x184a008c0270306 0xaa433240278e2a 0xfe008803f0566) (w 0x8e2013c0270595 0xfc2e5404185d2 0x4c3ac85ae807f 0x1994024403f807e))) (q (q (w 0x732027c0a30486 0x6402ac6130582 0x4402740198022 0x352027c0190306) (w 0x10401f8037070e 0xe2406a403f809e 0x63c1304065806e 0x640208011006a)) (q (w 0x35401f83848023 0x46020804f0022 0x442dc82830025 0xd415382468023) (w 0x33200cc0110316 0x4a01fc61d0eea 0x21c01f40418882 0x594020404f8142))))))) (q (q (q (q (q (q (w 0x5c4020406f8022 0x44027806f0016 0x4b41c280d68083 0xc24194834280df) (w 0xe1c046806f09ea 0x8e1798023003e 0xa9c024848503cd 0xee41e68147062e)) (q (w 0xd4c1f383df0086 0x1de009812d0e2a 0x181c088822b0b19 0xa9c01383cf04d2) (w 0xb403c8043028e 0x1d340098011029e 0x131436b4043870e 0x181c2e285b70b42))) (q (q (w 0x11ec242831701c2 0x24c153861d03ce 0x53c02181290eea 0x1c641c080130022) (w 0x10c154878c8087 0xb5c0a0816100ee 0xb343bb820b060a 0xe04008818d032e)) (q (w 0x10e38c8387087e 0x12c403bc6710015 0x1a5403b40878552 0xcf4153802707b6) (w 0xe1c1848719025a 0x9e009838105e6 0x2c19486950ce1 0x1a5203bc2a70686)))) (q (q (q (w 0x199433883cf09c6 0x163c11585a2811b 0x2341508011029e 0x2c27a80790e9a) (w 0xc24013808700ee 0x8c1c387190086 0x44020838105e6 0x184c32040238026)) (q (w 0xe1c01987150016 0xbcc02786150eea 0x2a013c0130506 0x1543204033809e) (w 0x72020c011027e 0x16042d685b30c56 0x13fa00ec5b900ba 0xca41e484870e36))) (q (q (w 0x7419f8313062a 0x5dc12182450cca 0x184c02481a5005e 0xfc03780950146) (w 0x5c400f801b02d2 0x13c01387770066 0x1dd400880130506 0x4e01180410c2a)) (q (w 0x6405080170015 0x1e1200bc0110026 0x66402b849b018e 0x2fc008801702ca) (w 0x4600980370032 0x1802009c1fd044d 0x5e2dc80a70506 0x195c095823d01fd))))) (q (q (q (q (w 0x5c25b80a7002a 0x35200ac5b906fe 0x1ad200cc0350256 0x124032810b05e2) (w 0x60c0c3801901fe 0xdfc00a820b0cd6 0x5c2dc84b7014e 0x5e2f085a2802b)) (q (w 0x66324810906b1 0x2ac216850109fd 0x114c07184e70486 0x9b425583fb062e) (w 0xd3c10784b1098e 0xee409382ca8037 0x7e1c28472803b 0x7ea011c3f50639))) (q (q (w 0x23c26a402787e6 0x126c10786e10466 0x1512017c34b069e 0x2bc0d18109090e) (w 0x6cc237834b05de 0x5fc0da874f03f6 0xce00483f302ca 0x5e201fc14f046d)) (q (w 0x10620e842103aa 0x72021c3790ddd 0x8643b1401d8c26 0x12ec25e85568093) (w 0x3e00783e6809f 0xd7202ac449088d 0x15b202bc34b06f2 0x112c2ab405d8966)))) (q (q (q (w 0x894353844507fe 0x12e432a845b08c2 0x1be26285e680cb 0x100420281c3057d) (w 0x1de08d83e9086e 0x1141b580fb0ea1 0x1043bf853d0692 0x116173841d03aa)) (q (w 0x764104834900a9 0x1141db86fd0a4a 0xb9c20e81d50762 0xf5417b8040810f) (w 0xf52046c0fd0516 0x1ccc19c80938716 0x159c32d84808137 0x125409e81aa813f))) (q (q (w 0xf541c7838d05ee 0xfa41d9808d07a6 0x4f4020408d886e 0xe3417b84950356) (w 0x13a414683d307aa 0x14ec046803b09d6 0x26c18783e9013e 0x1dc15e803b886e)) (q (w 0x4f41048178811b 0x24e04983d68137 0x164a04fc2f70839 0x13ac1de40a38b12) (w 0x107c17b808d07aa 0x46c03b81ab0d12 0x7b40f585190ac2 0x2361f484370cf2)))))) (q (q (q (q (q (w 0x154035806d01d1 0xef41ea82f7083a 0x5e42888087051a 0x117432781530382) (w 0x14642b082cf0bfe 0x149408d808d0136 0x7ac0f685150a76 0x10dc03b82d10cf2)) (q (w 0xec04f406d87d2 0xee21b83e90126 0x1a403580550a4d 0x5e43bf80e90a72) (w 0x75a02ac1530382 0x193c22e85270aca 0xbdc0d5841d00aa 0x78407e80f507aa))) (q (q (w 0xfa401d806d0efa 0x10dc03b82d1059e 0xee33c81eb0236 0x176a02ac0a30b35) (w 0x10dc142403b8076 0x1ae1bc857680d3 0x83c33880890121 0x1de0ac871280db)) (q (w 0x1b42be85750cb6 0x12dc1a585f30786 0x9fc00a857700d6 0x1ae14685ca802b) (w 0x18ac143807700a9 0x156035859d0cb6 0x167a028c37f00a1 0x1c74140858b09a6)))) (q (q (q (w 0x1540288595070a 0x5617880150af2 0x1724028c26d0b1d 0x1ec02b40558006) (w 0x169425b83a90bf6 0xbc41bc80550b26 0xec17a862b050e 0xbc403e806b0b96)) (q (w 0x542dc803b05ea 0x1a415f82bd03da 0x5601d83e905ea 0x199c0a980990089) (w 0xafc0f685c908c6 0x10dc1f480690d12 0x19fc2d14015802a 0x1561338582808b))) (q (q (w 0x1e2a00ec3c50039 0x1c0414486fb073a 0x4b41dc82ca80af 0x1af408c850680d3) (w 0x12e40ff825680d7 0x131c1a2406d8526 0xb9c3424077895a 0x10b41a583c880f7)) (q (w 0x13e427b8487062e 0xf4326407d898e 0x2a01ec44d073e 0xdf41a585f10eae) (w 0x11c0918572810f 0x5bc1088232811b 0x24e38e85828123 0x168a02bc0570b31))))) (q (q (q (q (w 0x1aa432a40998bd2 0x16a435c85a28137 0x78c0248088813f 0x10c2fe4049805e) (w 0x11d4030832f0112 0xbc255844f0092 0x1b1426384b10c62 0x27c10783a90b96)) (q (w 0x2cc2d480030b1e 0x1a1c2cc404384f2 0x10e2d485a30086 0xd741d480530b91) (w 0x23c3a6872b0b32 0xc2c785a3070a 0x1dcc0a540618b52 0x27e001858f041e))) (q (q (w 0xa1c33884b10b95 0x1d2404485e304fe 0x59c2e480530b32 0x1842bc804304ee) (w 0x16a4001858f0b46 0x14e0b685ca8087 0x1862d480430b46 0x15e426381c50b91)) (q (w 0x1d24258808f0092 0x126001858f02de 0x18402485e10b31 0x1262d480430b46) (w 0x160c050803b0c59 0xe1c0b386e10b5e 0x83c047874d0e92 0x92201dc0030b1e)))) (q (q (q (w 0x178c13f86230036 0x83c3a486e10152 0x6e25880030b1e 0x12ac00d809f0111) (w 0x83c25884c7005e 0x172402980030b1e 0x46c01d8579038a 0x5c2cc401b8b82)) (q (w 0x10c2d180490036 0x1a6c2e440178b52 0xac400e86ae8037 0x19fc2c7401d8552) (w 0x442bc85a3041e 0xee400e402f802e 0xee139801a803b 0x5a021c2730b1d))) (q (q (w 0x3a024c5a30076 0x4b41c283a90a0e 0x18a4073806c80a7 0x7d416582ab0b96) (w 0x13d411185a304f6 0xb402985c9070a 0x1e40408579025a 0x172a016c0170bba)) (q (w 0x25401683b90ac6 0x1e40408579003e 0x7e2d180170bba 0x151a016c16f0d1d) (w 0x8cc1ec82150dba 0x14e0b784fb005a 0x22411783f30475 0x18ac2e0816f00a6)))))))) (q (q (q (q (q (q (q (w 0x12fc1dc85cb0526 0x160c2d182730b92 0x5c00f858f04e2 0xf8c368841480a7) (w 0xd02030c35506ae 0x1841f083e5074e 0xb2c30981f9078a 0x49c02c862480c3)) (q (w 0x9fc11d4059858e 0x1bc2e5805900c2 0x224117802707e6 0x5c13985c9097e) (w 0x163c0b780530b46 0x25c03a4059803e 0x115c033843b08b2 0x15e42d785b90016))) (q (q (w 0xe0c1bc84a7042a 0x13ec0168233070a 0x9cc2e4816f00b2 0x14c00b801f0b1e) (w 0x172435484d8805b 0x160c01685a3097e 0x163c13985c904e2 0x160a00fc017003e)) (q (w 0x9c016c5c90136 0x15bc139816304e2 0x163a013c0170022 0x172c01380890132) (w 0x5c00f8599003a 0x18a42e4402780f2 0x841ad83970752 0x168c1c180270952)))) (q (q (q (w 0xcea010c01f0b32 0x16e4175805b0096 0x10428b82e70052 0x120c0988491041a) (w 0x156c2a785590a7e 0xe841cd87090a4e 0x1b3c16684c509b6 0x116413885830d52)) (q (w 0x5fc01c842f0caa 0x172c2d180110af2 0x22411882730b92 0xbc00e80990b1e) (w 0x1e401080170b5e 0x2da013c01f0b32 0x364072802b013a 0x9642ff81790846))) (q (q (w 0x9c07b81d30ca6 0x154c298853f0352 0x1c2435485590906 0x136c1cd83a10caa) (w 0x17242c1813102fe 0x9cc13880890462 0x172c26280990b1e 0x842d7802f003a)) (q (w 0x442bc85a300f2 0x8600b801f0b32 0x5c00880450af1 0x9c40f1802c804f) (w 0x84013858f04e6 0x7c2cc801d0b96 0x7c2cc802f002e 0x8601d8220803f))))) (q (q (q (q (w 0xbc00f80170b46 0xdc3228092804f 0x52400b867f0af2 0x1664109858f0b46) (w 0x50c0fd85c1005e 0x1142c74029894e 0xae0148027042a 0x1cc01584510af1)) (q (w 0x5d2013c029004e 0x6740d283f7081a 0xaac0dc827509f2 0x16e408c806b0b96) (w 0x1dd4091837d03e6 0x128c24e80cd01a6 0x5c37283770952 0x166434d85c9000a))) (q (q (w 0x168c00f8215005e 0xf1c39b84108053 0x129c30981950336 0x32c02f835c8057) (w 0x12a408082cb008e 0x128c24e82ab09f2 0x10a403d85c0805b 0xb40cd818f0056)) (q (w 0xaac27c84f708f6 0x46403582ef0b96 0x128c24e84a706ca 0x166434d85c9002e) (w 0x7c01385af005e 0xbc40db402b8b46 0xdcc1d587290796 0x21c1be808d06ea)))) (q (q (q (w 0x1724014802b0b72 0x12742d180050d36 0xddc00f80270952 0x168c01080170dca) (w 0x1600b801f005e 0x184c09186830199 0x1a0c2c74029833a 0xae0fe80050426)) (q (w 0x13dc2e084190821 0x1ac2e5871d0556 0xc0c2dc84290232 0x66c09180d106fa) (w 0xadc30981f30c16 0x1724251849d094e 0x168c01480350d36 0x5240a182130b1e))) (q (q (w 0x7f40178599000a 0xe60158017003e 0x464035802d0b95 0xbc42e7402d8b72) (w 0xb41be83750e52 0xa401a802b0072 0x50c2c7869b0b92 0x2400382130292)) (q (w 0x12740fe85a3000a 0x9c01785990952 0xc7a002c017003e 0x1cdc208819b0856) (w 0x163c34d85c904b6 0x1ca41ae82130286 0x30c01880c70016 0x12a425385a3017e)))))) (q (q (q (q (q (w 0x7c013802f0b32 0x140398095002e 0x6740a48020800f 0x5c00f802f0b46) (w 0x1e003800500e6 0x2601786e10f25 0x172c27c86bd0035 0x42408385b90232)) (q (w 0x168c0038613014a 0xbc2cc84a3093a 0x1cc0048017003e 0x10c2d18025000a) (w 0x5c2d1869b0b92 0x12400f4005803e 0x11b41a883ba800f 0x170403b843b036e))) (q (q (w 0x140c13a85830d02 0x53c0028017098e 0x1c2c785a30bbe 0xd2c1be805c8013) (w 0x131414980010b72 0x172403c80090b96 0x80400f869b044e 0x26003858f0b46)) (q (w 0x804004867d0af1 0x26003858f0b46 0xd2c08f82a50755 0x10d417c82e70b72) (w 0x153428e85af05aa 0x170428b81d909e2 0x1fc041814f02a2 0x17742ef868100f2)))) (q (q (q (w 0x1c2c780050b46 0x5c2bc82750b06 0x1db417285628043 0xd2c1be83710e6a) (w 0x411385b900f2 0x7c01085cb0526 0x1c2c785a30402 0x168c00d80090af2)) (q (w 0x163c2d1867f003e 0x1f43114001800e 0xaa425882b10032 0x2f42e485cb0d7e) (w 0x166400885790dea 0x14003858f0002 0x600b82b7003e 0x134000800300a1))) (q (q (w 0x13400040058002 0x2601985c6800f 0xbec00bc26b0b05 0x1b6c35382910742) (w 0x6400485ca8033 0x2cc00082bf057a 0x172a004c0050b92 0x78c2cc800d01d6)) (q (w 0x4004808904d6 0x16a2004c0050b92 0x4004800d84ca 0x8b436d81388013) (w 0x814101846508be 0x1e3a00cc2270caa 0xc2d48081003a 0x6c00c85ca8037))))) (q (q (q (q (w 0x17242c780810dea 0x163c0408013000a 0xc13385a88027 0x662c180010b1e) (w 0x45400640138026 0x2600080130012 0xb4a006c2650001 0x10042af84dd0642)) (q (w 0x3bc00a86a902b6 0x16a408a826b0b06 0x142e48001001a 0x242e083e90a6a) (w 0x20423c80548027 0xc2d480090b82 0x2600080130b1e 0xe141ae83ed0bdd))) (q (q (w 0x1a9c39083970742 0x1e403f80830db6 0x16640ff84b90bba 0x15e400185a90022) (w 0xee400740138012 0xe5c1cf8385025a 0x1194373804e801f 0x1fc00084db00aa)) (q (w 0x1e408b800f0106 0x16a400985cb0b82 0x89c00485790006 0x15e4008859903fe) (w 0x3e00185a90012 0x118c01e860b00d1 0x4c2e582a3001e 0x15e400185a90002)))) (q (q (q (w 0x9ac000400f8012 0x1aa404780908027 0x3c2c780130b06 0x3e00485790002) (w 0x8cc004808f0af1 0x4e000821102c6 0x56c0a985110abd 0x2142e0800f01de)) (q (w 0x56004857900c6 0x844004808b0af1 0x4c005401b8002 0x400b80150036) (w 0x3c12f80190017 0xc2d480110b32 0x242bc800b0b1e 0x1e00180068013))) (q (q (w 0x172402880090b92 0x2004c0010012 0xfc112400b84da 0x19422c85c10876) (w 0x3e25c800909b2 0x17043b3803706d1 0x3a009c42f0006 0x16a4008859903fe)) (q (w 0x1322007c5cb0006 0x1c740aa871f02be 0x20c2a185c10026 0x1b6c0ff82250bba) (w 0xc2d480110b32 0x53c0b980070b92 0x16640ff8009044a 0x3c03885a90022))))))) (q (q (q (w 0x94c00180070b92 0x342c740078002 0x24404d400f800e 0x4135808f0b06) (w 0x1c2c7800b0b92 0x8c1d184068023 0x1cac1af80ed06ba 0x12b4108808f070a)) (q (w 0x400480110b96 0x19b2008c0070b1e 0x17043b384310d52 0x2443958583029e) (w 0xbd4047826b0466 0x2c2e480010422 0x160a009c0070b1e 0x9ac3a6801100ae))) (q (q (w 0x2c2e48001070e 0x3c2d480070b1e 0x188a003c0130b5e 0xad42e5400b855e) (w 0x2400082350b8e 0xc2c780050b92 0x26a007c0070af2 0x9742e5858303b6)) (q (w 0x1664311800b04d6 0xc2c78211001e 0x17240048001056e 0x342d44003800a) (w 0x132c2cc81050006 0x400480030b52 0x70af2 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1662441 : (runProg 5 (evenMask 217) (s1662441,get4 s1662441 0) p1662441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h44 h56 h58 h59 h60 h64 h84 h92 h94 h106 h120 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1662441 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z1242 57),(R (R Z2562 u58 58) u178 178),(R u1 Z6 1)⟩,⟨(R u14 Z452 14),Z1554,(R (R Z2830 u39 39) u56 56),(R u14 Z452 14)⟩,⟨(R u71 Z740 71),(R (R Z1844 u44 44) u164 164),Z3293,(R u71 Z740 71)⟩,⟨(R u84 Z947 84),Z2258,Z4005,(R u84 Z947 84)⟩⟩,⟨⟨(R u65 Z70 65),Z1282,(R (R Z2618 u59 59) u179 179),(R u65 Z70 65)⟩,⟨Z522,Z1580,(R u121 Z2940 121),Z522⟩,⟨Z778,(R u37 Z1910 37),Z3372,Z778⟩,⟨(R u84 Z1019 84),(R u14 Z2349 14),Z4059,(R u84 Z1019 84)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z1381,(R (R Z2694 u120 120) u124 124),(R (R Z295 u69 69) u78 78)⟩,⟨Z576,(R u94 Z1634 94),(R u57 Z3116 57),Z576⟩,⟨(R u65 Z843 65),(R (R Z2060 u103 103) u120 120),Z3524,(R u65 Z843 65)⟩,⟨Z1088,Z2411,(R (R Z4154 u56 56) u120 120),Z1088⟩⟩,⟨⟨Z386,(R u94 Z1481 94),Z2770,Z386⟩,⟨(R (R Z647 u69 69) u78 78),(R u106 Z1758 106),(R u94 Z3199 94),(R (R Z647 u69 69) u78 78)⟩,⟨(R u84 Z891 84),(R (R u106 Z2168 106) u122 122),Z3757,(R u84 Z891 84)⟩,⟨(R u71 Z1172 71),Z2484,(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1250 57),Z2568,(R u65 Z31 65)⟩,⟨(R u106 Z476 106),Z1558,(R u57 Z2923 57),(R u106 Z476 106)⟩,⟨(R u71 Z749 71),Z1866,(R (R Z3311 u120 120) u124 124),(R u71 Z749 71)⟩,⟨Z961,Z2267,Z4017,Z961⟩⟩,⟨⟨Z156,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2644,Z156⟩,⟨Z531,Z1586,(R u121 Z2944 121),Z531⟩,⟨Z801,(R u101 Z1933 101),Z3386,Z801⟩,⟨Z1023,(R u106 Z2367 106),(R (R Z4075 u56 56) u120 120),Z1023⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z1389 u92 92),(R u37 Z2714 37),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z583,(R u94 Z1647 94),(R u121 Z3136 121),Z583⟩,⟨(R u65 Z851 65),(R u57 Z2080 57),Z3632,(R u65 Z851 65)⟩,⟨Z1129,(R Z2430 u103 103),(R (R Z4163 u56 56) u120 120),Z1129⟩⟩,⟨⟨(R u1 Z395 1),(R u94 Z1530 94),Z2784,(R u1 Z395 1)⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),(R (R (R Z1788 u3 3) u33 33) u39 39),Z3226,(R (R (R u14 Z673 14) u30 30) u142 142)⟩,⟨(R u84 Z902 84),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3823,(R u84 Z902 84)⟩,⟨Z1182,(R u57 Z2490 57),Z1182,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u121 Z1268 121),(R Z2589 u122 122),(R u1 Z41 1)⟩,⟨(R u106 Z486 106),Z1563,(R u57 Z2927 57),(R u106 Z486 106)⟩,⟨Z764,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3321,Z764⟩,⟨(R u84 Z1003 84),(R u101 Z2304 101),Z4032,(R u84 Z1003 84)⟩⟩,⟨⟨(R u84 Z181 84),(R u94 Z1331 94),(R u60 Z2649 60),(R u84 Z181 84)⟩,⟨(R Z545 u67 67),Z1597,(R u121 Z3038 121),(R Z545 u67 67)⟩,⟨Z811,(R u101 Z1938 101),Z3430,Z811⟩,⟨Z1058,Z2383,Z4112,Z1058⟩⟩,⟨⟨(R u7 Z341 7),Z1393,(R u101 Z2736 101),(R u7 Z341 7)⟩,⟨(R Z595 u92 92),Z1728,(R u121 Z3143 121),(R Z595 u92 92)⟩,⟨Z869,(R u106 Z2145 106),Z3645,Z869⟩,⟨(R u7 Z1139 7),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩,⟨⟨(R u65 Z424 65),(R u94 Z1537 94),Z2799,(R u65 Z424 65)⟩,⟨(R u7 Z710 7),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u7 Z710 7)⟩,⟨(R u84 Z906 84),Z2218,Z3866,(R u84 Z906 84)⟩,⟨(R u84 Z1209 84),(R u121 Z2519 121),(R u84 Z1209 84),(R u84 Z1209 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z1276 121),Z2594,(R u65 Z65 65)⟩,⟨Z509,Z1571,(R u121 Z2936 121),Z509⟩,⟨(R u14 Z773 14),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3328,(R u14 Z773 14)⟩,⟨(R u84 Z1012 84),Z2332,(R (R Z4046 u56 56) u120 120),(R u84 Z1012 84)⟩⟩,⟨⟨(R Z189 u67 67),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2676,(R Z189 u67 67)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1614,(R u57 Z3106 57),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨(R u1 Z821 1),Z2029,Z3500,(R u1 Z821 1)⟩,⟨(R Z1072 u69 69),Z2392,(R (R Z4143 u56 56) u120 120),(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1472 u30 30) u157 157),Z2753,(R u71 Z365 71)⟩,⟨(R u14 Z605 14),Z1750,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u14 Z605 14)⟩,⟨Z882,(R u106 Z2161 106),Z3670,Z882⟩,⟨(R u71 Z1163 71),Z2473,(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨Z440,(R u94 (R Z1550 u78 78) 94),(R Z2805 u120 120),Z440⟩,⟨(R u7 Z722 7),(R (R Z1839 u44 44) u164 164),Z3260,(R u7 Z722 7)⟩,⟨(R (R Z938 u3 3) u20 20),(R u106 Z2250 106),(R (R Z3956 u56 56) u120 120),(R (R Z938 u3 3) u20 20)⟩,⟨(R u84 Z1225 84),(R u121 Z2532 121),(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u57 Z1244 57),(R (R Z2563 u58 58) u178 178),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u14 Z457 14),Z1555,Z2843,(R u14 Z457 14)⟩,⟨(R u71 Z742 71),Z1853,Z3294,(R u71 Z742 71)⟩,⟨(R u84 Z948 84),(R u106 Z2260 106),(R (R Z4013 u56 56) u120 120),(R u84 Z948 84)⟩⟩,⟨⟨(R u65 Z71 65),Z1288,(R (R Z2619 u59 59) u179 179),(R u65 Z71 65)⟩,⟨Z525,Z1583,(R u121 Z2941 121),Z525⟩,⟨Z790,(R u37 Z1911 37),Z3382,Z790⟩,⟨(R (R u84 Z1020 84) u92 92),(R u106 Z2356 106),(R (R Z4061 u56 56) u120 120),(R (R u84 Z1020 84) u92 92)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1384,Z2700,(R (R Z298 u69 69) u78 78)⟩,⟨Z577,(R u94 Z1636 94),(R u57 Z3117 57),Z577⟩,⟨(R u65 Z845 65),(R (R Z2061 u103 103) u120 120),Z3545,(R u65 Z845 65)⟩,⟨Z1089,Z2414,Z4156,Z1089⟩⟩,⟨⟨Z387,Z1499,Z2771,Z387⟩,⟨(R (R Z649 u69 69) u78 78),(R Z1761 u97 97),(R u94 Z3200 94),(R (R Z649 u69 69) u78 78)⟩,⟨(R u84 Z892 84),(R (R u106 Z2169 106) u122 122),Z3810,(R u84 Z892 84)⟩,⟨(R u71 Z1174 71),Z2485,(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u57 Z1251 57),Z2573,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z480,Z1559,(R u57 Z2924 57),Z480⟩,⟨(R u71 Z751 71),Z1868,(R (R Z3316 u120 120) u124 124),(R u71 Z751 71)⟩,⟨(R u84 Z999 84),(R u37 Z2278 37),Z4026,(R u84 Z999 84)⟩⟩,⟨⟨Z159,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2645,Z159⟩,⟨Z535,Z1588,(R (R u121 Z2945 121) u122 122),Z535⟩,⟨Z802,(R u101 Z1934 101),Z3388,Z802⟩,⟨(R Z1046 u5 5),(R u106 Z2372 106),Z4077,(R Z1046 u5 5)⟩⟩,⟨⟨Z334,(R Z1390 u92 92),(R u37 Z2716 37),Z334⟩,⟨Z590,(R Z1657 u92 92),(R u121 Z3137 121),Z590⟩,⟨(R u65 Z853 65),(R u121 (R u106 Z2093 106) 121),Z3635,(R u65 Z853 65)⟩,⟨(R u7 Z1132 7),(R Z2432 u103 103),(R (R Z4164 u56 56) u120 120),(R u7 Z1132 7)⟩⟩,⟨⟨(R u1 Z396 1),(R u94 Z1531 94),Z2788,(R u1 Z396 1)⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),(R (R (R Z1791 u3 3) u33 33) u39 39),Z3231,(R (R (R u14 Z675 14) u30 30) u142 142)⟩,⟨(R u84 Z903 84),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3824,(R u84 Z903 84)⟩,⟨Z1184,(R u57 Z2499 57),Z1184,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1270 121),(R Z2591 u122 122),(R u1 Z43 1)⟩,⟨(R Z487 u78 78),Z1566,(R u57 Z2928 57),(R Z487 u78 78)⟩,⟨Z768,(R u101 Z1891 101),Z3322,Z768⟩,⟨(R u84 Z1006 84),(R u101 Z2307 101),Z4034,(R u84 Z1006 84)⟩⟩,⟨⟨Z182,(R (R Z1338 u92 92) u122 122),Z2650,Z182⟩,⟨Z546,Z1598,(R u121 Z3039 121),Z546⟩,⟨(R u1 Z814 1),(R u101 Z1939 101),Z3443,(R u1 Z814 1)⟩,⟨Z1060,Z2386,Z4113,Z1060⟩⟩,⟨⟨(R u7 Z342 7),Z1447,(R u101 Z2738 101),(R u7 Z342 7)⟩,⟨(R Z596 u92 92),(R (R Z1734 u33 33) u42 42),(R u121 Z3144 121),(R Z596 u92 92)⟩,⟨Z871,(R u106 Z2154 106),Z3661,Z871⟩,⟨(R u7 Z1145 7),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u7 Z1145 7),(R u7 Z1145 7)⟩⟩,⟨⟨(R u65 Z427 65),(R u94 Z1539 94),(R Z2801 u120 120),(R u65 Z427 65)⟩,⟨(R u7 Z713 7),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u7 Z713 7)⟩,⟨Z910,Z2219,Z3868,Z910⟩,⟨(R u84 Z1213 84),(R u121 Z2523 121),(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u121 Z1277 121),Z2613,(R u65 Z67 65)⟩,⟨Z512,Z1572,(R u121 Z2937 121),Z512⟩,⟨(R u14 Z774 14),Z1905,Z3351,(R u14 Z774 14)⟩,⟨(R u84 Z1015 84),(R u14 Z2339 14),Z4048,(R u84 Z1015 84)⟩⟩,⟨⟨(R u14 Z267 14),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u84 Z2677 84),(R u14 Z267 14)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z3110 57),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨(R u1 Z823 1),(R (R Z2035 u39 39) u56 56),Z3501,(R u1 Z823 1)⟩,⟨(R Z1075 u69 69),(R Z2406 u39 39),Z4145,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z366 71),(R u94 Z1475 94),Z2758,(R u71 Z366 71)⟩,⟨(R Z625 u5 5),(R u106 Z1752 106),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R Z625 u5 5)⟩,⟨Z883,(R (R u106 Z2164 106) u122 122),Z3690,Z883⟩,⟨(R u71 Z1165 71),Z2475,(R u71 Z1165 71),(R u71 Z1165 71)⟩⟩,⟨⟨(R u14 Z441 14),(R u94 (R Z1551 u78 78) 94),Z2806,(R u14 Z441 14)⟩,⟨(R u7 Z723 7),(R (R Z1840 u44 44) u164 164),Z3261,(R u7 Z723 7)⟩,⟨(R (R Z940 u3 3) u20 20),(R u106 Z2251 106),Z3958,(R (R Z940 u3 3) u20 20)⟩,⟨(R Z1232 u120 120),(R Z2537 u97 97),(R Z1232 u120 120),(R Z1232 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z1245 57),(R (R Z2565 u58 58) u178 178),(R u65 Z21 65)⟩,⟨Z469,Z1556,(R (R Z2853 u103 103) u120 120),Z469⟩,⟨(R u71 Z746 71),Z1856,Z3300,(R u71 Z746 71)⟩,⟨(R u84 Z950 84),(R u106 Z2262 106),Z4015,(R u84 Z950 84)⟩⟩,⟨⟨Z87,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2642,Z87⟩,⟨Z526,Z1584,(R u121 Z2942 121),Z526⟩,⟨Z791,(R u37 Z1913 37),Z3384,Z791⟩,⟨(R (R u84 Z1021 84) u92 92),(R u106 Z2361 106),Z4063,(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1387,(R u37 Z2703 37),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z579,Z1641,(R u57 Z3118 57),Z579⟩,⟨(R u65 Z847 65),Z2064,Z3610,(R u65 Z847 65)⟩,⟨(R (R Z1101 u30 30) u150 150),Z2418,Z4157,(R (R Z1101 u30 30) u150 150)⟩⟩,⟨⟨(R u1 Z389 1),(R u94 Z1527 94),Z2773,(R u1 Z389 1)⟩,⟨(R u14 Z656 14),Z1765,(R Z3205 u122 122),(R u14 Z656 14)⟩,⟨(R u84 Z894 84),Z2170,Z3820,(R u84 Z894 84)⟩,⟨(R u71 Z1175 71),Z2486,(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1254 57),Z2583,(R u1 Z37 1)⟩,⟨(R u106 Z481 106),Z1560,(R u57 Z2925 57),(R u106 Z481 106)⟩,⟨Z758,Z1870,Z3317,Z758⟩,⟨(R u84 Z1000 84),(R u37 Z2281 37),Z4028,(R u84 Z1000 84)⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2646,(R (R Z162 u3 3) u20 20)⟩,⟨Z538,Z1589,(R u121 Z3036 121),Z538⟩,⟨Z803,(R u101 Z1936 101),Z3390,Z803⟩,⟨Z1050,(R Z2379 u78 78),Z4108,Z1050⟩⟩,⟨⟨(R u7 Z339 7),(R Z1391 u92 92),(R u101 Z2729 101),(R u7 Z339 7)⟩,⟨(R Z593 u92 92),Z1712,(R u121 Z3138 121),(R Z593 u92 92)⟩,⟨Z859,(R u121 (R u106 Z2096 106) 121),Z3641,Z859⟩,⟨(R u7 Z1135 7),(R Z2434 u103 103),Z4167,(R u7 Z1135 7)⟩⟩,⟨⟨(R u1 Z405 1),(R u94 Z1533 94),Z2796,(R u1 Z405 1)⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z1799,(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R (R u14 Z676 14) u30 30) u142 142)⟩,⟨(R u84 Z904 84),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3825,(R u84 Z904 84)⟩,⟨Z1196,(R u57 Z2503 57),Z1196,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1271 121),(R Z2592 u122 122),(R u65 Z63 65)⟩,⟨Z493,Z1568,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z493⟩,⟨(R u14 Z770 14),(R u101 Z1892 101),Z3325,(R u14 Z770 14)⟩,⟨(R u84 Z1008 84),(R u101 Z2317 101),Z4042,(R u84 Z1008 84)⟩⟩,⟨⟨(R u84 Z184 84),Z1341,(R u60 Z2655 60),(R u84 Z184 84)⟩,⟨(R (R Z567 u28 28) u140 140),Z1603,(R u121 Z3040 121),(R (R Z567 u28 28) u140 140)⟩,⟨(R u1 Z817 1),(R u101 Z1940 101),Z3446,(R u1 Z817 1)⟩,⟨Z1067,Z2388,Z4140,Z1067⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z1469 u30 30) u157 157),(R u101 Z2740 101),(R u7 Z344 7)⟩,⟨(R Z597 u92 92),(R (R Z1737 u33 33) u42 42),(R u121 Z3149 121),(R Z597 u92 92)⟩,⟨Z873,(R u106 Z2156 106),Z3663,Z873⟩,⟨(R u7 Z1148 7),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩,⟨⟨(R u65 Z431 65),(R u94 Z1541 94),(R Z2802 u120 120),(R u65 Z431 65)⟩,⟨(R u7 Z719 7),Z1818,Z3243,(R u7 Z719 7)⟩,⟨Z915,Z2220,Z3942,Z915⟩,⟨(R u84 Z1219 84),(R u121 Z2525 121),(R u84 Z1219 84),(R u84 Z1219 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u121 Z1279 121),(R (R Z2615 u59 59) u179 179),(R u65 Z68 65)⟩,⟨(R Z519 u3 3),Z1574,(R u121 Z2938 121),(R Z519 u3 3)⟩,⟨Z775,(R u37 Z1908 37),Z3352,Z775⟩,⟨(R (R u84 Z1017 84) u92 92),Z2343,Z4049,(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨(R Z270 u5 5),Z1378,(R u84 Z2683 84),(R Z270 u5 5)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z3111 57),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u1 Z825 1),Z2055,Z3505,(R u1 Z825 1)⟩,⟨Z1076,(R Z2408 u39 39),Z4146,Z1076⟩⟩,⟨⟨(R u71 Z367 71),(R u94 Z1477 94),Z2760,(R u71 Z367 71)⟩,⟨Z637,(R u106 Z1753 106),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z637⟩,⟨Z884,(R (R u106 Z2166 106) u122 122),Z3754,Z884⟩,⟨(R u71 Z1167 71),Z2476,(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨Z443,(R u94 (R Z1552 u78 78) 94),Z2824,Z443⟩,⟨(R u7 Z725 7),(R (R Z1842 u44 44) u164 164),Z3262,(R u7 Z725 7)⟩,⟨(R u84 Z944 84),(R u106 Z2253 106),Z3959,(R u84 Z944 84)⟩,⟨Z1235,Z2541,Z1235,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z1248 57),(R (R Z2566 u58 58) u178 178),(R u65 Z22 65)⟩,⟨(R u106 Z470 106),Z1557,(R (R Z2855 u103 103) u120 120),(R u106 Z470 106)⟩,⟨(R u71 Z748 71),Z1865,Z3306,(R u71 Z748 71)⟩,⟨(R u84 Z952 84),(R u106 Z2264 106),Z4016,(R u84 Z952 84)⟩⟩,⟨⟨Z141,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2643,Z141⟩,⟨Z529,Z1585,(R u121 Z2943 121),Z529⟩,⟨Z794,(R u101 Z1932 101),Z3385,Z794⟩,⟨(R (R u84 Z1022 84) u92 92),(R u106 Z2366 106),Z4064,(R (R u84 Z1022 84) u92 92)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1388 u92 92),(R u37 Z2712 37),(R u71 Z330 71)⟩,⟨Z581,(R u94 Z1646 94),(R u121 Z3132 121),Z581⟩,⟨(R u65 Z849 65),(R u57 Z2076 57),Z3613,(R u65 Z849 65)⟩,⟨Z1125,Z2424,(R (R Z4158 u56 56) u120 120),Z1125⟩⟩,⟨⟨(R u1 Z392 1),(R u94 Z1528 94),(R Z2776 u56 56),(R u1 Z392 1)⟩,⟨(R u14 Z659 14),Z1773,Z3211,(R u14 Z659 14)⟩,⟨(R u84 Z901 84),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3821,(R u84 Z901 84)⟩,⟨Z1177,Z2487,Z1177,Z1177⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1265 121),(R Z2588 u122 122),(R u1 Z38 1)⟩,⟨(R u106 Z482 106),Z1562,(R u57 Z2926 57),(R u106 Z482 106)⟩,⟨(R u14 Z761 14),(R u37 Z1885 37),Z3319,(R u14 Z761 14)⟩,⟨(R u84 Z1002 84),(R u37 Z2284 37),(R (R Z4030 u56 56) u120 120),(R u84 Z1002 84)⟩⟩,⟨⟨(R u84 Z179 84),(R u94 Z1320 94),Z2647,(R u84 Z179 84)⟩,⟨(R Z541 u67 67),Z1592,(R u121 Z3037 121),(R Z541 u67 67)⟩,⟨Z804,(R u101 Z1937 101),Z3424,Z804⟩,⟨Z1054,Z2382,(R (R Z4110 u56 56) u120 120),Z1054⟩⟩,⟨⟨(R u7 Z340 7),(R Z1392 u92 92),(R u101 Z2732 101),(R u7 Z340 7)⟩,⟨Z594,Z1724,(R u121 Z3142 121),Z594⟩,⟨Z864,(R u121 (R u106 Z2100 106) 121),Z3644,Z864⟩,⟨(R u7 Z1137 7),Z2435,(R u7 Z1137 7),(R u7 Z1137 7)⟩⟩,⟨⟨(R u65 Z415 65),(R u94 Z1535 94),Z2797,(R u65 Z415 65)⟩,⟨(R u7 Z707 7),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u7 Z707 7)⟩,⟨(R u84 Z905 84),Z2217,Z3854,(R u84 Z905 84)⟩,⟨(R (R Z1205 u20 20) u56 56),(R u121 Z2516 121),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1274 121),(R Z2593 u122 122),(R u65 Z64 65)⟩,⟨Z503,Z1569,(R u121 Z2935 121),Z503⟩,⟨(R u14 Z771 14),(R u101 Z1901 101),Z3327,(R u14 Z771 14)⟩,⟨(R u84 Z1009 84),Z2329,Z4043,(R u84 Z1009 84)⟩⟩,⟨⟨(R u84 Z187 84),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u60 Z2661 60),(R u84 Z187 84)⟩,⟨(R (R Z568 u44 44) u140 140),Z1606,(R u121 Z3041 121),(R (R Z568 u44 44) u140 140)⟩,⟨(R u1 Z819 1),Z2026,Z3488,(R u1 Z819 1)⟩,⟨(R Z1070 u69 69),Z2389,Z4141,(R Z1070 u69 69)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z1470 u30 30) u157 157),Z2748,(R u71 Z361 71)⟩,⟨(R Z598 u92 92),(R u106 Z1749 106),Z3158,(R Z598 u92 92)⟩,⟨Z881,(R u106 Z2158 106),Z3665,Z881⟩,⟨(R u7 Z1149 7),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u7 Z1149 7),(R u7 Z1149 7)⟩⟩,⟨⟨Z436,(R u94 Z1544 94),(R Z2803 u120 120),Z436⟩,⟨(R u7 Z720 7),Z1819,Z3259,(R u7 Z720 7)⟩,⟨Z917,Z2221,Z3952,Z917⟩,⟨(R u84 Z1220 84),(R u121 Z2529 121),(R u84 Z1220 84),(R u84 Z1220 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u121 Z1280 121),(R (R Z2616 u59 59) u179 179),(R u65 Z69 65)⟩,⟨Z520,Z1579,(R u121 Z2939 121),Z520⟩,⟨Z777,(R u37 Z1909 37),Z3353,Z777⟩,⟨(R (R u84 Z1018 84) u92 92),(R u14 Z2345 14),Z4057,(R (R u84 Z1018 84) u92 92)⟩⟩,⟨⟨Z285,Z1379,(R u84 Z2689 84),Z285⟩,⟨Z574,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z3112 57),Z574⟩,⟨(R u65 Z840 65),(R (R Z2058 u103 103) u120 120),Z3506,(R u65 Z840 65)⟩,⟨Z1080,Z2409,(R (R Z4149 u56 56) u120 120),Z1080⟩⟩,⟨⟨(R u71 Z368 71),(R u94 Z1479 94),Z2762,(R u71 Z368 71)⟩,⟨Z638,(R u106 Z1755 106),(R u94 Z3193 94),Z638⟩,⟨(R Z887 u20 20),(R (R u106 Z2167 106) u122 122),Z3756,(R Z887 u20 20)⟩,⟨(R u71 Z1169 71),Z2483,(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨(R u14 Z446 14),Z1553,(R (R Z2829 u39 39) u56 56),(R u14 Z446 14)⟩,⟨(R u71 Z739 71),(R (R Z1843 u44 44) u164 164),Z3263,(R u71 Z739 71)⟩,⟨(R u84 Z945 84),Z2256,Z4000,(R u84 Z945 84)⟩,⟨(R u57 Z1239 57),Z2548,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1662441 ok1662441)
