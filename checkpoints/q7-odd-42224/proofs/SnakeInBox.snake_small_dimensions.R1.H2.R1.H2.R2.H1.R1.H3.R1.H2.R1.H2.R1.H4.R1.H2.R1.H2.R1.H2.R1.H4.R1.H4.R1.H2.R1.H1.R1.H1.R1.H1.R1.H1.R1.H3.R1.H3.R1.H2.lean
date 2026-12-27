import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2280587 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16913129596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8707709976289488486564) (lf 12618104422856248672326) (lf 3440927)) (node (lf 1187857) (lf 104465886920854) (lf 69825364451415) (lf 3539297)) (node (lf 10805780629) (lf 96114251527134608588390430) (lf 68727060930605) (lf 14227767303)) (node (lf 123708011454617) (lf 1794253) (lf 17114816699) (lf 12214460470))) (node (node (node (lf 10000343173) (lf 15033204832) (lf 10000343173) (lf 10000343173)) (lf 16040452267) (lf 6376104027) (lf 3522869)) (node (lf 14161240211) (lf 102816351084699) (lf 1585320401457250336) (lf 3211631)) (node (lf 88521223397517) (lf 140200551833759) (lf 140203773485231) (lf 85772107743256)) (node (lf 3020201989) (lf 15906513101) (lf 2089087) (lf 117660227125306))) (node (node (lf 1122313) (lf 12953460881) (lf 68725718605909) (lf 3457353)) (node (lf 86321931657349) (lf 4362575917) (lf 1603340847750594596) (lf 3449251)) (node (lf 6375858207) (lf 106115624206496) (lf 1007699) (lf 139648178307096)) (node (lf 1450151) (lf 1712209) (lf 3252619) (lf 12885819456))) (node (node (lf 112711552868493) (lf 3422855189) (lf 139103322218701) (lf 3424599)) (node (lf 118209782145171) (lf 139101174472861) (lf 109412288176133265261609002) (lf 10200743943)) (node (lf 53328528777233) (lf 55531042086981) (lf 2056315) (lf 102266124582956)) (node (lf 1053944579064422562) (lf 14698586323) (lf 3211535) (lf 16912449603)))) (node (node (node (node (lf 1597573) (lf 123159530176596) (lf 1597573) (lf 1597573)) (lf 8707709976289488437388) (lf 14967038163) (lf 3227943)) (node (lf 5436088337) (lf 4362526745) (lf 140202833862815) (lf 3457381)) (node (lf 32437539397651) (lf 140200686117051) (lf 139104127639725) (lf 15033171975)) (node (lf 8265006124671624773776) (lf 1794243) (lf 1711436586065690716) (lf 123157516910646))) (node (node (node (lf 13221601413) (lf 139653010145376) (lf 13221601413) (lf 13221601413)) (lf 1450033) (lf 6376087579) (lf 3277119)) (node (lf 1946329107) (lf 9224227824150620029082) (lf 15101304993) (lf 3408241)) (node (lf 6936696433977169445004) (lf 9371806279240076607646) (lf 62129856946225) (lf 105563317338136)) (node (lf 11611185315) (lf 14832738445) (lf 14093884496544365527102) (lf 12483166266))) (node (node (lf 9731907717) (lf 417827) (lf 53332555767837) (lf 3244363)) (node (lf 47830433718291) (lf 4094009373) (lf 61029808365639) (lf 3391869)) (node (lf 14966595743) (lf 680003) (lf 679987) (lf 105563585773596)) (node (lf 1400875) (lf 7584096337) (lf 3350935) (lf 1695939))) (node (node (lf 385031) (lf 1387141673934684180) (lf 139103053652125) (lf 3359067)) (node (lf 1253401) (lf 1135011022429847708) (lf 16846282987) (lf 11543830572)) (node (lf 53330676293649) (lf 116561454579844) (lf 8389615675) (lf 116559775957036)) (node (lf 90673421238059478307602444) (lf 51132995624981) (lf 3326223) (lf 14227767375)))) (node (node (node (node (lf 1597587) (lf 138552693194836) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 1761493) (lf 3522861)) (node (lf 7674638256168252833928) (lf 94905178124558541550665770) (lf 8265145767599913156766) (lf 3408231)) (node (lf 102814874558611) (lf 140200686117039) (lf 62129856929895) (lf 835591)) (node (lf 87650737709102135901454371) (lf 1679437) (lf 14020088513050138345532) (lf 138550679928886))) (node (node (node (lf 73735) (lf 17046683748) (lf 73735) (lf 73735)) (lf 62126769446929) (lf 16846135515) (lf 3473729)) (node (lf 46731190542357) (lf 1548349) (lf 6778806307) (lf 3506545)) (node (lf 8117414157133615890572) (lf 4362575921) (lf 13577312605488510795824) (lf 13892780056)) (node (lf 56628540203047) (lf 663631) (lf 140204511707326) (lf 13087801408))) (node (node (lf 1155085) (lf 3959840787) (lf 68725718556749) (lf 3375445)) (node (lf 47832446984211) (lf 106115557187757) (lf 13208400238163494748198) (lf 3506557)) (node (lf 12819095703) (lf 1728707) (lf 1728691) (lf 117658213859356)) (node (lf 32438747488291) (lf 123159329751244) (lf 3514795) (lf 15033172035))) (node (node (lf 1433745) (lf 30239992635415) (lf 9298167940976408625308) (lf 3277151)) (node (lf 1677910025) (lf 69823350956079) (lf 62129722712165) (lf 12483354682)) (node (lf 106113677910169) (lf 4765294601) (lf 8255266875) (lf 11543560236)) (node (lf 103915460059301) (lf 1531270608053633044) (lf 3326231) (lf 15033172047)))) (node (node (node (node (lf 2483101701) (lf 14362132566) (lf 2483101701) (lf 2483101701)) (lf 12819243183) (lf 1843413) (lf 3391797)) (node (lf 82814444134824463330082835) (lf 138001528627387) (lf 1585320401457348688) (lf 3539303)) (node (lf 1286173) (lf 140200551866551) (lf 69826572574767) (lf 16912449543)) (node (lf 1351717) (lf 7315628109) (lf 139105000063164) (lf 13087752250))) (node (node (node (lf 1122439) (lf 16912449648) (lf 1122439) (lf 1122439)) (lf 12953460911) (lf 1810525) (lf 3342661)) (node (lf 5704491029) (lf 4094124061) (lf 128658095751330) (lf 3424627)) (node (lf 2080595991) (lf 106115691421857) (lf 974947) (lf 10201366552)) (node (lf 819750800901554310) (lf 1712335) (lf 3187075) (lf 117660629778496))) (node (node (lf 9887797121270329483268) (lf 12550824099) (lf 139103322218715) (lf 3490133)) (node (lf 100615582834835) (lf 139100906021037) (lf 7315742763) (lf 3441023)) (node (lf 53328528793629) (lf 6778626117) (lf 8523800631) (lf 10469900316)) (node (lf 102815948431523) (lf 5704933395) (lf 3326217) (lf 835651))) (node (node (lf 1433759) (lf 855784546461073558) (lf 53332690034719) (lf 3440993)) (node (lf 10330320810210796666888) (lf 69823216705567) (lf 68727060930661) (lf 1597575)) (node (lf 123705863938201) (lf 180325276221448) (lf 16980599003) (lf 102266795671606)) (node (lf 130304812884133) (lf 14832803989) (lf 3244315) (lf 835663))))) (node (node (node (node (node (lf 1106053) (lf 17046683727) (lf 1106053) (lf 1106053)) (lf 8707655931444491223180) (lf 12618104422856248672278) (lf 3178785)) (node (lf 3288473613) (lf 855784546461073558) (lf 69825364418591) (lf 3375461)) (node (lf 720660063086346376) (lf 106115691405495) (lf 68726792429645) (lf 14228185172)) (node (lf 123708011454609) (lf 1925325) (lf 16846250171) (lf 13893025846))) (node (node (node (lf 11074084997) (lf 15033221216) (lf 11074084997) (lf 11074084997)) (lf 12819226791) (lf 8255152219) (lf 3359035)) (node (lf 1220629) (lf 138001260044443) (lf 1585320401323032608) (lf 3285391)) (node (lf 121506840682651) (lf 7084410014100092207262) (lf 131407344681134) (lf 94568200896536)) (node (lf 6778363941) (lf 14832738501) (lf 14093884496544902529118) (lf 123157785346106))) (node (node (lf 1677795333) (lf 1466419) (lf 51133398294557) (lf 3490121)) (node (lf 117108525703317) (lf 4362575901) (lf 1603336999258325028) (lf 3187075)) (node (lf 86441664369572614550798358) (lf 106115489988768) (lf 1007667) (lf 94568469331996)) (node (lf 1368201) (lf 6510223437) (lf 3285391) (lf 138551351017536))) (node (node (lf 95118293049477) (lf 499749) (lf 139103322218653) (lf 3473751)) (node (lf 118209782210711) (lf 139100905906333) (lf 16040960235) (lf 10201653272)) (node (lf 53330676293661) (lf 97926681115943859833552900) (lf 8523849851) (lf 105564659515436)) (node (lf 1417261) (lf 14430134419) (lf 3244303) (lf 16913031292)))) (node (node (node (node (lf 1204359) (lf 14227898452) (lf 1204359) (lf 1204359)) (lf 3288719403) (lf 14430134423) (lf 3326247)) (node (lf 5436219409) (lf 532505) (lf 140202699612375) (lf 3506533)) (node (lf 50031738724379) (lf 106115691372719) (lf 139104127393965) (lf 15033491552)) (node (lf 8265006124671490523280) (lf 1925315) (lf 1711436586065690684) (lf 12214632502))) (node (node (node (lf 11074183301) (lf 835684) (lf 11074183301) (lf 11074183301)) (lf 62126769446959) (lf 104576584825608357357961242) (lf 3326271)) (node (lf 5704425491) (lf 9224227824150619963546) (lf 1013431976714698912) (lf 3441009)) (node (lf 8117414157133615939732) (lf 1581121) (lf 1657386792662171728) (lf 10201096216)) (node (lf 11611185285) (lf 15906480269) (lf 14093884494345342271550) (lf 138550948364346))) (node (node (lf 10268778629) (lf 417811) (lf 68725987057741) (lf 3260747)) (node (lf 47830836387863) (lf 8389107757) (lf 65428391780423) (lf 3416479)) (node (lf 10671579287) (lf 811075) (lf 13651140118577370775602) (lf 13087506460)) (node (lf 32438747504683) (lf 6510223377) (lf 3416479) (lf 14228676692))) (node (node (lf 9961593105864873607174) (lf 1499191) (lf 9298167940976811344076) (lf 3391835)) (node (lf 13745439023113) (lf 1564735) (lf 16040943787) (lf 12214255623)) (node (lf 87045020344130017658339344) (lf 6912925767) (lf 8523833451) (lf 117659287601196)) (node (lf 97318390292645) (lf 46734814781461) (lf 3522835) (lf 14228774996)))) (node (node (node (node (lf 1597603) (lf 139652204838996) (lf 1597603) (lf 1597603)) (lf 7449468967) (lf 14430150809) (lf 3178801)) (node (lf 1204243) (lf 94905178124558541550665754) (lf 1843297) (lf 3424615)) (node (lf 120409073885339) (lf 140200686117023) (lf 69826572574827) (lf 1106022)) (node (lf 11476967587) (lf 6241755205) (lf 1711436585126035516) (lf 139650191573046))) (node (node (node (lf 188423) (lf 917606) (lf 188423) (lf 188423)) (lf 11215908654132681342992) (lf 14832853147) (lf 3506497)) (node (lf 46730922074117) (lf 4362575931) (lf 7181492323) (lf 3539313)) (node (lf 2214846487) (lf 4362477601) (lf 1657386792661942320) (lf 116558433779736)) (node (lf 10846928735012479320070) (lf 647239) (lf 140204511576254) (lf 12885549120))) (node (node (lf 24740957888517) (lf 12550856883) (lf 51132995575837) (lf 3391829)) (node (lf 47832447049751) (lf 106115557187741) (lf 13208400242012120989734) (lf 3359103)) (node (lf 14966579351) (lf 1859779) (lf 137454121795762) (lf 123155772080156)) (node (lf 58827831894059) (lf 1728595) (lf 3522821) (lf 15033983072))) (node (node (lf 1695889) (lf 105015642841255) (lf 1826911) (lf 3318163)) (node (lf 2214797333) (lf 69823350956063) (lf 68727060930667) (lf 12885426183)) (node (lf 123708011454623) (lf 180325276237892) (lf 8255135803) (lf 11543642156)) (node (lf 130303739125925) (lf 12544200348022960848916) (lf 3473689) (lf 15034081376)))) (node (node (node (node (lf 4630585349) (lf 14362214486) (lf 4630585349) (lf 4630585349)) (lf 16040468655) (lf 1745049) (lf 3424565)) (node (lf 10403094675) (lf 105015911276715) (lf 12986944728738600452128) (lf 3391851)) (node (lf 85837127663780156267462668) (lf 140200551866543) (lf 69826438324327) (lf 16912539772)) (node (lf 3020202019) (lf 100344827939109294114897932) (lf 139104999932092) (lf 12482895930))) (node (node (node (lf 1237127) (lf 17046683760) (lf 1237127) (lf 1237127)) (lf 12953460909) (lf 53332555817045) (lf 3375433)) (node (lf 5704425477) (lf 8389107771) (lf 59930162520101) (lf 3473779)) (node (lf 6375596059) (lf 869299194305052832) (lf 974931) (lf 10201382936)) (node (lf 11208532105) (lf 1695943) (lf 3195139) (lf 123158187999296))) (node (node (lf 86321394720901) (lf 12550824083) (lf 139103053766869) (lf 3539285)) (node (lf 100615985504407) (lf 139100906021021) (lf 8255299691) (lf 3473791)) (node (lf 53328528793625) (lf 6778691653) (lf 7986798679) (lf 138548935098396)) (node (lf 129205167038635) (lf 6107619411) (lf 3178765) (lf 1597542))) (node (node (lf 1695903) (lf 104465887019174) (lf 69825498701911) (lf 3473761)) (node (lf 10268893333) (lf 69823216672815) (lf 62129722662989) (lf 1695751)) (node (lf 106113677893777) (lf 12175328519692063703106) (lf 16980598971) (lf 105565330604086)) (node (lf 130303739076749) (lf 990909030104334484) (lf 3277083) (lf 1695846))))) (node (node (node (node (node (lf 1204357) (lf 17047347326) (lf 1204357) (lf 1204357)) (lf 8707709976289488486540) (lf 12618104419007622332438) (lf 3391779)) (node (lf 2214731785) (lf 532535) (lf 105785658223678075989245982) (lf 3391845)) (node (lf 1269787) (lf 106115691405487) (lf 68726792429613) (lf 14362001415)) (node (lf 8264866511433774596240) (lf 1794255) (lf 16846119099) (lf 116560447045686))) (node (node (node (lf 13221568645) (lf 15033303136) (lf 13221568645) (lf 13221568645)) (lf 16040452263) (lf 6241869851) (lf 3522875)) (node (lf 15944596496403) (lf 7010609527555859234970) (lf 15101321437) (lf 3309935)) (node (lf 121506840682637) (lf 9371810785588751483038) (lf 139654017433774) (lf 100065759117336)) (node (lf 55528357404677) (lf 15906480325) (lf 14093884496544902529086) (lf 12483067962))) (node (node (lf 1677860873) (lf 450611) (lf 53332555767885) (lf 3162443)) (node (lf 117108257235077) (lf 8389140541) (lf 13134568224772871192612) (lf 3219847)) (node (lf 10805829783) (lf 565315) (lf 811091) (lf 100066027552796)) (node (lf 1450149) (lf 7583965261) (lf 3293443) (lf 139650862661696))) (node (node (lf 112711552966797) (lf 499733) (lf 139103053717709) (lf 3490135)) (node (lf 7895918115861830975622) (lf 864795044787617948) (lf 15906726059) (lf 10469212167)) (node (lf 53328528744465) (lf 116561924366530) (lf 8389615723) (lf 13087637548)) (node (lf 59926672416805) (lf 8043744303020015894674) (lf 3260687) (lf 17046683715)))) (node (node (node (node (lf 1335431) (lf 14227914836) (lf 1335431) (lf 1335431)) (lf 3288719399) (lf 14967038103) (lf 3309867)) (node (lf 10805715085) (lf 1531963) (lf 140202699612319) (lf 3539301)) (node (lf 10404368998033204142098) (lf 106115691372703) (lf 130307833036972) (lf 819207)) (node (lf 2617548835) (lf 1925339) (lf 1711436586065559612) (lf 12214648886))) (node (node (node (lf 13221798021) (lf 917604) (lf 13221798021) (lf 13221798021)) (lf 62126769446957) (lf 14967087323) (lf 3350935)) (node (lf 15944596496389) (lf 9224218816401005428890) (lf 6913040483) (lf 3457393)) (node (lf 8117414157133615939724) (lf 4362592305) (lf 1657386792662171696) (lf 13087473688)) (node (lf 1368103) (lf 8707854109071898083468) (lf 115457101795695841518534718) (lf 139650460008506))) (node (node (lf 10268844169) (lf 3959873587) (lf 53332555702301) (lf 3342667)) (node (lf 47832447000599) (lf 8389107741) (lf 13208400242012121219142) (lf 3441021)) (node (lf 12819095707) (lf 1614019) (lf 2056403) (lf 13892812828)) (node (lf 32438613270563) (lf 7583965201) (lf 3449251) (lf 14362001475))) (node (node (lf 1187975) (lf 4228309031) (lf 8265136760400524181660) (lf 3277149)) (node (lf 1677910037) (lf 69823350956091) (lf 9224444023324234498218) (lf 12214919222)) (node (lf 88521357631641) (lf 113263053914246) (lf 8523833435) (lf 123156845821996)) (node (lf 97318390292621) (lf 1531274456545771588) (lf 3211543) (lf 14362001487)))) (node (node (node (node (lf 873787397950718084) (lf 123159664394326) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449600047) (lf 1843415) (lf 3211569)) (node (lf 1812127763) (lf 94905178124558541550600218) (lf 53332690051153) (lf 3457383)) (node (lf 981871590655615122) (lf 105015911309487) (lf 69826572574823) (lf 917511)) (node (lf 11476983971) (lf 7315497029) (lf 139105067180221) (lf 105565599039546))) (node (node (node (lf 319495) (lf 16912449638) (lf 319495) (lf 319495)) (lf 11879702701) (lf 14967070875) (lf 3522881)) (node (lf 5704458261) (lf 68723839311931) (lf 6913024035) (lf 3359091)) (node (lf 4228128799) (lf 11806208975238779502624) (lf 1657386792527724592) (lf 117657945423896)) (node (lf 12282290339) (lf 778319) (lf 140203706269886) (lf 13893107776))) (node (node (lf 42334217805837) (lf 12282388643) (lf 68725718556701) (lf 3424597)) (node (lf 84022336846697872777953286) (lf 139101174472891) (lf 108203214782563297027211302) (lf 3383707)) (node (lf 14966841503) (lf 1613893) (lf 8523800679) (lf 10469802012)) (node (lf 10994736874783114616866) (lf 5839167571) (lf 3547567) (lf 819267))) (node (node (lf 1302663) (lf 100617327796375) (lf 53332690034775) (lf 3375457)) (node (lf 1677893641) (lf 69823216705591) (lf 62129722712109) (lf 12886007872)) (node (lf 88521223381137) (lf 180324605132808) (lf 17114833147) (lf 138550008840236)) (node (lf 130303739125901) (lf 1531274456545656852) (lf 3522841) (lf 819279)))) (node (node (node (node (lf 78582687194285503361908741) (lf 138552827412566) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11745452199) (lf 1843353) (lf 3473717)) (node (lf 12013707411) (lf 105015911276699) (lf 1585320401457348640) (lf 3441003)) (node (lf 85837127663781805736230924) (lf 140200551866527) (lf 69826438291503) (lf 17046683655)) (node (lf 55528357404707) (lf 14027432133) (lf 1139548160517701820) (lf 13893058618))) (node (node (node (lf 1368199) (lf 139654889193596) (lf 1368199) (lf 1368199)) (lf 11879686289) (lf 68725987057755) (lf 3408201)) (node (lf 86321931657363) (lf 68723570860077) (lf 59930162274341) (lf 3506547)) (node (lf 4228112407) (lf 106115624304816) (lf 974899) (lf 10201464856)) (node (lf 1368229) (lf 1827023) (lf 3219847) (lf 12885721152))) (node (node (lf 95117487743109) (lf 837769598262853778) (lf 139103053766813) (lf 3359063)) (node (lf 118209782161559) (lf 106115557073053) (lf 7449960491) (lf 3506559)) (node (lf 53330676293663) (lf 5704818693) (lf 7986798647) (lf 139648446742556)) (node (lf 129205167022243) (lf 5839151123) (lf 3244301) (lf 917571))) (node (node (lf 1695919) (lf 104465887019158) (lf 53332690001951) (lf 3490145)) (node (lf 88520954929289) (lf 69823216672799) (lf 62129722662957) (lf 1105999)) (node (lf 123708011454621) (lf 1695949) (lf 17114816747) (lf 12214362166)) (node (lf 130304812884109) (lf 1761367) (lf 3326235) (lf 917583))))) (node (node (node (node (node (lf 1335429) (lf 117661971955796) (lf 1335429) (lf 1335429)) (lf 8707709974640019669132) (lf 12618104422856248573974) (lf 3211559)) (node (lf 5435957257) (lf 450585) (lf 140202833862871) (lf 3424613)) (node (lf 32437673631771) (lf 106115691405471) (lf 59930162339885) (lf 14362402902)) (node (lf 8265006124671624773784) (lf 1925327) (lf 2072701) (lf 117659958689846))) (node (node (node (lf 11074117765) (lf 138553498501216) (lf 11074117765) (lf 11074117765)) (lf 16040583343) (lf 8255168603) (lf 3211583)) (node (lf 46730922074131) (lf 9224227824150620029098) (lf 15101321377) (lf 3375473)) (node (lf 121508719730837) (lf 9371810785588483047582) (lf 62129856946257) (lf 102264782405656)) (node (lf 6778298373) (lf 15906611405) (lf 14093884496544902398014) (lf 12483084346))) (node (node (lf 9739988966106397196292) (lf 483379) (lf 68725987057749) (lf 3195211)) (node (lf 1237015) (lf 68723839311901) (lf 1603340847750348836) (lf 3375485)) (node (lf 12819112095) (lf 581699) (lf 811059) (lf 102265050841116)) (node (lf 96768164659336) (lf 62128917192781) (lf 3326211) (lf 1695811))) (node (node (lf 918828891648401540) (lf 303125) (lf 139103053717661) (lf 3539287)) (node (lf 7896026205551422750854) (lf 1135012671898730668) (lf 16040943843) (lf 10470088732)) (node (lf 53330676293657) (lf 112163408068740) (lf 8389615707) (lf 13892943916)) (node (lf 90673421238059478307651620) (lf 1744981) (lf 3293455) (lf 17047249022)))) (node (node (node (node (lf 1335443) (lf 14227996756) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 999917328870719638) (lf 3326251)) (node (lf 11879587985) (lf 94902964506261946789871642) (lf 140202699579551) (lf 3359079)) (node (lf 102815008792731) (lf 140200686117047) (lf 1957999) (lf 1106020)) (node (lf 6644129827) (lf 1053962173398220994) (lf 14020088513050138345532) (lf 12214730806))) (node (node (node (lf 7231862348606289805445) (lf 16912449636) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62125695672337) (lf 14832853203) (lf 3440961)) (node (lf 1946361877) (lf 9224227823600260169882) (lf 7181475939) (lf 3482023)) (node (lf 8117414155484147122316) (lf 4362592289) (lf 13577312605488510795824) (lf 10201194520)) (node (lf 56628540137507) (lf 1695823) (lf 140204511707358) (lf 12885450816))) (node (node (lf 684626317392527492) (lf 3959840803) (lf 68725987057693) (lf 3440973)) (node (lf 47830836371475) (lf 68723570745373) (lf 13208400242012121219110) (lf 3473789)) (node (lf 14966579355) (lf 1630403) (lf 2056371) (lf 116558702215196)) (node (lf 58827831877675) (lf 62128917192721) (lf 3482023) (lf 14362894422))) (node (node (lf 1302673) (lf 3691307031) (lf 9298167940976811344028) (lf 3211615)) (node (lf 2214797335) (lf 69823350956087) (lf 1941613) (lf 12482723847)) (node (lf 106113677910173) (lf 5436399685) (lf 8523833403) (lf 11543543852)) (node (lf 130304007577771) (lf 1531274456545771540) (lf 3277079) (lf 14362992726)))) (node (node (node (node (lf 1089541) (lf 14362116182) (lf 1089541) (lf 1089541)) (lf 11879702695) (lf 1761433) (lf 3375413)) (node (lf 5570256915) (lf 105016045559987) (lf 53332690051105) (lf 3506535)) (node (lf 981886983952621714) (lf 105015911309471) (lf 62129856897071) (lf 1106032)) (node (lf 8338730055520019054755) (lf 5167947789) (lf 139105000063196) (lf 12482797626))) (node (node (node (lf 581639) (lf 17046683750) (lf 581639) (lf 581639)) (lf 106114751783085) (lf 9224371956933029675162) (lf 3547567)) (node (lf 1946329093) (lf 4094124077) (lf 15772442787) (lf 3391859)) (node (lf 6375612447) (lf 106115691421873) (lf 1007735) (lf 123155503644696)) (node (lf 12282355879) (lf 909391) (lf 1148555359906676926) (lf 116561118134336))) (node (node (lf 9887797112474236461060) (lf 12282388627) (lf 105181121531399715726917660) (lf 3473749)) (node (lf 84023517546408279781031942) (lf 103916399599773) (lf 7449976939) (lf 3408255)) (node (lf 1318945) (lf 5704884293) (lf 8523800663) (lf 10469818396)) (node (lf 102816082665643) (lf 6107603027) (lf 3383707) (lf 1597540))) (node (node (lf 1433735) (lf 105015642742935) (lf 69825498701915) (lf 3408225)) (node (lf 2214797321) (lf 69823216705583) (lf 68726792478821) (lf 1105987)) (node (lf 106113677893785) (lf 180325276237832) (lf 16980599019) (lf 139649520484396)) (node (lf 130304812916909) (lf 14832804051) (lf 3195163) (lf 1695844)))) (node (node (node (node (lf 9463472261) (lf 139652339056726) (lf 9463472261) (lf 9463472261)) (lf 12819226795) (lf 123159665344664) (lf 3506485)) (node (lf 10403111059) (lf 105015911211163) (lf 12986944728738600452128) (lf 3457387)) (node (lf 88521223397525) (lf 140200551833775) (lf 110621361578709332567638062) (lf 17046757502)) (node (lf 6778298403) (lf 14832771277) (lf 139104060407996) (lf 116560715481146))) (node (node (lf 1630343) (lf 106114751766673) (lf 53332555816989) (lf 3424585)) (node (lf 117108257235091) (lf 68723570860061) (lf 1603340847750594628) (lf 3252619)) (node (lf 6375596055) (lf 106115624304800) (lf 1007715) (lf 138548666662936)) (node (lf 11879637129) (lf 1958095) (lf 3227907) (lf 12885737536))) (node (node (lf 95118293082253) (lf 417813) (lf 139103322218709) (lf 3408215)) (node (lf 100615985488019) (lf 139101174472877) (lf 7181459499) (lf 3539327)) (node (lf 53328528777241) (lf 6778560517) (lf 7986667575) (lf 100067101294636)) (node (lf 1053937981860438178) (lf 14430150867) (lf 3162383) (lf 1597552))) (node (node (lf 927837191354318982) (lf 100617260679318) (lf 69825498701855) (lf 3514795)) (node (lf 10805780631) (lf 96111964126363120197550110) (lf 68727060930637) (lf 1695879)) (node (lf 106113677861009) (lf 1679555) (lf 17114816731) (lf 13087719478)) (node (lf 6936768500368374268044) (lf 65427317907527) (lf 3522845) (lf 1695856))))))
set_option maxRecDepth 524288 in
private def p2280587 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x134048497984a60b4c15449778b1a15041f64975848201fa4b9c3d5080925c62828501105925be1c6846a88e30f2429a446f88e20e04237496d8de201fa4b5c4eb03bd25a60d481d903fd259e12382bb04d125961ed84750801258e02f817502612586063840492bf0dac4aec3730802198632e863a8b9b1734330495b850e1e4a4acc23b0679255e42a86c692ab15a44a9c44f0b19193616287c486f719341bd495185161d024a7c3cb06ed228613f827d044622824a6c8b1129723cc2c649498b0624024a3c2bb1169250e15a8848926301040cc81c692530f541ad83f1121f22a425f48d5896612d442548b1888e0fba44bc54107dd213e0d6827e908f0d6c49848418b221f9647983ee8d1f1a3c41d471d8b161ad643b85348d1f13e4418468986d61342342c23f046e01fa323c233108e01aa30cc5d7097d17d60af84a28bc316242ebc8b10d11175627c858a8b7b15d42de88290cb2106440945cb8baa17d22dec575106e20ec1e489430e8220143f38659102623542de83550822207c1b583730c7a172c34289290b9d16f62ba87e7100a19644098831106e12b42bb857b0f5a23544878947112e091c41d89430e82210442783910fca1c7440185610a9a0fec20880a3103e16f40d1877705be173e14587c48b7b0dac2ad84ad079209a430b86190c3a175c2e585cf0d1e1ad431e86770d121334268854b06ee130410984d707b601141bd84a10c8e11f42de85e100d5251e2bd85750f5a091c40285770fce1964409884f11aa1534277850b074a1ddc1fd81a3014624fc260494586d612b426649438aea19644a0c41b102524fe4298268927b0bac1a048418aea196440988411277106c3a048418aea15dc2bc857b0fce201446a86591026213c4208419105121060ab88050fce057c0b3875d0f8a2104170833f075604b40a681310136045a49cc14f022d24de1d0839f0b3d24d61e484a2926710e41fa46498c920dea448c891123d24c625684be8cb315d43f3880511aa15ec3d68577048e243c32c8741051602d43e2883106b624a434485cf0c3a195c134891f034610e43bb850b123524a641b8831095a24a4261850b05be08ec0cc891b0752082232cc575106e15d420b881f083a20a42bd87ad048e1584418855b06d60f541ad84ad0cb21ad435b85d70b9618ec328865f06e60fb424a8400925f0d6c263492d817224ae224891e92531ddc48284fd1075249e25684fd09812496261854507e1248e27e890492430d6c44a491f86b60fd2420c84105c2167a48ec2eb04f5246e16f859e923302d41f8491785be1dda48ac2290675244e17081770b3e24461d5813081fb03f40e3490f900a1f9c15882b9056e1d743bb8841121b142c2cf464b836a09ea2e1c37b0b86192a485c0650411065610e819503c1242616c81db040d241e06e827e920b12fc26384ad03461dc2481c4c10a7e162a1f0c45b07c1197636a865c9203094c18182a891ff05fc120834091fb0524047807e87c30f841fd486390c6188a322c08f043601fa2dcc5b90c8a0dea47dc51508f616a247cc4ad0981062e2b1858a830f061c037818a91ef0f5420145ab86ea021c1b945a98b5614dc2d448f582ee05e43dd48f38d9a1956360865491cf08ec47348eb91d601fc0878317055123ae0eb88ea91e3145429548ef913614d2476c64706f523ae18a82a68ca7172c32983f091d30c6c18e807e91cf06a40e348e583b20ab2471c57b0b0220f2183c305060d238623d85a691bf08d403f48dd85b6166a46dc31904f923660db831504f1235e175833491ab15dc2bc838e91a7119c170859a91a30c3419d48cf85820acc3b048cd86220c4c03f48cb888e128a442c8850d1d2326181827c918f06dc03f48c5858a1cfa461c2c1058a1dd2430c86104d1230612d8259002922fe27788bd8872165a45dc5750b2d0abe2c082ae9173158c282858a916f215c26848b58ad21632459c42d0b2d22c635786ce915f06d412a827e915b0c3c2d848ab90a6130a183c30700fd22a634486af0cad229e0db830b050122960da825504f1228e10c88a1828e01fa2ffc5d50bfd227e11c807e913b14d4263889b8d52226636586848b9b173433c48978b32167c2bb884e912b0f541f84893859a11542c845f78d8a17da448c4a310f321e4329488f8ee608ec3e047cb8f960052446c7030fd601fa343c6c10d0d1e663cc86f10029222e2d188898da619d2443c14f0229221636a86a691070bd42d3488180d60dec2f086c50c8d21fe233859a90fb15d42cc46338c6619f633f867c90f71274364c6c910f31b2c33b487790b21aa243ac6d30d4d1a4e360869290e711240b1849c8da71b5436948718d1e133a437c40310db1b64435c6c10cc121a61f0855290cf13bc2cc46218baa1882432c54b0b1a1ad4431c6d50d8d21862e8861e90bf1ad42a545e980be08222e4c06b0b9217a242ec1950371216e0b9818300fd19661ea854a8ba3174432c4193841208140c981e090b31b2c36448578d06215636a868e8b8300042dfc5c10b7d214e30e88518d5e1a2231ac5d50c69213e22d8465071d0b96187831905c921363658652909700041bd85bf0d7e192230dc5cd0c3521262b4858a908f177c3618612853f0b5c14f8204908b1e943cf884386b60fb21c5c38b0029210622e8469071d20fe0d88517099d) (ReplayFast.packedGroup 6 0x28162238a050b11283e3208656941b0f3c0b288ca9417111c1e4858906f218fc3664a09861e0cfa503c981067d2816366865507e9280e366865507d917a611f85e894030f641f849ff8a8a1342258c649096217024fec2f50b4927ee38a87dd110104e609c829293f313ec27884bd06f6171c1ec80a707e127de40080130012004435b46c18fd61b023ebc5790aee1cc400487d693eb15dc2bc88c093e7031c42749f18ffe004c004801100291afe35f87628faf1cc42bb85790fad27be0b084a293db19f425049eb86a20d4c2a9466d87620ed42504457878e111424c439387de0e4c1f8442b8b8619b422b442187ae042c2218421085527a61a4834507e110861eb842107dd274e2b7813f13a5279e1a4834b10bd27962b782f70a3216924f1c6db0c9e13324f0c4ef0b2d277e27d864893bb0bb42d349db85be273a4ecc3c91121275e28a85550b4527561eb843b07dd274e17c85a6832701840c949d190ea14b2360c0090d8116e60f481e700ae073c2dc85da939f0d0c19f830d0d0927363af878b124e1e32460c7b51181272e3dd84150f71261617581ad1309272644c863c938f195c42884c2938b1a3426149c38ade0bb447049c189c6148a4dfc7830026002400886ac937b226c29649bb816211241f749b98ade23824dbc56f130526d62d189b390da10024d8c21b0a45269e1ad84c2933f10ec222837a91c3155c47049838aaa14542d248fd895a13423e7c0090f9d23b623b847f11011f2e3f582df0fc61f2a1ddc009077523ae1ec83ee9183004c00880090d3d1afe2cd85790b3e142c28487b50fc6004c35f47db8e620b7c3ed47d38f3a1f4a3f3c4fd125d17ce32085f28fa71f8c3e947db8fc61f6a306c3c711010006000860d03a91f8e2cd859f0aee15e428580088777004400983ba8fbf13bc29a47db8b36167c2bb85790a161f5e00980110d5d1f4e2cd859f0aee15e428587cf802600443cc47cb8b36167c2bb85790a161b0600986c08f9308b429a47b184a606a40da827f04f6036c18a807f009a08f40e3477f84760cea3b2c1d9133e004a351c25b0d46004221bc585086d0abe1298319055d1d2e12d825907111cb6089858511f91bfe1d383a507f51be612983190b020a9a373c04901211b561688237047e1b2e183807f021e0a92362c25905591b0e12d82ac8d83004434e46bf80221a7a35ec2d711811aee16b88ea802b1c5c00a46b98e161ae235bc71b0d6d1abe37186ae8d5b1bb4356469f8dea1a7a34ec7030f951a6e383869c8d2b1c4c34d467f8dce1a52339c70f0cfd19ae38f867287771ba4335438f8dfe0e3a10ec03d04390d3e1dd834e8c5b1bfc316438f8df20e3a009c013071d0026004838e802300441c740158fbe005235cc7d300291ade3f180148d5f1cb400a46ad8efe005234fc7b100291a763e780148d371f6c00a46958e96005233fc7d7002919ce3f380148cd71d9400a462d8f9200521c4c38900290d461a8801486ff0dfc00a434d869a00521a9c3530029171e31685c68c5718b4315460f8c5a183a305c62d0c1517f631685fc8be318b42f845d98c5a1762035c67300d5000633980008c131afc30446378d8a23b22ddc6c50b75174e36185d2813318dc04c401d8c6e0072308c6370c21180636086008c7f1b0431f45eb8d9617aa2f1c6cb0bc5177e36585de83231b2c0c846658cfe1992321c67f0c85179e35785e68cd31abc356464f8d5e1a52320c6af0c8110ae36a842a8a971aec2a546058d7a152a300c6b90a9517ae35b854a89c31a7427045e78d3e13822f1c69b09c110ae334842a8bbf19ac215439b8c9e0e6a0c8c6050321050e3008142813317ac04c406b8bce01aa2e9c5df00d517162f1806a803b174c00e40018b8a00022e3c5c7000123061c488c092f300ec4c1495f8ab6257a475c25311d523561a588d4922711a4489490984a609f241fc55d107d23f6181897891b31424484451f84a623620d9c0350365035601980d4890b0edc28f4363876a1212023c34506c500c6018804681af00cc06b485d8632269a322c3bf0c8914961de88fc809f00e402743d187720f42072c03b01c9039e01d80e6843b087442e4523877e148a0dcc03d03710f961a883e486cb0d341b24367869a0d9a1b4c34d06d112e61df852489230d4c25c436d877a12421a7c34f06d925ae110896a935f14544d6c4ad099d26ae44b858c93530c3c1a042ab855601aa4d3c5810b6d16ee2dd8000934b01240e348e7809a239a312c6370c49188e36a86229147023c45149a381c209f242fc6d510bd26860ec82a6933f160c15345f9817616fe08680010b7e17e24cec0e304f9266e2a785b2886310c421685b293330e9c1d48204932f13a42d981b7132b153c13d47e58fca163213cc03b007a09e24b6c79d12d9264e12986a38b06076c1534603859a0aec3a344838906120444043eb87d60fb21b7c49906de10020b5c06b02d6177c36186028bcb158c2c642ab8d461792152c2ab0a9e0a92460c433132204a403188c0932310c421982a8931f1e8c3d6847b0f41263602f812890e31b54438498b80c606ac10343eb8a8a0fac261498987aa0fba463c27d04f6036c463498782ee06042374985818e0a024c1c33f0686054444f4981861a0c2c03f497f8482227a274c5b50b660efc274852292fb0c7c190807e92f7)) (q (ReplayFast.packedGroup 6 0x193c32b433990aa08962398a2281df111c52340eb81de1e54075879f0836297a077ca0501d61e7c0f287ab0f3a1bc420d84190e4e1e8c11280ef0ec2273c16e8747089e057c2c7830f04760d02077c22501d61e7c20c87a308221e8420d8727140a07943d583390f5a0c3c1a082290f520f2428085350e3a1a9c35885370ac2150432e867d0b6611cc43c80ef0805089619c87ad061e089219cc0eb0f3e10443d08a0515261ea2112c0eb0f3e106420886f1028a089419e8645115a16d42bf836c844b051419c80eb0f3e106420881e50f3a1bc4174817b00fe21a42a7857f04f60db411285b490d31064208841b0b6628d41b6886905010ce60ab80eb0f3e10643d18411083628140f287ab13360ce416e8747089e163c0a2818500e229ec45685b306da0e342914869871a03940078257092221a253dc57d0afe0db429185b49337055c075879f08321e8c50281e50f561e7437888450e8e113c2c7830f067a1a140a2c1450292266a2c7c4190b1d28160f287ab0f3a1bc415882c50c060b2c3ca8761139e21160bd816f130229ea075c0eb0f491ad635a859281d707943d587a909f20d6c0758417082a1c9c3d180b5108a150450240eb8f5207943d584f90f420f5442280eb0f4521161ad84f907ce111c42286570caa214436684bf0a7e1622067c35b095a156c1b58847098625942d584cd09a2140c27b81a7033e084c0674a95881a09f2549c1e50f561e9c4ab87a4952313cc2b2858a951f14642898880929b0f54223894c90f721ec2c6458f83ca1eac3d685630b1e1b26364858c951b0f244784a0f941e0de250dc3c9088e158c2c486cd0d9e1b4432a86690cfa14ac50684a30a32144c079815b1435282e27c835b140a03d4505498f931e19da545c4f90e392a26364859292af13e44a2895703152a1e1b58376950b19f41b783ec9507162436484989503173420049458aae14544a24a258a2a289253fc4470b25266e4cd827c94fb29042034a7b8d0a0cf243cc3c9094121be4c1853f0999176e43c849c8b5309ec13f82eb018e21bc2d440578ba6176c02b4a1585e214641158a150b5129e643c83ec909f090c4274a6f8ad629ba53bc3d5080129d61b984cd10aa18ea4efc4f113bd29ce28a89830b5215ac4764a71879212b427d835911e2226c25f4a6f8ada2202536c889094129ae36b86dd0db62264321866909860de42998a698332010411481c694cf15142664a658ada168a306c3cf0c19297e145872692bf1514262437590aa13320f2c7a906ea1e8c1e487a70f4a0794393841b082e1e7c3d0835b06d60f541b9895f0c7a297c1ba87a308e611ec3d685bd0b5e16cc2cb8a6389c629220f2c1e505161e5252aca5d0a65291623985ae947715e422d859a8fa71f4c3b0498f909a0fba0f2c7a714aa1e842ad81e5131e291427787a906ea1e8c3d284ad07920dac53187ad0b7a166c22d8a3b09c616bc2d8831306d9298e28a88f114bb2214266498f94aa0dd452e841e83cb1ea41ba87a30f4e0f2452e872706ea1e8c170874702be02bc16f8761056229540f2857514c507963d0855b0f461eb44c78515094219d4340867b0da6188433485a311e214cc2a181e504d1298e52a87a10ab6297439382df0ec21e940d184fd095a0dac260868310aa13342878287115a1de2530c3110a45297e21c884d1089297652a87a108361e7c1ea83750f461e943d487a7095a0d6c1e4855b06d60dcc4af863b08e6263c42a85751445296e28785ae94b3133434b86930cca1b642008a578a82287a52aca55082e1c9a52ac4110f3e29541438778940f02c45034a558f4a0d6c3d384ad06ea1e8c05a8a5505c20b7c3a387610892068c4e3891e94ab02d43d283750f461ea41e4879d0de2227c3a38a0782be1124448489f94a6281c4c0816f113e0cf2529c17b14a309041a14a4f889229361ea83ef0802292e426865e9493089c29140eb81d61e9a26bc4bf090722a41f643758f4e120c20c879f082a1e8427787a501d70dac2ad83d5095a0d6c49484bf0d061a2c32e8643080a0dd4075841d0e4d120e24184190f3d120e3d2879d082a1e841ea841d0e4e0d6c52485970af219642bb87cf072224641ad84150f420f5437787970f361e9c32b88510c82194442a865d0aae12b41b584bf080213342d584d70a3a120a524c4150f421e94231874701621e9c29387a8948f0f541f38844948b16642cf857714771e7422d8a3a948715d42a94a418cca1a5a51fc50f0b6128f6320867a9447288c2d7458f8f4610442c74a3b88ca1f3a2c7c98f093914c62c788770a6128e630086cc8c630cd429a86690c6128de15d8794946b088c11285b0934309644d04a3384b604441544a29816228a441c8835105e149c518c4151039149e1ad84ad0ab60dac49488950ca2195c42a8641099a149c1b94a2f85161f0a516c9bd097d232612988c89457133c2a289ba9453209c224815f016220e44ec882e944f0f6c1ee884a819f2204324847d0b82033c47b48758b4621d429545218a4216c2512c18b10ee14b2511c50f0999288642886cf0b15287e2ab847b0b4528762c588770a55286e1fa89d506ae220250cc4bf0a8a0fb226cc293012a0a4414984d9021a17f41bd4a0387ae1104501858c942f11cc2004a1590ea14ca445c88b0931284e3b682dd0ea5284641184151031) (q (ReplayFast.packedGroup 6 0x298c27483bd0289298e038807904722ad20a2c30f09d20514511c241038201fc0a9c1530501051618784e90682051403f808d1446153c54a8a7a94470c3c1a08145067a13a4456852307060e3427184eb06da1044206846d04fa0a042cb8253037a080c1744a1987922bd2374c5910d9a19543438a188baf08ec37485248a530b2c0d1826884cb1d4416e876a84bf0d6c32a868704be2a7202dc05b0251097e133892e827f1ce439e873b027e099412f873705621cc437185d70e7e15d42cd8599095213bc29487288baf04fc15887310dc60b1415d872901d61494548833c84bf12b420c84150e661cd44948a2309f21cfa09fc73b0e7a1ce409f873f0aea175c394825f0b36166427785290e6e12942d98a630b5d14a62ba84ad09260f2457e88470e66104422d87350ab60dac57f850f159d097e39485750e7212b439e825f0e6e0f2455784ef09fa165c391843905c61c840b184a30cea1a0433b88550c6a2134496873308221cd42ad836b099a143c29488d70b612abe39e873707921ca42ba8739095a1cc43718afd108e1ccc20887350ab60dac57f850f0b6216bc0aa847306da0e041c6845b07a2165c28682e303ee07f41428721030e1c940b1897d10f20244557867895ff29742954afd87921a2c343867d0b731aac29a852b0666143c522887884bf15d4256872b0e5e106420a87330e6a0d6c1ea855b06d6288c05c872108c60b6c171859701d61c8c13380bb04be13bc11688f903ca1a0c34683c5079a217c30885730b71288e1b5855b07aa0d6c2ba84ad12520fc427786510b2e21542528a228baf15d439c873b095a1cf439886e30bae12a41708afd0e42106420a8733155624a439a44a98aea149443e859b06860cf41d384a9028e0c24466830f14a62bfc023825c95ff0e9c1c684e308da16bc208836c95fb1cdc1e48575095a0b8416f82d50e421c8c07581a3048e23e4341868d10aa188413480a31556104439a855b06d6079426683550a1e0f84567c5b10b5e05541b645d789de13f42cc82df0e4504fe39e873909f21cec256813f0e6e0f242eb873308221cd42ad836b0f36162c2b085410ad203ac54885b30b6211cc287840114821332548c319061229a656787248f3713e425686c70d9a1b3c42a863f0d0e19a4268837715a214d40d68a688baf111c2eb8846827f13e4256872b0dc21cbc20c84150e661cd41ad884707aa156c1b586830d161a1c0f2865d10aa174436683c5079a101420084cd07da2a4409f85170f35127e239849e9513113c0b18a8895f70f2457d4977909a21644bb4afb888e1ad42c983330da219f446545d78bae164a57cc00b0006003455f4af7807600f413f4af582be113c544ca8909450abe04f82ae95e706dc18f827a955f18fc0208a86955b13e45108ad093ff160418c825310ba09ec13e81b70816148c27385528c970954325494993fe101204fc09f155d1b2e14587be8297094c18182d304fa09ec0db81b5155a08ec120807f0d96052c4a481de95e309ec42a8aef835a26b2576c28b0f792b362b1844715992bae223826304ce164c47988b0931f058c224898e95d30e342364a578f7208b43b545a987aa156c23d8a570a2a06b42d44ae78f6e08b43b44ae58f7e08b43b84ae38f7a08b43b74ae189f2291c5684aad85a6297c19d496792ce0aec5564a578a2a155c4d68a570d26031c36c827d05d623ea56fc25504ae1a7a56ecaad04d12b6e143874495b30a1c3c24ad7850e1e2256ac28b0f6d2b4e143879095a313e447c4acf850a1ca24c7c98f09392b3645882650b192ace27c8563156526be2aa89ae95970a2c3e04ac985161ee206fc25701bd2b1e1438786956716242aa8ab2958b0a1c3c140df9302037a561c28b0f692b061458ab6957f0a2c34f40df81be01fa55ec3bf077a16ba55dc07f119a0d040a485b295730a1c3c74ab795621dea55ac18506812ace28a86c710aa26b252bc47b0a2a26b434b86930cca1b6452b840295630a1c39440df81be09f2041c3b50b761704337836305da0a4419a820b01061712557c14b01c92ab630f861b0ba21b344d54aab817202bc3994aa98ac6113c43d4aa7859a0b0c3e149538ac6254a552c35b0a661aa4426889912492a8e1458748954320c4496881294b30a2c3dd49b586d6155c23d8a590a7e15144da438f8af616144fb4223843e088c0cb425d80260044004838f04ba27aa54fc8970b112a761f88545097d27e625e89f907ae0fc254dc1ad038d12c61e48498895f12bc2584a99848208e44c0807f152f036c1404a93841e08342674a81833e170252fc17b14bd298612b827a94bf05bc03f4067825604a41d48066886305dc1a14087861e0cfc19e81450c89011e216843114c216ba00dc01b008d02160438085094103be1b581e481d703ac3bc828701dd14961208239119a0cfc29284e8948f175c0c54a2d86d6101a444c5a7111212724e8c6d7113212fa4e4c4f914591e6e22088808f2f260c28a89d081df03bc39346ef8cba25ca0f2c4bf13920dca077c41b0f3e07943d586ef0f2e1e6c0778417083a194432b87a70f4a1e843d180cf8cba21543208851019d03be0f287ab082e107420d87a10f4603bc3cf4a05889613fc2c9499b909a0fb243bc5630b1221dc47846618cc2101a073c15301cd21a654084988de311f423a88808b1f) (ReplayFast.packedGroup 6 0x98c40542758ac60f8401e834f036a06dc1e4809f045e10442aa851504c6202c3fb87d50e1a1fd422388771436222c27784f309fe1404239876f07c608ec33981ab04ea2834040805d11da082417b82d101d509d62a88275081d08be04f83e10d961044406882b0ff61c4c1e48841140e20d44ff8756813f0a2c1f0809f0f721e6c365409f85160f240748a230fb21c4c38887f910321fec415855708f628bc28c8771034608bc41a89ff013e1d5c075815f015e0b2412384a104d21884340422f8792158c54182cb117221d4225843d15161b44117867d151e056c43c4519903211ec2ab87fb0ff21c4c3ec83c903c61a2441a8563150621ec43a844b087a1d5c28985190c6e052c30a80eb05762a2c0c582330da205944f64689903211ec3fd871301d227fc04f875712b203ac0af82eb0ade1a22517c7fb0e2613bc27c84fd106a1dc416f895913b6246c2cc82eb02ae10e42b0888894470f2407485550a2a1e6c3f78707102e098c40e89ff0ea202bc04f80eb0ade091c15c8a170ed6256417585a50dbe1b6c4d386210cd209a425e88f0942f13f44938a0f913623c204fc3030af6027a131c5150ac613e44788a1d0d52098c44c8ad090f7057c22782cd10f528364c0899d00fd0c5612981b7062a09ea480ca0f07d9027e16a82531202027c13e4a0b85c211a42cf49278346249a4ffc2e1113d256616f895890ef111c2b183c90aaa14544c1887711161b5c36e86db09e613fc42688590cfa193c3348acd141a14cc2a28a9311d90f861e48ac501d2054c1f085550a2a1e6c56382870dda1e2c2088ad910820d6c5038145134e1d141708a5311220bac18389cd936e03aa4dac9b7134f12b436d8a6b0c9e2bba448c33d067e08e452f48418ac6282a3cdc51513691bbe058892a8d1329b447043e387c603842074605895a269a1e5c3cb094117362e684068baf12b434444e786b20d7c425428986d60d6c256828909a1054613f815104f50a263488697109a199444a80ed12e50736561873082a72b04534414595a61cfa09fc5630b450126426892a804b0124012813f028a2ae2024c025159604fa012c13f033a2bb40ce8025027e054c20a84110092073452c80eb0ad2282c56a41cd93fe0c641298a94809313e40248289088e282c1ad853f0a82135a0a9c19d027e2b04012819d039a106427c813f0d96296456484ad0ab60dac1e4879b15fe143c0a982bb01d613862c083190b61054e256855b14b20f2427c836b15fe143c2c585610a8216bc0a98a16839b04fc0ce802515aa2b2427c81cd0d950676012813f028a0e2c27c819d0832105456c8ac7039a0f86143878c839b211c2ad852706d61a0c07686ee833b0e2c1f08ad683230934256855d035e07340ce84d103221a42254c405094b199430243fd8a22073c27043e189f20f841fe8adb056213e416982dd01d615a42c586cd0d0e0a1c3af81a313990ff656284f907c22b6c5298a23119a149419e43f986860cf41888a5e87c3286415882bf059e03ac2c08309157a175c19e42e587aa11540588840804b04fc01282e5028a0e2e143878a85cb0094576813e804b04fc2548a2f004a2b02144c78905121eea0c3c35b0792283c48f40498f0a0a243db4025827e00942ba86cb159212b420a841114b22b541e4835b00920de407a80f7030e13bc423868d0d1618842e8892b07e2247c2a484390b362bf4158874904d2068c1718762830f0f242ba859708722242079c38315d101261ad83c90c7a18fc42688990cf212fc27785970872247c07984a2804b15d409f83fd0d9612b42ad836b009211cc1f0802514b2107c1e483f90b2e13bc0a98407080200cc25283490c7618f40f2885511320d641af84cd09a223e41db8511031a289a0a9ca59079211cc331865d0c8219d454380f710f1012609f86cb06d6156c2568af90aea2af42d985af063e25f42878523099a0e0c27384e30d221a5c2cb8599109a190c33281530aa6095412b838b009212944b98ad50832119c1e882e5030e08f402e8090894b03c40768a870a4e0f2456a841914b1054e21c83d307ee101456a80ed07dd009609f83fd0d960dac2ad84ad0aea11cc1f08a59079200940d684d10d2e190c3328a8701e2101a012c57502a600921f0c47306d6156c20c84a515aa165c1ea84ef080207de52e8846804b107c012836c82a70c840a9402587020e3422d83e10b36165c1b3850d03ee06ac01281c6945f12a4517813e94bb1994345463182ce0f2431844a9827e051452e830901d62b4c2ba8abd155e288c2544aaf85620b8416f8287155d29162878a44955f1e343a2875f048e02bc548c4fd034624fc47c4a638162149a52ec145027e297411c833d06822a442ba82e10b66129c5314a9195a604fa52ec5a114ba16f45694a5d94462af42d985b108e6143c2918383071a138c52e88350f2212b453d881d0822123c408807f145209043ad8a5f068129ee2ae836b019a29f42664a5d957a12a42cb82e105be12942368ad708220db4563806f157608a4143878d0ebe0f24256855b06d613f452e852e94470a1c3764145861e05144bac03b09d300f41404145861e29ec27483bd12ea051452f8a23068129ee1878079114e2bcc2a782570b6610340724975882a25d403c88a715e6095c0724975861e13a41de84a7091225d44d44145861e)))) (q (q (ReplayFast.packedGroup 6 0xb6c2bd801308ba14342ce415191be15ec0e481fb02a220c40cbc57b03920b6c12c800f1262266c2cc859b08ba065c00941c9877e0ef42d7880482a3237c16d857b02a220dc49885990a1a077437c82850f19054646f8151050a07220a8c1b502a1072616d857b04b2003c3c98931133616642cd850d08ba065e25b84e30aa616bc20483e482a30b6c2bd8259001a09ec1758319100a1ddc1608151045a249c27e81a30d1a1a1c31a86110d56079c0f481c900a20ab408989bd032e0cac29a83350b9e0f040ab8741038a25ea4dec4b7124a0dc24d3c4fd1379237e46f89a70f85237e41a880103f61dd412c832b050a1e440da827b06321f0c11688df107a145441789bd937a249a4d3c801001a23961698a53060e224246fc4fd105d05460a8831500fd1b1649786870d560f2429546a58d4a23e2103c80b016a1ce20fdc6c505ae00340ec81fb11ca25a445181a911be081c08789a691cb0b5c0ec81fb139a0a92362c2d703f60764006800711ca004c36289cd821e237a4ddc2c506dd1d9616b81fb12d20b5c00681d903f61d9412c88df021e0a9415688a3069e269e1d3812c8ecb0b5c0ec81fb0352081a0fdc00d000e239416b806503f61d9246fc00d12d208f446f49a5840a07fc27781990981266e2bd887e8d7720ec41c82238ac623820fdc1d9001a001c47282d704b2019402f8013060e23a425b86c50b06053435d83270446089c0fd84ec92df1eec3e087c50f361efa4b3c50b0a12004a4aac4f9098d24c62ba89258b320e9c2cd48ed870625ba472c2d7022616143a588e4860b0c1415246a58a2a26f22d1c5a7042a168a035c06b0d491ba61ad86e8917b213442c8a9e8d8b160c36248b983ae07fa458c83105de1e2a450c45507aa1f92445c2d7055110de089843690f7116c2cb457f809a040a144c55b0511011e2bf80468f6300343d848778b0215f42bf838e86df111c2b1858d0d8e19741ea855708f61b3432a83ed0da219f41b744e7868a139a023c38d008d211616e88448c1b0ec430646f1876a1bc2210c573084121d61da88ec845f156c11742c7858e2a2206fc00b01bd21c61a48a2690831ff44fd476584b21d923e7caf711411c0e15f89548d27159c50140d7847a035a344c0e902a51a061628a368bd30b742f44627850a2ac21ddc76707750e3e3ce87ce869f160c1c7403f807e0d3a309c2d7026204ac03181110cd50dc6402800906e117ce21c83ec819f0d6c1ea844707da194406786568be312b41ea836b06b613442c7c58f07e1174e34184c28b97266c31e455183b60ab228cc5090b310f861e48372875b0d7c0d384c286e3201400980110cd509d63cd881683e30174002802d004607c40f581f3055202441d681230229098e1b5822f8cba2154533840481f30d6c1f840e38606094c13d40d78356269204fc22f04ea0f8404f80e31446104451183c901ae1c0c4058519102221d450b815f0ed221044ac867505d60c0c36989cc81af00d43cd85150aaa0a2c1e4826b016a098c4f48371095a29c41ad8551123e269c1f88a7511e214cc2a083d9076613c410685a3133e23b423f84970be2011406b83790be603e21b8c0b5144614542aa83c904d61c3c3fb87f511620d3c1e985410a8a0f642e9882f13fe1d540af844909460fd444586750d0211cc42a85cb081e1334063837101f1174e05a89e913aa00d428a855505160f242238877143613cc27f83f51116084431b837b06ba11fc31385c705fe06344b34263806a14541e486570caa190442886690cf223c42998229041a098c38787f70fea1a240ad815f02ca174c3aa861313fe08cc280882e8d131fdc38788cb094620bc224887084c712b41ad869281c7027c01a879b0a2a155413a828b07920f843d787b315da1ee413184ad142e1f0c3b184110f6e02d41ad8a07134e2a8c17180e30452154447884ef0d12195c32088510d270de449884c28d130d6c48f83f1087215042ce89830a9e24722a8c6a90d56213444c863f0aa2097a071c0b50a662a9435486ab034e067c42689f904bd027e13a83e1013e0a2c07185150aaa00ec37a870f050223244d682eb01d61a4c36c89b681c71e6c14583c910f6205c3fb87bd0d12090411c898100fe038c140487b8f3614542aa828b0792098c43d89ad0f721a4434b84111132190c3db8551108d1a2640b87bd08221fdc28a8555101602d445885410a8a133c34b86930cfa1b642d282eb0682055c4658689117122c63fb88b1137622e6417887193fe1d5204fc5150aaa09d414583c907c2194432b865510aa1b4c3348679135a133c47885330a7e13bc11485a505d609ec2a7809f08221ef4405834102ae232c25188bd105d1a2622489bb09461514438867484eb08bc3cd85150aaa09d401e81ad05160f241f08689102e1fdc3de882f13fe10443aa880b02be112425186750cee21544268a2a8d1308bc13a83e1007a06b4344887b8792155428a8a23142e26b4348869710aa213444c86430cfa1a9c47885511082057c208887590221fac4ff874e90830f242518439082220443e5c7cb0ed1154625680b506b627a453a8379124a00dc1d985508d1306b414583c90f5e1bcc3d986cb0aaa145404f89ad08221a4434b87b7109a226432180b506b6211c1bc89250aa3010c0cf89f884eb0f2413a86cb04c62bb228cc3c9101a) (q (ReplayFast.packedGroup 6 0x7ee00f81fa8f6b007c4bf47b1803e259a1fcc01f07f11d9600f87648f3b007c54c4783803e22423b3c01f13fd097600f825c8297007c0a540df803e037a3a6c01f14191cc600f889e8df7007c4224525803e149236ac01f14bd1a8e00f89ce8d0b007c4ed4009803e0022008c01f0021193600f87e28c5b007c34245e7803e1ec2289c01f0da9004e00f80128867007c4c043f7803e228a1e9c01f12f90efe00f88e8877b007c46643b9803e25e21d7c01f118d0e1e00f87ce870b007c42d4307803e0c1a03fc01f00fd0df62ba858103dd0d3e41a82c50f7d0a6e29d85370513111c27642798eee0b2c41e4117825204c4219811683e701940ff8999005604c20f7c0eb0d020acc3e141df8c9a20f20e6c2b701d5072615980eb04a6161c47182b104f226842c382b105820b0c15980eb11c60a9c0e48991039a077c4b585b10eed077e00f89930d4600244f541cd926211a43ae41c98b0e238c2cd41b9856e09a20cbc4ef121d054642884be822b15542ab8819082a208c04f8832819f28c441340a18af6167203dc25304fd01ce1ad8918803f007c0e485550ff5007e03d87f300e61fec00f807b0fe6107439887ff0fee01f605a852680f71fec00f81c90f361ffa00fc7ef082e007a027c847113614aa00fc1cd0392033c40087ff0ff6013c3f784150fe61fdc1e4801f05d6256450b8766809f1fec0e487ff00f61074027407b819e20043fd81c90ffe0ee41de87310fee1e6c3f981510e9a298c039c4190fd5015e44c8926809f1e6c3f9401f803e1e743ff81c90ff6145420884150fd61fcc1ad83c91369007e00f804f0d06007c02b80cf10020df41a7838f09de0b542cd87fb070e1fdc248855307ee211c3f5401f819e200416a828903720df41a7838f070e096412d862d0a1a08ec4ac81ab038e0a6c00f81fe809f2154067880105aa0a240dc837d069e0e3c2cd84390ffe0e1c1dc83bd00ae013c316807b02a2119c3f987eb0fee1434039823b03560f4c0e383c906b60104480404f80ae2154067880106fa0d3c16a8005009e0ab40508073870e12442a9404f819e200416a828903720df41a7838f0ff607243ff807d00e60e1c0ef81f303de071c3fb804f128a065a03dc057019e200416a828903720df41a7838f0ff607243ff838500fa01ec03983870c5a045415681df03e607bc1a181c70fee012c0c28945082a1fba02bc0cf10020b541be834f071e1ffc1c2807b070e003c02b8115055a076428641b9819e0df41a787ff070a01f403d81b9043a003c02b8259022a0ab21c7c2d50b310a26067880104db0b54071830303820cf20e4c0cf100220142ba81c883cf0dac1f041dd8a26179a0cec3cf13dd033e067819d0fe610543f787fb0ffe10643f587f709f225140b3c857108d033e06781670f6a0aec1c7419d8ffe1fec0ce879b0fdd067620887eb0ac61fec3ff87f709f2079a067c7fb02ce1ed43ff87c70df60ebc0ee8805033a106c20e84170fd61fdc3f980cf0fdd07760ee87fb0ffe158c43b898283bb01ec17583bf100a0a240d6826d0f060a0413d825703ba1fcc20a841d01c9077617583bf100a1ffc04f81dd0e610efe1de83bf0b690a263fd87ff11621cc404f87f3082a10643f787eb05121fda458c1dd083a1fca0eec19706de07721c7c38f1009059e16281670ff522761b5840082cf059c3ce82470ad21ffc19581cd082e1fbc2ad87f709f212b42c586c710be0f540eec41b0fd5059e0b38805113a0bac177878304a620143fd85550ffe14543fb84f903ba2bc4363489d82ce20142b187ff113a260c3fd489d900a158c3ff88778dae21642c584f90fed059e1de83bf10ba059a1c7c387070a0df41c783bd077e21dc18485b68f2f14042c5463182ee0cea2f0c54113ad13b61ad84f907da23cc2c444b98a6a097c35543df81b209fa0f4c4ad06d622dc42341e7888e178442341dd858a062a0cbc4170fdd059e142878282a305f423184aa80af096446f857b05b6015c0a8837d070e1ed42cc859b0a1a076411d82ad02460d0a0a8c00d11ca05440cb87c482a3003447287bf0af60b6c1ef87bb03f61d8c3de83c9142d015e46f81510b4215ec16d83df04b2015c2ce843908ce11a422e816703ce12dc0ee84ed03d20a9a0b3c259070e1fec3f987eb0fee12e40da85a90fde241c3988167016a276202bc57b05b60f7c27780570ff61fcc26384670fd61fdc308c8470792283a263c57b11b912e614289be87bf118c2cd41e9844e12e202bc2590af6131c0f384b70aa60e340fd800f09de015c1f283df03d20a143c543df836a102c13f4057898e079c12c857b096e154c27781fb07be0cac02b83c10df21dc4572882303460f1c1ac889c898f0b6c2bd892480af096408c83d30b420cac02b83df03d21dbc571882b10420b0428a85550a5a1a9c42a84c70f2e18c429f8739050a133c3c581ad120d131e175864b116107a619581e90a2a131c1168ae7108e1a1c3558a8d0ed9131e29686a91132269c423876883d31dc4572880d1046068c4978133879223ba02bc32b07821be43fc87110ee22b9441188190582068c2ab847b079214d450a86a70d661aa4358865d0c22226433e840303d2131c43c813306be05a402b46f98a2a1be43b6822d134d1be628a86f9134e1e6c3b546f986561e6c52b43c1905609d441041e783f6) (ReplayFast.packedGroup 6 0x1d5a019c69b0d3a176433f4017804e22bc20d841704d6040c03d80eb05da025413e8243074603ac2b781570836105c0748017043212b4041847b13861b5c36e85eb0cca19f41a483d5006619b406a874e8107105c20d8219095a03ac159856f119a1c143e684d50ea211dc23f80b9089204bc496819f0ca2196c311885f0c6a17fc1ec8083023902560a38189064901ee0818027115e106c20b825300f62bdc13e838705d60fdc046809505320e8e34d869d0cfe0b9e23d89668533106c20b81bd005e0d9410c838107060e941f284910aa615ec14c82090f321be4402880e84331fcc405412f882e23343a8881706b624b425689c6812b0254161867e812b0ac420d81bd005e0d941d183a5041202844614027915e106c20b831701d615bc17686db004e1c443ec87f9101a206434a824707aa1ffc23d89c3002e247c36f86d7088a10ec31285eb05260a4426f818f012a212a013c31701d622bc20d8417004e012c34d869d13860dac36e86651085009e45783170db603ac4bc84170206055c3f5816d0486153c46f832504e608640e383c1004e1a6c082c79b0029009e256819905da15bc0d580270f3211ec4e188890dbe1b5c21c862511320a4c082812f09820b9a1e0c3c110591e6640b86f910351b6e3cc88cf0006012c1e582350356147e0db81c6862f25e4129851f12120c5c57b807e8bdb03042f6420d92f208322f7c5bb0c0e06ca2f6c0bd0d71135626a87a1129619d226ac80710e61d421e5c04b018225e4081820d82da01fa06ac2c302c611ec1b5856f05da270c12388890dbe1b7436d844d087e18d431286650cfa193c19a8293080e10041e58107012a151406a85ed0bde18dc155851b041a13524bcc04d02ea040a4a5c6d3129514ee0b6853a91bf25d446f828092cf11240b188890a8214e24a5c56f13b9247e3d38695009615bc176810302ae2222241c4ad06b6120c2614919906a0d3c1b744cb8af6132a48bc41b0e9d233620d880690fb167c2cc845d08d215dc4664089811205aa14dc45d053500ce0198037080d21b60058111131a01fa08bc117029a04a2422c449017226221e5c1610795210e23d8a768e9b030c3a643eb86b6226442683eb123d201623d83d506de1d6c417816308920d6c53c849c8fff11ec4dc886d11ed1fee32a867912691fce40b87550bb311ec2ec47ef87aa1b5c36e884d0cca2a123f5c0ff09b11f3e05e80c10d6d1f1e05e80c10d351d3605e80c10d3917661ea853889b305d41c341398272136229ec1a30ed914e605c898e8a630c3c4ba891689d30024009853c853711a400441158a1e08a4298408f82fe05c403f40318062023c20e8031011e106c20b87f3100a04543e787ef05361fea08ac08f082e1fcc08a87c70836201429c857509d21fbc1ad88430cae214425f84c309de068c43e82df0fd513a621c844909d2166a047c11512fa105408a897d0bb2104439987c70e6e023c39e873905361cfc2ba82e10e991f1e4b389188d7b20ec2ab881a8c3b13e4510455f89f2291a018c031022a157c20b85d98e4a157439d453d80221aba29dc17500fd14de0048011002619ca21bc6bd086d132e16c859887ff1db428488c687e315d42d8403192f200c40e4c417004900c608a897d083a04544be88010a7614e43f9841b0fde20141ad85370f9e1fec1e481c90062099c261868b0d0e0ffc32185d10d5620641b983ed099610e4422852a80630d6c29b87cf0c3a0f242ba853b07e200c432d865702d208c431a8669066a1f1c2994031879214dc3e7835b022a14ec29c853d04d20fc40d181a70cae19543f5864110a219e41bc8373097e00c41a383b309de13c42ec8599133e0b8c49a81630ffd187629d85390c3e18742e8885107da224425f41c98b420b0415987eb039203aa29bc537058a111c4a5884292ff2bdc1e983ae831301c40c4497d8e6a156c39d47df88361eda1ffc35b07921a2c34386430ba219f4355837310860ffc21c887911760ccc3ef48438a76210a4bcc85b082e045448c4967882e216a462c8c50e51216e42d85550aae206248cc7410aaa1cea48bc575010d243e40e82bb0f41241e40882bb0f3d24063db82c510211e66159879891df117423489be8297052c01e80e290a7214c26248e988ca231a472c31904a60a0a46fc1b700fd2376232845b06e1236e15c875a919b002400880130d35231e008800900261ae245bc0110026002434a421784a6236a043c08711590456074802501d204544638411042e20f434788b6918f009442d421781d2009410b474d861e22b42d9840d0916229c291838309c611b445d44e985c21ffa10bc1150b7a0a2c3e288370ab6207c20888b7107620c427784fd122e1662047c30f14120cf404784e90a9e2bdc13d82170e9913a618788ad0b66021c20684e88df71bec35148b7822a14ec41b8831102622c642388a900e521fe2de887e914720844238822913f166c284845d0d81072618c81c8912310e4422487781d2009242dc8370ab6207a422c4ef11752016406855b100d13064f084c08fc71194460455f8fc6157a400c7b90ab61efa3ffc7510ab61d5a3fdc8330fef156c40d47f39046156c40a47ef902e156c41547e38aba1f8a2afc78d0abe20623e7c7cf10391fae3b5855b0ee11f8e2ad87868f9f156c41a47c785d628fa00fc01f11c9))) (q (ReplayFast.packedGroup 6 0xbce27c835b0b161b3432a868715390bc642a84ad11fa213c42f42318422107411842ef90a21f9a176c35b09f228844aa42ad868e0d2c266426787aa2272118c23104221cf420a873b0e6a1ce41b584ad06b60b9c17e82670ba508c6108832b046210740a9423184621074108423185da0bac108872704a61cf413e827b018e06b439d85150462105439a423186d625cc52084d284230cac2d083e7003107d62cd857b0fa5006600b801901121eea099c211099d028628588c081131ca404f8aca8033005c04480190516005c39e40198032005c09980eb05da0282099c01902660bac177828b002e1cdc39f8725088e094c39c827b0e7606b45594133802e0064050c28b0e6e1cfc4628563088e179436386d30991006600b801901132b543994019802e0064145873680330a2c00b872f0e561b8400c82eb05de0bb417982f10e4a03ac129832d065e25d413d83150e7a06b41e4873b0a2a1e6c39a8533133a1a9c358807f10aa19f404084cf126a1724259899e80330cc400b81330e7a028417180170e7a0f24370872b0e5e0224393824709b21b7c36b86dd0db2188442686430e720d6c12f837909f607d425884f10032099c0cf89d5109507d61ad889904d202ec05584c3055a0faa050c7211556058c224873b126a19d433b86d3109a225c4c14089802e1cf40448739014207d4277815704be18bc33c86d9066a24d4222823089b315bc264c9830e7504ce00b872306621cf426c81330991136639181a30e7113261e4822d0e76145429986a70d661b4c31089830a8609a2099c73d0e46099c09987388663005c1984231845608c4370872b0e5e29cc39d44b988d20d26285859c86630ac4161872105821c8c15980eb0e7215ec39e8331011216741e484ef097107d62bd85870eca1674285850909d2044c096806303ea1b0c35740898b0e1d942bd846908ba0e8c27486af0a12076c4c54017802e02243c982850f890bf628a88550da621ba044c01701121e2414287ba8113106c044418983121d4204ac78f0f361e1a044c0890f6e005c049c2850f0902260498095002e02243bd413f89b21b32044c2450f86111c2b186f30f6603a420b87b908f60f541b783490fde04fc2d18aa705fa022433a865d10be210c26487be812b024c00b809489b31a1c32a895f07d9025620b82850f2226ec3c340938126105c04a44d589fa0f243e44093850a024a260c22d126a18cc19a44b181562802156c43b095d024e00b877b01260ab43af445b834604ca156c7850f16068c3c7813389fa08b409987e68127005c3c2877b0f021df437584170f0e11ec1ea85390e8a024c3c582ad01d615bc12389c30dae1fbc42685eb088a10ec49080bb015612ba156c2e30b0e1d9415686ad0096030403188d9005e23bc486836481271dec20b878707aa11ec29c87450f021df43758199035606a43c586ad01260ab4075856f048e0acc4e186df0dae1fbc31085eb088a10ec13480bb095d0fde11a88b887cb11ec25843c186b6172c1b94327815623aa156c57b05b602f412d811114660ab40ed81d7064e04a4095806508ba00421d1c25b02221544008438788b623a2044c49d01121262193c147064d0d2623d84470fde088a0a8c6570a7e0542192c35b0edd00ce0b18032862f095c35c42998bc2100a10cc5d706d629f20c4c1890ead08363cd8806825f1dac3cd877281f7116c3f14017802e20a441b8417103e1f1420d8813041a1d7409780fb018202f4457866a825f0dac20d8813025e031c4b986630c8220c441d835b07c108361ea8163017211241f786550cf224d441d412f915e0dac106804b025e19aa106c979115e106c409871f02061364106816d04ae06dc46f8831107619ac1fb84ad06b60f240e381e5035613f43bb41058352071c11a823d00fd005e00b8823082e205420d8809020a028c14c41058836005c40488230432105c40a81050ea602e414c42e787aa0d6c2c7894485330f540e188210d220d6c3294219882e20541b5841b1012031c4b986630c9e070e41089451049041620d80171012105c40a83d510460c5c3d1856f048e208441284ad00f72514327854a802f106c20b801701f622bc03d87bf0f721edc23d810506d6009c3a4407b8836105c03d880d10320f5423d85390eae030405e869480f7106c03d81c3020b0304041c0bd020901ee20b87c70105005e20b80950836105c00b807b0836020c0e1c0d508f60f5429c81898f361d62041c4170ea2058c20d80830431005e00b80c70836105c0c4880d10320f5448c847b0806197443586750db2270c07582db0af620cc2cd84390961062600b841b0312035423d80c7082e23dc331886b0c9e1b644e180eb04a6070c13d81ad0bae0f020e1c0c708f623dc43586d9138603ac32f8899082e0bac47d88e10a7e15841e086bb06b612fc16d88668313105c46688170f32206c1e48515009e13bc27c881d05c621f200bc417002e02564b787b8804f02e452740178836105c00b825704fa0bac0138095101a20641738756812b009c12b827d05d609fc0e1810302ae0252097c257038609fa04ac41b082e0864041809501ab1e6c407409588f616a44b387588107105c4668751103600ce22487fb1259009e12b827f036e002c10681c30205005e457841b082e009c019804b002e01ee40688190bb2) (q (ReplayFast.packedGroup 6 0x2ec41a812b0cae1954334867907ca20dc2de80870f7e24d424c833308e6296c29940878b7a22b4043830f008e0b842d980f306da01e4291412b87aa021421c83788177106c40680850872161c095834f017619dc19189768177161c095834f0062124c00b87bf010a106c23781191066203420b881907aa0f2421c87d90e22232c24c832f02ba11d40fe83190f4e091c4a385690d8e172c4328623017602ac1488293031e16fa0fec085087220cc1e4849908e604ac0188493132e005a095c493010a106c2c388ed10660f2420b88190872261c095867709320f942398837061e0d044d885b48257021420d84930b0e11bc21c8859128e052c3d340ff8606094c15340dd85be1462042c86d10c6037441a81fd0fce02140958757108a195433c865710a2112441983e5106e16f4415860306b603fc16f89048257244c17088050b350376095878d010a07f411f844710661c4c06e881907aa0dbc41b830f11fe20ac1d784ed04a615a43d3412b810a07f411f844710661c4c095875701721de433b848d0ee2172c1e4856911961e9c0ab82d1020112362238833048a02140fe823f02561d5c05c8add0a022bac1ea87e6825702140fe823f088e04ac16987a704221b3432a841710320f541bcc3ed06470d6c415412b83fa05dc042871302560c8c0a687b508610c8e0fe8177010a08fc389833b0a4a20dc20b87f2847f1c4c15882cd05760b2c3ab87a70ee205dc4b1812b060e043c316833a8423111c45a41fd842220d40fe87be842320cc1e487bf0062124c00b86f9117613bc415825f0cf216e20fec833058a2bec27c882a81ff13bc27e859d05be1dc206fc08f01fe229a06ec71301ba0e8c45788a7011e037c081804b0d290216042886c823f047c182410186860cfc11f8306810b04042b38835010a1f9a080c7e710de20340518633106a0216437880d10560d6c41983c90146248432b864106f2010432a86790cd2214432886d30cba03a42498713010a20dc32c88bb0c0604042778535125e241429582290332219c16f81fd0a12142c28781c7116e0f442d885af146a12344bd83d3064502164068833092600c43fc87110b4208442c7847b07ca21ac47b8879010a11243d389d313ca05aa319c8330c6620aa2b3c2bb05960b343d385670ee1172e4a687e68acf1d5c05e80c10b9511062b3844090df106c436c73b1066027c012883690d715ec16a859a90cf078c14682d903e9218e20d880c90af0c2419e463185a60c0c31842058daa0c140eb81210409213e2b3843d0b11008e0118090908715bc4414797857a1e5a3f3c41710311bae37587e6900b15e42bb88b68fff15a42b187a7061220da1c2c30b07091fee1a1833f061a1ed23f9c36f10310d2e12a81b5069625fa3f6c0d904ae25e44bf47eb8526218c2c547e585ae0c1409641dd89f212fa0e7c56f039e07723f1c43512711f4e01882470ade217a167c44f059d1bfe1a1833d02fe0c1a2d6c6ff0b5a15144d947cd84460b3436b885912a51f2620d880e83e30f741ed887109ce07c23d9c3eb10ae23e237fc9e30b59180e2ba859a8a4315f4290454d8c06236a050c0a10ec50fee2a685790aee0fec37f800906cd0a662ab865d0da60a623d8c56f13f91e8606e82168f3311542c486d1016217441fa414388fa041c203886b0285028628480a08f0322ac134477d81360aa226cc15f09b1186630c8588859f140416785928acb159427b85888ef3213442c89aa8b4f11ec203413b85f20a4c09d85a68b4714442d1430585ae1b540eb8304803300c42de857500311d962d48950811310643dd841b004a02243e24727837a09fa382c59f0b3615e43d846f9883a15d400b438187020e3428646eb91522482082c1b5020901ae1db806b09090e5e17184af113e166202cc39700b11b6e12b89a28d8713e440545f1835617c21f0c4f914310d1e404841110290d161a3834507c11aee28286ad834623e2349c1a3155919b62878a7a8ca7069c54040a789f2029a319c4f9125214fc17940a786b61a4c25f853f0a8a175447980a687ff11741ff462f834624ba309c245048e1de2304c31904f513ae1e784a2844313ac11085228be3017410145d98aea16043d543b5876a17622f2c8b10a820bca2f0c9211496099a2ecc3b314ee1fb22ebc435110d174e01287768b0715e400845518b0615422e5c1fb0d29151e00580030d5d13162a384c48b530a2c274444188820f5c3f245a3896613322c7c031003115fe0d689ae8943128451e8376805b00b41a644e98b420cac2748539883a00c400b445188a21cf2274c0310e7608c439984190e6e137e39e841108a31e6c39a4037806e00d426841f18a0612fa053c4f909da114405340ad870207c200ec0ad0039009e018802683d3156c0f443fd89ea0ff20f8c06f03e100761af801c89b30b3455442fd8aaa0bf210cc55b0431132616b886c84c7156c13144b983f6184a1fec57107f90f2e00183ca820b003408244b18ab617c2257c2e30971099e2ad826687d7156c2eb405385ae014a1d1c17f0afd0e1e22f8386871f15ec1c7434b809a071a19ac983095a2742178c4510a061622059c36b0cba258417840a786b62a7425f80a7016612ba198c60903650c561a2834b097d06962c28a3280a70e8c2c18010803b014c0d28043003a2712118c28b0461) (ReplayFast.packedGroup 6 0x1662095c0571012011c145873700621f443f888210346105c0428825102a12b41b584fd045a0a1449386eb06b60f540f287890d0602e40598483134e0f1421184db0855011e02b8809104e1eec09588290b7a0bbc02388210eda0d6c0d181c3087221ac30188bb01d60ac417084ef048e1d4c48280b9127d011e16f80dd0c0624c402388c685df209c02b812b03730094414412b90121eec1778737016a20843dd835b010a12b40dc843907ea195c42888a3098613bc0cc81a3071e1db416f823b12b2166410482010af215dc1d4821f025506e6256835b10d603ac12383870b3e166c2778577108e0d1c346876d0c42068c0dc438785620b7c29e878085df208420b881505de21ac0758247070e0ac416f82e10eda1d4c0d180b910c224821c3c417102a166c2bc8577118e0d1c3b6882503461bac05180b912261d4a177c8210872070c3b682df02e203ac20b881507aa0d6c1f686510fa612b40424243857209a20e1c417102a0f540d1835b07da195c177882480af209c12185a90f7602140e18387068e1db41f38056868f0b7c382864d1236166c35c850b0b05070e2d487bb0aee03743b683e7010a015e41083470386209402b8690848720a420d8024814f157c05341f786d6156c0fb89728447031c208841b0832206c39e882501960334064878f010a20b43fb82230eb2090c1fcc0251075090e25688c90f520dac3fe87150fba0ef417b82430cba21544b2889d09a213342a481ad0a360a040a880810b8a210405782b90ca60d643c0424386d60bdc2b7815f0ffa1c543ee86170c7619d41f285c507f2146c2d682eb04fa090c05782b90ca609a217bc56f05ee14742d643f987f2126c1e1884107b6259408585df0cbd0fe621f844d10810f96022894e844720b4208881b06460c1c41c82dd0ee625c40d187b311f206b434182810da60bac187822310750f4e1668952877f197442a8948877b11ec208881a82e304041bc817105110ebe23d84d887331f2439e400380061fea043c003010d037e00180de823f000c08f4101800604021c4c0030df508160018204870b000c3f2430580060c121bfc0030a7500b6001802c86f3000c37f4353800610da047c003011d007e001801e86a3000c3da434f80060fe21a6c0030f390cce00187828647000c3b3430780061cc2152c0030a490a8e00186d48543000c351429f80061d2a144c0030c590a0e001834c84bf000c1a9423f80060e220fec00306a107860018512831f000c1bf4151800610ca09cc00307a5048e00183be81e7000c1de40ad80060eba03fc0030c8901de001830680eb000c03f406d8d86203a01cc00305ae0e7c1d38063021e048c31681f304120a7c0eb82a3054202b403f400d86562afa005c44706b613e40a885410a8a1862001c00b000600340c7800d0006002c09c86b90e2e0f240428673095a00e42ae807700ea01b420b841b0d3622343cd836b06b603cc1ea81fd0cd5063e3578287007105461ad844709da05441f641398072003420e82870a8d03ce1ea85610cb20a2438d403d861216042d9403b861203ca01cc6ed001a000c005813903c200e400680030016106420d86b90a8e027c38b4039801a002c001869d0072151c05a8717010a1c3c04f85270e16105438340398dda00ec01e8139031e003400580030d3a0a04175827f0a9e15bc0188039083a105c35c870708f623843f784390892166c170867e82730034001800b0d3e16a40068003001619ac376823f02721c2a11fc0390aea000c006800b00621c5c042870f095a0f24012841b082e1a74383835b07aa0dac0fec95d148a29d20f0c66b061e25d209cc03d001a00ec20e854705161bd418782808073063c38d80390dea0aec0f087070dda00f400680030076002c14082eb061e1c7c09c869d07aa0dbc385841d0a8e07f404289b70e2d07f636b884d00e61c3a09cc6f50dda00ec01e8281061e1c7c175818f0576091c01885690dee1bf400680030016106435c87cd11c211ec36f86d70dba189442c86650526162c2c68425073204e4203836b0e2500e600680390a8e0cac57c40398e36063c15a8569001a000c005841d0d7207f43678669010a1c5c387803d00722ab427c8199038e08a423841fd80ee01d40368211083622320f0c00d0006002c0f0869f051607f20f0c1e103fb105c37141e18dda00f400680030076002c140830f082a1c7c38b809f0d71063e376807700ea01b401e800d000600ec005896d04a6239438f8283060616a434f412b8026078204dc09b0fc503ce2c085b0810f0b5437f833f04820c1a007c5810b6216cc007896b054e0a9412d85d6801f003c12c85d7055102160428823083a021a05dc5690f2d021e39d808510461c4c36582870f1a1064012880d105620cc41b80b506b6021c41a8a111242195c42880f30d0a0e144ac408786b602d438984f90ac61e64179875705621cc2042c86d010e1e3414287bf010a106c40680bb106a261c41588330792021421c84f904be1b3435585930b1214d415887ff122902ee20d880d010e1e3414287bf010a20cc3f380bb106e1964023812b1056195c1ad885101e60b7c06e8931116d03ce491877081770a143df8085087220cc018871308f60f943f78677108621343d38845003e1d5a043c085087220cc24987130836105c40688190792))))) (q (q (q (ReplayFast.packedGroup 6 0x2760c4875c80af1124024802b0332021434d881f013a0fa2024c0850386029c0d281ad036a0c1402b81030146081420b87c7119a1d4418381f3102e012434840bf817e031434d4205840a0c1a14fc60107f9081614f8305034a06b4042820502a20e8c05187c9096220b2102c205060b06940db8304834b029c00181a506a20cdc54b430581b609dc47f8074853f070c042841b0f36204c41883c90016008441e844904f30c8c3ae40a7822e029a0e1c1c312fe0c3c47f4205838609f20f9c81b03e6207a100c80f10161d3c40884f9089e164a0f9c9af102d07b6216836c8387015c0e181c7014e09cc1a041c383820d320dfc2b71521015e02b81bf069906960e38057814e013402b4121945a206a05ec58105ae02f4519812306360c740ba84c8823f0f740688402822f08e404740d9813a1df201cc003061605cc1a8833c80430f541b583c08033161c15d82cd04f21eb43ae81fb00320e0c1c680530cd6076c03181ab022d0066168801903da00e408f802106e21614089838500be018c14f81c2804307ec032812d0222043c335802b03e6008410481d70742024403a4039803207ec25c83050242044406c81ab0cd500661688039060a00641d38371085e10b40d28353083e04a20d2c019074e0dc439681fb09b6080200cc2d1003217a403b823b0349006601c830503f60b4400c80770606017c094802b0cd602f4100c95b0e8100e6089803906e100661688019040a0cea01cc1fb022200e433541a583f6242c104820100c6076c33581a506e113b63e285bd01ba23742cd44e78f8a14e43b244db818202f433544d9861a165a267c25504ae19aa17ec51510aa08bc17e898509a512be1d9834b0d8112ae1a88340861705440c18002821704240858474811b0824100808d043d064e1c1833d0616064c0a8421f828e087a253c173030601d21c4c2dd0711087e10f807489270e1c2d9437d8f6e16a4409890105820b0c1be8769072e1d3a080c2d102020cf40c1807680870dac1e486430cca2a1c202840700860f7423e85c1085512361b5854f10aa098c4f984d289130d2c18387d687d3091c01882b9017209a430b861f10aa1b4c2e8884507de206c2a28515099e0fa44c181ad123a0252198c417025d06e60dc833083e306e40f844878372277a23ac1b9109511be0dc8a6e82d706e40b5446d8372191a235c1b909cd118e0dc8a7288c306e4438445f8372220222cc1b90b8510de0dc863686f706e41bd443383721722155c1b9055510ae0dc85c4884b06e446a44238306054220fc05f00ed1076145876288330d2c2cf40b38ab602ca0a1c15902850bde2ad82f6882b15a43f5413b8ade04ea01ac0350bdd104e2ad889c87ff155c2d343f389fa18ba1f4c5590f610f7e146854c830b124c0c243d1892611b21dbc49308d50ed6249841e86db124c1b640178956005a0c1c183002d05ce0b980168767116400b41818302005a1d8c4a7002d0ea62448016870f121c00b434b88c2005a0bcc179002d0c5e2318016861b117c00b4307883a005a151c415002d078620c801682fb05f400b41b9810a07843fa84ad006206e434b8665082e106c1da87e883c31fd4018872f004a1ff4401809f002e10640f087e883d713e42568afe83c30edc1d983b1095a0d6c53a41b987660edc26641a98786112c25141718b9e1d020b6c2d102e1045e16881e103fd0366168816f05460a2445c401983d6078200bc0170e6e00643a981b903c62b5c52c8a13060d005e00c87530372078c18b80170f120a143dd88f514260d0a00bc31700321d4c0dc803102da036400b864b0d7217b40d5804b00c600bc0e381b706fe01d4373839d07a1005e00c8753037200c408b801702da036418f8139009a041435c83cb04ee035a08bc0190ea606e4018816d01b20c5c0f18a1302ee18c419d811702a21ae40da88e681b3036405e89790fda01d446f830b002d05b618b80190ea606e401881e300f205b406d83cb03521ae42f687ed002e284c46841a981b606a4452834b061a005a18bc0190ea606e4018823d047608d407e87bb002e0a143c4813901b625fc32583cb062d03f611e823500e9029e04781b701fa229a00cc0851042029c00c84ad0836202422a80b906b60fd432b885103ba2092053c73700320094042882510520b340538809104210444ab8814814f006416687f10fa21c240538820866312b42d188fd099a1924109833086f30d6c1f9854503b9045e00280c100c6045a1a3c0d9042d0ce60ca820285df095c1ef42ed821e01d20bfc33d02fe03ca0dcc825104200643b6850103720bbc3c482cb03460ce4414834710120bb42b487a3042e1e8441180c703ee20521a3c019010a104c55688150ad21ecc3d181ad04a6182219cc76d034600641658ae1010906e63b688210032209428081b90d5a02120dcc0190a020b2c34386cd031606e2177c76d050a0a1c39b88210346006441285010f7609141658031010a12b4568868d0d0e214431086cd083614a440480b90ea6007c3d185690a960fa42c841ed83c20a240f6810f070908c615d8848838701dc154412b85aa0de202bc1510681011e1e580db00e9006602b8809104e00c4023832b04620a2c00c88290e6e04ac0e187530172105c0428821102a12b41b589210bc20ce432841c38eda0b8c257860307fe) (ReplayFast.packedGroup 6 0xa3e1e484f9058d083e29a820f0a55006e1bb801b06e50a361d98536850720ec2d487c084f316a43de426585161ce211fc28b0e6908162ed8844831f1ce4005873c827b063c11f83b6826712cc1fe40bf817e08142d940c388f61b4c42a8515095a23ec14c89d70266030c09e856f06f618ac17f42558d921262112c55b06d6197442a822504cd09362e68878848705241a041c38ab60dac2d18a930de2070a11ac4f908e1085e168807a840b0ea41a841f189de13f4265807a83670c6c153400f86122564007408f840a023c1888239067905fe27c85690b0e0cac256817f03660f7c2ea86c70d9e2154369866903e214542aa85a513ca00dc17c808a83e315a42c381b307be13e425685d50d9a1a1c25f807d06b6204c0f084f90baa1b3434384ad097e0d6c4098a19127506ce0bf807b047612b427c856905ba06cc0188247057608c410b86c70d9a1b3c0cf81a710aa217c3438669006e12fc1ad8a8d10260f2450e851103e2104440f42178ad20aec55641c995b21cca0bfc2bd0ad21a4a04ec2a5069d01f63aa817f0eb602743ae81c90eaa021403e83c90ea204e448b8024842b13bc27e8599041b0b7c03d413986d612b41ad8139004101f60f0830705461d3c390807d0ea1027604282470ade0274106821385461d42106c4ad0062251434885eb07aa083204ec5a1013a105c04f872082ff0a342c3817f05d2078c042817f057615a427c824700621b942568231155a1b1c366819f034e215442f8687097e0d6c3a7841104ca0dac2d181f0841b07843a7417f89f208c4366868702fe01ec493808482ff0cac11d820d0eba00940bf8204841b078c27c82310d9e19a436386d30c460aec12380310dca04ee09d89e5011614540424205867e0d0c1898350832f14c4191875d040a00e441884ad082216f44098aa10b320d6c0cb42058a6209e401585310e8200e441d826d0f5a0cac05783b5106213b4062807a83e70b4416f87aa838b19741ed885f084e104a0e1c36b0826101c1ed80cb08bd04ce23b8a64822f0f641eb847481870854099406b895a00dc47e84cd042621d4242806b0d4211e421b408981121edc17080c300722b64183873281871edc1708323010a0ccc529880f15b203cc3998813012b105c106408981120b840f08117082221fc0618323010a02541438450822f119c2cf83fb11a5021e08b8086837b113c2fa414f886a053c1b6416982d213aa045c52d011614aa0ddc35d08e906ce0be83428117022c236412f810a15fc13d40df835a26b404240db899a134410981b280f71dcc3b7807b01b6037c3ba800b0ed2021420880e9025e174a06fc07b083a06f43af876f00f603a4042832301bd036e04281c30eea06ec03d80e9038a07cc2cc82e10e86174c06d876e83e7070c3ba81bb038a07843b4807b0cb215dc2bc876f0776282c06d8742838b13bc151876b03c21da41ea807b11621dba0e1c7730ede13e4151876b03c21da41ea807b116202120dec28700f506ee20e807a836b058c49a4195861e265a03dc72300f606543bb407b810a1dbc25687730b5214543b183310302106c3b4832500f61dd427c856313920cd4114893c80f700ac3af8555095a021c20b87610ed609342b783d500f5069657f85110de10656042876f095a106c3b48325082e1dcc3b5830700160dac1ea83c90eea0f0409cc89103c9037e3a185d301b702bc3b980db013e0a8a06dc7730ed604bc17381e10ed103561578216817f129c1a0406f856e068c3c040618cee213442240478e9a1d3a016c1b30c160dea014c28f0a860a52003c02b0a71001620b806f000a001c20d8368800b0214002802b1036205c05f87b8800b01bc0d2876b0052095c1a382ef12fe08f400281bd005900160028366805b0e0c1d28061067100a63b5806f034a036c01682830052071c06b80fd02722a5a014c76b034a036c037802901be03543a8837f008e08f4048839d0369035640b876b034a206c04284ad035a01bc1aa8119032a035416c881d006213e425f868310aa26b428784e081ab160418c8253054e0aa42eb80d4832b01bc01481bb07060e940ca81c1040506fe25684f90ad2187425f41bb80de06d620d836480df205c0d2802b0f72021440d806f12fe095c12a830701b61a6c082876b0356037c023875100662332082c4d51136249a037c81b010a205c01587b900de1dac05fc4fd0d5a1a1c35584d5060d01be026806f1036205c01587b9020a06d40d5805d005e02fc3e3880703761d420dac81b102e00ac3dc869b036a1d4446681bb80660c1a0dac1a50f8e1fb20d2c02b0f7216a440f40db8096013406d869a81bf08d428f40d58442035206dc25512fd03562db885d0afa0652062c247037d029e1ac850703c9020e2b983db0951012612382428057105c01580db01be02141a889a910b60c1c20d80c700920664053805701060dac4b98a5d0c09029e01580db06a20c1c0248199010a233440b835b095a130c34586870ba21b3449687510c620c8c075881d121e084202bc8310f3620b2015c057083600ac1834057809206ec0268151050100ae453808f02060124453808f00ae02140158807010703544094057838a26a2015c0490056232407588af00ae133c3934057810a01240158083013a112442d80a30ade015c1b5847b1499020e26d80830f8d)) (q (ReplayFast.packedGroup 6 0x12b427c89430ad206fc363835910aa217c2d18460813720f400f801903c220c4409808509f202d42f240178136005a0bec17d001d06261a582c682730afc45a40d5818e08ba03ec00b060d003e00780848077194c215400f801e1d242d4803b0eba21dc20d872080771d540078749007616a43ae88770e421d3c3ac83c900161d6c20b81390ea100ee00787490b521d7443b83070e41003e04287550eb201f43a3800f017e00ec3ac84fd03c21d3c423868310aa251410940bf8286040201dc7550eb2003c03e87470eba160418480bf010a124c0f0803b04361d443a7810109fa0a52007c75900fa1d1c3aa80d50eb615ec16a8085042a0624007875c83131d641e4875503121454208804f0e9d03563ac807d0e8e1d5427c800b0e9e0b5c3a2802b010a0c0c12980d50eba04bc4428a8c81ab104401d822101a90b5e3aa875900161d3c03e874705ae1d7401e841b010a104401d84730e4212b4336875085af1d543ac800b05ae245c39042d7813e1d62039c50506b602d40d182d700e615242a288530a510b5e0d185050cb6195c3108851098a14a2046c8470c0a13bc0cc81a301190b4620b881680230d6c0084271882e2072132c1930e4903ee145873e81070a6439f40138c0a1a2c32186830cba0d6c1b583d504ce0c1c1b984950905004605c80828013004c004400d835603ea004c0110012003435740b386d60f541ad84ad07da194432e88550166217c4b983eb04e21c920f9c2650f7903762bb80dc83c7078c1c0407b83e601ea05ec0bd00f50b1e1a4807a8203040403d408d811a01ea0b6c16d00f503f607e807a81bb037403d42bd90ce01ea15bc88b00f50a862f8807a85130fdc03d4283872e01ea128c55100f5014e029807a83f707ec03d423d934a01ea06bc0d700f508ee4ac807a8473078c5714237854201ea112c77f00f5088e144807a8433179c03d4209933201ea101c96900f507e64b1807a80bf017c03d405d80ba01ea0edc23700f507660ed807a8357142403d419583c61432031c06300f506360ec807a829b0b8c03d4143847601ea09fc20300f50196032807a8243142c03d4117841201ea084c1e305d102ae0fc807a814b0b6403d40a3835601ea037c23d00f501ae16e807a80cf0b5c03d401f803e0a0c43b873d0f9200d400f828310ee1cf43ee8085082e206c3fb882d060e0f541b5835b095a111c1f686510cae195432e8855044a190436682670ac216ac2b282f100d500d600f828310ee1cf441c85750836021420b880f103620b41ea829506b612b42778225117619442f9401f865600d400f873d00ce0b443ac401f806a007c416806f014620e415b86ee814720b40378035003e02d4495801f105a01bc07486550d9a0f4c1fc406f80de03ac01a801f016a0d6c051883908aa0b341fa86570caa214436682c700f61aec04240a3816a0adc499886a80df00d400f80b50fba1c54037807b105a0d6c041883905be00e455c40838ad211541fa865b0caa18843668117009101be01a80b5010a01bc416401f806a02d43ac8ab9003e03ac01a8085071220b403d806f895a0d6c0374035901e0af455c803501d6203c208881b005609b40a5873d10721d64012883b075e078201ac80f014610443c7802b004a1af441d873d1036088c04281e106d620b405283bd095a086417b865f0cc62264320864f07ca133428d84ad06d615bc3c787dd0e2a091c1d684a901060f7401a818d11f2130c090839500f6117c1c482f902861d62052c40707fe11cc0ca409984a2042405283dd0132199c20240a3850e0e62033c73d0f92019c16980eb05c220e42b482dd00f60ac439e8307088e20b44b881a306b604fc2c840678e7a05dc1cc8a53066610c41dc806704720f2a04ec0ab0bf1019e04e883b02ee294c218823b06a2053403380a3060e021420b881b08f6178441642d18f820b443c7830705ce0bbc496882c85df194432e8417103611ec20b881b04ce0212173c2ef0caa1b3417342ef905a24b418342e7905a20ec12280b90fba1c5432d8621011e0ac413481a300f60b7c0b6883901d615a408bc1170976224a0cac19510750b4601587c0858f08ec168810112a6215c41d41178caa1b34328819f034e00c42b482471126217c27b8503022d0ade14587c1105a195c428865b0c4202bc143878f04da02140758049108e06640d184ef00f6223c16f8959011a0a82090c5a10506068c277850510720e3c07582b70eb204843108049017202bc1cc42bd88361cf215bc2e1141616642bb857913e104862d08283034600c43468667010a181440781e108220ef41118120840b207c2d480870f71075e0eb807a8257112423d8204810f021c0954001833e069c00041ff83fe01ea0efc0050ef500662c3801903bd029e1e180a6855f129420042a586d60fc42d9850f08e629542a2841283270a9439e82990b521ca413680850e7214541e4879b0e6a1044399804f09de13f410a807b0fae0b7c11d819282a3054419e4295895a0a5214cc2990e5216a4152c0250e810a6639c8299054a1f6c03d42a58532078439982a30e6a1cf415287d70e7a068c37580a301721c84505817d05c22442152c7330b360b840d1872115561baa14cc1e10e660d6c151873507aa1cf421c848907da085432b8851108e1cea14ac847044a1a0a037c24700dd) (q (ReplayFast.packedGroup 6 0x3e094800e825b04b4007414d829a003a0e8c317001d05be0b7800e80bf017c0074125824a003a060c0c1001d049e093800e82f705ec007417582ea003a0bbc177001d073e169800e83970b84007406580ca003a0e2c469001d044e089800e821f043c00741118222003a0dfc5a10651001e2db8006836b16bc00341b38b66001a0c4c5b1000d05fe2da800682f30ea4003416b8626001a0b4c311000d058618f800682bb0c8400341598916001a09ac48f000d048e1848006822b0c3c00341098632001a07dc57d000d03e62c080068167156c05940bd8ab61232055c55705f900060d180008147156c0e2409d8ab603e204cc0c90131024e15a81be812313d40e7406f8f96019a034c06f0541019e01287b680c7005410886d10cfa1b3432a86c70212188c2238569048e0f2449a849902d20c9c0ae832f05260a44214810d0bf617dc155866f03a20d8c04e894c80c30f2414584e9000e15d400a8031087222ec27784710d4e1acc32e863504ce0a9424b88d680a7112403081b480971194163401582c2005402582c3001e0b1415982c1056217642cc81ab0242002422e8602802b012c15982c1056203ac2bd80150356166200ac16105820acc161800f009603ac05e801503f6014c14d825f03fa290a029c04b0562180a025c2c3001e0b1416082b1065607bc033805300c600542d4806911c6048c02582ed056d018e0fd87cf00be01340fc817500de04a40488113073e27da029c32b05820b0c00781ef03f60b141c1838d00a61adc03181d90562019c00a8251021e028a033c2c501f500be033800e804b202c4078085005e041418380248097075c0d9402f85161ccc40585a9000e012c287802f102215d4141800f012613bc2cb8439060e00c440783c902c6021420b84ad119a128c1b583750ce9024e2878031101e202c18383c9010a105c2568aff06d62332017c04b0a1e0cac1be85a9000e0a2c3998587005e0c1a025c28b0e660c1c40785a9000e0a2c399880b0792012c408857507e20a0c2d7800f08e605540b1808501fa105c46681ed10f20dac30185970cea1284055885500822a6c1f5404b901e0cac1be80310b52001c145873310161c0404984e1010a001407581bf0ad2091c1af8aad033e084a017c80b101e204403683c90a562874354853f0ad2226442c80eb120612fc10080bd03f606641aa869d0e9a012c0174109806215a412389e681e728e42c540e9870e001a02bc0e909fe13cc05c844f00ae16843ea8135042e1e942b487030792228436884410cfa116446584990ce204dc1b140e9889e164c3668655108a0b4201ec82d026a161c015878b048a03a4386832b12e2015c20d880b088e0f242c986c70da2188c33e88cb093204dc239803d0f4a04242b48119022a0bac07982910102072c0b54135826a023e0478006822b1264251847302ae16d408a8340803302bc05a8018826304c4007414b88ba003a058c0b10841039e18684ae80b712b41ad81e4804b16a40128006802b0c1c12d825900b601a400a80e70792052c35b82db0c0610e420b80850ce6008434d414b802a002c33940e788361a7202dc0c1029601a402d825b04a6153c06080690b66012c081841701cd016e0918297053a016a051c0fd014607fa0a5c37f0296007c0bb815902f205fc3e187bd00161f7a0bfc25302f205fc142845b0f1505fe142817188361e120acc1590536131a0b0c5a9000d052e0338063029505661bf8175026a001c09185208297028c14441358b4201a208fc157126903e61b583be81870d6c13487810c3e15142e880f880d3007c0348084811727d4050859880d30c1c003851500ae12b40a5808b0b5202342b5856f0ada03ac0f88159057a10e409a81a7033e030c3488855109a22643538315097e23c42968361079e10dc30a823300d20c9c23a40c380ae001c2d4808b029602342b780eb0ad615b40f88159057a10e42a08417040a155428a82ad095a00dc09a819f034e11ec26b836108ea0c9c328865d023e030a09ac515095a155447c86a50d061a2c34388550da619f43558037055a2a4c478860d079e0f1c23f8463026a12720acc51503461b12046c4ad0aaa16a40ac86d70db2213444c8927011a0f544228601001e091c0a680eb03ea07c421c88f904c20fba046c4170f72083411d8143011a0d0a0acc5150aaa16941758a1f0b5218440f884fd01d60bd411d81de82970c1c02b814b0016022a0a5c007060e0214077c41701dd015e20b8307102e015c0424141841a03740c4828d0b3504ae23d8515108a04ac0b086510caa05643698679143e23ec22b82fb08dd03be3cd881c8137050c10683428117001c20d8417060e203c466879b010902260a0808a800f001c14387411282001c1438741050a1f1441d8089107a0c1c32c8417010a0f24418881f095a08541ad80ee8113022441d800b106102260038287043501ae035800e805f018c01740198112003a003c4e7010a001c41e809b0f2600ac3a0801f00321a3c4188a1902fe1eb40a5800e800f1e4c0b880070e8105c63c9808501d205c400780af052a1d943e2820d032d0a564188793010a007c04d8105018a0a520b8c793064605c204dc3071062026c3c987410b9e007c19182a303c20214007881f14c6204a14ac7c504da1eb204dc09b04370c1c3a0421386d6) (ReplayFast.packedGroup 6 0xa1c4c4836b149a1e2c3288473015601f202dc739007e15dc2cb84390b32072c26c815f105a15dc1c683c9010a104440b879b00b60a1c3c5805d00fa143c23982630cea126a02dc817018e03343c5811500fa0a041b681c1048500fe02d8537007e202c23285970b7a20b404281e1082209d201fc05b0a6e03b40a7838f0f4a15bc3c5803f0572091c05c839100621f54386882d02a210641a58307054608342cb8739102e0f54042851506d602f404c86170ca209a44c4819b0342110c23a8425053d0546086878a829f03b43c5805b0a6e16f402e807d0b2e0d2c1f3802b0a4604d61da840d114d03b602d8537007e03b42de8597069604be1438739010a105c0eb881708e60dac01340ed807e03b4095c287021f0c1c39c40ed905a1f54386812a80b71f54386805b01da043c3c5812f026a202c416812b850e1ce404284170256205a09ac57910f504be2bc8597022f10b40eb410f8af2043c459807c821f03b4086c82d005603de04f873881db15e41d9859681a708dc21180d281c305ec1a140d7846e05bc0bd822302a1034e19e833f03b6129a068c18314a1032e12080888193042413e40bb8b32166c49281ab029614da052c02f021e0aa202ec1150311008e02e83a7073e008c08b40a188362042045c115068102260b5816900e9002600488c080fb04540d94069834602e449582c910c1016e0e5814b0b3d01160bb8342807f072c0e2859e805b072c2cf40298a1e145407c81090311001e084800704420a9a00dc5150d8e1b3c42a86d30cd220fc4eb80891305003604287c1007e019c0f083c9001a1f0c20887b906d600a400d8517045e022a014c7c1007e019c0f083c908361ca420887b901e200a4543401b805a1f0401f806703c210443dc841b0e5200343e1880106d60114034826b0f360f243d7801b0c7618fc311865d10aa098c33c8405080e25942d1850f037a15242a083dd08e6116400385fb0c521e54340810d06020a4a00dc02d0f8200fc03381e108221ee420d8729001a1f0c400836b008a0f243d786f307ca10cc02d86390cca010c00d8407096a13e40d24045819601f2016c03f00ce10443dc836b10021f040f083c908361ca40228a87005a03c403e404580d200fc03381e108221ee43e0879b079200343e1863b005202942878262805b00fc03384110f720dac3e081e1079200343e1841b0e520f9454380f101ee016c33e81a88053028401f806708221ee4034826b06d61f0440081e1079200343e187af0c7618fc32e88550d5625942d180290a1e133429584d3096a13fc01640298f8200fc03381e10792106c394800d0f8618fc33c81bd082220043dc836b0c7621542d1865d12ca18f442c862301420324065806904d61e6c3d786f3014a117c1bd804502ca17f4307862b094204341808473000e1e54340856900520a4c12780bb03a9029631f86790c7a21642258a0509321a04239800781f2042400340a1807e019c20887b906d61f0440081e1079200343e1851703d61ef2045c6a7041e13e43de407d82b611f4126405b8de610cc31c8069007e019c0f084110f721f043cd836b10020f2400687c308361ca43d786970da21ac434585a300b601f43ca80f904a6042404584ff140a14ac158850f0552053c003408b80361bc4330407d8ad20aec50286f108be10f412a4069807e019c20d8ab680b712b427c823503ba213c1ac81c30de2117c32e815b0cea21e2006c0850f7a00fc033841b0e5200c425687c10d12078404f85bd08221ee41b5800d0cba21541f584cd035a143c0da818908e604240b0815d080e1e5403a80c701da031406b8adf04fd003602d803f00ce106c39487c103c2027c20887b90792185c31d8683150e249c47c80f5001a07c40a680490f29016e01f806708361ca43e081e1013e10443dc836b07920a1c01884ad0f5e1bcc0d181a7033e00340a680a50f2a02642dd860701b61a4434b88550c86199435381e7150e0f944b284bd08d603c42b885110bc6010c105852e801b16f401f80670d7e00342cc403f80b6105c313803e80b700fc3de87c10f720a1c394806900fa1f0a01dc01306d607dc0f4805b01a2034c0d883cd007501a601f87bd050e1ca401880690f8100fe3de80310f821dec01f872903be01f43e180698df20c1c04283c906d6008445f805a807f1ef43e080b5007e1ee42938084807f02d43de87c1007e022c175806906b61f0c27c8563066a0212045c0b5007e1ef43e0808b0f8613e42b182f303de094c0428167025d022e05a803f0f7a1f04034c085054606141e48a07029a022a01fc7bd0f820a8c00587c30b7a02140508135081a22bc01f827d05021b6c0c488df04a606dc34f822113821e540628068807f1ef43e082a300161f0c04280a1081a22bc09a810902c21e5403a803f018a09cc12b80d70d3d02861f385bd0f8206cc0da81d7021205844e08383071a1e542cb8599025203140a6403f8f7a0f9c3e085bd0546021401f80c503b205740b0807501c222bc0f28159081202842a985970b3212440a68383025107960da840f07c608844e0806903f903860ec815d02c201d407082770816103406b855303ae12dc34f41d984fa10340d941d7836a29240d941858f8213f442386830d0e21543558945151a272a045c6bf02960714045411982320612094c11907a1)))) (q (q (ReplayFast.packedGroup 6 0x214018835b07920dac009802103ce067c21d84450c7621540dc4001803e00340018011007e106c0a9800101d60a3c003400187921b843958015006213e412385691286287454586c704560cb431184150522137404284ad155a03cc04b8000800f00bc07c8253004e1044003403f8016019a013c10902260aa2008c027002200fc001804d039602bc16a80eb041a007c0628084807f00fc008404d81a202242de804d0311005e0e88131002e04b2031c599124a138c0ca4061871e24940ca405381ba0972012c92504b9004600180270022007c0f0881105462074012806100560214531873e804b1e4418382870e7d0046013800300220092026c33f067a05cc03f4025804a0454026807d02fe014c1a040258546007c27c81e1004a05fc0d9856101f203ec042830701d626c429182bb068201e40be806300e60b9456c4073900e1154374406380c61ccc22a80b2804b048c04480eb01a215a415d80250546007c27c81e1158e2b6403982e500d500961518307003e13e40124011804e05e41a88011009a022a008c01101da009a008c011000601d4039c1e100e62b6203ac027024603ac2b48089002203a400180d1056201ac5638287003e07843c284f905c90046001802702f201d4008850501d20c1c012c7350e4a07843998025010901d608a804d09550046001802702f200441d884aa802305e41a8810101d60224068806b060e1cac37081e100221cca031c735030212aa02dc8930d9a1954343837880af0c1c041402783c2009a02ac285001900fe1838298807b06bc23a4027801a000c1518067060e08fc0a9828b01061cf427c808506b6211c049868300c603aa012c1f704de07a2001c027105e000c1668025007e015400f809f007a1ce202ac279007f009c4178003004a113c1668055003e015c39c815f050e1e2c50c8935022a25c433b814310b20cf409c803e80af015400f8025004e20bc00182cd007b106c01e8057101501563de828b0e72007c001802502c6009c417844f050a1e2c00289350cea19dc042885900c604e43d2403f842e1e92012c003007e01543de802b0e7202bc013882f004a158c16681e1101622841518816809b04540158173094e06dc453827b132a095c03e80e901c9009601f8003004e20bc01881e11016021422a80b9004a0454151881713120dac3288a4d08e601f40bf850f01790096001880b0172009c4178455059a07cc00289891142016c3284003804a013400185a9021a1ef2011c09f003d000e02680250046009c417808f0056045400f807512e2202c10383c9088e22f40018677023d023e011801f0472009c4178971004a2bb439c8005009a0b2c1e4808508e21c74353805b8ad2018c3d2404d804e20bc01182cb00b6158c2d487bd02fa007c0428971009a1b1c51286d3045224f44c1405b804a018402d4075804a00ac08a8023004e20bc00f841112e20f24001817b02de237c03a80e5036e2982001c025004e20bc01182cb00060d040e782290f4a15a438e406384a60424064827b018e06b404e406182fa04541a0835102f206cc0bf805381f626c2026c027105e0b2c4b8818a804b1e2c013882f00460b2c14282870f7a1ce401e812a8047008c145873908360092003c02f01f2094c0848007014a0db2012c023003e16a40268027105e1c34012805300c61e92029c0230b520a143c5828b0e720134013802f01f2094c10c8109014a014c05680fd02ea003a011c04d011e018420d80f71059003e02f8131001e044c08883b70412008c0c6813c811f20b4013882f009a0184405808f0f4a0aec1b78817082e03da047c82d009a01843de816d01ed01863de806b00c21ce414380d70f150186035817706860cfc0b5822280a703640608672809b016c035817d046e00fe095878a804f023c01f80270f7a16a42de828b0e720054018882d045a0a1420b841b010a1e2c40b802507aa014c1e4836b00c221a423981b3036a075c175815d044e143c27184c100ea14cc2cb859902ae0134353812701aa040a01fc03f004e1ef41458739011e014c20d880a80a720b401387bd05161ce420b8053102d023e013805b8f7a0156145810e807f053401387bd0b5216f405d4039832e0212013c03f003e021404781e30072009c4058411102e02442ca80550f161e6c03e805d06da01e44e040278072009c01f83e70122165402d878b02a201f402e81351381024601c80270e72021400f80550f16027c0cb4055804e016a01cc0cd011e009c39c8085003e00fc277832b00621f5438682a3102e00641b581e110160a1c1ea878b04da00e43d281cb0b2a091c04c81210ade02c413481a10336171c094848100aa0dec21280910a950156229805506ae0e4c1e28655073504a61ea8a4d055e110c229842481630dac018809907aa185c30f861b0fa6174409984b5016222541c981ba824301f408a80ed876205e425540cd811e009c39c81cd04da0e2a055c1230311023e0138085007e08340d581210a6e15e40a0805b0f1605440cb405b850e1ce2013c085003e00fc20d83070056105c405878b102e1e6c1b585bd011e072c013812f08e6138c0da402d83a200b201fc03f0aee0e341c185990b2e072c02d841b02520c1a02dc03f0aee165c21c8599039620b41c6838300621ce4057805b101604a404282a3102e) (q (ReplayFast.packedGroup 5 0x1400880030016007a002c0030012007400380010022106c39f883900621f8438c8013015e050c0428411095a20741b583c9050e1e4408a833d056201ec1238099004210fc22680250d321a4434b86211132190c02483ad150e0f940cf8653000a03c423a80430ae214440e985e2804b04541b584ad07d613340d6850f132a0172010c24706d612b4057815f006200840d3819f0ca616ec2ee860701b61a6434886970bfe22640028643023a12fc1f28058804309a430f867d1269007600380010b7a083451d804b041a16f401c823b0246014a004c0070002004400180190012204400e881114521cfa00ec83902da03ac15c8247089202e43f08719028600ac49681870186196c32b80410332069c0cf85ff10a2071c042821d108e13bc27d84f1027e042c028811a8013001c0008085041a065c10685bd02860cf400481230356166c08b802480330004003801380d6050c009401580561e12003c0070109004e19e834302f60222003c0030062001c00080110026005400f89270d061a1c42a86cd059e1cfc05780c501d60514071802901bd005600f84fd124e1a2c34386430d9a00540758231018a1cfc07a80b507922a1c40884111039005607c8123039e02ac0d9833f067a052403f4013800e000419580110006005400f8013032609b405780c501d5004e493868b0c860d1401884ad0d06215401b868d0c42197416481a30026072420880210e4a1e1c00c801d06d609a42d180a712ca09241258474804300c425689270d06215401b868d0c420b240d1824504d20a1c05b80a90e6a0dac05183eb0b46029c01e4015800216f40e58063031205ac044835101c1004e0d1844900d2152424140078022000c00f89270d161a1c2e886cd000e0b3c009892d0141004e000801f000e000c49386870d16190c34180310056021c0758613018a04cc05c80a902e2000c2568855006e004420b88cd06d6079c051819108d5001e00180010022001c01580130f22106c0058784802705dc49386870d561b3427e80130836204411a8231045203ac0918340802700c425689270d06215401b86870d9a13f400987e1007609c2003c0070001004e1658a7e800f05dc0e5833f01960112000c01f001a00040088003020a0212000c001000e161c01a4007801a0004008800300aa001c1458265083600cc03340078002004c0a685bd000d004e000814d0022004c2de81d70b36105c0f6807902aa148c0c44013829a06ac004c5bd0b31001e49285990b3606ac0a58008800b13c427d84bb090e11842b985ea8003003414580010e7e106c03380010e7e00341428791000a007c3f080110006) (ReplayFast.packedGroup 4 0x26dc36b8899047a0494032859b013e1f5a005c0850022000c00f84f9000216a400680070286158c2c384ad00161c0400a801b07a6062c0358177120e089403b805f001e080c023400b8016000a008c0850002004404a801e8023000c00085a9001a007c1e48515009e13bc07780070002000c106808d0ac21662003c011000d005e04f87328027027c0c740118006007c00082cb0ac6068c5568084800f001c00881e0800f007c00180130022001c40883f3010a1a0c42a8016800f001c15183071556021400181a3000216a4006801f09fa23e4062868301d621542bd838f05aa01844a284e501fe1e1a009c0110025005e0008003003e25140674013850e015a003c0010b5200340be81d1039600b4435859b0aee001c0ca40118006007c00083c9142e0212003c937000d002604f8000800f0eac00b400586860cf40bd80768003000400280110006006416683e1003d000600280110032113c001800700020cac16680090dc21cf427c85930d9e1b441e486690cfa067424c820f0d6a128c09b846c8013002400f80070002004c00282cd048e00142b48001000e050c008844f000613e42c986d10cfa1b3c33486c70c46106c38083c91516083c295850f003a0d040bf8157093d007619582eb01120a4c040810708d9004e0b680ea8013))) (q (ReplayFast.packedGroup 3 0x3440787010b0e01b405f879f120e091c11886c70d9e188c36986690275000e00085a9001a001c00183070016020c004800f01a60834514400f8106007c05a82a3010a149c563400b800e00042d4800d0006158c00f84f9001202e422a805a801301ac0be814306850016002800b0002007c00b801300010016042801f00160014004873e800b00042d4800d000e000c11d809b05d6055c002806f087224d433a867b0da619a44c18a8d0ac20852002c0010b520034003823b0136051c28a8003000a0464038800f037e07c41e4804e801f027c0c94005800e026c11d82eb041a000c2568001028600140bd80eb043e) (q (ReplayFast.packedGroup 1 0x1c002800309be0002004c73b000b000c20d8004800f0014001c007000207842d4800d00060024408806f01ba039a004c00303c2001c01880010b52) (ReplayFast.packedGroup 0 0x50006008c00040058012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2280587 : (runProg 6 (evenMask 217) (s2280587,get4 s2280587 0) p2280587).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  intro h26 h28 h36 h58 h64 h84 h90 h122 h123 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u84 Z2682 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2688 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2691 84) 116) 124)
  have good : Claims4 f s2280587 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4129,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1124,(R Z2191 u44 44),Z3463⟩,⟨Z334,(R (R Z1392 u92 92) u123 123),Z2394,Z3764⟩,⟨(R u108 Z585 108),Z1578,Z2768,Z3921⟩,⟨Z803,(R u101 Z1891 101),(R u121 Z3144 121),Z4039⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4147 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1171 71),(R u37 Z2278 37),Z3570⟩,⟨(R u65 Z431 65),Z1490,(R (R Z2460 u44 44) u64 64),Z3820⟩,⟨Z680,Z1598,Z2847,Z3939⟩,⟨(R u26 Z881 26),(R u101 Z1934 101),Z3211,Z4057⟩⟩,⟨⟨Z141,(R u84 Z1225 84),Z2335,Z3656⟩,⟨Z477,(R u26 Z1511 26),(R (R Z2563 u52 52) u58 58),Z3861⟩,⟨(R u7 Z725 7),(R (R Z1657 u92 92) u128 128),(R u57 Z2924 57),Z3959⟩,⟨(R u116 (R u84 Z1003 84) 116),Z2011,Z3322,(R Z4075 u120 120)⟩⟩,⟨⟨Z289,(R u26 Z1296 26),Z2369,Z3719⟩,⟨Z535,Z1542,Z2722,Z3895⟩,⟨Z773,Z1729,Z3105,Z4001⟩,⟨(R Z1075 u69 69),(R u121 Z2096 121),Z3384,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4133,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1128,(R u108 Z2197 108),Z3501⟩,⟨(R u7 Z343 7),(R u28 Z1400 28),Z2418,Z3780⟩,⟨Z605,Z1583,Z2788,Z3925⟩,⟨Z808,(R u101 Z1898 101),(R (R Z3179 u58 58) u64 64),Z4043⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4152,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1182,(R u37 Z2291 37),Z3610⟩,⟨(R u26 Z446 26),Z1496,(R u108 Z2474 108),Z3827⟩,⟨Z699,Z1605,Z2863,Z3945⟩,⟨(R u84 Z891 84),(R u101 Z1940 101),(R Z3235 u64 64),(R Z4061 u120 120)⟩⟩,⟨⟨(R u84 Z179 84),(R u57 (R u26 Z1244 26) 57),Z2342,Z3665⟩,⟨Z497,(R u26 Z1517 26),Z2606,Z3874⟩,⟨(R u71 Z740 71),(R u37 (R u1 Z1677 1) 37),(R u57 Z2928 57),Z3965⟩,⟨Z1023,(R u36 Z2028 36),Z3328,Z4084⟩⟩,⟨⟨(R u7 Z312 7),(R (R u26 Z1313 26) u58 58),Z2375,Z3733⟩,⟨Z546,(R Z1551 u90 90),(R u101 Z2740 101),Z3902⟩,⟨Z778,(R (R Z1762 u100 100) u114 114),(R u57 Z3112 57),Z4008⟩,⟨Z1102,Z2124,Z3390,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4138,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1146 7),(R u124 (R u108 Z2252 108) 124),Z3534⟩,⟨Z386,Z1469,Z2430,Z3786⟩,⟨Z631,Z1588,Z2807,(R Z3929 u115 115)⟩,⟨Z833,Z1905,(R Z3183 u58 58),Z4048⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4157 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1202,(R u101 Z2310 101),Z3617⟩,⟨Z453,Z1500,(R u57 Z2497 57),Z3831⟩,⟨Z704,(R u28 Z1617 28),(R Z2883 u64 64),Z3950⟩,⟨Z935,(R u37 (R u7 Z1962 7) 37),(R (R Z3259 u123 123) u128 128),Z4066⟩⟩,⟨⟨Z247,(R u57 Z1254 57),Z2346,Z3707⟩,⟨Z509,Z1528,(R Z2618 u52 52),Z3878⟩,⟨(R u71 Z748 71),(R u101 (R u65 Z1703 65) 101),(R u121 Z2944 121),Z3972⟩,⟨Z1034,(R (R Z2058 u100 100) u120 120),Z3337,Z4089⟩⟩,⟨⟨(R u71 Z321 71),Z1355,Z2381,Z3754⟩,⟨(R u28 Z554 28),Z1562,Z2754,Z3908⟩,⟨Z790,(R u36 Z1822 36),(R u57 Z3123 57),(R Z4012 u115 115)⟩,⟨Z1107,(R (R Z2141 u44 44) u58 58),Z3430,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4142 u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1163 71),(R u124 (R u108 Z2261 108) 124),Z3564⟩,⟨Z410,Z1477,(R (R Z2456 u44 44) u64 64),Z3792⟩,⟨Z652,Z1592,Z2815,Z3935⟩,⟨Z864,(R u37 Z1913 37),(R (R Z3206 u122 122) u128 128),Z4052⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4163 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z1213 84),Z2329,Z3641⟩,⟨(R u26 Z459 26),(R u26 Z1506 26),(R (R Z2537 u114 114) u115 115),Z3837⟩,⟨(R u7 Z716 7),Z1635,(R u57 Z2920 57),(R Z3954 u114 114)⟩,⟨(R Z969 u115 115),(R u101 (R u71 Z1988 71) 101),Z3318,Z4071⟩⟩,⟨⟨(R Z270 u5 5),(R u121 Z1279 121),Z2358,Z3713⟩,⟨Z522,Z1535,(R u37 Z2710 37),Z3883⟩,⟨Z762,(R u36 Z1724 36),(R u57 Z3012 57),(R Z3976 u120 120)⟩,⟨Z1054,(R u57 Z2074 57),Z3359,(R Z4093 u115 115)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1388 u92 92),Z2386,Z3760⟩,⟨(R Z568 u44 44),Z1569,Z2764,Z3914⟩,⟨Z797,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u121 Z3137 121),Z4034⟩,⟨Z1120,(R u108 Z2156 108),Z3445,(R Z4122 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4130,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1125,(R Z2193 u44 44),Z3469⟩,⟨(R u7 Z337 7),(R Z1393 u123 123),Z2401,Z3775⟩,⟨(R Z593 u92 92),Z1580,Z2770,Z3922⟩,⟨Z804,(R u101 Z1892 101),(R u121 Z3149 121),Z4040⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4148 u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1172 71),(R u37 Z2284 37),Z3589⟩,⟨Z440,Z1493,(R (R Z2461 u44 44) u64 64),Z3823⟩,⟨Z682,Z1600,(R (R Z2855 u115 115) u120 120),Z3941⟩,⟨(R u26 Z882 26),(R u101 Z1936 101),(R Z3232 u64 64),Z4058⟩⟩,⟨⟨(R u36 Z156 36),Z1235,Z2336,Z3658⟩,⟨Z479,(R u26 Z1512 26),(R (R Z2565 u52 52) u58 58),Z3866⟩,⟨Z728,(R (R Z1658 u92 92) u128 128),(R u57 Z2925 57),Z3961⟩,⟨(R u116 (R u84 Z1006 84) 116),(R u36 Z2022 36),Z3324,Z4077⟩⟩,⟨⟨Z290,(R u28 (R u26 Z1299 26) 28),Z2371,Z3721⟩,⟨Z538,Z1546,(R u101 Z2729 101),Z3896⟩,⟨Z774,Z1737,(R u57 Z3106 57),Z4002⟩,⟨Z1076,(R u121 Z2106 121),Z3385,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4134 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1132 7),(R u108 Z2200 108),Z3506⟩,⟨(R u7 Z344 7),(R u28 (R u26 Z1406 26) 28),Z2420,Z3782⟩,⟨Z609,Z1584,Z2799,Z3926⟩,⟨Z810,(R u101 Z1899 101),(R (R Z3180 u58 58) u64 64),(R Z4044 u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4153 u114 114) u115 115),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1191,Z2299,Z3612⟩,⟨(R u26 Z450 26),Z1497,(R Z2485 u128 128),Z3828⟩,⟨Z701,Z1606,(R (R Z2880 u52 52) u64 64),Z3946⟩,⟨(R u84 Z902 84),(R u101 Z1941 101),(R Z3236 u64 64),Z4063⟩⟩,⟨⟨(R u84 Z181 84),(R u57 (R u26 Z1245 26) 57),Z2343,Z3666⟩,⟨Z500,(R u26 Z1518 26),Z2611,Z3875⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1678 1) 37),(R (R u57 Z2929 57) u58 58),Z3967⟩,⟨Z1025,(R u36 Z2029 36),Z3331,Z4086⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1341,Z2376,Z3735⟩,⟨Z548,Z1553,(R u101 Z2742 101),Z3905⟩,⟨Z779,(R u36 Z1773 36),(R u57 Z3116 57),Z4009⟩,⟨Z1103,Z2126,Z3410,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4139,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1148 7),(R u108 Z2253 108),Z3545⟩,⟨Z387,Z1470,Z2435,Z3787⟩,⟨Z635,Z1589,Z2808,(R Z3930 u115 115)⟩,⟨(R u65 Z843 65),(R u37 Z1910 37),(R (R Z3184 u58 58) u64 64),Z4049⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4158 u115 115) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1203 u20 20),(R u101 Z2311 101),Z3618⟩,⟨Z455,(R u26 Z1501 26),(R u57 Z2499 57),Z3832⟩,⟨(R u7 Z710 7),(R u28 Z1623 28),(R (R Z2884 u52 52) u64 64),Z3951⟩,⟨(R Z938 u20 20),(R u37 (R u7 Z1971 7) 37),(R (R Z3260 u123 123) u128 128),Z4068⟩⟩,⟨⟨Z264,(R u121 Z1274 121),Z2347,Z3708⟩,⟨Z512,Z1529,(R Z2619 u52 52),Z3880⟩,⟨(R u71 Z749 71),(R u101 (R u65 Z1704 65) 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3973⟩,⟨Z1038,Z2064,Z3338,Z4090⟩⟩,⟨⟨(R u71 Z322 71),Z1378,Z2382,Z3756⟩,⟨(R u28 Z558 28),Z1563,Z2755,Z3909⟩,⟨Z794,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u57 Z3124 57),(R Z4013 u120 120)⟩,⟨Z1109,(R Z2142 u58 58),Z3436,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4143 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1165 71),(R u124 (R u108 Z2265 108) 124),Z3566⟩,⟨(R u65 Z418 65),Z1484,(R Z2457 u44 44),Z3803⟩,⟨Z677,Z1594,Z2817,Z3936⟩,⟨(R u26 Z869 26),Z1931,(R (R Z3207 u122 122) u128 128),Z4054⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4164 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1219 84),Z2330,Z3652⟩,⟨(R u26 Z460 26),(R u26 Z1507 26),Z2548,Z3839⟩,⟨(R u7 Z720 7),(R Z1653 u92 92),(R u57 Z2921 57),(R Z3955 u115 115)⟩,⟨(R u84 Z999 84),(R u101 (R u71 Z1997 71) 101),Z3319,Z4072⟩⟩,⟨⟨Z284,(R u121 Z1280 121),Z2361,Z3715⟩,⟨Z525,Z1536,(R u37 Z2714 37),Z3884⟩,⟨Z765,(R u36 Z1726 36),(R u57 Z3013 57),Z3978⟩,⟨Z1058,(R u57 Z2076 57),Z3372,(R Z4094 u115 115)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1389 u92 92) u123 123),Z2388,Z3761⟩,⟨(R u108 Z576 108),Z1571,Z2765,Z3918⟩,⟨Z798,(R u37 (R Z1888 u5 5) 37),(R u121 Z3138 121),Z4035⟩,⟨Z1121,(R Z2168 u122 122),Z3446,(R Z4123 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4131,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1126,(R Z2194 u44 44),Z3479⟩,⟨(R u7 Z339 7),(R u28 (R u26 Z1395 26) 28),Z2408,Z3776⟩,⟨Z599,Z1581,Z2771,Z3923⟩,⟨Z806,(R u101 Z1895 101),(R u121 Z3150 121),Z4041⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4149 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1174 71),(R u37 Z2285 37),Z3596⟩,⟨Z441,Z1494,(R u108 Z2462 108),Z3824⟩,⟨Z693,Z1603,(R (R Z2857 u115 115) u120 120),Z3943⟩,⟨Z883,(R u101 Z1937 101),(R Z3233 u64 64),(R Z4059 u114 114)⟩⟩,⟨⟨(R u36 Z159 36),(R u57 (R u26 Z1239 26) 57),Z2340,Z3661⟩,⟨Z481,(R u26 Z1513 26),(R Z2566 u58 58),Z3868⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1666 1) 37),(R u57 Z2926 57),Z3963⟩,⟨(R u116 (R u84 Z1009 84) 116),(R u36 Z2023 36),Z3325,Z4078⟩⟩,⟨⟨Z293,(R u28 (R u26 Z1300 26) 28),Z2372,Z3722⟩,⟨Z541,(R Z1547 u90 90),(R u101 Z2736 101),Z3897⟩,⟨Z776,(R (R Z1759 u100 100) u114 114),(R u57 Z3110 57),Z4004⟩,⟨Z1089,Z2112,Z3386,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4135 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1135 7),(R u108 Z2203 108),Z3524⟩,⟨(R u71 Z362 71),Z1447,Z2424,Z3783⟩,⟨(R Z621 u5 5),Z1585,(R (R Z2802 u114 114) u120 120),(R Z3927 u114 114)⟩,⟨(R u1 Z814 1),(R u101 Z1901 101),(R (R Z3181 u58 58) u64 64),(R Z4045 u115 115)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4154 u114 114) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1197,(R u101 Z2304 101),Z3613⟩,⟨Z451,Z1498,(R u57 Z2490 57),Z3829⟩,⟨Z702,(R u28 Z1611 28),(R (R Z2881 u52 52) u64 64),Z3947⟩,⟨Z917,Z1957,Z3237,Z4064⟩⟩,⟨⟨(R u84 Z184 84),(R u57 Z1248 57),Z2344,Z3670⟩,⟨Z503,(R u26 Z1519 26),(R Z2615 u52 52),Z3876⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1692 65) 101),(R u121 Z2940 121),Z3970⟩,⟨Z1028,(R u36 Z2030 36),Z3333,Z4087⟩⟩,⟨⟨(R u71 Z319 71),(R u28 Z1346 28),Z2377,Z3746⟩,⟨(R u28 Z549 28),Z1557,Z2748,Z3906⟩,⟨Z785,(R (R Z1814 u100 100) u115 115),(R u57 Z3117 57),Z4010⟩,⟨Z1105,(R (R Z2138 u44 44) u58 58),Z3424,Z4116⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4140,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1149 7),(R u124 (R u108 Z2255 108) 124),Z3546⟩,⟨(R u1 Z398 1),Z1471,Z2437,Z3789⟩,⟨(R Z647 u69 69),Z1590,Z2811,(R Z3931 u120 120)⟩,⟨(R u65 Z849 65),(R u37 Z1911 37),Z3193,Z4050⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4160 u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z1209 84),(R u101 Z2317 101),Z3619⟩,⟨(R u26 Z456 26),Z1504,(R u57 Z2503 57),Z3833⟩,⟨(R u7 Z713 7),(R Z1630 u64 64),(R (R Z2885 u52 52) u64 64),Z3952⟩,⟨(R u84 Z945 84),(R u37 (R u7 Z1973 7) 37),(R (R Z3262 u123 123) u128 128),Z4069⟩⟩,⟨⟨Z267,(R u121 Z1276 121),Z2348,Z3710⟩,⟨Z514,Z1530,Z2620,Z3881⟩,⟨(R u71 Z751 71),Z1712,(R u57 Z3010 57),(R Z3974 u114 114)⟩,⟨(R Z1046 u5 5),(R u57 Z2067 57),Z3339,(R Z4091 u114 114)⟩⟩,⟨⟨(R u71 Z327 71),Z1381,Z2383,Z3758⟩,⟨(R u28 Z560 28),Z1566,Z2757,Z3910⟩,⟨Z795,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z3132 121),Z4015⟩,⟨Z1112,(R (R Z2143 u44 44) u58 58),Z3439,(R Z4120 u114 114)⟩⟩⟩,⟨⟨⟨⟨Z61,Z4145,Z61,Z61⟩,(R u71 Z1167 71),(R u124 (R u108 Z2268 108) 124),Z3568⟩,⟨(R u65 Z421 65),Z1485,(R (R Z2458 u44 44) u64 64),Z3805⟩,⟨Z678,Z1595,Z2824,Z3937⟩,⟨Z871,(R u101 Z1932 101),(R Z3209 u122 122),Z4055⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4167,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z1220 84),Z2332,Z3653⟩,⟨Z467,Z1509,Z2560,Z3840⟩,⟨(R u7 Z722 7),(R (R Z1654 u92 92) u128 128),(R u57 Z2922 57),(R Z3956 u120 120)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R u101 (R u71 Z1999 71) 101),Z3320,(R Z4073 u114 114)⟩⟩,⟨⟨Z285,(R Z1282 u90 90),Z2365,Z3716⟩,⟨Z529,Z1540,(R u37 Z2716 37),Z3885⟩,⟨Z768,(R u36 Z1727 36),(R u57 Z3014 57),Z3979⟩,⟨Z1067,(R u57 Z2080 57),Z3375,(R Z4095 u120 120)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1390 u92 92) u123 123),Z2389,Z3762⟩,⟨Z577,Z1572,Z2766,Z3919⟩,⟨Z800,(R u101 Z1889 101),(R u121 Z3142 121),Z4036⟩,⟨Z1122,Z2170,Z3449,(R Z4124 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4132,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1127,(R Z2195 u44 44),Z3500⟩,⟨(R u7 Z341 7),(R u28 (R u26 Z1397 26) 28),Z2414,Z3778⟩,⟨Z602,Z1582,Z2772,Z3924⟩,⟨Z807,(R u101 Z1896 101),Z3158,Z4042⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4151,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1175 71),(R u37 Z2290 37),Z3608⟩,⟨Z444,Z1495,(R u108 Z2468 108),Z3826⟩,⟨Z697,Z1604,Z2862,Z3944⟩,⟨(R u26 Z884 26),(R u101 Z1939 101),(R Z3234 u64 64),(R Z4060 u115 115)⟩⟩,⟨⟨(R Z162 u20 20),(R u57 (R u26 Z1242 26) 57),Z2341,Z3663⟩,⟨Z493,Z1516,(R (R Z2567 u52 52) u58 58),Z3873⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1672 1) 37),(R u57 Z2927 57),Z3964⟩,⟨(R (R u84 Z1017 84) u92 92),Z2025,Z3327,Z4082⟩⟩,⟨⟨(R Z296 u69 69),(R u28 (R u26 Z1302 26) 28),Z2374,Z3724⟩,⟨Z545,(R Z1548 u90 90),(R u101 Z2738 101),Z3898⟩,⟨Z777,(R (R Z1761 u100 100) u114 114),(R u57 Z3111 57),Z4007⟩,⟨Z1098,Z2117,Z3388,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4136 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1139 7),(R Z2222 u123 123),Z3525⟩,⟨(R u71 Z368 71),Z1468,Z2427,Z3784⟩,⟨Z628,Z1586,Z2806,(R Z3928 u114 114)⟩,⟨(R u1 Z830 1),(R u101 (R Z1904 u69 69) 101),(R Z3182 u64 64),(R Z4046 u120 120)⟩⟩,⟨⟨⟨Z87,(R Z4156 u114 114),Z87,Z87⟩,Z1198,(R u101 Z2307 101),Z3616⟩,⟨(R u26 Z452 26),Z1499,(R u57 Z2493 57),Z3830⟩,⟨Z703,(R u28 Z1612 28),(R Z2882 u52 52),Z3949⟩,⟨Z932,Z1958,(R (R Z3258 u123 123) u128 128),Z4065⟩⟩,⟨⟨(R Z189 u100 100),(R u57 Z1253 57),Z2345,Z3674⟩,⟨Z506,Z1520,(R Z2616 u52 52),Z3877⟩,⟨(R u71 Z746 71),(R u101 (R u65 Z1698 65) 101),(R u121 Z2941 121),Z3971⟩,⟨Z1032,Z2031,Z3335,Z4088⟩⟩,⟨⟨(R u71 Z320 71),(R u28 Z1349 28),Z2378,Z3752⟩,⟨(R u28 Z552 28),Z1560,Z2753,Z3907⟩,⟨Z787,(R u36 Z1819 36),(R u57 Z3118 57),(R Z4011 u114 114)⟩,⟨Z1106,(R (R Z2140 u44 44) u58 58),Z3427,Z4117⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4141 u114 114),Z35,Z35⟩,(R u71 Z1161 71),(R u124 (R u108 Z2259 108) 124),Z3563⟩,⟨(R u1 Z405 1),Z1474,Z2439,Z3791⟩,⟨(R Z651 u69 69),Z1591,Z2813,(R Z3932 u120 120)⟩,⟨Z859,(R u37 Z1912 37),(R (R Z3205 u122 122) u128 128),Z4051⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4161 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1210,Z2325,Z3620⟩,⟨(R u26 Z457 26),(R u26 Z1505 26),(R u121 Z2532 121),Z3835⟩,⟨(R u7 Z714 7),Z1634,(R u57 Z2919 57),Z3953⟩,⟨(R u84 Z948 84),(R u37 (R u7 Z1974 7) 37),(R Z3263 u123 123),Z4070⟩⟩,⟨⟨(R Z269 u5 5),(R u121 Z1277 121),Z2353,Z3712⟩,⟨Z519,Z1534,(R u37 Z2703 37),Z3882⟩,⟨Z758,(R u36 Z1723 36),(R u57 Z3011 57),(R Z3975 u115 115)⟩,⟨Z1051,(R u57 Z2070 57),Z3341,(R Z4092 u114 114)⟩⟩,⟨⟨(R u71 Z328 71),Z1384,Z2385,Z3759⟩,⟨(R u28 Z563 28),Z1568,Z2758,Z3913⟩,⟨Z796,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u121 Z3136 121),Z4016⟩,⟨Z1117,(R u108 Z2144 108),Z3443,(R Z4121 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4146,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u71 Z1169 71),(R u108 (R Z2271 u100 100) 108),Z3569⟩,⟨(R u65 Z424 65),Z1487,(R Z2459 u64 64),Z3806⟩,⟨Z679,Z1597,Z2830,Z3938⟩,⟨(R u26 Z873 26),(R u101 Z1933 101),(R (R Z3210 u122 122) u128 128),Z4056⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1222,Z2333,Z3654⟩,⟨Z470,Z1510,(R (R Z2562 u52 52) u58 58),Z3854⟩,⟨(R u7 Z723 7),(R (R Z1655 u92 92) u128 128),(R u57 Z2923 57),Z3958⟩,⟨(R u84 Z1002 84),(R u101 (R u71 Z2000 71) 101),Z3321,(R Z4074 u115 115)⟩⟩,⟨⟨Z287,(R u28 (R u26 Z1291 26) 28),Z2367,Z3718⟩,⟨Z531,Z1541,(R u37 Z2719 37),Z3886⟩,⟨Z771,(R u36 Z1728 36),(R u57 Z3015 57),Z4000⟩,⟨(R Z1072 u69 69),(R u121 Z2093 121),Z3382,(R Z4096 u120 120)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1391 u92 92) u123 123),Z2392,Z3763⟩,⟨(R u108 Z579 108),Z1574,Z2767,Z3920⟩,⟨Z801,(R u101 Z1890 101),(R u121 Z3143 121),Z4037⟩,⟨Z1123,Z2187,Z3458,(R Z4125 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2280587 ok2280587)
