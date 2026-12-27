import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16107823216) (lf 286739) (lf 286739)) (lf 8486285992611741450374) (lf 6241820693) (lf 3277117)) (node (lf 385041) (lf 35737416572945) (lf 1585320401457348640) (lf 3482023)) (node (lf 7822230218758660702340) (lf 68723839311925) (lf 62129856897071) (lf 131951596797976)) (node (lf 14966579355) (lf 7896134315035445444742) (lf 3449251) (lf 13087719478))) (node (node (node (lf 4630585349) (lf 138553901154406) (lf 4630585349) (lf 4630585349)) (lf 96768365985928) (lf 1761493) (lf 3457353)) (node (lf 3288473609) (lf 33538661720085) (lf 129757540286628) (lf 3539327)) (node (lf 1253401) (lf 4228341815) (lf 13577312605488510992432) (lf 131951865233436)) (node (lf 8265006124671624773784) (lf 630851) (lf 3457297) (lf 116560715481146))) (node (node (lf 1237127) (lf 90673421238059478307651620) (lf 16846119067) (lf 3539285)) (node (lf 10403094675) (lf 12752183446) (lf 57731273269289) (lf 12886007872)) (node (lf 1269787) (lf 96716463925156082222497824) (lf 16980599003) (lf 131952670539816)) (node (lf 29139809902597) (lf 100344827939109294114897932) (lf 3391773) (lf 138551351017536))) (node (node (lf 110512261177481) (lf 11745452199) (lf 139103053717661) (lf 3514795)) (node (lf 86321931657363) (lf 1414164371814563866) (lf 62129722466349) (lf 85772107743256)) (node (lf 85837127663781805736230924) (lf 46734412161093) (lf 2072817) (lf 102266661453876)) (node (lf 1368103) (lf 62128917192781) (lf 3309873) (lf 13422420040)))) (node (node (node (node (lf 1106053) (lf 123159530176596) (lf 1106053) (lf 1106053)) (lf 57727112224777) (lf 14832804037) (lf 3440961)) (node (lf 1433745) (lf 91882494582086001678942224) (lf 1925347) (lf 3449251)) (node (lf 30238650343447) (lf 68723570810925) (lf 7449927727) (lf 98966515908636)) (node (lf 53330676293663) (lf 57729796874309) (lf 3383707) (lf 116560447045686))) (node (node (lf 78582687194285503361908741) (lf 10994736874783114616866) (lf 1843413) (lf 3195211)) (node (lf 9731940489) (lf 1482900) (lf 1612349146718330918) (lf 10470088732)) (node (lf 31338296188937) (lf 106115691405487) (lf 16175194349) (lf 100066832859176)) (node (lf 2885984291) (lf 1794253) (lf 3227927) (lf 131953878499386))) (node (node (lf 22541666164741) (lf 130303739125901) (lf 68725987057755) (lf 3473751)) (node (lf 14161240211) (lf 35737953558581) (lf 7315742763) (lf 1695751)) (node (lf 10404368998033204142098) (lf 11806208975238511067168) (lf 1135045110511911098) (lf 102266124582956)) (node (lf 99517413499043) (lf 14832738445) (lf 3227943) (lf 1695939))) (node (node (lf 24740957921293) (lf 16040452263) (lf 1826911) (lf 3457383)) (node (lf 117108525670547) (lf 137451705688218) (lf 139104127639725) (lf 100065759117336)) (node (lf 990879889489084556) (lf 13758963909) (lf 1974465) (lf 109963242962996)) (node (lf 56628003282983) (lf 62128917192721) (lf 3408183) (lf 123158724870216)))) (node (node (node (node (lf 1204359) (lf 123159664394326) (lf 1204359) (lf 1204359)) (lf 89464347826474012186542088) (lf 52232641372183) (lf 3547567)) (node (lf 1433759) (lf 132503030849705) (lf 15772442787) (lf 3391869)) (node (lf 84023517438318590189256710) (lf 95509714830349899516968988) (lf 1080995317913796814) (lf 10469531676)) (node (lf 53330676293661) (lf 12101424440460528091144) (lf 3178765) (lf 131953610063926))) (node (node (lf 11074183301) (lf 102816082649251) (lf 1843353) (lf 3440973)) (node (lf 14026940553) (lf 1499191) (lf 127008828350631) (lf 11543830572)) (node (lf 10330428896601853558792) (lf 105015911309487) (lf 2056419) (lf 13087604776)) (node (lf 15235063971) (lf 1794243) (lf 3424537) (lf 109964048269376))) (node (node (lf 40134926016521) (lf 1062944631225090188) (lf 53332555702301) (lf 3211615)) (node (lf 46730922074131) (lf 31339772715033) (lf 15906726059) (lf 14362001415)) (node (lf 120409073885339) (lf 1597507) (lf 16980599005) (lf 13892943916)) (node (lf 11611218085) (lf 778319) (lf 3457321) (lf 14362894422))) (node (node (lf 9887797112474236461060) (lf 26941189365801) (lf 6510338079) (lf 3457387)) (node (lf 99516071190661) (lf 35738222026797) (lf 16980484301) (lf 13087473688)) (node (lf 4228128799) (lf 14295801989) (lf 3195139) (lf 117659824472116)) (node (lf 96218610196643) (lf 14698586323) (lf 3522871) (lf 14227767375)))) (node (node (node (node (lf 1597603) (lf 126458870415456) (lf 1597603) (lf 1597603)) (lf 97318121824393) (lf 1540282755446259734) (lf 3342663)) (node (lf 1187857) (lf 132503030800529) (lf 15906414757) (lf 3408255)) (node (lf 100615985488019) (lf 4362592311) (lf 62129856946257) (lf 116558702215196)) (node (lf 53330676293649) (lf 13490512069) (lf 3260687) (lf 13087752250))) (node (node (lf 188423) (lf 1417261) (lf 6376087579) (lf 3375445)) (node (lf 1543675923) (lf 11437260579666835849238) (lf 130857387475110) (lf 12214919222)) (node (lf 10805780631) (lf 1581121) (lf 1024085) (lf 116559507521576)) (node (lf 24741763391523) (lf 5436448837) (lf 3195163) (lf 117660629778496))) (node (node (lf 92918464454789) (lf 7449468967) (lf 121510733455517) (lf 3408225)) (node (lf 29138736029701) (lf 35737953443865) (lf 9224444023324234498218) (lf 16107044871)) (node (lf 1286173) (lf 1630403) (lf 25636487262) (lf 126455380754476)) (node (lf 99517413499013) (lf 1827023) (lf 3309867) (lf 16107044931))) (node (node (lf 95118293049477) (lf 35737416605737) (lf 1843297) (lf 3375473)) (node (lf 117108525670533) (lf 33539064438813) (lf 9298240007368015970476) (lf 116558433779736)) (node (lf 10805829783) (lf 98530627489893313900199942) (lf 3293443) (lf 138550545711156)) (node (lf 127005875314855) (lf 14698569875) (lf 3522875) (lf 15033172047))))) (node (node (node (node (node (lf 548883) (lf 16912449615) (lf 548883) (lf 548883)) (lf 8486322024707295297670) (lf 1531274456545656852) (lf 3350935)) (node (lf 9961593105864873607174) (lf 62126769446953) (lf 1585320401457250336) (lf 3506545)) (node (lf 1237015) (lf 35738221912093) (lf 7584210991) (lf 138548666662936)) (node (lf 12819095703) (lf 8486430125394151096454) (lf 3482023) (lf 109963377180726))) (node (node (node (lf 4630618117) (lf 138554572243056) (lf 4630618117) (lf 4630618117)) (lf 1400875) (lf 1843415) (lf 3490121)) (node (lf 5435957257) (lf 4094074901) (lf 15839297700) (lf 10200743943)) (node (lf 18143619768329) (lf 4228341807) (lf 13577312605488510795824) (lf 138548935098396)) (node (lf 8265006124671624741008) (lf 12175328519692063703106) (lf 3490065) (lf 117660227125306))) (node (node (lf 1368199) (lf 90673421184014633310388236) (lf 9224371956933029675162) (lf 3359063)) (node (lf 14161191059) (lf 12282282134) (lf 62129453998121) (lf 1105987)) (node (lf 32437673631771) (lf 11806208975238779568176) (lf 16980598971) (lf 138549740404776)) (node (lf 10773132750418941878276) (lf 14832771277) (lf 3440925) (lf 13422362691))) (node (node (lf 7379382255801213173892) (lf 12819226795) (lf 139103053652125) (lf 3539297)) (node (lf 99516071190675) (lf 138001528610971) (lf 16175177963) (lf 92369177608216)) (node (lf 720662262378037388) (lf 46734143692805) (lf 2072801) (lf 105565196386356)) (node (lf 30239321546787) (lf 62128917192777) (lf 3375413) (lf 13893173320)))) (node (node (node (node (lf 1204357) (lf 126458065109076) (lf 1204357) (lf 1204357)) (lf 89462576903014139050622984) (lf 14295802005) (lf 3473729)) (node (lf 1695889) (lf 97318524526761) (lf 1859747) (lf 3187075)) (node (lf 47830836387863) (lf 68723570810909) (lf 110620845065368920025317422) (lf 100066027552796)) (node (lf 35736342732825) (lf 44535120437257) (lf 3178761) (lf 117659958689846))) (node (node (lf 10000343173) (lf 102816082665643) (lf 1745097) (lf 3244363)) (node (lf 10805715085) (lf 12148048020) (lf 1612345848116068390) (lf 11274616839)) (node (lf 84626873552489231146975240) (lf 106115691405471) (lf 16175194289) (lf 102265856147496)) (node (lf 2886000675) (lf 1925325) (lf 3277079) (lf 138550948364346))) (node (node (lf 40133852209157) (lf 130303739076749) (lf 53332555767885) (lf 3490135)) (node (lf 945840594210685075) (lf 31339772813337) (lf 7449960491) (lf 1695879)) (node (lf 87421711769747) (lf 11806208974138999439392) (lf 2072701) (lf 105564659515436)) (node (lf 11611185315) (lf 1695823) (lf 3260711) (lf 14227767363))) (node (node (lf 42334217707533) (lf 16040583343) (lf 53332690034775) (lf 3506535)) (node (lf 117110136283283) (lf 137451504222362) (lf 16980517101) (lf 102264782405656)) (node (lf 990878240020267148) (lf 14295834821) (lf 1843393) (lf 12080242740)) (node (lf 56628540153895) (lf 101553901283135817486237712) (lf 3424567) (lf 126457259802696)))) (node (node (node (node (lf 1335431) (lf 126458199326806) (lf 1335431) (lf 1335431)) (lf 89464347826477860678582280) (lf 188022797295686) (lf 3227973)) (node (lf 1695903) (lf 97318390276241) (lf 15906660549) (lf 3416479)) (node (lf 84023517546408279781031942) (lf 1564735) (lf 1080995317913600174) (lf 13087506460)) (node (lf 35736342700049) (lf 12101532526851584983048) (lf 3162383) (lf 138550679928886))) (node (node (lf 13221666949) (lf 129205167055019) (lf 1646745) (lf 3178833)) (node (lf 14027202705) (lf 1396149973103861798) (lf 130857387704518) (lf 12080021511)) (node (lf 10330428900450345598984) (lf 105015911309471) (lf 2056403) (lf 109962437656616)) (node (lf 11476983971) (lf 1925315) (lf 3473689) (lf 12885549120))) (node (node (lf 40134926082057) (lf 1062946280693858444) (lf 68725987057693) (lf 3318163)) (node (lf 15944596496389) (lf 35737953542185) (lf 16846282987) (lf 14362402902)) (node (lf 120407194820755) (lf 565315) (lf 16980484317) (lf 116559775957036)) (node (lf 99517145063557) (lf 909391) (lf 3506473) (lf 15033172035))) (node (node (lf 95117487743109) (lf 62125695688749) (lf 105784551419033653416149022) (lf 3211631)) (node (lf 117108257235077) (lf 35738222026781) (lf 16980484269) (lf 109961363914776)) (node (lf 2080595991) (lf 7822338331541218279556) (lf 3227907) (lf 123157382692916)) (node (lf 100616656707747) (lf 14295916691) (lf 3359035) (lf 14228774996)))) (node (node (node (node (lf 873787397950718084) (lf 131956428636256) (lf 873787397950718084) (lf 873787397950718084)) (lf 96768366002340) (lf 14430134471) (lf 3375433)) (node (lf 1140957193) (lf 7084346957107568115856) (lf 15839543492) (lf 3441023)) (node (lf 118209782145171) (lf 4362592303) (lf 62129856716849) (lf 117658213859356)) (node (lf 106113677910173) (lf 13490512009) (lf 3293455) (lf 109963645616186))) (node (node (lf 319495) (lf 33538393350181) (lf 14832853203) (lf 3391829)) (node (lf 1812111379) (lf 105015642742935) (lf 1071983720075411622) (lf 12482723847)) (node (lf 10268893321) (lf 35738356260921) (lf 1024053) (lf 117659019165736)) (node (lf 29139809902627) (lf 6241787981) (lf 3244315) (lf 123158187999296))) (node (node (lf 92919001325701) (lf 11879702695) (lf 139103053766813) (lf 3440993)) (node (lf 46730922074117) (lf 1531963) (lf 1941613) (lf 16107233392)) (node (lf 51129237020685) (lf 1728707) (lf 25636487230) (lf 131952938975276)) (node (lf 12148121765) (lf 1958095) (lf 3326251) (lf 16107724912))) (node (node (lf 112711552966797) (lf 62125695672361) (lf 53332690051105) (lf 3408241)) (node (lf 117110136348821) (lf 68723570860061) (lf 1957999) (lf 117657945423896)) (node (lf 12819112095) (lf 98531217785703672605851654) (lf 3326211) (lf 102266795671606)) (node (lf 127005875298467) (lf 8043744303020015894674) (lf 3178813) (lf 15034081376))))) (node (node (node (node (node (lf 548899) (lf 16913129596) (lf 548899) (lf 548899)) (lf 1384489) (lf 14295916741) (lf 3375425)) (node (lf 1187975) (lf 62125695639569) (lf 1585320401323032608) (lf 3539313)) (node (lf 30238247673875) (lf 68723839311917) (lf 7449960551) (lf 92369446043676)) (node (lf 1318945) (lf 8486466157489704943750) (lf 3522821) (lf 12214460470))) (node (node (lf 2483200005) (lf 32438613270563) (lf 1761481) (lf 3539273)) (node (lf 5436219409) (lf 11363464596172608667668) (lf 1892455) (lf 10201653272)) (node (lf 31338296188951) (lf 4228341791) (lf 13577312605488242360368) (lf 94569274638376)) (node (lf 8265006124671490523280) (lf 1695949) (lf 3227925) (lf 123157785346106))) (node (node (lf 1630343) (lf 90673421238059478307602444) (lf 1810525) (lf 3408215)) (node (lf 10403111059) (lf 104465886920854) (lf 1925227) (lf 1597575)) (node (lf 32437539397651) (lf 11806208975238779568160) (lf 16846250171) (lf 98967589650476)) (node (lf 99517145063587) (lf 14832738501) (lf 3522845) (lf 13423370312))) (node (node (lf 1155085) (lf 16040452267) (lf 9298167940976811344076) (lf 3359079)) (node (lf 117108257235091) (lf 104466155389082) (lf 16980484331) (lf 94568200896536)) (node (lf 8117288054694580748428) (lf 46734412128261) (lf 2072769) (lf 12080144436)) (node (lf 56627600613411) (lf 53331750363153) (lf 3391797) (lf 116561655005256)))) (node (node (node (node (lf 1335429) (lf 131955623329876) (lf 1335429) (lf 1335429)) (lf 89464347826477860678582308) (lf 990909030104334484) (lf 3506497)) (node (lf 1302663) (lf 132503030849709) (lf 15772475619) (lf 3219847)) (node (lf 47832447000599) (lf 68723570745373) (lf 132507192090855) (lf 102265050841116)) (node (lf 53328528777241) (lf 57729796874249) (lf 3227913) (lf 123157516910646))) (node (node (lf 11074084997) (lf 102815948431523) (lf 1745049) (lf 3260747)) (node (lf 10805715081) (lf 12148048020) (lf 13208364209916567142438) (lf 11275395112)) (node (lf 10330320810210796666888) (lf 106115691372719) (lf 16175177905) (lf 105564391079976)) (node (lf 11208532131) (lf 1794255) (lf 3375385) (lf 12885450816))) (node (node (lf 22541666230281) (lf 1062946280693907620) (lf 68725987057749) (lf 3539287)) (node (lf 1220629) (lf 35737953558569) (lf 1630363545496281130) (lf 14227767303)) (node (lf 102815008792731) (lf 12953575585) (lf 1711436585126035516) (lf 13087637548)) (node (lf 12148056227) (lf 663631) (lf 3375401) (lf 14228676692))) (node (node (lf 24740957888517) (lf 8781505959783715651750) (lf 6510338139) (lf 3539303)) (node (lf 86321931657349) (lf 1126004372998013082) (lf 16175177933) (lf 105563317338136)) (node (lf 990879889489035404) (lf 13490495621) (lf 138554573062336) (lf 13893009460)) (node (lf 88858040197222780681601030) (lf 8855446076609906966728) (lf 3473719) (lf 131954818023496)))) (node (node (node (node (lf 1335443) (lf 131955757547606) (lf 1335443) (lf 1335443)) (lf 89464347826477860678565896) (lf 188022797295638) (lf 3227975)) (node (lf 1695919) (lf 132503030833297) (lf 15906660517) (lf 3359103)) (node (lf 100615582834835) (lf 35738356244535) (lf 1076488969238724782) (lf 109961632350236)) (node (lf 53328528744465) (lf 12101532530700077023240) (lf 3211535) (lf 105565599039546))) (node (node (lf 13221798021) (lf 129205167022243) (lf 1008923978503880856) (lf 3211601)) (node (lf 7674638256168252833928) (lf 1396149973103861782) (lf 130857387704486) (lf 12080701492)) (node (lf 10330428900450345582600) (lf 864796144299262110) (lf 1859795) (lf 11274936360)) (node (lf 1017906985415508131) (lf 1925339) (lf 3490073) (lf 13893107776))) (node (node (lf 79791760605864921497911300) (lf 7449485359) (lf 105181121517887267174711324) (lf 3342687)) (node (lf 29139004497941) (lf 35737953542169) (lf 16040943787) (lf 15033491552)) (node (lf 120409073868947) (lf 581699) (lf 139105000063196) (lf 117659287601196)) (node (lf 12148088997) (lf 1712335) (lf 3522857) (lf 15033983072))) (node (node (lf 95118293082253) (lf 35737416622121) (lf 1008928926708908190) (lf 3260783)) (node (lf 117110136316053) (lf 68723839311931) (lf 15906480301) (lf 10201194520)) (node (lf 6375596059) (lf 1630279) (lf 3252619) (lf 126455917625396)) (node (lf 127004935774371) (lf 14698602707) (lf 3391803) (lf 14362001487)))) (node (node (node (node (lf 1089541) (lf 138553498501216) (lf 1089541) (lf 1089541)) (lf 92919873962120) (lf 14430036119) (lf 3408201)) (node (lf 5435957261) (lf 8855301943827497320592) (lf 15839543460) (lf 3473791)) (node (lf 118209782210711) (lf 4362592287) (lf 62129454063665) (lf 123155772080156)) (node (lf 88521223381137) (lf 13490495625) (lf 3326223) (lf 12482895930))) (node (node (lf 581639) (lf 59926403915789) (lf 14832853147) (lf 3424597)) (node (lf 1812127763) (lf 104465886920854) (lf 62129454243913) (lf 12483354682)) (node (lf 10268876937) (lf 35738356228145) (lf 696373) (lf 123156577386536)) (node (lf 29140078370853) (lf 5436448781) (lf 3277083) (lf 126456722931776))) (node (node (lf 110512261111941) (lf 12819243183) (lf 139103053717709) (lf 3473761)) (node (lf 46732801155093) (lf 1414164371881812010) (lf 62129722712109) (lf 16912449543)) (node (lf 85837127537679366701088780) (lf 1859779) (lf 25636356158) (lf 138550008840236)) (node (lf 11611185285) (lf 1712209) (lf 3391789) (lf 16912449603))) (node (node (lf 918828891648401540) (lf 62126769446957) (lf 53332689952801) (lf 3441009)) (node (lf 117110136283269) (lf 35738221977645) (lf 7584211051) (lf 123155503644696)) (node (lf 10671579287) (lf 98531217821735768159698950) (lf 3350935) (lf 105565330604086)) (node (lf 127005875364007) (lf 1744981) (lf 3195197) (lf 15436734566))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117661971955796) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663433) (lf 121510330785989) (lf 3408193)) (node (lf 1302673) (lf 62126769446929) (lf 1892579) (lf 3252619)) (node (lf 47830433718291) (lf 68723839311901) (lf 7449960495) (lf 94568469331996)) (node (lf 53328528793625) (lf 1646665) (lf 3547567) (lf 13893025846))) (node (node (lf 4630814725) (lf 58827831877675) (lf 1761433) (lf 3162443)) (node (lf 82209907429036952849055752) (lf 1482916) (lf 1612349146718330950) (lf 10469212167)) (node (lf 31338296188949) (lf 106115691405495) (lf 13577312604388730732592) (lf 98967321215016)) (node (lf 1335331) (lf 1679555) (lf 3211543) (lf 126456320278586))) (node (node (lf 1122313) (lf 130303739125925) (lf 53332555817045) (lf 3424599)) (node (lf 14161207443) (lf 104465886920854) (lf 7449976939) (lf 13422878792)) (node (lf 50031738724379) (lf 11806208975238779502624) (lf 16846119099) (lf 100067101294636)) (node (lf 11342749859) (lf 15906480325) (lf 3227941) (lf 1695811))) (node (node (lf 24740152582149) (lf 12819226791) (lf 8265136760400524181660) (lf 3424615)) (node (lf 99516339626131) (lf 137451705688234) (lf 15906726061) (lf 98966247473176)) (node (lf 990879889489084564) (lf 11953832472922519257092) (lf 1974497) (lf 13087703092)) (node (lf 30239724216359) (lf 62127843385361) (lf 3359031) (lf 117661166649416)))) (node (node (node (node (lf 1597573) (lf 138552693194836) (lf 1597573) (lf 1597573)) (lf 89464347790445215167578120) (lf 1761367) (lf 3522881)) (node (lf 1433735) (lf 106114751783081) (lf 15504007331) (lf 3375485)) (node (lf 84022336846697872777953286) (lf 95509714816837451367415836) (lf 131407411994799) (lf 105563585773596)) (node (lf 53328528777233) (lf 12101532530700077023300) (lf 3326217) (lf 126456051843126))) (node (node (lf 13221568645) (lf 129205167038635) (lf 1843401) (lf 3342667)) (node (lf 11879456905) (lf 12148048020) (lf 131407143526599) (lf 11543085063)) (node (lf 10330428900450345598996) (lf 106115691372703) (lf 1085498367919390896) (lf 11274838056)) (node (lf 11476967587) (lf 1925327) (lf 3408153) (lf 13087801408))) (node (node (lf 40133852274697) (lf 1062946280693907596) (lf 53332555767837) (lf 3277149)) (node (lf 29138736029715) (lf 35737953558553) (lf 16040960235) (lf 14228185172)) (node (lf 102814874558611) (lf 106115624206496) (lf 16980599021) (lf 109962706092076)) (node (lf 99517413531813) (lf 647239) (lf 3424553) (lf 14362001475))) (node (node (lf 42334217674757) (lf 1450033) (lf 6510338135) (lf 3359083)) (node (lf 99516339658901) (lf 35738222026805) (lf 16175177901) (lf 10201096216)) (node (lf 1302559) (lf 14295867589) (lf 3187075) (lf 116560312827956)) (node (lf 88859811084653856798556166) (lf 14430150867) (lf 3506487) (lf 138551887888456)))) (node (node (node (node (lf 1597587) (lf 138552827412566) (lf 1597587) (lf 1597587)) (lf 97318121824421) (lf 188022327394326) (lf 3260743)) (node (lf 927837191354318982) (lf 106114751733905) (lf 15235326117) (lf 3383707)) (node (lf 100615985504407) (lf 4362592315) (lf 1974385) (lf 13892812828)) (node (lf 53330676293657) (lf 12101532530700077006856) (lf 3244303) (lf 12482797626))) (node (node (lf 73735) (lf 1053937981860438178) (lf 1794139) (lf 3342673)) (node (lf 1204243) (lf 1396146674501730326) (lf 127008761233574) (lf 12214255623)) (node (lf 10268893333) (lf 864796144030826654) (lf 16779067602) (lf 13892911144)) (node (lf 1351717) (lf 1053962173398220994) (lf 3522841) (lf 116561118134336))) (node (node (lf 84122371432581) (lf 7449468971) (lf 139103053766869) (lf 3375457)) (node (lf 46731190542357) (lf 31339638497305) (lf 15772442795) (lf 15436144742)) (node (lf 981871590655615122) (lf 1614019) (lf 7449862207) (lf 123156845821996)) (node (lf 11342749829) (lf 1695943) (lf 3260715) (lf 15436636262))) (node (node (lf 112710479126669) (lf 62126769446959) (lf 1008928926440472734) (lf 3285391)) (node (lf 99516339626117) (lf 68723570860085) (lf 139104127393965) (lf 13892780056)) (node (lf 6375596055) (lf 56630687899719) (lf 3285391) (lf 131953475846196)) (node (lf 100617059377319) (lf 14430134419) (lf 3506491) (lf 14362992726)))) (node (node (node (node (lf 2483101701) (lf 131956831289446) (lf 2483101701) (lf 2483101701)) (lf 96768366002312) (lf 999917328870719638) (lf 3424585)) (node (lf 2214731785) (lf 1482805) (lf 15168209060) (lf 3506559)) (node (lf 7895918115861830975622) (lf 34638576148527) (lf 13577312605488510992464) (lf 126454307012636)) (node (lf 106113677893777) (lf 936859236700815496) (lf 3408145) (lf 13893058618))) (node (node (lf 1122439) (lf 90671650296583557193433100) (lf 14967070875) (lf 3473749)) (node (lf 10134659219) (lf 12752183462) (lf 62129454243881) (lf 12885426183)) (node (lf 720660063086346376) (lf 35737953509409) (lf 16980599019) (lf 126455112319016)) (node (lf 24741763391493) (lf 5167947789) (lf 3326235) (lf 131954281152576))) (node (node (lf 92919001391241) (lf 16040468655) (lf 121510330736797) (lf 3490145)) (node (lf 83418980840616371454885892) (lf 1414164371881811994) (lf 68727060930605) (lf 16912539772)) (node (lf 85837127663781805736280084) (lf 1613893) (lf 210014103650366) (lf 100067638165556)) (node (lf 12148056197) (lf 53331750395977) (lf 3178801) (lf 16913031292))) (node (node (lf 253969) (lf 62125695672337) (lf 1585320401457348688) (lf 3457393)) (node (lf 7822122132367603810436) (lf 35738221977629) (lf 7584211047) (lf 126454038577176)) (node (lf 12819095707) (lf 127008023060679) (lf 3424517) (lf 12214362166)) (node (lf 6715398561535624495238) (lf 51132995510293) (lf 3244349) (lf 16107044943))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5405f88370586099c16045cf8d12173a4a8c3130581253e4398484929b08541a48835906a173a4a5c3e3032e0e5c1a48949906a187a4a3c3e30909251608d82c292870bcc0c583449283065c49fc28305b2014c10a8135127b174434085b2926b14fc29884b3096e158449a493b832e04ba49cc18d126f014c09a493584d2144a499c1f3057d18b617883428aef0e8c2bb862c9263079c18f82b28b6b19842da492f906a16c2496c22f04a124ae2438910925324540eb821d093a127c1e3802f06e5249e26183e307292496243837f096d248e0f582b2924300e401d82b691030bf4440491f83d61304108491788ae245a48ec4ff08de149420986790c871a5c321491b887a055a48cc1d70439245e1f8840c922b075c1b8849e92270c641a14911838e1272487c4d30a6d243614880968c4f07e425b456f8ade189c1d1447589fe11bc2af443f8d1a15c2132c4cf0a2609ac13282e6834b13fc25f88288343068404381a4813f028404f83488303060421f8474921709a412f821e8c7b1a2431e490986420ad2483c8f7012e24160a6833305d123de11588f6920714e439c49018a761d0a47fc4ff0a3d23f60a7879891f7122c24e48f98c520e8a47bc33105cd23ce47988ca91eb22e41a548f38a7a1b9a478c22d05d515f62be862e865708c4173432986520caa477c46f0ab923b629e878891d714f439c48e98a721c0a473c2fd05de1d2244ec44d0909199644e866491cb07dc04b48e391ba23863b788df8a721de246ec53d0a76203a46dc2fd06021d7246cc4870935235e0ed88d589e61272469c1c9054d170634985c091a3121c24f48cf83f20872466c53d0df1185e33b8616919710ac37c48c983e60b0a463c53d0ec50cae1958096918b05ec04b48c38a7a1eda460c1c7044117162c385c4917f071415345818b02196a45ec5a70b731a342dc45dd8d26177245dc0e3055122e615285e50c0d211642285c0916f07443a247cd8f9a006a45ac6cf0fe6025a3ccc3f301951af63cc86bd003522ce0ea82ae8baf16f433b85d691631d8c457c5650ef1172e33b85ca915b22341a148ab83d620f2454c3c50935229e2ac88a590fe195a451c46f0829228641c85cc913f122c24f45f18be210542c3864c913b1a5c33c489b825e179e2f386970b59226604183a30b2a1a343144897857e0b0c0c1811e9107220c2f348958a6a101424f489383b60aaa448c83b0569220e2c486050689220618c883d907a0d0a439c60d0cbf198432f46958d2a1fbc29d876911021f1436388730a72216c3f246918d221a4c32c48818d2a1fbc29d889090df14842ac886390fe19e234ac6950aca1ec242dc0eb05511a5644186f30ac61fa40cb85610fda216c3b486950f060b3c431873310d707541534863863221ba34ac8830de6158c3f485610fda216c3b486c70f8a21ac440879b112607540ed88730e661d3c16c828305e20d0c30285890d2a156c2ae84ff08de1fac3f3848707ee218c29b489390b622461538768911f13fc1a3888d90ae156a440c54305520a9c44081db039a21cc29b80bf0182122416182c105d6099c11b486b8d8e1f1418983170f36150c15482a705d20304439485b91061bcc2b085630aca1fb43f487b1111a216a42bc8570d29216e44186f30aca1ec416a85630fd2065c2b087ed0a7a1f943f187c50842216c3f3886b10e311bc307c60f10e21572446c2d5032e14f43f2831306321e0c160810308421f9c23784150c86191c2c485810b5a181432b869b025e120c2ac82a30a360d2a441c8830d8e1f1415480e310e60a9a445c5870be1222622781910901221e07a82a8910b050416f48838ed214f421687e491030aa415380c310e521fe34b869490fb0b641a4486190c2156a43dc0fd055d199e33386890d3521e62a1853690df0a0c1a4885710dd21de237848090eb062c1a54873839a077c00d48718b0e1a8242dc5310a7e150442d486f8bce1a54159855b03c207ac27d87eb10db121c25a486b86920d1413e82ff0e9e1c5427984610aa921a6237810d0aba0ad4433c69b0bd71a242f5486583f20afc25b84b9091a09ac28948638a621b1c3e288630fca14e429e87ef0ed215842b185650a86153c3f682a90fd21ec43cd849d09360334018831703aa076c0e6835f00361ccc3a780e301ce0a0c17886f30e2a065c16c844f068220be417840290c714c436387e30f8a218c25984210701216e2a7885b076d218e3f184fb09a6218c294851304d609a415f48638a6614c436387e30f8a127424d803506de0edc22085410fde14ec3b481cd00361084214840b0fce1fa4065846f02061564430c41510bf1a6c42ec6890c8d216e1b7849a90b30fc429b48578d2e181242ac08300aa164c345858a90a703ec156485180ea094a427c6190b3b020c2be859c909b114c240484b89de076c24e484989de1272423c0cd05512116349860690871a4c348484187f214da41fc6970cc920f6159883b8c0a20e634b85e6906f006c10080bf058520d63448608828b05840af806d028a050c419c007010615c434685948aeb001c2b9c5750ae520c62c3860e905f181c31dc6930c7518ae00383a30ae61a1c315482d8bce0ad22f2c6930bc9177e2c9868b0bbd20ae0fc821e87670ecc00d482983d612a2228c3e108a21212413c27d0685209616482cf0dcd) (ReplayFast.packedGroup 6 0x1d3435381448373079c44041458372051417c870f071315943914145837205142b289870e1e113c1c4831f884a23e43dc414583720b4439186dd0fba200c06b8145085e109440e8817089e0634086812f0b5a16bc4af88390b820c7c4ac82b691f311bc4b341b98f2a15943d5414585a20d8c3f786dd0fba200c3e0856b0ad2207441184c300a6035c168844f031a24e42d685af0b6620e42e0858302c206e403481448713063422780d705a21afc3d687b30f62014c49c85ad0b5e16cc2d888390b8218ec2c1865b02c2100c2428069071206e40a2c93102891a9e13c87d10d4e10bc21288f90e1a1c7438d819712b923e613c82d101ae062c1a586050c1216c409a812f021a1e8c3e787f5062a23e2353c2790fa20b443e6870d0d4e1c4438a831500a60d0c3028609107217cc43f85b112aa1c6c211871d032e1f1409980d101b604242b9c2dd05be157411284390ae5261e2b285630f75257e2d685af1072170415982bd12b305840f18069028923e6026804910721eba440c1e312b120de2f78623082d0d8e06b85650ac615843d887bb0f7e113c0c6893907c60d562d8895e84e3014c2e6861b03720e541cb8355079e0d8c4ac81e704e2084a0dcc1e3037208423efc3cf109e0df23edc44f10ed1f5e16682cf0dc51f463e8870705e21c323eac487093e12741e383728fa30bcc18187488f9b035c0c587c58f8a0c543a4879b04f2014c1a587c9925e04d23e2c3450c0a182441c85b1025e04d40248053009a1f0c3f087af857a25640f182b28e9b1e8437c8739101e1e2438c87530e9a1e062b287b68e9b0be416887f10f960c544a1818b04f21814304860d12ba20e42d885cf100e0af421284230fca202402989390266034c3b3874d12b11d9e03483e50b251d360f181b904150af60f382b285170a4c14582bc8e6308b42ed80188e2725fc00b46f18a8e110a36dc4890a6d1b5e2a386c305d11b4e02c80b48d8b0ca404b814d05c91b0e0aa83b08d731fcc116822f001e1aa600b868c8d2f004441b46938592220200dc6db00351a2636a86888d0f1b7c34346818d4a1a0233fc6b90cfd19de36086768ceb1ad433a468d8d9e1f32338c6d30ce119be36b866e8cd31aa433446618d5a1982329c6b10ca5192e363864a876f1b2c1db4359808a0d621a8c6c306a11a2e1358986870b0f5c1c2438187ae0e021c1c3d70705180e365860286fb0f3c1be437b879e0dea1bcc3cf06f10df61aa837c86f70d541bd437986aa0de21dbc6c5076d006600c83b6801f003c1db4017802e0eda00dc7db00351a263ea801a8d0f1f7c00d46818de2006a33fc781003519de3d7801a8ceb1d9c00d46718fa2006a337c7d7003519a6389801a8cc31cc400d46538e9a006a325c7c50035180e3e4801a87630ec400d435986b2006a1a8c35100350d6e1ad801a874f0e9c00d435786ae006a1aec35d003515ee301857a8b7f180c2df458f8c06163a041c6530105001e32980068c6319dc33a45c98d0e17222e3c6870b8d16a634385a88b4b1a1c2d246158d0e1852308c68d11f115c634685708bfb1a342fe45858d161612014c6110051175630885d48af31a242bc461f8d12187a2fac6930be9164e33085928c47198432546218cc2188a2cdc6810b35165e34085968b471a0433f45a18d0219a22cfc6810c41133634b866f0999166e33884cc878318c41e040a78b3e029a2cbc5a1014d164e2d180a68107166c04145858b26020a2bfc597010500a62c280288af315fc01440078af2001a2bdc57b000d261e26785290a25051617c8144930b121c29b49418986250241bc017106d256601c8958927f130c49f4929801e24a21d1c3d3074509961ed826490ab00dc42a492d89d224b20f6c03b03d9043e01c810e83df00ec0f743eb879a0faa1b3c35306cd142e1e9850a88e70f442394055806e01521bec03d06f90dee01e837a86f300f41bc41138072044a088c039022114561ed851486e70d5c1b94063807e018a1f6c3d507d9047e020811e8403010c10041ff808607fa101c04304050fee1ad83fa8a230f6c288451387b6144a23bc3d908ed0e161ac838487030d641c0438386b20e0a0c0c3d90301260e1bf84b28b4f043420a45998b32020a21fc111000e10fc2d34673828205a22b8c571000d17e630885f88be71a5c2f9428d852a0a3404b4629845a0b9a2edc54505cd15ce0a480070ae616ea1d1c3a30a1618a434686728afb08a41d1857d0bb500060a480010451260608e82c0857b025c0208043057925fe2a2822f05cd25f627784a28977121c25d497b83a2128a2ccc6770b3125e63d2846f0f4525de1ed83d7097125d627d855a865f040c20a432d865e0cb404b49738086011425c405f80be02d24b8c4870965145624384890a2925be0eb849c88d711ac209496d80ea06740b646138d0e184a2c6c6870b1925ae25e8377071e25a620986430c35259e086818d12cb1054323c4810b03160432343c982ce058c21d83c908c9258e2f381328c5f18bc1d14961826624bc1a548c585860b0413388c492bf196c242495d859e0c541a0895b907625524acc109020a20ca4abc1f3112d255608682b48bbf177c04145b7831a12122d8c6890b61161e2c385b68b2b1654041482d81f60aa22c4c589021a20b22e8c6090bd6248a2c1c5830ba1254e0fc82be906f)) (q (ReplayFast.packedGroup 6 0x1eb435f85ff0c02185415e89551246242415987b906fa04140f18575084a012406d87b1022304d40888926857b17bc2f5865f0d3615742ad847108da13f42cc857707d2112c24241e7831a061c0ca83110bfa16520e0c1e70a0605de15988670ab502060ec82a680ff13cc2aa400781022374003853d0f41001e3eb82ef062a001c46681770a7a1b343e587f10ea60d8c0de8605054a20e42f9887f01aa036403f4177862a178c2f288390c0e25541b183450eaa065c2118756800f0bbc3eb8239119a05dc15e853d0e32035415281c1000d0af618a85e30bca20e4303895512860d1438d819708461c720bbc7d7119a08e418a82ef02b2158c2b0853d02ee181441c85f310fe242415982dd05be15742ad81050212079c0f184cb087205242eb822881031f5c040880f0e061eac3bc82bd0eba1a9c0ac84730e0501fe484810500fd11ce18a83630c0a20e44aa887f0ae62424358855d020a042421c814908e616fc32a4573862a0d8c30288390c1216c443f85f305e2065c40187dd0dba203c49880d101b601fe2b9807f028d0af615e880e8ca3014c14184c3129518c61af81db11a10af618a87030fae0af4391818b01ae25644a142bd8dde0aa407388d30d0d04462cf85b281031f5c0888081057a1e8437585630ac21e943d4819706320a0c32842bd857a1b9c31886ef80f203dc0b6463191a6095c34042bd862a1f5c2b18561057a007403c816d019a03dc3b2876b0ee61ddc0cb82830692181430488390b62051c0268134857b15842b18315087e065c31682830692181441c843f032e0c54316828306920af44aa86090c1a16c430f865f0c5a0ffc31884250ee2234c12b86708c631da446982570c9518b63bb88d304ae006a21fc77311a6095c34442bd8ede234c346825781ce0aa205dc14901760414097417790121d34406414387c22262040c7d701021c343d086eb0316158c2b087a906320a0c12b8348810304443eb831501021bbc35186e102860bcc00e85630ac21bf438082831226181441c85f310fe242415982df0aba05dc05e81e308de10fa040c1110ac2158c18a82390fae050c00e800711f21c74390819705060d2430286090c1a20e42d8861f0cbe25541ff8966800f0c5436687cb0fe21c6417989430c0a20e42f9887f1212051c15982dd0ab6041404081e30996001c2ec8228828b187c32f83fe822305143eb81110e921e84375831904f2158c2b087a50f52065c328411182b21f5c18a82bd0dca0d8c302883910fe158c08842bd8fae0c542b185610f5e1814304860b0c1a20e42f9887f0b62187c32f8631057a1d3c31687570eb6142e0cb83fe857b0c5415e892312aa2424490855b0aba0414084850a8f8b06dc15341118dfa24242ae86b102ee11bc23680bd029222f4088465186921814304860d107216c430f865f07fe1e6c4aa84250f450ffe02984c307c624dc1cb83ff090918c618a892312aa242449082b30ab61574082810903ce142c21287548a170f4c0ac827905e21ac416e81410872089c0b4814900ca16f42dc86310b321944285804d0326165c1f484728f5f0d8c3ab875b0e9b065c14183488d6309e4178834305be17d4303462d862a1d4c404827905e2065c1a187c50c0a03342f9888502cd0d8e13c862c828b0ac43a681450d621a9c352431f8aca261c22782d1063e0d8a2bec923114208320a3c32105a21ebc48441438fae051c38186eb0dce1be437786a30dea1b8418a82f30ac6158446986fd0e021a0422781910506244c05b86050c0e183415488390be6170431d865f019a0acc16f8161080612140f381e3028602740118832828f051c2be87230f56035c179818b062a0d144acc6050c1220e42d88955126e25622bec57d0e1a1d8406b818b0ac615843d287a9089e0c641418349054e18340db865f128212043cd842512f115f618a85630ac215f4384871d0e42065c14183490c0a182415488390b6203344aa893712cf1c6c21287148afb0c540c5894304af181430386090c1a20e431d85b10cbe1f6a0a3c2390f421f2c3f8880f0e320c54179818b1286181430685630ac220e42f9887f0cbe2024406845105ba0acc16f855b04ae132c0f181470af9257e00c80170d79257600c80170cd1256640b8939884a1fba498c135025e012402687ae91f3062c18a89430c1216c430288390c1a197c303863b0ac61f6e06b8135025e012402687db089e121420183cd06a61eba3edc7d30ff21eba354c053124d0be600c86a8828b1d340a2872b0e521c143a182f90f9b159439642f98dc6035c3eb83150316250c30286070c12183441c863b0b62197c4aa81350e76109421187330e7a113c242838b080505163a681450eba1b943a382f9074715943a542f985a21c1c06b87490fa20c543e68943085e109430487570eaa16c4086893a828b1d340a287930dd21dec38582f90aca1df217cc2f901ae0b6413c818b0696182430685b10cbe04d40298783085e10943c687db0f1505163a681450e061bac37083a31103159437643a38fae0c5417c82790686183432f83a3085e109437e86fb0977113c0c8887687470c5417c82790686181441c89230dfe17cc15e860d0cbe21fc37983a30dfa108c1c082b303c221fc2ad84fb09750e8e18a82f90dde113c0c8848509020f7c1f182dd0ab611b411383a2828b) (ReplayFast.packedGroup 6 0x121c21a80a711de156418984fb05820afc25981fb0732127c24d81df0a9e19dc0638536814f121c4c3846f0aca1ed434f8623082610541ba8103126a12cc160868b0aa9021e3e28565084a021c02987b0810f261c2b284250f620f8c26186c10f6a121c0f3841d03c60b0c31281e10baa0a9c10781db04f61d2a019c10f05060ffc01985d7010e1f14053450b85820b0c1338200814f0c5c1418563014e142c30284bf10fe20644778812874f121c24e4087850600cc2b18435062e175c16c80a70c1216c403ec563090e0a9c154807d039a077c3fd83a70d1101f62b28487054e0aa40e681db03be033449d810305820b0c1338043066a024c043817f00fa03fc1d3c0c30a6e153c49a8399093501f60738169074e01f22ebc5630ee61dc418b846f0c1e029a019c0330bc610942eb450b8a160b641418563014e1814304887f0b62173c10681e10586040c0038819108e24ea2f1c3170506158c0538605087e176643f80071031142e141850b0ee9175e14187eb0a1713fc18b855b10ae029a21fc60d0cbe182430f85b105b2142a053c2d90ac2158c3d783491286065c3b9871d087e03dc154403385b20a0c2b18487084a00cc05381b7093e0d7c1538773062e19422d4c36d093500ce24385630fc61b1c3b487e903ce065c18b841d08360d2416185370c0e07ec2a782a90c76126c066803306be100c325844f01ce1c52053c2d9050615842b18053098608542e985830b9e1884305867d014e0f8c3b983170f5e165e0ed82a687ff0b6414185630f1a065c18b83490c0a1824306887f0b62187c32f800707fe1e3c3c1847d0af323bc3c5447d8ac211f22b9c4b3096e09a4289447d86fe121c49284b304d2144c0ff84cf035a1272087c53d021d11ee42f841288e7111c225862e8783136c27d8520871f0c5c1bdc34306cb215c003431f890e2352087c10f0dcd0c461f283df032909c6341865f0909043e37486eb0aca158c2b086ed0dfa1c0418b82710df611bc2ae86a10d3e1a742fc86230cbe168c20a841302060b041618267066a05bc08784a5057b08040d682a6821f0a0c18b86e90dea1a8c37f81fb057a043c2d585a90c2e0dec26183e3090614940cc85030afd0af605b80bd0d020b7c17882a703b21b92138c5650ac2158c13886ed0e020a0c37e84ff097e001c34e85a30a4a0f8c21286f284e3211c2b285610dfe1094379870109861bb414185630dfa158421286f30e020f8c37b86a5090e044431f81e7083a106c161853703f6153c15482a7093600c41af86810806039c22786e083cf121c2b08935096e12cc29b81fb03fa144c1fb835b099e077c24e41e386ea106c1c7853706be07062a7849a814f121c0534111890e167c2d180a78a4e149426d84fb093612cc1af8375071d001e27f855a8003001c053880f0e0600043d5406f8c3e19f2035c44b0329000629e88b1108e1f0416883210ad2208c0e0856b103a200c3ee86dd000204444aa89090566205c08281e3084a1fbc26183e303ce21fc2ae855b08da13f4037806b09c206520f3c2d10b5a051c138411184f6200c3ee86dd0bda17bc2f585a30b6a1a6c0a3855d0ab611bc27e8817032a13841f08527098624e2000c7c10ad62074190856910460b4440187dd0dba1d740008955124624241598817104204140f184250fde014c31884c307c60e5c30d861d0b3e21fc31d81e70aba11ec201400185a20c840e085ef107217ac2da81110d36051c2ae84710b0a020c2cc85fb0bb216f41888000814f001c053823d8aca1e52114c00f12bd06fe04185990bb216f4114814905c1065623684711131051e0268195026901be1688909020a01ac0a381bf00dd01ae13d804d032a0fa409a85b30b2e01ac033862a80df0b444848109028e1674024862f07c2112c03783650af20f020c3c05309860852088c44f031a0b440e085ad0c72195c0c38451090212142f5846d0d36156c27e847107d22262053c00711020444053418788f20b440c687da8223159446140a78642029a05dc019002e003c33a40a7814e0b442b289870ac21edc35f87ad0f661d2c3df827b038202ec0c389551246242415987b9020a078c21287b100a6130c1f1811103ce160c2d18597042a08f429341e787c619742d9869d090a24dc2ad84470896036c27e862a830f17b42f785eb0b3e16d432f869b07fe15743d8846f024710943dc40bb85a2070413d87b30f5a1afc0c381950b3a02ec4aa89231212051c3dc87df024606fc21287b10986249c10a81758baa189205dc27b0f661eb42f685eb0b461a6c2ae855b08da11bc23e84fb09fe13f43dc87bd0c5e138429384c30f620dfc4b840a7864208e42b287b70aca261c2b087bf03ce11cc18f82d103821ecc3d686bf0e1e02ec4aa89230f7210943d8805307c604441428175126e03340b3816d0282019416f85f5014d05d62d685b30be6165c16f80650ce5044602982d1121204240a387df01b6044205dc5e90bde17ac15e85f50b6a1a6c2de82df0aba05d421c80ba88e70b440e087b30d7e06340c381950b32020c2ce85bd0bb218640008955124624243dc837d020a048c21287b1124e186c2f9887f05be157421c8148800317a42f585f50d360b7c16e855d0ab610e4265800083cf0b442b285610f7e07044c387b30d7e079c239831f062111ce16881c10f66))) (q (q (ReplayFast.packedGroup 6 0x129c0f4884f06f1034e02480d3026920ce11a81b4820f042c08388328cdb13040f582cd095619b44458922934716c432d49a186020c1418387610e921c3415381c9110a0aa2425c46f0ab1185e321887f0826185c2ac4837826604d408180cd05860aac0f081b7041509a625b84b303ff09a40ff462f8916212a264c2df017a0b7416f84c9029216fc31742b7906e0ada453c8a708fd267e38382570ca5266638f80f71331267638580f70cfd17e61e683cf0bf201bc1ca4875850621d24cdc2d105b21df2433c92310ce001a4ccc71f01ce19ba4cbc487109526562298718932703dc073868c9323123c0fd84b485ef0bd417b8762931f141c2ad498d8502064c1a5417382e60b7a4c5c71d01ce03dc344445185520a9c0ef81db039a194c073870686cf11441b349898c86105a4bac14905bd259e15981b90569257e318813292bb122c1ae46318c62084a315c0d10c5525664028019001e005c343494b832e0d1249cc31705060bbc1a142f98fe60be249ac4eb09e2200400c800f002e006a498c1e109512496275875a924314fc2a080ba91a709ec141874a910b039c07b86bc905f01340c981348fbf0bcc3ebc19106891cbe07380f70d011ab622384808cab00e401b81328bf30f341e985248b970eec1dc84028a3f0d6c1ae853689970f341e8848288a30124013821488730f4c1e88558813b11c43ef406b8646140c2ad400180021d0c395873900d61ca4371872f0d561cd42b285630ac21cb439e87410fae065c29e8727013a10e218ac4fb096902760cb831505e6035c22789430c0a181c30688390be621fc2e0865f05660b742ae855b02c211442428259099602740ca44398e0a07bc178872511a60a9c15481d90ca90e66086846f073107be18a83450c0a20e42f9887f12120acc16e82df026215742ad8105021209640d58439029207bc2e585bc80d701ac0f3c5610e8101ae47587270e721b8c423872f0d561cd439585650ac61cb439e8925032e0c5c442873b12421ccc1f1806b0e6e1ab40f3841b105d01ae39f84bd026213fc350869f0d3a20c42fc865f0b460d1c16e8483090a01ac28f482f8ac61cf42b2872d0e6e1ab40f38487083a14dc161854f054e0aa40fd849b03be076c1af83570e4a039c13e8705068e113c417406b850e09dc264806a924b0bc417982a705521c94382803101ce234c3304921884a1cea442c43f08de1a7c311865f082a1204081844f05861c1415382a9035a00c432ac0e70cc104c618b80068003000432a880f0e061eac09888230a7a1de42b487c105b223e444287ef0ace207418b8197068a18242d88847126d22162b3881d084a065c40b8317087e215c1a241318f261eac4078131110909c60c6844f07c609c2098c13104f622862cb875c8263145c38188a10f8215b416c831711f20d0c30485b10b9e10bc09887ee91f30bc417982a705521d7439188d183b2072446648a18e0615ac40e88d10e46063422788a10fde130c1f184850cba168c29284ff02222082450c425102e11bc45086570901235615481ad00622332468c2a70552077c0e688cd81ce1a1a450c46f0c8621fc20a88a102062542450c8ef084a205a442c80f110314f43bc486f8906146c2af47df864a15722e9c65f0ba51f6e25f84ff10dd1f464ba84b48f5f13fc003874d90c61482351c047026919ce29f84e50aa9195600086550f421be43c486730d461dba377c56910191b1e18b836285f3003c17c46b1862e250a353c3e909051a8e16b85650ac615843db8809101a0bbc1418197071e0d2c40586050c1221fc2e7843f100e1a8c0db81bd063e1d4a351c80d0f6e0a0c16b81870d1710943f246738f421be42b285630ac21edc404880d05b2065c18b828306921814304887f0b62173c21f8807084a1f94098c053098604c232ac53d006515be122824100e2089c2b785908c7f0c4c003463183c2040c163462d801e257230bc37509f612ca30ac60510fe157a2ffc1bd11e917ee18d831d0afd17b6302887f087d17a627f83770cda129a2f1c5d50b0e04c22ebc4f109ca02ea2dac771087f0c5c47740bb8eda02ea098c215042606dc0f082ab05860334081813087ff0afc1618183041b02fc08f410f832e062c38e40878f0e006400780170cfd01f616c8283032e10fc1a440338002043c2b285630ac200cc3d487bf0eee206c16c8317010e205447786a110621ebc040807c810f1efc18b8087084a1fb203ec2d900f9021e40d81970eee0b6415382a9019a00c449b85b50c1a01f64a187af0c5a1c82019c5630aca000408780330ef61e543b087a505060b6404387a312f201f43d384bf032e0b6415382a9036e03341cc810305820b0c18981e1069220d41064399927610540a2c6430b5901f62b184350aca1e542b187a5032e0a9c154807d039a076c0ef85b50d7a183407387d10695021e2b287950ac61e940cb82d90506021c3d384bf09fe0514212879a857b099c0d68200828b0f8c29286850cfa1a0c2c38144810f1e543d2819705b20a0c212879b087e0d2418982c1057e0a9c154811b03f600c435e40338aca000408780330efa261c45880870f7a13fc1cc87b908de156434f8623082a040c16082c304ce0af21ccc565014e0a9a138c2710a49078e32f8682814f07340ef86770236142a043c087130e15943dc846f0ac6) (ReplayFast.packedGroup 6 0x12be0fc84af134a00fc295821e92e707e425c897313c70e042198896905707e443681f9057e0b0c0c1801113b225dc0638299105627544d949e18a761dca487c30b05fe1f02063c2bf04d60b0c06389a5121e144a4ecc1f9128a277c0fc89d9043e242c29581f9134a107620e84b693bf07e420e84b893bb121c0eb81c713b70d6425b49d983f200fc20ec41d0585275e404853d0ee500fe01f81f912ee12e425b8531091e0b0c15f851f030609ac02c8096919f07e41618041112e10cc09d8381119e12dc0e981c506b927561cd83808c5b1c5c31640c9890e12dc2b984b303f6151426784d50a6e0e9c24d82ed019200d41ad40f386ee11bc07949d38a86151c4ac419f84c6099c0da419b833e066c04b49d1855600ac03149cf832e0d2a4e6c21f043600b421280629397141444c485790ae252a15bc10d056d2726418864c938f065c47781330b0e1a824e2c55d114a12023a6c74d0ab515c606880db0ae106960d285cc82ef12dc25981e109f605da4e1c87f000d199e27f8666937722ac23f435586aa04d2313c4870c4d26d618d831d113126c628184fd113126b643f855c934b12342894991868a24bc0994979805600c410e496b805e00d410e494187c612f447f484d831a213248ec26b066901be09a813301a2044a028c05107ce247403785248ccf001c33384ac927f121c30b491d897a0ddc1ca48ab8b02104a454c2c304ce0cd244dc4790ad922462ae885f08312216182834290fb0dcc27883c510c71554298849c90c3122c24f849d09e20dca427c3e309050ad644d82b4842b198c32d8831042a0d2a3d4c55f10c608a23d3c1e104fa1a4a28dc51b0ab51e9634d88ee8f47188c20a42158b9e16c409a82a104291e7643984828f370afc1618313020621823cbc385084a0e0a3cac487075613942c8c3a708cf119c24d40718b0a16440384749866a0b02395c35f09351c36279870c8a470d244d585228e1b07441d346bd863609dc1a445fd8b2a17f4187466b81de0aa223dc37708f5129e246853682870fa40a1449790ae069a233c03506e50fc64488348847b21cc1a4422987c6130c29241a7832e21f20bac665094d03ce253866b0c46104a072c2cd05060c64455403381e61e5c3d085390f56158c11e80e50452069c079888507e205d43cb87a10a721eac14f891d0e5615940d080331152119a11ec0f30f2e1e8429c87ab092e08f21f8c0f30f2e1e8429c87ab0452069c44280e5123a158c1f8449781ca2474395833901e61e5c3d085390f5615040ba8229034e221414f81a1006610ec29b417581e61e5c3d080e50a721eac0ba89b1123a08a40d3888507e315942a989ba82eb03cc24387a702ea125c1534175923a1cac49f87a9097e03cc3cb87a10a721eac11481a7110a1c3407286eb0ac615943d2879503220a0c16c84ff109e128c3bd8031134a02fc35e40f38ec214f43d0853b0f5624fc3d4891d0e5603cc4da84f307e215043a481bd04f614dc29e87a1123a1cac07286eb05ae24fc3d484870f4e1084214842b0f461e943cd837700a6061c0ba892681e71d8429e87a10a761eac49f87a901ca1bac48e872b045203343ce81b7085210ac2b287a50f3625043ca40e5834e08a44b587610a7a1e8407980e50d7925ae0d3822901e2038c35e493f927e1e8429c89c4927f1e5c3b0853b13891e764e082288f2f069c11480eb01fa1af22abc2d90aad1aee22783e3032225aa0d3c1a70dd610b43d0853d0ec217be0e682a6834f069c4e187aa834f271c3d485ef034e159435d87948aaf065c141805307c6130c09a85b30b62168c304865b0a4a0d242ab84828d77158c3d281970242003400a891d0e5608a40668421084a04043cd87c5127d17be48e872b05b208f20d3c7a3138e1ea40d3891d0e5608a406686bb0f2e1e742f7877b0ac615943d289790f2a065c14181451322156435088310b0e0d2409a882f06360124083499189f613fc4c887a6828b10540a2812e8bdf1e8c08689ad0bde0ad418c823c935b188c2b189ac938f270c4e2c5610f55270e11485390a761e843b0840b0916073424f491d845221ac3b0853b0a7a1eac3d085650ac615843ca87a50f52270c4e084f30e9209f44e2849f08561084243879b0f461e9c1f18377097a24724e2c40b0451270e06681b7006207440e3874911ce1af413e80e50dd60b540cb88f49383102c25149bf82221a72336c3770cd926f616c8197109d20ee491883b0691213e25f828309fe213a4ddc1a1000126e6311866a845308a43d0853d05521d824dbc2cd0632219a4d8c5390ac61eaa4b5c48503c6149a48bc59f0cb90dae16c8283030d08a615487610a761eac48b835f06d61e6c11483f1085210844d887a712d615843d4496b8f461e941f1897912d526c63b0853b0f5615044c242298552245c3cf836f04521d8429d87ab081219ca48bc2a90ec214ec3d58917136a126c48b879f0a6a12244d8840c936b1e7c27284f104510ade1bb82b69367121c25b49b188ba08a24d7c053072d26b63d189790b4d268617a89a09357168c30548f991f20bbc3bc47c981b223d41a5801f0f912436130890c9353053c174490d836608da14cc2991219269e42b8130839f073c153484f83d60c6442749a585820b0c18981e1109f0d2425485a10c150de627f84a6834b20fc0d241e98952)) (q (ReplayFast.packedGroup 6 0xcc1918325062e0bdc3d686bf0e96153444c868f0a0a089c266496b92d6086c47dc52d094500fe0fc803f0439233e36786a50ace017450c843511f61584467868701d622ca467c567116603ac07d88cf0ce21a2432586690cde22ae237884d06ee22aa377c64308251b3e35285670ad2145c02e84211466287437788090d9e27b40cb8a19145e1a341fb811b05860b040fc83130706107c2348181138a26540654a338d4a159c2b085690a2e017429c8a210d221f0436f8a19032e28bc34383f702360b0c16081f906260e0c20f84690302032c0738a050e4528be0e982a6866b05fc19a4a19838a07cc490c0af1241107e1fb811b083d280e0e982ab00560882352c5610e061a9451a4a0187ca066424248cd829e05aa2c0c58108311a9646685610e061a940ea82ab0a721be421080eb01fa255c34048fb83a621ea466c56900ba1a9419f88cd0dfe00be0ea83a7090e14b429484ed093e0884259802f070210841b948cd8dd215a437683190ac21c0c2b386fd00ba1bcc46684210df611ee237847b11dd0a46110821d052214b447d820293cb00ac15549d98f6a1bdc167878693a311bc209492193a208721cfc39f0d4923ce4f286f6867f276419f86ec91c31c0c1658792916f080c0068063118122be3c182cb0ed122763ba82cb0f1d210651686028f371e3416787ba87370f8c1cd4315922a0dc418a848908be1164007430b86161d8c384830707350c2e16a870f06160e6a348ca010ef10e7e0088009002627d2020c04100860b0a093c89d024e100a1cdc18d08a61214348854c870b1e4c16787c0853b086c057829c865b1ec416a8768805b086c016821e862b245407c8535081908663b982d50f750176479886b00ba0864215853d13ed0866479886b00ba276410c842b0edd086629c88ae80bb23cc4358a41116e23cc51e886b148223843b181970d6a0cb421589ed07362794207846f0a721de42b08777062a28fc1c284ff10961a7c311865f082a12042418103088a0f7402e82190f35017602e839f06d20b0c49081f703e6085c33a867310c6005c51b884080bb01741b6839e91c321ac4798a41085614f44f6431583f2121c18a879a873723840198539143210944ff846f0ec61de40cb85610a860e6c3bb8a3f09fe212c3cd869f03ee07cc517865f0cea1204222844f14661c22470c539084a27fc50187630ef210fc350883114860bc43a281d104420e744704a038856280a521c317032e0d1a520c565085623cc4358a430a722902521c8dd0edd29062b28a190ef1047e062811e93db27b43b74a3d90d610bc51e4a3f8eea0b543de418383f212d415f82c30306247251ec773085628ee29e880891cb02640cc834706260afc4c088e483db06ac0f64a39863614242ad4a3789e6124c14e80b3073d28d629d86e691e721ac4794a33829e155433982eb146313cc11b4a2f80ba075c1104a0d8e3220240c68a0c945b03dc5134a2b8a721e4a514c54305d1289e0e982ae944b1c2c12b82a7055207144ce4a238a7220321a7c44f09020d3c4e24a21903a287e2b0881a869f0c4c32b82c10c860cba196c32d03aa0d3a3d2c85d0f4928764078a1b8ac22032412c7b904fa1d523d1c7b704fa1d4a1a7c825065a1e8c29d8a188337066c1a74a1985aa10ac29e8a0e873707e410f839b0972031c01f4a17942e15a42b28822942f1efc2b087c0942b1ee42b488148f4710ac3b787a314271ddc2b088de916f10944ff47a38f4622c413e88b68f4710ac4fc412588de23bc4e2869f024a1e8a508c4451389283e3db8565101d282633b85690035261e4c3881c93f7135c131c263046d27de3c482cb0edd27b616a87b6919714f43af482591960cb429e81d50dcd0cfe41286e8865b0cb421586f9067e1594474433f865a09bc110839d067e1c04376827d0dca27dc470c4f30945233629c86f8867f0cb42b087030a72232a196c26f044210bc21289fb0856017410d806114120cfc196842b0a721bba196c32d0f811bbe37787b6867f0cf419f82d5059e238446689ec941b2024407871908de114c4e248cd919a1e24404880f03e60aac23789c50d1a26560738994919b2334505c539103923362378539138a1e4c22781f3055623343914a098aca15843df8815101a206c19e833f05aa0b3c23787770f2207cc155801b01ce281439049fb854e27ea503c46f140b113c4e249fb93f609bc030821b044210bc215805d008607844ec89e503e607dc0fc809713ea04641608313084a27fc50187730ec61dd423788ef067e13fc34f869d0cbe1684241851d0951280e16a88c294030b543e049ff8f720b543b849fb84de088402e821b00c20cb415389fa865b15941538043100a1de4165879303e607dc196868693cf27e416589e693fb1e2c165877093f710ac29d89f98a721dba4f1c5390fe50cb619689e293ef10bc2b649e58eda0b543da49d993b227943be49d985aa27624fac67505aa19da4f1c9e3012d27ce29c87b693e320744f7c539101127b640b89eb8a72201a4f4c79313cf14e43c449e58ec60b2c37649e382320b024ecc8250ebd01860308220934b16644bac5bd12e924de0cb82d9126d047e0be811e80970364025813492e725cc39682d50dc525ce16982d70dd902be10d80af043920ae0fc89d910560afc4b981f904d612bc25b804513c5) (q (ReplayFast.packedGroup 6 0xc84159428f82a2151c47841b583ea06d410d84b5051e1354289479782b2095c15485ef13391d9e0ed88528e5f05440b4425380f2094a2edc54505d5134626885da8e5716642d581128c1f183c4a546f188a606442a4c46f13890ec628f83b307621522271c4ed09c6256236bc257117e28b434345e78266179c15c46cf82a21bc22f4c53509350a1625e85e883df0b3c0f74051850a0142053c1d5014d194616c86508d870b4c49c41558022055235fc49110651aee168896680a3130c028431187a20c42165c3d31361050e1e68142856b0b2c15a43f185920fc2083c039020d1a9616a87c88d2f0b3441d419587a20652342c00d10c10e661678398831f063c3b3467d80822312092c0130249191616c898c8c430b64417459f80161a5a15bc2d1056d05562a38154807f048401f459185ea23e22a9c0fb1325153e077872e8a5713cc4924527808a2752266c54513a50e0e022838284b706cc100420b826624f4105405b80b62464110825b0405124e0788a2688ef08bc175444d91060aca21ec92f025d0ade0f582b6873f0ddc09789890b590e5e3b481290ee10c9e304834884c70b6443a415582aa005400583b50dae098c1754061852e018210bc327057d054e43f8558824f217c42540a9824202a4093815312e615944804153824e0b540a98421118606c62b288dc82a7085c1c381530a2e04840d882f7072d06c609382d5042e06c43dc8129147d06c62b281b10aca04a429d8816872f07e41c0c4b9018e0cee02088968663121c25985730756133c2c842f7808a0e0210ec539104106c629d8820815f02bc031821c824f02a410b838702a6145c09087270362049c25e84210eea07e424389df1252031c4ee87d483ef07dc19882be83631ad41c385170ee20e04094877503f212e40638896824f02a439386b5042e0e1c0a981270ee20e0409486270ee9049e054872708421dbc10b83e30a7222c43bc8339032e06c409385530a9e175c27983f50e8a09f435d852705ee1a1434188310cbe120c234844302a200cc1788a42824f065c19c821707c60e1c0a98517067628fc47f81270cf2121443f8445026200cc19ec5430aa906c60a980a90e4e10843b7853911620ce410b83870a2e136c0d88a3f067707e44ef8487125624a406389da8363136c0a980a90e4e10843b785391162065c3bc876d0d6a1acc3b2876b042e0f8c27f812709061214222844b03621d1413e84dd0a4a19e4342887f1062001c51c833b11ca06520d8c1d110c5049e27f86570cba21fc2d18007067a1492054c21700a60b6416b84c30ec615943bc80a904f61d1421e86b507c60e1c28b840f02520e043ba839f090e1a7c2b9862109ce1cac1cb40a985ae1ad410b84c307c60e1c23b80a90ee20e04094839f137e1dd2054c2d702a60b643b185650ef2137c3a284db0d6a085c261805307c610843b7844d024e0d7c24d80a9090e1e5a093c44d07c60e5c30e861f0c76196c09340a98d6a128c24d81b103ba121c1ae87750152107a23bc2d705b21d8c2b28779042e130c02983e30a4e19e433e887f0c3e249c1ba839f087b1dc421089f8873f04a44258775067f13ec4b8432588de213a185c83f12620afa10bc21706160c9439382d908561dbc196c53911610c9616b812112e6159421589030e850c2e39982d70ed1085e090805d065a1da429d81658aca1fba0a9c12102ca0174457838702ca048419f856502a6085c35a830b0a7227dc21083810a2e1ad42438915096e15cc25981f50766134c191c3f30a6d0c2e090833f0aca054c44e812913fa10844f3421782420cfc2b2853b02a505960b2875f05a21c9a0b2c2cb05ae1ca20a9c8e10ef104a625e84ff01e502a627f8469114d00ae2b4802b007f21ac19f402f83aa00bc14889e500c6022405782030916227c24e84ed06e500ae35285670ac215a436788cf073e08644ff86910a7227b4092803f081602a44fa8031005623ec11040a98a7227b423780e9017e0b0418988ef0d3e197c42682f6807f1b3c2b488cf073e049435285610d2201741968567043227fc29c89ed08de00fc4158a3f06ee02a410b815313ea0fcc20983770a7227b423786490c8621742cf86570d36212c27d8129081a111424081970a761d8a094c35f093214bc1ee848302520e420a9c1d7007d02a602e85690d4a233c19686cf13fe159c10c882b147e0ddc23782c3057e040c18987a5083100fe3678569119e0e7c092805d07021a94054803f147d049600a8956815307e425c852b043500fe46786a50ad2017419686cf13fe0ddc35288cf0ad21584348805d0ace086436789ff0a7227b401f89f507e60e7c479830b081a0dbc0a98537093a14b427181250442005c2298063015202b4220816505ef1c3c16a870882a70fcc2988489002e0bdc3cc82c102a61b0c45442f7823e046423b8442824b14e44f6836f07e611bc26d84e30926049400b85370626151c17b82c0861715843488567043214e44f6846f088a102424f84a312fa14c424484db0a5a13b4092821b002e0c4c486843d05820bb417bc1030066106417b86451086153201fc6a5119e15a42b0869100ba0cb42b382190d9e27fc29c89ed073e0e04479800b007e28fc4b5831506e22454251897d0a6214d424484db09da1034007890d0616111421b843d05d60f341ef83e5024a) (ReplayFast.packedGroup 6 0x65c3ce8344839714d420384a08017002c0e5429180160c52146c00b0531003e005800e802f002c00b428b80160a2a00cc00b003109b6005828c84cb002c33e424b8016241a11ac00b10c9025e0058096842b08541be422d91b61f04184874a842f243c39183010e1d080e005897f0e26003c28f41f187ea150422141ed842e00ca0e3c1f9128a277c0fb84af083902ce24386730ae502c605880b3043d051602184b682270fd436740bd817a052445e81128287150c03f413d903a108c40b410188c2158439040dd8d16201a04ac07f0ea5024e24083bb0905022e230845708ba18b2043c31705de0d12005c1f1001604f2031c46f0be1002e043800b02521f8c031842b0fe5018e11a87b50016021c09487e308661bdc0cb820300ba13fc23780630f8e1b241e5808b012611d404a86a10d3e1a7426d88310c46197c2d083490d7a10542418481014a147408584470afe050c2e4859b03da12a2049c00b046a1ed404381290fc610cc37b808b0f0e080c0cb805d08de103c04983130582040c1068145038e03743b64095801608d43da808702521f8c21986f701161e1c0cb846f0202201404a809308ea1a7c311865f082a120408184450aaa150c3a4408b88de0c642d3885f08e9021e3fb8427020220143fb85630ff61bdc1eb83d908421fcc00582350f6a080c21287e3027a129427f84bd0116107c04380a9039e1d4413e82710e2e22fc4204087820220142b187fb084a1f8c37b808700160f8c0cb8203012a0ebc3a8827d03360c4c116831712661e7c11b82e6810f10843f98203039e021a045c00b020220142b187fb040610943f183e30dee08d43da8197012a022c3c389d90632066c13788b71399066e0cd8348846b04042b288048463008442a422d820220142a183170f3d086e17e8826803f007c42a42158af61862101c0630e6d071e03188b30e6d0406080806310d61cda03bc4db0485018e03b876d038e018c3fb41b5832e0a0c16b84c300a60854427406380c61ff40da81f18ff6158c21481f0836b01dc3b6800b025206d2043c53d0ed901de09e82050b2e01dc4028751045a1e1c101800a80ef081404a8063010e0a9c2f782a903be01da043c00b00c61ff42b187fb0b2e086c3da878701ca021c4de86f68437086c3c38205045b025415382a90062018c2f78077840201da10dc13d0aca201400582030b2e1d42101c4ff097e09ec26f85210cca20a20f9c95b034d07c63f98539100906d63f1842b0369071e21081b58a7a1fca0cfc2fd09c201820cdc9ab0a4904f603187fc801720042b088050202022c005880107aa0f6c29780950ad204f414d8561100a076c0cd413d9002002c2b08805027a1db40ea819b855627044f1413d9002158429d880481130c6430740878f6a0eb41d783a50ea20bf4181876d0cd618b2017c2ff0fad002e0058801075a0ebc49a84ef09c6018c3fe87510ad21ed413c83050ace1fec01782d90dee10b44f1402f8a721fcc210842d08561fdc37b87e306ee11bc4e789c90825002e39b808710020eb41d7800b126a2012005c0630d96025429d876d03aa002c101889f05560754148840b073a04f4017406387ae0f6c4b8400b83aa07cc29682211406180c005808b0a721fcc215842d00c5021e4008087100a02240ea81018a761db2044c52d0435021e1d683af126901de16180bf0c05018613c81bd0481017e044805f00c201dc2b287b480ef15942a188bf0ec6145c03b808702d20402043c543092214dc1f788c280ef15942a185630a2e00543dc882f02d204041da84910a6e10ac1fd406180be0184245891080c3066c2a188bf0eda0eb404a8093075e0e9419c851700c2021c19b8319059218a43a8827d05fa01da030c517012a13cc0f980608337145c19c819b09ca04020cdc54302d3118c27885548203072c2a1801902a20bac0d9823100c1017e24588050396145c0e3849d093e0f1c27c823509a2176c35f819f029a07cc02f833680ef08b4030c1c70539017e40281cb049602244108517002622fc2b5881d052e0994137819b06520d3402f81b50d3a168c47f83e3038e01843f7405f801a005426682e300ee05a40b1845f0786017c080419b8026066c0f8823105ce09b42a28510852f201428b8013097a1fbc0e3849f00c20da424e832909a213e2132c24b0a2e071c24f849d078e13e426883130f5d092e26d8910836b2014009826f0c7e0cac0cd40898a2e022424781f5096e12d44bb8015036a150c29b87a508360cec132824a851f108421582f6836b07d424784b7036a097e217842305ed06d628b856d0113123c0fa84b7096a1e940da841b0a6e151412f8251011227320dac48f03ea12dc25a89770026149c0da88c1121606bc14b86c48497123c29985550876118c00c82350bb6136428782e7029a0cda116c1e11079072e147822d0496072a12fc5450a25094612f851284970a3c03d824b0e61072e0e584e704a120ee3bb82830e4d20ce39e8283103513d637387770ed2061c39344e789ce13d2125c22d00260a3c03d807500320ca424885db0a8a05fc4838337033e09ac12584d8905f1eec3df87b102521ef23e4c73d0e661cec394873f0dc611bc1bb810d112113d627a80188f331cf4399873b0f321cfa2bcc5790f191eb606a818b11e91e96213843305ed1e66094874089ab))))) (q (q (q (ReplayFast.packedGroup 6 0x12bc45f88bb092603bc33483c908de109c33840ef81de22ca257c42708661e9429e856101da0fba03cc4f303a201e4254c87d0945129e24484e50939058e238816289430d242428255010506660cc8349014a1212248c27d128e21cc1a3448d8e8a11ec384448b87a60f442af447f801a015c245847f0ebd122e02b88ec83eb07d425b447f917e0aa424980e30cfd11ee0c88303068910ee1f9843a88ef0a0c20a4465880e1b1c3d54443890e07fc2b984e5074d0ace15981e10fa10d961b287de88770fec157441b8596156a114c0e301e2006a0f1c2830452078c4a341e989fe0a0c23784710692066c30283e307d220fc0f443c5835e19fa1b9c28309fe18541a4407f890e13cc03f847d093a126c1e2837284d31dd413487688787158440f4269898604420eec14f08ee005a03cc54300fe116c231807903ba24b40074083814a020c28d85e1051108f60518484801b10b40064139850608f4427400d8272015c006878d0e7a1eec404871d08661e9451d87730a72207421d8a1f01ca0c0c2cb875682db121c46b400d80ae05b43be872d084e10cc3d287b90f6200343de81eb06ee13044e889b9095505b609c805702da1ca439c87050632113c0c884270a921cea0b6c13900ae109c13483c313d20c6420d816d100d106e0c8844f0a72152440b43c3878614e439142698f4a10cc2138269059a1e24385878b0f0611bc44486570c8627441bb800d0f1d09a63d28433084e09a4221831908361e2a221c44308f6201c438846488f7064422789c508de03b440988670ac22052232c191069211761418a1a888706443c48a070f1509a63d28433084e1c2c38d8715063219b4006871e827310b409c82688877003440c4269947619ac3b941398f4a10cc213805702721cb43948739063214e43a180ed04d104e602b8139118619ac3b14139827219ac47144138a7a237a09cc4130f4a10cc213866b063204e440387e50cda0f6e076880a8273152c18c83db0a7a1da433681390ee9106e3c180ed0f1e04a420ac5610f21104e33588cb0f110dce0ee8372880f09e4442416782a2059a0ffc4b7096606b40ff42698e661cec23d873e801b121c13484b7001a06b43ea43fb83be0734330437d86320c5c3bd425b87ee0df2115c22b04b50fbe1f7877487eb09b43ac43d986ee104a1eac9f3142d0ede17982f108a10de619782c086871c7c39081290e290af6141838e84db1d543a781290eb5075e16982fd037a22e41a1413f88de204a09dc4fb0abd04de2da8760822f11b4356411585fa09b202bc2bd00ae04dc40c8115119204fc0ea83d905550456213881108661fa41bb86d50206045408b813b082e19242d081d7051a206c25e837883af230411081d70d1104de2168433057a015c1db83f5026e1ef43d887b702520f5209bc46f116610b407180ef01e204dc16088c906261a341e4866887eb109c45980e301e204dc464867087df0e5c3bb43db8a7a1dc21ecc0e301e21a2207ac0f511650f5e2ad8a390a0a06521eac539142d0f2e32389d08793064450242bd827e015c15482a7026e0b0c15e82c0827f0edc09f8772876f015c1db8775084e10cc216839714261dba1dbc3b7085a23721e1c42d0e310ede02b84270a7a0edc219854b085a202c3f2812914390ede216880686e30b9c15f826184c2096a0d9c1b306e1018617e806083670b1c0d982e682cf116c0b3434385fa09e41a14371858e0b9c1308200869f09e43ab42e39146205a136c2790695076640b8671060a07643aa426b90fe23bc3e74265902e10fc3d5425191b61de418287448313239c3b082f10e89058e0c4848080af015c0b187a503f6010424384b30a520e9c46c81df11760d5a0b6c6f1101d015e0b6805683fb12dc25c848d04a105b60fc87a504d5015e213842d00ae05b43b987630ee21dbc384846f03220d3a0cec5390f8105b621688dd0ac2058e21687a508660cc202bc42d00ae275a0a6c53b103904fe2168a3a80af10b43d2843300ae1dbc29c81398ef203b62b0833080af10b4461842d00ae23aa070c5390e85015e2168057006603842b088dc81c30f2c21f86a110621b0c29e880c80af10b4020837106020bf402b881701c21d5202bc2fd06020104216846f033a04e4020842d08661fbc3ae800b01da0f24343807902da058c222814d02a211941e181fd00ae04fc05a810304da1054411864307c6195c23f41fd829a0104125809705c607f415f4139827209921b8c041085a0f2c1db88dd033b038429e875281c3150c005824b033a03841b8419d80ea0674005854312da058c22d8463029e0fec28f83ad001d03b607080ed0d0d0ede169823904f223741db831310e20d0a1e5c53d100d0ede2a189a905d20afc1738151076e24321e4c115029e032c13283c8878f0c5c1ddc5ed0fbd0ede1fd83ac875f09e42ff4265833a09920b9c17309910eb629f84a683f7123c0fd42d7802a0b5a1d2c0eb01fa147a1cec7b905b21cea1bec14f0195080e1db820286e303b428f41fb83f612da1a6c1f9058509ae25b84b905860afc08a826b095d05e63db82ef0f4102ae0b3816b02f202ac0d1432b87ee14da194c00f002e00643384315802e003c00c868886130dc41b783b7002e00641ab42d783f60cea162c10302650a7622d82f88537040c0f0831305890a6613e89ce852f) (ReplayFast.packedGroup 6 0xf6c19586748047008c03f41a386920a1c1b6419f804201fa089c45b022505e63b48425026d03d604a82d9040a00bc3b9819700ae05e4384844f0ac203d40b5831306320c5c3af80330a860ba43b98197040a0b6422780f5084a1dc408f846f097606cc49f865682d700bc3b9819702d505e604a802f0ee615840bc8445033e0c4c18b80330a860cf417481510bad067e2228777040a20ec16c81970ed61acc0d3807d0c0a1da4321807903071dd4059c0b306ea0dfc4e8877082f300bc2b0809505b208143b9819700ae03d40b58313062e00cc2a189a905d20b9c0a880ee82d71dcc4e2846f023b10943b840ef8d6a175c2aa80ef08c606bc05d867509ae16a207ac77710761da427a85d3128d025602b809501bb158438040ad838a074c340409580ae00bc37386fd01ba02b422786e1012a17bc2a740dd86260c6437482c1057e0aa415380bf035a00c434040b586c2106a056c09500ae00bc37382a700ae1bf40ed81cd0dca153c370819106060f24248846f0de6109437d4095805e015c15486e6805f00bc4614029809200a2043c487030501fe2018485026a028c2e5838b07d601542c7863680eb13cc43140738ab6093c2ae402f805e2372030c4ef093a14c4125829510a101660248134805f14f450d853d1012015c37c8197053e27b4030871901aa0bfc0178033062e1f7c1b283bb0c0a181c306880b100e17cc43f85e50cbe121c16f855b0aba0a940a084fb08d206dc4c183a70fca1f543ca84f1128e003c22281f0805f1c640d0851710121be40cb8543005e0c4c18c878905d2050403a82390c5223dc03f87390582047c08d811d084a1a3445a81570516016403980b507520fb203fc2ff01aa098c30385c102be111404a40758a860ba40a082e705fe03540cb829f13da1d4c14c83af0c0e1ce42e0815f03ee24cc2228673046d00be38c82ff01aa065c14f89ed005e1814303887f0bca0a9403a807f0e72001c386880a80ff1fc4366807f101601e607a837280eb0a7c4f68719005e181443f82ff01aa065c3a987a3075e1ce42548719005e181443f81c680c3018403a8313062e080c019407580c2056429e880900ae1be40cb829f13da01d40198179010e181443f88ef0262156c403880b09f601e439c81ef13be1e2203cc809032e0a7c4f680870c0a21fc098880b00f201fe0db831e80f320240cb829f13da021c302887f0c12173c06e407582b214f440480570df2065c3f887cb0d9a0a7c4f6854b015a252c306865f00ea201c23786a701b101d603a853d00f2018203ac0570a7a1be414f89ed101202b44a586090b9e181443f80610a86092439c807f11ee241445a807503d20372056c53d1012015c37c829f13da02b43c4816b10d2201a0b5c0570a7a20240308543015a01e403f414d82a2059c0b58075034501e6345838700f101fe3c486f9032e1ce4141869707e2202c086807f100d02b60308543049214f447b8905116a01d40cf8739052605342aa84e905f2054422a82eb015a091c110419f80c214f402b819f0df107a62a18239036e24b414e8094833f0a0c40481a70a86241447b88b5013205640cb87f10f961b342a580d908de201c15185570d1503d625f81e881b3183432f860510fe024c07a848080c314f440480570df2065c14f89ed0a961d4c3d182fd0532183432f824d06260c6418b831d06361e240198543120a0ba4173815100c21ce402f81f7058208dc08f84d1084a0cf43f28445128d0186111829f13da0bf440482990c0e17740ac81970fe21b340de83af00c2067c11f80d909b601c419e809908c622d411982f8849b015c29e86f9053e27b43a982fd10120a6430485cf0c0a21fc3d18159032e123c019838f11de156c40384fb049a1e2423e820503dd0936404829f13da0bf414c860510fe23bc403880b0c12173c4ef824d0e71123e02b853d0df20a7c4f6875305fa202414c860510fe1e8c0cb848f09531e2422681e1115a001c250c4fb10da202a23ec7890df21ce40de836b0d2e1f9423e880a891f015c29e86f9053e27b43a982fd10120a64302887f091e1ce40e3c8ef000e201c0e3880a891f0a7c4f6875305fa202414c86090b9e181443f824d837a03761b5880911de0372117c4e9045e093222ac45b0e5d080e2a18249001625fc174815104050a262ef828887c3112c1f0848486db0d2420d847110dd093e23882ca8493118c27b855482f705440b3816b00ea09240d1817b05c907d6250855a81eb03d422a864f0aee15742ad84710a0e16620a6c46308b60be435c84e9049d03d6236855c81df128c24e836d12b903b607881df055d016e24781f480af0034077805b00ae03d43b9405781de015c0a6405b81de27c402bc42d01de015c00684330f4a12a43b981d501da1a1402d868901c60aaa254c0ef147511fe27981d109510f6e24484e512dd03be21680ee86870d0c38d419d8f1e1e443c581290f0503be0ce87b700ae1e2418c83db101e0034257876f084e201c37880ef0e3106761ed819d08660f6c257853908fe0c6421382f7001a1de440b87ef11de1a7c0ea86230ada27441bb8821090e0e9c29484b2899305242df8472895f0f6c46e447f80ae28aa1edc47f08661f9421388070f4a286c09483da88ff11fc21384330f4a1ee40768561105d124e3b884250ed111fe23f8319001a)) (q (ReplayFast.packedGroup 6 0x30408940718a860b9c51482a90182044c4ce81af054d000e0cb800301ae113c024c47b0077028c0c44003832e00ec01982f1068a1814304860d0be621fc2d8865f013a23bc08b800305620aa4066812f017a0b7a001c19705e20d14306865f022e18242d886550c0a21fc2ad88ef013a122c2f988390006105448484d505ba0b7c12c8227009204140a481350b7a16fc2cc80a3009e06042394049832e0bc41a286050be6000c20a82dd107213540d5887f0ab6096416f860d0cbe045c30485b10caa23bc04e848b01b603440a484010b7616f424285750b320f940c04003832e0bc41a2860d0cbe045c30485b10caa181443f855b013a122c2f9806b07c2012400180b503de289439440038596166400189748093065c17883450c1a197c1f0827d0c1216c432a86070bba036c2008055090a01c428c824480770aa4066810b007601dc0f380b5009101de1538031014101260cb827906921814304883910fe16c424581350092020201dc2a9019a042c1cc82b10a86065c13e83490c0e18242ee85b1026a011c01d8055016a013c04d844500ee155426d824304460bac0bf833704ce097410f873b084a1cca01dc197019a18242d8812f0212183432f83e1022e181443f803b083617bc052410b855203340858415054e00c405081e7016a0552050c8bf0ac2028400d4155819a150c11c819703ce09e41a48609031216c4222812f0aaa040c0aa410b855203342a18239032e09f41a486070c1217742d88135025e040c085805507d202d404d84450aaa136c291824309fe088c17580c1033222fc4cc834d133906660aa87288217065c06686090b6204bc081860d0cbe0f8408b86550c0a21fc0c4810b117e289400382c303f22662085c543088a155408181550efe1ca420d807d02161e0c212878a82ab150c15382c3008200c40d6851f09ca13c40aa80168313183432f819703d206220c1c48b0d7506063e784250f85020635d85610fb100a602f805700520c4c18c83170066150c51482e70302056415480c1022603fc04087468303150c1738a290552030408987470c522672089c2a7008200c40d7851e816b065c0a38281013f16c4193402980ae025402f802f013e00a2052c71101ce03dc1a8409f889e1142041c0830e0a1c9400580e701ee1982014c1970052211c051809f016a0662051c6090c1a16c432f823d0269015614383e9129e0d22010c35300420a0c165836100a9020e45f82a7039e00c44cf4029805200cc0cb8083076e252a050c0e70e41020e4e284710c1a197c4238188800b156c4e2847108da0f4428183e109fa01cc00281be8053065c051884703d2020c01480a501420d5205ac9a30269020e35781cf0ac21aac14186d88053028c4238543016a0aa401488bf039e0a9c01886530182030c51482eb13f621e2014c197030600a432b86630cb220e443f85870c76122c09a840306a60602014c1970996121401485610e8209dc4a380830d421a642c3863b026a08c420140298306065c13a8283038e044c1d085cb07720ef431c8641005207c641c86ba8227167431b811307d604d42d9852b0b060e9c48f83c2830300844e2855b08da09540c0857f06c2163435d8054838f0a0c2b081db0eb502d6051854305520a9c0208031016a22fc0e7851f017e030406182c305d621e426b890c816b0aa41538031108e065c0f886570cc6196443f88310b0e18ec245894b026a100c1a98021138a23bc2ad846908da071c12a8855016a0a220f8c2a9054e00c4423819709961204234846f0312252c0e381d383b61c920e3c2db0a9609d414185990c020c3c0ac80ff002a02fc06182c30a1621e42b084b1083e20520c4c485022e1814303860910fe18ec2d88086807700e401b803b0bcd060e23b87288147065c1a486050c0e1824306887f0c7616c432f8163090a060c05188470269060e2428117108e021a0c0c48b08360602043c655091604d420185cb06a6021a0c0c4150d76079a03bc54305ce1554111807682af0c0c1a5884502bd044e2ce86370512014c1f54087871601cc0434067848a0904033809b044e0894315813481eb058c0fa408787d618d43198611131e1612011c44f01ae065c28b802b068a181c304860d0b8218ec2d8865f02c2008c201405f805e03d439380570ac21ddc043831306320c5c3af80330a860b9c16081f712660ba40be80c50302047c02f815712360ed4518833c810f00bc3b9809501ea1c9c2b087770152021c38480d7089e044c3318659106218ec246840306be05e6279897a8227113c0cb84bb128e124a043c02f0ee6025407a87270ac21ddc05481970eca1acc0bc844b088e021c32b866310fe20c41a4828700e5021e0178773012a03d4393856102f2111404387690e4e1dcc3bb80a9032e01d403f874504fa0d24302864310fe157c27f8182810f00bc3b9809501ea1c9c2b08179088a1ddc0cb884f00ff1dcc237877108d205643bb80a90e4e065c02f803300ea1d140c4827d03de0e3c3af80870ee901d60e8807480bf152c02f811300fd05e60ac87770152065c3b586b30a96071c32b866310fe20c41a4826f04fa0a1c3a281d3070e05e416d81b303d311c44e241d388fe13cc0e88252838f065c0e2c481128e11bc24941b3832e252c1a486bd04fa17f203fc5430bae155423180bb0912) (q (ReplayFast.packedGroup 6 0x1602f833907fa00bc3a2802300ae1b9c01c85390ef200ec03285610eee019c3b587650d6603340348033080203440cb805500da181430685f310fe197c002406d832e2714236847100aa034435e85950b7215c40a481a905c217dc2fa865f0d3203d2034c05f06720ff4017802300ae1b9c01c85390ef200ec03285610eee019c3848543049201a4222833d09d205ec05d40698a720ce41fe802f00be1de401180570dce00e401d80650ac21ddc03387090a8609240cb81b700aa01a4306865f038901a616d870900721b9c0cb876b0d661de419c8349036609bc0b7822f0176116c0a64067832e1dac3b286b301ae113c00fc1e9003d019602f833907fa00bc29c877900ae1b9c01c8023007608140cb876b0d6615843bb883b00fa01e40d387690eea18140b58643088a02ca01dc0390dce00ec18c875f0e4e15843bb83170ec20c4c15f81f90eea13fc160893303ee150c18e831b0dce065c3b587650d6a1acc17482e702fa047c04b840f0132124c2fd859d07c612f42e38065047209f411b8525098a1a0c239865f128d019639389330582150c17480c50cea00740e1403b862e1d842a18313032e0ba4173814100ca09e42b0877700ce1c244d481510bae03bc19e84450075019e0cb80d7089e055a032c313062e1d842a182e9028208140cb876b0d661d1410185610e121ddc41d80d7089e155c03286630cb2161c2e285d50c76051c09a815d080617ec10483bf0c260d9a032c0d70aae1da425d811c8043065c4a5823b0691007e0cb805503121af42c2858b06922714236801f0cae198c32c887f0b0e18ec2ad81350042100a00fc19700aa062435e894707c2068c3508587003e04d2024c0490e45017e3e2802280b3197c265403b8ed2251c1f181e30cba13fc134403980be1b9a011c33907fa000429c80390e86015c01788df01061c0c0cb88030fba008c019803b062e1c8c034875d05e2252c30286090c1a20e42f9887f0b62197c132843f013a045c21287ef00b2112c032890905ba0b7c0828227099101962ad84fb0aba065c40187dd0dba1e4c4ef88210a0a0f5c2bb804f0b5601ba02cc3171296181443f855b09f6065c306865f022e157404e85f3107200ec40187dd0dba121450083df03120f5c068882113be1e4c26a82591349008e19c83fd000214e401c874300ae00bc46f80830e06073c3ae86d70e46008c227853906720ff400080390e8600bc46f81cf0eba015c0418703032e1b7c18983190f2607dc16082bf1266040c04a81a10e46035c181893b0b5a16bc2d886430b82182432d82e302c20d2c24289810236019413783dd012e1b4c34340398672015c1fe8001005e237c29c80830e060164019803b0e4600e4223844b00ce01a43ae40678066021c0cb88030fba1b741b1827900ce1814304879310fe16c42e78265106e109402987ee80d30a9c46882a880b30ce41fe8001005e237c29c80570e06020c043819710061f7401c844f0e46025412b82a7055200c40668687016a002c3ae8279034e01a4040810305861e4a01cc33907fa00bc00088df0a72015c3818083010e065c40187dd00da195c331805910fe20c42c38349050209e413a82a705521d7401881c9019a1a1c0f4893b016e23bc01c406d86720ff4017800111be14e402b87030106021c0cb811702c612142cb875d04f2069c423806c810f0c4c18c879305820afc08180950e46035c227893b1346021a04ac8d5054d021e18983190f260afc0f082c10206065c240846f102e10943f78053041609e445040838e060ce416c8743005615b2014c0410556077c0e683b1023625141fb8029058100e601c872a80ef0c1418382a90106268202cc1970cae198c41c887f1062161c0d3805900ed0206302860903e216c402c406784f2119417886050c0e182441c85f30bba16c4484817300b2019c2b740778502060a02cc0db00b101b630485b10c0e18ec302887f032e02d40434003860e1b8418289a10552000c372405f81520b643bb802b0e4d012607b86868007002c2a7400180ae025402f800300da05640c581a1009200043cd82d90e7a15840e7882b10361d5c40c827d0606223a000c86b000101261898319062e1e3400ac0330a8628a403b82e680031cf40c580010f1a00543ab830304f20d040c580d70c1216c430288390fa61fe431080d30d75005639e854b00922882000c1590a960aa4153803101fe005405f80c305820b0c1338201090e21e429b8551000101b6001805f00d70aa415381cd131501a621e8348809326dc0b688188077113c06b8317032e00ec4a140298196099c19a4023889e035c0cb80488007025402f805700060b3c16c807105520a9c06680310052056407f80bf05820c4c1e4846907a211b4237808100660bcc050806903ce008c02e882b01362052034c2f3032e113c0f4827d09220d1c30286070c12183443f85c10c7616c432f806b02c2100c1f0806d00d20d4c0398855007204b2050c1d3039e0174415875501370e0c20f4081855202fc16082c304ce030c06080150a860bac43c84d7046e073c285839d0962107a014c2d9005101c601f872880530a9c0ea82a90e0a039c1fd4003812a065c02f802900060c4c18c8317006628a40a0807101ae113c181815702be09f413c85c30b8216c431e8659026a067c20140778552) (ReplayFast.packedGroup 6 0x65c16c83450c0a182441c887f0b6223bc49b8807019a00a43c484d50ab6248c0f084a080cf019c00087e50ede202439c8053032e0b64036878900ba01bc18283070ea61c6431780b280df014c16c80ab100e065c3e587f11296264430286090c1a040c41c85b1126e0334449875300de1c6412d82ad039a077c346406f84f20b640cb805301a6063c35d406d85b2165c3a98279080e18242d885cf106d01ae035877280cf0c4c18c80010fca1dbc40487390f12014c160819705b2165c0818753060a09e44b0405f8006017c019831705ea237403780670ace0004036873880bf237402f80a500df159c09080010fca1dbc406808303c201bc211880b0102201a052c05f00ce029203dc0010e710176000876f0f12203403d805c8167154c449405d8506039402e880a814b159c29c87390a721dbc036807b860a02ca036c80d00da01bc405405f86260c6402f80010f11017e090833900f6017c2b380010fca1dbc406880b039e12f43a987a3014901ee090842304be159c19882c1023e01ea033c2d900ce1ce2064c2ff01c5002e005846f06ee032202cc4390ff21a7c0cb8058807b0f944da4037807a00dc1ca40f186360b54083839e81df0c0416a80b681d303a407c868881c70b540c580d511720d1204fc09f0265038614186a91292069a031c0ab00c6026410382b881bb0b6438587150e3a014c055400d86721d5438d800b10a603ec00681d881b711ac224864681a3120c48b839481931294377850b0b5a0b12034c30705520a9c416885b067603f403440898e7a1cec394846f059e0222063c319105a1c2a062c7cf0efe02ac3e940c185820b0c18981e1068a20d410840bd8ee620b438e40b788de183a056c21103ca041a055c319021a271a054c487074e126c0fd8035806a0d5a001c339016a000a02ec319090e244c302883910fe0aca016c0010edd000e001805d0dc61b9c51a870301ba000437c802d0dd210a437e842b08420bdc05b86ff0e1a26cc3d386e4805b10ac21082f708521bf42b081250e0202dc37f81f9097207f4063802d0d0101e60a280c880bb000437c8a350e060814210842b05ee017406e84290dfa108437d846f08561bcc17b8283016e1ea419f86fe80bb0c4c18b83190dd61ba42a18041057e0b0408f82ed04c21584064400d803e117c22c805c800702a400680010df2000c37182a7055203ac056400380061c0c2b087010dd20b3418c8429084210ac37e86fb0de611bc09c81910155000e37482cd0632000c21486fd00f21bfc21086fb11de1a844188913080e0a0c37289970e0101e63748319084210ac03c400d801a02a619c80b4801b003400080a90df102ee09486fa81531b8c2108125017a22ca006c0bb040a0ce40548563001902a600080a9017610b440740bb800202a437c870301761bfc21082d7055202f607e80eb0d0102ee06e84290dfa02de210842b0df604a437940a9840a0ce40548431001902a605480010df21bfc02080b70ace1bf4210828f03f61bec2378487096613ec294850d10960e9c24d83090d3e077c202840b06ae21642208623065e032a05bc54b067210a42b640a9867202a405ac43100ad02ce2cb87528153000437c80a9015720b437040a9815210ac37985670dfa064422984210df60ddc23783ca81531c0425f8283014a165c37240a589fe137c290874d0cf20c4c18540a385b20b54393401586260c5c00a40a186260c641be8a290a860a9c15482e7006203041e2409d819a059a04dc2c90899025616a809481330b3c0f9405f8ace017a04ac2ff0f59021e169811480e3266c038402389d6138a000c53d0002158c011408383aa2482040c4bd06ee199a011c02310d6237a03ec5390eb9008e000856300fa008a03fc6250d420e4c208855c80fb159c000407b857e0dc417285450456243203cc6f30cda1bea011c00100f2008a024c72301ce012203cc3fd00dd01ce1d383c1096901be217825f066101960298212809b064c322804d0c1216c42e78631025501760ee8545002d008e01185390e86208c41089b70f25008e070821d00ca01740118001050614e444084bf08f210bc3f780530bc60a1409e405d88260174154406d85060dea034c1ad0cd1017647480f101c617bc02ac5390d0d00ee08c814b0195008e01d80010672008c29c85630d21008e000856300760484033805d0d2a00ec09080670056019401d81210002019c02e81d506720b641678071055601a40f0802b00aa11e429c8821027a12f41bb80230626199a034c979015d008e16082bf02060784011406785b20382032c5391045006e0e681df0035017e0fc842304be0e0202ac25f046900ee29c80550075008e27f84bd004501562188000807700042b1870280470ddc20b89b9095900860ea83fa800b078426a4001800a0ce41fe802f0ee61f1419c83fd000a0004505401f829e02ac46680cb00f614cc1fc81dc800b0ce402b83fd005e017c3738197007214e40118779007601942b08777000a0084306865f038a11140338709003e0fa403f8482803f0ce402b83fd005e017c3738197007214e40118779007615843bb800500421814306865f07c2045c43f87650d6601ca002c05f06720ff401780570a721de437380650e4e008c01d85610eee00e43b587650d661d140028055032e007a02ac44500e9)))) (q (q (ReplayFast.packedGroup 6 0xae000880e803b0c5c0cb8121102e099423786a10d3e20c432f884f104600ac00e40478046207419c8817008e1e4c1c28060808f0004407881d102e11bc17b87ef0dbe048419c86270ada0494410802b00761de402389ad0c0a252c1168059042d011e1bb846f032e0c4c15f82c103c2040c20c864d0c92190c2c385a10cae04cc241838d09550036002874300460032014c421005d008e0008421101d003600182d9000a002c40e800d0066099418b86a1106200762c8894a801b0004407881d102e11bc17b87ef00a60b640cb801d1042121c25b81e1001a1e4c18c810d0bcd0036243881d0052011c46c800d0045011e1b78405099a14da014c82300e60c4c09c401d902e11bc3f7805305b2065c36e87dd10060ddc2608129056e034407988230f260f741ef83e509f61414284801d0ef200a44d685ad0b9a181449b81330096252c15080ac80530b640cb8313136a10dc23580230c9a14bc2c385d504de257a00ec2d90b2e1bbc3ae85ad0b9a09e441b400b800a0004214880e800b000c014806f0016007401989a1008e108419c803f062e0484027894b0c1e14ec302846f00ce20e43c580050105013e19c803f062e20443c6853b12aa1dcc41c81d50c0a1ac4429871c808f0c5c00e89a102420ce42b6842100820494015803b13c2252c302853b10fe04da00ec4210672007401f8205009e065c29d806703aa01dc2b682ab019a270426d852d0442011c09a85af0b62210c304854d1296114c06340678ebe1dc4030c31910d1013e29d886b0ee5007609083390ada10840208125051e00ac313801d0076013c29d8121005601043b8846f0de2183c384825100b30744030404f832e0164189831d06360b04081853b0ee21acc3b287690eea11bc1bb80db08321934321885d0b0e195c34d81330126212c02789ca80770754155840b01fa03ac1ae849e803b0484015812503ee010400e8773060200ec29885350a2a00f41898333051a025c033871d052203a4344814f01960aec05780b1092a14ba033c18b01aa038c1a281b700cd00f6160811f05d100ee48a868907e614dc2a2854706120c54276849a803b075415580fd01d61a22006c54710b1002e03780290006108417b800b00660c5c17a800d00be022400e8487096607fc27d83a7093e156c267840b0d4215cc4188407055a212400fc53b0e89007617a831700d6252c307860508de20e43c589231025003617a831706720034399873d0e760074378819708de10fc3938705138a1a8434f80fb088a20c4311865f055610ec1a3884f09060084206826f0e820f7401d84990a5e24741bc400d85ea0c5c17b800d090e12cc27d803d0a760b6418b80bd111a252a006c2d905ea0c5c29d800d032e252c307860908de16c440987e70ee224dc2608053019a26441558103036e0302006c53b0fd2204440c84c1017a014c16c82f5062e062c4a189911062040c03f82c101820b0c1af8267036e227c100400b8a76108417b800b00d2048400f87c90016007c210805f00d6003423788ef0c1e1a841828307111603744aa875f0ece1d1a006c421001601ac00f805f02421e2c3b88079060a0c1c0064079902617444a5406b8fd220443c682b71031007e210805905ee0c6418e831b0e521e0c3bf86b70f161e340298197003e1e3c034c487096607fc1d38895093e133c29b85470611007e23783770982036c06880f307be0f944e5400b8a76002a00ec73d01de1cea005c42105ee048419c800b090e07ec25984b709f6010c00e803d00d6065c03480a3105a1da439387710ab611bc350860f138a04e42c38251088a1ddc49b84ef019a007c0544069824201a201ec18b060e02044468344803b10841fe8313007a01ac0cb8079014620b4359876b0ed21c9c3b8805308de212c350869f0b0e197c49b81330906033405c810307ca17ec2d280df003a23f433a40798842048403c403d82b20c1c055803d0e761dc42cb82c10eaa040c052403d88de212c452884c8017108401e80d302b2028c416806b0ed21c9c3b88775032e014c237860f00160942069c03d0842048408780d300d601a638487050e3601a416c80b681a70c1c04083450c0a181c304860d108616c42e7865f0caa0394069873c81cb21fc2ad855d060e114c13588ef0a9a121440987e7098e28e418840d38fd21dcc0298597069e20da040c33905b20e74378873c807b108402c808102b201ac0cb882d0d661d943b487270ee21dd402984c108de0ddc07980db01a214141ef803c814720b4051408186261084090808100f31c24382806908a209e403c408186260c1c04080ab08a6034c399873b11561cfa069c10f06360c74189805900f20a0413c80d30d661d943b487710eea13042378377137603cc06d83df1395034e16085970d2a040c3ac875500a604cc237837701671bbc2d6407980f2040c16040ab8ee61cf4160859702061d5c052c27900f1020619c82d9073a0b04399873d0e7e11bc1bb81030b02213203cc2d9021e2584029869480b7016c2b9867f0a8a0c8a039c48700f101c6038873f09861faa038c4bd097e1cca037c429005101b6141848700a6130c1b58213036e0784039405f86720b3c03840298672017c0178029000221ac3b740678c1208842d886a28053017c001833900ce00cc18b82f500021f943b788090e72) (ReplayFast.packedGroup 6 0x29a02cc3a70009015e088800480a312942cf404589660012021c487000901060208129000901060228043136500be001856b0d8100160208565104200bc002404f889e16da017c0410aca208401782a7055200c442d85ef0cdd010600187bc805f14e4405402988a60102012c479005e10ac3d8802d00521ee409487bd05ee145c2b684870ae6139401283ac809b13fc0ba8520808f13040324029884600a201fc03f13361cb2016ca1707aa14ec3b182a7005a0aa201cc039008e1f02025c0570a72158c3e040478a7210b43db404189be0c342a6403d8aa61c62006c00d07fd00e62b18056805b00c407581cd0ced00ae00183a2804f077c0e6835a804b10142f4402390121084408401d81ee267a006c00d04010056233849c801706b41ff40058a761dd2001c005000610ac217886b0015000e002842b000a1094001801d00f6008c028800b002a000440387890632117404c401580f600542b0804d00020a0c4038871034d008e2b1801d800a1094002801d004610ac0054023885e001200ec0050856000c015801d00be000440387390f120c64086802300c60142011c0010e72000c02f829f0ace017200ec0050006048415382a900620ffc0d6842f0002201c2a9868d141a02fc4a8400d87fe0244133820d0581002e19c8024800b00b42108023005a007400580050006003401380330ac2009c01c82f70082019c1778047009e00f4030878d12aa20e42f586050d36086c09887570e1a206201ec2ef10221e2c01e8197013607844d9404785de0bdc313803d00de011c0bc840900e900f64088813134e252a013c56100d200e401e806b00b20bdc0138487122a05dc02d402780d6009c0378869021a1d5c02581d10286129c045406b85ee0ce440a878b00d61d54036882513660784349406b82f207440a1836f094e115c194403d8072013c3b887770ee61d7c0cb85890cae00f2034c03905ee189c2b0806900d6011c17e806d00de02dc40d406f84361814306887f0cbe17640cb846f08ea213c3f5406d86721f9c4088815102620940cb83e3097a13fc0cd406b82f210240a1406987de1dca033c7690ee6065c09b88a50079016640d88690f21013e3c187e710d21fa201cc12106720b5401c82188077049401d402d804600b4002404b8316035415a402390d6007600e80230002108439c4023803a108401140258002019a011c0050ac2000c002856305b2002c0278001101a202414184c307c603840cb819b06ea13fc198880a803b002c0028003003a00cc2b08023004a1cf40cb806a804b00042148738804700942b1856105b2010401187690fce1fa42f686c280831ddc40a881b05de01a2011c2d900960bbc3618023057a1814304860b10fe173c2d188ef00da2062012c5610ac60b64020806f004a01643f3406f902a206c1e3882d0e4100962b18041098620b401240418082013a00ec01d0ac61cf40cb856100d71cec39e846f0e660bdc3a08799109e121c259806f0cad007617b801d005a158c03587e70fd211bc03885610fd901c60cb82d905060dcc0d387eb0c0a121c259806f90fe04ea035c5610ac601ac3bb88151036065c237806f037a1d6c508814280df1ffc36c87d907fa152c037875b02860324080406f832e0b6417e8087052e038c1f280d880d7158c16c8543009601ac0c28197021e11840b481430ce61d5c18a809d03ad01ae14184c300a60b642a1894d069206dc0de86090c1616c42e785a3026a01b406a804709e6050c0e586db0115009e0ce878c80470a0c261805305b21f3c3688811032e0f8c07086510aae25340cd8027019e06ec27f8214803b150c09085610ac6008c3f3804f0fda1fa400e828301321e0a011c5610ac60b6417b812100820074221806b033a008c40a82b7103d01a642b843e80cf00bc3b7406187c611bc14b4059850610a43f48497087d009602982d9021e01844a68349013e1814304860d10fe16c42e7865f091604d441b8213004a031402c8579037204341f3859310221c6c0ad848480c30a0c4198815078e1c8202cc741102a1e443908053021a062c4b1890880a300044044041809a000439c880710120b64020404f80021f92026c0011019012e3b88773008311bc0cb8138807b1dc4192877280471e6403589b7032e04fc09c401d854e0aa402083ff035a0e92005c00500060c4c18b83190066002c00e804d06720004011804b007a158c3c6856105ee0674243891500b500f6090803c80170014005801d009b1084016400b8006001418b803306320c4c00e804f00161ca43c1878b001a1e3423781b5082900362b1800480170c4c18c801d005a013c0058121001a158c2b0810f05ee0c4c0398799009a1fb440a881f0e42206c029846f06ee03540598134809b1e64087831b06260a0c03880510fc21f0c3f3871505fe035404a82630d4a01340dd8609020e16c409740518506014c2fc8051068603542ab40518506043c40887d30e3a206417f80d5012a13fc02886a5037603c2027c75f0ac61dcc2b082f700e60fba016c339005a012e2b1802e8047008c3b7403d8a8600f2023c3f50ead008e3af856112a60fbc2148772803b0054050400d8406150c2308a290aaa0b9c08f84d1121a0b1a005c12105aa017c00a80390ac61dca002c003000a1fbc005881d001a011c01980230039)) (q (ReplayFast.packedGroup 6 0x84001827b09be1f6c154846f004a19c2002c05308562372001c0010aca00040078043002a004400a802b000a01bc007800d003a000c00c844f0a721c0c3f780d7031a0f8c4a386590cba18ec201835f00260754010827b0986015a00cc80f0fca013437c4015800a000c0218433084a005422785390e06006440b4015884a10cc0028003001e203c37c8023100d000e015800100860a9c15485ef005a077c001802e80231e9402280110756133c00a402f86b20042016c05f055100ae471800f801e0002011c04308a600660c680510031007e26f839a802f14ec004c06f1045000e02f8025005d0006001801f002e000403d806f11350006015801f002e00b4000842b084201ec3d887b90252010c004401f918e0aa401182a70062073433b80c30a72007c3e0400b8552002c15340238072008c15482a710d6016c0054023806a00b402e80230efa019c091403580ea008e435872d007e1ec4023807f0f720ddc00e806f004600b427f84bd006a19e429084df00f21f02023c03f00720ff4041805b054d00fe3d8805d003a01bc011802d0efa00fc0f581a5008d009607b802480bf039c012403f80be00fa024c06f0e0100ce15485ef0091009e4168024804709e403887be8043008c01085650e850086481885b0bde008443d86608047000c396401b80660ff40378433084e008c031801b00ca009c29c806080cb159405a406380d200ca030c7ef0252205a019c42d006601660018a0e8067016429d803300a501664438062809b137c186839a804b0094391856501090096012800500de152c44d8059001f01bc147804c800b01bc03a807b001e0012012c02501020212012c06f0e4214ec029801d09be0094382827b0fb611bc38d853908421c62026c0650099009604280810712009402cc5390e310096042802500de10841478059085601aa02cc0430022018402c408580061c3a012c1d500a602140128722810b0754031406f8a2e15a4037407d803a014a03bc1650f6101ce0168569001900762cb801c80e308e4469400d9446208a005c00b0019006e45d85ef003608a4157406f800600b2034c53d00a5019e23784ff024e169a031c53b00a5017601c86ec80a7000c3b180530ad21dda029c0030ec602040298003084201741c3839705ee1d8c0318065880a010c008804509a61b6a031c517009b010c0264061899e011202ec7690856014e3b780030659012e2368558805700943b1401f800201a200ec01f0e0e012c15485ef0039007e00f87470056018c3ae806708a6063429c875308421d54086846f12c9007e015875d00e2007c015875d00960a9c154882d00de1c1c0d6830705f607b43a5404b8056017200fc04b0056018c44d802b0eba01cc3a98053105a007a029c0730ea6012c3ad802b0eba018c033870708a60634215874f07c6251c1cd865b09b6187c029806500c21c941af84c3135d014e031842100a501ce015807c80df216c07e865280c70204031406780ce01bc038c5390ea501be37280670a76221c3a2406780561d7202ec01f0eb9014e2b4826c80a311bc02e404b8ad2018a020c7970e1500d627f883f1312270c14d84ac806717bc45d80ed0d19006632b8876802f000c3db400f80ea01fc17b40018a9601c4001800103aa0094458400180061f340388035039a005c0ed8003000206dc037853100e61594016804b0f62145c46984c30dda014c007800509360dd417b835f072618942ea8187041e266c0f08066801f01cc0018071006a073400b85650f62012c376802d0986076c46981df0cee150c01981b70032003c3be403580e6000c2b288c6802f000403885410a7e14c4020849b002e00d2020c0010a62010201dc03b1131006619081eb05a215f2007c0510551000629f854109e2005c007801900de0be400085650ced01c6038853d00e7000c037878080e3000c2a582a7116101be29f8541061214c40e0406d89b62502031c0030e95015628082730a4900ee042880300e610ac3f0806308421fd417b842d0dea01c401d873500da010c03b804480771fd437a83d1079e01bc20c810d0f0a015401d876a810b000c2b287b2810711e421a40238862008a040c56b004501fe211802280f710a401140798ac6008a038c3d107a601c203bc053079e0f3435483910ffe0d7c294806080eb10bc01140738a721fc2012c5650ac60092037c85d00dd01c60a9861a80ab14ec02a406f8d3610e2036c3d1079e0f3402984c112d20e5202ac05500c7008c001856b0f65015640184790aca0092026c04500c6133c03040258006009401140278f4a0012011c02700461dca013c53b004d008e01389ef084210ac17b80230086011402680098a6e0fcc0048894809b134c0088054804721ac1fe802308561fa41bb873d0982015439e80270ad2165c40d875709be09ec026881a80ab000c3dd404186d2126a013c003130d00260048026806b002401a403b801200ea017c0090765004e021849e802315a40314009802600440048055005e10ac325402f805e004c004801100062822017c0550012004c00884210ce200bc020868880ab00240098011011e023404288b5000619dc2b28054801b1294006406b894a0d0a002c331000901a64c2800480cf1074002406590560012031c5730009018646c800480bb185c002405b894a) (q (ReplayFast.packedGroup 3 0x74002833900e614e400c40118016009c15485ef0a7200f2006c877001a195a007c0050d29002600180610011002e040800b0362014a005c003000a108402985650016005c029400d800611bc32183d8801714ec0304007800612f430e86590cf61a6400184ff00960f8c4a080370a4a015427084dd04fe001c01d819502e2213a002c5650102006c001800500160024381818d0856203c2278425102e13fc42588a510ed002e001806f000a14ec03e84250856003427f80290d1e21fc42589ea800b006c040800300de0014212842b001a002c020800f0e06019c40b400b800621ac005400f8bde00b4212801d10d6) (ReplayFast.packedGroup 2 0x10102006c001800d0016007400283390aca01dc50b87030fba002427f84bd07c6001c210863b00b2003c227827101ae013c13d84030cba00841af85a303aa01b4251400f8066002a006c00300261084007800d01760122006c01108a6002c00e830d0672063400f800d1429004e008854b0016))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h58 h60 h63 h64 h89 h92 h94 h114 h116 h122 h123 h124
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u128 := (R u124 (R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123) 124)
  have u108 := (R u124 (R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123) 124)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u44 := (R u108 Z2223 108)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4125,(R u1 Z15 1),(R u1 Z15 1)⟩,Z966,(R u58 Z2136 58),Z3602⟩,⟨(R u7 Z305 7),Z1199,(R (R Z2458 u44 44) u64 64),Z3830⟩,⟨Z490,Z1513,Z2813,Z3956⟩,⟨(R u71 Z746 71),Z1813,Z3333,Z4037⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4160,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1022 u92 92) u116 116),(R u124 (R u108 Z2252 108) 124),Z3656⟩,⟨(R u7 Z340 7),Z1305,(R (R u114 Z2592 114) u122 122),Z3886⟩,⟨Z546,(R u63 Z1566 63),(R Z2881 u64 64),Z3976⟩,⟨Z807,(R u37 Z1874 37),Z3395,Z4056⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1098,(R u101 Z2322 101),Z3715⟩,⟨(R u65 Z418 65),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2657,Z3910⟩,⟨Z599,Z1627,(R u121 Z3137 121),Z3995⟩,⟨Z878,Z1931,Z3452,Z4077⟩⟩,⟨⟨Z186,(R u71 Z1167 71),Z2374,Z3763⟩,⟨Z467,(R (R Z1473 u25 25) u61 61),Z2769,Z3939⟩,⟨Z678,Z1723,(R u128 (R u124 Z3301 124) 128),Z4018⟩,⟨Z917,Z2025,Z3550,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4133,(R u65 Z19 65),(R u65 Z19 65)⟩,Z986,(R u108 Z2154 108),Z3616⟩,⟨(R u71 Z321 71),Z1205,(R u121 (R u114 Z2519 114) 121),Z3861⟩,⟨Z499,Z1518,(R u63 Z2824 63),Z3962⟩,⟨Z768,Z1830,Z3341,Z4041⟩⟩,⟨⟨Z61,(R Z1046 u5 5),(R u124 (R u108 Z2261 108) 124),Z3663⟩,⟨(R u71 Z361 71),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R Z2616 u49 49) u59 59),Z3898⟩,⟨Z563,Z1581,(R u128 Z2887 128),Z3982⟩,⟨(R u1 Z817 1),(R u101 Z1891 101),Z3425,Z4061⟩⟩,⟨⟨Z155,Z1112,Z2332,Z3721⟩,⟨(R u65 Z431 65),Z1395,(R u37 Z2710 37),Z3918⟩,⟨(R Z621 u5 5),(R Z1631 u64 64),(R Z3155 u127 127),Z4001⟩,⟨Z895,(R u101 Z1940 101),Z3501,Z4084⟩⟩,⟨⟨Z261,(R u71 Z1174 71),Z2382,Z3789⟩,⟨Z473,(R (R Z1496 u89 89) u94 94),Z2788,Z3943⟩,⟨(R Z702 u94 94),(R u114 Z1750 114),(R u128 (R u124 Z3308 124) 128),Z4022⟩,⟨Z924,Z2031,Z3574,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4140,(R u65 Z25 65),(R u65 Z25 65)⟩,Z994,Z2188,Z3620⟩,⟨(R u71 Z330 71),Z1215,(R u121 Z2532 121),Z3874⟩,⟨Z515,Z1526,(R Z2853 u127 127),Z3966⟩,⟨Z774,(R Z1840 u44 44),Z3372,Z4046⟩⟩,⟨⟨(R u65 Z69 65),Z1060,(R u124 (R u108 Z2268 108) 124),Z3674⟩,⟨(R u71 Z367 71),Z1341,Z2636,Z3902⟩,⟨(R Z570 u44 44),Z1590,(R u121 Z2939 121),Z3986⟩,⟨(R u65 Z847 65),(R u101 Z1898 101),Z3434,Z4067⟩⟩,⟨⟨Z160,(R Z1127 u94 94),Z2344,Z3752⟩,⟨Z444,Z1402,(R u101 Z2736 101),Z3923⟩,⟨Z635,Z1659,(R u128 Z3187 128),Z4007⟩,⟨(R u114 Z903 114),(R u37 (R u7 Z1973 7) 37),Z3512,Z4088⟩⟩,⟨⟨(R Z269 u5 5),Z1183,(R u63 Z2392 63),Z3806⟩,⟨Z480,Z1502,(R u114 Z2796 114),Z3947⟩,⟨(R u7 Z713 7),(R u114 Z1758 114),Z3319,Z4026⟩,⟨Z944,(R u121 Z2096 121),Z3579,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4148,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1002,(R (R Z2195 u44 44) u59 59),Z3651⟩,⟨Z334,Z1227,(R u114 Z2586 114),Z3882⟩,⟨Z531,(R u63 Z1560 63),Z2862,Z3971⟩,⟨Z778,(R u108 Z1846 108),Z3386,Z4052⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1076,(R u37 Z2291 37),Z3707⟩,⟨(R u1 Z389 1),(R Z1366 u59 59),(R (R Z2645 u116 116) u123 123),Z3906⟩,⟨(R u108 Z579 108),Z1606,(R u58 (R u57 Z2952 57) 58),Z3990⟩,⟨Z865,(R u37 Z1906 37),Z3443,Z4071⟩⟩,⟨⟨Z179,(R u7 Z1148 7),Z2362,Z3759⟩,⟨Z454,Z1411,Z2748,Z3931⟩,⟨Z652,(R u101 (R u65 Z1698 65) 101),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4012⟩,⟨Z907,(R u101 (R u71 Z1999 71) 101),Z3524,Z4095⟩⟩,⟨⟨Z290,Z1193,Z2435,Z3826⟩,⟨Z484,Z1508,Z2803,Z3951⟩,⟨(R u71 Z736 71),Z1787,Z3325,Z4032⟩,⟨Z952,(R u121 Z2109 121),Z3596,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4128,(R u1 Z16 1),(R u1 Z16 1)⟩,Z969,(R (R Z2139 u41 41) u44 44),Z3613⟩,⟨(R u7 (R Z317 u5 5) 7),Z1200,(R (R Z2460 u44 44) u64 64),Z3831⟩,⟨Z493,Z1514,(R u63 Z2815 63),Z3958⟩,⟨(R u71 Z748 71),Z1814,Z3335,Z4038⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4163,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1023,(R u124 (R u108 Z2255 108) 124),Z3658⟩,⟨(R u7 Z341 7),(R u58 Z1307 58),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3895⟩,⟨Z551,(R u63 Z1568 63),(R Z2883 u64 64),Z3978⟩,⟨Z809,(R u37 (R Z1888 u5 5) 37),Z3397,Z4057⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1099,Z2325,Z3716⟩,⟨(R u65 Z422 65),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2666,Z3913⟩,⟨Z602,(R Z1628 u64 64),(R u121 Z3138 121),Z3997⟩,⟨(R Z890 u50 50),(R u101 Z1933 101),Z3454,Z4079⟩⟩,⟨⟨Z189,(R u71 Z1169 71),Z2375,Z3764⟩,⟨Z469,Z1489,(R u114 Z2780 114),Z3940⟩,⟨(R Z699 u94 94),Z1727,(R u128 (R u124 Z3302 124) 128),Z4019⟩,⟨Z919,Z2028,Z3563,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4135,(R u65 Z21 65),(R u65 Z21 65)⟩,Z991,(R u108 Z2158 108),Z3617⟩,⟨(R u71 Z322 71),Z1209,(R u121 (R u114 Z2523 114) 121),Z3866⟩,⟨Z500,Z1519,Z2829,Z3963⟩,⟨Z770,Z1831,Z3351,Z4042⟩⟩,⟨⟨(R u65 Z63 65),Z1051,(R u124 (R u108 Z2263 108) 124),Z3665⟩,⟨(R u71 Z362 71),(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R Z2618 u49 49) u59 59),Z3899⟩,⟨Z567,Z1582,(R u128 Z2894 128),Z3983⟩,⟨(R u1 Z823 1),(R u101 Z1892 101),Z3427,Z4063⟩⟩,⟨⟨Z156,Z1121,Z2340,Z3722⟩,⟨(R Z436 u89 89),Z1397,(R u37 Z2716 37),Z3920⟩,⟨Z626,(R Z1632 u64 64),Z3158,Z4002⟩,⟨(R u114 Z897 114),Z1958,Z3503,Z4085⟩⟩,⟨⟨Z263,(R u71 Z1175 71),Z2383,Z3791⟩,⟨Z476,(R (R Z1498 u89 89) u94 94),(R u114 Z2790 114),Z3944⟩,⟨(R Z703 u94 94),(R u114 Z1752 114),(R u128 (R u124 Z3309 124) 128),Z4023⟩,⟨Z926,Z2034,Z3575,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4142,(R u65 Z26 65),(R u65 Z26 65)⟩,Z995,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3635⟩,⟨(R u71 Z331 71),Z1220,(R u114 Z2573 114),Z3875⟩,⟨Z519,Z1553,(R Z2856 u127 127),Z3967⟩,⟨Z775,(R Z1842 u44 44),Z3382,Z4048⟩⟩,⟨⟨(R u65 Z70 65),Z1064,(R u124 (R u108 Z2269 108) 124),Z3689⟩,⟨(R u71 Z370 71),(R (R Z1363 u25 25) u59 59),(R (R Z2641 u116 116) u123 123),Z3903⟩,⟨(R Z571 u44 44),Z1591,(R u121 Z2940 121),Z3987⟩,⟨(R u65 Z849 65),(R u101 Z1899 101),Z3436,Z4068⟩⟩,⟨⟨Z161,(R Z1128 u94 94),Z2345,Z3756⟩,⟨Z451,Z1405,(R u101 Z2740 101),Z3924⟩,⟨Z638,(R u37 (R u1 Z1666 1) 37),(R u128 Z3198 128),Z4008⟩,⟨Z904,(R u37 (R u7 Z1974 7) 37),Z3514,Z4089⟩⟩,⟨⟨Z285,Z1186,Z2404,Z3820⟩,⟨Z481,Z1503,(R u114 Z2797 114),Z3948⟩,⟨(R u7 Z716 7),Z1760,Z3321,Z4027⟩,⟨Z945,(R u121 Z2100 121),Z3589,Z4115⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4149,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1018 u92 92) u116 116),(R u108 Z2198 108),Z3652⟩,⟨(R u7 Z335 7),Z1229,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3883⟩,⟨Z535,(R u63 Z1562 63),Z2869,Z3972⟩,⟨Z787,(R u108 Z1853 108),Z3388,Z4053⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1087,(R u101 Z2307 101),Z3708⟩,⟨(R u1 Z392 1),Z1384,(R Z2646 u123 123),Z3907⟩,⟨(R u108 Z581 108),Z1607,(R u58 (R u57 Z2953 57) 58),Z3991⟩,⟨Z866,(R u37 Z1907 37),Z3445,Z4072⟩⟩,⟨⟨Z181,(R u71 Z1161 71),Z2365,Z3760⟩,⟨Z455,Z1447,Z2753,Z3932⟩,⟨Z670,(R u101 (R u65 Z1703 65) 101),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4013⟩,⟨(R u114 Z908 114),(R u101 (R u71 Z2000 71) 101),Z3525,Z4096⟩⟩,⟨⟨Z293,Z1195,Z2439,Z3827⟩,⟨Z485,Z1510,Z2806,Z3952⟩,⟨(R u71 Z739 71),Z1788,Z3327,Z4034⟩,⟨Z958,Z2112,Z3598,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4129,(R u1 Z17 1),(R u1 Z17 1)⟩,Z970,(R u108 Z2145 108),Z3614⟩,⟨(R u71 Z319 71),Z1201,(R (R Z2461 u44 44) u64 64),Z3832⟩,⟨Z496,Z1515,(R u63 Z2817 63),Z3960⟩,⟨Z758,Z1817,Z3338,Z4039⟩⟩,⟨⟨(R u1 Z43 1),Z1028,(R u124 (R u108 Z2257 108) 124),Z3660⟩,⟨(R u7 Z344 7),(R Z1309 u25 25),Z2594,Z3896⟩,⟨Z552,(R u63 Z1569 63),(R Z2884 u64 64),Z3980⟩,⟨Z810,(R u101 Z1889 101),Z3415,Z4058⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1102,Z2329,Z3718⟩,⟨(R u65 Z424 65),(R (R Z1392 u92 92) u123 123),Z2700,Z3914⟩,⟨Z605,(R Z1629 u64 64),(R u121 Z3149 121),Z3999⟩,⟨Z892,(R u101 Z1936 101),Z3458,Z4080⟩⟩,⟨⟨Z247,(R u71 Z1171 71),Z2376,Z3784⟩,⟨Z470,(R (R Z1494 u89 89) u94 94),(R u114 Z2784 114),Z3941⟩,⟨Z700,Z1730,(R u128 (R u124 Z3303 124) 128),Z4020⟩,⟨Z921,Z2029,Z3564,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4136,(R u65 Z22 65),(R u65 Z22 65)⟩,Z992,(R Z2168 u122 122),Z3618⟩,⟨(R u71 Z327 71),Z1212,(R u121 Z2525 121),Z3868⟩,⟨Z503,Z1520,Z2833,Z3964⟩,⟨Z771,Z1837,Z3353,Z4043⟩⟩,⟨⟨(R u65 Z64 65),Z1054,(R u124 (R u108 Z2265 108) 124),Z3666⟩,⟨(R u71 Z365 71),(R (R (R Z1339 u89 89) u94 94) u122 122),(R Z2619 u59 59),Z3900⟩,⟨(R Z568 u44 44),Z1584,(R u128 Z2900 128),Z3984⟩,⟨(R u65 Z840 65),(R u101 Z1895 101),Z3432,Z4065⟩⟩,⟨⟨Z158,(R Z1124 u94 94),Z2341,Z3724⟩,⟨Z440,Z1399,(R (R Z2722 u49 49) u61 61),Z3921⟩,⟨Z628,(R u128 Z1642 128),(R (R Z3182 u61 61) u64 64),Z4004⟩,⟨(R u114 Z899 114),(R u37 (R u7 Z1962 7) 37),Z3508,Z4086⟩⟩,⟨⟨Z264,Z1177,(R u63 Z2385 63),Z3792⟩,⟨Z477,(R Z1499 u89 89),(R u114 Z2791 114),Z3945⟩,⟨(R Z704 u94 94),(R u114 Z1754 114),(R u128 (R Z3314 u127 127) 128),Z4024⟩,⟨Z938,Z2058,Z3577,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4143,(R u65 Z31 65),(R u65 Z31 65)⟩,Z996,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3645⟩,⟨(R u71 Z332 71),Z1224,(R u114 Z2574 114),Z3880⟩,⟨Z522,Z1554,(R Z2858 u127 127),Z3968⟩,⟨Z776,(R Z1843 u44 44),Z3384,Z4050⟩⟩,⟨⟨(R u65 Z71 65),Z1067,(R u108 Z2271 108),Z3690⟩,⟨Z386,(R (R Z1364 u25 25) u59 59),(R (R Z2642 u116 116) u123 123),Z3904⟩,⟨(R Z572 u44 44),(R Z1603 u127 127),(R u121 Z2942 121),Z3988⟩,⟨(R Z859 u89 89),(R u101 Z1901 101),Z3437,Z4069⟩⟩,⟨⟨Z164,(R u7 Z1139 7),Z2354,Z3757⟩,⟨Z452,Z1406,(R u101 Z2742 101),Z3926⟩,⟨Z644,(R u37 (R u1 Z1672 1) 37),(R (R Z3209 u94 94) u122 122),Z4009⟩,⟨(R u114 Z905 114),(R u101 (R u71 Z1988 71) 101),Z3515,Z4090⟩⟩,⟨⟨Z287,Z1187,(R Z2432 u127 127),Z3822⟩,⟨Z482,Z1504,(R u114 Z2798 114),Z3949⟩,⟨(R u7 Z720 7),Z1765,Z3322,Z4029⟩,⟨Z947,(R u121 Z2102 121),Z3591,Z4116⟩⟩⟩,⟨⟨⟨⟨Z35,Z4151,Z35,Z35⟩,(R (R Z1020 u92 92) u116 116),(R u108 Z2205 108),Z3653⟩,⟨(R u7 Z338 7),Z1232,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3884⟩,⟨Z538,(R u63 Z1563 63),Z2878,Z3973⟩,⟨Z795,(R u108 Z1859 108),Z3390,Z4054⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1095,(R u101 Z2311 101),Z3710⟩,⟨(R u1 Z398 1),(R (R Z1388 u89 89) u92 92),Z2653,Z3908⟩,⟨(R u108 Z587 108),Z1611,(R u58 (R u57 Z2956 57) 58),Z3992⟩,⟨Z875,(R u37 Z1909 37),Z3446,Z4074⟩⟩,⟨⟨Z183,(R u71 Z1163 71),Z2372,Z3761⟩,⟨Z456,(R (R Z1469 u25 25) u61 61),Z2757,Z3935⟩,⟨Z674,(R u101 (R u65 Z1704 65) 101),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4015⟩,⟨(R u114 Z909 114),Z2011,Z3528,Z4099⟩⟩,⟨⟨(R Z296 u69 69),Z1197,Z2444,Z3828⟩,⟨Z486,Z1511,(R u63 Z2808 63),Z3953⟩,⟨(R u71 Z742 71),Z1791,Z3328,Z4035⟩,⟨Z961,Z2117,Z3599,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4132,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z976,Z2148,Z3615⟩,⟨(R u71 Z320 71),Z1202,(R u121 (R u114 Z2516 114) 121),Z3854⟩,⟨Z497,Z1516,(R u63 Z2821 63),Z3961⟩,⟨Z765,Z1818,Z3339,Z4040⟩⟩,⟨⟨(R u1 Z45 1),Z1032,(R u124 (R u108 Z2259 108) 124),Z3661⟩,⟨Z360,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R Z2615 u49 49) u59 59),Z3897⟩,⟨Z558,Z1580,(R Z2885 u64 64),Z3981⟩,⟨Z811,(R u101 Z1890 101),Z3424,Z4060⟩⟩,⟨⟨Z141,Z1109,Z2330,Z3719⟩,⟨(R u65 Z428 65),(R (R Z1393 u89 89) u123 123),(R u37 Z2703 37),Z3916⟩,⟨Z609,(R Z1630 u64 64),(R u121 Z3150 121),Z4000⟩,⟨(R u114 Z894 114),(R u101 Z1937 101),Z3491,Z4082⟩⟩,⟨⟨Z259,(R u71 Z1172 71),Z2377,Z3787⟩,⟨Z472,(R (R Z1495 u89 89) u94 94),(R u114 Z2786 114),Z3942⟩,⟨(R Z701 u94 94),(R Z1735 u50 50),(R u128 (R u124 Z3307 124) 128),Z4021⟩,⟨Z922,Z2030,Z3572,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4138,(R u65 Z23 65),(R u65 Z23 65)⟩,Z993,Z2170,Z3619⟩,⟨(R u71 Z328 71),Z1213,(R u121 Z2529 121),Z3873⟩,⟨Z514,Z1525,Z2845,Z3965⟩,⟨Z773,(R Z1839 u44 44),Z3359,Z4045⟩⟩,⟨⟨(R u65 Z65 65),Z1058,(R u124 (R u108 Z2266 108) 124),Z3670⟩,⟨(R u71 Z366 71),(R (R (R Z1340 u92 92) u94 94) u122 122),Z2632,Z3901⟩,⟨(R Z569 u44 44),Z1585,(R Z2908 u116 116),Z3985⟩,⟨(R u65 Z843 65),(R u101 Z1896 101),Z3433,Z4066⟩⟩,⟨⟨Z159,(R Z1126 u94 94),Z2342,Z3746⟩,⟨Z443,Z1400,(R u101 Z2729 101),Z3922⟩,⟨Z631,(R (R Z1653 u92 92) u94 94),(R u128 Z3186 128),Z4005⟩,⟨Z901,(R u37 (R u7 Z1971 7) 37),Z3510,Z4087⟩⟩,⟨⟨Z266,Z1182,(R u63 Z2388 63),Z3801⟩,⟨Z478,Z1501,(R u114 Z2792 114),Z3946⟩,⟨Z705,(R u114 Z1755 114),Z3318,Z4025⟩,⟨Z940,(R u121 Z2093 121),Z3578,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4145,(R u65 Z32 65),(R u65 Z32 65)⟩,Z997,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3647⟩,⟨(R u71 (R Z333 u69 69) 71),Z1225,(R u114 Z2577 114),Z3881⟩,⟨Z525,(R u63 Z1557 63),Z2859,Z3970⟩,⟨Z777,(R Z1844 u44 44),Z3385,Z4051⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1072 u69 69),Z2276,Z3696⟩,⟨Z387,(R (R Z1365 u25 25) u59 59),(R (R Z2644 u116 116) u123 123),Z3905⟩,⟨(R u108 Z576 108),(R Z1604 u127 127),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z3989⟩,⟨Z864,(R u101 (R Z1904 u69 69) 101),Z3439,Z4070⟩⟩,⟨⟨Z178,(R u7 Z1145 7),Z2361,Z3758⟩,⟨Z453,Z1408,(R u101 Z2745 101),Z3930⟩,⟨(R Z647 u69 69),(R u101 (R u65 Z1692 65) 101),(R u63 Z3231 63),Z4010⟩,⟨(R u114 Z906 114),(R u101 (R u71 Z1997 71) 101),Z3522,Z4094⟩⟩,⟨⟨Z288,Z1191,(R Z2433 u127 127),Z3823⟩,⟨Z483,Z1507,Z2799,Z3950⟩,⟨(R u7 Z723 7),Z1773,Z3324,Z4030⟩,⟨Z948,(R u121 Z2106 121),Z3595,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4158,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1021 u92 92) u116 116),(R Z2222 u123 123),Z3654⟩,⟨(R u7 Z339 7),Z1288,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3885⟩,⟨Z541,Z1564,(R Z2880 u64 64),Z3975⟩,⟨Z798,(R Z1867 u116 116),Z3393,Z4055⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1097,(R u101 Z2317 101),Z3712⟩,⟨(R u65 Z415 65),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2654,Z3909⟩,⟨(R Z593 u92 92),Z1623,(R u121 Z3136 121),Z3994⟩,⟨Z876,(R u37 Z1912 37),Z3449,Z4075⟩⟩,⟨⟨Z184,(R u71 Z1165 71),Z2373,Z3762⟩,⟨Z465,(R (R Z1470 u25 25) u61 61),Z2768,Z3936⟩,⟨Z675,Z1712,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4017⟩,⟨(R u114 Z910 114),Z2022,Z3545,Z4100⟩⟩,⟨⟨(R u7 Z304 7),Z1198,(R (R Z2456 u44 44) u64 64),Z3829⟩,⟨Z488,Z1512,(R u63 Z2811 63),Z3955⟩,⟨(R u71 Z745 71),Z1799,Z3332,Z4036⟩,⟨Z964,Z2135,Z3601,Z4124⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
