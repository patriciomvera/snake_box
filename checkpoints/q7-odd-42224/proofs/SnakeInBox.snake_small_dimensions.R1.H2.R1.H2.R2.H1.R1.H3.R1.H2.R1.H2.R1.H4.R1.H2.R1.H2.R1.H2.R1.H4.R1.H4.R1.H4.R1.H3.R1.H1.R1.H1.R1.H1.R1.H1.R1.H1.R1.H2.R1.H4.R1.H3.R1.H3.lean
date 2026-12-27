import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2471839 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 98966247473176) (lf 155653) (lf 155653)) (lf 55528894275589) (lf 15369609413) (lf 16040943787)) (node (node (lf 139271) (lf 125356540198966) (lf 139271) (lf 139271)) (lf 486415151055273996) (lf 663631) (lf 679987)) (node (node (lf 47832446984211) (lf 138553901154406) (lf 47832446984211) (lf 47832446984211)) (lf 3557179428) (lf 6376087635) (lf 17249067261)) (node (lf 6375596055) (lf 69823350956079) (lf 15369789603) (lf 3227975))) (node (node (node (lf 1409359877) (lf 100066027552796) (lf 1409359877) (lf 1409359877)) (lf 125905692565637) (lf 468414498119122952) (lf 139104127639781)) (node (node (lf 927837191354318982) (lf 13423370312) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449600047) (lf 15101206729) (lf 16577781975)) (node (lf 7896026205551422750854) (lf 34088551858198) (lf 1843405) (lf 3285391)) (node (lf 35736342749209) (lf 12819292335) (lf 1892455) (lf 3277151))) (node (node (node (lf 319495) (lf 11543273516) (lf 319495) (lf 319495)) (lf 11879637157) (lf 745551) (lf 69826438291503)) (node (node (lf 14026940553) (lf 13422420040) (lf 14026940553) (lf 14026940553)) (lf 11879702701) (lf 1728709) (lf 2089211)) (node (lf 972865490711134344) (lf 16845889725) (lf 69825364451415) (lf 3293455)) (node (lf 123708011454623) (lf 106115691421873) (lf 9076843046387410583718) (lf 10470088732))) (node (node (node (lf 13490004101) (lf 12080242740) (lf 13490004101) (lf 13490004101)) (lf 96218878664867) (lf 5436448837) (lf 17248919785)) (node (node (lf 15944596496403) (lf 16912449615) (lf 15944596496403) (lf 15944596496403)) (lf 3691421747) (lf 9076798002144061571222) (lf 2089087)) (node (lf 17594132414476) (lf 12684992669) (lf 53332622835744) (lf 3211559)) (node (lf 2886000675) (lf 581699) (lf 15638241481) (lf 1105999)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087473688) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12148056227) (lf 56630687899719) (lf 68726792478821)) (node (node (lf 647199) (lf 12885450816) (lf 647199) (lf 647199)) (lf 6936768500368374268044) (lf 1712335) (lf 2023635)) (node (lf 84023517546408279781031942) (lf 3557064724) (lf 2056411) (lf 141304358772929)) (node (lf 10805829783) (lf 11732417495893667069982) (lf 8634112179769926238370) (lf 3195211))) (node (node (node (lf 2483200005) (lf 109961632350236) (lf 2483200005) (lf 2483200005)) (lf 56628540137507) (lf 114912455614601) (lf 15906676941)) (node (node (lf 2214731785) (lf 14362001475) (lf 2214731785) (lf 2214731785)) (lf 16040468655) (lf 8265082710607389065360) (lf 2056315)) (node (lf 18143619751945) (lf 100617327796375) (lf 2072781) (lf 3178761)) (node (lf 53328528777241) (lf 17114325151) (lf 61029808136231) (lf 3162479))) (node (node (node (lf 1368199) (lf 13892943916) (lf 1368199) (lf 1368199)) (lf 15637733513) (lf 876635) (lf 17114718443)) (node (node (lf 7674638256168252833928) (lf 125357748158536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460911) (lf 52232641470487) (lf 8389607532)) (node (lf 1270064574955216914) (lf 1126004373065187498) (lf 105785658223678075989245982) (lf 3227925)) (node (lf 106113677893777) (lf 141300197744801) (lf 7047274597) (lf 12080701492))) (node (node (node (lf 13490135177) (lf 125356405981236) (lf 13490135177) (lf 13490135177)) (lf 15772000427) (lf 7315496973) (lf 15638077617)) (node (node (lf 29139004497941) (lf 123159664394326) (lf 29139004497941) (lf 29139004497941)) (lf 3691405331) (lf 15101272279) (lf 69827176546398)) (node (lf 10537361549) (lf 139101174472885) (lf 15101321377) (lf 3195179)) (node (lf 15235063971) (lf 1630403) (lf 7315742819) (lf 15033171975)))) (node (node (node (node (lf 1597573) (lf 117657945423896) (lf 1597573) (lf 1597573)) (lf 12148121765) (lf 127008023060679) (lf 68726792429613)) (node (node (lf 1302673) (lf 13893107776) (lf 1302673) (lf 1302673)) (lf 8707709974640019669132) (lf 1712209) (lf 2056371)) (node (lf 100615985504407) (lf 103366241173668) (lf 14967070875) (lf 17248821441)) (node (lf 12819095707) (lf 12953575599) (lf 486445941139456068) (lf 3342667))) (node (node (node (lf 13221568645) (lf 123155772080156) (lf 13221568645) (lf 13221568645)) (lf 11745419427) (lf 8560226109437932765320) (lf 15906480301)) (node (node (lf 5436088337) (lf 15301640259) (lf 5436088337) (lf 5436088337)) (lf 12819226791) (lf 12470404365078690807826) (lf 8523833451)) (node (lf 17593863929864) (lf 135801968320663) (lf 1135030266031079580) (lf 3326217)) (node (lf 35736342700049) (lf 1581121) (lf 495453140528185382) (lf 3309935))) (node (node (node (lf 40133852274697) (lf 126455380754476) (lf 40133852274697) (lf 40133852274697)) (lf 96768164659336) (lf 1925325) (lf 140203773485287)) (node (node (lf 3422724115) (lf 14362001487) (lf 3422724115) (lf 3422724115)) (lf 106114751766673) (lf 47834259308566) (lf 1024108)) (node (lf 14698127515) (lf 1126004372394033306) (lf 140202833862815) (lf 3227927)) (node (lf 123708011454617) (lf 869299194305052832) (lf 15638257893) (lf 12886007872))) (node (node (node (lf 9887797121270329483268) (lf 105565330604086) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1053937981860438178) (lf 15906513101) (lf 1153052362329948336)) (node (node (lf 10182836929063844724740) (lf 139652339056726) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 12148170899) (lf 123709622509721) (lf 141304358887647)) (node (lf 1302559) (lf 103915996946589) (lf 9445746397715736690848) (lf 3326257)) (node (lf 8338730055520019054755) (lf 55530505183301) (lf 8255299691) (lf 15435874311)))) (node (node (node (node (lf 1597587) (lf 138548666662936) (lf 1597587) (lf 1597587)) (lf 15369412773) (lf 1646665) (lf 13429788191944845393964)) (node (node (lf 1433735) (lf 126456722931776) (lf 1433735) (lf 1433735)) (lf 7449485359) (lf 12396576851988690042896) (lf 1126035161941164210)) (node (lf 118209782145171) (lf 34638307680279) (lf 16980386011) (lf 3195139)) (node (lf 14966841503) (lf 106115691372703) (lf 1062977070778040484) (lf 3227987))) (node (node (node (lf 882795696314450053) (lf 139648446742556) (lf 882795696314450053) (lf 882795696314450053)) (lf 15503581351) (lf 647245) (lf 9298226494919463764140)) (node (node (lf 10805715085) (lf 16912449603) (lf 10805715085) (lf 10805715085)) (lf 1450033) (lf 14698602707) (lf 16980599003)) (node (lf 87971199107208) (lf 1107986125593821334) (lf 53332690034719) (lf 3162383)) (node (lf 88521357631641) (lf 4362584096) (lf 131407143297191) (lf 3219847))) (node (node (node (lf 9731907717) (lf 105565196386356) (lf 9731907717) (lf 9731907717)) (lf 127555161342088) (lf 1925315) (lf 16040960177)) (node (node (lf 5570256915) (lf 15301640271) (lf 5570256915) (lf 5570256915)) (lf 1581233) (lf 122609976631495) (lf 141304224653501)) (node (lf 981871590655615122) (lf 16980123837) (lf 9371954918371161129118) (lf 3277083)) (node (lf 1335331) (lf 1153027620231053472) (lf 1908967) (lf 1597575))) (node (node (node (lf 112711552868493) (lf 12214460470) (lf 112711552868493) (lf 112711552868493)) (lf 59926672416781) (lf 13758931085) (lf 1007699)) (node (node (lf 47830433718291) (lf 139653010145376) (lf 47830433718291) (lf 47830433718291)) (lf 1466531) (lf 14564270233) (lf 9445881521099733975230)) (node (lf 2080595991) (lf 1564735) (lf 7181492323) (lf 3350935)) (node (lf 55528894275619) (lf 13758963909) (lf 16846266603) (lf 17046683655))))) (node (node (node (node (node (lf 548869) (lf 100065759117336) (lf 548869) (lf 548869)) (lf 10773132750418740527108) (lf 15369543813) (lf 15772442795)) (node (node (lf 647185) (lf 126456051843126) (lf 647185) (lf 647185)) (lf 97318390292645) (lf 647239) (lf 67076786634802)) (node (node (lf 47832447049751) (lf 139653412798566) (lf 47832447049751) (lf 47832447049751)) (lf 3557179412) (lf 8255168603) (lf 141304359002305)) (node (lf 6375858207) (lf 69823350956063) (lf 15772475619) (lf 3293511))) (node (node (node (lf 2483101701) (lf 105563585773596) (lf 2483101701) (lf 2483101701)) (lf 125906229436549) (lf 468418346611163144) (lf 130307900350637)) (node (node (lf 1187857) (lf 1695811) (lf 1187857) (lf 1187857)) (lf 11879702699) (lf 123709085524113) (lf 16577781943)) (node (lf 1253401) (lf 30239925518358) (lf 2072801) (lf 3293443)) (node (lf 53328528793625) (lf 12819292319) (lf 57731273252903) (lf 3318163))) (node (node (node (lf 581639) (lf 13087637548) (lf 581639) (lf 581639)) (lf 11208532105) (lf 876623) (lf 13503516619794991923246)) (node (node (lf 11879587985) (lf 13893173320) (lf 11879587985) (lf 11879587985)) (lf 106114751783085) (lf 1777861) (lf 2056427)) (node (lf 118757994471560) (lf 12685041835) (lf 52232909938719) (lf 3326223)) (node (lf 88521223381137) (lf 106115691421857) (lf 9076870068535266164902) (lf 11543085063))) (node (node (node (lf 10268844169) (lf 13893009460) (lf 10268844169) (lf 10268844169)) (lf 11745468587) (lf 7315529805) (lf 17248919729)) (node (node (lf 29138736029715) (lf 16913129596) (lf 29138736029715) (lf 29138736029715)) (lf 3557187619) (lf 9076770979996205891734) (lf 69827243663423)) (node (lf 17594132365324) (lf 16980091053) (lf 6510215200) (lf 3227943)) (node (lf 3422871587) (lf 680003) (lf 1908937) (lf 1695879)))) (node (node (node (node (lf 1106053) (lf 109961363914776) (lf 1106053) (lf 1106053)) (lf 15369281699) (lf 98530627489893313900199942) (lf 59930565189677)) (node (node (lf 647215) (lf 13087801408) (lf 647215) (lf 647215)) (lf 8707709976289488486564) (lf 1695943) (lf 2023603)) (node (lf 87421443301523) (lf 103366241173668) (lf 1794203) (lf 17249050849)) (node (lf 12819112095) (lf 11732696719620923834398) (lf 1876069) (lf 3244363))) (node (node (node (lf 4630683653) (lf 10469629980) (lf 4630683653) (lf 4630683653)) (lf 56628540203047) (lf 128107668906183) (lf 15906676909)) (node (node (lf 3288473609) (lf 14362894422) (lf 3288473609) (lf 3288473609)) (lf 11745452199) (lf 1728595) (lf 8523849851)) (node (lf 17593863946260) (lf 105015642742935) (lf 1679517) (lf 3211529)) (node (lf 35736342732817) (lf 140200551833775) (lf 495453140528414790) (lf 3211631))) (node (node (node (lf 1630343) (lf 117659287601196) (lf 1630343) (lf 1630343)) (lf 11879620745) (lf 12175328519692063703106) (lf 16040943791)) (node (node (lf 1204243) (lf 126457259802696) (lf 1204243) (lf 1204243)) (lf 12953460909) (lf 47834326425623) (lf 8389607532)) (node (lf 87421711769747) (lf 1126004373065187482) (lf 123710025195735) (lf 3277077)) (node (lf 123708011454621) (lf 141300197728433) (lf 57731273498697) (lf 12214255623))) (node (node (node (lf 7379382255801213173892) (lf 126455917625396) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11745452195) (lf 486432745389064204) (lf 1153052362330144976)) (node (node (lf 29138736029701) (lf 125358687682646) (lf 29138736029701) (lf 29138736029701)) (lf 12282405043) (lf 14564384969) (lf 69827176546366)) (node (lf 10805813389) (lf 106115557073053) (lf 141302345490593) (lf 3178801)) (node (lf 11476983971) (lf 1728707) (lf 8255283307) (lf 15033491552)))) (node (node (node (node (lf 1204359) (lf 123155503644696) (lf 1204359) (lf 1204359)) (lf 11611185285) (lf 7896134315035445444742) (lf 59930162339885)) (node (node (lf 1433745) (lf 117660629778496) (lf 1433745) (lf 1433745)) (lf 8707709976289488437388) (lf 53331750395977) (lf 1859795)) (node (lf 118208171548823) (lf 12617949348) (lf 14698569883) (lf 1157564759124213952)) (node (lf 14966579355) (lf 12953575583) (lf 486445941139456036) (lf 3178833))) (node (node (node (lf 11074117765) (lf 125354795368476) (lf 11074117765) (lf 11074117765)) (lf 12282290339) (lf 8560262138234951729288) (lf 139104127590605)) (node (node (lf 5436219409) (lf 15302418532) (lf 5436219409) (lf 5436219409)) (lf 16040452263) (lf 1761491) (lf 8523833435)) (node (lf 88520954929289) (lf 855784546461073558) (lf 1826911) (lf 3178765)) (node (lf 53328528744465) (lf 35738356162593) (lf 495452590436827174) (lf 3342703))) (node (node (node (lf 9739988966106397196292) (lf 138550008840236) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 127555161342116) (lf 1794255) (lf 140203773485231)) (node (node (lf 5570207763) (lf 14362992726) (lf 5570207763) (lf 5570207763)) (lf 12953460909) (lf 51682885550102) (lf 141304224768237)) (node (lf 10671579283) (lf 12953559221) (lf 140202699612375) (lf 3277079)) (node (lf 123708011454609) (lf 1153027620231151792) (lf 128108608659657) (lf 548871))) (node (node (node (lf 86321394720901) (lf 12214362166) (lf 86321394720901) (lf 86321394720901)) (lf 1417261) (lf 14027432077) (lf 1153052362061512880)) (node (node (lf 10182836931262867980292) (lf 125359358771296) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1499315) (lf 119311441666201) (lf 140204578824415)) (node (lf 2214846487) (lf 139100905971885) (lf 1859683) (lf 3211583)) (node (lf 1351717) (lf 55530236715013) (lf 7449960491) (lf 15436144742)))) (node (node (node (node (lf 1597603) (lf 139648178307096) (lf 1597603) (lf 1597603)) (lf 15369281669) (lf 44535120453701) (lf 15906726117)) (node (node (lf 1433759) (lf 138551351017536) (lf 1433759) (lf 1433759)) (lf 4228243499) (lf 12396644407632502292496) (lf 17114783975)) (node (lf 118209782210711) (lf 30239992635415) (lf 2072795) (lf 3227907)) (node (lf 1318945) (lf 140200686117047) (lf 1044961022799544484) (lf 3277139))) (node (node (node (lf 1105927) (lf 98967589650476) (lf 1105927) (lf 1105927)) (lf 15503646887) (lf 630851) (lf 1957999)) (node (node (lf 14026940557) (lf 16913031292) (lf 14026940557) (lf 14026940557)) (lf 35737416622125) (lf 14430134419) (lf 2072827)) (node (lf 972865490711134344) (lf 1107989974220062870) (lf 69825498701911) (lf 3211535)) (node (lf 106113677910173) (lf 35738289045536) (lf 9076870068535266394310) (lf 10200743943))) (node (node (node (lf 110510650499205) (lf 12080144436) (lf 110510650499205) (lf 110510650499205)) (lf 127555161325704) (lf 1925339) (lf 17248936169)) (node (node (lf 3025491222364862709779) (lf 15302516836) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1450129) (lf 122609976533143) (lf 17249050813)) (node (lf 1286173) (lf 12685058221) (lf 1843297) (lf 3178789)) (node (lf 2617548835) (lf 1153027620096835744) (lf 15638257865) (lf 13422362631))) (node (node (node (lf 95118293049477) (lf 13893025846) (lf 95118293049477) (lf 95118293049477)) (lf 216197523944275980) (lf 1941709) (lf 1007667)) (node (node (lf 30238650343447) (lf 126459138850916) (lf 30238650343447) (lf 30238650343447)) (lf 1466515) (lf 123709622395033) (lf 9445881521099197104318)) (node (lf 4228112411) (lf 35738356211759) (lf 6913024035) (lf 3178821)) (node (lf 29140078338053) (lf 15369576645) (lf 15906726059) (lf 17046757502))))) (node (node (node (node (node (lf 286739) (lf 105563317338136) (lf 286739) (lf 286739)) (lf 10773348923200854310916) (lf 8412634141899923931268) (lf 9224444023324234498218)) (node (node (lf 253959) (lf 138550679928886) (lf 253959) (lf 253959)) (lf 103915460059301) (lf 778319) (lf 2056439)) (node (node (lf 84022336846697872777953286) (lf 139654889193596) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 29140413874196) (lf 1827035) (lf 17249067233)) (node (lf 3468267126628559306774) (lf 69823216672815) (lf 15504007331) (lf 3342663))) (node (node (node (lf 4630585349) (lf 10469531676) (lf 4630585349) (lf 4630585349)) (lf 8412526040113556504708) (lf 468418346611146760) (lf 139104127639725)) (node (node (lf 2214731789) (lf 1597519) (lf 2214731789) (lf 2214731789)) (lf 11879702695) (lf 14027399313) (lf 16577650871)) (node (lf 18143619768341) (lf 34088551759894) (lf 1843357) (lf 3326211)) (node (lf 53330676293663) (lf 17114325175) (lf 61029808365639) (lf 3342687))) (node (node (node (lf 1122439) (lf 109962706092076) (lf 1122439) (lf 1122439)) (lf 15637733541) (lf 745539) (lf 13503584176538449985582)) (node (node (lf 14027071633) (lf 117661166649416) (lf 14027071633) (lf 14027071633)) (lf 12953460911) (lf 14497235140) (lf 2056411)) (node (lf 1269787) (lf 12819194011) (lf 69825364418591) (lf 3178773)) (node (lf 106113677893785) (lf 141300197744829) (lf 9076870067985174806694) (lf 11543830572))) (node (node (node (lf 110511187435657) (lf 117659824472116) (lf 110511187435657) (lf 110511187435657)) (lf 11611234467) (lf 5436448781) (lf 17248886993)) (node (node (lf 29139004465171) (lf 17046683727) (lf 29139004465171) (lf 29139004465171)) (lf 3557187603) (lf 9076798002144061472918) (lf 69827243532351)) (node (lf 88521223397517) (lf 16980091037) (lf 15101321425) (lf 3309863)) (node (lf 11208532131) (lf 811075) (lf 1925227) (lf 14362001415)))) (node (node (node (node (lf 1204357) (lf 10201194520) (lf 1204357) (lf 1204357)) (lf 99517413499043) (lf 98531217785703672605851654) (lf 68726792478765)) (node (node (lf 9961593105864873607174) (lf 109964048269376) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707655931444491223180) (lf 1827023) (lf 2056419)) (node (lf 100615582834835) (lf 12617949362) (lf 14967070931) (lf 17249050817)) (node (lf 14966595743) (lf 11732696719070564040734) (lf 59930430971941) (lf 3260747))) (node (node (node (lf 4630814725) (lf 13892812828) (lf 4630814725) (lf 4630814725)) (lf 10846928735012479320070) (lf 8560262142083443769540) (lf 16980484301)) (node (node (lf 5435957257) (lf 15033172035) (lf 5435957257) (lf 5435957257)) (lf 12819226795) (lf 6107619411) (lf 8389615723)) (node (lf 13745371906056) (lf 135802505322663) (lf 2072733) (lf 3227913)) (node (lf 53328528777233) (lf 140200551833759) (lf 495453140528414758) (lf 3244399))) (node (node (node (lf 1122313) (lf 123156845821996) (lf 1122313) (lf 1122313)) (lf 15637815461) (lf 1695949) (lf 17114718439)) (node (node (lf 1543675923) (lf 138551887888456) (lf 1543675923) (lf 1543675923)) (lf 11879686289) (lf 51682885648454) (lf 1024122)) (node (lf 10671595675) (lf 1126004373065121946) (lf 140202833862875) (lf 3326229)) (node (lf 106113677861009) (lf 141300197728417) (lf 7047274569) (lf 12214919222))) (node (node (node (lf 42334217805837) (lf 138550545711156) (lf 42334217805837) (lf 42334217805837)) (lf 15772016811) (lf 14027432133) (lf 1153052362330144944)) (node (node (lf 29139004465157) (lf 126458199326806) (lf 29139004465157) (lf 29139004465157)) (lf 1482931) (lf 14564384921) (lf 69827176415294)) (node (lf 12684894365) (lf 139101174472877) (lf 17248821457) (lf 3244337)) (node (lf 12013887651) (lf 1859779) (lf 7315742763) (lf 15301640199)))) (node (node (node (node (lf 1335431) (lf 125354526933016) (lf 1335431) (lf 1335431)) (lf 15369347237) (lf 8486430125394151096454) (lf 68726792233005)) (node (node (lf 1695889) (lf 123158187999296) (lf 1695889) (lf 1695889)) (lf 3288719399) (lf 53331750395921) (lf 1859763)) (node (lf 118209782161559) (lf 1499191) (lf 16846119067) (lf 3162371)) (node (lf 12819095703) (lf 17114341567) (lf 468429893160960036) (lf 3211601))) (node (node (node (lf 13221601413) (lf 126454307012636) (lf 13221601413) (lf 13221601413)) (lf 15503515811) (lf 8560262142083443769480) (lf 139104127590573)) (node (node (lf 2951695242168969035784) (lf 15435874371) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 16040583343) (lf 1794259) (lf 17114833147)) (node (lf 119307817394327) (lf 1107989974220161190) (lf 53332690034775) (lf 3195149)) (node (lf 53330676293657) (lf 35738289045536) (lf 131407143526599) (lf 3252619))) (node (node (node (lf 9740205138888510980100) (lf 139649520484396) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1044931881714614408) (lf 1925327) (lf 9372022478413690945710)) (node (node (lf 3422740499) (lf 15033172047) (lf 3422740499) (lf 3422740499)) (lf 11879686289) (lf 122610110881991) (lf 16980599021)) (node (lf 120407194820755) (lf 12953559213) (lf 140202699579551) (lf 3326231)) (node (lf 8264866511433774596240) (lf 1153027620231151776) (lf 15638257893) (lf 1597447))) (node (node (node (lf 95117487743109) (lf 13087719478) (lf 95117487743109) (lf 95117487743109)) (lf 26941055082509) (lf 1679557) (lf 1153051262549885104)) (node (node (lf 1237015) (lf 126458870415456) (lf 1237015) (lf 1237015)) (lf 12282388643) (lf 15101272265) (lf 9445881521099734106334)) (node (lf 4228128799) (lf 139100905971869) (lf 6913040483) (lf 3244351)) (node (lf 29140078338083) (lf 11953832472922519257092) (lf 4501501009324950700074) (lf 16912449543)))) (node (node (node (node (lf 873787397950718084) (lf 94568469331996) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517413499013) (lf 44535120437257) (lf 16980484331)) (node (node (lf 1695903) (lf 139650862661696) (lf 1695903) (lf 1695903)) (lf 4228243495) (lf 15101206733) (lf 17114783959)) (node (lf 6715326495144419672198) (lf 34638307581975) (lf 1794205) (lf 3252619)) (node (lf 35736342749213) (lf 140200686117039) (lf 1062975421309026468) (lf 3342675))) (node (node (node (lf 73735) (lf 100067101294636) (lf 73735) (lf 73735)) (lf 127005875298467) (lf 745549) (lf 69826438324327)) (node (node (lf 10805715081) (lf 17046683715) (lf 10805715081) (lf 10805715081)) (lf 35737416605713) (lf 14698569875) (lf 17114816747)) (node (lf 118757994471574) (lf 9076653868811560468630) (lf 53332690001951) (lf 3244303)) (node (lf 106113677910169) (lf 35738289045536) (lf 9076870068535266394278) (lf 10201653272))) (node (node (node (lf 10268778629) (lf 13087703092) (lf 10268778629) (lf 10268778629)) (lf 1400875) (lf 1053962173398220994) (lf 16040927409)) (node (node (lf 10403111059) (lf 15435874383) (lf 10403111059) (lf 10403111059)) (lf 12953460881) (lf 9076798002144061571270) (lf 16980484285)) (node (lf 144131132739452940) (lf 12685058205) (lf 6510329936) (lf 3195173)) (node (lf 3422855203) (lf 1597507) (lf 15638241481) (lf 13422878792))) (node (node (node (lf 112711552966797) (lf 117659958689846) (lf 112711552966797) (lf 112711552966797)) (lf 486415151055323172) (lf 15906480269) (lf 811091)) (node (node (lf 47830836387863) (lf 138553766936676) (lf 47830836387863) (lf 47830836387863)) (lf 1482805) (lf 1008925627905540248) (lf 9445881518900173848766)) (node (lf 6375596059) (lf 35738356211743) (lf 15504023779) (lf 3227973)) (node (lf 55528894341157) (lf 13490495621) (lf 16040943843) (lf 85772107743256))))) (node (node (node (node (node (lf 548899) (lf 10201096216) (lf 548899) (lf 548899)) (lf 11611185315) (lf 1630279) (lf 1941613)) (node (node (lf 385031) (lf 139650191573046) (lf 385031) (lf 385031)) (lf 103915460010125) (lf 909391) (lf 2023651)) (node (lf 84023517438318590189256710) (lf 29140413874196) (lf 1794259) (lf 17249067201)) (node (lf 10805829787) (lf 69823216672799) (lf 15772442787) (lf 3162443))) (node (node (node (lf 2483134469) (lf 13087506460) (lf 2483134469) (lf 2483134469)) (lf 1368103) (lf 114912455614661) (lf 16980484325)) (node (node (lf 5435957261) (lf 1695939) (lf 5435957261) (lf 5435957261)) (lf 12819243183) (lf 15101206673) (lf 1144050110474928310)) (node (lf 13745439023113) (lf 105015642841255) (lf 16980385949) (lf 3350935)) (node (lf 35736342732825) (lf 17114325167) (lf 56631493189671) (lf 3309933))) (node (node (node (lf 1237127) (lf 11543371820) (lf 1237127) (lf 1237127)) (lf 11879637129) (lf 876611) (lf 16040943847)) (node (node (lf 14027202705) (lf 123158724870216) (lf 14027202705) (lf 14027202705)) (lf 1450159) (lf 1761367) (lf 2072701)) (node (lf 1270064574955225115) (lf 855787295240175770) (lf 105785658228184424664121374) (lf 3195157)) (node (lf 123705863938201) (lf 141300197744817) (lf 1908841) (lf 12080021511))) (node (node (node (lf 13490069641) (lf 123157382692916) (lf 13490069641) (lf 13490069641)) (lf 129204227498147) (lf 7315497029) (lf 17248886961)) (node (node (lf 15944596496389) (lf 17047347326) (lf 15944596496389) (lf 15944596496389)) (lf 3691405347) (lf 9076798001593970114710) (lf 69826438225983)) (node (lf 10805813403) (lf 106115557138605) (lf 17248821471) (lf 3326247)) (node (lf 11476967587) (lf 1614019) (lf 7449976939) (lf 14362402902)))) (node (node (node (node (lf 1335429) (lf 13892780056) (lf 1335429) (lf 1335429)) (lf 125906229436579) (lf 98531217821735768159698950) (lf 68726792429645)) (node (node (lf 1187975) (lf 12885549120) (lf 1187975) (lf 1187975)) (lf 8707709976289488486540) (lf 1958095) (lf 2056403)) (node (lf 118207768879251) (lf 12148162724) (lf 16846151899) (lf 141304224555201)) (node (lf 10671579287) (lf 12953575607) (lf 59930162274341) (lf 3293515))) (node (node (node (lf 11074084997) (lf 117658213859356) (lf 11074084997) (lf 11074084997)) (lf 10847144907794593103878) (lf 7969930299079227113608) (lf 16980484269)) (node (node (lf 3288604689) (lf 15033983072) (lf 3288604689) (lf 3288604689)) (lf 16040452267) (lf 5839151123) (lf 8389615707)) (node (lf 17593863946248) (lf 135802505322647) (lf 16980222109) (lf 3293449)) (node (lf 53330676293661) (lf 9371810785588483047582) (lf 468430992672604198) (lf 3285391))) (node (node (node (lf 40133852209157) (lf 125355869110316) (lf 40133852209157) (lf 40133852209157)) (lf 15637717129) (lf 1794253) (lf 17114718383)) (node (node (lf 1812111379) (lf 139651399532616) (lf 1812111379) (lf 1812111379)) (lf 1450157) (lf 51682885648406) (lf 8389607532)) (node (lf 10537361555) (lf 1126003272882405530) (lf 140202833862871) (lf 3211543)) (node (lf 123705863905425) (lf 141300197630113) (lf 7047258185) (lf 12885426183))) (node (node (node (lf 9887797112474236461060) (lf 139650057355316) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 15771984035) (lf 1712333) (lf 1071986469257216176)) (node (node (lf 10182728842672787832836) (lf 138552827412566) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12148170915) (lf 123709622509769) (lf 69826371108926)) (node (lf 846764701413228684) (lf 139101174472861) (lf 17248821409) (lf 3309873)) (node (lf 15235113123) (lf 1613893) (lf 7449960547) (lf 15301927012)))) (node (node (node (node (lf 1335443) (lf 126454038577176) (lf 1335443) (lf 1335443)) (lf 12148056197) (lf 8486466157489704943750) (lf 13429720636300764741676)) (node (node (lf 1302663) (lf 125357211287616) (lf 1302663) (lf 1302663)) (lf 4228259887) (lf 53331750363153) (lf 1728691)) (node (lf 100615985488019) (lf 34638307680295) (lf 1843419) (lf 3187075)) (node (lf 14966579351) (lf 106115691372719) (lf 1062977070778040516) (lf 3293521))) (node (node (node (lf 13221798021) (lf 138548935098396) (lf 13221798021) (lf 13221798021)) (lf 12282355879) (lf 8560262142083443753096) (lf 130307497500845)) (node (node (lf 9731940489) (lf 15436636262) (lf 9731940489) (lf 9731940489)) (lf 8781505959783715651750) (lf 1728659) (lf 16980599019)) (node (lf 119307280507017) (lf 1107989974220161174) (lf 69825498701915) (lf 3244301)) (node (lf 53330676293649) (lf 4362584112) (lf 127008828350631) (lf 3187075))) (node (node (node (lf 84122371432581) (lf 100067638165556) (lf 84122371432581) (lf 84122371432581)) (lf 127554490237064) (lf 1794243) (lf 16040960233)) (node (node (lf 5570224147) (lf 15034081376) (lf 5570224147) (lf 5570224147)) (lf 12953460881) (lf 122610110881943) (lf 17249050861)) (node (lf 14698111123) (lf 12953559197) (lf 8265145767599913156766) (lf 3195163)) (node (lf 8265006124671624773776) (lf 9445602264933595480224) (lf 15638257865) (lf 1105987))) (node (node (node (lf 95118293082253) (lf 109963377180726) (lf 95118293082253) (lf 95118293082253)) (lf 59926672416805) (lf 15906480325) (lf 1007715)) (node (node (lf 30238247673875) (lf 138553498501216) (lf 30238247673875) (lf 30238247673875)) (lf 12282388627) (lf 15101272217) (lf 9445881521099734106302)) (node (lf 6375612447) (lf 9298023808193998979228) (lf 7181475939) (lf 3277119)) (node (lf 55528357404707) (lf 11953940561512599404548) (lf 16040960235) (lf 16912539772)))) (node (node (node (node (lf 1089541) (lf 98966515908636) (lf 1089541) (lf 1089541)) (lf 125906229502117) (lf 468418346611163204) (lf 15906726061)) (node (node (lf 1695919) (lf 13422362691) (lf 1695919) (lf 1695919)) (lf 7449468967) (lf 14027432081) (lf 17114783927)) (node (lf 7895918115861830975622) (lf 34088551858214) (lf 16980336797) (lf 3260675)) (node (lf 53328528793629) (lf 140200686117023) (lf 1062977070777794724) (lf 3211615))) (node (node (node (lf 188423) (lf 105564659515436) (lf 188423) (lf 188423)) (lf 8486322024707295297670) (lf 876621) (lf 61030076833839)) (node (node (lf 11879456905) (lf 17047249022) (lf 11879456905) (lf 11879456905)) (lf 1369121227842879504) (lf 1777875) (lf 17114816731)) (node (lf 118757524684936) (lf 12819341483) (lf 69825498701855) (lf 3260687)) (node (lf 123705863954585) (lf 4362469408) (lf 8781695141208057757862) (lf 10469212167))) (node (node (node (lf 110511187370117) (lf 109963242962996) (lf 110511187370117) (lf 110511187370117)) (lf 1342130966160039970) (lf 1679437) (lf 17248936113)) (node (node (lf 945853788618670227) (lf 15436734566) (lf 945853788618670227) (lf 945853788618670227)) (lf 1466419) (lf 8191327264458147414166) (lf 1153060609606910140)) (node (lf 17594132414484) (lf 16980091061) (lf 6510329888) (lf 3227941)) (node (lf 6644080675) (lf 565315) (lf 1908965) (lf 1695751))) (node (node (node (lf 918820095555379332) (lf 123157516910646) (lf 918820095555379332) (lf 918820095555379332)) (lf 486415151055323148) (lf 1695823) (lf 811059)) (node (node (lf 47832447000599) (lf 139653278580836) (lf 47832447000599) (lf 47832447000599)) (lf 29140480991253) (lf 1794139) (lf 9408965512754617893054)) (node (lf 4228112407) (lf 69823350956087) (lf 15772459235) (lf 3211591)) (node (lf 55528357404677) (lf 125907571875973) (lf 16846282987) (lf 94568200896536))))))
set_option maxRecDepth 524288 in
private def p2471839 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2944046473f8f5e1cfa57cc31d09a10d363268a3515550d1e1a68691068d2bde03b816e95eb18c43384add86f22ac43fd89b295ab2b5456e4af38426096a578c35515df0e541eb4aed8bae19343394aeb83360f5a574c6490c3e19c2573c04d08692b961bc892c93bb08544ee49ef866e0cd408889ee95c707cc570c5df0b3d2b7e11b833495bb19cc33a847b0bee1172283c5070a0a137256dc06902852b661cc839701412b5e1ab882095ab0f9c1f4842c95a70eac1d680a095a3102426846fd80c6032237dc6fd0d0a1bea567c5df159b186c565c57f0b312b2624784890ce52b1e50c8300958b1aac3664ac38afa2aaa560c2d907b12afe50c8302957b15f42bf8654957718041384ab9840e09941444ab784ca07c255ac2db00ce0962559c4ad0a6a1332558c6ab0dd92abe3db871500111df63da877c955b01a412c472d8f6a1cb2555c69b0c9a16ea554c69b0b0a1a62553c4e309ca12e42ac47918f22112a552c2ed06b60c42551c2e106452a860748302953f125c21149ab86720cdc15889aa953b0bb41874a9b8c0219ba54cc33304860c3a54bc6c314b12a56175830e95270c3c34b84c495231a1419a4a8f8af215ec4934a8d81f603dc38e4a8b81fe0c82544c4090b5d2a1e0d485628e771cec0464a858aea16aa541c37506192a061f7842094ff043c06f4a7d835e0efa53dc373122d29e610c830a94ef17442cc4a7583e60c3a3c5c78b089529ce0d383b894e315d42c84a6f822a138a536c379066929ae10a859894d3046419c4a67822a0cda532c19b077d04ce09982508f1b08cc19a472188961c843c64a6380fa0a4a148c36304d20a424acc1bf12b1298608a833894bf17541294a5d807e01041914a5b8b2619dc36549f78dbe11d44fb4a5985e60e3c1a54a578a16056252ac1cd05ae0f624c8c3531321294e046838d14a31cfc3d787768e8b002407787150f6e1d12527c57d07f6174c2cd4a4d8436100c2cd4a4b8d6a1944524c3950ded291e324861d0cd5291632385830b75290e2a584b909b929060cd83b8947f0b1c0504a3d8c3628ee2bf85969473017c1fe8432946f193411d85bc946b1a3437b4a338bc619d24d2c2dd134928c625385708f0f030c15480a08e2f1c5c3c3844a945f15d42c94a2d8f721c62515c4170bb6104a514c6ab0d95289e0ed822c944b179c2f7859094471084056841e944315d42d64a1f8cf61bb250ec64f058e19ca50dc2b30552096250cc67b0d99285e50680a1142b05341d1834a941b098c5064a1387f6165a508c14f1319283e3c4844a941b0e841a44a0b85d60c32504c69f066d24ae1d3892a940f189c44b4a058a9e1a7437c4a0384ca0d3a4ffc37906fe27fc1a54a01838e04ea4ffc6bb0d8224124fec2f3029a0e8c4e349b3872226ca4fdc53b0dd927960c3834b069e062c4f249f9858202822f6c3a5066d0a0611b83a10665097e13d82810bda097a4fbc6b70d7211724fac39d073e02824f9c25903ca096a4f8c38f066d27be11b80a093db008418449eb858e09624f4c2cf042a096a4f3c3790695279615680a093c7082c12b49e18afa165a4efc6350b3127762be859a93b7189c2cc49d981560efa4ebc21113ab0b3c12d49d38476095a4e8c6c106a1273e20886a109c5273635589cb8c221b2a4e4c6870b31271e19b89c58d0a0d2a4e1c9b9112d27061fd859a937f08cc17a8338937b08cc12849bb87361a7c37b49b98aea17242ca49b7803a0f9c1f48432936b0bac185447d85120a2c23e807e93670e4c05049a9846e26a41cb89b18d160cea4d7c23305ea0cca4d6c2a71357062c05049a9872e0cca4d3c2c5046e09624d2c2c50141268e12d825903ca08924d0c2090615267e1ca834a933b074409d499b8d2613124ccc69d09c11d5e3dc8756932f0b3c16c883e932b15d42ca47698f721da24c9c211109d2646176830a931f08642cf498d896e037a48ac8a10fba24524c5c2190625262644b81d111e5261e16c866c930b1774434498389f204fa4c0c2d90ce525fe0c9815892fb1a2c186497b811a112c39d87b90f1125e61f784c492ef0dfc1db49758966138a4b9c2f1061925c60d7855e92df1aec34c496d8afa17542de496b831e037408e49698a76133a4b3c53b0abd25960d383be92c712cc27049618c560b5414980bb0ce9257e25984dc92bb089c129495b860207cc12d4959839e0282492c39b1249255e16c81bd07b12556026812e92a7023402a87390f6e1ca24a8c5ad0cfe0c8a4a7c6070da1253603b82928e871e14393c08d0e4e1d0a4a5c5df119125260f98300928f07f4180494583d608fa4a1c22704a925061678252927f181c367493d85b2094a492c39f05b20284031892492770b6c0318258927306d41dc493784320c3a25ec4bd0d3124d60d783b89267177c16d825b018219d20f4c1e90b111c76004808d0e321ee439d471b80121c7438d493185c20c02497c2e1060524b607a832092570ea4050492985c20c12493c00908961c6c3da878a924b096412d81e5047d248e15c83b69243129c16d86728e4b00243938724923f030412a491d859e19b248dc08d057e1ce43db876a92330d8c36f491784220c2a48ac209042e0072489c5d904760962488c1e704e2116622c801c921f19fc18f490d81fe1342485c1030a7a0df4484c4cf0d020c82483c5350abd) (q (ReplayFast.packedGroup 6 0x112e22587a6975723cc38288fe9753077c3414a09873628225d3c481090a15725d2c2f110852e8e52e87ca9743236445887ed12f52e7e25c869896e70f6c5b983d4973b06c4391446984fa09ec234806e973701ec01c4b9983420ee25cbc8e30036004400c885c972b14cc3764b638c4e2d8a5c9c62d16bd2d8e46d862d003600445b14b918c4e21a25c7c627109d2e3631388328d731adc35c8b6097170e1c1c2873a971305fc0954b878d661bb25c2c03f007a04ba5c1c7010e1623e25c0c3eb07da1a625bfc481090a15825bec70d0e0222725bdc74f02112de60ba81770dd92dde24384850dd12dd61f183e50d052dce1cc89a48f2f1e5c3b24b5f91222d7a5acc01116b12dc601f803d02591c5e1c083830e45126624c87170f252d864318b6096df06d40d3883096db21ec00d80110032210a5b5c49709262d9a3c0c7230f0210325b4c5750b5d2d9e29b853f12f52d96424862d16b700445ad4b6380321ed25b0c01b003200443ea4b5f80360064008882696bb0bbc42e4b5b8032006c3d44b59803600643db4b578a661be23a1c4830e86103a328c69b0ca216ea5aac36100ee0a225a9c8ad11aa1fa438e4afd844e2bf41914b5186c225325a7c6510b0618125a6c3dd0f361c725a5c2f304ca081c11981f10d0e0ce419a81110742028403182cd04a12d260868a0f02720a0403180a0968f0b2c1e84b4584ca2cb400d4b1585f62c5400c4b4389be13843508414968315fc34c49d185e60e944e84b3f85f60be422b4b3d80ca12940644af185c60b9438d4aef8d8a22ec1a54a2b8d820d224cfc6c1133d0b0e1aa82c305a227924e2c68b1389285e17d898c941f0bec25b810b02a6037a4f2c9b3014205341a3494585f20d3a492c68f098922fe17083208b870b8418f45bf8b7e1a1c2e148bb82ae115a45bc26304ca1e7405048b3806a01fa457caaf0e361d6c3c5860f040922ae44882690022224413282690032209a453c39d124922963838aee91430d8450b4875812e279200ec7eb003921763fb887490131ef440448438f9a2172413c7d110851f563e488268f831f9c3ea47b98fe61ee23dbc7c10f6d1ed63f787b48f5f1fec3d747a98f8a1ea23d1c7dd0f45222e2458a2a88bb1f8c22e479b8fc21e6a3bcc03b0ef10fa602583e887bb1f5c1ee47d98092251220bc48b082d104e2458412882b122c20a479d8fc61e72207c483081d1036241840c8817120c205440f87c2103a206c3e10819102e1f0840a88bb1f6422e401b80361172008c01108b9006600c845c803b22bc00e487591760072404c8090039217643a801c9087222c00e482790ba00723eac8ab00391ee645b801c8f6f209c00e47b5916600723d7c8bf00391ea6421801c8f47228400e479d914e00723cdc8a500391de63ea801c88af115c00e43e987d200721eec3dd00390fae1f5801c87cf0f9c00e43ed87da00723b8c7790ee11d9e3bc87668eab1de43aa474d8ef21d32398c7790e61112e3d1844a811b1e8c04640098f4600223cbc7a30f2d1cbe3d1872e8f071e8c3c1471f8f5e1c7a258c7b509611d8e3da87628ebf1ed43af47518f6a1d423a4c7b50e911e063da87808f331ee450747198f721c623a3c7b90e8d1cd63dc87348e731edc39c478f8f6e1ea2258c79909611d063ce84b08e7b1e6c258444b8f1e112a046c74101191ce639c808c8e471cf404640098e46002238fc71f00112bbe5788aee95ab2b2456a4a8d807e2a32525c69b1495285e1798a16960b0b4c5824789890e1e22547c3e5151d27de1f389f693cb02744f24953807a254a4e3c2f3138d2bc61698af0956b178c55a4a3989f228e2513c03d144d0a463128290948f1c045234a2f8b9228ba515c3e9145528361798a0c85030bcc14049e98bbe27a2116c0410459041601f8104845f010411744b187c612c2322c4870c89126624084988c87121c3214549890a15222a3c4850a8d0fde1ef83f687eb0f7c1fa4055807a0152029c03d00a5103e021840e881b010c206440b8086102a24dc4810935042601f8108820f00fc0834abd891e2af2528c3a514a11e1e247878680d7011403544a9891212a208fc047023d04860238120823b011c08e49458556251211fc049047d15662468558880b0f9c20241e987da07a22c4c3ed0b11155e2468556882f0fa420b441387d2104a32ac48f0ca910561f4841495770abc55d496b808e25aa59dc39b0e0e0f62516c6a1082216ea39fc73f01191d3e0048a2d0e9d2bc63838af094a31a7c36086fe871329441c44b398d0e167238cc71900112cde31d85ac935b14cc37f40c3818626b259ac631051d2cce33f85929663046419b47158012081438a87b70eb527e616a89f8965f09941a44b2d8d860d22595c2cd01411e2622586430f121ee43d54b2980ba0502593c6a502360cda592c6910df1142628485050df12c8e34883349643007c38d4b1f822a137a58ec0a116230bcc5884b1b85e62c661b08b14962f0bcc58ac6c304d20d22589c6490ded2c46023804906652c3e315859e95df0d5c5828aee961b018c09c4b0b8bbe19d2584c5df11b52c1e2a2854112f52c16360839506ae0b2438389a5029a0d1c1a5868b05f22aec37b4b038bbe094a580c1f312612bfe31582150b3d139632886f689bf137c34484e48ebb1ee43ae4afd81ea04f257dc38b14a3) (ReplayFast.packedGroup 6 0x2dae2428b6a97ff12145ff4c19890a30625e0c03f17812f0e2428bc2960f12145834b4d8ef22d325b3c48516cd32460098c9094d717445354c6587be31925eac36117a92f261f18bc8975f20ac5d74b4585f22d124d5ccbd135526c62ea89b0995b17846564b25875a2c92623c631188d0d3634d834c94971c0c52542ad8d8a0ab2659c5e1196532663838c9899771a7c65d4a6f8d4a29ba53bc57d14ed25361b5894c8e87010c3a14a7f897629fa5b2c62f16c921d6048887494d31a945344cd78d4a335a516c5d71459312e3138c4a971f18bc5c74b4f8d7a2d3a328c5830ca12d6e4248b5a99031b0c64048b388f222ca445c04b1115105e0258416882b012c20a45cb91ce00442e542a584b60a9411f4d01842e0c3a090cc61024133fe134834e99fb03fc5f34cfb859e19ba67cc6790d9533de28b852100352bbe1f982010b29172e473801b00321eba142c5750b96164a064c075001a00bc1428283069603240b38158855b055c17d8017001a116c57782ad069d33d62048bf597ea1342679c23b0d462f8a678c38f19df0bcc19a4ced8d4a2a5a51dc3fb0bc228ea5f1c5d517c533ae35b86210dbd33a64d38237058a33a401782528827012c2094ce9812601ac4d34ce795b22c9c0504ce5817e01ac12b4ce385e608dc1d0833499c31a5c26e4cdf85ae337602c825a99b70f4c1ea82c5188933662c282350b792da62e58b6899af12ec08c84e699ab125c0db856299a7125c2b04a898b9615d45444cd1842e2a52212c4970849333e1f883f3124d333629d89fb0cf21332665c339032a0cd2664c66d0ce611c406284a8998f1b041d286f6998b12dc6618697061d330e104821707d53306526857f0a5614740084cbf898a11d42024cbd808e012419c4cbb846e0eac19a4cb984a600bc12c4cb7859a0164579478d85ea1e32651cbb309a132360fa871a952f037464649e585e60e3c1ab8337066a08dc1198ca305960b5c05089e5031e2a5c1384cb5870219043754cb380c232c610d825a995f181c5144cad84322702655c209042e1eba4d0c2ef134132a61ae830c994f1aec176835f0695329610b831299470d5c62283d099431dc43c842ad855a09c264fc4910ab932761c783d299370e6c19a83d9046e311264cc39d0c9e1bda64bc53f0dd9324617b8ad919213256178882686e30dc41894c9199220282649c48f091a1bd2648c117066d323e033825a991b063c08f442b8b7a10ac2e24c8b81d6013c0984c898a9a1afc37c4c8785ea08f419c4c8584d607c25acc2f507d102fe12980bf04ad29a617b8a68936315f410d820b07d21702416c82d16b10cce4d883329907102429d85ab0cee1ba2640c6bb0d8a2e5a158c2ad056207c25cfc6bf0d3a2e7a63fc6ad0c121b2a63ec61118f707f46094c7985c2251a63bc5370abd31d63c5873d0d621a0a19dc2d7058a2b640508111067531ce086898298e3045435284ed12e931be55f81f9040203944574c6d81d22afa635c1fd18d31844633c3010cf61b2a632caaf0ef60fd24a1c5e31285318e088814098c3050c0c4813e98bf0a5c2b1855f0166060c3914c5d85320a542d64c5b84761a8c19a4c5980d2096a62bc1f904022bc438c8c5581ca0c0a629c30118a319fc2ca4c4f83f21c6a626c1fd057d312e2e889e0988b07246224a2d8c8e160c5164c498c8e160c2de4c47859e298a622c1bb014129ae2be862b14d5310e01283f6958717445614c238d9a1b44356861518453106326869b0dea066437b40a9815a02a42b04c3f85c22a8261ec5e30ce530ee0338430987307d460a4c3783b60c02619c37b06fa30ca61ac6ad0c1a1b2a619c7390ed61b3436886ad0d5e25ec30a82be98631e2c0ed871a985f06d41df4c2d8812134a615c79f0a8d30a607f840909a21a041914c278d021342612c0ff025d308e60f8c1c98431a242624c1f8d5e1b3260ec3b7077e2f741bd81b712f5306e0db83be983314f429a897a982f0c2418080eb15e1305639d87230e322bc4071830298272ccc1804b25831206345924c11818a10ba607c1f3061130361c0838312f5302e018803704ad30260d4855e980f089c2d84c05819a0412601c75102093006299895e97ff14ec29e8a52964b2c9419b4a358d3619343828a350b892a9e26f84e3154e1a5c0cc8b2697fb1ce4399806e97f71ac4359897a97f301342114b87970e25ea5fbc4cd17eb19f42d54bf38b061a625f8c3fd09890aa633a866b055219525f7c4090b552fb60e482d707b52fae35b86de97d307f41844be7835204aa4fbc6270dbe27dc346859697cb11d42cf4bdf861e2a4c17882ef17bd2f8e2be85c093b7177c4ed4be189f213125efc40307cd2f761be8bdb834a0ee25ecc19b028507ae15581ea97af08041824bd597a62174597c2f9165d2f4e17d814f069507ae0f58270947f0b6c51f4bd185c20dfc1904bcf84222a925e6c2eb066927c617989f0924b11d44924bcb8cf61baa5e4c4ad095e249a5e3c4910cdd2f1617a82f707cd2f0e3c585430e452f0607e80f90e392efe17382e90e312bd616a849f15e92ef61fd899b0b352eee2a7895e97731b0c38283a50d3e2c4a5dbc37f0dd92ed629d86e88bdf17bc3414427884e19aa4a6c2d112992ece33e85ae9763192435e86f4975f1efc412897a975b175c3d3c6a30b0a08f42de46178c2e))) (q (q (ReplayFast.packedGroup 6 0x123c16c8a510e25027e04a81ed0912123c337866b0e1a1c2c46b88910572027c617880e813f123c24481ed0cd61c04473870d11221c2c337844d0d76235c15c87df08fe027c22a83bf036e0edc1bc837f07021c5c43d876305e60d24167827103d6079c12b8069118621ec04f8455091e09c412581d90f4e1e344e4822d11be1a9446d86d916d1113646b88910572114c22a844d06ca29f4416448b8d4a299a04acbed11c6148c5f688e316120d8c69f8bed11c6235c584809510f61aec0f6845308aa113436f87010a5a239c416809d86fe24d204ac8e3091625dc431809503e602743ce8c71101d1e762298455089a14b469d882c813b2ccc47388d711a614ec22a8453089a157c0d7852d1059025646b8b3311ce0d8c17986bb03da1f8c4698b8706c61aec0f68453013a025422682930f3a01fc0068b6302b2279a3cec36303da0a2c13282930a761aec03d879d029e2f4c1bc89fb0cf2133c07a898c8fc712342458cd706c60bcc35d81ed0fc6114c04e809516c60de41a4834b116e056403d8293170f199c36f4b638fc6114c04e809508aa11341db83b9057206bc1458293105a01ec45b497791c62ccc4bb88e696671a7c649497791ae122c2468b330abe14ec4698cd712ee2a92599c2eb08a6115422681af195220b2584cb0911ae34fc5f688e310922ccc4318b87089a114c22a81af105a0dd418981f316c52e1e04f845507720de435d835f05da0d244d0827096c734fc5f688e3109207b445187df0912123c2f188c316c60ae415d82bd0ce21c042ec88e711be26e414284670c162d9c5c3855e9a830d7c1864b878fbe228c5b3847f076606945c34b6388a611542268a7d105a0dd45b14b3391ae171c45187df08fe12342478d4110f6177c46d81fd06020c2433d867f16661654309860b14a200ac4738af10f1614dc376871718370af460d4d41926207f45844d0381d604c4011830897db34fc5f68d0311ad087e10f8aa49a07340c56288e69a0707b4244848d091e1c1433886fb0572340a5f6cd3f17da35026a3c1b70e4d350647385c70bbe17642f188db11be230c6a0887b17ba31fc2ba88a30fbe11fc36886cd19aa183c357897b18ba30726a0c48d091e29425f6c55b1a7e1b1c1d881ed0912123c37087130ce2177c1678bed11b534fe0f68489091e224416c86710e0e1c34690c8e7158a238a66dc2131a412fb64e6884896c725cc18989a1042e1e725a2c21106252cae276895e92ef083410e879c8db3102446946d383e628ba0f6c1ed08a618bc4a78d108483033419141ed965609044bb884903da181c2298455129e238c5b187010da61b641138b45047634fc51788de968b239c448809f013a21ec1d7837f063e0b7c1a44ac9857a25ea4bbc70711ce1c3465788e28483212422a8489089a123c120889105b22fb433988db19b618e2120cb2b0c0e114c22a824111b62d8c68a85df1a810906424860708aa11342c58639159209044bb88629593239c649869b168925de0fe8a2f11be176411d8ac910f60ae44bb42418482336e2ec8b45968a237a120cac90482336c185848b013e123c34a82eb05de16ec11f4cdb84821a2c1854b3585c20dfc18f4b2b909211542268b3511c618e4595821910c607cc3038c6696571154226863911c62cac44885df0c0e336c6a0cd411591336e2ef8cda9657181c5958bec927b177c10c893c9a8b1e6415d82bd0e75350615c848d091e0edc51483790df6239a59acb3511be114c22a8b4516c5324e35a8701192534fe0f981fd136a218a5a2c607168a181c1af8d4310c52d162ba85c9168a34bc4314b4583fa164a0f6c453013e115469f862f16ca2d8c13881eb03da079c6a08b449a8707f45174d418c0e28bc0fe886306170d7c1854d3f8c0e1b444714d0386f20eda66dc66304a52fb62ef82d915912cae3838b2a968b237c59ac5d91a052cae51488e695730d5c5f689b319b52ade6658ce30141280e4fc8b348e9f1d3c6024945846a2ada153c265002a003c5018361054e2d141a3807d029a00544fc8ab885630a3c144860703e6164a153c01505620a9c4a28191165525161328015001e280c1b089450a56006a69ec2e115150ac61328015001e280c1b082f9040e2ae45aa807d0036161c4a282b10322028269dc0e9061134e623d86de9a6f146c2948b6c9a6b03b45784a0386c205443628b3f140528ae1ca8a2a9a670e441a34d318d223262697c2ed061934b63608c989a5719cc238866c9a5314cc1bc8ab09a4f0b641e84d2585b20f5a691c6490df5348603d8292974b0bbc5d24beb8dda0a843744b13811a1ec216ec3db07aa0b744fa426d8d7a2c4a0b3c1671a362fac3838ac5110d059e3e6887b188a059c0e48d21136609b41a34beb97d6221268dc2d907b52516361894497d71c3428f852f1a362fac5b64d218a5614745b64d1b88f6346a68fc26305113476362815106952cb62fd8b2c9a37147c30e8b6c9a33187436f41098e7e1d4c0844d178c1e1b4268ac6290c362e5a55bc2f90b0a081c55b4925924a3202689c36106953446318861f172d343e134861f0c8e1812686c6c30bf60d42685c6930b2d34264cd85969a0f0fec27c899a9693004c5a44b4b802a2d2a592c69f16490ab600982ac9a0b012402585be9a07122c24785be99371a7c64d4c5f96fe317a667c3df199d) (ReplayFast.packedGroup 6 0x22342e684091847133433c867d0dda308c2d74d8580ba36124d9cdd7050228444d983a30141376610d89da8af329b42bc84f91bbe03d408a8dd91bcb301455884cf09a619e420486cd1199377e2bc8a6d09da27f46ecc53b15632b1447749fd93fa25c45588c05958a2402558c03f062a048c6f08de317b630143a88dd906f226bc6ed805d0272066c5bf8561077e02cc38b49fd9bae0a0450889b306f20e8c0508ab10fed26ce1798dd7135e2c441998d57066e06e40a689fd0d0a04e41a8836100ba11640f5457994da15e407a8115021a044409b84f90d7614b44b884850a7623b443287e5118a20bc2e681af18aa29f415c83b906f21b9c590871701460af44d9884b06c62832590c8a90fca092c0f98251044e08cc2d687c10af62c824b8c76f09a625c46e5476f92e220ba2bcc4f914da1dbc296853b09da23b43f288a9118a20bc2e681af07720de41c086e70666089c2d6857916d6158a3b7ca6d1bbe21ac3f888b511ba232c179852d106a06bc0a383bf17b60ee438b83790702092c19b808d03e61a1c3b789db189a23ea6efc52d09da377c6f1cddd15a537864b8881e9bbf37641bc89af1bb6017409c8ddd8336157a6edc9710f6d37666e98281008a017403180a1074626bc3d187c1081233326ebc063038604e26c2c139037236126eacce30141355e5888d570665374e520813892331aec48c4c0398061c5a6e8c3e107c622a429d84cc9b9f06e40b74dcd8a5e172a6e5c8351b9310244144dc7807e010c2694dc5857a0efa57bc013029e2bdc0504dc38c5a2d826e0c2b50b7936fe449853b04761a8c424ccd30cf221242674db9835e33be1dc837919dd334e29d823b0d4627ec37483790c760cd434a85bc94db1a8c11d82f3101e32f46dc41ad84761a8c03485db13a609640f982b906020edc16f8a6c828f06b466940db828e036a6dec19d03561c8a62ac2e518a91e0e3c1876497b70e0c5ed4c05980a041406a83028f03120c3c0424b84960c02643c6a3190d36ee35d86de9b73332c09b8d809b6f2fac3c486e894230bcc0868a109b6b0c3c10b8cbe9b671adc5f94d7b8b0a35ea017c02f006e10c26d8c11509da31c420a8daf80d204fa6d6c14f01bd36ae3968d6f8842288c0294d5b8d2a35bc6ad4da98a5236226d3c85306d620da6c4c011003636226d2c491083d35c611d8d7117c62d6419c4da3880613126d0c4a515d9139635e84e49b3f08ec19d82589b3b01740348cbe89b7136c37f4d9b8d7e154c37f4d998d822f4a6cbc403044216726cac23b0665364e0e681bd014136462628031197d363e08a89f0923b176448e4d8d8d7e154c37a40c7818e12a26c5c3790771277e10a89de9b1300644044d87827a050c0898063014136160e180a09b07004400c801b0f69360651f89129aff19ac6bec0c70cd935ee11e85c0964f028452f8b269af332f452f89e693c708cc4f14d77968234fa6bac3790c7614cc37d405780ae050a032c0650386050a6b9c5570dfd35c602e823b06660ce46b180c3027135be2ea8a4c9adb017409f488b8572094a2dec5c5111616f25a4c517169135ae2ec8d698c9a16fa4f2c9e5009233c26b3c6210b3935962e78c7c9ac71a5411d85c119722d626b0c5d50afa29346ad86989abf14a46a44d5d874a0bcc19e4d5b84762d645f14d5990c621ea6abc2370141355635f8d539a7e166a6a8c3650695353e2948d4d8a36172a5acc2f716b12d2629084e91692004400c83e912bd352e008801900361f026a4c0190022006c00e4d3f8806100422e8d358032006c1f34d218032006c687c0110f7133ee20086370b3d33de2528ad499db0ff41f345ed85e617b2673c0f5025d326e3608c9a9983006c3d147438e86108264dc2f30d312e4e30e8b929927011c02584e2992305fc0974c45852e3052611c22717db0de41994b8f8c9a16f25c3c52916bd2dce34984c10b392d8e17d801c96971e942a44ab9921a152204ac09515712ade04a8ab69407025450142dd812a0b725a4c09519ed0a9e04a82a68677025419d49e5812a2792599c09519212c7604a8ce6962b02546604b09812a326a553c095154d2c1604a8c4493ef02544fb4a3f812a28fa56ec09516e5004604a80108033025400c4ad9812a2c52569c09516912aa604a8b4a85870254161401b812a006a533c09515b1030e04a80c294bf0254569492b812a24aa4fac09513e927e604a8b04914b025445249ef812a2b724f3c09513dd26ce04a8b1c935702544fc49a5812a26aa4bbc0951349256604a89589143025445048e7812a26ca453c095114d028604a80a091c71b0417c8aa891bf26c452f48db83f222ba46bc5d50afa26c45268ce491a7030406382588a1f143c34c48c38b061b0c68748b781ea27c2451cb8f0c56214a448c6c31202214c2c18d0e90f720dc295851d172d218e296851b0a5220b2424c0f5101f0bcc19c47e386ca1b7a3efc6a505e6299a3cec0e301d61c9236cc2ed126d123e53a8592891b1024266448983b61c7223fc1db0645115619a8ced0665114e0e283d0849734d418441ed896e0faa04fc0f509a5025604f848f091207b404a866b04961c14690424b813e238c247848903da0254335866f049621ec229845505b2224222ac84911ae0ae445187df08fe308a229c09503da12242478cfa889b043419c424b891a)) (q (ReplayFast.packedGroup 6 0x1740318a8f021a044400e80a112e21e32547c6a3190e0ce417b801c93fb00bc4fe8a41958a23da4fec02f10ce14b441888f5112a1fac3f488ad11aa03c402f88e9082e27f404f88c693fb315418a85cd081238346f3854113fa0134210842308c200b454785ab0b5e18f461849fd9c1a10242e689fd01ea2fd43738bd9077127f6603876f94820502017c02f0ede203e562889a8edf00bc07889fd0d46203c198876f0d46333407a8aa7156127f601780f116422ac429d8cd300d227f407a8de499a72ac429d8ddd0285333609f813d1bae01744d28697178a1312611cac510d900be078802f18460cc46df4c2381e2226459084171846224a642c0691305308e29d8e0d111a1f4404fcdaf021a044404f4b2181e2017a553c53b099e19e4669484984761a8c2ea89b113a51dbe3b7884892e316146e0484984761a8c6dc882e8edf14ec07886a3066208ec424402f805e1a8c407823b0d460bcc55b8ccb00c63602198c23b0d4604545538a69137e35b41f4409f80d21dba017c9710a5a00bc35280f10662027c6f0476b8bc610d204fc53b082e37446e3809f11ba20d40d7856117b60efc1dc80b307021c5c39c824b0ed6313204fc53b0b92027c2048dff105201a46d78047021a04443b7c5e3147e28e470e433192e214b401786a50d1203c443288ed105e06bc1df82b90ede01a409f83310bc609623b7c82f035e17241dc8379077e15d42c5876f18aa1b9c2d6822706660434590805d197d2c8615c87e51642317a601c069142925c6296802f0d4a105c078897100d2385c50ac3fb0bc210ca4b8c6a512e2378443249718d4a0c540918a150fe2237447688cb106a14ec0a381af12e231545ed8c030771285650a853b1bfe20a46e585cd013d285635286890d161a1c475882f1b4606bc53e83b905720de45888a1500c6308c086811106621f04050820b1909308e4d78d57141e1f0250ac6891b461a9409f810d06621f04105825080cb011409f402f81e228546118065199a203c017442f8bc63822017c41700d200bc47688350a7606bc17983b90ac20de4248878d066e10bc0868cec805f17242ba80691c3614ec1798dd51bc604442f18a3f005e38764f989b69c3720bc0d783b905e60de419a82270b5a3866373855e9bab050419b819b1b1533367098c2280cb308c034880f01e201946308dd49847203c0788415154e14b46114a15901e03c450a8ccd1c26105c1ff8e17906638566ff88ea87ff01a42f089e3086a10cc1ff89b7178a04340a080c51349384e03481151305333640780f1082a2a9c611cccd1845378629d8de0999b0bcc29d897101ea0cdc1bc8ccd126a372a611c865118a23b446887e5105e173453e81af18aa0ae41dc876f05e60de437389e7066e028c031810d16421c5a50ac80f01e2308c1798ce30d760d9450a80650141203e0238049101d3846086813e984703c420a8aa7184623ac47d88c91c1f14ec706c5cd0812027a611c0f106ca177c1798ce30d7632f450a80a1147e018c0e189f304b6050410d810d1701027e04f8c229c170d8c41d4e09894a10d2553c115154d2e1e28d8b869c0f05fc2674e0586b6214a6e7c14d1b9d017e3528115154e380c09f805f08292d661fd85dd0859017e02f8b589c071a9408a813f027a02f44d24e0188ce31926ffc1af12cd37f605985609bf70ff401c4a6f8bf6352a536c4910ac526ce34b8b5914dd03c60788a6d09da240c4d9886f05d613e447888f911ca22f446785cd08120c3c0f982110432215447f857515662a242d58595145e0a7c1f8860b0f3237e63d58644936703c444e88f914da13b4478890309f2233c3a7890309f2233c20485cd01ea044409b84d10d0219f42d7822712921fec6f7474f8812173445e87f9062a048c4d98839035e31541dc83790666089c2d7867f0cfa15ec18184cd09a203b429e874e93671fec4d94df7895e03342684df583b616ba6f9c20713560942017c11100d228fc12c825b06560ca401784a513cd37b611b82508af337c418740f18af203c46f64df18412085c00e4ded85d60c3418782110432213447989cd06be23da2bcc0f1112a29b447a88670af203d408a8111026e13e46f64def947e09426f6c8e910ce1fac46385cd08121344340867d0b5e089c51f8deb929209422bcc8f509da13e447487e9115a235418a88c70b9a10242bc883118aa308c2a085451bce301c1dc83b7033606ac09c804d08461084230802d151e16bc62e81db16a5301e1bc86e7180e0cca6f4c3a3135d379e62a8309060203b433d867f05c632d42d7874d8e321d8411645798fd626ca078c57905d603c43a6810d061e2fb61048217104d1d360788a6d113215e427688930a7613e444982eb111a10241878219112e13345b48679044e2fb437640f18af203c408a810d0e99376e10482170f811d36175830f0412085c3e08ddf0a76376a078c4f901e105161af8a0a81e315e427682eb05fa29b4091830d061e07cc1048211042e08646ef8de91bce121429b853b1152231442587c111d620bc065898d035e05144dc828507e20fcc30587910e9a03c40af4de990a223ec4e6835f1201379e2bc82eb061e377c10b82091bc6376a6efc2eb195115e62bc8ddf0a7613b44494ddf8af229b444c8ddf01ea045444984f9185a22326efc57914da2264276889309f2) (ReplayFast.packedGroup 6 0x384653686709bdf332c6f74a7b85d629ea704c2af0ca92a6e30e8a9a9bff082410b88089bfb1b140a88b3f069537ae14e85ac959330d45644d67815204ba16ac8a105aa2d426afc49f0cdd351631282690515315e38c872b00a92cd60558023182908865788300843f1acc29b86ec806b2f746a28c1c805f00d444e8b35120a0884437802f110e087c47f86d10c2221541ad8ba8843f23e447288bd0ff21b3436886ad0d5e087c42a8615183a0aec6e04221806a22740178887166a241411088f905c2239445e87f906062f7449886cd0da2122435686af06f6357c42a83611acd088611088ff11f2239445e87f905c20c0c5ee89310d9a1b4463f84890d5e183c62b4221844223e26e0cbdd186a2b2460e422191ca22f43fc8abf17ba24c436686d10d521ab43578d5f10aa12241bc837b0442359e41c81af18aa01c41df4221854e2f4c3d7805d08060882244c029117e03342444d5f84ee185460e4c578f3230741bd83b31baa1cea59ac035166a21bc60dc35f175325cc6558312966b00bc01a8887113a23e42968839166a20e447288bd0ff20dec1be81af05c20c0c62a83bf01da24c42af807118be14042818ba90e352cd649a88f8948307d460d4489876e0ee42e180af052a122201ac035148200d459a815e97c723cc63c884c966b00d444a802f10fe14b441882e106fe24c445f8b35076e0ee418180cd03b60a540ce80af01da2d4a0afc15f10cd2ece00e878985e20c3a3a0c8f30e6715fc6b3415f86be0bb44d089731a02007201ac15f101e1d3c0af8859006a203a148c947107d00d60af8035112614ec01788710f9e222444787410e660e1c1c28291111a1e24255852d098a208c1fd88970aba157c05884648f1301a426780f51bba04ea399c15f006a224c01788710a76170c4fd86ef044e19e431d84cd080e16a444c85bf0bb61cca3a0c4f902be1cce148888c8e3b173c512429182be00bc4388035112614ec17087cf1112223c091830306020a441c383850e3a14b4411814717c51c762e6840909a6133418e8bb2852300a429d85c3117e1bbc0ed810102060a7c3a28719028e1cea01ac15f09da14b4259802f10e2131428d852916be00d45f883fb0522225a01ac4b309da14a40af851b16be00bc43882e1060207cc01a8dbf197d0a4649881f303fa0a4441f42cd8e4a1d02148c62506c609a4148828b059a01fa01ac1f3096613b4294851b16be13146d18035112e0a440fe883e82bf00bc0af871d0e6627f456288b90fea23844778789035e30c441b473389da12cc2628c5708ea1ccc0b685310a0a357c6dcc2ed1b691cce25984c506260c344b989a1042e1a2c64983e68e3b057c611802f02be27f4399815b0e391cce09182e106062b1467787f5166a1ccc5e849fd958a22120f6c1ed13fa12dc6764db583da27f26afc0131abd33b618782191b69315e0a1813d008a01740f6810f19d92c8642b837f0a5a37020afc15f005e351c04e815f0a5a1d663a7881e82bf057c017852d0e3b0b841bf8303166a2f445d18db917b624d41dc83b71262033441281b7052a076c014871c8e6724c40668b2082bf00bc296815f1041119639d872318ae092a0afc1af10f221cc3e5814998aa0ee41df8383070231dc038c56318be02cc125873f0e721d64399814902be0584076846504ea01c26f3c37f077137966e588589bc70d7c6e545f58c7a17d2542c5c91509378665287b69bab02cc2b14dcb934225cc65288269b8324d440f4dbf8afe276a6dcc487090a1bba6d7c1f503f61d126d6c2151391357e25d810f027e01a45a14d1f8582347a6a3c74f10ad306e38c8c1b0e75350657881f5060133fe3a8810699df22e43558b74999b0d24666834e99db0bbc1f34ce18b0a0be44b747898a760dfc5db867b0cf21ac4359831f121613343778561053e16a424ac6430f121ecc24a8726818f031c3364cd38a3634fa225c463089533360c88158897b0bec25e4b658c3a2d92654c2fb029e33fc00c4c3185da32a25e5c29505322f2c18f4619857a0ef2225c44b0c31301e3458ce097f7146c6af4be38f9e223c39387b30a76222428d85290aba2d7c24985e517f6190c5da4bd9834a351a4a2c03f00820c923b5c0350809027e17d809e8e9f0bb46a0409f821e027a198c2fb013d06b6176896e81e302bc6fe409f897636b202fccbf006e1312017c02f01e22a3c437889d11f2027c41c81af00be1a8c11d83bf05720ee41bc8d950f1a0cd408687af05be01746f5405f805e2274078809f107223e40d6805f082e01a40a18c6103ae03143b541ad9206233c20a8c7111e22a3c43781af0b9a0ee42048c5514fa22f43fc874f01ea1344340867d06060c042d780ed03b61c6c62f409f805e22740788a8f10de1fec04f86a304760cc4666810d022206b42098be311fe14b44828c6b10aa2f6402e89450f5d2f663fd8d80973707f4629409f82b62a3c43788f90ff6240c02f88f1082e2e6c04f88ce973722f43fc81230b9a10243a780f509a21a0433e84af06060c042d78b218052076c3a24aa785c60b943a2422184422e6a017c0f1005e2a3e17581ed1c2227f20f6c06900ba01141878209043207b465f49fd827e0c3c68080470412330c1f384c492e308cc3c68581067e07c2017c0f1005e27f4198897104761a8c44a8bd919dd25c611d86a30fd6)))) (q (q (q (ReplayFast.packedGroup 6 0x23d445a88dd1d5107a636082ed0d3a1bdc32486f90aa6298432684b30d32171c0f48a350b12086421e4a35802e07bc13e8350887b35dc72d41e98d3a1b0437b86490c9a12cc17686991d2e07a472c41a1834222144298b49087a069c292883692b70de41ae8e591b32186221ec8ef01fe1fd445c88e1077e04bc09583b9057a0aec010837906fa1c8c39d8e83177e10641918413044e28d4480840904521344257871a83432d2421e81a10f862104423883d1076212c17080ff060603ac69e832312620dec1be81db182a06c45d041a18dc206843e5887910ae21f463588810bbe256c0d38cf89d373a6c0fd8c1692b70efc1dc82b9057a0aec529817f030604bc267804d0d02256a0d0c55b0dc23ac40d081b11d6a03fc5d785470f8e0b8452e4eb58fca23444548865175e3a4a758c55b0dc23ac407f83bf057a0aec1dc8b8506fa151e2a38483090a134a759c3e107c61342758c7e511a222a44328e8b877e0af415d83b906fa3a4a21ecb49087a1f0c423883d109603fc5d081a70a4a20725d0c12f077e0ee4055837b06fa246a21ecba1034e06840d8843d19f31494410443d8ab61b84618843c8a8f1cfc3d086cd0cf21abc2a384ce887b10f45d7c37b05760eda21ec7bf186a2ebc21e861519f23a2a5d0c6e11b162e843e5887910fa0efc15e82bb0772294c0bf8183099e322633c86cc974337141dc837b06fa30d436886070c22185460f8ba10432177c56689c90b3e322469f4baf983e2eba745c82f105603fc39f8e8b099d2d262a7869d17622d22757c1b5077e0af415d893914a606d4756c1830abd3aae31486749d5306d41df82bd186624e2753c9731c3d0186109807b00c12b2e3118aca9d4b1a4437f4b3185ee2cc26fdc211152901860308dfa9d47178c10a83fb161d3a8607a853309a5395669f8e549ad708ec6b54cfd81d233f274fc20b04a535563468d549d3b307c3c54e9b95e20c0c0718d409d3307d44984e978432396274ac611050b07f41424e93926207d47494bbb89d22eea749c93103f63052627c201189d357e6af80a085ab12e42a984e08193032416a405980b2084c01c4e91852a0eda519c4a514653a3e497887e8a131a7c1b283a505e61422746c7f311422142745c7a10a8d3a261d283349d0f0bac48b463388ea18cc4f04a63869605341a482630142347468889ab093e03245314e8583fe164a741c0ab12a5142637b85091a721b7c2fb8a6188ba00645304e81832614442ab4e7f8c9a1bfa73ec9d1152e17b25c4c175171139ee68e801080df2344037497f836a2dfa13ec51112fd01be45487e512f5009e13f827d004e01ba73cc60103d539c630a86d0940b0d747388839140a20c273bce77026128163828a049943246c15f87d319412dde5bb86ab11c1149e38b8b9d1b89146638586bb0dbe34e42938518846308c40f84e778156246a73ac1fb061135066a0871a93af178c4eb45198c3a146259bcb370cd939ce009800b1011275e03489d69ce30d744174e6f85d6122a736c31f064208ac1148a8c9cd702ac15d89529cd3178410c8bbc9ccf21441538ca90f71399650c8a8a9cc720941b088409cbf397c40f83611075397e1ae835b103933866708e5e9cc31adc5fd4e5f92de397617d83e89cb718a42cf4e5985da396261ccc39182d183630a860d0f212d063618b409cb30d741884e578e721e4c24d4e558c52165a729c6c51a7d309e07f8c271515394625684cc93ab01a42f189d4880b11e420284770519393e2f08bbc806f00dc1f34e4d85ea1f52628c30107de3142725c52b0a3a32a2724c223061d391e2e685c91191186610b86189c8b010c02085ae9c871d9c3d94e418c1e164271fc8ef022a206271dc6a304760cf25c0c60303de1622530c01100362e020bec17316f219ec190417982fa05e450f83208bab175471d45bd84761a8c346869114c216f26f7c36506c62072520c1fb1481032622780c892e3082c4b84d9f8d46367a6b8c6a31ae12ade1798ab69af31a7c6bc4d8f8d4a363a038c29700e1032604880c8892b121c24a497185ea25c265eccbd1bdd112e240844a95ef0d8457b4d618d4635826b8c5d51ae12ade65e8ab69b0b002c6c24df3802a37ca6b1c68b1ac50b7638382dc82970bdc0a54d4586c635123c0c0430f0138f627c8bf0885f019c2174ca986c232a26a8c6bb1aa1356e3458d5a99371a7c64d49dd8baa2772586c1cd16192fee2918bfa9b371a746cd4d8d8d3a36326aec69f1ab917b634f85ec89cb1a6c2724d7b8d4635ea451c58b114534561b489a0968b0d9c5a24d118c5e34423b5c6271a2911e623c876a974b0bac5d24e3b8afa277a71cc06304a1382e1af8e0a9c6f0b94181411b808e046c0504e2d977e0c825e8cbd1077224bc71689309c6b30c45e7881c9c4338844004e338d4a2982718c62f1231386e0d08e1a998300640088cc08a3314644164b9d83422e72717c3df07ca1642654cca90d860062716c1730911323e2f18a3f181608dc129414b822e052c06f4c0b8bc628fc64780a0854b0a946054e2b80c6050a714c607145d1866104885c835706ac30c4e278156108a1b8c21106e138961f083e50b55388e58889e700c6073c0a14e0586be3812710c35b0ffd387e1088209042e1ea2564c2bb159138765b783b89c3706c439d4109807e042270bc62b0ce9) (ReplayFast.packedGroup 6 0xc04181837b057207cc0718a4110a201f41b0851d15d537f6106886b17ba0b846fe8baf1cce3b0c63c88fa9d87083443588dd116a1fc476185df162a290406587b90b02253c2cc4ec3841a24c44354e67841a2c044354dfd841a21ac428807d1292373a03ec85106c21fcc03d807700fa399c4958dfc9b9f0d843f9851d1b9e26ac575c2930c62187c690420d9d860bb41068851061e086418b88fa841b0d6c10646c98d5e1b22334c3d7160a193c33686710df614cc248866915d61582515c2ed14553b2625084f516b1287616c88a70e0e255c52a83d90142066c5368a1c841b25cc10683129d8f1aac1ca890285471a7437b428385060a8c1384ec586a6282a761c74f12013b064ad89349c730bd41198e391af1087608682f71bae35e2106c21d041a1ee275fcac512053af63608dc50bbe240c3468caf0b2d3a2e481802f0d56148c4804d0f854e0d841d282f31636366468e8d0e88ff0b844978e8b024a11fa59ac1a701d229cc18183bf07060e041718309166a04c275dc52d12012f461bf8bd09d73313c60b4d758b9a10246ba44d78d36135a637c0e31c6d290e36886110d9a1ab460f8c6e897312e426e8a430aa600ba66fc21b19bd358e2ec8d6318b53ade25d810f09c50f0e1e1832f02793ad61ed83d3039a239a758c46f09513aa63418aef1c8312bc2568bc9199e3902083c323063e05fc08349df8bbe277a69ac2f119d90fe61fe83f91a693a9e13e83469d2f393c2f08c03149a082c1f44e8b80523052741c765045d394e08a85ec9c2f19346634c2d8a6630b226ac4d5082535d607f8c2717ea35d42694df386ba208a6e2c6c31ca536ee25286729b531b0c34c4d5f8a76134a0a4cac5103205243a78800829305243fe852d1a672b1440c4cf98b9e304a0a4c813100e1eec40681af0291324634f8e88972b0d646dd420f841e2e525f9ce590ff92e861b08b0504c634ca5cacb950f122022107c20f05de0c3a5cac22308061ccc5c7c51b1b512d4e1758936956b1a7c19a8ab514bd2c8e1378348962709bc55d4ab98bb228de34d8b8e946b113c22d8638940b08cc6f949b58bbe385a4ccc69f16461bda4b5c69f0bb228da3d0c1b50abe060c5bf8b850e7e1e842b185490e7e1ddc36886cd08c61ab44bd838d01fe3aca4adc1b5158a30bc14b8b85183e1b443668c090ac62dfc23186790d5a060c059897b0e7e294c1f087a1157123862538b950ae10a9675389b4806300c415248478c22296a090c121027d019602380648fd7213c4dc88508ad71bfc2b586f68de331fc61a884e8ca31ee42e487b48b6f062408f44d78d7a2fca16ac5df04b507be0e78d93005d07a620485cd0b5d06860ba8c9081c30684070883d0e0a3aea070c1a101c21b843828dc481c312cc34e81a101c21f0c42088470e0a21340da83bf12722e841bc8c3301ea03c436085331332139c275833081c3068438280e116ae3af41bd837d1d723af41be837b16ae131c3708e8b170a2dfc754873f088a1e842a48eb681c31c1407089391d2e3872070c70506f23ad41bc8c3517322ebc5ab870509661a743708123077e2e1415c86c105da1a6421e81e909d616dc16a833101c225ac26b83510dfe07bc301864f04e10cc634e84d51cfe1052070cb85175e12cc34e84e70a661bc42a9855501c230241988b7f1d510cc64128e590662082410b83dc81c31a745c286c109660bb434c8573098e1b843f580e119f2176432885bf14c208e423d8d5e81c30bb41bc85ad063a08a4097812b00422d4c06580e11be2281418845b7918e227c4608ea885ab17342e78cf90afa23cc45888d91d5107a634e86c109660bb434c812303d225ac1a881ef0c06266c55d84751b3629820f4c6e116ae2ebc5cc8c35170a10f434e86c109660bb434c857312ea07a42038cf9082a0b542d5443d890e2c4c32242d59cd22e1475885c916fe22c475441e98d3a0b544ba84b30d820bb434c85d90b6e31245308475133506860d081e910a6221447b81b5146a10f447780ff0fea22e44708b57077e0aec48583b9025e04ac39d837912b6008441b8bbf1d06038419184190e32104c11489010bb20d3251ac1b50fea22e4470886d05c20efc18182bb01c62e645208930887b0ee4259869d06f2256c36082ed0dee1be434c86490aa628d4530869d09661a642fe864d0b1208642ef843c83d306840f4883d1d7721fc49c8c2f05760af40da88790f961b847568a5283d3068437081e91b8b37143e188471096213407f81b5174137165cc8baf16ae3aec6e24b9986fa2e6275dc1b516fe2e1475483e107c624344544dc58fd223a407f854696af06c46e241e9834207a434e8b571d7a1b0475d4ebd975e24e44a283b910ce22b446a8e9b17393aee5d7837906fa1be42998eb703623ae60da8867115a23543f48e929d6f157c745cb8510ce22b446a8e8a9d6b06d45b7835d1cb236646f841e9834207a2758ce691cb507a634e81e916af213442388410f8624e46178379186603c43608b5683d307a40da8b6f1d2f3a5c72dc8f3062f184436841e9975e12cc34e83bf170a0ee415e837906fa1b0417686f70df21a6431d864d0c92154c2b98a6108be33e472d812f025600840f489511c4a16ac18b822909061cec56487190d5e034c3414e5b8d3a1b0425982ed0d3215cc1bc86f70c760c740f485ac99f3)) (q (ReplayFast.packedGroup 6 0x22d62ca81b50f921fbc3e88353131522663eb803b171206840108c5690a306cc6b347cd945e00b42c8478186f21e043f9471d841a03fc29d8d5f099e1a0433c8323176a16a431d87f30bb63412215c20d01fe012434686850d521b043fd8bb50a76357c31d84cf08561a0401985a90645036e06d86a90d761b343fb40db812e012c02380db0fce137c3e6869d0e391f36025804712e91c76282855881b7083400a80651ce6002c009801d0fae1f8401d80ff01b606d44858967025604bc2af8563004214d4056871d064a38b41de82950e751c76106837906f61e843fb851b0a5a1f3206dc01500ca39cc10680ff0016004c00e87d1102e1f241708d3d06460a7438e8851006608a467e80db095e220c0c181a30abd220e3eb87e100762bec1c581b30eea04ac09780210e35036e10680ff05c20c8c1148d3d053a012c022890d099e102429e85350fba036c50a87ef10d703ac5eb4851802a002c009801d00ca39cc3e888170f921c743d7820d1a7a0de426387818c9a1a6c04b86ff0a0a155a38ec20d1a7a03fc1708323053a1f5c01d853b1abe0e1c4b3855d099e06cc33c84ad176a18ec2d487f3092a1e04682841b0e3a17443f7481786a634ba3f8c40900651f3604b80150016004c3db815901d2329c3e4476f8e0e1be2387c5c70c4e263a28cc9cd0fdd08363e68047009235743fd820d06f20e3c28c8ac50fed146600a801300161c3c3db83650a320054009800b104e007401789391ce51c3e00a80130016209c387802f0edd1c3e00a870f0edf29cc739475784321fba387c045008e13dc3b7420d96221f3206dc0470092005400580130f5e35743e687d700760e2c3ba87730e361d5c07180f701b500ce01988f5041a2264428870f102e07443f987f090a300cc47a820d11321c44480881703a20b641ec8ec70d9920d612383328fe30d6475a83d505ae239a106cbff167a240440b803311ea1fcc4358379041a220c1d283a10746240c4ac80a10d562ba427b88e0841b21441d88b3d041a0ddc3f8883490d70ec459e820d10a20ddc41a8bb911061fc659e8901006623d43f888fb042a177c3158ebd161e2dcc4e485990a2e1a546bb47f1967a2404106886b11ba22d43f88a43948624c25dcc817006623d417984f7167a240440b803311ea2b14481869f1c4528c636086f70df228c455d8349068e0bec13e4a31802e0be413e834a90a328c4428803311ea148428b8d21180a220c59e8901006623d45dc8ebe980b0834435803311ea148428b8d2105c2251c47d8c038bbe25245664a31946200cc29088f4946328c4574c03311ea1c144818b3d180928c65188c031962205c01988f509ee0ec43f98379033226ac64e81cf0a2e348457489031d162382601ca31006623d459e89010fe6129c6018cb1806623d428b8d2115b209a47534a31902e00cc47a8b3d12020ec451885170d9a34846918e8a946300cc47a881709ee28c464ecb3d12021fcc601c92b1d7d28c60e78a30902f2cf4480820d10d6205c5ff8c6d10692ffe019852511e92cf6019852311e92bae2618142937b0e3c179834891db084c68f430787ee00ac01683068cd3082c4de41359b2604d44d4450989f2300a24fcc4f0f150b461ed83d505a2239a143c4f91c9d03260a68d5080fb146c5b24033819224040198883041a21ac24f82e100fa226416c8287102e0d643f98eb4850f0834435830301d2399a064c0c90cd220d2064c03311060834435849f05c201f444c82d90a121fcc6368817128e21441aa8eb4806701f444c80c9006502561c783d8806701f444c8095006620d20cfc60719f100ce019881700fa226416c820d10d631b45de8900806701f444c838f00fa22643f988cb1206067c3f9807d11320b64284858b041a01a42f1825b13e6269c6c983d100662cf405084f918c500ce14380330449232e16c870716761a7c52a8d931a6235e20cfc8cb15d620d403e8899062a0b6446e87f11b6223b40cf86ab12021c345dec3591939067e29d814713f62fac1c4819f0abd2bae03e889905b20d5c1c78452943b01746584a0384663a7a04ac7f30129142628488350a5a19a448049f981d639d2334c07d11321fcc56286cd0da2240c76386070e0e0d5c4fc86688a13142447d47b989f22ef2284c49f0bbe01f444c85091202189c5ca450980fa2264106886b0fe62b146368903143a205a24fc07d1132032638687071d7e240203ec20d10d60ec42ad88dd116a1fc403e86e1005e205c59a88351d762b1403ecaeb041a21ac46e88b50fe2240c2848817036a31141dc80e906f220d440b8903110623743f88eaf0d820bcc3f988511d1a01f47258d0f054e0d840488a030c62127c06487b88a132bac4418bff0d82373c48087010a11373e106886b158e28441d2869f041a21ac0f98dcf03fa37f447d4dcf90a201f46e74dfd8bbe1e3458a87b897ff20d453e8935052e06bc575888305e61fc46bc8db1014623b45ff855e988b0c0c1718309036a04ac09883b9077e05fc055802318892bae575820d10d6237445a87f117a12bae4818aeb1bfa399e29688349bfb2bac380820d10d62f7417088dd116a1fc449a837b1c62214462a8a4106012bae106886b17ba237445a87f112022bac41a8a7d035e24d462a8c1f00e12bae106886b17ba0b8446e88b50fe237f440b8939185e) (ReplayFast.packedGroup 6 0x1a9a01dc3950d820a8a00ac2ed06a6267a009c2d91615002e04c820d00ca1f243eb87e10076002c5e887fa8017013c025801300162eec3f340138d3a1f9c005c00b0132083403287c905c2013c3eb87e100760054180801300e239cc69e8b9903620dec23f4013841a01943e482e1060207cc04c83bf057201240228250801702641d8820d00ca1f24170804f008a1f5c3f0803b002a002c02380130f6e0c0c5e880e90f5e1ef436084f70276066c1dc8379011e033406d80e70ad61a2c1a882690a460dda073c00b01b6083404c80650f92004c00a87e100761f5c5e886490f5d036e02785170a421172066c5170d8227142b58521068e180422e40ad85960f5a04cc7d10016004c00a804f00ca1f2410682e10606026429287b680e313dc0384099808a011c07487bd09ee267204bc173077101c602280471401019602780710f7a13dc032408f812e004c52b4071841a103403887e7009e156c01d80150016004c07f85230fee023c1ae835b17321edc3e281a7175e2d5c1dc837f0a8d023e027840d05da148c3fb820d062a0c4448b87c501c2086428c87fa80e3023c027804b008e004c29284b309d2324c26f869d0a6609f403887d10a461fdc4f78353138901c60278099012e13a42598c930d3a1fec00985250096011c26f827d0a66083418a83b1176e0ebc3558ca70fed013e10680ad0f920b8418081f309fa00540058013003a083405687c901b6013c27687e7104e242c17084f90fba048c3eb87e1007601c43fb8303060212240f9802906f6039c1df8a7d036e1cec39187470ec603bc00280cd1bee0c8c204822e81cf083402480450fae1f8401d82b91866095424b80ab0b8e108c2ec87f080e3013c00a80130016209c05687c901b613b43f3801d041a242c3eb87e10076005400580130a5a1edc0d7893514fa241c62a8070815b205c0278097011e011402381391862075a027c0150016004c00e820d0096011c73980ad0fce04a416f82e10f92013c3d7869d0d8212cc27386990a66154c60487b706ba039c51586030a561172073c0150016004c00e8e73104e06d4330404f841a04a417087c905d20b9c33d80ad0fce005473980db0016004c00e80f317d61bb41c3831910a22d34027802101ce00ac3db84eb1cb21f742d185db0e85013e096804f09d61f72079c20d02520b843e480ad0fce005473980db0016004c00e804b008e14cc29f84b309d6139c3ee86a1006603cc215820d05d20b9c33d80150016004c09581310632013c02886eb0c822d32079c0ad0fce036c27587dd009614cc02384b309ce1a8401980150016004c00e853f0a6e083409482e10f9239cc07980150016004c073802b0f6e176c72c40f3841a0ba417382e10cf61f5c3f0803b002a002c0098bbf0e3e1d2c07981a90ac6125c2498b4d1716249c31f86ea825304a405687e7002a39cc0058013003a12cc2d387c90e3a0c0c07487b706ca1c3a38ec1290e3a1ce430e862d0a36117239cc0ad0fce12cc10680150016004c00e83150132025c02580470a3614b4294855f02b2117429986b709ce1b7c34e89c50e1a0eba38ec129002a02b43f384b30016004c00e870f8fee012c00a800b008e004c2af8ac50a661ebc34e84e68b4f04a42d38661815a1f9c00a800b0026007400a80130016209c2598e73041a012c023855f0a66139c34e87fb0ca30dfc49c45a78252169a2edc1f313721d5a2d3c0150016004c00e8353015a1f9c259804b008e157c299897d09cd168e2e7875689fb012402282d904a104a609487c9002a39cc005801309f904a600a8e7302520494497820c82530054739820d0b461f242d38129125d169e00a800b00260074739820d06420c8c14e85a30f92068c0d9812d01d6038c61b8b4c8b47002c009801509fb0074215c1b5081b205c3e840ad802a002c009820d003a39cc06d84c709fa1c7407f8739099e02b4097800b002600540d487b70a5a1fdc0d9853d041a03fc2068a190e7e0c8a206ce65041902b600a800b002600741068e7301fe036c26384fd0e72133c29e890d0e3a1ebc20c842b15160c9433f82e705d2169c20685a311ba02b45a6440d881a1e0c11745a7841a012c024822b0fe6176c6b4442b802a002c009801d041a39cc07f80db098e13f439c84cf0a6610ac38e87af06f2169c3f9869b1cfd169e00a800b002600741068e7301fe036c26384fd0e72133c29e890d0e3a1ebc3eb87e10076168c2d387ef0aea2374328832312a20b9c1748bbf05422d344418e1b13b1194620c87e1053a19822d3c0151ce6083407f80db098e13f40058013003a1c743d78739121a168c267853d0a6610ac20c87e10ca20a742d388dd0cc3254c056c1b3015919461fd8379002a002c00987af041a0c8c4a882e10c761f2437f86fb04321a1c59c86611381168e2d0820d062a012400a800b0026171c32885a307f60c8c57f82e10f9224f4387882701c21fda39cc20d002a002c009801d0e3a106407f868115160c8c3c0853d0e7206cc09780ad815a158a39cc29d0fc200ec39c87290e7e04ac097802100a91cfe3f0829d00761cfc3bb81b507151e061068681151603fc191829d095e19f400a800b0026007406d842b0e3a1ebc20c84c709a61e042d1822910a222645a688dd025a04bc0758029005622d246ec20d0042008c012812b1252))) (q (q (ReplayFast.packedGroup 6 0x14742958d48868b10ac06686f682df20c446181c907260e441ab82a700ee05bc57b8345003a084c5aa4a4f85de0bc400e49e193c2291e0de88b4932b104475b48f78c4e16fa36bc2eb1c9118fe06686f4856f1034079415f89d61462063c8f702be23dc28d80c711ee0adc31f88130a5a20c434dc0e91d1d18fe44a862f8e1a12fe16c8bbc856f18bc06382b711ed11de1fd85ba86771adc04784df0c090ade426889506760fbc15b8d491a7e11dc23688f303fa1c3416c86751372103215bc895056e20d21e1c3af04761a6c25b863e856f0cec42682b7097e21fa15bc8950e1a130c26082b7149e1adc36f86d70982130c51680650afe14246d189110d320f0c52a8eb1148d1b5e1f788f303fa265215bc6210bee17ec36b86dd1b3a24046308951116a0e5c11b82b6948f295416c8957148e19c225fc2e1109a251c18088f303e636fa19dc84d112a2fec25f833b10fd293e2e685c9118e28ec4794a4b8c4228ea41ac40d1069291e32580a0906b1c3416c861d09be19b225fc4bf00160e3c52288b5022220d409c44bf897e1312522c3d10db60f6225fc6970d1212fc51f814300c6238c46d4a3f8d121a5c4a881cd072e236a3a0c4f91d2d0cee1708931128e07cc3a040b784661e3419d839711c627cc4a880b701821bf2317c8f7018e18bc44a4a2d9c26012c638462f86da1c343178e610dbd28ae34f8cc6818f23dc063852d1061031e5168bfb076200bc37080c711e628ac42681fd0e021aec3248a3f074a28da51fc6f70d3e28de498887e93eb19242f184f900d219b44fa89070d0e1a2450786051c7a09bc47a4a2d9456213440980e9145a031c5f488f2818f2e0c47c86270bbe14a45fd8a470c9228ec0634a2d90261fa445688d5166928ae1d882cf0a5a20c471883630e022fec294851b005e35144098213040e29cc00e837915b128061708e5310fd1f8e35d87e293eb1bdc4f7cd7f11bd279e461834a93bb0b644ee49e192020f4c1cb895093bb0d644c748cb8736232a1e3c3c7116a2766088833293a70be45b149cf87a20d2c0a688b4936f3614244c1110141025e04b84889363014454f423185f209ac11849ab802e09941538ccc88a712cc20b8698826b114c22a400b801604d2168c00b05a1232e00588ca83df002c0f7499f80162e821fcc00b07f126760058ab4806f002c01b498f80163ad24bec00b14c525de0058c0a92db002c647496b801633121ffc00b07fd25660058b2692a3002c6c9493d8016361a351c00b0d451936005864c8c8f002c32342dd80160b7219dc00b067524ae0058cc2923b002c58e491780162c22489c00b160924460058bc4920f002c51f490380162f7a480c00b15b922ee00588ba91f7002c59f43e780160f9a1f6c00b07d9115e005845691eb002c4db43eb80160faa161c00b0585239e0058b4291c7002c53340c38016030a470c00b14bd237e005892a91bb002c4fa48a58016229246dc00b13cd235e00589aa8f0f002c3c348a180162282461c00b11cd105600584148143002c05048b5801625da453c0dd0bd9226611a80f2910700fc5bd416790e2059c41048498a7e2de42af47fb89d613723f9c0e917cd116600583b102b22024370802f08b21fca0acc1ad02b11fde63f8c6f18d6286436686d1060221ac35788da82b3002c0ac885d0f5e0fac1f6879b0ef20f741f38c9b10861fdc3ea8abf126231bc36686d101d607cc35686af0c0e16743da861111b51fde00583ed07d6326c42e87f1979e03820acc7af00160ec43f886b508ae14b4176835f199a0c4448b891101360e9c0ac8ca6835b002c1d887f70fe20fac1f6845917f606d449c896706fe1f0442186a503591fde562885c8fe7156c5fd47f180161b1c3ea88270fe20fac1f6879b0ef20f743f98b350f5e326c49788428fe714b43db47f1801611640748d588fdf178c2528c3a8fd710341d7823b01cd1f9e327839d0df516862d08e088fc316845c040339c2e00ca26bc4d700651f766b180328fb325ac01947d7957200ca3e8c5a10fd51f2651b80328063168401847c59ad600ca319c63300651ef667080328f4f291401947839c7600ca3c0ccd9006516f62de80328eef316c019475799e600ca2eac5d500651d2e42480328e87321c019473f9b6600ca39cc96d00651c766ad80328e1f368401946a7923a00ca351cd8100651a866ca803289cb1394019469b9ac200ca330c9dd006519566bd80328c9b367c01946479ae200ca31fc8df0065180647180328bb7235c01945d9918600ca2ebc9b100650aa62d082a88ba729ac019434d869a00ca2e8c9e10065171651680328b83312401945bf94ee00ca2ddcc4b006516e64e980328b6b310401945a7958600ca2d1cbad006516263d380328b0b2d3c019458395da00ca2becaab006515ae52780328a8f292c0194519939e00ca11cc239006513f62dc8032846b08d4019423d847a00ca208c4110065137e323803288ff16d4019445d8b0a00ca11dc23b006510ae34d8032882f1a8401944158b42229a206c5d900650ebe3518032847f174c019420d8bae00ca0d8c5a10fb104b62d0823e8253171401940f38b7e00ca073c5c10065036e2dd8032819b193401940998b421622047c583006501c62be803280cb168420b404f8b421952025c5a1082901264898032808f174401940458b42) (ReplayFast.packedGroup 6 0x31e0638001006222541658a290c0e303c149416f90fe0594018889500020d54165816f131e06f44a881cd0792098c1a3800104c600c444a835505c20074165830103e611f40068a5682df00740b7883082cb00c444a800106aa0b2c1e8801d106200c444a8379071e230c43f816502df1a6c409416585c200c444a892d161900760008031112a0b2c0ad836b003a05bc1e8401d80020a9c1b58913133e053c0b288ed00390abe10a862b0bbe0a2c157866c806300040188bcf10cd00c63bd8001089a18ac2ef8215161e0ec40188813005e0b3c3f480170ba60ce40d8812d05160a34049836111651fa6000844d042a177c587862b0062204c16789e900020174031801d054e0994459828c8ef7000422682150bbe2502226c44d11e5025e17089310606025c190444d876200c4409802f00020b3c2268307118e1dec43f82f3074a32442458777044e2a24474477b889a0ec40188813005e031c00088d5115a1fa41708a4310620a9c1b0877b01ea22fc1918379044e3664128805d00391dee0008361054e375c46f8d99003a361403d8d1e889b0ec40188813005e00040f982070426007451b8339821a17b2183c5e318b10aa617b844c8063000401882a904260c1a154c03100020d840188001059e311c154830780020a9c725801c8553000403d8cdb051217ec28e8d4880632dbc418803110ce03a43f488d50256000413983bf07720a5c0bf8e7680632f3c000c03110260ce444a800110ce0bb41548307018e1b1c3bd88f908563a24070477b85521034183800110ce00c446e88f300e2086452687d719c90aa6183800110ce031c3638339112a00c4409884d055223cc4e688f901c20bac64842a98002219c19c80c70d8e08642ef8acd139623e4389877b0c0e167c15483fb080212a4049804f1afd0c1e0008867111623e41838a9510fe222c47c8339112a0dfc01888130002219c72c8e1c9117222c00088670062204c19c8895018e1b1c42689cb01c223cc175861114ea28ba4e5c00110ce00c44098339112a031c3638b5301c1237606389cd1099222e01888130672225406386c70476038444548a7875e33c23ecc7071a5a229c51847d78bba27023bdca29018d1d5622e82350fad1cc6177866384120c3a1ffc4dd0df6012c06643398002205c4334031909a031c72d800110ce0ffc19c8219061e1a5434882ef149e01742ef859b0b32096c01889070cc616d232fc1cd1c55196e16e83d3039a2372326c353131d15e616c898e87ff000443380c711f221344e688f304320c3c34a8a4f0bbe2932183c0c70002219c4268219060d0e4617681ec86730e44017800110ce1a7c17583ff06720cd4470810d00c637c465e43ff87fe000443380c7109a08cc2bc89cb11e515e636b821917650ffe1c8800110ce0bac354802f0d3e0e942f68c911cde043408883ff13a23a0437c86ff0cb6197c32780a11be2018c12d43ff83d639e422d8d72872300044338391021a0bac2bc43918002219c17589a9161a25444718a990271000642680c707fe23e40008307939a23ca000c84d0ef60e441ff800110fe23e4017864d190900062c5887f11f200bc326864710fe23e40178d8f118e21fc063812311aa22b43f488e91c1a15042e68c35145218543c5877d0c1a1d54398854508120c1c082800107ee35ba183c40917ea13443208681060e2c1a326c0c711aa22b43f480f5021a044408a88e90c9a273447987d9118e17342048e0d0a822fd4268863d0c8228a434086150f162c1c3be8307860e288a3ecc5e1116a280c659801c8c9b04543ec820d00d219323ecc0c7082627343ab88f287ff0e443bd887f109a0ffc3ec810d1402274c479875715561d2a55cc7c50d462aae03484128fb30ffc3bd887f0d3e08ec19c86950fb1280608a89d30c8e23ca4e9c1fd18d2031a1ffc391018e21344e983ff140223cc3088d42940313cc53b43ff93a61dec43f869f07222134063806509f231ac1ff88f293a70e443bd887f109a031c46385cd1d2a23cc09188d5115a177c50081f303f628b44748acd0812274c303859f07de34fc6b784ff0e621832500c8c706021a0450085ed11d203d456849d3818e1b2c33b85af044e0bcc64848a7922622921c8c0c7109a0e4463588f28723031c1c8888b958a23e21c8c8130ef621fc426869f1116225417988a70722245e2ef861b0afe2d045668597096e082c01b48a7818e20c45b780e90da20efc13b83089117177c409877b10fe0b643838b3b14062c944458ce91992028455d8cdf13a2229c00e488b8e0e0b6459d8b250bbe280c4b68cb303e6007418482f701d2245c418477b909a222c5f189d30ef6177c40982e112620c0c0f980e9159a0e44418477b8bbe162c17080c7115a1fa40918aab11d2019428488c70b9a102449881f303f607d41818df71a821c6455787ad0e561dec6b783ef060e166c21f8573158a16ac55ac2a10c892aae2ef80c7096613b453b804b126207cc5668ac511f21a7426285071a7d2a7e23a846f086d29de1fd850914d70194533c4b30989274e5f180c713a623e435589310d9607cc30385be93a701c42ef85a7126207cc526856b159a166c4e98413173e34fa531c58107d9222e42685c3044e31e4479893103e6177c531889511160eda531c5c318f223cc11382d91605297e0f982868723)) (q (ReplayFast.packedGroup 6 0x20c3cc478b81061e42393c0830e4d1cee041873a811b020c046473981061e2a391c0830e45196e04188ae8c4b020c54645158106294a289c08312a5143e3ab823b14d2104a286c23b0e7113565af80190036004422c44ab93c2240218dc67f063607a2251c50d0a1d121e28985150d31121610c89928907070405044818c9e0282220c4a303a600020bec4a1000103ce10c8788811313ac20b84110b8a141c1fc4083974e020c3f4870511c9020e04180f311b205f404485c70b9e172446084a10882137c33989070aa2223a220c4410105110e25084f50a9610442e283f90859022604180890a9e1fa44724089810603cc46c817d090a120c468808909ee13d426a880d0cb62302044c8d1011212044604089810603cc46c84a10fd223942a88089120e160a079c083088603cc460444387f6177451e84418a0a14843cd40f3810603cc20c84e909aa121c46840f381e62184045c2191205020e29080830a2e1e6a041c08302fa022c447443984322b32045c61b0c921bec2ef89ee8107020c46c85c9011315d4312408382fa21e42908083041a128400085170f362b5426f80c30df6223a041c8c111b2110c22084390116022404184ab00de105c290817d0a2e1e6c5d8888e895721e42e78481890a120c24084cd083e12ac4bc487982fa121424184e909ee13d4468880d1182104c24388d90cb7196c2698b7701fe23943e288788cb7173c32d4487890e05f42d3888f96ee2392445c2190ad508fe11f8071142521fe20887fa90cf1a742a78bb08cb71214241865a909b128433a44878b9a1214243848c81cf117411a80e6906310d4219846d002105f624284810aba148a0bac17502f91d36020874c9057113c72a47d9872a1f6234dc5e30d3507360c581cc8fcf13cc4ca47138e0e1f9a0f7c09303dd15c62ef8afe805f1c34017455b8ab61c4a0eac55b03a9075e2ad81d68a63156c29844a98ab612a22acc55b0ab1155e2ad8556800315c400041cf839e00020e9c1d3000106fe0df800083830704000454b8a9600022b7c56f0001145e28b800083a3074400044e989d20002278c4f1000113be277800089f713ec000456d8ada0002253c4a70001128e25180008943128400045698ad200022b2c565000115462a880008a9b1534000454f8a9e00022b3c5670001127624e80008a43148400047058e0a0002292c5250001071e0e380008e231c4400044f789ee0002291c52300011c2e38580008e131c2400041cb8396000227ac4f5000100ee45281cb0e0e244c3f386c119321a2c1ab81c913ce193c01d8e80902711ec5f2402f8e021c2c01747f78c42284a3cdc01b003200443cd45b586b21c342bc457d85e61dda073c4170822039a10ec2150b7d03ce5d380010832087420687e911ca033438289210fee104c2be80f30d1a08e42da80a08fef1c145a447e9974e00042918b768cb71334243c67d0c49087610e8ba70001087610e857511b2196c243477b89f229da243c21d090e239433e84850096230424688d10d3a2eea2d9c92f060200a4102448796ee08742ba88d90cfe15cc4a489da843b087446c85c90c49087624384830c4a16cc2e68227118208743708b770ef6196c017477b8c4e1c3e3868b94843b196c4728001043a20344bf888f11ca20340008485090215840cd81a9114a20aa10ec5df00d21a6c4478aad057229f4415825703e6082c10d89310f36087443c469b85b22ab232dc3fb1d9213d453546258906121c2d54527904a116c22888411cc60a9c654861f19b60f7224fc1b516fe2e141df89390da21b342b18c5f0fee1abc2318e9b0c2d11362b1855f016630621c4c1511a250b0e2498562835b34e43128d4c82130b3c6238cdb0c3e172a017c2c30212226c000802f111e201444e87cf111205242968822829331bc3f980e903520c0c0988309125e19ec17180230292220c29d89fb01522fac1c441499712325a084c001029206d45c28b7f035a042441c88bd01d23112084c1ad000205240da8b7f17b624e41df8c6f052e0dfc22688251ba21fcc07484c7026202ac084444d8002052449c837f06f20b0c0da8b8516fe06b42268b3510420b2c40e8def162e218a165c1b5077e24e414b8bdb16fe2e14165444d906e22e459a41ad800205240da8b7f170a0b0c2968905117206b45ed8939077e0a5c165c2cb0a4d06b6161852d0292241400081b510a6392c15381ad0a3a2e14295801112ce158c2af88ef0966113446684eb17e111362f288b916d622441c08cb50b9a0edc33b8c5c859706d41df82bd16fe2e1462280eb18710526017814910350b0e01782c305962b1445e42cb958a000422681b516fe2e141df8939052e0b2c24f8eaf057a3a4a24fc2cb000211340da8b8516fe0efc49c82971baa246a165c001089a06d45bf8b8512720de41658bdd110e3abc179885506c22c6c68e847d8a56172a226cac511390f2624f8616859700bc1658367958a20e2165cc6d05872b1440d416f8d2a100c49f859c82cb0d54161828882671c1c32d40c792a208dc09989a8806328cc714870e803b09cc1b382a4800300c444a8001003a2d14433401d806222540008355003a05940b7838f05e6031c0e681d50142236c3428a0c839b06240c389c6818f00c444a800106aa0b2c1c783d3003a20c40e680b9102603a4063870711f1) (ReplayFast.packedGroup 6 0xbcc50489af1352122c23e800b02722c3402e8b27141f283c0504b278f821e8c70787ae964b0f141e582f30bbe094c501825b143a08dc03180a111b61a1c2cd8a0f07cd1d2e28285568e3b03d471f88cd0c8f10240f4867d09a1046e3ab874b0a1a191c38e87770826018c15a811a963b03a44a08965162329cc49782bb057a2e2428a4a0189d212cc34e8a00961f119c231841e9617073c584c1bf014114260348e130a1201943a54a1f943e2b1a582c4b707d52bb60e780a095b70af415d8722943f2bb43684a0781ea22fa4fdc29511a927de07a8aa2932305cc46a48c18e3623024a2c4a7118521463888d248c87148c41b45a5939a20da164c0450a46051a143c4fb15b5051e5628836814f12843354045958a16a4148831505c22e8c0228cef014e0e141c3837f0a76226c164864306aa0d5c181830110a620dc07280ed03e6251c0fa871b11fa1c8c143814711990b2602280a706fe226c2d4829105c2254418081f3059221442d28307119a10240f4831d1abd21460f987b18592103411c82528c87029c1bf804511360de469345a9958a0a4418a82e1174601140538385070e14ec40c80ff19fa214455184cf09a6023433c87b1176a16a443d85e50c85125661887fc8647179c365429185221254191480f8836157224ac045014e0dfc1a9880e86470114053837f12e62b1424a431986a637ca148cc23008b14ec053837f008a0c6419189911bca1034148894493230d7c1b18859107e0c044a381f313210c8e29d80a706f20dfc19185b5100a0d6438682d91bba0f5a4c8c897140e16fa203cb050abd0c8e29d80ff09a6101c05383190646089c02284cf0cf22ed431d82b6808b029c29d804501fe0c6426784d3064619e42d48bb486331a0418c84ce8b4b14ec33e85a50999251601789f7112d169633b85a51769011618a80a706fe251417086e1098e01144c88a1f13f6245c5c34a1f8d2a0be417d89fb1bb2209a4c8c99113f716d43868b950c3a2e3a4c8c897052300bc7188290928b029c1bf874f100216d442c46ef80d213e40a14495913618644c840a78a76131c4a28dd1121227ec3778a1f020619e435986b1063e133414f85a9092a1572052c0a5014e1582582c0b10ab92c0e38881d107b12bfe29d80f095f70dfc04b4af799aa148a518c02f1c61261e16c89870e220f4a4c3c7111461229e388898688fb08ec4534165854e11f4228845b04d232a43d7807b042605920d6c6bb035a1b7a3f1c7e3005e2b7a3f1caf70c3a1f8a57bc51f1b992ba63638905117a1fe4635885515d22b1c576c60f0c12307c62a83c895d324143fc8c6703f22bb457488ce95db173c365867b0cee1ab435783030b2203944564ae9920a09cc57444fd89fa19ba574cae918da206a574c855059e178c034825b03e62b1a56fca6b10dd11f628e847c826b0e3c09a8a5895bb018c35143c3875e08ec1e1871d1996241a2f4c5e90bce293a568c6cd0d5a1132561c63b149d2a06204804d150129ae0858c1b1209042e568821911fe084442a861103e6042c40d8a6b15860bac517877706f230c4539883895a32a545614a6b94d6227248ec6a511c62b7c48e4ac394d62b0a564c52510712b0e44e8c31179e20e442a8c1b120a221c085881b034e0efc5cc8baf057a1fe439388bd1557307c306c60d0da12a765be890495330efc44e4a8d8bc6128421b4a7783de02824f5c23913d529d6175823b19961a8a4c1c40d04761702423c29f087905b63c88df882171b6447f8a9d042221540f98ba90216233c2e7884706be2412085ca6b0db223fc54e821110aa32ac5d48069130613e4085814302da07bc0eb8523062e2412535c35317511b5e10c800f00ba287436b8257058e04b2016c02d00560c2252bc37b076d1d2e323810d0e95294e4838670949f17345f7446d8b2e11b4335444189de1102521c8c306911f662cc866d05662af22e8c54d0c7d109e06685a7008e109c2e8448386a61f62220c4a10a9e11043898483000129062f182d915a928de05188ec946707fc1f9859490eb10242e485750c2216443658c7f0cf21abc456810182021342326c2d90c990a0e17683d307aa22d443a81870d860d1c4c889a1050528c647181d3120128361e983d5038222d2500c54f09b927be46b867093c307040e980a093b7184451749d3894210d24e8c04f012612a24e5c4091512089c5fc8250909b178c42649c78d3a153c37c499f80ce09524cac9070ce50b461aa82d107a6074c461450d875e14324c9c5110ab1263e5668d5292ff0fec51e87fb8a42145c2e544438966105c20887fb041a110a4bdc2eb075e1a6231fc42b0c7d21fe20b84b310fd25e61b4831292a70fd43be87388107020c74e4149810605221e4c0830791025e04180969283020c59a492d81063112493c0831c8124860418ea88933020c24c491b810639aa306c0830c19240e041892691f3020c65048f38106395a476c0831cd923a60418c0c91cb020c70d48df81062e72232c08308c923760418a4091b3020c56448d58106246a01ac083006923460418dc0918f020c5ec48c1810636f2457c08318e922b60418cce914b020c60a489581062ff2447c083183921e60418c3290c3020c5e4480d81062bea3f4c08317811c5e04187168f37020c5c54799810625ea30bc0830c2d1c8604187208f23))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37a43314187839a20bc2f688f1030e21940a28ab0839b0a045088dd71b0a02846f487c0830f17b447884f914fa2b1449a88ef06f226bc0c38ad30272017422c418786661aec2f6802f05720bcc0f78d57030e07341a883631cf207ac22885fb078f12a433840bd878e0434569813f017a090a1e3c8f1078e04443d187c100ba050c0cd81ef077e028415c823719c6094401b8c208f4722a43f28aa910961e8c1df83b905720af415d838308ca23ac2ef8a028f47066c0a187a300c602823d1c23305ea338c13586870d1207c41058d9c878f198c4d783790772066c0a08063078d198e6b687c08c8f394c0f286630c8d1bf6299855e8c8f0b0418081f30fca1b8418a82f30bda35e408880a30c8e29f40d78935052e199675685148cc70b7c33d867f1922089c2d6863b14561b3401788ee8c8f13dc32340c980ba018c06487c08c8f241c12387c100ba09440a1823715d9128e2048eb309a21a04257830301da328c5fa84d1053e1d343408c3688cf0a7c3a643c785020cae1d180a0865307a4544857b0e29090e17b824285830bdc160810d04870a0412180a101be0e8c34483368583018c0868339049f07bc09c424d85c61c52063c0c70016223408682f7049a233c34f8d79066e018c1bc8dd2849b0bdc086898d0dc22b4c0f7824382a60a0405041d9858237b2064c2f51af1031e3ed81e5018e252c064885f03b21e8c121824f049a2332123c2f51c720b6c6bc424398d62aa442241d983b2032442f80c71296177c44f87db03ca007c12188cf048e2114167824d119a28a450f860710520d8466d424783fa2fa44a38b9b048e28ba126ca311089090e02e824d108a0b3c128823703ca394c11385750b5a17b4462863b108a1a7c00f8575113e1f6c07a81110652028403a803907de314c2c88a2503f2181c14687e114a214cc26784af094612b432d85570485093600f87db03ca251c17182e503fa304c3098c6517350766064885f018e252c0ec87a3042621140f2832a83b307cc3ed81d9040e21145f48a2f137200ac2338c6505ca0c02064c9151529031e063885f05d6032402e86630f4503260648cd10f450326119820904ad031e0f280c700c60b6c12d89f304b207cc3d182270436084c46488450aea28bc6358607119a00bc59b40c78192031c08881bf09ee04f2063c0c9120e028411b825304b232e406387a311920bd41038d79108a233c4e682438a462332064c2430192241c050823704a60964671824d05010326005888d03ca090c46480c90656211419787a30466081c129432f80ba2bca195c7db049f07f45f48b9b060228bc016824785c6034470040c985720b3c53e8845105207f46358301076e233416f83790191090e005888d016e1e8c50e82b9120e0b1c53e81111b0a20a20f2c00b0b8e17342e4888d119202dc06381e50f46287415c89070222299409c41e58b9a1724464810d05ee171c063898d0272061c4838259046e028419c81ee818f02dc02e80630f460bdc08680c704860ccc4c6819102ab0e8405040c780ba02dc3d1810d05ee018c4c680c7066e355c3438155131d031e03180c70322094c11b80a0818f043417b8907048e332c0c8868901bd02de1198a03120e04441d183328017002c03483c7018e0794105824f016e0936344813700bd0796063800b078e04dc0868243006e3084678400b801607944d380c708fa28b4126832f0436084c50480f5022222d40508259044e0cac52a88cb0c8e23c4475884b139a1bf2323c647108a232446789cd0cc9079606381e513e622d41cc89d8865f0b641268259044e2a7423e8a2d0f821e8c32380f51411093623e8a2d00ca2a744d3895109f228e463188f5116a27ca005c5e3065e2a7451f8b0d0016232c3d7400b88fa031c103820b0412232c42a88ff10de2cd4063820b048a09341c78cf107b21a240058cbe961b28fc54e847d009631c419780c7161a1f04103820b109623ac4e685b511dd2c365868e0f08f928fe23e804b18e20cbc06382171412232c5868a3f10ca383c4374a3f88fa031c10d88cb04262c9447f8855166a2c9c51f800b00bd2cd63868e9512092c9e063824d0129211e651884717e92c9623e80c70436084c0258c710246383c475884b139a16d471f4b0d83a213dc0a1432f818e2a7458687a304360cba586c0c704160cba54ec10d14110cbe23e804b18e22314063824d1196233c54e86891412017c197800b07b22b143324a9d818e09146784a099352254409c43c7818e090c03188e30665031e06383c705b20252245c5df10d10f2e03484fb0281031e52380c6878f0f2c1e3823709151c762048ca28dfb1c34477448b92a2197c244813c878f0bcc23e8123078e094c719825100d201740318d7911c6236c1998687021a044405086fd0e3a122c3e081f104c2212c4e685df11d5122e23e82f3078e094c128806900ba018c6bc88e311b61a1c199810d0222028409186fd0e3a122c3d181f104c221144e6894a8917122c23e471d84621eba37ec3b1153a19943868e3e8ccb122c38688cc8917383c38843cb8796002c1c78d2687970f2c18382f3078a122c1e5847d0016048c5928a09021a044409b825104b6089c11b82331606028459d870d0cca1bf459380750e3a2c3459a88c9119e27344224b359512383c47f4b0d958a23c2504c4f7078a) (ReplayFast.packedGroup 6 0x91e41d8145048d0c9e35a870100fa1b7a17ac53b0a45039e10680e684c316043eb4247907e091c3ff883b10a6282c72f8ec105d613d47348a9512d607cc262851707de0fe43e883af011d093e38289c68493128427a888b00ca2d62123c83b048b13e454742438e0a0d12047c08f1b51089664484d083e3002c3ff41ef8dba139419f8584839f035c07f84b0839b10dc2758064837f1c444f083d883130bcc1aa8cf1002f11544e2400d86660f642db81d30312003400b822504a225b40354191811e181205ec5e30179062e27c83fd1822015a094c4130251061e1f789b881230fbc6d24075839e38aa01cc03909ee01d40318091014204440df813c812301d402e8069007213dc048818703161f5425b8d9c8317026c46b823705ea081c13081f1080a266a0c3c83b00ea01740c3886f012221a401c8154830f08dc34f8cbb0552393203ac03909ee0244434813f18c2050c08681cf00ea1f5417a8a051af220ec4378155939a052e291886c80eb00e427b8c610286073c050813f021a003c03a80371842338a03ac03909ee31840a181cf014208dc048886903b2094441d87870a4615a44368075139a21ba0a0c6970d12236a05cc79118550246048800d0b1600e424580b9022206fc27b8b288123162c048810d0222122c05c40918122162c24580b704861f5205ec06909f6274a048c03909ee04da01cc039021a044404885df0173241c05b8a1d0fa9024601c8111017a0284031809101721a8a048c073012221bc29d803901ea133c33c86ed05e60de40a040bd80e6024443780390222043405e82f3074205063bb8e0f0bc6217a05ec073098e02f4034805d0826217c3ea8e0f0ca902f611b890704b1024601c8111021a01cc263869f012202f405088e10f1a1f5402e8a1b0e9601d205ec09100e600e408884c7157202e6031886900e600e408684c700ca02e442f8a89044e0b6c12c40b980c613e451c84350faa08cc46940918bc601cc2e386e110d200e408880f50f8e131c42f8ab9120e2a24204822717ea134c31d85330a7a01d40518063108e09442f386d280eb1a7c4708ea51af100e604889af066608dc03a8091135e00e43ea82f7066e1a7c1218063049d00e60d7807301221a84199822700ba04e409f84f910be02f434f83370d2205046ab80b900722a2443440398806086c01c41418d3e17340398409031a1bfc31d85b0817b01cc4b3886e80eb207c03a8d8501421f5425b814a812317b40488327046e05040488233046e1f5402e83a314ee04e2048c3a1012202f43ea82f705521a7c0a0c98d032202840f78ad2817b01cc4df87430d3e21bc1d180a100c607bc0a084f91c1e217a048c5ed00ba04e40c581ef02a901ce03984ed017a061c0cd8d8b0121061e05e8073022a0504594806900c626cc71982370476061c05040c9817a01cc352811509e203244d98e33046e08ec09b89a501420f2c0c3c19900962c7a09bc063039e0502064c07309e204546b640bd8fbe01ca048c0730d4a04544df800b017a209c17b8a691662380c11d84f30096024205ec2f3022a017409c86a5134a17b40f740919c0613c408a84bb01be335c0c885ed132501d66eb881e80e702f403982f504663242039c073017a1a7c03a82a9019200dc12b82510d3e0b6c65e865d0cce238434886f680eb01d40c388eb0cc601cc09b83e7003e08ec03a8091039a340443241cd830e09244754091817a35e40488073026e00dc4b64075817a0ce4039803707ce212c05e80c900e60fbc0c388eb017a002c44982cf00920c1c0f285750b22181c03a882f0c8e2a544324075859e07645a889b680e702f434f81cd081a178c039884b048e01d4122821305521f0203ac0bd048e0dc443282eb1af201d44ce4371817a002c44982c10c8e03243e0882f03b201ec02c89b6848f081c1234073817a1a7c0e6840d0bc601cc154866906e21f02334c0bd05ea32421b8c1cd030e23ac20685e3003e3344432824983fa232a039c0bd0016224c11b82330492091454a88650582191c3e0882f007201cc4db407580ea01620e6c0bd06e219a46bc809100c61e8c5028cb703991e8e3d180bd1af2212c4a581cd001a24524cec3390f81252e05e8d7900c60b6c4f9491580c6024400f890704b607cc6ed88651197061c47580bd0016224c45487e50246191c5f48aa706011e8e05e8d7901222ae2334c2f705ea1f04334884b059e0cba334c18711d6198e175886505be251a1b8c0bd06e235e44ce87ef00ca08ea1b8c69705ee0bd471e87c0830f02f434f8187002e0bd4119820b019232f20c3c187039b0b043e04187830e02f46bc85df0d2a29320c3c21b00ba0b6c16a40bd817a20bc0e688eb1422061c08883710f8208cc1058581046202842ef80be86e3177c58a41cd817a20bc0e688650cc60dc44254663830e28441b082a702221f0446b807b0a56084c66d82890a3a29ba1b8cc6b0a5a23ba0e6c0bd105e23c4175837116a62a0c42588eb139a23ba05ec0bd10ca0bac1878ddb026f04340c340bd8016224c0e688eb017a13dc53e82b9030e043409b86690f82177c50e41cd8016224c47888a90fca073427b8ac5035e23bc1df802f126a2f6c1c08465057a38c442541cd801602f444941878502061c27b813f027a018c5844187839a002c4498187027e04f4031824303ae)) (q (ReplayFast.packedGroup 6 0x106408881af0ac61b441df846301661262088c1110a4210520f3c84b001a20f40f386c30d821b1442a8b5b008a14820f3c81d1096079c422817910a61f0c006883d013e213c42081f104660ee4539819b0dde1ffa119c00d107a05e4429837906fe2154382834501c2019405e87fe83e306bc3688935077e183c0f841e782f2214c006883d10821f0c0f381af14fa24d416181f186f62b420f3c17910a6027c42787c31082287c41d81f110aa0bb420c81e706f20e343ff84f703d907c60bc823283cf1064006883d0e0a0d1419e8d7503da1ffa088c70510cd027e04f81f10b1605e4429884109b6211429086cd158a2d6c35686af10aa1b4430b870510ce212c20981110b4d027e26d884502f2214c0f8858b10821b4456286cd0c0e17ac42a86a90d5e185c22f82c316b614c40da86490afe18143ff81e70a7e100c26087a905f6027c26b884b02231734088453f8bbe28f226dc17910a607c42c5884107f6177451e8b5b08be307c36686d10d5a185a0f8c17910a6253c28b84ff0b1605e4429884103e2211428e86cd0da2207435681af0586185a0f8c58b001a20f42ee83fb0b3e07cc49881f0848f17c42f7418586fa0c820bcc2470e1600bc41d800d107a1c0442a837f186224d440e40fb81f605e429f8184804b0fd401580250261091e006883d048e21541bf852d103a12fe49a8522848f14b440e800d107a21043e183271c1612fc291851b048e136c4228a7d012e0a5c1be84e599aa235226dc52d103a1aec006883d125e03a44fa87fe897f1b7419344bb8186000209cca07027112162c082f90d3112062c582ed090a0c3a219c0cd0dfd105628b8b5a879f1a742a78705176203342908d8d16b50d3638280cd081a1bec1a6854f0825077e0f9800d107a07e40ed81df109e170c2d685df06f218ec5668d550ded0cf6006883d09d213dc4258d750ffd0bf635686af0e710906174824085571c1c20a82d914aa255c240866c83e320ec2428ae0826b1c4450640bf937a0bcc1e78913055604d2006c0bf001a3b1441d400d83e20032137c40d0ce507c61c780be801b0034429802f097e02fa006c1f110aa02fc17e83b104de002c4cb87dd086621142e684bb1096102419e8e0f16d2162c3888227001912ee35284ba899f338c0df44bb817e002c3ff8c6d13ca2072219c0bf0762265c00587ff0c0e178c2338c6d103a10cc42586a513c9119e388884c8867181c3558bb50a7618ec64f866e867b210420485e9161e185c2a08e5084df07c4514885483cf09bc0f38d3f16b618a42ce432b8e060d6469c41f1817e0cac429803b103a31b40f8432b817e1c1c35a89bb0c92063a123c52916b504462048b0e817f20fc12380bf0ffe0444427832b108a10cc4298ac510aa1b041d2869f10821f0c6378eb90f5a31fc2e7845508ce357419e847f0f8a033426d841288ff15d42d68c5d053a0eda233c227144208ea22ac3390c8910ce05f87ff048e0444427883f062a10ca195c2470656214c05f8315107e1ffc088884f086710cc2968841103a03a40d38c5514e60c0c184812b02622e241df82e30402220c05587e8886710cc14b8a730a5a2072219c3bf080b06d4291432b8222213c05f87ff107e091c18a88410f8631bc75c832b075e08ec19e8405076e30bc1bc838110aa090e3608242880b0ae414b8939158a128442a87050b050cf63b680bf0ffe0bcc41f87c311be0efc1dc82bf06f202ac673833c865731bc75c87ad18fe10642e48575079608040fc87190ec20cac2d68339158a191219cc2a105320eda195c22d053a3a4212bc5ab04ae16ba16dc7190b5616bc3b08257853e08b2118c5df0d1212d468589171a7d044605f8111048e20fc3ff823104672b14429423190821f0c2968941103907ae637874d05c630da088c8550bbe04442c0820b193612d44c74111817e0bcc42a869f122e04420c7c5290a362d6a088c5df0d820e941798c91197617b40f583511cfa063c06e8959120e1ea410d8cdc817f0bcc12b884f017e08cc088823110aa0ce46bc87a905b62872118c257109e08c428488448463044405f82370466089c12b884f067e01cc7078b0b03d215cc5698a4d0f51044612b85df109d02fe12b884f0bbe095c42780bf0d0e293449d832b0222043405087a9041608c2195c28106560cca05fc2a9156e018c05f89e304361ea219fc3af008e08ec1548ab70bae02fa12bc33f108a095c1d7823b041a0e8e49d8ab684af0cfc422806900e6131c12385c900ca13e41d185e304ad0f2e1808c5318260b8c172802d1c01095e12b843303e631421d1c06918e601cc263806504661ea42f18a38867f091c03985cf05e60c54420833f0cfe0b8c1728aef07420ebc11d8ab719962b721d0ca8908ce293a19fc24700e60c544208303060200a40f981f9067e15d45448409149e37dc233433f85e620fc1d7823b0eee2adc1bc806312460942123c33f10a62b14123438d94e630c440e42479076091c5a9884e848f20fc19f885307421ffc41d8ddf103a3b040d38247077e29cc14b837910aa1a7c42286c1071a212c25984e90a9e326c37f84dd009611fa1c6cc1f0b161bc436885cf10aa1a7c18a88410c1e1e443b987ab0e0a0e34322803302fe33d21d0c33f10a620ec175830f158a215419c8e1e86e312dc175892b061d0cfe41d8e0b1415) (ReplayFast.packedGroup 6 0x2a401381e101b3148c06c41e18812173c2ba85ab0c76391474a861114b607dc515887510ad03662ba88b910da07f4498830105ca0b8c1d040b5804e15d42e784191c8a02a41df83b9057a02d406c81e111e2273429188ee83c30de401385cf04e61b040f0869f0a46038447741e18e0a15d437b863b0b5a089c291827311de3a540708bcd10c9036601384190096280406c415d89d2257a06cc3790572009c20c81e302ba29ac4378d6501b105761bc80270832273406cc04b09d2249406c870b110a1a942b3895e81b313a41398523110a1a94179895f12ea152c08c85210aca14945cb827d1a1a0d445898670816b012c0ae80d906f202d40f0887d09ee31e41c8886483c313c434e854f09ba1a3c12740b583c6035c4438717139a078405a41e398f20dfc56f40d986f2200c40880d906fe12cc40d869d0a9e1c141ff415d862a035c064881101b21a94259895f0a9e057440d88010e2e07860fe822082bb0bac67640d989d2204206bc8730192201a06ac60b0c261e42054c5cf1465009e01380a9126902d66a388848153035c15d8027035e173c12883f307e20f7c2ba80a9016a2f6c5ee818302f6158420d8b690b560354517860b0f221eac55a40d583ee09d4116874d02ba1d8406880d3048e1e42054c5cf0aea158c05480d4816b15d42e78e4504a20f7c1f980d705760af439187630e76009c0d780b503c21c9c3d283f10f32182c51781f704ea08b438d827f06fe15242b0841b0b56091c06980d902b902d62ba85cf1c8a035c15e82bb0e4e1e9401381af04a22da454485ad083602d42b086e70a91035e53e802681ab106c2d540278b9e009c15d85750521009e12885750b9e391401385ab08360354052856281ab173c1288575004e16ac20d8e4501aa1d8c2b181a5036e1c8a06ac5cf0aea391412883df07e2035401385ab0836035c2d683f303c21a0c0f187910c160a1451781f3186a0a7206bc0d70f221ac42b1855d034a231c5a541e38a0215720f0c1e3177e08b206bc5030ab9009e2e7825107be0fc415183f30aea39140138449016a06940db80a5087a22543b485370d661bb41d980d703e607f414e40d784be09ec0f0880f16d102d61dc80a98b9e335422485751c8a02a470c843c815314e42af40a5834a06dc39d40278b9e09441ef83f10aea3914150860b0b9e15d4722825107be0fc415085f30c7a03541f98a2f03ee029439a8cd5004e02a40d283270abd02a666a8e4507be1c6431e87270e461e943b185490abe15741d9841b04ae2efc71680d7048d029672287610f3e0ca42a4873b014a0af40db8497015202d2194c1a517ba095c20d8561064f060c1dc42a18f220a843d582bd0c8a2f6c3cc42a384e6162c30889cd0d921bc40b640d58b9e2a242ba84090b560a7c559825107e60fc41ef8e4501aa0af413f81db145e182c3c58c19118e157a13fc4090b560a7c5598e45011a242c01a873b0e322efc2578246811b10242d5829f1c8a095c3a68765095e02342688181091903562e78a890aea10242d5829f156609441f983f107be3914150860b0be628bc13f81f705461d34257824701aa1342151c90b077e06dc44a42a18f221e2c3d588c70c8a0eec66a88e884a315d42e785950b2207cc0fe861104a206bc14ec29d0eb220da14ec52d1cb221b2148c3b704c30a846f542518aea173c2c8859504ee0efa11ec29d045908ce12b8d6f0e5e1d92102c1fb060107be0f781f31262086442c41f19afa12a20f7cdbf170d04a622e823d075e168c09441e7841609820efc5a9102102fe05f838f05e6273a0d1c857052221920c9c23904a1063e36182f9164503ee11c8aac813f068c1c380fa801b003441d809f102e20fa0bcc4a10a2e177456a413b86a60a0a01dc5110326155a006c00d107a0b8418081f3060604ec0bc8855013e20fc4cb85e318b21ffc074803b103904ee0bc8855031e214c09d86cd013e20fc38386a9072a0d1209dc09f107e05e442a8707001a20f417088450b9a0c044978029031e214c0f3833d0a4a148428b881d16b603a407285e510ce19243ff884b03a2102409d86bd07de30840ef413b883e1084248804d00023a8409d41df813e20fc38385cd10821f0c0ef86f5155e14cc3ad848d040a19f449341e7813e20fc0bc88550e0e003441e82e1108a1734180892f0052063c42988410f861b3436886ad0d5e00ec1ca881d01d203943ff83c903de117c42585310d3a12cc276855307fd063e422817910aa003441e82e1013e20fc29687030d6a20740c78301125e03a407680e50ffe146c291852916b617940f3804b0c9207bc425869d09da25d457282a283df07cc04f88410f860ca420481db1566265c38a89030926272a0f3c51b0a522d6c04f883f0e0607bc193418f90aa027c41f85cd0a8e063a0bcc00d107a24bc5628853013e20fc296881d01d216d43ff411188b62d9204fc00d107a05e442981e7013e1bc4088884f10821f0c36686d10d5e183c447852483cf079c08883b303e202cc2b1852483e3003441e81e706f60df43e188d483cf003441e81110f8630c441d85c3117e0edc1dc8295015e2642088c17910a6044456288548223003441e81e70f862074360869d022221140f8893509d20f3c2a7804b12bd07c61bc837d06f6093c2728a7c822305e4429881d013e1bc460f81e71082))) (q (q (ReplayFast.packedGroup 6 0x6c0ac428d905220bc41085750b923914170827f1241099e2c382670c0901fe03f828c82b3006400881591011003619e800c85a70b4c006432f865e00320c4c189001907660ec800c8d432754006416582ca003233ec9ef00190b46168800c8cd3365c00641ad835a0032030c0610019120e518800c84e709cc241410982120032333c9ab00190e261c4800c803b007400642af855e003210ec21d00191986330800c8cc72c6400645d98bb2003232ec6a7001902b6056800c8cab09cc51a464793be003231fc9b50019038613980e08c7b25f400646399bf6003202cc059001918de68f800c8c6b392c00646319c620032315cacb001915c62b8800c8c473a8c006461f99b60032306c2731cf118064eb800c8bab175400645f394f600322f8ccfb0019174e2e9800c854f0a9c00645ef968a00322f6cd1100190ac6158800c8bd72cbc00642ad84e60ab22f4cc470019179e5ea800c8bb7253400645bb915600322dbcad9001916c65a3800c8b572aa400645a984e62aea2cac8d70019161658b800c8b072c6c0064567954a00322a5c9e90019151e450800c8a8709cc4d1407780ee0032134c2690019099e133800c8a83188c006453f84e618e203dc07b00190996132800c84e309cc138428d851a0032147c28f001901e603c800c8a7b18dc006428b85160032149c293001914e630f800c8a2318c4006450f8c6a00321b1c36300190d6e1ad800c8427084c0064207840e0032167c2cf00190846108800c86d70dac006436186c200321bbc27306ed140e1d287768a030bb427b896b098a07b4047851707f113be30a8d4105f913961bc8a37118502fe1ab80bf0d0a279226dc2e10602307c18181f50f3a183226ccbcf0019135e1ca83d2837b026c0de893c84c7098c006428985120032264c4170fce1044034820d01ce28e447a44bb87ce1312256c07310e1122e1f083e50b5d11b6291889a88bf1ff407f882e889314845cb442786d225cc6ff89788847083c402437386e6003220dc41b0c5e201220dc20f10360e9435a87010dee19245c740318bc600c40f9899e882b153c4e384ef09750e861df82b90741101e2e4802703fa0f2a1ffc40915090fce023862908d90eee57a800c87231c142a7863e841f2b1440c83bb0dc20fcc400802f0a5a1ff449a837906fe200c17983ff0722083c40a43ff8d761b7c5968b8e87e72b1440c835f077614b43fe8a0b013a200a1e7c61d0c5a13521e4c00d1002388474343bb8a4634ca1c8c39110350e8636d8e10872306bc3dd8807077e2f6c1dc838106be0d8c400800d057a1192107c1af0c4e177c1078801005e0e361df82b914da19d2107c219041d0e1e315800c86db23ec34c435592c200321a2c03910ad0cf62ef8dac8663108c621841e85a70b4c1aa83d68653334c2dd43278036004400c83e8863711741f64215842a0032174c6731a56030625488d301260304096c9f3025909ee204889284a3074438483d882ef14f4703417390b61f1c42c8251175e09ec1dc82a302ee05cc48442a3876e0af43938aaa84f71f1c42d885904a20a4413d885f06f20dfc43786c10e0a0d14150c6cd04ff102433b867915f207a213dc859186a1f1c42d82510522131c3638baf158a1b4413d886f0c0e184430a86af10d21e4413f870511ca109c4008065017909fe1dc83bf06fa2362128c85910ca09445d786c710b61f1c56286d104f621bc30386110c2a1aa4357869d130a234438284a109de153c37c8001018619d2128c859175e216c3e38251183e09fa128c251158a21bc432804b1401094618b886910b20c5413986c7158a21bc12880e1100109460918859158a21bc43282a106f201c436084170b4e10cc19884d91b460942150c0710b161f1c1db83b909161f241138325063e05cc1748cff15b50a7643485cf10bd0a4660f8285975e09fe73888d084fb19f4246427b8d9a21b212fcbeb080e1cea12bc50f0476176a128c4b30d82180422982fb0fa9093e3608a4884430b4c00641e38c3a370a0f0c355001903f648c800c81f30f9c2cd40b5934202d206ac36d001902d64b98de0816303a45f4408d91fa14b4419405380a2108c058812e807b009c2ba85cf057602d40ff81f704ee16442ba85cf1c8a2a2420483df07e2023401e842311e6035424d8183030238b43ca403d8b9e15d41ef8a89011a10242d5803d00a6035407c82470636134207cc681095e132438d832106fa1c8a06ac409091a134c257871b02061c8a029c03d07e20f7c204886100a62f0c2464053807a1cb438d805301f2134205ac1e1016a0fcc1f883df057610242ba85cf1c8a16ac51784230c16078c02980fd160e115421e87ab0a86035207ec409091a134c25680fd0f31078e30583f107be1cac39680d5178612b424641e18aea173c2ca40b5804e0fc424d87930f1e1e541ef82bb081215d42e78e450b5628bc479860b01aa19142a186b307061bb2054c575016a02a454485cf077e0af40f081f704ee38bc04641e18b9e0ee40f080d9016a2a241138575081216ac01389db04421c14385890503c62212110c3790c76148c442899914d6078e3738e0c83c315d405a80a91512173c0fe8931060226e41df82e307be0af404640d9816a173c2ba80a91512009c42d81e1077e0af404681f713b603620f0c0270772078c38280b50aea) (ReplayFast.packedGroup 6 0x192436f81790ffa13e42f186ef00d235fc63081d682f306d41d04157904600cc41980d102a60c5c0078027105215d42e488250b2616440ff83ef1ab217940bc8157105e13ac5334179833606d437787fc82af158c2af84610a6a254a0a9c0d1006620cc18b864281a313640198833001e15d42e48823104a1efc40f815318fe03443538c1f1a2e1d8c3c587910ee21eac5628a19060207e419e8261047a231c4478563016621e2068c1530da2207c0a98c1f006620cc4118c7f001e15d42e488250c0e183c3c58791158a1b343b387710f5620e406886a9067a1c140fc8379047a271c09983150519054e117881e8067054c4108179103e00cc10a800f0c460e1c2ef8571001a166420186930b020fb4241844f106e03d408c882f1b9208920a9c179103e00cc10a858b001e20943df83870bbe15c40068931125e166420180290d2616041f680cb0e2a113c11489f6800b0014077407985f60d241a5826302ae054c05085b70b2a01e41494179890200ce01986d9103d02d641c81810e0a02d450084e90096128420a8178816b30d4412882f0492372436686d10cf21abc30a80b5017302e426841818d521b3205ac82f049212344144033806602d410e81811ab10876411800f104a1efc61a8c1f0d9a286436886770602185413b8791076e0efc13080a48303177c007845108b615fc5678a3d0a621fdc0f984c110520c0449882df0d0220844b78c9b0d4a20e4417853b091902d60198823001e20943df85cd10521dec3fe803598de06d41dc83bf125a03ac36d40338a4620dc29085171432300c416401f9d361c8a007c035103e0604411800f003e07f44198071008e29343db81f30b7e2e344c783770559007e40f80b5104a1efc180893106120b7c17182e510422b1c41b802f006620e4291886305961cfc3a2801f160906060c08035103e08745634181830220da10ec2d3104200d440f821d045f120c41b421d806a207c411892f03e620943df821d012e20cc1bd81f9045e1a9a169c23b03e610341678252816b0ebc05a422f8ec6313c1178240843b003c0388047043a17543158a4d0be2181c41b882d160a28a436588390d5210ac1b64147870e16fa007c823006a207c206875510720b4c41083af1306162431d800f028e1aac6ac41478dd20bd40a3400f904600d440f82d3104211743f583af0eaa20e4007882f09661ef40a342d38eaa20e441287bf15f5060636385d91ab102d60c08820806b208c41287bf016a0d6c1af883705a620840c08ac5107230d43f887fd0a021b6460f88331a2e00d2169c0b506be20dc176835b0a061ddc41c834107862734419415f8966057a073c20d00d2039c3f388f485a3127433e41818856105c41c82c9105d04ce167884c8173060405c412587620c62085c2dd148e04ca05fc1e109ad025609288ff05a602540d48839036a22742e58905033622f43fc810b10de0b4426d888706ae02fc48042d18c461682092c2d3012a06a441c81b5113a172c482810b10de31ac0b2409585a60254378889c812b172c482810b10de176c47f82d303361c4416c809510a21c0c250884d0bc619cc2fb87fa812b172c482810b10de025444382e105b2176c1698379064204941684703919e35940f0409585b21c44169819b0129176e2ed8ade8de3069c56445db8a4a176c3fd46ed89be229a2edc83901d20c240f98ace8b970b4c3f188390352148a169cadf0b962414636883918de0b4c44e8d03117a1fe421681648b43177c16c8571042a0dac1c385d308022b3c2ed828b0952168433742d385a6172c4828c6f117a1fe41d883bf12721b4c496855b057223fc07585df0db6188c2b882150c7e0e1c20087d9123e12a236dcd4118bd172e16988bd0ff21f8c41c80e90b9624b444e45cb8fc620e4074892f08cf18bc443442d8da213bc36642d5893a3aaa169c6ed05a6227421688ff05b20b521fcc2d90bbe33a40df42d5861207cc098804d05a90b4e16983f9119e0efc15e82bb0772322c23388bd0ff2145474c88a488cf1bb45c442d387f2233c3fc82d3113a0efc23383b885a710b447f83870e2208840b2883901d224bc184888703e60e3c16989e103c2098c14544678dda110e14b81311712014446a442d8b16110c0fe842d059e227437682d18e220b42221c6ed061110b645e87f918de313c3b681fd077e0ee414b82bf01561bb409843f9917a1fe420c86db11fe178c1fc84c7088617242ba8c6f079607cc0fc820103fa1c64167877f081625742d743f98a2e172c47886db11fe13d425088bd0ff201942e48575086a10b402683ef07f226e42f281f9040207f46378131025e1e7438d87190a720b3c07f87b30eda1d84233823d067a227236ec3af1305172e36d88ff0dba1bb418481fd0a2214e42e546ed81d22b2236ec4a10ff6137c335866f0e220ae454c46db8bba25fa168c8ff17d20b42369cc6f1d721a9a364c3b105c22b5c0b346b39186074c68d46a78d9a345c17e46a3957a19ba227cdc505f6285c0ab8d76830b0e1c6844103820606121e3c44f0caa0f1a2c3c07310f911fe7388034825b04b412c40d381a61cf222ac89d0016206a19ec5c90aea0edc1dc8c5d015e313211ecab5047a16b2068c5c918fe15d47228c6b126226e4184830107be00b417180d115e2287c3d6874508aa11fc0f585ac82b3)) (q (ReplayFast.packedGroup 6 0xe44268806e845f153c018422589f213220b7c2d90e2205ba085cac5021600c2111c69115210876074806083e307c4335420591c60f042538674839b073421840df823212cc24380de839724fc2df41c791de011444241ad8a3e003a0c0c51d001d04d61a98134815b098c4f080ac82ff15ec6fa417d81d2038a0bcc4050771036642f80d910d105ce3c0889902e3105c209416f83a20f6a0b2c5770c16164a0abc56514a504f634a8b010b3904e62ca82130511042642b817310d904164618346819303241be83bf183e39c446c40d189660342073c8b5160503265d783b9033a0a8a05fc5d10061016627980690bc6171420b841100b212e4418409580ba0fa202bc36b001d00c609e809511fe29ac437805700620b8418081f3159e1fea04aca6b10de02544828057019102de1fd8741096e2f8204ac0570a45016620b80e680af015c482805911fe29ac437803105c20c040f98acf1a9d01fe031813880c314b4007405980ae24140188a6b10de0b844a3802f02ad015e535886f00ae2ba40078059113a071437788cf0b9e31f40b2405980b2015c0188a6b10de2ba400788bd0ff21b3449880970d520d8415381f306f22f4c3d7851d0211016601888bd0ff20a4202bca6b10de1b1c01882e1117a1fe447f8c1f060207cc2ef87b900ae22742ad8285159e177c2e982cf070e17c431f89d10cd9015e47f88bd0ff229ac437803105c20c040f985df0f720c0c014831505b2287412d825300c6089c120842d0ba616841c385f1036201fa018c031120a02fc082889d110e22f43fc8095103601cc03088cf00ae003c36681af14fa24d435682c3052e113202bc887012a206c02b88ff0582221c2ef80b7162a1eba02bc095103629ac4378031120a221c3668c6b0d5216ac50885470f5e070c03b805709860162030c887012a206c535886f00622414034850918e623fc574800f18d601842d587ae820b04144434031827a00c4443816f0a1223fa0b7ca6b10de221c005889d017e00bc3fc87e3001e24d41bc82f30eee101c0abc363035900c64438031020b0ec404a8454806300c444e80bf110e1f8c0078a7d126a0ae41bc87dc806300c405f8a6b10de119c44e802f11fe233c01386308063119c44e8105017e221c535886f005e00c40b8881b058225c43d7821b08061ccc6a74105919e05bc05f88870d0e1a944788467113a05c440d82c102ae221c05f8a6b10de17343fc8c55094629f449a80f502fe0de408289af0ea21ebc56d850f0cd105c6535886f117a1fe42968033125905be44383af0eae104c263807304ad055e3f1800e817f148c05f813d812a206a05fca6b10de241405f88ff01932ba407140bf94d621bc44380bf119e0cfc0f2833f019213dc05a828101ea128c071c525001d02fe535886f110e0324263890509f601a414380b5038e338c00783af15d2019450a88fe816b2c2c0a1813d00c61222019c0e9001d00c66758d4e802b072c007c0151072003c5628030801f005441c80331066003c1ac85a503c100c600788370e1a00c436f861d1ab100c641b86b71ab100560198833002a03342e4863b0aea16b4113800f0062208434f8cf08063055c40f80331066005406685c90c7602fc41785750b5a089c5428dc90c9e02d400787070dc20ec441287bf05c208ac11482d90d361ff422f8a8b10d600c40508171101a0e2c0d987750256038c38d4157801e1c1c1d88319072a0a0a00ac0b5017e003c383803310661b041ca8a2b049e1bec410868b007600541a5881f18f2078205fc00f05b21a74383815704da05bc0bc86f30aa620b41958837017e00cc419800f18d609cc40f4179801e1b043b7416f8d3a093c0074157872a003a05ac00f072a003c16c81571042094405a85330a9a153c417845f09a605bc6e4834c82df1c1c27a84a1148102d60078707006620cc38986fb13c218ec0668a85016a20bc6e484f502f9055e00781570d3e0e6c0df8d311975055e16c800e816b2804220804a806700cc41b8863006620dc310870f001d00ce0078033030202d43888221070e08541578178816b1b440c08033001e20943df8711016a207c0ab86cd1432081427741358e221acc09a4157801e31bc2bc87fc816b06040ab8033016a1aac0b78a788303003c1d8831902ae00cc00788250f7e207c562883903020fbc1fd882900961734500882f1b92107c21086d10d9a2afc23180211bee0bf46a081e083031b4440f860714322b8c180416f85de0bc43db822302dd055e1b38033001e0e54121403380660e1c019800f03c208840ab828b04c605e611082930ae2177c45983550b3202ec38386a282af00cc10a40d187f613ac262403386ce1b44019882f0d3a1b3400787070c0e1aa41ca86f90a66055c2ae40338da2131c0198413105230d460f88250c0e185439c877d01a220840bc86ab0a7638346db4179898e104c414858b001e20e438385a70b9a372419881578922004a068c00f059220e438385a71aea1ff42ef82aa8067003c1d880331042034440f83191315034641287bf09b624c452f87fc806720943df80330ffa034440f815398de27e421640d1801e0ec418c8a0a8067002c007c153006620cc06887bf1046003c0ab8839080e207c4e6874f106d055e06880331066003c4118153004e20a418b88370d6a055c3038d590e02) (ReplayFast.packedGroup 6 0x148c386808d033e018444f87db02922774405408d8e1a0ca4363840501190ca629183290c4e011c31984df03e11016291870d106a0ca43f688b10292277440a419f83fa0d6438686bb033e1b7a05dc0bb09510ffe1068dba87f3033415b42f5896613a417f822f05ea239a053c20d014d0fce19c839484cb09b4132824d02a20d3a1cfc03b0735065e0af887f032e146c1cf43e989c60f6e0cb839e8757137444943a187420eaa1e2c63b07210eb619c8776875706b45af43a9920e30f21d3c33d0729075631d83ff0199056e0ad81d483af056c0eb41b982b614c2007c1b9001d06ee0dd800e80ef01dc007416b82d6003a03dc07b001d07260e4800e8387070c00741c5838a003a1b2c365001d0d5e1ab800e86eb0dd4007436f86de003a1d2c52b001d0e86297800e82a30544007416982d2003a0a6c14d001d053e0a7800e873f1b842ac404f8dc2013a018c6ff00610e7637a803087371be401843958dee00c21c8c6fb00610e2e2a8803087131c2401843778ca600c21b5c3a700610d9e1d4803086c30e7c018435d873a00c21adc3ab00610d561d6803086a7154c018434d8aaa00c21a0c39500610cfe1cd8030867b193c018433b8c9200c2066c0cd00610ce61d2803086631c1c018432f885600c2195c6bf00610c8e35e803085ff1a7401842fd8d3e00c217ac4eb12c50b7635a803085a70e84291425f9092097a165c2e10b650b262ba87cc81bf0bdc06f42c3870a2f2a0a4c01f029108161e282048583002c1fc403d857a00f2156c96b19d90a9e1ef8952831701c41f9405b80b6062a0c4c38f031108c634b82308537177c36b4289896e34d2142c6c5097906463618190849b0be433342138bbe10e20d0c40d13d504f6167863e801b0e1c00640b78c3a0cea052c6a516610216175877680df03546d340359a0e02da011c123055a19a200fc085014a008c0ad801f00de22e43fa8035059600c463789f9050a221434f82f3122e21ea052c02302b601bc00f8035114602140da82d307720de436082c906c2179c201813d053502162928023803e01bc45c87f5006a162c00780e9034e02146378309060604c4011824c810b007c03787f511722c74007406f8a46120c0da852d077e003c074816304ea0c22019c9ad0061007e0198c6f036a2e14042892d01d610b449c837918da003c01a8387003e171c03781f30b3e2b342cc8d3f0d1a1a541c4406f806606d45c2808500dd007e0198085036a2e1400f806f927230bc60b8c5e803f0a2401981b5185e37540198c6f036a2e14042892d01d610b401a81f3028e30bc49c8297003e0df40f5849f0b5a1ab419140558e362b6a021c54d006100ce2928033157d00d61608035008601bc00780550a5a22e202ac213006a251c1718be901d606d45c28c6f07720efc15e81fd00de029455781a103061ca402a85610b9e10745cd403584261fb4458803505810a2633b86cc842701bc007852505860b74037800f036a24e41df837905720d841538d990a3a1ed4109807b06c20a2414985fb0a22360a16ec2c300de003c160851d036a0efc1dc83790572120c021800f0d820b242f38361126201ec0f985ed05250b0e037800f0586010c29282d3806206d41dc837906fe120c164c00f110a160c43d42c3806201bc00782c1036a0efc15c836109060a9c47e8a290c6a181c30f87b48583038c037c06f05821fb40d380e9077e29cc14b83090262110c5c480230156144a160c06f0fda0b040d380e916220efa160c06f11621fb44a0406f834e0efc0d380e914e60a5c5f4813117122dc403742af8a2e0562156c53d0a820562155c26905110a6e31e86631cf50a5607680e512050a36228882a850f00fc0208aa30f95029618082e315e21c6439b8adb077e0edc0db80a5053611a2142cbdd126223741398a568507297418f829501490a06380803084e7323456d41f5805207d41bd80e5118109b61b0800e84af0d7400742518d8200c2127c379012d0926167840d065d090e18f890f1d0a2efa0c8c269032108f638280308397307c30b401f803e2352042c08502fa010c458808501c2227c21d83df07c20c0c184892f0cf607cc0e585cd144638942458421083e0ce451387970935038628b84f507f612842ee8b59147a14841934085927206d41df829712b6003c3e983e307c202144548dd102ee243401888730a2a1b0405182bd0a8d021602188b101a2227c0428ac5006102160da83bf057224e41bc804311621b1c04285cd0ba6033428680e0810b0f7c1f08123083e12442ef80851b3619bc30d862902b1021631d8e250199010e36383b1010a0f843e983df088a010c49c81b5077e0ae414b8c6b048608f444f85cf0886288c62982ff19de1e82121c37907c60f844548dd109a21334486803101ea14cc439869f048610cc34887828487111c00385c91c4a122c55a8e43045908f61f283df09d6021c2e489b91c4a122c2c881f30c76089c30385e30cde19b412a84910ab610a42b0869d1801021e27584b3041a21fc20885190a6603d42b0812f09222b9a042c043036a2e1436940439432010a037c0ab11a9010e021812318d60c0c18080e903e6003c16783610a4e17a428e81588087286463f8c6b18de0c0443586cd0d5219dc33c86ab0d5e00c436881f90c1e163432d803f0086020404280871c8a)))) (q (q (q (ReplayFast.packedGroup 6 0x22141708947060207cc02d81e11032022c47784b309da197c0de80a10c6e11e4262408b808a05ba02dc8fd05c20c040fc892f0aea2bbc45c87f518de313c38f871900b623bc545840901fe014c3cd405b81d2016c3cd80e30366125c2b1405b898e0b842ba8aef11da01440be821f084a0fc4457405991fa15d45778049113622e418a800b1032016447786a5001620641c782f3123a27c467182d701ea06fc3f981c906ae0f4202cc5751512293c32081ea8093022c04e87f5117223f4436801f1032016457d888500e6131c02480b70aea019402d8e0d0dce293a02dc7f5119a0f2c27c806903e607f463981d90b562174630805b01410126436801f10321fd445c805915f6221403983b9076e066c05780490aea31740c386ef1199061e01e8e0d0a8a2352024c3af076e0ae411d8ab700c6012202cc5c900b202de1bc837f0afa221202cc86d0b920ec400f88190b9e233402c88ef00d21fd41dc83b7057202bc024888505c2040c1618c7911a90276045809d016e0a74434885f0a461f1c42d8061035e31dc0c38523076214a428d8af70abe158c26a84930bca17645b388e90aea31741de418790be148c1d88027126a0dfc42b851b0dba065205bc523016e23241d8801f0846018449a837906fe220417980731c1e1dda05bc52300c20ec40178187035e0a94116820f0a52146c26a82a70fb6231420384b3082e02dc1a1808e854f009c26f82d2845b146c1e7420f8dbe146c35b81958a52135204ec52301160274107801f10d2007c3e3885b036a10641d8822d032a14a428d856307b6135463b85c90aea17942258591059211841534195836a0ec4294851b00c2158c1ed84d518ee29f449a81950bca02cc30988e8845b007c0da896710c90276045822d013a0ad4432804506890ad62638073013a2c82156c37f126a018204ec061035e0a946f380730f96027411284070905027603082a5055a027443e42ad80e60a960d784c70a760efc6e88dc717b624d457f838108c908b60308e15011621a426381ab91621fb403981a195f622020c3c52901fa146c08884d48117022c1af89a112e6329422c40a986ea0c32043c4eb010e061c262408b91fa06ac46680a9077e0edc0d084d9004e022c40c81a7048502a60d588cd11fa08b41bf81a1076602a44428e05054908b60d583b9045a0bb469782ad04ae06bc27b422d8772206449c81a701c506ae47e84190fea08b412181ab07720efc1c1837f110a136456d877d048a206454a81f3004b26e451786130049090e1768257061908b60d083b9033606ac3778819036a038a0d5c19b034e1bbc40c41a186f20dfc073c0851109022e29180e7011623f2073c4f701ce12dc3c484c507de07cc4dc81a081cf13dc6dc408b89ee022a03ac4f70356074438882d907b2251407388b50e2205c433882b500ea02820d5c1d10e220b641c983d88343148c2908517172e137c0d0823d0646107a0d0c5230a42145c5cb84df02e2068444d840d114d068629185210a2e2e5c26f840d0dba22141bf892302eb05c4336856d0cdd05c6291860708f6000428b80c30fea22e43b58b970bda23f40ba889b01c605c421181a7032a1b746f38884832b28bc1dc83bf03ee07fc1c08383057a09d4391816102c6033c38d417182e2030c29186070a2e1dac47e85e309ea1284034843707de06542e48a7082eb05c4291847b0a2e030c2148b9682e3148c23d851701862e5c2fb876b11fa17b40008607119a173c0718171026a31ec43641718a4623342e788b90fea226c0b8822702ea22140d086dc82eb0dfc12183b7077206ac15d81750e7506862e785751512164447783ef034105c629188cd0b9e17943fa81710aea28bc164859103ee0fbc1f8822d034223ba116c575007a21842468a4f0dce0eda0d0c4e914cd05c620682b702e217020cac0690dde068458540c3995e000628b80010cb2195c00884a1047a13d456a4001832a0044250823d0ce6128411e83a907160e4406184f5000106562f18010823b0bf41ad839480330064193822f05fe137427384f10722065420e833f02390046008894f0a2e1daa080c2570621006e11782ff0739004628b823d08f6181c08085390bda360c193801100360064660815d07ba1f042e786cf0d5219dc33c86ad0d5e164411680cd083d0406291860702021b4447e41018a4611ec29f85e50bf217dc4a78100845b10241f880b981721232080c23d0c0e148c3fa88b9119a107c025857502ba23bc5448409149e28bc0ed829f0c8a07fc3d687630e3608b4257810082bb08bc17f815c87e70bf41f944298bee10a21f5c51709ee004400d801907d612ea027c2b5009e04b4031835d86c20d7405044298bc612843888980883f1034197839d072a15940cc8994883b05645af43c186560c8c6c1439791c60e5c1e084a7009e19ca20ac2fd067e0e6a208c32f0d1a0cac191832701b50c6e046832f0e1a0b740668341072902361ac808d0a461c3428d852900c21aec36f861d0032004400d8b0506361de41ee83db1a96011469b84ab12f610445c743db82be0f6c43f441182921012046c51b0e1a02341ac84050a461c3c316861d0032004400d831b160a1b544bd8d37008a1f041768452880b14a428d86b903c61b7a036c61300da0fc4235408d8e1a0234318419f8e1a304c3038b94811b) (ReplayFast.packedGroup 6 0xd72057c03b11fa2b141368181074a360c07e80af04a209940c083a503ea360c134826d0b6e0d1c3da814d02d204e20fac881020b043443488b10fda093a07ec3390b0902be44b83a50302088402b8d830d8609a429c824d051e02bc03b810480770434434802f04c2225c086852301fa1b1c02482dd10d2007c40a81f511020bf4179833907e60e6c3ef878d007616a41a841f581fa098444b810d0a4621a445887ed00c207d415d829e84e7025c497893106fa03940768272853f31545ee88dd126107d62918261112e29f40304111877e025c49781f5126103f60868869005e098444b86c700920b741b180fd1a720442130c70d04c1099617c82648223044428d8d8284c309844ee8815021a21a41708aa100c10a761a0839a84c7178c71e80690a850986317888084730cc4326422d84a20e441ca82ff0075087e0e483d0821b043440b8896842f279c0a680a083db03343398d2b094e00c20f5c533078906fe0e480a082af17dc1ce839506c21d2a086c10d0a4623f4562810d0a420f0428b8d8302ae0bfc17681ea82af043429083c1037e13dc28b8d8302e22eac19d81570d160cbc03280bd03d9055e1ce838b02ad06fe08685170a42360c29188fd09b2090c45887ed102a069c0df83c101922eac440833b07e507ae25986990bfa2eac00d41bf821a148c0d9cac511f90436121810d102a3b0447e804905ba146c2948d8303660a0468c41b384863b041af88fc821b06fc0f5888105d62a540d9810d158a082617e8339066d07ae26c88b103b31fb414841bf91fa146c2948d830092090c0d782dd0502187419d82d30dbd06ce10b82090f6906ae1ad83348343183419a415184a20d9c0d0409d84a20dac04e40af84da05440a78d830f6a09a403d828e800b1fb45ee8005076e0ee4057819a800b1fb44588005036e37541df41a184da05341a5400597ba0dec39d875d0e8e24bc4988029003e21e41658a7d0009066e2e189fb076d0476562832f047a09442ec8395017e0d9c1b58d830776028202ec01f102a0cbc06681a106060c0401481f3081a1e0402e84f7047a066c44085bd023a02d20cdc1a106020c0c01481f3081a0cbc066878100ba08f445887ed04a2006c0cd88ea80bb30d400f881511621fb460f842d01961ed402e85b908fe22020d0c2df05c20eb4440419b85c22ebc1488103047a0a8c1bc83948323066c02481910fda22c436e81a08337225c0d5819b1126226c29180450dba21c20d5c5c5098e06cc024801f084606ac0c8ca290c0e137c4e681908367137c22888970336226c291861d005e10340f8419b98d617620cac523184504be42b880101fe134a08bc33f05fa0e5204cc4c1080624446bb4031865e03341ae8411016d0086466837911721fd440c8023003e21b408b888506fe0df41bd825109b2008404c812f11fa079c2f0881300de06e4285850506a216a4018412f836a0efc08cc2bd15b61df401281f703fe189448d812e813318641048219096e1a643f080990692114422d81b904ad008617f88ef01fe06d4095812f0042246c1df4117822e1a1c17e8cad0091045e6688335066e1e3411b885d152a2d4c08c811703e623f403280a113720fbc3f7417d804e05f440c8189803e061e26c886c82fb17242ba82610832012c013858b00920de445c87f5024605f45448409044e2a1431d8187110a0df418e822909b2134443684af12622bbc4978c4f0e8a1c8c53e84971c4d061e17e822306663a84018417d809223bc17f87f500e622141be84d910da13b459589311d6e14cc1a681f301e216540d7826d02fa217403d82ab1ab103c61df80f111a905f6442837906fe09442f5417985e22d72036c49300d9049e1c588b480470bb401140ab8a2e1122051c33b0839008e00f82f310ae008c348868b0a4606d40bc837906fe0a0437e839a8047007c01182fb05f21f52011c02301c6007c09382f310ae0dfc011837b17320ec408483790f8e1a4434581a7077e08f41ca839b067a0e2c05080a311a9008e00f886d024e0bcc42b837b06fe2e641d881090f8e216c34a81b51d82307c61780ab10d2060401140ab98fe345c3c887990f3e03c40558c250a9105be0668394824f29cc49c80e281f7224c00f8864816f03341988394813f0cfc1c483d8813b098c1a4408b8016206445b87f280df1f5c2bf8d5880b70bec0a7834a80b303ec4a8401785e608dc00b8ce2801323f402487f500120f2c44d88b90fea07f410081f90442016417082e503c22214392800b03120e3c11b878510320f444f0814900b5016644d81fd044207e40f988b90fea0c0c02c881901d21e743c280e300b707f4037822103e623342f18253044e016c0dd83d106f20e642e1888480b7089c466897712da08e444285750b5e01142054059860e2332004c0491136016402d80090601016e170808a8013016400484c711721fd447e82010832016c40c8c6f03f21c943c2840f0e32012444d830301d2038c4d8847d110a027c3cd88a50b860c8410f829f024e1bac21086b11159002620c805900b6206447e8049113622e43fa88ef0012022e23e8884801331bc1708931151603fc43581f9070a2a8c0048e8280b723f4024889b001622141708947060207cc0f0805b011623ba02dc221096613b432f81bd014236440c94059883223f4024889b00b2)) (q (ReplayFast.packedGroup 6 0x2fe17e841a8157120c400409f970e0cec01d403d8ae615d4197869880370e2420a8127013d000600080ab071202fc1c8801b007902fe1c4838b116a15a41ec40af89e2281c09b40a7910a23bc69e80a700b902ae1a08000814f074c27b8e2a808731e4401403d87122b0200dc33d13c10066128829c8003148c0218001003e008c00c801b10da221417e8cd106e2094419c82090d3202143c687e107da03741a8401b800200140218019062e136400f812310ae08f40b4813310ca217c0ea803a8033010c0008123000a006405380ab034e08f40b488ef01fe00f427a85e30942006c0328955086900f647780ff047a008c466841303aa094401e83b506f20e541c88c2d065d00f611e82b9007a0502055c0430002006400f824310d9029e0218001031200660218001000a0c5c00c401b847a03340b880a680330064167823d0185006607181a714e62e641df837b09b2038c0d38b85003e048c42f88d5047a05a40288c2510c900060008819000a0c5c000801909b2200200cc00110321eec403824d000900060218005003200041a2801b047a31ac05588848037010c00c8001068a006c442823d015702ac01d401b800a08f407181050036131c05780d70f96079200dc23d059e104c00d81ed019a103409083f908e214e4208823b017e2db200dc5c90aea39140f283e10006001c1ef8233113d006627b896b1b3a050c00d8b0b0ade098a000c31500020424007cc7900090006002800f047a0004081815d0032012c0664103919a23bc0ea823d02060dac1b380a1094e0682081c23d07220e2c2b281a0801f08f4002800f10b6041442f81131a2e15d4025815d10ca07a463f8c1f149e08ac0b6400f8086001407181050206057408685210096003c1934103859e104c0a88103065e07b4066840d024211c406d84110d2a0502081c2e1062a1724143810303ca0f841ef889f16ea09fc511819a82a322a43f281d8828302fc19780cd081a1e9c6958a608267070429c8132818f104c06381f48243033413740c381862132000c2cf0002213204ec26d02a202740504043847a148c0908169008604841278223049e226c002861103fa3594609888d0b8e0502111c85905d605dc54b820883570bf40d54043847a04844388805000a05a402185e30283128429085170281010e44980ff111a104c0ea804307220de461383250812089c15b40438a660e2c02184d3120e1024130414182e22d7c19d866a824313dc09082fd016a024c11b835b044605046ce81430ad215bc1cd4121824208f43778b0b0036098e2b4836b06ee0e42090c87109ee093c0028c7910b20a245f6812084c30cbc20680cd0f4e34ac5af424f88da1364127412189ee2a3c549878912d6367400d8aeb024215bc086424f800a1f3c4448859049b079407141ab846e06aa0fac23b07f107b6066865c83cb345c56381f90402307c63f8903052a38da0ecc92f1a2e24c40728c4f183e31fc39c41cb86560c8c0ac41c18a420aba055c523067602aa089c251017e17642908b60803714841f54019821a13c411782ff00361a3c19584e10bda006408982d08343000433e417f86aa02820bbc2fd04a200ec19c81a106a105a6290810d0a2e1072086c3230676006a02ec523103100ee12883f280530944132400f865602fa002c03b11fa2b140028029007623f40868869001e31b440a805d05b20cc41a08a5512ae028419e811f07221a2417f8263078e155a02ec10d007623f4434800f18da017440a4005807623f40078029021a21a445887ed112e007c0d78815000a01cc3688c1f18aa1b3455f8563077e24d433c86ad01da118c05986db052e05dc47c4005912e00a43f688b1007623f44408291021a21a444b8029007623f40028880823f09441b583a6823b06bc62a86cd157e158c35680ed092610b40e586d0822b0cc410683ff1a5600c2088c4630931042e005838f03c216c400b89e0805305a4014405d83c2042a014c02900ba225c05ec38900fe027c45a838b04a2105203fc33f0712002c17e81c113c208dc4d4833504460bdc20a822f023d017602e8029021a21a400f881500e601a427d84c718e602f4546806507fa03342d187b480bb00a417e805d112e0cfc16c84ce80bb2324014803b11fa0434434801f102a01cc03f811100b901fe014810d10d2007c40a8073119201fc088c1e5038500a64408029112e043443482d9125e225c1c4800f021a21a40748815131213dc1ec865f06b900a65d588b1021a21a43f6800f005209cc0884029807623f40148105818604ca014c8b10fda09440868869001e2324082811505fe0cbc4758e47081224c44978c55005205fc38a411587360e54299822f0c760334475827d149d02be08a82f480ff00ec47e80cd0239003e0b4807f05fa003c19f825105e6338c1ab821703920b5c1e8400f80fe0434434803b11fa02bc44b801f102a01cc02e800f0dde232472381c385fa0bcc19c8209066a03d4113871c801f0434434889700fe007c40a82fd0386003c67180a083670bcc1d6407f80fe05a601d81b280ff22040868869007623f405788b10fda01fc26d8814827303fc5458409156a2fd207ec2d9081a0e240f64015802a0e241a0835707a901fe44080af00fe225c0718881116200ec0ec88fc80ff043443481c506620b641ec837900fe) (ReplayFast.packedGroup 6 0x22d410f404398d62064058803385b20cc41a0825106ae00cc1eb868b138a07241a4822d042e09ac2d4403d800a0084012803d008601a638683590809019e336851b00d1010e05880bf008500f601e836f05ba1c34033406986762d82033c6df035a078a01ec1fd007a015610e8308807b0dbc1d880bf18f2059a019c33104a20d041ab811f07ae0e6c0c681be8053202c61f8876804b008411c8021000a0094014802b862e21b2014c00b18f20c5c44240258b6a008601080050052019c015803310b20c5c012889a806702c4402402b80420014014831711360b74140802b01860cbc20680cd073a0664483866d0a0a2e4a015c0010042001401482dd050203741af885903fa24c443882fd145a0bcc19c839f02ed009e17783e6804b0a0416e835f01b90086010800100ce00a4002802b004a00f401380cd004e00ca01ec8cd1d82202a012c02b004200040028067005206bc01e802700aa1f6c40583bf077209dc012877d18bd00f614082dd00ce030c1bc84be8057008400080050056019c01481af0e9e01a420680cd007a181c1df82b914da19ba01ec005000200a401580210e9e25ac04485cf04a20bb401e848e81132334040c7db113e0a4404e4069804e0c5c4664021800200140338029035e020403480890c22008404940898112024e0668033865e06bc49a855f06f200ca044c1af0da2008620c802080d30014000802900ce00ac04080690bc61bbc12284f918c22a7c48381d70372096404984a5085e195409684fc8067094401940818bc606bc1408081011201541df86070572146c33685290145022614082dd065e0334061839d0332022428d855680ab06bc1df85c90aea06bc1dc8a2f03ee07fc13a816102c63914717817b019e0152040c2810bc601a437784f90a3631844838cf703ad00ae0148001000a00ac04a83171032007c436402b85ba00040028067005206bc140802b010220043e3885b12ca0aec15e84bf06f2030c013866505762e6408c4081803e31e405f80ee80570a0416e8001000a019c01481af010200ac6c580c280570d143e38001000a019c01481af004e15d42e480d907720efc03485e306f60df415c82bd15b61c9c3be87b3005607cc0ff827704aa164411383f50b5a10fc322402b804e06bc51789b90c2609e41fa802b02c5020614082dd097e251c1bc867f01861724722840680cf01840148001000a020406383171032007c01181b510da039c46680f1110a06ac033802180420ee2033c2fd00cd03c600f886d036a008c04283b881cf007c43681b50046009c1dc837901ce021612b831113fe053c30c406794ea0214033817e811312cc2758089098903be401801f10ad03965d788d0818f001400080290102090c04a409d90ee031c2638072812b00e463587f5080e02540d98884812b31e401c40818052001444d8c6b10b2184418c82ed13420c440f98bed145e12dc1978080807300e4084408184a2053c34c834b069e0dac3018270805300a4140863080f70dcc6e54029820a00a40c48105005200040028ec10046048c167826d013a01dc04085750b920ac4134807a8103176403dc3a503020562014c1050002001401487f5103201ec44280730c7221b404085c9012a23341e581f30d4102562ba87f502fa293c1dc83b7053206dc0d288d4810301cc26382fd019a04a411d82490552217203dc2cf103201ec04081870b9215d440c88b90fea0b84498892f012e07cc10081f901ca0dec0be871b0e3e23343d6875300d2178c12a82271546041c2d785ad0996091c3224081865e10340668781010221b4108878904922172040c32f035e22e43fa8a7d012e0a5c1bc837d04a200cc078407b859e206445c87f51c6a21b403d8931125e025c0f9820103f205f43a288cd048201a44a1407b85c2206445c87f5081a0c0c49881f3040207e403d8744805304140008005005217242e38081035e033416781130da102062e48e3501020e940c085d916c10206368858d158d01ee19780cd0f02032c120822707f2025412a4029859e01ec36886090c1e020440387bb0052040c0f283c9100500a609387bb100e183c3048607079607cc10081f9183e240c06581210051020603d86d10c1e1824077808102060d141088601152a21da081c1af077e24d414b8bdd183e375447c4081835e0efc49a8297183e286418081f301021a8444f40818f1607943b88081057d03be36886071c6a040c1678a19060207cc09b826d00520a4c17d80ee826f1b443038e350206286418081f30c1e18241678121113e398c27c80690bc60a4c12a816b15f9048650c8a5d183e1e4404b888f10f204846ea407b8da2182430781371c6a01ea09bc1af14fa24d42af8cd5183e0a5c099c18311f101ee368860700f6040e167825104da0e940c08b61067609a408140ef80ee027203dccd50c1e18243038abf0d9a286433b830115de07cc2c781f9026601ec35383e110e608cc0d9407b859e1d2407780cb005300a4136829300ee01ec04e82f3108504ce60f8bdd14ba066c1bd87990e460f846d54127900208445f9412187660a0a082c1050009044e2b18607178d04364d08c950621041626c889b10b2041444487cf03c904164cb825104da0e940c08b5f0b7614e419d8103851e181403b86950139037636f80d78a362e4a061c32f02dd))) (q (q (ReplayFast.packedGroup 6 0x209bcb53000104d66e28000826304f4000412d99be0002095cd77000104a63158000824f15c400041258c460002090cacd0001047e6d1800082332dcc00041179a7e000208ac8a30001044e51d8000821f1dac000410d93920002085c9c10001041e2eb8000820b32cc00041039426000207cc0050c2d03de0028b9081eb293400040f18a960002073c61b000103762cd800081b3082c00040d584360002069c00507ed033e2008000818f100c00040c38b2e000205fc599000102ee2cf8000815b1604000409d8afe000203dc387000101b62ef800080bf189c000404d84320002024c3fb0001011e2f08000803b24cc000400f801e21b456281b2801f00740078043800201c40238a4d043203cc39880f8801f003c084800880630cac1918b60803b21b40008071008e293410c8179061d003e0008071008e0a3456280cd066200c44a78d7e8013174c00040058b160006004800511120004007800b100d003e0048005001e2224000801d10b6033c636862f117100060048005000221cc00780ad10b60b842418cee801300045628048800b0024002804310b201ec0694043801e18e2004c0050016010a002c04d000a031c03d889a800b013402185b5000227f4000800500be1724004405f800202740228ab100020014112805f0b9e0026562800880bf000456288cc809b0134000800f158a01b2026c00f0bde031c073886c8087010c067809d00020134051862f019e000404e8051958a030a026c043019e027400080a3008601ec0008d33019e003c63688850442033c074809d0352000409580f7000a0b844358c6d0fea0c140fc871f0e3231dc67e82cd0e3607cc098804d0aea172434188af0d6202fa026c04d0fea103402f8255119a089c028879b0b85010e02180bb10b2003c06385f3113502fe07a859108c2158a05dc00f008602ec06a801d01b902ee0218001001e00746114043800203c421180d9001e21641b98211017600142e4857510b2003c1088001013a21c4022889306e6265c081807d145e0b242c8828b04ba010c44683f1017e1ac42fa40bf800a17242ba809d019e06a40008c77008a003c39c87210ebe02fc10181dd03b61a0c2d686e3063d010e002809d019e06a402140bb8002027443880451126065c04e800f132e01f420682930516041423980ba820b2a6c5c341038d8e03d42f28b8681eb027406781a9000231dc007844b0ac503c6056800f01b2039e06a80dd8e1a101206cc00f018e226c2f7886c819f018406780d3818e0004024889a819f018400280c7019e21b400080d30b920022069c0c7001e22446ac40cf801e17ba05fc1cf01a604aa058c3a503023622056c00f09b102760638001009211b403a800f0bde0274056840d001e148428b80b10bda1bb2058c5230a2e2e5a056c00f0a4621b440c8885016222e405640b1987e015a056c0e305c200144358711001e0884074892909ca07cc05681710515029661f80e2813b003c085408f814a34a466b408d8a0e021e1f484dc80f7003c241406d913601ec42c405980722162010c1c50ddd003e00280bf0042003c0008049026a11b2010c09d001e205c00780010092226c010814510e10086000804911360234010800f008a224c2598059082e0bb40478b8680b300040d4800518ee011444987cf111215d42e4835f0086223403682ed062207cc5f689c302ca032c456873905ce08a4258855f0d061b9418f4043896613ac0438bf103e60432010c00f0002023405880211032033c0058885008625ac022805911dd00861b48d15084e32944b98b0500420f9c1898045098a13b46ed40cf85b2000440c800b110a25ac02288ef09da13146ce8475027e06e408785050c3236d4183804b180d02c60008049001e02be6f1889a811b0274007808d014f0494697408d80020124034c0611135003e000800500d2055404e808d001e01a402e80b10009023604e806900020124236800b05b2148c4428b0306f2230c05780a680d3000400289cd00020234024885900d221b2046c08d018f2b14000408d80020124007800503fa023405180c3063617240cf40c38fea22e40a48818814722243e781490845023600780a3000200140fe808d128e0c246298165182619ec34082e105c60b941ef8613018e363c061803f12d21f92061c0ed01860a52063c19f1109023600080050b92173c04680431199028e0008049001e00140fe88890f9e028c1e5806d18aa0c04184824b02ca19ec17180ed0e72030e38c853704bd028e00285c90145003e002800f017f18445148000801f003c000804910b221b4386836f0809003e007809d80022734002400f817e0004024800f018611f404e40c38002012444d8191074102fe00285c9000201240fe80bf001e02743178008817f00040028049113628bc017860706ca083a051c00100921034007887104760ebc1d1409d910a0dbc0b34021974a0c32000c00100420884198834103c20f4a04ac33d0cd9024e17e808a80bf03d407f815f11dd0166276805f1b3a06f40a188b503262542021c20d0dde25441628058807b06ec0df402b819a0cc419780b7022e0d8445a81151016233443b87db113e136a012c6c906010006000802106620d0409d4001804a00840008005007a010c015408986ae0d0412882fd19c62964179814d042e) (ReplayFast.packedGroup 6 0x242e682870052200c439887d18de03a42048303061219fc17181fb05b500a64988c3f03e6063428b8d8880230e2400780108027000400b800f00520052008c35d094e0044009401b8002005c03d838900da04c4006817d094e0d7401e838b07361a3405f40198012000400b8389001e217c40085cd00da0b640c380310036215c00c8865081203fc613812f17ea0de40f54019871208bc17f8018803b002401f80410e3a1f6a00bc00100ea005c00e800100da00ac0008523158a0152015c711001e05fc4c38009072e039c102401d8002038a00bc0010329002e06c81588003002c000804300170074005801d002e0024198800f00da0b6401582e9067a2542015c0090662003c03682d907b20ba419d804e803b005c00e82fd006600ac04583310d9a1b443548607082a004c2998c9e803b007400b8033006e0a1c0288055903230fc442405198da315455f880701da10b201bc009001e21b442f880110ae00ac17f86cd10ca19ec13f8a8a8067007400b8032803b005c198807b001e01b40be8131003a05dc254402b90020cc460485330031005e00b803700031aec007806d0e1a017c16c851b0a5200ac33a800109520314469832d148901160568207017d005e01b800b008a014401b800b002d0116004806d05b204fc007804b10da217c7078865011e1f5409680f50d2a247201bc03700870024007806d0e1a017c16c867508de030201bc037184601b4021800905b2003c5628885038e0b84276893103e6197c0de8253029a028457e80c105660f343394043806e308c004806d05b2003c0258ac5110a071c25984ed1262023432f81f30d161a1412981b1148500de6118051184634cc1ab80090762059c14386c919de01b402184db060603ac272887b031a053c361818f00b600da021c00905b2003c02b807b024e05f414980c7051601dc0d8806b04a9003e007870d00be2e52015c05f0a52030c28d802a803701fc00d400f801e0382010c4f90092011c0c2400f806a205c0688021103223bc43688b90fea003c67e88850292024a010c00902da0124023800f01a2019401082d90fde0414021880905ee2b1417e81ab1665010e004806518da2b1419f82fd02da012416c83310fde04141ec87d502b6026c599402180920084401880105c20c0436881f30c0e02ea010c009009206a46368a8710ca215c24880ff12aa0732007c0e10042003a01ec8b5012a028200bc38f06ae005c01e8d26801f029c007402b8d0e00963468695013a2982007c00f004a35640c0810f022500965628088801f011c00786870206010c0c0810e801f0094015804301a2003c6ac81130bf2055a021c025158a00ca015c02b10da2214580806e80572b141984025808e05f4085817702521a1c346869503022982007c135034637441438153038d0026012802b001e148c021800f008a068c004803500c50116007800900e213b420b84b3008a047c02a4063805e065a02ac00900e213b420b87bd010d003e007802b84a20cbc066840d00e2036c004803501ea1e040158412808b12d41428171023e115a015ce5d08a500960128008801f00240078025823600d4004400f804a029445c4009801e06cc004400f8012003c35d8188801f0024015800f0012007c02a83af0476057c206813d0286062408385ff195e0ebc038816b01860114209405588fa226a022c0df022d00ae23e84228013011400481910502065a004c04500122064007801f113603f40048819001e007c44d804500560cbc0388331019a10340bc841103e20e7406d810f06a6104a015c41902d6026440c801f1136043c195802a808b018c29180630196011418d8422808b01340f9804500aa215a022c1f3008a24c402680710d76219422980230636216209ac1df1005032e0a28062816f058c43840a590e604f40f9804d1262216a004c00910e6201c1f183e100e22434454841709662b141288699004622241a080b680131b1c00780a50f96200c0a98008814b003c580800f004a01c40a08287028e24c426d81fb085a103407a80cb101203340b94025801e009456288850fea2bec44d4063801e0094211801f10e2029444d4025804a2b14442800f16020b64038840d01ea0374129825b0f6208d40318a0f07cd0296580813c804b003c012888505c2206409a8aa1110a029420680710326011447784b3082e3204229816f05f600dc0a7887a826b00944428071081a056406e8135001e029640c80a5110904d606384b500e201144778417026a0db2012c00f027a07cc01289311a76200a09eca290c0e04f20b8c6c502dd02660248170801f010c0074001813200020cbc32900010476531800080df01bc0004005800a04720c9c28d000103860708000832311dc000411b82360002009c013000106365678000828f051c000418b926e00020c4c3c3000100d601a8000830b0614000418785aa0002068c0d1000105fe160800082fb0854000417b94960002006c00d000105e60c5800082ef17c400041718cc200020b7c485000105b60f3800082d708fc0004165846200020b1c1ef0001058614d800082bf14340004159931e00020aac213000103ce079800082a31dec000414f947a00020a6c8130001051647b800082871d5c000407180e200020a0c56b000104fe5018000827b16fc000413b8c8e)) (q (ReplayFast.packedGroup 6 0x192c0ba400780da0014000851709ee06340ac81171335000e002800109ee06140be818d022d0006008800b0002000c02f8007005e06bc036838c800f000c02f800b0002004c0368a7d057224d41bf803a80070014004800b001a0004001886d0fea22e40a888cd0b9a29f4139801c80030004002800900062164003889b005e054403685cd006e035c00c852903e201cc31d8c82801b005400681270276033c28d8024802b002400280010042012c0018115119a01b4006812702fa02fc0678025002a23bc27684b880270d14002400b80c2001400480030036004c2e6801710da01b4005801d910a01cc70781c28017002400188b90fea2bec04b8931125e2f74005837b11de23742048df68037001401a80611199005e001806d02fa04846ac4013800201a4001c0030023002400280f302c20134036811d0316009c06e400f8002016400240078002001400481511119000e363800f0026000c00386cd14fa19ec18082770da1001e00080390009000e0078013158a00040028011001230d460f80350d8e0164036800b002e1734738801b0812007400f80230106000c00383df07ca08ca011c77d0e5a008c01680d2804700442108d6f03f627b200fc009081217345ee8baf05220f7c7128a230879006e00285870fca22a4072401781020012005c009000a00d402582ff096613b408f8eb70302131408e800b07cd004e0078013035e307c3668935077e158c35680b3052e1b442af84630265004e0078ac50026005c00a80050042049c0be80cf031a06046604017800a01ec03988650fca22a443e806d024e05f404b8045018e02fc1bc87c10d1a09b403c401380120014010804b00f60bfc25984ed023e3adc0c084c507ce045c19d832304cd003e0008ac511121f3c42c806d0026003c0048001000a054444685cd0f9e222400b88930812006c0e18870803724c449781fb1bee10b200bc009000200140a8804b098e0bfc25984ed095a047c75b8181126204740f9815880270014000800902a222342e6806d111201ec093817d02ee04a402280c7017e2d7c413869509fe1b3436886ad117603e453f827b161d0046091800580120044011801300ba1eec403801b003e0384025880b02ba204400b8029100604dc0024029801203245d7819d05420a8a00bc023002d004e0118013103200140aa8b8e80270044009801f00461eec40381af0052202c3668c1f077e158c49a86ad05760af42498ead0f3100a6002804d129e00c2011c011000a0134011830e803f136400240138026005e24a8004802700140088023036a02a400980110046001400883b9026e02144424013802206d4015801b0051001600b80330026001440387bb1002003e62a86cd157e1b4407684ee800b000400480330026004400b86c7000a006c00f896502120ae417e806d01c208f4539885f02d2061c1bc85cd10ca072c1ca839b081218ec299800e80670014008805d003e052a009c009000a005c008801b0026007c40387bb01c2012c405815d1022102450c8abf060237dc6d740138012005c002801b10b6038461a804b10be057443284090d9a1b4433c86af0c2a02e2002c005002600cc01e801b00da0a0402f8529171e0cec0bd81f0807b004400d801f12ca0ae407b806d00770a042948066806700140308012800b004400b8033035e3b0440387bb100200143668c1f077e158c36886ad057a0442019c033100202c450c8949031900ce00b8011003606d4014c939183e0efc15d82bd0f41005e0008009006600a400d80e1047a202c0b485cd1022102400b40338002004400f80290036038411e885f02d200544324029805200cc0094031809200c2019c0110d7602ac011807d0a3605f4093800d023204aa018c047017500a601580111d821eec4038801000a04944054017824e024409840158012173400a4013802e2062008c0090002201400d8029047a0384025888d02ba224c00888710066004c09b8858802700240748013060500460008009081217343e780108053000400d8031100a00a40194037800200da014c0010052226c01bcb7d013e0062014c009000201b444480290d9a307c026867b0d5a1b4460486070c2a14cc05d810d02ca1e4402487ab026e012c44688710b9a04e426183aa806700040188061113600044028243005100c6000817d00da00ac40281770252107428d889b000231b42b38858805701b40be81270252060408b401b805600c4291801b009a00cc09b80010846008c442837f14e60402019c00100360554036804d0056108c01180331452181c30a80bb022e13fc09b831104ae069c53983bf170a0dfc1c1887311b100ce26c801a8063000400d8423158a00ac011804d061604dc32888848057000456280af003700042118ac5002e148c01581b5003600c44b380fa8063000421180230d761a9425986990a3614a4012402b8002108c56280170a46216405180608053000444487cf02a6216200dc00108462b1400b85230002108c562801700320ab40774019800202da00bc00110da007c44d40158012049c54080f0802303fc6148c2709a6014c11581831019000640b8000801f2fdc00440018002003c00b81d10712004456040138cfe2b0c01d400f802e000405e800905b2000400b838900da061c00d8019001e012c009801502ba) (ReplayFast.packedGroup 1 0x4400180010a45000e00280010a2e13dc0368007000607cc06c80d5001e2c14262811712622b1c44280b5058e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471839 : (runProg 6 (evenMask 217) (s2471839,get4 s2471839 0) p2471839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h30 h44 h56 h58 h59 h60 h64 h74 h84 h92 h93 h106 h110 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471839 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3942,(R u1 Z5 1),(R u1 Z5 1)⟩,Z884,(R u106 Z1755 106),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z303 7),Z4044,(R u7 Z303 7),(R u7 Z303 7)⟩,(R (R Z1102 u30 30) u150 150),(R u37 (R u7 Z1962 7) 37),(R u57 Z2928 57)⟩,⟨⟨Z509,Z4160,Z509,Z509⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u37 Z2287 37),(R u120 Z3292 120)⟩,⟨(R u7 Z723 7),Z1562,(R u121 Z2523 121),Z3645⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3963,(R u1 Z37 1),(R u1 Z37 1)⟩,Z909,(R (R Z1842 u44 44) u164 164),Z2784⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4080,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1149 7),(R u120 Z2054 120),(R u121 Z3039 121)⟩,⟨Z545,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u110 (R u106 Z2366 106) 110),Z3324⟩,⟨Z764,(R u93 Z1590 93),Z2594,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4003,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z997 84),(R u37 Z1879 37),Z2824⟩,⟨⟨(R u71 Z367 71),Z4103,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u84 Z1209 84),(R u110 (R u106 Z2148 106) 110),(R u121 (R u93 Z3144 93) 121)⟩,⟨(R Z597 u92 92),(R u93 Z1477 93),Z2394,Z3388⟩,⟨Z794,Z1634,Z2644,Z3898⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4023,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1050,(R u37 Z1906 37),(R u120 Z2896 120)⟩,⟨⟨Z441,Z4128,Z441,Z441⟩,(R u57 Z1239 57),Z2219,Z3211⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R u93 Z1534 93),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3500⟩,⟨(R u1 Z823 1),(R u37 (R u1 Z1672 1) 37),(R u84 Z2689 84),Z3919⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3947,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z892 84),Z1773,Z2758⟩,⟨⟨(R u7 Z315 7),Z4065,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1123,(R u101 (R u71 Z1988 71) 101),(R u121 Z2937 121)⟩,⟨Z519,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u110 (R u101 Z2310 101) 110),Z3300⟩,⟨(R u71 Z736 71),(R Z1574 u29 29),Z2537,Z3663⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3968,(R u1 Z43 1),(R u1 Z43 1)⟩,Z932,Z1851,(R u120 Z2791 120)⟩,⟨⟨(R u7 Z339 7),Z4087,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1165 71),Z2059,Z3105⟩,⟨Z557,Z1381,(R u110 (R u106 Z2372 106) 110),Z3351⟩,⟨Z771,(R u93 Z1595 93),Z2613,Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4007,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z1006 84),(R u37 Z1885 37),(R u120 Z2834 120)⟩,⟨⟨Z386,Z4108,Z386,Z386⟩,(R u120 Z1217 120),Z2183,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R (R Z625 u5 5) u29 29),(R u93 Z1495 93),Z2408,Z3415⟩,⟨Z798,Z1642,(R u60 Z2649 60),Z3904⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4028,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u93 Z1058 93),(R u37 Z1915 37),(R u120 Z2904 120)⟩,⟨⟨Z452,Z4140,Z452,Z452⟩,(R u57 Z1251 57),(R u106 Z2250 106),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u110 Z687 110),Z1539,(R u110 Z2465 110),Z3519⟩,⟨(R u65 Z847 65),(R u101 (R u65 Z1698 65) 101),(R u37 Z2706 37),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3952,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z901 84),Z1799,Z2771⟩,⟨⟨(R u71 Z320 71),Z4069,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1127,Z2011,(R u121 Z2941 121)⟩,⟨Z525,(R (R Z1339 u74 74) u122 122),(R u101 Z2317 101),(R u120 Z3310 120)⟩,⟨(R u71 Z745 71),(R u93 Z1581 93),(R (R Z2562 u58 58) u178 178),Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3973,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z944 84),Z1867,(R u120 Z2795 120)⟩,⟨⟨(R u7 Z343 7),Z4091,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1172 71),(R Z2086 u42 42),(R u57 Z3116 57)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1387,(R u110 Z2379 110),Z3359⟩,⟨Z775,Z1606,(R (R Z2619 u59 59) u179 179),Z3824⟩⟩,⟨⟨⟨Z159,Z4012,Z159,Z159⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1892 101),Z2843⟩,⟨⟨(R u1 Z395 1),Z4116,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1222,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u93 Z635 93),(R u93 Z1499 93),Z2418,Z3425⟩,⟨Z803,(R Z1653 u92 92),(R u120 Z2674 120),Z3910⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4035,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1072 u69 69),(R u101 Z1934 101),(R u120 Z2909 120)⟩,⟨⟨(R Z464 u42 42),Z4146,(R Z464 u42 42),(R Z464 u42 42)⟩,(R u121 Z1271 121),Z2256,Z3245⟩,⟨Z705,Z1543,Z2486,Z3551⟩,⟨Z859,Z1724,(R u37 Z2714 37),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3958,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z905 84),Z1818,(R Z2777 u56 56)⟩,⟨⟨(R u71 Z328 71),Z4074,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1139 7),(R Z2034 u56 56),(R (R u121 Z2945 121) u122 122)⟩,⟨Z535,Z1353,(R u110 Z2358 110),Z3319⟩,⟨(R u71 Z751 71),Z1585,(R Z2589 u122 122),Z3701⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3979,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u84 Z950 84),(R u37 Z1873 37),Z2804⟩,⟨⟨(R u71 Z362 71),Z4099,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1182,(R u121 Z2102 121),(R u121 Z3137 121)⟩,⟨(R (R Z593 u74 74) u92 92),(R Z1391 u92 92),Z2386,Z3382⟩,⟨Z785,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2639,Z3868⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4019,(R u84 Z179 84),(R u84 Z179 84)⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1899 101),(R u120 Z2889 120)⟩,⟨⟨(R u1 Z405 1),Z4120,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u120 (R u84 Z1226 84) 120),Z2207,Z3199⟩,⟨(R Z647 u69 69),(R u93 Z1530 93),Z2432,Z3446⟩,⟨Z811,(R Z1657 u92 92),(R u120 (R u84 Z2680 84) 120),Z3914⟩⟩,⟨⟨⟨Z289,Z4039,Z289,Z289⟩,Z1092,(R u101 Z1938 101),(R u57 Z2924 57)⟩,⟨⟨Z497,Z4152,Z497,Z497⟩,(R u121 (R u93 Z1279 93) 121),(R u106 Z2264 106),Z3260⟩,⟨(R u7 Z716 7),Z1553,(R u57 Z2499 57),Z3613⟩,⟨Z873,(R u106 Z1749 106),(R u101 Z2734 101),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3943,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z885 u20 20),(R u106 Z1758 106),(R u101 Z2745 101)⟩,⟨⟨(R u7 Z306 7),Z4045,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1103,(R u37 (R u7 Z1971 7) 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z512,Z4161,Z512,Z512⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u37 Z2290 37),Z3294⟩,⟨(R u7 Z725 7),Z1563,(R u121 Z2525 121),Z3649⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3965,(R u1 Z38 1),(R u1 Z38 1)⟩,Z910,(R (R Z1843 u44 44) u164 164),Z2786⟩,⟨⟨Z334,Z4082,Z334,Z334⟩,(R u71 Z1158 71),Z2055,(R u121 Z3040 121)⟩,⟨Z546,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u110 (R u106 Z2367 106) 110),Z3325⟩,⟨Z765,(R u93 Z1591 93),Z2604,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4004,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z999 84),(R u37 Z1880 37),(R Z2829 u56 56)⟩,⟨⟨(R u71 Z368 71),Z4104,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1210,(R u110 (R u106 Z2154 106) 110),(R u121 (R u93 Z3149 93) 121)⟩,⟨(R (R Z598 u74 74) u92 92),(R u93 Z1478 93),Z2395,Z3390⟩,⟨Z795,Z1635,Z2645,Z3901⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4024,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u93 Z1051 93),(R u37 Z1908 37),(R u120 Z2900 120)⟩,⟨⟨Z443,Z4129,Z443,Z443⟩,(R u57 Z1244 57),Z2220,Z3226⟩,⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R u93 Z1535 93),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3501⟩,⟨(R u1 Z825 1),(R u37 (R u1 Z1677 1) 37),(R u120 (R u84 Z2692 84) 120),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3948,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z894 84),Z1787,Z2760⟩,⟨⟨(R u7 Z316 7),Z4066,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1124,(R u101 (R u71 Z1997 71) 101),(R u121 Z2938 121)⟩,⟨Z520,(R (R Z1336 u92 92) u122 122),(R u110 (R u101 Z2311 101) 110),(R u120 Z3304 120)⟩,⟨(R u71 Z739 71),(R Z1577 u29 29),Z2541,Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3969,(R u1 Z44 1),(R u1 Z44 1)⟩,Z935,Z1852,(R u120 Z2792 120)⟩,⟨⟨(R u7 Z340 7),Z4088,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1167 71),Z2064,(R u57 Z3106 57)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1384,(R u110 (R u106 Z2373 106) 110),Z3352⟩,⟨Z772,Z1597,(R (R Z2615 u59 59) u179 179),Z3820⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4009,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1008 84),(R u37 (R Z1888 u5 5) 37),(R u120 Z2836 120)⟩,⟨⟨Z387,Z4109,Z387,Z387⟩,(R u84 Z1219 84),Z2185,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z626,(R u93 Z1496 93),Z2409,Z3417⟩,⟨Z800,Z1647,Z2650,Z3905⟩⟩,⟨⟨⟨Z189,Z4029,Z189,Z189⟩,(R u93 Z1060 93),(R (R Z1931 u46 46) u166 166),(R u120 Z2906 120)⟩,⟨⟨Z454,Z4141,Z454,Z454⟩,(R u121 Z1265 121),(R u106 Z2251 106),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u110 Z693 110),Z1540,Z2471,Z3545⟩,⟨(R u65 Z849 65),(R u101 (R u65 Z1703 65) 101),(R u37 Z2708 37),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3953,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z902 84),Z1813,Z2772⟩,⟨⟨(R u71 Z321 71),Z4071,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1128,Z2022,(R u121 Z2942 121)⟩,⟨Z526,(R (R (R Z1340 u74 74) u92 92) u122 122),(R u101 Z2320 101),(R Z3313 u124 124)⟩,⟨(R u71 Z746 71),(R u93 Z1582 93),(R (R Z2563 u58 58) u178 178),Z3689⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3974,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z945 84),Z1868,Z2796⟩,⟨⟨(R u7 Z344 7),Z4092,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1174 71),(R u121 (R u106 Z2093 106) 121),(R u57 Z3117 57)⟩,⟨Z577,(R Z1388 u92 92),Z2382,Z3372⟩,⟨Z776,Z1614,(R (R Z2620 u59 59) u179 179),Z3825⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4015,(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R u84 Z1018 84) u92 92),(R u101 Z1895 101),Z2847⟩,⟨⟨(R u1 Z396 1),Z4117,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u120 Z1223 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3186⟩,⟨(R u93 Z637 93),(R u93 Z1527 93),Z2420,Z3427⟩,⟨Z804,(R Z1654 u92 92),Z2676,Z3911⟩⟩,⟨⟨⟨Z284,Z4036,Z284,Z284⟩,Z1076,(R u101 Z1935 101),(R u120 Z2910 120)⟩,⟨⟨(R Z465 u42 42),Z4147,(R Z465 u42 42),(R Z465 u42 42)⟩,(R u121 (R u93 Z1274 93) 121),Z2258,Z3251⟩,⟨(R u7 Z710 7),Z1544,Z2488,Z3608⟩,⟨Z864,Z1728,(R u37 Z2716 37),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3959,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z906 84),Z1819,(R u120 Z2780 120)⟩,⟨⟨(R u71 Z330 71),Z4077,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1143 7),(R Z2035 u56 56),(R u121 Z3036 121)⟩,⟨Z538,Z1355,(R u110 (R u106 Z2361 106) 110),Z3321⟩,⟨Z758,Z1586,(R Z2591 u122 122),Z3703⟩⟩,⟨⟨⟨Z88,Z3999,Z88,Z88⟩,(R u84 Z952 84),(R u37 Z1874 37),Z2806⟩,⟨⟨(R u71 Z364 71),Z4100,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1184,(R u121 Z2106 121),(R u121 (R u93 Z3138 93) 121)⟩,⟨(R Z594 u74 74),(R Z1392 u92 92),Z2388,Z3384⟩,⟨Z787,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2641,Z3895⟩⟩,⟨⟨⟨Z180,Z4020,Z180,Z180⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1901 101),(R u120 Z2890 120)⟩,⟨⟨(R Z410 u137 137),Z4121,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u120 (R u84 Z1227 84) 120),Z2214,(R u110 Z3200 110)⟩,⟨Z652,(R u93 Z1531 93),Z2435,Z3488⟩,⟨(R u1 Z814 1),(R Z1658 u92 92),(R u84 Z2683 84),Z3915⟩⟩,⟨⟨⟨Z290,Z4040,Z290,Z290⟩,(R (R Z1097 u30 30) u150 150),(R u110 (R u101 Z1939 101) 110),(R u57 Z2925 57)⟩,⟨⟨Z499,Z4153,Z499,Z499⟩,(R u121 (R u93 Z1280 93) 121),Z2267,Z3261⟩,⟨(R u7 Z719 7),Z1558,(R u57 Z2503 57),Z3632⟩,⟨Z881,(R u106 Z1752 106),(R u101 Z2736 101),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3945,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z887 u20 20),Z1761,Z2748⟩,⟨⟨(R u7 Z311 7),Z4048,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1107,(R u37 (R u7 Z1973 7) 37),(R u121 Z2935 121)⟩,⟨⟨Z514,Z4167,Z514,Z514⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u110 (R u101 Z2304 101) 110),(R u120 Z3298 120)⟩,⟨(R Z728 u143 143),Z1571,(R u121 Z2529 121),Z3651⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3966,(R u1 Z39 1),(R u1 Z39 1)⟩,Z915,(R (R Z1844 u44 44) u164 164),Z2788⟩,⟨⟨(R u7 Z336 7),Z4083,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1161 71),(R u120 Z2056 120),(R u121 Z3041 121)⟩,⟨Z547,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u110 (R u106 Z2368 106) 110),Z3327⟩,⟨Z768,(R u93 Z1592 93),Z2606,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4005,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z1000 84),(R u37 Z1882 37),(R Z2830 u56 56)⟩,⟨⟨(R u71 Z369 71),Z4106,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1213 84),(R (R u106 (R Z2167 u74 74) 106) u122 122),(R u121 (R u93 Z3150 93) 121)⟩,⟨Z599,(R u93 Z1487 93),Z2401,Z3412⟩,⟨Z796,Z1636,Z2646,Z3902⟩⟩,⟨⟨⟨Z185,Z4026,Z185,Z185⟩,(R u93 Z1054 93),(R u37 Z1909 37),(R u120 Z2902 120)⟩,⟨⟨Z446,Z4130,Z446,Z446⟩,(R u57 Z1245 57),Z2221,Z3227⟩,⟨Z680,(R u93 Z1536 93),(R u110 Z2463 110),Z3505⟩,⟨(R u65 Z840 65),(R u37 (R u1 Z1678 1) 37),Z2700,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3949,(R u65 Z21 65),(R u65 Z21 65)⟩,Z895,Z1788,Z2762⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4067,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1125,(R u101 (R u71 Z1999 71) 101),(R u121 Z2939 121)⟩,⟨Z522,(R (R (R Z1337 u74 74) u92 92) u122 122),(R u101 Z2313 101),(R u120 Z3305 120)⟩,⟨(R u71 Z740 71),(R Z1579 u29 29),Z2554,Z3666⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3970,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z938 u20 20),Z1865,(R u120 Z2793 120)⟩,⟨⟨(R u7 Z341 7),Z4089,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1169 71),(R u57 Z2076 57),(R u57 Z3110 57)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1385,(R u110 (R u106 Z2374 106) 110),Z3353⟩,⟨Z773,Z1598,(R (R Z2616 u59 59) u179 179),Z3821⟩⟩,⟨⟨⟨Z141,Z4010,Z141,Z141⟩,(R u84 Z1009 84),(R u101 Z1889 101),(R u120 Z2837 120)⟩,⟨⟨(R u1 Z389 1),Z4112,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1220 84),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u93 Z628 93),(R u93 Z1497 93),Z2411,Z3420⟩,⟨Z801,Z1648,(R u60 Z2655 60),Z3906⟩⟩,⟨⟨⟨Z267,Z4032,Z267,Z267⟩,(R u93 Z1064 93),(R u101 Z1932 101),(R u120 Z2907 120)⟩,⟨⟨Z457,Z4142,Z457,Z457⟩,(R u121 (R u93 Z1268 93) 121),(R u106 Z2253 106),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u110 Z694 110),Z1541,(R u110 Z2475 110),Z3547⟩,⟨(R u65 Z854 65),(R u101 (R u65 Z1704 65) 101),(R u37 Z2710 37),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3954,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z903 84),Z1814,Z2773⟩,⟨⟨(R u71 Z322 71),Z4072,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1135 7),Z2026,(R u121 Z2943 121)⟩,⟨Z529,Z1341,(R u101 Z2322 101),Z3317⟩,⟨(R u71 Z748 71),(R u93 Z1583 93),(R (R Z2565 u58 58) u178 178),Z3690⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3975,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z947 84),Z1869,Z2797⟩,⟨⟨(R Z360 u136 136),Z4093,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u71 Z1175 71),(R u121 (R u106 Z2096 106) 121),(R u121 Z3132 121)⟩,⟨Z579,(R Z1389 u92 92),Z2383,Z3373⟩,⟨Z777,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2632,Z3854⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4016,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u84 Z1019 84),(R u101 Z1896 101),Z2858⟩,⟨⟨(R u1 Z401 1),Z4118,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u120 Z1224 120),Z2201,(R u110 Z3192 110)⟩,⟨Z638,(R u93 Z1528 93),Z2427,Z3430⟩,⟨Z806,(R Z1655 u92 92),(R u84 Z2677 84),Z3912⟩⟩,⟨⟨⟨Z285,Z4037,Z285,Z285⟩,Z1088,(R u110 (R u101 Z1936 101) 110),(R u120 Z2911 120)⟩,⟨⟨Z493,Z4148,Z493,Z493⟩,(R u121 Z1276 121),(R u106 Z2260 106),Z3258⟩,⟨(R u7 Z713 7),Z1545,(R u57 Z2490 57),Z3609⟩,⟨Z869,(R Z1734 u42 42),(R Z2722 u181 181),Z3935⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3961,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z907,Z1831,(R u120 Z2781 120)⟩,⟨⟨(R u71 Z331 71),Z4078,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1146 7),(R u120 Z2051 120),(R u121 Z3037 121)⟩,⟨Z540,Z1358,(R u110 (R u106 Z2362 106) 110),Z3322⟩,⟨Z761,Z1588,(R Z2592 u122 122),Z3706⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4000,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z958,(R u37 Z1875 37),Z2817⟩,⟨⟨(R u71 Z365 71),Z4101,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1196,(R u121 Z2109 121),(R u121 Z3142 121)⟩,⟨(R (R Z595 u74 74) u92 92),Z1393,Z2389,Z3385⟩,⟨Z790,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2642,Z3896⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4021,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1023,(R u101 (R Z1904 u69 69) 101),(R u120 Z2892 120)⟩,⟨⟨(R u65 Z424 65),Z4122,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u120 Z1228 120),Z2217,(R u110 Z3204 110)⟩,⟨(R (R Z673 u30 30) u142 142),(R u93 Z1532 93),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3489⟩,⟨(R u1 Z819 1),Z1659,(R u120 Z2685 120),Z3916⟩⟩,⟨⟨⟨Z293,Z4042,Z293,Z293⟩,(R (R Z1098 u30 30) u150 150),(R u101 Z1941 101),(R u57 Z2926 57)⟩,⟨⟨Z500,Z4156,Z500,Z500⟩,Z1288,(R Z2274 u124 124),Z3262⟩,⟨(R u7 Z720 7),Z1559,(R u121 Z2516 121),Z3635⟩,⟨Z882,(R u106 Z1753 106),(R u101 Z2738 101),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3946,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u84 Z891 84),Z1765,Z2753⟩,⟨⟨(R u7 Z312 7),Z4049,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1119,(R u37 (R u7 Z1974 7) 37),(R u121 Z2936 121)⟩,⟨Z515,(R (R (R Z1313 u30 30) u58 58) u154 154),(R u110 (R u101 Z2307 101) 110),(R u120 Z3299 120)⟩,⟨(R u71 Z733 71),Z1572,(R u121 Z2532 121),Z3661⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3967,(R u1 Z41 1),(R u1 Z41 1)⟩,Z917,Z1845,(R u120 Z2790 120)⟩,⟨⟨(R u7 Z338 7),Z4084,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1163 71),(R u120 Z2057 120),(R Z3050 u124 124)⟩,⟨Z548,Z1378,(R u110 Z2371 110),Z3328⟩,⟨Z770,(R u93 Z1594 93),Z2610,Z3816⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4006,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1002 84),(R u37 Z1883 37),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z370 71),Z4107,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u120 (R u84 Z1215 84) 120),Z2170,Z3158⟩,⟨(R (R Z623 u5 5) u29 29),(R u93 Z1494 93),Z2406,Z3413⟩,⟨Z797,Z1641,Z2647,Z3903⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4027,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1056,(R u37 Z1911 37),(R u120 Z2903 120)⟩,⟨⟨Z451,Z4131,Z451,Z451⟩,(R u57 Z1250 57),Z2222,Z3231⟩,⟨(R u110 Z682 110),Z1537,(R u110 Z2464 110),Z3506⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1692 65) 101),(R u37 Z2703 37),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3950,(R u65 Z22 65),(R u65 Z22 65)⟩,Z899,Z1791,Z2770⟩,⟨⟨(R u71 Z319 71),Z4068,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1126,(R u101 (R u71 Z2000 71) 101),(R u121 Z2940 121)⟩,⟨Z523,(R (R (R Z1338 u74 74) u92 92) u122 122),(R u101 Z2316 101),Z3306⟩,⟨(R u71 Z742 71),(R u93 Z1580 93),Z2560,Z3668⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3972,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z940 u20 20),Z1866,(R u120 Z2794 120)⟩,⟨⟨(R u7 Z342 7),Z4090,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1171 71),(R u57 Z2080 57),(R u57 Z3111 57)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1386,(R u110 Z2375 110),Z3357⟩,⟨Z774,Z1604,(R (R Z2618 u59 59) u179 179),Z3823⟩⟩,⟨⟨⟨Z156,Z4011,Z156,Z156⟩,(R u84 Z1012 84),(R u101 Z1891 101),(R u120 Z2841 120)⟩,⟨⟨(R u1 Z392 1),Z4113,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u120 (R u84 Z1221 84) 120),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R (R Z3183 u30 30) u46 46) u58 58) u190 190)⟩,⟨(R u93 Z631 93),(R u93 Z1498 93),Z2414,Z3424⟩,⟨Z802,Z1652,(R u60 Z2661 60),Z3909⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4033,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u93 Z1067 93),(R u110 (R u101 Z1933 101) 110),(R u120 Z2908 120)⟩,⟨⟨(R Z462 u42 42),Z4145,(R Z462 u42 42),(R Z462 u42 42)⟩,(R u121 Z1270 121),Z2254,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z699 u74 74),Z1542,(R u110 Z2477 110),Z3550⟩,⟨(R u65 Z856 65),Z1712,(R u37 Z2712 37),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3955,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z904 84),Z1817,(R Z2776 u56 56)⟩,⟨⟨(R u71 Z327 71),Z4073,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1137 7),Z2029,(R u121 Z2944 121)⟩,⟨Z531,Z1352,(R u110 (R u106 Z2356 106) 110),Z3318⟩,⟨(R u71 Z749 71),Z1584,(R Z2588 u122 122),Z3694⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3978,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z948 84),Z1870,Z2798⟩,⟨⟨(R u71 Z361 71),Z4094,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1177,(R u121 (R u106 Z2100 106) 121),(R u121 Z3136 121)⟩,⟨Z581,(R Z1390 u92 92),Z2385,Z3375⟩,⟨Z778,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2636,Z3866⟩⟩,⟨⟨⟨Z178,Z4017,Z178,Z178⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1898 101),(R u120 Z2886 120)⟩,⟨⟨(R u1 Z402 1),Z4119,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u84 Z1225 84),Z2203,(R u110 Z3198 110)⟩,⟨(R u93 Z644 93),(R u93 Z1529 93),Z2430,Z3443⟩,⟨Z808,Z1656,(R u120 Z2679 120),Z3913⟩⟩,⟨⟨⟨Z287,Z4038,Z287,Z287⟩,Z1089,(R u101 Z1937 101),(R u57 Z2923 57)⟩,⟨⟨Z496,Z4151,Z496,Z496⟩,(R u121 Z1277 121),(R u106 Z2262 106),Z3259⟩,⟨(R u7 Z714 7),Z1552,(R u57 Z2493 57),Z3610⟩,⟨Z871,(R Z1737 u42 42),(R u101 Z2729 101),Z3936⟩⟩⟩,⟨⟨⟨⟨Z35,Z3962,Z35,Z35⟩,Z908,(R (R Z1839 u44 44) u164 164),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z332 71),Z4079,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1148 7),(R u120 Z2053 120),(R u121 Z3038 121)⟩,⟨Z541,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u110 Z2365 110),Z3323⟩,⟨Z762,Z1589,(R Z2593 u122 122),Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4002,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z969,(R u37 Z1876 37),Z2819⟩,⟨⟨(R u71 Z366 71),Z4102,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1205 u20 20) u56 56),(R u110 (R u106 Z2144 106) 110),(R u121 Z3143 121)⟩,⟨(R (R Z596 u74 74) u92 92),(R u93 Z1475 93),Z2392,Z3386⟩,⟨Z791,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2643,Z3897⟩⟩,⟨⟨⟨Z182,Z4022,Z182,Z182⟩,(R (R Z1049 u5 5) u29 29),Z1905,(R u120 Z2894 120)⟩,⟨⟨(R Z436 u74 74),Z4123,(R Z436 u74 74),(R Z436 u74 74)⟩,Z1235,Z2218,(R Z3206 u122 122)⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R u93 Z1533 93),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3491⟩,⟨(R u1 Z821 1),(R u37 (R u1 Z1666 1) 37),(R u120 (R u84 Z2686 84) 120),Z3918⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4043,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R Z1100 u30 30) u150 150),Z1958,(R u57 Z2927 57)⟩,⟨⟨Z503,Z4157,Z503,Z503⟩,Z1296,Z2276,Z3263⟩,⟨(R u7 Z722 7),Z1560,(R u121 Z2519 121),Z3644⟩,⟨Z883,Z1754,(R u101 Z2740 101),Z3941⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471839 ok2471839)
