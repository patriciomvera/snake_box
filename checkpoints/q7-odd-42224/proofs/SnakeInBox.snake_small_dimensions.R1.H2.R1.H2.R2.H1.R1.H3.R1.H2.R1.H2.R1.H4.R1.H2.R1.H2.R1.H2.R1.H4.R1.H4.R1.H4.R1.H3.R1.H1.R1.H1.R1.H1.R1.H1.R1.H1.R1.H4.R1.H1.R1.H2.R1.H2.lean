import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2479495 : Store4 := (node (node (node (node (node (lf 548869) (lf 4228259887) (lf 16846119067) (lf 3244301)) (node (lf 1140957193) (lf 105015911309487) (lf 53332689952801) (lf 14228185172)) (node (lf 1269787) (lf 57729796874309) (lf 15638241481) (lf 15302312036)) (node (lf 106113677910169) (lf 123709085556937) (lf 17114783959) (lf 15302516836))) (node (node (lf 565253) (lf 1450033) (lf 51132995575837) (lf 3178789)) (node (lf 1237139) (lf 141300197744801) (lf 9445746396616225063072) (lf 13892780056)) (node (lf 50579682598924) (lf 647245) (lf 68726792478821) (lf 17047175294)) (node (lf 124256223805603) (lf 696388) (lf 1024108) (lf 138552827412566))) (node (node (lf 10268778629) (lf 864788446912544912) (lf 139103322218701) (lf 3342661)) (node (lf 116558434287748) (lf 46734412161093) (lf 1062977070778040516) (lf 13892812828)) (node (lf 10805829787) (lf 5436448837) (lf 1067481769849749676) (lf 1597519)) (node (lf 11879637129) (lf 122609976533143) (lf 8523595838) (lf 11879637129))) (node (node (lf 918828892453707908) (lf 137451504222362) (lf 105784551419033653416149022) (lf 3342687)) (node (lf 7896026205551422750854) (lf 125908377182341) (lf 9076870068535266164902) (lf 117659287601196)) (node (lf 53328528793625) (lf 663631) (lf 7449747505) (lf 13422420040)) (node (lf 1053944579064430763) (lf 123709622395033) (lf 141304291655872) (lf 1053944579064430763)))) (node (node (node (lf 1335429) (lf 7449468967) (lf 68725987057755) (lf 3244303)) (node (lf 5435957257) (lf 140200551866527) (lf 53332622835744) (lf 15436144742)) (node (lf 102814874558611) (lf 468418346611163144) (lf 60480388161578) (lf 12886425664)) (node (lf 106113677893785) (lf 941365585509941392) (lf 16577650871) (lf 16913129596))) (node (node (lf 13221601413) (lf 35737416605713) (lf 105180088500219139439820828) (lf 3227943)) (node (lf 14161207443) (lf 140750441922720) (lf 15772475619) (lf 125354526933016)) (node (lf 14832345243) (lf 12175328519692063703106) (lf 7315693613) (lf 12885549120)) (node (lf 160535408902148) (lf 14832804051) (lf 141304224768237) (lf 138553498501216))) (node (node (lf 13490069641) (lf 135801968320663) (lf 121510330736797) (lf 3195211)) (node (lf 47830836387863) (lf 55531042086981) (lf 129757943210180) (lf 125354795368476)) (node (lf 10671579287) (lf 6241755205) (lf 8523735147) (lf 14362001475)) (node (lf 15570698406) (lf 9076770979996205891734) (lf 9445881521099734106334) (lf 15570698406))) (node (node (lf 647199) (lf 69823350956063) (lf 140202833862875) (lf 3219847)) (node (lf 1677901832) (lf 1630279) (lf 7047274597) (lf 138550008840236)) (node (lf 35736342732817) (lf 1712335) (lf 60480388137008) (lf 123158724870216)) (node (lf 486415151055323148) (lf 1794139) (lf 3195139) (lf 486415151055323148)))) (node (node (node (lf 1335443) (lf 12819243183) (lf 68725718605853) (lf 3211543)) (node (lf 9731940489) (lf 9371810785588483047582) (lf 141302345490593) (lf 94568200896536)) (node (lf 120409073868947) (lf 110514274869385) (lf 16040943787) (lf 1523791)) (node (lf 123708011454621) (lf 14295916691) (lf 16980598971) (lf 123159530176596))) (node (node (lf 1368199) (lf 11215908654132681342992) (lf 139103322218715) (lf 3211583)) (node (lf 14295474323) (lf 1597507) (lf 1876069) (lf 94568469331996)) (node (lf 990879889489084556) (lf 1925325) (lf 68726792233005) (lf 123158187999296)) (node (lf 12282290339) (lf 990910679573217476) (lf 140754468946156) (lf 139653278580836))) (node (node (lf 9887797121270329483268) (lf 135252212498582) (lf 1826911) (lf 3211601)) (node (lf 118207768879251) (lf 97926681115943859833552900) (lf 57181517430822) (lf 12215222316)) (node (lf 14966579351) (lf 14832771277) (lf 69826438324327) (lf 15301640259)) (node (lf 15570698376) (lf 119311441764553) (lf 9445881518900173848766) (lf 15570698376))) (node (node (lf 1302673) (lf 106115691405487) (lf 140202699612319) (lf 1491079)) (node (lf 10268893321) (lf 12027736550504854511682) (lf 7047274569) (lf 1491011)) (node (lf 53328528744465) (lf 1712209) (lf 2056439) (lf 139651399532616)) (node (lf 96768634470540) (lf 14967087323) (lf 3285391) (lf 96768634470540)))) (node (node (node (lf 1089541) (lf 16040452267) (lf 68725987057741) (lf 3244315)) (node (lf 11879587985) (lf 4362584096) (lf 8302034753247350751392) (lf 10201096216)) (node (lf 1286173) (lf 8560226109437932765320) (lf 1941613) (lf 15033909344)) (node (lf 123708011454609) (lf 8043744303020015894674) (lf 16846250171) (lf 139652204838996))) (node (node (lf 40133852274697) (lf 12953460909) (lf 139103053766813) (lf 3350935)) (node (lf 14295474309) (lf 1630403) (lf 130307766132963) (lf 10469531676)) (node (lf 6375612447) (lf 1925315) (lf 139104127590605) (lf 139650862661696)) (node (lf 15503646887) (lf 5839044630) (lf 2089087) (lf 15503646887))) (node (node (lf 95118293049477) (lf 138001528610971) (lf 53332690001951) (lf 3277149)) (node (lf 118209782145171) (lf 125908377215173) (lf 9076870068535266394310) (lf 13087637548)) (node (lf 18144022470681) (lf 13758931085) (lf 1076488969238724782) (lf 16912449603)) (node (lf 129205167038635) (lf 119311441666201) (lf 141304358772929) (lf 129205167038635))) (node (node (lf 1433759) (lf 106115691372703) (lf 9371950412022486253726) (lf 1597575)) (node (lf 119307280507017) (lf 8486466157489704943750) (lf 860233) (lf 1695926)) (node (lf 87046200935750735069642768) (lf 53331750363153) (lf 2056403) (lf 14362992726)) (node (lf 129753983303820) (lf 14967070931) (lf 3178761) (lf 129753983303820))))) (node (node (node (node (lf 17314627588) (lf 7449485359) (lf 9224371956933029675162) (lf 3326221)) (node (lf 3288473613) (lf 105015911309471) (lf 53332555735073) (lf 14362402902)) (node (lf 155037179559963) (lf 44535120437257) (lf 128108541542600) (lf 15436529766)) (node (lf 123705863954585) (lf 123709085556881) (lf 17114783927) (lf 15435874383))) (node (node (lf 1122437) (lf 35737416622125) (lf 68725718556701) (lf 3195173)) (node (lf 1269907) (lf 141300197630113) (lf 15504023779) (lf 116558433779736)) (node (lf 10805813403) (lf 745551) (lf 68726792478765) (lf 12885450816)) (node (lf 368645) (lf 6174711876) (lf 1024092) (lf 139652339056726))) (node (node (lf 13490004101) (lf 105015642742935) (lf 123709890863261) (lf 3211591)) (node (lf 116558702723204) (lf 55530505183301) (lf 129757943210210) (lf 116558702215196)) (node (lf 10805829783) (lf 6241787981) (lf 1135037413930401964) (lf 1695939)) (node (lf 15637815463) (lf 9076798002144061571270) (lf 69826371108926) (lf 15637815463))) (node (node (lf 253969) (lf 1126004372998013082) (lf 105785658228184424664121374) (lf 3285391)) (node (lf 1253401) (lf 7822338331541218279556) (lf 9076870067985174806694) (lf 123156845821996)) (node (lf 53330676293663) (lf 647239) (lf 7315726385) (lf 13893173320)) (node (lf 1053944579064422562) (lf 1008925627905638600) (lf 141304157438144) (lf 1053944579064422562)))) (node (node (node (lf 1597573) (lf 7449600047) (lf 53332555816989) (lf 3260687)) (node (lf 3288604689) (lf 140200551833775) (lf 53332488618016) (lf 16912539772)) (node (lf 120409073885339) (lf 468418346611146760) (lf 16040960235) (lf 1523779)) (node (lf 123705863938201) (lf 1008921229322190992) (lf 17114833147) (lf 17046683727))) (node (node (lf 1613957) (lf 4362477613) (lf 105181121531399715726917660) (lf 3309863)) (node (lf 14161240211) (lf 1153027620231053472) (lf 15504007331) (lf 126454038577176)) (node (lf 10805813389) (lf 1695949) (lf 8389501005) (lf 13893107776)) (node (lf 1368103) (lf 14295916741) (lf 141304224768221) (lf 139653010145376))) (node (node (lf 13490135177) (lf 104465886920854) (lf 139103053717661) (lf 3244363)) (node (lf 152834129723415) (lf 55531042021381) (lf 1892455) (lf 126454307012636)) (node (lf 12819095707) (lf 7315497029) (lf 8523735143) (lf 14362894422)) (node (lf 127555161342088) (lf 9076798002144061472918) (lf 9445881521099734106302) (lf 127555161342088))) (node (node (lf 647215) (lf 1432179870104141854) (lf 140202833862871) (lf 10201653272)) (node (lf 17593863946248) (lf 56630687899719) (lf 57731273498697) (lf 139649520484396)) (node (lf 53328528777233) (lf 1695943) (lf 60480387940400) (lf 125357748158536)) (node (lf 97318390292621) (lf 6376104027) (lf 3227907) (lf 97318390292621)))) (node (node (node (lf 1597587) (lf 16040468655) (lf 53332555767885) (lf 3227927)) (node (lf 10805715085) (lf 1581121) (lf 141302345441489) (lf 12215058456)) (node (lf 837756402579759250) (lf 128107668906121) (lf 15772442795) (lf 1695930)) (node (lf 106113677861009) (lf 14698602707) (lf 17114816747) (lf 125358553464916))) (node (node (lf 1630343) (lf 11879702701) (lf 123709890977949) (lf 3244351)) (node (lf 10537345157) (lf 565315) (lf 7047258181) (lf 12215091228)) (node (lf 1302559) (lf 1794255) (lf 139104127639781) (lf 125357211287616)) (node (lf 15503515811) (lf 1761367) (lf 140754468946140) (lf 138553901154406))) (node (node (lf 95117487743109) (lf 1107989974220062870) (lf 53332690034775) (lf 3244369)) (node (lf 100615985504407) (lf 117111747322053) (lf 495453140528185382) (lf 12483657772)) (node (lf 14966841503) (lf 15906513101) (lf 69826438291503) (lf 15302418532)) (node (lf 1400875) (lf 119311441764505) (lf 9408965512754617893054) (lf 1400875))) (node (node (lf 1433745) (lf 106115691405471) (lf 8265145767599913156766) (lf 1523847)) (node (lf 14563877015) (lf 127008023060679) (lf 860261) (lf 1597622)) (node (lf 53330676293657) (lf 53331750395977) (lf 2023651) (lf 14227767375)) (node (lf 129754184655018) (lf 14832853203) (lf 3293443) (lf 129754184655018)))) (node (node (node (lf 872488965) (lf 12819226791) (lf 53332555702301) (lf 3277083)) (node (lf 14027071633) (lf 35738289045536) (lf 9445746397716005191840) (lf 13087473688)) (node (lf 17594132414476) (lf 8560262138234951729288) (lf 7315742821) (lf 15302344804)) (node (lf 8264866511433774596240) (lf 1744981) (lf 16846119099) (lf 123159664394326))) (node (node (lf 1188963496839159812) (lf 11879686289) (lf 123709890928845) (lf 3178821)) (node (lf 85772108710020) (lf 1728707) (lf 128108474425541) (lf 13087506460)) (node (lf 4228112407) (lf 1925339) (lf 139104127590573) (lf 13422362691)) (node (lf 127005875298467) (lf 51682885550102) (lf 69826438225983) (lf 127005875298467))) (node (node (lf 112711552966797) (lf 104466155389082) (lf 69825498701855) (lf 3211615)) (node (lf 118209782210711) (lf 117111478853765) (lf 9076870068535266394278) (lf 109962706092076)) (node (lf 35736342749213) (lf 15906611405) (lf 1144045712696787118) (lf 16913031292)) (node (lf 102816082649251) (lf 123709622493385) (lf 141304224555201) (lf 102816082649251))) (node (node (lf 1695903) (lf 140200686117047) (lf 1843297) (lf 13422878792)) (node (lf 14563942553) (lf 1646665) (lf 128108608659657) (lf 14228570196)) (node (lf 88521357631641) (lf 5436416017) (lf 1859795) (lf 15033172047)) (node (lf 129754184654988) (lf 16846151899) (lf 3211529) (lf 129754184654988))))) (node (node (node (node (lf 1106053) (lf 4228243499) (lf 1810525) (lf 3162383)) (node (lf 2214731785) (lf 140200551866551) (lf 53332622934096) (lf 15033491552)) (node (lf 102815008792731) (lf 468418346611163204) (lf 1925227) (lf 16912924796)) (node (lf 123708011454623) (lf 123709085524113) (lf 16577781975) (lf 15436734566))) (node (node (lf 13221568645) (lf 3288719405) (lf 68725718491165) (lf 3309861)) (node (lf 1728659) (lf 106115624206496) (lf 15772459235) (lf 117657945423896)) (node (lf 88521223397517) (lf 876623) (lf 8389501029) (lf 13087801408)) (node (lf 827437) (lf 6174711876) (lf 8389492828) (lf 125359358771296))) (node (node (lf 10268844169) (lf 135802505322663) (lf 139103322218653) (lf 3227975)) (node (lf 116558702772356) (lf 55531042054213) (lf 127558718603460) (lf 117658213859356)) (node (lf 12819112095) (lf 7315529805) (lf 1957999) (lf 14227767363)) (node (lf 15637733513) (lf 8191327264458147414166) (lf 141304358887615) (lf 15637733513))) (node (node (lf 385041) (lf 1564735) (lf 105785658223678075989245982) (lf 3252619)) (node (lf 17593863946248) (lf 8412634141899923931268) (lf 1908841) (lf 125355869110316)) (node (lf 35736342732825) (lf 778319) (lf 7315529777) (lf 116561655005256)) (node (lf 1417261) (lf 977398781112287384) (lf 3162371) (lf 1417261)))) (node (node (node (lf 1204359) (lf 11879702699) (lf 68725718605909) (lf 3293455)) (node (lf 5436088337) (lf 140200551833759) (lf 141302345490649) (lf 17046757502)) (node (lf 102815008776339) (lf 114912455614661) (lf 15906726059) (lf 1597626)) (node (lf 106113677893777) (lf 14430150867) (lf 16980599019) (lf 17047347326))) (node (node (lf 1122439) (lf 3288702993) (lf 105181121517887267174711324) (lf 3326247)) (node (lf 10537345171) (lf 1153027620231053472) (lf 15772442787) (lf 138548666662936)) (node (lf 14832378013) (lf 1679555) (lf 8389500973) (lf 116561118134336)) (node (lf 19730382887) (lf 14832836821) (lf 141304224653533) (lf 126459138850916))) (node (node (lf 7379382255801213173892) (lf 135252682399910) (lf 139103053652125) (lf 3260747)) (node (lf 152837887868951) (lf 97926090784102505085681668) (lf 60480119693382) (lf 138548935098396)) (node (lf 14966579355) (lf 7315628109) (lf 7449927727) (lf 15033172035)) (node (lf 15570616456) (lf 9076798001593970114710) (lf 9445881521099733975230) (lf 15570616456))) (node (node (lf 1216014783430770704) (lf 1432213954964602910) (lf 140202833862815) (lf 10470088732)) (node (lf 2147688456) (lf 12027664488512367419458) (lf 860263) (lf 1523894)) (node (lf 53330676293661) (lf 1827023) (lf 60480119504944) (lf 126457259802696)) (node (lf 130304007577771) (lf 6241869851) (lf 3252619) (lf 130304007577771)))) (node (node (node (lf 1597603) (lf 11745452199) (lf 68725987057749) (lf 3277079)) (node (lf 11879456909) (lf 35738356162593) (lf 141302345441441) (lf 12483493912)) (node (lf 981871590655615122) (lf 8560262142083443769540) (lf 16846250155) (lf 14228602964)) (node (lf 123705863905425) (lf 14430134419) (lf 17114816731) (lf 126458065109076))) (node (node (lf 1122313) (lf 106114751783085) (lf 139103053766869) (lf 3277119)) (node (lf 14295474329) (lf 581699) (lf 7315693637) (lf 12483526684)) (node (lf 2214846487) (lf 1925327) (lf 130307900350637) (lf 126456722931776)) (node (lf 12282355879) (lf 6308945990) (lf 139105000063196) (lf 139653412798566))) (node (node (lf 95118293082253) (lf 1107989974220062870) (lf 69825498701915) (lf 3178845)) (node (lf 118208171548823) (lf 125907840344261) (lf 131407277777123) (lf 105564659515436)) (node (lf 8191210140627843104918) (lf 14832738501) (lf 140203773485287) (lf 15435874371)) (node (lf 102816082665643) (lf 123709622509769) (lf 141304359002337) (lf 102816082665643))) (node (node (lf 1302663) (lf 140200686117051) (lf 9371954918371161129118) (lf 12886007872)) (node (lf 88520954929289) (lf 7896134315035445444742) (lf 7047258185) (lf 13423263816)) (node (lf 53330676293649) (lf 6510223437) (lf 2023635) (lf 14228774996)) (node (lf 1062946280693907596) (lf 16846135515) (lf 3326211) (lf 1062946280693907596)))) (node (node (node (lf 73733) (lf 16040452263) (lf 68725987057693) (lf 3178785)) (node (lf 14027202705) (lf 4362469408) (lf 9445746397716005126304) (lf 109961363914776)) (node (lf 414348759850500108) (lf 8560262142083443769480) (lf 8389501035) (lf 15436562534)) (node (lf 11476983971) (lf 6174711876) (lf 2072701) (lf 125358687682646))) (node (node (lf 1188989885118226436) (lf 106114751766673) (lf 139103322218709) (lf 3195205)) (node (lf 954848893111255172) (lf 1859779) (lf 130307497681093) (lf 109961632350236)) (node (lf 6375596055) (lf 1053962173398220994) (lf 130307497500845) (lf 13423370312)) (node (lf 127005875364007) (lf 122610110881943) (lf 8523726942) (lf 127005875364007))) (node (node (lf 918820095555379332) (lf 137451705688234) (lf 69825364451415) (lf 3277151)) (node (lf 6715326495144419672198) (lf 125907571875973) (lf 8781695141208057757862) (lf 13892943916)) (node (lf 53328528793629) (lf 14832738445) (lf 7449976913) (lf 17046683715)) (node (lf 129205167022243) (lf 123709622493337) (lf 141304291885280) (lf 129205167022243))) (node (node (lf 927837191354318982) (lf 140200686117039) (lf 53332690051153) (lf 1105999)) (node (lf 14563877001) (lf 44535120453701) (lf 15638257893) (lf 14362787926)) (node (lf 106113677910173) (lf 6510223377) (lf 137455464104146) (lf 15034081376)) (node (lf 1433647) (lf 14967070875) (lf 3293449) (lf 1433647))))) (node (node (node (node (lf 1204357) (lf 4228243495) (lf 53332555817045) (lf 3211535)) (node (lf 3288473609) (lf 140200551866543) (lf 53332622934048) (lf 15301927012)) (node (lf 120407194837147) (lf 468414498119122952) (lf 7449976939) (lf 17047142526)) (node (lf 88521223381137) (lf 1008921229322191048) (lf 16577781943) (lf 16912449615))) (node (node (lf 1155205) (lf 4362477615) (lf 105181121531399715726983244) (lf 3211559)) (node (lf 10403111059) (lf 140750441922736) (lf 15369789603) (lf 123155503644696)) (node (lf 10537361549) (lf 745539) (lf 7315693645) (lf 109964048269376)) (node (lf 827397) (lf 121510330785989) (lf 8389492828) (lf 126458870415456))) (node (node (lf 110511187435657) (lf 135802505322647) (lf 139103053717709) (lf 3162443)) (node (lf 1237015) (lf 46734143692805) (lf 129757741859012) (lf 123155772080156)) (node (lf 14966595743) (lf 5436448781) (lf 7449960551) (lf 14228676692)) (node (lf 11812520072) (lf 9076798002144061571222) (lf 141304358756543) (lf 11812520072))) (node (node (lf 647185) (lf 69823350956079) (lf 123710025195735) (lf 3187075)) (node (lf 2147688470) (lf 8412670172895966150788) (lf 7047274597) (lf 126455380754476)) (node (lf 53328528777241) (lf 909391) (lf 60480388137040) (lf 117661166649416)) (node (lf 7315267629) (lf 1008925627771322520) (lf 3187075) (lf 7315267629)))) (node (node (node (lf 1335431) (lf 11879702695) (lf 51133398294557) (lf 3326223)) (node (lf 5436219409) (lf 9371810785588751483038) (lf 141302345490641) (lf 85772107743256)) (node (lf 120409073901723) (lf 119310502125765) (lf 16040943843) (lf 13423296584)) (node (lf 123705863938193) (lf 14698586323) (lf 16980599003) (lf 117661971955796))) (node (node (lf 1237127) (lf 4362477585) (lf 123709890978005) (lf 3178801)) (node (lf 14295441555) (lf 140750441808032) (lf 8634112179769926238370) (lf 139648178307096)) (node (lf 14832345229) (lf 1794253) (lf 7315497005) (lf 117660629778496)) (node (lf 11745419427) (lf 14832804037) (lf 1153060609606910172) (lf 138553766936676))) (node (node (lf 9887797112474236461060) (lf 135252682399894) (lf 8265136760400524181660) (lf 3342667)) (node (lf 100615582834835) (lf 97926681079912863791333380) (lf 60480119693350) (lf 139648446742556)) (node (lf 12819095703) (lf 14027432133) (lf 8523735087) (lf 15033983072)) (node (lf 127555161342088) (lf 123709622509781) (lf 9445881521099197104318) (lf 127555161342088))) (node (node (lf 1187975) (lf 106115691405495) (lf 140202699612375) (lf 11543830572)) (node (lf 10805780631) (lf 12027736546106405347394) (lf 7047274569) (lf 12886392896)) (node (lf 35736342700049) (lf 1958095) (lf 59380607877168) (lf 138551887888456)) (node (lf 130303739125901) (lf 6376087579) (lf 3260675) (lf 130303739125901)))) (node (node (node (lf 873787397950718084) (lf 12819226795) (lf 53332555767837) (lf 3326231)) (node (lf 11879456905) (lf 4362584112) (lf 9445746397716005191888) (lf 105563317338136)) (node (lf 981886983952621714) (lf 7969930299079227113608) (lf 9224444023324234498218) (lf 14362820694)) (node (lf 123708011454617) (lf 14698569875) (lf 17114816699) (lf 138552693194836))) (node (node (lf 40133852209157) (lf 12953460911) (lf 121510733455517) (lf 3326271)) (node (lf 14295441541) (lf 1614019) (lf 59380608049220) (lf 105563585773596)) (node (lf 4228128799) (lf 1794243) (lf 139104127639725) (lf 138551351017536)) (node (lf 15503581351) (lf 6308945942) (lf 140754468831452) (lf 139654889193596))) (node (node (lf 112711552868493) (lf 105015911211163) (lf 69825498701911) (lf 3244381)) (node (lf 118209782161559) (lf 112713432342661) (lf 131407143526567) (lf 11543273516)) (node (lf 1318945) (lf 15906480325) (lf 140203773452463) (lf 15436636262)) (node (lf 102815948431523) (lf 123709622509721) (lf 141304359002305) (lf 102815948431523))) (node (node (lf 1433735) (lf 106115691372719) (lf 9371954918370892693662) (lf 1105987)) (node (lf 119307817394327) (lf 8486430125394151096454) (lf 7047258185) (lf 1491023)) (node (lf 87045020344130017658339344) (lf 6510223433) (lf 2056419) (lf 14362001487)) (node (lf 1062946280693907596) (lf 14832853147) (lf 3350935) (lf 1062946280693907596)))) (node (node (node (lf 4630585349) (lf 16040583343) (lf 68725718556749) (lf 3244321)) (node (lf 7674638256168252833928) (lf 141300197744817) (lf 9445746397715736690848) (lf 10201194520)) (node (lf 50579682598938) (lf 8560262142083443753096) (lf 7315742765) (lf 16912957564)) (node (lf 15235113123) (lf 753749) (lf 8389492828) (lf 126458199326806))) (node (node (lf 9731907717) (lf 12953460881) (lf 123709890928797) (lf 3227973)) (node (lf 116558702772370) (lf 1613893) (lf 130307766132933) (lf 10469629980)) (node (lf 6375858207) (lf 1679437) (lf 139104127393965) (lf 1695811)) (node (lf 8486322024707295297670) (lf 118211661586583) (lf 8523726910) (lf 8486322024707295297670))) (node (node (lf 918828891648401540) (lf 137451705688218) (lf 69825364418591) (lf 3318163)) (node (lf 7895918115861830975622) (lf 125908377247941) (lf 9076843046387410583718) (lf 116559775957036)) (node (lf 35736342749209) (lf 1695823) (lf 7449976881) (lf 17047249022)) (node (lf 1053937981860438178) (lf 119311307448473) (lf 141304291885248) (lf 1053937981860438178))) (node (node (lf 1187857) (lf 140200686117023) (lf 53332690051105) (lf 1695879)) (node (lf 972865490711134344) (lf 40136939708425) (lf 15638257865) (lf 15033876576)) (node (lf 123705863954589) (lf 101553310987325458780586000) (lf 17114783975) (lf 15301640271)) (node (lf 3288719399) (lf 14698569883) (lf 3178765) (lf 3288719399))))))
set_option maxRecDepth 524288 in
private def p2479495 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19d439587db082a1cc43e381d504b604940f847db8fd21adc04986750e561c943ed894c81271c2442b81450fd21adc37786750e560a0403e87c701261cc420a892e90af218c33a872b0e4a24941cd87e90d6e253c42b8708929303641274857929a252442b494f8dde19d439589250e120a04141807d128701544a145e5800606a42f286670c41218e384886311cf1fa435b48638dde19d4395872510c6015448088e69293016c4a4485790ae04c40f8810b02121434060833d00460d4c04f494d83e622dc0fd81d703b2016400b833d0212166c12f492980b607ac494494b83ae09724a4c1ef1253096c12e810b1251215e098885703e1251e2cc825c928b08ec03e45eb800617ac30c49438262095e12b81f09283010407f493f8b12036c12743f587ea0fc42e6493d819e030a49dc0d7078924e649a807c920f1c4c48349378b32076412e4935805e00c4125486390e215c4421828110c524ce22f845d1005187630e806c9263121417e83b482ef01b40bb861d8c0a199c30e43cb86da0da424f43c5878a15d41e546238cd2188a31ac63500d9182e331860a925f1f6c0fd43f787ea0fdc12f492d8e321c8422b8716925709d415549298b320cf2493c5190991249620285a29247031c1db4843849e09340698842924306d4126491f89da13e43b6491d87e60fc41e1491b84f209dc03e4919847e204a146c28b051a01f248bc385093d245606b80fe8ba3011404f45cf8ba215c42e74913894a130a488c3770add243e0db855709b5243625184d89217010c0e649098a5a169a483c67300f92416202839e920714440ef490183ae07c247fc1d7034123f602481ce91f7199c2f280028c7f199431f48f98372012c0e748f7818e0ee247ac3c907960e4c23a48f384720a9a327c41d0b450ca6327832891e314642da48ef886a100a40bc251049e086c40b48ed8b322282475c26504a923a629285a691cf02cc056801691cb012c18d48e3882a0e7a470c3770615237e17584d0900306c4400462f847a08d403e4231846218bc03648dd82ce122a303c60700d9236e11588d491b30bac26648d78a7e22da46ac16d0539234e132824e91a30ddc245464b8c960ca2467c1650531233606b83c8919705cc07348c9858a0e82463c2650499231615f83a49187031c12748c181b2094245fc0d7049d22f62c8858b0e4122ee115829c81eb03d40e348b98a7e16da32cc1b10499193632c85f1865217c432648b780b607ea45ac215033a078a3e6c577094a1f342d748b385ba1312458c0c701cd22be0ec81f8915b128c27e84c2915722440e684c3098a0d5c01282e28fd7060c3f548a981ae0942453c4a30b0a0bcc27d84de914b13f40e448a384ba096c2cd814902292286137825e913f028c1fb8114913b064c11f82ac913701b413686358c16198c31a48998a4a168244bc09900f9225625182d909f61312449c4f90d79224617084c4911f119c1c983c2911b034c03e488b82ae0a62444c38f0761221e25284c087830f0418b46478132084c03e45e78bce191c19448858a96115c2e148838cd217a2440c22f10ff0df42b7487d85f213fc17a487b84be0ff42e948798a16156c10f821904b921de1838089060921d611c81c690e715442de487190ca01f4437c1050506097a432c1d510c9215e0ea885690db08dc152821b039d21ae16c84c090d3152c2b348678aee16d2324c64906512196140825c90c70a0c03e48618b06093a42fc287051201f242ec5910b2e177242dc5d510b311ac2c085cc90af041403e485583ae0982429c5910b2e1eda41ac3df106917de30b83290bee193a40ec2711039214622b85c09083050412f8261028a2102427c23300f92136142824e909706d4140824a90930e0425047cf8d8e1b3436786b10baa1f3a423c27d04fe01f2422c26f049d210e0da807c9083085c03e483f8946130241ec53b098520ee25184c4907315e42da435586ae0d542d748378372073241ac3e107421e42419c58b0b5d20c62cb8262905f0bcc2c283c88f9f162c3e7482d849e20ae2b8825e90530b64262482783620942412c1b1038d208e13d85830b95208600b881f856e0ae418d481d84e601f240ac1b51029206e0d8824a9033084440bc14500f9205613b824a902708dc03e434f84ea097a173c31d06360d3c1734809894e2022408c2f309bd203e29d85b0901b105c1d247478e8e005a405c6810eea01f2404c0af002d1c363868673002d201e2ea8730900b053408a480380da0ca430386690c9120061268251029e037a3e7c5b10b6614dc3e747ff889616ca3fec58b0b611fee1c683c88ff3105c0b684868fef16442be47f5894613f426d47f382ca0a723f8c44b0b691fbe1c7857c8fdb0e341e147eb832a01f23f4c423073d1f9e01a80ea8fcb01b401e86050cce17e23f1c4050b4d1f8602a81fa8c1f01b42fb860e8fbf06740df47dd830a066403e47db8a3216923ecc2bf07411f5e0b982988fab05b414c47d3872e15f23e8c00300da17a433486068bdb000c2f5c5ed0bd51f3e21a844706791f36218844106791f2e00183290bd6199432547c9887a16ba2fac0030bee17d2317c6050cce18ba3e3c18f02fe01f219cc339002d1f161ba841b09151f0e2058453090d1f0627687028f7f0b641d847bd89e613b43d647bb89e61c023dcc22b052d) (q (ReplayFast.packedGroup 6 0x246c15449df826a04f424349dd86e212824edc16f0539276611085688c9b15242df44298c9a10a2430c27b10c1275e20f89d58a56167a4e9c36106ca12124e8c2b30739273e1b083670acd273625184fb0985272e0b8803901d927260b785f2938f129c26349c582ce039a4e1c789002a002c00986868e4b1dd439249c18b1a163c4b549bf8356133a36cc6d90da926f646183b6937705cc14e49b982c226de09d80e692e715bc4b9837d0c0d26d62eb85db0f55201e403873893670d841b3856c93630aec15e857c935f0d841b28488935b1e2c2eb872893570dd4209848493530e7c1a483a08c0b267c302865507420e7c1a4842a934f00840f18626934b0acc1d049a38a7616d24d0c15f027a039a4cfc3eb073d267622b80cc9107220c066499b826e04e42e0499986ce0d942de49978a9216f24b9c56f0ad20dd44b9486790ce131a4cac0090181264e2a585bc932305240984407880e0e7a4c7c5490a3615a24c6c2d509f613024c5c58d0a6616d20f4c1d303d11c960058724931315a413285450b95261e15782a904f218ba4b5c72b12d52576005895c930b116c066498384ce09a42f949818a1615624bfc0a101bd25f60b981650d8d25ee37c80150016004c3404979882e0e7a4bbc4d909be08742ad4975842615624b9c5490c1925c6174830492df17cc31e82ee92bf002c4af496d88aa116c4014965801625924b5c0150026002c33d46d98b66163c2db853f0a6e1cac4b380150db12586389896712c125a61ba880292cf16cc2db858d0b1e14fc00549658026005432f49638a3215ba4b0c5b30b6e16342c7853f12bf0054009870c92bb005400986668e4b0054392465d8cba11824adc22b0add256626284c306ae0b8a4abc57f0aaa1362070c149014e03824a2c74d0ef61f4249cc2270a3a200a494c5550952145a477c4a10b8e1262455c23b046624e243ec1d7036206842b98251049a034c140807d008a08ec0e3483184de207e11c82a48fbf075c4a380148f9f24dc009475f8b36100a3adc4a50af91d5e142883087830f0424c47538216166c450474f8b361d0c12f474b850a165c12e4747807e027a1a7c597069d08d611a823d09c3207403e810504b5137626e857309c11d0e08883368e831dd40eb81d900161c96009866e8de707540eb864500f900a6014805c8db3004c33d46bb8d821f3a34dc075103d005e34280168d0f1a2c392466b8cd61a6a340c6710de519ee33a86d88cdf1a043a3466d8d061aea334c6890cd1199e33686668ccb1a1c33246638d1a198a32fc66f0cbd192633d86488e7b163c477467f86d621f219ec67f067918e633e8638857300cc15c42b18cee0ac233cc0310fbd0be61b582f885eb0dac17a42f786d60bda322c67f0c890bc61b182f085df0d8c17742ed86c60bb2178c2b505e10bbe15a82ee85db0ad4176433d8cf20cf200ac0150679002e005833c8027004c19e40178e9e005a392c75b002d1a6e34d80168de71bcc00b46d98e4a005a35dc74b002d19a63ab80168ccf1aec00b46658ea6005a331c75f002d197e36c80168c931cf400b46458e86005a31cc741002d0cde19b801685730ae400b42b18562005a15dc2bb002d0cb61968016856f0adc00b42bd857a005a31bc6390c6d18b631c862c8c2f18e430b46038c72180a036c65f00d9000e32f80028bfb197c2fe45ef8cc617ba314c6650c51184e33286128c7b1994322460d8cd219220f1c66903c51826334863c8c0b199c302406d8c1a01b2302c60500d917ce304806c800717cc00145ef8bde000a43dc00b11551f3e35d87ce90f30dbc43c48418b3621ea40fc07b1081202615e880885cf207c17347cd857a1f32487c57f121d240e27e883e91df0e3c47748af8a6e22ba43ec2b910f90b3e15982ce88cb0d94232446186ca1182231c36508c50b4615982d0859b0acc166437f86c20dfa108c2850421191e1b7864685c70adc171404d805a01321c4c36907110e2e1b4838a870f0da41c340df805e037a070c02f01c1037601780dc8fbf08543ef455986de15620dfc031037d11d61b6847487330aec1cc42e5856e0b922adc36f0ab512be15e84ae88f30db423c447386da11ca23bc36d08ed0be615c82f885eb0ae417a42f785720bda44fc219120504a6094889e822f0db41b489448127045c049892892ab0e1403e49538a96133a494c7e90d69024e0498951022e1fa435948e585e62392305c60b00d9220e00188830c21045e08b89530e2508462c185970ba5045e1088929012624941cd8953022e0a9231ac63504d5045e13b8279022e246a4a9c2110126254613782a484231be4108483b89fa20ea2f4c573098d078e2f48002822f015409880a3022e030419d800903c607c24a7c03f038d24a604989290df20a944a6c26f0e25251624c877c928709d42ee49298126249410882a504de09e448d8055026202b40598117066e005c0f8819d125124be2a585be9253011443a42118126084415248e782721212431c4510ba5215e20a859e8423024c49282110dd9213e23d85dc8423250c40e409391ce084404986ef0cea1cac384809910e2213c2b88143102d206604c88188423239c384872504221cac4928675012624a409881050fb708ec42747c7894e0682108c7090126084437786750e560a0c4a240938e12024c3f486b710ae) (ReplayFast.packedGroup 6 0x2a5e4df824c952b0a9c154823714a92a4e2778a2691bf12ac0d984da9003004440040d9872a03641e6437986f21222275c4eb11bd053e128814f04992a4601582e2951f165c14285ca95030cc45404a8d805e00c4128441d883a169a545c1c9012e0902544c23b007e074253bc04305ba0c62532c52d0b4123b60538a6489c329c412681cf0092246a147c1b909b60934128814f051d0526137824f049a06d40d88a77047208fc03e84e1029223b40ef4a8784ce154c2df4a8580860742541c41508ae167c242855d13cd2a0619d844e94ff10142d94a7d8e5e08ac3704a1b88ae28a42a581ab143529ee396822b0dbd29e639a822b0dcd29de52a82a494eb09944424a7385e60c6a10bc21703bd29c60168031039d29be13782a694db139c2674a6b84561a42534c04903a1299e4b485610a1129960a480de94c700dc0764a5f88d216542e641bb83760942504c1db0341025e0e4809703992576360895c940710f44fa48978282225a4b0c5910b36270a10dc21704360682475c0150bd519ce1cb80a3080517ae009800b067a26c2290c40b08aa121a1f7c37709090816079825081070fbc475871f0a421c6420d840b080a020c384870b0e2206940d386d30bda2584319864b0bae1c842a4851b0b7e16f42848205027e09aa1f7c5210e321c2c339869502ce039c08f8487034e277c1f785ea8ce7020c38487130ce61bb4501871d1412011448d8a5e941319cc38980830e121bb4501871d0372161c0e38253847e08dc48d807d01a6094a501c0830e12148438c86ed073e1c5427988eb0e3e28240d286d30472280c2eb87210a96298626781ab038d1fee06b858907a61fea504c4cb0ce600d4025870f05ee0ddc51984850e2e114406b83d3078917ae2f5810291d714843278718823715fc08d45218e161c44475871f034e148249ec4110b4514862d185ed0b421044212852091d7020c38485db034a1b4c5018715120a258230cc40b08aa12120dec5870379046e2ab827d0b95020e04187150c321c744bc871909d2046c17d870b0e22069c2f68a610dda078c2fd839f080a108c38f88eb0d2a0594076829d010e00f2475c2650e2619cc38883e113e6260c39085830baa210c03981951119186630c869502ca0a6437682650372161c45882548c33046c27f808302321bb40dc858704a228e449e40838236020c38e84ff0c321a5402588370dd91866041871d02ca0a6414e822104ca046c27f86ed0372161c12a81cb018e1f9a041c1a50da6069c08d82fb0e161c4427488eb0e322984504869502ca0a742f681ff03c618642fd8083007a1f44072c13b01c9298653082969413012c1ed87130ce609943768a09038e08cc45587eb07d928260d88a0893e705a450b48eb89d2069c08d870b0e2205b414c829d11d61a54025816d053a088414c82010e2208bc0e381ab099e152c2b0889b027e1222475c20102da26e407680870fa11806043889a87db034c07f41218402122c243808f027e17ca08dc70f09ee19cc47584cb05ee232438a811b11aa1c64388829d052e056c0b281690d2a0f7437689f30e2e0bac26684d1041606b431485f2823713dc385871103fe069c0d285ed0006078c30086190c5606b42678a630586020c303805102b6151c08d812107da192a041c06302d2020c08d812107da040a531c55f096d298614c815b02d21f440ffc20303fe133a475c1a70e3a2984110870b0bda1bb40dc858714c61a540b280e70532031c4754a638dda161c0dc871114be099412881c70532034c022815b02d2241c0fe85f294c30a5c1328a5f8dda29760dc8a5b8b0e093252cc04b03a1295e0d385ec94ab063452a4a458e2610e45224a5582fa01f2529c1030239022604380890add2916226895e8c8f09ec2c182a9054e29143234a51803e0b42042c089010a1222291c5230b4124e6117852b1271293e17583ba949b196c23140dd88d60f0c1e28579072a03740a785cc949710242d149d588322752524c5a30b420d34204864a948f05d414e445388b2114c40149e988a227a2522c143049d1486290864a9487099c1348802948314742d04a3f9272168251ec2d9099128ee2a78549100528e601181cc8b8b0ddc2778868851f171410f828e946f06ac2694a358a9a15b2519c4ef05d60c22518c0d7078a171c1274a2f8c26032a516c4e71457152c2664a2989ce254a513c54b11b1289614e856f02de0dfa511c45708b2226a510c0c702ae03fa50fc5b50aee130a50ec0a101b923d61e288f502a624fa50dc24d04ca170a50cc3770911285e117829c942b099c113829a94270e341d84a118442071a507c4a90af925a61be896893c3163c21a85b2818b258436940bf817e001c0624813941a278448d817d10260a9a506c18d141708fc1574a09816e02bc3864a039412258429b8a02941316c42db858d14071c4c21a8a0293d327a42e44a078e2614cc29c895e940b128c26f4a03888e257a500c1630531067610a819c93ff00841d049fd93f6252c34349fb8212097a0cec19d03bd27e62ae830493ef0bb431e864a93eb0ec44aac02b05c9223624d84a108da25520dec91b049a093c0de888c93e7162406b87fa93e307740d049ef81921f424f6c2cd0c1217ea4f5c46b0fd927a62a284cc93cf115c2de49e5874a101c160880293c703641ca882e93c3))) (q (ReplayFast.packedGroup 6 0xc5c1f086a100321cfc1af836d06de1be42f684b50422194c3c68a25045e260a57dc2bf03821e2439f835f06da0dbc115829d0df200840d2821111f617b43c0878d0c76219c4c182cf0a32023427c856e943b1cfc1af836d06de253437c8021042217b44c1878c941b2bec37c494d82ea285a42ac855129a1be242ac1c10f1228745838a0d0bb62bfc3bc86f910aa1e342c38b090f092bfe57f8a1c941b1a845068aff8b121be2506c5710ef228343be88550f1a1de422b857103821e242d98405090e055c1544a0d90aa1e340e0878906d20db450686c115fe16ca583c8550f1a28740e087890df216242c387790f0a2c242ed8b069613152c4f3877c960f065c154485583821e241b6836f10a9287650e86f894770ddc2b64a1d83821e2457d8b110f1924362a584ed152d07060e0878d06da0dbc583871283832c24395859d06d20db42dc890d0bba2c340e08197124a12641eb83e11631070650e8775121a16e42ce85dd147612545868b130a021a84584872b06d60da41d08713057e0c6401a80e9018e1be4137824b03820a92589ca1d0eea2c342dc859d121a177423d873f06be275c51d83e50766168c2068b130f0a24bc4c9813f08c2196c520860c96270dac1b78b16947728ec5894b178b0a128c27e84d8962716e42ce890d163a177251dca1d0eea16e42ce890d0bba2c2458b872a943b2c342dc859d121a17741b5807b06da2c6c570876314761e14589877915ce28741e24ae186d60da42808ae0963b11ec492811696372c342dc859d121a17741e783db16331de43b18b13161d2c5611c80929507149442b490d921a2c24395836906da249458a877915061df424e8b1783221fa43604b1596121cac38986f904de1624588c24d035606e43c284ed12a524363ba86f916221de444c878116121cac1b5836d0b122b9c48687ed0efa0f443b1837714761e142a5892f0ada099411082a696232c4458987630a960da41b689e70efa0f6c49284969627152c27682eb155e134c49780c70356099412586f8921b0dac1b784e509da24343c24b0f8f0a28ee27e8a3b03721be2584cb090e252c2e17583b496132c243c68b1304d2099c37c8b0f0f0a16843c6852b0a3a2c2c39f835f13260a742d183eb12712c2e149873f06be055c585877d02ea292c4014b1396121e344978b118f0a1be4587c36b0372161c5028b0d91321e02585c59d06d20db42ef892509392c261b7836d160f084437c4b058a5610942d34811849a20441254b0383120a92580c457076d2bfe202839f0eea10f43be845715fb059c2434afb86da0dbc2c585830ba52be62c885b495ef146429285b50f111fe622b87f895eb033c12848bf8b1222fa579c4450b6d2bc62c88712948f260c1148a4695cf0dac1b683cf15cd2bbe1108ae295db009c0fd4aeb86d60dbc2bb857109c503762c080dc95d302c40938645034215dc1304ae78b121fb2572c22910052b8e132829695c30b6418a4add837228ea561c131021202e43224a95889a10e400a4a0d8bb60644222849c90ab175c2e747db941a207454a461f829e2a6c03e42918c3e003c0eb829110aa240440c87db03f20414570485583ae0a4456e825a8c3f21540eb8291002a2b7456141798c3e05e23efc2911202003c0eb82910fbe1f6c082825b04c220644b08ae186b604c256fc2130ab51f7e0eb81f90523215402d82910fbd23fe0d988fe95bb04143edc00f0fb6240256dc5910ffd2b5e29a8ad68523075c007885500b6015400a881d10be12b45618599029621c410d829095b314fc29b801495af14f400a4ad58b620d6c2d94ad3886a111c4bd4ad18a76163c2da48558216166c42a4acf8b22262c2da853912f52b36138825a9597068c2f64ac9821604c2563c05903f52b162e0820b0b792b0e2cc8260958307540f849478b36042c12f450d8a1a251a55fc60b0c2a033230ec61d02f123fe25588fe950b042c3af490b856a242a43ec00f10f9001e006800693e312b44f84a3f8b2e164c2ca895e94770dac1b784dc944708bc51f421786c2085a4f2c9d113c918161b28604824326bc09049f786ca288a4b4c367147524ce1b0896888a70d94229488d86ca24ca1e5c3cb111925b61b2896c87830f541e0490b86ca27da40bca8d102d21ee485887a9003003c4004a2789ce289a003c59b000d253e11d894e94ef140453b49b58a022a12466c58911992636251898c8d3701c434d48c18b12230206cc58901b1201e4da88069253164c49449578952255a4b2c6dd12c9257e389895e92c316644b0402986b200a233fc0330cfd0be601982f885ef00cc17b474f8f1a002c3a74abd8ae6256255dc1d904c12ae60b688d0956f14dc2d84ab585d62ace1bb84ef06092ac6296841c94cf10bc21d80148e9f1e3400a80130cc5085e2b28a66800f0444008800706761d3c10b8260955f0bac1dc4aad8372161c5024a69847e29a2555c53b03f52aa6137824c954f23c42b448118b1223b2270c58709c208fc11b8a9c89c306e427f84e1102127de22b845513ed242e280890a89c315cc0dc84ff09c12a9628084c0910f0b64280888695470b842638867094a10d4223800a940b13f45024aa18b1a14cc2d84a9f8a32159a54cc26f0b222a6217ac03305e92a7648d893f00f9013604b804d03992a6e0da828104992a6645088ed049d) (q (ReplayFast.packedGroup 6 0x22a25a3c16b06f12d160ad81690be52cae2048419165528061348a009687115c1da496f86c625ba574c59104be042c49b8ae914192d064bc8b3f91c61b3259ec5e10b652cae2838b2a967702d442c4b3988ea0f320ddc58703752c262c885b08ff31e743fc86c895cf16442c38291015a2c22507c0ad01661a1a48bc0ad016619b242cc0ad016619ba1e3c38f15090a362c68a0e806711ac06b83d7078e15e41e280330baa2b9c42c821f122e0a3243bc0d7015e02dc413866880770c1c43b803a966f06943714b358da6241c4a7870c96671fec598c0b705712cbe2238b12965b00ac262464784f624d43234b13801600545894b2b929a200a129c1b904a52ca627d82f305aa0c6a593c59508de174a592c59713f52c8e17084c6964306e41254b1f808a03fa0c0c193030201f258ec37106152c6e06b8844963313f42624b1784ca0a62589c0130cd52c460c3807c961f002c00980150cc924a60ec8928961b1b8c29b8a02922f1b0448b4b09816626c2583ca8d051a1c4a57fc1b10399011e023807c95ef01044a08763038d2bc62c782de95d702b433d4ae98a7e113457c40dd87aa0372573c58b0baa172226dc4e30cfe136a570c4f906092076217881c8c8f175c2c5864695bb10e4226897a829305240188aa895b314cc2634ad78b261d6a561c4a30af92ae62238a0295470d241824a9d850a095254ac4f909e61daa0e0c39b022e0702539c1b500f9299e2238a55886a1d3a40ec43b079e2074005801305721fb250ec3cf05be284a06ec2f301b928360058013002a19b2501c0130016005400b42df85c20b7c4e1c33d0026005415b498780260054005866892cf0db433142db85b60ada411c5970af9191e3238822923722f43ff49198f22111436148f58f56111436748eb84021f42455c2650495225e476825e9103111c4b5487d856e0ec2438c2e10ccd0e9e2bd83a7098d119624583eb08c9217e0d187d08243048414c4855887e0da61c6836880f701ec54a47db80f61f6a30fc07b0c3d0a4603d829089c301ec270484780f62462421c07b15b120e603d8ad6903b01ec53347df80f61f7a40cc07b112d205e03d8aa284a701ec129481380f623aa0a4c07b02911fae03d8a9c8fbb01ec40947cf80f623d23e6c07b14a906f603d81bc8f1b01ec4c3400b80f6002a009c07b00251e2603d89668f0b01ec3e7462f80f618ba3c0c07b11551df603d887c846b01ec11a401580f600523bcc07b12351d8e03d8818851b01ec146473f80f6217a395c07b108d1c4e03d88428df301ec40b46dd80f61f32360c07b0fd51a8603d87dc8c8b01ec43845eb80f6207203ec07b00f916a602182d714e510ce02d81f087f701ec1fb85ea86df112c08b81d90d61013627e804c86db00ac1d8404d894621ec026436b87f615f21b4c3d10f7d0d7e219839315090cce063884486571b7c4d18792842f121c1a1848883831e5c3668449086e270a08bc44b086a111c4ae407b90aa1cac0e087890e7e0db41b78645022e0994195871300f61014225843d0d821df40b6829d044e0ccc2d685cf0f1a09a412e848b0a42074c10b433383821e2450685b080f70cac0e087890b6a146403d811710aa0cca19ac17311750cce195826503821e2450685b280f701ec08b864510aa1cac0e0878906be0da41b683db15c2125c3c085d509e61e3413386f9143a1e142a58a6d0ad206b41178629130501ee42a872b065607043c486450ec613e403d8781066616cc2da89a30a321b7411585690ade0ddc3be85d50f1a152c587433383821e24202844b087a0cd4360407b8ec62154395832b03821e24322807b0a320ccc36085b5080a10f419acab90ef90cce0e0878908962bda195c1c115e21e2203dc4b100f60cac360836b034a1b72195c76303821e24322832b0d421de421e8839140501ee2588763022e099432281c10f120ccc03d833506d20db4195854106d61b043508779087a125c50185a90722045412f87128ef32154395876309f2045c13281c10f121cfc1af836d06de1de2350c8550e5613e408b82650c8a07043c4873f06be0db41b786a10ef31df4578816d110223541bb87c511a228641138567081604fc2dd88030f1a151c2e9857f0f091a8639f835f079e0f743bc86a102ca1fcc0738a63045e089c4f7436b83821e2408b82650c8a21541b58af10ffe283650685e086d71be41b58712943b13fc56e436b95ce1de41b7836d04221e340e0878908960cac4b089a30f0216d456d836b0ec6289c3c281b90b0e23fc271857b14061254561802703de2ba208bc64503821e2442a872b022e1b0422587b90dba0da41b68297053208bc11381570df22874350815f02e61df424e85d50f1a2bfc497878503722baa57fc1c10f121cfc1af89a30f022bee0d387d0943b21543958645022e02d4360411783821e2414c815702ca05b4350877d07ba10f408b49db874200843e88775845e276a322c7750c8a2872512c22f0535287638983a110aa1cac39f835f06da0dbc14b82990df200841178227042217b42f9899b0f1919163ba81c106561c4c4b088550e561e2439f835f06da0dbc132839f13520e842028a1d15f61b744a589a30f022894165864513f6097436081d3081e1be42f684b50422192c3c685098a921422512c3a1058a13cc4d4877d0ec60da41b582bf0086) (ReplayFast.packedGroup 6 0x31c41380b30e192ec60258a9b0b2221bc03e8187124603fa5c2c1a50dbd0bb63cf82ed0e2d234e54680d905ee1f3c5c288d29753020c35a4b8580f6036417b87cf151a2e1438b84570e3a2c2c3874b8595361644437807d008a061c05680ff0166031c5d48b0114770694370407b951a036403d8a3b170a0be418e8baf8f5a1dfc3a886c910e61e7218ec04b0a022bfc18e831b05ba208406780ff01361be25c2c0d901ae209c53086c9166625e43c94b33815e2cca530ca8d0a02012c06b80ff117e1d8c0e84a3b951a036417b87cf11a7234c3b3879f0e921b1427888d502da088414c8b9d04ca16ec389804514c1234e22b8b97018e093c5d682650fa901ee54680d900f602b417187ad106a1c6c176c59110de0bb241ac0d70f9e209c05982b885c7012c056850115fe02cc410407b81b20bdc3e7807b0f3a1eb45b7876a80f701ec05a853b0bc20b8a03dc0d905ee1f3c48f8a3b00f62e1406388d310a101ee2f0807b15261c3a03dc591167a2b542d884390a6601ec0058013106928ee3b3879f14fa152c51d42e3901e16dc2bb858d0b1e1134263800b05c52eb65b28b4297571b2c54986bc8f9f035c3e74ba98b220a4454689b0910310d44404ba782760eda5d2c3ff07312e8e5c5879492632dcc3ca47c392620e7210bc2170f86200a439c16d08ae0a7450082990912085c3e18872973f115c2d1841908122a1c2de8a010aa2200c0ba829d16e3023c2444b49822e1b0a06cc0d90e721eac5a48b710f462e7c3cc8ba3016a02dc05786cf0cc605b458b881a97471ed43cc83df0ee22e8617588f6973f03645cdc7ab073e238c39084050f6e214c59e4b93838e2e3e119823b00f92dd60d286ea96e30f4c1ec879905ee1eac06b897916e21b3a496c88d13251fe63fc8792906b2a4c3244627836a071a06cc0d90e622d24079874d0ef61e9c496871916ea0bec1ef88350f220e7c4d48b7701f21b1c2078021150e17b42fa81e30c9619043138551059e06b45364b7790361df413287b90dc52dd607e879b0ed20f8c27882eb016e02bc1da801715d606c45a64aeb84ca16ec51b824a928b078c31381ac925b1a143d3858907a60f6441387910ed213c438c884b117e0a0c03e826500fe0e8416380f90d8e0a6414b815b03fe251207cc0b3015a005a06ccb4901f219d4496845108ae1cbc2c480d707a60f64413872d05ee0f3406c82bb01662caa496c0f9125a031c06b83b70e5d24b607c8b490e6a24b435b8aeb0e5e25e439683df16161c9a575c3d315d61cb2496c0f9125a02d4396492d81f22d2439a8aeb0e5e2214132881b12592bae5758b2b92f21ada575c589104e24b60598aea81f32dd45a480f916ee24b406380d706f20d9422a845b08ae1e843a485a10b4611fc49c829c86f32dac1bc87830f66168c2de85a114022b14595437996d60edc3bb87a10ece168c2de8a87140210642048551100605d41bc4b7787b20f7c3c7879516a7115c4c9492d81f22dd45a4892d07c6293c05a8b9a949f02d45cb8a4f0f66193c3654a4f81c62dac5008b9d0196184c4f38999076a15441758a490edd17de527871d16d61c7c50085a10b4616f4065834d081226642a885f6925b2ddc5c940f996ea2d245a980c701ae03e449683df16021e3a496c3e3125a2e3c5cb84570f3e1d9c36284f102da235411082990b7629825cbcb9f172e1db25cfcb6b076e2e763b386c502da2d1c500829904ce2e52496c92d149f1c743878a4f0e2d2d4e5ba8b4916a60f641ef878f0f2a1dcc3a28457173a1b0c0b68521053a0a642448217140221ce133808f10e6200a5cec859173329d440d4b5396ea2d245a98b991737115c5c9879f0ece1b14278816d053209942dd89bf04952e665a98b7516ee0f8c5c7892c96a72dd45a48b530f2a1db438e8b8f172f1b2c0b68a1896a72dd45a98b9307c602bc05b85c104ca206c3248b0b0cd92e5610b89af0d8a183c29085bd0aa20ca25c9c3d30d8605b414c8265117d2d4e5ba8b7716a52e461758306971f16443ffc5e10ffd2dde2c483d3104e21625bacb7716922dd45c5c8e30f652dd65bb8b7507b22d045c6845712462e2a5c6c8e30f412e2e5c3881b171309944974b8791c6283a5bbc0f316ed2e16580879e85db264c22b871708ae0d9417d8a9b00fa01fc2a584ed125e09944c1824d0c7a06ac17684d29707032c1db4b7b87362dec5b04b7796ee291e4828a4697031ee43704b7f880a2cf25bec84b00fa0034002800f0cda2dee22b8487080a291a5bbcb7516922dda5bcc92d16f129ce49a8a7304952de62a585c296ef0f641cd824f04a209940d88b7716c222145b94b77951a02b4059870d0b2226c25bac39b07c6035c2c4824f04ca0e7c14c847f0b812dce4bc86ca96e302b40598589151a093c12881b105760cdc38683cd050611d25b7c2eb16852db6361864f0f2d28be517898296d70ad45a1874896d318540654b67889a1d3a5b2c6cb16c70bac35e4b618d8a2d7e4bc878e948f15c459e45539402032c30a8613148e28042e182990aa605d43054b5d8502092c10a825c808f00b40234b5b8cce25e43374b59843e136a5a7cb010f412d265a787390e622d245abcb510e5d2d56041871a96a702d41f14b518372161c4638850969f161c0dc8251049a03e41328b4d94220a5a5a5c04b09fe20da5a4c1b90b0e)))) (q (q (ReplayFast.packedGroup 6 0xb6e03d89790d661bb42c882db034a1c0216dcb3d05b62b7222fc45707dd0dbe2c8838f07220d041b781d90b6a14fc4ae434184ba0d0413044218a6e0cf21ddc2dd09910de627a82c506090d060a5811481ab03541e242ed82122aec0094249886a2ae20c3c591167905ee046861c82f314ec584412d81162dc207cc6fb01b3238c382407b80f61ce43d580f90d9e05b406c858703721f0a06cc07b0e72036407c86cf0f5605b4096804b053a088405780b7104a198a096c7b502da1dc417b87fb0f460bac14c8265015e02dc33188f7103503e605a80d980f61e645cd807b81b201ec07c8685049204b40dc858716960bd450287a504a2034c0c3412d8372161c3428041008a0eec06780d3002e01f441a865881f301ec0bc87a90e6203642d080f90f2204b4025837901ae0be417685250f4904b63d3874d0ef61da417b83410ff61e6a07cc7a70e622a1c2d186850ef6036421186c7025a1e6c33a817b01f21da20bdc45f01c613c41758421077200d406380cb06122bac30a8299011a182a0bcc07b02f21b1c3d387310e9a1dec06c817b0f2208a43cd82f906821da402582ed0f4a17840d287190dc61644584853f0a6e16cc21a8a0286f302bc05b8379002d0d0627882eb161611742108035060e0c241a08021099a15443e5442196160bac27888f715d60b8e44580fe8453162406b8827166505ee1cf8421081e2a1c1d0802111f617d400185ed0c420ca43158b450aa206b414e8299099e260c2748229035105e606c812d00f61e6c3d3868502f203e607c82e30f4903e6025817b01a61a1407c81b1030f2e4c59b417981b201ec398867508be0464071876909e20bac1dc80c715d605ec01a83090532032c046861302f105ee34280ff01f2061c0bd881b00fa0a0438c4675876e031c07c837996ee1c6203dc0d900f60de433a88c70e6e1f3c32786b68f9f1cd406c812d16a61cba096c58902590de603d80d906f2161c54682490ff202d45a88a088bef06e41ddc58704a10de603d80d90f9e0de443983bb08ae17dc0258a4e8bef0eec22b8873124603fc05b80af02ae17041328487126a093c40d84050aea21f21ddc7a10c9e1b121bcc0b500f61f3c0718a0908ae0eec0168045009617dc1bc80c7109601f4141881b10b10eee03d87cf1412234c063845717462dac1dd43799412115c1bc48d380f61f3c50880d910b2003c40d826511a62de438e4a1180f61f3c05a8a0908ae2e8c5b58a11018e0eee5a783bb06c62e7a508c82710b32e1c42c4a09971a1e3a3e7c0d90b12035c3e7812d104e21cc0578b3090e72d045b6407b81b201ec33a8873118f09245ab487381b21cd4439872f08ae231c35b89790e5a02dc49180af173219ea498c0af016e19ea463c4571246115c5858727009603fc0c3817b14ea29ca439c73501b216243e782f70b12035c06c825103561f3c1748a610aa72ec4399407b8aa621cc03d483789fa20da439c0d90b0e2a3412487f996a21fe241ac4ab16b11fe60dc85870d8a05b43e1c8c70531154e06c807b0b0e2a341248b510372161c38b824d15ce09945c042498372161c06b87cf11822c844138af7057104b6056883480f704b403d85890aa6092422b8b6b0f861e0c365816d0912280414e8299011e099c10b854913cd1f0e22b83b506c621cc49180af016e199c40d82650b8109262a98249025a01ec2c4879f0d8a05b414c829d04ca08843e1804b148e02dc50d47c38d8a05b4274829904ca0a743a48b9d0b76133c0d5824b01e2133c0d58a108aa704b403d858916c224c422b83b516d60d8c3e1807b0b1204b42a9804b16c2115c06c8b7b14420eda3b6c04b05d90926096807b0b120be406c87f90492012c5d782ed85b2140418d42498b12038c12487830f3e1db43658457168e05b45cb8a01145e0a62124c58916d6092422b82ed16ca0ed2124c5890ae61b1405b816d11aa1c5c14c822104ca24d457480451436033c06982490cda282403e4ae9816e162450d8a478492071a50dc81b015e19b23fcc12d00f6162417c80d916c224c43fc85530096140418d8aff05ba2d6c06780ff02ae2dec3a287730f8721cc361455396c224c45d68b6b05db05b44d78872825b01ec05a812d05da154c3e18a470e29154e2c482ed00961c5c50d824715d228ea176c2ed0f2a23243b642ed85da115c1db83b5018e0bac3878b1114350bb62c4871714760a4448b412d80f6162417c80d9025a012c0568b5d0b1215c42a982ec96bb1eb4280831b15fe0b74334455388ae15cc07187c30e361c441db85010aa620f436947c388ae012c4918a1a825b02d403d85890ae204b43ca879f0eda115c5bf87c2825b16240968b110e2e2dbc3874b11808a00b42b8886f00fa03c4425412d8b1215c406c82ed08ae0edc06380ff025a2cf250dc0d901fe061c0ab85890ae221bc5be48d38ae221bc07f8b5d16210bb63ce8b3d0872113450682db8a6617842d8407b81b201ec469804b05da2ecc5da8a8d05f2012c50d879f0d96115c0b68299091209941b88659049e0c5c06782da943713a450d8b6b0d8a28040b688d5053207fc132824d0e2606ac03f84cf0b762e525dacb6108ae0edc06380ff049e055c58b4bb385da035c06c8251035601ec4138b330f9e0ba44988bb189d21342176c8d3151a03640568835015a0bb422b8bb1076e) (q (ReplayFast.packedGroup 6 0x67c25740ab81562e92036c00b002a26c202fc06d0dda017c036828f0d661a4c3dc86d1015a0a44342428f80da017c37b829704560a3a0f4c51903d10a3e036805f13420a3c36886f10e061fe4380864589fa1912036c05f00da29d423d8297044e1f3c53885c0851f017c497406d80da017c14b822b134229d414980830da624bc38d871d09fa0a3c36e4a7185320a5c0458adc851f161c1474a318b062c1a472c4ff11c9287e2c48b1a820708040814217935e085a147c4fd051d05ee1b0817a9367001457b49a78b0e2b0a30fca8d0c3d266e2c48a3091f3003c5c942538b0e094a019c583006523961ec88e490ef162443b45a989fe16a243ec59104bd208e2c18822909b10e45684249887a092241ac581164d1f062c18a9c8f77160c426461d852e0a641178227133618722b0c0ad162101b6036805f134229d414985610f720a5c27c84ed09ca16441108a710f761df43e089a30a76110421884c911a6002c00982b68f8313943de88f915291eee1108a7911f21b6a322c4a31079158627284ed09e61aac35484a3107a20d2036c9a100be19142c882930f9e0a5c14c822b045e089c0ad892f0b7e15142af856100da1eea1d1c045038d01b614c815b052e089c117822b00da2d1431287c10352007443e8021074521f63a887ad15922d2c185876a8f832b643fc47bb8dae29e457d81b90b0e1fd437243a3934610141d146458d3e0a5c14c822f044e056c5a085f280bf268453a847b04ca099c1348ac10c8a1a4c37686f70d661644222818b134e1b44115887d053a13e43dd87c10c3a1bd451084a3163201fc56782dd00bd269e4fd894b0d0921f6115829d02f623c42b746458c8a1c2c1328b4e8c8b2b0413289a114ea16e42c8864509ca13b4279887d117e297417c891f0d960f8402589fb16b921f62c8868f10fa1aa42228879143d1916132859104d2099c53a847b16ae22fc49a8a5d136608841158b5116b227ec4d3818b0b221df44d18645008a015404f80b3122e0e143348665144e19224d3c22b052629e436b89a696b31ae44d386ca936711ec52e859113660a740bd856d0ade152c28c86cb088a16d25abc5910d1e27ec4a3886f16ae1a44432894b126e19ac58980050a7e01f411d88b696af1a7c115829d02f615b42b785450a9614a443e4b51888a110421886b1126e2572560c9a1158227cc37685910de21bdc134826713062bec56487010bda0e8c0d1840513461b425a7ca5d134e1c72560c9f304ca266413389830c5206b45a784ed15822cf25a7cb3d056a13445604b418d322cf656483a0966715a42b6834506fd2cc601780db00f928260b4829c934329d423d8a0902722cc451288cf0c0b17044d0860496631e1c3ac826704d2276a09cca090e0a1e1c598892f0f661ab43ac8a7508f606e414b8299169608bc113815716661e8417a8aad0f5e1fe430e8139026a0eda599c3d701ae23040dd89410d0d2cc63ac82650e0a29743d989a789da152c13389a694130e6c2d1841f133203645044ac194ba1d5243ec6ab10fa1aa24d3c4cf035a269c1d04a2582de2892302c5bf0b82153c3024a0993fe2b02454c58911511b7629d86dd10790b1e50482c707412c4605986649573057c55c47f9852e0a6411782270ff12bae31481ac95d314e44b248b9888222e2573c53f12f52b962228a1a95bb04e430e49c982be272256cc2b3096d11863308460959300842f642ed85da16640094ac19482261255dc2b5099916ee58584f105d616ec2694a118446284255cc16f0c0d29d62dc829307360bfa510c44d144129ae2f080c58b661644062405f80be232a41aca6b052d0bfe17f87310e5a20d4530c8e30e6d293e10384ce906b0bfc39688350e11291e29f896a945f101450d428f89460a3a510c5390b69286e2c885b29423148c5724a098a4626124cec1ab145126162d1840d0f95248e2df82970abe1682469c53703b207ca465c4391591231e16483a486eb104c1ba848a91171134412c53f0b690bfe03d882505fe1a8c3c8879702e60a745b680f904421c542d0851903ce1b7c0f988b70fc207543a0880b0b3621ba17fc82500f60bfc3bd874d0f5218862d1840d083e0e842d08021096a17b447d864b0c42148c0d442ff9116238c3ac82ff08260e7a445c8e30d5921f62c381b90fe9209641287910e3220d642c839e904b03644128405106a061c38a4873810e00743e84835882621cc17fc17301da232c41a82fe90e701ec42c8694904b01ec50089d3104a0e7c35186c302e61f5c14e852104ce040a412c07b01b2274c500839f0d461c540b987d70b220a74245826504ce088404786fb04be042c412885f0dbd2166202818685ff0e8400f81e311f6184431d82cf06060bfc2448b43130920d646483a10596078c2fd8611007a018c4ce8084904b16444378865101624dc392853f0fc1036615983a10e8901ee06c807b0e0d202605b88088ff3056c57d40d981b201ec37f42db894a2b6206cc07b0dde036403d82db0e0a193c05a86b28fbf2eac362460b92aa284a16dc07b01b202d4359816d0dee0a6414e826904ce1bb42c8852116fe040e245808f0c16186c081811e81b301ec37d82db00f6036227ac4f50a520ddc4ad47cf86ce0d942e142db80f61bec16d86d10b3a25e435986ed0fbe1f0e056868581661a0233ac2331581) (ReplayFast.packedGroup 6 0x261a5d7c73500061aac4bc86cb175e02cc0568668975f1ef425384e50fb213125d6c0b7015e19a439a80b50d961c7446a8a790efa1c0a5d2c3b1138e0b6c1c78ba4975702d436548399072271a1a4c57b07220d2415d4b8594ca1b9a50ec7830eaa05944398b85119d21ce0b288cf053a09a4133887301d926f63c18755137a1b2c0b288cf04d2168c14e84250822288a4dec9230e061c7413280030f2a10fc08c847b0f061d542d185a10a320d345328a410dce10a449b83e907d6287416f879f0bd226f254ec98305322a7414b48c78522231a447c04b09fe0732298c5230a62103432543c987260f0c447846f00f50eee28083ba81a30e5406883c897470abc15381930bd52e7635083ca9413290449e8b051006288c5044849900a096a1aac3db117a2e745d1843d06aa1ec43df857b109214cc5d2c5390679212616c84c686ab1c840d286eb15f214fc5d24147887a0f6c1aa884907020ec45098146974710f45d144e789ce12da5d2c5370679291e52386d4974717542d94b9f8af612b41694b9d887a0f6c1c787bf173a17543d884f307620afc3908af90a3212da5cec43d173722f42d9433d867a00540058013056e0aec1d84b998a7a14d44b540eb807205c40754a478a6e291a5cbc14d04bd2e5617f87389727028c12f4add8b322b725c7c59704ba2df42e54b8d8b3215f214ac2910d21051e24b81470529216657985b2820705b432787d514020a7429086ad10b2040a5c3c28f0d4505be2c1816e965f15a42b7854d02f52bce21a8b2e9593151c2664a7f927a0a5c14c815b144507de0ec823503ed297e3e681d51599283645e858b05fd27ae0ee825c908716dc2d9858f1085276e197833b0a81244e1e78a12918f02e4058867a9173148c5244897836223e242dc2eb09e21342072c13701c91d5e00187970006299436f437f8b06165c1bf8756907f09943dc46018b16180232bc535122518ee2cb8285112e1eea319c2b505661cec559875480db162c2c182851442262c4a389fb00d9143e1e789ea8857160c0da828b04a90d2641c84c680070a3c001875d0f1610aa14ac3f908f1000e00182950a1e17543eb80030e9a1dec1a44601850a0fd2287c295051e22f453f839e8967104c4634295852a1d643c3842b80060d2614b82270532057c4ed429580060e6c14b83a101b216841158021096a17920b7c2850499000e0018519051e05bc3ae878b073e0e84564842b09660d2432989c9052a0c02001c28f000605bc3db88bd073e10142da442b851e05bc3c58173096509b61aa8539107d05be147800304ca0e6c300850f0c7605940b9816f0b060e7c06c83a113522b24319865704da10ac105820707d60edc063825503721eec38e830389da133a0b7c63b052a05cc0b781650c02143c181828f0dee1bc435986ff1136175457983a1135214645648653060118ee30084b30c630d8c1b283b48c030a3c18188bd04ca038c30085d510b61bf42c1871714be172c12e825f0a2223b4506825511720672300c303051e180414a817302de057c3a6877b073e10141d089a911360afc56486530602146425a88670f49180630087770965180630089af09651806132828f060622f442d877b09670a3c5c2430380061894001863109661b34181850f02ca000c3c3828f0fe6080430044b38c62046418180030a1e1d64132828f073e0e844d48021159223ec31986570c7609b4105820704020a740b9842b07d60edc0638b210f66133c58584b3059d0c0e0018787051e0c0c3d48173170b0a7410089b70c031804076430380061e842c187590f0e099423d846b0ba615141d089a9136e2b2401089db0ca6078c47d82010602184431d84b5019a0b3c07484f9060615b25c0c37d0915218e2b684890a8a218a1fac5cb0b660fd456a85b10a16204a5bfc88b10252df628882190ab118c6001870483eb014c0fa46258b16165c38f42c7829a0ff42394003851e0e6c2d1841f136e03641d085a1004212d40f1800311f618c4312863b04da0b3c03582c70351143e09f8ba68157144428787570156208a4dbc137136d2dee49b855896bb1ddc5ae4b798a5a215a5bbc36316e30ed43bb4b6d82e626ba402c3fd10092da62a2821096cb160c108884110092d861db80c70f752d763a488028a63107c298437f913e172a180c065041615ac2b4830106fd14c629885a696b7067440841af835e06825acc005171e2b1a5abc2910da12c6e14886688c3b0a3c5ab8b410ee62c6c23d861c96af0a3c58d87930e8a1dcc3fc4b51801a00143354b1b84ca2c6c14786a30f261c542c88b510d862e144a58b3a96a30a3c3c987450ee62d3e1338b4b84d227cc57d4b418b720a4c03d8a750d452c6e58d8139164f22643cb4b1b82721e4a4e1c2490b650b4e1b683b105a6270a58cc6e705220bb433442178aa2085a588c5330e492c1e1a68428881b10341cf4af78b3615f256ec59b05bd2b4605880b9002d2b0e1d8836d01620ada560c3eb07692a7611389c8901314044048828951b16444d144ef8a9613bc2664a718bde2da2512c5790b32166c16f83b08f9f24dc4a38b128dbb02c405c866a8c0b210c2da4513889210dc176428f8c0a0a3c134826700be0e6c06c85128d0b0414098460580be059456082988a2726644ed428f80be289453a847b13421674302419f8a26))) (q (q (ReplayFast.packedGroup 6 0x1fa43ca40bf80661ecc5d886cb0892047c3d387830eaa1a243818b0510ca29fc360826504be24dc0578987100a10bc24d4033828e1e5414787b50e3a00cc373811f0f4e169c3658445017d169e0a3871d0f2a0a3c3da80330dce047c3d385d502f21eb43c187550ff21c0c1328583171d051e38e80330dce112408f87a707ba10f40578af90a6e14fc4c3838f06da1c0c3be86688067047c3d380330892051c11585d50f6a1e0c3aa829d0f72099c5d5850f95962d120a3c033023e1e9c21e844907ba1c742c887830eaa2b6c3e486cb0a32169c3da85ef0f5a143c08f87a70f9214cc21e844907ba051c3df838f130d17be5a787b88b4f00cc08f87a70e3a16443e48519087a11241ee85b906aa143e08f87a71176247c0ab89dd12b500ce08f87a70f2a1124071828f0f6a175438e85910eaa22ec38187b913fe00cc2c18285026e17bc3cf85cd0c2a11445c1444988921ecc5db871d0c321cd422487b30b4e047c3d386ab137a1ed4310850f0c761c0a287c58108d6143c17b83690a02195c40e4621970a1eca224c71d0b4e186439a8621023e1e9c2ea87b5087a1aac3c187550c861b9c54687ad08921b2c0b287f9142a2d2a321c5910b4e186439a86ab03ca08ac3dc829d04ca1c0c0b286cb10fa1fc42868b5b04b9188608f87a70d5628743658ae50e39186630c87030e3a09bc15487030d56047c3d3868902ae1a8445888148c33169c08f87a70bb61ecc44c87ad17662e1438e8703023e1e9c34482390b56219435045ab8e06254438e45a78d56047c3d386890f2a000c39a85a70bb61ecc3f486cb03222c545c245a78f2a14243d9839f080a286c38e45098f061d54310416b8b2220c44328180823f05ac20286190b561eb428487b302d6112c36585a70e6a05b408f86ab02d610143c187550ff2253446a820110ee2bec3cf8459090d169e28487b302d610d422389870b561eb40d286e70b4e1c722d5c5090f6605ac2d58435088e261c1d782da8b5705ac48287948b4f08e446941f7815e19a208fc11f0ea61e54321816b08f61cd42f18a1d0b4d047e3a987950c8605ac20281f70f661c0c38e85ab08962284365810102ce047a3b6c26f04b9190e32186cb0eda287439a476d82d614243d987530f2a111c21a89870e061c74584826f0a191d4e5b986438a121ecc0b58405089618661cf87948b4f112c3654509924a05aa0fbc8e30f2a05ac202864f0d96169c38e85190a5a07dc373445f808a28c220dc3770c32117c22b841b09122d1c0ae8bae883b149420e40f7830203dc40a437d87be1db20e9c5ed0a6102fe0f287950d12144c58c86ab00061cd458d8bb5017e04142eb862f01261eca0b5c1d30f2a2dcc0b587b503a61e5428486890ea61aac001873504721c7458d8b151256175c3d9416b83a61e5423d85b905fe05ac22b879f06fa190c24584170d961c0c2c481490e39190e0e98795178605aa1bec1d30f2a05ac23f839e82d7190c0e98795080e14243aa89ab06fa2ebc0b886ab0ea605ac36547538a261c721bec1d30f2a190c203875509120df45dd464383a61e54284845b0e3a190c365851313721aaa321c417177d14260e9879508f61e0c3aa86e717161d4c203871d12e6217447187b30bae1ed44788509178e1aac48a845b1356190c4cb860c8c87190c1778b43179124563aa8783178e1aac20389151776115c5e4c79f143e1c0a5e3c40713ca24545dd8bc50a9e217a5e2c567178711f41cf4bbb93562eba48ac06512292ebe4b485bc93cb116c4dcc9b90b8114261bb84070f061d542b785670442089411689e508b628640ab8509054927962a489e5082625a23a9c71d0f7a074c3ca8baf171611ec42e88e30f66262c2da8539130e0e7c20b87030ea61b2a5c5c1d30f2a1c7450d8b8a92e71b9c23d87830e6a29e414e8a75129a1ee41cf81371136120c105856c922b08b44b9425787b2245205fc0bf16360414093862f04ae0aaa58dc12314bd22be15782a9047a17aa289c0ad01662c6a0e9c71d03a61b9c2898a650f65144e28986ab03a61b9c19a8735115e059c36580b9016219a43818591175922be0e985130d56039c06388ae975b09bc5dd88a0915f164437386ab066a1cd40d287030f5a09bc450898b04ba2eec42581de8a271c0c05b80af0cd211ec34481b102de01ec137881b01a603bc42382a483a7074c2898669089202ec365864f0f6616444a58bad0a1309bc38141d388921b2c0f28019016e009c355864f0f66031457c88af0a3214fc4c383e903a61cd40b387830eaa0a7446788730eea089c4dc889a83a7059c3c187550bae1ed43e2823903e2074c28487ca8a27112436585130e6a2f0c32787b29787028c22486cb0f061d542c88a8d04be1eb413287f88a27112436580a30c9e1ecc2c888a10e05112605c80b1163507de14886890a26112421b8669130e01640fb4bc18082074245ccacb117123ae0b980e701da0a6414e813b010e00744754b198dce1a2402c805500b62c6439f89468b3f10242cf48e9884623a25dfc15d090d237620b88dc87570abc1548279108d00ce06b83d708d60f1401982f686930e3c1d58348977b06c41d18a3090ef25e43ca88770e052eee0d88810977316443d987350b2e1ed4147879517662ede44c87ac976b297c0984bb38aee1c7456e85a10a32131a5d8c59b0b32) (ReplayFast.packedGroup 6 0x1dec53a8169165e14643638265117a1eac35389fb0b6a288421c8a03094a1bfc3a5882303ba02cc15d416984560a743dc813709da05a444d87dd8a9a293a3edc79114ea22f43d580030d4e1bfc3ed8719151a2a6c14287bb04be2a0417c80cf16c91f6e3c8888b134621342028a0303eb231416d41db8cd219140fa41af83b606ba3e6c23f0ba10d0600881d705220d023e4c68d05491ef61c684490af91a6e5818810875717ac03e869b0549001600283aa81c30014070416b800a05aa07bc00501ed1ed60028b1a8f6700144574349800a0d223d6c00517691e9e0028a5e8f3f00145ce4795800a2e8a3c6c005162901b6002806c8f0700145614779800a202218ec0050639094e0028252830300140c04763800a1f6a270c00509c11d5600288188ea700143f54743800a1f7239fc0050f990f2e00283ca837b00140de4735800a26c2395c0050f191c7600287428c5f001431746f3800a1bca15bc005056d0af600282bc866f001419b4713800a208219cc00506710aee00282ba846b001411a432d800a0cb2049c00501251c0e00287788dcf00143b146cb800a1cfa360c0050e551aae00287128d43001436045eb800a17aa03ec00500f91a36002884685c706cc171468b800a0d6c02c81050c5e07ea344c6ed16ae1aca33cc3d10785047e00282930d0619ac2dc807b065a0cdc19c8679023d1a0e0168687000a0af415b85a10a32131c44c8664805b0a4c016467988f60f74124833c805b1c34002867b05760af431c82b1005a21cc33188230d0100b6002859d0cf6000c33782bb057a0adc19c866703822b0c33c8017122600b41ed866d0cc6192434087f70cfb2a4c1e046798cf618e415888ea8cef162446680d707ae2ce2338caaf018e22ac49744cb899625d20cfc4cb033d19a62658b7c8067296c0194657911e00ca322c4cb130118ce265863284db09b4019464391be00ca31dca5d0065188655680328c331914019461589961f7a2fbc837006506ee0dd8032851b0a34019425384a600ca2f7cb29006516ae3fa803281bb037401945a9925200ca2d3cb210065161e4d380328b0b20ec019457f91ca00ca2acc5f70065136e26d80328aaf16a40194555914a00ca026c04d0065138627080328aa323fc0194513940a00ca08dc11b006514264bb8032837b06f4019450393c600ca27fc98d006513f64e6803289f7255c01944e3921e00ca26fc90300651376456803289b3225401944d7914e00ca26ac82f006506de0db8032836706cc01942f385e600ca257c557006512ae2aa8032895312ac01941b9837200ca251c57f006511262c28032888713f4019442189fe00ca1e0c58700650e0627d803286bf132c33c42f9899615620dfc4cb037d0bde271803285c7137401941f789be00ca0e9c4d90065073626587bc828f1354019413989ae00ca05fc4cb095d01de254803280eb128c019406f89960be2018c4cb0a0500be26582f6805b1754572400f84720aaa006c4f30ad900163388031005e0944338802f006201d40378077120e1f04346800f000a00342c385890d0602fc132826f0cf6051c0168851002d00b63458033001e001400681d30cce0734071802d027219ba0e6c00f0399074e08c847b0d0619dc33e828f0b4617042df85a108ba154458341478d1a003c00680050cf600cc2b8857503a6199c0fb8147088a1fc42a585c30f72114432f8a85111610820fbc68d001e0034002867b00ee01d40378a750ffe202a0e9c68d001e0034002867b03a601ec0e641d3801e051c01681cd919e2d42016c02d005e0f741714147801e0014006811f851e19ba05fc9350ce100fe01f81ca8067047c3d380330e6a02fc2ed8449032e1a240a340bf817e073408f87a700661cd422481970b5502fe381807103a61e5405f811f0f4e11240198735032e1a243bc80d31282206c0fb41d38a121eca0e6c0330e6a1a2442340bf8892047c3d380330e6a065c34480bf0f66176c0a3c71d01c32e8c154823f0bd502fe224811f0f4e0f743ca89ff00661cd40cb87830eaa1a240e98b150dcd00ce38e81470dce20fc1498033023e1e9c22480e30f6602fc08c81470dce29e428987bd123e073442a8795051e03843da41cd889200cc3d987830eaa0be41be879513fe074a070c11f0892038c01987b3052602fc08c81470dce29e4289891f00961e9c1f087bd09ca062c2d380ff089202b405986690b2e012c1af81cd15fe038433c826286bf047c3d38449031611ac1af898708860e0416a83c08b4f112405f80ad0b2e02fc22480b313d619a2289c52d0f720a742b4856f026e082c0bd4147817e144c22440bf8d9602fc0a343838b2e172c2e68383113e09721c1c011100a097a05fc703017e1b9c1c1883f0892047c3d383dd052600cc3d986890b4e2ecc30a825d04be02bc0ed88050d82126c5be8b650bbd169e0d287ac8707101401989090f6502fe36580330f66112408f87a70d1202fc2d38265028e0f7421d85ef0e7e06541c188ee8b4f051c14984491772252c2d346158892169e05b81f6817f00cc1498bb1017e169c2ef86150e0621945bd82108c2b099430a82850e0518563da803312461eca2d3c0bf00661ecc2d382650b8e17be49187b48b4f2ec42d383fd04bd02fe3658449023e1e9c0a383dd017d169e4c3878503b221220a3c0330f66)) (q (ReplayFast.packedGroup 6 0x1ec00b869f0d5e040c34a423580f608d412984d50d5e139c3488b410d2a0a4436e44e78d3e1a6400b84e70b460a74204841908fe05d42e085231485139e34f8699002e168c20484191402284226ac2530006135417f879889ab005c1298173053a088411a84d50b421c2c28c83350dae0a440588ac70d05135600b825305cb05cc4d788ea84a708d45ca8729002e1c8c45c86d5118e1c2211ac07b002e193c35b86cf0d72168400b868f0b46102435f89bb140224e20edc23503e103d611d823300f903be0c081b501ea205200bc719002e1cc417281db04a61bfc13780ef075a066c03e86ab0ae221921d6c143028220b2077c0170e620b9411c826f054e18ec49b81db00e603bc3d58861069e0be40538b6481df03bc2ce85b90bb9094e00b873105ca08e412982ab04de1bfa129c0170e620b9411c82a5002e1cc4077859d1285076e17280170e6208e408c871903b6094c15241db8f6a0b9200bc293075a1a9c03d80ef0e320b942ce85e30dfe0a142c187bb0efa05bc54d83af0372034c5188a8f002e1e040ed44ad8fc21b2c59243af819e1eea1d6c3ad00061e44172871905222b420fcc1d90a6a07e21d6c0ef12fa1b1c3a6877b01ce168c14e8299127a109409d8a2287530f0455443138a0222ca172c0ef14ca1b8a169c4a70579094e363829101de17ac0c6829315a2024c3c8424980ea15f2123c2350c5e07ac08287ac82d70bcc068413987a21352077c7a902d604e417280ef086a163c2da8731065e0cec2a0838f0b1e092439886ff0e32161c3ed826f11421db4403819d048e287c4084249871e10d428087bf06d20f7c37f88290e3215cc54c40ef85ca04e40b587a901de1bfc39882490dc61cc438c87db034a164413788a10eda201c3d2863b10220674123850d110d09262c482490d8e052438c42498b12046438c859104de228449f8949022903ee12482d281df0b9409c87a902d61b8c07780fb05be0c4a07dc7310dc603ec37f825306260d660dc855481f703bc37186ff057e0ebc07d42478f361fac3b440fb845203ec28c853309ce1e9207dc79b0b1a16bc40387eb0ed2069412340ef8e6203bc07d4247910e1e92077c80b01de1bfa07ec533110d03be1d683a9049202bc05b8017095a15f407782770e06091c0c08b1e81df206c06980ef0f9103ee39886e301fa1bfc07d8779062503ee07d83910aea0e1c05a80b7002e0d64077882686b3018400b87cd0e06196207dc3b107be03ec05780b7016a03cc1c38061002e206c3e6870281fb1cc437180fd07220d6405b832c86b30d64189c1a50f4903f61d883df01e602bc07e80b7065a0d6418981d10d1a1bfc13c881a86b314e44e34313806206ec37f42e582721cc43d4816b047216a4124874b05ca15dc2bc858f140614fc18983b115da02bc07e83df065a21d40e881b3098e00c2189c23906b207ea172c7310b5209242da853f14061bfc1c785b50a7e14644d1823905ca0ec405780b70626005a172c7a5057e139c0dc8657038e0104172474b82d61ea409c85a904921cc43f787a5103a16cc403874b0dfd20763d4880b8b221c623f7c53b10ce2bc44d1474b8e32164413788a10c76267440843138362071c0e483130062180625483c10af916a6398858d0e3207643b686fe828f160c5474139852605ac3d4860102721b1c225871915b616442f087f10946051c37181a50f4a262c3f741478aa22b4209cc7190c020a4c40585e1027209242d681470b522cdc3d2413982720cc419d81470f4a06943718b0d0e95051e29984dc82732be425185910e9a1dec3f787a5034a1fe437182650a7e1544586838f103a1bfc4118841007f051c251857d1082097c12e8139095e043c0f6803f00f9207638e825e8fdf164429c80750fde280a405c59102320a4c58485190fbe1b8c115829d12fa1a9c03d84a3101613e4279876909b21e92300c601103a2c2438c481d8c020a4c2f0881d0dc61d2e2c585b504921c640ec874b0dfd20762c581a504561ee43d2829d103a1fc4363481d82ca1a9c3bc87190ed2099437f88bf0f762e843cd460189da0a4c3a6877b0a3218042f0881d0dc608ac3dc829d0ad215bc09b820b011a217a40ec1e50a7614fc586838f0e321bfc40cc74b033e208a300c5190c01202e11589890f711f7e29b89c28c0313b4149877b0e321bfc30087ab00f6152c54386a7099e15a40d6822f0c522a72300c5830c0105ae3d4879102d61f7c3988a750f56202c37f85830e3205bc54d8a8f0c8a06e2405ca0d0b611fd62f5825e8fbf1bfc0b587a90fb71c643aac59104de0974450800514de0776106875482d71ea40ee8731100e05ac37f87190b2209bc450863b0fea20420b5c6ff03ba1cc43d488070fb61f7c3cd87eb0ed2012c3fa8809039e14043d281a50dc605ac38c4809853e1a34069824a8feb152c27689be8fd7152c27682eb146e19c23efca1f0e311f6e3ed8731037a1bfa1d1c2a504be041434641bd837a094c1d147db83721bfa0eec7a903ba1f6c3d286190dc61ee4132863b0dfd1f6e3c881dd00061a9c46486ff0ed20b1e0dc865683bb1ea43c881dd0f4a069437187190f5229d445e87ab0dfe160c142874b04be24dc334819f1082174c2be8b7f058e0e545b241dd8f2229d43d581dd0b061bfa0eec7db0dc61c64115829d0f7204dc3c8800309da) (ReplayFast.packedGroup 6 0x10cc01181fb03aa0d4c04f807c825f1a2c3d38293025e1dda345c10b0e9e0a44084868b0cc5040e45e81030b611dfe21c8b668ef7012c3b847778e721eb43bd874f089a1dda3bdc8cb0eef24943db469b84de1a6c45047738a0220a21acc3c103720c842218359029e084c07a8a8a8ec31d842d047698eba0b923b0c5070e211d4e0bc8a8d09360de2363c6c703091d362c4870312421d4a107c20f037d14c656585308e9702cc398c0ad0cc51ca61bc85ae8e33295c2ec8a1706d51c4627888d88dff0c8437d46f7831e01f2371c5eb04b90fc6218843d0e490f9e2c4843107e20e4c48e83cd01ae0f9a365c43d0b5d1b0613f86c10d1a066415746c78e0606640024185854e0aa40c2868c8d7f06140cc807c885b10b426086548c970d9432546a788821c92350c581087e173234fc0f505122e5c2e946798f660a9c0cc85ea86430f04190465783621f1a325c47b0b6518e6218843d05e518d60ca86f88c630e3c21787be812302440e3449188920e34248460f8c7e0f0a306c9ed00790d1e29b8ae68037006c1a38050810b15140e9406780ce02120b4c06702d1181e03388728be7019c54e450f80ce143a2f8c067130914c603385308bdf019c50445e780ce29fa2f1c0670f95178603387f88bbb019c52145db80ce2ae22ecc067139117560338afa8b53019c55f457580ce18d20bbc06702ed155e0338b448463019c118455580ce292227ec0670fa113ee03389ee89c3019c4c144d780ce200a214c0670851130603385e68803019c2f843ff80ce1832194c06706510fe6033860e87ab019c30343c380ce192a1b5c0670be50d9e033893886c3019c44d432580ce1f92191c2d515490c860dc85aa85ff0bfc2c8858f0b1a257a17fc5770a72131c15f82e70b220e8438a42f392d6004c00a800b023d02ee08c80ba85cf16342c782df0aee164450384c6858b0e1418b423587f20daa03dc3ff080215f2035c69100061b52034c54d044a15b2033c23505ce13841c0832506460c84035806900ce18c45ae844905e6135c0d9807b07aa26643c584fb087e0f0c1c983950576155c260407b80f61e1c16282ff0ee50b1616282e785ce1dfa162c2c50ec208d426c42e780f61e1c1b383610a4a0b9a273c38100ea21aa248c2f30cf1026e249809b09211386162876089bf10fc49d42d7895206cc16b44d581f612861bc85b286030804180449f85261e321b7c1e506dd0dfe142837e875b05141d6416b87b205aa24ec1930f9903ee06e80fa878f10dc1e3447b86f224621f1c47b07c50f9e23d83e6833711ec0cd444f88f6113a24dc47b0bc1126623d85e2871711ec1c5438788f60e1a23ac47b08e911ce23d847288ef11ec23b4017893e005a24bc499002d125624e80168927126c00b4491892e005a247c4a1002d06560ca80168333066400b417f82fe005a0c1c183002d06160c2801688cf119c00b44318862005a217c42f002d065e0cb8016879f0f3c00b448d892a005a1ebc3d7002d0f561ea801687c30f8400b446d8926005a1c2c385002d11ae248801688d3123c00b444588da005a220c469002d10fe2358016887710ec00b443d8882005a1eec43f002d062e0c58016831f063c00b43db888a005a1e5c48d002d0f261ee801686f310f400b43658baa005a1b1c5d9002d06460c8801686ab176c00b40dd87b6005a03dc07b046a0b143b080dd04a60d544c584c10b1e01d4210836506c60ed43bb844905e616cc2eb850886ab08d4162876101ba094c1aa84c10a6613f21aac4050862274c00b42538a7213fa03dc2c50ec21ca4129801716da1a7c025807b0b1608d425180dd08420d941b183b50eee0bcc1ec85ef079213ec4094253846a0374162876106aa17541294355846a0374162876106aa094e3c584d904a50d5606e823506f201d41628761084216e427183550ee6000c34f86a1120a0f2a260c0150026002c31c4379858a1d841b2836307aa2dc206ec6f7046a06e406e83a90e21037638880dd00f608d41b9c2850c7503764cc80dc85cf13cc2b340fb8af216342c780fa85af112417981f681bb0d941b180dd16e20b143b083550ee61ca4001869f00960f843c5858b046a128c21082f30afe0f2427d82e705ae204a06ec2c50ec21e2c2ea858b046a0d9408d837316ee138406e437386aa1dcc3c585d507c224143cf42c589f20dcc00b8235139e1464162877309ba1dfc2928787087a2be438842c586c60d8418282bf058a137c3bf437393320d8c1b08373057e2b821b9c23506f20dcc3bf43798f160de43b9836506ce0d8427b8a19090a159c20285190a4a1e1c2c588330fe226b40b686be86f30d8c1b084c106f21dfa260c23506e7110c03a836706c2130428c84f90acd0bfe20a89d2846b13b411a4253851e1dca11ac36306ce1332072c03d01c9061e1b984190915040e56a85b30a6e295203dc23502061cdc5ca801700f61ca434b87390e46021435b844b030e1c22042c9c502ce03b400e89e51106115c4288085158a18d2081c017020605cc4d782530eba23aa129c253002e040c0b989af14021f5c14e820105fe1ae45b589c5076603b40438abe85ff005c172810284a7005c081823504a61d6417242538206000c12987990bc2246a129c01702060cd417f844b14d5040e11a807b0d5a1abc5a086950b22040c3ff868e8207))))) (q (q (q (ReplayFast.packedGroup 6 0x25e40ca4033805602942c488c1129206ac0dc80330096095c1ec86e701a20ba42a9850103a100ce052802b015e1cb405686b7118206e40d58589072a035c393802f119a0f341eb8451082e13b42688781101900ae114879d062e03cc01581b109d206f437082bf0a5212da015c03300560ebc38b402b81e60adc01580f287cf165c142825d04be20141f340f3845203cc26f4317806606e425d40f381e606e40dec0330b062bd422f8a31029e253c44b866c81e703cc11484e50062012c33f803307c20c5c1c28a3081e713941148031037a0f7c3c789790d8a00cc2c1891701e6209a0dec4e5045200c4025867f0f3a00cc18b81bd0d8a02d43c78a830f42162c445838b00e2225c48b41bd92f21c5c0de878e89cb00cc518804509ca08ec0e844e58452137e51d879c84531c5c0198583014a1cbc14283af146218ec32c806f0cda137c3628229013b26d404e8a7689bf00cc2c182850cb2245a019c0a50e5e1e8c01986c5016a137a019c0a50e5e1e8c26f80330f3a0df417a84e50c4116ee3ea8a0104ce25342ea4033814a1cbc3a484e5037217841328032837b029439781bd016a06c43be86c502de1b842dd883f006516ee052872f09cb1e8c26f81bd0e2e1d24052877d0dc2139453e829c89cb068c543878a89bf0a3c3c74229805e139411480d70f76137c4bc871489bf0f5c26f44e58b72088c12184ed0b761c5c27287ba8b771d242c185ed14621c5c142816f0cb206ac33684cf0b2e0a142c185450ba6051c2dd854d0aad16ee228829d044228640ca8469004e1d1a272c0c7155e0b0400c866d036212ee0b7871685830b0427287a305d612ec33188f703620bac3ae80e31036099414c829702b608840e38035060e008453883b889771d7400c84ba89cb08a406b85890f32209c4bc866307ae18d44a042c18d9e0b043d180d70b12209c3a542c185821d740d184bb8e22216c25cc209128911e6141807c85831b3c37587210efa1d2a111c0cf04860b0423c8583075e093c13280ad0e161b4c35a8299052e088c28744798dd602b40b486ce85830794160875d015e1e644ff88c90bc90b060f283af015e0b04258870b0e2a0f8e4ff85e4858302b45d4871a8487090c16080af0ec90b060528727019e0a3c1608770848711e43b882430c9206c40b7870e848711e4052872704861b6c0b480b30d79090e23c877108be090c119c2330c4d090e23c877105820f8c06380d30ece0edc03e80f508a2253c029824303e20f9e33483e688f30294393828f0eca11e405b8648868b152c1a24479814a1c9c147876504521d9c2a5873b09da1c3c3be86db068b1ee411582670ada0a742b48345011a147c49643e78b06174c108859311690f8e06b82c18f761c3a122c479092d071616084d68387185436741bd815e02dc33640ef80960f8407f40a5814a00143bb80ee814b06f405281c3036a06041f3806f0362071412283e30f450f9e06b8b1f0e990f8e43083630bae266c06787a10cda238c05b878e848b02940e181b50302071412283e310c21dec07f4245837a070c0d5885a838b070c0da83e70b7206f405281c3036a06040d881ab01fe25040258045038a1c0c35582450c9202bc55e87ca848b1f3425c80a5038606d40c084bb01fe0fb412244bb809601143a68766897316e40de80a5038606d40c081b103560bec25c80ff128201140e287030e9a1aac3368573015e25643e844b9838606d41f3c18107c7034c122c2430f91070e40487a9038d03de5b78354814b03dc0de80a507ae0d8c1f083c906aa070c15282650e0609bc02281c703621ecc38b83e3048a1d943f5879887c724bc3a542458fd224bc36741c3814a0d541e483e106c60f5c0de868d047e202414f80d30d5606ac0e185bb0ae609145968abc848b06f43e587d111921f343d840a5837a1394052823f101228c43a681b107c602dc3da40a5837a139401780f7054a1c0c13c827b008a213c0e381d10362091401882ff0fae1cd4052857d097212ec43380af07c60f9c33b47d78056009c3a3838706a60d4443347b5805e1fec3da44e587be139411f8809146206ac0d881bd09da1f5a272c3df009606f407b82a514b2071c13d84e5035606c43ebc9530f321d2c3eb47d18fa21e8a3ebc9790d9d1f46514879c8f9b1fac0de47b5815e1ed23e5c76b14521dc23dac66d0c922dbc33145bb917e2184125884f03560f243cc87650f1e16ec49747b38f6e1dbc3f587a08f5b1e5c05b86868f572dd43d847a9808a1c0c07782a4837b06e40de45598c4217dc19085590c760bd4022821f16611e9e4db83608f4b01dc28587bd09b500fe40c803e8f3f148c0d185e28f3706540c1807c86fb012c114837d0f2301bc2fb42bb87220aea3c6c003073622f417f861c8f1717b42ab4787821e096a36ec29116750a5634a868f052a1b7231ec63d07851e0617e84848eef08dc0c042e380ea110c44882e3066d1b1e1ef87be8d17121c0468484825b115c09641e98b2216d40f4825c8cbb0d5436345f98d1a0a9a219c4010cb90ea626085f885db06e41d442478fea043403e41db84de076c051882a83b709bc050824e825f076429a84a503f207cc263823d0051008e148802306620cec0ec82ed0cc601640ed4023825e091c3da80230e9e166c08587ad00aa1fd2011c29100b604c408481050cc6) (q (ReplayFast.packedGroup 6 0x17e17f8248808f0f8403987d9008d009e02f826b01ae0e6c0138395030215c4126824f0182029c12d86d28303017c06b820d0d621fa437482a30b65009e0ee8571049a093c060802711461b4a013c1dd0ae2093402f824f0302035c1cd8395004d030628a819c804f0a94052868d0182009c4c8418180be031c0da81810e7e1afc34889c50d61077602f820d058a0a9c15486d3114207743b642c581ae1ac402f87e90dd20a8e4bc8354841b017c369876d041a0e8c10ac76d05461cfc10a869a841b0a9c154820d0e7d035e06b805f04d709bc3694195837210840ca40d781ae1bac02f82c50dd20a4c36b82fd074e0f042c4892f0a96264c370813f13ce11741fa852b0a3a0ca41ff86370ca209ac03282070402134c1758b3287eb15a42b38201077b023c11843a785fa1bac266863a85fb13b431d42c58dbe035c37582fd077a0fd41c782c5074e16d21fac6eb05fa0fd44868248899b152c54b43f5878216241fa442b86aa12821fac6e109da017c14983f5080a0de422b8953110a121c3458207026e15d21fac54b0b66279c1aa43bd81ae1bac02f86e509e60ef41e085890a961b84035824b018e0edc22b865c877b1b941bfc63b133a093217ec571121a18ea06bc0d7147e1b4c2c1805f04f6196405281490f760bf435886e90c9e0d8c35088ed06fd0bf62eb83f481af035c2cb86d281af160c02f80d70da60bf437481490c9e1ac217ec5d715a9035e2c1805f04f60d8c2e684450bf1017e06b86e500be2264374406b8356133c0dc405f80be1a4406b86e50daa0ef436d84f700d61b7c36985910856133408c87f108962b6c28c84d10dd6126c43c84db0a9628b425b82fd0acd136e1e081b90f4a15041ab84df09b612a405880b90cbd137e1e78a1289a31644325817314320ddc2288b690acd0ef61de86e900be01ac36986d50d22035c372842b0dae0bec072c7750e32069c0af81e3053217ec07244cd8dae1ac40b288cf01ce03b44db829d034e220c04384fa8857089c2c88297053a099c0b281730c961baa1dec0d711321b92170c20b04060a5a104c4cd09a208240d641cf871a16241e7857d094e1e0a06bc0d700be01ac36f86910daa1b5c0e78579071e181c35882e1058a1fc2170c6d50dae1ba42d085190a560b8426e41cf8daa035c02f806b0dbe1a4436986d7039e117c30386b1067e1ba42d0852b05c10cfe2cc85330fe1073e36a80d700be01ac36f86910da61b5c0e7857705fe166c56e86e912ca0cfc170844309890b862d0892f0a3a09a413385ef1326168c1f582e50851073e06b805f00d61b7c2c3854b039e0b843b9857d0db6162438886e085c31b542a584ed0dae129c267865f003225141138267052d073e36a80d700be01ac36f86910dae181c05886b081af1b4c3758597050a160c06b8ad7039e09740ce87c1014e097a0e7c6d30dd6165c02f806b0dbe161c276858315ae025c14286d70cbe00640e78211028e0b840ef826301722012170c0790856037c41a843f077a002c24c844706d9073e2a282f9099e07f44a240d78da6017c03586df0dd6025c2bd8391071a1dcc32f86e10db60bd41708621098e0bac585845107720844063842b0c89025e00884a7036227c44118773035e1f041c682f501be18840a882f90421017e02f81ab0da6073c37284b909da025c4a986ea812f017c0d881ab00560ecc36981cf0dca12e403783af1462197c04e80d680bf1b4c0e786e5097200ac0b786eb00be140433886da80bf073c37286d3012e15cc43d805f09be034c067807d035e197a26fc84b08f2092a02fc1cf0dca1b4c04b857310f605bc37580e30daa011457f865f00be02bc36f44b98782110c0dc8097812e187a0e7c6d509721b6c02584df0372108431d8aef039d137e25c86db00961b5426f86eb133a28a42a581c704420a7414b800d011a099c57584e089bf00ac27486d302de1eec0d580c7076e11445b484ce897300ac36b81a709be13ac25c871089bf1b4c36a83c1037218ec30f8265008a2d3216bc42105ad12ee253877288bf0f0403b4395920a1b7a18bc44b0f0501de03b8b8c858b14cc57440c985d62b041dc8b0b07fe032452642c1886a222212bc2a5054e213c35f42298a0228f2048c0911555088e55481bd902220aa0cac2790e061a3447e415380ee145a0a2c3650b6503ce29c8533002503be22084310929011e03e8047032a0b1407f82e911ed035e015885b04850106316832880672b2409e89a9133e0ffc526402b805603bc1ec8033005e06e44544033805603bc0798041118206e406b8589028a0f3422883d904ca00cc2e0822281e7010401580d70b1205141e6815301a2209c079833708ea1eec38640f38056035c07783d301a200cc05981bd02da1b0c14780f30d9d06f60198b170081051601580ef07a60e542c480d7104e15e439a88a9016606e41ec80d100820994019824309da0a640b686c3051e0b04079c7bb0d6903be02080ef02ae2c5c01940ef808200ac06b80ff0096011445481b5037203cc03e40d1808200ac2c480d707ae22a40da81b901a21be403e80ef01e7054c017893a81a301140ca80fe808322fc0154033814a00ac2c480d7104e00cc33d80b3016e1cb402080a516560f5a020c0a50056162406b8827006619ec05b872d01661adc02080ff117e26cc0a281b500fa) (ReplayFast.packedGroup 6 0x9a0f2c1e513b508ce11980268de72aac01344d189a2009a0edc1db004d1a7e34f80268047008c01346dd8dba009a1a3c347004d1bae41280268cf319e4013412f825e009a081c103004d1ba63a980268dcb07943ab41f983f2009a370c7df004d0d061a080268dbf079453d40f581ea009a256c4ad004d0d261a480268aa3154401346db956e009a007c00f004d1b5e46b8026870707941c146d59732009a369c897004d181630280268da3210c01346758cea009a360cac7004d1ac6546802682f305e401346198c32009a34dc88b004d1a46469802686df0dbc013468b91f2009a33fc83d004d0a4614880268cef2bb401346719296009a336c94f004d001e0f280068cbf23cc013419d83ca067232ac72b004d19464fe80268c931d0401346478f12009a31bc785004d18d640f80268c5f18bc01346318de6009a316c77d004d180e3f080268127024c01345719202009a2a7c937004d150e45b80268a832194013405580aa009a029c053004d07be0f7802683d707ac01341ed83da009a030c1e500c107660ec80268a7f07942a145378a6e009a29ac535004d14f60f2854080b3016401341d783ae009a11cc239004d09060f2824083bf07940ef41e183ca078202dc05b004d015e02b80268a7714f4013450f8a7e009a0f9c1f3004d07ee0fd80268a1714ec013423b8476009a11ec23d004d127e2c8825c87130f5c249421f8596178a10ac21f05f1052610a857102910d4624f8026802f005c2498351071113de27b802687a70f4c28541d583aa009a285c38d142602bc1b682b681c303843ca4031838e0724025803083e307c401345078b1200fa244c02b0ddd03fe05080fe88cb20e401344278f2602d436443c788ca12221b3cb630d89053612f825d0cd221040a685d282eb160c01f415b956e2162094c11d0d2d00fe01f869700db00f434a403f823a1abc2c58695050a01b435481a5004e097c49b894b02522bcc57c882516260e3c420871d007e01ea094c6a900a20694013811d0d5e0a142c5894b0d4625e4347886f164a1f3c335853f16b101b634a811d0d5e0a142c5815b0d1e21bc43e812900d9056e34a805112f205b4351829d044208ac0138a8d11a62bca028c175004e0d9c02886af078e1a5c1158ae306ce014435788bd0b6216cc0ad850b0b96160c34943c78d8206120bac36700a222f435787fd0a6e05d2028c0510d2e197434942a78e060a9a1b3c36506aa1abc0288696832b065431d41758b66056e218843d1625047634a811d0d5a01445c385b90526126c56d868f0faa09942c88a1b0b621434579411d80a21a6452585a3140216841b38419052e0a740ba847f0bba141c2de405180a21ab408e8b8706f6056c14a437b84ce248a0adc69900a21ab40ad829904d217ba0adc0510d5a1a640ad85ee823b014453286ac820303743df405180a2164434a4051970e0de402886a9020204740138a8d0d2904765c386990f7222ec13387f10a1e1a3a080cb8700a21aa414985190a6614ec29c802705e608ac1c783950d3a1a4c27c85690a96161a028c1a50d2a2e1c14980270b8214dc1bc882505e6146425084f300a21a7406e860e80a32e1c25882fb00a22554160405187962e1c39e8101078e1a3c1f484f30b3a0e6c34c84b700420b0c3168569131e15bc2a783ff065213041bd83d50c0619540ad8051084e0472316c699044e08bc2f082690ba918ae2d0892f0a56147413382690bde189e4c985a307d610a230fc9a3004d18562c484e08c1f0de42e088250a3214dc17985fd896e0afc16045fb871a0aec25d82f48bf308ac19a88d50d1d17061bc85b4840715bc10185668aeb140452c455384e61e1a294c0b901621992182c30914a20c1228bc431161d0ae600a800b00260ae228ac0030d5112a625482bc89ef0bfc40744958a5a15a222ec4f91221113e22c8ba687ef153c2df82010ad901360dc804c875b0bac4f48b0a875711441b88494875325fc12a435d884223f20edc5b3156e045a0a0c64701ef1c8401ec65d0c8e02943aa826f05da16443b688a1042a204401e8141033a0cc419d853313161294202844f03b6221c0e180f70d5e11743b840f785260d7407b86a50e92019a1aec73b00ce1a7201ec0a504de164445088110356191c17681cd007a254c3d5403d8eaa02941378591114220440d5864705da073432e81b5042a2eb411c82a50756055c1d689530079076e137859111421d5410a8589127e252403d8114807b01fc052826f044606ac17686af0eba1b3c3d881db0cc6045400c8a8907d200c453680ed0f8a0bec2a383a9007905064d1823915560d74407826f1142085446983f7054a0504009811489d70acc30782d089cb1ca42c6858f05e622f2270c3cf0fd9136e26d848a88ab11542de44db87d6122226ac16302ea0f52269c207035900ee104803b0bfa18aa268c2ff07b6268a266c17f0ded12fe49784cf040e25121d1c22d10fd085610a826f0745030617f80c1144216c421c8b10897b164417f871a88e716644f540e18eee0382138c27104bd11760b388d0877b0ff40a6c14d08e50e9e1aa84d4872b037431842c582ea2e02151c0030c3905161ed814484d70d542db420d8ace080c11841dd894e15f2042c519097e12f404285668303128c0e94027804e1b4206bc569077a159a060c2ff0b65))) (q (q (ReplayFast.packedGroup 6 0x1dc43ae893d160a168c1e186130bda168453180370a3213740ac80e9019203320a4c7b711321ec42808149011a1fa43cc82d9124e16820a4c7b700821abc44c87b102921ce4001879907ba04042bd877282931c1c39081490ec501063db8041038322643d840418082012c38387b706fa14040c38aff0f3215cc3f483130e620232020c70701a21edc3ae87710b461684390834d11321ec425c84ed05d61d841048ac1008106461ee808c830f03441d983e100961e4418e418189ee126c268414d85fe16cc5508a66825f1344046411b83220232051c43d0dd5023604680a3075a1a3a051c08d0d6a0534051811b025d053613786b28147028c20f412f811a1ad4359825b03aa08e401e834f04ad046e071808d01461ad436486b305da00f40d28811047206d412b87bb014e0f9a042c2bf12e20212051c6b501461b343a6808c81471ad40468a650472290408d80a306e61ae42d085190a5607cc0ea86bf025e189c367412f86c624aa08dc6b514ca046c1b986c3030e0e3c1c8828d068221c208dc11b00ea081405183730d8615e435a85990b362b744ae843b09be040417a84430a11046e051808d040a1ad41b182d70b2e046c1ba40a386e61b0c258808d0382053435e86b5025e08e4051853b12ba0e3c2cd81810386061e10282488303053435e81c1014613e428c83770ace151422e8373011a1ad4097853b12ba167c258829304ea20d436282f5030e110c03a8180830f0ddc2b382030a8e2ad4519801f011213ac118841911ce061a0e1c37709e2167404683730d721b3c42788691496264c2a583f70f2a275428e856d12da1a3c1e18171010e18fc53182d111c1028e04681c104721ad41b986c309ba08a40a686770cce0aec05180a1069e1b3c017892f1326070c132845110560f32114c9c703ae2b74371823d03e505361b986c3038208a428c87e306e61b0c25d83730d860da429d853512ba023435a859b029a199c38e8b930ce60d3c1398476829b0dcc36183690d8a023426c8b530d9e09d4189857302990a361b986c30af60e3c1c884650cce2c8c29d853512b9070635c81118346148a077c6290411023607786c9034a03bc04683730d861ad408886cd06de0a342c881c110321aca0e0c3730d8603bc364808d09d21b3c24d860f145a0f3c06e8366822303bc44c86c881df03bc08885190a161052088c6b30382044435a41c181de1adc1b986c3011a1ae42dc83430af6129425386b5089e199c05b868f03822be41b686cd0b460b941e780dd0b421b1435e834d0ec203220e0c4050b460702227c0a10f750d0e1b986c316461ad41a48822822303bc35b808d06e61b0c35c86cf0dd21b3452085a106f6168c497852b0c56264c204813f129a135a086c25d04be0754088810d00fa18dc07a805703f50c16560842906862a8a077c6b706e61b0c046822b0f720a745328157026e1b3417f80ef0b821adc115808d09da113c182856c889f1adc2fc83730d860ddc22743058d6e17e428a852f04560a7404684ed0a9a157426a860909620dcc36187790d7a0c1417585048a2b023435b822b053a055c3dc813709da0dcc53286cd01de0bfc36185690a961b3c08b85f91222113e3bc86bc822f0d9439440ef89da1ae428c85330a7215a42b7895d0a9615342a3837107d21b3c499836501dd023635b83730d861ae408b81a3034a1b2426e84d90a321af42f6822b0f7213e414e856f0ad204dc046820b06d5107e0d286c8822f0dcc3618117083e1b2426c8892883f13cc08b428d86e62c2428a8a1a822f1adc20f86c9034e081444c81170d6908161e086b2822f0dcc36186cd06de1ae4146811715f2146425b82bf076217b435981b9040a1a3c3ba82e50be61aea20fc4dd0c32146420a4139871a04e21c1c2390ae90dd613a859706c61afc2e6837512550b5e13a8363070505ae210804b05ae05ac38943ad814a1aca1bac4450c5d0dce1ba86b50d660eb435a86b306ea0a3c1b986ce875b0bb435b437586ea1adc35c83ad13fe078c4a683750d6e000c34786b3075a00ac308841f02c6135406583b7090213b41138a34883f0a7414c8201089e0f521d6c3750d6e0a3c36786b30b06000c347802b076601bc1d683e100960c7436481a504661e6c023c3ed008e01f21d6c3750d6e000c34786b30056107c36686cf06ca160c3c686bd09da0eb2282c02b0d65107e2d186b50d66107c1ba86b713fe0a3c36782850b06165c001868f0d7205bc3dd88bf018e1b141db84510ba608742f8850505f110562d086cc86eb1d4c36686b90a621d4c366835102ae1d5c3aa86bf082a121c468885709da0dd4515851d12151d563a986cd06a21d54347815701ce031c40a86b28eaf1d4c36683510d6a1b3c2cb88e30d7e150435947558ea62cfc0cb47538d6a1d3601e86b288bf0cec1cc845e8e970a44390448f879e137c24782bf16391d260d981ca8aab1c8401e87068a47148c2f685548e83153c4a380148cd700ac37e46318d5a000c3cb46038d3a000c3b24015802a19aa256c25f0c0612b4360825d020a18c239fc539087a20ca395c5b315aa2a84218896a8df308e415746f78dde1bec36dc0030d250d6e1ad87928d0714dc440466b8026002c341866a8a2b14dc5a4435b8a2a1cca1abc58d0db5056e1ab835b0761009e0ad80268c1f183c01340918122) (ReplayFast.packedGroup 6 0x5160148023094601ec05485130956009403a83130702138c060866f09ba131418887490f8e07840f640c1811e01ec03a80290046128c3e940a983721bea012c6fb00f61d9419081b90a8a13e422180750b0a13744ac80250a3227640e5408f8052008c2cb871480f7023c05486a30182051401480230df6052c59d8029004601ec38a414b8b0606c45de814f01e9051637d802900460ebc38a40c181521a8c01480230df6128c0dc8a3115ea01c4022866d0da619ba054c79301521e5c06080290046051404689f3007505162c5814481831e5c38a8173053200a401184f30b16099433889b70182089c10588d50df615a4046886f0a322c941a6866e818300a43ba836080f70f9c0b74029805201ec054c8990f2501ee01480a914ca01ea054c923005101ee3a2802900f616e438a80e304ca1bec060862b06420b442a7874115be02a2060c0e30c9e05cc046829d0e820884054c53b0a8501ee08e80290e8a1c542d0837b0a5a1bec03d829704d217bc36e808c80f700a4295851d0e8a08bc2af85bd111a00aa014c7450e2a00a403d811d0c3a1bec01584b909da0d1203dc02900f6023e0d2879280f7023c37d826500521e5c06082930dbe1c542c885b900f613b42a5829d02ca11ec553407b8b220f042d3862104920efc054845f00f60e62047c7b90053052c04687150f2e03042c88293011e1e4c19582810c7208ec16d802903f1023e0a98745096218740b2829d011e0c9a0a5c7150f2e03041ed814b00b61b5c33a80f5099a1a120a5c7150f2e030414983db06a6164419582b105221d1432482f30a6e052a158c71515c6251a060c7970b721d1414982b109360304172861c856302341b3861d056223521b3c08d0e8a181a0a9c15306a70ac430e87930e8a08bc193ca570be50ac611087970e2a0a4c36f82818b7205e43588691093618e20a9c153050213cc3c942818b721c543cb8591056214cc29c872502a613b437d807b80ea0c841e0855b00f6086414082628563054c27684dc82a716e4149815312c6126c3cb8b090e29054e3cb87150b220a4c2b7856d0a3215142a586ff0f2606940a986390b69052e2c8849f04c209940a585e101ea02343608109023d054e0ec815283530e4c57b4001800222643ba82b1011a0594467829d117626dc10081a90c460f52158ca6500061d1438580b1052202e4158430b8b720d9448d42e1864e22642d0852d0b460fac3ba85e5003a008407680e902be0b8414b82270ac6157c2b285d90b520c2c31483b5035a133c4b742e191320d4c2d0851906ce0b84103830309b90d9e1938a4b11320d4c2d085190eea000c4db83610c5613721acc43f00450d4e071829306b61c6c2d0852d127a02341a7c2910a510d3607a86c086971c0401e871a848b0d941224343928e023219fc43901190c7621b808c860f1ca429c853304ad0b76318873685af119c1c442d18c0e0232146c2730546232439342738e660a8c3c9425786f20f2419e4229880a0e7c1f84205924a1cda0e7c0f503e1070e377828f0df507061a9853c83170b641ca846483030294382416b8db210f421889c1148e16c20b4c18b0119028e1ab80a30a2e16ca0a6c76f15261e82081c537002902260b8808901d902d617f861e809b0b742bf404187b211240b54023804601043db804d11c61e62026c0410f6e008c026864f0119013602680b50d5d03de05a808c809b013439c87690045013602087b700461c1c427864f0e860232020c0410d5e008c383875d0e4200f41728738808301040118707014a126c02687b106fa1e644bc808d0e42286c550877e809b1c1c0528023093622f4026808d12f21e640d28102809b06942d985b10a6e1dfa020c70701ee01043d88771009a23243cc404d80821ec43b880230e72126c27a8102808315543b88041009a008c24d814c809b1e642aa87070e72000c357802b05d6008c3ae84f112f20ed4046818104560ddc5598ac912222534034834b08a5010638380338c420bd41d9802b009900b6310844300ea161c44885fa804700cc357802d00461c1c0b4804101ee1ce2020c2ff00061e64394850b11761c840b2804082d300cc3578023005a201c3ba8169007602320b4c6af00061e6417f84d10f721c8413280d1867e251c51080148077233c3f989b704020d82019c023005a1c1c07180d102d213b4019879906f20df41e480af0ee202dc1758663174a0afc183801d007505a6052835880671c1c06883b300de00b40528739004600cc3b883e1009614040c38aff063615cc16e867f0cc605a40a4c0ad011900ce38380d109da1d741758b0b00660ee2016c7b1005a1abc39081a502921e64011859106f21bac57c85370e9e0e3c383862d079202bc4b34149834a008c2c887070a8200f439c80030d5e03443cd88c90ee2011e1f0804b008d010647a8a1a805b1ec40d380230e0e0104046865d0e72000c016879880831d740f186110046155439c81650eea233c14e80e7136e080427d80cc805b1ec40d2891b100e02e4058874b0059008e3db81c10f6e1d7425880230f3214c41f14023838602340a4870707ba008c31082f5079e073c51287208047070c04684b100821abc0a4877107ba1edc52084f90eba168c39085a1069a14b406480230bca1e8c2ef8a63006e055c24741c380821abc3db81491482)) (q (ReplayFast.packedGroup 6 0x165401141178b26008a081c581004503962c1802281bf165c01140678002019a068c2ff0e55024611c809081970bfc18340c189f22382040c26f0445007e00f860c807710c401d401b8102006a056c2a3003102a600c872c81330de411440978b6612842d885370451018e2b6856906ee14b43b7404f899a0232000c04f0002000c00c8063119e1ee404c808c809f038c001806304ca02a40b2804f012e006417380ad0346057c3ba86ed0e1613f4016820b040e0c0a04bc01905ce0344046404f815a068c00180190152059404680010e3e013c00087590eea018c001801901c617b42f98023012e1c12056c003003202a40b2808d0002018c04cc099015902a6054800100c622ec04c875904ca000c00c871f0182008c303808d01721942060c9b7053a089c3ba85b906c102a645d806301320a7411387750002000c00c85770ee61dbc53180a904d2189401140a98eb213f204cc0030032038c17380648003000417280a90006000417080988153000405440999482168429584290b45021e220802280c7018c0d28063066a1c6c0318087011a000c00c80e307ba026406e83cf01821ebc25e85b5152a192c28c822b0f7215a401182650e02152c4fd886f01be169a060ca6500c50266043808d000600641ee871b00c602641d988bb02ae1ee41328a650f5e12f456d85b503ca1c04437850d0382091204cc063010e02340018019013202ce53287ae81331e741c683dd097a0c5c2da815b03ca182c5cf809880c7021c04680c11132018c0598087011a000c056801880c7021c04680030032032c44c8063015b1c7c148804e80c7032c01180ad0e16018a065c087011a03060018019069e1c6a043c0870ea202a2059c0030032038c2c58064810f0594043829c815b000c00c80e30b220192043c165119e099410080ed136e039c0d380870baa031c1928361056a1bc427785a68153059414e87750c0e233c11387a681331e74380838d0b1215f204ac53b0a6a0052032c065013210d406080a9015a03040328099086a02a404a850b0ea20b9204ac095086a02a428c84f315b20a6414e82270e3204fc0568a1901c902b61b286e0812b05cc0b2830b0119019604c8435018202a428c8023012a13cc56c806394ae17cc03280630e3102560118099086a0304054850b015a025438d40ad8a161d4416840a98fe22be40564099813202a405980150a1e02b4060c11d015702ac01140ad811a02b408b80c1004502ce0548099011a02cc011811d01831c2c30340b38a6e02a408b80ab015b1c2c17240ab82ea1a4a054c099013a005429b85c1011a05b40ec8537053a08840f9409d888e1baa04cc7f10d36040a04ac291016202e419b408f8032000c006805080f70d94011404f817202c4343403b86aa163c2d9400d801a00a401d807b0de200640d281a30f1a25e404688fb0e021bb42ff8a2113561ee4115894d009e09944a381e912f610140fa407b807600644bc8293012900ee014800d00f60064001803b0b0600fc01583b7018e006401d8979011a000c2c1803f0f76052c04e407b8032000c01d8583007e01ec0b182990276023a03dc0030076160c01f807b056a0ed4015407b8346000c01d8583007e078c308809880530064014800d134201ec01140998196023e1db802a80f7000c35687050e3e2d84015400d803225e4046802900060a4c228800d0d5a1c7c4d084990046214c03d87b904ca17342c1870480f70a44507400d803200ec04785b9001a1ee445d822b129a099409f83610416120417e856c801b00644bc808d0076023c2c1878d05260264006807b089a02a414882850a9e0fea054c71b03ea291204ec0b3015a1c32006c08f0132006401d89a50f1a0034240839d059617b4090829c801b0b144d2858308a2122c0b1809d001a151457185d2813b089c59e836a813300644bc808d0076000c2c1803f134a1e34149840508fe11f403d84f30056116404c8227045e175204cc29b04ca218a047c019007616e44bc8293011e025203dc61f0e360a4403d4095811a1bdc34487c2811f06943dc88bb034608ac4a6813f090211fc4e883610bea082c320856d0ad60e7427c852f059d01ee30f856106b5015e03880f500a607ea01dc28f004500a647180198df6006438a40258166023200cc0290046160c012807b050a006435183af0d5622fc015806f02de19640d5866f10b602743b2401980321d1417240198052008c38a86fb050a160c04787970b2e009403d8a65012a0064198853b013206d417c8a8f04221a7c235844508d212b403e808d00fe015c2e8803a81331c5437d802902de008a04ac1d70cad00660478797004a29043a28a6509da00a401186fb0e2a02540468b05127a179c1e183ff0c52026400c866f09a60ebc35185a1099e1f742ed855f053902663a285ec812b00a401187150df60a1459d8740811f00a4011871500f61bec14285830b2e0d9439f81470d42173405586a6807700ec351402580f600941c080750052008c2518313012a0264392808f0c860304337409980f600a401184ab0dfd025603d802504a613fc29d86e50d46012c2fb86fa811f00a401184a300f602a428984ab004a01d4189838109c6023c149832f028a15f411a839707e619bc26e84c50aa20c3c188830d0a7e1d2412080950132232c24b88db0119) (ReplayFast.packedGroup 6 0x7b408b84cb0c7507ae03880b28307046c0f2815f0551028e0f580a3030601c43d780010d521d44380802b13ce15242d18a4b124610644a685dc83071c6c0f580a3001a037c142818284c7052c2a7425984ca18d20f5c1eb04b2028c038822883d707ac399412383aa048c12d42598e36096439980df02be19c40c1425980e21ebc05188e30f2507ae153870081471c6c05180010d5203dc05180010d520a4c139826305c9028e399811b014618d20c1c0b101721992051c1830f260644399811b0e3617ac05182590589060e399811b0305041608281ea85cb037c3388b93004a1992131c71b052609cc0a58700830701c41a887ae81470b14085810901720d04332407181460d2c3998071001a0e6c00084270d51028e051834b0e66236c038c71b0b3a0d2c399811d00f622f400086a903061c04072814b02ea1aac31d81f9041e01c43348087019e098a0c1c34b0e66167408e824900f62e6a051c71b06961ccc051859d023a22f400086a90e020394015814b0766097c31d83bd0501028e2ce834b0e66047445e807b0145044e249818302250b8607b800c82730e3409c80b90b1e180419b42d782ae06340be80e7018e29ca0f7c50f040d023608582c5011a17ac0f7825a85a310c40cb82d6859f13b42a58494859b1fd4082807c854f19540be818d0c5e0a9a165c18d00f906660cc8a0a858f08fc0b9420f81ca052c127416f82de09320e0c0df03820b020ecc0df03b2083a160c10504bd0ac60a980e503e903561eb81e901a90abe0f4868c84ff0b3425b426780021cba128c15303ca0ab2026c04d0e09083e0ea825c809b01340a68737000200a40b686ad016e02bc45d871f0c5a1a1a0a6c0a50d5a2714199871e809b03942c4814c8013002451c820f178101060268040837b06d40de8a9a81031ebc08e8737034a08e438f8705014a0204537826f036a0a9411486be8437015402c85eb0ce21a1c08487f4823b02b408e87af0002047e356871f0e0a0e6c0d280af0c5a1eb208ec11d023d07361e7827e825b0274128411f815a0a4c096811f0e3612f411a828711b609f208fc12d015a0a4c0d28235050e020c12286d10b66191c2db89e10b1a047c2878012825b0a4c0008129015a0de41e4812d034a073407b80830b22086a0e6c0ad0526000409480af039904b654a80ad0526000409480af07920de4380871b097a04b410d81cd816e047a096c75104cd04760568293023a03741bc80fb025a000409480af016e047c10d81a50ea2073438082678f7209941498001025200ac1a2863a839b02b406e837901f60a4c0008129016e02bc08f821b039a0694149800102520b1c380421b95f218143388519071e0b0413282bf05621c044978600825b04b40d2871a825b02b438d80fb055e019208ec12d0002047210bc235050d04b605682cb042e0a4c10d812d04ce00ac3784267852616ec10d412d82da0ecc14e8b6b14021f5409682670ba9085e14980ad0596086c16782170f39086e2c882450435085e500870108ae1d440b687d511aa0994133812d0b7a085c31d42cf876600ac38042cb8e3602b4157c08301ed0a1e2c8809d16122784128c53705e5086e11a85b2842b047400cc0030031077e1ac810309c105d6072828682e705d40b9807c802b00544b541d781ca054c0fc4151867601e40ef8552827304e40a88490837716445aa41a18676042c0038261132a077a078c189055d004606981b10012004405d870903ae085414240d3891224c40d880f10496034c393825103761fac07240f181e20b2c39340f1926206c405b8489076602bc17d82f5059e03c41e0863b09520bdc0d0821b0a22082a167c93103620394126814b0e110b2e49884bb034a1cca078c7eb0911034e06980f10da5092e0d883df00961a2c0e380d307da1b9c125406f87b201ba162c05501190ac627984b683d702340f5825a854702e415d429b8a32130a148c08703350a2e05880b90cf50a2655a872e84c704541314287829607d2140c14b050219a412e404986360c54024838a850b075c1a0810b04c10a0e1de825e8503037c0a5802284ff0e340ad860a84fb09142d942118db21a0c2d8415182a208420bfc24102fd09ee0c7827580920e1402a809e84d30414084810b01ea0d0433d804300b219d403e818f070a027a10ac5770341081e02d81fa8337081c10a81f882ff0cfc4b54155804a052433d4131850604140aa409b8926026c0bf807c823304640cd40bd823202f2061c1190185018608c806080bb046402e411582320452089c11902250236098808c82ff05fc046418f831e0232124c3db011905f60be808c80ab0154046405980b2023205cc0b90119048e091808c825704ac046418d831a02320c4c18901190916225808c816302c4046405b80b60232120c44d0119042e085808c824f049c0464107820e0232082c10501190496092808c8213042404642358b72126a114c5b9109d088e2dc85de842316e423a420b8b72156a011c5d30045081e2e4802283f3173401141f58b96008a0f6c5cf004507a6222802283cb0d8c01141e38956008a0f0c47100450766143802283830a24011417584fe008a0b9c27d004505be145802282cb11bc0114163895e008a0afc2750045054e13d8022829f171c011414b850a008a0a3c5d70045051625180228243)))) (q (q (ReplayFast.packedGroup 6 0x149403840118022043c02380a902360c340388053164d049e02d819e821f0bdc0878003002202b4377830d008e1cdc124815b0e121644093828d04d20b1423c825e835301c425a83a082b7000c00880ad021e1bbc18680470e6e013c38481278b221502087c2f7061a043c32e81eb0e3d043e023830d0dda1c14124811b0e0a09ac0468346808f043c008804705ee1e5a023c127008d043e087804702b6049e32e830d008e049c218843d16aa08e4348897a82b7011c1868b55025b07ac3824127861a011c1aa80c481f708e4093404781f6000c0388011015a02a418686ef1192011c393410f91d201c207dc003002202b439180a900e204a407d83a1034e0b241cf840f010201c400880a90592000c27980ad0e460c342f685e30ca61524326830101ad03ee293851b073e0e84207821e810326dc32685e2802301c444c80110102000c08e873701f60de403884f301ba0c342da85190bfa291a040c07111320202029c3550df1004600180710022226408e401185ee020439b805316aa1bbc18680110515014e1bc8727000601c418682870b222be409681cd071e1cbc0ad8a2708da12341e585510ebe1c7408780f50dde150403e80530e8d067e4b0821a832702c405c86868103000c186808106aa19741bc89e1068e16da0b2c0b101721a020abc3c10c6a06e4400827704f202c459a4109848204220a7c18d0542050e03e81d504b5050610c820a82730f44281813882471d6403386ac823f1c8c0338128822b06f408340a7820604840b281f8804f054c072823901be211417688a1054a050c14083fd014e0452009c16102e2120c1064003804e000c327811f061a004c0a786ed0472048a08fc027000601c420e830d0026047c0a082390d2a048e0af8123054905060c480f70e2a057c31a412382be05f40c68122823f01c40138a830005009e0a0802702ae047a093c42114b1009e18680130006051c45e83570b66076c2028127004e2bf422881d715a5050608f814102af000c0098705029b03940a64141823e004c0ab81410df5055e4bc8002824f0c3400981470df2197c0c98172823f0c34009811f024e1ab4382814f82a60b5c31a41278026047c0c040f1847203c208fc013061a05040a388bd0b6216cc19f834682130cfc392410782fa0b2a05fc0a50df5020e0af80df01ca0b9a037c189028e0aa416380f080d70c7c037831880af00043494013861a015c035800300e2004c05f401f803e12da009c013117a0194006401382da0a741178227053200344bc8107117a027413284f3010619c400985b507a6146433581a70f8a2b642fa89f70c82286413f4013917a10d456980130016039439a410782da0a741108691010502fe02b806b017e22f4032808e817f0b84001405780d622f40018057015204240718157020e1bbc0728b5504e6098c08f809d002a02fc0d441078212055c071806b00ae02a445e8245042216d4523838f016202e433d86ef01ca06c42be819f020e100c0a781e102ca0ea2083c107024e073a0abc0030212055c0358057015222f412285b5148e0e3c37786010515055e0b386ef01ce031c5aa814b0b4d042602b8108823f039445e814b05060a02084c69701a602a202bc00300d604244bc86ef01c61c2445e80a30296083c13181d904be291c02b80148213000c34b897904661c22035c06b000201c417b811f000600a403540578212015c196406b8006126403884f30e6e193c38480df04a21c9c377826302ae15042a281d905f201ac11d835c841b08342b74251800601c429284f304a1095e541807084a30ddc2b3854502ae1bba127c0e5007d083e0a5820e8467028c0aa420f8216097a0fac1e503ae0abc128419989e601c20c2cad51025000e00181e5033206120d2c2390349056e0ad89f48333000c0b981e50331069608d82aa819f051408b81e303e9000e001824f019d044e45e807b0e52143c29b82850225033e185800100e2033c44c86ac819f0c2c001807107360bdc38280f701ca1d642f082650cb21c7c10780cf0f59044e12b808702261cf2001c071034a000c04bc07b012d000e1868071061602a4001823300a2232430186950db6052c47480df0582076407a827a84670c3c44c88c90ede011e0258233008d0c3e44c8704808f1e6c023802a83b307040ec807c82df03940b740d381a61bba185c30b061b0694038411386f20f240578112812f22f404b430b85ee05ae39b807b02d50bde44c807082df06d40b7428581be1282139c14b0ce1093e45e824a80a301443564123824601f2125c07b094105d612485b282af037c0ba40a381be0a12038c0710f5e028c32780710f5e1c040ab871b14ca07ae052826f0c6a06f435f415783d6055c380873300021aa417b824b04e5055e38080710f5e028c3a8876b049e1ccc05286a90b461094208871b0f3e09bc2f2863502ae298a127c70105ee1dac00086a9005619f412742f78e020bdc399830783ca0bf600282fb82a6039449086be85ef07ac17b870100021aa403887af01461fa43c9824b815e092c05b866485ef07ac17b87330146079411c867916a90bde38080e5049f01c43d7876b00021aa401580a30ea22c142f382650c762e8412742e795360b340c6823f054902ce5d0820e814701c405980a285cb03940f2811b02a60ab434681e903f2) (q (ReplayFast.packedGroup 6 0x29e0a28163032901f63f4810706a10106020805f8036070a02bc00d0ddd010603e8293011a081c28c80ad01b209b402f80e30de225ec4bc83e900ae010437e405788ae2d0c58089ab00ae13e41bb8a190746080c09a817680af279c17785490c790106224804100ad017e03e820704da0364056801b011a09444bd897900be1bb2046c01b0df501f600d80f880eb042c0468061831a05f42f5814280bf06840858270805b0444382401b805a006a01bc2510b6a048c05688128037006c01b81cf02420bd40a28075042203ec0ea81b30576017a00dc061006e01f4060812105ea006c05b80af0282029c103414184220cec19b8233036606da090c20b006d029e05680d905e501f601b806104a2084411a81db13c2094c1794061806e006c0a0814700c20f240cb8121019501860a080a7006e051c0a2821704a2006c03a821b042203ec03782f503b607dc03081d3070e087424e81e302e601f440981e103f1029e0a0801b016e00dc0a38145042e094410d821100de076c1c38061093a05cc05380cf102505060a086ec8417094403a87bc836f082c10981c8828300dc128842b036e085c00d80750436084407d80e105ea081c05680d90b5a0e1c07b8061093a17ac0ad8217006e09440038233028209720dbc38d036d085e1358036841b091405a41b780ea11243fb4195836e0832090c087085e124a016c02d003500de00d8279005b073c13b401b8242006c01b802d01be1a52090c01b006e000410b802d01be1c22042c1210329006e01b80850035092e12882450b690216128802c803700dc04280370002006c00f8736842f007c01b4085803e04a201bc6f1006e09e4128827b0495015e04286f4806f09e401b805681830de412b824d01ba085c06c833c80af094402b842b0ddd00de34981cd042201d403b8519057e073c37a84f906ee03044e58203006e279427e427b839e1bd40a2808589f20ddc1038085039909e600d8704832b065400a80c500e1000e169800280830104001412f825e000a065c0cb0005025604a800284ef15640014085810a000a016c02d000503460688002830f061c001418b8316000a07ec0fd000509ce1c1800284db142c001426b8c32000a134c4f7000505e60bc800284c71ac400141018202000a05ac0b5000503ce07980028123024400141dd83ba000a12fc4bb0005096e379800280bf017c001425789ce000a129caa10005094617f8002849b0e54001423385c6000a008c0110bc9089e3638002843f0c4c001421b8ef2000a10cc3230005085e12980028423110c001420d8b56000a03ac0750005081e26e800283df0d2400141db84da000a0eac5130005073e26c8002839b161400141bb8daa000a0dcc3bb000506c6512800283530b6c00141998cfe000a0cac2df000506161b4800282b72b3c0014157954a000a09cc8170005048e4c58002823f17a4001411d8eb6000a07dc891000503c629a800281b314cc00140c58a76000a056c539000501de261800280e3131c001406d8992000a023c4a7000500e62528002806b0b54001403385b2000a018c5010005007e00181950065006e001807508860a6c2d040118962000e001801b0e46007c01a80110c9e1d6401e870a803f000c378801a8007000c17b811c803701b400d801f017e02a200fc01f007200c43844039802200d432780ac803f007c052801a803f007c377403180220c3410b8002803f006c0018071061a056c11c801f145206ac018401f8022000c186803501f61bd420d86fd0dda0c342a8838d08920f4c03b8ad2803700d400880030036047c00f8035007a2d5200fc03500060044327812280371a4c0ad8035037600d40088b550332059c07680e700e201b43e280390036022400f4039802200d40b380030f8a14841bb8a1911a200e422d840512d22a7c57c401b8022000c01a87c50a4201c418685190a3616d420084c1080a186c2ff848b13be006c529403580da00d40548011061a000c023859d048a047411a86d8808f011c01a85a10159011e01a8047015b000c08e8736806b01b401a8745056601c40788245033212dc28c8af90e1500d60368035015a03c4040c03d0e2900d600180ad002203c401a854b13ce067c2c4807100062e241bf403581e20c3412280c5015a036407183c1006a0ecc01e81b902ae0a84126403581e20c3405681850a6e143c28c8003002206640cf8139034e0ddc2b3856f0a92088401e895f03720fa40e380350101069e01e870e833f00f438b4185848a2be42da858d0b1e08e4103895e815b03c41868239015903c6078815a822b09bc08a863482b70bdc382414f8a3207ea06cc30d00da03640528105852a1a8a078c30d01e1036606c80f70d25036603686fa810300441bb80710612030417882c30c7901b60388003002213cc036839b01b212cc20381a90112069c0408969178a2eba040c071000600442598407010201b2078c011000608a415340ad8dda07bc2c8869112f60cfc08585b315f202340be814e80db00444bc80f100060e6c056830d00da04a4384862d02a901b6078810502b601b4356415b814a03c6001839b03860c3407886ed04721a440f7897b067e042c34981890c6a0b142f540f1820a000c1cd80ad00220c3439b822901e21ab2087c5b3067e0612082c2570021014e082862e808f) (ReplayFast.packedGroup 6 0x93c0b380e502a6230c07340058036001c00780070006029400580050012006c31981110e3d00260a98239054a05bc08340038016000c004814701c21bb2004c00b0006051c003801f0dea1a4c0b386ed145e2342001c00b0006001c024807d0075000e00580070092000c00d80070c6600b2001c239007a0024356804303f6000c02a81728087146442b810480071a5406f80028013006c1bb823909da001c149800902e601fc0c6805503f61464062856f0406004c1c38231013e058409e87e680131c14376829301be002402980030df60314078804312f5004e00d837709da28640098484800719c411c81fb021a016400182b700e1010e18e80748077006c11c81890c6a05cc0228055038e0d7c0f8400b8036002c2a584ed157600ec02180470036152c22a83770b8a15b4034852f0a3e08b449784d712da04dc50c4043852602d42028043008f029401e4043803613b42a5837707de15b4245845b011600fe118801b040224ba01dc01b0016152c27680070076010c01f80608087006c2a584ed0dea00fe1bb85c503ce15b201dc01b0076002c1cd803f00c22a4c1bb804711ba141c5af403f801602d4202803b007a23443498167008d002e00d80070a9613b4005804300c6079c2e2400b801608a40038049054d00f600386f4807700f402e8081007500f601d80a500ba00ec00d803d0a9613b455d806116de171428c824b0e2e1624033803e80c3001c0d3405d8036001c01d854b09da08a455d845500920a9c02180630b8a0894116852d0a5e147c4b6842d07dd0126007801a80871dbc39d81108077002c01d86fb0036001c2a584ed009203dc37a86f106ee1154021404980360944136820d013a08e412d813903e601741af8090808717142b680690a5e147c116896d09ae057450c403b8076006c0038633009100ee00586fb0036001c12585190b8a1bd2005c00b0036001c007c64f0099002e114807d003608e42a584ed052624bc2de826508b6003c08381fd01ae146409581fa8013041c03081250ce9001e00380a50036001c005819707c201cc021800901f1002e00380a5000e002c021803b00ee01ba01dc0770036012c0188189008621b40e8823f0442152c27682510ad215b428c83710b6a16c40dc806b080a0a7c15f83a504a21c540848473048e0ce2005c21b000f010c128800701f20d540878073007616c412980f3001602f2039c3a70085001e0218007015601cc0218007003e051c128816700f2075c2288147090e101420b8a1b0e2901e60218007003e01cc03bc9790df501ce00d8043000e007c0a3825100ee054c15880fd09960be4156807300f2046203bc043000e051c3768a1b01fa2b4a00fc14704a209f42d98253080a0e7c0844007803e001c00d854b13ce067c021401f800e010c2c4803f003e006c2a584ed08aa2aec021825101020e7c20284130b6a14644348089090611f407385c302762eba003c01f0036152c2768abb000e01260338692808f09b405a8405067e09041d282bf00e2047c0434007808e010c37d86ed000e24140ad40478062010c0cc80b5006a15cc19f8086803f010c0238049007a007c5b580670d29007e12f801e80931a4c5b5806704be0592023c0fd006200cc0c283d1086a111c15c80488087010c02380770e3e037c38282fb03e901de00d804309da152c3ac80770e3e011c0964077834612fa021c0770086086c03b4043814a006c023819707c2010c004c0310096002406140278df6168438a852d004d01de2d18077008e010c21185a10a5a020e37d81eb0e2901de0238043124a017e080857b0722087c05d404780be011c0c0405f808e1ab43ac80430e0a019c0a640478c9e010e02381810086011c00d811b09da1c14172854b0b7e1c7c13281bd054a088411f8569059a14642bb821912c1011e0218a650106299408d8351008d015e01980dd0322062c15183b0808f006c08d84ed0526015c2a5892f0b7a04fc023851907e9011e018806d00661bea021c047014a011c02f804304e6011a02fc0f7017d011e023871f00be2de403b8083806208e40e48a69036a1c0c083863480ef1bb4023c047000b09bc04181bd020e08a4002404780ee017c021cb790e09001e00d810b000e0cec018804702a20cdc3468043039606fc0ce8acc808f042c2cd833b0062011c0d782cd047e23f40ce826080ef045403b8127003600c411c80350ae219d44b081bf039623f402182470d0d01de02f8239006a006c01880770ae615dc043810b0119017e02f871500be1bec3cb874502220452046c2610fea0d7c47e40358062031401a40878aee00e4409405f84be064c12f80330b4214640dc815701620af200fc0b901621c3200dc01b003e02a41d082bf039901064ff85e2803f007c020827900be023403d826b021e051412886ef04560a5c13281f9019e021c40941218492286a087c251015a1b2a02fc08d00bd03fe1aa8905143503ee1aa80999436094c04c40c381fe030a046c04104f20d54046839f145e1bb207cc35504a205d2060c35504d1014e4928093047a17ac02940a7838207642d080f500aa053a03eca650e09015e0f28239034a09d40b940418082006c02b407780ee146442b4041808201f400d86fb12f2051c128814504a6043a01ac03500d901f600d8041014e1bec3828b7900f9))) (q (q (ReplayFast.packedGroup 6 0x2ad4564845900d2071200ec003000200c40258aff02a9006600080030911002e004800b002e09b4128801900f624142d7401980061c8c00ac01713fe007a005c01712f2005c001800b0013000c3918737001214c400b400980061cdc00a80190036005c001800f00021c8c27687e91482275c206816900120f0c1ff809305d2184c32d80f5026603542318b830e5d006600180150e6e08141118001002e006c2a584ed0fd205a4049822113260eac2b64015802a005e00980030151004e000801b002e03dc4f984ed0436004c00c822b0f72068c14e87dd026e155c1b085ed056a13ba00cc0010036086c00c801d00260de407b826302261bb42a5871100550076000801b00461c7c382821b003a004a011c001003613b405b8019079229942d185a103de101411383b1057e004c011802b05d627e438840238002006c00b80f70b46101405b8a6503de089c27680af002600641e483b1056e24f45828a4113e61bc437683c30bce06c40ee86290fba177408181ad10b619aa00cc023002e05b445d80170046006400080030036086c0b6829d045e0a64100826d04a218cc3e2801306ee234450c84db080a04fc26b85af07f2151c11a86610e220f1a00cc0010036008c00c821b0099008e07b8000803b00ac3f580b28033000432780f6802f000400180d28027000400d82430de9003e0718000800f006c276822b0a5a22ec14b8137165d0006001800f0002023c0148019000e02a2004c01b081a03bc1e1400780a2275c206869914820102000c017000e003c0008050800f005c004800f0026001c19a80aa802f2994009c003000e008c009800900f6043c13684e48027006c0118017000e004c34c84ed127a290458283c30c520074017869d03be1a941758208803b003c12680950039008e007802300120944032401d80660072011c64f002d0076018806c802f0a54009c001001d002600486ac801f000c007801314ca005c39b400581ca001200bc003000e201c06840138006004c0078007002e02a43f4816a802f000c0078007003a005c39b401d84a2201c1368728802f000c00d86970026003c27687230b46290449e8b05080a0044194805f003a008430b872701da03a45c881590199004e001800f0e46001c00980a9002e14c40138736802f000c003800f002602a438481d9000604bc39b818f0476024a009c01b000613b4391839b002e00bc39381df0e5e0bac56483050026008c013c80702421c22011c00312121cda009c003041a168c39b400f8006004c05489790006004c05480070046000c007873704a21c2437780e5041e241401b40238006004c0548003002a002e05a8405001605fa00ac00314c1004e0018697000e004c00a8003003613b4558873704a2059c3e28723138a1c2437780c7034603940a582550356133c2a285470046178c228840b15f9005600181670c9e1cdc3848263080a220446880fd0e4d004e0018697000e004c001800f0012094412286ef0e12039410780368027006c00180170e4e0ddc106873709321a5c2768723000e009c072802d002a114450c8485002605840b884090832147426b854d03fe15b2016c0e5022e03c400d8003007201c408e82bf071a0a2200ac01b0006001c0cd85770109001e001802d000604a40008003002a04a4384800701521fa4004817904c608d4202863900170e9415f81a8800f000c0948709000e0024128826d02f208d42e040078006006c09480150a961c8c32785a3080a002c02f8711000d00560018015005b04a400080030e46068c00fc01b09da152c25f40158006007c016801505b900b6001812f046a09a200ac01b0006007c054854b042a16742df8925044616f4132870908a2238c37b854f068606ec00a803500b619d40fd804f013603d41f280db0261007e00d80030252007c02b802f000e0004001801b0a9616f422880270c2a1c44133402780061bba00fc00302520004001801b0a96279c133838d09da16f422d84510dde162400b802f000e0f341bb80c70ada03ac01f40178006097c145400f80061c8c08840098006000439b400780060004393400580360cec14840038012029400180050012001c0af86ec800f006c0cb81e5000e2274156868d046e07a40f68017099619141e48331022e07e4548811e8013001400183070006002400281e50dda02643824009800600140f282fd0036001c0018005005e00243f48b051482009c0ef86f50d26006c37886fd0192168a004c0050dda000c0c14005800a000c007801b000e152c00f80fb0e1e1fac004401f8036001c3b787eb0e09003e532801b000a001c001854b0012006c00381eb0fd61c3a004c01b0e221bd2002c003001219ac00280a5001e299405f870501fe1bb2007c01b14ca001c01787fb0e0a0d5416880ca8017006c2a585bf132624f45208b05001d00160cb80048013000c004801f00161e8407d8716803f1c5c0f586fc8013006c276854b001224bc18187dd1576068c4a240098012000c060801f005a168c2118082803f002400180c1003e00b6096871e803f006c0018007005e006c1c683cf0a9616f42d18451080a0f141b680a1017500260018008801f04fc219400b803614b4167892f13261694112822d027e0fac1fc84608013046c002c01b04b224ba001c003014a000c0058005003e) (ReplayFast.packedGroup 3 0x1c7a004c137045600a4011852d0e09001600280170eb200440108018800b00140044007801e001a00bc7e9002d004e059801a801b004c0064001830e0002014c02b0001009e3ee801a804b006c12180008047003c597801a803f003c0bd401d851e005a00cc3a1002d00562a6801a801713b400d40098e3e005c4ff870b13ae29042f84005802e0004001828f0146009400281490d0d001600b8003051e029a001c0170006002c00482510e460e7c00a840500f616bc08780d912d60014377400b8016002400b89050006006c00b801912f2094439184ed0b6a048c28c80ad12d60e8c1f486ef003a1c9c1758b0b06ee)) (q (ReplayFast.packedGroup 2 0x14115800113e60a5c14e8137000d000600180050456003400e800100f6094400582490b5e146414b829d0ad215bc09b8015003d00160008003001a007404b40018006002c00e800504561ee414e8137000227cc003c02706c10006001800b000a1ee4115829d003a003400480070e0a039400080250026) (ReplayFast.packedGroup 0 0x58003003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479495 : (runProg 6 (evenMask 217) (s2479495,get4 s2479495 0) p2479495).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h3 h26 h27 h28 h30 h44 h56 h58 h59 h60 h64 h74 h84 h92 h94 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u25 := (R (R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58) u154 154)
  have u18 := (R (R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58) u154 154)
  have u61 := (R u57 (R u25 Z2925 25) 57)
  have u49 := (R u57 (R u25 Z2927 25) 57)
  have u41 := (R u57 (R u25 Z2928 25) 57)
  have u17 := (R u25 (R u18 (R u1 Z819 1) 18) 25)
  have u82 := (R u18 Z864 18)
  have u89 := (R u25 Z1235 25)
  have u29 := (R u57 (R u26 (R u25 Z1242 25) 26) 57)
  have u9 := (R u57 (R u26 (R u25 Z1245 25) 26) 57)
  have good : Claims4 f s2479495 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R u7 Z1137 7),(R u101 Z2322 101),Z3375⟩,⟨(R u7 Z335 7),Z1590,Z2444,Z3922⟩,⟨Z599,Z1830,(R u84 Z2689 84),(R Z4044 u27 27)⟩,⟨Z790,Z2048,(R u121 Z3037 121),Z4121⟩⟩,⟨⟨(R u18 (R u1 Z45 1) 18),Z1182,Z2347,Z3488⟩,⟨(R u74 (R u65 Z415 65) 74),Z1642,Z2487,Z3950⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),(R u37 Z1873 37),Z2758,(R Z4064 u29 29)⟩,⟨(R (R Z859 u82 82) u89 89),(R (R (R (R (R Z2141 u10 10) u41 41) u44 44) u58 58) u170 170),(R (R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64) u190 190),Z4145⟩⟩,⟨⟨(R u84 Z181 84),(R Z1232 u120 120),Z2369,Z3641⟩,⟨(R (R u74 Z490 74) u90 90),Z1723,(R Z2588 u122 122),Z3970⟩,⟨(R u71 Z733 71),(R u37 Z1906 37),(R Z2802 u120 120),Z4083⟩,⟨(R u84 Z1002 84),Z2214,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u84 Z1002 84)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1498 u89 89) u94 94),Z2404,Z3757⟩,⟨Z545,Z1758,Z2645,Z4009⟩,⟨Z765,(R u37 (R u7 Z1962 7) 37),(R u56 Z2869 56),Z4103⟩,⟨(R Z1073 u69 69),Z2267,(R (R Z3315 u120 120) u124 124),(R Z1073 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u7 Z1148 7),Z2332,Z3385⟩,⟨(R u7 Z341 7),Z1595,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3930⟩,⟨Z631,(R (R Z1843 u44 44) u164 164),(R (R (R Z2722 u49 49) u61 61) u181 181),(R Z4050 u29 29)⟩,⟨Z796,(R Z2060 u120 120),(R u121 Z3041 121),Z4129⟩⟩,⟨⟨(R u65 Z68 65),Z1196,Z2351,Z3501⟩,⟨(R u65 Z428 65),(R (R Z1655 u92 92) u94 94),(R u121 Z2525 121),Z3954⟩,⟨(R u74 Z685 74),(R u37 (R Z1888 u5 5) 37),(R u56 Z2766 56),Z4068⟩,⟨(R (R u18 (R Z887 u17 17) 18) u20 20),(R u74 Z2150 74),Z3186,Z4151⟩⟩,⟨⟨(R u84 Z186 84),Z1387,Z2373,Z3663⟩,⟨Z500,Z1729,(R (R Z2593 u82 82) u122 122),Z3974⟩,⟨(R u71 Z742 71),(R u37 Z1910 37),(R u56 Z2808 56),Z4087⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u92 92),Z2220,Z3258,(R (R u84 (R Z1018 u82 82) 84) u92 92)⟩⟩,⟨⟨(R u7 Z315 7),Z1563,Z2411,Z3868⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z1765,(R u60 Z2649 60),Z4015⟩,⟨Z772,(R u101 (R u71 Z1988 71) 101),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4107⟩,⟨(R (R Z1100 u30 30) u150 150),Z2276,Z3319,(R (R Z1100 u30 30) u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1163 71),Z2339,Z3424⟩,⟨(R u71 Z361 71),Z1604,Z2471,Z3941⟩,⟨Z644,Z1848,(R u101 Z2742 101),(R Z4054 u29 29)⟩,⟨Z800,(R u121 Z2100 121),(R u121 Z3138 121),Z4133⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1203 u20 20),Z2358,Z3608⟩,⟨(R u74 Z473 74),Z1659,Z2541,Z3961⟩,⟨(R Z702 u94 94),(R u101 Z1892 101),Z2773,Z4072⟩,⟨(R u84 Z945 84),(R Z2164 u122 122),(R (R Z3206 u94 94) u122 122),Z4157⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1391 u89 89) u92 92),Z2382,Z3690⟩,⟨Z523,Z1737,(R (R (R Z2618 u49 49) u59 59) u179 179),(R Z4000 u27 27)⟩,⟨(R u71 Z749 71),(R u101 Z1933 101),Z2817,Z4091⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u92 92),Z2251,Z3262,(R (R u84 (R Z1022 u82 82) 84) u92 92)⟩⟩,⟨⟨(R u71 Z320 71),Z1581,Z2424,(R Z3906 u27 27)⟩,⟨(R u74 Z574 74),(R Z1791 u3 3),(R u60 Z2655 60),(R Z4036 u27 27)⟩,⟨Z776,Z2011,(R u121 Z2935 121),Z4113⟩,⟨(R (R Z1123 u82 82) u94 94),(R u101 Z2304 101),Z3324,(R (R Z1123 u82 82) u94 94)⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1171 71),Z2343,Z3445⟩,⟨(R u71 Z368 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2483,Z3946⟩,⟨Z652,Z1867,Z2753,(R Z4058 u29 29)⟩,⟨Z804,Z2112,(R u121 Z3149 121),Z4139⟩⟩,⟨⟨Z159,(R u84 Z1219 84),Z2365,Z3613⟩,⟨(R u74 Z484 74),(R u101 (R u65 Z1698 65) 101),Z2568,Z3966⟩,⟨(R u7 Z714 7),(R u101 Z1899 101),Z2796,Z4078⟩,⟨(R u84 Z952 84),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3211,(R u84 Z952 84)⟩⟩,⟨⟨Z290,Z1489,Z2389,Z3746⟩,⟨Z535,Z1752,Z2641,Z4004⟩,⟨Z759,(R u101 Z1938 101),(R Z2855 u120 120),Z4099⟩,⟨Z1058,Z2258,Z3300,Z1058⟩⟩,⟨⟨(R u71 Z330 71),Z1585,Z2434,Z3914⟩,⟨Z581,Z1817,(R u60 (R u56 Z2664 56) 60),(R Z4040 u27 27)⟩,⟨Z780,Z2029,(R u121 Z2940 121),Z4117⟩,⟨(R (R Z1127 u82 82) u94 94),(R u101 Z2313 101),Z3351,(R (R Z1127 u82 82) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17),(R u7 Z1139 7),Z2325,Z3380⟩,⟨(R u7 Z337 7),Z1591,Z2450,Z3924⟩,⟨(R (R (R Z625 u5 5) u9 9) u29 29),Z1831,(R (R Z2694 u120 120) u124 124),(R Z4045 u27 27)⟩,⟨Z791,Z2052,(R u121 Z3038 121),Z4122⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),Z1184,Z2348,Z3489⟩,⟨(R u74 (R u65 Z418 65) 74),Z1652,(R u121 Z2516 121),Z3951⟩,⟨(R u74 Z679 74),(R u37 Z1879 37),Z2762,Z4065⟩,⟨(R u26 (R u18 Z881 18) 26),(R (R (R (R Z2142 u10 10) u41 41) u58 58) u170 170),(R (R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64) u190 190),Z4146⟩⟩,⟨⟨(R u84 Z183 84),Z1384,Z2370,Z3644⟩,⟨(R (R u74 Z491 74) u90 90),Z1724,(R (R Z2589 u82 82) u122 122),Z3971⟩,⟨(R u71 Z736 71),(R u37 Z1907 37),(R Z2803 u120 120),Z4084⟩,⟨(R u84 Z1003 84),Z2217,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u84 Z1003 84)⟩⟩,⟨⟨(R u7 Z304 7),(R Z1499 u89 89),Z2406,Z3823⟩,⟨Z546,Z1760,Z2646,Z4010⟩,⟨Z768,(R u37 (R u7 Z1971 7) 37),(R u56 Z2872 56),Z4104⟩,⟨(R Z1075 u69 69),(R Z2270 u124 124),(R (R Z3316 u120 120) u124 124),(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u7 Z1149 7),Z2333,Z3386⟩,⟨(R u7 Z342 7),Z1597,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3936⟩,⟨Z635,(R (R Z1844 u44 44) u164 164),(R u101 Z2729 101),(R Z4051 u29 29)⟩,⟨Z797,(R Z2061 u120 120),(R u121 Z3132 121),Z4130⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R u56 Z1197 56),Z2353,Z3505⟩,⟨(R u65 Z431 65),(R Z1656 u94 94),(R u121 Z2529 121),Z3955⟩,⟨(R u74 Z689 74),(R u101 Z1889 101),(R u56 Z2767 56),Z4069⟩,⟨Z917,(R u74 Z2152 74),Z3187,Z4152⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z1388 u89 89) u92 92),Z2374,Z3665⟩,⟨(R (R (R Z514 u3 3) u9 9) u27 27),Z1732,Z2594,Z3975⟩,⟨(R u71 Z745 71),(R u37 Z1911 37),(R u56 Z2811 56),Z4088⟩,⟨(R u84 (R Z1019 u82 82) 84),Z2221,Z3259,(R u84 (R Z1019 u82 82) 84)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1574 u27 27) u29 29),Z2414,Z3896⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1773,Z2650,Z4016⟩,⟨Z773,(R u101 (R u71 Z1997 71) 101),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4108⟩,⟨Z1105,(R u37 Z2278 37),Z3321,Z1105⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1165 71),Z2340,Z3425⟩,⟨(R u71 Z362 71),Z1606,Z2478,(R Z3943 u27 27)⟩,⟨(R Z646 u69 69),Z1864,(R u101 Z2745 101),(R Z4055 u29 29)⟩,⟨Z801,(R u121 Z2102 121),(R u121 Z3142 121),Z4134⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u84 Z1209 84),Z2359,Z3609⟩,⟨(R u74 Z477 74),(R u37 (R u1 Z1666 1) 37),(R u18 Z2557 18),(R Z3963 u27 27)⟩,⟨Z705,(R u101 Z1895 101),Z2784,Z4073⟩,⟨(R u84 Z947 84),Z2170,(R (R Z3207 u94 94) u122 122),Z4160⟩⟩,⟨⟨Z285,(R Z1392 u92 92),Z2383,Z3691⟩,⟨Z525,Z1749,(R (R Z2619 u59 59) u179 179),(R Z4001 u29 29)⟩,⟨(R u71 Z751 71),(R u101 Z1934 101),Z2824,Z4092⟩,⟨Z1023,Z2253,Z3263,Z1023⟩⟩,⟨⟨(R u71 Z321 71),Z1582,Z2430,(R Z3908 u29 29)⟩,⟨(R u74 Z576 74),Z1799,(R u60 (R u56 Z2658 56) 60),(R Z4037 u27 27)⟩,⟨Z777,Z2022,(R u121 Z2936 121),Z4114⟩,⟨(R (R Z1124 u82 82) u94 94),(R u101 Z2307 101),Z3325,(R (R Z1124 u82 82) u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u71 Z1172 71),Z2344,Z3446⟩,⟨(R u71 Z369 71),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2484,Z3947⟩,⟨(R (R (R Z673 u10 10) u30 30) u142 142),Z1868,(R u56 Z2754 56),(R Z4059 u29 29)⟩,⟨Z806,Z2117,(R u121 Z3150 121),Z4140⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R u84 Z1220 84),Z2366,Z3632⟩,⟨(R (R u74 Z487 74) u90 90),(R u101 (R u65 Z1703 65) 101),Z2570,Z3967⟩,⟨(R u7 Z722 7),(R u101 Z1901 101),Z2797,Z4079⟩,⟨Z958,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3231,Z958⟩⟩,⟨⟨Z293,(R (R Z1494 u89 89) u94 94),Z2392,Z3752⟩,⟨Z538,Z1753,Z2642,Z4005⟩,⟨Z761,(R u101 Z1939 101),(R Z2856 u120 120),Z4100⟩,⟨Z1060,Z2260,Z3306,Z1060⟩⟩,⟨⟨(R u71 Z331 71),Z1586,Z2435,Z3916⟩,⟨(R u74 Z585 74),Z1818,Z2676,(R Z4041 u27 27)⟩,⟨Z785,(R u56 Z2030 56),(R u121 Z2942 121),Z4118⟩,⟨(R (R Z1128 u82 82) u94 94),(R u101 Z2316 101),Z3352,(R (R Z1128 u82 82) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u7 Z1143 7),Z2329,Z3382⟩,⟨(R u7 Z339 7),Z1592,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3926⟩,⟨Z628,(R (R Z1839 u44 44) u164 164),Z2700,(R Z4048 u27 27)⟩,⟨Z794,Z2055,(R u121 Z3039 121),Z4123⟩⟩,⟨⟨(R u65 Z65 65),(R u56 Z1186 56),Z2349,Z3495⟩,⟨(R u74 (R u65 Z422 65) 74),(R (R Z1653 u92 92) u94 94),(R u121 Z2519 121),Z3952⟩,⟨Z680,(R u37 Z1880 37),(R u56 Z2764 56),Z4066⟩,⟨(R u26 (R u18 Z882 18) 26),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R (R (R (R Z3183 u30 30) u58 58) u61 61) u190 190),Z4147⟩⟩,⟨⟨(R u84 Z184 84),Z1385,Z2371,Z3645⟩,⟨(R (R u74 Z492 74) u90 90),Z1726,(R (R Z2591 u82 82) u122 122),Z3972⟩,⟨(R u71 Z739 71),(R u37 Z1908 37),Z2806,Z4085⟩,⟨(R u84 Z1006 84),Z2218,Z3246,(R u84 Z1006 84)⟩⟩,⟨⟨(R u7 Z305 7),Z1553,Z2408,Z3854⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z1761,Z2647,Z4011⟩,⟨Z770,(R u37 (R u7 Z1973 7) 37),(R u56 Z2875 56),Z4105⟩,⟨Z1076,(R Z2273 u124 124),Z3317,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1158 71),Z2335,Z3388⟩,⟨(R u7 Z343 7),Z1598,Z2467,Z3938⟩,⟨Z637,Z1845,(R u101 Z2736 101),(R Z4052 u29 29)⟩,⟨Z798,(R u121 Z2093 121),(R u121 Z3136 121),Z4131⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u56 Z1198 56),Z2354,Z3506⟩,⟨(R u74 Z467 74),(R Z1657 u92 92),(R u121 Z2532 121),Z3958⟩,⟨(R u74 Z691 74),(R u101 Z1890 101),(R u56 Z2768 56),Z4070⟩,⟨(R (R (R (R Z938 u3 3) u17 17) u20 20) u27 27),(R u74 Z2156 74),Z3198,Z4153⟩⟩,⟨⟨Z189,(R (R Z1389 u89 89) u92 92),Z2375,Z3666⟩,⟨(R (R (R Z519 u3 3) u9 9) u27 27),Z1734,(R (R (R Z2615 u49 49) u59 59) u179 179),Z3978⟩,⟨(R u71 Z746 71),(R u37 Z1913 37),(R u56 Z2813 56),Z4089⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),Z2222,Z3260,(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z1579 u27 27) u29 29),Z2418,Z3898⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R Z1787 u3 3),(R u60 (R u56 Z2652 56) 60),(R (R Z4034 u27 27) u29 29)⟩,⟨Z774,(R u101 (R u71 Z1999 71) 101),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4109⟩,⟨Z1106,(R u37 Z2285 37),Z3322,Z1106⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1167 71),Z2341,Z3427⟩,⟨(R u71 Z363 71),Z1614,Z2480,(R Z3944 u29 29)⟩,⟨(R Z647 u69 69),Z1865,(R u101 Z2746 101),(R Z4056 u29 29)⟩,⟨Z802,(R u121 Z2106 121),(R u121 Z3143 121),Z4135⟩⟩,⟨⟨Z141,Z1210,Z2361,Z3610⟩,⟨(R u74 Z479 74),(R u37 (R u1 Z1672 1) 37),(R u18 Z2560 18),(R Z3964 u29 29)⟩,⟨(R u7 Z710 7),(R u101 Z1896 101),Z2786,Z4074⟩,⟨(R u84 Z948 84),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R (R Z3209 u94 94) u122 122),Z4161⟩⟩,⟨⟨Z287,(R Z1393 u89 89),Z2385,Z3742⟩,⟨Z526,Z1750,Z2621,Z4002⟩,⟨Z754,(R u101 Z1936 101),Z2843,Z4093⟩,⟨Z1051,Z2254,Z3293,Z1051⟩⟩,⟨⟨(R u71 Z327 71),Z1583,Z2432,Z3910⟩,⟨Z577,Z1813,(R u56 Z2659 56),(R Z4038 u27 27)⟩,⟨Z778,(R u56 Z2025 56),(R u121 Z2937 121),Z4115⟩,⟨(R Z1125 u82 82),(R u101 Z2310 101),Z3327,(R Z1125 u82 82)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R u71 Z1174 71),Z2345,Z3469⟩,⟨(R u71 Z370 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2485,Z3948⟩,⟨(R (R Z674 u10 10) u142 142),Z1869,(R u56 Z2755 56),(R Z4060 u29 29)⟩,⟨(R u65 Z849 65),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3158,Z4141⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),Z1222,Z2367,Z3633⟩,⟨(R u74 Z488 74),(R u101 (R u65 Z1704 65) 101),Z2573,Z3968⟩,⟨(R u7 Z723 7),(R u101 (R Z1904 u69 69) 101),Z2798,Z4080⟩,⟨Z961,Z2203,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z961⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z1495 u89 89) u94 94),Z2394,Z3754⟩,⟨Z540,Z1754,Z2643,Z4007⟩,⟨Z762,(R u101 Z1940 101),(R u56 Z2862 56),Z4101⟩,⟨Z1067,Z2262,(R (R Z3311 u120 120) u124 124),Z1067⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1588,Z2437,Z3919⟩,⟨(R u74 Z587 74),Z1819,(R u84 Z2677 84),(R Z4042 u27 27)⟩,⟨Z787,(R u56 Z2031 56),(R (R u121 (R Z2945 u89 89) 121) u122 122),Z4119⟩,⟨Z1129,(R u101 Z2317 101),Z3357,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1146 7),Z2330,Z3384⟩,⟨(R u7 Z340 7),Z1594,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3928⟩,⟨Z629,(R (R Z1842 u44 44) u164 164),(R u37 Z2703 37),(R Z4049 u27 27)⟩,⟨Z795,(R Z2058 u120 120),(R u121 Z3040 121),Z4128⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),(R u56 Z1191 56),Z2350,Z3500⟩,⟨(R u65 Z424 65),(R (R Z1654 u92 92) u94 94),(R u121 Z2523 121),Z3953⟩,⟨(R u74 Z683 74),(R u37 Z1882 37),(R u56 Z2765 56),Z4067⟩,⟨(R u26 (R u18 Z884 18) 26),Z2148,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z4148⟩⟩,⟨⟨Z185,Z1386,Z2372,Z3661⟩,⟨Z493,Z1727,(R (R Z2592 u82 82) u122 122),Z3973⟩,⟨(R u71 Z740 71),(R u37 Z1909 37),(R u56 Z2807 56),Z4086⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u92 92),Z2219,Z3247,(R (R u84 (R Z1017 u82 82) 84) u92 92)⟩⟩,⟨⟨(R u7 Z306 7),Z1562,Z2409,Z3866⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z1763,(R u56 Z2648 56),Z4012⟩,⟨Z771,(R u37 (R u7 Z1974 7) 37),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4106⟩,⟨(R u18 Z1089 18),(R Z2275 u124 124),Z3318,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1161 71),Z2336,Z3390⟩,⟨(R u7 Z344 7),Z1603,Z2469,Z3939⟩,⟨Z641,Z1846,(R u101 Z2738 101),(R Z4053 u29 29)⟩,⟨Z799,(R u121 Z2096 121),(R u121 Z3137 121),Z4132⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u56 Z1202 56),Z2356,Z3545⟩,⟨(R u74 Z470 74),(R (R Z1658 u92 92) u94 94),Z2537,Z3959⟩,⟨(R u74 Z696 74),(R u101 Z1891 101),(R u56 Z2769 56),Z4071⟩,⟨(R u84 Z944 84),(R u74 Z2161 74),(R Z3205 u122 122),Z4156⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1390 u89 89) u92 92),Z2377,Z3670⟩,⟨Z522,Z1735,(R (R (R Z2616 u49 49) u59 59) u179 179),Z3979⟩,⟨(R u71 Z748 71),(R u101 Z1932 101),(R u56 Z2815 56),Z4090⟩,⟨(R (R u84 Z1021 84) u92 92),Z2250,Z3261,(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨(R u71 Z319 71),Z1580,Z2420,Z3902⟩,⟨(R u74 Z573 74),(R Z1788 u3 3),(R u56 Z2653 56),(R Z4035 u27 27)⟩,⟨Z775,(R u101 (R u71 Z2000 71) 101),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4112⟩,⟨Z1112,(R u37 Z2291 37),Z3323,Z1112⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1169 71),Z2342,Z3430⟩,⟨(R u71 Z366 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2482,Z3945⟩,⟨(R Z651 u69 69),Z1866,Z2748,(R Z4057 u29 29)⟩,⟨Z803,(R u121 Z2109 121),(R u121 Z3144 121),Z4138⟩⟩,⟨⟨Z156,(R u84 Z1213 84),Z2362,Z3612⟩,⟨(R u74 Z481 74),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2562 u49 49) u58 58) u178 178),Z3965⟩,⟨(R u7 Z713 7),(R u101 Z1898 101),Z2788,Z4077⟩,⟨(R u84 Z950 84),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R (R Z3210 u94 94) u122 122),Z4167⟩⟩,⟨⟨Z289,Z1487,Z2388,Z3745⟩,⟨Z529,Z1751,Z2633,Z4003⟩,⟨Z758,(R u101 Z1937 101),Z2850,Z4094⟩,⟨Z1054,Z2256,Z3294,Z1054⟩⟩,⟨⟨(R u71 Z328 71),Z1584,Z2433,Z3913⟩,⟨Z579,Z1814,(R u60 Z2661 60),(R Z4039 u27 27)⟩,⟨Z779,(R u56 Z2028 56),(R u121 Z2939 121),Z4116⟩,⟨(R Z1126 u94 94),(R u101 Z2311 101),Z3328,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u71 Z1175 71),Z2346,Z3471⟩,⟨Z386,Z1641,Z2486,Z3949⟩,⟨(R (R (R Z675 u10 10) u30 30) u142 142),Z1870,(R u56 Z2757 56),(R Z4063 u29 29)⟩,⟨(R u65 Z856 65),(R (R (R (R (R Z2140 u10 10) u41 41) u44 44) u58 58) u170 170),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z4142⟩⟩,⟨⟨(R u84 Z179 84),(R u84 Z1225 84),Z2368,Z3635⟩,⟨(R (R u74 Z489 74) u90 90),Z1712,Z2579,Z3969⟩,⟨(R u7 Z725 7),Z1905,Z2799,Z4082⟩,⟨Z969,Z2211,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z969⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1496 u89 89) u94 94),Z2401,Z3756⟩,⟨Z541,Z1755,Z2644,Z4008⟩,⟨Z764,Z1958,(R u56 Z2863 56),Z4102⟩,⟨(R Z1072 u69 69),Z2264,(R (R Z3312 u120 120) u124 124),(R Z1072 u69 69)⟩⟩,⟨⟨Z334,Z1589,Z2439,Z3920⟩,⟨(R Z597 u92 92),Z1822,(R u84 Z2683 84),(R Z4043 u27 27)⟩,⟨Z788,Z2033,(R u121 Z3036 121),Z4120⟩,⟨(R u7 Z1135 7),(R u101 Z2320 101),Z3372,(R u7 Z1135 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479495 ok2479495)
