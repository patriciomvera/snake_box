import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2479316 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15435874383) (lf 155653) (lf 155653)) (lf 1384489) (lf 12470404365078758055954) (lf 140754602934462)) (node (lf 647185) (lf 1450033) (lf 1135030266232520860) (lf 3260715)) (node (lf 13745439023113) (lf 35738289045536) (lf 59380406452260) (lf 3187075)) (node (lf 35736342749209) (lf 8560262142083443753096) (lf 7449960551) (lf 139649252048936))) (node (node (node (lf 11074084997) (lf 139652339056726) (lf 11074084997) (lf 11074084997)) (lf 8560118009301034123428) (lf 51682885550102) (lf 3227907)) (node (lf 3288473609) (lf 864788446912512144) (lf 140202833862871) (lf 3326271)) (node (lf 7969822190145161576596) (lf 46734412161093) (lf 131407277777095) (lf 15301927012)) (node (lf 88521223381137) (lf 1053962173398220994) (lf 1144045712428351662) (lf 13422362676))) (node (node (lf 40133852209157) (lf 95119232770189) (lf 123159866572952) (lf 3260687)) (node (lf 1812127763) (lf 1564843) (lf 436900847076114464) (lf 3178833)) (node (lf 121506572230805) (lf 918844288368394372) (lf 128108407095464) (lf 125354526933016)) (node (lf 1351717) (lf 14832738445) (lf 8389615707) (lf 123158187999296))) (node (node (lf 110512261177481) (lf 7449485359) (lf 53332555767885) (lf 3211553)) (node (lf 10470203524) (lf 8523341855) (lf 9445746396616225063072) (lf 3342687)) (node (lf 4228112407) (lf 43985364631620) (lf 8389501029) (lf 15436316774)) (node (lf 1026915284316102788) (lf 6510223433) (lf 17181941980) (lf 13893173320)))) (node (node (node (node (lf 1106053) (lf 17046683727) (lf 1106053) (lf 1106053)) (lf 26940786647049) (lf 51132995510293) (lf 141304359002305)) (node (lf 1216014783430770704) (lf 4362477609) (lf 53332690034775) (lf 3260721)) (node (lf 13745371906056) (lf 141300197744825) (lf 1062977070777794724) (lf 1278087)) (node (lf 53328528744465) (lf 876623) (lf 7449927727) (lf 13423181896))) (node (node (node (lf 13221601413) (lf 139653010145376) (lf 13221601413) (lf 13221601413)) (lf 8560118009301034107016) (lf 122060287959238) (lf 3293443)) (node (lf 5436219409) (lf 3557064724) (lf 140202699612319) (lf 3227973)) (node (lf 1269787) (lf 55530236715013) (lf 130857454854310) (lf 10470227992)) (node (lf 123705863938193) (lf 7315529805) (lf 7315529777) (lf 14362001460))) (node (node (lf 40134926016521) (lf 130304007577765) (lf 8255152219) (lf 3195157)) (node (lf 29138736029715) (lf 12752076954) (lf 141302345490653) (lf 3227987)) (node (lf 121506572181645) (lf 1468220762757857351) (lf 8255283307) (lf 11275567144)) (node (lf 29139809902597) (lf 663631) (lf 2072701) (lf 139650862661696))) (node (node (lf 147339658502148) (lf 7449600047) (lf 12839366271999406669900) (lf 3178789)) (node (lf 2080579607) (lf 17114341567) (lf 7181492323) (lf 3342691)) (node (lf 10805829787) (lf 43985364615176) (lf 13429788191944845590604) (lf 11274715176)) (node (lf 2751782947) (lf 101553310987325458780586000) (lf 69827243663455) (lf 125357748158536)))) (node (node (node (node (lf 1409359877) (lf 15301640276) (lf 1409359877) (lf 1409359877)) (lf 26391030824968) (lf 414377900465750036) (lf 141304291885248)) (node (lf 1302663) (lf 97318524526761) (lf 69825498701855) (lf 3244349)) (node (lf 119307817394327) (lf 869299194036617376) (lf 1892455) (lf 12886007872)) (node (lf 10625756950164884619280) (lf 1679555) (lf 69826438291503) (lf 14362706006))) (node (node (node (lf 7231862348606289805445) (lf 138553901154406) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11745468587) (lf 999917878962077846) (lf 3211529)) (node (lf 14026940553) (lf 4161060886) (lf 9371950412022486253726) (lf 3260743)) (node (lf 120407194837147) (lf 11953868503918762827780) (lf 130857387475110) (lf 105563317338136)) (node (lf 123708011454617) (lf 14027432133) (lf 7382630448) (lf 16912449588))) (node (node (lf 9740205152083120300036) (lf 1062946280693907620) (lf 14967087323) (lf 3227927)) (node (lf 46730922074117) (lf 173731159187508) (lf 141302345474265) (lf 3293533)) (node (lf 990878240020267148) (lf 7896134315035445444742) (lf 16040960235) (lf 1597596)) (node (lf 10773132748219717271556) (lf 1712335) (lf 68726792364093) (lf 1597524))) (node (node (lf 95118293049477) (lf 16040468655) (lf 123709890977949) (lf 3309861)) (node (lf 5838725143) (lf 17114325151) (lf 1876069) (lf 3342701)) (node (lf 10671579287) (lf 128107132035269) (lf 139104127590605) (lf 11274936360)) (node (lf 3154436131) (lf 941365585509941392) (lf 69827176546398) (lf 688207)))) (node (node (node (node (lf 4630683653) (lf 123159664394326) (lf 4630683653) (lf 4630683653)) (lf 128105521225897) (lf 52232641372183) (lf 3162371)) (node (lf 1695919) (lf 97318390276241) (lf 105785658228184424664121374) (lf 3211583)) (node (lf 119309428007061) (lf 1153027619828400288) (lf 60480052543558) (lf 1695879)) (node (lf 106113677910173) (lf 1925327) (lf 140203773485231) (lf 16912842876))) (node (node (lf 1630343) (lf 128654538801323) (lf 119311441666201) (lf 3244301)) (node (lf 7674638256168252833928) (lf 106115288604825) (lf 53332689952801) (lf 3244363)) (node (lf 88521223397525) (lf 112713432342661) (lf 128108474212521) (lf 13892780056)) (node (lf 2885984291) (lf 14832738501) (lf 811091) (lf 12885549120))) (node (node (lf 110511187370117) (lf 1433647) (lf 1810525) (lf 3195163)) (node (lf 10182981044251920580612) (lf 8523358271) (lf 8302034753247350751392) (lf 3244383)) (node (lf 2214846487) (lf 44535120453701) (lf 1941613) (lf 1278036)) (node (lf 125905692598437) (lf 1712209) (lf 68726725247036) (lf 15436636262))) (node (node (lf 918820095555379332) (lf 12819226791) (lf 139103322218653) (lf 3309863)) (node (lf 117657945956486) (lf 35738356162593) (lf 59930162274341) (lf 3285391)) (node (lf 14966579351) (lf 7969930299079227113608) (lf 1135037413930598604) (lf 123156577386536)) (node (lf 127005338443943) (lf 5704933395) (lf 141304358887647) (lf 15033172047))))) (node (node (node (node (node (lf 286725) (lf 15436734566) (lf 286725) (lf 286725)) (lf 26940786663461) (lf 51132995625029) (lf 1153061708313116862)) (node (lf 385055) (lf 3288719401) (lf 1135028616763637916) (lf 3326251)) (node (lf 18143619768329) (lf 35738154827808) (lf 130307766132933) (lf 3219847)) (node (lf 53328528793625) (lf 647245) (lf 8523735147) (lf 1409076))) (node (node (node (lf 13221568645) (lf 125359358771296) (lf 13221568645) (lf 13221568645)) (lf 8560081976655523119240) (lf 122610110881943) (lf 3252619)) (node (lf 5435957257) (lf 33538661720085) (lf 123710025162911) (lf 3350935)) (node (lf 7969822186296669536392) (lf 55530505183301) (lf 128108608413863) (lf 15436144742)) (node (lf 106113677893785) (lf 1679437) (lf 7449976913) (lf 647220))) (node (node (lf 40134925950981) (lf 130303739125925) (lf 1794139) (lf 3293455)) (node (lf 5570224147) (lf 1564827) (lf 53332622835744) (lf 3211601)) (node (lf 121506572230797) (lf 1026932878448541828) (lf 1925227) (lf 126454038577176)) (node (lf 29139809902627) (lf 15906480269) (lf 8523833451) (lf 125357211287616))) (node (node (lf 110512261243017) (lf 4228243499) (lf 68725987057749) (lf 3244321)) (node (lf 1237015) (lf 11732696719620923834398) (lf 6913040483) (lf 3195235)) (node (lf 6375596055) (lf 360328107062231048) (lf 7315693645) (lf 16912711804)) (node (lf 125355601207428) (lf 53331750363153) (lf 16980476124) (lf 13422461000)))) (node (node (node (node (lf 1597573) (lf 17047347326) (lf 1597573) (lf 1597573)) (lf 26391030841380) (lf 50583239802948) (lf 141304358772929)) (node (lf 1187975) (lf 3288670225) (lf 69825498701915) (lf 3326257)) (node (lf 17593863946248) (lf 141300197744817) (lf 127558718357668) (lf 11275395112)) (node (lf 53330676293657) (lf 876635) (lf 8523735087) (lf 1409103))) (node (node (node (lf 11074183301) (lf 126459138850916) (lf 11074183301) (lf 11074183301)) (lf 1400875) (lf 999917878962077846) (lf 3326211)) (node (lf 2951695242168969035784) (lf 32988905898004) (lf 140202699579551) (lf 3342661)) (node (lf 155033153003538) (lf 55531042086981) (lf 1071984270166769830) (lf 92369177608216)) (node (lf 123708011454621) (lf 6241755205) (lf 7382859856) (lf 15033172020))) (node (node (lf 40134926082057) (lf 130304007577741) (lf 6376087635) (lf 3227925)) (node (lf 46730922074131) (lf 68723839311925) (lf 123710025212065) (lf 3178845)) (node (lf 720662262378037388) (lf 1468229558850879559) (lf 7449960547) (lf 1409180)) (node (lf 55528894308389) (lf 647239) (lf 68727732019293) (lf 13423370312))) (node (node (lf 86321394720901) (lf 11879702699) (lf 12839492374438441861196) (lf 3195173)) (node (lf 5838675991) (lf 140200686117039) (lf 6913024035) (lf 3178861)) (node (lf 10805829783) (lf 110514274869385) (lf 139104127639781) (lf 105564391079976)) (node (lf 3154452519) (lf 123709085556881) (lf 69827243663423) (lf 126457259802696)))) (node (node (node (node (lf 2483101701) (lf 15435874388) (lf 2483101701) (lf 2483101701)) (lf 128104984289447) (lf 50583239688212) (lf 1157564759124213952)) (node (lf 1433735) (lf 106114751783085) (lf 69825364451415) (lf 3277117)) (node (lf 101715094462601) (lf 1153027620231119024) (lf 61029808365639) (lf 1597575)) (node (lf 10625756967207516225560) (lf 1794253) (lf 110621361574202983892762670) (lf 15033794656))) (node (node (node (lf 1122439) (lf 139653412798566) (lf 1122439) (lf 1122439)) (lf 129204361732267) (lf 122060220711062) (lf 3227913)) (node (lf 11879587985) (lf 507942) (lf 1843297) (lf 3342663)) (node (lf 14698127515) (lf 11953940561512800755716) (lf 128108608659657) (lf 13087473688)) (node (lf 123708011454609) (lf 14832771277) (lf 7248412720) (lf 17046683700))) (node (node (lf 84122371432581) (lf 1062946280693907596) (lf 14832853147) (lf 3277079)) (node (lf 46732801155093) (lf 1564735) (lf 141302345474257) (lf 3342685)) (node (lf 990879889489035404) (lf 8486430125394151096454) (lf 15906726059) (lf 13423050824)) (node (lf 10773348921001831055364) (lf 1695943) (lf 68727664902236) (lf 14362894422))) (node (node (lf 112710479093893) (lf 11745452199) (lf 139103053766813) (lf 3326245)) (node (lf 10256777031044749778962) (lf 1581121) (lf 59930162520133) (lf 3162479)) (node (lf 12819095707) (lf 128107668906181) (lf 139104127590573) (lf 13892911144)) (node (lf 6912532515) (lf 1008921229322190992) (lf 69827176546366) (lf 1695828)))) (node (node (node (node (lf 4630814725) (lf 125358687682646) (lf 4630814725) (lf 4630814725)) (lf 128104984289417) (lf 51682885648454) (lf 3187075)) (node (lf 927837191354318982) (lf 106114751766673) (lf 105785658223678075989245982) (lf 3244351)) (node (lf 119309428072601) (lf 1614019) (lf 60480052543526) (lf 1106004)) (node (lf 123705863954589) (lf 1794243) (lf 140203773452463) (lf 17047060606))) (node (node (lf 1122313) (lf 97318390292645) (lf 123709622395033) (lf 3162383)) (node (lf 1543675923) (lf 12886417576) (lf 53332555735073) (lf 3260747)) (node (lf 88521223397517) (lf 125907571875973) (lf 128108541542600) (lf 10201235480)) (node (lf 6644080675) (lf 15906480325) (lf 8188084306) (lf 13893107776))) (node (node (lf 110512261111941) (lf 3288719403) (lf 53332555817045) (lf 3244315)) (node (lf 86321931657349) (lf 69823350956079) (lf 9445746397716005191840) (lf 3277151)) (node (lf 4228128799) (lf 40136939708425) (lf 7315742821) (lf 14362574934)) (node (lf 125905424130181) (lf 53331750395977) (lf 141304224653533) (lf 16913031292))) (node (node (lf 918828891648401540) (lf 16040452263) (lf 139103053652125) (lf 3326247)) (node (lf 117658348609670) (lf 35738221944865) (lf 59380406698052) (lf 3309935)) (node (lf 14966841503) (lf 8560226109437932765320) (lf 1067481769849749676) (lf 125355600674856)) (node (lf 95668787273862) (lf 6107619411) (lf 141304358887615) (lf 15034081376))))) (node (node (node (node (node (lf 286739) (lf 16912449615) (lf 286739) (lf 286739)) (lf 22542605918217) (lf 51132995624981) (lf 140203706269886)) (node (lf 647199) (lf 4362477615) (lf 1135030266232406172) (lf 3178801)) (node (lf 18143619751945) (lf 106115691389105) (lf 129757943210180) (lf 3277179)) (node (lf 53330676293663) (lf 876621) (lf 7449960495) (lf 12886310976))) (node (node (node (lf 10000375941) (lf 126458870415456) (lf 10000375941) (lf 10000375941)) (lf 8560118005452542083208) (lf 119311441649815) (lf 3260675)) (node (lf 3288604689) (lf 4026966052) (lf 140202833862815) (lf 3178821)) (node (lf 7969822190145161576584) (lf 55531042054213) (lf 131407143297191) (lf 16912539772)) (node (lf 123705863938201) (lf 5436448837) (lf 7449976881) (lf 1695796))) (node (node (lf 22541666230281) (lf 130303739125901) (lf 6376104027) (lf 3326223)) (node (lf 369309464572100627) (lf 12819194011) (lf 53332488618016) (lf 3244369)) (node (lf 121506840682645) (lf 1630279) (lf 7449976939) (lf 138548666662936)) (node (lf 55528088969251) (lf 8707854109071898083468) (lf 8523833435) (lf 126456722931776))) (node (node (lf 7379382255801213173892) (lf 4228243495) (lf 68725987057741) (lf 3277089)) (node (lf 17044108140563) (lf 12953575599) (lf 7181475939) (lf 3228003)) (node (lf 6375858207) (lf 40136872591368) (lf 8389501005) (lf 17046929534)) (node (lf 1368103) (lf 5436416017) (lf 140754468831452) (lf 117661166649416)))) (node (node (node (node (lf 13020217476) (lf 14362001492) (lf 13020217476) (lf 13020217476)) (lf 22542538801160) (lf 50583239802900) (lf 141304224555201)) (node (lf 1302673) (lf 4362477585) (lf 69825498701911) (lf 3178813)) (node (lf 17593863929864) (lf 141300197695665) (lf 129757741613220) (lf 1409159)) (node (lf 53330676293649) (lf 1486246157188972620) (lf 69826438324327) (lf 1695916))) (node (node (node (lf 13221666949) (lf 138553766936676) (lf 13221666949) (lf 13221666949)) (lf 163830319898658) (lf 122060287959190) (lf 3350935)) (node (lf 9731940489) (lf 32988905898004) (lf 8265145767599913156766) (lf 3211591)) (node (lf 155037179559963) (lf 46734412128261) (lf 127558852591782) (lf 11543969816)) (node (lf 106113677861009) (lf 7315497029) (lf 7382859824) (lf 15301640244))) (node (node (lf 9740061028098951421956) (lf 130303739076749) (lf 8255168603) (lf 3277077)) (node (lf 46732801122323) (lf 173727132655668) (lf 141302345490641) (lf 3195229)) (node (lf 990879889489084564) (lf 1468229559387799623) (lf 8255299691) (lf 1278004)) (node (lf 55528088969221) (lf 778319) (lf 68727732019261) (lf 1597519))) (node (node (lf 95117487743109) (lf 11879702695) (lf 12839492372788973043788) (lf 3227941)) (node (lf 2080563219) (lf 140200686117023) (lf 7181459491) (lf 3195245)) (node (lf 12819112095) (lf 128107668906183) (lf 130307900350637) (lf 13087604776)) (node (lf 56628003282983) (lf 123709085524113) (lf 69827243532351) (lf 138551887888456)))) (node (node (node (node (lf 4630585349) (lf 16912449620) (lf 4630585349) (lf 4630585349)) (lf 97318121808009) (lf 1761367) (lf 141304291655872)) (node (lf 1433759) (lf 106114751783081) (lf 69825364418591) (lf 3309885)) (node (lf 101715631349909) (lf 1153027620231119008) (lf 56631493189671) (lf 13422878792)) (node (lf 10625756967207516225552) (lf 1925325) (lf 140203773485287) (lf 15302230116))) (node (node (node (lf 1237127) (lf 139654889193596) (lf 1237127) (lf 1237127)) (lf 15772000427) (lf 123709622509769) (lf 3293449)) (node (lf 14027071633) (lf 507926) (lf 53332690051153) (lf 3162443)) (node (lf 14698143899) (lf 11953940565911115702276) (lf 128108608659625) (lf 109961363914776)) (node (lf 8264866511433774596240) (lf 15906513101) (lf 1007715) (lf 13087801408))) (node (node (lf 92918464454789) (lf 1062944631225090188) (lf 14967070875) (lf 3326231)) (node (lf 46732801122309) (lf 4362592303) (lf 141302345441441) (lf 3162463)) (node (lf 1302559) (lf 8486466157489704943750) (lf 16040943787) (lf 1278031)) (node (lf 10773348927598900822020) (lf 1827023) (lf 68727664902204) (lf 15033983072))) (node (node (lf 112711552835717) (lf 12819226795) (lf 139103322218701) (lf 3211559)) (node (lf 118208171548823) (lf 35738356260913) (lf 59930162520101) (lf 3211631)) (node (lf 14966579355) (lf 128107668971721) (lf 130307497500845) (lf 11274977320)) (node (lf 6912598055) (lf 5839167571) (lf 69827176415294) (lf 14362001487)))) (node (node (node (node (lf 9463472261) (lf 126458199326806) (lf 9463472261) (lf 9463472261)) (lf 128105521160329) (lf 51682885648406) (lf 3195139)) (node (lf 1187857) (lf 106114751733905) (lf 123710025195735) (lf 3277119)) (node (lf 6789122479188201341064) (lf 1630403) (lf 56631426072614) (lf 14362402902)) (node (lf 106113677910169) (lf 1925315) (lf 1076488969238724782) (lf 12885426228))) (node (node (lf 22541129293829) (lf 97318390292621) (lf 123159866687688) (lf 3211535)) (node (lf 1812111379) (lf 12886417560) (lf 53332622934096) (lf 3293515)) (node (lf 121506840682651) (lf 125907840311429) (lf 128108541542568) (lf 117657945423896)) (node (lf 6644097059) (lf 13758931085) (lf 8523849851) (lf 12885590080))) (node (node (lf 92919001391241) (lf 3288719399) (lf 68725987057755) (lf 3326235)) (node (lf 10470228117) (lf 69823350956063) (lf 9445746397716005126304) (lf 3293535)) (node (lf 6375612447) (lf 44535120453641) (lf 8389501035) (lf 15033663584)) (node (lf 125905692565637) (lf 5436448841) (lf 140754468831452) (lf 17047249022))) (node (node (lf 253969) (lf 16040583343) (lf 1135030266232520908) (lf 3195179)) (node (lf 1253401) (lf 35738289143856) (lf 59380406698020) (lf 3342703)) (node (lf 8191210140627843104918) (lf 8560262138234951729288) (lf 1135037413930401964) (lf 126455112319016)) (node (lf 126455112851590) (lf 5839151123) (lf 140754603065566) (lf 15301640271))))) (node (node (node (node (node (lf 141839281831940) (lf 16913129596) (lf 141839281831940) (lf 141839281831940)) (lf 26940786663433) (lf 46734814781461) (lf 141304359002337)) (node (lf 647215) (lf 35737416572945) (lf 1826911) (lf 3211569)) (node (lf 17593863946260) (lf 106115691389089) (lf 129757943210148) (lf 10201653272)) (node (lf 35736342700049) (lf 745551) (lf 8523735143) (lf 1597612))) (node (node (node (lf 11074117765) (lf 138553498501216) (lf 11074117765) (lf 11074117765)) (lf 8560118009301034123400) (lf 122609976533143) (lf 3285391)) (node (lf 5436088337) (lf 4026966036) (lf 140202699612375) (lf 3195205)) (node (lf 7969822190145161560200) (lf 46734143692805) (lf 130857454854342) (lf 17046757502)) (node (lf 106113677893777) (lf 6241787981) (lf 7449747505) (lf 688180))) (node (node (lf 40133852274697) (lf 97318390243469) (lf 6241869907) (lf 3178773)) (node (lf 1220629) (lf 1400987) (lf 123710025212121) (lf 3342673)) (node (lf 121506840682637) (lf 56630687899719) (lf 7315742819) (lf 139648178307096)) (node (lf 55528894275619) (lf 1695823) (lf 13946306041455445885018) (lf 138551351017536))) (node (node (lf 7379454313395251101828) (lf 7449468967) (lf 68725718556749) (lf 3326241)) (node (lf 1677910035) (lf 12953575583) (lf 6778806307) (lf 3309923)) (node (lf 3468267126628559306774) (lf 43985364631560) (lf 68726792429645) (lf 11544100904)) (node (lf 25841275035683) (lf 6510223377) (lf 2089087) (lf 123158724870216)))) (node (node (node (node (lf 1089541) (lf 15033172052) (lf 1089541) (lf 1089541)) (lf 26391030841352) (lf 46734747664404) (lf 141304291885280)) (node (lf 1433745) (lf 11215908654132681310224) (lf 53332690001951) (lf 3195197)) (node (lf 101715094462613) (lf 141300197630113) (lf 1062977070777794724) (lf 1105972)) (node (lf 10625612834976808763408) (lf 1695949) (lf 69826438324271) (lf 1409108))) (node (node (node (lf 13221798021) (lf 139653278580836) (lf 13221798021) (lf 13221798021)) (lf 163834346455083) (lf 118761685827734) (lf 3178761)) (node (lf 11879456905) (lf 4228177943) (lf 9371954918371161129118) (lf 3227975)) (node (lf 10671595675) (lf 55531042021381) (lf 1071984270166769830) (lf 10200973336)) (node (lf 123705863905425) (lf 7315628109) (lf 60480387940400) (lf 15435874356))) (node (node (lf 9740205143287027277828) (lf 792728653582860428) (lf 4501428942933745877018) (lf 3211543)) (node (lf 29138736029701) (lf 173731159212093) (lf 123709890961617) (lf 3277149)) (node (lf 990879889489084556) (lf 127008023060679) (lf 4501501009324950700074) (lf 12886179904)) (node (lf 55528894275589) (lf 909391) (lf 68727731888189) (lf 1695939))) (node (node (lf 95118293082253) (lf 12819243183) (lf 139103322218715) (lf 3260709)) (node (lf 5838659603) (lf 17114325167) (lf 13060772241828668530722) (lf 3244397)) (node (lf 14966595743) (lf 128106595147913) (lf 139104127639725) (lf 109962437656616)) (node (lf 6912548903) (lf 1008921229322191048) (lf 69826438225983) (lf 139651399532616)))) (node (node (node (node (lf 2483200005) (lf 17046683732) (lf 2483200005) (lf 2483200005)) (lf 128105521160357) (lf 47834326425623) (lf 141304157438144)) (node (lf 1695903) (lf 106114751766697) (lf 105784551419033653416149022) (lf 3326269)) (node (lf 101715094446217) (lf 1153027620231053472) (lf 61029808136231) (lf 1105999)) (node (lf 88521357631641) (lf 1794255) (lf 131407411994799) (lf 15436447846))) (node (node (lf 1368199) (lf 15772016811) (lf 123709622509721) (lf 3326217)) (node (lf 14027202705) (lf 311318) (lf 53332690051105) (lf 3195211)) (node (lf 119857371906203) (lf 125907840344261) (lf 128108608430249) (lf 10201194520)) (node (lf 2617548835) (lf 14027432077) (lf 1007699) (lf 109964048269376))) (node (node (lf 92919001325701) (lf 1062946280693858444) (lf 122060556427418) (lf 3162395)) (node (lf 10182836929063844724740) (lf 4362592287) (lf 9445746397716005191888) (lf 3211615)) (node (lf 2214846491) (lf 1646665) (lf 130857723322538) (lf 1695900)) (node (lf 95119098552453) (lf 1958095) (lf 68727664771132) (lf 15302418532))) (node (node (lf 112711552966797) (lf 16040452267) (lf 123709890863261) (lf 3227943)) (node (lf 86871620378758) (lf 35738356260897) (lf 55531981545509) (lf 3244399)) (node (lf 12819095703) (lf 8560262142083443769540) (lf 139104127393965) (lf 117659019165736)) (node (lf 10847144907794660253730) (lf 6107603027) (lf 69826371108926) (lf 14362992726)))) (node (node (node (node (lf 10000343173) (lf 138552827412566) (lf 10000343173) (lf 10000343173)) (lf 6789194545579406164104) (lf 47834259308566) (lf 3219847)) (node (lf 2214731785) (lf 797232803100295312) (lf 140202833862875) (lf 3309887)) (node (lf 7969714099905612644488) (lf 1613893) (lf 60480052314150) (lf 15033491552)) (node (lf 123708011454623) (lf 1925339) (lf 1144045712696787118) (lf 1597492))) (node (node (lf 22541666164741) (lf 130304007577771) (lf 123159866687640) (lf 3244303)) (node (lf 5570207763) (lf 12416516248) (lf 53332622934048) (lf 3342667)) (node (lf 86322065875085) (lf 1026932878649893058) (lf 128108541313192) (lf 123155503644696)) (node (lf 441375855776923683) (lf 15906611405) (lf 8389615723) (lf 117660629778496))) (node (node (lf 110511187435657) (lf 4228259887) (lf 68725718605909) (lf 3178785)) (node (lf 10201768068) (lf 8523341871) (lf 9445746397715736690848) (lf 3318163)) (node (lf 2080595991) (lf 44535120437257) (lf 68726792478821) (lf 15302099044)) (node (lf 94569275629700) (lf 6510223437) (lf 17181941996) (lf 13422420040))) (node (node (lf 385041) (lf 8781505959783715651750) (lf 1008927827197264028) (lf 3244331)) (node (lf 18143619768341) (lf 35738289143840) (lf 55531914428452) (lf 3252619)) (node (lf 1318945) (lf 8560262142083443769480) (lf 1957999) (lf 138549740404776)) (node (lf 126455515504774) (lf 6107586579) (lf 140754603065534) (lf 15302516836))))))
set_option maxRecDepth 524288 in
private def p2479316 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27024eec35708b227743e0898f0552070c0e48413081a16dc1fc85d313cb001c1d6862b06661a8c35549dd8f0a27944ee83bf0f761ed42b683a108e21d3a4f2c9e50f0927764b487c293431e1422c89a113ba14dc29c87c50f86263c2b087c10bb223d415189e493d30c7c28749dd88b21d3c4d087850e221ed44f487c1131e27743e149e98e221eec3da847708e20e8411a800d00e2279e0eb825493cb1c443dd87b5055207043a7847708e20e8411a825513c301c4006498f93c2263c1548413081a13e44f1c5b70ba527862ec89c109f20a924c7c2a313be263c20585cd09e616ea4efc5b9080e13fa4eec1d90a1e0cec00649a18f0a1eec3dc87b506ae11642e48559077e27743e1853903b215b41d084510ba616dc2de874f0f9211c43e08617081a23ec20580d3074a265439885ab0502018c2bf82230c0607944d049dd8ab211642ec85d30b6a16dc27e82a30819276e2ac850e93b3076428549d783b214224eac1a3036212024e9c57f0be505de0bb809a93a3114421449cf8a1e206a44bc315063205dc44b49cd8eda21bc3a449cb86360c741bb49c987ae0f5430149c7853a225a4e2c05d017121361ca884c938700cc08e421384260c424e0c5d7137f16dc20549bd87ea107a4ddc391073611f22bec3bf0afa0e7c23e49b987c216ca242c1f90b3614a2240c48507261202482c05b120926de2de85d6936b038c21649b381c6121c21649b18aaa08e24d7c06f001a01540eb80b9049e0fac11a83a0935b075c00649ab87f6122420d49a98b7a17d24d3c06f0342054a4d2c5c10b7e0e324d1c7010c32001a354c6ff0d51268616982b2933f09742d6499d81a6063a4cdc0eb021126660318226932f0f842d8499588c616cc1f083a511f5264e1bc88ef0701264607381088c671bfc319498f88c625cc2ec85d3054624824c6c297062501e61e0807890f321e4044498b85961f224c4c6bf0719261e0e58210930b11644c1c5590bc526061f1836692ff034c086497d821a0aa401d81c1043d25ee06d800c92f3018c1be4977864e25d428e851903e6160442a497589d213ac42a497388c610324b8c34f0a4d25be4b2896d8b6e10324b5c0e901ce216a4b4c1cb05512526192894892cf0f841b449658826174c18f85590a19258e0e5882e92c303ac15a495f868e14724aec29b0526026a4adc41906cd1a1614786850111187e30f89598c7a02224abc4e30a311b0604486c10e0218ea4aac577124d254e1fa840c92a30ef4286494f87c213124a6c6b90719252e1fa840a9293138c27d4947896e041a4a2c3250a01250e0c58106928313fc2dc840e927f0c94448493d864a104a49dc31f082524e6025810c926f0a5c12b4935818e24ce0e082a8926301dc0a9492f81a6103a496c0d3055124ae14083109253068c2f283c302a51aee3678627871a189c35d492780ee095a492c04b0211248e19d850a924316d427e491f8b620d842bf83450a61247611a82549237076c11285070a160eec011834092330f841b34917869e14cc29649158a6a0882489c5bd1175244627e85b50ba9243e0f7820a921b07bc106490b88a604da484c6410df21a72483c5610ba924160ed8224920702cc04d4647800e036430c87010c8d24060ee800c91ff127421448fd85b20bf2213c0250052047c213837891f7174c2db85c10b7e1034205838d01aa1ad619986b50e021a9230dc61b0d6a0e3247cc5bb080613ea47bc587091a17da47ac4e309f923ce15a82b301de07d40f9885a91e30a341f385b291df0d5429b835091db16f42ea48eb85b220fa474c31b0a19239e050809f060123960ba8455095d238e1fa841c91c30d94051836091bf068c0d287c0914f06c445348dd8522087a46dc43b1181236611888c491af161c2d548d58c12177a469c34f0865234635b838c919f129430048cd8a6e1f12465c12f02f9212e177884a9193181c463c4a10c0122fe097813f117e026a462c12f0135230e23184129183069408f48bf8522093a45ec38d0c5b18b435f489d85ca227245dc48d0be922e63048315116f0bac176809a916b118c26248b385961d12458c2cb0f3122be2b985068bbb156422c85dc915b115c1d046b18df21ac2455c34f085d22a62db85d6914f183418c48a589c613fa451c00d11430c6c18e837c913f093c12883c300f12276173809a913709bc0b6809a91330f441e9837e912f0a5404d489586fe0df41d88342912706c408f489187ea103a32cc7030cb1223e2b985de911b0a5c445c1d90a72088a33ec7030cf9222615c8297043d221e15c879c8fa31f4400648858e361fcc04d48838c0e1f02340c6f90d01220621d81b1024921fe0ba813690fb16242c0887b81120e3443cc63d0e061ada43bc5350a5121d60b880f690e715642ef487183de146a437c47708e20e82436c03b021521ae04480510c761c0431748698d66219e044862d0c8921960cf81b30135218e18f840e90c3072c152485f83160bfa42ec06f04ad216e00380890c3a1c0c31e4623800e188c310485981c60ad242bc32b10ab001c429c38d10a31884427c6ff0d7121361cf848290970bc404d46858c761c043424849858a094a423c1a90336026a422c1ab062d210e1ce800c908318f430f861d03d2001a41fc1ef056520f6075841e907707d42c4851a907303c441bc2d70569) (ReplayFast.packedGroup 6 0xae430584d309921724241884d087603f41ab8459139a1d942de89b70ba615843af8a110eb6288421580e302260adc1bf81ef0a661d82510c345069e1d8450fc1ef0b0e147a29ec9e501fa14f43898719142f27f44378141046a0b221b7c42b06de0dac2824899863e252a29ec5c913aa279442284d306220ae4264860b143a10ec1ab84590a7a0f4c3b9880b0b7a174c2b087ff113200ec0898a17063e0ddc299880303de161c106851b13d616e42064a1787a6252c21587f6913310ec46d889901c614cc15b81ef100514f650e843b01fa0d5c22c853d06360c743ee876d06f216f44db81130ba610ac2b087d31423252c4a980d5019a0a8c4f7453d887621bc11a82c9028604bc006824f0042240401788db06f20e0407d834f0a79279621d85c913aa27945088a17006a002401980e1023d285e2e484831139284607e847708e22844389871913fa0e8406381490552070412b8553049d19ae381866a88630d3c2184a118b92279421d89d508b20ba444e880b0b7a285c2e980c70292156450882a889070e3c1cb8482942f0b4c1ea83d109be0ad418480e30241279621d89d507da017c05c8a0500de01b422884df06120384093429f93420d5c22c829f13ca1e2c39680d30552103420985b707ee006c2e984f90aba1ad62b286b5071927962e48a0909020d5c22c8a0f142e28940cc8a1f05020a5c14989e50135287e512817f141e285c1ab8459143e1c1c510870b01a625fc4f28a3984120aa250fca0f143d28965078a1708b217242408a0913760d5c5128281052e0a4c51389e58e2e1c7c383870b01a60aa420684130036070c1fc898f13ca2652513c09b025e0b2411d823f047a00340a5800f005a031c28682a9081a104c2db83f70ba613e41d687fd0666157430d86a4944b283c50b845906220afc50f8a21806600dc38f888b131e1c8250bc5c90902069c14d806f144a289a507c5c914121164169857d113a0ba438b871f0e0e1c9c15982b501a60aa420985bd0be6006c0db85d30b46162c45a818912d515f62e48481034e0a6c510429f8b9228244dd848113420d5c22c80fd13aa283c3c5870d0f26285c2be8281147e29043b3829f147209ac4c7879105921e5421c8a3d02820adc1078a4581c6290e01d811e94830a5415c806301360c54097860f059225ec08e89b102f2181251fc28108b21e4c2e484810e1a1e2c4ea80fd13760d5c02f829d0ece28e44c787910f2a10e451e82b701c628d64bd811e8afb11643c98a170b9212042be870d0f16275407e89bb062e0c4430782b90bce1d9c4c7879512f628d421c8a3d05660adc0718161023e00ec518820e946b11643c9898f0f2a179c3c583570f22252c4a98a39063e03544f58283051628d251ec1e503de245c3cb4a3594521e5c519c5330a0928a60f7883f056e08340788a34942f0b4c50b82e905661e443cd81e50b7a17cc2e985870ac21e5c48b8794941f17244d089d5141e28a451982970526172450489bb090228f40198a3a947b0a042e48a09145a03f41ab8459147a00d438b80390e3e1c2c51c871d0872047c1bc80c7127528f62e48a091376120451dca37013528e64c78953147227ac1084a39931e252c4a98995002a03344f589ee946f04bc164823d12f6052a519c9a10b9228245148a2d141e12044ea80fd06ae116418b83110c1e0ae42f38a33006a00cc01c871f0e1628744c7811f0e4210e438e894b12a60c7c06a89eb06f614cc39181ef107e0adc106820b01e202841418a3585c6013c319869a946726842e489d514522852518c2830516242617189090111190637c8640945f0abc20f49eb854627ac2ec4a2d87660fca515c3e7051616c2507c5c913aa11645148a2b060a283c01a8033024a047421c80c712a61c72515ca29141e00cc51485c9090227545048a0f006a1c7c50e811f08721c741748727091a281a514c5c90902275414d805f00de289e05c83b308fa114c0a585c9143a1202512c1a700c20afc1884a23836e006c4b54a2180de28740a584531426212250fc5c909022874506c4811412283409e8199013608c41644a1d88b2031c0a482a9081a07042db8257143715642e94a1983961e524f4c9e90825285e16982e912261e6a50ac9bb090225ec506c9bb090227cc5068a13877e11f2508c1c104ad283e2e48a091139283650489bb090227cc23e83c10296282e46c825293e7114c4f949cf8552103420981c10b6e0fd418f85d30ab213e44e74a09871e0e5c23e4a0785a626a4393889c940b02e41e0806f0905280e069872886870c6c1a14a0185a60c5a4ffc2e9062d27f601a80330e12236c38349fb839623d2462c2e9046a21141648293053623124fcc0d3081927de45b809b05260c5a4eec0d312a526864d0876b057627724f8c0e3056d277622c89dd018e034c3a7873113e2263c3e088df087627da4f8c9dd01a61cc43a780c713e210ec0d289f7824e01644fac7110f6a00324f8c9dd0e9e031c3c287110f721ed41ab84590b921f044f888fb0ba60e8c2db847d0816114c1d284c502fe27ce4f0814a93e31f0c4ee80d30e62033406a80c706ae11644f589ef08160fd43df843913e207940f789170f8927c615b820d01c600ec09149ef875a0ccc35386a50e061c043188619000e27b60f4820b041a0a2c02749eb819a035415181c313ca)) (q (ReplayFast.packedGroup 6 0x161c28d835b0be60abc08449278f0a1e4c22c8789124e272c14082e9141f0f8425e85b1141b121c4e7c57f0c09272e22c878505d217244ea80fd0f160c4415c876707c2253c25e815d090e18142bf85b105060a2c4c949278f2611643c4898f0f2a1e2c3cd85bd0ba6249c14083e1129e15942ae84bd0b620574245857f0b0e17bc2c5838d0f2e0acc35b81e50e0614c4294863d068a14d4044836700921d9a493c79308b21e6c2de85d30b921e144ea80fd0f121c343c58a090c1e0c5c1f0894f0aca157444e84bd02ba0274245818f0c5b0e3431686668cbf197c04448bd819a03540e182a3000e175c4e0862b0b8216fc19088bc909303342e985d70aba0a8c1c686b90d6e1bfc38186210cc2001c4ce81e90092083235ac4bd06b2106a2bec21d0d6a172450489bb0902116442482970afa110450782bf124e00d401c871f0e2a1c1c06983e112a612f438e84870855249e220829b05260a5c2e4809b033204bc18a82c9144e183c11d823d0296031c4b784130a820c944e787410ef612ac21680e3124915f614b828108b215f401b80390e3e1c5438583e1097a16c4243857f0a621c8c41f858705a618143934879818e047a2bec5c913aa0a6c1498481141226ec2be8a3a9093087435a8849088221e401a80390e3e1c1c069897307ea10bc38e48798b92120450e89bb0afa28340d3831113e60afc23e83bf135a249a424c6b5043a17244ea848108b2287442482b910f200d438b803300721c7c38a870b023e10f450b85b50b6e25cc20580d5019a0c844d289cb0d7211f437f83bf0782249c31082530382001c1158a1b83d206fa50bc87908b2212415c871f0b9227542408a1d006a00cc08f843d0e161c5401c87170ba615641f0894f097a05742438a17062e272c307847d124e18140e0857f055216c4141828b0112197c4ce4a17807200dc16982e9107e1c9c39185f3142b15fc29849cb88a210ca4e1c92713430d0428748798b92120450e89d5137628544f9847d07662814029800c8afb1724504857d113921262e48481143a2754504831105a60b9c172857d056a026c07189c28d6b087422c87b90e221edc3e088490e62034c49e82a912e6104c3e181c10b6e16e41fb831f06420c9c2e985590a1e1ad414088790ed6012c49281c312fe083c0c4889783d625aa43cc7b90a6a253c2ae87c5030606241c6883b10f11ad62e486b490931f0422c87b90b92120450489bb01fa185c1f0894f131e12f40bf815d0f86121c42482810b6616c42ae85650afe225c3b589a10c061f2424585870bde0e343e282b30d7207940f486ff123e18843728327000e13bc1fc85bd0b7526863b587b905a609bc15982a103d602744c9c089031e197e31d87010cbd225e2bf871105220a6404d8a3705e20b4c3e482b30b0e079443b87c49093172424087111376287442489010d6921262e484810e2226ec1df89f308f91ad624089bb0b43278412b436f9202095a14fc06f1092052a10ec45906ae268414f836f043a1e2c3c3878d0e5a034c29e886f0a860aa420684130b6e0fdc00d85d30ac21ad210ec459043a14f629e87290eaa1d2406982a9081a07240e185b707f20fdc00385d30c5615742b288bc8a7b1ca406982a9081a104c0e085b7063e174c2ac8561099e1d7a10ec459043a0a5c149853d112e00d4389803700721c1c385886f01a6254c154871d039610d43908235085615b448b85570942168244bc459052e220429ec7390a7a034c21a89530fed220614d82930356026c44e812f059208d411e886f0296002c06f421d88b20874389871906ef1c1c43780d3055208d420681c104a216dc50d421d8356116410e82bf06320c4430584d106ee14f639c877301a6277415487f7039629043ff4377835622740378459143a052c1628849049e15640e085d3055216f40698746843b11642e483770439133e29c850e86ef0f441e9873901a6103420985b707ea0c7c2e987f70ac210d43ff853906ed087623881ab0a7a133c44e88450622134c440831b063a272c10e8378910321bc11a82c9028600340eb824e8a7b0fb429e44cf835611c426784d1062e227429ec06114090dbe29e874b0f1a1c343c3843b0b92275407e845910de0dbc14088810ece225c0f78797132616f43cd860b05d228462ca85fe93270d5c2e985d70ac21e5451e8a10912f0adc10780e3007628d2440c78d0e1a1e1c21d8459052a0a7415c80630136220444b80f509a61e4444c899286df17244ea836f0b7a1e6c4f2c60b13fd0dbe22c85c913aa27943b380fd06ae174c2eb85590ac21e541b78a1194221e421b7c7870e1a10ec51e82b70566038c169831712f613241b7811e93cb0ae4031888101c60c4416982b48a7b285c22c80fd0b92275421d853d052e289414d829306ae1c243a489e50136233c3b285bd136e174c2b08a110eb603d42518a210855285e22c80fd0b92275421d853d052e285c512c3570ee62894305880b0b7a175c2e985610ffe290450887f694830f4c1ea842b01c60adc0f281ef122e200a50bc53d05260a6c4f285c913aa03f422c8a1701362904467c60b119d285e3898a169483026c51b812f0fba0b242de823b047e174c2b08a3f91d21f5a4f2c43b0b922754185830513ca2274512c3d507a2137a4f2c0350066220229ec9e50a7a17244ea8311062e) (ReplayFast.packedGroup 6 0xf643db87bf083223a41b0820508120aa24adc06f134e24d4490451580f214544b284b312b525964b282d30e221eec3e089a102fe26be0d084c510961f242de85f30b46174a4d0c2d30f820acc0f289650e221eec3da8079135a2484037807110961f242de89a90be612342e985870f7e15642b087c50f8614d448b89c29243053c344c2c5049d14564b282d312421c443da82b3135a079410080fd043e00ec03187b7131e1f0c1f0894f122a12f41b3815d0f8a145441d85170b620294147818f0d121be4332496580f2118c490895b91be1f0416987110f761ed44ad848702f626a43e482ef093e26bc04d495b89b6137421d8119134e054c03b83f0924301e446f87c105a61c443dd87b505660ad44d681e5043e00ec02e80630f6e23a44d4884b0f9123a624384db09ba10dc1ec895b0f7d233e2df855d0ba52316228860091030efc1e0825290df0f1c40587390ee6034c0a0c1410c3d21360e58a3e908b1f7430fc5bd0ba515f62b085d2843b1cac0e58740842b25cc2db85d3028315942ae8a248227036c02b811c80f301e43a5821d00f21e243c6870d0f0e1e2c3c2857d08b211dc0d5886f0a86044c30584d109921e6c2de89b70ba615642b085650f2a0a7c0a083110502187c06380d305461cb4093803b04221d9c10d821500ae268230fc2a903822592241c53506a610a20a0c7950ab21e2c24180c701aa033406982a30e5a0ae43b389f70f22050407182b703d207bc284c0070c561a8c35f86e9071a13bc1fb85ba89071e2c154840d082628940e085b907f20fdc18f87670a120ae44e5872c8227150c3c6870d0f16120c3cd85bd136e174c2ac85610aca1e5414f8317062a0a0442280c701aa033406982a30e5a0ae43b38853041608443c881e903d6012421b800702261874170861e908b1e2c1548413144a070418f87670432142214fc5bd05a6227414f82b5056617cc04e80d304ce0aa4511841289071e2c1748317062a0a04463879112a6034c39682b90ece22f442982a486ef15442ff436f81a60a9a03cc45900f208742be89bb06de1ca43a980d3081a16dc2e9845901a60aa40e08413063e0c943af85590a1e0c8420683f707f216e400d87550b92120c426855d144a0e344e686b90d6e14d437f87030ec2188434c883b12ee001c1ad81f312fe0424159851b02b2161c171436f86de1f8439a87150f96034c440886f046a2784499824e86df11641b783d507a61ce406982a9081a104c0e085b707ea0fe41fb831f064a174c3fb87ff0ab2143c1bb84c781c610ca1bbc3250ffe0c841e3892502121dcc1ad853512ee200a1b7c45906de0a5c440870b0e261c5c383886f01a6150c209832114490dbe22c836f0e260dda1b7c45906de1ccc06982a9081a104c0e085b7064a174c3eb855911d10dbe4378a211412182c46240798b9226ec4ea857d043a116403c87e10e2a1f2c3a9836f05260a6c44e8a2686df1f843e5886f0e2a08d44f084591442093c2ac856d0382174c49087e880f326ec2be821d00f1050608f842b00760d1410885a906cd044e15a85f301c616941b7407988b217244ea8079006a1c4c38c80330e1221bc2a1823502260a0414b870b108a1c9c30582e90592050408f84c70c0121160198717006a16f44db85d310a6159438e8a25086e21e2089c71908b21c24389886f0a8600cc38b80350b92275450e811d023e0ae426884370e16211438e82e912961c9c19085bd136e27dc2e940798b922754089848300f21d9430582e9062e0a6c467407988b21d542e4848313aa16f44db85d30aba159403c8281052e0a4c14d8749013627dc512875b018e0a8c21b80f506df290c108407988b216f42e985610ebe15643a88a3506de01e40ee80290a1928d63a88a3500da003251ac75106dd2896154840d0392070c1fc83f710a927de4298283051616942f889c9892a124c43d429f8b7a0b4c44e82b50be626a404e858b02c60224322863f0d461bfc35f8651071a0fdc249840d019a03ca089c5c913aa044c14d829f0c160ba44e488cf85d2182c46789f6853f044c14b828108b20a7c1eb83d5078e0f4c4058773136e214c3fb84370856038c15b81e503de2816298880290a70fd44a58953064e03341518211041601241ad81eb083e03c4420c84101110a7e14d8293052e17244ea84591412026c44e812f146e0b2418d839d063a1f7411d859f03f616f42e985610fae143c298853e822717244ea89e508b2044c3e7880b0b7a174c2ac85610ffe27841b74113943a11c42e489d508b2282414f88450622134c26884c9057228843b687dd0b7a174c2b087d70226050c164824111d1044e2b2855d0b7a1f3418e85c90296094c12b812f0462070404d82a9140a0354066803b02260834108842b03d216943e980070be2124c4294a2190de08d44f08252853f0a7c44e4a0988b215642e985b70b7a102c3ee832510de15b441749bb8afa087422c87b50f761c443db874f10de08d44f089bb04aa15642b685d30f8616d419284fa93771c443da81c1055224043e18325124f277c205457d843a11642e489bb141215f43c98789131e1e5449384410e5a034c1548973082607042db83f5063e174c3c885590a1e28843c4870d0a6a0d4c1f08429090e12f2510c767009624940718919142f0d1421749cb86421e2c29a879712ee))) (q (q (ReplayFast.packedGroup 6 0x9442ac88490afe161c13f81f90fb121262d685ab01521a123dac11702da01e43da484580aa087a3dac61306220afc374800b0faa1ccc06f846301a6054c0a6892d081a01bc09781c1013608c42db82510ab225ea374c9ad0f6918662de897a8c27186444e411782da01e408b87cf07a20f5442284dd09b2182c21d843710161fdc42986e905a60c4408c86128dd31dcc1fa85bd0b760f4c1e383d705660ad441f89a90be607940f488030926160c295854109e213bc37486e50d461bfc31586b91092226e233838c90a70f541e8884509b2137421d87e10c16202c2de84370fee1f3c15c89ad06220b4c15982b5135217cc0f284190b0e088410f88030a6a00ec3ff832506c921161ea83d70b92211415c877310a60c5c302860e90a70f4c1eb82d3109b0acc41f81e51409211618c831105d2183a1cec5870be5045e0b6807911360c5c18882b9073a182c08b44ed85c20ad40b189a8822f045c4d0800b0fba1db44ad884d0552031c0a6812f013608c412881e309e216f43b6897d05c2096415480cd01aa031c3e680fd054a05cc2e985650aba13b44f7840b0b720fdc1c686b90d7e1bfc35186210d06001c322c22f143513b63b687cd00160e441ab89f707e2019c3e9843709b2047c24380e30be2259415b41738b7a117c23385d1080a133427685ba822f156408b8853108a119c22f855910a61f343ee876d0b7a23b40b980c701aa0334151840502a605342dd8245025e026c12c897d05c21334276c4ed01120a2c051821089db191431f86a30dfe1afc310838d09da001a0b9c8530fba1f341cd831d0ab20aa40e081c90386236412282c9025e026c12c897d05c213341ec817309b2121c25885f10afe09fc0f282b711d3038c21741738f9a10ec21b87cb0fa60fd40b98890899b16ac2d98583051621ea0b9c3e506b2022420f863f01de188a08bc559134e045c0638119021e0f6426681730fba187c233845f11d20aa4153831d0f9a1f743b681c30396173c21587d30b560fd42c385830b760e3427786b90dfe1b924b7c463131d045e03789a7022e02e21cec16d11360c4415c831701fa01e44e585e7073a268418d831d0faa1db4231895b131e21343eb82a9018e03540a6812f013609641188505139a0d5c29981fd0fb209fc0f785f9056e082c071828b086628a43e9439d92de05cc3ea876d08c617241c8839d0af20c6c2ac897b0b6a16dc4b980c702a60534122824d025e026c28589cd0a6607f43ec827f13c707bc2bf851a939b1f2c29f83e10b3612f4243860492f7118c2e9496f8b92269c063897b07220e743ea857908c60aa40e0896e939705b444d83170b92183a4bec2b30be625960f2857f04fd21360e0884c92b701bc4d3893504ad24861928360913701e444d816c917f046426d489b92b62272059c0b3113522b623185d68f6b16844f088ac8c3301bc49081530056037a267c01b040f001c0e986190e0219a20b9c9e1139505b63a78207057a1cc406987110f6a01e40b6896513c222fc059817f0f6a1eec38889e101a60aa40e0817304aa08c442382a10f82118c4b984c5082616dc1f0831f0afa1edc26787c282e702cc38887bb0f6a08fc16481690266026c0b982910f86072c3b548bf8e221eec3da8153029e04bc09980df005600b415488bf04aa08c411a809b074202dc1e248bf82661c443dd87b5047e05cc3e181cb0ed60a6445f49658e62034c38887bb0f6a01e415481c10b4215644f0824f115a08c442387c11203118c47dc9e312e522b646c8153029e093c099855301be0e8400f8515876a02e20b6c73101a61c443dd87b500f222b4137816d013601bc059829902a6053c3b58133058a037c154802b0a2922b61698731115a05fc06982b312fe0aa40f2820512fa1daa456c73105a6034c38887bb0f721ed403c896105660ad415480e901ce0704490807700de212c3e485bd0be626a424388ad08c609aa456c5d30ab209441628235115909ae13381b708be119c24b86d90dae1bfc38186210cee1adc003838d039216340fb4207840e1ed43dd871112ca27843dc89cd02fe237c059819708c6026c13588b5131e253c1ef87c311f624042ac8254939b1c443da8079139725ec0a949c381c6079415b49bb800e13bc31586a30dd126be066885a92cb1c443dd87b512ca237c0d0819708c6026c11882c90276093c480898f0f85268647489e11416053a4b2c7110f761ed403c89a110a725940e088530551268638887b500f223a24b2c9e111b3053c46c824e91d325ec4d34853818e184e4f08152840f081c03c826f0e221eec3da816d013601bc0598299134e053c3b580c702660b1415481c10a2b072c12a87c302e715d42b683a082db05b40b989e1029d081e10387110f76172428a81a50342212c309484992a603bc06a80068a2b081c38887bb00f217244ad884b0c21081e4b282d30e221eec103817f135e237a103c9650a2a1dac16987110f761ee403c884905660ad44ad884b0f9226dc4d4848709b610ec21b87b70f7e23a410388529093259428a876b05a61c443dd87b900f21f0441f82b312b61f140f2884b0f9216f44d485f30916123424885d30f7e15142b285a30ac2289426287c301aa212448b87b692cb118c46f87c10a2a1dac16987110f7601e415982b512b6212c3e489a9090e136c26e843b086e) (ReplayFast.packedGroup 6 0xd32429c50b0a0e0eec1a0485182e203ea427c06f049d1f76142855d10f51f6e43386e08fb316542ab46a38d46216a3ebc29705720c423eac2c50616094a3e9c245048600c23e8c05501711f3e149829b113a026c09782c88f9b1d240e5875e8f971fcc11a879f80161c223c3c9a30c4619a44a6856703a51db63dd82350ea3002c4fa401d88720072006c71f00191cce39287508e371c1c39947058e1e1c12384c71b0fa11c0e38e87028e031c8c38046ff8e121bfa37cc7210df11bce39386f28ddb1c2c37646e98e1a1ba2373c7150dcd1c4e01683408c3b0f4c30e43a18e320e82351c7170d450c7601c831c83ff00dc0ff435587a60d521a8c3d306a10d4e1e983528dbf1c6436f434d87960d321a5c3cb06950d261e5834887431c4c1d0400b80160e82006c7d500191d463ed800c8e671ccc00647058f3e0032381c7d300191c063ec800c8dff1d4400646f98fae0032379c7dd00191bb63b6800c8dd31e1c00646e78f96003236fc7cf00191a8e3e6800c87370e6c006431d863a00321c8c39100190c6e18d800c8c571a8c31546a18d461a8234bc6a30d2d1a2e351868a8cf71a8c33d46738d4619ca333c6a30ccd1976351865c8cab1a8c32a46378d4618da1c6c6df0719022636f8088800f1b7c00346d18dbe1b4231ac6df0c691b7636f86dc8c4b1be4312466f8df219ba321c6ff0c85100637f84008cef1bfc33b466d8dfe19b2328c6ff0ca1192e37f864a8d5f1bfc357463f8e0618fa372c70311a11b8e38186e88dab1c0c37646cd8e061b32353c7030d4d1a3e381868e8c931c0c324463b8e0218ea364c7010de5195e38086568d7b1c0436a45c78e0a171a277c6e709dd190e37284ee8c7f1b8c27744018d9210021c6c6bd0719022632180888c7718ec04446298c7e0222003c629000d189631280068c5718ac0034849864225da3dac39b13e5109e1448a30803b007421346bf8016246a35bc8a111291a0e23d89288c7b14d44eb46218ade247230ec31d11dd164e1e7859289370f3424d4497879a125a24cc3cd09310fa61e483e88c270f44516434186360d02033c03300cd0196019806487e30f441f843f387a20fca1f7c3d107dd03ee01a80fa81ef00d407b41ff84e607fa2cec3d70b3907ee01b81fa8b3f00dc0ff44af87aa12ba19fc31b067d15f61eb859e89630f5425844ad87aa12b21aac31d06a90d4618e835083fb00dc0fe4353863a0d4a07cc03501f114f613b89b08a130f5447244ed806a21d2241c587053f138c28d416d88661fda0a0c96d0bad045e08b8757022e05040b687550e52034c1548483053e0afc3a483110392070c169889d05660ad404e8896853f045c3b284ed0b7a05b40a0872901a60aa40e087550b92142430f840d082615f42ac85650aba0fd41fb831f0ebe0a7c1c6850f062e1adc29a860f0e061d8425986d70b0e125c2f84509840213b406982a9054e1d5423185d10f6a0b7c10085bd0eaa2364424875f0afe160c2c385ef10de1d8435b85350e0618f404488530ea613344b8875a899b0fd4075841c89071ca406982a903821d444ff82e90c160c443ae82bf08c625cc29e84130b6e0fd42208753063e15f44bd875b07c21d7c2ac84bd0a1e121c2414141822e05b403c81410d0505ce1a78978828316f407e875509da22f43a4814101aa03340b989b70c3e0a8c2b2855d0ac2142431082df0b76102c4f789f7113607bc0f489ba82e7033406a875502e60a9447681c30aba001c428886e82e7033406a82a302e60a0c0f5820a828313b43aa8215054e0aa43ae8141038607243aa85bd08be119c2e8884f05be13341ec861d000e1afc2c185870c251afe2f885ad090e080c26c82b7086e03bc3ad461d8c56187435187030d7e18f443780890b060a2c2d6484f8b7a17cc41f85830c27184c427886e917b0ae418882d3113a0acc15a805d03ca038c10f89350239226e15b820b041a03cc05086b98ca6190632080888d07045c0b680fd0eaa1d944ff82e90c160c443ae82b908c61d244b7821501aa033434186b90b9a0a9445e89ea8d73118c2db840b132a0a0c35c8a3102ca056c25f46b98b7e0acc41f81e9000e18ac35186bf0dfa26942c983df0b551a0e3aa8215019a03544b784630eca175c2e982a30aca15742848621081627bc1f0894f097a056c2438a31139e16c2310c5b907ee0e3435c86bf0dfe1a8c3108683000e07a40df8263045d1426159883f03d2142210ac463042921be22f889a8c271b9431082a90392070c0e5800709de16861fc85ba84d7029c2d84117822e05b403c861307aa0f441e3873901a60aa42d087fb09ba182c40585bd09da259415f886f06220b4c4b082b3056a26a42f980e704d5259630981170e7205b403c80d3078e0aa42d087fb07aa0f4426e860b101613b40e087cf0b9208043da82df13c225924bec0eb056d259610083c707320e3c0a982570ab215e406f802d1092161c401895b8a6a142a2d0c1c10f9e25cc2db897b0ab2168247cc1f904fd236647c85b909ee24ba429c3e5008e16cc052897e8f6b034c2de82b3056a17cc4d48961036e039c133858703ee09ac33a84130e06006c374c61d000d184e3da811702da01e430983170622182c15f820100f205b408b86130dd2002c3e687330fba037c06984ed02a60534154806f025e070404d82590462)) (q (ReplayFast.packedGroup 6 0xada5d8c96d0ba52ebe0e580c905512eb62df855f0ba92eae20785b909f52ea627c8a9507ee103a12dc86105520b3c06680d50d221a4c3118681144e07a427381bf0416096c1174ba783ca087a5d2c3e109792b7e2728ade914f0ae414b88a69747122435a4ba18b360bac2ff416b824e05ac0914b9f84be131425f80a902ca18a25cec1c70c452e6e0d3819901352e6605080a30b652e5e00a833496cb2d942ea4b9581de0d1c31181bb0a392e4e051809f09852e461a3841a9153118c4548972971f1b5c24c4b8d81d6042c0ad896097170624085484183d62102102c20502112e260bc80f6942f038c50b4b87894210a25c2c18b1707118c25f4b818abe071442a4b7f81d60d1c4de4b7d82122dee06580d10dc52de6065810896ef0b641594b6d96da0bf25bac56510f52dce22e85c10bad2dc62eb85d5075e2dbe22e894c96db0acc10182a496d70bf41818b1f05aa063443d4b69850e06341814b67891e122443d4b658b6a13ea4fdc56113f52d8e5a784fa96c3072c2804b5f8396082a5aec55d16b91f7614287dd10f62d762df85d496b7162c2c1887a96b30fd4069897296af007c015822496ab0f8446b4b538b1216c25a8c34706cd255e2c38956969f16d42e94b4d8772178a5a5c3e109852d2625c85b0968f0e742da8518968b169c46c85c30be52d0e18085f7117606140c6858b0b06171443d89b111b20ebc25e4b41868e147a596cb2d0a092cee2e18b3a967f0fd420d4b3d85b60a141804a358ab628d259dc5c510f52ce6191836095072a0c4ac4b3781c610aa59ac03b0502087a599c5b90a312cc62e285f091b30f9c46c4b2f850216c24f7c45b08c227ba596c02f06812cae2db8afe9653069c14e8318964f29ac1674b2581a625a2591c3b90a1d25961448964964307744214b1f85ae061417f4b1d856e0acc31281611637194c0794b1987ea0fe428e8b178dc62c563568348962709cc11c4b11839e0aa2587c2d905692c361a48b0b8d5e2532434c51b0a3207b443483489613149c298853703f52c1e19886a70c612c162cc85fe960707bc1074b0185b217d257fc48d0be1282e20d8a0b0be12bf62098a25064221ea57dc32515f313ec2dc840a95ef117c2eb4af587ce062445a4af38a9616ea43ec5b30b5a0f9c1ef887c95e313741ba84da95df1f9c1a7881895db0a6c42e4aeb87f2103a574c15902c612fa573c26704c2082a572c5930b612b8e27284fa95c324940ac8938954f268c5534a9d85062a7256fc94d09ce188a56ec463136d2b6e3728a8d148221ea56cc4e51446160c141822d0a9d2b5e19781cd12812b561fb840a95a70a1c568c18706052b3e0c180e902152b360258364959706ec2dd4ac98b0617ca35dc6bb08d12b1e0258366958b119c561c5650ba52b0605385b2957f0f241e684bc957b04041064abb92720434209803f06652ae61e483cf0b552a262738a88956f15642e8893b0a192ad6299850695671e2c43d4ab18b021462557ca6110a92ab60f4820a95570acc44a82b49553268c1088aa78cd20752552c1870c512a8e01f81cd04212a860388030953f08440db820e953b16142d64a9b8382084251fca27147e2a662b186e481cb032c0728106952f1bd42c94a958ac6156c27c89890c560fe4065840e8d8316b42d982670d820fa2549c80700161cca3cfc7f30f3d2a461408316951f1e0c2bb856f11c92a3617082df12b12a2e0f482b70202083a544c1c509f92a1e0c18a8582c2041a541c68f05a12a061f385b0936316cc4d883e712b1297e5308a5e94ff082c009820e94fb1b8c31189590b0a253253dc45b097d29e6304860d1051220e44187c894ef0f241e785b094eb0e9c1d2841294e71bec2c94a718d520cca537c18b14d129b6141826504d2082c27c85ac94d7001c34a4a6987920f342614a67875a104a532c8090c121ee2531c3df08c212f2530c40d0756103a52fc6270d9e11aa365ca4f0c76190436586db092e0fd4448840d075611aa52ec5f514b7293c24b49f38a6627ca52cc79b105e295e2b985e294ab1b8c36b849694a70a1c0c3830094a306040b18106949f0fdc222840c949b0fdc22d848b089d292e31d89590d4a1b8c1fc840d081e0eac1994a4982b605742fa4a478cbe0652521c3cf079a17c24d8c5b30b5a0f7c4d84a418b1617ca51fca270a020cac3724a3b86e6141a51bc31f006128ce3b98a32946b158c4a64a3380161bb2518c2d3062128b62c385f09453130c2d385f6944f156c27284fc944b0fdc22d840c9447160c2ad85ac94430cdc5194a1d8ad6178a3a8c7bb0ea1286e00586fe94170d142bf852685bb0b6c16e862891cb1e944724a098aa21672502c18b0eb927de293852d04f615f24f9c34f122e149c13d81fa93df033406a885493d70c9427f49e188b611844c449d78afe16b24d7c1c3039226ba4e6c3d909b9272e1f183db12f126c62c186e4935b16cc2d885590afe1414293831f134b0d141b049a18c521abc1a5499583de138c28e498f864a25024bcc48b092221ea4bbc045031204324b2c04b042124a60868107008a25aa48ec3f901ce031248dc00b0dd12466145821091df0fe420648e580161c1246cc3df10f523462438345085522f614483009143012c48c489583d6225244dc487097d225e36d8496912b07a44b54875864e104a437c3cb10d2) (ReplayFast.packedGroup 6 0x17dc401841d0b1603c407788d9097a11643d282b303ca14ac29a85370ffe1f844c183c709fa13ec0e3832881331a5c167409781320e6410988d7101603dc07d809704720b2204bc16d05720e5c04b81370dbe068c0894239847231a40b640fb82da0ae438c8807072e025c1e883d501f6214409b8c6703461fec188828107a60f541eb85310852200c21c8587132e1f8207dc16d07a6026404b839907aa0b2407d8429047204443eb40f7812e03dc46b880b0e32201c1e883d5071e31cc3fb87390ff6123426687f298e7319c3ab4c6d8c561aca589c1a30fad084e636816d0732084c5898c6998d21f5a109c16d05720f4c1cb8099012e0f5c164859f026e149c0d1821298db079439c8c6d12fa1fda636c3d3012e0f5407b84328ee70324067862a8e331c64405877311ae1eea38cc5e70b9231b430787730f7605b438c87a50f1a1d5c14b81ab18e531ee14b811698db1e942de87f30eae31b43b987bb02da1c643c68297022e0c4c0bf81ab05a61fec2f9897b0b4622d2636c5bd0ee61eec0b6871905721ce406987570f1a2b1414b811702fe06ac08387fb01d225ec57a8a2511fb157453b48ed800e19c40e8477391da0b2c3d2416d82da1dca032c065043d23b63d288fd10160b643d288fd101616f40b68773073a200c47682b30ac207943ff85350a5523f647e8285051a0a941538c6d002e0f1c17f82b5056602ec0ac885b836e216a60ac565182923f663682fc84b715942ec416d84b605b43dd82890f4a0b2c5db88fd18da202a631c07102a105b612d820107a60f5463f88d71006202c0f785870b7a0adc2f8851f01c610640b64bbf8386215246bc3d507ae0ba4302425b84b61e921c7c3d307aa10ca12dc80704b61e3452b8459071e1eec5df860d0ff60f5c1ea8c651016318c40181ef107e161c17082df0a3616d42dc84e9145a122c46c88d70b6230dc1d6840b0fe5318e1eb820107a6026463e4bbf900e2efc12dc7f3071e1ffc0e5825a977f318c2ef484d819a0a9a1c7c807109a1fec1c7880b0c0e2efa1c7c289072e0e641c782d918f60c0439c817f0f1a286c23c86df190f01c406d8152909b0a241e3884d10160b642638adb0fed213663683d307ae2132642c5b71459320e609894c9903139c0df4c7f87a602641eb8c7d83f614c263dc4c712c21fda636c3d507ae31b263cc5b50a3531de02786330c5131d60c68866984b075c6124417882e1472639c1170fe5131e1e983d5098e0ad2638c1cb041931be05d82b698db0b4c3024c6b81ce0ada634c39707320e3c0d18a1a98cf18340d5847909b9319617486090c05318e2b9878c97cb2ca444e8be498c30f842d54c5f9022034c3a04bff83de2ffa573c82b03961eba54bc5ad0dc6289c5738a9698bb01e43de4c5b85962b7262ccb250e7d26ce4d985f498af03343714c55934618ba629c6150bbd1b0e37186c307d13146129824f0ab2070427e4c4f905625a43d74c4d85121da2625c2890ef13126180818b05fa311e459872e988b0e743d74c438ac21402620c5df077e178261fc049130130f600486e69753034c5888ba9055130ee0688ad69873032c4774c3785160a0c4bc4c358b46162c26284bd031225e2619c5c5091617c42d184bc98631a4c1664c2f85ca0b22616c4790bc130ae586851898530c945d54c278266053a612c07104ad308e2fa82690be130864c48c1f8d2e0b3260ec027029505de118824e815f00cc18c831504de02bc0bb4c1b85b220ba60cc2cb0549305e2b38c1588ca1762609c1c90386188a608c6370d65303e0ac81eb0cbf197c0c84c0d83de0ada605c2f5121d30260998456980f0ae402e811c968b0f245a24b8b808a2e2a5a1c04713012476065891c8a570f4c1eb852a95b712345a147dd851a1f7253bca4315b51b0653b86c08d970f34365487d94ee21f258cc5b9163129f61e78a7c97470fec5d14b9f94d22e7a4e5c3cd13952d6e1e78b5a91b30f2446c4b67879a2d9a4e4c3cd139125e61e68978961b0f345864bd3901221ea482c75510f51afe48286be96a70a0c5a94af78b822bda422c299108929e629c8bd2949b1714526488394f2220a48dc78d1235187601c861c86ab00e41aa435380720d4a602c153180701c43794c019016002c3794a598596296441a4ab187ee0fe431586b313120d245584bff8512082a5fec45908152fee071817f024127ae27189ea97f315bc2ef4bf787c20d825fac56f0bc92cce1a38b33083d2fce2b98256908b075c4224bf188660db42164b0d891a122c58649058a7224125f7c5370a512fb629c850497d714d42964be98ad6177a431c5b910c6142a5d4c1c717510d4601c835097cf0a7402a822897cb0c4c18a829517352f8e1f1818d09892f861f184c297bf138c4af4bdd975a2dc2194c323065221525edc48d117616dc20d4bd98b7a17c25e6c39517992f5e1108021044d2f560eb822885b70b6c2c885f297a7016c0ed822897a30ed41f94bcf8b7a0e725e6c39f08fd2f2e2b088ec979311642f04bc78afe14aa5e2cb9b06212f0e5468959092217d25e0c56112f52efe1eb83d50bf92ef603381249777048400f812497730884057822494371d5c50d4bb78596240e14482fc82d305a4481452f8a6e0d3c297497388c625cc5d885b7156e22b25dac57311a925461e18950976700d42194205840a)))) (q (q (q (ReplayFast.packedGroup 6 0x22ec2e185c514c61b926b0c3250a02337c27f83af08b616d427284e7056625342f982670cee07da6afc2b3056a03bc4204b0b97b622ec1e5834b0b86171458586ad08c21b92669c07119a5357612c81fa9ab70cbc27f4d598602082c1088185031a07ac3148633009e004456b4cbd80e2054c0a5803108a632f26abc153049a178a6aac6e307f20ad405d840c9aa71e5419287889aa316ec2f5851a9a9f12343ba82d905662f6c6a6c5170bed352e6a5843911d61dda6a5c8eb0edd3526318804e95430cec0ee8aa09a8f146c2da8a2c9a77185469d4d4598b61cca6a1c7ed18b61f8a6a0c0db13e934fe06389529a7b00cc0914d3b911e31962f08c4118ca177a69bc1610839347669b8d1d19a9345668a881299f333e43a54d3987ea1ad44a54d379a3e1d6267cccdd19f13486690880c9a0b04bc6824d358152130a699c7b119c62b7268dcd1b098534c6359834894f7122c53d45098a1212bc228814c9a5f0ff405d841e9a5b06dc28e4d2b8532026a694c3330815343e2468d0e9a4b036c0064d239a463492693c05701b6348c08e8d25832e026a642cc850839348e02e81a1023934863d48c5b103d347e3a68c5b0ec532c60cb8cb09a3b336406d8c5b0e0933ae1ea8cea9a3702a41804d19896e0bfa68bc47318e5343e56e84631a1d3456418871915b9344e11a85569a23029c4c94d0f9352343617b84be9a1733843bf8add0ee9342659d85ba9a0f2bfc28985ba9a0b065c0a54d0398a61d42680c09f0cbd33fe23d8c0099fb0d1c3a94adb85122b6a67dc8f7102533e63a687550eb21d4c4f7875e99ef11cc0a64cf581b61c12679c0bb0c8d33c622c846319ce1f1a677c4bf02da116c3724ced8b862bcc57f4bdb891a2cfa4d0c3cb13412c2e24688bb17b6252c25e85c30b8a0d2c1d28b0a99d71d6456e876299d31164673c6150bc13396038870899c722c43c14ce18ed20b2c3bf49ef8396263e19284ff19be263c27284e713dd337e19289271279337630a888e98a715ac6294cdb830a12fa5fecbfd0bc5336606d873299af036c3814cd581b61c22669c153006211ec19f4cd1838e1b8a212c345084a0d9c667c03b023933361b288e100993306660860098230d841b4834d18220132495c92b041d332e005871a999312842164cc781b6014c0d0811e998b05fc4a74cc38c0e223a660c4ab013532fe1a080770772054a65ec3b908f932ee0ee850c997306b40ce809a996f015c550c0db154122be0ec88ae874f14d421c834f00c60e9c1be4cb58242049c07a805d013532ce16a828505f932c60d0809a8fb308d43ec4caf8f6a302245cc74911721d9a656c7930ade31ca655c75f0f2a11cc2b78c68995315fc64f4ca78b361872652c5730a1918b631681909947273c2d74ca181b6014c0934c9f8512265a5e3c1e5068a2f1a64ec5e11882177c3b286df8dbe1e6a459c8b30e61326e2bb839988f60e6264cc4a70c012e1e21a8b86992f03f462f82a68c3b14c430e8528992b16542984c938f7a0b2c40a48d181c62342648c2c9047e178a647c56b0a1932360998c72991711cc2f04c898c16231a63fc34d06c12e1e1a78b8698fb002c3814c7380160032634c00b0df1319e447879298cb15ac239891a97cb223c3cb4bc580161c025cdc2cb054d2e264b4882294330f4c1534a07806a00e421749c7901e11e43ac498b905211e43b2495d8bc215bc239879e91af1fb44478788917311cc2b78a32916f0704405489d902a223c3c7486594321d9a425cb890851211e26284450935202e2ac8506900f0a241814097812e2f92057c097015d200e04b89c68fff025c5e24169812e05a23fdc0971735002e04b800a8fef025c4ae47cf812e1f3a059c09701651fce04b884a8fc3025c45b47bb812e281a3d2c09710c91e3604b88b88eaf025c44e409b812e026a39cc097108d1c6641882cb0f891b7e239856f180114ae03b824f1102131e015815288d722c43c243d78aea077419e850e87ab1d8c165874e87a7262c41a422781a6250a05bca1d13ed02c605880b7044d0f4624e83c788e230221d3c33b06350e6630a85e4872f206c2b9879082db12fc1d384c281ef196409540978f4a025c3dd80f705a605b416c880a86530a34568416d87aa0f5c30240f781ee131c3fb40f78e321fcc04b87bb100e0f1c1fa80f706520354066875702da102c22c878d14ae1ffc1cb82a3144e13fc28085b509ce15641d7862b0c4617944a689e1088a1fec2fa860710150e5e22c80c705fe05fc0a980710dbd05b619484090eae034c39c80d5018e1e3418f80970f761c64403816d078e0ad407883970ffe076452b857308f2143c31e87fb0a72200c3f08be311e50e5e15a80f101c60c7c0b683d3078e0f4419287e100c60dec46d85370ff6200c479818d071f0a34180432987ea1c6404b87bb100e05b41e983c707a21034530840f08b20c7c3c68a570ffe0c9419787e105520ad44b084f7038e13e407880ef0e7216ec312806308921b3c1bd846b0a6e23c447988028473028c2d84213944e13fc4f084e70c5503de16983d507ae03dc302880a826f0634089c28d060503de04b82d90f75025e38c880707aa0f5c04b8c651015025e04b80f70fee0b4c26340fb90e616b207bc719100e0f541e88c73012e0b4c38c880702da1fec45d848d11ee16d42db85c30b8a) (ReplayFast.packedGroup 6 0x7c40f9834d0c52239c4c0466f96ee2c3c16c820109e215cc60881b718560a9c58f80d5019a03cc0e9866f0ca530ae15185e308b223bc574841301e6006c6aa864e98232ddc58782d90552035406685e308b22afc5748c2b01e6122c327865318ae07c4320818d06022d142624b8997121e3a466c48d056617dc59b851711992cde24682b30bee2cdc28b87c49713048c07e878505b22ddc60884390f121e1416c8b7718221e2c587820118a61e546a98d77038e073c5c44c538e96339c239847b18a6246a608c43d0f220d5c2468bdb1a9a2c2a5c4c4150f161e141008b890c2a17841f0845917c630425c4c1f5129226146b64afb884a026a493c1110236348c212c29102ed048e09187c10ef210944138cf10f55109609187ab02461de43c98425018e33745c4442582461de43e082d9101e20fc41282bb0ff210946b1882303960aa406a8b0f15f6038c40c88ab124d358e0918cdd0f25356e2468ba4936726cc15a4a1d923628743ca4d4f891a0b6458085c30b8a0acc41c85f70986099c46c4d198b7a0b644db8d191601352e19d850e9a8f161c6a34d4383ba27d2690cb5b167617ca68ec5f70bea162c5318b3a9a070fd41fc80f291df03344774cf98b762ddc0fa8b3a99e703d42154cf185b22eda5e3c1e919e52cde1598bdb178e17da56dca5708e611ec03881dd0c42002a2f6c1ef0a3e0adc1a28b368247048c3de876b0f72109407e8adb05c20b7c67c87c319e2344424585ed1a061e72687c1ef053d340e0e58969019a03544ef840b0b760cac56f4cf982461d3c3de8d0302d21e7256dc0fd15b6121c24689b50f7d2b6e3dc89a90f8e0acc15a81eb19ce11645748d1091d709741594123884a0b6409187490eb233e43b185bd08c6244c4d485f30eb623ac243848b09221d8456d8d7a9a1712346154cf9884a048c3a4875905b220fc587876101c633e41ab88ab11ee1d6a615c2d90bee0f3c68545e98b8617a46154d0b85b217d42fb85b70b8617141598ce704ce116425e84bf08160e9463a8988989f07346ad49b5936a0ad25fdca7f009d2b6e42c843082470b640918adb0ee21dd43bb848d1a9e2c2c58085c3056634e42fb826713c231d45a54afb85b22c3c07180f10242357c0bf828706012b6e09182bb084a2bec56d8d211a3a12344718bfb1af12bee16c8d7495b70b6409180fd15f634ec6b38c4f0f521e8c56d4cfb84ce0aca627c2d91a86206c3fe8ada95f70b641ab8d4b11ee23ac40e41238246342c091842505760b6458780e31a3a343c09041238576109457d8775161e038c67d8d630ede1bb406d812295f734ec15d82d9084a23ac57d8c4f056a038c4554c4f989e2c3c06380e30e02048e02c812295f734ec57d8d7098c7036c6314d7185b203f43d38811161e0acc4b481e91ae12bee69d80fd15f6359e16c87df0f421fa45b681cb1ab20bec6bc4aa180b22a82687c17f1179109668784250eb9343e212874f084a343c3a44c75830a31d2687c4251ace1d643b182d90b7a118c68789a90be61d6c2458491087235ee3a98be3142935e616c88bc9acf10946b34d73937e17ca6b3c2d91ace105421e835711ee1d626b3c75b087233e2212c4250f821de416c8d67104e2edc3d54d67884a1f043bc880f05b21fe43d582b5124e10e440c80f11ace208c0e5896901aa357c14388e70421249e3e0880f0ff21f9c3c9800d001e337441181cb064a25144b484ff019a16d45808927075e111456f4425884a1dac3ba8d730efe316c3b44d77914a35826b9c4250ed635cc16c877506ae10e43bb8d4f161535ce3ba876f19f6358e3bd87670dda01c4673845908f611cc66f8a330382188267dcce708f611cc6298a32884b33ec212879d05be0b843de87b901fa358c21c87bf091a33c4688c4bf1a2212f26b1c7bd0f721edc4f787c31ac605a63e385bd00f22b744bd846b0ab2350438889f503ba01c412a825702a6054411881689ac71ee43de87b713de1f0c681cce708f611cc6814cfb85b2109607e84250f721e743de883f19f60d5c21c87bf17b60d2c6b186ac99f70acc0f581e5107e1f1415a87bd0f721edc67d87c70b7a118c4bd89a90be62ba42a2857f139614c42628345187e264a67dc7b90f7a1edc4f787c319ba1e12212ccfb084a10e46b98d758fe22b6c4064d738872352a636cc6d0695352e1ab851101fa2c2c3d487f51a421e4466e8d4b1035109607e84250f4e2db415a82b3192607a469d881112d235c605d8647001e1c226a5c1cb051235626a1c1cb064a25a466f84ff019a0354230845b0b6a290c56f442599f610f415d8d4b084a1e843d885bd08c626a42f98be30916124450ac5bd158a2d6a212cd430566079468e88bd07c2327c0bf84251429352e07e8d4b0f421f7c15a82b31a761fa40e5896919ce356406680d508b20a1c57488409a9734ec57d4d158c4a193406b4afb8c2a177c62085e10ab232ac22c8afa99f734541ab84391a9623dc67d4d6f874a102a47bc8f71615352e6a5881c9a2b345441f88129a2b10f420a8d711ade20fc68a87ae9ae320fc40087af0fd627bc4154d6f81fa20fc40087eb0f2e0ad41598a5703d607a422c8d6d97c62ba44ac86291aaa194400080f29ad70cac4a58d69875e14026b3cce708f611cc6b34cf7826633da6b3cc5318e53596053865e9a6b029469a4d63891a)) (q (ReplayFast.packedGroup 6 0x19be00981b712d517a60418b450d720b645bb8b0f130219bc0c5873b11de2e2469d85e88cdf2d1433745e9957e1d0449d85e8966f020c6748b45157e0b645bb8b0f130207ac3148b3719ba2d1c4b480bb1082033c06a873a968f1d0462f88111872304c1544b378e5a1e3c4d7cc39182624b2493c5c5091617d246ec3ab1ad11ae62e2848b1a1a17d2091c017056a02ec35c4083810620a409188170f661f2441a846310120f4c42682a7054a22b44e08b1f0bb203542df85c1075a1ae43728b6b05aa0be447b89588247020c09187b2919b23344de416980922102091c123010605a43b2485b80c60ce401846b985fa0bfc15980a504ba216a0b4c79b0de6075c03886210222326c600412381061e043e488291012205c3b2879b02d220cc09188dd124e208435c86f313de2b6c41748dd96da2da41538b1f11b9249e41487650f362024379800f15b620bc0e589ef12d21fbc066834f1156038c15a82b705ae0bd442082111726121c214412381061f2441488171012048c410843d10720d5c35c8b6d16d20a9c46ec2a505aa26ba35cc7c90eca05a43cd880901fa1bcc0078adb105e072c4b480cd0d720bd410582af03d231b44de48cd8d5a0d2a35cc1cb1072357c1438d5882d31f243cd883f0de62b6c41781cb18162182091c0831052205c3cd880908721fbc4f78cdd105d020e04181230f82209c3fc80fd0f560b6416582b502d22dda1ccc587168d0cfe0e082a48247020c19f875d0106048c3c980631a4a00340eb80710c4200c419c8c73026611cc0a8433f8106048c3ae87931a4a003402b81d715b601c4018833f07760e620b4c2fd05fe097405281590cbd020e04181690f7a205468c821385961e9a0b4c083024605a435c88cd11ba0b646758c5b161e1c946a280e300ae036c03881d7198e084c65e48cd919a34ca35cc6b902d31e743e385bd0e9e25ec0b485610f851ae635c88dd81fa1ec423188dc8d73347c4668d450012015c06d807103ae249c68f88cd0d723512466cc5b0f311ae60eb8cbc86e701341b44111826611cc63140838246044404187bd05b20ad407187590f1e1c2466a800900ae075c0388cc7023e084e0bf81970602026c140817681070dcc3ce83730222020c16f82e102461e1466e89f519d2075c02b874f01b601c401886210f7203f4688848704260ce43a8867b826611cc22b421381b61edc66286b881071ee4091820101fa0acc15a8083091a2f6c45d80f10bee233459b85170b86099c3db87c51a2214d44f087c30cf635840db81f681070ad407182b301fa1efc3c282130f0a1ee42e48cdd0f8624ec04180cd07f223bc57582a9054e13dc2dd85c3059e1a5c4f04213836e07cc10987c511561eda46ecb8911b92c2e5c482a701aa2c2a1b9c0fd06e62e2467488dd85b226045a288dc8cdf0c0433784c491bb0acc46e82b4968b124466d46b980ae075c669466f84ba2d122f4c08301e607c435c437385b2044409180fd161e038c1b98b890f221d6c33785e919ae1c0c585805703ae01c422c811f0c4205440bf81330602002c140895497130b6461e848d1a9e20e40c68d1c86e7105409180fd06e619bc2f48ce916170b6461e8b77161e23bc57480f30106194c0f886411303063418088f7815213122f4c0d51a9a0aa21b9c415161e038c16c8c3d16ee0444091820101fa0dcc1ab88f70f2a22ac3cb84e303e624ec04180cd07f203b45308cf90b7606342f48d1a9277035458848f7882a2ddc0f282d9187a2c3c48b874b0f2e31940f98ce70bb61164477808317da035449d437385b230f45bb8b0f18a61e546a9878915d635dc0e7898082230dcc3d383730f3a0dcc088843d06ae23dc3d4411186e61d3421c83730f420b6461e8b890246080466e87ad064a35dc0e0870500ae036c6698111161523de16c88f697130dcc3c148dd987a237420685b71a0617cc32982670c81237661e80bb01e6193c32986490c82035c13380191ae50dce0918b8911ba1ef45878b7701c607943ac8cd50e12015c0eb807115b600c43108b0b08720dcc19c8d4f0f3e05fc67b4b0b83ae015c0388031001230ac66948dd9712048c07e88dd0f722c2c21e87bf00c612345ed88e30e9e233407882df1a2211644fa81d701b601c463180310c4204cc19c875096171ee4091820101fa105421c87b7042633743e18325038e073c57580070dc6020c33c82b5056e0b7c54681f707c623841b48517014216c2575c0cd15d5020e31586250dc6194c079808300fa2ba45e185c313c1084e3dc82a901aa033466e87c3064a084c66f48dd8246237421e835705b22e2407e8b77187a079465b8cf10552353458583738eb6335c1b94cf196ee079416c8c3d06ae031c06a83731617353c5858839031a23ca1b9c0630eb61c0c0eb8071006218841b98339044a31f408d8cf6996f342c3374c2b8236348c19f829112a9237621c84151712048c07e8b0f16ee038c0f2866f1856353465b875311ba036c3734cb783822ddc58780fd19e203341fc840f063e0c943af8cb70df1353600781cf0df133c616c8c3d130130ae16c8c3d16ee079458780e30872105415480c701aa033461588dc987b0f3c1e685f691bb1d4c61e86e700ae075c669811b11ba348a615c0fd130130460eb822293030b644c08491030a2d2a4c0c0f30c9e194c32886e30d62) (ReplayFast.packedGroup 6 0x358468181f7000a06dc0de80f31ad63422473ca2911620b6439488e70e59198603f858b032217cc2d686610b8a2a6266ecd73043b35242d941e78512080451484b305b222c46b88c3d060205fc6b98d491a0216c42d982110afe156410e8d6303ce33746ba847914ae321c37c4d7599ba3114689c47508de344c50d4cdd99ba1d2a6b1c74d0f0611e46b1421d8e5e1ca4396835f043935ce0ac82b4865b0cb42094d7183d60aca0afc15f056935b60b182b49ad30fdc2274d618b0e35826b3c535115d18b661e8587073a16c42d685f70b8617141d480a702ba18b232fc2ff05fa029432f41238546048a558c3f51561315e06a8c5682e714dc0b94d6587660ed42f24d21987a348252fc5bd14bd33be5348cee999310dc6644d498792359268ec88f1a39349e0048d2691730efc45c4173887205ca603c1cb121d276629a89d894ab11cc52b4273835a301a0fdc27303f5239e23c830102fe29520f3c289060230f451484b303962d7c4c388e7055224ec06681e7149216d42e284ff147e0c946a44d6399ea343266ec4790bc533664c185b2943b28745b48794988b1d7c587ca570e9527362d685b107520fa2458ca290966311440288b1139a034c16c838f14a3297c2fa8a5119b9273662287b0916331144e68a2905e61d143d88d6311620f540d28cd9161e207c399805703ae01c40188153153f0c7c54f4b0f99b2069421b873300ae2c3c071811e9ac70b644028cf9961e0bfc1538cf9054935861ce85f70732171415a8419092d31166228d598596303e16c8c0e9a9f0a4404d4d118a6a141a622c5bd139a344416c8a43135217cc562857f0b06162c1c78d4f0196034462289c90f5235640f282b29ab3080429788770f421eb41928561128a13ec476c4e711d9353e5288a4f10f50e3e0c3838e9a230b64688872e981f16f460785f29a2328a42de85f30afe1d343c181a519ea343422c847108ee174c47285591a25303e68885d4939b28a425989cd1a9e1dfc402828905b20c0460780d30302061c66e8a5f8b86171452f4cdd8be617d42c586ca981f1dfc4028a2905b2240c1448301096633742e185c514be0a8c10888e7181d079e680819103ce188c3314a5f8b6e297a66eca2905b20a24180880509660e742f98a491062162c680898719ba20b26aac6b90551353e4e682d9176e1dc416585bd136e2b1422f82fd05fe29243ee49cd939a1ec266ec2890602201451484b30be629242c58d651a0216cc10885590382143455a831f06d21fb254fc459129527363b489cd0b7a290c16c88bd0be617d42c5818703020a2466e8a15149e041454f8b7a939b1da42de85e705e61844514828905b217cc2fa83010afe121c0bf89cd0ab21cbc3c1874d19ea343423884771a2623924e6c61f0b6611644e64d4d8dd615a2629c46718a535162ba856d11c934ee28388530aea15b40054cdd8302337236ec6dd03ed34ce2b8891a9a4711d42bb85e49a3f15bc2378a1a9a3b177c2f08c410ad611bc48d4d1b80a602e268cc2c50295197e0ae865e954b06045524c0f8566303c15a4d118b4a0bf2686c15300e21c12685c04b041d33e60ac812299e316f42f94ceb8656102a674c3f5172133760c3895899b70bdc0834cd7848a0b22663c01b0825326e01483409453179c1798a288abf157c2e94c538ace174a61ac18b11791b7636e867896d311ec6294a5f94be25b2514c2270f562da40c58a7b0f462cf416c8301051a28a25b4c22716d130ae024821096d3020c3974227844e020c39887c10f7a30ac64d8b690f8e034c23185bd0f7225ec2ae85650ac230d4619841315ea331c4a6801b10f61aa412f899706652da63e3846316d1331e248815b170532de132851a9857089c65b87bd0c2a2f246154cc58aee1d4265bc2270f7a326e041892d0e61314e2b885e29857020c39887c101a628942098c3918561d3a363c6370d8d30ae6738c531855316e34882ce98a7006c18f81c10f72150c64787c310af071c42b4c2b88f611cc3a84b6981a628943dc840d12a616dc3df85f50be60e7424384910b16160c3e288d9098a062457e8b690f6e042407188d294fb0f7c53e4c279726042a605c03b04451c7e38f8c7317da075c4214bed8e3e31cc310807110852e262b7823504a12da600980d3081a104c2db83f70be6162c5ad86b9064221aa5a3c473184d05be0b78c08968b0cac2094b3d88c20f7c2624a29967a0c04690849114512cde5128854966b11ec2398cca961711ec580c5770bc529562f185770ade332c099814f00e21c6a1afcadb0e35089e113835f101e324c68c881486bf089c041835f14aa0dbc39f4a5586de316c3a2435f844e020c45982cb01a6209c402818b12860434496801305b20acc62488e706bd1ae600980d30396011402581c31495089e113880f19d21ae24c0c10d166a0c0235cc0830e7e034c61c892d13f2254c20985b707ee006c5bb8b0f01d22c040db8a54844f33a411345e98eb2280c15342278106089c2f4873b05b2217a2f4c227054e034c58542db98260a92113c083166e17a439487590eaa1d2c0c5897f044e034c16d845914ae1d7c16c8b7705520c04473893b06bf06dc12e896a85b71d6411380e301a6062c4bf8755168a24b44fc84c5097e254c20980130b6e028c1af84870eb61d4c43588d305b61d822f4cce90bd1))) (q (q (ReplayFast.packedGroup 6 0x26c252812f10b205f242ec1d700e20a6442e87d1109e154c1f588e4968b034c5d48baa95072d3c27e45cd893e0f1a0b7c8db02de17324a1c25d05f9231e2198bf106a505be1b7816e8cc311845a2416f8cc205bc3d546618e9a30b4330836f0f6119861b780470f46198242fc48719d11b7e04e80508cc30bfc17e81811b0d05be42f8047808e236c0b7866105ee1ecc06988c68cc3011c46d85cd86de1eca2aacc410dbe177a0b7c04711b60bcc2e6883502de15542ed88210eca1e6c673856f0aee1984600455582de0bcc02385550c2b12cc30a4555808e236c2e688351316178a0b7c8db008e173464e8834808f05bc2aa80d3008e231e07581068d970f2c1e68b3e808f011c0b7c2f70d95011e463855501a6011c3ad8791020e1c0c56d881b00e2003c00487f505aa0aa44b481c1038e1ddc310896b084a2c2c04e8c7d013611cc0b78b46808f250c2aa86cb05ea0b4c46d88c71192034c16a82d714de0aa44bf8a250d72004c023886b07ce28324a1c2d3118e23242aa80d30eba1e4c15481c1161628645f646cb86de1552023cb4b008e1b2a463c5cd100a155406982d305e603f415e82d505ae250c39982a705ee11ac154897f0d720f543bf800f01d6207c07180710a42209c30b88050c02121c5c98b4b10d5148646384a10c0a10cc216843509a213541a981530a4214945ab494381a6336c1b745558e9a0b4c2aa82f71b2630b43d58a8315161e8c17a870505aa03ac15b800f020e042c0658a0d12860f84420886a95a30f9c2624a8385a617342aa8d930f5223243d587a305ee0b5416b8a82941b16c450684c295072a0c4a1c3e711e21f6e4c284c48d971f6c24d455595a2364c16985550c0e362a2aac32915160fd42e688db05aa03ac53784cd12b2219c370855503162cf44a1880702162d9c0688d9d10d615242a68c608aab03ac1fa86cb093211346ce42778aaa09dc2ce4d9f9792254a6c9c5cd0f61362e6c58600985b181c6164d8f87ee1032651c76308ee209a568c2d30b9a1ec43d488c90f56062c403876906060a043c1874d0e0a01c40eb8c250c4215dc4728a19894e19ea2e6c8db0b9a1ecc46d80d30b920bcc50c4abb879a3662542c15b15092a2e0b0816511c5273e57b88548b9b172416982f315a20bdc16585cd1b2e1eaa2e6cad105960b4c25982d705aa1e8c17b82f5151616dc2df85c10b9a173c20589cf0f5203ac4718d8f090e0e9465149cf8942273c2d64a8b85961c14259800f0f46236c5628a8b0f520fd407588e3020e042c24380cb0c0a364c2bf823895170b2c3a685c919c61c14038800f0f461c3c17984a10c0a15fc2d685590ba2158461c87ad03ba095412b823504621ce42ce8d9f013a0a64433895919c21aac3718a8b1575367e03881dd04aa08c412b809b054204bc31e802d02952b4616a82d706de1e8c5684d9d96f636366c685ba9b371fd443d4d9987962cfc3fa4ad184b62bdc5ae87dd15a221ea537ca6f0ff121fe22a887e9b2f2e0c24386170c01365639c800900721c0c25088c709aa10aa6c9c6410c521b6c31184991b1a17042dd4d9184d216b26c7c8db05ae133424c86e50dad36360de82b6865b03441964d698b82117c6b44d8b890e13326c4c22f1901361e57b87dd04b7119c12d4d85948616f44024d8395be13fa6c0c4090b7613cc2e94d7f928a1fb25c0cd7515be13fc5c084fa9afb01c412a4d7b8be617d413386ca99370ef464d4b2d965a141a689cd1311b61cec3ac81a51af6236c6bbc2f31aee236c60788149af711e46bcc78f19aa339667281529aef324c3d34d7588be2b526b1c3251ac325141518baa9a33002438d4d138bce0bcc0418a290e75343615982b503ea07cc4b540c1819203040834d0989da115a66ec06f1a32213a643c2cb190d334e2748518990f30646098c5581920a9a5bbc3fb08392a661428aa4805f00bc18d4a51809a071c62a4169808605a2473c09f0421236e45885c903ce28a416c88db187a0e3c06380d30e1e1d3423c87831a1a1ce40bf825905fe0b44349864102be35b4074816691b7079c1c78c3d145212cc45885c914a1198624e867a8c5b287467b852f81b61ba20f3c8b10c5a28a423c88e7034a0b640f384b3187a236c146828519a60ad45bb80e303ca321c66e8a570cc21be454c816301e217d42fb87030b6a15fc2c385a509f61c04192852f0dcd33760f282b519ba058c07885f50bee1e442da857f0b0e16943cb852f10ee354c27d879499bb0ad461e808910ce2a6433c86e1143a358467b81f7018e06dc1544c878ece321c3764cd3834a358a46dc2d9145212cc3168c3d060235cc46d807f0b1606442f985ad0b62199c2e185c50752262246dc2d9145212cc458847913063372330c1a500ae036c0eb88db19a518b651488b105b2079c3a48b77056a1d2c259862d05020a341428661188a1d7c23a846f03b22e2450d466183ca1d243aa8a9902c603c42fa85f70eb616d42bf85870b4a1d8427d852f064a1d4a316ca2911620b640f387490e961d5425983011ae618b43b08d670ebe288c33084b31ae633746a485590b6215fc68985e291cf1ca40f3872b145222c416c84b30e5a0d7c3a082b516ee0794473828d050a34240b180f10bea17dc39e85b50afe161c2d2874309f614bc19287349a131cdc54cc08910ce190433c86e10ca6) (ReplayFast.packedGroup 6 0x1eba668ca5710611a263d787971026039425b88fd167a1a240638a2507ce12d45ad896d082623bc66885f29b7b21745134cd19062204c06387af1002295c415832f165f0aa46688a8c950f217462d48fd90262cf40638a2508c62ec447e88b4896f1a2407287af102612cc51480c7144a1e5c391817f09722a1c0c484b7022e285459744b790261ebc34484b7150e0dbc49688ef096628a43cb883114ae0b3c4158a7590ba1a42344c0e51026031c512880114c61a2453a8189150f36cc3a14a7596b617c453a896d097616c2344c81301ca031c5128801097e130c23183e71062260c34440e58f5e12cc2f38227102628a40638a250f2e2004391815509221fdc53187611b6236dc3a1811703062a1c41880e50bea295c2e182a9105636ee42e894c9b7307dc159468994c604fe5ad8a750b59037606e8db7025e04fc06f87f700561a2418b4db782722e126dac319062a0a6c3ab4db38ec236c606d870099831f846604daf81a6204a6d6c2b9177936ae3fd8b85046204ec1294da9863e323a6d1c7971b2f01c43804d718c6e1bf26aacb5d04b62bdc5b54d438ac22ec26a0c47b0ec1348e2e0845d0ba5340616f8d709913008405c48fd8b7a0f9c47e41b5811e02540da4c2181d22a1415a4c1985d23222604c8250c1a348c2f085df08de15bc5e24af1852e1e5a54cc047102524ce58f81228edb18342f24739970a053a1f5c2fd041608440ad82651a010f4652b8796878f217460c42dd85ba0bfc54c82fc85430a843ce43c58f72174c2db85bf0b82102c2ec832b18410cf60c48045098a02a410842a18f0a1f1c15087c11b2e1f0c3dc87bd00f2118c4778d43067a031c1548a251762104c60983ad0aba253219ecda302fe13141ec89f500e205440998cdd0eda0cf41e242a19b2e1f0c3e3820118ba35043de80d3078e1edc49c817f0f0a0f444fa807103ba053c0998cdd0eda095412b83c504620fac15043d19b4600b44fa43c79b2e1f0c1e3833b13e90f1e6a087bd01a61f1c6cb87c30f0a0d5c1e887391b521284499850d078e337239ccd970f8614cc3e287c71a821ef40698c5d0e221ee43e486110b7a0e745168165090e2bc40bf873912fe09646aa43d181a631741e887bf1b5613342438c0887a324cc28783d119b936ae66e8d430a1d36a666987be9a83350439849cf909a273a6d3c4050b75350625988df0f8e31746a087849b4b11ac6a0cd411b45365e0e58d970e6224b43de4d978f8e1e143888da502fe069446f8cb101060bbc6cb87bc9b4b350462e8da382a601c44fa4d7d80c614dc1124447888e16ea59bc0d3125a073c0e38b45065623bc59b476d8eda35f44fa4da1809625fa47fc42911fe129c0414d9d8232043c2174d4b8a72352a1dec029077a0d0a6c9c0db018e25a43764d8b85060a2c3204bbd86320c4c0d6875697772eec5de4d8782660544038839a9a9f18242f04d3d856e0acc0b080f29a3f1c4438782cb0e49331666287849a3b16240f6851e99f30124673c28b041d33762ba856d0ea1336e15980e905c533162b78cc499a703ac1fa841f099a0adc4b081e903de07ac0b289a1069601145be86ac90eb034443a4ca78bd616ea64ec203056d31b6145828310f5157e2df855e98931aa43624c3591b61cea617c2d919f130760ad8d0097e30dec1ec85b097af16046694b9d846a1f3c1294b858ff608c461745a58b4a243a2bdc393073e15ea5b8c3f516ae124c4a688550d5e03bc1a5841e96af0fd4471841b01de31b25a7c41d083603c44d04a758be217dc12f8b3a94b300d469e4a0583f2329a4c0c2f7132525760158c1c817f02fc2dd45cd961625742ef436d8ada141a110c1d70b99061e2b0881083030764647417d9772353c110416f929a17045b84047808e060461a88db02fa05bc17987b307a60604069898b12d229620c0c8db02fa1e040be88db02de1ecc17983d301a6202402389810302061c0c582fb13160db452c498185e603f415e88db02fa1ecc0698047130121760e78b9c8cdf2b6c379417d82fa05bc023885d0cde06040c3818b05f628143aa86071a3a1d7c3a680d306d919be0be8a75008e0c04142838f0cdd29d642e817d0c0e1d2c69185e11a3e177a42ec17d02de011c42e8181030e062c17d8a750f561fe4069896105521e4c40c81c114322fb45b4882306db2ea41b64a75985a05f242ec04706020e3c142885c94df004c028485d82fa30b4337c04714de217406982b512fe0acc33782a890bb29bc02385c902de0b44349864101d20ad20bec16f05e605f41ea874c8a43118422d84091b050db62d98c2914ea0db20bec17d02de148467082cb100a034c42e8a5383920aa242ec04710b914860b7817d05961484413818b01a6011c17980fd057a260615982a903ca07044c0452182de05f416582f308d6034c02380fd057a148439287f305e20bbc07e82b3055207940e0884501be1732290c17d05e603f415e816f08d60b2c023873300e20ad44b080e30a42207a4dac47708e20e822e6c09b0e720a6466e436d8d820aca0bec16f008e05f43d5818b06da22f4670436d82fa1eac3d8804705e603f438282bd12c20acc15a8c49170a1ea40f280e30502121c4da843317ae0db4220417d82de338c3d180470b9a1c14007817d19c221765298aaa82fb1c3c382807103ae109439c885d0fe6)) (q (ReplayFast.packedGroup 6 0x45425f84c5090e0f64215871d12960c7c1bc894f0e29045608a8a5902fe1c3c0048709001a1164230846308b61bfc39281a313ea0aec0a284090432295c386421980121c2406a80cd0e2e1c846c180d5019a002415181c705fe2c7c16a81370d45051600487090e1e022c01c8033055207043748a570e4204e438a86b7043225541a183f306f104e638b832518522bac42e8a34822b05fc004870f006e00cc06380e1022a0a9c15481450272068c68f81c113ea1ba452b87211b26087c140830105a632421bbc039006e14c219fc5310e4509e642e872084430024072c8db0e11015602a8c1080cf08843e28279102620c411087af00f21e5c033876081bb0ae45de8315053a1d5a033c067104a037411087c503620392113c3eb060508863cb83d100ce209406e8761034a0bcc3d787190e4636c4380807102a6341423884771026236c0058833046a0cfc26482210c0a15442cc825304aa026c14c8b21044d0cfe3b08067104a03740d28db10e0201c40a9847705e61ebc1e887191026236c4198471001608d41108377067e0952110c76100ce209406e8db10e0201c417987af07a21c6440988db1066341439182d305de2db4110877c890321fc16443d18ec21e5c06e8067104a069423c80e59b62365c0a940dd90260f444188743008e1f143d780e500ce2094391876103561e5c06e830d022d03763a180470f8a019c41287af07a220c43b081ab00f21c8c6cb80dc87a31d0c02382790f8908b62f9825f0a9e19fc11643718552104c6c788ef039e215a072c7431026011c3e287af00ce209439180e5106201e43b081ab0f2e045c6cb87f7025e1ce2072c7431026011c3e287af01a603943be8067104a18345f28ae7055109e63cb8067181103963d7874300ce20943918813008e1f14072860d10621d840d5868881cb0394409412189ee100c2dd40e58e86011c3e28af10e86011c3e287af01a6019c412872306320c4c154817f0f4a07044bf82790076087a06ec15301ba1ce2033c0670f8a1d843cb83d10e861204415870115b62a843f5883080cf1ebc07282f31b5e120441587af096e0a943cb81c10ae6223c090830d0616019a090c2571b2e1d82033c481105612dc3d783710efa1e5c5da88330ae60a940e181c1054e005c06383d10e861c8c3e983110fee0a6c4278121023a200440e84390a7e019c011850e9003039422c8800909f039422c80f5103a20066ad848d16ae204a3e9c1a30ec112063d783710efa12dc430437181ca0dc4418876108e611ec3cb8bc50ade1c0411a8da313cd0dc63cb85c907a21d0c07284b3166e200424080e5077e12cc3918db11b461094682859f1962026c14c805d138a213c380822307de0dc43e94801966e0f443a187230ec236c46d184251a0a34ac12b47eb8fd612dc07284591002253c2eb818d030a17042df8cb316ea176259bc7af067e12de1e8874301ca1ebc39184b70e3236cc3b087970346365c0a58d0508a61fdc3808b37077e2f1411a824f03ae0f443a187af096e1c644188db301ca1d840d187971b2e052c2298d050e022cdc1df8bc50ada20ac2ac84590efa2b9c5414b378e461fdc6cb80e50966094c12b847d046200841d980b9013512de0728d41096d2a062598bcc896f03943b08473178a1d8425b8a810f2d2a6630482e906ee2352540c7230ade365c5ce44b787a21d0c3d780e509661f1404185e70f2e1d84239847b1b461c044098bc50c422b6c0e081d715020aa21e8c0e508b21ebc40083d1096e204c496841303820c7c3b0847308f62f142a18c8f166e20aa1e8c0e507a21ebc41882f3153136be4188a9980f2204a4d3c3e7051616ca25bcdaf0f5d0f4654c87c4844f1ebc3be8ae70549039640987af07a220ac4b78831096e269c6df876110621ebc25985e7044e07041e8879715ce1df414b895501ca1c8c2f1856f1b0e2f1257dc1a30572018c21c8126934f1ebc1e8882b12de20c43b084b70966179c11380e501a61d0c0d18da302a512de25b874310661d84072872315f6068c30481530bca1e5c4d3824b0fc20c5a57dc3d1096e2bec3e28a811b821d0a540c7af01aa20ac400877d05122b9c4f7898716be289c0f481eb18ae18c437a804f0b262a026e0c76101ca1c8c3cb8da302a632c43808dbd83ae109257dc4b70e861ebc1e8876101ca1c8c154879703822b9c6d189a715f61df225bc8330f5e0f4441580d31a8612dc4184d4388c6350a6aac6291b7a21ea47ec1d919490f4640988fd0efa370c3e28dc107a20a244008d549b8723f43be87611b860f461e888309b870bcc07287af10021c8c3cb821501a61d0c0d1814d022e04bc3fb48fd8ec21ebc39188fd0e86011c06987c507a220c42318bb10ab21e5c14b8dab18f523f63d780e50ec21c8c47e8dc1054a07043cb89a71b462bee6828afa9b831ebc1e8871899a3035415348fd81ca1d8439181a3057223f408e80e3056a0b4c0a6831102e2200a47ec7610346039402b805d02a623f44188b6914ae01ea47ec2f30f5e1c8c344cc7b0f2d08a603182b9045103963cb80e510661d8440987af0e4636c46d18743008e1f146db873901ba04bc30487f7022e20c225bc0471a9e1f12072c813018e1ebc51287971002039425b8b3d11fa1a243b08cd1105637046d887429b8304345d485b30b5602845ad4dbf8552) (q (ReplayFast.packedGroup 6 0x50e0198035118104e6110872682370f942d540ff806600d421b889281c30edc1f8408380121c2407f80fd01c20034045871701061c94231811b0e1e23bc09c82d305d20ad415987270f762ba448985bd0c3e122c38e80f30be610e4327865304ce151438a86e50c82272c19084c5013e0da209cc00901fe1bfc08d870f01061c9409c86e901220034384846305e601e40d180e100721c5c01a81431296102c209871d0b6e031c15184390ba605340a98715197e15640998077131e0e8439082350aae14342198247095e17e418b4143823603fc00486ff0e1e003438480830e4a1ba4589870b05e601e40d18039006e00d418f81e104f2050c22185c11a4628941fb8559018e16ec0a6815309e604a403b8721149a35a41d086f3090e122464a871d118e141213cc11b01fe002437f870f001a1c24041872508c61ba4589870b05e601e40d18039006e0e8c19583ad0e4225ec5d8861f0b6a031c379814d02660e8411a856d192a155c4f1806683c300240418725001a1c240efc463119d050e004870901fe1c3c00680830e4a118c47780fd01c21c5c313894d0ca6304c15480d510aa07a469e8415087a0d5c35b413980121c2407f811b0e1e0034041872508c623bc38b88ad13822bdc2ec82a50b7e0eb40e086e9129a1a24609870a82370024006870901061c94231871713ea046c16a82d70272050c4568af70bb216fc1d68b6b10f60be447b41438106347a09cc009001a1c242318039006a252c4e0871d05ee226c219411b8012003404187250e1e00244fa871705960a9c49982a48107002437f870901fe0384006871703be27d408d80c7023233d415481c103c20acc13c818d030a020c3858343039211644778840810700244fa800d01fe020c15481c10dd209e40c2818d0e12289407080370e2e050c52b8721127604e438a84391afa1c74479806684f300dc0198301117a0a0410f870a83c300244fa80ff19ea003406382a70dd20aa40e08709144a038408c8083006e0b5c17a814314ae0d0c39081390e2a10e46be871d00ce224427c887c8237077c00486ff0e1a038407f81e1023605fc00489f5006e00cc25b870f04f20acc180825d0502087c0e081d90a121c8213cc27903c114260048709001a24ec59e80ff01c21c5c1548a27131e03342908715098a12fc21c83e716ce1c7225bc1e102fe00244fa870b117a09e61698b0b04f20e8423981330bc6335c0a842798ade08d42f18217827a0b220f0c70d01fe0784041814302a601dc67b83a10ade178a0a1c47308f60e842b78621046a050c16485570bf6177a0f0c0ff006600d408e8009001a020c38487170382078410b870f0552035406686e903b21c844c7871501fe038421c871d00120034384808b007200cc38b852112960c7c1bd83f30c2624c20f0c1c1001227d40458039006e1c2c13c81e116d201ec0a98473074232545ff806684f3070401c803716162ffc3918c95074211cc6ab41df80121bfc38480ff01c20034048871703461c3c25b871d08721c54380811905721c2c4f787210e86077c5da850904f11d0e07f80e108721c5400487090e2e1c3c006870105721c2c4f787210232068c3868719997e3292380c0ff0e1e068c0198035023a031c15481c10e021a24386470181fe1c3c0048091007200d46c983430e4211cc3748bb5095e10ca25bc0e1082a10f41ab80ff00121bfc0d182f30b921c2407e8033006a12dc0e082a9054a031c06a80cd023a0ae4380870a896f1c340708415087a0d5c00486ff05e6172438480ff01fa12dc390893b0d121c2c430896903960334380c6b718b51ae610580a104191ade31989ed0c451a2601b8033111112de52a8b690742323c2b58a3a887f054c0a68133074201dc38640ff887e1c7468c80e10012003407f870908821c3c069836f12fe041c15480e7002612dc35b86b908c61a2235cc4870e2e00d426289f9014616e446980671a1a17bc157851a8d130dbc06982a9020e039c02386888d6f011c5c184bf0d131164386867f8e4a295c1678a750e4112de023871100121bcc25b8487170612fc39284591a9d12de38e827980722eca081c04b121903fe3878d19096e040c07f8009001a062c3888183031205fc070803700660aa40e08709088209e4159867f0e161adc38b85370a72019c390893b1a1909e668c80e7055e0b4c154843f0e3a002400680370e2e1c0434487270d720b7c3918629122e09e2380c70b057e24aa344c689006e00cc00486090e4a350c390888d0dd11a2634483168d730d5c0e087170e4e0b7c43386290d66304c42e83490e161c8428e853910c51ade1118689852e1c3233fc7170392225225bc0e1056a0adc2208009001a34640c4818304ca062c1ab87090e1e1c5c31d862f0c8219944ce810905521ae4537443f81c2105421f43eb8312309a1e8c8f5003613ea070c0e1140e1c72070c0930122022c07088848433033c58840e181c2346410c895301a61c3a10cc009001a038468c8a070e3a1164384804708c613343888725091a178430486f2828b13340758946822b03a40c1810681c300240068033006a1c243878115023e049406380e1144a086422c84630e4a05141a1c0091b261c8452b86e8843300240198035022a047c06381250e1200e44a98d9d0e3904560048709001a00e4019803502fe) (ReplayFast.packedGroup 6 0x4440058cad0bf1200e118809a82b3203c3c98827008e1cfc3ae8b0b001a01c4088800b0c4207040eb8bff0ef1048e0ac812290031d743ffcb0b14aa2fb23fdcaeb01aa2b7a3dac1ef056e20fc0b0890f18e2097c0508c76833b1fcc3da819d0e85037614e89c48013002406e47f7801236da3f9c0091b691fae0048dac8fc3002466047d9801236aa39cc0090e711f4e0048b9c8f9f00246c347c580122e123ddc009196100be004802e8f6b00245de47af801231ea0bec00902f90e9e00483a68f4b00246574797801232e23c6c0091969025e00480968efb0024401476d80121ffa3b0c0090ff51d5e0048b208e8700243fb431b80120c6a1cdc00907351c9e00488a28e4b0024421472380121f3a1c8c0090721045e004811681670024059472180121fca38ec0090fc11c6600487b48e2f00243d2471580121e32388c0090ead026e004809a8e1f06ac4f2470d88c6176209ec009025e04f43fb82c70a551c2e2488a49097d1c1e38d80470e111446425842e84ef144413b4067940a019a380cd1100cd1ade5f780668d131444504467f9ace019a31ec95b00cd0e9e1d380668c3b21dc0334613970e019a2fcc7d900cd167e50880668b3b3254033459b93b2019a0b9c17300cd165e30e8066886310c403340b7816e019a2cacbeb00cd14fe5d080668a7725c4033453793ee019a29aca0b00cd14ce58480668a632bbc033452d9442019a294cab500cd149e4d680668a4b27cc033452391f2019a242c48500cd142631e8066896f2454033443f923e019a215c91700cd0f0e455806683f307e403343a18a4a019a1bbc52300cd0d3e1a7806686ab166c03343538b2a019a1a1c59700cd0cfe29a8066844314dc03341ff8a66019a0fec51103fd0786288859c828714442cf41398a62019a07fc52900cd024e29680668123149c033408b8a220d52041c51103f900e6288853a806f14441a940358a2214fa019c2e90bfd0026041870f01fe050c01c89b501160a9c063843f00121c3c38b80ff0106050c0458c2f0de60a940e082f3012600dc019803502fe069417f83031a320af416982811b2a087c0758c9d0e15022e1798d1f185a04e201cc0ff0272050c07f870f010600e400480350122022c38e84a10e1210ac1b784370e0d024617980091a3e11e43038bf50dd1022e01c8037192a019c0a180ff05e6020c0458c2d1a3d022e049809101160784442870f054e031c15280ff010612cc38b836f13fa1c54674834702ba048c16a8c1d1a920d9a0f0c70f054e0a9400b80c701fe020c38b800905fe0c0c16a82d70e120dbc4fe8715068e26f41578b95051a18a20a1c0090dfd03fe00486ff0116024c04880ff1109046618b8315052e0afa07fc70f010603fc03c84790e4903fe3878083096603fc0638717067e1c9c52f822102860aa400480df0e2206ac08c82d3056a0acc2fa81b7090e293c26d843708761c7438a83f5112203bc1938aae82331c3c04184b301fe031c38b833f0e4e297c11081430552002406f87110356078418b83150502046415c84e10e160f640e181c90bc21c9413c8ac510aa16cc2e888ee867f08840a1870f01fe031c154800901be020c38881ab03c21c5c60c82e90e3a0c541fa89531122046415c8a6108b2006c26d870b090e070c47186e901de19fc13c88548443050c38780ff018e0aa400480df01061c440d581e10a8626d411086f318320ba438e8317062a0a0408c84db09c2121c1ec88e30dd203bc33f855d0b6508860418543136a050c00480ff01be031c38881ab09661c5c52f85830be617c41698487117e0c520a1c70f01fe031c15481c10012037c38880830c1a182c39287270b7a1ba456286890e1625a40e181c904f2050c1fc8aeb0b76088438b894d071a1b9427786a9107e07bc1998cf9151908860498039006e150c274857d067d050e0e481c30b7a1c5c60986e3129a160c2ae85f30b5616b40548a8c81ff020c38881ab0e1e1c5c00480ff01a60aa40e081430c1a182c392872700f216f40a681530dd22b14094813300ee24741d08543046a088412882970e16304c4a6827988be363a0a1c70f01fe034c15481c101fa020c38881ab03c212cc0458009028601e40a681530dd204a40998077123a0e8411a822104a20a5c38582bf040a304c18a80eb01d21b641748a5b0f7508862a187170ab215b45d8872108ce117c6dd41438e2206ac04580090e4a11e42f2814d02a60f0c094807b123a19fa07fc70d010627f438881ab006600d4383811d05721c2c07f871d0e2a050c38b82790e420884306860b09a21c94393814d02a634042de813300ee2b141d08543046a15b42ab857f0be617c45458493139231b4123c3e50b61088604189fd0e2a1c4438380ff0e3a06ac0198035023a0ae4385822104f21c840048cbf0e1e02440458039006e0c5c447872500f205340a9813300ee038412582470742137428784b1192a14fa13cc1e10e221c3c0418d6303960c94621855912961c9422c876c84431c3c38b82d305d20c2415a82b3107e1c9c07780f102d21c8c110872112760c944c3884101520da2110c88f0e4a16f44e9837683c31c4438780830066002401a82a7054a031c0e086ff03561c241b7884d0e0e27f408e82b90e16218460987210dd2002438487170e321c9457b8b5d04b625320acc15905fd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19a4110878b052e0464388806107da02e41de83808e2f18340cf81b30e2e06ac3c582310e220b2448585e08eab0d3c04946138da21f7c3f888090cd20f343098d988e7f116469f4737914e1e2a387c1d90e011b461e583c90da20c7c1b046d18fe20f2c1e486d112421ff2368c6d10ee219a419f83cf079214142ac85aa8ddf118c55f46d187920f2c563873706ce0d843f88abb0da200341e683cf097a102451c89968da30f3c1e486d10dde236c3dc85ab0c1a21ca377c80911920b4c42c8cc88da336144048c190eba1ee2338c0eb084119a63f88669001a1cfc27187fd157e1164231880514ae1e2a334c4b30ef2202439f84e30ffa13ac2da83cf07921c3c3dc875d0b561e2c33482cb19862012334c389070e0e0c15282a7002e074c33486710cda268c36886ef019a11a42eb85688e1f0f2c1e7851f0ef220240f7878b0ee20a5c38787548f270a9c152801703a51de639f85b514851db616c8c3c8ebb0f3c1e482890b611cfe1e583cf0a311c8e5348b9f08ca2dba38cc56f0bf11b7e1ed8465098914560238814849b17cc2f882df1391090e3908604847f2294486835b1329086e2b08a82816f0b2c42682a515ee096c5ae8c82801b203c00687c1008e086c3bc8c4b016e1fe43d582cb054e213412d8b5d15ee089c06a8bbe801b1d743c982f3016e203c121800d0fc20dc403c87aa801b1e4c39f882905d200340388243098e08c411a8177043602dc2e4823f0eda093450987191a4a0afa263c723049d05de0cc87610e8605da121c73f10521e4c174800d05e6203c10d877903ba1eac41184c70486237c62c44c78f2600ac11d80710fb2054c4ae813d0dbd08ee11d8722849b1e4c03881530e72007c09781330136145463942438f2602dc2e48243049a0b24099800d1426131a3f0c79304ae01c4006473f901e236c3e080b70f261cfc3ae87ab00f20dc43f081a3022d1f8610d82be8e7f02dc40785e70b92183c3c988db0f821d7438fc7f303321d843a182e506251b7e3c9814b0fa632321bbc2990522026a10dc75d04361f0436f83770f551b7e3c987610f8a04ec6de800c86ef02dc3c987c1052e0dda10dc80f0f56086c39f80b705961e4c3fc884d16ba2bdc12d894d0dba208c0ec8793016e17243ae8d25001a015c0388cbd084a1eea36ec85d0549048e15282a702460ad235fc2350ada09522fac3a5066231241f4459f8a72248a29ec1ad0e3914c6188881d029910f615c899886ef045c40743718e461d0c11e812f0e7102de05b87aa845b14f409c421b808e203a0dac28505aa0c020acc2df0b16267c15940b782b21de441380b70eba06d43c985e508e611ec38f41b58eba02dc3c988270ade15dc1bb4159904e02dc0ac880f036a0354066875d04362fa421e421b901e1f0451488230396177c2ac8201189623d45448a96836b209c05b8531055105660ac880f01a60aa40da8779016e14c441341b582b202dc407882704360ba40da421b90521fe45e4821b13f216e4069896d11de0aa45d481c706e221742c1822d144506d606981b51b3e20620dac0d3054e0aa40e0820101fa17fc30084ab094e1df42cf83170b3206d463989550f25167e06987f9062e05fc3c98bb510462ea4154893b12fe041c6b181c701d6039c40c86e30fc218c436f4159816e1cfc0ac877910621faa0acc0b7104e0564298c1cb0437319c41141598e7e02dc4138159043620a221ecb6906ef345c2f04359862e167c140890e84370bcc15480c70eba237c3418cf7153231ca0acc2f306b2203a05bc82702b2220c05b880f04360d6615480cd01aa1fe415282cf0d221a3c31181e905661ae4546421b8382072c41188010f2502de3bc843d0e7e203c069882702b2220c15481c1016e00ec08480e901d6039c29885f5055e1afc1bb821b06b11afe06982a906de209c3c982cf0cfe1a4442e88228beb0e742f985f50566162c52d81b70db914c63fc8a5e86ef161c241851b10c6208a05bc779087a1cfc413815911061afc0f282b701c603ac40c80b70b0e351c28f8487068a10ca05bc43d0e7e203c0f282b701d6206407380e30566209c0ac87c111061fe41bb80b70ffe2ea440940b781a60aa40e086090ff21f9c29880b7104624ec5a28b2f063e1e4c04e837b17a20fcc1db8936816f14a42ed80b68fff0dbc4138d6310250dde1108377088210ba35fc80f0e7e034c15481c10ef21f0444187f91062088c1ac833f0442208c3f38ba918510d66407873f01a60aa40e087790ff21e4c1ac85591752095c411853914ae1ffc3f3803708820f045bf847f13a220621acc7930b0e034c3bc87f90b5a16ac05483591046138c49d883b1a1a0b8434243598ff214e452b87e708b223bc6c7841306b2212221ec82702b21f04441882b087a20c43e082b9104a1afa21ec1e5090610f44114831852e1e4a35fc7c10572087c0e082a9018e1d7446f8311023a0b4c42c443d8b0e003421e81e51a8e0adc28f84870832038c1a28433103110f60ed805705721afc10f853905020c3c3be85ad0ab21434016811d024e03d421e482b8f8220c40f281f905661e5c41548318f2620c402b800c90631f0414b82b9043e075c006482b85a61f5c3c9482580ba1c4418881a30eb92076097877c9027208c33f879282b3203c0ac8827145220a4023873f0eba1e4c5858793001a) (ReplayFast.packedGroup 6 0x3c407785b70b8a170c159841b04ce145c46c84bd0d9e18ec0448b4f104618bc33c83ab06d205a4026800303ed1b3e24688bb0b8a17dc2e182b501e20acc13385b70836145c46c84bd1226226c3ef8b9306d20eac313861b0b661b3c375846d064a15a2453c0a70979226e03e848d11761f7c2db85c50b86106c46c834b097a1ab437283af0b65225e1f08ba516b60eac1b447f7901e2d2a3efc48d1a691f1616c8122850f0a1c581416f820e05bc08447a58b7a26a42f982b50b06058c31388968e73189c36d401f8f36007c3b242c58392033c15442b18abe2a242e985b509f6313c120c32b105505de15c805d056a0acc07181e504e6052649a821e80571c4418b401f803e08d437980710fa6131c2b6856f038220bc41a802b08b2086a015c01f0de608d403884c70f661f4c2b788350ada20bc0158c05102e068c0d582b10e8d007e0a4837102ee1fdc00f8c0102661ce4038839a803f01dc0a7812f0de600ac295801f04ae08c41da80b9013505de0a48371180a068c3e281ab0fb204ec3a3813302ee1bcc60081dd0aee1ecc41788350562205a0a4c8a70f8a09041df8c0108a21e9445387c505e6052444d4241914e1f14179824115da1c443ef82c9047a226a120c2f3058a229c1648241117d229e09988a7180122fe11d87d905e6226a453c13d0de51f7e60182568563118c069856111f5040661d88bf041607146358623114e22ac31487df07ee289422d8101081629b415847df8fbe16cc53e85ac917f229c1048a27117e28943308115108122fe08082b6914f22ac61d8acf114e083c0e2828309ae2df43b648ab808a339a453cacf04220834141828b03d2135c5bc87f8914b31c452282b6914711cc67f42c58f921c4403782e50ec20b9c3a1889b058a04cc379852b1801226e3e487390f66228c600847b1135228e5a3889b906a01e440b48959502178a449c5611755223600d801905592226602879a8763036c379437d86fe0ec41be45f58a0217d42d9403d851600f4108411390ba209c08986288ebb06a404d454188ee1e7a1c7c34f0a810b0623785e0836707bc4be419f833e06cc04d40b38f1e0bcc3d38c9311121cec16982c116161c240078071056a0acc1c7875d0eea075c310824f0f3e02cc5a3488999aa0b042e6870900e2318c0a585db0166094a442c1ab062d21fe250860090f71fcc18981b30e2102fe1c6882b09de02fa43bc46f08ea0e1a435c455095d1ac635886da815b02b410f48698662219e35486ee883f2c1c0284041868e0f845a8841f084201041fe848f0c4618a242bc57f012105be04f87b8810302040b740b7810202da091c08102451fee04087fa8f6b02043da42dd81020b7210ac081042921560408d54844f0204113484f81022dc2425c081139d21260408d8a9087020451a4841810231b238bc0810e2d20ce0408c1c8a430204290483181022e02415c08110a920a60408d0c82d302040b4482781022a92412c08114bd197e040865e9047020459d481d81022b7a40cc0811abd204e0408c74901f02044c9480981022ac2402c08117511a160408684900302045ee47ff810227823fec08117851f7604087dc8ff3020442047f581022daa3f8c08112111f9e0408afc8fc3020443447df81022a523e0c08113611ee60408a468f5f020455547ab8102292a3d1c08115191aee04086ba8f17020451f4787810221ea1c6c0810719186e040861a8c4f020431346e581021b923bcc08113111dc604088668c830204320476d81022562044c081011118ee040863a8ebb020444a46ef81022532314c0810c511b4604089288d9702043c344278102109a334c08112e9135e040896a887f020447943cf810221aa1e6c3e106c20da4024886e879314b42f2438987c210fa1c3c751001603921c1c72d008e1e121c0c0810db21b5c35786e5010f0d245eb4081879a0202042c4350851020604084d70fbd02061c083cf07120204043808507060e1c1e48d9b069e1fc41c088050dde10d4250842889af1b443d143cf9b0a202205ac4db016a135a1e6c6690f450f2636587f087030f243dc87a307021d743b843c985e60e1c1c1808501020f341e48a650a5a2afc22c8983027d0f261c483870706021c0428081079e0f242d585590bca116455f8479120904fe55c813e8e6f097c6c8471782b6260230bc6d1131d184e17987ae8c1f056c6b9460d8da227ba06ec1ad01b912ce259860e888312cc220447f896611fa23ec4b308f9137e259861687e712cc1f943ef89660fba257c4b3095d12b625984ac801b137c00644d989b2003226ec4dd0019136e26d800c89af135c00644e189c200320d7c1af001906ce0d9800c8337066c006419f833e003224ec49d001911c6238800c88df11bc00641b18362003226ac4d5001910de21b800c886b10d4006443b88760032269c4d300190fb61f6800c8997132c00644a389460032252c4a50019127e24f800c8943128400644c98992003223bc477001911d623a800c834b069400641a98352003223cc47900191346268800c8c0f181c006460b8c1600320d5c1ab001914b6306800c87970efc59143bd8ae214b21c0c669070219fc3c54381870200341e683cf079212f44c285aa8703184c1c0876d0f710e0636887df079a0f2c1c084350fea2cfc3f843818da21f7c39b87170c1a)) (q (ReplayFast.packedGroup 6 0x16fc2e086ee8d3f004400b820c880f15842ec40f9880e16ea04bc69f1202248c39b874b0356025c489879b0c160ba418b887f0efa03e44a8c4a51195244e04b872d0d3e1e0c5d8846704f2248c17987370402133c54282df0f4a28545cc892912fd1e962d689130b55133e4b087a4812f1e0c15489510d3e2ec42e7846704f2248c3a581ab0e6e0ae404b860b0f36133c090c1211755133e0e082b904021e544ac878912ba133c15a82d305c2256a267c1b7055e1e9444880ef099d257615982b705a605844adc311050216cc2d683e51429256629c80630d9e270c11249238b92248c4a8c2a70f05248e67187848e6f1d9c34f89230e5a011c39b8b5d153a24c416686931842212432085b31732029c0864931858a24b40e182050da2135c494c0a515811cde34f8bb108ce09e43c18969054e173c39b49238ece248c3ca89690f05248e34f8bb108c61d2c233845904f21e0c15385cf12511cde15481c303921bbc491882b0d5207bc41f8aeb056e1cdc0b0833319f22aca494c7670552070c0e481c1034a24a42a1852f12612536327828b04061db469e80f1056d24c60a9814d0266254448d492989e21bbc491882b0d521684575833310c60d5c01a469f8aba159434f876704f21bbc3c182a7055217444778c128d3f15942ae85610d3e080449882790dde19443c182a9054e17444a9841311de006c69e81f30d951a7e2ae827912521d9c34f85bd1256189c36d86e50ac224c45e78a2d05be0b843d1894d15ea125a4a6c04701fa0fac0758937984205ba499c7a30f5d1a7e34f892992561bbc49487828d3f1e0c3b38561126224ac1c6869f008e0a9c15485d11872103420985b9003620ec36581f319b60ada498c7950ab20cfc3c182a7055217440e089e8925f17c42f982e1092d24ae2338a669253034c15385d1135d248e15481c31826190c2d0492181a624b415381c1156d247e29685e0922f0eb41d48368922b16b42d5825f122702a4342490f8c1621fa17ec26904c20bf2486c48b0b8a29ec61188a70e16203a484c8ef0a86034c4968a250826070418f8c8f0f2a198442e86ee91f70aa420981c11b52219247cc0c90ff123de18f89da880315ac69940c3818603ac20040ad83b202b45f948f3893a115a46fc6070bc1234e66a8758917f1b945c7489b91b61d92427c95f17be13ac10347cd80ae2f523e2c58718f20e72367c0630876049229ac05d174d144e22884ac88430eb41d48360816b10dc43f80b50e4106be0d783ed0019106e3aa89c30861105e07d872901d61d3415a82e105be079c3ac424d81321de20f3c0eb07ea24bc06989bd05520424083801b040a0d6c04f83ce81f703ec3a64177983e1de207dc16901f61d240f381770e9e0f543e2417783621d2c14b87d705a605dc38841e78eb203ec3a480fd02d2079c3a781b10a5a002207dc0fd02d2105c3ac824d0ec6106c15a80f103ce17cc3a7882501aa206414580fa883709343b1841702d20b4c16c874f036214b418b828101f714b407d424d8eb20fd420b81690b7a17cc2dd85f105b21d2c243874f00f206c408b8281158a16c42d683d90a8e1364126843b07ca1d4a20bc42103de20fc2f784170b72144c20d4421840205a4210875f0f9a25a429a875907ea24ec06686cf0ec614b444d88bf109e237467548bf83d2139c65382b2909f225c427489b8b862bca44bc325128a17744a546cf8b7a314c6c088308a6b03f4689874e884303f40b484210ec614d43a783d5181d14d60b4875901fa15fc21087630e9616f41fa82f30362045c14087431a02055436781ff01fe14d40f285ef05651b3e20a83510ea604e40f282b719f2082c0778517982618a2210c75903ce1d3c20ec52d161e11d42378be914350f6e1fe80ef083905a61f587df02d20b7c17082d9091a0f6c3e3881511c61d8c15781a30d9e1ad41fa8ced091a2cfc16985e708c2116c210878719f212cc3bf82b906291086210834b15fe1ab42e186e4884317ac44d43db87d603f40b482d9091a2f641ed88970a2e1ef43ac88a7034611646bc43db891a2f641f5816905b20f6c22c84630f7a0fee3ac81a31af10fae0b482e1091a237c5ec88bf0e7603ac1f58421083a0f6c1fd846516b522fe46f87df091a234c69c88968a2f0b7c17082d9091a145c45f48df8fbe12343a284cd10290a86150874e913716ec44d854b069622ee35786ee8843123407583eb0842145e16f82e1134222ec28b841691a713342318744918f1f7c3d888c70f4216f457f83db1193118c3d343db82d20b7c17082d9091a187c25f88a7097a151440783db01d62ddc3c34295852a1e5a463c7df0f620d5c3d388978b7a05a416f82e1091a0fd42318bdb1a0e1fde59f88a713411ad645383f508161ad45a74025829a00940a747df82d20b6424682e105be1b3c44b87f7114e11641f387df19b122fe4d588be8b3f076c2cf48a7914e12fa460c4bf097a029c40747f7891a1fdc4d08b4f13562cac45fcb5b101e05b23fbc48d0fed225e367816905be0b8424680eb083a10841f585b707f6268457f88bf0096225a45fc48d01d610840b486cf083a16dc57f82df05c20fac4d083fb05b2356c5ad83af0d0a1f0220bc417056d22ee24685b91136106a20bc4171aa1226e2da851315fd1b3e0b4848d190a0abc6a3416992c2123415a88bb0bee) (ReplayFast.packedGroup 6 0xcbc5138789121e23c4179838305120a143b38783038e0be4371884d05ea0ad407780ed0cfa1dc46988bd685f30a243b3828500d61e24117801d0776243c2ac88f10f1e0bcc1c186ad0eda20e43c8834917ae05ca035c789045e00741dd83a3121e15643ca88f10f1e0bcc1c1806b05120a143b3878312760be41e8876d10720b5c41b879105660ad43ff817301da07cc31543d18dca33bc1fb8a25089a033462b85bb037a215a035c01d0746243c11785590f2a23c43c788db0b5a1e0c49d82d106e61db43b8806b0d661bf435b859286e70b5467d42d1830a0b5c180406b84ce1b94512845b106e315c3b88372803b1e54117857b0f1e243c2ac88db0f36172448d85430aa2007403587910b3a079416887890a7608843b3828916be1e0a168c8f1128a30a44dc8325002e31bc144828509f6215c476406b91e220e403589b9064a0a144a587710ffd01ae1fa88f107a2252c27d8bab08c2116c3ff806b0ff61a5c1688cb287a30fd4478832b00d60b541428cfb0b5901ae5b38b4e803b150c487822f0ab223c43c780471292216447a84e303820f4427d831f065600743c8883916ce1e1c3b6862907b62894324885d01ad00763c48859121e08bc2ac88f1082a007428e83490d661dc416b82b2803b1e3c46d879b045e15442a9890f05e60e0c0f7876700c61d2c37480db006201ac39083f30592181409d801c8b3b16741a2834f0f12354c5fb490f8f1e236c3fac7f50f3524061608400845f1e3c46d879b045e181c2f287f788f21d2a117c22f0bc51ade27182b70a3a0a7c1a4858101de215a33ecaeb01de0c7c0b9879085f70274146818d07ce1c84506422f8f1e1e0c3a582fb06ae236c3cd845908e611ec4778831123620dc11783530cfa07943fb86b701aa23ea33ec837008e0acc16a86410ca619f23fbc1e50ff21adc3b3467d91de0acc69e82d30fee121c298422f8f061e3c22c88370e9611cc23d891b0a8620c447782fb10b21db433e822f10d6000c0f984eb037e1ba442b81c103861e546a5876690d723bc3718c57198e0aa242cc1f505aa0aca41bcae9106d215e15b82b302c21db4314867d0dc621746c44831831a2b423f3cbfb041d0bee3c788db0f361e2441887950bbe178c30384590e962da4239891b0f06150c4a7818517c60f8446d88ef05f216c417d82f70566099c3b687710fce315c1b9c6fd03e6164a17dc047054a334465981c10c7618a4647862f18260c7c1b942f985f60be409148318f1e0c9441884fb0b722ff2418c5630ab61e3c19288db0f361e0c49d8aeb106217943038617038e18ac41587ff15a920c61928aeb08b2102c66f83f710ba210a3fac6ab0e951c56074815f0922059a35acd03097612e435a840d017603ca355c47911bd18b6316872d0c121e6c68085e30f1e156406989308c5b068c3c780070f3214b4306862c8a9733dc06d839a8a8f2a24593453186a61812281c1a30a5e0b4c26c871100a61ba226cc8590239121602e8710876f1e0c0d182010f1205a43c88439076e047c06389690f2a149451e85871a8e121c2f643b7876e1e22235c17510d50ede02c86e8824b068c15c8063024a10e43c881690f361824094cb290e29046e2d582610d09038626b8106812f156428188570b5500a62438b90804f1e3c003c783012e1d2c069872d019a0354063846b0f36236c2de878500f22b140d1814d02a612141528133004e188c3718007080a118c22f85d10b761bbc2a585430be217cc48d84870f460edc26c843b02361e22003c0970f06033406a80270c561aac00386e3018e034c396874b08d61e6c46d8785034601e40a6812902a616f456285d30ac2157441583f71aea24346b485bb0666121c24984ef06ae1e445e784370f46136404e80e0804f025c3c1874b018e034c396846b0f36236c3c281a300f212140a985bd158a1ba401380290a62174c2ac85610a1a1e52298c783012e1d2c06380d30e5a236c3c281a300f2053409981530dd201cc48d85430052009c2de80cd01aa1024202845f188616ec37287950cd206f428582b3067e1e8c35c8766890b16f456280cd01aa0a8c57b8b5d136e20ac2028aca88d71e0c04b80d508d61d9c24282a30386096c5ae884a890b11ac3b385e7090a07bc04b8783019a035423587670bce12140f486230dee07ac06380d30e5a1d2c05b8785034601e40a681290a8e14c441884090435151e1c28467158a15942c985b71ade16aa298c6230d3602dc3c282e90bce1cdc29882b505c6059447185468a63188c39b86e30c9e001c298816301e2151e6b48791105615744bd890e8a6318a4681828b0b76084427785471731121615982b704160584213446b8f06025c3a580d30e5a031c298848508d60a92242c74b01a61cb406680d505462bdc12d8b5d1056071c0db879505660adc19f82d302c2038c24287bb0dd2349c15c878519661f743c387f5013a254404d453184021e0c04b874b01a61cb4063891308d60a942ec8561120111ae2e4846b19c6068c17482b900f214c2480c783012e0354151890113822bdc12d8b5d1247219c19949138e96034c39680cd01aa031c202846708c6117c0d286690b7616fc2e7873710560a9432881b71a7a1ba415b895f00ae038c3c4843b023d24063c18097019a035406982a3040e096c2eb81b70e6e213c3288d3c8e6f))) (q (q (ReplayFast.packedGroup 6 0x9e0fc821e803b0f942d940078f1e06bc3a5807b08f200743c2852d0bca156422a8795004e001c3c4810f0f0501ee3c1807b0f1d0496296888480f7001c3c48027035e1d2c092807b143a0306402810e80f7009c069817b028a1e4403d81af003a1e14060879b0c123262060c02701821d2a0bdc125000e1e2401383e101fa110406981af0e9624f44a984bd0f22121c2168d091439049601381af0e961164239847b1212246a013c07b035e1d2c0038789003a1e1439681a3024a1824296879b0f06009c140831105721d9c680862d051611644a781578c1e203a013c1af003a1e14092852d0c121e6c00387890e961e3c1f08783004e16cc2d885590b16161c0ab8b690a4e178c19f845908e61d9c4a7891b0c1e23ec40782a31855055e00e8785035e0494304879b000e1e243c7852d07c216c42c185b30f06009c3ca8d530c2e24ec2b18aeb0546071c512882a80f71d2c00e878500f61cb409283090a05049600381af0e961e3c3c18789004e31943ca8d531ac215642f28459127a0a8c66f407b835e01ec256410f81a630a203dc2d3035e1d2c00e87850f1e01ec3ca8c650c121e6c060878280f71e0c3c781af0b92009c00e807a800f001c3c7402f8546032454184fd08ca2072003c553000e1e4401781690fee1e0c00387910f1e00bc0b48455003a1e1429685e70bca15642bd8159021e1cb44b082e103cd043e21d81b109b6138425883d902f62a442d9402f8fea00743c2879b0c121e3c00387910f060d5c01388d50bc231042ac8459005e31943ca893b12a6252c15180cd065613f447a881d09ce02be2448b56805f00743c2847f08a20ba430040078f061d2c017878f000e1e6421c872d086a00743c280af0c121e6c060c0070f32007401380c10f2a2da40698a25059e1a5c08787790ffe298c48484870cf6246a087c5430b86160c48d85f1090e19ea060c0d3144a152c4b4807b100a198416f82cf0f4a1a4c2c18626815f00bc3c780070f3210e43968c650f2a001c013801d125a02bc61c8a86815f001c5e4879880bf20ac3bc891d0cba03040ab812c805f1e3c2a9802f0e9500263f58295001100be0178c8b00be1cb4057802f003a1e1463287950f061e3c06989690ece0b4c08784790356136c18b84a30ef9043e3c7802f0f06034c00e8c650f2a1724013810f0f360b8416786910d1a195c1548a25025a247442e410f85a600bc00e878518ca1e543c1878f01a625a43b386010bfe12ac2bf877d062e05fc3b081070a7e0abc14f40af80be1cb4017801d18ca1e543c1878f0b92009c03dc0d3056a0aa40738a8680bf00bc3c1801d0f0a068c057805f05720494367405f803a1e140d18c6506ae1d9c432852f0d06047c48d805f00b201ec0a98479076e1e6c38e8358815f00743c281a3005e1e0c632879501c602bc15c810f0ece1a0c48d82b505a60c5c2ef82810aa2301c1a7813904da14ca057c01d0f0a068c057852f024d00be00e8785005e1e6c30481ae805f1e0c0178767045a0e0c292879510ca289c4b48d01044a07943aa422596be31bc34f828b10ad00be116843d044a00bc1a78510805f0d3c00e878502e6018c15c86e9005e0df41bf8be707e510f620085870bce08942598201045a172420a8357004e007417082df087a1e54235851906921ab434782ce88d7161c2dc801d0f4a15642f184590a0a0c7c205878e887b161c21e8956845b089420a8357003a08b4100853904421e542c384e3107610044ab82e1087b0d243d286af0ab6158c4218b0d0b8a28b2200c58707320ad446885f6845b1d9c116883f069e23a415a422d8ece179c169822d0707303450b8a1e845b08941a78429078611ac07182b7059207941164225803a1e1429681ae825307e421e4027835e1e0c09488610ece13c4013878f003a1e1415282a70382073c0e380cd01a618ac371874b0e5a1acc318864f03460ae4004852d02d21e4469e858503ca1e246a983e106d2333401d834d00720892094c0270f061e3c00e87850f2a0a9c152836f0e96031c0e0872d18ca2da40d1852d02d21e4467b8a1d0802246c22c8c8f0a0e0c7c20585b70b721c2c0948789129e0f841b4809f101e0b7c52041298a7214941c18766804f1e6c00e8785004e1e64304859d02521d9a2cec78310c21e54632874a82531e3c00e87850c121e0c15380d30e961cb40d182b9025116163c1878f003a1e1406380d30e962bec3964553800e1e622a5c18305c21c52256c01d0f0a14b43fb85e088ab00743c2852d1202177a1e8c455077705d425643838b0e21c217cc6e3126508be2b08b64803b00740d7c0270f31019e0d78720803b019c117801d0802110c3c7890f0ab2236c3cd874b14321e441fa88390b5a16cc035837311b1019e117801d08021e3c46d879b05e60e0c14682890ece1d2c50c879110720be450c854b07361eec007843f00cd0be6142828d0f1e08bc00e840111b61e6c179838305121d9c3c1874b14321e4441c876d0cd613c417a854b07360a943c987bb0b3e06dc0dd806712be1e22035c54d15e500763c7890f045e156446d80470f2a23c400e8945185225244dc832507c2005c144828515c60da42d585931ae2013200ec01d0746243c11785590f2a23c43c7806b0716139417c85ad05a215342c285a110aa1e0a17cc7950f1e08bc2ac806b15c6) (ReplayFast.packedGroup 6 0xfc07e812b07d20a0c31d862f0ee21acc104828103620b4c02783490d3e10641548d47062e182c3d943e9847216b42d8856506ba0fa436387e684730a2c11c41d586b6103c4064001807e04ac05181b103de03f441f851f056e05841af887109d6343c106820f05020a2c4248283000e18a4329866d089e34f400081d5022e2032227c1ef041e0a0c41f82b702c20a2c314820d10e213ac0778c130c461a7c00d88910f4d028e0f7803f01fa20fc28f82b702c20d7c43884eb0b6a04ac3df8b4101de10642f880a3084e083a051c4270b5a16c453f856501461b0a1afc2d5051216c410780a306ba0d7c3f343af854a0a9c0e487828753072c34f87b486bf18cc3144195908e130a095c125107e07bc15b8161007e03f4003812b0382077410588490ca6065469e80bb05521c120cac16102d2109a095c12510e213ac41f81ef056e058428f8d0f007e03f40ca816901de109c1058a7f02562a9a0cac201032a097c14587710d660d241ab83e1006a202c2d5412b90e213a42da883f03de0adc0b0851f1a1e00fc07e812b01de065412f828b04121dc41af86b30de20d241f085ab122e15a21afc585084e11144204195932e16c41a483e70d6618dc3f3412b839221c427484eb0b7216d441f81ef056e058428f8d0f007e03f460986e30cb6193c0ca8d3d0b0a1064334812b08ba113a0cac19504be2532092cd0f06be1f0c092882d107e21c42da81ef007e08041d783a9013a1ae40e087ad10ca1d7c39c8cd50df201c46828803098d0ebe12f820b0f5a1f0c10088650e3e1d7a1d4c35f1a1e0494416887109d220fc0f782b702c2147c01f80fd0ee21904359869d05c6203c0b4844506921b7c3c3435f9a1e049441687ad007e03f41658646836721ac3b64125824a179c68785c9107e07bc43884e9056e058401f80fd084e06564cb820f0b5a16c405183a90fce15a436a8630824b343c41f887109d216d40f782b702c200fc07e882f18361f7c2f882df1036121c2f6843910221fa44cb8cf9186e203c59e403f86be06cc1af81ef115600fc100812506ae342c081803505060704429800f0a6504960f788ab18d621c428f82b709d61e241a480e90506140a01fc35f032a07bc0928c6b056e21c428f88ab01d603a42758789050618a429986af007e0d2410683e100360da2092c125051207bc42c88ab14fe14ca092cd0f105a1f0c43881ef0a3e13ac0f78c6b056e03ac3c481ef05660b4c14081250ebd06561af81ef075e31ac438883f056e147c45584eb01d603a43c482f50506212431484d70cca1abc01f869f0692083449c801b12ce06521d7c1ef18d621c468782b70a3e16d427584e901d603a42eb85d50f120ebc4208af710211e266858a7f162d1c7e39c881086bf1e241af871f0e8a1cbc323c1ef181a0a9c05d88710d3e2d742da84eb0c8e175c233884a8e3f1cbc10082bf03de22cc00387290e3e06ac305883f181a1d1c16980e31a8e0c4424388cb0e851e261af872f10e216d43c4873a8f1f1a7c63786468f131d14456872911660b2c3c2c739000d0d7e687835f0e811e0e6378b1c846b08d4003468b89c6161c4ab883b088a0d2435986af0d16210c2d585ad07ce0a3a3a5c3e10e96059e1f08c3f0516059c2d9435f86be001a3b3c4c5101e027c48c435f86be1ca23b0c28b101d1d7606a8ad68eaf11641d6474b90de1dc459c877881ef03dc303852d0e8e19fe61a8730818b03bc06240f78bc218b407b456f8ade001a316cbf9000d03de2378475199502f605e80f68aef0cac4df8c52880f118c203448d8aee001a1d6ca57000d098633f8006845316cc13085aa82832bdc2eb85d9138205042df83ad0032248a05ac4a10169076629c81d9045107b62c383e107ce0f7c222848d1a8e17dc2f881ed0b6a16dc2e188230a321b943168b14891b161c1f083e707be123424887e109d225e45868d1c8e7301e44bd83710ab21f6408b436186ce2e5c1b04167869a21bc3568049122e1b920afc49105c22ba40af860f02cd0e3e2a88139071e03fa396c46f18d11c560758b7b11991bf65da80068dd311c432e46cf94aa001a35bc0470e811a0e39e8047101919f60ec80068cf70e44335c39b08f9197632e84751945197654984791435192646c85aa8c5b123c69b459d868e16d42db8a2f12bd035e4a9894b0032035a2c5c45d1866348a2c2c465158514be1f086e50f0e1ab41a688e106ce028400a809f0a5e22d419a457b84f21ce452d43999872161c2228bd70a320e6428f85b50b7213ac132870b081a102c46c80d10b560eb441545539846229c3b6453d9976001a26ec48707b21372299c1ef10e20adc27584d680830d1c5a1897d01d607cc0fa80408a5f15844dc41d1808e1cba0dcc1b903a1149e0bf88b480cf019c30042ef85de17fc2bf8d0f06a9140e35786288563118c61c8d23056113864a787e48963161c3d244ad89c60c941958808852f182415c8007052e263429e831888d714b418c8455852e001a19ac8670669114603586e4887b10f4262444589162cc21f1cbe307c610f622284c2885b06140c6876c87e7116c20543eb88160fe41fb882a876f09a465b435988f2295a14ac463055207045d888f7118509b60cd875c845b1d5c00341e78ae6001a0d7cb99009905ee13384d6828b0fac39e410f82d2203203dc8c70f51)) (q (ReplayFast.packedGroup 6 0x1c340238729056e34f4078841506be022c21d80630a720dfc1ec87dd0b650d7e019874f11b608343a98cfd19d226f42ec85d515ee058c23385bf117d0d76000857f107e0b4c16c86050ec90a7e1448c13044d0836019874f041a0b2c3a6420d80661d3c023820d0e9a0a9c42685d70ac215942ae80d50b6a170415281410e6e20ac32881b712be34f2106c5cb08be119c3a68cd1109a0a9c3348da6806700cc3a640ad8d2e1de2019c0ad00661d8c2a9817f041a1ca414f85bd06ba067c23184bf129e25ec59e83990aba2c321aec29f015a00cc3b18553041a1ca4069817f020e115410082f304b208c415480e9038209442ac84b0853f02b401987630aa6083439480d302fe041c3b282e9053e182c43f835c853f034c13c846316b212fc4a78b3d07022002106c17f015a1154019876303620ae4231896f129e1bfc3af8a790ea504962f384b2815b02b42278748815b1d2409280330ec60bcc3b280ad000207bc606883f0afe140c0b087f105c61a6c3548651041a03f4681842713f633e4107820b14fe2e6415185d10aca0ccc208420d8e520d7c0698976815b21341b7874905e602b41528c130d3502b600081ef181a20fc281820d01e20b8a019c03303aa02b43a48609089e1d92056c0330e9a0a7c414860905a60c2c18487110eca1f140f280ac905300cc278829f0c1214b43b288290ea6211462283cb8bb60f2a422c1db0dfd0f2e29c83cb1a9611fe1cd847e9053161c10082f307c22d542d885590502178c22c815f129e05fc052831105721ca44fc887510521a142dc83b6853f0754019412585a620fa019c0330a5a18243b28587024a1d7c01986090eca14b424181e505e61d243ef868b06ae0c944f583e1007207041b48455181500ce3af8845006621cc47a40338e9200243948033053e07cc271883b05e6211c3b288650e9a201415a82e10f49219617980e910e61e92423c45500121ca42e482f313fe05fc3a680d306de073c08382cf01ce29aa019c57f0b0e00cc3b248458ebe138c0f7844f00021d942c08c4f0b4a07142ef8d4f0ab212342b78459129213ec50d8b190656110c4158c6f0819169600085a511e9208e2ae85651055206e2468a1a901722ac26b480182c6126a104c817008e08221e3cc55078e2002401c46f0cb920064008c170e6d1fde09986f10735145628a87448feb1cd402387e2846708cc04d47f38eee1cac5ac877e8fc3079c28646b7895e10ca0ecc1d9102109d65138501128213fc2b1852109ce0faa137c27504de093a0ecc6b70f85001e0ec80068f9b1f3400340ad815a001a3eccd45000d1f5e5f9800686b30d6400347d59602001a3e9c87b000d1f3e67280068d7f1afc00347198e32001a1b8c371000d06760ce8006898f131c003437786ee001a11dc23b000d1c3e38780068b37166c003405580aa001a2fcc5f9000d046608c80068f971fcc003479b92aa001a3ccc8fd000d04f609e80068f2b1f4c00347918f9e001a3c4ccdd000d1096212800683030604003417d82fa001a1b6c36d000d19be33780068b9b17340034783984a001a3a1cd3b000d1ce658580068e3f2e2400341118222001a378cc63000d1b7e56d80068dab22bc003452b8a56001a1ebc3d7000d1b1e62880068d872114003469d8f96001a32fc7d7000d196e3a180068ca71f5400346479102001a08bc117000d188631080068c77222c0034637913e001a036c06d000d08ce1198006848b0914003424b8496001a11ec23d000d0a4e149800685230a4400342498492001a2b6c56d000d01c6038800684ab0954003425384a6001a03bc077000d01d603a80068aeb15d4003425184a2001a12bc257000d07760ee800685330a64003429b8536001a309c0cb1321142628480068b6f09f40f0406f80de001a02fc0d30b6e170c2078a610036017a2f6c8251af5171607180f5056a1df4518448585a6121426c45738cbe059445f45538c26001a1f8cb13000d003600684db07660fc2299c27f046308c4003450384ce13a613482b2898305946b643a983de0ea44b4424f849e001a0ebc1d7000d11461f385b1014a130205ec48b0b8a29343858553017a2892227c5870001106630d8d4c87d3170c56443d38b92007c1e943af8ac22eb45e5822f120e176448887b3111a0eac2e081c710961aea1cbc58111b10e0e4a98a25081a340c32986510c821b6424d88a6818703ac0ca84c5087a1b6436b846508c6030c2284379901e027c052820e86bf001c3058603094212943a1888506bb1ca4075875a8473001c3a18316841b0ebc01fc1c30549000601f80fd03de000441f82d706be147a000c03f0256000421b83830bda1284104c01f0f9107564478006809f13ac58e40018256000468781ef009e083c14480a30506083401f80fd10e20adc27580ef129a1b8c34f801b112207543de404f825600fc07e81ef009e147c11c85b106ba1f9c36389cc809f00ec6878001011604ac01f8289000e028c02781d50f8e1f0c3db85730876177c2f1845909a61ef444c837883ab00fc09581b10002343c14480a3050220fc16981ef062e14b43058835143e303420c8d468147207c3df83970a5a177a027c1ef16810006095803f01fa07bc41f88710a3e0adc2dc8161014600041f488490ca6013c1a38d3d01760752027c83f03de0adc0b082390a3e) (q (ReplayFast.packedGroup 6 0xba40b3846311de077c3778c13004e1d8c2f380e90e9e0ba40b381df055203342f380e90e9e0aa406a80270ec600cc174816701fa189c3bc86650c5605d4243860506aa1e5c08b8281155905d623184bf114e05fc0c7811702aa196a0b3c1b10c16045c3008135894a196a07dc84d15ee096c5ae82db0ddd03a607e80270ec60b2c4268af704b62d74377877901d22edc144880718260a7c1058265102503a601387630596213457b8b5d04b61bbc36e838d0df619b401982a519661e4c2c981b705660b5c3ee878704d60c0a05ac2310a45019e118809a80a32ba43fc40278e9a009c028896901a61ca40e58a27019a24ec01980e90eb603ec3b280b5026a35ac44b875316ae02bc21d848700cd04d60e584e703d20acc0df8263044902be057882a816b1d34013805112d2034c39480fb0eca03340e5893b016a1824290874f051220c441b87f916bd03a63a6802700a204d407480b4826b1d34013805112d2034c39481cb13be13c4100803301d204d43a98325128a17742054135886e17241a783c30852038c24e82b703ca177c2f0838f0cb903a64b480d30e5203340e5893b10c200cc30b85210ea60d3c21c83c30852038c24382b7056a12fc45381eb0e2d02d6296860711361d3a028c75f00a2009c10080330eca105c3ad85250ea6236c3a7841d010f1d5c03acd0111b602f40af894f00aa0a2c0b38583132d015643788a1101d01463af8033004e179c0ea8c450dfa181c22c874f10621d3441b805100aa1d4c1de847e80ab0a2464f89b90a0615140448a7280a3075430386fd0e9e20dc4778831004e0a240f38033001e07743fc852905661d4c1698a0e804f00cc3a4802704c21d7a013c749004e011c394874d127600cc46d87650e3201443ad80750ea6015450d87d50dfe11641e081d71a7e216a02ac02711b61d9401980870c0e0bec02387290e921d3449d80750ea6018c110871900a21d6c41c8443011a07940498345167e121c05a860506aa0154164839b08ae075c22c82231296254c11e831f0419015609a839b06ee015404d40b5806617ec2cb408d85660adc16a80ef10aa0e1442b4087804e011c39487490e9a24ec03a875300c600cc11088db0eca1c64028875b010e0bec0468a1b016a03a446285e081d30b4c15981e5012502d60198345167e121c2fe860107421c8414c80550dfd023641c83a31aca12342f28459077223bc1bd8345167e26ac42a808b86e60a145a481b4810f10ec0338487093e2cfc50d834506f901d601988db0eca1c64028875b0e9a24fc19280cd129601d422c88de80a300cc46d8765008e1d24394874d05e617240288753064a2bac03a8607100602d203ac325008e0bec1f0861714a20da2028c22100c610e41a788ff06fa286a013c74900661d3c3a6807500a2002414b852d0eca1f7c3ad80270552035406680870ebe185c13a8753063e05ca043c845067e18f4380831f0ad614dc1a2834f17ee1d4a013c0330e92070415c84550cbe06b43cb8231004e015c31b40518e9a1ca406982a90bd21d242e480870ebe24ec06082cf0d2218cc42e80e70c26041c04f8050810f00cc13040758b920b4c174871105660ad43b2809d053a079407180750552070404382b90e52017e15a80e9056606dc1f485ed124e017c53b85f308c20cb40bd4087806612dc5dc821f0ebe088402e875301821ca203ac0c701a609cc394403380661d3c04587630e9a236c3b28075013a02341698859056607cc04a855903ce1d7c4a48086812b177c2f1860708b220dc0d9408d80ea023c019874f01161d8c46d8765012a02340f040958bbe1a242ff408d81161d8c019874f05821d3446d876500ea02543ad83f5090e2e44046809d0c0e144c2f181751889025604781e1094e1bfc14c81d700da1c7c40d825680eb025403a80330e9e022c3b188db0eca1c840f0420d818e00c20f0c6050c021a240f088950c0d025603a80330e9e011c394808b0ec60b043a688db0eca1c8404a829104620b2430086ff1216181c00780570bc631141d682fb06ba05d62ac8087810e23d203ac0330e9e236c3b2872100ea026c118848080eb121c019874f008e1ca404587630582236c3b284a902ea12ac164875b046a0fd45c88a1b0dfe1d4c19c80750faa015c0eb873f0061021e27180330e9e20ec49d820d0546071c1af832b09f212b42dd840d08920dfc1c082b5072e03c407686e310561ab404343978c52241421f86af010d0e0617a82d710fa1b021bfc83b0a360acc2c082d70f0d0d7e2718bab081e158c404435d89c620ec1ab89eb12920c9401c81c10ab62bac11181e510ad0b063a4883f000215fc019874f041a022c3b182d305b20bd416a82d705ee1d942ff86070582022c3b180330e9e0b643b2820d000215fc16985ff0c0e0bdc22d84bf090e0d72160c3970fb621f2106c20d05821d22106c0330e9e083458f8cb3026e18a4319877111b61d94023800103de0a2448185810fce0b4c3ff8a0e858300cc3a7820d163e32cc09b86290ca2022c3b180470e9a21341528cd103822174311875f09d607cc1d681d51a7a14741e58cfc841b00cc3a7808b0ec6236c3b286070bbe022c3b1848d0ade0b0450d41d38c0e0752045c74d00661d3c165820d0baa0a9442685d908ce1cdc42e866d18260a9c06a81d3036e1d243af865115ee) (ReplayFast.packedGroup 6 0x1dbc0c68774827b00043b5411f80e2036c682807302960b1c0a3808f0136014c01081530586047c0108071027a08dc11dc79d18ba1f1a11bc23b0472134c05c413d88a611f409e837c823f026c03880db0296051c07e82f31a26007c15d8ca1023a2144211843709be1802047c07101b601cc0a9814b08a60b1c68281470586023c088800b08ee14ac09e8271023e137c2ff411f81fa007c689837c811f01cc06d807102960b1c08f856f011d047e1cb8556811f036c0388d0500e6054c0a58053011e007c1ca802103ba070422982c7028e0b0c22c85590492154413f808308fa090c11c84c909a2047c4288429069e08dc30f882c846f187c6bf8814811f0e5404782c708a616641a182370aae176c23e405380e2036c03981530296114c1638255098e15641df800b0c42014c23e824388b203f411b801f1a26187c3e34237811e090c264834280a701c406d807302a6052c22982c704aa0efc0058621098e34140a3809b00a60aec08e812710a211f421b414786ee075c12740738f760d7c11b80730223044439c800a80e7068c1be8073046e1eec177801f1162051c038823103ba1bc412a8133042f15d43cf4147828e08c40ee826f042d0bbe0d087bb0e420bbc118821685df01cc11b87bb00e208c40ee87f704aa15d4005407383421eec1c787210462085c3fb81a3034a1eec0d0838f0e4205fc11b800b00e608c426f82ef0bfe0e5e1388252871f03f4689801e86bf01c41bd43438e422c12177c55900e2137c1be8343189a1eb4177830286870df41a182ef06bd0df6150876a85df338414482ef06020b6400f435f8f860b2c416434386861f0c403877a868721843bf876b045e244418184f705021b1a11bc7bb046e0d0c2ab856f0f7606841af801f0e42069458281a309bd0dee0eb842486bf1eec11b83430aae06940d180fd0ade156468987c70c321ef21a1c7bb046e06940d1857f0aa209f413883430b32085c00f86150bc20d7c3d388db0f390d7e095835f0f061daa1afc8db1ab22052121c59904850ce63b580470ee90b060b48776852b17842378cc50bbd09ce260860f1695078631681e10e5a1782120c3b702ca1e92060c115055208640608805038e06b410484d702130f3c084420983122e644bf420783122e640864057838607a41548abd056d007e104820700ae007c30a40a78dee18a42c98a2a80af015c3c080a7106a009c4c581a504e62222103c0a7106a18b401380a7106a0754451882f0bca15642468c010886015c3c087b30396205c15480d5019a289c544824116c1029e3d980570f020f4c14a40578f660ce441a83d30582015c1d7882e80af029c1bd80570de5029e100835f09e20ce441a87b307a60b0421d8437054e1fbc40b88210aa6035406682a50f92081c41c8b5d15ee096c65981b7071a1f743c3884f0df60c0c0538ae486f708041af84f1067220d43d983d3054e031c08f82a501c6005c15b81b7040e033440b435f85820a7a19cc2c1004e262c0d283b1111100ce21c803285b7121418842c185b620d4160882f0cde009a160c2db106a009c19c861505810d760e3885d0c561b8c31486b30cea0b5c41b883905661ffc1a48bd703ed0d6649d8aeb04ea071c42e862b06b22eac47881ad05462c7c31443598ab6158c3ff83ea831b0c9430b896715d6071c42e86e30c6201340c683e3108623c219cc027102e0d643f7832512ce00ec19c4359804e018c19cc1a305720fc416983b109b10cb627c81ac85b7172425982db00121f2216dc7b307a62dcc09b8cb3163e2d7460a8bd28283118c38685650aba2dcc3728141196610b44a742c18aaa1782148c291004d08261048746853f0694013429581f6205a148c1d50c2a0d62139c7b3018e0aa41d6896284c70d64013422592ce14b2106c1ab004d078623a87d4837f0ae43b441b38b0614ba0d6c5030b5a097412f82b282b305640cfc6850b65025e18f89a5012d05ee30589fe82eb0b4c5e741358ee21b82074c2a7054a07bc0918c0d05aa070c0e4878f15a6135a05fc1370f0d009e0138758800f11540034027804e1d3205ac601026a27fa019c22100c61c9a013c0270ec602d43b288b10e9e02fc0ba803301d21ca2019c175040202fc0138763016a1d942de88b10e9e2b1401980d304f2133c154855305a60b7c17081c108aa067c0fc823104fe09442bf85590f4905d605f80270ec602d43b285bd158a1d240ba872901a609e468084cf058a0aa40e1820509ae0abc4554175804e1d8c05f80b50eca22c403c874f006606c408b84170cb60a6c3ad84a301ea10dc26d843102cf0c345dd40bf804e1d8c05a87650b7a2b1401984630b162f044bd88ef0e16157437781670e9208544208c1301aa2ab405f4167804e1d8c05a87650b7a2f043af88b10e9e12cc0198455067e1fac5018294816b009c3b18033016a1ca4069816708c608544618d4317621d2418f875f0ab214220b3c0b50e52009c3b180470e9e0ba4019860b0c0214fc252819f0cb6045a074c1b10aa502d62f380e90e9e059c3a480270ec600cc2a981ad0f2e115438e83550169059e2f380e90e9e00cc013876305d203ec0b3846303be0854477896f054603540bd817507ee170469185bb137606f410582810b52149c08b417b8aca2cf41ef817f0b660a0408b41758bce03a43a780270ec6))))) (q (q (q (ReplayFast.packedGroup 6 0x13040f881370b7604cc1c2854d0a92000c08988f10b5618a425a83e10d5234a209bc3f707ea101424d8831026904ce22685c70c82189c2308830822700140018359144e14844ef832b106216ec226878681cb189c2e340bf817e003c2438027008e0bcc15982f505aa0acc16986050afe038429880e501d2008459a40e9875a00840ec40e5800a000c0e385b1144e0f9c42b40e189d6146a05fc00f054a06dc15b84c10376070c0e382a7000a009c02381371966190458d85e707ea12242dd85c70a86153428d80bf0042317a05fc6cf04c22da4519408d811a009a059c8db003d02360078047011900960078047004a0b2c013808d80421cba012c08d001f003c3d38027004a1b7c3844025804a02cc42c82f3102a324c60a8b5d16e62c7c05f402581c21e9c1798c93004a003c33e82a7004e031c3848071084a1afc13682430f9d00963d3800f004a007c3ba81130166084c07440b38166003c072813303ba1c22099c1ff0a520db410b40e5801e02cc0ff839b067609ba059c025003e003c07280b30227074c40a40b381ca044c3ba80b305761e9a089c7e3001e044c3f1800f067e03941ee867d04c21c043a188150ab2110c1098b5d0d761762072c7e3001e03943ba83e1022719f42cd80970e01039617987e31952044c26f80e5004a007c00780270d9e1c643cf4113804a007c099800e81cb0e8c0078025003e0a2408980e502671e9c2ff82d3176e2272089c00f004a13c40f28139068a0f8464f89b906c2099c2a286a50d92164a072c00f05e6082c0e084df0ae22d34286400f801e02ce01380210e75003e40880b3102a003c070c025003e1aac013400f902a1e9c0c58025003e003c45e8301004e1dd4140870900e2075c127879b0d3a28644b0880c801f044c0c582d7036a039401382190e1201c400781c705460382007ca2705520324007411390622614478400f801e18a442b82a90c461fe415780c709ce1dd408584ff03ae00ec51b40e598aa044c15240b390220b0c3d34025804a17246bb40879af2009a012c0270166205423c87a7004a1ce42f180870ade0b64038879f060205fc5a340b3902a179c17980270c2a1732012c81505221dd41688d1310220b9c072828105de0a343cd879f0f2204cc06382ad01660b241cd823104da0092156c2dd18aa217415640e583ae0392177c56f0bc50b9e4e3881485a30a041488775102a0bcc2f381d5075a19f438f861510ed0b1e11a855685231e9c14885e7004e20440e58d13102a0bcc1448965130e2a8c2e680450c2a271c4c185f48523179c40a82f305210b0e16182cb078d0b0e1658bad18aa011c15282190586170416385d90d760eac11742c7838e072c36542c3975a175c2ea856709ea111c35d42bb85960ca41448903100e321c362882705fa099468589cc852f128400f408188c627045ae8c150102006453842858e8209fe010802684e3027438883f1004d067e104819e835709c413f811f804e06ac08f427f842a009c62f81a3023d069617985bd034909c605b87c2817b116c05e414b8296009a0a9c153004d05360a6802684df0774285424983f6155a121c4710a8108de0b4881e834b1e14013417b88e6009a03bc077004d05063748026827b04cc013412b89d634b2088c33b0a7902d628a87c6812b03ac40640758fea1eda039c6830f7d0086010870900ea007c03988db13e901ce0108075003e01cc04387050e12069408f408787221c941cd87330cba247c1c3407580e60084043802100ea1bb403981a50e0a025416589f508aa05ea04ac02100ea1bb403987090bce1c140d2831b01fa154c15389f501aa033465982a515ee096c5ae81c10ef215cc4258655038e06dc37c8d3d0b36142c67485390dcd01d601080730e121c140d2807513ea02dc043c6ab0e6501d630582e9016901ce01083910e4a0e6c03a8073070e007a039c02100e61bb4382807513ea0a24384809505f61ccc04382a90416035406682d10ff1021e18d81c103961f8437c407580421c140d18111023e1ccc17980730dda0c7407e808708b204ac2ac88d5003e05a40af844f1a021c0c03a88c10dce121c21c84288257047c399812b05d218242ff8a9113ad04ae0438459003e05a4392831d089e04ac29b8075027a1be2043c725063a17842f186090ab2007c0b4844f0a6e04ac37c8087027b07fc373412b92d224ec0e58b61019a102427e832b017a207208fc2f300f20dc408b411180421c22039c0210e1200841c88725073601cc00f81690e060e1c010831d0736068c1f882b90b8a0b9c35b407380421c140398733012a27d417483f0812b0b2c046c407028101ce100831b063a1e6414b86f913ea0d641958325065e1b9c17d806300e6044408f8005019a02541548a250ab213dc046837f07020ad407180ef0e0610e4217408d86360c740b982210e06024c41c81e50119047e1ac83250dce0cbc100831d011e0aa45138409106e1a8c42b81f303ca0884049411186e62164142822117e1023e1978325065a0d72039c359065e0c94152884d19660d72029c15f0256014c2f7883e80a7230461185910b6a0edc2fb402180e2036c682807302960b1c0a3811f022215bc3ca85df0aae15fc0a98479011e026c029802103ba003c07e8615057617e4650811d10a210e409e823700021da211bc0010ef6) (ReplayFast.packedGroup 6 0x74c08c4133801e04cc076827f008e03dc3978021042f2134152890704b6217439b418d852e0ab410b829082670a540768133001e0c043db856101da17243ce823b05ee0e3c39880d3125a2ec40c68bab038e073c27b840307322eb442543998b9e16ea1c7c29f05d60532185c56f146504ce099827f060b0ce4395413384fe003c182813301d903de07b87448267011c099872e860b09fc39883050f3905de0bb85d8860b003c59280ec84fb0d3c09c42278512089a0bbcb630ba6157c19585c102ed085e13e82170135051e22a87d280cf08341338146801f019c035800e85b7052c1e080710cd508f609e812f08fa026c118864680db01bc0a9814b027a11f4036867a843b068c188865b025e0b2411e814b004e084e06d867a8113012c570892d0c26145a033c8110f86022441687ad00f2003c044882d1022118c3d682130e82317c4968bb1042a07042ac877b0aa611540d3819900ce0942109c1a3060a0b6a0a3c319062a084c32d400f801e20443e1820d028e022441687ad03c301e408b865b061606ae09782a0828f0784007c00f011e1d0410e829f011220b43d6830505b6051c0d5430581b61be216dc39902a5051e16e82e718d208d437c82c900e204bc0a3421d85a61eb4091c021024507863e1820d10221f0c3e58089105a1eb40f0831708aa06ae0d5877a83c30c1408b412d8042023c091830305aa0b5c10e4089825a1f0c035812d0f8603cc04481e0850b154429d419f8572068c0a6812f0efa0b6a096c7ad025a325c142412d90221eb41c7852d037a0a1406982a9038228942a582f30b920b3c348868d0c66195c096891d18261dec22a871f05e231a40bd813d08ae178c2438559048a067c0bf8357021a2e4c53742f1891a0bc21e5c17b0bc5091609e82c3004e1c4412282c8878f034c07589dd128e13320cfc7ad0fd20f840d6819e878710d414b841a877f034c669804b13350ede0fa831687631eac26b8924875f09241f0894f064212f40c48b6700a90eae3c3882b01ce2e2a1d2c1e910550e86455828b03d22aa21ccc0710df10e5e0d3809a853b0a740fa42c784860b1a1c7c5df0bc23104655404f83de31bc34f838f0692013c28e438f8d66195469e4387886e09b46794381852e0a421bfc04701d90dce04787be8493012c4b341398486092409c406d80da0efc1d98c8904ad0dc603880db02a50d863bf87ed105a167c399412982521e5a1afc1a30cbe0aa406382b909090d76038873286b30c6418981a70e210d561d28868807f00fc3b54353811e30d2156c29705590d0e000877e83eb084c0fa809a865b074c146432986461e1a180c7c3064a1584449818d1aea2b8c27d87790ff61a5c166822e858701bc01342958f8e220c14a42a1804e08f4164403f81da00fc07d87c705d20b0c152403f854e03b406680d5054200fc31586b3054a07040e587c3075a079c29484590a1a1edc18f83e1129631fa008c0190022259a161c1cb075a1f0a0bcc42f02f20b0a018c07100610bb616c82ec85fb05741bc41bb8f3a24ec0dd42fb89ae24da177c1f105dd018603083ed00de02e217bc12f06ee27d402d807106f6026c0d483ed01710bd61b682f7066e0bd43a842f78a1e1e2417ac2dd11e50bc603b825685df0ab42db829085db05ec3a842eb81b627d20a7c29710be1efa013c14f004d05460a880268337066c01341a98352009a174c479004d0b9e23b802685bb11c40134197832e009a0ccc199004d01be037802680e301c401340db81b6009a0d3c1a7004d06860d080268347068c01342d988f6009a098c131004d04be0978026827704ec01342d18bce1852165c5e70c210b0e2f384ae8577179c2be401f8c0a007a156c5fd003d0a46300801e851b17fc00f426f8c06007a136c4a5003d099e305801e84870d4c00f421785e2007a109c2ed003d07d6175801e83e3129c00f41db8956007a0ecc355003d074e174801e837b182400f405580aa1ee20ddc1cb0f6906d616f88ea831b119c2bb418b9b4a0f520c2c3f707e5005600a841e826f0084481413380422182089c1db1a9503ce46d800e81db003c3de40e980420a92062c41506a102fe15288b70bb102ce1368026811f011c00740218042023613f808b801e011c03580f68113181c00f4021804e0084165851480d702fc007808d011601ac25f818511de12f445380470112334404782b305aa10b431486a70ca2217469e8d3912960e94199408f830a02240db886b085a0b544a14089808e0a8c17b840d05660ad468181b710d6193a035c08d0116009405f800f004e011c179845908b6118407481c70396073c059818d06b20a9c27c84f7080623c40d6808f07b6031415982b501da1dc404487870d6619e403583490a3207da062c2f505ae16b40358786817f0234012808b054a0aa400780cd01aa011c05984bf114e12f441b82f705660ad405f886b0c9e10b407981f51a722d5a05fc1f103e618a432886b48167003c01382f308b210241ac80e8804b0094007804704fe1d12045c00f004e0094023808b00421d12045c00f011a02cc01280bf001e130405985e7004e0bcc06280e908b220c4435808b0ed9031626083591276022c062883111e2102427c82a8818b18a43b686410c46196443586db07f2033422d849b025a031205fc00f0bce02fc0db81bd0552)) (q (ReplayFast.packedGroup 6 0x5410680f3005609341af81c104f500ae07b82b1001e005422a820d04fa2be4195832f057614b4174802b071e0ab404e82d301a6017c49642bb8f620a141fb89f884fb09f417488050f610ac607b800f08b20ab413e8120855b08343d883c9048a2a3a090c015001e034c4968825024109f6402827c83730b3400780150d221a4c336862709ca289c57185830a9e006c0dc429d85d2247a142cc39015224b213ec55907921ec213dc2b908aa197c16987110a6a0aca126c1b10ed21ec4443846a8153003c0e3801510ba1b8c41588430b060fa451185ab01521e8a120c015001e20ac37183e914460a2c3d1423f802a003c271858710761e9211ac6e5026508be1f28368803b0a2c00e422182a601c4383421b82a601c44fa41f7801e00542b085bd09c6161c5e782411459078e14f818a82f327440bc842882ef00542e1824c82e70b6418c416d813608c416441278eda18a4371867703ee31aa019c2210ea900b64438173087200cc016812682671e8c4d4411b8a760a143aa810984f60aea072c10903061b42061c057058a0be2057c01502d2207c06380fd001e03cc30b875d019a277c29087ed121a102c21c832b074a229200ac13301ca00540f1800f0ac202bc15887a6815f003c09980af01ca078c00a856105e6232406183e104520ca203ec18300f9030e2b0817706a901f60c484bb023500560f1800f01ca02bc099816d043615844b782f3019e074c0e781c7045e0c440bf81ad0186039c03e84c1002908be17982810cb616b40aa8503018505b609980e503c6003c0b6821b8396033a0b6c13301ca003c05781e302da06640d383070136033c0e080fd057e1094118820582760b220b6c00f026603940f180af019e070407e85c9057e11540b6806f04ae093c11a8579076a1f441c840cf8ac2348c15480cf07a505b60078133015e0bcc07284550ac2348c2e4821907a607040e3816d013608c4212825100ee01c4392857882db05540d680c2802b2b3c151816d1696005411740c38f4a08140c483e71732030c085420589ae0f6a0f1c00f01ca04cc05782f303c623242b081770f4d078e00780e503c604cc0e5896f0ac2310c10d89fb144e348c23286e50dde0aa437a86a900320cc44dc83e10506164c2d54129839604a20f1c0af03c61cec0d1877503a6197a0f1c00f01ca02bc179813308c625bc2b08176821325dc3308a250f0e135c1028a26820f039c0c484d70211039e08380e709ae188c10383e7087a210a0b8c2b3178e0ad2094c23f07510396099800f02521ec440a82ad015e003c0998129102a1ec4189877f0396289c3ae82f310c225a406689df04ea0cac2a3855909e616ec0b8844301c905c609980af02521ec440a800f053a0c4c3bf875d12d203340e5852100a2031c2d2860d0fda068c13e8a9303c601dc140830d0cb6052c4c38171199d09f61ca824304fa11f400f83bb0299078e057812902660c4c0d18a9300ee054c0a582570766078c68d823c8627068c15c865f05a607d415981e50d861cca14ec8150f620a74156c745164a1ec43a280c110290a760d180090efe072c4b4875d019a148418b805185a607d415982b5013a0142094c0af0252080414e82bf037a0c4c14d83150cb50a7609480af037a003c0d1829d06fe1e9c4b480c7072e0cb40bd82d9055a1e7a1bfc0af037a068c1db83df02f60b641bf88e487bf02bc0de85e0876f04cc00780af037a072c3ae8969019a14841968317851a0a4418b857f090e0a0432d845116be05543fc4397837a17940a9806f04960eda1bfc32d05590a7605781bd053a04a2196c1d3015d0a7605780010afe0cb2094c0af0266003c09481bd06fe06f414e437f8c5a31042f0831982f61e7a14ec62d188217840bd8ccb01822392094c0af037a0a741bf412780c60884094812682d706641cb412982d61df4094431583ea066418a431386260c640d381f487b71fc415a43c583a60c4218ac1bd06290a760d182b9037a0c5414e87ea8213045408441bb8e4a065e03881d70c4102be0dd80ae830b07c41a784328263065c098814c815f03b40078133015e06143ce82010183034c06041858266003c1e280af030a1e721eacae9091e238a0d7c93b109a0a940e3885d1056210c23081ae834306840cb809a830b1cc41758731040224ec0c287b713ea01c40eb885b0c421d441768150835f0cac57c4185864a185c575818512ce071c42e89a3108618bc0d743c5878a009409943c5878a1f1a1e9c2a5005e0aa2032c25704a201bc03881fd00c90d562b08d2316c62a0c2af801b10d20d541ef81890306046e08d85b286530f842b08d23098a2d8c2af818903060ca21e2c13301da118c007896f0ac20f120abc1ad02ad02be05781bb0ed50c2e246830a86ff177c45c85e0815f02bc1bf800f015e08ac07643cf8bc2177c0bd8cc484572c943ce40af815e06ee0358132815f0f3c099800f01da1e743ae81cb0c2e17240dd8969019a277c290840b06560f4c2ac84f30b7615242f182ed0f6e09f412185570f7e08ac05781e919010f4e3ce875d12d203342a3886082a304f40a843559a4613142af835516c50e0e5748382879f04cc1e0c02506f908e6133826d099608e20a3c267028d0e3e22a8301841a0c5a156c243051904ce0998295841a099c0e983170cb609b4148411984ce) (ReplayFast.packedGroup 6 0x3a10cc015066907560ea800e842f1afc00742078b3e003a102c0150f25080e1de800e83ff0cfc00741f78c3a003a0ebc701001d073e282800e839b14a400741cb8b2a003a0e3c1ff001d0716292800e837f10ac00741b392e6003a089c113001d06be1b6800e832f2cb4007419590a6003a0c3cc8f001d05e646b800e82ef1b54007417187ae003a0a8c863001d052600a87aa827f005431f4129802a190a093c01509dd041e31d800e820315b400740e78a16003a072c33b001d037600a8568819f005419940cb8aea003a064c507001d030e286800e8183143c00740b1866e003a057c539001d02a62c1855d0b550266680855d0a5d00be1a6886f0d5e062436c8194805707ac141820e802b13c400740138f0e0eac0f488aa8023010c1b2400f802603b401785c90022004c0158015001e02a404c8baf039625a402b80c30ee62e2c19e86b90da62374157892708d902a600a800f002200ac01780130eea1e9c05881ad05e6152c11f82190b9202a405781c70312049a058c559005e004c05881bb02e502c62f1802e815f0054008802b005e172417980a90a9608fc00781cf038e0054015854b035a039c09387a501920f9c37184c30cea17bc6dc40a9801e0a9415484fd04320b3c06484e714d500e62c78cf0805f004c40a82f3007207dc01c80110026205401580150b7a05a40078561120e162c3d380a9035a0864067802f038e041a01cc0390133004c3d340398026026440a40338332069c32d8711013608c410282528023004c39d8011001e00ac00a82f30026068c0b487a702521dd424182b90cbe1a2c0f283570e2200e403780b101b90046015801500261cec0d18169101a1e9c008877508aa0ae432f82d307d2249c15981e500661f8c057803b02921362057c02b07c2003c1b38967069a0c8c45d4011801e004c01580151a0205a4406873b039621844b48a27018e02bc3f183e104e600443a58171087a1c5c052809f130d02be0d180130056005421c834f02f20962054c0150b7a00ac007856107c2162c0d6858504e606cc2d54099801e072c00a85bd0056003c2b08d01144e16142c589a712f208d2026c2cf0d2200b632881af0c45004e00a802b030e03cc0268099015200b4009801500561da42a580af03ae1c12057c00f002a00ac01687690182031c3308455002602f4178871f015e23942ac817b027a115c1038487027d030622a870500e2075c0cb82f111ca05ec0a840af85e21c7c1e588e4815300ac007802d0026061c06087b0809b05dc3e3402d802a003c0158013187602f42a58d01020207a401680cb01c900b60f4802b001e1fe43118843134d004e00a80f301321e7404c872f013202a43b484550346197c388805d00de02e41ec8015001e00ac16983e904e202bc3308a250dca18c4016832506d22504009804c805b00540158169001e03cc34587690f5200b43d040af8152026400a802b02d202bc06381bf034600ac3b487a908aa197c38282e50e2201c40eb87d10f9a1e34178837507dd02a6057801501e600ac054817785a20f3a054c099002a003c015872f01522b5c3308a2502ee05a412081af038a1e2c32741af83d234f20bbc1a307f2103407cc45901770dc438240a9815e02640548015001e00ac68081c5039a02f468a80bb18de0ad410182e1144623643e085b109ea17ac2d040a9801e277c054840b130a1402054c015001e00ac68080bd144e0cac204877902be1dc446c884111ce131204cc09901f2003c0e7802b002a2894330818701e60a9c054817715d613dc2d040f9801e00ac00a8a250cc2061c0798a270ef21a5c16782aa813303e404c41ab834609ea07cc2a3019a0054007802b017a21740d7884309ca170c07c8ae281330354066802b002a003c05e8a27030e03cc13a832b0ef2026415240af830e1d143d881870056005409280f30f8e00243bf81a3001e072c4b48a27015d067e04e8d20830f00542de802b1782003a090c20d0602017e0d5865a8057003c090802b01da083400a805f102a061c30f84590f4e072c15480c704b10486015877501da0834007801502420ae423587a7102a158430f8459033e24d413d412180561cec09087a701da085c00a8815041a03cc007861f08b20964063822a84b3054c03887088457086415481c7021b06b417d8b991252043210bc02b0242061c40a41218056017e14e80ec80570054090802b053e017c00a80f30f8e0ba412c402b801e00ac00a805f0cfe03cc115405f80be0054090c5bd001e00ac62980f30ac2241c30f8a8908be085c090427d80e21c12090c1211861085e5b0840912d1048600a800f0d022b64313405f801e00ac00a80f300be072c513800f039600544b488611a02033406a82cf0d221a4c311868109ce191202fc29d0f6100ae007801501e600ac3ce827d042e01e42e4805f0242062c33f4285853e096213ec01501e600ac3e382e900be048407b825985d6086a090c015001e03cc015879d1276034c4028bab02420cac6c7828480bf005400780f300561e7449d817f053e02cc33f825901a624b4402897f038e2e6417d402b802a00ac10680f3001e158430f845900be1da4126c11703730a6c32d812f0e220a8202fc00f0056158400a861f08ce117c2de8907041a03cc2a981b880570834015877f05d20f24122830a8057))) (q (q (ReplayFast.packedGroup 6 0x21a03fc0390efe20540e2881f077e1d140e381a30122254c063807f05b6114c23e81710e65024640a881f077e1d140d18459010f0dc4399407f834605340a983d100ee01bc0fa801f0486076403f8a92810302c4060403b801e008c01c82f30076118c03c88ef0122024c10a80d501a6014404082f300f2021c39a409385e601e4231876f03a602064a7817f0101024623188ef05e601e40e38091042a03540698051038a021c39e894b063e1c6c0ee80e681230bcc03c81d3038a1fcc043c1a30103017c08b403b801e008c01c82f30eea00ec3f183e10102021c39d81a3005e253c25e860f090e074c00f857f132e0a0c3b04087882a0b14025809512fa2e344cd8b8b11f102061f082f300561cec0d1802f129e12f40ae88cf00a900be22c808680570f8402588a1159e00ac017403b8046003c01c81c70eea071401d873b03460fec04088d305b50206229847d02e21c2203fc131013500ee40682c5012a25f45c581e501260d14338883d09820ff43fc40398f621e9c3b4846305e600e40ef87a912a6252c1ea801900761e845d183210dca210437a89970b2601fc134881880771e9c231894b12a60d5c04087a70ed2118c4a9835719a600641ea81df007615fc04888c1014e122435486490aca033a048c07f03d60a0c16687e70c6a1a5201dc7a70ed2254c1ab8cd3038e0f5404880ff068a00ec4d58d2f167a189c32680d680731e9c3b4846305e610540e287a1129e0f840ef84bd02ba00e407e8055809a0d3435986af0cce029c03f818e809b30fc02a81eb050613a44cb403b8ed207946ae837880731e843b487a703ae0ba4397835b00560eba011c00f004600e4044804d0076207c18983c70e8902260ec81f6809b1ec43d4846312960c7c120403980720134084855904020bcc03d8313055a1d141f080d3041206b42d981150d0901ee2318553176205fc0d180d3129e1cd2026c1ff04020d5c29d81d9055a00ee0b5855280730a8401c80970f4100e60df81e504e208fc4f881848047003c01181ff00721f8c1a88109012215642bf8c6080731154406820105e6001c39d8961012a0adc0f28265020e072c2cb803b068a0dac2bf8b8d021619c413a81890972156434285ae804709c42ac80cb02021e7c0f880230fc60f842d5857f03a6007a011c1bf13860612007c00f03aa00e2009c413020a0892007c03903ce00e400980fd04c202641798169001e0b0468080bd0bc611640af80230fca13841e68055063e01241458a9b0185008e22c8203039a07040bd8c7d0a8623643b3400f84c20264007807b02d203f417985c904a6008c22c81c111de0a9415480d5009a077437640238bbe178c0618c9b07720d04389822b00460c3418780890cb501ee3d087691a0205a4129845902be0f3418f80c303ba1c12009c03904c20264009807b058205141628d0100ae034c2a589770555004e01c8261013207142208013038a02a40e081dd125a1c6a054c25308b2030c18f8c9b082608ac12a80d3050207ec1c4873480271cbc3d082e90ed2075c05e854b068a340419383210bc6274400982d90a86239204cc1e702d2043c1798099001e1f8c1f0827304c21dd468085e308b2253c25e848b0b9205cc02a85430092269c48b8258813305a408782f30e76152c2f1845904c21dd40e28d010fc6253c0c48054807300e407680250f8e0df42de897b0ab209c2044c0f50239003e00781c4807302240ab80db02361054044809900721fb4084877f102a068c09280bd04e6340405483a302b22a444cb87c10a8a09620acc2d3033e1c42054c47d15260dc43924039821203f42de8039034a1f8c3ba858b0b0a09cc1f08d01015214ba01cc10905e61e9c23187a7121a00e208dc0890236055e2ac80cb0202092430f84630f3d046e04c82bb02130a8422a82e504e9026613881c4811302642ac8089024a04240878619046d042608d855901fa110c179819d0572042440a87ed0efe09cc1f0801d0b56055c59e8b5a821315642de85d308b2068c12240998132036e03d810f034a08da04cc089073e0e4c20a810902f205644ea845301320d740a580db0735026617984430072116403c85bd0eea1f8c30f815f013100e63d387b10f421da456e85bd05ea0b34348868f0d2e1abc1a68c3f08421e8c3fe80390ef105e60ff8455057205e2084c1c70a7604240df417984ea1f341a041598112068c1b8839a8133161404c408985e60bc422c82d10ab20bd430f88150e8a27740af881f102a034c2ac8125023605e40d6820907c202240ac42f9824a1f2a17ac7a70c321ec2178c2d105d704f4122816d834e0664388816c8237071c08d419583fe0a8408d819485d31cbc3d088a10ed10b9664d825685a309c415dc2bf024a0aea0eac2d103a907de0fc81f68493032c0808a92812f0f8404b41bd837a075204bc1ff012d075e3b4872f04921e8204bc1d7012e039a15dc0330f950ac60928358802b00541d0400f874e003a156c01506c1098e131800e855700541d842a385ea003a088c111001d020600a8080817f02fc0074097812e003a0eec1dd001d06060c0800e854319f40074007800e003a051c015014508b6116800e83cf079c007426184c2003a13ac509001d09c6387800e84b3005420c4253875a003a120c59b001d08fe3ec800e846b2484007422b8fae) (ReplayFast.packedGroup 6 0x2bc01d401d8f4e205439d82f3002e1dd400c801508fa081c1cd4019854202bc0658080802f000c162805703de000441f8c0d18d6140c0b084d70dc6188c02281890d32083c391858d05c5005615080af035e039c06480b105d61e7a008c1dd0061003e3e581b906221c4403786530585000e0078263001e01540018017002a03b400c801d0f8e1fb43bf804700420a240748123054e0044181812d03860b5416b80cd106635244d185b1122e1bac2a280dc803b007407680b701da00fc11d87b70046078c39840238022034c0258057021a09e43098822803b03b43b5876f19c232cc12d8af70111006600c87c70efe0a24074812d038215640e640198032071c07683c3003a0a7c05b803f0476062a00ec0ed01f602dc45983bf0f7d00661ab80ed06721dac670806c802b000c00a40178006003c3d38015014e0a7c05d82dd05ce08fc16388e4802b003c14a400380aa003c03f800301da024407987c7007e08ec3db876b0b7a00540c581170cfe0a04069804b077e24b4107892515c2184c60982af0db2297200ac17f053e368433f401181aa294a001c055001e01fc0088003023e1dfc3f6820d05e60d7400a80bd0e890056025836f058a015c3098b26801b07a40e1820a800b10dc25180f502ce0032001c011001e0834179807f00aa20543ba87e30b7a0054001800507160e142ae83e90c3e007423486cd0f45001600c80fd1a02008c170802f0c96005c00281c301b20aa2011c01901fa340415982b503d203c400b802e803316f402181c904220aa401e801906d20f742d385a919e217c430f87a309261b34234400381fa34042de880d086e008c00189b305c200bc00b80050059005e2de81290c4616ec1ff801704321e1c024822e805f18e43318629032601241f2828b003a02ac2b2806880073404001804303920844154803d003226cc17087a310de1dc409f83630dc216ec2d385f10896125a011c5bd071615742c183e9003a24bc1708134802f1594017861e802b1dd410682bf0e760b1402b809500bd004603f8055001e1ec43d08769002a03f43d382f30b7a00441fa8097059a1a44349868f010a005c31285bb01de04a415a855d003a1e8a00bc5bd158a0c9c00b8d75003a008c31340978b7a2b142ea8b5d15ee1b941c68779002e021431581270b4102160f48cf90f460aca00bc327008622441b480170b520842008c5bd012e0b34348868d0d5e1af41a68011005a00142d081290716021204bc5bd158a34042ea8b5d15ee1bbc37287790d5e1b5c1a6892f0b460d9c02487a3026635b43b84011864e004200ac0550f6201fc3d0800f0ed21cbc3d3804b0c260bcc680809701d613344cd810b092a034400a87b8812f025c16686910d1e1abc1a68acd158e0c9c1f28932812f16f456285d516ba2bdc37786270d5e1b6c1a6892f0b462b1a03fc055001e0d5c04b80ed012203cc3e3803f047616f40e287bf00fe078c33f409b85ba0b9c472409780aa003c04b809b015208341ae80bd810e050411682168153083417980a9016701e412640a9809a028e0888708809b032c080804d0f3d026e3d885bd0ed21e9c1798357038a1ea4562809b059a1a4434986970d5e0d2c59f8493092a1de4424855d0b0616b204dc20d01f226da04bc00f05e6015415f80970136205407b877f05e60d5c0e28cd30145026e10682f30f9607140f0820d0e7620344b082d300bf0c4432d805f025e0b74173869d0591025e1ab87a70f621cbc2de807f038a1ea202ac27f00a902265ae81230dca0b5c37a87dd0f0e164c123406d996603a442682a704b62bdc5ae8573002e1bbc42586af0ca206dc1a58b3f1a79015602a809b00da003c07680a7016a022405981ff0152008404b40a981da0dbc1538731018e088422c80be814f07443ce409b80da003c02a809b053e03b445887c70f3a025e11d809681370154076806d03fe003c1a980b5057a1e7411d82a1012e066c05981f902f9025e08b8377025e009c64d824b04e90156007806d00a902561698711056a17cc04e850309ad02162c1892e80ab083417984550212032c080804d047e0154124406d801e025403681ff010a018c21d82070e4d02160768085012e02d404480b306ae07fc04c8731188e1cf45cd8af719a2031c110825b16ba116430d894b0d4a033a04cc2a101da034c1b7837302a2254c1fa8398810b0a5c1a78084812f081c382406184ce11541c7806103e90256007806d01e608ec14280ed06ae0d4c33f80b50b7a01fc3df8207032a09c2048c0ed11621e72036c00f06ae01b203fc3f501d613344b0849505be05bc6c6871480db0834179820104e211540658101055a013411f8055822e1e7a026c2dd05d500ae09e82da80471e8c1f4400f8046003c015804c80a3070418f80c2805701ac13080510f6e0f843b581e704a61164176894f097a04e426080c50055014607681c7038a1efc0f38253153e073a026c02300d603b43e3837d03fe0a8401dc0e701920c7c2ac8463137e25ea011c00f037a008a01ccc410c5a17840bd88e48047008c007803900761dfc03f87ed07c22054179809111de253c25e817f090e130401583bf12a61d1406380d500a20d7410e82910296054c186806d047900ae0158055009a0e2c1a686b10935024640a8459012a0efc048409588b200ac048c7450346)) (q (ReplayFast.packedGroup 6 0xc13383010cb609b4137857f0002008a00ec00304ce001c3d080170ed207bc00081d30afe0e0400a87a8802f0ae40a3401580060acc4af82d30b7200a41374011806a065a006c009041a0464002c003089e0024002800d03620a7400e80030b0e001c2de80170ede0d1c1ce8b33055e147a006c003000e00142c380110ede003439540118006001c0028009053a161c00880f7001a1fb2008c0050012004400a401b800608140f980e0802b000c2c380070f421cbc006c0eb16650016004800d002a06c4002801b0eed00763bf801b854209ea002c003053a10dc0d880050efe197c1698400800b06c400382f3002e1dd408b829b000a196a00bc00302ea197a00ac009053a0034179820d002e00543bf401780060a742c382f300221d1440a80d3104a17c41ce8a4f02ca125c36b868f059e0a9a008c455041a0bcc08b804d00350036004829d0f6216f400187690b0e0bcc1ce8a2d02ca0b7c3d285590035002600481bd0006002400382f3002200340098035002e009c00183430efe162400e40278046000c1f08b5305e6007600e80028047068c1798014802f000c00382f30ede00040f78c0d107e16240b087f1084e269c105855903820322006c01100120bcc006802307c2005c001872b16a600760f78c0d107e33e400e40178006003400b83430efe16240f78c0d058a015c4054017800e0bcc00b80930ee9008e00382f30fda1cd400b876e801b003401187450036001c2ac807b0e75008e1f084550542080400382f3004e07d404e81a700de095c2ac80cb0b6608a401183ef0d0a02e40c1816310d9009e1f0820105e6006c2ac85ab0afe008c243801e80470f845a5807d0979006e22a82a104ae01c418d80c2801b001c3f6800705e6003405987e28023000c00480070f420f8400880130ed22d4c0f780fd05e6068c05d8459098a0bf425e40138006115415082b90346197c0fa805d00de087c0fe824e8023000c00387a100121cbc02087a900221da40eb804b03de33e40818acf041e006c21387ae8023000c00482a108aa0044009823f02020bba009c00304ae0944037827703ea0a32008c0030012001c01b8011047e07c422084288023000c22a82a1000e019412b8251061201bc03b8277003e07c40ed823311c90026004801101fa0bcc0f3825308b2004c001858707c22e942d884c5092202940da880e8027000c003844f0ede1154150827b04a208c43cb4011800600241298459004600442c382f300260f844a785b1014a00c40014013800e00b439a40118006161c22280070f422d54009872f0006161c00387a107c216c41298459174a1314248817f014a000c1798011089e197c34282d304ba1f12009c559000e1e841f085c90072178c22c82d902f6131447280130a860c8412c40098006161c0928027005600241a1402b804600ac01382f3034602ca015c0030b0e111400382f30f621e842de8463158a33c40ef83e10e161b942d888b50d0e097c42080a5051d009e001802305e6161c015802707c216c40178031889e09cc0da8684805f029405088b512fe1d12015c0030b0e11143d8872f0b7a2b1457a81df0a9629da013c007034a1fb2011c02300560a840d540238056080400185870046001c17987e308821cec08783e116aa09cc20085b10ab20b7c2f18459129e062434240238006009c07e8023000e0bcc40a87e30eea20fc0f7800100a617bc17082df0b1a1174232837917c21e1a013c023057e0ac4149816b05f1008e00188150b7a1154006839d024a2802006c2a102d605b409d8424800f003414e8023001a06f407e800d05e6001c12980030b0e11640f382d902f6009c0f68b53098a12f42d8815d0ec1009e51981110e49008e00681bd0006009c011802b005e113c395402f801a00b606981e704a611644968051082500ae001844f0ee9009e0088023815e05dc00640118022000a00cc1ad0f4900462278768801f009c0a6807101bd00360088003001a003c003877f00320d0c2bf800304ce083441f82d30046021a00cc003001e001c227877e8023003400780110006006413380010afe20fc1698121004708e41374019889e000a008c20d05e6001c00a8768801f003c0068019000600443bf401986ba008a007c00d001e000c1008011857e113c033400f801a0044007401581661dd2008c20d05e602cc3ba8003041a0bcc03085bd0b0e2f3c2f881650022156448a401180320a8422a82510d3a0b7400a400f801a000c3b4820d05e601845e7858705be0b843d2855902261c12006c003001e00ac179800700221ec43bf8343107e30342818161089e160417184270d321a8400687ff10d500460d1802b05e602cc05d82130e0a039402c80108057000c003877505e620fc6068001089e09a40b087f1134e1564051401d82c21fc2007c003003a0d5c00787450f620d7406980230efe0d0c49681c90386162408a89770291008e00180af08aa0a8421281430446016c399400f803a118c01182bf001e0bcc03c80b3005a00cc2ac80cb02022ec40698cca801f000c00e8023057e1da40f780010afe00ac00781c10416113c14083c48057000c041802e801f00ac11f800f08fa0ee4061402b88c60bcc221802d0056031c4548bb1059a24ac2a280ac805f069c0cc816b0e22196c299402d85d600cc00740238542) (q (ReplayFast.packedGroup 5 0x3e0078014800f0dc400340098012089a016c94b002900ae14f8006805303ec00a4003850e000a013c437000d0096668801480472bdc00a401d84b6005200dc84d002900660048190802f0d1c0014013800e0034000806b053e00141b88733002a001c001800100d60a7c1b8802119a20fd4150884d04b62bdc33485bb0636048c073859d015e1b9a006c015001200040028021109a003440f80e9054e096c57b8b5d0dde035432880130c45003600a8007000201ac14f82a111b610dc14b801105ce0b74006800b80e2085c0054011800e0dc4006c31d08510016003800100d60a7c05d809b045a09f410b4001800a00041314005800a0054000800d0ed61e7411d87c7003203ea000c00d002e000400a800504a61164176894b063e08b40c340018006079c12982d900220014129845900361dac1ab8003002a00240008c0d009e16241c1400d800a00340f385e303760bb200dc00503a9003600287c704761e7400680190036000c00a8005000e2d7412d8af7053e003c3728117068a1b5c1bb8155070e12643df8ce911c61edc071843b00c621e4153401b800a00343e3823b0f3a0b2c0038015000616f42c3829f022e0a0451684dd0b610036002823b002a0014003800d018e27d410d807106f6068200cc00503c6001a00bc0050781005600280ec801303f4003c005000600240458025011e03dc07680a7188e213457b8b5d04b61bbc1528651001e001c1a38cd11096004e0db8d3c801f000c152812b19a2212a003c00301ee002412d8af716ba1bbc35786a9109a0a940038cd10cd2212c067812b036e2e6c4e083490a36031c22c85890ae6238c110817f06060bfc0b087dc801300143ce800f0ed6002439882630f8e03b4069892d046a07240e1810c801f0014001873100121e74076801300ea00dc00a8003000a001c076814f04c608ec3988b7f00e6063428884d5086613b40074015800a098c3e381a90532045a009c00505ee001405782630f8e0a843ce82a30131002600280ed0e6200241be8005005a1e72004c0050e6203b43ce800501a60034129845900120bb2006c005054206cc3e3400988260c7c0c04007800a0d4c3ce80050006002405a8007089e0c12004c00503aa098a003c003000a0804076867f01a6161c1a985bd19e217c45628a85000e034c1b780190ba215744ee857a800f000c2de85850b0e17c4248858b073a0b7c00c855d11b21de43c386730312006c2e884c4800b000c004800d000a001c01b8013002e005414b8437085100561338007037a000c3f683430efe207c2bf81ef0029005e0048005002e0032009c009001a001400e81d30026) (ReplayFast.packedGroup 3 0x1808d0001000e00680050016000c3bf8007001e1164016400380020014010801b00d604dc004880702b6304c3318019013e000a003c00100d600ac00680070dd9002e000800d000a008400d80f300d6004417382dd00160a2409b8009100e0b4c0ad8029103e304c14b8663003e00642bf826a801728cc15281c100161c92008c00100d600ac002802101e6004c0148011103d004e000806b0056003407987770023009c14b8010801b0a84002800100d60034009845905ce0b74016800b0e66003e0008021004a00740118b5d0dde003c3548017019d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479316 : (runProg 6 (evenMask 217) (s2479316,get4 s2479316 0) p2479316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h3 h14 h22 h27 h28 h33 h44 h52 h56 h58 h60 h64 h89 h93 h94 h106 h120 h122 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u91 := (R u27 Z1341 27)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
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
  have u90 := (R u121 (R u93 (R u89 Z1268 89) 93) 121)
  have u81 := (R u121 (R u93 (R u89 Z1279 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1280 89) 93) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479316 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4122,(R u1 Z5 1),(R u1 Z5 1)⟩,Z970,(R Z2086 u33 33),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u7 Z306 7),Z1182,(R Z2378 u106 106),Z3522⟩,⟨Z548,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3866⟩,⟨Z764,Z1870,(R u56 Z2807 56),Z3998⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4146,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1018,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3321⟩,⟨(R u7 Z340 7),(R Z1233 u120 120),Z2414,Z3612⟩,⟨Z595,Z1723,Z2626,Z3928⟩,⟨Z795,(R u101 (R Z1904 u69 69) 101),(R Z2857 u120 120),(R Z4022 u90 90)⟩⟩,⟨⟨Z156,Z1108,(R (R Z2275 u106 106) u124 124),Z3386⟩,⟨(R u1 Z398 1),(R u93 (R u89 Z1484 89) 93),(R (R Z2459 u64 64) u176 176),Z3689⟩,⟨Z685,(R Z1760 u106 106),(R (R Z2699 u120 120) u124 124),Z3954⟩,⟨Z864,(R u101 Z1940 101),(R u57 Z3111 57),Z4072⟩⟩,⟨⟨Z186,(R u7 Z1139 7),Z2340,Z3470⟩,⟨(R (R (R Z491 u73 73) u90 90) u106 106),(R u27 Z1572 27),Z2487,Z3757⟩,⟨(R u7 Z722 7),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u56 Z2764 56),(R Z3975 u14 14)⟩,⟨(R Z913 u81 81),(R u56 Z2028 56),(R (R (R Z3207 u94 94) u122 122) u125 125),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4130,(R u65 Z19 65),(R u65 Z19 65)⟩,Z982,Z2135,Z3294⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u56 Z1200 56),Z2383,Z3548⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1639,(R Z2590 u113 113),(R Z3898 u14 14)⟩,⟨Z776,(R u37 Z1880 37),(R u56 Z2813 56),(R Z4005 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4152,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1022,(R (R Z2217 u105 105) u123 123),Z3325⟩,⟨(R u7 Z344 7),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),Z2424,Z3635⟩,⟨Z599,Z1728,(R (R Z2642 u113 113) u123 123),(R Z3939 u14 14)⟩,⟨Z799,(R u37 Z1908 37),(R u56 Z2875 56),(R Z4026 u90 90)⟩⟩,⟨⟨Z160,Z1115,(R u37 Z2284 37),Z3413⟩,⟨Z443,(R (R (R u93 Z1497 93) u94 94) u125 125),Z2464,Z3701⟩,⟨Z696,(R (R Z1787 u3 3) u33 33),(R u37 Z2708 37),(R Z3960 u14 14)⟩,⟨Z878,(R u37 (R u7 Z1962 7) 37),Z3158,Z4078⟩⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u22 22),(R u7 Z1149 7),(R Z2351 u14 14),Z3488⟩,⟨(R u27 Z499 27),(R u93 Z1583 93),(R u57 Z2499 57),Z3774⟩,⟨(R u71 Z733 71),(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z2778 u22 22),(R Z3981 u90 90)⟩,⟨(R u27 Z919 27),Z2033,Z3225,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4134 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R (R Z2142 u58 58) u170 170),(R (R Z3312 u120 120) u124 124)⟩,⟨(R u71 Z327 71),Z1209,Z2392,Z3601⟩,⟨Z579,(R Z1653 u94 94),Z2594,Z3910⟩,⟨(R Z780 u14 14),(R u101 Z1890 101),Z2824,(R Z4009 u22 22)⟩⟩,⟨⟨⟨Z87,Z4160,Z87,Z87⟩,(R u93 Z1051 93),(R Z2221 u123 123),Z3352⟩,⟨(R u71 Z367 71),(R (R (R u27 (R Z1362 u25 25) 27) u28 28) u155 155),Z2434,Z3647⟩,⟨Z629,(R Z1734 u33 33),(R (R Z2646 u113 113) u123 123),Z3945⟩,⟨Z803,(R u101 Z1932 101),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R Z4032 u90 90)⟩⟩,⟨⟨(R Z164 u3 3),(R Z1124 u94 94),(R u101 Z2304 101),Z3425⟩,⟨Z455,(R (R (R Z1525 u14 14) u22 22) u29 29),Z2473,Z3747⟩,⟨(R Z703 u94 94),Z1813,(R u101 Z2729 101),(R Z3967 u14 14)⟩,⟨(R Z885 u22 22),(R u101 (R u71 Z1988 71) 101),Z3178,(R Z4086 u106 106)⟩⟩,⟨⟨Z290,(R u71 Z1165 71),Z2359,Z3495⟩,⟨(R u27 Z512 27),(R u93 Z1595 93),Z2541,Z3817⟩,⟨(R u71 Z742 71),Z1856,Z2796,Z3988⟩,⟨(R u27 Z928 27),(R Z2060 u120 120),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z4114 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4140,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1014,Z2188,Z3317⟩,⟨(R u71 Z332 71),Z1220,Z2406,Z3608⟩,⟨Z588,(R Z1658 u94 94),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3920⟩,⟨Z787,(R u101 Z1896 101),Z2847,(R Z4015 u22 22)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1072 u69 69) u81 81),Z2258,Z3375⟩,⟨Z386,Z1437,Z2444,Z3665⟩,⟨Z679,Z1751,Z2689,Z3950⟩,⟨(R u1 Z817 1),(R u101 Z1936 101),(R u57 Z2926 57),Z4068⟩⟩,⟨⟨Z182,Z1129,Z2329,Z3443⟩,⟨(R Z462 u14 14),(R u27 Z1560 27),Z2483,Z3753⟩,⟨(R u7 Z710 7),Z1819,Z2753,(R (R Z3971 u14 14) u106 106)⟩,⟨Z903,Z2011,(R (R (R Z3184 u58 58) u64 64) u190 190),Z4094⟩⟩,⟨⟨(R Z295 u69 69),(R u71 Z1172 71),Z2371,Z3505⟩,⟨(R (R Z543 u73 73) u91 91),Z1614,Z2560,Z3823⟩,⟨(R u71 Z749 71),Z1866,(R Z2800 u120 120),Z3992⟩,⟨Z950,(R u57 Z2074 57),Z3245,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4123,(R u1 Z6 1),(R u1 Z6 1)⟩,Z971,Z2122,(R Z3261 u125 125)⟩,⟨(R u7 Z314 7),(R u56 Z1189 56),(R Z2380 u106 106),Z3525⟩,⟨Z551,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2579,Z3868⟩,⟨Z765,(R u37 Z1873 37),(R u56 Z2808 56),(R (R Z3999 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4147,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1019,Z2203,Z3322⟩,⟨(R u7 Z341 7),Z1305,Z2415,Z3613⟩,⟨Z596,Z1724,Z2630,Z3930⟩,⟨Z796,Z1905,(R u56 Z2862 56),(R Z4023 u90 90)⟩⟩,⟨⟨Z157,Z1109,Z2276,Z3388⟩,⟨(R u1 Z402 1),(R u93 (R u89 Z1485 89) 93),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3690⟩,⟨Z687,(R Z1763 u106 106),Z2700,Z3955⟩,⟨Z866,(R u101 Z1941 101),(R u57 Z3116 57),Z4073⟩⟩,⟨⟨Z187,(R u7 Z1143 7),Z2341,Z3471⟩,⟨Z493,(R Z1577 u29 29),(R u57 Z2490 57),Z3767⟩,⟨(R u7 Z723 7),(R (R Z1841 u52 52) u164 164),(R u56 Z2765 56),(R Z3978 u14 14)⟩,⟨(R (R Z914 u81 81) u90 90),Z2029,(R (R (R Z3209 u94 94) u122 122) u125 125),(R Z4105 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4131,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3300⟩,⟨(R u71 Z319 71),(R u56 Z1201 56),Z2385,Z3551⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1641,(R (R Z2591 u113 113) u122 122),Z3900⟩,⟨Z777,(R u37 Z1885 37),(R u56 Z2815 56),(R Z4006 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4153,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1023,(R Z2218 u105 105),Z3327⟩,⟨(R Z360 u136 136),(R (R (R Z1313 u25 25) u58 58) u154 154),Z2427,Z3641⟩,⟨(R (R (R Z620 u5 5) u14 14) u29 29),Z1729,(R Z2643 u113 113),Z3940⟩,⟨Z800,(R u37 Z1910 37),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),(R Z4027 u90 90)⟩⟩,⟨⟨Z161,Z1118,(R u37 Z2287 37),Z3415⟩,⟨Z444,Z1513,Z2465,Z3742⟩,⟨(R Z699 u94 94),(R (R Z1788 u3 3) u33 33),(R u37 Z2712 37),(R (R Z3961 u14 14) u22 22)⟩,⟨Z879,(R u37 (R u7 Z1971 7) 37),Z3166,Z4080⟩⟩,⟨⟨Z284,(R u71 Z1158 71),(R Z2353 u14 14),Z3489⟩,⟨(R u27 Z503 27),Z1588,(R u57 Z2503 57),Z3810⟩,⟨(R u71 Z736 71),Z1848,Z2784,Z3984⟩,⟨(R u27 Z922 27),Z2052,Z3226,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4135 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1003,(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3313 u124 124)⟩,⟨(R u71 Z328 71),Z1210,Z2394,Z3602⟩,⟨Z580,(R Z1654 u94 94),Z2606,Z3914⟩,⟨(R Z781 u14 14),(R u101 Z1891 101),Z2832,(R Z4010 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4161,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1053,(R (R Z2222 u105 105) u123 123),Z3353⟩,⟨(R u71 Z368 71),(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),Z2435,Z3651⟩,⟨(R u93 Z635 93),(R Z1735 u33 33),Z2676,Z3947⟩,⟨Z804,(R u101 Z1933 101),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),(R Z4033 u90 90)⟩⟩,⟨⟨Z178,(R Z1126 u94 94),(R u101 Z2311 101),Z3427⟩,⟨Z456,Z1553,Z2475,Z3749⟩,⟨(R Z704 u94 94),Z1814,(R u101 Z2736 101),(R Z3968 u14 14)⟩,⟨(R Z887 u22 22),(R u101 (R u71 Z1997 71) 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4088⟩⟩,⟨⟨Z291,(R u71 Z1167 71),Z2365,Z3496⟩,⟨(R Z515 u3 3),Z1606,Z2547,Z3818⟩,⟨(R u71 Z745 71),Z1858,Z2797,Z3989⟩,⟨(R u27 Z932 27),(R Z2061 u120 120),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z4115 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4141,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1015,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3318⟩,⟨(R u71 (R Z333 u69 69) 71),Z1222,Z2408,Z3609⟩,⟨Z591,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3922 u106 106)⟩,⟨Z788,(R u101 Z1898 101),Z2850,(R Z4016 u22 22)⟩⟩,⟨⟨Z141,Z1103,Z2267,Z3382⟩,⟨(R u1 Z389 1),(R (R (R Z1442 u90 90) u91 91) u124 124),Z2450,Z3666⟩,⟨Z680,Z1754,(R (R Z2694 u120 120) u124 124),(R Z3951 u106 106)⟩,⟨(R u1 Z821 1),(R u101 Z1937 101),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185),Z4069⟩⟩,⟨⟨Z183,(R u7 Z1132 7),Z2330,Z3445⟩,⟨Z477,Z1562,Z2484,Z3754⟩,⟨(R u7 Z713 7),Z1822,(R u56 Z2754 56),(R Z3972 u14 14)⟩,⟨Z906,Z2022,Z3198,Z4100⟩⟩,⟨⟨(R Z296 u69 69),(R u71 Z1174 71),Z2375,Z3506⟩,⟨(R (R Z545 u73 73) u91 91),Z1620,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3824⟩,⟨(R u71 Z751 71),Z1867,(R Z2802 u120 120),Z3993⟩,⟨(R (R Z964 u81 81) u91 91),(R u57 Z2076 57),Z3246,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4128,(R u1 Z15 1),(R u1 Z15 1)⟩,Z973,Z2124,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u7 Z315 7),(R u56 Z1191 56),(R Z2381 u106 106),Z3545⟩,⟨Z557,Z1637,(R (R Z2588 u113 113) u122 122),Z3870⟩,⟨Z768,(R u37 Z1876 37),(R u56 Z2810 56),(R Z4002 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4148,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1020,Z2205,Z3323⟩,⟨(R u7 Z342 7),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),Z2418,Z3632⟩,⟨Z597,Z1726,Z2639,Z3936⟩,⟨Z797,(R u37 Z1906 37),(R u56 Z2863 56),(R Z4024 u90 90)⟩⟩,⟨⟨Z158,Z1112,(R u37 Z2278 37),Z3390⟩,⟨(R (R Z410 u25 25) u137 137),(R u93 Z1487 93),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3691⟩,⟨Z691,Z1765,(R u37 Z2703 37),Z3958⟩,⟨Z868,Z1957,(R u57 Z3117 57),Z4074⟩⟩,⟨⟨Z189,(R u7 Z1146 7),Z2343,Z3472⟩,⟨Z494,(R u93 Z1581 93),(R u57 Z2493 57),Z3769⟩,⟨(R u7 Z725 7),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u56 Z2767 56),(R Z3979 u14 14)⟩,⟨Z917,(R u56 Z2030 56),(R (R Z3210 u94 94) u122 122),Z4106⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R Z4132 u106 106),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3306⟩,⟨(R u71 Z320 71),(R u56 Z1202 56),Z2388,Z3598⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1650,(R (R Z2592 u113 113) u122 122),(R Z3902 u22 22)⟩,⟨Z778,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2817,(R Z4007 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4156,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),(R (R Z2219 u105 105) u123 123),Z3328⟩,⟨(R u71 Z361 71),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2430,Z3644⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z1730,(R (R Z2644 u113 113) u123 123),(R Z3941 u22 22)⟩,⟨Z801,(R u37 Z1911 37),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),(R Z4028 u90 90)⟩⟩,⟨⟨(R Z162 u3 3),Z1121,(R u37 Z2290 37),Z3417⟩,⟨Z450,(R (R (R Z1521 u14 14) u22 22) u29 29),Z2469,Z3743⟩,⟨(R Z701 u94 94),(R (R Z1791 u3 3) u33 33),(R u37 Z2714 37),(R (R Z3962 u14 14) u90 90)⟩,⟨Z880,(R u37 (R u7 Z1973 7) 37),Z3167,Z4083⟩⟩,⟨⟨Z285,(R u71 Z1161 71),(R Z2354 u14 14),Z3491⟩,⟨(R u27 Z505 27),Z1589,(R u57 Z2506 57),Z3811⟩,⟨(R u71 Z739 71),Z1852,Z2786,Z3986⟩,⟨Z924,Z2055,Z3227,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4138 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1008,Z2170,(R (R Z3315 u120 120) u124 124)⟩,⟨(R u71 Z330 71),Z1213,Z2401,Z3603⟩,⟨Z584,(R Z1655 u94 94),Z2610,Z3916⟩,⟨(R Z782 u14 14),(R u101 Z1892 101),Z2843,(R Z4011 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4167,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u93 Z1058 93),Z2254,Z3357⟩,⟨(R u71 Z369 71),(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),Z2437,Z3661⟩,⟨(R u93 Z641 93),(R Z1737 u33 33),Z2677,Z3948⟩,⟨Z806,(R u101 Z1934 101),(R u57 Z2923 57),Z4066⟩⟩,⟨⟨Z179,(R Z1127 u94 94),(R u101 Z2317 101),Z3430⟩,⟨Z460,(R u27 Z1558 27),Z2480,Z3750⟩,⟨Z705,Z1817,(R u101 Z2742 101),(R Z3969 u14 14)⟩,⟨(R Z889 u22 22),(R u101 (R u71 Z1999 71) 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4090⟩⟩,⟨⟨Z292,(R u71 Z1169 71),Z2369,Z3500⟩,⟨Z526,Z1608,Z2548,Z3820⟩,⟨(R u71 Z746 71),Z1861,Z2798,(R Z3990 u106 106)⟩,⟨(R u27 Z935 27),(R u57 Z2067 57),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4142,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1016,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3319⟩,⟨Z334,Z1225,Z2409,Z3610⟩,⟨Z593,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3924⟩,⟨Z790,(R u101 Z1899 101),(R Z2855 u120 120),(R Z4019 u90 90)⟩⟩,⟨⟨Z153,Z1105,(R (R Z2270 u106 106) u124 124),Z3384⟩,⟨(R u1 Z392 1),(R (R (R Z1443 u90 90) u91 91) u124 124),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3668⟩,⟨Z682,Z1757,(R (R Z2695 u120 120) u124 124),Z3952⟩,⟨(R u1 Z827 1),(R u101 Z1938 101),(R u57 Z3106 57),(R Z4070 u106 106)⟩⟩,⟨⟨Z184,(R u7 Z1135 7),Z2332,Z3449⟩,⟨(R (R (R Z489 u73 73) u90 90) u106 106),Z1563,Z2485,Z3755⟩,⟨(R u7 Z714 7),Z1825,(R u56 Z2755 56),(R Z3973 u14 14)⟩,⟨Z909,(R u56 Z2023 56),(R (R Z3205 u122 122) u125 125),Z4102⟩⟩,⟨⟨(R u7 Z304 7),(R u71 Z1175 71),(R Z2376 u106 106),Z3519⟩,⟨Z546,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3825⟩,⟨Z754,Z1868,(R Z2803 u120 120),Z3994⟩,⟨(R (R Z967 u81 81) u91 91),(R u57 Z2080 57),(R (R Z3258 u123 123) u125 125),Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4129,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z976,Z2126,Z3293⟩,⟨(R u7 Z316 7),Z1199,Z2382,Z3546⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1638,(R (R Z2589 u113 113) u122 122),Z3896⟩,⟨Z775,(R u37 Z1879 37),(R u56 Z2811 56),(R Z4004 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4151,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1021,Z2214,Z3324⟩,⟨(R u7 Z343 7),(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),Z2420,Z3633⟩,⟨Z598,Z1727,(R (R Z2641 u113 113) u123 123),Z3938⟩,⟨Z798,(R u37 Z1907 37),(R u56 Z2869 56),(R (R Z4025 u90 90) u106 106)⟩⟩,⟨⟨Z159,Z1114,(R u37 Z2281 37),Z3412⟩,⟨Z440,(R u93 (R u89 Z1490 89) 93),Z2462,Z3696⟩,⟨Z693,Z1773,(R u37 Z2706 37),Z3959⟩,⟨Z873,Z1958,(R Z3129 u29 29),Z4077⟩⟩,⟨⟨Z190,(R u7 Z1148 7),Z2346,Z3475⟩,⟨(R u27 Z496 27),(R u93 Z1582 93),(R u57 Z2497 57),Z3773⟩,⟨(R Z728 u143 143),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2770,(R Z3980 u22 22)⟩,⟨Z918,(R u56 Z2031 56),Z3211,Z4107⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4133 u106 106),Z35,Z35⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3311 u120 120) u124 124)⟩,⟨(R u71 Z321 71),(R Z1203 u22 22),Z2389,Z3599⟩,⟨Z575,Z1652,(R Z2593 u122 122),(R Z3904 u90 90)⟩,⟨(R Z779 u14 14),(R u101 Z1889 101),Z2821,(R (R Z4008 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4157,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),(R (R Z2220 u105 105) u123 123),Z3351⟩,⟨(R u71 Z366 71),(R u27 Z1358 27),Z2432,Z3645⟩,⟨(R u93 Z628 93),Z1732,(R Z2645 u123 123),(R Z3942 u90 90)⟩,⟨Z802,(R u37 Z1913 37),(R (R (R u56 Z2883 56) u64 64) u184 184),(R Z4029 u90 90)⟩⟩,⟨⟨(R Z163 u3 3),(R Z1123 u94 94),(R Z2299 u173 173),Z3424⟩,⟨Z454,(R (R (R Z1524 u14 14) u22 22) u29 29),Z2472,Z3746⟩,⟨(R Z702 u94 94),Z1799,(R Z2722 u181 181),(R Z3965 u14 14)⟩,⟨Z884,(R u37 (R u7 Z1974 7) 37),Z3168,Z4084⟩⟩,⟨⟨Z287,(R u71 Z1163 71),Z2358,Z3493⟩,⟨(R u27 Z509 27),(R u93 Z1594 93),(R Z2511 u33 33),Z3813⟩,⟨(R u71 Z740 71),Z1854,Z2788,Z3987⟩,⟨(R u27 Z926 27),(R Z2058 u120 120),Z3231,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4139 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1011,Z2185,(R (R Z3316 u120 120) u124 124)⟩,⟨(R u71 Z331 71),Z1219,Z2404,Z3604⟩,⟨Z586,(R Z1656 u94 94),Z2613,Z3919⟩,⟨Z785,(R u101 Z1895 101),Z2845,(R Z4012 u22 22)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u93 Z1064 93),Z2256,Z3359⟩,⟨(R u71 Z370 71),(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),Z2439,Z3663⟩,⟨(R (R Z647 u69 69) u73 73),Z1750,Z2683,Z3949⟩,⟨(R u1 Z814 1),(R u101 Z1935 101),(R u57 Z2924 57),Z4067⟩⟩,⟨⟨Z181,(R Z1128 u94 94),(R (R Z2325 u105 105) u125 125),Z3441⟩,⟨(R Z461 u14 14),(R u27 Z1559 27),Z2482,Z3752⟩,⟨(R u7 Z707 7),Z1818,(R (R Z2748 u113 113) u125 125),(R Z3970 u14 14)⟩,⟨Z902,(R u101 (R u71 Z2000 71) 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4092⟩⟩,⟨⟨Z293,(R u71 Z1171 71),Z2370,Z3501⟩,⟨(R (R Z540 u73 73) u91 91),Z1609,Z2551,Z3821⟩,⟨(R u71 Z748 71),Z1865,Z2799,Z3991⟩,⟨(R Z940 u3 3),(R u57 Z2070 57),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4145,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1017,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3320⟩,⟨(R u7 Z339 7),(R Z1231 u120 120),Z2411,Z3611⟩,⟨Z594,Z1712,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3926⟩,⟨Z794,(R u101 Z1901 101),(R Z2856 u120 120),(R Z4021 u90 90)⟩⟩,⟨⟨Z155,Z1106,(R (R Z2272 u106 106) u124 124),Z3385⟩,⟨(R u1 Z396 1),(R (R (R Z1444 u90 90) u91 91) u124 124),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3670⟩,⟨Z683,(R Z1759 u106 106),(R (R Z2698 u120 120) u124 124),Z3953⟩,⟨(R (R Z833 u25 25) u145 145),(R u101 Z1939 101),(R u57 Z3110 57),Z4071⟩⟩,⟨⟨Z185,(R u7 Z1137 7),Z2335,Z3469⟩,⟨(R (R (R Z490 u73 73) u90 90) u106 106),(R u27 Z1571 27),Z2486,Z3756⟩,⟨(R u7 Z716 7),Z1831,Z2758,(R Z3974 u14 14)⟩,⟨(R (R Z911 u81 81) u90 90),(R u56 Z2025 56),(R (R (R Z3206 u94 94) u122 122) u125 125),Z4103⟩⟩,⟨⟨(R u7 Z305 7),Z1177,(R Z2377 u106 106),Z3521⟩,⟨Z547,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3854⟩,⟨Z758,Z1869,Z2806,Z3997⟩,⟨(R (R Z969 u81 81) u91 91),(R u57 Z2083 57),(R (R Z3259 u123 123) u125 125),Z4121⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479316 ok2479316)
