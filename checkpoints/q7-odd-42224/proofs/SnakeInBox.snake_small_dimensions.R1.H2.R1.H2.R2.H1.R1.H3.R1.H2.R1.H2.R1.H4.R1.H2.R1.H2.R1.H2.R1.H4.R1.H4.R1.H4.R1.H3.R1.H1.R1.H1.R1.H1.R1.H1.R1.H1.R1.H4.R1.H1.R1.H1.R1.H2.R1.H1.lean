import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2479495 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 135252682358950) (lf 486445941139456068) (lf 125358687682646)) (node (lf 5704491029) (lf 44535120437257) (lf 139104127590573) (lf 5704491029)) (node (lf 53330676293663) (lf 121510330785989) (lf 8389607516) (lf 53330676293663)) (node (lf 11879620745) (lf 123709890928845) (lf 3342663) (lf 11879620745))) (node (node (lf 1188963496839159812) (lf 17114325151) (lf 9076870068535266394278) (lf 1188963496839159812)) (node (lf 17593863946260) (lf 1925339) (lf 131407344877742) (lf 17593863946260)) (node (lf 123708011454623) (lf 9076770979996205891734) (lf 9445881521099197104318) (lf 123708011454623)) (node (lf 792728653582860428) (lf 69825364418591) (lf 3342687) (lf 792728653582860428))) (node (node (lf 253969) (lf 55530505183301) (lf 128108541542600) (lf 253969)) (node (lf 120407060603027) (lf 53331750395977) (lf 679987) (lf 120407060603027)) (node (lf 11208532131) (lf 6376104027) (lf 3285391) (lf 11208532131)) (node (lf 8781505959783715651750) (lf 53332622934096) (lf 126454307012636) (lf 8781505959783715651750))) (node (node (lf 14027071633) (lf 1026932878649892996) (lf 68726792478821) (lf 14027071633)) (node (lf 6375596055) (lf 12470404365078758055954) (lf 2023655) (lf 6375596055)) (node (lf 15369281669) (lf 68725987057749) (lf 3277079) (lf 15369281669)) (node (lf 12953460881) (lf 6778806307) (lf 2064508) (lf 12953460881)))) (node (node (node (lf 1409359877) (lf 1107989973884518550) (lf 1062977070778040516) (lf 125359358771296)) (node (lf 17044108140563) (lf 468418346611146760) (lf 1957999) (lf 17044108140563)) (node (lf 53328528777233) (lf 120960574963908) (lf 140754468946140) (lf 53328528777233)) (node (lf 127555161342116) (lf 139103322218653) (lf 3260747) (lf 127555161342116))) (node (node (lf 110511187370117) (lf 4362584112) (lf 7047274597) (lf 110511187370117)) (node (lf 88520954929289) (lf 7315529805) (lf 7315726385) (lf 88520954929289)) (node (lf 106113677893777) (lf 119311441764553) (lf 141304359002305) (lf 106113677893777)) (node (lf 1433647) (lf 140202833862875) (lf 3252619) (lf 1433647))) (node (node (lf 1433759) (lf 55531042021381) (lf 8255299691) (lf 1433759)) (node (lf 18143888236565) (lf 5436416017) (lf 2023635) (lf 18143888236565)) (node (lf 1351717) (lf 6376087579) (lf 3178761) (lf 1351717)) (node (lf 4362477615) (lf 123709890961617) (lf 105564659515436) (lf 4362477615))) (node (node (lf 3422740499) (lf 179226167279687) (lf 7315693645) (lf 3422740499)) (node (lf 12819112095) (lf 14698602707) (lf 8389615723) (lf 12819112095)) (node (lf 11745419427) (lf 68725987057693) (lf 3178785) (lf 11745419427)) (node (lf 1466531) (lf 15772459235) (lf 138551351017536) (lf 1466531)))) (node (node (node (lf 4630814725) (lf 1432179870104141854) (lf 1062977070777794724) (lf 139654889193596)) (node (lf 10671562903) (lf 8560262138234951729288) (lf 7449927727) (lf 10671562903)) (node (lf 53330676293657) (lf 52232641372183) (lf 69827243532351) (lf 53330676293657)) (node (lf 127555161325704) (lf 139103053652125) (lf 3178845) (lf 127555161325704))) (node (node (lf 13490135177) (lf 141300197744817) (lf 7047274569) (lf 13490135177)) (node (lf 972865490711134344) (lf 7315496973) (lf 60480387940400) (lf 972865490711134344)) (node (lf 123708011454617) (lf 123709622493385) (lf 141304291655872) (lf 123708011454617)) (node (lf 4228243499) (lf 140202699579551) (lf 109961363914776) (lf 4228243499))) (node (node (lf 3288473609) (lf 117111747322053) (lf 15906726059) (lf 3288473609)) (node (lf 414348759850450956) (lf 123709085524113) (lf 2056371) (lf 414348759850450956)) (node (lf 6778363941) (lf 9224371956933029675162) (lf 3162383) (lf 6778363941)) (node (lf 4362477585) (lf 8302034753247350751392) (lf 139649520484396) (lf 4362477585))) (node (node (lf 1677893651) (lf 14362935495) (lf 7315497005) (lf 1677893651)) (node (lf 14966579355) (lf 46734814781461) (lf 17114833147) (lf 14966579355)) (node (lf 15503581351) (lf 105180088500219139439820828) (lf 3309863) (lf 15503581351)) (node (lf 3355738132) (lf 15772442787) (lf 126457259802696) (lf 3355738132)))) (node (node (node (lf 13221601413) (lf 17114341567) (lf 495453140528414758) (lf 13221601413)) (node (lf 14429708439) (lf 876635) (lf 13503584176538450182190) (lf 14429708439)) (node (lf 88521357631641) (lf 51682885550102) (lf 69827176415294) (lf 88521357631641)) (node (lf 128654538793122) (lf 69825498701911) (lf 3211615) (lf 128654538793122))) (node (node (lf 86321394720901) (lf 140750441922720) (lf 860233) (lf 86321394720901)) (node (lf 118757994471560) (lf 15906480325) (lf 1007699) (lf 118757994471560)) (node (lf 1335331) (lf 1008925627905638600) (lf 3195139) (lf 1335331)) (node (lf 12819243183) (lf 53332690051153) (lf 109961632350236) (lf 12819243183))) (node (node (lf 5436219409) (lf 125908377247941) (lf 1941613) (lf 5436219409)) (node (lf 2214846487) (lf 5839167571) (lf 1126035161941164210) (lf 2214846487)) (node (lf 15369281699) (lf 53332555816989) (lf 3326223) (lf 15369281699)) (node (lf 12953460911) (lf 9445746396616225063072) (lf 1753174) (lf 12953460911))) (node (node (lf 1946361877) (lf 44535120453701) (lf 139104127639781) (lf 1946361877)) (node (lf 35736342749213) (lf 46734747664404) (lf 17114816731) (lf 35736342749213)) (node (lf 11879637157) (lf 139103322218715) (lf 3178821) (lf 11879637157)) (node (lf 12013854871) (lf 59930162520133) (lf 125358553464916) (lf 12013854871))))) (node (node (node (node (lf 1204357) (lf 135252682358934) (lf 486445941139456036) (lf 126458199326806)) (node (lf 5704425477) (lf 468418346611163204) (lf 130307497500845) (lf 5704425477)) (node (lf 35736342732825) (lf 990910679573217476) (lf 8389492828) (lf 35736342732825)) (node (lf 15637815461) (lf 139103322218709) (lf 3162443) (lf 15637815461))) (node (node (lf 1188989885118226436) (lf 1144019871287591070) (lf 9076843046387410583718) (lf 1188989885118226436)) (node (lf 13745371906056) (lf 15705260236) (lf 139654017663150) (lf 13745371906056)) (node (lf 88521223381137) (lf 9076798002144061472918) (lf 9445881518900173848766) (lf 88521223381137)) (node (lf 1062946280693907596) (lf 12913153249393756520478) (lf 3211631) (lf 1062946280693907596))) (node (node (lf 385041) (lf 55531042054213) (lf 1925227) (lf 385041)) (node (lf 119857371906203) (lf 6510223437) (lf 67076786634802) (lf 119857371906203)) (node (lf 11476967587) (lf 6241869907) (lf 3293443) (lf 11476967587)) (node (lf 1450033) (lf 53332622934048) (lf 138548935098396) (lf 1450033))) (node (node (lf 7674638256168252833928) (lf 1026937276964839556) (lf 59930565189677) (lf 7674638256168252833928)) (node (lf 6375858207) (lf 14430150867) (lf 2023639) (lf 6375858207)) (node (lf 125905692565637) (lf 53332555767837) (lf 3326231) (lf 125905692565637)) (node (lf 1466419) (lf 7181492323) (lf 2080894) (lf 1466419)))) (node (node (node (lf 2483101701) (lf 1564735) (lf 1062977070778040484) (lf 126459138850916)) (node (lf 1252017190694215698) (lf 128107668971721) (lf 7449960551) (lf 1252017190694215698)) (node (lf 53330676293661) (lf 120960776315076) (lf 139105000063196) (lf 53330676293661)) (node (lf 1044931881714614408) (lf 139103053717709) (lf 3342667) (lf 1044931881714614408))) (node (node (lf 13490004101) (lf 4362584096) (lf 7047274597) (lf 13490004101)) (node (lf 119307817394327) (lf 6241755205) (lf 7315529777) (lf 119307817394327)) (node (lf 123708011454621) (lf 119311441764505) (lf 141304358772929) (lf 123708011454621)) (node (lf 3288719399) (lf 140202833862871) (lf 3187075) (lf 3288719399))) (node (node (lf 11678236816) (lf 11953868503918762827780) (lf 4501501009324950700074) (lf 11678236816)) (node (lf 51129505521685) (lf 6510223377) (lf 2023603) (lf 51129505521685)) (node (lf 3020202019) (lf 4501428942933745877018) (lf 3211529) (lf 3020202019)) (node (lf 35737416605713) (lf 141302345474257) (lf 109962706092076) (lf 35737416605713))) (node (node (lf 10403111059) (lf 179227241021511) (lf 7315693613) (lf 10403111059)) (node (lf 14966595743) (lf 14430134419) (lf 8389615707) (lf 14966595743)) (node (lf 1368227) (lf 68725718556749) (lf 3178789) (lf 1368227)) (node (lf 1466515) (lf 15369789603) (lf 116561655005256) (lf 1466515)))) (node (node (node (lf 11074084997) (lf 1432213954964602910) (lf 1892455) (lf 11074084997)) (node (lf 14429659287) (lf 8560262142083443769480) (lf 8523735087) (lf 14429659287)) (node (lf 53330676293649) (lf 51682885648454) (lf 69826438225983) (lf 53330676293649)) (node (lf 129204227498147) (lf 1826911) (lf 3195229) (lf 129204227498147))) (node (node (lf 900803498022609028) (lf 141300197744801) (lf 7047274569) (lf 900803498022609028)) (node (lf 118757994471574) (lf 14832771277) (lf 60480119504944) (lf 118757994471574)) (node (lf 123708011454609) (lf 123709622493337) (lf 141304157438144) (lf 123708011454609)) (node (lf 4228243495) (lf 1008928926708973726) (lf 116558433779736) (lf 4228243495))) (node (node (lf 5435957257) (lf 125908377215173) (lf 16846282987) (lf 5435957257)) (node (lf 87971467575436) (lf 123159329734856) (lf 1859795) (lf 87971467575436)) (node (lf 6778298373) (lf 1810525) (lf 3211535) (lf 6778298373)) (node (lf 11215908654132681342992) (lf 9445746397716005191840) (lf 1572928) (lf 11215908654132681342992))) (node (node (lf 46730922074131) (lf 15436677319) (lf 68726792429645) (lf 46730922074131)) (node (lf 12819095703) (lf 51132995510293) (lf 16980599019) (lf 12819095703)) (node (lf 1892519) (lf 105181121531399715726917660) (lf 3178801) (lf 1892519)) (node (lf 3355738132) (lf 1876069) (lf 138551887888456) (lf 3355738132)))) (node (node (node (lf 13221798021) (lf 140200686117039) (lf 468430992672604198) (lf 13221798021)) (node (lf 963857191877664914) (lf 181426532859980) (lf 140203773485287) (lf 963857191877664914)) (node (lf 106113677910173) (lf 9076798002144061571270) (lf 69826371108926) (lf 106113677910173)) (node (lf 59926672416805) (lf 53332690001951) (lf 3244383) (lf 59926672416805))) (node (node (lf 95118293082253) (lf 1153027620231053472) (lf 15638257893) (lf 95118293082253)) (node (lf 1270031589472165906) (lf 13758931085) (lf 1007667) (lf 1270031589472165906)) (node (lf 2617548835) (lf 1008925627905540248) (lf 3227907) (lf 2617548835)) (node (lf 16040468655) (lf 53332690051105) (lf 116558702215196) (lf 16040468655))) (node (node (lf 10805715081) (lf 125907840311429) (lf 7315742821) (lf 10805715081)) (node (lf 4228128799) (lf 6107603027) (lf 17114783975) (lf 4228128799)) (node (lf 125905692565667) (lf 68725718605909) (lf 3178773) (lf 125905692565667)) (node (lf 12953460909) (lf 1859683) (lf 1835104) (lf 12953460909))) (node (node (lf 1677893637) (lf 40136939708425) (lf 130307900350637) (lf 1677893637)) (node (lf 53328528793629) (lf 50583239688212) (lf 2072701) (lf 53328528793629)) (node (lf 11208532105) (lf 139103053766869) (lf 3227973) (lf 11208532105)) (node (lf 12819161239) (lf 59930162520101) (lf 126458065109076) (lf 12819161239))))) (node (node (node (node (lf 1335429) (lf 135251876954262) (lf 468429893160960036) (lf 138552827412566)) (node (lf 83418980732527781374738436) (lf 468414498119122952) (lf 139104127393965) (lf 83418980732527781374738436)) (node (lf 53328528777241) (lf 120960776315090) (lf 1153060609606910172) (lf 53328528777241)) (node (lf 15637717129) (lf 123709890928797) (lf 3195211) (lf 15637717129))) (node (node (lf 9731907717) (lf 1581121) (lf 9076870067985174806694) (lf 9731907717)) (node (lf 17593863946248) (lf 5436448837) (lf 7449976881) (lf 17593863946248)) (node (lf 106113677893785) (lf 9076798001593970114710) (lf 9408965512754617893054) (lf 106113677893785)) (node (lf 1062944631225090188) (lf 12913288357932669026334) (lf 3244399) (lf 1062944631225090188))) (node (node (lf 148437157003280) (lf 55530236715013) (lf 7449976939) (lf 148437157003280)) (node (lf 119857371898002) (lf 6510223433) (lf 2056439) (lf 119857371898002)) (node (lf 12013838499) (lf 6241869851) (lf 3326211) (lf 12013838499)) (node (lf 35737416622125) (lf 53332622835744) (lf 139648446742556) (lf 35737416622125))) (node (node (lf 1543675923) (lf 1630279) (lf 68726792478765) (lf 1543675923)) (node (lf 10805829787) (lf 14698586323) (lf 2056315) (lf 10805829787)) (node (lf 1368103) (lf 68725987057741) (lf 3195163) (lf 1368103)) (node (lf 417827) (lf 6913024035) (lf 109964048269376) (lf 417827)))) (node (node (node (lf 4630585349) (lf 69823350956079) (lf 1044961022799544484) (lf 139653278580836)) (node (lf 1252047977422446610) (lf 7969930299079227113608) (lf 8523735147) (lf 1252047977422446610)) (node (lf 35736342700049) (lf 1761367) (lf 140754468831452) (lf 35736342700049)) (node (lf 127554490237064) (lf 121510330736797) (lf 3244369) (lf 127554490237064))) (node (node (lf 10268844169) (lf 35738289045536) (lf 57731273498697) (lf 10268844169)) (node (lf 119307280507017) (lf 7315497029) (lf 60480388137040) (lf 119307280507017)) (node (lf 106113677861009) (lf 123709622509721) (lf 141304224555201) (lf 106113677861009)) (node (lf 4228259887) (lf 123710025162911) (lf 3219847) (lf 4228259887))) (node (node (lf 3288473613) (lf 11953940561512800755716) (lf 16040960235) (lf 3288473613)) (node (lf 144131132739452940) (lf 12396644407632368042000) (lf 2056419) (lf 144131132739452940)) (node (lf 6778298403) (lf 14832853147) (lf 3227913) (lf 6778298403)) (node (lf 4362477613) (lf 141302345441489) (lf 116559775957036) (lf 4362477613))) (node (node (lf 14161240211) (lf 179227241136199) (lf 8389501005) (lf 14161240211)) (node (lf 10671579287) (lf 981902380739747986) (lf 8523833451) (lf 10671579287)) (node (lf 15503515811) (lf 68725718556701) (lf 3211559) (lf 15503515811)) (node (lf 409636) (lf 15772475619) (lf 117661166649416) (lf 409636)))) (node (node (node (lf 13221568645) (lf 12953575599) (lf 61029808365639) (lf 13221568645)) (node (lf 10671546515) (lf 8560262142083443753096) (lf 69826438324327) (lf 10671546515)) (node (lf 87045020344130017658339344) (lf 51682885648406) (lf 69827176546398) (lf 87045020344130017658339344)) (node (lf 129204361715875) (lf 53332690034775) (lf 3244381) (lf 129204361715875))) (node (node (lf 9887797112474236461060) (lf 106115624206496) (lf 860261) (lf 9887797112474236461060)) (node (lf 118757524684936) (lf 15906513101) (lf 59380607877168) (lf 118757524684936)) (node (lf 8264866511433774596240) (lf 119311307448473) (lf 3162371) (lf 8264866511433774596240)) (node (lf 7449468967) (lf 1144037465621479582) (lf 138548666662936) (lf 7449468967))) (node (node (lf 3288604689) (lf 117111478853765) (lf 16040943787) (lf 3288604689)) (node (lf 120956816408716) (lf 123159329734800) (lf 1859763) (lf 120956816408716)) (node (lf 10773348923200854310916) (lf 53332555817045) (lf 3244303) (lf 10773348923200854310916)) (node (lf 11879702701) (lf 9445746397716005126304) (lf 1638472) (lf 11879702701))) (node (node (lf 1946329107) (lf 15436792007) (lf 68726792429613) (lf 1946329107)) (node (lf 14966841503) (lf 50583239802948) (lf 16980599003) (lf 14966841503)) (node (lf 15503515811) (lf 105181121517887267174711324) (lf 3244351) (lf 15503515811)) (node (lf 294932) (lf 59930430972003) (lf 139651399532616) (lf 294932)))) (node (node (node (lf 882795696314450053) (lf 140200686117023) (lf 495453140528185382) (lf 882795696314450053)) (node (lf 1253401) (lf 1794253) (lf 140203773452463) (lf 1253401)) (node (lf 106113677910169) (lf 8191327264458147414166) (lf 9445881521099734106302) (lf 106113677910169)) (node (lf 216197523944275980) (lf 69825498701855) (lf 3277151) (lf 216197523944275980))) (node (node (lf 95118293049477) (lf 140750441808032) (lf 15638257865) (lf 95118293049477)) (node (lf 1270064574955216914) (lf 15906480269) (lf 811091) (lf 1270064574955216914)) (node (lf 3422855203) (lf 1008925627771322520) (lf 3252619) (lf 3422855203)) (node (lf 12819226791) (lf 53332689952801) (lf 117658213859356) (lf 12819226791))) (node (node (lf 11879456905) (lf 125908377182341) (lf 8389501035) (lf 11879456905)) (node (lf 6375612447) (lf 5704933395) (lf 17114783959) (lf 6375612447)) (node (lf 11611185285) (lf 68725718605853) (lf 3211543) (lf 11611185285)) (node (lf 11879686289) (lf 6913040483) (lf 1867876) (lf 11879686289))) (node (node (lf 5704458261) (lf 57729259986953) (lf 139104127639725) (lf 5704458261)) (node (lf 35736342749209) (lf 121510599237843) (lf 68727664902236) (lf 35736342749209)) (node (lf 15637733541) (lf 121510733455517) (lf 3211591) (lf 15637733541)) (node (lf 16577257623) (lf 55531981545509) (lf 138552693194836) (lf 16577257623))))) (node (node (node (node (lf 10872832132) (lf 135252682260630) (lf 486445941139210276) (lf 139652339056726)) (node (lf 1237015) (lf 468418346611163144) (lf 1067481769849749676) (lf 1237015)) (node (lf 35736342732817) (lf 118761551708356) (lf 140754468946156) (lf 35736342732817)) (node (lf 96768164659336) (lf 139103322218701) (lf 3244363) (lf 96768164659336))) (node (node (lf 10268778629) (lf 35738356162593) (lf 1908841) (lf 10268778629)) (node (lf 17593863929864) (lf 6241787981) (lf 7449747505) (lf 17593863929864)) (node (lf 123705863938201) (lf 123709622509781) (lf 141304359002337) (lf 123705863938201)) (node (lf 1062946280693858444) (lf 12913288357382577635358) (lf 3285391) (lf 1062946280693858444))) (node (node (lf 1433745) (lf 55531042086981) (lf 7449960547) (lf 1433745)) (node (lf 1286173) (lf 53331750363153) (lf 2023651) (lf 1286173)) (node (lf 8338730055520019054755) (lf 8255168603) (lf 3350935) (lf 8338730055520019054755)) (node (lf 3288719405) (lf 53332488618016) (lf 1409068) (lf 3288719405))) (node (node (lf 1812111379) (lf 56630687899719) (lf 8389501029) (lf 1812111379)) (node (lf 10805829783) (lf 14295916691) (lf 8523849851) (lf 10805829783)) (node (lf 161631296610338) (lf 53332555702301) (lf 3244315) (lf 161631296610338)) (node (lf 417811) (lf 15504023779) (lf 117660629778496) (lf 417811)))) (node (node (node (lf 4630683653) (lf 69823350956063) (lf 1062975421309026468) (lf 138553901154406)) (node (lf 10268893331) (lf 8560226109437932765320) (lf 8523735143) (lf 10268893331)) (node (lf 53328528744465) (lf 47834326425623) (lf 2089087) (lf 53328528744465)) (node (lf 127555161342088) (lf 139103053717661) (lf 3277139) (lf 127555161342088))) (node (node (lf 13490069641) (lf 4362469408) (lf 860263) (lf 13490069641)) (node (lf 87971199107208) (lf 7315628109) (lf 60480388137008) (lf 87971199107208)) (node (lf 123705863905425) (lf 119311441666201) (lf 141304291885280) (lf 123705863905425)) (node (lf 7449485359) (lf 140202833862815) (lf 1245208) (lf 7449485359))) (node (node (lf 2214731785) (lf 11953940565911115702276) (lf 16846266603) (lf 2214731785)) (node (lf 414348759850500116) (lf 123709085556881) (lf 2056403) (lf 414348759850500116)) (node (lf 3020201989) (lf 14967070875) (lf 3244301) (lf 3020201989)) (node (lf 3288702993) (lf 141302345441441) (lf 117659287601196) (lf 3288702993))) (node (node (lf 945853788618670227) (lf 127008023060679) (lf 8389500973) (lf 945853788618670227)) (node (lf 12819095707) (lf 1744981) (lf 8523833435) (lf 12819095707)) (node (lf 1433767) (lf 68725718491165) (lf 3227943) (lf 1433767)) (node (lf 409620) (lf 15504007331) (lf 125357748158536) (lf 409620)))) (node (node (node (lf 11074117765) (lf 12953575583) (lf 495453140528414790) (lf 11074117765)) (node (lf 14429642899) (lf 745549) (lf 69826438291503) (lf 14429642899)) (node (lf 87046200935750735069642768) (lf 47834259308566) (lf 69827176546366) (lf 87046200935750735069642768)) (node (lf 128654404575394) (lf 69825498701915) (lf 3277149) (lf 128654404575394))) (node (node (lf 9887797121270329483268) (lf 140750441922736) (lf 7047258185) (lf 9887797121270329483268)) (node (lf 972865490711134344) (lf 14832738501) (lf 1007715) (lf 972865490711134344)) (node (lf 8265006124671624773776) (lf 123709622395033) (lf 3187075) (lf 8265006124671624773776)) (node (lf 7449600047) (lf 1843297) (lf 1277980) (lf 7449600047))) (node (node (lf 5436088337) (lf 125907571875973) (lf 9224444023324234498218) (lf 5436088337)) (node (lf 120957017759884) (lf 1728595) (lf 1728691) (lf 120957017759884)) (node (lf 11611185315) (lf 68725987057755) (lf 3260687) (lf 11611185315)) (node (lf 106114751783085) (lf 9445746397715736690848) (lf 1736788) (lf 106114751783085))) (node (node (lf 5704425491) (lf 1646665) (lf 68726792233005) (lf 5704425491)) (node (lf 1318945) (lf 50583239802900) (lf 17114816747) (lf 1318945)) (node (lf 15503581351) (lf 123709890978005) (lf 3277119) (lf 15503581351)) (node (lf 12819259543) (lf 57731139264549) (lf 117661971955796) (lf 12819259543)))) (node (node (node (lf 1122313) (lf 17114325167) (lf 495452590436827174) (lf 1122313)) (node (lf 144128933447761928) (lf 1925325) (lf 139654017663206) (lf 144128933447761928)) (node (lf 123705863954585) (lf 9076798002144061571222) (lf 9445881521099733975230) (lf 123705863954585)) (node (lf 486415151055323172) (lf 69825364451415) (lf 3318163) (lf 486415151055323172))) (node (node (lf 112711552966797) (lf 1613893) (lf 15638241481) (lf 112711552966797)) (node (lf 87421711769747) (lf 1712209) (lf 811059) (lf 87421711769747)) (node (lf 6644080675) (lf 1794139) (lf 3260675) (lf 6644080675)) (node (lf 16040583343) (lf 53332555735073) (lf 125354795368476) (lf 16040583343))) (node (node (lf 11879587985) (lf 954875284611965060) (lf 7315742765) (lf 11879587985)) (node (lf 4228112407) (lf 6107619411) (lf 2089207) (lf 4228112407)) (node (lf 15369347237) (lf 53332555767885) (lf 3227927) (lf 15369347237)) (node (lf 106114751766673) (lf 7181475939) (lf 1884262) (lf 106114751766673))) (node (node (lf 1946329093) (lf 57729796874309) (lf 139104127590605) (lf 1946329093)) (node (lf 53328528793625) (lf 119311307530437) (lf 8389607532) (lf 53328528793625)) (node (lf 11879637129) (lf 139103053766813) (lf 3227975) (lf 11879637129)) (node (lf 104465551376534) (lf 59930162274341) (lf 139652204838996) (lf 104465551376534))))))
set_option maxRecDepth 524288 in
private def p2479495 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1dbe088822e8edb018c2c3476b81fe167606f80a08a8316442a042a5854e0a9417d459785860d7c1e0459185ee0aac17c45418a82165c1b940458ec201142ab85910b3a0e8c16c864705ee0aac1b94769802214e42b647678ec20e8a3b2c4810a151d8e07e80e101411d8616d834105ed1d7e1cc808c86970b6c1aa839706951a4e349808c8ebb036c06e85188cf719ec207475b891e14523acc45b07be100a3abc2db06aa0bda3aac23d0472085c0eb4753873a02323a8c20d041e150a0ddc1bb09411d3e12184048e9b0d541af829a85830b1c160874a84d7150c2bf826a8e970e5c1ce86388e930b7417b4747890a11f415145ad858618e22d5c5090a1a13cc27a8485054516a626783048b4f072422e86388b3f07740ea804a8b27076c11a458f87d21362031c1e503ce14f2012c02500c516161f084c28ad7140c27f835d06de13a42c341558e0e14f42b5858708e60552000c59f000114fe2d3853e8adf16a42b7455f8b52157a2bfc5a90afd15562d685848a7316b429c45518b5a164a022c5ab00890b862c782e0808b154402245438aaa0112000c543000114fe29f80008d330cd434c469588561a523a2c2d100951d0e24786828e831bb428045578aae0112349c0010d2615722bbc5770421102e1f3840a8a7314e4000473f891e145a297c3930a4906e61db852e80bf017c0dc473d897e100a39dc097040514d600081550a6a16ac2b5473186da1cc239cc193028d14ee000853b0acd1cde01380b68e6b138c04c82028e67134428f471b8e36147c0b784d104011cc6040870c8ae7024c18e456980fa15ca1d0c02d01710e7e1d0839f0c710bc617882f486470c8c0224279878209e41894115808a0454191c5510b5615a218ec31d09920c8a397c07d0e191cb629b85788aef15dc02245578b4e155a395c5db0bc61ca61cc85d885e312f417884048e4f0d4c3884725810e1a2a391c203040202443374721812602ca38fc42f087217c238ec217042a012a326c1e10c991c6e26f85210a3e1344229820102e61282110c21f0442012a38cc093016d148e01680628a43148c26285208e2f140425c82f4802b00540c34715858a12d2353c02b0d4d1c4e23785028e23139c280470f80fa077a386c67f03dd1c2e017818e8e130b7c1ca83128e0f16ac29a80008af716a42bd454d810e0c5a1dac5a90a990ba6190832305d20ed2382c08103bf077c0f7458b86d2140214dc58b05351c0e22c850a8e0301f40f7430389920c0a37fc38f06091bf603c81ee8ca70b8c1948304837b081410181bd0ca51bee10582088df301f405346f788ce140a37ac149030d1bce26282008de30f8c1f2861a8ddf0d8417b46ed89720bda375c2c5051115ce0f881df89820bda0ebc1df03ae012a0e9c1d30ae60112374c105078d1b9e30e8673099e1b9a2a9c55300891b9e12c83088dcb0f7420b46e3812602d2370c10b045d1b7e16c82f68dbb0aec20746db858a0f1a2c3c58705351b66081822a8daf0b6417a46d581260c82076c07d02220282035c06b01d91b4604086d08c87190c20246d38486191a368c3630d9f090c17d46cd84160802365c08704051b2609280d68d8f133421f840a8d8b05240f846c3812e0812360c07d05f11afe04982028d7b13c42f146bb839a08ba35cc0a9030d1ade0b582008b13165c2a0c29b0a821622076c0ed01891ad612b840c8d67021c05042b9896e100a12fc6a102c20634205840d0572005412f4625823e1892358c09304091a8e1bd86a28d5f01f40fa46ad825a078411d46ab808a084c2bbc5570b4e15da354c46709fd1a9e0b0818c8ab7017c02540858002021429a85ab0ab51a9612c83028d470b9418446a182c20974206469f8122012a34ec0f704551a6e1f484088d3300a412a82908b07017c0dd804a8a6f14dc2c1829a8d2f123c1cc851a8d2b0f7420146938b5a14e2348c2cb09691a3e13a843d04e11a3627384fe888b1114223840081e303c41a783b48d170b6418a4689850a014c141468783de1a1626082f88d070f7420c456383b6158a32fc1310cbd1a0624a85148cff12ec280467d891e12b233dc4cd0a1516162c2829a8cf3149c33bc3ab09ba147a2b1c157030d151e2b1829b0a8e162a33ac3990a3119ce27984f5054519c60c78141032119be0b7804a8cdb05640c6466b8902102a334c051045d199e0b9818c8ccb13c4282466389ce11d427f46618972140232fc52d04791976129840c8cb705ac0f482048cb3086426f851c8caf0f7421584048ca305bc32882150cab132c10341b98372194e074804a8ca308540ff464f83b205bc0c7464d83b2012a004c00903e9192e283850d09e61872324c4d3060d191e16c82f88c8b09bc21145658b5a1592321c4bd05f119061ee84048c7f1204283463d866a02d231dc2e700dd18e6022829b0aa616b42c242ff89a60bfc2064637871e142231ac383060918ce17183208c630d8c08583c28c5f0f9c21d84208c5b0e3c285462b85c60c6a314c2e70609189e1b685008c4b04bc025411d823a012a2acc0450a8e1562311c14903d9068e0d381a302860662310c1110455187e085822a8a7b000429dc53d0a7518761bd838b0545186e000829b0a7616a42c345458002151c2a245738aa216ac2b9461985860d9c1e3461786b20e541e1461584a60c0a309c1cd0451) (ReplayFast.packedGroup 6 0x40c115822f0386082c03c8001087a05240f1817309c208240c58087003e027a026c03702a2171c0a9814d0292000413b816d08560d142ed83f9093216bc03c810303de08bc0f38063035214e42b3854b009a008c3dc80df013d0fe61fc8228893300c41988499030e07542cf8625052912660b786250171101e08387a6868b10ac01b8153029a0524000816d021608ac11783450b5e00c4085822f038608ac0d681d1030e059420c848f094e1aac07183c4868b06b408580790ed6029c02887b8859301443554295812202da073c0b901ce02d2065c3f502e6063c02f80b8806f000413b816d03da07d40f281e700fe1c1c2bc843505de101420182ad0495000606580010baa10dc0b681ed03ea10140f281e7010201e403f823f048214f42eb85af006e176c085822b019a0d64068c7590b0d03360d683c7078601640718542819700042ea843702da1b842ed81ed03ea10140408079047e175c2d7803786660c2c1a983830cfe1782000c5d5086e05b40a680cb082609cc16485d700021b842ed822f045203e408181070b5e0ccc3c285d904ce105c20d81b702ce15bc2a140018592175c0a9814d086e05b401b807500f2000429c85af0ae2033402c805105120a1c11f82670bb20a541958306819b05b421b81a90592175c0a9814d0aa603e41fc820f01c6178c3d481670bb6106c3158792806f06a40a9814d02a207bc0f38063000214e42a785670ae2059c20c8407048201342a9803701f2122c06680d1068a161a026c041020e013406680d1068a02f2203c4a508010fe611580f9020e06a42a1853d00c61dea0d4c1af03561062065c153029a05242ea85df0196070c0d4807500f214e41fc822b01f2041c0e4855287f3177c270820b0b5e070c0a483f782e6081c1008187011e07a41ecc027000d06a60f781e300c605cc27081a90b5e040c050822b010e1bea0d4c4e102e6078c1fa820b040a061c1158091005a03e4083804b0352150a065c3d90bc2032c11481ef04160fd2065c15102a6053403a853d045e15ac06584610f9605521ecc4370dc2176c0a9814d02da08bc08181070b5e08a410583d90bb21b4c2eb833307060fd40f780750b520c2c29e823f0ea210042f184590a4e14121fac1e307c305cc270820087b30cb414a82c90c6a175a164c08104861a1a14ac2d705c6175c040825184860be20b6c4bf07c205b412885d5086e07bc0f6807500f201fc1fe85390a960a2401081070cd109461ee85df087a05b41ee85df097e10d40f781ed00f205241fd85af096a00c40e18173031505b625f816d07ee07b20b6c2bf07ea17841ee85df07be12fc1ed867703de07b40408079029205442eb85af0b8e0b242ea8335087a00c414a829304a2095413785d902da0c141c185db02160b0c1ec416d89ae0b9c1728007054605b439c42c987ea178425f81ef0102175c03c85af0cee07b41fd85a507be0f7416282c90bb60e0c199830b080e08a42578751036e12621fac4b709fe0fd41fc84bf03da0fec3de44078392101a3bdc07503dd19de25f83e103de01d403f853c880f08fc3bd85db086e101c07c84ab045610043de820b01be038c10784bd0bc20c542f185d90a4e13c433b440780b208fc21b84070aa51f6e0a6853c880f12ac2008407097e04fc0a981ef00ea14e23bdc10b0db610dc370810b04560d641b382c5035a0f1414480e300a218e422d877a8da7020436947d986fe160a029c05100a612d22c1c391054503ae10c84df047208dc07585828faf003412747bd8f7a13fa027c053009e0f123eac13b03d91196274846509fd1bbe233868c8cc30d8433086ee8fa7125431c47d1829a07b22d3c1d108da169a3e7c26706310e962cc83a48f9b0d5c3e5c4eb0a011f261b287c788da140a3e2c50109fe0abc1ab85868f87044c11747c181ee02ba3dfc39b072a18e23dec4b708011eee0fa81ed00f6018a3dcc5530a8614e4031807103dd058e39e81ec81d7039c07581628f6f11842c347b388ba1eca3dac1c90b4e18e43d9c4e909fd1146249848d0c71069e221861a83430b14218867c8333057401e81a7034211440cc47b182ca10720adc15b0b8d1ebe032808a8f5b10c413382868f57157c045474388521d0a399c3610a05058e399820282b7056c0b1800686431cfc25b841685d30c7419082e909ae03d439a47a9858a0f123d3c1d1045d1e8e27687a28f4b0b641894683831e06440b2817302be177c34185dc8f4713bc31c47a1897a105a3cfc3ed09b10dee1bd83048f3b13bc28a479b84aa0c1a2d6c2cb0b591e6627a837b0a111e5e2d585c68f2b11ac2e3479384ce1762325c64b0b5611f430e479188f21e3e23f82a28f1b0f9c211478b89ae0c123c4c10104551e1e0a981f08e8b15fc2c343d98c2e161a1e9c3d307b20ebc3a241778e3a080410181770d3d1e1627180930c651e0e0f4864983d6001a206c2530c921032315c4dd06660eac3154781873214523bfc401097a0bd2223c44709850b8628a84c307320b823bec2dd05f1038606c80e107851dee1ef84008ef3161c1f0853c8eef00f406b4775821a08ba3b9c13f09850dc62468516856316241b8419f86d611b427e419d821a150a01ac19f033a0ac401a4089820a0282039c073011202822d1c5a3093111a6234845b07fe0a6c2a282dd00e60be23b8c5ab0b91)) (q (ReplayFast.packedGroup 6 0xbc436740f18156048c0de409785d6025c03780f10acd1e7e279879e8fbb00c405a4689850a1a24010425f89aa05cc12f878280bf05cc02f878304091f4612e8306840f05cc10347cb82e6081c0c747c382e607fa08ec12d02391ede105822a8cd7057c33547b58246012a3d0c49d08411e4e11087228cdb05ac336403982c200e400e4137808e04da347c58f04b1017e013817303fe0814009805f015d097e21d825e884b009c05a4421884a1a3c21040eb8a5213c4075478d88f2103a009c17300261e0a3c2c4f70b1d1de621d83e70d421e0c26c4775887210d42f7447585de187423a476b84da0a0a12cc259054519661c5847f0cc9095612a830a81d703ac32c46378d7a18da3a7c0df01491ce60d687b88e6b021c382c165074f082c0ff434d878e0d041d340cd819a08aa062c0d301ae0d34062405d88760f9c18e825f00b91bf611982028df7094c18546e187860a9c1e244758bfa11d42e146dd82221aea09ec7010d5e130409e82f900221ee436ac1d10ee91b4e0e8822c8d87044c3d346bf82ca021c0ff46b7858a12ca359c26706250dbe236836f0a051a9e1cc868a8c97192c0fa469b89721d6a341c087063119de27186be8cd3016431c465f8ea2072c3e1465780c61f4429e4655841608a2325c07f00c5034603e878701a207c2322c4370486038231ac519036e1452319c4cd0a3d02362ab856101190c8e23983650a05045e19181168c4b0d8438844cb83a21ed2147c161051d0666002819884bf189412f41f9899607e20c8c43f032111a626f84688c57138c36a434b89de0d2a1a2c4e30689159e27185668b17094c183443188fa141a211c267058a10c41414245848a054c20244118862099c15ac7a1062d0a3e21f8257051e0ad4208439582e613842d5426f83c20e52128c07d04a100be21e84e102e609bc017842303c207642c5402f82e610f401786448c4b10fc353402f89aa131c0b9843d005d188e129843f0d3516ae21d878c8b4b13cc23c850681a3053406841f989ae07e4192458b89aa1c7439a804a80bb0174019818c8ae30e44286456b8862123c15e456785d6025c192442d885a0f743a74563858e0f122adc1a70f8914fe1cc867509720c4a079c20501e6080229dc4e70a29054623581510d2912660f5809a88eb0e341be82a288d305bc10f820080270624009818e88c707a435b428f8056095c147446188de1a32017c201031e00bc38e444b841a125c28b4191805605840c842b5856a0b52214c48909610fe62f381cd0b9d0fde1ce851887bf07ac38e83df00950fd61ee842908310f7e04a8202872b00bc0c8417583d205d4102405d831201740c64359810201e42d9434989ce162a1a2c1eb0d850c760b08159000d0b8630685f50da217fa0ffc65503fd0af61338399082e12dc28a40e581ca156a108c2bd0db9069e274846109fd05de0a8816281c30be425e840081a30ffc23482db05f1033e1ac8397078502f616283c080eb0f7c3bc4037899e0c22000c1a70bc205dc2ed803706c60d9c1ac83530002174c05e81ef03da01d403f8151029a14fc29e85c70b0e16ac1ef85290bc6123427682e0817b10d40bb85db006e0d9c1ac80bd03ea01fc03180d0817b12fc25d81a70bc205dc2ed836706b20d4c00085d302a2054c2e380630b5615d42c385290bc6123422d85170a2a112c0d880e3042100de0bb85db006e16bc03c81050dfa07d405080cf078607940f3815301c20d2405e40378002174c01b85df02e61384103831d005a1c741fa862307ed0c7600085d3006e177c0b984e1040e05dc2ed87050bae0c742ea818702920b1436d81ed078203dc1fa839504321caa103c1e103b21c740258091040d0c760b9843d00620cd4327818f03c204741a240378002174c0bb85db0e0a175c21a81a70bc20fcc20983dd063a00dc2e381db0c9614a42f1848f08321a0c0b28441030e158c0ae80070197023c31e4037882605dc2ed87050bae054434a865703da07d41568463098207940f3807f006e14f413b858704e6032c2ec83d38126138c1958632863b104c00f80310baa09cc16287ad078217641c9809306560c7205ec53b01790e5604980ae82ab0da428185010cfe13ac230847503da1c340a6815300ea05521aec36900f21c321a2c1e103b20b760258091016505de0bb85e1034f0b740a68153034e07bc03a853d0ad611cc230858705ef0d743e541a7897619fc03181a685bb07d40f6807500fe12ec0f2867f0a7a069e27f835d06de1eda0c5c1ed097613fa0bbc435031605dc2d7418b8002174c296818b0b8e05440f681f5097e020420185d708b20ccc1c185a90a09062e0ed865e82ef00042e9852d00f207d40a8814d02a6171c32585d70b560d4c1c3837905ee0bec15182dd05b6091c0d3416d86b20e5c1e040cb872a09e204fc4e102ed00de38385790495000601b85d7013e177c02685db08560204000827702da07d40f7814d02a6078c0f3806307f214e42a5870506a60db42f080cb0b5e040c053822f00a2008a065c20b066e101c3a885e309be149c3918047025e0f4a04fc0370bae020404f85af020607bc0f1822b041605cc27086b30411027e0008031087a00dc2eb8081009a176c19b80cb03dd01361b18704806f000401b8149009a177c21e809f0b5e00c4333409f80f207bc01b804d0bbe) (q (ReplayFast.packedGroup 6 0x5740034175816a02cc31880270f0606f2056c39f0159046634e85f6805300a42e940e987320c5425c87de819f10ec18e8666812f17641cc806500c205cc3ef84b9062a021c07480b280530194014806102e613842ec83990fbe12e418a80870cb60814212864880c305cc2708093068a196c212800680b717e402685be80530464030806500520e6404b85c102160f143708789045e08ac02c820d00b61e8c2468780812f0e64215809704ce033c2dc82790fb900a60ba8028840700c412b411980c200a4271827500ca080c08c80310526095e129843f05210466271809d04ae180c2f885c10732042408581190ef61e242af822a84af05d41cc80cf0b72155c2198096840716ac030c0290992019437f8061040600c4032856d02e905460a885ce8407177c21581750732025c13385d482eb138c2ec40618052138c13a8065040600c42a3825700ca132437f84e3098a05d403042578c1610fc148866d04ae001a0bac399098e02742eb85dd0d1610fc0ba866b0b8d09e6043829a8407019401484c90dfe00a427184c5040617ec30185f10732125c13c420389c617642eb85610ba9018630086cf06fe0e4415184790a62141a014c0610052080c17480010b810ba62ec80cf0b6d080e014809300ca080c01880b701d20594030853f05d2099422583dd0856106a074c0e903fd00a61018065005214ec01885d90adb0e642eb868b010e02d21fcc1510b99080e032827305d215b42ec406180ca0fe4101860f04ea0184149c60b0b7e033c3004061806210fc33682930522095c0038783011e02dc03081bc8c1f0194014453f812618f2101c06504e60ba42ec85dd0b56080c26b81eb03d21f440034203873204640438203041614fc30f85568b5716dc2c1c04d0bad0fe603283f90bba00e60188547087e19b4003802904ea00e22a3c08f01690fe6032827305d20fe4300860b0ad617ba1fcc3f9090214c42a343f980ca09cc174871f07f215b62ef856b0ba90fe62f6860307f2123c35b45478c7e143427984f50b05025e341809685d3024c174453b871e16a4367451381be0c5224ac60f0bf5112e2d585fa84f30b6413c86d680b71b8430b86388053138c04982e900b602d413980290f05016e2718093016a02cc02d81bc819f042c1cc822f0f1208ac1e286e10c2e033a1cfc4e707321c441b28357089614ec3c484950c72044c11780590789019603285e2864b04ec20d431982ae167c0c3422382a2174209bc39f0eb503a6074813704450a3e0b7818680cb01942ed403984ae00e414742df8a7215b40b342c78e22181204bc313097212f428c87050835019603285d280ff009c3374065812e019403f82c7065e0cd42fb85fb0bfa0e64273875a858f01fc04b80650c4a1ca4078c09d00d303c42ef85e10f121a34388853b00d20abc1ab84950a8d01fe04b806500fe021c04982bd066a17dc2fd82c187320a6e34d831482330a6c08c85f085370a6c18a831909720b7c2ab85190a2a112c085820f092a08bc1e286e10cd10a6e2f685bd021604243c4822b041a0a6a15ec72b01e3177c2ea87cf0bb101fe04b807f066a175a067c20d00b21e8c340863880ff025c03280cf01e20e641cb86250c0617b42de843302161dec115820b041a144c0ff8165083212fc1f181ef058201fc1e383670de103c6067839300ca09cc39584e3064a135c07840cf80ca033c2ef41198b82042c3d440cf812e019408c86250b6e187c3c4810b019e08341e286e10baa176438f82c70fa60af214dc6e10b7a1e8c2ac80cf0a2a125414d411980ca025c3128339071e18c408c81eb0c7602fc37a41198c621b3405781190deb158c2ea85d90416099c29f46cd803e009c003865b09920c2411f85d50bb21c7c13382848c6300b431846258656175a307c6250c1d1a7631286048cdf02bc1ecc1190f69025e04b83d9065e021c394868b0bb1197e3e083c28c63048c057449786a61b3a1ecc097065e0bbc1ec8497073218c42db43d9806202bc1978065024604642b185df04161cac1ec45638cde07fa1ecc48f0a35025e032856305de0ce404984e304e6025c26b81eb03d20c941c983d906c616da04bc2ef0672024c2718203040a05ac105806504e6025c3d746078d3a02ba2d5c04d0b81158e1778339012609cc07881eb03d2001c01380af01ee048c08c804b02de1edc0ff43d98ac60f0a078c09309c60814078809702d60f622b0c2670f49157e3d587508aaf170413385b8892f16f402685f682eb1e2403485610abe197c3c4851b0456125c0898556818b031407780d2815b181435385fc810b17842e386630bb901962e985db010a05cc27081750d9a09c42d580650b8a181c2fa860d021610dc117822b0c321ea436181c90386082c3df87c30eb202b437a406589c205cc0ba86cd04e216ac03287e180021772042c0c70bc60196366817309c202740ba833904e20bbc2d585d9073217742ea84370fbe12ec25b84b903de07b41228315029a019404247df873205cc27086750a2a082c244820109aa1082366c17309c200c421e8667031e05240e181ed0452078c366417582e6024c1a287c302ea082c3d7c22b0ac703dc1ecc3d9015d042608485628ef7079c3bd4789841e1e22034c7af011601a40f747a587321e92325c64b03d91b3e298850882eb13840ba42f18486) (ReplayFast.packedGroup 6 0xfb61f685de87cf0f9c2ef4275882609d2220c413088109ce209827286cf10d425942f184161cfa0b6c031012614bc328811c82130d8437b40fb8a86150431c4065858a05b4032839906ce0f1408480fb08a20bc425944fd89fa1ecc346850306ca15542d1454d8392089c36d87a906ae038c31c40ab823a02ac3284203866a080a2a3c0830d0e00440fa41f18c86161c124806303e115060ef87588a7f114417884ae8a7706dc259452f865e1c62195c2e306560c12212c07b084901460f781e503ea044405080a7045608bc06f805100161ce227ec4eb06ae13f228cc4c70c6514461b186e8847b08f411c82170c9906f60f4816b037a0c6227cc08f03d618c418c44b982c2001a24ac6a30545082623787b309fe140c25a84eb077e0822014c10300f21b640f7822f041e08340f281f50052029a1adc1df0f7503e63a8822b01f208a2038c07106b5107e056841e831b00c421e818c86df0d0c26142f780620cac37141078f660bdc1b786390996041a241c141084111ee3a385c882ef10d40bb4405897e07ba1bec4d705ae15341024351890611ec15142f388ca140c1b28586822f122c08b418b88ce062a178c5150a3606b43d142c9848610dc3218077010605d4178417182e21e82153c2e506fa13e41a8427f84ce10cc20d424781b61d3a0eec1eb0e7503c60af80f08333011c0ee81988427161c27587c484130a9c15841df82a61f6a0bac35f06aa0bcc202413d89761aa2086c35f02e902fe05f8229039208ac07e813c817f043422c807d03de077c34380bf04120b24155858d033a089c13f410d80fa0034123810d0c221af40ef83530a15082608882c8821b003403e82470416043416c84950592040c08884df03de078c25f81df0d0e164405f85750b2a084c1b981b703660d043458087041205cc2ef84b1885e1062086c00d09621af4105810d0cf21762086c4b1001a0b241138111021a03f403e81ef03be13041a986c10b221aac357823f017e05242c6827f08b20ffc33d8608859301f400682c88963091c2f042c9845e06b424982c90df1129e16583c6892f12cc1e284890a5d125607185128927036c2ce441f8502186a13ec41f083209f413442cd88de1cca13fc043036e12c4257827f05990dae1b587c6850313ac14040bf817e1aba202c0750809112e0418425829e07d2034c0690a79102e04081f4873f00342eb42e98c3a14220cfc0190611045e1f1841681f307240ce40ed84ba0c2a06cc01b000d01163a3850a801b0364022807d0db20032022c20f041a04f406c400d81b20ba400683b7033e13ec02240d981da03e411481d1039216bc00683b7045603dc02a811701b21a2c2ec832d0e410a460b984e1099a1344358842080ab08ac1148055052103e607680f886f713843e5405f89c2017a18cc4df0f2509ee273827a857b13843bc405f8876017a103c4e1040d02560f5809480330aec00c41bd805a061a07cc229045607440e480f9057a150a076c3190416067c076842f086a0b1a076c5af0b6e00340938389041e08341db80ed0b8e06f40f481eb0eee001a0dec5af04160f8433b85df037a1762076c1cd045e00e425984b50912123c23585df01da17721adc1e703dd0c662038751057b02040f782bd0d09026604c804a820f041c11742bd8c9602fc0f7404584f614643b18044827b01f409e419f833e17820dec1bd091e082c25b851108321afc14d41bd885e123c16c820f041a00341db8319010601dc04081bd03a21d44031853d07ca130a0dec2bd045d067e0de819f048f01f40f7872f09820dac35782f90f66004412343218876102a0cfc20f041a082c3468467033e0b1e2ef85dd04be0f820cfc71106b6139c0cf84cb058d0c6616c81ef03ea12fc0f281e70832059c3b482f885d3043436941bd89ce06f213dc4ed09de09ea022c5170a32124c022427b897209ea163c4e7001a0edc247842f045e189c15ec03909650a4e27186b08523037408b419d81fa067205fc01100c5025604a80bf00dd0a061ad8500801b143c11282ef001909ee2a086ec84f306cc20c400d801a174a128c1650e85091e38681ef06b61db20dec517045212943464175848e0bea091c4850a1503b627081730c5d02b60f380ac801b176c0ba800d0bad00a6028800b0f7100361af802902221be438080ed02460032014c0290b5d05d62eb802903be01f42d7400d898207940f386c1001a14e4383855d0af20934140827b078a1e943a94123898207940f382510d82092429c854b0aba008c020875f009d0466247832081e30fa43c640e985ca0dea073c0f70f5102d621586e4815b01dc0f7409781061e1a042c0770ef901a6031814b03d901961cc80bc80c301dc3a440198032098201cc057022d00a62f185db0ba601940148061012e13840ba808701d21762014c02900ca183c01c80690732021401880f0810b01a41cc80b5010e0c5425c8781017203dc11784a7078901a630283490b7900e6014860f00ca00e42648069060a0d4c042803101e20e641634085899209d42a380b501ce021c0fe82bd04ae1e6c0038319010901a6014860f013a04641cc80ad006201a2056c0290c1e04640918087015a1252091c065016900e6014860f00ca05d4043803900620af201cc1750122023c04380b90246012c0b782bd0072021418c81d5030e)))) (q (q (ReplayFast.packedGroup 6 0x4c0b68275066a0a34065813105a21c740b883cb06060b02167c21909be0b062318006857310fc213823f002601940a486410bb9095613a801b02ba0ae419a825505220e8414682b305a90ae61fc85f88543137c10c871b04760ecc098429182620ccc05c423180ca081c118800702c20812118c06502b20812103c08f02f50816220801283b319442ba417b8ca2047405740c580ca05ec016871d03fd0196032823d03b203120b8c23b052a1932032c17100ca05bc0df41f783f608d20dfc11d07420b720c2c02d02ff1c7411a4065846201940c34099813217cc160852c813302642b5852c82e302ac0b8864d046202440bf80ae82e302ac11a871d005a061c0fd80ae813f099c13f84bd062d026630885f3074e1812032c02d0e3a031411a401382e6081c0098187004e00b43c1809e8027081c032802d030a004c04f406580ca011c0a4817309c202641f08293040a082c10c808f02e2055c1f784830912128c150844d08a606fc0fb837b084e033c2ee82910dde178a148c17d0c2107de270855f05fa142a0dfc2ed09b105f628b8795057105c60b9809905261384102808f00ca04b41bd8427019e052410380d9000e005c0ae8025057e05c424484ad0f2a17720b8c12d0172033c0b984e10a460a4421083db07da05c424382d3079a0f24282837b084e033c2ee85e108ce100a0b8c4d305660b3c184833881330194096809903ee02ba04cc065025a081c11a4065840e138404f871d09aa135c0f581e90a8203640488093009605c411a8093010e0dec21380cf0a4604c409280ab060e019417085c480cb02642dd85eb00ca17da04cc6a70b7a17b4368860080bf0e54067817d00be097c1f08271005a06fc04c42ff89261aaa17bc43f05fd047e097811f0095080e01882f7040609d4067458985ce001a0e5c2ef0b3907160e581c50a8507660ec811c8aaf05842ca44b78aae0f0a20ac399097a0c4c25b84150f0115c601883350171155e02b83c0881314b420444cd887e1972109c7b3042510262048238812b023c318809500951076008800f03e90ad61c185048233123c15a81190e6a1072262c1df033a1e9c2a140cf80be023c067447f8866099c20b4209841208ba204c71d026704cc11e4239846e08e4090864c85f30484099804a857716241ba417d89c205f215bc4e70e7d096e17283770c29092e396824a80d7168c2e9806b0ce508461ca8173068a09c20bec1730aad01ae2cd85d704221af4035859b09ca131426884cd04b601f40be840905760adc2d586c90b5d096e108806b0d7a139426284d1099a096c26082f9047e05f4204425b8d8a01aa0bec43b02fa0bc410041f380fa07ca108c4f509e61e3a035c4f509e60a8c266847f081e08fc2cd806b03de130417c85d680d7133423f840f056e084412d859b09ea131426885ab0ae2035406b806b0df916ae2eb80810b6d096e2d184cd0d7a13d427984e5098a0a8c23f840f0d8e0c8412d85e50e7e082c1d384630bce077400345a38b3616761cf86bc8b3713cc37345918922071c259457f8b3616642bf855504d2045a1ebc2d102660f5a193c327060915de1d585728a9b0edc265c3830a11078609681e0876f0cc42654255866a095219cc3b706710cf61db833c826b0edc09a433b876e0cea298c3b70a6114ce1db853285ab0edc16a42d3876e0b4a1d9c3b707650f5e1eb85da87a30f442ed43d587aa176a097c12f0bb504ce09985da823f047c2ed41218242176a1bcc3790bb50dde1bb85da826304c42ed4327864e176a1e7c3cf0bb50cb619685da866f0cdc2ed43cb8796176a1e4c3c90bb50b3e16785da879b0f342ed42d185a2176a1d6c3ad0bb50ebe1d785da87530ea42ed43ab8756176a1c0c3810bb50e1e1c385da870b0e142ed4127824e176a1c4c3890bb50cce19985da87070e0c2ed45278a4e176a295c52b0bb504ae09585da8a5b14b42ed43318662176a265c4cf09e61642206c15f06410fde19a840c8427044411782130a0612ac1e342138d860d5c1b28111045e188402882130a9a132c03d83b50113008c123404f80e2022403c810503de029c0fa84bb03ca002c1fb8693073219d402786350aed0fde24983f6818b04740b786b90ca1000e001803d0189165621f86b4874304b41d04523887a148a206c253040609d4171830685ff094c20682ff0611164630e83048b1b070c11d447988f2188a17ec4d709920bf42c680b9005a1c74391458d8992135c08e812d042a1c8a2bac11d016d13661f784e103d213621e9c2f704e60f4a0bbc46b02ed0ba623e82e88adb11e43324231846219342b0c09103fd0e9e247842f04ce1ec41d3452380620dea0c6c1730319104e34f807e84f3124413c4075810a020c03a41e183c2148a208c39d0eba0f0a044c07901110e9e1338433091e104404383a7023106ee20981ba82e305c42ef44838906177a190c3210bbd06360c685de85230a442ef43e187c2177a1cac3950bbd033e06785de8abf1e7c2ef4207840e177a2abc62f0bbd097e12f85de8027004c2ef45418f86177a15ec2bd0bbd0dee1bd85de80bf017c2ef44218842177a02ec05d0bbd00be01785de813f027c2ef449d893a177a24dc49b0bbd0fbe1f785de82e705cc2ef44db89b6177a21dc43b0bbd10f621e85de89c313842ef44a18826128224fc413093d) (ReplayFast.packedGroup 6 0x41e27586a90bba13fc23781ef097e11640118085036612c40d740238f9a13ac35485dd09fe11bc22c850106820d0c36a8297017e008c24986ab020e06ba011c0710daa02fc03d81fd097e079403287070a9215e412787b90a8a03f406f82470b0208bc18a802309521294255827d0ed507f626181ed027e14d20fdc3ab0bc507e626886f280cf0d5403341f785ca0ccc1bb830481af035c2db41dd86fe16da0edc3810d4907660ea81ee83af0f9419241d580f20696059806e82fb0b8c194858a82e31dc41c383790ce611ec2834127824e16da087c1a502fa05c42844053821e014c37c411f821e014c05340b980d605ea02ec39504e20c34012805c80370e5421d83e7057a1a8400d40b3870a16da016c11f017202cc016869e83a701e42db411580d60e3c0bd40dd81ba0452095c12b0b6d05f61c3812280ab01c42128054825b149c15a406988b20ea40be4055825a119403480550f890706038835b0ab60c8c04a419387e2064c22b41a589e6069200bc0170b8d048e09185c6837f0ba42e341b58b3e171a001c0030b8d06be20685c6834b10c42e341a386a2171a022c0450b8d06660cc85c681e303c42e3419f8eaa171a0cbc5930b8d06560eb85c6807700ec2e341938326171a0c7c47d0b8d00f601e85c6830b076c2e3416d8346171a0b4c1a50b8d00fe01f85c682bb12142e341578902171a0a3c15d0b8d050e0ab85c680ab11dc0348094806f01540718036819305b42e340bb87e205a40ca814680cf0e5c277834b0822050c3ab83c30aca032403380ba830713b41b8418184ba001a0bfc34d0789024e38e823680b7016c049417d839a1aec30980f704160f5429082bf0851041e34682b708da1174106820f020e1d6c3888341056105ee3b285c680370b8c173858904e20c7400d40998706142a007c2810a02140c38b874109d20ab4007809882f30a1c3eb828282e30de4151416d80d618fa0afc15f0b8d05962d684ac82a310e438a41458736144a0a1c635096e154a02ec21102e60172075c0eb0bc504de09b83c682830e5c3ce413786820f12098c1010226154a097c35505e904b617984ff00d212ec0a781ec823b073c34840f582b2006a077c4710959039e184830b05c60cea06cc52d0a99032e23384350f79031608f83d081870cc412d40b78892111a055c113094d02a626783b700d6067a04fc5270cb10266396824c812b13a4275858680b312bc02c84ac80b705cc21e805a80b301640e9409389c205cc12f820081230f841288200811f149c1c48664811310d403881630daa13140a9814d01fa14e4115854b011102160db81af045101fe20b841b036a059a037c2e3064d019603882df03ca1f5200dc3eb0999005600d801480b7085c38e864d0e15015e01680270f060c6201bc555074900962ec809309c6016c197802504e605cc32d834500ad00962ec8065004a07ac1a2816f006d01962ec84e30126196c02bc007004e0094105860700ad016e012805b01ee1edc02b405b804a176404980b70e6e00c40168783052605bc0b9804b01ea09cc2b940258bb2138c049867709ae00941968783063e1cdc1d6812f0ac5009602d85d90126150421583dd03fe059402b83d3083219dc26b841b04ca18ac19785d5004a090c222842d03f20e4c1cf85e3048a02140a683b10a8a158c3a6802d0cbd00962ec867709ae016c049854108560f740ff816500ae0f4c20d82650c560cbc1cf816f09c6077432d80070bfe01fc01285ba80b701942ec80930a820f4c0ff816f0cee1354018852f07b21e0c2ab805a80cb1764049854103fe19dc27181dd0cb6175413981f90726001c01380e7015d015e00285d2806f024c175809500de159c077834f0185009613985d907a6160c1968576802f07541474013891e184c0e6820d041e12cc11784af0552015c22f87a3026d00160328005030203140548184800b0014049817a800b001400b81d9011e019425c8017074202e409280f7037e01940ec808f000a036401b8091002609d401281710c9a063c220828d057e0b5414e829f000e057404c82a10a520f1c1b183610b85026610a849f032e0702002c091002e004c13a802502e2193401b82ef00ca00140a1814502b202640df83a1042a11a40e0849f053e098c16a828c813301940ac802502e21934102818e8123005c09880b8802f02441038016812301940ac8157015600940b8864d031e004c2208337046a082c10c85dd0bb21a5c1114017815600940b8864d031e004c032800702fe058400b828b08810096032816f02f204740fb817a802f005c0124037819605040b680cb006e193c08e80650026058400b817b037e0244049864d0096063c01281fb0d5a0f3412a8338806f0504327811d00ca004c1e98207025a03640b68161002e05740bd8291010e0244326804b031e00940b281fb03fa1ab404c82d3053a0a7c15983b3094200dc2924099813205443004099813e172c2f785f50cc602620a0c065028219c43268171842e15820b6c207000d04b600983d304ea081c327811d066a1a6414a80070c9a19c2065c01300ca109c0c1823102da10fc13a82550bae0cd406582b9051a0afc0b882cf0582001c03281490026055c096820b05a2177423585d1091e05f2168c6950cfa1832096c12d04690b0638e82d5000e0acc181846282e3)) (q (ReplayFast.packedGroup 6 0x7ac07c81fb013502260278085025601a411d864d0112023c04584d100ae06ec1f041158416065a06bc71d0076035a087c6bd001e043a055c0af0ca500fe055803f01ad024e0cf80c1017e06540494111817e012a038c0710401041e02b808e811b01a4027808c82070c0412e87830d1d03f6044864c81f711d406b40b380d2021411d40a985ee13341f48474808b17842ee8045073e08940bb809f000202bc284850d0f3213cc0ae82a2808b002c2d7839f0bba05dc00083330706011426780b2808b03a4022407b86120c1400c807a813302bc04c850d0b5202a403dc3cf01ad01de03d8077009503e60278069011d03ce01f816c81a7006406940b3866602cc18240d581460352078c1f503da020c0f2861a81ab077415140c7818e04d2069c0d50b6d03361c485b68183046c2db403b807616da01ec03d0b6d02fe09485b6816f04942db40af871e16da01fc03f0b6d02ae1c685b681470e442db409f8a1e14c204bc50f0371023e28f85e2811b14742f1408b8a42178a044c3af0bc5021629585e280f708742f140778436178a038c21f0bc501b624e85e280d308642f140638a52178a030c4db0bc5015e27b85e280a313742f1404f89be178a026c00b009d0106264837c805310e4375401b85b604ba009c4b3095e0b1423785f28017004c00580410c260132009c029017e175c03081030b6e015c028806303aa010405f85d70b36176403485e30026006a034c029017e175c1c280410a4e027c047856d00d20a8a031c0bf0082018402885d70b36015c21280fd0daa07bc25f81e50f72006c0db81b30961018600580410d76013602685e080af0104026805180161782026c0bf0bae02742cd802280530144310820b0ede072408886dd0daa002c02080bf0bae089403c85b7009a0454299815f00520d4c17b85f308720b143d481370726038c29085530912154425682af06e900a61e186db072617cc28c84cc8017084c02b8061005202fc2eb807100820fcc21c800b00c607bc0ec81ed00f6052403681a30a6a04ec09f85d904fe0c82036c0bf00d9015e03080290b6e02fc038804107e60cfc02b81390872018c0f781ed00f614d4036c1cd0411018e3d984bb0cfe13fc23682b080af02fc2eb80570082031c172833f0f6601b423682b10e22018a036c2e50d1a018e2f183a9054e0c24060818080c3175405f85d700ae010419886fa80af0d4c1c281d30e190106020804382ee1772020c5dd010a010402185e08083177404285e100521774042804d0bc602fc2eb809d00460edc3ba85d5008207b425f81e503ce1b54122853d01f101362db80bf0bae08942f0838f0a621e5a021c0bf0bae027427880228053040c03c822f0daa00a436c81c905fd008e2d78043009a015c011804d08b210d40388163045608bc0e484c501c601843d4808880c3149c0df40238222040c01185b6808716bc02684590bc6018421a8163008301c40ef80f90086010426240618b5e013402bc1570bb9013631685b7009a04b401485e2809b01e402840358716048a013c5d7017e16ba007c5270bc5000e2eb800f01e6000c05f85af004e00d41a983c301ee0094345808700ae02ba01ac5d7006a02fc2d781cb014610d42cb87590592009434580870baa00c4026808300ee05d432f404d8eae07c2013c003029200d42eb80bf01e616bc02685b7011a009a01ac5d7017e16bc01a81010456037c0304035815a112c05f85af009a00d40a585390aba01b201ac1ed03ca018c29c854f038a08bc1148113026206c401a400f801e1782036c08b00c31a2c0124003801e17842eb80f30a1e000c0bb86130d760734361820b01c61aac0db83bd096610bc16340038bae01342db80bf01e616bc0e58393016e0184051800306fe17743ec879108aa01b40f581e9000e056c01e816880db137c3c282d705ea08fc078400386fe137c29285dd0fb21e4410f822103260f6401d8003000e07ac069806d0f09018605b85d701e6072c08383bd00c2130417a824900c6033411740618bae072c07984df009a16dc05b810705860ef421a806101560e4c04b813d01f60724116820b036e06cc29284af07ea116424d87d90a1504f62eb80bf0b5e0e6c01240fb81f60a6409e410780c202ac26f8393078e0404083836709121954292413d8aa618e429c82db068e1612083c1c90a86151c32b40b78bae03cc05f84df0b5e072c1a9835506be0eec1dc80a3086a009416c839b020e07240e887bf01f6116c0f380b70959041e116820b092d028e0bd85dc804f13e400380270332028a079c00d0bc5003e2eb83610a021f3439987170cfe13a415680f30aaa07b41ff800f06c210e436d82c5044e14ec09840f38f9a1ccc11582290202169a053c35d0b65028e00b8412811b137c0a181e902d606f407981b4802710bc0094085838204f40f781d3034e031c05f81ed010a13ac233850305620aac0654085834e140427f847307f60dbc15840238a1e149c31b400b89d61aa42ee807109fe1164237800b00f602340118085036606bc25884bf07ca14d40f6408d89d61404005807b06861b54114822b039203f40ce87b90f76018c3b9400b89d61aa427f846f00e214041a083430daa07bc0fa84bf03ca14d40058011014e028c07e81070452072425484a50956067404682890ade0c4c0b3841904d5) (q (ReplayFast.packedGroup 6 0x10bc0098043058a0684259847108be02b40cd80f0802700bc0098043058a008428885ae804300842d74013800a006c017801d091e10bc011802b059a004c0d085b503361aba011c0970046024a017c5d7000a00bc00d80430342116401f80b6808700742ea402f80360074002848f085e025c0a08023012600ac00981a1038e073c237847108be1d2c15d80bc805717cc02a85b08033099c00c40238692178200ec005003a008c035802f004616bc00d801d0122026c0218079085e123c2eb80450a5a01ac13b80470e7e1d6c015820b0dbe04641a983110a0a028422c80f70b1a12ba023c4bb0e01011615280ee8087036400e40238b5e010c00e8023007a018c035810501f20e4c1e183630bad010e00d801d004600f4031806b00d2023404c81bb094208ec0238049018d00f6031806b0a1201cc06a40238b5e00f400d848f085e050400e806b0bae01f4387835306be142c22c867d023e0efc1dc80a10a36037c29f402180fa0254043835303ba028c2b482fb029208fc0108022807b007401e803f809a16ba01ec0af003d00be04580b28057006c217873f0eb6124c3b0857f0ecd00762f0802b003a1cc42eb402b803600f413a802f066201d4029802b0b1201ea01ec02f007a1c9c329403d86620b8c05a806d010a07ec02883d7054601dc083402f800a178400e802f003a0da4389803e805f029c1ac8660803b1784017801d08c20222017c0050bc200bc166801d803a061404e818904de05bc38e8015032d00be01785d680430084151402f803601d402180a50152007c302802f08ea16240038443008a113c0f58459085e00f402784150732123c34b82790536050406f8164808700fc02a85ae807f01d400e8185013a00fc0c4804304de001c0b784c707bd007e03a801f00c20c2401785888037006c02f803100b9029e05385fc813714b4035809a812314b404840c1815e0caa05cc0af010d006e2d7800b0036174a05bc06b015e142a013c02701cd01563e680548003040c00040a98152000205ac1db0001017e02f80008157080c00040a582fa000204ec15f0001026623c8000812b055c00040918192000200cc01902f1021e05c800080f7162c000407581ea0002039c5a5000101ae035800080db030c0004067803214d2030c2f700010176067800080b70fdc000405981da0002029c2570001012e12c8000808b188c00040438cba000201fc191000100f62c7800080770564000402f82c20002014c019049d009e12e80008047103c000402187d2000200fc2530001007621f80008037000402d805c80330fcc000c7e1003600742eb80210086000400c84fb015e011404f87708033008c00e8019003d008e00e8027003f000402285e8803b006c2eb80010086008401785dd015e048c112801f07ba123c05a801d07321a5c14d8781061e051413c84e50e06016200ec0010042123c0a081230bba0f7425880b50bb2138c0118459034219f4257826905860b2c0d5801c80471774000850b09a213941788090803f00bc02180af0f2e00fc04e84e1003e0c340c28173004608cc01a401f805e010c01e818f02ba116400080210246176405585d5058a12b425a803b091a070c0a482a302e60cfc0c3801f005100f6057850b09a213cc27a818507c20a8c10a80f28077058c2ee4035846a0304092402f80860182014c021058a1774143802904da09043a2401b80020bbc01d80210bba10d4025807d007a0434029812101c205340a983fd003617740008021021a019c02580ff0069006e2ee80210086000421a801b0baa019c177839f0a7e11441cc8059095e17640d4802e80c3008400080970125012e00082ef073e174c01fc0050b5d009e23385dc80430084013403d8bba034426086c107fe1aba013c001004e00ee1cf85d2806b124c03981830c35009e00085dd0dde009c0108001008a17a41db83830662010c28580e908f500862ee80210069009e00085dd004e1bbc0224027804e00d42f4838300861f840b8809900f60b9423d403588121782013c0210bb9008e06b819680431bbc000401d8afa16042aa855909da0e743ad40198d1a0006000801902360d7400e80018032046c2ee81550086000408d80210b5e175c05b81970ae201dc01f82d300760782010c5dd0032042408d401d808600040c2804f00d2118c0cb80f7018202fc025856300e205bc04381eb014a001c00f801c803317840758000802b030408840018086177400085d30042177421a80150d7a008c01340158bba1af427d811b000602bc01a832b0a1611640c781630292125411f840107b60f740308173031a10840698261003201b407d80e50029006e121801b0efe0d7c03a40218ba6002c2f085d3023617742d7843508ce042437b80cb031613fc1b2835702a613a404a824b076a054416286c3039212b401084fd0f5a009200ec03d028e005400e40b3810a03e407e80b2824b080424c81fe824710d42ee411b8236021411c811b00ee0214099411b8246046c2e9800b0b5e178409183330bba032c37b823f06a60c2a091c5dd02ee043c2ee85d70bc2119c21a80ad02c61aa41b581df012901c6027816f00e1046e35e811a82431cf40f9411b801e132a04dc0cd0a1101d612184370c8a01d4200408f810a08f4045c069010a0014027812105f205bc328820103f2) (ReplayFast.packedGroup 5 0xa8013001a001c0e68001080e08a411780db00120012000c013000e0734000800d0006003c0358015019a141422c8229045e12bc25a80db002e002a003c00300260004006810e8007004c00a800d00060734309822f01b6001c0048407000b07bc35584bf0035000e00e8007001200140f781e5004e019c008801880030004001401b84f2006a002c40b0009007605680048017002c01c400d801a001200cc6470009005e248801a802b10bc00d400981020012003c0270bc2000400d800b002a0014009842f0a8e000c09380ad001a0dac14087b3083e1bc400b80f10276099c25885d509220cdc01880370e4a02c2002c5d70003005400d842f000a07dc199805b0baa001c1c082a3004a00b4133816f074e010402b804f00020c1a003c01b002a016c2ea800503ee0ccc314805906160c143c58007004a08fc02582d70076099c14186b301760afc1c980c4800b0024009810b0d76004c0048019002a001400d805b021608bc0e8822b035a025403586190baa0b1436d87a9026e0d4c07186390a0a15641f1848b013e168423f817e8033008c2f0400985de006400e8021015e007c00a801b085e07341178113020200242ea40218036005400c801d039a10bc01182ef00b608bc2f981010226002616287150b2211c42a180210011007601180b90bc1006600a80050036002c011801d0bd210cc05c80c10bce099c1628709022e108c2c8801908e20aac08e83c701ba0f0200cc00505de00742f385370af20062011c01b0f9a1f243d9842f05de009c01185370af2175400cc01b058a0062013c0250029008e05580148043099c012401d800a005400d805b0bc900262bd83b500121074014400980160a14344814f0011005e00d82810b0e15bc05680f103ae107c041840500fd00562d7800b8016004e2e980058026001404740138026006c00e83a70ba9004e01285d9003610bc2478005002600542d7807903de12ec25f873f096209e40fa814f00c9005604d81a5003610bc24784610b6a17f403e827b008a1c3c28a873f0682038c1d183730aa21662009c013000a024400a85e109ce14041b685d6802b001404885e1000a139c280835300dd004e002801b025602440d280150b6a17f403e827b00250056273812b0036004e08a873e800b00140098015007a16bc082804f00d201e40f780a103c61b2a00ac005002a17841ae85ae802b00140098043002a16bc02a85e0802b006c1628005009e01a400e8273013a061411a80f7017e00541e387a900e205bc00b83530726135c01a80330636009c19e4013800a006c017848f0282)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479495 : (runProg 5 (evenMask 217) (s2479495,get4 s2479495 0) p2479495).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h26 h27 h28 h29 h30 h44 h56 h58 h59 h60 h64 h74 h84 h92 h93 h94 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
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
  have u67 := (R (R Z3908 u29 29) u93 93)
  have u91 := (R (R (R Z4034 u27 27) u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u39 := (R (R Z4054 u29 29) u93 93)
  have u103 := (R (R Z4055 u29 29) u93 93)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479495 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R u91 Z1389 91) u92 92),(R (R Z2562 u58 58) u178 178),Z4141⟩,⟨(R u26 Z459 26),Z1831,Z2797,(R u26 Z459 26)⟩,⟨Z768,Z2148,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z768⟩,⟨(R u84 Z1008 84),Z2366,Z3651,(R u84 Z1008 84)⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R u91 Z1598 91),Z2642,(R (R Z162 u3 3) u20 20)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u101 Z1901 101),(R (R Z2855 u103 103) u120 120),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z794,Z2220,Z3261,Z794⟩,⟨(R Z1123 u94 94),Z2401,Z3757,(R Z1123 u94 94)⟩⟩,⟨⟨(R u7 Z304 7),Z1724,(R (R Z2694 u120 120) u124 124),(R u7 Z304 7)⟩,⟨Z632,Z2022,(R u57 Z2928 57),Z632⟩,⟨(R u65 Z840 65),(R u37 Z2278 37),Z3324,(R u65 Z840 65)⟩,⟨Z1177,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3975,Z1177⟩⟩,⟨⟨(R u71 Z369 71),(R Z1761 u97 97),Z2758,(R u71 Z369 71)⟩,⟨(R u7 Z723 7),(R Z2086 u33 33),(R u121 (R u91 Z3040 91) 121),(R u7 Z723 7)⟩,⟨(R u84 Z906 84),Z2341,Z3427,(R u84 Z906 84)⟩,⟨(R u84 Z1225 84),(R u57 Z2497 57),(R (R Z4063 u29 29) u93 93),(R u84 Z1225 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u91 Z1393 91),(R Z2588 u122 122),Z4147⟩,⟨Z494,(R (R Z1844 u44 44) u164 164),Z2806,Z494⟩,⟨Z773,(R (R Z2168 u74 74) u122 122),(R (R Z3207 u94 94) u122 122),Z773⟩,⟨(R (R u84 Z1018 84) u92 92),Z2371,Z3666,(R (R u84 Z1018 84) u92 92)⟩⟩,⟨⟨Z182,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u56 Z2648 56),Z182⟩,⟨Z577,(R u37 Z1908 37),(R u56 Z2872 56),Z577⟩,⟨Z798,Z2251,Z3294,Z798⟩,⟨Z1129,Z2411,Z3854,Z1129⟩⟩,⟨⟨(R u71 Z330 71),Z1732,(R u37 Z2714 37),(R u71 Z330 71)⟩,⟨Z653,(R u56 Z2030 56),(R u121 Z2937 121),Z653⟩,⟨Z864,(R u37 Z2291 37),Z3351,Z864⟩,⟨(R u56 Z1191 56),Z2472,Z4002,(R u56 Z1191 56)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u56 Z2765 56),(R u1 Z401 1)⟩,⟨(R u71 Z739 71),(R u121 Z2102 121),(R u57 Z3110 57),(R u71 Z739 71)⟩,⟨(R u84 Z944 84),Z2345,Z3469,(R u84 Z944 84)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R u121 Z2519 121),Z4077,(R u121 (R u91 Z1276 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1574 u27 27) u29 29),(R Z2593 u122 122),Z4167⟩,⟨(R u91 Z525 91),Z1868,(R u56 Z2813 56),(R u91 Z525 91)⟩,⟨Z777,Z2188,Z3227,Z777⟩,⟨(R (R u84 Z1022 84) u92 92),Z2375,Z3742,(R (R u84 Z1022 84) u92 92)⟩⟩,⟨⟨(R u84 Z187 84),Z1641,(R u56 Z2653 56),(R u84 Z187 84)⟩,⟨(R Z594 u74 74),(R u37 Z1915 37),(R (R (R u56 Z2883 56) u64 64) u184 184),(R Z594 u74 74)⟩,⟨Z803,Z2260,(R (R Z3315 u120 120) u124 124),Z803⟩,⟨(R u7 Z1143 7),Z2427,Z3948,(R u7 Z1143 7)⟩⟩,⟨⟨(R u7 Z340 7),Z1749,(R u101 Z2736 101),(R u7 Z340 7)⟩,⟨(R (R Z678 u30 30) u142 142),Z2055,(R u121 Z2941 121),(R (R Z678 u30 30) u142 142)⟩,⟨(R u26 Z882 26),Z2325,Z3382,(R u26 Z882 26)⟩,⟨(R u56 Z1202 56),Z2483,Z4016,(R u56 Z1202 56)⟩⟩,⟨⟨(R u26 Z443 26),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u56 Z2769 56),(R u26 Z443 26)⟩,⟨(R u71 Z746 71),Z2126,(R u121 Z3132 121),(R u71 Z746 71)⟩,⟨(R u84 Z950 84),Z2351,Z3505,(R u84 Z950 84)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u121 Z2532 121),Z4109,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u91 Z1586 91),(R (R Z2616 u59 59) u179 179),(R u65 Z68 65)⟩,⟨(R u91 Z538 91),(R u37 Z1885 37),(R Z2832 u39 39),(R u91 Z538 91)⟩,⟨Z785,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191),Z785⟩,⟨(R (R Z1075 u69 69) u93 93),Z2388,Z3752,(R (R Z1075 u69 69) u93 93)⟩⟩,⟨⟨Z284,(R (R Z1655 u92 92) u94 94),(R u60 (R u56 Z2664 56) 60),Z284⟩,⟨(R (R Z598 u74 74) u92 92),(R u101 Z1937 101),(R u57 Z2924 57),(R (R Z598 u74 74) u92 92)⟩,⟨Z811,(R Z2270 u124 124),Z3319,Z811⟩,⟨(R u71 Z1163 71),Z2437,Z3968,(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 Z344 7),Z1755,Z2753,(R u7 Z344 7)⟩,⟨(R u7 Z710 7),(R u57 Z2067 57),(R (R u121 Z2945 121) u122 122),(R u7 Z710 7)⟩,⟨(R u84 Z894 84),Z2333,Z3390,(R u84 Z894 84)⟩,⟨(R u84 Z1213 84),Z2487,(R (R Z4057 u29 29) u93 93),(R u84 Z1213 84)⟩⟩,⟨⟨(R u26 Z452 26),Z1819,Z2784,(R u26 Z452 26)⟩,⟨Z761,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3143 121),Z761⟩,⟨(R u84 Z997 84),Z2358,Z3632,(R u84 Z997 84)⟩,⟨(R u91 Z1381 91),Z2547,Z4134,(R u91 Z1381 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u91 Z1390 91) u92 92),(R (R Z2563 u58 58) u178 178),Z4142⟩,⟨(R u26 Z460 26),(R (R Z1839 u44 44) u164 164),Z2798,(R u26 Z460 26)⟩,⟨Z770,(R Z2164 u122 122),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z770⟩,⟨(R u84 Z1009 84),Z2367,Z3661,(R u84 Z1009 84)⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R Z1603 u93 93),Z2644,(R (R Z164 u3 3) u20 20)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z2856 u103 103) u120 120),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z795,Z2221,Z3262,Z795⟩,⟨(R Z1126 u94 94),(R Z2404 u39 39),Z3820,(R Z1126 u94 94)⟩⟩,⟨⟨(R u7 Z305 7),Z1726,Z2700,(R u7 Z305 7)⟩,⟨(R (R Z649 u69 69) u93 93),(R u56 Z2025 56),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R Z649 u69 69) u93 93)⟩,⟨(R u65 Z843 65),(R u37 Z2281 37),Z3325,(R u65 Z843 65)⟩,⟨Z1182,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3978,Z1182⟩⟩,⟨⟨Z386,(R Z1763 u97 97),Z2760,Z386⟩,⟨(R u7 Z725 7),(R u121 Z2093 121),(R u121 (R u91 Z3041 91) 121),(R u7 Z725 7)⟩,⟨Z909,Z2342,Z3430,Z909⟩,⟨Z1235,(R u57 Z2499 57),(R (R Z4064 u29 29) u93 93),Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1553,(R Z2589 u122 122),Z4153⟩,⟨(R (R Z514 u3 3) u27 27),Z1861,(R u56 Z2807 56),(R (R Z514 u3 3) u27 27)⟩,⟨Z774,(R (R Z2169 u74 74) u122 122),(R (R Z3209 u94 94) u122 122),Z774⟩,⟨(R u84 Z1019 84),Z2372,Z3670,(R u84 Z1019 84)⟩⟩,⟨⟨(R u84 Z183 84),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u60 Z2649 60),(R u84 Z183 84)⟩,⟨Z579,(R u37 Z1910 37),(R u56 Z2875 56),Z579⟩,⟨Z800,Z2253,Z3300,Z800⟩,⟨(R u7 Z1135 7),Z2414,Z3866,(R u7 Z1135 7)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z1734 u33 33),(R Z2722 u181 181),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z665,(R u56 Z2031 56),(R u121 Z2938 121),Z665⟩,⟨(R u26 Z869 26),(R Z2299 u173 173),Z3352,(R u26 Z869 26)⟩,⟨Z1196,Z2475,Z4005,Z1196⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u56 Z2766 56),(R u65 Z424 65)⟩,⟨(R u71 Z740 71),(R u121 Z2106 121),(R u57 Z3111 57),(R u71 Z740 71)⟩,⟨(R u91 (R u84 Z945 84) 91),Z2346,Z3488,(R u91 (R u84 Z945 84) 91)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u121 Z2523 121),Z4105,(R u121 (R u91 Z1277 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1579 u27 27) u29 29),Z2594,(R u65 Z64 65)⟩,⟨(R u91 Z529 91),Z1869,(R u56 Z2815 56),(R u91 Z529 91)⟩,⟨Z778,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3231,Z778⟩,⟨Z1056,Z2382,Z3743,Z1056⟩⟩,⟨⟨(R Z189 u67 67),Z1642,(R u60 Z2655 60),(R Z189 u67 67)⟩,⟨(R (R Z595 u74 74) u92 92),(R u101 Z1933 101),(R (R (R u56 Z2884 56) u64 64) u184 184),(R (R Z595 u74 74) u92 92)⟩,⟨Z804,Z2262,(R (R Z3316 u120 120) u124 124),Z804⟩,⟨(R u7 Z1146 7),(R Z2430 u103 103),Z3951,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z341 7),Z1752,(R u101 Z2740 101),(R u7 Z341 7)⟩,⟨(R (R Z699 u74 74) u94 94),(R (R Z2058 u103 103) u120 120),(R u121 Z2942 121),(R (R Z699 u74 74) u94 94)⟩,⟨(R u26 Z884 26),Z2329,Z3384,(R u26 Z884 26)⟩,⟨(R Z1203 u20 20),Z2484,(R (R Z4050 u29 29) u93 93),(R Z1203 u20 20)⟩⟩,⟨⟨Z444,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2770,Z444⟩,⟨(R u71 Z748 71),Z2135,(R u121 Z3136 121),(R u71 Z748 71)⟩,⟨(R u91 (R u84 Z952 84) 91),Z2353,Z3545,(R u91 (R u84 Z952 84) 91)⟩,⟨(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2541,Z4112,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1588,(R (R Z2618 u59 59) u179 179),(R u65 Z71 65)⟩,⟨(R Z541 u67 67),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2843,(R Z541 u67 67)⟩,⟨Z787,Z2217,(R (R (R Z3236 u59 59) u64 64) u191 191),Z787⟩,⟨Z1089,Z2389,Z3753,Z1089⟩⟩,⟨⟨Z287,(R Z1657 u92 92),(R u84 Z2677 84),Z287⟩,⟨(R (R Z620 u5 5) u29 29),(R u101 Z1938 101),(R u57 Z2925 57),(R (R Z620 u5 5) u29 29)⟩,⟨(R u1 Z814 1),(R Z2274 u124 124),Z3321,(R u1 Z814 1)⟩,⟨(R u71 Z1165 71),Z2439,Z3971,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z365 71),Z1757,(R u56 Z2754 56),(R u71 Z365 71)⟩,⟨(R u7 Z713 7),(R u57 Z2070 57),(R u121 Z3036 121),(R u7 Z713 7)⟩,⟨Z897,Z2335,Z3412,Z897⟩,⟨(R u84 Z1219 84),Z2488,(R (R Z4058 u29 29) u93 93),(R u84 Z1219 84)⟩⟩,⟨⟨(R u26 Z454 26),Z1822,Z2786,(R u26 Z454 26)⟩,⟨Z762,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3158,Z762⟩,⟨(R u84 Z999 84),Z2361,Z3635,(R u84 Z999 84)⟩,⟨(R u91 Z1384 91),Z2548,Z4135,(R u91 Z1384 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u91 Z1391 91) u92 92),(R (R Z2565 u58 58) u178 178),Z4145⟩,⟨Z462,(R (R Z1842 u44 44) u164 164),Z2799,Z462⟩,⟨Z771,(R (R Z2166 u74 74) u122 122),(R Z3205 u122 122),Z771⟩,⟨(R u84 Z1012 84),Z2368,Z3663,(R u84 Z1012 84)⟩⟩,⟨⟨(R u84 Z179 84),Z1606,Z2646,(R u84 Z179 84)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u37 Z1906 37),(R u56 Z2863 56),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z796,Z2222,Z3263,Z796⟩,⟨(R Z1127 u94 94),(R Z2406 u39 39),Z3821,(R Z1127 u94 94)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1728,(R u37 Z2703 37),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R (R Z651 u69 69) u93 93),(R u56 Z2028 56),(R u121 Z2935 121),(R (R Z651 u69 69) u93 93)⟩,⟨(R u65 Z845 65),(R u37 Z2285 37),Z3327,(R u65 Z845 65)⟩,⟨Z1184,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3979,Z1184⟩⟩,⟨⟨(R u1 Z389 1),Z1765,Z2762,(R u1 Z389 1)⟩,⟨(R u71 Z733 71),(R u121 Z2096 121),Z3105,(R u71 Z733 71)⟩,⟨Z917,Z2343,Z3443,Z917⟩,⟨(R u57 (R u26 Z1244 26) 57),(R u57 Z2503 57),Z4067,(R u57 (R u26 Z1244 26) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1562,(R Z2591 u122 122),Z4157⟩,⟨(R (R Z519 u3 3) u27 27),Z1866,(R u56 Z2808 56),(R (R Z519 u3 3) u27 27)⟩,⟨Z775,Z2170,(R (R Z3210 u94 94) u122 122),Z775⟩,⟨(R (R u84 Z1020 84) u92 92),Z2373,Z3691,(R (R u84 Z1020 84) u92 92)⟩⟩,⟨⟨(R u84 Z184 84),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2650,(R u84 Z184 84)⟩,⟨Z581,(R u37 Z1911 37),(R (R (R u56 Z2880 56) u64 64) u184 184),Z581⟩,⟨Z801,Z2256,Z3306,Z801⟩,⟨(R u7 Z1137 7),Z2415,Z3868,(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z337 7),(R Z1735 u33 33),(R u101 Z2729 101),(R u7 Z337 7)⟩,⟨(R (R Z673 u30 30) u142 142),(R Z2033 u39 39),(R u121 Z2939 121),(R (R Z673 u30 30) u142 142)⟩,⟨(R u26 Z873 26),(R u101 Z2311 101),Z3353,(R u26 Z873 26)⟩,⟨(R u56 Z1197 56),Z2478,Z4008,(R u56 Z1197 56)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u56 Z2767 56),(R u65 Z431 65)⟩,⟨(R u71 Z742 71),(R Z2112 u97 97),(R u57 Z3116 57),(R u71 Z742 71)⟩,⟨(R u84 Z947 84),Z2348,Z3500,(R u84 Z947 84)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u121 Z2525 121),Z4106,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u91 Z1584 91),Z2606,(R u65 Z65 65)⟩,⟨(R u91 Z531 91),Z1870,Z2817,(R u91 Z531 91)⟩,⟨Z779,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191),Z779⟩,⟨Z1062,Z2383,Z3745,Z1062⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1653 u92 92) u94 94),(R u60 (R u56 Z2658 56) 60),(R Z269 u5 5)⟩,⟨(R (R Z596 u74 74) u92 92),(R u101 Z1934 101),(R (R (R u56 Z2885 56) u64 64) u184 184),(R (R Z596 u74 74) u92 92)⟩,⟨Z806,Z2264,Z3317,Z806⟩,⟨(R u7 Z1148 7),(R Z2432 u103 103),Z3958,(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z342 7),Z1753,(R u101 Z2742 101),(R u7 Z342 7)⟩,⟨(R (R Z703 u74 74) u94 94),(R (R Z2061 u103 103) u120 120),(R u121 Z2943 121),(R (R Z703 u74 74) u94 94)⟩,⟨(R Z887 u20 20),Z2330,Z3385,(R Z887 u20 20)⟩,⟨(R u84 Z1209 84),Z2485,(R (R Z4053 u29 29) u93 93),(R u84 Z1209 84)⟩⟩,⟨⟨(R u26 Z446 26),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2771,(R u26 Z446 26)⟩,⟨(R u71 Z751 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3137 121),(R u71 Z751 71)⟩,⟨(R u91 Z958 91),Z2354,Z3609,(R u91 Z958 91)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2542,Z4113,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z1589,(R (R Z2619 u59 59) u179 179),(R Z87 u74 74)⟩,⟨Z546,(R u101 Z1891 101),Z2850,Z546⟩,⟨Z790,Z2218,Z3259,Z790⟩,⟨(R (R Z1097 u30 30) u150 150),Z2392,Z3754,(R (R Z1097 u30 30) u150 150)⟩⟩,⟨⟨Z290,(R (R Z1658 u92 92) u94 94),(R u84 Z2683 84),Z290⟩,⟨(R (R Z625 u5 5) u29 29),(R u101 Z1941 101),(R u57 Z2926 57),(R (R Z625 u5 5) u29 29)⟩,⟨(R u1 Z819 1),(R Z2275 u124 124),Z3322,(R u1 Z819 1)⟩,⟨(R u71 Z1172 71),Z2444,Z3972,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z366 71),Z1758,(R u56 Z2755 56),(R u71 Z366 71)⟩,⟨(R u7 Z714 7),(R u57 Z2074 57),(R u121 Z3037 121),(R u7 Z714 7)⟩,⟨(R u84 Z902 84),Z2339,Z3424,(R u84 Z902 84)⟩,⟨(R u84 Z1220 84),(R u57 Z2490 57),(R (R Z4059 u29 29) u93 93),(R u84 Z1220 84)⟩⟩,⟨⟨(R u26 Z456 26),Z1828,Z2788,(R u26 Z456 26)⟩,⟨Z764,Z2144,(R (R (R Z3179 u58 58) u64 64) u190 190),Z764⟩,⟨(R u84 Z1000 84),Z2362,Z3644,(R u84 Z1000 84)⟩,⟨(R u91 Z1387 91),Z2551,Z4138,(R u91 Z1387 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R u91 Z1392 91) u92 92),(R (R Z2567 u58 58) u178 178),Z4146⟩,⟨Z493,(R (R Z1843 u44 44) u164 164),(R Z2802 u120 120),Z493⟩,⟨Z772,(R (R Z2167 u74 74) u122 122),(R (R Z3206 u94 94) u122 122),Z772⟩,⟨(R (R u84 Z1017 84) u92 92),Z2369,Z3665,(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨(R u84 Z181 84),Z1614,Z2647,(R u84 Z181 84)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u37 Z1907 37),(R u56 Z2869 56),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z797,Z2250,Z3293,Z797⟩,⟨(R Z1128 u94 94),(R Z2408 u39 39),Z3823,(R Z1128 u94 94)⟩⟩,⟨⟨(R u71 Z321 71),Z1729,(R u37 Z2712 37),(R u71 Z321 71)⟩,⟨Z652,Z2029,(R u121 Z2936 121),Z652⟩,⟨Z859,(R u37 Z2290 37),Z3328,Z859⟩,⟨(R u56 Z1186 56),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z4001 u29 29) u93 93),(R u56 Z1186 56)⟩⟩,⟨⟨(R u1 Z392 1),Z1773,(R u56 Z2764 56),(R u1 Z392 1)⟩,⟨(R u71 Z736 71),(R u121 Z2100 121),(R u57 Z3106 57),(R u71 Z736 71)⟩,⟨(R (R (R Z938 u3 3) u20 20) u27 27),Z2344,Z3445,(R (R (R Z938 u3 3) u20 20) u27 27)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R u121 Z2516 121),Z4071,(R u57 (R u26 Z1245 26) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1563,(R Z2592 u122 122),Z4160⟩,⟨(R u91 Z522 91),Z1867,(R u56 Z2811 56),(R u91 Z522 91)⟩,⟨Z776,Z2185,Z3211,Z776⟩,⟨(R (R u84 Z1021 84) u92 92),Z2374,Z3703,(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨(R u84 Z186 84),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u60 (R u56 Z2652 56) 60),(R u84 Z186 84)⟩,⟨(R (R Z593 u74 74) u92 92),(R u37 Z1913 37),(R (R (R u56 Z2881 56) u64 64) u184 184),(R (R Z593 u74 74) u92 92)⟩,⟨Z802,Z2258,(R (R Z3311 u120 120) u124 124),Z802⟩,⟨(R u7 Z1139 7),Z2418,(R (R Z3944 u29 29) u93 93),(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z339 7),(R Z1737 u33 33),(R u101 Z2734 101),(R u7 Z339 7)⟩,⟨(R (R Z675 u30 30) u142 142),Z2052,(R u121 Z2940 121),(R (R Z675 u30 30) u142 142)⟩,⟨(R u26 Z881 26),(R u101 Z2317 101),Z3375,(R u26 Z881 26)⟩,⟨(R u56 Z1198 56),Z2480,Z4009,(R u56 Z1198 56)⟩⟩,⟨⟨(R Z436 u74 74),Z1799,(R u56 Z2768 56),(R Z436 u74 74)⟩,⟨(R u71 Z745 71),Z2117,(R u57 Z3117 57),(R u71 Z745 71)⟩,⟨(R u91 (R u84 Z948 84) 91),Z2349,Z3501,(R u91 (R u84 Z948 84) 91)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R u121 Z2529 121),Z4108,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u91 Z1585 91),(R (R Z2615 u59 59) u179 179),(R u65 Z67 65)⟩,⟨(R u91 Z535 91),(R u37 Z1875 37),Z2824,(R u91 Z535 91)⟩,⟨Z780,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191),Z780⟩,⟨(R (R Z1074 u69 69) u93 93),Z2385,Z3746,(R (R Z1074 u69 69) u93 93)⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1654 u92 92) u94 94),(R u60 Z2661 60),(R Z270 u5 5)⟩,⟨(R Z597 u92 92),(R u101 Z1936 101),(R u57 Z2923 57),(R Z597 u92 92)⟩,⟨Z808,Z2267,Z3318,Z808⟩,⟨(R u7 Z1149 7),Z2435,(R (R Z3964 u29 29) u93 93),(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z343 7),Z1754,Z2748,(R u7 Z343 7)⟩,⟨(R (R Z704 u74 74) u94 94),Z2064,(R u121 Z2944 121),(R (R Z704 u74 74) u94 94)⟩,⟨(R u84 Z891 84),Z2332,Z3386,(R u84 Z891 84)⟩,⟨Z1210,Z2486,(R (R Z4056 u29 29) u93 93),Z1210⟩⟩,⟨⟨(R u26 Z450 26),Z1818,Z2773,(R u26 Z450 26)⟩,⟨Z758,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3142 121),Z758⟩,⟨(R u91 Z961 91),Z2356,Z3610,(R u91 Z961 91)⟩,⟨(R u91 Z1379 91),Z2545,Z4132,(R u91 Z1379 91)⟩⟩⟩,⟨⟨⟨Z141,(R u91 Z1597 91),(R (R Z2620 u59 59) u179 179),Z141⟩,⟨(R (R Z567 u28 28) u140 140),(R u101 Z1892 101),(R (R Z2853 u103 103) u120 120),(R (R Z567 u28 28) u140 140)⟩,⟨Z791,Z2219,Z3260,Z791⟩,⟨(R (R Z1098 u30 30) u150 150),Z2394,Z3756,(R (R Z1098 u30 30) u150 150)⟩⟩,⟨⟨Z293,Z1712,(R u84 Z2689 84),Z293⟩,⟨Z626,Z2011,(R u57 Z2927 57),Z626⟩,⟨(R u1 Z821 1),Z2276,Z3323,(R u1 Z821 1)⟩,⟨(R u71 Z1175 71),Z2450,Z3974,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1760 u97 97),(R u56 Z2757 56),(R u71 Z368 71)⟩,⟨(R u7 Z722 7),(R u57 Z2076 57),(R u121 (R u91 Z3038 91) 121),(R u7 Z722 7)⟩,⟨(R u84 Z903 84),Z2340,Z3425,(R u84 Z903 84)⟩,⟨Z1222,(R u57 Z2493 57),(R (R Z4060 u29 29) u93 93),Z1222⟩⟩,⟨⟨(R u26 Z457 26),Z1830,Z2796,(R u26 Z457 26)⟩,⟨Z765,Z2145,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z765⟩,⟨(R u84 Z1002 84),Z2365,Z3645,(R u84 Z1002 84)⟩,⟨(R (R u91 Z1388 91) u92 92),Z2560,Z4139,(R (R u91 Z1388 91) u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2479495 ok2479495)
