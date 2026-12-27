import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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
private def s2475552 : Store4 := (node (node (node (node (node (lf 286725) (lf 12282290339) (lf 6107603027) (lf 17114783959)) (node (lf 1433735) (lf 106114751783085) (lf 14967070875) (lf 3244315)) (node (lf 7896026205551489900678) (lf 17114292399) (lf 9445746397715736690848) (lf 15301927012)) (node (lf 35736342749213) (lf 119311039013061) (lf 16040960235) (lf 125356808634426))) (node (node (lf 2483200005) (lf 127555161342088) (lf 50583239802900) (lf 17114816731)) (node (lf 14026940553) (lf 417827) (lf 6241820749) (lf 3260721)) (node (lf 1269787) (lf 140750441808032) (lf 59930162520101) (lf 126454038577176)) (node (lf 123705863954585) (lf 1794253) (lf 15906726061) (lf 14228676692))) (node (node (lf 1188963496839159812) (lf 59926672416811) (lf 51682885550102) (lf 17249067231)) (node (lf 46730922074131) (lf 3355738132) (lf 53332690034775) (lf 3277139)) (node (lf 981886983952621714) (lf 112713432342661) (lf 61029808136231) (lf 100067101294636)) (node (lf 2885984291) (lf 15906513101) (lf 16040911023) (lf 14362001487))) (node (node (lf 112711552868493) (lf 7449468971) (lf 123709622493337) (lf 3326211)) (node (lf 47830836387863) (lf 12550758555) (lf 9371954918371161129118) (lf 3252619)) (node (lf 2214846487) (lf 127008023060679) (lf 15638257893) (lf 12214460470)) (node (lf 6778298373) (lf 1712209) (lf 1007667) (lf 126458199326806)))) (node (node (node (lf 1204357) (lf 15503646887) (lf 12470404365078758055954) (lf 16577650871)) (node (lf 1187857) (lf 11879686289) (lf 1810525) (lf 3277089)) (node (lf 18143619751945) (lf 864793395251757214) (lf 7181475939) (lf 94568200896536)) (node (lf 53328528777241) (lf 8560226109437932765320) (lf 16040943787) (lf 109964048269376))) (node (node (lf 13221568645) (lf 10994736874783114616866) (lf 121510599237829) (lf 8255283293)) (node (lf 7674638256168252833928) (lf 3959840803) (lf 105180088500219139439820828) (lf 3227973)) (node (lf 10404368998033204142098) (lf 1859779) (lf 486445941139456036) (lf 102265050841116)) (node (lf 123705863938201) (lf 1794243) (lf 15906480301) (lf 15436636262))) (node (node (lf 10268778629) (lf 130303739076749) (lf 8191327264458147414166) (lf 17249067233)) (node (lf 1946361877) (lf 3691397142) (lf 69825498701855) (lf 3211615)) (node (lf 51129505521685) (lf 125908377247941) (lf 495452590436827174) (lf 109962706092076)) (node (lf 11476967587) (lf 15906611405) (lf 9372022478413690945710) (lf 15302516836))) (node (node (lf 918820095555379332) (lf 1450159) (lf 977398781112287384) (lf 3227913)) (node (lf 10256632915856673923090) (lf 12953542839) (lf 53332690051105) (lf 10470088732)) (node (lf 6375596055) (lf 1646665) (lf 1908967) (lf 123157516910646)) (node (lf 125905692565667) (lf 12396576851988690042896) (lf 67076786634802) (lf 139653010145376)))) (node (node (node (lf 1335431) (lf 15637733541) (lf 14698602707) (lf 1007707)) (node (lf 3288604689) (lf 11879686289) (lf 51133398294557) (lf 3227943)) (node (lf 119307817394327) (lf 1144019870683611294) (lf 15504023779) (lf 13087473688)) (node (lf 53328528744465) (lf 647245) (lf 59930565189677) (lf 117660629778496))) (node (node (lf 882795696314450053) (lf 129205167038635) (lf 120960574963908) (lf 8188166236)) (node (lf 3422724115) (lf 12282388627) (lf 123709890928845) (lf 3162443)) (node (lf 120407194837147) (lf 46734143692805) (lf 130307497435301) (lf 10469629980)) (node (lf 106113677861009) (lf 5436448837) (lf 69826438324327) (lf 116561655005256))) (node (node (lf 110511187435657) (lf 1062946280693907596) (lf 9076798001593970114710) (lf 141304291655872)) (node (lf 1946329093) (lf 12282290327) (lf 105785658228184424664121374) (lf 3342687)) (node (lf 121506840682637) (lf 8412634141899923931268) (lf 9076843046387410583718) (lf 123156845821996)) (node (lf 8338730055520019054755) (lf 663631) (lf 1153052362330144976) (lf 17047347326))) (node (node (lf 647199) (lf 1433767) (lf 6376104027) (lf 3244303)) (node (lf 100615985504407) (lf 12953510063) (lf 53332488618016) (lf 12886007872)) (node (lf 14966595743) (lf 360328107062231048) (lf 15638241481) (lf 105565599039546)) (node (lf 125905692565637) (lf 14027432081) (lf 2056419) (lf 125905692565637)))) (node (node (node (lf 873787397950718084) (lf 96768164659336) (lf 51132995624981) (lf 8523833403)) (node (lf 10805715085) (lf 12953460881) (lf 53332555767837) (lf 3309867)) (node (lf 118757994471574) (lf 532512) (lf 15504007331) (lf 116558433779736)) (node (lf 88521357631641) (lf 876635) (lf 59930162339885) (lf 139650862661696))) (node (node (lf 1630343) (lf 1053937981860438178) (lf 52232641372183) (lf 8523825262)) (node (lf 5570224147) (lf 3422855189) (lf 1008927827197329612) (lf 3293515)) (node (lf 102815008776339) (lf 11953940561512800755716) (lf 1062975421309026468) (lf 123155772080156)) (node (lf 7084274890716363292816) (lf 7315497029) (lf 16040943847) (lf 126457259802696))) (node (node (lf 86321394720901) (lf 3288719403) (lf 123709622509769) (lf 3252619)) (node (lf 83418980732527781374738436) (lf 67074169126954) (lf 140202833862871) (lf 3244399)) (node (lf 990879889489084556) (lf 56630687899719) (lf 7047274597) (lf 102266795671606)) (node (lf 6778298403) (lf 1712335) (lf 1153052362061512880) (lf 126458065109076))) (node (node (lf 1302673) (lf 35737416622125) (lf 14832853203) (lf 3178773)) (node (lf 118208171532435) (lf 17114341535) (lf 9445746397716005191888) (lf 1695879)) (node (lf 1302679) (lf 114912455614661) (lf 7315742819) (lf 13893058618)) (node (lf 56628540203047) (lf 15101206673) (lf 1859763) (lf 56628540203047))))) (node (node (node (node (lf 286739) (lf 15503515811) (lf 5704933395) (lf 17114783927)) (node (lf 1433759) (lf 12953460911) (lf 14698569883) (lf 3277083)) (node (lf 1253401) (lf 17114292383) (lf 9445746396616225063072) (lf 15436144742)) (node (lf 35736342749209) (lf 128107668906181) (lf 15906726115) (lf 126456320278586))) (node (node (lf 4630683653) (lf 127555161325704) (lf 46734747664404) (lf 17114816699)) (node (lf 11879587985) (lf 417811) (lf 51132995575837) (lf 3326257)) (node (lf 32437539397651) (lf 1614019) (lf 59930430971941) (lf 139648178307096)) (node (lf 123708011454623) (lf 1925325) (lf 130307900350637) (lf 14362894422))) (node (node (lf 1188989885118226436) (lf 59926403964965) (lf 122610110881991) (lf 17114816751)) (node (lf 1946329107) (lf 294932) (lf 69825498701915) (lf 3244381)) (node (lf 1286173) (lf 125908377215173) (lf 495453140528414790) (lf 102266124582956)) (node (lf 6644080675) (lf 14832738501) (lf 17114718383) (lf 15033172047))) (node (node (lf 95118293049477) (lf 7449468967) (lf 119311307448473) (lf 3350935)) (node (lf 47832447000599) (lf 16845856939) (lf 9371950412022486253726) (lf 3187075)) (node (lf 6375612447) (lf 7896134315035445444742) (lf 128108608659657) (lf 13893025846)) (node (lf 10773348923200854310916) (lf 53331750395977) (lf 811091) (lf 139652339056726)))) (node (node (node (lf 1335429) (lf 127005875298467) (lf 14430150867) (lf 2056315)) (node (lf 3288473613) (lf 1450157) (lf 53332555817045) (lf 3178789)) (node (lf 13745371906056) (lf 1144019870952112302) (lf 6778806307) (lf 100065759117336)) (node (lf 35736342732817) (lf 8560262138234951729288) (lf 9224444023324234498218) (lf 12885549120))) (node (node (lf 11074117765) (lf 102816082665643) (lf 990910679573217476) (lf 8188166236)) (node (lf 1204243) (lf 3959840787) (lf 123709890978005) (lf 3342661)) (node (lf 10404369013426501148690) (lf 1613893) (lf 468429893160960036) (lf 105563585773596)) (node (lf 106113677893777) (lf 1925315) (lf 130307497500845) (lf 17047249022))) (node (node (lf 110511187370117) (lf 792728653582860428) (lf 9076798002144061571222) (lf 17249067201)) (node (lf 46731190542357) (lf 30239925518358) (lf 69825364451415) (lf 3244383)) (node (lf 144131132739452940) (lf 117111747289221) (lf 9076870068535266394310) (lf 13892943916)) (node (lf 12013838499) (lf 14832738445) (lf 16040960209) (lf 15435874383))) (node (node (lf 918828891648401540) (lf 11745452199) (lf 1008925627905540248) (lf 3326217)) (node (lf 87421443301523) (lf 12953542831) (lf 53332622934096) (lf 11543830572)) (node (lf 10805829787) (lf 44535120453701) (lf 15638257865) (lf 125356540198966)) (node (lf 11611185285) (lf 14027432137) (lf 2023651) (lf 126459138850916)))) (node (node (node (lf 1335443) (lf 11879637129) (lf 14430134419) (lf 1007675)) (node (lf 5436088337) (lf 12953460881) (lf 6241869853) (lf 3309863)) (node (lf 119307280507017) (lf 1144016572148727966) (lf 15772459235) (lf 109961363914776)) (node (lf 53330676293657) (lf 745549) (lf 7315742765) (lf 123158187999296))) (node (node (lf 1122439) (lf 102816082649251) (lf 120960776315076) (lf 884828)) (node (lf 5570207763) (lf 12550824099) (lf 123709890928797) (lf 3195211)) (node (lf 102814874558611) (lf 55530236715013) (lf 1062977070778040516) (lf 13892812828)) (node (lf 123705863905425) (lf 6241787981) (lf 69826438291503) (lf 117661166649416))) (node (node (lf 13490069641) (lf 1062944631225090188) (lf 123709622509781) (lf 3162371)) (node (lf 46731190509573) (lf 1107986125593821334) (lf 123710025195735) (lf 3178861)) (node (lf 87971467575436) (lf 8412670170696942895236) (lf 9076870068535266164902) (lf 125355869110316)) (node (lf 1351717) (lf 647239) (lf 1153052362330144944) (lf 117661971955796))) (node (node (lf 647215) (lf 16040452263) (lf 6241869907) (lf 3260687)) (node (lf 118208171548823) (lf 12953510047) (lf 123710025212113) (lf 1597575)) (node (lf 10671579287) (lf 468414498119122952) (lf 1908937) (lf 13087752250)) (node (lf 1026915284114751620) (lf 15101206729) (lf 2056403) (lf 1026915284114751620)))) (node (node (node (lf 1089541) (lf 127555161342116) (lf 46734814781461) (lf 8255266875)) (node (lf 14026940557) (lf 1466419) (lf 6510321741) (lf 3326251)) (node (lf 118757524684936) (lf 4362469408) (lf 15772442787) (lf 117657945423896)) (node (lf 106113677910173) (lf 1486246157188972620) (lf 7315497005) (lf 13423370312))) (node (node (lf 1122313) (lf 1053944579064430763) (lf 51682885648454) (lf 8523825246)) (node (lf 10403111059) (lf 409636) (lf 1008927827197329564) (lf 3342667)) (node (lf 120409073868947) (lf 11953940565911115702276) (lf 1062977070777794724) (lf 125354795368476)) (node (lf 8265006124671624741008) (lf 7315628109) (lf 17114718443) (lf 139651399532616))) (node (node (lf 95117487743109) (lf 3288719399) (lf 123709622509721) (lf 3260675)) (node (lf 1237015) (lf 67074169126938) (lf 123710025162911) (lf 3285391)) (node (lf 120956816408716) (lf 1468220762757857351) (lf 57731273498697) (lf 105565330604086)) (node (lf 3020201989) (lf 1695943) (lf 1153051262549885104) (lf 139652204838996))) (node (node (lf 1433745) (lf 35737416605713) (lf 14832853147) (lf 3227925)) (node (lf 118209782145171) (lf 12550856879) (lf 8302034753247350751392) (lf 14228185172)) (node (lf 14966579351) (lf 119310502125765) (lf 7315742763) (lf 116560715481146)) (node (lf 1324087980348203042) (lf 8265082710607389065360) (lf 1728691) (lf 1324087980348203042))))) (node (node (node (node (lf 141839281831940) (lf 12282355879) (lf 6107619411) (lf 16577781975)) (node (lf 1695903) (lf 1450159) (lf 16846119067) (lf 3326235)) (node (lf 18143619768341) (lf 17114259631) (lf 1859683) (lf 17046757502)) (node (lf 53330676293663) (lf 8560262142083443769540) (lf 15906726059) (lf 139650460008506))) (node (node (lf 4630814725) (lf 1400875) (lf 50583239688212) (lf 16846250171)) (node (lf 14027071633) (lf 3959873587) (lf 6241820701) (lf 3350935)) (node (lf 50031738724379) (lf 1630403) (lf 59930162274341) (lf 94568469331996)) (node (lf 88521223381137) (lf 1794255) (lf 15906676941) (lf 15033983072))) (node (node (lf 84122371432581) (lf 59926672416805) (lf 122610110881943) (lf 17114718431)) (node (lf 46731190509587) (lf 1499191) (lf 69825498701911) (lf 3277149)) (node (lf 18143888236565) (lf 117111478853765) (lf 495453140528414758) (lf 105564659515436)) (node (lf 2886000675) (lf 15906480325) (lf 140203773485287) (lf 15034081376))) (node (node (lf 112711552835717) (lf 11879702699) (lf 123709622395033) (lf 3178761)) (node (lf 47832446984211) (lf 16845856923) (lf 1843297) (lf 3219847)) (node (lf 2080595991) (lf 8486430125394151096454) (lf 15638257893) (lf 116560447045686)) (node (lf 11611185315) (lf 53331750395921) (lf 811059) (lf 125359358771296)))) (node (node (node (lf 1597573) (lf 8486322024707295297670) (lf 14698586323) (lf 1040507)) (node (lf 2214731785) (lf 106114751766673) (lf 6510321755) (lf 3227941)) (node (lf 17593863946248) (lf 1144019870952112286) (lf 7181492323) (lf 102264782405656)) (node (lf 53330676293661) (lf 8560262142083443769480) (lf 1941613) (lf 13893107776))) (node (node (lf 13221601413) (lf 102815948431523) (lf 120960776315090) (lf 999532)) (node (lf 1543675923) (lf 12550856883) (lf 123709890977949) (lf 3211591)) (node (lf 87421711769747) (lf 55530505183301) (lf 486445941139210276) (lf 13087506460)) (node (lf 123705863938193) (lf 1925339) (lf 1067481769849749676) (lf 13422420040))) (node (node (lf 13490004101) (lf 1062946280693907620) (lf 9076770979996205891734) (lf 141304358772929)) (node (lf 1677893637) (lf 3691298838) (lf 69825364418591) (lf 3277151)) (node (lf 88521223397517) (lf 125908377182341) (lf 9076870068535266394278) (lf 116559775957036)) (node (lf 11476983971) (lf 8707854109071898083468) (lf 17248919761) (lf 15436734566))) (node (node (lf 918828892453707908) (lf 1433771) (lf 1008925627771322520) (lf 3162383)) (node (lf 100615582834835) (lf 12953542815) (lf 53332622934048) (lf 12214919222)) (node (lf 10805829783) (lf 44535120437257) (lf 15638241481) (lf 126456051843126)) (node (lf 15369347237) (lf 15101206733) (lf 2023635) (lf 139653278580836)))) (node (node (node (lf 1597587) (lf 15637733513) (lf 14698569875) (lf 8523833451)) (node (lf 5436219409) (lf 1581233) (lf 53332555767885) (lf 3326247)) (node (lf 87971199107208) (lf 1581121) (lf 15369789603) (lf 10201194520)) (node (lf 53330676293649) (lf 745551) (lf 7315693645) (lf 125357211287616))) (node (node (lf 1237127) (lf 129205167022243) (lf 1761367) (lf 2089087)) (node (lf 1812127763) (lf 12550824083) (lf 123709890863261) (lf 3244363)) (node (lf 120407060603027) (lf 55531042086981) (lf 1062977070778040484) (lf 116558702215196)) (node (lf 123708011454617) (lf 7315529805) (lf 13503516619794991923246) (lf 123158724870216))) (node (node (lf 13490135177) (lf 1062946280693858444) (lf 119311441764553) (lf 3195139)) (node (lf 5704491029) (lf 1531963) (lf 140202833862875) (lf 3244397)) (node (lf 990879889489084556) (lf 8412670172895966150788) (lf 9076870067985174806694) (lf 126455380754476)) (node (lf 3020202019) (lf 778319) (lf 1071986469257216176) (lf 123159530176596))) (node (node (lf 1216014783430770704) (lf 1958063) (lf 6241869851) (lf 3293455)) (node (lf 118209782161559) (lf 17114341559) (lf 141302345490653) (lf 13422878792)) (node (lf 1302683) (lf 468418346611163144) (lf 1925227) (lf 109963645616186)) (node (lf 1368103) (lf 123709085524113) (lf 2056371) (lf 1368103)))) (node (node (node (lf 2483101701) (lf 1044931881714614408) (lf 51132995510293) (lf 8255135803)) (node (lf 10805715081) (lf 450611) (lf 53332555702301) (lf 3178801)) (node (lf 972865490711134344) (lf 17248559265) (lf 8634112179769926238370) (lf 123155503644696)) (node (lf 123705863954589) (lf 1695949) (lf 13429720636300764741676) (lf 1597519))) (node (node (lf 40133852209157) (lf 1053944579064422562) (lf 51682885648406) (lf 8523726942)) (node (lf 945853788618670227) (lf 409620) (lf 1008927826794610844) (lf 3342673)) (node (lf 981871590655615122) (lf 117111747322053) (lf 1892455) (lf 126454307012636)) (node (lf 1335331) (lf 14027432133) (lf 16040943791) (lf 14227767375))) (node (node (lf 95118293082253) (lf 7449485359) (lf 119311441666201) (lf 3285391)) (node (lf 30238247673875) (lf 549471593488007194) (lf 140202833862815) (lf 3309935)) (node (lf 120957017759884) (lf 1468229558850879559) (lf 7047274569) (lf 13087719478)) (node (lf 6778363941) (lf 1827023) (lf 1007715) (lf 123159664394326))) (node (node (lf 1695889) (lf 1369121227842879504) (lf 14967070931) (lf 3277079)) (node (lf 118209782210711) (lf 12550856863) (lf 9445746397716005191840) (lf 14362402902)) (node (lf 1826975) (lf 110514274869385) (lf 7449960547) (lf 117660227125306)) (node (lf 1324114368627269666) (lf 1728595) (lf 1126035161941164210) (lf 1324114368627269666))))) (node (node (node (node (lf 1106053) (lf 15503581351) (lf 5839151123) (lf 16577781943)) (node (lf 927837191354318982) (lf 12953460909) (lf 9224371956933029675162) (lf 3178785)) (node (lf 18143619768329) (lf 17114259615) (lf 6913040483) (lf 85772107743256)) (node (lf 35736342732825) (lf 7969930299079227113608) (lf 16846282987) (lf 13087801408))) (node (node (lf 11074084997) (lf 32438613270563) (lf 119311307530437) (lf 16846119099)) (node (lf 14027202705) (lf 3691405331) (lf 6241755165) (lf 3178821)) (node (lf 50031738707987) (lf 1728707) (lf 486445941139456068) (lf 100066027552796)) (node (lf 106113677893785) (lf 1925327) (lf 15906676909) (lf 15302418532))) (node (node (lf 9731907717) (lf 97318390292621) (lf 9076798002144061571270) (lf 9445881521099734106334)) (node (lf 5704425491) (lf 3691397158) (lf 53332690001951) (lf 3342685)) (node (lf 51129237069845) (lf 125907571875973) (lf 468430992672604198) (lf 13087637548)) (node (lf 11208532131) (lf 13758931085) (lf 140203773452463) (lf 15301640271))) (node (node (lf 112711552966797) (lf 11879702695) (lf 1008925627905638600) (lf 3211529)) (node (lf 47832447049751) (lf 1126002723126591642) (lf 53332690051153) (lf 10201653272)) (node (lf 6375596059) (lf 8486466157489704943750) (lf 15638257865) (lf 117659958689846)) (node (lf 15369281699) (lf 53331750363153) (lf 679987) (lf 126458870415456)))) (node (node (node (lf 1204359) (lf 11879637157) (lf 14295916691) (lf 1007723)) (node (lf 5435957257) (lf 12953460909) (lf 6241869909) (lf 3211559)) (node (lf 17593863929864) (lf 1144019870952046750) (lf 6913024035) (lf 105563317338136)) (node (lf 35736342700049) (lf 8560262142083443753096) (lf 7315742821) (lf 116561118134336))) (node (node (lf 13221798021) (lf 129204227498147) (lf 118761551708356) (lf 999516)) (node (lf 1812111379) (lf 12282388643) (lf 121510733455517) (lf 3227975)) (node (lf 102815008792731) (lf 55531042054213) (lf 130307497681093) (lf 109961632350236)) (node (lf 123708011454621) (lf 1053962173398220994) (lf 1957999) (lf 13893173320))) (node (node (lf 10268844169) (lf 8707655931444491223180) (lf 9076798002144061472918) (lf 17248821441)) (node (lf 5704458261) (lf 100617327796375) (lf 105784551419033653416149022) (lf 3318163)) (node (lf 121506572230797) (lf 7822338331541218279556) (lf 8781695141208057757862) (lf 117659287601196)) (node (lf 12013854883) (lf 1695823) (lf 17248886993) (lf 17046683727))) (node (node (lf 647185) (lf 16040452267) (lf 1794139) (lf 3211535)) (node (lf 118207768879251) (lf 17114341563) (lf 53332622835744) (lf 12483354682)) (node (lf 1319071) (lf 468418346611163204) (lf 1908965) (lf 139650191573046)) (node (lf 15369281669) (lf 123709085556881) (lf 2023603) (lf 139653412798566)))) (node (node (node (lf 1597603) (lf 15637815461) (lf 1744981) (lf 8523833435)) (node (lf 9731940489) (lf 1450129) (lf 6510321749) (lf 3260715)) (node (lf 972865490711134344) (lf 532528) (lf 15772475619) (lf 13892780056)) (node (lf 87046200935750735069642768) (lf 876623) (lf 7315693613) (lf 126456722931776))) (node (node (lf 1368199) (lf 837765199746654370) (lf 52232641470487) (lf 69827176546398)) (node (lf 3422740499) (lf 837769598262853778) (lf 121510330736797) (lf 3260747)) (node (lf 120409073885339) (lf 11953868503918762827780) (lf 1044961022799544484) (lf 117658213859356)) (node (lf 123708011454609) (lf 6241755205) (lf 13503584176538449985582) (lf 125357748158536))) (node (node (lf 7379382255801213173892) (lf 1433647) (lf 119311441764505) (lf 3227907)) (node (lf 5704425477) (lf 32438948806682) (lf 123710025195679) (lf 3211631)) (node (lf 120957017759898) (lf 1630279) (lf 1908841) (lf 139649520484396)) (node (lf 55528357404707) (lf 909391) (lf 1153052362329948336) (lf 125358553464916))) (node (node (lf 1187975) (lf 1450033) (lf 14967087323) (lf 3326223)) (node (lf 100615985488019) (lf 17114341551) (lf 141302345474257) (lf 1105999)) (node (lf 14966579355) (lf 468418346611146760) (lf 7449976939) (lf 12482895930)) (node (lf 56628540137507) (lf 14027399313) (lf 1859795) (lf 56628540137507)))) (node (node (node (lf 4630585349) (lf 127554490237064) (lf 50583239802948) (lf 17114816747)) (node (lf 11879456905) (lf 483379) (lf 6510321693) (lf 3244337)) (node (lf 118757994471560) (lf 141300197630113) (lf 1876069) (lf 125354526933016)) (node (lf 106113677910169) (lf 1679555) (lf 15906726117) (lf 1695939))) (node (node (lf 40133852274697) (lf 1417261) (lf 47834259308566) (lf 17249067247)) (node (lf 1677893651) (lf 3355738132) (lf 1826911) (lf 3227987)) (node (lf 981886983952629915) (lf 125907840344261) (lf 61029808365607) (lf 139648446742556)) (node (lf 2617548835) (lf 14832771277) (lf 17114718439) (lf 14228774996))) (node (node (lf 112710479126669) (lf 3154468903) (lf 123709622493385) (lf 3293443)) (node (lf 30238650343447) (lf 549471593488007194) (lf 140202699612375) (lf 3342703)) (node (lf 2214846491) (lf 1468229559387799623) (lf 7047258185) (lf 109963377180726)) (node (lf 55528357404677) (lf 1958095) (lf 1007699) (lf 125358687682646))) (node (node (lf 1302663) (lf 11879702701) (lf 16846151899) (lf 3326231)) (node (lf 6715326495144419672198) (lf 17114292407) (lf 9445746397716005126304) (lf 15033491552)) (node (lf 1318945) (lf 119311039013063) (lf 7449960491) (lf 123157785346106)) (node (lf 11745419427) (lf 5839167571) (lf 17114783975) (lf 11745419427))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb223f8c3430855 0x131c3f9c43d0bce 0xeac00c47f581ce 0x1dec197841e8757) (w 0x8823fbc7750f02 0x21a3fcc5690412 0x9423fdc1ad033a 0x122421847fd85c2)) (q (w 0x19b4371869c8fff 0x24434ec07504fa 0x200e14585d29003 0x1982402c6130c59) (w 0x1762330c0050cc6 0xc5a403c3f9052e 0x71c106480984ee 0x18b2405c2210446))) (q (q (w 0x1b8435a480d8b1a 0x203e002839b0cae 0x204603c807b0611 0xb22409c29d057d) (w 0xa7415e481581b6 0x206614f82ba902f 0x1432bc6590cad 0x1dd417f875e8cb3)) (q (w 0x19ba40dc29f053a 0x1403a86550dca 0x207e0c68318903b 0xa5c11180a10bb5) (w 0x17412a48218ade 0x13fa412c2971047 0x64c18c482787f2 0x9440e4823c9053)))) (q (q (q (w 0xa7c15e41c984aa 0xa5c02782209057 0x21c027880a905b 0x18c2405c2f9052a) (w 0xa2c10d482f8b1a 0x20ce0e6820c9063 0x2a241ac1dd0575 0x74c15d483780ba)) (q (w 0x20ee2b787b69073 0x19de03a86630ced 0x20f62c684890c65 0x21a405c2f51015) (w 0x74c111483f8366 0x103c21648418576 0x211620584469087 0x211e25a84ad075d))) (q (q (w 0xa4412a809b0bb5 0x102c22548498b4e 0x5cc05d80fe9097 0x14442b2854c909b) (w 0x21462b78534909f 0x1132429c12105b5 0x12cc21648558816 0x17dc213853690af)) (q (w 0x216e195842e90b3 0xe6c33786e50d65 0xa542ec485d80ea 0x218614a85d290bf) (w 0x1a5a431c1b50239 0x62341c6830db6 0x2f234bc7730dde 0x1efc0434865881e))))) (q (q (q (q (w 0x17dc21548678df6 0x141c2ac852a90d3 0x21b61f9838c90d7 0x46a3d0c7a10031) (w 0xa543a2486f88c6 0x180422548718516 0xfcc32785da90e7 0x21de2d3828f10eb)) (q (w 0x10ba43cc3ff0845 0x1034216487b8bee 0x8840e381f290fb 0xa0c04341f38446) (w 0xa0c102822090ff 0x220e0b780869103 0xbb4043488584d2 0xf6c1aa8388910f))) (q (q (w 0x22261ce879f07b2 0x1f72445c29d058d 0xc941c5487990f2 0x88a446c0190646) (w 0xabc169488f90e2 0x7fc10e48918402 0x224e1a1853683ff 0x18ba44ac5df0c5d)) (q (w 0x165c31648978c26 0x181422648998c1a 0x21e43ea489b86c2 0xb0a43cc46508ba) (w 0x121c1d7489d803a 0x2286104821e913f 0x21a451c1e7043d 0xacc00c48a584da)))) (q (q (q (w 0x6a408e48a7856a 0x88a455c4651153 0x88a456c28b03da 0x21a457c221038e) (w 0x10b2458c2f705f2 0x79412548b38bee 0x22de13f8086916b 0x2296173816f1149)) (q (w 0x221a45cc4c50c75 0x198c35d488785d6 0x21e623188788cc7 0x6245dc40b0859) (w 0x8b417348b5916a 0x4cc0a688b4917b 0xc041818086829b 0x9fc115814c916b))) (q (q (w 0x229c0cc88a5010e 0x22fe359839a829b 0x21a460c13310c9 0xd0c29948c38456) (w 0x231e1388220918b 0xbf404348c98506 0x178431748cb85f6 0x69c0d48792919b)) (q (w 0x1d140a68770919f 0xa142ec414d834e 0x178431d48d18b86 0x235630c82d891a7) (w 0x235e15e85e70845 0x23c1b748d9819e 0xffc21e48db86e6 0x5dc24084e091bb)))))) (q (q (q (q (q (w 0x15dc2be852682ef 0x237e306862c8afb 0x23861b3856b06c5 0x1402471c5070a51) (w 0xa6443f48e587f2 0x16fc104854c90ff 0x12c1a2838a91cf 0x167c289853291d3)) (q (w 0x23b6142808691d7 0x140a477c17f0631 0x111a478c64f036a 0x152a479c4d30822) (w 0x112a47ac5b90a2e 0xd3429b48f781e6 0x158c29b48f983de 0x10c247dc5110686))) (q (q (w 0xd2421548fd881a 0x7c40f4801891ff 0x194c37186789203 0x21a33cc00501b2) (w 0x87a481c1710146 0x33c161490583de 0x24262ee862c920f 0x159410d490b8a52)) (q (w 0xd842b18550921b 0xb4a487c5110c0a 0x68441f491181ea 0xf14014834e907f) (w 0x7bc10f85350a6e 0x1774294491391f2 0xd1c29b49158c62 0x24660b98140922f)))) (q (q (q (w 0x73613581cd0479 0x151a48dc06704a9 0x197435b491d83ea 0x1ade362865d8736) (w 0x20aa48fc17f0635 0x33c211492181aa 0x24962b285349247 0x2462493c32f0849)) (q (w 0x3d422649198176 0x24ae1ff841e9253 0xe6a496c1870631 0x3ec16946b58d6a) (w 0x24c60c6831a925f 0x46a499c0ef0179 0x77440c493581ea 0x24e62838542926f))) (q (q (w 0x175a337c66f00e9 0x10e41ba493b8b5e 0xa3414080868873 0x24f61ac85468503) (w 0xeba49fc0e30591 0x10824a0c6250c4e 0x251615f89438bce 0x18ac195858d0a71)) (q (w 0x37440e4947884a 0xa7415d494981be 0x25362ef84209297 0x125c2104947928e) (w 0x1434287880e929f 0x254e2f0863092a3 0xafc01d81d30431 0x33c0874955821e))))) (q (q (q (q (w 0xb4c138888292af 0x256606482bc9107 0xb2a4adc5ed0855 0x1634319495d853a) (w 0x1aee35d839a92bf 0x184c4b0c49f0c5d 0x10cc205846a92c7 0x250c15e49658862)) (q (w 0x13824b3c0d51287 0x25a6226844f0822 0x25ae2ff85bf0a95 0x10fa334c6e10cd1) (w 0x154110496d81b6 0x1aa637086a892df 0x25c637186530009 0x25ce02e81a502b9))) (q (q (w 0x10ea4bac60d0c75 0x882260c4050982 0x55a4bbc29700a6 0x7ac4bcc0190266) (w 0x8b40e8497b83ca 0x794116824a92fb 0x16262c4823892ff 0x260628885130b91)) (q (w 0x1dc43cc82ff0eb5 0x261646682bc9307 0x12244a1c0cf1285 0x26263778086930f) (w 0x18ba4c5c51112d5 0x134482498d8c1a 0x12f41d084ba920b 0x12f62b685328977)))) (q (q (q (w 0x12e24c7c8cd0575 0x10fa4c8c39f0752 0x12244c7499387fe 0x265e2ef841e932b) (w 0x7744c749998c5e 0x1e024cec7951337 0x225c319859705de 0x2676244899d0912)) (q (w 0x267e1ef83d90bb1 0x14ea4d0c0330229 0x26640e9832b12be 0x12244ce856f131e) (w 0x263e289853492bf 0x268e2b7899d8b3e 0x2a24d2c0d50579 0xa4c19049a7809e))) (q (q (w 0xc1418380869353 0x45416882189357 0xc8c1928384935b 0xbcc1788086935f) (w 0x26ce06d843c9363 0x11e623c8477088d 0x12ea4dac5af0c71 0xeba4dbc1a7036a)) (q (w 0x17642ed83c90b02 0x15414a88409373 0x165c39187ed0ada 0x233431786330c1a) (w 0x15bc29d48418912 0xaec2c681d31377 0xcac19787ed0c66 0x1e124dec29d1332))))))) (q (q (q (q (q (q (w 0x1dbc244889705d2 0x210424487bb137a 0x26f6244898c9083 0x26343cc48419082) (w 0x261c4af8841137f 0x3bc22548418912 0x1174300801912bf 0xffc1738791045a)) (q (w 0xcac1a3841f114e 0x1bc43c381ed0a76 0x106c29549878c46 0x11dc4c3441b8bc6) (w 0x107c25c83fd08f6 0x7b429d832b0786 0xaea1e1c4170912 0x261e31989990a4a))) (q (q (w 0x261a4e0c5df0c55 0x33c2124987853a 0x14ec1e1832b0e1e 0x1d144c3879503da) (w 0x225c3b8883d1082 0x205445543c38912 0x270e14e80d50e56 0x18c0a788a705cd)) (q (w 0x1c3c02a89c2938b 0x26fc1e18817019e 0xf0e2b9875b0912 0x205a4dfc1b71161) (w 0x16842eb49c381aa 0x15cc4dc49c78b76 0x272e02980a89393 0x27361478573133d)))) (q (q (q (w 0x27263a587471391 0x27244e7c2991161 0xfcc3a586eb095a 0x211c4b387269393) (w 0x271c4e684890eba 0x274632783f3051e 0x274e2b385bf0bb1 0xcc37488ab0dcd)) (q (w 0x211c39448ab806a 0x35417787738ee6 0x193c1f9828f138e 0xa742448897057a) (w 0x274632789cd13a2 0x27444e489670e49 0x1d5a4e4c64f0912 0xe3a4e4c9c9137a))) (q (q (w 0x26124e8c9af06aa 0xc8c1aa49d58912 0x354067870686ab 0xe2419289d5108e) (w 0x105c4e8846506aa 0xfcc2b985db0792 0x275e0f5822293a3 0x176c43b85a113a2)) (q (w 0xfcc14789cd0ae6 0x211c38348778c9e 0x275406a80cf0e22 0x176c2d0887700aa) (w 0x273414783f30ae6 0x26bc4dc48778c9e 0x1c144438784935f 0x16a42eb49b992ea))))) (q (q (q (q (w 0x21de43b89c8939b 0x21c4e4c05d02a5 0x6408a81790176 0x15cc45681eb1112) (w 0x222444587409113 0x22bc0fa80371192 0xa542b982210446 0x22264db89910976)) (q (w 0x1df241bc3f7106d 0x23263bf8785098a 0x27461ce83a50971 0x15420b88771111) (w 0x7d40e9821c9113 0x33c14e82c71026 0x221c44b870d0eb2 0xa3c0d5883693ab))) (q (q (w 0x33c0e9881293b3 0xdc37686e7043a 0x2756147857313aa 0x25124edc82f04a9) (w 0x163412a49dd83a6 0x12244ec89d493bf 0x222420b89d10976 0x15b429d49d590ee)) (q (w 0x18ac2c685250ea6 0x108421285df0656 0x1c24067881303a6 0x14c4ea49d98e82) (w 0x2786244888913b2 0x98c0df80251291 0x18e440984250322 0xb2406789570c1a)))) (q (q (q (w 0x1ddc3c2829d058e 0x225c3ac870d0efe 0x27444f088871162 0x2754019803b082e) (w 0x122443b888913b2 0x19ce36d86728323 0xe8c1e487fd0391 0x1740a9847b0972)) (q (w 0x12ec03d81ab051a 0x36c08c41c9882e 0x225c4c6878490ef 0x17b422748898912) (w 0xf6428044498892 0x1e4189444f87ba 0x177c41749d580f6 0x8c421081d3049a))) (q (q (w 0xa34443482f928a 0x21040c883c293b3 0x15bc4c387948323 0x18e42d785d28787) (w 0x278e3cc865113c3 0x1744f2c7fd02a5 0x278c1818301010e 0x278e25d89d10de2)) (q (w 0x6940cc88c304a1 0x18ac2c689e302a2 0x12ec37889d10912 0x169c0f6853a82a3) (w 0xcac19787951187 0xf0c0a885df083e 0x105c24488970ee2 0x1a1a0a8c84110e2)))))) (q (q (q (q (q (w 0x2f2343c66d0dc6 0x229c00c808701f2 0x53c031822b045a 0x264412a824d00ba) (w 0x21c420b84bb13a2 0xffc31587910b1a 0x253c0e983fd0bbe 0x54438780cf1026)) (q (w 0x1e243c988970ee2 0x210424486f10eb6 0x36c4d040f98322 0xbac0e482c9010e) (w 0xa744db89d105da 0x724443414f882e 0x1bb20a8c41713a2 0x53e07c8151029e))) (q (q (w 0x113423b860109c1 0xff41ff86fd0892 0x1bfc37380cf129e 0x54401a803900fe) (w 0x105c4e8814f08da 0x86a0a7c19101f2 0xb1c0fa81518ade 0x1d225dc29d03da)) (q (w 0x12ec3c046878d0e 0x122444b8759130e 0x16344dd414f829e 0x26462ef862b0977) (w 0x3e607c8287029d 0x53e32585bf0ba5 0xb1c02781f50441 0x27444d0c8870ade)))) (q (q (q (w 0x261c3a9829d0dd6 0x105c3a288970e86 0x1d1414a88410912 0x26444a749e39082) (w 0x204c0e989870ea6 0x1c2406784250656 0x1d044f187510e82 0x3e6420848901f2)) (q (w 0xcbc4c8c41b083d 0x4cc48087950abe 0x1e1c0e9894502a6 0x168412949018de2) (w 0x8c431289c51202 0x211c0d488970ee2 0x1bc43c489670e56 0x64424487870f1a))) (q (q (w 0x193c190490181f2 0x175a4f3c28f13c7 0x17444383df07b2 0x279a4f4c28f13ca) (w 0x1fb24dbc417136e 0x1eac19788470b46 0x18ac2ef860d083e 0x9424f3c4890b1a)) (q (w 0x211c1188625138a 0x1334265885c93d7 0x24044db80f893db 0x246648c81169203) (w 0x1c3a4dbc8970eb1 0x27be48084891286 0x193c4f482ef13cd 0x33c41749e7835e))))) (q (q (q (q (w 0x279c37986e7108e 0x1f22417c2870912 0x14ec19789e78ade 0xcbc31587c90b1a) (w 0x10940e985df0656 0x1c5c06789450842 0x92a417c489105e 0x8c431289c513ba)) (q (w 0x1e6c06789d9108e 0x20bc3d787130dea 0x144c4a3482f8912 0x10940e9832f0f02) (w 0x1c343b980cf128a 0x50c24488970ef2 0x251c4a18712928f 0x1cea417c489105e))) (q (q (w 0xcac197862b0976 0x108421281d30bbe 0x1c1c39780cf128a 0x3e44f7882f12ce) (w 0x12ee24489010322 0x1fda417c56f0bb5 0x18c631885df0c26 0x17f23fbc04f0229)) (q (w 0xfe449d41cf839e 0x21c432788870c72 0x1d5c306862b0b1a 0x1d2c375848905de) (w 0x210425d874501f2 0x16342cf86309203 0xa641fc85d68c63 0x1d5c2dd86311162)))) (q (q (q (w 0x105c3278901131a 0x64437587450912 0x12ec3a58747108e 0x1c9207cc0f91082) (w 0x1d0414e80f9134a 0x14ea07cc8410976 0x225c3b841918b4e 0x3e424482ff0533)) (q (w 0x175c05289e48977 0x18e404385af00ba 0x105c4e882fb05fa 0x163407c86510de2) (w 0x12ec3cc860d0c56 0xa6442088710912 0x33c4a244bb8912 0x27440e489b08c63))) (q (q (w 0x72607c84bb082e 0xba40e488970ddd 0x72625d80f90912 0x1e1c24489eb0531) (w 0x211c2d086f10f1a 0x12ee0e4878d0f0e 0x1bbe2fb85f30b15 0x21c2423c055023d)) (q (w 0x278a25dc4bb1082 0x1de44c44901835e 0x251e07a84489277 0x72425d82871201) (w 0x12ee24488968393 0x72424489670e55 0xba417a88888393 0xf241e582509113)))))))) (q (q (q (q (q (q (q (w 0x3e444481c89313 0xba444b87428393 0x3e40e487450912 0x10e43c840f99082) (w 0x13f427f845b07c2 0x22d43cc41c9897e 0x155c3c481c912ea 0x86c01d804f00aa)) (q (w 0xb244bd81f50432 0x1bc43c68787058e 0x3e44678793053a 0xe6c331869a8393) (w 0x70412f857b0452 0x184c16c82bb0c5a 0x97c0e4877084bf 0x125c24784a1058e))) (q (q (w 0x72614e878b047e 0x97e35086db0d11 0xf0e0fa83c30435 0x4cc05e85f30299) (w 0x25ec00c88a7034a 0x36c1e181e503d6 0x225c3b882c70592 0x1e343c3823f01f2)) (q (w 0x5360e4829d0de2 0x7260ac82e10495 0x14fc3cb85690a9d 0xd8c1ff85e90a0a) (w 0x1bc43c687870f22 0x15321e1c5af03ea 0x173c302844b0bee 0x116c22484fb06ca)))) (q (q (q (w 0x1bc43c687870786 0x13ea1e1c5af03ea 0x1b5a21cc46507e6 0xe6c2da86b30dca) (w 0x12fc21c83c28b9f 0x18344ba86390787 0x25cc06d88b50f32 0x1e3407c82c70592)) (q (w 0x1e4c0a6829d0de2 0x10e63ad8497119e 0x192418680830615 0x53424b87930872) (w 0x25cc45a430b8eb6 0x1bc43c680f90ca2 0x18e406d83c2861b 0x3e416382c912ea))) (q (q (w 0x1d6c3cc860d053a 0x1d6c0a6830d0c92 0x69445a8650861b 0x1bc43c6830d0352) (w 0xc2c14c875b029a 0x1432b8680829b 0x59406b82998252 0x20ac15d81c1016a)) (q (w 0xa7416482d905b6 0x250417340b58c26 0x19c1238063114e 0x5960b7817502b2) (w 0x5960b28289010d 0x532123c497112d 0x20da0a6c23f10e2 0x123c05a430b80a2))))) (q (q (q (q (w 0xc3614888b6816b 0x7f205ac0b5112d 0x1a44359839b0b62 0x1b2c36486e10dca) (w 0x6fc24784a1099e 0x8c444f43c384c6 0xff412682e105c6 0xb8e31584210b1a)) (q (w 0x12fc17184970785 0x1e64306863912ea 0x724033805d116a 0xb2440980df03a6) (w 0x1e1c07c893f058e 0xa74378878d0f16 0x25520e4c70f019e 0x33c14e82c703ea))) (q (q (w 0x72638781c902fe 0x3e40e4826902c9 0x596378878d0f0e 0x13641f9845909f1) (w 0x59405a87708393 0x5363ad8143029a 0x1d6c0a689c30e55 0x5962528966829b)) (q (w 0x25cc04342e38e56 0x3e417182fb05fa 0xb8e0a686f10f1a 0xaec0e18579101d) (w 0x184c14f85e90c5a 0xaf406b80c70832 0x10e6250848f053e 0x1ac437186d30b39)))) (q (q (q (w 0x1e2c21c46578736 0xb8e1718771112e 0x78c32986e30d15 0x1740ae4653800a) (w 0xbec17e80870cc7 0x1a6e41587708d13 0x1bc43c680f90d12 0xb8c38780cf029a)) (q (w 0x33c25289848d13 0x1a84344872a8d43 0x276a344c2e30e1e 0x1e4c24b863103a6) (w 0x21c3fd860d0132 0x1e3417f82fb0f32 0x1a84395814d0de2 0x1a240b782e30e1e))) (q (q (w 0xb8c38780cf0d36 0x5be306862a829b 0x2632171c5f10a99 0x14540e846898872) (w 0x28e05188848d37 0x53611f88710299 0x17364d385cd0641 0x1ff2350c4971289)) (q (w 0x221c02e81590b9a 0x5d413683128b9b 0x1e02189c15904a2 0xfec4c385d50ade) (w 0xc4c033811908ba 0x18e406d88c90b5e 0x5bc2c682c91372 0x1d643c2829d0c1a)))))) (q (q (q (q (q (w 0xc4e2728497112e 0x1f0c3f486890efd 0x173419083130c9e 0xdba189c9731162) (w 0x3e418945cd865e 0x125c3154313829a 0x1ace2d785448d63 0x25d2369c22f0499)) (q (w 0x25ca36bc2c902d2 0x53418989b101f2 0x15bc4c387c88627 0x25ec16381f50436) (w 0x1f1424b829d0f3e 0x210632784fe906f 0x20de1ec83dd106e 0x50c41b80b50ef1))) (q (q (w 0x1f443448778906f 0x20dc3b182f505d2 0x53407c8313079e 0x20de2c6824c8627) (w 0x862331c663110d 0x1f0c21c4885808e 0x1e0221cc247112e 0x1ac42c685251376)) (q (w 0x10940e985df0656 0x33c24b86a1129e 0x198c21c870d0efe 0x10e6189814d01f2) (w 0x53232ac6550009 0x20aa21cc43913c6 0x18c4bc4663819e 0x16341268255045a)))) (q (q (q (w 0x1e7c4a785df0d62 0xf64420488983a6 0x204c44487c507ba 0x33c0a180b50ef2) (w 0xc4c38b814d01f2 0x18e2420c4390ec6 0x24fc16389750786 0x2104174814c8787)) (q (w 0x210441587789083 0xc4c21c8717019e 0x125c4c3873a8627 0xc8432787391342) (w 0x19cc03a4439853a 0x1c9c0b284388ce7 0xba4189814d02ca 0x125c1e14439829a))) (q (q (w 0xf0e306829d0e62 0xcac29289bb0e75 0xf0c0b784250b1a 0x594177873f0dae) (w 0x33c40981d3053a 0x38c21e43c38e0e 0xd842a546d787fe 0x10e41e147178c0a)) (q (w 0x1c9c0b28313029a 0x534174831302ca 0xf0c0b287328787 0xbd439f43c38626) (w 0x1ca405a86890e4e 0x13f205ac1650e62 0xfd4043443989b2 0xc4c1e180b48d13))))) (q (q (q (q (w 0xd442640b5829a 0x5de1ee8176829b 0xd92189c26f0b11 0xf7c2e44365864a) (w 0xd8e19283628787 0x138a1b3c32506cd 0xca428e44e387ba 0xd4e19183528a3b)) (q (w 0x13821a8c32306a1 0xdc10644e187ba 0x16261358832841b 0x3fa080c0350201) (w 0xf641fd40ff806a 0x15e019805687f7 0x240a1a7c323069d 0xf7c4c045c987ba))) (q (q (w 0x13461ea84d09067 0x16d2267c3d5099d 0xf441f445b587ae 0x16de1eb85b687d3) (w 0xb22420c56f1159 0xc94470484d854a 0x227e2ac88e29113 0x1dca453c46311d1)) (q (w 0x15cc4bb47738ef2 0x173e1eb85ce915b 0x26ba45bc00d1225 0x196c00248e1933e) (w 0x1632f80048cb7 0x1d232fc67100e9 0x19d403a466d8cda 0xe6e35c839a80eb)))) (q (q (q (w 0x1022338c6c10811 0x1b8c33644098d7e 0x195637286548cdb 0x1aba33ac6e5117d) (w 0x1b8433d46af8dc2 0x1a36370868c8cf7 0x1022348c6e10d21 0x1b6c32d44098dc2)) (q (w 0x1636780048cb7 0xe6a03ac6cf00e9 0x1a94335439b8d9e 0x19fe352867e8cd7) (w 0x1a52342c6a50d09 0x1a9435146958d4a 0xca619480188d47 0x62191c3230031))) (q (q (w 0xc9c00c439f873e 0xc961928018864f 0x621d4c3a90031 0x1e7c00c46a58f3a) (w 0x1afe3cd80188d73 0x62360c7470031 0x1e9c00c46cf8f56 0x1b8639680188db7)) (q (w 0x62371c7a90031 0x1e1c00c46e58f46 0x1d1e3ae80188e5b 0x62388c7110031) (w 0x541d740198f4a 0x3600683ae802b 0xeba00bc017075d 0xf4c1ad43af8de6))))))) (q (q (q (q (q (q (w 0xd761e9835c86b7 0x1ae21afc3d306bd 0xf6c1b246b98df2 0xd8e1ed836286cb) (w 0x16221b3c3db06cd 0xe41924589806e 0x1a9637b86a4864b 0x22221d7c6f9075d)) (q (w 0x1bd435f46f387b6 0x1b0637586c08d7f 0x1b6a367c7050d9d 0x1ba437046db8e02) (w 0x1b8e38186e28dc3 0x1e82372c6fd0dc9 0x1bc439646e98df6 0x1cb637687468df7))) (q (q (w 0x62388c6e70e21 0xbdc40540198dfe 0x8c400a86fa8e8f 0x8c4006878d045a) (w 0x16540f1475d8f1a 0x25c432c868b0d6a 0x1e6e01680688f0f 0x8ac11686b9010d)) (q (w 0x1e7619184308d73 0xea23cfc0150dd1 0x17ac2a947a18276 0xa74164454f8a9e) (w 0x1e8e15982e68aa7 0x124c253860f0d69 0x2f23d2c6330c5a 0xad420780eb0272)))) (q (q (q (w 0x1e9e15a886481d7 0x19c4330850b0bd1 0x130c26286bb0cba 0x1eae1e384308f53) (w 0x202e15082a30cb1 0x222615a82b30751 0xd9245fc5130bf9 0x238e224844b0c0a)) (q (w 0x21a474c627090d 0x3ac08a82fb009e 0xa2410c40eb81da 0x3c417d8087009e) (w 0x8040e885eb05a6 0x240e156822d03ca 0x1906281864109f5 0x244368c6770da1))) (q (q (w 0x18bc0b18471099e 0x18344ba8319062e 0x7d443b82ca899f 0xfe432485da90ef) (w 0x25061fc86409227 0x10b24a2c7c31039 0x17412549558be6 0x17fc2e2854a92ef)) (q (w 0x25ee340812892f3 0x1b823cfc0170f3d 0x1a5a4c0c017002a 0x55a4c3c017002a) (w 0x5c36049a190a6 0x1a6411449af802a 0x1a662bf8005800a 0x15fc03a86dd0b69))))) (q (q (q (q (w 0x4a434182289373 0x1a0e06782bc8453 0x5c00a800d0df5 0x26be00689ae9377) (w 0xd724c3c00d130d 0x22e24e2c65f0d5e 0x5439649d18c32 0x276e3b18017001a)) (q (w 0x27760c981870e71 0x26ea4c0c00d1301 0xbcc14049bb8f1a 0x343cf49e38642) (w 0xcfc2b185328f3f 0x12f619f84bc93cb 0x18ea4f4c2f310fd 0x18da264c6190992))) (q (q (w 0x18ea4f5c3d707aa 0x60c18c49ef82c6 0xf441ea84ee93e3 0xc9c19485fc93e7) (w 0xecc1d8842493eb 0x27e640586b493ef 0x13fa4fdc1930635 0xfb427f49fd87e6)) (q (w 0x1e7e3df879e93ff 0xf323dfc4bf0c75 0x63c32f4a0180ce 0x28164f483209407) (w 0x281e1e883d509d5 0x1fb235bc6b70951 0x107a504c7e50c92 0x82c2a64a0b8802)))) (q (q (q (w 0x159c506c6070a32 0x284614780b4941f 0x284e35a850b0cb1 0x28562dd861f0c8d) (w 0xb2250bc5e30a8d 0x149a06fc2a501be 0x9742e74a198a12 0xc640af82da9437)) (q (w 0x287625f897482bf 0x208a50fc4030845 0x125c317428d851a 0x288e252898c9443) (w 0x1aea512c48f0c5d 0xb6c2bd81290d0a 0x178c20f4a2785b2 0xa3c1904a298a4e))) (q (q (w 0x28b626286369457 0x14da517c4d91089 0x2732518c34310f6 0xc8a1f8c29107e2) (w 0x7424e6c2af0562 0xf842ea4a33846a 0x1014203880e946b 0x28e62f08638946f)) (q (w 0x28ee25584d509f9 0x13f428184dd0d11 0x12c41f685028d13 0x11842fd8856947b) (w 0x29061f9838e947f 0x290e1ad86af0d69 0xafa476c29711d9 0x61418c4a4583c2)))))) (q (q (q (q (q (w 0x29263098758948f 0x10b2525c463085d 0x12fc4714a4d8bf6 0x14442a84a4f81b6) (w 0x294e0d589a894a3 0xce619c86610d55 0x1a0a355c3590a85 0x179c21e4a55853a)) (q (w 0x10ba52bc0e3127e 0x178c2a14a59868a 0x297613b821894b7 0x202a52fc61710b9) (w 0xffc21d4a618666 0x297e30a8a5e94c7 0x25a6224817d12d1 0x2112532c5dd0c55))) (q (q (w 0x2b40744a67897e 0x92c2c2823c94d3 0x29ae0f5806304aa 0x14ea536c3ff129d) (w 0x163c35a4a6f8686 0x2996532852694e3 0x195440580bf0579 0x202a539c66f0cbe)) (q (w 0xb0c15d8a75819a 0x29e6244842c94ef 0x1ad253dc17f0229 0x18bc31683bb091a) (w 0x29fe308862e94fb 0x7d44454a81891a 0x2a162f3843e9507 0x134253cca790c5d)))) (q (q (q (w 0xd6422046c98d92 0x2a2624d885c950f 0x225624b8895129d 0x253e35a81bf0cb1) (w 0x2a2e30785930c59 0x107a546c1bf0575 0x14c1c449c19382 0x2a462b985d8951f)) (q (w 0x236047808d09dd 0x16fc2ff817d0c8d 0x136432486469527 0x262e2b0898a952b) (w 0xc8200fc01f0675 0x7b429a4a97834e 0x21a54cc5110b4e 0xa2c48d4a9b8336))) (q (q (w 0x16e428b854c9237 0x16e428b8716953b 0x2a6e0d58a9a953f 0x1962550c1dd04f9) (w 0x17942954aa383b2 0xaf2553c2bb154b 0x202c32a8aa98186 0x88a555c1d903c2)) (q (w 0x15a44b54aad80aa 0x2ac619788d6955f 0x2ace12e825b0a89 0x23b2348c6910cbd) (w 0x88408f811b02da 0x5b408d4ab58412 0x12644b34ab7823e 0x25c4353833692cf))))) (q (q (q (q (w 0x2ae62f0862c8d4f 0x2aee0ee85970576 0x18b424984a714e1 0xa84466865914e3) (w 0xaec06180d10bc2 0x202c5384abd8586 0x29fa538c5e1119a 0x163c35a8a7f8926)) (q (w 0x30c32c87a50b2a 0x7640f08a71057a 0x2612538c777157a 0x1e1a55fc49f0192) (w 0x26140ec81e10186 0x182422b88549583 0x3b44374ac381ea 0x14262848a1290df))) (q (q (w 0x149a509c29d1069 0x242a211c4230bc6 0x18b2562c59703ba 0x18aa563c60f0b1e) (w 0xadc4fa494d929a 0x5c00a800d075e 0x111c22d80fe9593 0x1b9426c860108a2)) (q (w 0x5400b8327064a 0x9c40e840ff875e 0x2602566c26d1597 0xc942a847338e66) (w 0x260628881ef03ce 0x2582497c2b1125d 0x32438c4acf8c1a 0x27c10f4ad181aa)))) (q (q (q (w 0xabc192409f8436 0xabc10582d295a7 0x33401e810e95ab 0x2b5e2318432807b) (w 0xb640e082591039 0x14c1114ad9832a 0xf7c1ee864695b7 0x26ce25f89b287bb)) (q (w 0xe2a11cc26d0471 0xf142ed4add86c2 0x2b860f7822295bf 0x16cc31c4ae3809a) (w 0x1341a3838895cb 0x285e50b843e95cf 0x23e4574c5f70861 0xa2402389d695d7))) (q (q (w 0x86c013822095db 0xd401b82d295df 0x12dc257800c95e3 0x23e41a68aeb0a26) (w 0x2bce256848695d7 0x2bd619082f71535 0x114257bc60d0c6d 0x5e41694af982fa)) (q (w 0xcb4199880e82f3 0x2bf65638a7c95f7 0x24f62ad85071279 0x13c257fc13302b5) (w 0x1142580c3e7032a 0x10c2581c41301f6 0x80c2a64b0586a2 0xa0c54d4b078a32))))))))) (q (q (q (q (q (q (q (q (w 0x27c02b821e9613 0x1ec02b88809617 0xd8e01c8362961b 0xa0c58680270435) (w 0x2942141c881040a 0x294c4d848818aca 0x24162b8890494a3 0x290e26284c31485)) (q (w 0x2b6a442c1eb1109 0x181c4404b0d8526 0x17ac29a4b0f8412 0x296e52d843e9623) (w 0x4c1d6823905cd 0x14a211cc13b056a 0x250a589c5070ab6 0x17b442b4b15892e))) (q (q (w 0x5c00a86ce962f 0x7842954b198fa2 0x12c400b43338666 0x8c41734b1b8956) (w 0x156c197852a963b 0x3458c455b8a0e 0x4cc3674b198fa2 0x2c7e0ae815700c6)) (q (w 0x89e309822705bd 0xd920f4c1e90da5 0xe41b342df8072 0xd9e01c86f286cb) (w 0x261a369c3c70f35 0x1d2c4d746f38ef2 0x1e6e28b89788ef3 0x2c0a4bcc567153d)))) (q (q (q (w 0x182449749878c12 0x26be2308b16925f 0x12f2499c4131265 0x14444f244bd8b4a) (w 0x28ce1598a3293cb 0x24a2492c5111249 0x180454a49298c12 0x2a7e2b88ae2952b)) (q (w 0x2212571c57115cd 0x189c11c48858512 0x7a62d181e88473 0x28924acc29f12b1) (w 0x16a448d4a258c22 0x26062b289809237 0x22da113c2a9044d 0x2bc444142a9920a))) (q (q (w 0x22de0058a6a9107 0x26c2482c5611531 0xf545214a6b801e 0x113e22786889487) (w 0x2ad2344c3d513d9 0xf543d449ed8ad2 0x2a6624b898c8f53 0xf6e1ed83df0a9d)) (q (w 0x188c30f86210de5 0x28ce28d8a32956b 0x3aa481c0111205 0x118c43d40eb801e) (w 0x21ec2994ae78686 0x2c5e2fb85329607 0x162a590c13711d1 0x2c8e11885a10b72))))) (q (q (q (q (w 0x25f2592c13702b5 0x25f6159851903ca 0xc3a343c687032d 0x7460bc81d104da) (w 0xb0c15d8a7515f9 0x1654246885c94eb 0x183456388df0c5e 0x165424d8632964f)) (q (w 0x257e209895e9653 0x1e8a595c22b0495 0x26f43b747a38c4a 0x2cb417789b6965b) (w 0x273c19049b78912 0x2cb603a86dc939f 0x273a597c06304a9 0x2bd63258af51612))) (q (q (w 0x2c264db817502ad 0x2cc651084310ec9 0x2cce32c859b0d69 0x89c54588df0556) (w 0x1dbc30c876105b6 0x221c3ac814108de 0x2400d8b091162 0x1d04376876300d6)) (q (w 0x26dc0ab812102ba 0x102c45c8766844f 0x1da45988a210eca 0x184c325864f0ede) (w 0x1bb43b1887f0642 0xf1c443875902ea 0x1d8c0ae8157044e 0xb0a113c9b70dda)))) (q (q (q (w 0xcbc21142ab83ba 0x872584c55f0847 0x26d42c54b318ade 0x18b43b5858d0a26) (w 0xb944ed860d1132 0x18d44ea813705c2 0xaec121862c85cb 0xb924dac29f05ba)) (q (w 0x1d040ab815d00be 0x2bd202fc227136e 0x17c3b787630dda 0x8940e9883680bf) (w 0xa3c16e82bb0c5a 0x17c3ac829f1492 0x89e4db81570242 0x4dc2d485a113b5))) (q (q (w 0x221c02e81590ffa 0xa3c4db86ed0ec6 0x2c5a02fc22700be 0x89e21889650ada) (w 0xb962ec83c10ba5 0x76410d856f0ed5 0xb7409486810cb2 0x74c14f822504d6)) (q (w 0x75432c8a7c8783 0xf0412687411516 0xaec46f81d30b1a 0x33405f848d0992) (w 0x1d8414f82bd131a 0x2bd43b786190e16 0x21fc0d787690eb2 0x1bb43b18a9b0336)))))) (q (q (q (q (q (w 0xf060a1805f034e 0xf023fec58d1009 0x1d8c02f81ab110e 0x33c210405f8dda) (w 0x189c44488bc8783 0x3444054837826e 0x56c04c806a917b 0x324161496582ae)) (q (w 0x9d4124858a936f 0x5d44658311159a 0x22d428d87a30c4a 0x19c02e8017110e) (w 0x4400588370566 0xa7449f4249845a 0x275630688b88623 0x92c2c681d30a51))) (q (q (w 0xc344bf4a4984a2 0x2bd60978acd8022 0x19924bec20312f9 0xf240ac4b3592e2) (w 0x2cde07c878e82b3 0x92400b8af50f45 0x440058837045a 0x94c09781588017)) (q (w 0x25fc05181e5159a 0x2c008822d0492 0x1f5c067871e8017 0x5e417d808682b3) (w 0x94e52988868493 0xb1a3d1c8df0fa1 0x15a41ed4837854a 0x163432587a287b7)))) (q (q (q (w 0x15bc14a899e92ff 0x291c544497f92fe 0x1f4430886490f8a 0x237c319862d1516) (w 0x9dc13c827b0bb2 0xf3c1ec83df062e 0x77444f499f8ade 0xf7630183dc94a7)) (q (w 0x25fc3c6858d133d 0x1d2c1d3839d0b5a 0x267e2c688de92ff 0xb2a544c27b10b9) (w 0x19843b18acd815a 0x1aec0ec81e105fe 0x126c15d82bd0de6 0x2b1c2f086130c22))) (q (q (w 0x19243e2862d0c66 0xf3c1d283a7073a 0x169c3e4858d0f46 0x21123d1c1f512fe) (w 0x222c3b14af58c12 0xf743e84b3983ea 0x2ce4316860b0c1a 0x1f421eec58d0f46)) (q (w 0x184c30686f305fe 0x1e8e1d283a7073a 0x10c259cc58d0c5a 0x2b42a94b3b87fa) (w 0x76440b8659167b 0x18cc1db86b5004a 0x18b4308860f0a4e 0x141c2c683cf113e))))) (q (q (q (q (w 0x1f241ed87cd0ab2 0xf7459c87630b4e 0xcbc29643db92fe 0x764059878687bb) (w 0x18b440582bb0bd2 0x2b141998afd158e 0x25fe2468507079e 0xaf259cc60d131a)) (q (w 0x2cfe1e78afd1016 0x2cfa597c1eb165d 0x18342838b390666 0x192c32787d10f8a) (w 0x1f243e687af0bae 0x15bc2b48573052a 0xf6c1ec83df0f1a 0xcbc4cc4b398aae))) (q (q (w 0x2d0e0ca86769683 0xf7c32488090bad 0x21725a2c3db07b2 0xeec23889ef0122) (w 0x263418c857704ba 0xc5c31d863911be 0x2d143e88b478c1a 0x2b43c347d1879e)) (q (w 0xf3c4458553037e 0x1e8c15d87630042 0x18bc46686110c1e 0x2cfa3b1c9850c66) (w 0x1ebc283833312fe 0x15a42b987c90f9a 0x155c3e287630ade 0x2ac41480d88f47)))) (q (q (q (w 0x93412a80630d72 0x8433d831704ee 0xaf437986b503a6 0x1784309860f0576) (w 0x127c24b87330f46 0xe743e2848d0936 0xe94042807d074e 0x1d8c1ed86f9079e)) (q (w 0x203a03ecb39047e 0x11c44ba408583b2 0x33444e810e873b 0x2ce43e8807c874b) (w 0x1d2c55d89e680fb 0x2bc56c407d80fa 0xb6c01083170632 0x132440c882b0c32))) (q (q (w 0x3b416943a7853e 0x202414a878c879f 0xf641ed807d0baa 0x36c220407d87be) (w 0xf6e031815c87b3 0x18ca1efc8bd0585 0x6fc40e44c9894e 0x1be61ac843a8d73)) (q (w 0x19823a5c0570431 0x10823b1c0bf019a 0xab4169478d81aa 0x10ca3d7c0db0f47) (w 0x104459047c58686 0x11543f847c9895a 0x1f4605f86608f9b 0x207628b86251645))))))) (q (q (q (q (q (q (w 0x227605080a70441 0x14444c082a91615 0xa421948bd8aca 0x1e1a014c1eb043a) (w 0x2604486497f83b2 0x279e1a58432921b 0x2b66033898902b9 0xd06026834115b9)) (q (w 0x21a3fdc07d0ff5 0x1f43a3408780fa 0x221e03e88868e8f 0x2292465c07d1195) (w 0x1f441f48a580fa 0x21fe03e887e907f 0xc32441c07d1105 0x1f44df430d80fa))) (q (q (w 0x22c603e88b0937f 0x26aa45ac07d1169 0x1f405149ab80fa 0x26c603e89b08147) (w 0x276200bc07d002d 0x1f448149d980fa 0xa0603e82809207 0x52075c07d01d5)) (q (w 0x1f4006401580fa 0x278e03e89e2801b 0x23b2502c07d1409 0x1f454d48ed80fa) (w 0x27b603e89ec9537 0x29424b4c07d12d1 0x1f45754a5180fa 0x29ae03e8a6a95bb)))) (q (q (q (w 0x3fa564c07d1591 0x1f44f440ff80fa 0x2bae03e8b1a93d3 0x2a4e7c07d139d) (w 0x1f4124400b80fa 0x1f603e82528493 0x1532129c40b0f99 0x1fec22747cd8b7e)) (q (w 0x2c2e2e18086889f 0x2c6e01a80390899 0x1afa591c2ad0bf9 0x188c5914b39802e) (w 0x16fc2b385d09647 0x2d162df8a94967f 0x14ea4f3c4b713cd 0x1c922d5c3490b56))) (q (q (w 0x343714b498192 0xc8a5a5c015002e 0xebc5a6c015002e 0x625a7c34d0692) (w 0x2d4600a800d002e 0x3400a80170dc9 0x2d5622c850096a7 0x21125abc411090d)) (q (w 0x2bac0068015064a 0x2b4a575c4b108a6 0x2640dd4ad38562 0x2d660ab815b02da) (w 0x14da5adc4df130d 0x2b4c4404b5d969e 0xedc1b74b5f8412 0x23e45af85fc96c3))))) (q (q (q (q (w 0x10c25b1c5650a22 0xdca5b2c42d06f6 0x2bbc5694b678076 0x2da62fc82090aa2) (w 0x155202fc05f0e4d 0x2a522e2c5c50a2e 0x16fc2a742e385c6 0x12ac5754b6b8ad2)) (q (w 0x15541b3854c95d7 0x16fc2b482e286cf 0x15562bb8a1a85c7 0xaa250dc0490235) (w 0x28c08a4b6d8aca 0x12410482d316d2 0x2dc657889aa96df 0x2d3a022c045023d))) (q (q (w 0x8044514b73917e 0xa440d2830a9147 0xc2e47687f88523 0x2d3a07fc00d01fd) (w 0x5c36d4b75895e 0x19e25bbc00d002a 0x6940434b79815e 0x3cc027808696f7)) (q (w 0x1c42079c119023e 0x81c0434b7d802a 0x200e2b4880296ff 0x67e0d8819f010d) (w 0x7c61a681f10a71 0x2e0610489e90441 0xb4a5c1c34d085d 0x8245b7888115a6)))) (q (q (q (w 0x2e1e1f0836e970b 0x2df25c4c0a10ba9 0x4625bec00d002e 0x2d7a5c5c0f508ae) (w 0x2d7e2fc820916da 0x1bec003856916dd 0xdcc46d804096db 0x2e3e01d8114971b)) (q (w 0x17cc13888f7010d 0x19245a282e3100e 0x116c26c85bf0ad2 0x2d1602a811a91ef) (w 0x3d422b8ac305be 0x9c01783889723 0x2f40bb89868713 0x220a5c9c41301f6))) (q (q (w 0x3b44604b95834a 0x4445ca48c1855a 0x5e4089830a972b 0x15442fc82d3172f) (w 0x2e6610486070ad2 0x249e1978991124d 0xaea4c8c60715a9 0xf4c4e243df87be)) (q (w 0x3a405b82bc938b 0x24434340b794d2 0xa8c5544ad5862e 0x6040c5865e9553) (w 0x9dc2b48b689737 0x181c07a82d3062e 0x20241104b9d8412 0x2e7e10480550ad6)))))) (q (q (q (q (q (w 0xab43d18af1172d 0x2de25cbc6070412 0xb6c0ec8ba18042 0xa7c30c88191056) (w 0x19e25d1c77d0fbe 0xccc21e81d9015a 0x17742ef82bd0576 0x1dd42af88b90bc2)) (q (w 0x2e8c26289d10f02 0xd8c20b8881172e 0x181c0818b9d08ce 0x1e025d1cb9f0412) (w 0x207c5d14a7194e2 0x2e8c3828b989747 0x2e765ce8b9f06c6 0x29ee18c804914f5))) (q (q (w 0x24bc4c88ba38032 0x2e625d2c20901ea 0x1bfc5cf8ba506c6 0x26445b64b99973a) (w 0x82430380f5125e 0x2e5c4e8877096db 0x1e4c3cc8b6d0f22 0x1ebc3b84b6d9732)) (q (w 0x22e42ef8619087a 0x1e4426282090c0e 0x2e5e13a83668f5f 0x3c09989c9010d) (w 0x2e6613d831a9393 0x1cf45cec3590e5d 0x2e9e0cc8152974b 0x21a5d4c4e90631)))) (q (q (q (w 0x124027832715f2 0x2e4c1008271022a 0x182457882d3172a 0x186431d4af981ea) (w 0x2eae4778114972b 0x2e4a5d6c8350fd5 0x6645bd4b938562 0x4525d7c11516f7)) (q (w 0x1e725d8c04f034a 0xd641b9479d864e 0x186421e877c9767 0xe9a5dac63b0bbe) (w 0x23265da88c907aa 0x1cf25dac5df0c75 0x2ea44c64bb7903e 0x2ec44654bb992ea))) (q (q (w 0x1cac24c878c9777 0x1e360cc80868933 0x10ea5d7c049175d 0x2ef61ac8bb5976a) (w 0x17ec1fe8af90931 0x11743c782df08a2 0x1e4430480f508ae 0x2ee44ba84bf098a)) (q (w 0x2e4c5d1449996da 0x117416f86091122 0xb640e08ba095f3 0xa7c40c82db1056) (w 0x50c5dd877f0c32 0x2e8620b86ff0206 0x2e8e32a868f03f5 0x17941508ae50a8e))))) (q (q (q (q (w 0xb0c15d80d10bc2 0x6fc4a24bbf9552 0x25442a38ab31783 0xdd41b983b1004a) (w 0x5fc0c581150076 0x13345df8319062e 0x1ce45548bb50996 0x119c2ae83591742)) (q (w 0x1f743e182c50f6a 0x1e365d8878c8317 0x2be40c580551755 0x20e410c418b8fce) (w 0x178c2a381f511da 0x15741ac843f0bce 0x2be63ee86ff0f6a 0x1a1c3f285071565))) (q (q (w 0xc5c13b8091153e 0x2a7a5dac7c30632 0x50c5da4bc391da 0x24413c8686976b) (w 0x8625e2c319062e 0x2f143a84bc791da 0x40c5da80191206 0x2ed60a187930f86)) (q (w 0x1f944518bc30031 0x2ed437f85570ab2 0xc645728ad4976b 0x50c5da877f0c32) (w 0x2b563c987c30206 0x4ac18d808b0295 0x19644a286811736 0x1784150802515ca)))) (q (q (q (w 0x20ac15e82c310f2 0x2b5439c80d51552 0x1f5446e84cb099a 0x44c3ee8af908c6) (w 0x36c07a80ed01e2 0x1f0c5b687e70316 0x862045c4990f26 0x29ec367412b840a)) (q (w 0x182407a88911726 0x8820a5c45d05be 0x154476818b85a2 0x2eac382857301e2) (w 0x86224cc79900aa 0x119a43cc1e5061a 0x2db40a584170932 0x151a24cc08b0f32))) (q (q (w 0x25164a88679037e 0x29ee20380ad087d 0x20ac1d88025128a 0x1e141b983751032) (w 0x50c5d58bbb0076 0xd6438287cf0206 0x251440f873e928b 0x13061ac84c10aba)) (q (w 0x7d441c8705178d 0x10fc2f385e30a8e 0x157406d80f10226 0x1f6c23187bb06b2) (w 0x118c3dd84c10fde 0x1f8c3f784990fb6 0x1e643f48b6d0296 0x2b4c494408b8116)))))))) (q (q (q (q (q (q (q (w 0x16145a9414b8bf6 0x24a61a280308933 0x65418d809509dd 0x2bdc52385b110ba) (w 0x263424d848d15ca 0x1a9a04ac60d098a 0x13be15081958772 0x46c08c809d1105)) (q (w 0x2b4a04ec60901ea 0x15b41c2404b8096 0x12c16f49458686 0x3d44b4809d0236) (w 0x4bc5d3404b8c12 0x2b4e54c87d8825f 0xe324b4c0f512d1 0x13145de4ad587ee))) (q (q (w 0x2d4e076811a95f3 0x1fc04087a3061d 0x220a5b6c035006e 0x2734076811d014a) (w 0xe341c58347111a 0x2e4e02a85711146 0x2b525cdc8af1119 0xcc08d4ad58ae6)) (q (w 0xd0c2b8838a974f 0x229c5cd4bb580aa 0x2e6e02a857311da 0x24bc4488a1b0649) (w 0x82430380f512d2 0x2e5e28c8b9692d3 0x181c2b289811141 0x177c45c48a18412)))) (q (q (q (w 0x1eba5ddc4c5087a 0x22c02547af92d2 0x2f2654c87d29787 0x2525e5ca990f61) (w 0x46c06d844107a6 0x2b4c5de8bcb00aa 0x10ba04acbc9098a 0x12444185fb139a)) (q (w 0x2b4e08d81191762 0x232604382fb1191 0x3c406d811f034a 0x13c4644bcb95a6) (w 0x2b4c06d80f11796 0x2f0c0458b6d012a 0x2f0c4ea8bc8812b 0x2db64de842c9193))) (q (q (w 0x22c04a85ed1192 0x27545678736812b 0x1ba204acbc3012a 0xb4c50d82b11532) (w 0x232610486071322 0x2f2446480db1775 0x2eee2d783669193 0x122427488b315ee)) (q (w 0x824303898d0632 0x22c04a89691192 0x12c4ea8790812b 0x22c04a87af0116) (w 0x1ed406d8b44812b 0x47a3d7cbbd11ba 0x1e4c02a88c991de 0x2f0e477811c91bb))))) (q (q (q (q (w 0x150c2a385b1129d 0xdd41d8802512a2 0x132c464803b06e6 0x15741ac8bbd177e) (w 0x19ca1d8caa9058a 0xdd433e83190126 0x23244c9803b016e 0xb14081855d06b2)) (q (w 0x23743da40b7899a 0x12c3ee87af016e 0x1e4c57287c30116 0x232205bc60d0fce) (w 0x1ebe2ae835916ce 0xcac3d78b9b0f69 0xd9421980ed01e2 0x1bfc0258ba10fba))) (q (q (w 0x1ebe4c684890fce 0xb7c1d88ac30fb9 0xec63f387c30f6a 0x3b407883651735) (w 0x1ce41d88b4501ea 0x22c05b87d50f5e 0x2de04a87930dfe 0x264416982b10031)) (q (w 0x2e5c04343b18c0e 0xec407680f10032 0x181c37f8049009e 0x23243c943b18412) (w 0x25405b89690762 0xe1c3dd40958116 0x13c41ab836b07c2 0x47c06d817f087e)))) (q (q (q (w 0xffc495832b0236 0xdae0e98818816f 0x12c3f18497016d 0x2de04a808b0fd2) (w 0x19f43c682570ce5 0xf9c2108a690232 0xdd426380db09ce 0x15741ac843b1326)) (q (w 0x2dc01d80550f76 0x1fbc02587e307fe 0x1f3c04582c50206 0x1fa44b3873f0e0a) (w 0x1c144f640b7812a 0xe1e05b808b012a 0x1fb419784971255 0x1543dd83631102))) (q (q (w 0x8244b487e3070e 0x1fa404580b70c0e 0x2de04a87db012a 0xe1e15082a30cf1) (w 0xec601081bf0cf1 0x101c15e82bb0a8e 0x36c21f85e70bc6 0x40c2ae83590982)) (q (w 0x2d4c55b8b9a87cf 0xd941f387bb00aa 0x1c143f7804b0fc6 0x12e0a187e9082e) (w 0xc2a1f3c1dd154d 0x7940e844218e0a 0x1b3c157851912fa 0x2aec3ab84210092)))))) (q (q (q (q (q (w 0x2e7c1b188810fda 0x25a456980ed01e2 0x1c1402586070412 0x2543cc808b016e) (w 0x1cfc40f87e88097 0x12e04a87990096 0x22e2d781f50a9d 0x10c204ac02d06a1)) (q (w 0x6145a140b7969e 0x4cc58e801483a3 0x5d409e4421856a 0x13061a3853a827b) (w 0x131e4c68ba90c75 0x139e1648a4f12e9 0x173c36f83e50ced 0x4f417343e58b6a))) (q (q (w 0x19f6527863a827b 0x1e3640581d50575 0x2c423d7c27f1655 0x76c33c488183da) (w 0x31c50f48c983aa 0x24ae438825491bb 0x249a4a7c0d71489 0x156449c49278abe)) (q (w 0x18c0f5892a9273 0x2a645dc878e9257 0x197c55583de92d3 0x2b41d849918cde) (w 0x222c2a9881f1296 0x1d9a1d8c29d057a 0x105c08183b113aa 0x2db250fc4570763)))) (q (q (q (w 0x12c50f8a4f8816 0x25a402583b112d2 0x115c45c87908763 0x293c3c84a1f8c1a) (w 0xec44b489d5143e 0x58406a86868763 0xc6415e825b0122 0x40c2a9888b062e)) (q (w 0xa743ea87930f86 0x25a602583b10ed2 0x8412d80911781 0xaf418b83191296) (w 0x154c44580e501ce 0x287e14e84570fba 0x1a1a527c1d31295 0x14fc31c4a6993de))) (q (q (w 0x14fe14e85e91116 0x222c31c81f51775 0x2b9421b84ce9557 0x183429f855312ea) (w 0x226c273453f8f86 0x17b453c44e78816 0x10dc2f485051556 0x25d406d84e70fba)) (q (w 0xa7430686ff0aa6 0x1da450f853f0fce 0x25a41d887930096 0x24412d86b88763) (w 0x2b418b83191116 0x252c273c0210aa6 0xc5a35cca470a7f 0x25a65238a8b1512))))) (q (q (q (q (w 0x17cc3138625016d 0x1ae635c82bc816f 0x287e14e87e90f9e 0x1dba35cc29d0d71) (w 0xec43cc804b143e 0x185c261863a8097 0x1a2c54581e28763 0x149440589710d6a)) (q (w 0xb0c49188df004a 0xa84151848f0942 0x33c15e89430bce 0x12c54c871d0f86) (w 0xaf424789f88987 0xec10e468b930a 0x2094465492383ea 0x1a2e545868a904b))) (q (q (w 0x25c640584090bd1 0x1af24fcca8b1511 0xdb41f480430cd6 0x13c4087808f13ee) (w 0x9bc1e14043884a 0xddc2ae835e811f 0x5e45e3435f86e2 0xdc62c7862a86db)) (q (w 0xd3a1f4c5a70bb5 0x1054210466b805a 0x2bfc05e80670be6 0x289a20ac13316b2) (w 0xc5426146bd81be 0x60c4fc44c38c6a 0x27de18b831904f2 0x251a50fc3ff0df1)))) (q (q (q (w 0x15cc4364a7988b6 0x2a26027811e90db 0x21a436c36510d9 0x2aae2b988ed15b6) (w 0x3de07b812d0179 0x23b455582050435 0x189400a4ad38ae6 0x12b425a84218842)) (q (w 0x7f256dc13302ae 0x2cae16c8b1d838a 0x1a1a501c1831405 0xb840a94b4382c6) (w 0x2bfc0338420968b 0x540068b3896b3 0x14762c1851c9673 0x24422c1c4ad1641))) (q (q (w 0x1ebc3fd4b678c12 0x9744fc880096db 0x18e418b8319099a 0x123c250860d12ea) (w 0x9742674801931a 0x130c2728801062e 0x21a267c60d0c72 0xaf2400c03501fa)) (q (w 0x2e6e0638b978546 0x2525cfc04f0431 0x17fc2e24095878e 0x1fde0d887f68b8b) (w 0x2d7a591c6031645 0x14c56a4b5f8bde 0x29662318a5895ab 0x273a07bc2b101ed))))))) (q (q (q (q (q (q (w 0x15ac1a049cf8c96 0xb8e30082e28683 0x2dc22f7c5ef16d1 0x4443c4b698c0e) (w 0x2e860038bae90f3 0x92258fc00b163d 0x15945c2424995e2 0x2dbe0038b6e8acb)) (q (w 0x2d8a47bc60111ed 0x2bc41b64b638c0e 0xf961eb83e486db 0x922578c60316e1) (w 0x181c2b24249855a 0x2dbe3038b6e8acb 0xf724dac6131369 0x9e44fc43dd8abe))) (q (q (w 0xc5c0488b4293f3 0x24441b34b438632 0x82430385f10bea 0x1864595883686cf) (w 0x5c4fa45f5854a 0x28e449f4911801a 0x2cae09986e29473 0x1b7a5b8c5950a4d)) (q (w 0x15fc2fa85b50d2a 0x20dc46a863904c6 0x15643db45f5854a 0x12bc21046df8aba) (w 0x105620a8b85896e 0x10b4219840d169d 0xaec1958aa4975f 0x189c5a7842a954b)))) (q (q (q (w 0xc8a5dcc5f30c4a 0xd34219402f805e 0x2efe2b88a309777 0x38c51c808b0599) (w 0xfb42d48a008117 0x11c4202843a9403 0x2a16542893e9473 0x21325e0c0950865)) (q (w 0x1e1a33ec6190cfa 0x237c5638a7f0546 0x7640f081dd057a 0x2a160718a84978f) (w 0x14362bb850d0a85 0x14ca5e4c627169d 0x7d41664bcb8b4a 0x1745a28976979b))) (q (q (w 0x22fe31288be968b 0x2f3e2cd85930d75 0x2a2c5e8c3bb0d6d 0x2f3a5e9c8df131a) (w 0x11c42aa4bd5891a 0x155646f898d0776 0x24fa5ebc2b50649 0x127435a4bd9854a)) (q (w 0x295a24ec2990cb2 0x7dc4a44a57898a 0x7e616382c903f2 0xc5402584c30e31) (w 0x1c38844c38c6a 0x97c0cb4949801e 0x97404889ef04fa 0x65e31c83170632))))) (q (q (q (q (w 0x130c272860d1132 0x1f1c267425f9446 0x123c505425f84be 0x149c1dd841e84fb) (w 0x2f6e44c87d69417 0x2af44c68149178d 0x97c3eb87bd0632 0x65c12f8bda8293)) (q (w 0x18340a484c309ca 0x97e3c686588293 0x35c3c6c1db0585 0x1c542674bc784be) (w 0x9ec13c8a68899f 0x183451183170632 0x18344f584c309ca 0x1834511819694d3))) (q (q (w 0x65e53484c309ca 0x27aa1e3c3c70cd5 0x142429544c38c1a 0x9742bb885c8a57) (w 0x237c31c848f0942 0x244261860d131a 0x19ae18c8183062e 0x27e2534c5950c65)) (q (w 0xee44fc4bdd8942 0x28945ee89990c66 0x2f7e2cd863297bb 0x64c4f94be18942) (w 0x272e47689ca97c7 0x2f961e98a630f81 0x1da25f3c7c110b9 0x203a5f4ca55162a)))) (q (q (q (w 0xf545f24beb944a 0x1a2c412875097cb 0x18b40e980250b1a 0x1dfc39c890711ae) (w 0x178414f84a1094a 0x1f0c06782bd130a 0x2442345cb150dfe 0xc5a5f6c3af002a)) (q (w 0x16ec07f4bef97ba 0x27fe25a89fe81ff 0x27fc3b98b570de5 0x136432387290b76) (w 0x204449d47738c02 0x2a543b9827502ea 0x1dfc18c817f0c92 0x1dce18a877d1052))) (q (q (w 0x7142bd82410451 0x289431680dd04b6 0xb1c16d82d9062e 0xa9430980df0592) (w 0x8a62088af281bb 0x27fc1f680a30bad 0x20464ed862d0b1a 0xf4c268825b0da1)) (q (w 0x38c54286d7059a 0x27fc11489da859b 0x1bb418487fb02ea 0x2a5406e85bb0b86) (w 0x8a626c83150ee6 0x37455a88ef13fd 0x374376881081bb 0x182c310861f0c86)))))) (q (q (q (q (q (w 0x37632484d90452 0x1f2454a830301fd 0x37426c84350c46 0x136418c817f13fe) (w 0x1d9a06ec649086a 0xc443b640ff94aa 0x13f424483c08453 0xffc1ac8a63097e)) (q (w 0xc24188875e8613 0x3fc18c817f0452 0x8a620b810308d2 0x374184ca550e4d) (w 0x190e0678ab081bb 0x63c166875f0ed6 0xc6418b8a250306 0xd8c07f82291316))) (q (q (w 0x1394335864901ba 0x271c26a89da81bb 0xcac3a089fd1402 0x250c46b8bdd0912) (w 0x9dc52a8761019e 0xc6418b817f0306 0x37418483f30c92 0x16ec5f640dd97d2)) (q (w 0x17ec2f98411152a 0x1a7412b880108a2 0x209c27f89f707da 0x250c244848f0942) (w 0x136432482df0c06 0xc640c7817f062e 0x3fc37b89aa81ff 0x250c0bf8489104e)))) (q (q (q (w 0x60c26c86490632 0xcc453940ff8632 0x23640c1818f1566 0x15742f282a10632) (w 0x1f043d98683062e 0x232a07fc0ff0fc2 0x1dd2114c7830e06 0xa7c114835905fe)) (q (w 0x250425f868314c6 0xc64244817f09fa 0x10d423486491286 0x3fe20b810301fe) (w 0x19241f984d916a9 0xb361c185da8453 0x18b401285250671 0xa84151890711ae))) (q (q (w 0x250c25086830bc2 0x722198c0cf06d2 0xcc407f41c98c92 0x1d4c412878081ff) (w 0x914492873b0e02 0x18b40e985250b1a 0x178414f890711ae 0x3fc0678683062e)) (q (w 0x37606e868b01ba 0x170c2e587fb09fd 0xa7414f875881ff 0x37649680dc8663) (w 0x15a4476889d0bb1 0x96c18b43398b7e 0x172e4a089aa8707 0x138a345c47d09c5))))) (q (q (q (q (w 0x60c5f7447f88fe 0x19ac06e87cf0632 0x163441180868da3 0x18b412b82fd03a6) (w 0x1dbc3c2869d120e 0x9dc0c1818f0eae 0x1b442f0829d053e 0x1f3c34183170632)) (q (w 0x19ac496873f0e0a 0x7ac01840dd81ba 0x2640ab4047808e 0xa245a2466b82b6) (w 0xeba368c0870ff6 0x160a36bc4b5095a 0x1074295458389aa 0x2a8a20ec4950916))) (q (q (w 0x2344227448b83c2 0x252c0ed8a72889f 0x14ae2298a2e892b 0x12564a581d50929) (w 0x1dce2cb81dd1625 0x203a3e4c1bf0ca5 0x97a3fdc6110936 0x1ad4400c2bd017e)) (q (w 0x18b431985e10936 0x18b430888119516 0x208e55c82bd019a 0x178435a848d0c5d) (w 0x164c12282bb14ee 0x202c40048278b36 0x1ad43088a7c9003 0x12dc2578b50920f)))) (q (q (q (w 0x27de06d85529287 0x208e411882713f5 0x1102413c1e70435 0x8245b549fb974a) (w 0x27fe5a78bca93fb 0x15a500c0c9102d 0x2104410853b069a 0x28be0f685a70ade)) (q (w 0x15cc0f683430321 0x117c259844e952b 0x24a2227c57307e6 0x114c21c404d809a) (w 0x70423a82988873 0x24a645985348533 0x6ec03d8289116d 0x1b460f586d08377))) (q (q (w 0x10b22d1c5a3131d 0x13245bc42f16ea 0x2c92026c1eb00c6 0xad420a498f895e) (w 0x2a8e09b8156882b 0xea24fdc9fb0e6d 0x2ad62fc82b111f2 0xb2418c81050579)) (q (w 0x3743b28ab9853a 0x2c962d285da95e7 0x18b423a859b0d6d 0x184c4da889712b2) (w 0xbfc3bd4b459516 0x1d343de84e5168a 0x208c3ea4b4581ba 0x1d343de8af3168a)))))))))) (q (q (q (q (w 0x2dfc171482381ba 0x13e40b682df07f2 0x285457584390392 0x21cc3008b1b0a56) (w 0x72622984d90816 0x10f2171c279062d 0x10e62ef861109a2 0x2f3c20284710879)) (q (w 0x1b3421c862f0c5a 0x110221cc6730cee 0x10e621c83d307aa 0x12563e082e30929) (w 0x125407182e30871 0x18d418c8183031e 0x76c53b443989ca 0xb8c50144959002))) (q (q (w 0x10e43b08319092a 0x1d04188874e8873 0x10e641181c90872 0x17a2366c66b1149) (w 0x20a43a848738166 0x1f0c24a8a0295d7 0x2bce17188290632 0x2e6221cc43915d6)) (q (w 0x2cb42db4b1b831e 0x19245794b2d87ae 0xedc2934af38872 0x2bcc3248aea968b) (w 0x114c42b44398872 0x15742a348578816 0x67c0254aeb86b2 0x5a42a94af38366)))) (q (q (q (w 0x2d5e2b7822296ab 0xc5c12c82410d39 0x184c31682d902be 0x103c20681408483) (w 0x1fc07b83228283 0x1d0c4cd878096d7 0x1d4a4cdc62f0c26 0x2e9a5bacac71516)) (q (w 0x1efc2804b7f806a 0x15a447347bf87f2 0x15bc1f448e78c06 0x21e6100887887d3) (w 0x27125ccca8b14f9 0x271621e843b01ce 0x15a43e6c5ff0f99 0xb641308638974b))) (q (w 0x2e9e45689aa84c3 0x76433c852110e5 0x20ac4b1862d03c2 0xa7c30982471032) (w 0x10e7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,32038231518424479794610180),(5,102815948365981),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(15,11953940565911115702281),(20,574470677118448055489593131141),(23,887299847174111366),(30,40134322102277),(33,29319845709387882234544132),(34,972865490711093381),(35,882800644452352133),(37,139653010686105),(38,959377233159626885),(43,900803498022609028),(47,106115086336028),(58,1824000733125787664),(62,1153027620029571206),(66,262473817026211143487854886916),(67,95668115996806),(69,70126220825193096992448537),(70,53332622319625),(71,1144045712696983723),(74,125357748953229),(78,972895729294393497),(79,127554490237073),(81,11879587974),(90,6494033124651220770880),(91,1130529415317070011),(110,5704785945),(111,32439284260889),(117,7859155249146639884435),(121,7969961809430661243014),(123,945856537733341331),(124,14831755328),(127,5192928280196925664567703113015430),(128,963870386419859607),(149,824255500577439880),(151,842260552030036108),(158,75565907348601459046580370),(160,959382731590189211),(164,1026937271796375576),(165,7969961814379738636420),(166,100065961246871),(167,9408902454662783312048),(168,125905893900452),(172,1026937273474383893),(175,549474892626935839),(178,696349),(183,8523710556),(187,139653010940059),(188,1107986125593821343),(197,1044935730676293768),(200,1044961020786090148),(202,32946327961800136819097604),(203,954832945695694872),(207,869290396399902854),(221,4543735176414493671685917643047045),(228,1153061707440644309),(230,128655344099495),(231,9224480046622017118371),(232,15089873544343584096289),(244,1058471818326024355),(248,8707894651364685750405),(249,8560316167684839506052),(252,31132717794877668912660484),(255,8560081979953923776648),(262,1035927981531652258),(275,71335072974976157388144792),(276,1148541614467653792),(284,120409074008211),(288,351316509022634000),(291,6510256187),(292,1107988324952621200),(297,1031445275377049801),(303,218256078159876),(304,572024226845179951),(318,6107603012),(320,869292046472691846),(321,8560190076241860485272),(326,8707732492637753811089),(328,905318643394617489),(332,230269844624835773233168007172),(340,1044961022799298693),(341,6778363924),(358,77379960295934539928740016),(367,15436677319),(369,4362461229),(370,1153052362061488304),(388,819740899792879641),(389,1040432129840840838),(390,97318390186118),(392,5838921753),(393,131403183644834),(401,887298196832829572),(402,109412279795844),(403,950348591616016516),(404,1022406185653944452),(408,12483739699),(409,468429893161000965),(412,77380661335236643044597894),(416,8523368657784583823493),(423,954875284611965060),(424,1026932878649892996),(425,1026937276696404100),(426,1026937276964839556),(429,179226167279687),(430,179227241021511),(431,12027664489611946131464),(433,14362935495),(434,15436792007),(435,1130534363857346713),(437,1351739),(438,9076622340864584482952),(440,67077390770268),(449,4362461223),(451,3099282703358974140420),(452,8560226109437932511365),(461,1824016129241759820),(462,8523587675),(463,923326993851793540),(466,2147688453),(467,572010484225024059),(468,986377388634980484),(469,1058434982672908420),(471,128657491853447),(472,8523620443),(480,50583239802905),(481,1144045712696983726),(483,116561655931021),(487,9076622340864584392851),(492,83019436843078),(493,990887036516016261),(494,486444290798067748),(495,26642513949),(498,274854729019146898384798203934),(499,57181383196717),(500,1153047412648313005),(504,1153052360249286801),(509,1008921229187940496),(516,14647120165776485146642),(522,554661519984136834711439999123),(525,3837377677628765667349),(526,17282012708762353449429917008943792132),(528,8043699253277296402579),(529,3984965149813551734804),(540,1148517972080861209),(548,999917878962077846),(551,77380661308240886689407110),(572,9076793500193768792262),(575,1144052309028421790),(581,218259836411922),(586,26642587673),(588,8744738593318530015318),(590,17614238568165740543873841100264456196),(605,1810491),(606,125909249663177),(608,8707908163812029923461),(609,1040463),(611,69827176439873),(612,7248388125),(615,684616968053465112),(616,12913288357932669026334),(624,1144037465621479582),(625,1144036915530088606),(627,2877984839713522171925),(631,32946327961800137959948292),(644,30529029805962833669799940),(646,490951190235635782),(654,1067479570826682530),(661,9408947486809692741830),(671,351316508754034709),(679,1071984270166769830),(681,450582),(682,572018182417276977),(685,463926292661215268),(690,8523427186984063516806),(702,499958389490360388),(705,9408852907918647320733),(708,126456052408487),(721,1058473471150235812),(725,8560320691627646886052),(730,1648378493627318318),(731,1648386740300103726),(738,1148547113099509926),(740,1004400035360940166),(741,77077323026176456745287814),(742,3837377677628564643910),(743,4095654622005155168302),(759,1044962119425351856),(762,572024229730934839),(792,50583239426073),(800,9408852908468805959840),(801,55531042054169),(809,3689546993468761587716),(810,216056316706820),(811,32947139744651717431099436),(812,218255339962372),(813,220454363217924),(814,1806001730732277836),(815,1783468336479453200),(816,224852409729028),(817,5704736793),(820,3252489),(821,120956816408721),(822,1751943139087859728),(823,1765453937969971216),(824,14757800630218742456338),(825,1805986334616305680),(826,1769972933713313868),(827,1842015131635269648),(828,25388696716618210033680388),(829,3252501),(830,534855084482621869633850269751),(831,3350807),(833,5704663065),(834,3350811),(835,237708063293524588113074257936),(836,38387305910397901178519568),(837,1144036915261628574),(838,3252517),(840,1328604774115033104),(842,3350823),(843,837758600931737658),(844,33549388792942766262992900),(845,8449410519962276364451),(846,2877912777172151681040),(848,53332018495508),(849,3350833),(850,89070240825423),(851,25390246441303525124358148),(852,3252549),(853,4058752127208774099017),(855,3252551),(856,67077457846357),(857,1076417492459208742),(858,1783483732595425356),(859,262472305979671137239970709532),(860,53331548971063),(861,1837526928123871308),(862,166075907614470545595441516480157307838482),(863,900808995714924616),(864,774708206148550700),(868,14462814860124271362078),(870,619036517462652954876438593670),(871,1144003375592931454),(872,557129541380734254876938256517),(873,108312365498509),(875,1053966022695166087),(877,1026909785281298532),(879,125357748199527),(880,729668911339962396),(881,1035916984536039526),(882,963859390498111574),(884,954852191243370580),(887,1071986469458567338),(889,1053962173263855674),(892,463922444504809545),(893,864780198695960640),(904,729666712316706840),(907,8781695141208057897161),(918,819744202422255670),(921,1053962173263609884),(931,9408884439162211737734),(933,60452784982333112796184708),(942,65893984305373307922112576),(945,224852409786389),(953,56631627423789),(956,1053962173263740972),(963,2211045117290069408411910976716804),(966,3020062725),(973,1148547113166889158),(974,8117526748223073468548),(975,1053962173800874068),(976,8080516166485946712196),(977,1107988324952621206),(978,217710550695965),(979,959369535303106707),(980,172883715272957970601425180759861584084996),(981,990909030104408205),(983,842269349196890252),(991,77379554463034926653497466),(994,1031445275444158665),(996,3689546994568474542084),(998,1148545463832297638),(1000,1841990940970098692),(1016,8449599696438547857609),(1017,51682885427222),(1018,53332152868895),(1019,106113140965521),(1020,127005875372168),(1021,304565289777510563246548074500),(1022,1941563),(1023,117112082825309),(1024,218256078217220),(1025,1153052362330136749),(1026,884795),(1027,1153052362061652113),(1028,1450049),(1029,26642636804),(1030,1941626),(1031,32039854985043495507607556),(1032,32644576203312137807011844),(1033,3691282452),(1034,10133889074),(1035,450580),(1036,483364),(1037,140201154904115),(1038,129208119943341),(1039,6510092317),(1040,1153051262348198033),(1041,1148534464755277849),(1042,71333523263800539251712134),(1043,1044961019443855523),(1044,6510092313),(1045,483348),(1046,127554490146961),(1047,1153051262348558512),(1048,127554960015524),(1049,1144045712361414830),(1050,6778404909),(1051,3959873574),(1052,1351730),(1053,128106527227976),(1054,1941725),(1055,1013405584475758726),(1056,15369347208),(1057,120960776315027),(1058,9076798002144061595846),(1059,118760745992345),(1060,9445777926758532939921),(1061,9076798002144061595798),(1062,3959873558),(1063,1108016365720871078),(1064,129757741858980),(1065,85220338917426),(1066,9076770979996407218326),(1067,123709488275613),(1068,8560320693827207323812),(1069,118761551708229),(1070,32039854985043496313012240),(1071,1153052362061512897),(1072,1153052362330144961),(1073,8302007716801951219848),(1074,959364587500781715),(1075,954858789118541908),(1076,1022438076189417668),(1077,56631627382820),(1078,8486515702584170848392),(1079,7859218299540953260168),(1080,11878793260),(1081,55531847245848),(1082,8707908161613006905520),(1083,7969745628951495499826),(1084,824253850504642696),(1085,124809067012292),(1086,120960977666261),(1087,106114751643782),(1088,1112518865903722669),(1089,9076622340864248823952),(1090,95118897062021),(1091,106115422617734),(1092,986391134744920196),(1093,450598),(1094,574469467638996418572978274436),(1095,1044925282630762540),(1096,135252212474006),(1097,8560320698775009566884),(1098,6510256148),(1099,753723),(1100,8523653165),(1101,8523368657784919367830),(1102,127557375934609),(1103,59380540940324),(1104,1040457420286083208),(1105,1044961019913592968),(1106,75564763609927145485369478),(1107,8560248627436069265541),(1108,8302007697010741919880),(1109,1013420426136879128),(1110,13490241681),(1111,127555161317512),(1112,140200685731974),(1113,124809335472341),(1114,140200283078790),(1115,8634107669572289708189),(1116,69827176439895),(1117,120960776331477),(1118,74357461333496025029214354),(1119,9076856556085707235506),(1120,7859155249146438557843),(1121,127558718357677),(1122,8707908163813708046537),(1123,127555161415816),(1124,25389102585522427514757138),(1125,102816619298950),(1126,753715),(1127,725165861937872960),(1128,1153061707910348975),(1129,8523595827),(1130,69822948196394),(1131,5704810516),(1132,5704810521),(1133,468414498119122961),(1134,5704810515),(1135,1040492),(1136,633895425966095133300089233584),(1137,67103352950441143751065734),(1138,9445746397715736297617),(1139,140203236540599),(1140,8191345281055680061594),(1141,129208187396292),(1142,11879563398),(1143,1318977),(1144,8302025743848535761049),(1145,9076811514592278274246),(1146,1108014716520554694),(1147,9408879932815281692806),(1148,1044961022799683717),(1149,1040457422299799716),(1150,120960977641668),(1151,8449599696438547857613),(1152,123708011577501),(1153,842273747243393177),(1154,15504023725),(1155,1783483733065187404),(1156,884835),(1157,59380608049188),(1158,9076838541684915880082),(1159,1040457422434017446),(1160,619044377214654560520776073350),(1161,9408902454662380519569),(1162,486445941139406884),(1163,8560320698774203957381),(1164,65894427000194634572046472),(1165,112711553024157),(1166,752158319288533062),(1167,10805059632),(1168,5704736797),(1169,1044931881579372553),(1170,129757876101284),(1171,454914145604149284),(1172,71335183677958597983772836),(1173,8707642411847032242220),(1174,4362313753),(1175,118209782268051),(1176,53330676416541),(1177,968371786755547283),(1178,972895729294188680),(1179,6778478637),(1180,60480052568134),(1181,837765198806908986),(1182,463926292795432998),(1183,47832447205401),(1184,9408852908468805566609),(1185,8634085154322931490912),(1186,8449581680390435315910),(1187,8191327264457341984921),(1188,89070643503128),(1189,450596),(1190,59379802611732),(1191,55531041865733),(1192,31133492715770148257153028),(1193,7248511027),(1194,138003475005653),(1195,46731391868936),(1196,3959660569),(1197,1112510068736827588),(1198,3691298838),(1199,9076798002144061104275),(1200,8188076061),(1201,6510043165),(1202,8117486221324723634308),(1203,6510256157),(1204,29319771890910581945122861),(1205,1148545463832297670),(1206,83018967040070),(1207,1044945626281066649),(1208,982961267046057394157905920004),(1209,990887036314656913),(1210,1040478),(1211,6494033130150792765585),(1212,129208120172745),(1213,14610226646838981910546),(1214,127006143783075),(1215,2211045120615058287336146059018244),(1216,9076838541684244783250),(1217,864760401983127606),(1218,753684),(1219,999917328065290387),(1220,995408229403304106),(1221,140203236565190),(1222,1040476),(1223,986405428933140620),(1224,3726593608951045267472),(1225,47834460635158),(1226,1810468),(1227,67626139820100),(1228,6174711876),(1229,125356809224284),(1230,129208187396260),(1231,1941631),(1232,8117288054692432535602),(1233,15772459172),(1234,5704663069),(1235,7674638256168789745804),(1236,140750441676945),(1237,140200014643334),(1238,6752301054682805248136),(1239,1112512817314111641),(1240,106115154182278),(1241,122605680648274),(1242,3959791642),(1243,2416156697),(1244,33551454981403058934890512),(1245,1053962173263904832),(1246,1810559),(1247,1148541612990931078),(1248,59379802611780),(1249,5704704029),(1250,252568180981081323446043262992),(1251,9445881512850846253229),(1252,56523702313132271911280787),(1253,62871558931741159854276742),(1254,887309743919513732),(1255,140200685863046),(1256,69825498636347),(1257,9445881510651823202480),(1258,8523620439),(1259,1044931882184147077),(1260,869297544299389062),(1261,1053962173263822902),(1262,1008892082800304153),(1263,792728653180010605),(1264,9445795942806510887034),(1265,9445602261084298018950),(1266,1062976521022054601),(1267,972894631258988677),(1268,106115154452614),(1269,8523825231),(1270,8523368640188907585670),(1271,69827175915551),(1272,4362330137),(1273,6510207008),(1274,75566940325728392431321220),(1275,1237047),(1276,27203708975713964217704478),(1277,69521130735110418923225110),(1278,140203236311223),(1279,70730720768154582065520845),(1280,3691225113),(1281,14610172622886114959385),(1282,1153027619761160326),(1283,6510313551),(1284,1157550457016320096),(1285,31435797993682746101833796),(1286,1071984270166646947),(1287,1071983718397567139),(1288,7121222423157345525824),(1289,6778445869),(1290,1153061708850094302),(1291,3837386685926659637270),(1292,486447590608248900),(1293,118757524684933),(1294,1826943),(1295,463922444504834121),(1296,8188076117),(1297,8523522077),(1298,745557),(1299,20272937941219549022881041742085455890),(1300,3984965149814021595204),(1301,140750441783456),(1302,572024230268117079),(1303,9445764407165369819288),(1304,8560320693277451428004),(1305,1058448727910678691),(1306,1071986469256953937),(1307,32039744327098153717481476),(1308,51133398310982),(1309,77380661308244186231382176),(1310,9445746394417000456352),(1311,1013427026160492697),(1312,8560302678878136598664),(1313,38387305919409498479984711),(1314,55528692809733),(1315,6510092319),(1316,53199119402182096639008866),(1317,959382182841319577),(1318,120960776315059),(1319,1351735),(1320,1153027619761135750),(1321,59380540940333),(1322,5704704025),(1323,572010484828921881),(1324,959382182840967301),(1325,4058752127208035762198),(1326,91270472073265),(1327,38387933023129164310626320),(1328,1787984582302801971),(1329,51682885673030),(1330,486445941139406916),(1331,9076770979996407218271),(1332,6778749005),(1333,106115154206864),(1334,53332153114644),(1335,8707908163812835532964),(1336,125356808290333),(1337,23575750736078931868385284),(1338,4501460470879043747865),(1339,26642513945),(1340,8302034750497363517593),(1341,47833453600787),(1342,1783492529762345038),(1343,745501),(1344,794715),(1345,1368119),(1346,47833453879321),(1347,463922444504735766),(1348,118757994471569),(1349,876589),(1350,3355762723),(1351,8560226109437932765329),(1352,1153052360450842800),(1353,1153061709118496927),(1354,125908377215149),(1355,1153027619291373721),(1356,8523620437),(1357,869290396399935622),(1358,1108014716520554662),(1359,125907571703941),(1360,11216075287318893994000),(1361,990912327095419037),(1362,108308875485220),(1363,57181383196708),(1364,237587),(1365,905319193620234374),(1366,1044945626281050265),(1367,140203236540614),(1368,55531042054164),(1369,468430992672432175),(1370,574473397312222656696186847366),(1371,118757927362696),(1372,4362526745),(1373,827437),(1374,55530571989021),(1375,6509797401),(1376,2211045120615132128374328593260573),(1377,968391031162069145),(1378,6980149293),(1379,876645),(1380,75566940577960761782386870),(1381,8338730058269066559651),(1382,247725469846380563),(1383,8523620381),(1384,116558433329173),(1385,905324141422559366),(1386,118760746303633),(1387,990909029500354713),(1388,7563957798874498990237),(1389,8301877101418111017107),(1390,1044961021926809733),(1391,9445777915215808602288),(1392,1044961019443609733),(1393,1031438677367636101),(1394,69827176489007),(1395,1031449123533430937),(1396,124809335447748),(1397,463924643527991334),(1398,127554959843461),(1399,127555161342085),(1400,140200014921872),(1401,9371729704300569567366),(1402,8191327264458348740791),(1403,8523726942),(1404,572013784035156041),(1405,262473817026211141840735059986),(1406,1783492529426800718),(1407,990894732896002188),(1408,436899746289295377),(1409,8707908163813036957892),(1410,68916889244808478203641988),(1411,1108016365787996323),(1412,486444290798067732),(1413,1148549307223376006),(1414,1044945627421900945),(1415,127008962560183),(1416,1112518865903722660),(1417,486445391383437348),(1418,6510256153),(1419,1062977070777917636),(1420,1144042962843959422),(1421,35737148006417),(1422,1324114368627302439),(1423,76774906955189633609343102),(1424,8191345281055680061597),(1425,1148542163887808695),(1426,9445777926760882086064),(1427,38387121451959413522022416),(1428,6778789965),(1429,69520134439794206617665638),(1430,4649079464410648657936),(1431,1062946280693801093),(1432,1031421082832502920),(1433,269902968419197926381086457860),(1434,145687572529156),(1435,121510263521344),(1436,1053962173263970376),(1437,120960574849107),(1438,3691159571),(1439,9445881513402145833161),(1440,55531511914569),(1441,29017724903441613157793816),(1442,3984965149814424313933),(1443,8523464769),(1444,774704900767686677),(1445,1053968771273293926),(1446,8634058123378244501636),(1447,1053968221517553861),(1448,1053965472738410592),(1449,972878135094829192),(1450,6375792671),(1451,125905893884040),(1452,8117549279966917795987),(1453,9408825884121054503059),(1454,70730720768154582065520804),(1455,127008962437299),(1456,3837341646082565283910),(1457,9224412494277075681463),(1458,990909030104375495),(1459,968374537145335961),(1460,1148544910854865040),(1461,63475874371180876157657220),(1462,557129541343800235982140309638),(1463,8560329682330737361029),(1464,468429893161033796),(1465,619044377030187124733630783666),(1466,15302230123),(1467,1053967671761666148),(1468,25388696716619859502473220),(1469,783714856385847430),(1470,1053962173263577112),(1471,14496768135),(1472,8560329687830308651142),(1473,1031443076219551877),(1474,8154420250116200046739),(1475,941309501624598596),(1476,8781713156152967176329),(1477,968391030155247769),(1478,79792941346134117385961476),(1479,87971199107081),(1480,1035946126090887321),(1481,609135718301478805002182140038),(1482,8523595835),(1483,163859),(1484,1783492529158209581),(1485,696339),(1486,7379400247656378327068),(1487,792724804889419921),(1488,783712657094131845),(1489,1992455546986249207812),(1490,140203236540582),(1491,1148528418180350086),(1492,53332690051137),(1493,84122706968641),(1494,1035953265466294317),(1495,1053968221651796181),(1496,86321931665553),(1497,3837386685926861209608),(1498,8449581680389965529241),(1499,1035913683048079425),(1500,9261296970277639069883),(1501,1031445275444158597),(1502,572013783833829449),(1503,1031443076219478180),(1504,8412706208291128672397),(1505,972861642218995777),(1506,29017097655585315687202840),(1507,218258762735634),(1508,9261319493223376789691),(1510,11207630870),(1511,1837528577391312941),(1512,269902968640626434002379194396),(1513,38386936952996779717402652),(1514,15053034109838933213229),(1515,896319142197739652),(1516,47832715681817),(1517,1026937271796531245),(1519,6174646317),(1520,5704884269),(1521,53331616079897),(1522,14361993295),(1523,529870376669163829950157144080),(1525,32039670517602758412091396),(1526,9224480051020600803506)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475552,get4 s2475552 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475552 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a6a5e5cae90a71 0x126c35a4bdd85d6 0x18ea5f4ca8b0c66 0x195a0b3c2db02ce) (w 0x18b431783bb0a1a 0x133e26787188a1b 0xc5a5f7c55f1215 0x18344ba86390aaa)) (q (w 0x2fc61fb85d88aab 0x2f221b8c60f06e1 0x8fc4954bc98c4a 0x23f619588fc9257) (w 0x223a537c56d14dd 0xd8a447c1d303ba 0x184c2f444438886 0xff44b682d297e7))) (q (q (w 0x84539496d8bf6 0x23e40f3832494e7 0x2fd65df8571176a 0x2d361a2833d1699) (w 0x1a625fbc3310575 0x235431c80ad037e 0x984010884d106e 0x70405780048d33)) (q (w 0x235416d86390afe 0x2dc22bfc2610042 0x101c2028a3715f6 0x221a41bc5e90666) (w 0x1132426c3210362 0x1302077c41301de 0x137c02544c18ae2 0x23ce208844711e6)))) (q (q (q (w 0x2a2c5f08a250d69 0x15422b8934946f 0x183c53f8ac0926b 0x2b0631985970c5e) (w 0x14845b8c4730bd1 0x2b1c31683bb0d6e 0x2f86309829f112e 0x87a5fcc29f0d06)) (q (w 0x2faa2b5c0550ad6 0x2fc5cb4beb9736 0x2ff62bc85e897f7 0x1b3615a81330d99) (w 0x10b421883810599 0x2ffe1ac8a84859b 0x29d657e848b14e9 0x122c53b4c018c1a))) (q (q (w 0x18bc5ea862c9807 0x301630687ee97ab 0xeec5f5841917f9 0x301e415829f0c5e) (w 0x2d2a604c6d50b39 0x65a605c6270c4a 0x303e20b8c0d81ba 0x2c72608c4e70579)) (q (w 0x57c12d80910d22 0xc5c18c82c705b2 0x1f2c348c613054a 0xac45d88af0963b) (w 0x2e7c5784c1381da 0x1f625cfc2af0402 0x193c3f34c15832e 0x1e0c17787ee982f))))) (q (q (q (q (w 0x8a260cc6130c1a 0x117c4a249bf937e 0x9c0544c1b87e6 0x1844246862a8153) (w 0x307e2b688c4983b 0xaf2610c4970c65 0xa743e5853f8a7e 0x17445a4c23948e)) (q (w 0x1c82612c7550e06 0x19ec3404c279052 0xb74059812901b2 0x195c2bc857b0bd2) (w 0x21cc24d848d048a 0x105c309862f0c5a 0x2edc0a181030f96 0x20ac40c8021053e))) (q (q (w 0x1a0412387d88d03 0xc5c3c18319030a 0x309c611876d05fe 0x12c61341858fde) (w 0x61427283150c6a 0x192c56787ee830b 0x1c82340c1850f2e 0x2b3c55f87ef0e8e)) (q (w 0x15bc0c287970e06 0x308e2318a30976f 0x18ba5dbcbb70fd5 0x614613c7971832) (w 0x1e0c35e862c9853 0xbbc60c876d0662 0x6143cb87cb05ea 0xf440046bd97f6)))) (q (q (q (w 0x94c32b86b50f72 0x18e43f084e90aee 0x1fac3e589d512ea 0x1834246849b0912) (w 0x1e36066878c89d3 0x237a400c4951731 0x126c35e87ef09d2 0x2edc3908c29091a)) (q (w 0x1af614f82dc89d3 0x17d43f08b910ed9 0x1d1c60c87ef13aa 0x1e5c381807d0f06) (w 0x293c4ce4747830a 0x115c5c888b70eda 0x1fbc4ea87e10816 0x1e5c2b787470c96))) (q (q (w 0x115c2164747830a 0x13a25ccc40b116f 0x2edc39e87eb0e8e 0xbbc123878289d3) (w 0x6143cb8a990fde 0x209a274c4e90fb2 0x12457047478402 0x59c4dc8638904f)) (q (w 0x2243e582d904c2 0x186414f87031362 0xbd43f782e90f06 0x1e0a4dcc1850f2e) (w 0x2fec53a4ae185d2 0x16842578b4a94eb 0x24ae49583db0b52 0x2ede0998b8502ad)))))) (q (q (q (q (q (w 0x2f74005892b0dc6 0x1a0439e87970e06 0x1f643aa85f50f06 0x1fbc3068a99106a) (w 0x13a40c287970c96 0x1a064dc876d053a 0x1c844b1884d0f05 0x1e5c14a8703157e)) (q (w 0x2a5a495c681030a 0x1a040c28797052a 0x30a20c2c92b0e7a 0x196457e8ac70ff6) (w 0xaf40f081d9017e 0x1f2c0c287210576 0x26e43b6829d09d2 0x55c1ed8b2a830b))) (q (q (w 0x118c5df44e98016 0x1fee4ec83208d03 0x28da495c48b0d69 0x9416149b984be) (w 0x26aa46bc0d711ae 0x2ed2595c703009e 0xbc40cf4bb588c6 0x8c01282c0977f)) (q (w 0x10a408f433b8676 0x15fe30c857e9853 0x1e0a34cc6190d31 0x305a615c73d00fa) (w 0x29543b64c17830a 0x1c8406e879705ea 0x288c14f8c2a985b 0x1c0c61687ef057a)))) (q (q (q (w 0x1c8406e8797019e 0x3743cb864f0fb2 0x1c840c287e70fb2 0xa7c570876c9857) (w 0x1db2570c2bd053a 0x215c3f0893f14a2 0x1cf403e8783053e 0x1f9c3818ae10192)) (q (w 0x305c6158721030a 0x2f8451787ea80fb 0x32439e8819089e 0x1f2c3818649057a) (w 0x1d5414f84170e42 0x6143f385550fde 0x113e03e87971856 0x26ac14b880d1225))) (q (q (w 0x1c0c2b785550fde 0x113c5d681850fce 0xa7c58e86130eda 0x302a227c07d0f2e) (w 0x1b8c57f86cd00ce 0x12cc00584e9165e 0x1b360c287e70e06 0x78440784931309)) (q (w 0x2fec15e82c30542 0x24fe064858f0b2a 0x1d5414586cd0e7a 0x1f2c316858d0b2e) (w 0x113c3c18c2b0e42 0x74c5b684e88d9b 0xaec2598c250eaa 0xaf4064873d106a))))) (q (q (q (q (w 0x1b342f0860d0fde 0x6143f387210e06 0x1b3622787831856 0x306c51782ff0871) (w 0x1fbc32481c906ca 0x1c8436687eb0aaa 0x6143f3807d0f2e 0x1f622787831856)) (q (w 0xaea227c2750785 0x1f62366c29f17c2 0x6cc472472182ca 0x28be2aa87ee91cb) (w 0x2bfe3818ae1916a 0x1f9c03e846111ca 0x239639e8721030a 0x1f9c38183f915c1))) (q (q (w 0x30143df4ae1830a 0x12ac5a589c70fde 0xc3457f81b30a06 0x1f9c230870302fa) (w 0x2394570807d030a 0x28ba3dfc73d0e42 0x1efc0c287e70c92 0x2eec42186e28f7f)) (q (w 0x1f40c287e708c2 0x271e027811691cb 0x22d40d983ef0c81 0x1c8423084b1145e) (w 0x6143f387030f7e 0x25021f7c73d00fa 0x1f9c03e81b308c2 0x167c2e94641830a)))) (q (q (q (w 0x192414b85bb0ade 0x6143f388350fd6 0x12c425587bf9696 0x22d43b6829d0c82) (w 0x1c0c2aa87ef05fe 0xfbc3aa81850fce 0x203a1f7c73d0e42 0x30c56081d9094e)) (q (w 0x29fc40b894b01a2 0xc043684641958e 0x65c3f7812f0e06 0x57425987d90206) (w 0x2c56d86e300c6 0x6143f3807d0352 0x4be55d875507de 0x23b44898b0b0ba5))) (q (q (w 0x3fc32346d18c92 0x160c25684d50bda 0x1c0c2cf85a51696 0x6143f386490c46) (w 0x3fc18186d081ff 0x1c0c09787eb0ade 0x3fe0c287e707de 0x16bc31b84cb17a5)) (q (w 0x24442cf82350dde 0x10b442187e1081a 0x1c0c472834910ae 0x105c30681430f96) (w 0x25542198a3f135e 0x12cc274875508c2 0x40c07f87ef182a 0x6143f3807d0352))))))) (q (q (q (q (q (q (w 0x22643f5412f87de 0x12cc2748755025e 0x6a407f87ef182a 0x40c0c287e707de) (w 0x12cc2e540ff80fa 0x1f40d4870308c2 0x2c743b681850fce 0x26e2097c0ff0f06)) (q (w 0xfbe15e80d7018e 0xa7c3e5812f0fb2 0x15543f780ff0f06 0x28f451d87be825f) (w 0x118432489ab0366 0x1db439e89a50fb2 0x1f9c3818b1d025e 0x1e0c14f807d030a))) (q (q (w 0x4be2aa87ef01fe 0x35c15d81d9180d 0x184c14f8ab10c5a 0x6a4595811e89d3) (w 0x11940c287e700fa 0x2c743b684e90f72 0x65c4d287ef0e7a 0x6143f387cb0fb2)) (q (w 0x1e0c14f807d0206 0x24d4436458381fe 0x1e0c02a8b1d0eda 0x1f9c2c1846101fe) (w 0x20da2e5c07d030a 0x1f8440c81d90a42 0x1db43168b910b1e 0x1f43e58b1d0abe)))) (q (q (q (w 0x3fc3c18613053e 0x160e2e587b90b06 0x1fac09788410ea9 0x2cac517412f8b06) (w 0x1f458e876d025e 0x26e207fc0ff0f06 0x28443aa412f9736 0x6d43e58703025e)) (q (w 0x1f6446b80ff0f2e 0x1f40c287e708c2 0x1db42fa87ee8b07 0x1e5c38189b11162) (w 0x3fc61345cb81fe 0x172c3c145f58912 0xfe43818c19110e 0x1e5c2fa858311e2))) (q (q (w 0x1f40c287e701fe 0x3fe50e870480fb 0xd40c2c4611785 0x16c45e845838066) (w 0x18ec31c88df0996 0x1bf437b8c0f131a 0x172e0a184e50c1a 0x17d6008892d1291)) (q (w 0x40c2c181970dd1 0x3c2e586e10bea 0x160e03e8011000e 0x160c2e5c9d50031) (w 0x182437e82e90df6 0x44003800f0c0e 0x20449d82ff0e0a 0x160e376807f00ee))))) (q (q (q (q (w 0x160c01a80370f45 0x20403f80771276 0x8f412645838dda 0x1bc432b828f0aea) (w 0x16341dd848d1052 0x18b43178a750d82 0x6415d81d31002 0x215456184531292)) (q (w 0x440038035001e 0x1bb404080390dee 0x160c14f861305aa 0xbd407f8450847b) (w 0xdc01a82d30bf6 0x29e207fc6ed0072 0x1b3c51086ff09b2 0x1bec06e86e7032e))) (q (q (w 0x3c11e86e901fe 0x1bb401c8011000e 0x1f1207fc5830c26 0x202410c41978912) (w 0xcc40c81d3047b 0x20622fac0370b06 0xb6416d81670532 0x263406480cd017e)) (q (w 0x184c0088949057a 0x6d42e54299853e 0x4540088007001e 0x1bf401980350532) (w 0x3fc37682f50e0a 0x3fe2c185f50de2 0x203a14cc48b0e01 0x34419681c50af6)))) (q (q (q (w 0xb04435893d1626 0x15cc0e987010dea 0xa5411082190ade 0x182437e80330dee) (w 0x48c46a860700fa 0x186414f82db024a 0xdc07f86030e0a 0x4437085830dda)) (q (w 0x2402091c007001e 0x1bf445c86ff052a 0x1c1430c81230c12 0x1bb407f85830c06) (w 0x3fc301807f061e 0x1bb4040858305aa 0x18044ba870481ff 0xd422484bf10aa))) (q (q (w 0x125c37441238072 0x1c00780190246 0xc4407f41238022 0x252409186fd024b) (w 0x2912091c01116fe 0x4944a441c5819a 0xb560088b7f024b 0x5dc270847702ad)) (q (w 0x1ba41fe83c082ef 0xd40078855089a 0xf0601c8011000e 0x1b841e0860102ed) (w 0x12fc276817f0312 0xd416a86fd0892 0x3c00c807f0072 0x445bf8949000e)))))) (q (q (q (q (q (w 0x9429341238246 0xc444a44177913e 0x496008812485ab 0x205a1e0c2c901fd) (w 0x444a483c1020a 0xa5410e43c181fe 0x160e01b80330ae6 0xa622e5c2950431)) (q (w 0x126c36086b50b4e 0x18b431988110c1e 0x1c007858d183a 0xa665fd86f70022) (w 0x122c380828b1661 0x183c24d86c10d6a 0x307431686331022 0x1bdc0088007001e))) (q (q (w 0x17d65fd80370066 0x19c42a281f70cb5 0x15dc03e85e90aba 0x1c0432b89250af2) (w 0x126c246862914ea 0x3fc5fd84170dee 0x1b3c30084508cb7 0x3c276898d097e)) (q (w 0xe40088007006a 0x18a4400865a89db 0xaec14c85f509da 0x1c00780190dee) (w 0x115437a803d0816 0x252409286fd0246 0xf641c83c10022 0x37437881d30b05)))) (q (q (q (w 0x11b407f80cf1026 0x1c007803d0dd2 0xa7400889490246 0x1bdc29f403d81fe) (w 0x1bf437d87f5053a 0x3fc091803d08ae 0x44003800f0032 0x19c09b83ae8247)) (q (w 0x172a092c15d02ae 0x74c09180370066 0x48e07f829d0576 0x69c01980350229) (w 0x1bec37b86b88533 0x3fc008800f000e 0x44003800f0032 0x1c01e86e10532))) (q (q (w 0x3fa01ec011001e 0x48c374803d1386 0xf6008800f000e 0x5fc0da83190df5) (w 0x25643738461022e 0x440038035001e 0x22a208bc03d0066 0x2522091c033006a)) (q (w 0x22ec37e812317b2 0x45c37084b301fe 0x1c00780110d2e 0xc4437e4117807a) (w 0x118422989490533 0x45c00880ff007a 0x295408a86e6822f 0x3fc0198035075f))))) (q (q (q (q (w 0x3c00381170dd2 0xf0601e81af0022 0x154c236c1610631 0x1bdc40c882b09ce) (w 0x1c007869701fe 0x270c37044ed8022 0x1ba427686f10782 0x44003800f022e)) (q (w 0x1184431411781fe 0x35406488670dce 0x1fc03b8033006a 0x118409143c18102) (w 0x3fc45d82988247 0x1b8409189490966 0x44003800f0782 0x13b4229829889db))) (q (q (w 0xf0437081231292 0xf407f829d057a 0x1bc4003800f0022 0xa641d786e88533) (w 0xaf41e086e1035e 0x440038035001e 0x3fc14e803d0066 0x61437342998de2)) (q (w 0xaf44e180c910ce 0x1c01a800f0dc2 0x1fc03b80330022 0x3fc14e803d0102) (w 0xcc10c41858532 0xa6418d8277006e 0x3fc14e82bb03a6 0x287c0b184e6875f)))) (q (q (q (w 0x1bdc52a88ab0dea 0x6140a18299007a 0x3fc14e82bd0576 0x219c09182d48783) (w 0x1dc00883af0782 0x3fc01e808100fe 0x180437e82d5830a 0x171416a807c875f)) (q (w 0x1b9a16ac039006e 0x1ba42248a5508b6 0xb5437e852b09b2 0x3c2e2807d075e) (w 0xdc0088007006a 0xd607f803d0072 0x1bdc01a8b470e09 0x297418d40358532))) (q (q (w 0x74c01b803302fe 0x3fc14c829d0576 0x1b9c09188668067 0x1dc37b8439025e) (w 0x1bac162808100fe 0x1b3c019812501fe 0xaf415d8b470042 0xa640c280350dae)) (q (w 0x3c01e829d022e 0x3fc37b8011000e 0x3e14a882e800f 0x1f2008c56100f9) (w 0x14f416f40338ff2 0xde29e83c2806b 0x1f201cc53d06c9 0x145c03e403d8a22)))))))) (q (q (q (q (q (q (q (w 0x1fe2df807c80ef 0x1f2040c54b00f9 0x153403e40ff8aa2 0x48e2a7807c822f) (w 0x1622092c53d0419 0x159c03e412f8a7a 0x8362b1807c830b 0x1f214cc60700f9)) (q (w 0x181403e42d58ad2 0xd962ff807c85bf 0x1f2104c20900f9 0x16e403e43af8a32) (w 0xf0e2e3807c8783 0x1f2224c5c100f9 0x82c03e436186c2 0x80e101807c8417))) (q (q (w 0x1f2103c20700f9 0x243c03e44ed9136 0x145e47d807c8a23 0x1f228cc96b00f9) (w 0x1e6c03e453f93a6 0x1536506807c8a97 0x1f22a7ca0f00f9 0x279403e414f829e)) (q (w 0x15864c5807c8aa3 0x1f22b1ca9300f9 0x2a7403e4567924a 0x160e4bc807c8ad3) (w 0x1f22c4c9ed00f9 0x241403e45b98e2e 0x17064c0807c8b7f 0x1f22e2c97d00f9)))) (q (q (q (w 0x22f403e45c7903a 0x17d6486807c8b97 0x1f21a0c34100f9 0x2e0403e45658aca) (w 0x18165b7807c8bff 0x1f2303c8f700f9 0x2cfc03e465b96c6 0xc2e185807c8d73)) (q (w 0x1f2368c80300f9 0x2d7c03e45ef8bde 0x1b8e427807c8daf 0x1f2373cb6900f9) (w 0x2c3c03e46eb9142 0x147629e851c8ddb 0x1f21b3c36700f9 0x22c03e46ef960e))) (q (q (w 0x1bc647a807c8117 0x1f237ac53d13f5 0xce403e46f793fa 0x1bf63e6807c8673) (w 0x1f237fcba500f9 0x15ac03e470191ce 0x1f6557807c8ad7 0x113a047c53d011d)) (q (w 0x254c160444f8a7a 0x200229ec4a501aa 0x82407f47038c1a 0x2a3a382c2d50532) (w 0x1e7238bc57307ee 0x374374898d0912 0x165c4bf4721800e 0x18442c685390db6))))) (q (q (q (q (w 0x18cc06681d30c1e 0x26144a58bfb0c5e 0x1e7459184890e5a 0xc9c19486a50646) (w 0x1bcc36780dd0dd2 0x1c1d5839f0752 0x3743ce86e88757 0xeaa39ec0070912)) (q (w 0xeae39e8721112e 0x1d6a390c455088d 0xb8c539473d80be 0xaec0ea82bd13e2) (w 0x11d45e74755853e 0x184c3168897136a 0x1d5658d87548edb 0x18ca3c1c2030245))) (q (q (w 0x12943194797893e 0x1e8e003887e8f37 0x221a043c007010d 0x1c46547b9800e) (w 0x1f2e00388a48f7f 0x17223e6c007107d 0x1c18645c9800e 0x1f6600388b0861b)) (q (w 0x26aa3f0c0071169 0x1c05147e7800e 0x1fae00389b08147 0x238a05ac0070169) (w 0x1c1cf47ef800e 0x1fd600389d8873f 0x2232193c007064d 0x1c1d447f9800e)))) (q (q (q (w 0xca600383288753 0xa02191c0070645 0x1c4444281800e 0x1e8600387a09003) (w 0x2812401c00713c5 0x1c4fa4811800e 0x20be00388ec903b 0x2a6a41fc0071399)) (q (w 0x1c2c4484f800e 0x215e0038a508b13 0x1592431c007139d 0x1c2ff4565800e) (w 0x181e00386068bff 0x3ca185c0070615 0x1c0cf40f3800e 0x219e00389e8833f))) (q (q (w 0x2e4a3cec0070f39 0x1c412486d800e 0x21fe0038ad2904b 0x272a443c0071555) (w 0x1c55a4889800e 0xce60038338911b 0x213244dc0071421 0x1c017484d800e)) (q (w 0x19f6003867c805f 0x2dea450c007174d 0x1c5a648a5800e 0x22ae0038bdc9153) (w 0x26fa458c00715e5 0x1c3fd48b5800e 0x1e0038bbe8ff7 0x22f620582df0bf9)))))) (q (q (q (q (q (w 0x232e0718b3b0879 0x4c116800b0279 0x238e14989a6827b 0x8ce15982331595) (w 0x239646e80d70a11 0x139a473c207010d 0x3c4043446d88da 0x15aa476cba109cf)) (q (w 0x13c3f5456b8412 0x23d6003881091e3 0xc6247bc2ff0efd 0xd456148fb8302) (w 0x118c5fa4901926a 0x16f62de8086920b 0x82432d840f0be9 0x115427645f58532))) (q (q (w 0x243616a812289db 0x272487c07f0c8d 0xd84077491188ae 0x640f589769227) (w 0x1740a989c905c2 0x6ac17682eb0016 0x10c2492c7390f72 0x21661a18a3110b2)) (q (w 0x24ee008803d0df9 0x542340c1d30d01 0x284c3f281f5052a 0x58460841519116) (w 0x74c0a887930632 0x1d443e182c91296 0x14541944151853a 0xe4205842e9283)))) (q (q (q (w 0x254e1a18bb51293 0x25ae0a882f50ed1 0x14cc20781e7005d 0x167c28988bf133a) (w 0x1d5447b48bf8ade 0x1d443e1896b0f26 0x23de38e81510ed2 0x2a2c2cd839d0d69)) (q (w 0x23dc3f4898d11be 0x1c743a887c3092a 0x82445687ea91ef 0x25ae2cb8a52915b) (w 0x11d40ed81d51665 0x20645458805015e 0x1dfc4da88971056 0xd8a4bbc7c305fe))) (q (q (w 0x25e637b830b00aa 0x5443b489770ea1 0x226437687e492ef 0x1542ff497d86c6) (w 0x17fe07a897d030a 0x1e8c3a38a9f0031 0xcec46d497d8ae2 0x1ad434486a90677)) (q (w 0x16cc46f85e70b36 0x296c21f89930b62 0x15741ac8bbd0996 0x22643f2897d0f6a) (w 0x3c407a87dd0bfe 0x17fe3e180db01da 0x16cc2f3833b0d11 0xcee1ac8a5b087e))))) (q (q (q (q (w 0x2f4c19d8aa901d1 0x1aa45e7867f099a 0x2a2c46f859b0d6a 0x21a074c4cb0aba) (w 0x12c2ff82f10fee 0x23dc4bb87690fd2 0x12c179875102a2 0x5443b488f712ee)) (q (w 0xbce452811482a3 0x1f6219dc2951099 0x2a222ffc8630362 0xa945f9467f8362) (w 0x1f762b889168ea3 0x1bfa3f4c56d10b1 0x224a426c3af0406 0x277418c48598ada))) (q (q (w 0x2194222848690c7 0xc8c216813508d6 0x17c42fb85f90a2a 0x14d456e8943169e) (w 0x267454a85a70322 0x11160a881ed0ade 0x218c06e87d50206 0x263c09881ba91ef)) (q (w 0x250c5a883db02b6 0x18c597824b0b0a 0x105400c41bb82a2 0x206220ac1510016) (w 0x10543bf858597f2 0x1f0c48d81bb082b 0xa2c47b87e50286 0x3743ea886302a2)))) (q (q (q (w 0x10520ddc3150206 0x23dc3f281bb03d6 0x3743ea88630286 0xc540a887c30206) (w 0xf3e15883ce8377 0x122a20ac36b0efd 0x1ce415e82bb0186 0xeec3e18ac70d6a)) (q (w 0x29fc309862f0c5a 0x93a431c77f0e72 0x86c36981cd839a 0x15bc4ce804f0322) (w 0x218a47bc28b1082 0x54447b87e5053e 0x1c74316858d082a 0x218e3bf86130376))) (q (q (w 0x1b3248bc5731559 0x9cc09244e989d2 0x17e428a85d515e2 0x16ac2b3853507f6) (w 0x732366c56f0516 0xd3a48dc3a300ce 0x86c48d804b0d9a 0x15bc024804f0322)) (q (w 0x1ed427487e51082 0xa2c4318143122e 0x105418a81510f86 0x6ec38e862d0b1a) (w 0x1f8220ac77f0c26 0x190439c89f71762 0x1c7402584150f86 0x1da2320c3150376))))))) (q (q (q (q (q (q (w 0x12c20a864105fe 0x190618a81bb0e3a 0x252c15e846d0591 0x19043f2446d853a) (w 0x7b42b788308c83 0x932366c1510c82 0x10542df82ff025e 0x6ec38e804b0516)) (q (w 0x19042d381ed062a 0x55a025c6cd02a2 0x26820ddc66b0f96 0xa7c30988970912) (w 0xa1c46789250efe 0x54402587930286 0x50c3e18584882b 0x1f92320c4150e3a))) (q (q (w 0x33c3ea8641088a 0x105620a871d1056 0x15bc126826f0ba5 0x2a8a222c1ed0b4e) (w 0x16a42d08b511286 0x2edc00c464182a2 0x2d43ea8641165e 0x2c3c982871156)) (q (w 0x12c20a877f02a2 0x1e4c40a87f68033 0x1c7220ac29d0096 0x1da420a87691402) (w 0x12c3c982e90f72 0x212025c0190e72 0x344061881914fe 0x18b415e85950b1e)))) (q (q (q (w 0x1ce43e1829f0c26 0x216025877f0032 0xaf406488f70e39 0xa7c3f281ed0b4e) (w 0x12c3bf8151010a 0xca00cc0190e72 0x1fd4125404b91e2 0xdfc1bc842e810b)) (q (w 0xde6495865682a3 0x27e21bfc4370bd1 0x2634246849b148e 0xf8c24d84f0882b) (w 0x10de5fd8c0287c7 0x190640c83791009 0x1e040e9856f0b45 0x1d0c483843714ee))) (q (q (w 0x27cc5fd85750c82 0x10de246849b0326 0x19ae1e983d70a85 0xd0c60d845f1291) (w 0x23443e682288d9b 0x1ef2114c3f30c92 0x14c4556471d981a 0x1c743c5829510ea)) (q (w 0xe3401c82290f9e 0x254c02a83f31482 0x25ba114c56f08ca 0x304c3b0471d852a) (w 0x79c0f7894b0d4a 0x24c4398821f03a6 0x1c743c5896f04ee 0x89a39cc56f00aa))))) (q (q (q (q (w 0x1ef440283430b1a 0x122417784970eee 0x1e2c3e78019140e 0x6439c871517c6) (w 0x22d43c542278f9e 0x1b343de80dd17ca 0x1f3c11382290e2a 0x15740fa87ad0986)) (q (w 0xf5c1e9866b0a92 0x1f1c2ac866a844f 0x17744f54227844e 0x199c0204549844e) (w 0x2e6c1ba80210caa 0x1ef415d82bd0d06 0x1be43e086010a56 0xf4401a87ad0aba))) (q (q (w 0x179403783d507a6 0x15243e7850f0bc6 0x3743de452b844e 0x1a0c11487148a93) (w 0x141c3e3852b0bca 0x118c4a94229844e 0x8a436687bc8d07 0x89c28387c70a56)) (q (w 0x14ae41c88588453 0x14aa366cb230eed 0x141c3e385e50a0a 0x125c275452b844e) (w 0xf541e8852b0f7a 0x10c2295c2290032 0x122424b87bd0816 0xcac1ea83d109d6)))) (q (q (q (w 0x157437c87c106de 0x8a400c852b0f5a 0xf4c1e882270bc6 0x178c335422787aa) (w 0x10ca295c43b0453 0x115c27587398912 0x13aa3b4c3d507a2 0x1dfe1ea83d10ffe)) (q (w 0x17323c9c497140d 0x1ff43bb45cd8abe 0xb5414a82ef029e 0xff43bf414f844e) (w 0x1c543b487c10876 0xf4c0a7878b17c6 0xf543e787930f7a 0x1ddc17f8760829f))) (q (q (w 0x1d823b4c29f053a 0x24ec38081f51116 0x1dde3e78227007a 0xcac1e983d106dd) (w 0x1ddc3e3414f829e 0x53e261814f0abe 0x181c0e485490e29 0x158c04341c98c92)) (q (w 0x146409185f1040e 0x1f643c581c906c6 0x1f3c03f8649100e 0xda411382d50986) (w 0x159a0a7c14f0032 0xd8407f41c983da 0x298c3de40ff85be 0x5400686a48a93)))))) (q (q (q (q (q (w 0x12245034607802e 0x117e22f80188eef 0x620d7c1af0031 0x118400c464d8c9a) (w 0x193e327801888c3 0x620d6c1ad0031 0x12cc00c41a98352 0x192632480188967)) (q (w 0x6225ac4b50031 0xfb400c44b18962 0x13d627a801887db 0x6226cc4d90031) (w 0x135c00c44d589aa 0x137626e801889af 0x6226dc4db0031 0xfcc00c44f389e6))) (q (q (w 0xfd61fa801887e7 0x621fcc3f90031 0x119400c44f789ee 0x116622c801888cb) (w 0x6222dc45b0031 0x6d400c445388a6 0x12ae2558018836b 0x62256c4ad0031)) (q (w 0x68c00c44d389a6 0x6860d080188347 0x620cec19d0031 0x6cc00c41b7836e) (w 0x140e28180188367 0x6227cc4f90031 0x13fc00c44fd89fa 0x13ee27d801889ff)))) (q (q (q (w 0x138200cc5010031 0x13941fd44e189ca 0x11ae272846a87f7 0x119a25cc4e50971) (w 0x1394328446789ca 0x14062b788c289cb 0x238a328c07b1161 0x117448941b18362)) (q (w 0x1c762b9871c8eff 0x27fa3c5c0791111 0x1e419c47b58742 0x1f0e18a889a8673) (w 0x9820b3c61902cd 0xef400642618c32 0x3fa3e5c38d0716 0x251a3e6c3af0406))) (q (q (w 0xf442e647d589b2 0x8a437c47e587a6 0x15743e0822987aa 0x1fde1f985da8feb) (w 0x14ae1ea83d30a55 0x13e2114c55d0451 0x1c823ffc4fd014a 0xf4462480786c2)) (q (w 0x130c3e74815841a 0x8a611485611063 0x1d82295c55f0a55 0x130c07187cf0dee) (w 0x1f1c295c52b0882 0x1c543d683630452 0x114c230845f0f82 0x216a114c3d507a6))))) (q (q (q (q (w 0xf4421d836f07fa 0x157c42dc3d507a6 0x12c427c48638452 0x2854418487587da) (w 0xb7c45d84ab0c0e 0x1c4037886317ce 0xe5c1ca839100e6 0x1eb43e3822910ea)) (q (w 0x12ac05188e090c7 0x6141f984f90032 0x19aa051c22910c6 0x218e2ac866b8a0e) (w 0x181a051c7c70146 0x15b427c88eb0956 0x8a443a83f30686 0x12ac21640a38146))) (q (q (w 0x1fd244dc40d1113 0x181c50a83650c02 0x21d426187cf1136 0x28e05187ad0452) (w 0x8a623b847d0855 0x181c25888690979 0xd0c2b688eb0452 0x53c3d644bd88be)) (q (w 0x12f605184bd0feb 0x1374335882f0a7d 0x1f1c1f984c30f9e 0x1eb2335c0a3097a) (w 0x19ae3e0866b10b6 0x110c38a852b0f59 0x1f04335846108be 0x12f43e383d507a6)))) (q (q (q (w 0x1364418452b8146 0xe12295c0a30a56 0x134c1b085831152 0x48a335c3f308be) (w 0x181a109c5d90426 0x11241e0808709ae 0xe141c6833d0426 0xfcc22f80a315aa)) (q (w 0x181c25885028427 0xdf4043822902e2 0x5c622f80a300a6 0x22a423b847d0859) (w 0x28c2248171071e 0x8a610983f308be 0x135c0b888a9071d 0x8a42ec882f050a))) (q (q (w 0x84c1f9845f0146 0x20bc26e883082e3 0xfcc0b883c10bb2 0x155c2af85590f5a) (w 0x28c25e87c70a56 0x130c32487ce8147 0x1f02051c0a302e3 0x10c41fe840b0876)) (q (w 0xf4c1e884eb0912 0x28a109c0a307aa 0xff43664229940e 0x232c21d88190ec2) (w 0x94c3e08ad70e2a 0xf541e982290912 0x145c0e98343007a 0x8a60a787ad044e))))))))) (q (q (q (q (q (q (q (q (w 0xf5c1148af70f9d 0x21dc38a422987aa 0x1d8416587c101c6 0x1da42dc837b03ea) (w 0x1fc28c86fd0e02 0x2bdc4f987cf02fe 0x61405183d507ae 0x84c113814f0f5a)) (q (w 0x160c23c88a8829f 0x115445982df06c2 0x53c11487c710c6 0x1ddc421437b8426) (w 0x21921bec0a308c6 0x2afc398813507b2 0x1a94454837d0e2a 0xf4c11383af00ee))) (q (q (w 0x1f040a785f907aa 0x84c1a280a306f6 0x84c195836e8147 0x1f1c05187ad0abe) (w 0x28e1e983d10452 0x53e05187930f79 0x28c2a4417182e2 0x181a109c3d307aa)) (q (w 0x104420983270682 0x1f3c2a584d9088e 0x80c0a784590986 0x2f9c16f83610a22) (w 0x1cc038806f0426 0x8341cb83950722 0x172427c406f8fea 0x28c3f287bc80e3)))) (q (q (q (w 0x18b2039c06f0f8e 0x20bc2c685630c16 0x20c40b8853f0d72 0xfca039c0730f5a) (w 0x1eb2039c073029e 0xf4c1e880730b9a 0x1bc3e380a30f7a 0xfd40db801880df)) (q (w 0x1be113806e80e7 0x28e38480dd0e89 0x53e24184850bf9 0xd8a0b8c2090dc5) (w 0x80e3768209125e 0x2542106c3ed0a05 0x1bc3d2421380de 0x8a60378786844f))) (q (q (w 0x1ad21a0c06f0cbd 0x1bc336437b80de 0x1d6037807486fb 0x19ca1c2c06f0cdd) (w 0x1bc33b439180de 0xe5e03786ba872b 0x19721e8c06f0ce9 0x1bc1cd43d380de)) (q (w 0xf5603786b68737 0x21721ebc06f0cad 0x1bc51343d980de 0x10460378a7c87eb) (w 0x2bea23bc06f1579 0x1bc57e447d80de 0x12160378b268907 0xe9a25ec06f0d0d))))) (q (q (q (q (w 0x1bc0e843a780de 0x130e037850883a3 0x2f1226bc06f14bd 0x1bc4b4450980de) (w 0x1466037869c8a23 0x2d0a295c06f1321 0x1bc501454980de 0x7e603781f88a97)) (q (w 0x203a2b1c06f17a5 0x1bc5e745b980de 0x1276037849c8b93 0x90220ec06f0839) (w 0x1bc5fc424180de 0x1436037850c8b9b 0x28da303c06f106d 0x1bc5f4465780de))) (q (q (w 0x197e0378bea8cbb 0x1c0a336c06f0ea9 0x1bc600466f80de 0x19d6037876c8ce7) (w 0x24fa33bc06f0d21 0x1bc5ea468780de 0x1a7603788e48d23 0x3a21f7c06f07dd)) (q (w 0x1bc2c240e980de 0x13a603784e88b0b 0xde2236c06f08d9 0x1bc20a437980de) (w 0x1a960378906882b 0xdea037c06f0c81 0x201a19bc3370d52 0x56a320c2df0816)))) (q (q (q (w 0x243a0adc9650f56 0x61433546b586ca 0x102c16f83610e42 0x12c42558b188cd7) (w 0xd0c12988eb0d6f 0x103425587f08d73 0x1b364ce8b5c8d77 0x1e7a37ec48109c1)) (q (w 0x21a381c6250c4e 0x4dc0dd471584ae 0x27bc28c41bb8c4e 0xc5c18c809104ba) (w 0x15dc1eb46278c1a 0x1b642da47218776 0x189e11f86268b6b 0xaf20b8c29902e1))) (q (q (w 0x148415185e90166 0x6dc3dc47318916 0x18fc2ea47558ff6 0x14c10e463f8bb6) (w 0x88c02787e68ec3 0x1db62b987f68ed3 0xc5c18c80910481 0x16843cf4241854a)) (q (w 0x12b427f47778b52 0xfe43f54787835e 0xdc03d83fa8f27 0x1eae1fc80188f4b) (w 0x174a3d6c3f30719 0x25642e647bd8ae6 0xfd22e6c29f0576 0x184c31788050776)))))) (q (q (q (q (q (w 0xa7c4f8895917f6 0x6dc04343f588de 0xc342eb41a38346 0x1f1e03f86d08f83) (w 0x1f3e3f581b71021 0x86a0fcc08903f1 0x135435a47e583ea 0x174c13988328fe3)) (q (w 0x9043bd42738a6a 0x14cc1de85d08feb 0x201e0d680868fef 0x15bc3a6828b0ed1) (w 0xe143eb865503aa 0xb5a1c2c1d30a56 0x11b43b2838504b2 0x2b4440c8021053e))) (q (q (w 0xb6a16bc82b0186 0xb5c3ed82db8c32 0xc5c18c8091028a 0x1dec47d829f1056) (w 0xddc084831885af 0x14041f4832b07c2 0xaf43d8866d0e9a 0x14242bf4385853e)) (q (w 0x59e14f8167074e 0x14ae3b482410ec9 0xe1438c81670fb6 0x157415e881903a6) (w 0x20242b7829f0f62 0x20640e9852a82cf 0x7d44458764870b 0x81407682f28a57)))) (q (q (q (w 0x228c41382210dd2 0x1da6236876485e7 0x15bc38c805505e6 0xbce0b387351012) (w 0x1d342d388290ed9 0x20240b382f30cda 0x13c421b879e82cf 0x1db41f083eb0326)) (q (w 0xa2c1fa87770bb6 0x15cc3bd89370e9a 0x5241c287da85e7 0xa2c2b982f30e32) (w 0x1dec3eb89370e9a 0x19e40598bf285e7 0x13a21c2c77b053e 0xe140b387d71052))) (q (q (w 0x840ec82f30f62 0x1f5c28382bd1032 0xb5c3bd829f02ce 0x285426e87c082cf) (w 0x157435542f38b76 0xfae1fc87e6870b 0x189c0b88bdb0e99 0x19dc3b286390b5e)) (q (w 0xce437343f58c26 0x1d9438082090bf2 0xce61fa87db0cee 0xfd62b280ed0dd5) (w 0x7042a580210cb1 0x20644158bfb04b2 0xa7c16c83170632 0x1dec0b3833885b3))))) (q (q (q (q (w 0xaec1f7837882cf 0x18cc466860f0772 0x2e6c512862f1332 0x10de58f87568673) (w 0x20ac40587850cae 0x1ba2b2c8d7057a 0xa7c309880517fa 0x1be3ab8b1f0f0a)) (q (w 0x1064037825f0cad 0x128439f81a90aca 0x235c19c8489094a 0x3743918a251736) (w 0x15960ed825e80df 0x189e32b8b9b178d 0x195e19c849700dd 0x9601280230585))) (q (q (w 0x3b45d880f7010d 0x1aae0e9891681ef 0x16e2373c4970671 0x100c069841b03ae) (w 0x34e20f84250802 0x15a20ebc2631659 0x1092200c2d50412 0x128c1cb4403894a)) (q (w 0x31420f86610922 0x28642f1850b0042 0xcbc29384230a5a 0xfcc1c740c58abe) (w 0x15f4596441b8ae6 0x150c46d816904c6 0xcbc50f8993127a 0x28aa20fc3590a0e)))) (q (q (q (w 0x12cc39f44238c9e 0x15e42bb8384884b 0x128e307862d0923 0x17d436b8179105d) (w 0xc2a285c2990412 0x2b6458c430b809e 0xa040a982e1026e 0x174175884f05da)) (q (w 0x1542c442eb8f72 0x1f6c39184630a5b 0xa7406a80c90ede 0x157c3dd82bb0586) (w 0x1fb22bec90b113e 0x88c42081d308ee 0x1d5c145857300aa 0x1fb4343862c8b13))) (q (q (w 0x1f6c15e8a950bc2 0x162439180dd0192 0x165c2be45898eae 0x8fc2c445f583ba) (w 0x149c061847c8b13 0x17743078611057a 0x1a1e2af862d0bc2 0x76434385890f75)) (q (w 0x2aa41bc45898afa 0x1a1e2ca858f14fe 0x1d5c2c486d788ee 0x17d436b45898bea) (w 0xedc23e86a68dd7 0x149c319879b0186 0x17743078611057a 0x1c8a23ec62d0bc2))))))) (q (q (q (q (q (q (w 0x22b4556876f1402 0x155c2af85590f76 0x7640f0828708fa 0x1d5c375857d03a6) (w 0x16243cc42878bea 0x11942814287850e 0x2122bec3f30352 0x1084367806303d6)) (q (w 0xbac1d183ad0462 0xfb41a740858016 0x1086327886085d7 0x16260ee859717dd) (w 0xaec5538a610d49 0x1f3a2fac90b0b1e 0x1abc2da46eb8c9e 0x177c30a843b06ba))) (q (q (w 0xd7626288b90c7a 0x2341bb83b70b9d 0xd5c091855706ba 0xf9427581f50b5e) (w 0x98c2ef843b0a82 0x1fcc07388d3058e 0x22e430b863d0c2a 0x40fe408d898a)) (q (w 0x1a4c1db83770082 0x1d44e284d70cca 0x155c275808d06fa 0xd5c2a0812307ca) (w 0xb1c21d81f504c6 0x177c30b86150b5e 0x22e431e88d301ce 0x10652b84c50fe6)))) (q (q (q (w 0x1d602a8463023d 0x2bda046c1ef0fb9 0x39421e41fd898a 0xfcc2e840e5880e) (w 0x2354121857e86bb 0x1ca440c882b100a 0x9cc10d4243853a 0x1cec2b7864f052a)) (q (w 0xa7415d81d31426 0x19fc3dc42738b1a 0x1c943e1873508c2 0x90c31a88df04e6) (w 0x11b43954243836a 0x90e020824304e7 0x1c1a1bec465108d 0x138a121c2430622))) (q (q (w 0x1ee41fc84ff1546 0x12cc32781af05da 0x13fc0be84e285db 0x140a1f2c3a107da) (w 0x11a2203c45f07e6 0x10ee27f84fd07e6 0x2572234c1610a31 0x96c28c44c581b6)) (q (w 0xc0c0d289c889af 0x11f2275c7e10602 0x2eec193447d8d0e 0x11840de842d1086) (w 0x89c244849f0cb2 0x9e41a042278c66 0x6cc043454184f6 0x19642a083168b6b))))) (q (q (q (q (w 0x173e40c8a4703aa 0x11f2193c40f064d 0x11f623b81e103b2 0x24d45da803907e9) (w 0xd644b6461580aa 0x185e2f6850b0402 0x6cc31ec1a1010d 0x2a2c0ed85b88ccb)) (q (w 0xed41b746878586 0xd345e546938772 0x1cc4208477783de 0x126c316858f0bea) (w 0xb623cdc62f0abe 0x6bc0ae42d98c32 0x12e433804a8fbb 0xd6457585e3087d))) (q (q (w 0x1fce3bb879c8bc7 0xa543f5804f1359 0x119408e4007800e 0xf2c1f2480f80aa) (w 0x67c08a43cb80da 0x22643a4419f85e2 0x274423043e583d6 0xba43ba87eb0cfe)) (q (w 0x1eec01a8ac30f66 0x67a408c04b05ea 0x20443d8483181da 0x6d4230811e9023) (w 0x1f7c44c874e906f 0xd45618af9108f 0x12c00381ef03d6 0x285c0eb8a5a909f)))) (q (q (q (w 0x216e13185b683af 0x1dce3f687730ead 0x7bc17a81eb109e 0x204441b804b000e) (w 0x20dc57c804a909f 0x7940f38846906f 0x204400388370dca 0x20c402580351586)) (q (w 0xbd43b94837909e 0x12c00381e503ce 0x1dcc17a86ce8ee7 0x2044418884f106e) (w 0x1f6c57c86ea8ee7 0x12c49782f50fa6 0xfe41e581b09063 0x6d432787eb10ae))) (q (q (w 0x1f4c17a87db15f2 0x1ba40e581e516ce 0x6c600382110096 0x6d43f58793134d) (w 0x3d43ed87d315f2 0x6c4015819f05ea 0x12c40887731062 0x15cc0038211042e)) (q (w 0x3c43d1818a800f 0x67a003c007033e 0x119c375402b85a2 0xac00384170e3a) (w 0x23d418e811e800f 0x3d40cf4007800e 0x8ea003c8f1000e 0x20bc14582fd133a)))))) (q (q (q (q (q (w 0x79c34d874704ca 0x1ec2015c2af0402 0xa7c16d404b981a 0x21c17d87750317) (w 0x12c432812102ea 0xac40768af10f76 0x1e24024804f0d7e 0x19420cfc02b000e)) (q (w 0x2064043877505fe 0x88c11081d3040a 0x219408a816b105e 0x3b41588557033e) (w 0x5ae2ae85590f6e 0x1dd4417836b0445 0x12c3dd82ff060e 0x67c003878902d6))) (q (q (w 0x15742ac87b70aae 0x3c448f81148097 0x1afc4138277105e 0x1edc015819f0096) (w 0x155c2ae85590f12 0x2e84397404b800e 0x20bc142893101e2 0xac35f882704ee)) (q (w 0x1d220b5c0070f12 0x1eea0d8c28b1576 0xee417f86a7181e 0x1dd401282a10162) (w 0x24dc1f382bb113e 0x275a0e5c1dd0556 0x79410d42178092 0x1d2410b86bf0402)))) (q (q (q (w 0x5ac3db81b10396 0x5ae00387890096 0x2bc43a488990f75 0x1afc3db82af03ca) (w 0x86c1108aef033e 0x6c64178087040a 0x5241578af10f75 0x1240cf84610d7e)) (q (w 0x3c40d081150232 0x1e24081816b0362 0x25ac3a4416b800e 0x1afc0f781eb0f6e) (w 0x13c14b8223115e 0x206c15d416b82d6 0x1a9c15182ba8363 0x21ac20b80230772))) (q (q (w 0x1eec0a482ab113e 0x6f40f287490362 0x74c00387890206 0xf940d887ba8047) (w 0x20ec0e980230d7e 0x2b12011c16b0ade 0x24843ba41b18096 0xb445d082ff0e5e)) (q (w 0x21cc230423b840a 0xb4417f811b0eea 0x864081823b0f62 0x1240d887490516) (w 0x20642bf882a8363 0x2c4277423b853e 0xaac41a83e7113e 0x2cbc397426583ba))))) (q (q (q (q (w 0xa2c46f847d0b1a 0x52420b82650e92 0x40c00d81b10f76 0x5ac41d856f0096) (w 0x6c601180070f12 0x2e7c3ba823b0f75 0x25ac3a4828b1206 0x2e7c14b8af084cb)) (q (w 0x99435f42d1855e 0x5ac41d80230362 0x5ae1578af08047 0x1cba095c27f0255) (w 0x206c15e80d51826 0x1c5d587888363 0x67a132c02301da 0x12c0e587b71076))) (q (q (w 0x72e003878904ca 0x147c41d819f1081 0x1ec40d887bb0292 0x67e00387890206) (w 0x194409c82fb010d 0x18d40c5877501d6 0xac407688650242 0x2bc40278baa8273)) (q (w 0xac40cf81390f76 0x1d24003878901da 0x2eaa011c0230396 0x19d209cc04f01da) (w 0x206401081d50cc2 0x21a0cfc0ab1056 0x1efc3c241b185fa 0xac409c8af1033e)))) (q (q (q (w 0x24f42878652833f 0x95c18741cb95d6 0x72c0df8ba302ea 0x1f6c48088650fc6) (w 0x1c16280d501a2 0x99607682b10156 0x2d9c209820501ed 0x107c33c427f8562)) (q (w 0x1f8c0e581bf0ca6 0x994010873f04fe 0x1efc3c2882b1032 0xac409c8af1033e) (w 0x8c02581030156 0x67e1318ba28273 0x86408f82050b69 0x20bc16886e50092))) (q (q (w 0x13c0b586e484cb 0x1184132416b8092 0xa7c17f877c84cb 0x118455b826484ff) (w 0xaec0e9881f02d6 0x4e415e80d50fa6 0x1f52132c27f0c6a 0x258c3bd427f88b6)) (q (w 0x240417f827f12ce 0x1f4a132c03504ca 0x5fc08c427f981a 0x51441542db8632) (w 0x21a0a2c3190316 0x5fc08f82fb009e 0x3c40a2877d0632 0x1f8a0c5c7e305b6)))))))) (q (q (q (q (q (q (q (w 0x6c216dc2ff159e 0x1cda0d8c2fb1762 0x18f20d8c1b105b6 0x118408d8119009e) (w 0x1e420d8c2fb0362 0x11820c5c0070316 0x1f8c13f818b159e 0xc20c5c0070f22)) (q (w 0x18c0f583db1852 0x2b143a7800b0dca 0x6c446081110226 0x1ecc1d3855f0efa) (w 0x147c0a4846308c2 0x1c3c887e30206 0x1262089c18b0e6e 0x7ac597824b131e))) (q (q (w 0x1b94186806313ce 0x6c4460800b01e2 0x18ec13085488497 0xb6e14f8619074e) (w 0x1df41258ac50e9d 0x40c28f814905b6 0x1cdc00387910fc6 0x1eca125c1130316)) (q (w 0x92c2af85590a5a 0x15bc56e41138226 0x21c2b7809e8497 0x8040f385150466) (w 0x6c4078824b0dca 0x9fc16d877d1182 0x62c39b81130fbe 0x1c3c881030fc6)))) (q (q (q (w 0x2a7c0538ae281e3 0x12414b8b56814f 0xb3c5d0411383de 0x17e441382a904ce) (w 0x1e4413287370ade 0x2bc41b186ed000e 0x1b92089c11301e2 0x1e44089818b8272)) (q (w 0x1bb40788635000e 0x5ac1b6411386c6 0x4c157820103ce 0x44e07886030226) (w 0xa5c44385310c7d 0xe04578830500f2 0x21b42b88347107e 0x180c02a83f50072))) (q (q (w 0x23437241b181e2 0x1c5c57885f90562 0xfd445180390362 0x3c408980550ae2) (w 0x87c13388ec8227 0x259c0e987370446 0x1c5c3e984650576 0x1b9401c8a590716)) (q (w 0x17ec15882af0e02 0x15407885f90536 0x8ce01c82088363 0x6c457888a10e2e) (w 0xa6c41a41b181e2 0x99e08987df0497 0x99c3a7828b042d 0x99e15882af0dca))))) (q (q (q (q (w 0x3c4578807912f1 0xaec2ad838684ff 0x1e4408182650556 0x1f7c3d980f1000e) (w 0x88c0e982a98226 0x13c03c801b105e 0x13c14b88ae861f 0x4fa1a3c0f115e2)) (q (w 0x18fc432851d029e 0x4540d980a508ce 0x3b417f8b531826 0x20bc02786030dca) (w 0xc3c0788af100f2 0x2bc4089874f068e 0x62a052c27f01e2 0x9fc052887915da))) (q (q (w 0x99c5788079009e 0x18d400387910362 0x304c07840a581e2 0xc402c88ec8317) (w 0x4e413286e50e6e 0x81410082150422 0x3c431a80070f22 0x1660ee82a88063)) (q (w 0x1f7c16a85730036 0x1df20d8c0a50226 0xb4417f81d31032 0x6c4372421581e2) (w 0x15cc01883cf042a 0x3c430180a505aa 0x6c60f282d08063 0x4ac031804711d9)))) (q (q (q (w 0x9940b586e50e6e 0x18d400387910272 0x4ae07881b101e2 0x8440f583cf0dc9) (w 0xc43a781b10256 0x180c05282d50ae6 0x277c293403181e2 0xcc48b804b0a0e)) (q (w 0xcac08987df0516 0x3c40b58031005a 0xc401783230e9e 0xf1403081cc814b) (w 0x21bc1aa40618746 0x182095c00906a2 0x13c144812b06d6 0xbfc1e78af10efa))) (q (q (w 0x180c3a780a50562 0x186018811301e2 0xf14108820f0c7d 0x2bc4027812b077a) (w 0xc408980f10562 0x219443f8352814b 0x4ac1d0813f014a 0x62c5788307009e)) (q (w 0x2415880ed05fe 0x296018811301e2 0xc4052802f10fd 0x4ae0788af100f2) (w 0x4ac08980590fbd 0xc8c00d820900c2 0x1f7c1258031014a 0x1f9a02cc0610226)))))) (q (q (q (q (q (w 0x5ac0178219052e 0x3c43018059079e 0xdac1b640318062 0x8040b582ff0efa) (w 0x180c0188013055e 0xbfc09f401381e2 0x261c0ba84810dfa 0x3d420980f7017a)) (q (w 0x116a018c09d08b6 0x115c3c780d5112a 0x2e8439580490236 0x181202cc00701ea) (w 0x237420e406185aa 0x1e5419789270582 0x8840e981ef0aae 0x220c14d82690432))) (q (q (w 0x1e3c02c807b040a 0x116c22e84570f12 0x6c02481150236 0x166003860901ea) (w 0x82422e80350061 0xac4497809d040a 0x224400380590df6 0x166009860901ea)) (q (w 0x4c22d80f51435 0x13c0d9811c813b 0x5f401a8946814b 0x2944418087101e) (w 0x52c5b382050412 0x182407a845b013a 0x3d408c409d8026 0xc6402c40a58026)))) (q (q (q (w 0x162052c0a502fe 0x207402cc0491756 0x182407a88910be6 0x3c600985fb0826) (w 0x16207bc9670139 0x1f9a02cc01301ea 0x3dc27086e11762 0x224402c86e90752)) (q (w 0x5f40528457013a 0x3d430480f108a2 0x81401840598026 0x4c02c82b1125e) (w 0x24bc03083248063 0xc401a82091122 0x3d430480a508ba 0x11943d640138026))) (q (q (w 0xf44364403180aa 0x1861958b8680b3 0xe22052c28b122d 0x15cc01840f187ee) (w 0x21c07881f28063 0x3c62b9882f110e 0x22ea07ac0770b15 0x5cc24340f788a6)) (q (w 0x176c2c0844e8227 0x193c2b783f90bb2 0x163c2ca8378822b 0x4ae2298854823b) (w 0xfdc3c5413f81f6 0x2e407184088297 0x118425984fc82d7 0x177c28641738352))))) (q (q (q (q (w 0x145442c418b887e 0x6ce0c287cc8363 0x143c390855d0a89 0x1d4c3298567037e) (w 0x16340e9879b091a 0x56a0e6c62f0c5a 0x1b0435e840f0242 0x194c3bb81bd0382)) (q (w 0x3340e684e90ea6 0x1c943178489017e 0x206414f82bd0192 0x1d0c309862d0b1a) (w 0x12345ba839682b7 0xaf431787630936 0x18ba0e6c2bb03b2 0x117c2e68753032e))) (q (q (w 0x65e3a487430c26 0x12243f481cd0ea5 0x65c15d81d30c5e 0xa7c309815b0e92) (w 0x1f240e5415b8e86 0xca0e6ca7b032f 0x7ce2ac87e7052e 0x2adc40c81d310fd)) (q (w 0x8463a1805508c6 0x1e6c27486d70c59 0x1d2210ac7430c26 0x732108c2150422) (w 0xaf41ac82bb0042 0x18543a483630dda 0x4c21a82110ea6 0x1d0c14f815b0e12)))) (q (q (q (w 0x2e6c06b819682b7 0xd8c37682bb1056 0x10d43a1829f0e92 0x56c3a680a30026) (w 0x29c47641978ea6 0x304c10f86c1040a 0x259c40c872503a6 0x228c01c886d08ca)) (q (w 0x65c02a857107ea 0x1d5c30187430ea6 0x4c21a8745181a 0x65e0ad874d0146) (w 0x186c1cb83351415 0x141c33085e90c3a 0x74c0ec856b1736 0x253c02a81f30576))) (q (q (w 0x28c009829f07fe 0x157c20f86f6839b 0x65c0e6874906c6 0x28c3ab8013086a) (w 0x1d0c0ad874d181a 0x13c11e415b8e8a 0x1d1414c82090492 0x29ec0cf419782b6)) (q (w 0x141c49e8359070a 0x840e981d9032e 0x4c16282bd0576 0x24f40cf8384832f) (w 0x9240bc830a833f 0xccc0cf82990412 0x65c2f282a10546 0x157c0ad82ad058a))))))) (q (q (q (w 0x1e407841978026 0x56c1568af1060a 0x65c3a480550a3e 0x3c600984350072) (w 0x8043608573114d 0x21bc00984350072 0x74c552419f80aa 0x6520e6c21f0716)) (q (w 0x242c15082a3004a 0x7320cac2bb154e 0x524231819f0ae6 0x156401c80f10eae) (w 0x4c21a81030e8a 0x65c3a480550a3e 0x614416824881e3 0x1d2407882990412))) (w 0x27a078c15b032e 0x8241e782490b82 0x4fc2990022 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,32038231518424479794610180),(3,12953510041),(5,102815948365981),(6,128657491853445),(7,1153051262348558529),(8,15638241382),(9,12282175574),(10,128657491853459),(11,128657491853475),(12,9445732883617782431840),(15,11953940565911115702281),(17,900820541056540744),(18,565253),(20,574470677118448055489593131141),(21,127558718251171),(23,108312969625746),(24,110514207400032),(25,100617126215782),(26,13423403111),(27,1144045712696524903),(28,14362927207),(30,15369789542),(32,69825498636343),(33,29319845709387882234544132),(34,972865490711093381),(35,882800644452352133),(37,900820541056557159),(38,959377233159626885),(43,900803498022609028),(44,38085074460002242498494494),(47,106115086336028),(48,941360630995689542),(55,1143983581027803201),(56,633891799004123791236437123168),(57,77379443782593027605930080),(58,117111478550681),(59,15772442726),(62,140202900766822),(63,17114718310),(64,9076870068534930620518),(66,9371815286988483043454),(67,11678236816),(69,70125003020314914723389465),(70,125909249630341),(71,1144045712696500327),(74,125357748953229),(78,100615582384214),(79,1031427131287216230),(81,864785696656367660),(82,110512529768601),(83,1031434828875178117),(84,62870636617056572025176197),(90,792728652911124544),(91,1130529415317070011),(98,486444290798067741),(105,2150192940044019953062291205103645),(110,5704785945),(111,32439284260889),(114,51682885427219),(116,172880558234761143799166100157517980344344),(117,7859155249146639884435),(119,9076770979995400216723),(120,7084373977604545093676),(121,972895728690266265),(122,9224444023324234039398),(123,120960709206112),(124,14831755328),(127,8560307181928007909478),(128,963870386419859607),(137,75566055071195379098968215),(138,76775239023606206405861472),(139,9076870068534930358374),(142,4021845121112023015442),(145,1071984267951915110),(146,819750800901554279),(149,9076766475296261193824),(151,100067035111527),(156,60453043178194001980088385),(158,9224353924389826568355),(159,74356870965626973914816608),(160,959382731590189211),(162,69823350923293),(164,1026937271796375576),(165,110511657197708),(166,100065961246871),(167,1108009767845380251),(168,959382183378231495),(172,1026937273474383893),(173,864793395318849580),(175,549474892626935839),(178,696349),(179,1153038065322328129),(181,119989208389033215431745559),(183,8523710556),(184,130857253134438),(185,9445732881965092380768),(187,3984965150914137309189),(188,1107986125593821343),(194,15638012006),(197,257522661700968360422093979670),(200,1044961020786090148),(202,468429892221468708),(206,88521357631584),(208,88521357598816),(209,106114550341728),(212,88521223381088),(214,88521223315552),(215,106113677893728),(216,1031441426146427043),(217,118210990202982),(218,106113677860960),(219,106113677795424),(221,990912327095566493),(226,55528692850693),(228,129757741424742),(229,255041944922787768852172390404),(231,9224480046622017118371),(232,1842025578270933025),(235,2555846084784310705146827488018448),(244,1058471818326024355),(248,8707894651364685750405),(252,5350019682377314541572),(254,69826371133527),(255,8560081979953923776648),(257,1031434278112747622),(259,11745419366),(260,12282290278),(261,100616522457190),(262,9445723876418326364256),(265,3800475185030400983044),(267,1044931882184286341),(275,69218862175023039082807300),(276,269902968419044799595709349892),(281,117661100335271),(284,120409074008211),(285,8523309100),(288,4362559543),(289,702631366697082908),(291,6510256187),(297,1031445275377049801),(303,218256078159876),(304,69822948196399),(313,105563585699868),(318,6107603012),(320,106114751766686),(321,8560190076241860485272),(323,139646433271837),(326,8707732492637753811089),(328,905318643394617489),(332,16577388646),(341,6778363924),(358,77379960309448088193933488),(362,1908838),(363,954865381221605405),(364,69823350923289),(365,571992890763608088),(367,16577650790),(369,4362461229),(370,1153052362061488304),(373,7822360849539354624096),(374,76774685711365336334573664),(377,633902378211976196341974278240),(388,819740899792879641),(390,11879686302),(392,5838921753),(393,131403183644834),(401,108312768168068),(402,109412279795844),(403,117112149655684),(404,124805442584708),(408,12483739699),(409,468429893161000965),(411,32039855012065095822385156),(412,753749),(413,140750441898137),(416,217706389553168),(423,954875284611965060),(429,179226167279687),(430,9445804952208547586144),(431,12027664489611946131464),(432,118210990497894),(433,14362935495),(434,17114783846),(435,1130534360635875430),(438,9076622340864584482952),(440,7181475932),(444,32947139699608022293979154),(445,217710416576588),(446,110511657263200),(447,4501446958981254103063),(449,4362461223),(450,495452590436966473),(456,220455168622608),(458,224853215133712),(459,224307486343244),(461,222658218901580),(462,8523587675),(463,112710814679172),(466,2147688453),(467,69825498456123),(468,120407396073604),(469,729663412841750553),(471,15235047526),(472,8523620443),(480,16040943718),(481,140203772993638),(483,116561655931021),(487,1107986124788408467),(489,220459195646028),(490,32040076413534074370097180),(491,4021867644610805334060),(492,3911115109377417396240),(493,990887036516016261),(494,486444290798067748),(495,26642513949),(497,53331481927712),(500,1153047412648313005),(501,140201759793248),(502,14027432032),(503,5704663085),(504,1153052360249286801),(505,14027399264),(508,14026940512),(509,941364485729419361),(512,135255702298726),(513,46733807820820),(515,9445723874768790487136),(516,14647120165776485146642),(520,217711490449505),(522,572010483352477741),(525,972888033585070176),(527,38085000704554443385512009),(528,1071986469257093216),(529,106114483224672),(530,9371941402068545962012),(539,76774906955182486582181932),(540,1148517972080861209),(541,633892403614634591978979000416),(545,122610110759111),(546,1153047410500821165),(548,16040452198),(553,119311441764448),(556,119311441666144),(557,119311441272928),(559,119311307448416),(560,119311307055200),(562,119310501748832),(563,977398781112287329),(564,1807988108997865693200),(565,977398780306587745),(566,532535),(571,6778290205),(572,9076793500193768792262),(574,57181383000093),(575,1144052309028421790),(577,217711490408545),(578,4685927911613991731216),(581,218259836411922),(584,490951190168395849),(586,26642587673),(590,2150175606465544301824016914726916),(593,58830785011785),(597,121510733455456),(598,121510732996704),(600,121510330736736),(601,121510330343520),(602,121509793472608),(604,995415378645057633),(605,1810491),(606,29015916919841163728584720),(608,1062975419631042693),(609,3726688208735562776580),(610,10133889062),(611,69827176439873),(612,7248388125),(615,954846692409614360),(616,12913288357932669026334),(617,122610245099616),(618,140202699612256),(619,220700573614456848),(620,140202699579488),(621,122609976205408),(622,140202699120736),(624,1144036915529629793),(625,1144036915530088606),(626,141304291393633),(627,824254399589310608),(628,454916343821983772),(629,9408681745840482754707),(630,7933059333877948137574),(633,122610379268192),(634,141302211256416),(635,141302076940384),(636,9445732885817342951520),(637,8191345279406278180960),(638,9445732885817342558304),(639,9445732885816805687392),(640,15369535661),(641,9445723876418527690848),(644,3542067620869038112792),(645,1126025815219691622),(646,36876074884939264656195628),(648,3579073716051920666669),(651,1031441426146426982),(652,220701673461628944),(661,116560447725652),(670,59379332448285),(671,9445881498006969516134),(672,1783461189855322142),(676,3542202739854049247256),(677,1783461189653897241),(678,1071984266945257574),(679,1071967224515027046),(680,1062975419899781222),(681,450582),(682,8523661377),(688,140203102093414),(689,4685905389770114441244),(690,218256078315538),(691,129757741351014),(692,1108014716520022118),(693,905324141422518374),(702,9445723868168767873120),(705,129207046316134),(706,454916342882205721),(708,6778593325),(721,1058473471150235812),(725,8560320691627646886052),(731,1648386740300103726),(732,3911115109376611991556),(734,131407411396752),(735,15369347174),(736,9076829499850306502758),(738,102815948365926),(739,129205167038566),(740,224307687669805),(741,74357387415896648360018022),(743,3578961116714045161476),(753,463918595274227734),(759,1044935730877825126),(762,3837377684225365975076),(767,17114341529),(771,2474716446369630286023688280490018),(778,1031441426146582681),(779,619039238505126410507711602761),(787,696365),(792,50583239426073),(800,999917329072070758),(801,55531042054169),(804,17249067104),(806,141304358510688),(807,17248559200),(809,3689546993468761587716),(810,216056316706820),(811,139646433140801),(812,218255339962372),(813,9224403478281526370406),(814,1783484832576913453),(815,477428294846005252),(816,224852409729028),(817,5704736793),(818,95668317397088),(820,3252489),(821,968391031362732128),(822,35738087694361),(823,69825498292249),(824,14757800630218742456338),(825,572012684523020306),(826,27380899885),(827,56079455576119),(828,25388696716618210033680388),(829,3252501),(830,65289927305007551975219255),(831,118760209064081),(832,1031441426146336805),(833,1031441426146336871),(834,3350811),(835,3320756231580692938770),(836,38387305910397901178519568),(837,1144036915261628574),(838,3252517),(840,224308560142381),(841,490949539156009030),(842,3350823),(843,837758600931737658),(844,38385571736290644273176597),(846,30529029805966681960906773),(848,53332018495508),(849,3350833),(850,217710416633932),(852,3252549),(853,110512731004965),(855,3252551),(856,67077457846357),(857,1076417492459208742),(858,1153061709118423142),(859,9371999953267587006560),(860,628943666104088004931225632864),(861,8449595192838920413280),(862,67074169061402),(864,774708206148550700),(870,8560320698775345209508),(871,1144003375592931454),(872,1153052362329661542),(873,108312365498509),(875,59930162069533),(877,1026909785281298532),(879,125357748199527),(880,729668911339962396),(881,1108016365586137190),(883,794709),(884,954852191243370580),(885,12953509984),(886,125907370434662),(887,1108016365787439206),(888,1108014716520284262),(889,1053962173263855674),(890,64684910749630317694517270),(891,140201021595750),(892,463922444504809545),(893,864780198695960640),(895,140202900504678),(896,140202900643942),(897,1130520068394278996),(898,124258102992998),(904,729666712316706840),(906,10604380207),(907,110514207752337),(912,4095668131704727093292),(918,819744202422255670),(920,1787996129591074853),(921,1053962173263609884),(924,118761551593565),(926,100059853537308),(931,1044961019913699491),(933,60452784982333112796184708),(936,53881573171255),(938,1153027620029702240),(942,65893984305373307922112576),(944,8560194570494498078865),(945,224852409786389),(948,116560447045697),(950,1153051260469248096),(955,1062975420906512517),(956,1053962173263740972),(959,9076766468696171503718),(961,1071984267951890534),(963,77379443796107674778837088),(966,3020103685),(971,7248551965),(973,67076988084297),(974,990909026882699396),(975,1053962173800874068),(976,986391133604241540),(978,628945781908712744723743039585),(979,959369535303106707),(980,172883715272957970601425180759861584084996),(981,9445732883614561083488),(983,842269349196890252),(986,8634121187518869840077),(988,12953542800),(990,1153052362329890992),(991,12550856848),(992,9445804952206936744094),(993,106114483224661),(994,1031445275444158665),(995,1153061708178497638),(997,579426064126848921316006887557),(999,140750441865312),(1000,1841990940970098692),(1004,17114341520),(1006,990898031430828128),(1008,17114292368),(1010,127555161325607),(1011,17114259600),(1012,1031445275242733732),(1013,12953510032),(1015,8191327264458147430550),(1016,9445881521097921052768),(1017,8707894648066150776978),(1018,954865381221605431),(1019,77380034168492423705805005),(1020,70125667436400930001584260),(1021,1153027620029702304),(1022,1941563),(1023,9445732885817342435424),(1024,120409074065540),(1025,1153027619761266848),(1026,884795),(1027,783714856452989024),(1028,1450049),(1029,26642636804),(1030,1941626),(1033,3691282452),(1034,1062975420436652134),(1035,450580),(1036,483364),(1039,6510092317),(1040,1153051262348198033),(1041,1148534464755277849),(1042,8707705476538151764125),(1043,1044961019443748997),(1044,6510092313),(1045,483348),(1046,127554490146961),(1047,1450142),(1049,1144045712361414830),(1050,6778404909),(1052,1351730),(1054,1941725),(1055,108314177724548),(1056,15369347208),(1057,120960776315027),(1058,9076798002144061595846),(1060,9445777926758532939921),(1061,9076798002144061595798),(1062,17114095718),(1064,129757741858980),(1065,85220338917426),(1069,1648386740300103719),(1071,1153052362061512897),(1077,56631627382820),(1079,7859218299540953260168),(1080,11878793260),(1081,55531847245848),(1082,9445732883618118344800),(1084,824253850504642696),(1085,124809067012292),(1086,120960977666261),(1087,110513200857246),(1088,1112518865903722669),(1089,9076622340864248823952),(1090,95118897062021),(1092,986407079945846880),(1093,450598),(1094,70126147132839679772483746),(1095,1044909887119163429),(1097,8560320698775009566884),(1099,753723),(1100,8523653165),(1101,120411020501088),(1102,127557375934609),(1103,59380540940324),(1104,140201222922406),(1106,95668317429913),(1111,127555161317512),(1113,124809335472341),(1115,990910129817403545),(1116,69827176439895),(1117,120960776331477),(1118,9224389968582357172326),(1119,9076856556085908562098),(1120,7859155249146438557843),(1123,127555161415816),(1124,25389102585522427514757138),(1126,753715),(1130,69822948196394),(1131,696325),(1132,5704810521),(1134,5704810515),(1135,1040492),(1139,91819825299558),(1140,8191345281055680061594),(1141,129208187396292),(1143,1318977),(1145,74357018553099709329178777),(1148,1044961022799683717),(1150,120960977641541),(1151,8449599696438547857613),(1152,968391030155190375),(1153,842273747243393177),(1154,8449626716386238865554),(1156,884835),(1157,59380608049188),(1158,130855172620390),(1160,968391030155395225),(1162,486445941139406884),(1163,110512731095193),(1164,65894427000194634572046472),(1166,752158319288533062),(1169,1044931881579372553),(1172,71335183677958597983772836),(1174,4362313753),(1177,968371786755547283),(1180,60480052568134),(1181,140203101831270),(1182,463926292795432998),(1184,125909316288644),(1186,8449581680390435315910),(1189,450596),(1190,59379802611732),(1194,138003475005653),(1195,46731391868936),(1196,3959660569),(1197,1112510068736827588),(1198,3691298838),(1199,9076798002144061104275),(1200,8188076061),(1201,6510043165),(1202,8117486221324723634308),(1203,6510256157),(1205,6913040429),(1208,982961267046057394157905920004),(1209,990887036314656913),(1210,1040478),(1213,14610226646838981910546),(1217,864760401983127606),(1218,753684),(1220,995408229403304106),(1222,1040476),(1225,47834460635158),(1226,1810468),(1227,67626139820100),(1229,125356809224284),(1230,129208187396260),(1231,1941631),(1232,8117288054692432535602),(1233,15772459172),(1234,5704663069),(1235,7674638256168789745804),(1236,140750441676945),(1241,122605680648274),(1242,3959791642),(1243,2416156697),(1245,1053962173263904832),(1246,1810559),(1248,59379802611780),(1249,5704704029),(1251,972865490711134353),(1258,8523620439),(1261,1053962173263822902),(1264,9445795942806510887034),(1272,4362330137),(1275,1237047),(1280,3691225113),(1284,1157550457016320096),(1289,6778445869),(1295,463922444504834121),(1296,8188076117),(1297,8523522077),(1298,745557),(1300,3984965149814021595204),(1302,572024230268117079),(1305,1058448727910678691),(1306,1071986469256953937),(1308,51133398310982),(1313,38387305919409498479984711),(1315,6510092319),(1316,53199119402182096639008866),(1317,959382182841319577),(1318,120960776315059),(1319,1351735),(1330,486445941139406916),(1331,9076770979996407218271),(1332,6778749005),(1333,106115154206864),(1334,53332153114644),(1335,1062975420436652196),(1336,125356808290333),(1339,26642513945),(1341,47833453600787),(1343,745501),(1344,794715),(1345,1368119),(1346,47833453879321),(1347,463922444504735766),(1349,876589),(1350,3355762723),(1352,1153052360450842800),(1354,125908377215149),(1355,1153027619291373721),(1356,8523620437),(1359,125907571703941),(1360,11216075287318893994000),(1363,57181383196708),(1364,237587),(1366,1044945626281050265),(1369,468430992672432175),(1371,118757927362696),(1372,4362526745),(1373,827437),(1375,6509797401),(1378,6980149293),(1379,876645),(1380,75566940577960761782386870),(1382,247725469846380563),(1383,8523620381),(1384,116558433329173),(1390,1044961021926809733),(1391,9445777915215808602288),(1393,1031438677367636101),(1394,69827176489007),(1395,1031449123533430937),(1396,124809335447748),(1397,463924643527991334),(1399,127555161342085),(1400,140200014921872),(1402,8191327264458348740791),(1403,8523726942),(1404,572013784035156041),(1408,436899746289295377),(1409,8707908163813036957892),(1410,68916889244808478203641988),(1412,486444290798067732),(1414,1044945627421900945),(1416,1112518865903722660),(1418,6510256153),(1419,1062977070777917636),(1420,1144042962843959422),(1424,8191345281055680061597),(1426,9445777926760882086064),(1428,6778789965),(1431,1062946280693801093),(1434,145687572529156),(1435,121510263521344),(1436,1053962173263970376),(1438,3691159571),(1440,55531511914569),(1442,3984965149814424313933),(1444,774704900767686677),(1447,1053968221517553861),(1450,6375792671),(1451,125905893884040),(1452,8117549279966917795987),(1453,9408825884121054503059),(1456,3837341646082565283910),(1458,990909030104375495),(1461,63475874371180876157657220),(1464,549493036850831410),(1465,619044377030187124733630783666),(1466,15302230123),(1467,1053967671761666148),(1468,25388696716619859502473220),(1470,1053962173263577112),(1473,1031443076219551877),(1474,8154420250116200046739),(1476,8781713156152967176329),(1477,968391030155247769),(1478,79792941346134117385961476),(1479,87971199107081),(1482,8523595835),(1483,163859),(1484,120960709206169),(1485,696339),(1486,7379400247656378327068),(1487,9408663733091710558361),(1489,1992455546986249207812),(1492,53332690051137),(1495,1053968221651796181),(1496,86321931665553),(1497,3837386685926861209608),(1500,9261296970277639069883),(1501,1031445275444158597),(1504,8412706208291128672397),(1508,1130529414847176891),(1509,8707894648066151055524),(1510,11207630870),(1515,896319142197739652),(1519,6174646317),(1526,9224480051020600803506),(1527,59380406493220),(1528,9445804950007443751057),(1531,12483739684),(1533,204819),(1535,463918595274367001),(1537,218259836313618),(1540,14610312257018176045100),(1542,116556756066369),(1550,7248552027),(1551,1062975421309165769),(1552,7248552021),(1553,8560320691627378376857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475552 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15bc0ad882d0f7d 0x1d4a0cbc0f10ea6 0x1b020cfc0f10ade 0x1d32075c0eb11f2) (w 0x141407581cd981a 0x4c57c866515d6 0x56c0788753013e 0x65c102820103ea)) (q (w 0x73204fc745033e 0x1d1404f87490c2a 0x1d5a04fc0f10ea6 0x56c04f80eb85fe) (w 0x3c6075815a813f 0x2fec5d182a11519 0x2c845b98430832f 0x1d3c25f840b0c12))) (q (q (w 0x12343908a2d0c6e 0x18343a6851f055a 0x2634244892d0e4a 0x27c38480a311be) (w 0x67e3a280f102b6 0x2dcc248846f07ad 0x10b422f84310e92 0x124460441cd8a3e)) (q (w 0x307c0e9874914ee 0x196c0e685eb1622 0xeec2c6856f0a3e 0x67c07b874f11be) (w 0x3c4384898d0912 0xab404f80a30e9a 0x22fc5a7419f82b6 0x15bc2f6840d162e)))) (q (q (q (w 0x17c45e48532839b 0x237c2c681cd033e 0x3c42b7874d055a 0x3c60ad809f0146) (w 0x1a3c0cfc26303f5 0x73632a85430a8e 0x67e2a1819f0a8d 0xe0c0fd41f386b6)) (q (w 0x81612e831683f7 0x9dc2c683f30ba9 0x16dc18d88df0ce6 0x15142d782050a96) (w 0x76432a868f03f6 0x1564283819503c2 0x300c36c8ac706d2 0x152c18c41fb97f6))) (q (q (w 0x856324853e8423 0x20a42aa83f30eae 0x15cc0fd831704ee 0x28c3848745058a) (w 0x7ee0788753013e 0x19cc2ca839d0951 0x157c23e88df131a 0x87e5fd8c030d86)) (q (w 0xc5a102c2050b6d 0x3aa11ec5071566 0x1d4c0fd8749043e 0x27c38480a301e2) (w 0x12245e5409f82b6 0x28e40c889703a6 0x32406182270e11 0x18b42f082bd01a2))))) (q (q (q (q (w 0xee41da837681d7 0x6bc259840681e3 0x193c3b6415b8c9e 0xba411d874283f7) (w 0x27e04f82f50eae 0x1462328051023d 0x87e04f88170e81 0x92632781b50641)) (q (w 0x2b32125c6130e85 0x18441bd425d854e 0x15e431642658c1e 0x106424785e906f6) (w 0x1d0414e82650672 0x31c06b8659013e 0x128419c421f843e 0x1a6440c421f843e))) (q (q (w 0x99e04f8741053a 0x222a134c4190bd1 0x87c15d827f837e 0x87e04f8741053a) (w 0x19e425f80e50e9d 0x1d0408181731732 0x1d342598143013e 0x4ae300812a81cb)) (q (w 0x10e443882d50435 0x7d40df80ad0cf2 0x27c3a0888b0aa6 0x1c220b9c02103a6) (w 0x56c2be87450872 0xa2632484b3013e 0x4ac33c8bff0e9d 0x154c0df80db015a)))) (q (q (q (w 0xa243a480351116 0x1d0410f874d02e6 0x4ae0108143013e 0x5ce33c81bf0395) (w 0x1d045ff835914f6 0x1d0214bc021013e 0x92a13fc09f04fe 0x194c3a2879b05de)) (q (w 0x8404f80bf0872 0xa9c5cc8708854f 0x1d3414b874f04fe 0xaec0958143043e) (w 0x1d2404f8741053a 0x22cc22186b484ff 0xb5437f860b0246 0x1d2449d87530f36))) (q (q (w 0x1d3413f8a8300fe 0xa7415d812b043e 0xf5a095c09f0e82 0x3ac53f84a30d26) (w 0x2e643a7855d06b2 0x1bc43bc40eb8a3e 0x10cc43e85ed0692 0x1d5c5678461085a)) (q (w 0xd8c07580110ac2 0x392075cb9906d2 0x193c3608021037a 0x1d145dd88430576) (w 0x10415e846d08c2 0x27c3a0829d082e 0x29ec010817281cb 0x15841ac894b102e)))))) (q (q (q (q (q (w 0x3ac39280e50eae 0xd8c3a78103082e 0x27c3a083691732 0x2b1c290860681cb) (w 0x7642af860d11be 0x30c59a8b8c81d7 0x4ac03e872506b2 0x22cc219832b0c92)) (q (w 0xda41b1810308c2 0x1d5c0ec88170042 0xa742af82bb01d6 0x2e643a780e50ea6) (w 0x8a203ec09f0e82 0x3ae01087970186 0x18440758b3d0cf1 0x76403e879b158e))) (q (q (w 0xa7440b82bb0042 0x27c3a080e50ea6 0x2a1a03ec103082e 0x203405140e581c6) (w 0x11cc31740a38c26 0x16541cb40eb8bd2 0x1e6a0b9c3710c56 0xbbc3a1427f8c26)) (q (w 0x87e10f874c852f 0x1aea153c0dd0291 0x24423442a988be 0x154c18b831904b6) (w 0x96e04f87411116 0x1cc42908b7106f5 0x163c2ca82bb131a 0xa74160c60d11be)))) (q (q (q (w 0xc2e04f874105a3 0x4cc36081bd0ca5 0x32405f872512ca 0xd0c3a4807d0e12) (w 0x12245e58349069a 0x26340e980210e86 0x205c2c682bb04ce 0xa74185875311be)) (q (w 0xa5a133c09f0e82 0x1d141338757112e 0x1c2214bc48904b6 0xa5c03e812b1692) (w 0x1d5c12d87450c96 0x1d043a4881704ce 0x92c208407d813e 0x1c9424582ef0512))) (q (q (w 0x2ab438480c9017e 0x1d4c5ba88710ae6 0x99c3ab825b0e8a 0xaec0e982bd00fa) (w 0x4ae04f8741053a 0x15b43f4883d0a75 0x74c03e812b0686 0x27c3a0829d0576)) (q (w 0x27e43887bc80fb 0x11aa03ec07d043d 0x4ae21884330816 0x6c210fc0410e35) (w 0xfcc17541b183ce 0x96e0ce88068497 0x1784133c1db0575 0xa2632e862d04be))))) (q (q (q (q (w 0x34a14bc4530cf9 0x16642c8855f065e 0x1c64229871a81a7 0xc2e229884485d7) (w 0x110420280e107b1 0x432070c3590df2 0x24e01f83750126 0xa5a086c95914e1)) (q (w 0x9ac08b42978816 0xbca11bc313046e 0x1f2135c3eb0b42 0x1284261428f851e) (w 0x8242e540c18182 0x200c03e42038406 0x6460c8807c85e7 0xb8c288849b17bd))) (q (q (w 0x62189ca81061f 0x13241cb43358cca 0x14241ca8a7f0b92 0xd1e18b827b1516) (w 0xd461cf83a90971 0x4921a9c3590f21 0x1ec0508355915e 0xb941b5c3fb113a)) (q (w 0x7b403e42e58bb2 0x3400a832483db 0xd8c0914381802e 0x48e2b483c105be) (w 0x7e1ba801f06dd 0xcd21c1c56f1101 0x212403e433587e6 0xe262d3807c870f)))) (q (q (q (w 0x25d20a2c14505b5 0x6042a440e981d2 0x18ec1718319068e 0x128c38941818c1a) (w 0x299a16dca950392 0x18dc01a871b05d6 0x2a541c181c905b6 0x105c38f83d70e42)) (q (w 0xeec2c6807d0c1a 0x237c26786d711be 0x604306862f0926 0x183457285548303) (w 0x6042a4863a85b7 0xc6a0c0c60d05b6 0x183420a869103a2 0x131c0c041d185b6))) (q (q (w 0xfc403e41818c1a 0xe2e2d287f685d7 0xe21cec3591271 0x14621c7c38f08b2) (w 0x134c27e425984b2 0xee60c0870e873f 0x3e4395857d0f11 0xf46211807c8797)) (q (w 0xf6638380e30e6d 0x114c30084d90895 0x4c3ad43e58816 0xfae131888a87cf) (w 0x1f2115c22b00f9 0xfd61f783f18f86 0x19d40ea81db0fa1 0xa221fbc2bb1056))))))) (q (q (q (q (q (q (w 0x75405f87630b92 0xa7415d8a81057a 0x255c00e804287ff 0x7606786a1092e) (w 0x2272021c29f07ed 0xa6410143f783ea 0x101615086868407 0x104e2cd825f04c9)) (q (w 0x105654283570115 0x1f2145c28b00f9 0x7ac03e41e583ca 0x10662d4807c83d7) (w 0x1f220ec5a100f9 0x93403e425584aa 0x196032807c849b 0x1f2033c06700f9))) (q (q (w 0x93c03e425184a2 0x1ae11f806a849f 0x1f2116c22d00f9 0x8fc2d6406380c6) (w 0x8be117807c8847 0x1b2118c23100f9 0x16c03e406d847e 0x17602e807c80b7)) (q (w 0x1f221cc84100f9 0xc3403e444192e6 0x2d605a807c861b 0x1f2221c98900f9) (w 0xa0403e444f9206 0x11a63ae807c8503 0x8e2146c28d00f9 0x221403e4239847e)))) (q (q (q (w 0x131e524807c8933 0x1f20f4c1e900f9 0x2c03e40298052 0x13262df807c8017) (w 0x1f2148c29100f9 0x209403e44cf8b56 0x1426597807c89df 0x1f2287ca9500f9)) (q (w 0x168c03e45018a02 0x14765c2807c8a23 0x1f2296c7af00f9 0xfa403e4047808e) (w 0x14fe43c807c87d3 0x1f22a1c23f1335 0xf6c03e45498ff6 0x156e368807c87b7))) (q (q (w 0x1f22bcc5c700f9 0x72403e457d8b8a 0x1116222807c8393 0x208a09ec13d00f9) (w 0x1f1c03e457f847e 0x16465ac807c8b03 0x1f2026c04d00f9 0x1d5403e41f183e2)) (q (w 0x13ae275807c8b33 0x1f22d0c7c100f9 0x29403e4085810a 0x8de11f8236814b) (w 0x1f210bc21700f9 0xe0c03e423f84d6 0xf141e4842a80fb 0x6ee0dd859084d7))))) (q (q (q (q (w 0x341c1c3ab0e21 0x1a412743ab802a 0x1d9406e870a80d3 0x8bc2c543c58eb6) (w 0x5c1d5422f8a36 0x8f40cb85448757 0x11f436c8679040a 0xa84058880b0cbe)) (q (w 0xb0c15d8595004a 0x25ac4a5889f10d6 0x962ac8ac70a0e 0xc6455980911541) (w 0x202c34f80b1862e 0x8160f085070ab2 0x2c62ac85070161 0x1af2059c0b30ce1))) (q (q (w 0x38c4ae423d8af6 0xd561aa82208857 0x14ca204c40906f5 0x4c3b3451b805e) (w 0x14f62cb853c8b23 0x2c0a073c0e70591 0x4ec5b945a38712 0x4ee5e482b50f4e)) (q (w 0x5522d3c8330ba9 0x2ca413245a9826a 0xa7439e44838906 0x300c24145ab862a) (w 0xaac2cc45ad97f6 0x1542155c7ed021a 0x23ac58c80390b4a 0xd0c4a282a90d72)))) (q (q (q (w 0x154622f83f30ada 0x872200c2990801 0xec145838d0466 0xb0c08781d303ba) (w 0x1e62119c8170ede 0x1cfc0ad838d8632 0x117c1f982330192 0x151a0adc5510fda)) (q (w 0xa2c356835b0fca 0x7640f081dd0caa 0x141c5fd819503a6 0x56c21a866b0ab2) (w 0xda42a887ed0ae6 0x1bac3b7415b882e 0x3241554233902e 0xa7c30989a08557))) (q (q (w 0x12cc0d780850f0a 0x193c2c482ab0e7e 0x1eec28f83190f32 0x111404342ab82b6) (w 0x1f740ab805d02ea 0x12cc0d7828f0c9e 0x1e14174876e82eb 0x151e415881706b7)) (q (w 0x1fb40ba873f0192 0x2d5a0bac38d0556 0xb0c0e9810f0076 0x1e6415587ed052a) (w 0x3dc176410f8632 0x43c064873f0966 0x1082087c3190f32 0x13fc2cf83f90b7a)))))) (q (q (q (q (q (w 0x15bc32784e3169e 0x21c02b81fe85db 0x1e1c36783f903ce 0x10c41768481026a) (w 0x6bc14a864f0282 0x12cc07b856f15ba 0x14540f386cc8283 0x504098812d0d9e)) (q (w 0x2c92096c56f15ba 0x7d4215413187da 0x14c432d821d0ede 0x11fc2cf8431006e) (w 0x13fc2ed85d90d16 0x1ec03c83f9012e 0x1f8c096815500d6 0x12cc0d78add01ee))) (q (q (w 0x4c408180c90e7e 0xaf432782950ade 0x1e640878785053e 0xaac3f681750632) (w 0x33c119406b82b6 0x1ac3ed80dd0f32 0x97c209841080d7 0x1aa04bc2891516)) (q (w 0x23c2ea410f9052 0x268c146824d07f6 0x7b41c484c90692 0x23e2b782950a02) (w 0x23c545825f0d49 0x1fb428787bb07c6 0x206424d83790b1e 0x2143c28805112e)))) (q (q (q (w 0x1e641d28a81012e 0x1cfc3ed8bfb021e 0x1ae0358abf003a 0x32416181d31345) (w 0x1f6c25986b70e7e 0x10943ed40f981f2 0x3e4087c0dd030e 0x33c2a340f980d6)) (q (w 0x154a096c0dd0f32 0x5060358817020a 0x128c1b9810703ad 0xd8c376855d06b2) (w 0x60c0c787bb0fc6 0x56e19580f7020f 0x3e40ad8ae90a6d 0x1ac09687db0aa2))) (q (q (w 0x56e0a0876f0ade 0x114c218832b020d 0x56c0f38327085a 0x154407c856f15ba) (w 0x5043b7812d0fb6 0x3e603581870e7e 0xa543f581150405 0x5043b780f90f32)) (q (w 0x40c09687db0aa2 0xb24082823281f3 0x1bac3b7829d00d6 0x1e1455d8436820f) (w 0x61c087873f0b0a 0x1ac0bf81070f32 0x1e1207cc0f90fda 0x120c042848b1032))))) (q (q (q (q (w 0x64c3cc8bfb1576 0x1ac07c81890e7e 0x43e287808e820f 0x43c02183ff06b5) (w 0x64c3cc8b150fb6 0x1ac07c81890e7e 0x1ea2035c1070fda 0x202c31d83790c62)) (q (w 0x194a07cc3b106f6 0x1cfa083c1c30986 0x43e0da8a990bfe 0x43c38382f10611) (w 0x740d1411587e2 0x5fc0878707022a 0x9a2087c62707e2 0x2e6c40b81158426))) (q (q (w 0x123c25088d7053a 0xbfc39f412d8c52 0x43c3958417181a 0x452096c12d0e4e) (w 0xa7c15e80c701ae 0x1ca4063c48f0942 0x45619c8629025a 0x5a4250860f00b1)) (q (w 0x264c319862d144a 0x4543978b9d143e 0x43c3958417181a 0x78c0df82c680b3) (w 0x122c34682bd01ae 0x2e6c31984a104ca 0x18b42f082bb0c4e 0x14402c412d822a)))) (q (q (q (w 0xbec0098af10cca 0x1ca40968727055a 0x3034610873f100a 0x3743838417022a) (w 0x1db2028c10f0e56 0x90c39b40598516 0x4561b282df0e7e 0x7600e817f0169)) (q (w 0xfe440287e10e51 0x160403f85d90b1a 0x189c39f86490516 0x43c3958c0d0dce) (w 0x146028841705aa 0x1540d9877f0ff1 0x102c276410f830a 0x45608a8726825b))) (q (q (w 0x263430684710c6d 0x1ca42be81d10ac6 0x144009870705b2 0x15342d7884d0e7e) (w 0xb54395846d0e4e 0x18dc26585628283 0x56e3068051145a 0x15ac39482d90e0d)) (q (w 0xd8c0ad81e50afa 0x15342d78141086a 0x1cfc23687270e0a 0xebc39582d5109a) (w 0x51616c81448283 0x4520adc3890acd 0xa2c10d41158532 0x5a60e9820905aa)))))))) (q (q (q (q (q (q (q (w 0x5a60b482730e4d 0x16342fe81f1064d 0x23343168489016e 0xf415d829b0bc2) (w 0x4540a080510e6a 0x5d60b488190e52 0x202c1e6848307d9 0x1ccc00d834b00ca)) (q (w 0x14439a840d064e 0x18b42c688cd0912 0x1bdc27240658bc2 0xa2c5b282cd08be) (w 0xcac553855f0e5e 0x1634032842d0862 0x1c9c31684890af2 0xaec4a585e1119a))) (q (q (w 0x1ca40a080510e6a 0x5d439d81691032 0x159c207851a80cb 0xf405b85fd0022) (w 0x18b439d84890b1a 0x14439a8abb119a 0xa6c40c8729022a 0x1ca208ac2bb0bc2)) (q (w 0x74c36686750472 0x23e437080ab0cc2 0xf402887350022 0x7540ed81dd0e76) (w 0x1960328141022a 0x9e42a08495068d 0x240434186f4822b 0x60c0b081630e0e)))) (q (q (q (w 0x1cd42368727022a 0x506395805100ca 0xd020b0c3190e55 0xc5a0b1c4bd092a) (w 0x50639581610282 0x5060a083130e55 0x28e41ea83b316c1 0x4ec0fb84c482c3)) (q (w 0x90405587290ca6 0x842fb85150652 0x252c40b8535069a 0xe242b7850100fa) (w 0x14439a851f00ca 0x5a60a081ed0e56 0x3ec39b8b9d0315 0x1cd428f813b01b6))) (q (q (w 0x4ee397855d00a2 0x6fc5758b5b0e6d 0x514010873f0ca6 0x4ec394882b1032) (w 0x1454194846f0156 0x2d3c1a685050bee 0x1cbc01a807d0a6a 0xe242b789a30a02)) (q (w 0x1cd428f80650a1e 0x5040f6872b00a2 0x146209dc1690e4e 0x2e7421f41418306) (w 0x25d4238872082d3 0x5d646f860d0c72 0x19415e82050585 0x61e395813b0e76))))) (q (q (q (q (w 0x1be421984530e6d 0xae443581950656 0x122423884730bd2 0x14439a86110c5e) (w 0x1cec03285070ab2 0x920c4c1870276 0xe5c4c686a30162 0x194028859507aa)) (q (w 0x4ec39d872b158e 0xedc1ea418b8312 0x6240c585270c66 0x194283855900a2) (w 0x62609d873b158e 0xda422b81690e6d 0xcdc2ef80ad0866 0x149c316848b0656))) (q (q (w 0x14439a852902ee 0x61c03285070ab2 0x5a609d873b158e 0x1e6c0c3c7310329) (w 0x14424481690c52 0x2a0424180650ab2 0x1cec2d687071652 0x2c415d41698276)) (q (w 0xe5c3518169119a 0x2b1c0c48a811652 0x4ec39d80650e56 0x2c62c6824c80cb) (w 0x25a09dc00700c9 0x1c1c0b4cbfb0f1a 0x1c1a09dca810276 0x1cd41ff894b0d02)))) (q (q (q (w 0x4ee09d872700a2 0x2e7400f83e1001d 0x1cfc32585610aba 0x1cbc28f806500a2) (w 0x1aa44ea843506c6 0x2a042c6859b06f6 0xe1200fc13b1516 0x1b742b08aeb10b6)) (q (w 0x1cfc2ee849b0736 0x7c46f862d0c66 0x10d409d872f06c6 0x1cfa00fca8b1502) (w 0x201446f872905de 0xbbc032413b80ca 0x76c0ea8b788313 0x20644da882b0086))) (q (q (w 0x62e02881890e52 0x102c33788b70e0d 0x263424480510e6a 0x7c39b818b0e7e) (w 0xd0c22a842e803f 0x7c1c48a6e8317 0x7c0f680510e6a 0x75e00f81ec8367)) (q (w 0x78c11e868d0821 0x20143098003015e 0x15dc1e941e38042 0x6fc0e585450166) (w 0x78c10986530bd2 0xa7c54080210776 0x20ac40c8805112e 0x1574394861300a2)))))) (q (q (q (q (q (w 0x1cbc00f851f0392 0x2ce00f83890366 0x14d404d864b0b4d 0x14042b786d3070e) (w 0x8ac04dc28f04aa 0x2cc14781d7049a 0x7c1c4801f00ca 0xf540938660803f)) (q (w 0x19d44da81db03aa 0x1c1a059c819112e 0x49e0328bfb0676 0x19417789750e7d) (w 0x1ca41ea84710367 0x7c2cd85930166 0x99c20941c980a2 0x49c0e4862f119a))) (q (q (w 0x164c32780b30e52 0x7c03280510b36 0x111404d40b38276 0x193c147838903da) (w 0x7e032801f0166 0x271a04dc2f500c9 0xf941ec40b388c2 0xa9416480db0166)) (q (w 0xbdc3ec87290346 0x1cd404d872705de 0x120a04dc06500a2 0x2064309862d0e62) (w 0x1cec0c487290167 0xb0204dc09b003e 0x26c39f8127853e 0x1cea09dc01f0e76)))) (q (q (q (w 0x18e41f5801f090a 0x1cfc0d98b550c1a 0x22417487270136 0x4ec39480650f72) (w 0x114c0db87aa803f 0x90c39b801f0c9e 0x1ee40d98727097e 0x194028873505d2)) (q (w 0x26c39f813b0e52 0xfe403f85d8803f 0x7a028c5570ab2 0x32400f4065835e) (w 0x26e03587228113 0x139a09dc76f000e 0x199408f8119009e 0x6a41be87ba823f))) (q (q (w 0x626143801f09d2 0x10b409c86170fe5 0x1f6c2c6846112aa 0x18bc24480c70c5a) (w 0x10d43dd83630dda 0x6243f68613013a 0x2763b780070f32 0x1f6c0d489a5003d)) (q (w 0x1fb404e861506fa 0x2763b7829f0312 0x7a063c2fb023d 0x118406341898966) (w 0x31c32b87da818f 0x1c3cc809d0f0a 0x6a41be409d8ede 0x6be14380c7803e))))) (q (q (q (q (w 0x1b3a04ec09d0135 0x2aec3c2804d089e 0x1fb4143801f10e6 0x27402a861510de) (w 0x1363b7806b0e46 0x11040228429008d 0x1efc36781a500ba 0x2aec3c2844f1182)) (q (w 0x1dbc02687bb04fe 0x6ce0358723013a 0x15bc0158add0d9d 0x1fb437681390ede) (w 0x13421a83630366 0x1dbc03587230026 0x7a026c13b0f32 0x4ec3cc804d103e))) (q (q (w 0x1b9c3ed404d813a 0x1a2026c09d009a 0x23c1c484cf025e 0x7d412e80970992) (w 0x209c111821b009e 0x8454082c5052a 0x74c2b78c23057a 0x1b9c3ed829d0576)) (q (w 0x174a034c7ed009a 0xe2426783e90f4a 0x268c2b784c90516 0x1a43cc84e5061e) (w 0x1b9c2b787db1846 0x1fb454082bb03a6 0x132034c04d053a 0x2b14042406b88da)))) (q (q (q (w 0x1eec13f855f0f0a 0x1ac3cc81a700ea 0xa1c00f86e70fb6 0xb7c087406980d2) (w 0x1344fb811880d7 0x1adc43e8b18810b 0x195c09887db1346 0x2d043ed408f8ade)) (q (w 0x1e1421b84890966 0xa1c5098241003e 0xfd43cc409d809a 0x21423087db00de) (w 0x216034804d053a 0x23a087c1e703fd 0x195c3ed8461149e 0x1e6441782870fda))) (q (q (w 0x6a40da81a1003e 0x216034804d010a 0xd0c482840f1495 0x46603481ae811f) (w 0x1eec327809d0f31 0xa1c00f81a90232 0x2eba04ec08500d2 0x46623084b31346)) (q (w 0x1fb408c806f0fb5 0x2143278799013a 0xa7415d81d300d2 0x1adc494406f809a) (w 0x118411389a30b1a 0x7c4e180c30fb6 0x205c0e9802100de 0x1a4026829d0576))))))) (q (q (q (q (q (q (w 0x26c04e87ed0ade 0x1a6193842c809b 0x12037c1a9003d 0x23cc3e540058af6) (w 0x160c16f836100d6 0x1ae22e80550ae6 0x132042c1dd0a79 0xfcc10a409b8fe2)) (q (w 0x31606980c4813b 0x149a069c40b0315 0x14740dd4119866e 0x4ee0f5852c8273) (w 0x1e3a0c5c2d5022d 0x59c3c741a18c4e 0x6a618689a682cf 0x541d583250061))) (q (q (w 0x1f5a006c017001a 0x3ca0d7c795054e 0xd8a0d9c66508b6 0x1bbc3c181b585be) (w 0xfb4038820c8377 0x5b407b810080e3 0x5b61f985d88203 0x7261fc81ad0a05)) (q (w 0x75e064818901ed 0x1d7a0f1c4b111fd 0x12bc00f41f18fd6 0x80e39088de83ff) (w 0x2f210ac80d0acd 0x53e07d840b029e 0x22220aec15d003d 0x922113c40d08c2)))) (q (q (q (w 0x17fc0264233852a 0x26342448b988473 0x10454c87df0fae 0x1dac14a8a970c9e) (w 0x8ca11ec239000e 0x8e411e801f159e 0x90e3098780847b 0xf52124c4d90099)) (q (w 0x18b42ca852116e2 0x8a212fcac70c5e 0x1efc3af426783b2 0x2740288ab90eea) (w 0x157c2ac88090c92 0x18cc1ea83b70a4e 0x1834308804d04ce 0xaec0e2825f0bba))) (q (q (w 0x2fec0a1858501ba 0x1602028cac71576 0x163455d8649040a 0x13204ec5e10c5a) (w 0x8a4238809d12ea 0x2b1c55d8bfb03c2 0x178431688cd0542 0x8fc2bc8330813b)) (q (w 0x20242eb83ed0756 0x94324836500fe 0x11bc2388975009a 0x27416180c907aa) (w 0x2334316858d0b2a 0x2aec06e81030bc2 0x1440444025958e 0x962d68025057a))))) (q (q (q (q (w 0xe043da85f703c5 0xfcc2b6894511d6 0x146154845f0686 0x72c1af832b1795) (w 0x19640e981bf0ace 0x2fc06686af14ee 0x45418b409d8712 0x155402641158306)) (q (w 0x45418c41cb8ac2 0x78e1cc859c822b 0x1b5431683bb0952 0x29dc2f088cd0d86) (w 0x81601280dd0576 0x3c20f1c39303c5 0x177c21e87b30aba 0x18ba078c3bb0c5e))) (q (q (w 0x134407882650952 0x1b5436586c303c6 0x1ecc2ae837681e3 0x13441db83b3087a) (w 0x18cc2ef861104ca 0x152c16d80f10c5a 0x60c01280dd0d96 0x1dd4277875e81e3)) (q (w 0xf541d9809d813a 0x18cc40286110c1e 0x7c25980dd0c5a 0x78e02883890192) (w 0xeec1da88970139 0x2761c480c9003e 0x1d7c1c88b6b0e29 0x12a42f1805d0d8a)))) (q (q (q (w 0x2d3c31789710b52 0x12cc1bc85750c1e 0x6fc4ae81c3003e 0x19640de834d064e) (w 0x8a430880ea8453 0x25741c181e3013a 0x6f40df81c3069a 0xae407886590a02)) (q (w 0x4540e5820503a6 0x63c0c18109020a 0x12cc1b1831902fe 0x374081805103ae) (w 0x32400f80bf019a 0x3ae324804c813b 0xc543bd8167028a 0x3d611880f481e3))) (q (q (w 0x9ec009868912e9 0x18bc1dd82db0b26 0xc5c0ba860d0c5a 0x60428f860d0c5e) (w 0x60c0b141058ed2 0x18bc18c8175125a 0x63c18c41098c1a 0x20a4082851f0212)) (q (w 0x522082c2db020a 0x41608287d7004a 0x1ba208ac0250fad 0x1e402784990a7e) (w 0xd9410487e7079e 0x526527822280f3 0x41402680790ed1 0x7a03cc1150e32)))))) (q (q (q (q (q (w 0x9043bd84eb08fa 0x1ec20b1c105009a 0x258449e801f0522 0x1dec0b386490c26) (w 0xf3c17f8af103ea 0x1d9430180130562 0x414026831502c6 0x5e418641638ab2)) (q (w 0x7941578201173e 0x2bac3d841678c06 0x7ac10c80a503ea 0x4c0b386e90092) (w 0x4920b3c28b0a0e 0x1240f5821904e2 0x6ca092c28b0dd2 0x1fd20bac01f103e))) (q (q (w 0x13c3f041798016 0x60e49e81f50432 0x60c3e9830102e9 0x1ec40bc801f05ae) (w 0xa2c09281e5014a 0x1340b181670eca 0x45438c8079020a 0x25ac3eb40798fae)) (q (w 0x22841b1411580f2 0x10d408a82090dee 0x1c6208ac105009a 0x13408a80130afe) (w 0x1f5a08ac079020a 0x4543b280791426 0x24ec380852a80f3 0x1e401e8105009a)))) (q (q (q (w 0x11b417f8764822b 0x3c6082804d01e2 0x132092cabf0e31 0x59e082816385fe) (w 0x119c00f88a50089 0x10d401c80a7103e 0x13457883050026 0x1e408a80f1020a)) (q (w 0x8040f3836c808b 0x29e578804f0c06 0x3b440f8bb1003d 0x2bc402280a70dd2) (w 0x3c4082804d00f2 0x173c1868218808b 0x46c55b8a7b059e 0xaf43d8846706b2))) (q (q (w 0x6c0f78049011a 0xa6c15882af0dd2 0x4c21a80450bf2 0x1dec078811500f2) (w 0x20a4078401b82ce 0x93a00dc01b0e32 0x6c3b44045825e 0x1ed203cc6e70037)) (q (w 0xfb456f40a78746 0x34406185b881e3 0x45615a8138820b 0x18c1ed813b04b5) (w 0x1e0400581150db6 0x46c16c804c8237 0x7c06e801b0966 0x142436d411b925a))))) (q (q (q (q (w 0x2c46f81150b1a 0xe9c18d878104ee 0x37400d811b0326 0x94026892d003e) (w 0xf6c180825a8237 0x12cc00581150db6 0x1b1a005c0dd0036 0x11d425481290d0a)) (q (w 0x194c1dd81c105ba 0x206444b8805019a 0x184c14f89f11056 0x20a45fd800b0f02) (w 0x7c06e811b004a 0x136c225400b925a 0x2a08ac60901fa 0x7243f0411b8cda))) (q (q (w 0x9e413d81088253 0x4a2084c00b062e 0x1e04084804d1412 0x37400d84b30236) (w 0x1daa084c92d003e 0x46c3c082ff0622 0x37400d84530fbe 0xb6c10841098212)) (q (w 0x2c24a8109009a 0x2612005c0251052 0x9624484b30112 0x94005845f0f89) (w 0x132044c0dd0036 0x1acc105410989aa 0x8d4519858b03ea 0xd3459c8557064e)))) (q (q (q (w 0x10b443e85350692 0x2c5dc88b30866 0x179406e801b004a 0xb0c0e9882b0eea) (w 0x163404488170ebe 0x46e15e85e10c5a 0x4a62fb84270a71 0x1e843d389b311d1)) (q (w 0x17ac28a8b730646 0x2dc2188851069a 0x1dd42f3829b004a 0x22422987b31056) (w 0x18b42c6811b0252 0xb0c0e982bd0bc2 0x27406e801b0016 0x9606e801b0016))) (q (q (w 0x2acc18c818f0281 0x157431685e5048a 0x178416181d3042a 0x6c005809d057a) (w 0x20a418b802501ba 0x9612d801e8017 0x4c376843506c5 0x23e573808e8113)) (q (w 0x6a04ec01b0f1d 0xa9c00d40b7981a 0x4a60f784c08237 0xa0a03ec38900f9) (w 0x16c0234139800e 0x4ee14583e8808f 0xaa0a0c29503f5 0xacc09e402b8ade))))))))) (q (q (q (q (q (q (q (q (w 0x3d631280f4827b 0x18e20b3c2af1119 0x119419a41758c1a 0x53e158814e82f3) (w 0x5da0c1c4750939 0x115442541778a0e 0x64e311804c831f 0x1320d9c6030099)) (q (w 0x187c02641bd8c02 0x70e310804c837f 0x1320e4c3650099 0x191402641cb8c96) (w 0x1fe03f804c83c7 0x1320f5c5bb0099 0xbd402641fb8b86 0x816177804c8403))) (q (q (w 0x132105c3c30099 0xc1c026421189be 0x866182804c842b 0x132111c2f70099) (w 0xc0c026422985f2 0x8fe180804c846b 0x132122c64d0099 0x191c026425b89ba)) (q (w 0xde31a8036809b 0x1392132c63509c1 0x4cc00f42678c6a 0x4d609a801e8267) (w 0x7a09bc137003d 0x19c00f4269896e 0x69e0d3801e80cf 0x7a0d2c1a5003d)))) (q (q (q (w 0x18c00f41ab8356 0x17602e801e80c7 0x7a0cdc19b003d 0x12b400f41998332) (w 0x9ce25a801e84e3 0x7a0d6c1ad003d 0x55c00f419d833a 0x5560aa801e82af)) (q (w 0x1b200fc153003d 0x50c0dc406d8286 0x3ac03f85d08287 0x117c2c4878882a7) (w 0x16bc1c287908373 0x16bc1ce807e84ef 0x9ee20e85a084f3 0x1c5a141c82f1521))) (q (q (w 0xa1e417857301e2 0xa1c02980f1071d 0x15cc1f98087105e 0x6b413884fe850f) (w 0xa360ce80868513 0x1d82148c25b010d 0x4bc11a8087061a 0x9b60c982e704da)) (q (w 0xaec06b82a10b71 0x4dc0ab40d78586 0xa9e11686fa854b 0x992154c1330df5) (w 0xaae226826582f6 0x8b409e813705cd 0xab60c48432827b 0xd72157c1ff10f9))))) (q (q (q (q (w 0x67418642b5830a 0x57215cc5db09fe 0x1740aa42c180ba 0x9240c787ee859b) (w 0x63e2058453037a 0x2fc2167c07f1219 0x69c19042d7830a 0x4b4132864085b3)) (q (w 0x73e1d781ce825b 0x202089c17b0225 0x70c0df817b8702 0x26ea132c1c90be2) (w 0x82410d42db8756 0x7240bd42ed85aa 0x5ee07582650136 0x15cc1f9864f10bd))) (q (q (w 0x8a4111808685df 0xdc1aa804f0447 0x68c1e8422984ea 0x9240de830a85e3) (w 0x9240de804c85eb 0x1d94500871885ef 0x6e06e801a85f3 0x6d42b440dd8302)) (q (w 0x17520c0c2d5121a 0x6d641e85d309ee 0x57217fc13302ad 0x11b43b54301812a) (w 0xab618082ac8607 0x20d446a809104b1 0x186418c831702be 0x2f040ae4091853e)))) (q (q (q (w 0xc06031815c84b3 0xf241df80a904a9 0xbdc1b1405b80b6 0x2c3c840a98102) (w 0xc1e120876a860b 0x44608881a51105 0xe542ca8b4502e5 0xc2626684cb0d12)) (q (w 0xc2e229895b0615 0x49c55d85790ee1 0x10043ac430f8f2a 0x226407a809108da) (w 0x24646f858d0782 0xc3c04884010605 0xc4c07383468123 0x39e005829d05c6))) (q (q (w 0xeec16e847507ad 0xa7c4028613044a 0x10743c0858b112e 0x1dc1e085750af2) (w 0xbdc07387de80ef 0x3ac33b87810326 0x47a073c07f0626 0x39c3b580f58432)) (q (w 0x189c3eb831308c2 0x21a073c00b0e3e 0x96c08fcb7705d6 0x1dc026809b0432) (w 0x1c7c1b380eb0532 0x174043404d8016 0x1362aa804c80ef 0x26c11a823f023d)))))) (q (q (q (q (q (w 0x3ac3c081930af2 0x1343b585550cee 0x222c26b8316809b 0x47e0db89a88137) (w 0x1faa0dbc1ab010d 0x88a112c2f30356 0xb8e03f85d907f2 0x1e52071c0e30595)) (q (w 0x18c36d42cb8c9e 0x9a4033815c85e7 0x78e0f184fe80cf 0x1e52159c2b30279) (w 0x1e54032830f8a92 0x88c42982cc862f 0x1e5218cc613053e 0x1184156431b87e2))) (q (q (w 0xa5c3ef42ad8312 0x101c156871f0622 0xc6c3eb81890632 0x1e5403283170f02) (w 0xa5c3e7876a852f 0x58c18142978f2a 0x6a218bc315035e 0x864043805d07f2)) (q (w 0x1e04120876b042a 0x2c38f806f062e 0xbca0d4c315035e 0x8560ab815d0266) (w 0x852179c1a9052d 0x9043c0413d827a 0x11845268955027a 0x1c7c03782f30312)))) (q (q (q (w 0x55210ac2970016 0x21c02e80a11232 0x5f403781090432 0x140c10a876b172a) (w 0x4f43c084fd097e 0x6242308a4d12aa 0x2c38f806f05e6 0x5f616580a1852e)) (q (w 0x11844aa8a4d0279 0x6a60d4817c827b 0x1bc0d481890279 0x4f60be800b0e3e) (w 0x1e040a28a090141 0x2c2050c17d027a 0x18c44a6822b03a6 0x1c7c0ac8281010e))) (q (q (w 0xc3c0d381ab0336 0x2843ca87d7092e 0x2c412387808163 0x1e540e587d70142) (w 0x16c11683508163 0x4dc09984b90886 0x7e02e815d003e 0x2843eb8a990161)) (q (w 0x2c6102879480b7 0x1209ec23d0f29 0x214c0ab40058382 0x184c14f862f0912) (w 0x2c605881458f02 0x2c40acc1ab0445 0x1416e40b18f2a 0x98446f81570242))))) (q (q (q (q (w 0xaf424480bf019a 0x4f438f82bb131a 0x18341878781053e 0x6ac3dc40058162) (w 0x163ca8005019b 0xaf434c82250ed5 0x143c0829f0576 0x1ee2002c0b10f2a)) (q (w 0x8c420e825100ba 0x4f61478b770243 0x19c09e81ff0549 0x1e5418e805b0f2a) (w 0x4f60a2805b800a 0xbb443f86df0a89 0x1dac0cb81070e42 0x8434c80bf100a))) (q (q (w 0xaf454081d30936 0x21c12b82bb0c5e 0xc7c0d5819b0e3e 0x1e0414f813d034e) (w 0x1e54050800500b6 0xc0c002c0b10c1a 0x8fc043405b82c6 0x41e0d281990163)) (q (w 0xf5a09ecb8b0fbd 0xbb440287b70922 0x74c24d828b00ea 0x1c7c40c862f1502) (w 0x1e0418386130016 0x14050807900b6 0x28403c8307027a 0x1e04002800b0e3e)))) (q (q (q (w 0x864183413d80b6 0x664043805b0f02 0x2c38f813d034a 0x2a04101405b800a) (w 0x4f630681fd0c5e 0x16c236876b0026 0x14005871f0142 0xb5412282e2800b)) (q (w 0x11b43ca405b852a 0xc82050c76b047a 0x51603282950c9e 0x28438f800b0f2a) (w 0x2841ff871e82fb 0x2860be876b000a 0x1f5c0bec6270009 0x1c7c23080f4832f))) (q (q (w 0x8043ca81970016 0x23bc3ca41978142 0x76c0ea81828333 0x20ac40c89b514f6) (w 0x150c14f861302be 0x1edc1ac81630f02 0x2a2c073819900ea 0x1e54005871f0026)) (q (w 0x1f5c0cb80a1000a 0x39e050820102fa 0x1c120afc66f0e3d 0x22cc1b187b701d2) (w 0x4c230843500ea 0x105c0c4871f00de 0x143ca81af0016 0x1bac07380a1058a))))))) (q (q (q (q (q (q (w 0x74400240e98142 0x57a0bec0e901ce 0x3a40be8795000e 0x16050800501ce) (w 0x5e2026c07f0099 0x19fc11140a184b6 0x35438f87d708c2 0x205c3ca80050192)) (q (w 0x96c27f40d588da 0x35606a876a81cf 0xd640b182430a19 0x1edc53f804d0096) (w 0x14005871f0026 0x51c4da404b81aa 0x58c3c085431056 0x12e06a80050096))) (q (q (w 0x12c026c2010f29 0x153c36d404b81aa 0x106c01c834500fe 0x5943eb886f0062) (w 0x4c02a8465086a 0x354002800b0e3e 0x12e06a804d0096 0xf7a026c72102e9)) (q (w 0x2a2c06ac37b0aca 0x129c24988df009a 0x12c002898d1552 0x72c16b82228097) (w 0x12c40f8004809b 0x8f438f40e98f2a 0x3a40258005157e 0x8fc03b815c800b)))) (q (q (q (w 0x8d4043404b846a 0x3a60c982b280ef 0x157c584869d0a4d 0x7ac2d04147865e) (w 0x424139883d001a 0xfcc00c850304b6 0x101c156400d81d6 0x660c4806f01d6)) (q (w 0x5720afcbef0f11 0x8d4043805d035a 0x2820bec23f02f3 0xbac16d40838106) (w 0x7ac17b40a184f6 0x1ffc0a14183837e 0x70c255811309fa 0x114c43a818305b6))) (q (q (w 0x44e124818f0816 0x2e5a0a1c4a714d1 0x29fc56385b9020a 0x50c23b81d903c2) (w 0x51c25089c0820b 0x2a9c08e832f04fa 0x157c19788dd04fa 0xa3427f411d8796)) (q (w 0x7ec4dd81090512 0x1642ec841d0832 0x190c3c4857307e6 0x27459b811d0e1e) (w 0x594075800510e2 0x8241674059813a 0x50e00c8058823b 0x18c023852d00ed))))) (q (q (q (q (w 0x16e405586fb008f 0x784195832d0c22 0x18ac1b881d303b2 0x64c159891514ca) (w 0x5e203bc8050ee2 0x20620a3c18905f6 0x1dc414f861304be 0xc443ad814702f3)) (q (w 0x50c38780f70f22 0x1640c48417000a 0x1fc0b6878880b3 0x3ac2ab85590abe) (w 0x1408280588287 0x51e0fa825c80b3 0x142cb81dd07b9 0x5b4063878882db))) (q (q (w 0x7ac211876c818f 0x106c141882f01e2 0x1542b983f30106 0x1294062878908ca) (w 0x27402c8005018e 0x9e4104890c818b 0x1e241b1855f083e 0x312063c435000a)) (q (w 0x1bc15640c581d6 0x1fc041828281e3 0x284c3ad408387e6 0x3d40b6c059000a) (w 0x302062c0c508c2 0x2c24514852703be 0x157c2cb827d07ba 0x7ac2e840c1865e)))) (q (q (q (w 0x9cc07ac83d1376 0x674141418f84e2 0x65e03f840707e6 0x3d625884ab01e9) (w 0x6660ce825b0875 0x7ec03f82870845 0x20bc141876d03d6 0x15cc1f9818f0332)) (q (w 0x31402c8791018e 0x272063c09d02da 0x63c27c40c18182 0x1e242b983f308b2) (w 0x1406382490182 0x3ac062870f00b2 0x57c44f81968183 0x3042cb818903ba))) (q (q (w 0x306075800500b2 0x16400280850139 0x3d403840858182 0xfcc0a982850846) (w 0x1e242ab81430802 0x6e42c4890b113e 0x165c042816d03ba 0x1660758059000a)) (q (w 0x16e2038c2350161 0x235c56380d703b2 0xce424784a11736 0x2c6002809d010b) (w 0x472042c0850009 0x20a011c3630046 0x41400c408381d6 0x16200cc0b1000a)))))) (q (q (q (q (q (w 0x5f438640c188da 0x7ec2ec40c58312 0xfcc14580eb004a 0x1c4c22f800d0ae6) (w 0x3608280c509d2 0xad42fb826b0845 0x3ac389811708be 0x157c03f82090802)) (q (w 0x6cc562896b0aae 0x64060870b001a 0x2c00280590162 0x12c4106400d80b2) (w 0x1660fd82ee8033 0x341118245023d 0x12e083804a801b 0x1c2058c0b30ee1))) (q (q (w 0x107412880b380ba 0x9a40ff89bb08d2 0xba060c8710096 0x245c4378739115e) (w 0xbe23180550ae6 0x1b9c04e80c10161 0x72062c1050e1e 0x35e04e80c790e2)) (q (w 0x3d6278858d1469 0x21a06bc0d70019 0x8d411f82c707ee 0x41e16a807f0baa) (w 0x174031812f0e95 0x1c208ec255049a 0xa740e2810703f2 0x1dc2c681630eb6)))) (q (q (q (w 0x2a0c10d4077957e 0x3943c8410785aa 0x4dc24384bf0422 0x106420e82db081a) (w 0x242c0e98107023a 0x1d6c1b48abf0326 0x18a43cd40e58206 0x40c24480e48207)) (q (w 0x1c203bc16300ee 0x223c15d405380a6 0x58c3ad8071853a 0x1dc3c4857300a6) (w 0x5243ad407790e2 0x157c3c4805302c6 0x31405880770aae 0x1406280d710e2))) (q (q (w 0x2ea421e4053801a 0x11b406c80ad0b22 0x126c60e837b0cf6 0xaf42ef890b03c2) (w 0x115c563862d0bc2 0x2424293832b0e72 0x1de3cb84170c66 0x2ac19580470e21)) (q (w 0x74c0f085b90a4e 0x7645638b291212 0x1c340748c1d1216 0x11e03b8797100a) (w 0x95203bca470135 0xd64176409b8166 0x2e3404d87590026 0x1dc241828b0cd2))))) (q (q (q (q (w 0xaec19981d30a4a 0x225c31788cd0bba 0x11c0818b010b1a 0x74c04d4077903e) (w 0x163413f85f50e1a 0x11c03b8595103e 0x183c08c40478516 0x78424d848d0bba)) (q (w 0x105c48586330c5a 0x296052877480ef 0x233415d81d30136 0x1dc2c6828b112e) (w 0x18a40c38482815b 0x41403b8417015a 0x26c38640ad808e 0x74c24187310c26))) (q (q (w 0x41420b858d032a 0xa2c0238077015a 0x12c052404780f2 0x12242f082bb03a6) (w 0x1de40286330c5a 0x8a04dc04b0eb1 0x122404d802f1222 0xaec40c829b119a)) (q (w 0xa2c03b85231296 0x3d43cb402f8abe 0x63424f807f0516 0xbe2ac8557005e) (w 0x74c24581470435 0xa2c24188171296 0x18cc2448b6480ef 0x16340a885d48137)))) (q (q (q (w 0xb3c08b85f70136 0xa2c03b870b0412 0x156403f81c90aae 0x11c2af802f0e26) (w 0x14c006800500f2 0x12017c0530016 0xbe01780479576 0x1d7c01184350025)) (q (w 0x14e005870a8047 0x1e5a03bc8c706a9 0x564190409b8b2e 0x2941498222814b) (w 0xbc00681cb0136 0x1c3b2400d800a 0x13614a804c8137 0x132056c5ab0575))) (q (q (w 0x66c0db404d80fe 0x31614782d88167 0x29206bc1f90445 0xbc052c1cb051e) (w 0x360028105001a 0x19040ff848102ad 0x237c006402f825a 0x1d60d3807481b3)) (q (w 0xda00fc01f0f71 0xaac22340e584de 0x2a6400640e988f2 0x15cc02a807081eb) (w 0x1c6006811b000a 0x2b3c3bd81a7003d 0x1403887b104fe 0x3404e8047051e)))))))) (q (q (q (q (q (q (w 0x7e07a809d0136 0x1c600682d10009 0x114c1fc87b90ef9 0xc4425f84fd09fe) (w 0x624032823b12ea 0x3432780471402 0x14082873c81eb 0x3d618a80f50dd6)) (q (w 0x1c34083c2c10f71 0x414093818900ca 0x3d40068047000a 0x4340bc40f58466) (w 0x341dc80050016 0x131a08cc417021b 0x20f420688e905c2 0xfe404c85a10142))) (q (q (w 0x18ec04385af097e 0x46417e82fb02ea 0x141c023828b0c1a 0x21e00680050ab2) (w 0x16bc13d84f31175 0x12fc269863705b6 0x182400c8115088e 0x3402384530816)) (q (w 0xfc18480e08133 0x16542eb83e106ea 0x16c40b0816f0b1a 0x24f41c282630b5e) (w 0x2c3c4810506b2 0xd40438099060a 0x1420b85070ab2 0xee4023828b0c1a)))) (q (q (q (w 0xbec012403f801a 0x140868105010f 0x28607a84170133 0x6416d84ab073d) (w 0x16bc0ba401988a6 0x4561b1890d01c3 0x100410480a10032 0x6600680f5007e)) (q (w 0x102c57a84f50859 0xdfa01fc03508a6 0xc241bd80931016 0x5bc2ca89750996) (w 0xd642d985b102c2 0x1e2408283850666 0x156401f83050016 0x183400284170a0e))) (q (q (w 0x1bea01fc00d0772 0x15f40c4802905fe 0x2c04c810d020a 0xa2c20b800508a6) (w 0x11c16a800d0772 0xfc10481150412 0x6600680f50032 0x1d6a014c2d10eb5)) (q (w 0xfe3c4879117fe 0x15c09980250599 0x2bbc110879d0892 0x38c0c481f5121a) (w 0xa2c3ad829d1402 0xee4086857d05aa 0x24e0238417001a 0xc14049808b00a5))))) (q (q (q (q (w 0xb541b1800d0772 0x3401480048117 0x53408081548053 0x24b418587ef012a) (w 0xa44de863b097e 0xd420584530c1a 0x45a049c00d0772 0x16bc06d88b3179a)) (q (w 0x18ec25f81750fde 0x18340148053137a 0xb542058453001a 0xfa049c09305be) (w 0x22c00683b90016 0x6607a80190126 0x18ec25f808709f5 0x49c3b8800d0c1a))) (q (q (w 0xfcc00681050312 0xee4005800508be 0x414002403f801a 0x3d401f8018810f) (w 0x11c41db8336807f 0x1634315852702ee 0x5d42d785b10baa 0x1564283860d0c76)) (q (w 0x19ac045c00d000a 0xda4023828b082e 0x22a049c57307e6 0x1054029408b882e) (w 0xa404583b9060a 0xfcc2b9803f0126 0x11c145801906d2 0x3c200cc00d01ea)))) (q (q (q (w 0xfe00c8005020a 0x21ac0e9891d0439 0xe02029c5070ab2 0xcf402980911136) (w 0xc420d83570656 0x118401f857300aa 0x1414580f50032 0xaa200cc047001a)) (q (w 0xc60ae815700c6 0xfe178827505dd 0x204a029c0870289 0xec17d83c5111e) (w 0x1e243b8857312ae 0xee40678643024e 0x2d40bf806f004a 0x21c023800510e2))) (q (q (w 0x3400c811b00a6 0x22c029809c8117 0x7fc5be40198032 0x4dc5be405384d2) (w 0x7e00f80188117 0xf040c0820701e5 0x9640ff80e90702 0x115c20582df005e)) (q (w 0x69c0338019001a 0x1e6c3d94091808e 0x7c002809100ea 0x3430680190082) (w 0x3fa048c3150e7a 0x6ac0ff88b311ce 0x4b422a81850336 0xbe00c800d005e)))))) (q (q (q (q (q (w 0x14c033808b02ad 0x1c342bc808b819a 0x14017871304fe 0x1c6c02380850e32) (w 0x1c2c00680190082 0x26c38c402f8122 0x24601782c5010a 0x1c4416980bb0599)) (q (w 0x14c2f787eb063a 0x100416a802703ca 0x824112803305da 0x11c0488007051e) (w 0x1c62013c02f0532 0x102200fc085003e 0x165416483b10172 0x214244816f06e2))) (q (q (w 0x1400c800d0082 0xc0403a8b04805f 0xa742f483fd005e 0x11c0d380670a0e) (w 0x17c006860d000a 0x482013c027003e 0x49c386808b051e 0x14023801f004e)) (q (w 0x9e003801f801a 0x9c09382e90e19 0x7e00f800d000a 0x5bc1b8859501f1) (w 0x3400c860d008e 0x1c439e4027800a 0x5ac4bd402f862a 0x641d8800c8067)))) (q (q (q (w 0x1fac18e82c080a7 0x1bca02fc047044a 0x17c200826903fe 0x14017812705d2) (w 0x61c1bd405f801a 0x214002858f0206 0x126c246800d0c1a 0x183431680678032)) (q (w 0x1c6002800d0ab2 0x141c000833303e5 0x3f429f86968003 0x954228803b00c6) (w 0x2e40e983570216 0x2fc2f482bf033e 0x9c40580ab0006 0x102c30484bf0002))) (q (q (w 0x1df434a86af0c76 0x14c45c817306f6 0x1564147812705d2 0x16341b880470a0e) (w 0xb14038862b0b2a 0x3400c801f0c1a 0x6017805f000a 0x1417481270ef5)) (q (w 0x214000802f001a 0x400580288003 0x1d7c03587668007 0x156c2d781fd1296) (w 0x3400c8267008e 0x142c6855f0a46 0x9e033898c803f 0x3400183b9003e))))) (q (q (q (w 0x2bda001c0d90002 0x27c2d789391486 0x3400c80470f12 0x142ca858f0b1a) (w 0x9e013800c803f 0x36400280030ab2 0x16bc0ba800c8007 0x6400682670ab6)) (q (w 0xa9a014c0470002 0x74c12a824d00c6 0x2ac15180bf057e 0x64006800501f2) (w 0xbe02380010b1a 0xbc1dc8af907cd 0x2c400f80670666 0x343068267058a))) (q (w 0x6414585950b1e 0xa42ac8507008e 0x14001858d0002 0x15642aa800c8003) (w 0x3640028001004e 0xe28f8001810e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,228),(1,101),(3,12953510041),(5,532505),(7,1153051262348558529),(8,15638241382),(9,12282175574),(10,128657491853459),(11,128657491853475),(13,14227611673),(14,6493690809843156615193),(17,900804046569930806),(18,95668316930076),(21,15369429155),(24,544751652624720777828232429596),(25,14955518880501680668807027838893088786),(26,13423403111),(27,1076488965479981159),(28,14362927207),(30,15369789542),(31,110513871388716),(32,69825498636343),(33,3959791641),(34,584362711161498060632718368812),(37,8117409649683616595996),(38,110513871634534),(40,125908377215072),(43,900803498022609028),(44,905329639718633568),(45,106111328632928),(46,79724055724060),(48,941360630995689542),(50,106113677393948),(52,990910679572824196),(54,918811848412078109),(55,88520954478620),(57,77379443782593027605930080),(59,1044935180920356967),(60,14227873857),(62,16577765420),(63,16040050790),(64,9076870068534930620518),(65,905307646197547104),(68,1031434278112796774),(70,125909249630341),(71,125908377215129),(75,436898644898234372),(77,954869234142969910),(78,14228652116),(81,125908377174075),(82,106111328157724),(83,1044961022799683789),(84,42540367076656659825509152104693678176),(86,106115086188572),(89,106114550341660),(90,792721501052207148),(91,14228119617),(96,527420492074684902891300683804),(98,1153027617746944028),(99,436895897394446361),(102,106115422756892),(105,125908511531209),(106,3911115109377350279186),(107,58335319839813434031153156),(110,116558434132033),(111,32439284260889),(112,1958015),(114,1076488965278654567),(115,77379369959565393478533216),(117,17248010336),(119,9076770979995400216723),(123,120960709206112),(131,8117436689975360192540),(132,122610244370528),(135,8560320671284668424328),(136,74356944617484283339284508),(137,633890287736096737166556397597),(139,9076870068534930358374),(145,1058473469204021350),(146,954846690396504093),(148,129757741654149),(149,8117526769117149986913),(151,100067035111527),(152,9445777926760680521824),(154,120406926319644),(155,120409073868828),(156,1044945077666242735),(157,140752857989164),(158,572012134767714348),(159,74356870965626973914816608),(160,129755862540384),(165,110511657197708),(167,74357276821027541151572115),(173,125905088069676),(176,2150192938532899581043749792825372),(177,12550856830),(178,696349),(179,8560320694926718722227),(180,53332354113561),(183,8523710556),(184,130857253134438),(189,589330189420595642534363709536),(193,1153050711652548704),(196,121510329843740),(197,1108016365384810598),(200,1044961020786016300),(201,16845856894),(208,116561117970477),(209,106114550341728),(216,125908377215139),(217,16577388670),(218,1071984269495500896),(221,1071984268086108262),(222,16577650814),(223,16846250110),(225,16846119038),(228,16576921702),(229,17248559230),(230,257522661627091293990350372868),(231,9224480037823038382182),(232,69825498456109),(235,968391024315670549),(241,77380070989909778316116064),(242,11074297900),(244,1058471818325942316),(245,16040943742),(246,15369281580),(248,900826038010445878),(255,121510733455388),(256,12953510014),(258,12953542782),(259,11745419366),(260,12282290278),(261,131403384602726),(264,122610245099646),(265,3800475185030400983044),(267,1044931880841945132),(271,7895891080516546781208),(273,12953190526),(275,120410818682976),(276,591806069499017772205186687079),(277,102816082649132),(279,9224444023324233981996),(281,12953264224),(283,609136625364710828609026965549),(284,12953264254),(285,8523309100),(288,4362559543),(290,141300197212256),(292,122609975935072),(293,954878033189175392),(294,1062946280492531756),(295,8707655929794820931628),(297,1031445275377049801),(298,1062946280089681964),(301,122606217838688),(306,9261337509270549151846),(307,141300130111585),(310,38551689105137481685269871835701108780),(312,121510732496924),(313,121509792972828),(315,72241213793185400758018112),(325,1450028),(327,12953460780),(328,1004398384079945824),(332,16577388646),(343,120411020501020),(348,5192881236359259210943741563338780),(362,1908838),(365,1053962173263904920),(370,633897239760571841378322800737),(378,968391031161602144),(380,954863186761908253),(386,117660629778457),(390,11879563308),(393,6510092333),(401,108312768168068),(403,117112149655684),(404,124805442584708),(423,954875284611965060),(425,7896071211305891586112),(433,14362935495),(437,574467352129663713993913327713),(452,15906676780),(453,9445804950009323208909),(468,120407396073604),(476,105563317854232),(480,16040943718),(482,954868686333870134),(483,116561655931021),(491,4021867644610805334060),(499,864775246866546742),(503,5704663085),(504,106113610194988),(505,14027399264),(508,14026940512),(509,941364485729419361),(511,53330005303321),(513,46733807820820),(514,3320756234879966019602),(521,554002680570331140),(524,15906480172),(540,15369044012),(556,119311441666144),(560,119311307055200),(565,977398780306587745),(566,532535),(597,121510733455456),(604,995415378645057633),(605,1810491),(612,15368765484),(615,8560320691627646812204),(639,9445732885816805687392),(640,15369535532),(645,1126025815219691622),(646,36876074884939264656195628),(647,125908377215020),(648,1058473471150161964),(651,1031441426146426982),(691,129757741351014),(702,102815276777516),(721,8560320693277451386924),(725,106115086311452),(736,9076829499850306502758),(787,696365),(807,17248559200),(809,3689546993468761587716),(810,216056316706820),(817,5704736793),(823,69825498292249),(833,1031441426146336871),(841,490949539156009030),(853,110512731004965),(856,67077457846357),(870,8560320698775345209508),(881,1108016365586137190),(883,794709),(884,954852191243370580),(885,12953509984),(886,125907370434662),(887,1108016365787439206),(888,1108014716520284262),(893,864780198695960640),(897,1130520068394278996),(904,729666712316706840),(907,110514207752337),(918,819744202422255670),(926,100059853537308),(931,1044961019913699491),(936,53881573171255),(944,8560194570494498078865),(950,1153051260469248096),(955,1062975420906512517),(975,1053962173800874068),(976,986391133604241540),(988,12953542800),(1012,1031445275242733732),(1013,12953510032),(1017,8707894648066150776978),(1022,1941563),(1024,120409074065540),(1026,884795),(1034,1062975420436652134),(1035,450580),(1036,483364),(1039,6510092317),(1040,1153051262348198033),(1045,483348),(1047,1450142),(1052,1351730),(1054,1941725),(1055,108314177724548),(1057,120960776315027),(1085,124809067012292),(1089,9076622340864248823952),(1093,450598),(1097,8560320698775009566884),(1099,753723),(1118,9224389968582357172326),(1124,25389102585522427514757138),(1126,753715),(1132,5704810521),(1135,1040492),(1141,129208187396292),(1148,1044961022799683717),(1150,120960977641541),(1169,1044931881579372553),(1177,968371786755547283),(1184,125909316288644),(1189,450596),(1196,3959660569),(1198,3691298838),(1199,9076798002144061104275),(1200,8188076061),(1201,6510043165),(1203,6510256157),(1217,864760401983127606),(1218,753684),(1222,1040476),(1226,1810468),(1227,67626139820100),(1230,129208187396260),(1231,1941631),(1233,15772459172),(1242,3959791642),(1243,2416156697),(1245,1053962173263904832),(1246,1810559),(1249,5704704029),(1261,1053962173263822902),(1264,9445795942806510887034),(1280,3691225113),(1296,8188076117),(1297,8523522077),(1308,51133398310982),(1319,1351735),(1333,106115154206864),(1334,53332153114644),(1341,47833453600787),(1343,745501),(1344,794715),(1345,1368119),(1349,876589),(1356,8523620437),(1359,125907571703941),(1364,237587),(1375,6509797401),(1380,75566940577960761782386870),(1383,8523620381),(1384,116558433329173),(1393,1031438677367636101),(1397,463924643527991334),(1404,572013784035156041),(1414,1044945627421900945),(1419,1062977070777917636),(1435,121510263521344),(1436,1053962173263970376),(1447,1053968221517553861),(1470,1053962173263577112),(1473,1031443076219551877),(1476,8781713156152967176329),(1478,79792941346134117385961476),(1479,87971199107081),(1484,120960709206169),(1497,3837386685926861209608),(1515,896319142197739652),(1526,9224480051020600803506),(1531,12483739684),(1533,204819),(1535,463918595274367001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475552 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x5ea002c4c90001 0x44053807f0de2 0x3600081c9007a 0x4600080111339) (w 0x66000807f02e1 0x200fc8210001 0xd0c00040278ae2 0xbe19f80008053)) (q (w 0x2023c56f0001 0x144c00040538712 0x18e28a800080bf 0x2033c53b0001) (w 0x14cc000406b8a6a 0x1d61a6800080e3 0x2042c5310001 0x14bc00040878692))) (q (q (w 0x2462d280008117 0x2049c1ef0001 0x14dc000409583ce 0x27e2cf80008133) (w 0x2050c4390001 0x14e400040b191f2 0x2ee0c880008173 0x205fc00307ad)) (q (w 0x170400040d9953e 0x38e571800081b7 0x2074c8930001 0x7a400040f1962e) (w 0x3d6129800081e7 0x207ccb4f0001 0x143c00040fd9706 0x406280800081ff)))) (q (q (q (w 0x2081c1670001 0x4ec00041058a22 0x436001850c8217 0x208ac1290001) (w 0x1d1c00041198ace 0x47628b80008237 0x201ec03d0001 0x1b8c000411f8dda)) (q (w 0x49e47580008243 0x2094c6830001 0x1fa4000408d811a 0x4ce3f98000825b) (w 0x194a09dc7770001 0x1b3400041438006 0x51e0b88000828b 0x20a4c38b0001))) (q (q (w 0x205400040a38146 0x5460d88000829b 0x2015c02b0001 0x1f40004153899e) (w 0x5560f6800080fb 0x2087c10f0001 0x4c400040d381a6 0x55e2d180008263)) (q (w 0x2047c08f0001 0x56c00041598a16 0x5764d1800082b7 0x2007c00f0001) (w 0x14400040898112 0x29e053800080a3 0x2001c0030279 0x267c05c40019282))))) (q (q (q (q (w 0x237c2c681188173 0x252c4db870a827b 0x2b609e81d3015a 0x16ac2c688390231) (w 0x59e567815f91be 0x4f2056c0ad0466 0x2c3ad816b949e 0x5c6056816d8772)) (q (w 0x7fc5cc846d0f21 0x5cc00880f882e7 0x10401e80b9159e 0x460b880ad149e) (w 0x12245cc80030ecd 0x443ad81d10c5e 0xe056860d02e2 0x83c39681b51085))) (q (q (w 0x48c1e08075038e 0x29c02889db024e 0x89c230803d05aa 0x5c4001816b027a) (w 0x1c4403f81ba8007 0x25c16a80b10156 0x252c1ff81db1502 0xc01e811d02b6)) (q (w 0x4d410884868023 0x7fc15783a908d6 0x42020c3270386 0x2a040b44011949e) (w 0x4438580050157 0x5ec0c183628023 0x29c03f80eb001a 0x4416a8051007a)))) (q (q (q (w 0x87c385400d8006 0x2e60a780f88023 0xd8a08ec0750255 0xf40a680710172) (w 0x36c2c3899f0532 0xb5409e811f02b2 0x3414c8209028e 0x1c400c800c80e3)) (q (w 0x340478088801b 0x22f2001c00300e3 0x2c4377836317ae 0xf4040800d011e) (w 0x64c0e4807f05aa 0x2b24042858a8113 0x257c2178211028a 0x22f40e78237056e))) (q (q (w 0x9941b184570816 0xb540538081022e 0x724006803d00fe 0xc0068089011e) (w 0x81c0904003800a 0xe0388002801b 0x952038c1550231 0x42040c0bb078e)) (q (w 0x2ac38c40118156 0x163403840858c4e 0x27430686270d62 0x1dea038c1670006) (w 0xa5410285d30ffa 0xb54001807f0396 0x2cc1f8408980e2 0x82c00640a782ca)))))) (q (q (q (q (q (w 0x22431380a70392 0xbc033400d80e2 0x125c4cb86b0805f 0x264035832b0b1a) (w 0xfbc16a815500e3 0x1d6c14e809d007a 0x36006800300f2 0x72401e807f0315)) (q (w 0x267c0a040899506 0xc2053c00d0133 0x5b403781a10afa 0xc600180b7166e) (w 0xc43b881a10475 0xc00680a7016e 0xf12026c04d0063 0x13404180030112))) (q (q (w 0xfba018c00d0062 0x2dc026c75b053a 0xc0af809d000a 0x1fc07580a8800b) (w 0x992041c1c9007a 0xf403f80eb0292 0xb5401880050106 0x270c3ad4005801a)) (q (w 0x2dc00280ad013a 0x14c04040318006 0xc02d809c807b 0x5943b2405b9386) (w 0x14006805b0006 0x3840a340038062 0x259c09240058006 0x1400c8002801b)))) (q (q (q (w 0x2fb40ff812c8007 0x4142f585f10bf2 0x9c0aa80e902a6 0x444de80f4800b) (w 0x2ac102870c8023 0xa400880a30033 0x29ac1944005800a 0x55406c80e9161a)) (q (w 0x460a88027051e 0x1224018c0f10861 0xa446f898d0b1a 0xa40518019004e) (w 0x2fb2002c0050022 0x462f885f900be 0xba00cc0cd020d 0xbe0aa80270832))) (q (q (w 0x20042c6816f04d9 0x554013808d00d6 0x4bc3b0405b8006 0x17e402fc2e70f72) (w 0x122425c847b00b6 0x55401787030032 0x1c640558027051e 0xcc16e40198006)) (q (w 0x7dc0e0875112ba 0x8424d81430426 0x225c06f8a8117f6 0x1dec5fb86131056) (w 0x2ac3b2829d0032 0xba400cc0030e32 0x29ac3744021800a 0xa3c08a811b161a))))) (q (q (q (q (w 0x20140e9858d004e 0x64010877b1032 0x1600287190156 0x17e4008813700bd) (w 0x9c03885eb0be2 0xa3c0aa802f0006 0x212008c2e9000a 0x460088005082e)) (q (w 0x125c44b801d0e19 0x44002828f062a 0x28842f083ee8023 0x1da002c0050022) (w 0xc0138055052a 0x422002c005000e 0x24427f879f11be 0x193c2c6883d013e))) (q (q (w 0x194028814107e6 0x442d583ee8023 0x1600286eb007e 0x3600280d30019) (w 0x18cc0e9858d00cd 0x2afc385829d0576 0x1c42008c029093e 0x1c5c06c8abf14d6)) (q (w 0x3401c8011052a 0x5440148027000a 0x2b4453640118006 0x440928abf0e36) (w 0x1aaa006c005001a 0x2a6404d894b052a 0x36006808f0472 0x118c014802702ad)))) (q (q (q (w 0x6600680988023 0x116412480730445 0xaf200ec00d048a 0xa42010caa9080a) (w 0x24403684ff0296 0x1640a080e30346 0xfcc01f8245000a 0x340a0883d001a)) (q (w 0x64001801d0072 0x4bc02b821c800b 0x95403a824d00ba 0x14029810102aa) (w 0x86a006c003052a 0x1cf444581f5149e 0x6614a8047062a 0x554126812f0435))) (q (q (w 0x6200ec00300a6 0x11c01e4019959e 0x14147802982aa 0x15c01b8b888067) (w 0x284029815d00ea 0xe600181550202 0x1c3201ec0ab0e25 0x4d405e403f8cde)) (q (w 0x20fc19180fb002a 0x102c08e8431010e 0xaec0e9815d0976 0x10c38d4015853e) (w 0x46c174803f002a 0x4e401c803d15f2 0x140038047052a 0x5656780030032))))))) (q (q (q (q (q (q (w 0xa5438c80ab0051 0x640028007002a 0x18c0f2806a802b 0x5654c80148033) (w 0xca01cc4170065 0x54052400d801a 0x7c0a983fa8067 0x1402381550216)) (q (w 0x5409281cb00a6 0x26d200fc0390066 0x2ac04b870d015e 0xaf40ed82051502) (w 0x7c00a85ab0576 0x261406880968067 0xe624f8a811552 0x80200fc01f0066))) (q (q (w 0x8a200fc01f002a 0x11c14a82e503d6 0x5400181cb000a 0x5600f8007003e) (w 0x11c06287eb0019 0x36327810b07f2 0x3200fc15d0451 0xfe40f8400d802a)) (q (w 0x1c4c064810b102e 0x282019c64f000a 0xcac1f083770076 0x157432781010216) (w 0xc00680150066 0x1c00f85d2801b 0xa3c006804702aa 0xc00a864f00a6)))) (q (q (q (w 0x237c2c689e0800f 0xa54023864f0c1a 0x324010400d802a 0x252c0ed80d6803f) (w 0x78a010c003053a 0xfe400785d9107a 0x843af400f8446 0x8600680050e26)) (q (w 0x19414a8245001d 0x12ac47e400f808e 0x5743338b7d171a 0x1c6c06183590caa) (w 0x74c0ed81d50e32 0x5944a58a01102e 0x732019c0030aba 0xb0c2f282a103b6))) (q (q (w 0x2fec0648359057a 0x1574019870b0ece 0xbd417c40338006 0x8400781650066) (w 0x4c40038005006a 0x540068245008e 0x341008003052a 0xdaa002c0150466)) (q (w 0x42c080828b077a 0x1e001804701fe 0x36002800b0f11 0xee4133866f000d) (w 0x205c3ad4007800a 0xee4003800b03ae 0xec5d9400f800a 0xc08080a10656))))) (q (q (q (q (w 0x1d6c5008160802b 0x54005898d1516 0x105c007830506b2 0x1c028800d0aba) (w 0x1e00180050772 0x189c023828b0039 0x1e0028007013a 0x174c1fd807b006d)) (q (w 0xa2c07f808702ba 0x14c085810102aa 0x2ac007c003008e 0x7600283b904ce) (w 0xc145d9892315d5 0x1ac1918505027e 0xa2c00c832b00ea 0x14c080807d02aa))) (q (q (w 0x144006855d006a 0x860028003008e 0xd6451c801f02c1 0x166c24480f7060a) (w 0x105c46f898d1516 0x144006855d0042 0x7400380050006 0x31a003c0050772)) (q (w 0x8ac012400d8156 0x55414580b5049a 0x189c415877100a6 0x374067800d1446) (w 0x141dc8007013a 0x4d40848486800f 0x17dc00081ff0082 0x1ac03a80f90be2)))) (q (q (q (w 0x40407f81050032 0x14c003804702aa 0x40419588d8801b 0x14387800d013a) (w 0xae412d830c803b 0x14c01383f30eda 0x9dc2e9401f81d6 0x141455f80eb05ea)) (q (w 0x3fc03580350f12 0x74029870f000e 0xc1458155008e 0x32c2014021800a) (w 0x4041958021013a 0x76002801d0e1e 0x7400280ab0e1d 0x865ff8002803b))) (q (q (w 0xa14417802501cd 0xcac1b783e10bb6 0xd642ae80eb0062 0x1e2401a82f50f22) (w 0x14001818900a2 0x17f40458430804b 0xb6c0e1840d0206 0x11c0128091013e)) (q (w 0x140c480070366 0xbd43c880210eb6 0x740288789006a 0x1400180070e1e) (w 0x25640b18770804b 0x843ad8025000a 0xd43c482f50f22 0x1c3c003801d00a2)))))) (q (q (q (q (q (w 0x260a00ec003000a 0x1c3c06788170cc6 0x740028007013a 0xc2ae8014803b) (w 0x404030810a802b 0x3440f801c8043 0xce005801c804b 0x157438d83590041)) (q (w 0x14407587130226 0xcc0068025000e 0xc4c006c0050006 0x29ec4644021803a) (w 0x58446689850576 0x157438d83591516 0x14401a871305ea 0x105c00e80070016))) (q (q (w 0x2e0018021001a 0x261431980d10825 0x352010caa90c5e 0x29fc5458021094e) (w 0x2e006800b1552 0x9c413981eb16f9 0xfcc00f80270ba2 0x1e00380eb00a6)) (q (w 0x189c003828b0051 0x2c03c801b013a 0x2740b28005003a 0x1e42003c0050016) (w 0x26342448b9915f2 0xc00381290f12 0x744007400b800a 0x2e00282670016)))) (q (q (q (w 0x2e6430983530219 0x1e2406081ff0ee2 0x54c4dd846f0252 0xc0aa8047020a) (w 0x1a4a006c007000a 0x1e8405f893306a6 0x258431987710c1e 0x11bc006849f12c6)) (q (w 0x1ac4dd86fb0bf2 0x54c082801900ea 0x11c029810102aa 0xc09487890aba) (w 0x512006c007000a 0xabc4a5800103a6 0x115c1f380fd01de 0xd421a81bd0816))) (q (q (w 0xc00280070252 0x76c53d80968003 0xdca007c94b102e 0x20fc08880ed171e) (w 0x4ec03481330656 0x2014244858d0062 0xac0b18771112e 0xd64007875b0366)) (q (w 0x1e242ae80010f22 0xc00280070252 0x11c0068a810072 0x6fc11740018016) (w 0x10bc19180f903d6 0x115c07e80ef055e 0xd402981bd0816 0x3600180070022))))) (q (q (q (q (w 0x1c009846d0ecd 0x1dd40ff804a801f 0x21c0ae82411672 0x4408081550046) (w 0x340078015000e 0x440f80010016 0x21ea000c0010626 0x11840ae814501f2)) (q (w 0x11c0038001044e 0xc9c4ca842c8017 0x2c0e980950126 0x6003800108c2) (w 0x2e00080050139 0x11410e400d8dce 0xc0aa8049005a 0x154087400f800e))) (q (q (w 0xe841d6834f006e 0x460008003000e 0xd3c12783a301c9 0xe0008003078e) (w 0xc01780f3002d 0x42c2ea80eb0022 0x3400783230496 0x11c0aa828b0202)) (q (w 0xc8a001c00100a6 0xa2c080802b042e 0xe0018007008e 0xc007c6270015) (w 0x2d402788828007 0x1c145807d0142 0x59403740118016 0x2c003828b016a)))) (q (w 0x16002800b009a 0x3b4158800f0021 0x1c001800d000a 0x1e00080b6800b) (w 0x4080824b0215 0xc004800701d6 0x3c000800500f2 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h26 h28 h30 h33 h44 h56 h58 h59 h60 h62 h64 h74 h84 h92 h94 h95 h120 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u126 := (R u62 Z3158 62)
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
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475552 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u84 Z945 84),(R u57 Z2070 57),(R u121 Z3037 121)⟩,⟨(R u71 Z328 71),Z1210,(R u101 Z2317 101),Z3445⟩,⟨Z544,(R u95 Z1594 95),Z2486,Z3928⟩,⟨Z761,Z1855,(R u101 Z2729 101),Z4059⟩⟩,⟨⟨(R u1 Z43 1),(R (R u84 Z1021 84) u92 92),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3143 121)⟩,⟨(R u71 Z367 71),(R u57 (R u26 Z1244 26) 57),(R u62 Z2346 62),Z3548⟩,⟨Z599,(R (R Z1658 u92 92) u94 94),Z2548,Z3955⟩,⟨Z791,(R u101 Z1891 101),(R u120 Z2783 120),Z4086⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),Z1080,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u95 Z3247 95)⟩,⟨Z444,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2383,Z3703⟩,⟨(R Z651 u69 69),Z1751,Z2613,Z4000⟩,⟨(R u1 Z817 1),(R u101 Z1934 101),(R u120 Z2839 120),Z4116⟩⟩,⟨⟨Z289,(R u7 Z1145 7),Z2262,Z3327⟩,⟨Z500,(R u95 Z1487 95),Z2432,Z3854⟩,⟨(R u7 Z710 7),Z1799,(R u120 Z2674 120),Z4039⟩,⟨(R u26 Z884 26),Z2011,(R u57 Z2925 57),Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u84 Z952 84),(R Z2086 u33 33),(R u121 Z3041 121)⟩,⟨Z334,(R u84 Z1220 84),Z2329,Z3472⟩,⟨Z557,(R u95 Z1600 95),(R u57 Z2493 57),Z3941⟩,⟨Z771,Z1867,(R u101 Z2742 101),Z4067⟩⟩,⟨⟨(R u65 Z65 65),(R Z1046 u5 5),Z2154,(R u62 Z3166 62)⟩,⟨Z386,(R u57 Z1253 57),Z2351,Z3635⟩,⟨(R Z621 u5 5),(R u101 (R u65 Z1704 65) 101),(R (R Z2563 u58 58) u178 178),Z3964⟩,⟨Z797,(R u101 Z1898 101),(R u120 Z2795 120),Z4094⟩⟩,⟨⟨(R u84 Z181 84),Z1121,Z2218,(R u120 Z3298 120)⟩,⟨(R u26 Z452 26),(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),Z2392,Z3752⟩,⟨Z665,Z1755,(R (R Z2620 u59 59) u179 179),Z4005⟩,⟨(R u65 Z843 65),(R u101 Z1939 101),Z2858,Z4121⟩⟩,⟨⟨(R Z295 u69 69),(R u95 (R u71 Z1163 71) 95),(R Z2273 u124 124),Z3353⟩,⟨(R Z514 u3 3),(R u95 Z1580 95),Z2439,Z3898⟩,⟨(R u7 Z723 7),Z1818,(R u120 (R u84 Z2680 84) 120),Z4043⟩,⟨Z897,(R Z2034 u56 56),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u84 Z1000 84),(R u121 Z2102 121),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u7 Z342 7),(R u120 Z1224 120),Z2336,Z3501⟩,⟨Z579,(R u95 Z1604 95),(R u121 Z2516 121),Z3947⟩,⟨Z776,(R u37 Z1873 37),Z2760,Z4071⟩⟩,⟨⟨(R Z87 u74 74),Z1058,(R (R Z2168 u74 74) u122 122),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨(R u1 Z395 1),(R u121 Z1277 121),Z2366,Z3661⟩,⟨Z629,Z1727,Z2586,Z3969⟩,⟨Z801,(R u37 Z1906 37),Z2817,Z4105⟩⟩,⟨⟨Z185,(R Z1126 u94 94),Z2222,(R (R Z3313 u124 124) u126 126)⟩,⟨(R u26 Z457 26),(R u95 Z1384 95),Z2406,Z3757⟩,⟨Z693,Z1761,Z2644,Z4010⟩,⟨Z859,(R u37 (R u7 Z1962 7) 37),(R u120 Z2906 120),Z4131⟩⟩,⟨⟨(R u7 Z315 7),(R u95 (R u71 Z1172 71) 95),(R u37 Z2278 37),Z3385⟩,⟨Z525,(R u95 Z1584 95),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3910⟩,⟨(R u71 Z740 71),(R (R Z1840 u44 44) u164 164),(R u84 Z2689 84),Z4050⟩,⟨Z909,(R u120 Z2053 120),(R u121 Z2939 121),Z909⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R u84 Z1017 84) u92 92),Z2124,(R u57 Z3118 57)⟩,⟨(R u71 Z362 71),(R u120 Z1228 120),Z2342,Z3524⟩,⟨(R (R Z595 u74 74) u92 92),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R u121 Z2529 121),Z3951⟩,⟨Z785,(R u37 Z1885 37),Z2772,Z4078⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1072 u69 69),Z2188,(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u1 Z402 1),(R u26 Z1296 26),(R Z2376 u126 126),Z3668⟩,⟨Z637,(R Z1735 u33 33),(R Z2592 u122 122),Z3973⟩,⟨Z805,(R u37 Z1911 37),(R u120 Z2833 120),Z4109⟩⟩,⟨⟨Z284,(R u7 Z1132 7),Z2254,Z3322⟩,⟨Z462,(R (R (R Z1469 u30 30) u31 31) u157 157),Z2414,Z3821⟩,⟨(R Z702 u94 94),Z1773,(R u60 Z2649 60),Z4034⟩,⟨(R u26 Z873 26),(R u101 (R u71 Z1988 71) 101),(R u120 Z2910 120),Z4135⟩⟩,⟨⟨(R u71 Z320 71),Z1184,(R u101 Z2307 101),Z3412⟩,⟨Z532,(R u95 Z1589 95),Z2482,Z3920⟩,⟨(R u95 (R u71 Z748 71) 95),Z1845,(R u37 Z2706 37),Z4055⟩,⟨Z935,(R u120 Z2057 120),(R u121 Z2943 121),Z935⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u84 Z947 84),(R u57 Z2074 57),(R u121 Z3038 121)⟩,⟨(R u71 Z330 71),(R u84 Z1213 84),(R u101 Z2320 101),Z3446⟩,⟨Z546,(R u95 Z1595 95),Z2487,Z3930⟩,⟨Z764,Z1858,(R u101 Z2732 101),Z4060⟩⟩,⟨⟨(R u1 Z44 1),(R (R u84 Z1022 84) u92 92),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3144 121)⟩,⟨(R u71 Z368 71),(R u57 (R u26 Z1245 26) 57),Z2347,Z3551⟩,⟨Z605,(R u101 (R u65 Z1692 65) 101),Z2554,Z3959⟩,⟨Z794,(R u101 Z1892 101),Z2786,Z4088⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),Z1083,Z2201,(R u95 Z3252 95)⟩,⟨(R u26 Z446 26),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2385,Z3745⟩,⟨Z652,Z1752,(R (R Z2615 u59 59) u179 179),Z4001⟩,⟨(R u1 Z821 1),(R u101 Z1936 101),(R u120 Z2841 120),Z4118⟩⟩,⟨⟨Z290,(R u7 Z1148 7),Z2264,Z3328⟩,⟨Z503,(R u95 Z1488 95),Z2434,Z3866⟩,⟨(R u7 Z714 7),Z1813,Z2676,Z4040⟩,⟨(R Z887 u20 20),Z2022,(R u57 Z2926 57),Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z958,(R u121 Z2093 121),Z3105⟩,⟨(R u7 Z337 7),(R u120 (R u84 Z1221 84) 120),Z2330,Z3488⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u95 Z1601 95),(R u57 Z2497 57),Z3943⟩,⟨Z772,Z1868,Z2748,Z4068⟩⟩,⟨⟨(R u65 Z67 65),Z1051,(R Z2164 u122 122),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z387,(R u57 Z1254 57),Z2356,Z3641⟩,⟨(R Z625 u5 5),Z1712,(R (R Z2565 u58 58) u178 178),Z3965⟩,⟨Z798,(R u101 Z1899 101),Z2798,Z4102⟩⟩,⟨⟨Z182,(R Z1123 u94 94),Z2219,(R u120 Z3299 120)⟩,⟨Z453,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2394,Z3753⟩,⟨(R (R Z673 u30 30) u142 142),Z1756,Z2641,Z4007⟩,⟨(R u65 Z845 65),(R u101 Z1940 101),(R u120 Z2888 120),Z4122⟩⟩,⟨⟨(R Z296 u69 69),(R u71 Z1167 71),(R Z2274 u124 124),Z3359⟩,⟨Z520,(R u95 Z1581 95),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3902⟩,⟨(R u71 Z733 71),Z1819,(R u84 Z2683 84),Z4044⟩,⟨(R u84 Z902 84),(R u120 Z2049 120),(R u121 Z2936 121),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u84 Z1002 84),(R u121 Z2106 121),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u7 Z343 7),(R u84 Z1225 84),(R u62 Z2339 62),Z3505⟩,⟨Z581,(R u95 Z1605 95),(R u121 Z2519 121),Z3948⟩,⟨Z777,(R u37 Z1875 37),(R u62 Z2762 62),Z4072⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1060,(R (R Z2169 u74 74) u122 122),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u1 Z396 1),(R u121 Z1279 121),Z2368,Z3663⟩,⟨Z631,Z1728,(R Z2588 u122 122),Z3970⟩,⟨Z802,(R u37 Z1907 37),Z2824,Z4106⟩⟩,⟨⟨(R u84 Z186 84),(R Z1127 u94 94),Z2250,Z3317⟩,⟨Z458,(R Z1391 u92 92),Z2409,Z3810⟩,⟨(R (R Z699 u74 74) u94 94),Z1762,Z2645,Z4011⟩,⟨Z864,(R u37 (R u7 Z1971 7) 37),(R u120 Z2907 120),Z4132⟩⟩,⟨⟨(R u7 Z316 7),(R u71 Z1174 71),(R u37 Z2281 37),Z3386⟩,⟨Z526,(R u95 Z1585 95),Z2463,Z3914⟩,⟨(R u71 Z742 71),(R (R Z1842 u44 44) u164 164),(R u120 (R u84 Z2692 84) 120),Z4052⟩,⟨(R Z915 u90 90),(R u120 Z2054 120),(R u121 Z2940 121),(R Z915 u90 90)⟩⟩⟩,⟨⟨⟨Z35,(R (R u84 Z1018 84) u92 92),Z2126,(R u57 Z3123 57)⟩,⟨(R u71 Z364 71),Z1235,(R u62 Z2343 62),Z3525⟩,⟨(R (R Z596 u74 74) u92 92),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z2532 121),Z3952⟩,⟨Z787,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u62 Z2773 62),Z4080⟩⟩,⟨⟨Z141,(R Z1073 u69 69),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u65 Z424 65),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R Z2378 u126 126),Z3670⟩,⟨Z644,(R Z1737 u33 33),(R Z2593 u122 122),Z3974⟩,⟨Z809,(R u37 Z1913 37),(R u120 Z2834 120),Z4113⟩⟩,⟨⟨Z285,(R u7 Z1135 7),Z2256,Z3323⟩,⟨Z493,(R (R (R Z1470 u30 30) u31 31) u157 157),Z2415,Z3823⟩,⟨(R (R Z703 u74 74) u94 94),(R (R Z1787 u3 3) u33 33),Z2650,Z4035⟩,⟨(R u26 Z881 26),(R u101 (R u71 Z1997 71) 101),(R u120 Z2911 120),Z4139⟩⟩,⟨⟨(R u71 Z321 71),Z1196,(R u101 Z2311 101),Z3415⟩,⟨Z535,(R u95 Z1590 95),Z2483,Z3922⟩,⟨(R u71 Z749 71),Z1846,(R u37 Z2710 37),Z4056⟩,⟨(R (R Z938 u3 3) u20 20),Z2059,(R u121 Z2944 121),(R (R Z938 u3 3) u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u84 Z948 84),(R u57 Z2076 57),(R u121 Z3039 121)⟩,⟨(R u71 Z331 71),(R u120 (R u84 Z1215 84) 120),(R u101 Z2322 101),Z3449⟩,⟨Z547,(R u95 Z1597 95),Z2488,Z3938⟩,⟨Z768,Z1865,(R u101 Z2736 101),Z4064⟩⟩,⟨⟨(R u1 Z45 1),Z1023,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3149 121)⟩,⟨(R u71 Z369 71),(R u57 Z1248 57),(R u62 Z2348 62),Z3613⟩,⟨Z609,(R u101 (R u65 Z1698 65) 101),Z2560,Z3961⟩,⟨Z795,(R u101 Z1895 101),(R u120 Z2791 120),Z4090⟩⟩,⟨⟨Z178,Z1089,Z2203,(R u95 Z3257 95)⟩,⟨Z447,Z1341,Z2388,Z3746⟩,⟨Z653,Z1753,(R (R Z2616 u59 59) u179 179),Z4002⟩,⟨(R u1 Z823 1),(R u101 Z1937 101),Z2843,Z4119⟩⟩,⟨⟨Z292,(R u71 Z1158 71),Z2267,Z3351⟩,⟨Z509,(R u95 Z1489 95),Z2435,Z3868⟩,⟨(R u7 Z716 7),Z1814,(R u84 Z2677 84),Z4041⟩,⟨(R u84 Z891 84),Z2026,(R u57 Z2927 57),Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z969,(R u121 Z2096 121),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u7 Z339 7),Z1222,(R u62 Z2332 62),Z3491⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u95 Z1602 95),(R u57 Z2499 57),Z3944⟩,⟨Z774,Z1869,Z2753,Z4069⟩⟩,⟨⟨(R u65 Z68 65),Z1054,(R (R Z2166 u74 74) u122 122),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u1 Z389 1),(R u121 Z1274 121),Z2359,Z3644⟩,⟨Z626,Z1724,(R (R Z2567 u58 58) u178 178),Z3967⟩,⟨Z799,(R u101 Z1901 101),(R Z2804 u126 126),Z4103⟩⟩,⟨⟨(R u84 Z183 84),(R Z1124 u94 94),Z2220,Z3300⟩,⟨(R u26 Z454 26),(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),Z2401,Z3754⟩,⟨Z680,Z1758,Z2642,Z4008⟩,⟨(R u65 Z849 65),Z1957,(R u120 Z2899 120),Z4123⟩⟩,⟨⟨(R Z298 u69 69),(R u95 (R u71 Z1169 71) 95),(R Z2275 u124 124),Z3382⟩,⟨Z522,(R u95 Z1582 95),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3906⟩,⟨(R u71 Z736 71),Z1831,(R u120 Z2685 120),Z4045⟩,⟨(R u84 Z903 84),(R u120 Z2051 120),(R u121 Z2937 121),Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u84 Z1006 84),(R u121 Z2109 121),(R u57 Z3116 57)⟩,⟨(R u7 Z344 7),(R u120 (R u84 Z1226 84) 120),Z2340,Z3506⟩,⟨(R (R Z593 u74 74) u92 92),Z1606,(R u121 Z2523 121),Z3949⟩,⟨Z778,(R u37 Z1879 37),(R u62 Z2770 62),Z4073⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1067,Z2170,Z3211⟩,⟨(R u1 Z398 1),(R u121 Z1280 121),Z2370,Z3665⟩,⟨Z632,Z1729,(R Z2589 u122 122),Z3971⟩,⟨Z803,(R u37 Z1908 37),(R Z2829 u56 56),Z4107⟩⟩,⟨⟨(R u84 Z187 84),(R Z1128 u94 94),Z2251,Z3319⟩,⟨(R u26 Z459 26),Z1447,Z2411,Z3813⟩,⟨(R Z700 u74 74),Z1763,Z2646,Z4012⟩,⟨(R u26 Z869 26),(R u37 (R u7 Z1973 7) 37),(R u120 Z2908 120),Z4133⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u95 (R u71 Z1175 71) 95),(R u37 Z2285 37),Z3388⟩,⟨Z529,(R u95 Z1586 95),Z2464,Z3916⟩,⟨(R u95 (R u71 Z745 71) 95),(R (R Z1843 u44 44) u164 164),Z2700,Z4053⟩,⟨Z917,Z2055,(R u121 Z2941 121),Z917⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u84 Z1019 84),Z2135,(R u57 Z3124 57)⟩,⟨(R u71 Z365 71),(R u57 (R u26 Z1239 26) 57),Z2344,Z3545⟩,⟨(R Z597 u92 92),(R u95 Z1642 95),Z2537,Z3953⟩,⟨Z788,(R u101 Z1889 101),(R Z2776 u56 56),Z4083⟩⟩,⟨⟨Z156,(R Z1075 u69 69),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R Z436 u74 74),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R Z2381 u126 126),Z3696⟩,⟨(R Z647 u69 69),Z1749,Z2594,Z3975⟩,⟨Z811,(R u101 Z1932 101),(R u120 Z2836 120),Z4114⟩⟩,⟨⟨Z287,(R u7 Z1139 7),Z2258,Z3324⟩,⟨Z496,(R (R Z1472 u30 30) u157 157),Z2418,Z3824⟩,⟨(R (R Z704 u74 74) u94 94),(R (R Z1788 u3 3) u33 33),(R u60 Z2655 60),Z4037⟩,⟨(R u26 Z882 26),(R u101 (R u71 Z1999 71) 101),(R u57 Z2923 57),Z4140⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1205 u20 20) u56 56),(R u101 Z2313 101),Z3427⟩,⟨Z538,(R u95 Z1591 95),Z2484,Z3924⟩,⟨(R u95 (R u71 Z751 71) 95),Z1848,(R u37 Z2712 37),Z4057⟩,⟨(R (R Z940 u3 3) u20 20),Z2064,(R (R u121 Z2945 121) u122 122),(R (R Z940 u3 3) u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u84 Z950 84),(R u57 Z2080 57),(R u121 Z3040 121)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u84 Z1219 84),Z2325,Z3469⟩,⟨Z551,(R u95 Z1598 95),(R u57 Z2490 57),Z3939⟩,⟨Z770,Z1866,(R u101 Z2740 101),Z4066⟩⟩,⟨⟨(R u65 Z64 65),Z1028,Z2145,(R u121 Z3150 121)⟩,⟨(R u71 Z370 71),(R u57 Z1251 57),(R u62 Z2349 62),Z3632⟩,⟨Z618,(R u101 (R u65 Z1703 65) 101),(R (R Z2562 u58 58) u178 178),Z3963⟩,⟨Z796,(R u101 Z1896 101),(R u120 Z2792 120),Z4092⟩⟩,⟨⟨(R u84 Z179 84),Z1105,Z2217,Z3258⟩,⟨(R u26 Z450 26),(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),Z2389,Z3749⟩,⟨Z659,Z1754,(R (R Z2618 u59 59) u179 179),Z4004⟩,⟨(R u65 Z840 65),(R u101 Z1938 101),Z2850,Z4120⟩⟩,⟨⟨Z293,(R u71 Z1161 71),(R Z2270 u124 124),Z3352⟩,⟨Z512,(R Z1498 u94 94),Z2437,Z3896⟩,⟨(R u7 Z720 7),Z1817,(R u120 Z2679 120),Z4042⟩,⟨(R u84 Z894 84),Z2029,(R u57 Z2928 57),Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u84 Z997 84),(R u121 Z2100 121),(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u7 Z341 7),(R u120 Z1223 120),(R u62 Z2335 62),Z3500⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u95 Z1603 95),(R u57 Z2503 57),Z3945⟩,⟨Z775,Z1870,(R u62 Z2758 62),Z4070⟩⟩,⟨⟨(R u65 Z71 65),Z1056,(R (R Z2167 u74 74) u122 122),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u1 Z392 1),(R u121 Z1276 121),Z2362,Z3645⟩,⟨Z628,Z1726,Z2573,Z3968⟩,⟨Z800,(R u101 (R Z1904 u69 69) 101),Z2806,Z4104⟩⟩,⟨⟨(R u84 Z184 84),Z1125,Z2221,(R u120 Z3310 120)⟩,⟨(R u26 Z456 26),Z1381,Z2404,Z3756⟩,⟨Z687,Z1760,Z2643,Z4009⟩,⟨(R u65 Z851 65),Z1958,(R u120 Z2902 120),Z4130⟩⟩,⟨⟨(R u7 Z306 7),(R u71 Z1171 71),Z2276,Z3384⟩,⟨Z523,(R u95 Z1583 95),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3908⟩,⟨(R u95 (R u71 Z739 71) 95),(R (R Z1839 u44 44) u164 164),(R u120 (R u84 Z2686 84) 120),Z4049⟩,⟨(R u84 Z906 84),Z2052,(R u121 Z2938 121),Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u84 Z1009 84),Z2117,(R u57 Z3117 57)⟩,⟨(R u71 Z361 71),(R u120 (R u84 Z1227 84) 120),(R u62 Z2341 62),Z3522⟩,⟨(R Z594 u74 74),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R u121 Z2525 121),Z3950⟩,⟨Z780,(R u37 Z1880 37),(R u62 Z2771 62),Z4074⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1070 u69 69),Z2183,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z401 1),(R Z1282 u90 90),Z2373,Z3666⟩,⟨Z635,(R Z1734 u33 33),(R Z2591 u122 122),Z3972⟩,⟨Z804,(R u37 Z1910 37),(R Z2830 u56 56),Z4108⟩⟩,⟨⟨Z189,Z1129,Z2253,Z3321⟩,⟨(R u26 Z460 26),(R (R (R Z1468 u30 30) u31 31) u157 157),Z2412,Z3820⟩,⟨(R (R Z701 u74 74) u94 94),Z1765,Z2647,Z4016⟩,⟨Z871,(R u37 (R u7 Z1974 7) 37),(R u120 Z2909 120),Z4134⟩⟩,⟨⟨(R u71 Z319 71),Z1182,(R u101 Z2304 101),Z3390⟩,⟨Z531,(R u95 Z1588 95),Z2475,Z3919⟩,⟨(R u71 Z746 71),(R (R Z1844 u44 44) u164 164),(R u37 Z2703 37),Z4054⟩,⟨Z932,(R u120 Z2056 120),(R u121 Z2942 121),Z932⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u84 Z1020 84) u92 92),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3142 121)⟩,⟨(R u71 Z366 71),(R u57 (R u26 Z1242 26) 57),(R u62 Z2345 62),Z3547⟩,⟨(R (R Z598 u74 74) u92 92),Z1652,Z2541,Z3954⟩,⟨Z790,(R u101 Z1890 101),(R u120 Z2780 120),Z4084⟩⟩,⟨⟨Z159,Z1076,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u95 Z3246 95)⟩,⟨(R u26 Z443 26),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2382,Z3701⟩,⟨(R Z649 u69 69),Z1750,Z2607,Z3979⟩,⟨(R u1 Z814 1),(R u101 Z1933 101),(R u120 Z2837 120),Z4115⟩⟩,⟨⟨Z288,(R u7 Z1141 7),Z2260,Z3325⟩,⟨Z499,(R (R Z1473 u31 31) u157 157),Z2420,Z3825⟩,⟨(R u7 Z707 7),(R (R Z1791 u3 3) u33 33),(R u60 Z2661 60),Z4038⟩,⟨Z883,(R u101 (R u71 Z2000 71) 101),(R u57 Z2924 57),Z4141⟩⟩,⟨⟨(R u71 Z327 71),(R u84 Z1209 84),(R u101 Z2316 101),Z3430⟩,⟨Z540,(R u95 Z1592 95),Z2485,Z3926⟩,⟨Z758,Z1849,(R u37 Z2716 37),Z4058⟩,⟨(R u84 Z944 84),(R u57 Z2067 57),(R u121 Z3036 121),(R u84 Z944 84)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
