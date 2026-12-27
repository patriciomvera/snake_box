import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2429678 : Store4 := (node (node (node (node (node (lf 286725) (lf 12819243183) (lf 123710025212113) (lf 3293509)) (node (lf 14026940557) (lf 1531963) (lf 9150666052578913616040) (lf 3424633)) (node (lf 6375596059) (lf 15436677319) (lf 1657386792662171728) (lf 138553498501216)) (node (lf 56628540203047) (lf 6375923735) (lf 3285391) (lf 56628540203047))) (node (node (lf 13221798021) (lf 11216124826914795126800) (lf 1603340847750594628) (lf 3342673)) (node (lf 86321931657349) (lf 34638576148527) (lf 68727060930637) (lf 3506559)) (node (lf 53328528793629) (lf 8560262138234951729288) (lf 811059) (lf 53328528793629)) (node (lf 26940786663461) (lf 15101272265) (lf 3293455) (lf 26940786663461))) (node (node (lf 110511187370117) (lf 16174686353) (lf 1612345298024710182) (lf 3490145)) (node (lf 12215107735) (lf 17114325167) (lf 139104127590573) (lf 109962437656616)) (node (lf 15100813465) (lf 15906480269) (lf 8523849851) (lf 15100813465)) (node (lf 8560118009301034123400) (lf 68725987057741) (lf 3211559) (lf 8560118009301034123400))) (node (node (lf 918828891648401540) (lf 855785096552431766) (lf 136904835915945) (lf 3285391)) (node (lf 1286173) (lf 1613893) (lf 132507192090855) (lf 1966192)) (node (lf 10773348923200854310916) (lf 132506252353737) (lf 69827243663423) (lf 10773348923200854310916)) (node (lf 792728653582860428) (lf 8523620447) (lf 3424567) (lf 792728653582860428)))) (node (node (node (lf 1409359877) (lf 16040452267) (lf 1013431976714764448) (lf 3342663)) (node (lf 14027202705) (lf 94905178124557991190806554) (lf 109412288176133265261609002) (lf 3539321)) (node (lf 86441664369572614550798358) (lf 40136939708425) (lf 1657386792661942320) (lf 138553901154406)) (node (lf 96218610196643) (lf 1540282755513368598) (lf 3449251) (lf 96218610196643))) (node (node (lf 40133852209157) (lf 11879702697) (lf 130307766132933) (lf 3473751)) (node (lf 1237015) (lf 69823216705567) (lf 132507057873125) (lf 109961363914776)) (node (lf 53328528777233) (lf 1917132) (lf 3080313) (lf 53328528777233)) (node (lf 10920688686960707141640) (lf 14564270233) (lf 3391763) (lf 10920688686960707141640))) (node (node (lf 110512261243017) (lf 3959840787) (lf 130857454854310) (lf 3391845)) (node (lf 10330573015638421454856) (lf 140200551866543) (lf 1957999) (lf 131952670539816)) (node (lf 11208532131) (lf 62128917192781) (lf 8523833451) (lf 11208532131)) (node (lf 102816082665643) (lf 12839492372788972978204) (lf 3375401) (lf 102816082665643))) (node (node (lf 148437157003280) (lf 855785096552431766) (lf 132506789388457) (lf 3408241)) (node (lf 2214830101) (lf 1459221259950268420) (lf 132507192058031) (lf 102266795671606)) (node (lf 125905692598437) (lf 1080987069898653896) (lf 1720444884831944766) (lf 125905692598437)) (node (lf 1062944631225090188) (lf 8523603999) (lf 3178813) (lf 1062944631225090188)))) (node (node (node (lf 4630683653) (lf 8781505959783715651750) (lf 6913040483) (lf 3490121)) (node (lf 1812127763) (lf 12550750362) (lf 1941613) (lf 3391869)) (node (lf 14966595743) (lf 12101460469257547055112) (lf 132506789224625) (lf 14966595743)) (node (lf 127005338443943) (lf 6510288921) (lf 3178761) (lf 127005338443943))) (node (node (lf 40134926016521) (lf 97318390276241) (lf 1062977070777794724) (lf 3440987)) (node (lf 30238650343447) (lf 11732696719070832476190) (lf 130307900350637) (lf 1277980)) (node (lf 10805829789) (lf 6241755205) (lf 25233924184) (lf 10805829789)) (node (lf 128104447402149) (lf 136903761928345) (lf 3408153) (lf 128104447402149))) (node (node (lf 900812294652502148) (lf 30239992635415) (lf 132506789404901) (lf 3359079)) (node (lf 7969714099905612644488) (lf 12819308705) (lf 69826572574823) (lf 102266124582956)) (node (lf 1351717) (lf 62127843385361) (lf 2072701) (lf 1351717)) (node (lf 129205167022243) (lf 16980353229) (lf 3522857) (lf 129205167022243))) (node (node (lf 1187857) (lf 16711622839) (lf 136905372803273) (lf 3506545)) (node (lf 990879889489084564) (lf 13490495621) (lf 1080995317913796782) (lf 138550679928886)) (node (lf 1026915284316102788) (lf 1810649) (lf 17114710206) (lf 1026915284316102788)) (node (lf 7449485359) (lf 1843297) (lf 3326269) (lf 7449485359)))) (node (node (node (lf 13221568645) (lf 62125695672361) (lf 6913024035) (lf 3260747)) (node (lf 15944596496403) (lf 8388976669) (lf 59930565189677) (lf 3383707)) (node (lf 12819095703) (lf 128107132035269) (lf 1085498367650955440) (lf 12819095703)) (node (lf 819750800968704162) (lf 66526963769417) (lf 3162383) (lf 819750800968704162))) (node (node (lf 9740205152083120300036) (lf 132503030833297) (lf 61029808365639) (lf 3375457)) (node (lf 3691175955) (lf 17114325179) (lf 132507057823917) (lf 139648446742556)) (node (lf 123705863938201) (lf 15906513101) (lf 16711876792) (lf 123705863938201)) (node (lf 6789194545579406164104) (lf 1810525) (lf 3522841) (lf 6789194545579406164104))) (node (node (lf 95118293082253) (lf 1396146124410372118) (lf 136905372803303) (lf 3506535)) (node (lf 1269787) (lf 12752191648) (lf 69826438291503) (lf 1638472)) (node (lf 24741763391493) (lf 114912724066449) (lf 2072812) (lf 24741763391493)) (node (lf 7315267629) (lf 1826911) (lf 3211569) (lf 7315267629))) (node (node (lf 3288604689) (lf 16711622825) (lf 9150666052579048063176) (lf 3424627)) (node (lf 2214846487) (lf 1630279) (lf 62129856946257) (lf 139650460008506)) (node (lf 30239724216359) (lf 1613973) (lf 3187075) (lf 30239724216359)) (node (lf 7449468967) (lf 12986944728738600517712) (lf 3547567) (lf 7449468967))))) (node (node (node (node (lf 141839281831940) (lf 16040468655) (lf 123710025113761) (lf 3342661)) (node (lf 11879456905) (lf 4228341811) (lf 1925227) (lf 3449251)) (node (lf 4228112407) (lf 1884359) (lf 1657386792662171696) (lf 131956697071716)) (node (lf 10846928735012546469922) (lf 188022797303878) (lf 3326211) (lf 10846928735012546469922))) (node (node (lf 7231862348606289805445) (lf 97318524526761) (lf 1603340847750594596) (lf 3359063)) (node (lf 10537345173) (lf 34638576148511) (lf 68727060930605) (lf 3539327)) (node (lf 53328528793625) (lf 8560262142083443753096) (lf 203417839222834) (lf 53328528793625)) (node (lf 26940786663433) (lf 16711950553) (lf 3326223) (lf 26940786663433))) (node (node (lf 110512261111941) (lf 3959873587) (lf 1612349146650951718) (lf 3514795)) (node (lf 1253401) (lf 17114325151) (lf 130307497500845) (lf 123156577386536)) (node (lf 15100813457) (lf 1712209) (lf 8389615723) (lf 15100813457)) (node (lf 8560118009301034107016) (lf 53332555702301) (lf 3227943) (lf 8560118009301034107016))) (node (node (lf 918828892453707908) (lf 104465954168998) (lf 128108608430249) (lf 3309935)) (node (lf 18143888236565) (lf 55530505183301) (lf 140203907735787) (lf 2031736)) (node (lf 95119098552483) (lf 123709085524113) (lf 69826438225983) (lf 95119098552483)) (node (lf 1062946280693907620) (lf 6510338079) (lf 3506487) (lf 1062946280693907620)))) (node (node (node (lf 2483101701) (lf 12819226791) (lf 1013431976714698912) (lf 3375433)) (node (lf 7674638256168252833928) (lf 12752216234) (lf 16040960235) (lf 3187075)) (node (lf 10805829787) (lf 44535120453641) (lf 1657386792527724592) (lf 136355548954736)) (node (lf 100616656707747) (lf 1777753) (lf 3482023) (lf 100616656707747))) (node (node (lf 40134925950981) (lf 132503030849705) (lf 130307766132901) (lf 3490135)) (node (lf 17044108140563) (lf 69823216672815) (lf 139104396091627) (lf 131951596797976)) (node (lf 53328528744465) (lf 1679437) (lf 25233924184) (lf 53328528744465)) (node (lf 1333088032240467976) (lf 16711884953) (lf 3195157) (lf 1333088032240467976))) (node (node (lf 756688309946753156) (lf 1499191) (lf 1071984270166769830) (lf 3424613)) (node (lf 10330573015638421438472) (lf 140200551866527) (lf 62129856929895) (lf 138549740404776)) (node (lf 11476967587) (lf 53331750395921) (lf 8523833435) (lf 11476967587)) (node (lf 102815948431523) (lf 15101305037) (lf 3408169) (lf 102815948431523))) (node (node (lf 1302673) (lf 104465886920854) (lf 136904835899593) (lf 3441009)) (node (lf 6241394717) (lf 13758963909) (lf 140203907735727) (lf 109963377180726)) (node (lf 125905424130181) (lf 1008921229187940496) (lf 1720444884026638398) (lf 125905424130181)) (node (lf 1062946280693858444) (lf 140202833862815) (lf 3195197) (lf 1062946280693858444)))) (node (node (node (lf 4630814725) (lf 1450033) (lf 7181475939) (lf 3162443)) (node (lf 3422740499) (lf 3959791645) (lf 62129722712165) (lf 3416479)) (node (lf 10671579287) (lf 12101460473106039095304) (lf 1085498367919587504) (lf 10671579287)) (node (lf 127005875314855) (lf 8120901705) (lf 3211529) (lf 127005875314855))) (node (node (lf 40134926082057) (lf 132503030833321) (lf 127558718357668) (lf 3490139)) (node (lf 2080579607) (lf 12819325111) (lf 139104127639725) (lf 102265050841116)) (node (lf 10805829785) (lf 7315628109) (lf 136904835801273) (lf 10805829785)) (node (lf 101716705222823) (lf 1117015867454455960) (lf 3424537) (lf 101716705222823))) (node (node (lf 1155085) (lf 34638307581975) (lf 136904835916005) (lf 3408231)) (node (lf 7969822190145161576596) (lf 12416589985) (lf 62129856897071) (lf 139649520484396)) (node (lf 24741763391523) (lf 62128917192721) (lf 8389501021) (lf 24741763391523)) (node (lf 1053944579064422562) (lf 14832738461) (lf 3326251) (lf 1053944579064422562))) (node (node (lf 2214731785) (lf 101717107875993) (lf 136905372803241) (lf 3539313)) (node (lf 990879889489084556) (lf 15369609413) (lf 1144046262788374702) (lf 109963645616186)) (node (lf 1368103) (lf 1777861) (lf 17114579134) (lf 1368103)) (node (lf 4228243499) (lf 53332689952801) (lf 3162431) (lf 4228243499)))) (node (node (node (lf 11074117765) (lf 62125695672337) (lf 1876069) (lf 3342667)) (node (lf 15944596496389) (lf 173726729863196) (lf 68727060930661) (lf 3408255)) (node (lf 14966841503) (lf 114912455598217) (lf 1085497268139327664) (lf 14966841503)) (node (lf 1035923583082487970) (lf 53332287234073) (lf 3211535) (lf 1035923583082487970))) (node (node (lf 84122371432581) (lf 11879653521) (lf 61029808136231) (lf 3408225)) (node (lf 3691241495) (lf 12819292335) (lf 139104396091597) (lf 1376296)) (node (lf 10805813393) (lf 14027432077) (lf 136904768684216) (lf 10805813393)) (node (lf 8560118009301034123428) (lf 68725987057755) (lf 3522847) (lf 8560118009301034123428))) (node (node (lf 95118293049477) (lf 1396149973036613654) (lf 132506789404873) (lf 3391851)) (node (lf 102815008792731) (lf 12752126112) (lf 13503521126143666995246) (lf 1835104)) (node (lf 55528357437477) (lf 132506252353741) (lf 2072796) (lf 55528357437477)) (node (lf 7315234853) (lf 6510338139) (lf 3309873) (lf 7315234853))) (node (node (lf 5436088337) (lf 16711622809) (lf 8855486620552901755048) (lf 3252619)) (node (lf 4228128799) (lf 6912811079) (lf 62129856946225) (lf 131954818023496)) (node (lf 56628003282983) (lf 14832836805) (lf 3195139) (lf 56628003282983)) (node (lf 7449600047) (lf 12986944728738600517664) (lf 3178821) (lf 7449600047))))) (node (node (node (node (lf 1335429) (lf 11745452199) (lf 1013431976714764496) (lf 3211591)) (node (lf 14026940553) (lf 4228341803) (lf 7449976939) (lf 3473785)) (node (lf 6375596055) (lf 1646665) (lf 13577312605488510795824) (lf 138553766936676)) (node (lf 10847144907794660253730) (lf 188022797303830) (lf 3350935) (lf 10847144907794660253730))) (node (node (lf 1122313) (lf 11879702701) (lf 1603336999258325028) (lf 3408215)) (node (lf 10268876933) (lf 69823216705591) (lf 68726792429645) (lf 92369177608216)) (node (lf 18143888220177) (lf 181426532859980) (lf 2039929) (lf 18143888220177)) (node (lf 26940786647049) (lf 15101272217) (lf 3440913) (lf 26940786647049))) (node (node (lf 92919001391241) (lf 3691405347) (lf 128108608413863) (lf 3539297)) (node (lf 10330573015638421454868) (lf 105015911309487) (lf 9298240007368016167116) (lf 125355600674856)) (node (lf 2617548835) (lf 53331750395977) (lf 8389615707) (lf 2617548835)) (node (lf 1400875) (lf 68725987057693) (lf 3309863) (lf 1400875))) (node (node (lf 253969) (lf 104465954168982) (lf 136905372803301) (lf 3342703)) (node (lf 2214830107) (lf 55530236715013) (lf 132507192090799) (lf 2064508)) (node (lf 125905424130211) (lf 132505178546321) (lf 1720444884832075870) (lf 125905424130211)) (node (lf 8707655931444491223180) (lf 69825498701855) (lf 3522871) (lf 8707655931444491223180)))) (node (node (node (lf 4630585349) (lf 16040452263) (lf 1013431976446263456) (lf 3424585)) (node (lf 1812111379) (lf 12752216218) (lf 16040943787) (lf 3219847)) (node (lf 10805829783) (lf 44535120437257) (lf 132507192074417) (lf 138554572243056)) (node (lf 127004935774371) (lf 6510288969) (lf 3547567) (lf 127004935774371))) (node (node (lf 22541666230281) (lf 16174686383) (lf 129757943210180) (lf 3539287)) (node (lf 30238247673875) (lf 69823216672799) (lf 132507057873069) (lf 136349643374616)) (node (lf 10625473221738958618640) (lf 5436448837) (lf 25233924184) (lf 10625473221738958618640)) (node (lf 1333091880732508168) (lf 123709622395033) (lf 3227925) (lf 1333091880732508168))) (node (node (lf 900803498022609028) (lf 34638307680295) (lf 127558852591782) (lf 3506533)) (node (lf 88520954929289) (lf 140200551833775) (lf 69826572574827) (lf 139649252048936)) (node (lf 11476983971) (lf 62128917192777) (lf 8523833403) (lf 11476983971)) (node (lf 129205167038635) (lf 16980386013) (lf 3424553) (lf 129205167038635))) (node (node (lf 1433745) (lf 12416639145) (lf 136904835899561) (lf 3457393)) (node (lf 6241361941) (lf 125907840344261) (lf 140203773485287) (lf 125356540198966)) (node (lf 125905692565637) (lf 1080978823225868432) (lf 140203773386943) (lf 125905692565637)) (node (lf 3288719399) (lf 15034212510) (lf 3244349) (lf 3288719399)))) (node (node (node (lf 10000343173) (lf 62125695688749) (lf 6778806307) (lf 3195211)) (node (lf 10109040946669330530323) (lf 8389091373) (lf 68727060930667) (lf 3441021)) (node (lf 12819095707) (lf 12101460473106039078920) (lf 8892402629997261095088) (lf 12819095707)) (node (lf 127005875298467) (lf 5973286937) (lf 3326217) (lf 127005875298467))) (node (node (lf 9740061028098951421956) (lf 11879686289) (lf 129757741613220) (lf 3178845)) (node (lf 3691192343) (lf 12819325103) (lf 139104396091621) (lf 109961632350236)) (node (lf 15100813471) (lf 14027432133) (lf 16712007896) (lf 15100813471)) (node (lf 128104984289445) (lf 6376104027) (lf 3473689) (lf 128104984289445))) (node (node (lf 9887797121271134789636) (lf 1396149973036711974) (lf 128108608659657) (lf 3424615)) (node (lf 7969822190145161576584) (lf 104465954111648) (lf 69826572574767) (lf 1490998)) (node (lf 55528088969251) (lf 12396644407632368042000) (lf 1711436586065690716) (lf 55528088969251)) (node (lf 1417261) (lf 16980353181) (lf 3522861) (lf 1417261))) (node (node (lf 3288473609) (lf 136901614297241) (lf 132506789159081) (lf 3359091)) (node (lf 990879889489035404) (lf 15369543813) (lf 1144045712696983726) (lf 125356808634426)) (node (lf 30239321546787) (lf 1810629) (lf 140203706269886) (lf 30239321546787)) (node (lf 7449468971) (lf 53332555800657) (lf 3277119) (lf 7449468971)))) (node (node (node (lf 13221601413) (lf 62125695639569) (lf 55531981545509) (lf 3178833)) (node (lf 1243008891726479364) (lf 173731159048220) (lf 62129722662989) (lf 3441023)) (node (lf 8191210140627843104918) (lf 8560262142083443769540) (lf 1007715) (lf 8191210140627843104918)) (node (lf 1035927981531652258) (lf 66526963769369) (lf 3244303) (lf 1035927981531652258))) (node (node (lf 92918464454789) (lf 16174686377) (lf 1612349146651181126) (lf 3440993)) (node (lf 100615985504407) (lf 12819292319) (lf 132507057627309) (lf 100066832859176)) (node (lf 15100813469) (lf 13758931085) (lf 136904768684216) (lf 15100813469)) (node (lf 8560081976655523119240) (lf 53332555816989) (lf 3178785) (lf 8560081976655523119240))) (node (node (lf 112711552966797) (lf 105015777091735) (lf 132506789404841) (lf 3211631)) (node (lf 10604478619) (lf 104465954111648) (lf 13503584177088541573166) (lf 1867876)) (node (lf 55528088969221) (lf 123709085556881) (lf 16980476124) (lf 55528088969221)) (node (lf 90673421184014633310388236) (lf 69825498701915) (lf 3359031) (lf 90673421184014633310388236))) (node (node (lf 5436219409) (lf 136901614182553) (lf 9150634525732254580904) (lf 3375481)) (node (lf 6375612447) (lf 179227241021511) (lf 62129856716849) (lf 138551887888456)) (node (lf 56628540153895) (lf 14832672917) (lf 3227907) (lf 56628540153895)) (node (lf 11879702699) (lf 12986944728738332016672) (lf 3195205) (lf 11879702699))))) (node (node (node (node (lf 1327236) (lf 12819226795) (lf 8302034753247350751392) (lf 3227975)) (node (lf 11879587985) (lf 4228341787) (lf 7449960547) (lf 3506553)) (node (lf 6375858207) (lf 44535120453701) (lf 13577312605488510795824) (lf 139653278580836)) (node (lf 10847144912193109418018) (lf 188022394503190) (lf 3416479) (lf 10847144912193109418018))) (node (node (lf 22541666164741) (lf 132503030849709) (lf 1603340847750348836) (lf 3424599)) (node (lf 10537312389) (lf 69823216705583) (lf 68726792429613) (lf 1245208)) (node (lf 53328528777241) (lf 1925325) (lf 25233924184) (lf 53328528777241)) (node (lf 1333091880732508196) (lf 16711885001) (lf 3358995) (lf 1333091880732508196))) (node (node (lf 110511187435657) (lf 3691405331) (lf 130857454854342) (lf 3375461)) (node (lf 10330573011789929414664) (lf 140200551866551) (lf 9298226494919463764140) (lf 126455112319016)) (node (lf 6644080675) (lf 62127843418185) (lf 8389615675) (lf 6644080675)) (node (lf 10994736874783114616866) (lf 68725718491165) (lf 3326247) (lf 10994736874783114616866))) (node (node (lf 385055) (lf 101167352037526) (lf 132506789388489) (lf 3375473)) (node (lf 6241361947) (lf 1459208065542299652) (lf 140203907735783) (lf 2080894)) (node (lf 125905692565667) (lf 132506252353681) (lf 1720444884832075838) (lf 125905692565667)) (node (lf 1062946280693907596) (lf 8523604059) (lf 3359035) (lf 1062946280693907596)))) (node (node (node (lf 2483200005) (lf 16040583343) (lf 1013430876934635680) (lf 3457353)) (node (lf 3422724115) (lf 104466155389082) (lf 130857723322538) (lf 3375485)) (node (lf 12819112095) (lf 12101460473106039095364) (lf 132507191877809) (lf 139654083887216)) (node (lf 100617059377319) (lf 8120967257) (lf 3383707) (lf 100617059377319))) (node (node (lf 40133852274697) (lf 11879686313) (lf 129757943210148) (lf 3391835)) (node (lf 1677910035) (lf 11732412989545260630046) (lf 139104127639781) (lf 138548666662936)) (node (lf 10625756950164884652048) (lf 7315529805) (lf 25233924184) (lf 10625756950164884652048)) (node (lf 1333091880732491784) (lf 136904298930329) (lf 3375385) (lf 1333091880732491784))) (node (node (lf 900812294115631236) (lf 34638307680279) (lf 130857387475110) (lf 3539301)) (node (lf 6789122479188201341064) (lf 140200551833759) (lf 62129856929839) (lf 1409068)) (node (lf 93469629776035) (lf 53331750363153) (lf 8255266875) (lf 93469629776035)) (node (lf 129205167055019) (lf 15101304989) (lf 3457321) (lf 129205167055019))) (node (node (lf 11678236816) (lf 12416639129) (lf 128108474212521) (lf 3482023)) (node (lf 720662262378037388) (lf 15369576645) (lf 140203773452463) (lf 131953610063926)) (node (lf 1026915284316102818) (lf 1080987069898653840) (lf 17114710238) (lf 1026915284316102818)) (node (lf 4228259887) (lf 17047478430) (lf 3277117) (lf 4228259887)))) (node (node (node (lf 11074084997) (lf 62125695688745) (lf 7181492323) (lf 3244363)) (node (lf 1220629) (lf 8389091357) (lf 68726792478821) (lf 3359103)) (node (lf 14966579355) (lf 128107132035271) (lf 1085498367919390896) (lf 14966579355)) (node (lf 127005875364007) (lf 8120901657) (lf 3178765) (lf 127005875364007))) (node (node (lf 9740205143287027277828) (lf 16174686381) (lf 1892455) (lf 3318163)) (node (lf 30238650327059) (lf 12819325087) (lf 132507057823949) (lf 125354795368476)) (node (lf 10805813401) (lf 14832771277) (lf 16712007864) (lf 10805813401)) (node (lf 128105521160357) (lf 12765696389844770185242) (lf 3490073) (lf 128105521160357))) (node (node (lf 86321394720901) (lf 1396149973036711958) (lf 128108608659625) (lf 3457383)) (node (lf 7969822190145161560200) (lf 12752191664) (lf 69826438324327) (lf 1523770)) (node (lf 55528357404707) (lf 12396716465226405969936) (lf 16980476124) (lf 55528357404707)) (node (lf 3288703013) (lf 1135030266232406172) (lf 3178801) (lf 3288703013))) (node (node (lf 5435957257) (lf 12416524441) (lf 136904835670185) (lf 3391859)) (node (lf 1302559) (lf 1026932878649892996) (lf 1974385) (lf 131953878499386)) (node (lf 56627600613411) (lf 1810581) (lf 3162371) (lf 56627600613411)) (node (lf 4228243495) (lf 53332555735073) (lf 3350935) (lf 4228243495)))) (node (node (node (lf 11074183301) (lf 11215841098488869093392) (lf 59930162274341) (lf 3244369)) (node (lf 1243008891927830532) (lf 1564735) (lf 62129722662957) (lf 3473791)) (node (lf 1318945) (lf 7969930299079227113608) (lf 1007667) (lf 1318945)) (node (lf 1384489) (lf 66526426767385) (lf 3260687) (lf 1384489))) (node (node (lf 110510650499205) (lf 132503030800529) (lf 1612349146651181094) (lf 3473761)) (node (lf 10604445847) (lf 17114325175) (lf 139104127590605) (lf 102265856147496)) (node (lf 10805780625) (lf 15906611405) (lf 136904768684216) (lf 10805780625)) (node (lf 8560118005452542083208) (lf 68725718605853) (lf 3178789) (lf 8560118005452542083208))) (node (node (lf 918820095555379332) (lf 105015642742935) (lf 136904835915977) (lf 3244399)) (node (lf 12483543195) (lf 12349472928) (lf 13503584176538450182190) (lf 1884262)) (node (lf 55528357404677) (lf 132505178579089) (lf 2089087) (lf 55528357404677)) (node (lf 97318390292621) (lf 53332690034719) (lf 3408183) (lf 97318390292621))) (node (node (lf 82209907429036952849055752) (lf 1116994424628641944) (lf 9150666052579047833768) (lf 3408249)) (node (lf 2080595991) (lf 1638599) (lf 62129722499121) (lf 126458870415456)) (node (lf 56628540137507) (lf 120960776175764) (lf 3252619) (lf 56628540137507)) (node (lf 11879702695) (lf 12986944727638820388896) (lf 3227973) (lf 11879702695))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c461a483c307fd 0x1c4e0c084d3087d 0x10fc38ac52104a9 0x52c003471782fa) (w 0x11740c981c08e33 0x166434585d68e37 0x1c7e349867e8e3b 0x16142c147218d22)) (q (w 0x19ec30b45838006 0x1c8e00183250afa 0x15f2392c3d10651 0x166a2bec0030afe) (w 0xc034857b0d1a 0x1c9e23985368aff 0x1942394c6990bb9 0x1ca433e46518d32))) (q (q (w 0x1cb61d585388e57 0x1a4c348427584ea 0x79c0a581d28e5f 0xafc2b941d383d6) (w 0x161c33b85228e63 0x1cce13c87268cef 0x163c39ac67d0a51 0x8dc16d47378bba)) (q (w 0x1cee09d806e8e73 0xfea39ec14d0339 0x19fc294473f878a 0x16142d145878b0e) (w 0x1640f5458580d2 0x10fc29082588b47 0x166434585908e83 0x148a3a1c0690072)))) (q (q (q (w 0x14da33ac58f0cea 0x594003474584f6 0x1d260be843e8e8f 0xca23a5c4910ab1) (w 0x1a0c31344bf897e 0x17823a7c69d0e9b 0x1d4634e85e18d06 0xfea257c4af097d)) (q (w 0x188c1c244bf87c2 0x194433e458f8b1e 0x1d5634186808ea7 0x191c34bc6990d2d) (w 0x17962c685e48c8f 0x199a32ac6830ca9 0x1a4c31d47578d2e 0x190c320463b8d22))) (q (q (w 0x1d6622985368c83 0x1c923adc3d50ab5 0x1564259c55b0966 0x1d7623285348e4b) (w 0x2fa1b9c3730865 0x1d7e13182670232 0xc942cd868d0c29 0x134c265876180d2)) (q (w 0x177434c85ae8ec7 0x172639485c88bbb 0x14d23b2c46d0a7d 0x8f428c476788a6) (w 0x192e341864a8ed3 0x14fa3b5c2ef0859 0x14fa3b6c3a708ee 0xbbc21943b18762))))) (q (q (q (q (w 0x14ba3b7c46f0a7f 0x5a421947718716 0x1dd626085588ee7 0x19223bbc38f0a55) (w 0x162431e45878b0e 0xca23bdc3ff0ef3 0x1a4c324477d895a 0x1ba3c0c6690eff)) (q (w 0x1c7c32447838452 0x8a40c781c08c93 0x1e1e15d82608f0b 0x43e100810f00dd) (w 0x1ba3c3c18f0f0d 0xafc2b842b7856e 0x109620884248f13 0x58c11181890379))) (q (q (w 0x161e2c384248313 0x1a123c5c67f0a4d 0x139c2b8478d8b16 0x6fe0c981be8f1f) (w 0x1e4624883b90aad 0x156a255c4ab0651 0x5a40e14793879a 0x63c03747958466)) (q (w 0x1e6615982648f2f 0x1e6e0e081490385 0x1e7616082c300dd 0xdfa255c4bb0955) (w 0x11c429a479f85de 0x9f423b83b088e3 0xec61f0856884fb 0x1ba15bc2b5056d)))) (q (q (q (w 0x47223bc2c90596 0x12cc2ae411d81b6 0xa2a3d0c3d50967 0x185419247a3858a) (w 0x1e9e26885008f4b 0x14e23d4c20b0381 0x7243d147ab84f6 0x1624340852a8f47)) (q (w 0x1eb615282568b13 0xc3a3d7c51f0ad1 0xa2a3d8c31100ee 0x122c279820f0412) (w 0xc0c23182fe8f67 0x1ede1a9850a8f6b 0xc923dcc4110845 0x1ba2bcc5790c26))) (q (q (w 0x1ba309c0870406 0xb042b847bb86ca 0x904116806e8f7b 0x8ae115806e845b) (w 0x1ba3dfc4e10891 0x138422347c1817a 0x5ac17a84328f87 0x1f1e22a853e8f8b)) (q (w 0x17d23e4c08700dd 0xb722fac59f0cc2 0x4fc11d87cb84ee 0x5bc00281708f9b) (w 0x5c6159828c82df 0x6aa311c6990c45 0x5f40d347cf82fa 0xb7c161873a8fa3)))))) (q (q (q (q (q (w 0xe64296473b85ae 0x1f560be82548fa7 0xc4a3ebc39f0a61 0x190c2db47d9869a) (w 0x3143edc6870b6f 0x1f6c06347dd8a62 0x1f6e019839f0fae 0x9523efc11301bd)) (q (w 0x18623f0c1790542 0x6ba2c0c3250b02 0xbcc21a461982b2 0x1f960c582628fc7) (w 0x6e23f3c4750a35 0x84c16a40cd819a 0x1fae22b842e8fd3 0x14d23f6c0330195))) (q (q (w 0x1dfc2e547ef88d6 0x185e30b83248b97 0x10ba3f8c34d07fd 0x1a0c2e647f388a2) (w 0x1fd632487b88b9b 0x64c13147f78a4e 0x1cae395852c8ff3 0x173a2c5c58b0b9d)) (q (w 0x1e3629885cf8f1a 0x117c29a47fb834e 0x1ffe08b80de8ffb 0x10f2396c27b0e59) (w 0x200e17d88018822 0x16e22cdc59b00d1 0x1a0c2d9458d8b1a 0x16e61cd87f08b67)))) (q (q (q (w 0x1a23f8c12707fd 0x1ba10fc21f0e3a 0x110238ec235044a 0x2d412b480585f6) (w 0x62e0c5875e900f 0x15fa3afc17304cd 0x1a02404c0b1015a 0xd343bdc5310ef6)) (q (w 0x20360c782629017 0x1a46348871f0a55 0x108a38fc34f0625 0x172e20887d10b96) (w 0x32230dc61b0649 0x1e1a3e8c8070bba 0x1de4313478784da 0x1de627384468c4f))) (q (q (w 0x1a0634086830cd5 0x17fa407c0b5018d 0x15dc00145ff8cf6 0x15042b445778d16) (w 0x204e1ed83829023 0x78240ac1cb029d 0xb7240bc1630396 0x119c2164819847a)) (q (w 0x20761a6850a9037 0x19f240fc0450115 0x8ec3c148218c46 0xaf415d806e8f07) (w 0x98c05e87969047 0x5a4218479784ca 0x209613b82de8863 0x1462413c11f05b5))))) (q (q (q (q (w 0xb6a414c45b09ce 0xa7c16d482b8572 0x20be25e8516905b 0x167a418c3810881) (w 0x17d4034459f8cc2 0x874158c2b10beb 0x13b42b84661842e 0x10c625c84309067)) (q (w 0x16f62cc868b0b79 0x1a2096c069025a 0x132428045bd8b7a 0x20de2738512906b) (w 0x20e61f483e70ec1 0x150429487210aa9 0x20ee0e6828a8e43 0x197241ec6970cf9))) (q (q (w 0xc9426d86150d1a 0x18560e5828a864b 0x89e11c822700dd 0x155241fc3390115) (w 0x21062a086918d22 0x179a043c087021d 0x15ec001410f8d32 0x6460c882108007)) (q (w 0x41c10e85f5055d 0x140c10b85650a06 0x167c034457b8ace 0x179e05a83848b3f) (w 0x13442fac411087d 0x211615f82dc9087 0x1e1239ec2050e79 0x11a43ca478584da)))) (q (q (q (w 0x1eb612187ac8f2b 0x1a23cbc2730f2d 0x1664034459d8b3a 0x1a62d080688b33) (w 0x25203fc5a500fd 0x169c04a45a18b52 0x4262dd8108812b 0xeda2d2c62f076d)) (q (w 0x18c41db45a78c66 0x122632d8488876f 0x252291c6790a45 0x19bc30740958d32) (w 0x16ee33786568b53 0x1842307c66f0cd9 0x190c31546118c86 0x169e32185a68c57))) (q (q (w 0x16922d0c6930b41 0x1a4c24445a58d26 0x1836341860c8913 0x1752291c6830a45) (w 0x17e42e845d58bf2 0x4262fc81088ba3 0x16622f9c68b0be5 0x1a342d545998d16)) (q (w 0x17ae34685ea8b57 0xa2fcc68d0bf9 0x1a343d240038d1a 0x181e33d86068bfb) (w 0x170a2d6c67b0b59 0x18dc30045c38cf6 0x1a631b80688c03 0x171a2cac5f70b29))))))) (q (q (q (q (q (q (w 0x17dc2e945c78bee 0x17c62fb85f08ba7 0x79a2fbc3991015 0xf84408462f8efa) (w 0x1bc06d828e8c63 0x104c33a4633856e 0x89411a86328c6f 0xf601e808a8c67)) (q (w 0x190e1c983970d51 0x1f2a32bc3630115 0x2f4132465b845e 0xacc13782d50e3a) (w 0x19be02c81e08cdb 0x6ba33cc1130181 0x116429a467b82b6 0x5d40a981aa8d07))) (q (q (w 0x1a2e10c850a82a7 0x15ca346c1751011 0x5e4346469387b2 0xcc1cd87d88d1b) (w 0x1e9622c85368d33 0x16d23e5c3490ec1 0x198c26d47d98b52 0x9c0d5480b80d2)) (q (w 0x3140168808908f 0xcc0d748498196 0x213609580ca9097 0x213e1ee83e50ec1) (w 0x19aa428c4110881 0x5f442848538c1a 0x167430382fc90ab 0x2166268856690af)))) (q (q (q (w 0x17f242dc2f9061d 0x80c278485d899a 0x15943a783828407 0x113410684f290bf) (w 0x153442c4861888e 0x2196229842e90c7 0x19c2433c54d0761 0x1e0428148698c82)) (q (w 0xe1431185ae8f03 0x21b60ad842290d7 0x21be17c84c9088d 0x9aa438c2710a6d) (w 0x1c72439c1730152 0x21d616f82d9057a 0x1d5c281487784e2 0xbb6176881a90f3))) (q (q (w 0x108a154c2a90ad1 0x159240dc4930826 0x13542b3487b89a2 0x2172153c54d054e) (w 0x217628585030692 0x21f62a683e50551 0x15a2097c5bd025d 0xaa22dec0fb01fa)) (q (w 0x16f4062854d020a 0x4c0d742a98a9a 0xcc0d5487f804e 0x166c26786169103) (w 0x6b2441c0030afa 0x166a005c1a70016 0x2176285885d06a6 0x166a442c1550845))))) (q (q (q (q (w 0x15c2443c2ad0556 0x84c16d4889853e 0x1b8425a86dc9117 0xb409280ca911b) (w 0x223e15f8262824b 0x140a151c2a304ad 0x61c0d644cf899e 0x6bc0a281ac9123)) (q (w 0x9c0ae81ae9127 0x5862df8160912b 0x16fe12a868d04ad 0xe1a30cc0270c31) (w 0x1054442468d8c46 0x40c07f8288910b 0x87403d850a912f 0x128625085549133))) (q (q (w 0x32244dc4cd0acd 0x88244ec1230162 0xa9414445db8bb6 0x22861528566913f) (w 0x6a244fc243113d 0x94c0d641a9830e 0x185c20a857c9147 0x133e10b84ce914b)) (q (w 0xa8a0b0c57702c1 0x1f82151c2430162 0x104c21047e18486 0x107620e8674914f) (w 0x22a60fc81f1034d 0x168a455c41310d9 0x117c36f45a3846a 0x1d4440348ad8db2)))) (q (q (q (w 0x1d46152824310ce 0x140c1a983490ec5 0x121c33a47638a16 0x22be106819890cf) (w 0x1592458c4a710d9 0x188c34b838310de 0x22ce1f0856490df 0x140245ac5b30c79)) (q (w 0x22e62b288b78eae 0x8e611c835f105d 0xd7e32c862b0705 0x20be2f1862b0709) (w 0x22ee05a839704b6 0x22f617385f90b25 0x22fe12282470005 0x56c10c849f0b95))) (q (q (w 0x2cc057857e8b97 0x230e0e8814e9183 0x1f02455c4991155 0x208c1318265032e) (w 0x147c2b347c184de 0x9c04d80ca918b 0x23261388538918f 0x1bc2115c23f0455)) (q (w 0x1562465c6e90a8e 0x5b400344b5896a 0x16a431f48cd82ce 0x233e43c88b28c7f) (w 0x1962257c4af0ab1 0x1c4c40448d18c56 0x2356255855891a7 0x14d246bc2fb0d19)))))) (q (q (q (q (q (w 0x8ec16f48d98746 0x10f246ec13b11b7 0xe9c3fe435f86be 0x237e24f85028ffb) (w 0x156a470c34d0a11 0x118429b48e38772 0x239e311838291cb 0x10f2474c2f90711)) (q (w 0xe441c248eb8ca2 0xd4c3e548ed816a 0x23be2a585648f97 0x213a478c54b0ec1) (w 0x134442c856b0a92 0x1e463c8850a91e7 0xff2478c54911e1 0x147421e48f587b2))) (q (q (w 0xd341fe48f790b2 0x23ee38e82d691f3 0x9aa468c8d10711 0x147434848fd832a) (w 0x200e26888028d23 0xfe247fc4d11001 0xc4a31dc5550c76 0x214c284490185f6)) (q (w 0x240e01883511202 0x1cfa482c1730885 0xd343d34907824e 0x135426687609213) (w 0x243626985089217 0xf9c26882fb10bd 0x244628e8554921f 0x11b429b49138842)))) (q (q (q (w 0x4c441188fa88db 0x43413248fb8276 0x14362868788922b 0x1d8248bc2fb070d) (w 0x18921edc3e307b6 0xdfa312c5550e5e 0x22fc12c49198772 0x247604c857c9237)) (q (w 0x16342e888a30191 0x142c42983149147 0x6b42e4825a90a7 0x21e643c85668b93) (w 0x166a48fc58d0d45 0x14842204921917e 0x18a42f285bb04b2 0xe5417d83870c5a))) (q (q (w 0x22d40644923816a 0x5e40ba857e916b 0x142c30785b48aff 0x2496095821d0192) (w 0x144a493c2790a71 0x1d4c22149298466 0x24b6324852c9257 0xff2497c2fb0705)) (q (w 0x15c2498c07700e6 0x24ce273856f0236 0x24d603a80770a15 0x1eee41489330f75) (w 0x20a625c8169085d 0x1ba49bc4b90ed5 0x157249cc13b0262 0x7b421f44bb8976))))) (q (q (q (q (w 0x5cc0de41ed83e2 0x6fe13981be9277 0x1b423dec4ef0f79 0x192421146d1893e) (w 0x15dc2fd82e68c93 0x8b416087ba8aef 0xfe22fdc9330f1e 0x14aa3ddc3bd07ba)) (q (w 0xf6439f4933873a 0x9a605e8268927b 0x8ec114882300de 0x22924a0c277127f) (w 0xd341fc48a58826 0xef41ee83fa9287 0x251e324852c928b 0x82c0a749498a42))) (q (q (w 0xa5c35c4207840e 0x42c3e4420b8df2 0xd7c28e885e8217 0xd7e17d838d07c2) (w 0x1d1a35cc021000d 0x111418046f982d6 0x28c1d4837e888b 0x2fe08980be90bf)) (q (w 0x134434786510be9 0x1a3e24d85410aaa 0x19042aa84ff07f1 0x1a8634d86a10e5e) (w 0x22cc27e84fb0c75 0x1a862a083e10d42 0x221c2cd83e50ad1 0x253624d87b89297)))) (q (q (q (w 0x233a4a7c2b305ad 0xa5436748cf89a2 0x10f24a9c6e512a3 0x255617d80b511a2) (w 0xb7c16b82c11271 0x25662a0856492af 0x466133811904c5 0x99e17182e50e45)) (q (w 0xe224adc4111009 0xd3c1fe46278c4e 0xd7e268835e92bb 0xb5c16c82291271) (w 0x2586053800692bf 0x258e0c782c504c5 0x1e124b2c2b304c5 0x6ea4b3c06d009a))) (q (q (w 0x63c1148967002e 0x242c45c49678f0a 0x150424d83c10776 0x126c1f0863a9173) (w 0x18ee1a6839b0a82 0x140a4b4c4570899 0x15aa10ac49f042a 0x64c4b448b7916e)) (q (w 0x1ec03c850692d3 0x25ae19a836c8a0f 0x3524b6c35f0db1 0x35603580450182) (w 0xc3a491c17d1245 0x1f64064430f869a 0xd3c09583130fb3 0xb4013892092df)))))))) (q (q (q (q (q (q (q (w 0x25c60a6819a9243 0xbb232bc0590cad 0xb3c48a42ed896e 0x245614a86d6859f) (w 0x259a486c2171219 0x152c487496784da 0x25561ca8954921f 0x24924b7c39b12dd)) (q (w 0xbc4b7492586a6 0x240e10e890292df 0x123a492c02d1249 0x25ce0e684ad09c2) (w 0x20523bec4bd0ef9 0x1ebc3ea481582c6 0x996137826492eb 0x25de208892d10d9))) (q (q (w 0x73e15a81cf0515 0x3224bcc0690cc5 0x15924bdc12b005a 0xa424bec56903f6) (w 0xce4289497f83a2 0x13443c049818a32 0xad615a828e8f03 0xa2a4c1c83d0761)) (q (w 0x1d5429449858572 0x159427c83f8930f 0x213a4c4c54b07ba 0x9524c5c21d042e) (w 0x158c1c1498d854a 0x188c32887d50886 0xe4c298867d0e52 0x1c7a4c7c17d05f6)))) (q (q (q (w 0xcfc2ad471f8062 0x126c21349918ab2 0x265626183289327 0x18be0f384bd0c5d) (w 0x18bc045833906d1 0xb4415b805903ce 0x1402881cb0a6e 0x266608a806e932f)) (q (w 0x19bc02681890522 0x72c002899702c6 0xa4410389988313 0x19be0e581630cde) (w 0x113a4cbc059056d 0x266e245899985fe 0x11dc3d9c7b31331 0x1b449c808a88ef))) (q (q (w 0x266c19484770672 0x18bc215814908f6 0x19bc02881e703c2 0x265c0e580050312) (w 0x10ae25889948313 0x6260e586330311 0x11de0b384c30fc5 0x18ba0c4c1890c29)) (q (w 0xa4408a8997044e 0x205a337c1cb0516 0x1f8e4cb81cb0c66 0x34406b825d0cf1) (w 0x21c100806f0106 0x9ec29d425d822a 0xae41d587b308f6 0x79c0f0842b0292))))) (q (q (q (q (w 0x265c33787e304ba 0x28c1d5828b0522 0x23620c4c1cb0312 0x5243d9425d88f6) (w 0x14ee0e581e703c2 0x804203808900dd 0x4541f7853b010e 0x14ee0e5828b0522)) (q (w 0x7a60b3842b03d1 0xf3c15c853b04b9 0xa2c4cb81e90cde 0x6260e581890746) (w 0x205c118820700dd 0x265c08a818902c6 0x6260e5828b0522 0x58c40b81b3029d))) (q (q (w 0x3d20d9c1cb0eda 0x782103c37906ea 0xa2c4cb82318c66 0x117c181425d8396) (w 0x81c191c323063e 0x80403780830112 0xc0a041c3a7010e 0x1b82043c3170892)) (q (w 0x1a7c30786df0f4e 0x80636d85410762 0x1c241f084d1116d 0x1b9c10087010e1a) (w 0xadc32b829f0572 0xca42458087089e 0x1e8419183430672 0x124412e81490cde)))) (q (q (q (w 0xa4408a808303ce 0x72c1458997040e 0xada041c189074e 0xf3c2034087810a) (w 0x25340be86ec8403 0x17443bf86df0356 0x1bfa103c6a30d36 0x1504103863110b2)) (q (w 0x54437386e50dc2 0x804012829f0566 0x974041808707de 0xa4408a899703d2) (w 0x1e840e5828b0cde 0x2532103c189074e 0x1b3436386310c8e 0x1b0c36286cb0d92))) (q (q (w 0xa7c1f78201040e 0x9740a88083010e 0x4544cb81e90366 0x72c145866f0522) (w 0xae43d08189074e 0x14e2041c1cb0516 0xa2c3fe808305a2 0x20e0e58189074e)) (q (w 0x18ca043c7f50a51 0x63440a41898396 0x8064cb86148367 0x8040e581490461) (w 0x8c624d8720840f 0x13344c983310b01 0x159c3bf85ef076a 0x1a7433f829b1022)))))) (q (q (q (q (q (w 0xa044c385290e42 0x1b9a12ec541053e 0x38436e825d130a 0x79c24886e303aa) (w 0x1854103814f02a2 0x8040f481890106 0x62431786e10396 0x1e8437281cb0402)) (q (w 0x62613889648107 0x14020f3c7810f71 0xadc4af41e9869a 0x1cdc4c6420191ba) (w 0x2b412c42078486 0x1a1c29640ad848e 0xcc0ed81ae84bb 0xc5e129838485a3))) (q (q (w 0x96a191c2431319 0x9cc3f2433982fa 0x6660a6819886eb 0xde61a9812907f9) (w 0x1c8222fc17d1085 0x9b4131453b8772 0x1de03b85088c5f 0x702323c3e1105d)) (q (w 0xbda044c0850112 0x37c07740198032 0x19be17983288caf 0x322361c29f04c1) (w 0x23ec43b46c58206 0x1b3647183fa8d8f 0xfe2376c2f106fd 0x19bc21946ff86ae)))) (q (q (q (w 0x113c3da84488e03 0xee01d80d68e13 0x24a2386c1950899 0x4cc037476d88ba) (w 0x5b421a4781827e 0x25040e0416d85ea 0x64c4a047a18326 0x1ed61e983288f67)) (q (w 0x65e0cb82c504d5 0x1f8e4be83250ac9 0x25723fac1730ff5 0x40c1c248158252) (w 0x20be33e8526902f 0x9ac14582050335 0x195c08a80ee8337 0x9ac0a6828a8caf))) (q (q (w 0x21de4108384829b 0x6ba0a6c14d0335 0x8144b8419b9262 0x19f245bc28b04c6) (w 0x162434e48d991ce 0x237643b852a8b13 0x236617d88d90a4d 0x6e2471c6410d0d)) (q (w 0x25b437048e7831e 0x24a60a2844091f7 0x1daa4a0c07d07f9 0x119c18e495d88ce) (w 0x1044458446785de 0x12a6254832892bf 0x25764ae82ed85da 0x1daa4b8c9310359))))) (q (q (q (q (w 0xbec46842ed85da 0xe0a468c95b071a 0xc824c2c2fb071a 0x1244c6c2ef08de) (w 0x115c37c81be932b 0x1be64718526837f 0x1a5c21f851d10f5 0x16a434248e38ca2)) (q (w 0x25d24cbc3110b53 0x10fa4bac7290d2e 0x112a4ccc6770ac2 0x25024cdc4c902e6) (w 0x1c54418494180f2 0x1ca40be89750672 0x52445748318ca2 0xbda457c44d088e))) (q (q (w 0x1474324401d803a 0x5f44ad42f78a56 0x25d600580368c93 0x17d24cec8c504a9) (w 0x45406e45f582fa 0x8e020802281bb 0x45648588f10acd 0x1612471c4d111c5)) (q (w 0x136c19286650696 0x374148434b8f96 0xe344a140dd8516 0x10dc181429187c2) (w 0x194434b88f68607 0xc42bf438d89a2 0xcc419984268aff 0x152c1ee856891ef)))) (q (q (q (w 0x267e2ca86209287 0x10fa4d0c4c90a29 0x188437f443f83ee 0x16fa310c585109e) (w 0x71414446ff917e 0x269625c851a9347 0x1b5a3a7c74f0f5d 0x127c0f349a78486)) (q (w 0x24ac29341e782b6 0x26a646c82fb0ac6 0x35a4d5c58910b1 0x92433a49ad808a) (w 0x3d402d8006935f 0x224c44849b18106 0x21ce43980c89123 0xd524d9c8bf04ad))) (q (q (w 0xcbe2818509065e 0x720ccc2050331 0x114449b401d867a 0x1dce22b8772840b) (w 0x1e82414c4511051 0x8640f347a184da 0x3fc3d7825683cf 0x3fe34b87290202)) (q (w 0x1ca426a81791339 0x231440341018d2e 0x268a0bcc7290d2e 0x171c33248c581b2) (w 0xee052803a8b8f 0x10f22bfc02b0afd 0x2941bf493789a2 0x294376499d85ea))))))) (q (q (q (q (q (q (w 0x5e44cd825a8ddb 0x14d20bcc0b50e52 0x188c497499b88e6 0x3d400e837e9347) (w 0x26de05380f4936b 0x10f24dcc0b50d19 0x22bc1b949bb882e 0x12dc21649bd88a6)) (q (w 0x201c3a788ec937f 0x24406246478c8e 0x12c00b853e8123 0xbbc190831d010a) (w 0x191a00bc3a708d6 0x12e05a839107c2 0x202218ec391097d 0x95412b818102fe))) (q (q (w 0x606475867c82ff 0x1592190c3930a4d 0x694064446b9342 0x14fe0ad81a6897f) (w 0x826246820909e1 0x1f9a246c7d90621 0x1d4c29644f186ca 0x1d3e49186d88c8f)) (q (w 0x1d4e2aa851d0845 0x1ba3ecc42b0869 0x245a0e9c1d300b2 0xbec4dc462b8c56) (w 0x23b604d891c91d7 0x10d248bc66f137d 0xa4246491d8cde 0x12c4217448d85ca)))) (q (q (q (w 0x12de25b851a9343 0x10824bcc97909b9 0x191c4ad49bf8662 0xd4408a46478726) (w 0x3ec36249c1868e 0x270e0a482628d8b 0x19d24e2c0990195 0x324004809d011e)) (q (w 0x11a44d24009818a 0x15ac0f788f0811f 0x86429f409d8aca 0xe0c05d88568a7f) (w 0xf842f349a5870a 0x27261758328938f 0xad649c81c90569 0xae43ce80570cad))) (q (q (w 0x195e26589ba80af 0x1d1a4ddc3e10711 0x272e3e387478f8a 0x15c24e6c3650a31) (w 0x187a104c28b0412 0x125c2aa461f8bfe 0x85c3b045438a86 0x222419c49cf843a)) (q (w 0x9640fd89209113 0x24860be83390bea 0x2746017812b0191 0x22824e9c29f1365) (w 0x8740d648a18a9a 0x110a018c03113ab 0x1c22269c4d302f6 0x1ac20b7c16f0292))))) (q (q (q (q (w 0x1d1a4ebc6e5052e 0xeda3a3c76f08de 0x4fc16f43b78a46 0xb5c09f82b68a47) (w 0xac18949d985be 0x1d842cd83450006 0x8742cf402b8e3e 0x1a44211459f842e)) (q (w 0x7ec05c802a8d23 0x106420b871504b2 0x204c22183e30a42 0x5f417d8985100a) (w 0xb460ec82d08057 0x3ca38fc49b0841 0x16c4db42b5856a 0xb6415e87829027))) (q (q (w 0x1244420498585be 0x276e3958806936f 0xd0c288882707f9 0xff41dd834a8a23) (w 0x209e2b184cd07f6 0x145c2ba83d90a21 0xb6c49c84eb0a26 0x40615581008a23)) (q (w 0x15524eec4a30d15 0x19922a2c5450776 0x8dc28845958b2a 0x199623288708a23) (w 0x1b1a4efc27713b1 0x8d415b46c784e2 0x70a4f0c2df05b2 0x26524f1c04904ee)))) (q (q (q (w 0x27428449958752 0xff440a81211216 0x1eec14883e10786 0x87428549e5869a) (w 0x1dfc3a949e786a6 0x261c33f86950ea7 0xdf406b49e98a52 0x1e8c3c0437b86f6)) (q (w 0x8f416d437d8cda 0x171e2e384de93d7 0x276416c823b056d 0x2f413249ed84ee) (w 0x1b3608f86cc84cb 0x962349c6930709 0x1d40d549ef8876 0xcec1b640758ff6))) (q (q (w 0xb64117827e8677 0x11a428d49f185b6 0x1d6436f49f3847a 0x11fe21b847e8eb3) (w 0x1b7a22cc4590dbd 0x1c6c36f445188a2 0xc0621b83008e37 0x13d223cc43708f1)) (q (w 0x139c36f44f5886e 0x111e22386de89cf 0x1b7a226c44d0dbd 0x112c36f44498892) (w 0x113e22786de8897 0x1cf20cec4370339 0x116c36f473d886e 0x115622a86de88b7)))))) (q (q (q (q (q (w 0x1b7a23ec43708f9 0x118436f446388c6 0x115e22b86de88c3 0x1b7a22ec45d0dbd) (w 0x10dc23d445388a6 0x64e0c986de88f7 0x1b7a270c4e10dbd 0x13bc36f44ed89da)) (q (w 0x13a627486de89df 0x1b7a0cac1950dbd 0x1d9c36f418d831a 0x1f1e3e386de8ecf) (w 0x1b7a3bcc7790dbd 0x219436f41918322 0x20de41b86de90cb 0x1b7a3e0c7c10dbd))) (q (q (w 0x17ec36f486f90de 0x239647286de8bf7 0x1b7a3c7c78f0dbd 0x1fcc36f47fd8ffa) (w 0x1efe3df86de8fe7 0x1b7a47ec8fd0dbd 0x1ef436f486190c2 0x6ce0d986de8f7b)) (q (w 0x1b7a4b9c9730dbd 0x1c2436f4205840a 0x1e863d086de8e13 0x1b7a386c70d0dbd) (w 0x20cc36f47738ee6 0x20a641486de9067 0x1b7a3b6c76d0dbd 0x1ecc36f47f98ff2)))) (q (q (q (w 0x65e0cb86de8f67 0x532457c8af0dbd 0x6fc36f414d886e 0x22de21b88b6837f) (w 0x1b7a4b4c9690dbd 0x1a0c36f417982f2 0x1f0e3e186de8d07 0x8224dec9bd0dbd)) (q (w 0x1fac36f4209886e 0x5be0b786de8fd7 0x1b7a3d2c7a50dbd 0x10dc10146df9396) (w 0x2a4361838c8407 0x140a21bc2fb11ae 0x16f41fd46c38432 0x114c21949cb87ca))) (q (q (w 0x26464c883288867 0x3760e5808301b9 0x27d60d581d70359 0x1c724fbc23b103d) (w 0x27664f089d90266 0xb640ff810d0f91 0x1a62086c2b3129e 0x31a0ffc5b90c7e)) (q (w 0x9e4236463f815e 0x1f2613c88e488db 0x1fe2472c0b50f59 0x20f429449f984e6) (w 0x228626888a113f7 0x134417d8905086d 0x75c28144378ca2 0x90441141db83b6))))) (q (q (q (q (w 0x241613782d905be 0x1fe63fc80451045 0x241416b82bb0f01 0x27fe2a689aa93fb) (w 0x26144a781fd0215 0x42e159828b02e2 0xa320fec19304c1 0xaec3cb494f856e)) (q (w 0x1e5a15dc781027e 0x35c3cbc0451046 0x9dc1b883770576 0xdc621b882e8577) (w 0x42a1bbc88d0ab1 0x11543b5410b84da 0x7660ec8426911b 0x8b2500c4e70add))) (q (q (w 0x27f64fe8a038266 0x1c740ef80db0569 0x15042b341df8c66 0x18ce0b9844c856b) (w 0x281623180490f41 0x26b2503c13f0f81 0x208c13149ad827e 0xb9c30f83549413)) (q (w 0x104433a4355865a 0x1c6e3fc871a8c3f 0x1e040c780cd0f0d 0x1fe60be8206819b) (w 0x822226c2f90899 0xbfc4de42098572 0x114c43888ae937b 0x1f3c18488549417)))) (q (q (q (w 0xe0a42ac5870f9f 0x1ff417f4a0d90ae 0x283e1c9892e8ffb 0xc8239ac6510e69) (w 0x1b6a410ca0f1042 0x16a429647938f26 0xe7c0198313141f 0x1fae0b487ea9423)) (q (w 0x277a509c23d13bd 0x118c36f4a158426 0xe861d086da8dbf 0x1b6a09ec13d0db5) (w 0xebc36d43a38746 0xf361e686da875f 0x1b6a1d2c3a50db5 0xf3c36d41398272))) (q (q (w 0xf2e1e586da879f 0x1b6a1adc35b0db5 0x100436d43eb87d6 0xd861b086da8803) (w 0x1b6a1b1c3630db5 0xd9c36d44038806 0xd761ae86da86cf 0x1b6a1d6c3ad0db5)) (q (w 0x4d436d41418282 0x50e0a186da826b 0x1b6a207c40f0db5 0x102436d4405880a) (w 0x102e20586da8813 0x1b6a203c4070db5 0xfc41f6440d881a 0xda61f8836887db))))))))) (q (q (q (q (q (q (q (q (w 0xdaa1b7c3f106dd 0xfc41d9436b87e2 0xf5e1f883d68767 0x10c21f8c3a90dd9) (w 0x9b44c2443188d2 0x1bb609f89f68db7 0x21124c2c2771359 0xe6c4e8484584e2)) (q (w 0x274613789fc935b 0x33238dc2770e35 0xd8428d40cd84ee 0x194433e83208a37) (w 0x27f61e5840e93ef 0x285e1b181430819 0x201250cc23d05ad 0x110250dc52104a2))) (q (q (w 0x2412128c52104a2 0x50c411444193a2 0x2746039812e920b 0xca250ec4c9088d) (w 0x17e41734a1f8796 0x22f645e80389443 0xb9c511c5ff0c2d 0x50c12082da944b)) (q (w 0x21664fd8858944f 0x50c15b4a298a82 0x14624f0c9e105ae 0x11d428d422b8456) (w 0x28ae25380868a37 0xf261e485790c69 0x159231ac49b13d1 0x50c037483d907a)))) (q (q (q (w 0x89c28b4135826a 0x1f9e11987e6844f 0x24d4006830d06a9 0x8640d784270a16) (w 0x17443bf849f02b6 0x261c344867f0cd6 0x50c36d430d8a52 0x17e44a549e99046)) (q (w 0xd4c006851d05ce 0x21b4213834d0692 0x17443bf850b035e 0x19fc335869d0202) (w 0x14a44c3867d0d12 0x8640ad849f061a 0xb9c30086628bf3 0xd341a4800d09be))) (q (q (w 0x6bc45488ab084e 0x17443bf850b0a06 0xc34344867f0cd6 0x56c24f8529130e) (w 0xfb20d7c5cb0432 0xf6c4974601822e 0x1e9c3ab886287b7 0xe4c1f088d88cc7)) (q (w 0x5fe038817e8eaf 0x1012431c2b70515 0x1404436c3d90686 0x60246cc4d110f6) (w 0x155a0c0c32105f6 0x13a40c84557879a 0x13a601689d48323 0x251a423c15d108d))))) (q (q (q (q (w 0x251e208815b093e 0x252e136819312c9 0xae411a89510dad 0x254616f82d90f3a) (w 0x274606289d1018d 0x9b411e89e905ad 0x27a61f0894093ab 0x25c2516c14105b9)) (q (w 0x136a4b8c3e113d2 0x17f432f83330a16 0xbf41fc86050c0e 0x152c2a483830696) (w 0x183c1d8856b13d2 0x1a1431186970c82 0xe3c298867d0d0e 0xfe2032c06507c2))) (q (q (w 0xcc41e4433380f6 0x1944988129062a 0xfe41fe86110c62 0x7e41c1843b0696) (w 0xe1405d87af04aa 0x1ca4311856b0a92 0x14ac34386410a96 0xf841c786970762)) (q (w 0xd4000818480cb 0x171419883150afe 0x1a44d288f10b22 0xd2c1fc80650b32) (w 0x1a1c21d86110c82 0x954295838303f2 0x2ec05c854b0a92 0xe141d8856b0f5e)))) (q (q (q (w 0xe3c39486230d2e 0x1dda000c04b07c2 0xa42000c0010cfa 0x35a01ac38f0df2) (w 0x1b82032c0490752 0x265436e40bb9426 0x4a635386bb0db2 0x4a4509835f0dc1)) (q (w 0x1b5c35d83030d4e 0xd2e129858e830b 0x1aea1afc6511086 0x1b5c1af86a70176) (w 0xe3c0c285270cfa 0x61600082a507c2 0xe0c28e84391165 0xd7e34b862307c2))) (q (q (w 0x2664127c24f0709 0x19fc311865106be 0xf260be85310cfa 0x41f0838f030a) (w 0x61405a88dc830b 0x1b220c2c3e1071e 0x24ca21cc45708a2 0xf841c780b510ee)) (q (w 0xe3c4f4819a89b7 0xd2c33e419b87c2 0x41c783e10a56 0x17f4433809c8697) (w 0x4b43dd83c311e2 0x1a5c18583f907fa 0xf84311838307c2 0xd2c0d581a7134a)))))) (q (q (q (q (q (w 0xaac156819b110e 0x1a242e884db030a 0x188c12786870c82 0xf84000852b0cfa) (w 0x54c001419b871e 0x54e0d2822102b2 0xd2e15583e11349 0x19dc09683c311e1)) (q (w 0xc2c0a383f907fa 0x54c00581ad0006 0xe141c180b904a6 0x221c2cc85d70696) (w 0xf8412782ab055a 0x54e18b8970828f 0x136c0c28001028e 0x190434485d10cfe))) (q (q (w 0x14ac33e86230d0e 0x51e0cd838f07c2 0x1a5c4f2812d11f1 0x1a1430786870c82) (w 0x188c4d283e10cfa 0x54c0cdc3e10cfa 0xaac15683e1028e 0x174426d81850002)) (q (w 0x188c34386410d12 0x51e1c7852b0cfa 0x5cc12988e90895 0xc5e19983fa82a7) (w 0xcce35f8a190ded 0x27a418b83530f21 0xaac15683e10336 0x190426d81850002)))) (q (q (q (w 0x149c342860f0d0e 0x1b3416d4185871e 0x66e35286ab047a 0x66c13b80bb0665) (w 0x149c3438641030a 0xa7c15284db028e 0x1aec1c783e10002 0x271c35340bb828e)) (q (w 0xf1431186b110be 0x124429588410cfa 0x1b941c784550ed6 0xf220a3c2ef0176) (w 0x61600083e1071e 0x93c1c489ef1165 0x19f439486230d2e 0x61409480b51266))) (q (q (w 0x41f0838f0606 0x61605d86e50a82 0x51c3b583b9136d 0x1b941c7818508aa) (w 0x51e20d83050176 0x18820c2c2770401 0x210418b849b094a 0x2d4096419b8a86)) (q (w 0xd5c17e83fd1376 0x1d8430e860909ae 0xf842cc85851216 0x1a9c4e4885e8403) (w 0x116c0a98259016a 0x1324127848309ae 0x94c21d83888667 0x194433f835f1332))))) (q (q (q (q (w 0x14ac33e8623049e 0xd2e1c783e10002 0xaac37083330649 0xc9424d885c864b) (w 0x1ac410089e90696 0xee41e283bb0782 0x190430788b30336 0x1ca431186970e5e)) (q (w 0x19f433f86870d0a 0xab41f0838f0a56 0x1b742a080010556 0x2ec3728305028e) (w 0x66e1148780828f 0x12141a285a50ec1 0x205442083f901ca 0xf841c783c50e7e))) (q (q (w 0x179c09640e58a82 0xf841c783fb062e 0x80600082ab055a 0x114435d88b10db9) (w 0x9640a9829b08ba 0x17ac05a848709ae 0xa94443812d0ec2 0x132412782ab055a)) (q (w 0x1b742288152864b 0x1b3c4c7867b12e2 0x28c0c289b10d76 0x24c44f4812b0d4e) (w 0xa9436b811f064a 0x1dfc34485d10e52 0x1ac426483e1049e 0x8041e083bb0772)))) (q (q (q (w 0xab4155867f01ca 0x150434b88b30002 0x19f431186870c82 0x51c36c838f0a56) (w 0x14520a9c0bb0dca 0x8b436e834108a2 0x1aec06d88ab0652 0x28c0c280f501e2)) (q (w 0x220c2c483026e 0xa6c0c286a7016a 0x16ac2f5848709ae 0xd0c1a788870ec2) (w 0x1b5c1f0815307fa 0x1dfc344858d054a 0xeec1dc86b10992 0x19fc07282010782))) (q (q (w 0x22cc00082ad0556 0x1a1c32085410d2e 0xe3c295867d0c46 0x2ec37281470db2) (w 0x77c25186ce8013 0x47c4f482db10ba 0x183c45988271216 0x1a1435886970c82)) (q (w 0xeec1e0867d0d0e 0xd429383b9078a 0x1b6400488fb0dc2 0x1b9436b8541028e) (w 0xab4152829f071e 0x605d80010556 0x121c17e86070c2d 0xd606d822c8013))))))) (q (q (q (q (q (q (w 0x158433a835f0011 0x18142a485fc8013 0x1a5c00482fd1166 0xeb41b084668013) (w 0x3961cb882e8177 0x51e1d08361081d 0x276a01ac03501e1 0xd8c2074153872e)) (q (w 0x77e0c98708830b 0x302100c1650edd 0x21406b80d104de 0xa961bf896b00d6) (w 0x15342b384c90e11 0x27e414f82bf0e1e 0x1a5c0c9894b0dee 0x1c2c1c985270cfa))) (q (q (w 0x1ecc38d8a050df6 0xc9c1b483a485fb 0xf406b81df09e6 0x2814003801f0036) (w 0x4fc03687b30e36 0x9cc4fc82bf0f82 0xbdc2a686d08037 0x149c33e86970ace)) (q (w 0x77e15d855c807b 0x1b8c36e803d0dcd 0x11840df894b05fa 0x159c10542bb8f42) (w 0x1a5c3bf84230a3a 0x126c28086670cd2 0x82c1c986fc8417 0xd0c17e86e30dba)))) (q (q (q (w 0x35c0518063103e 0x122c0ef82bb0716 0x5bc26484f3064e 0xafc00d800502c6) (w 0x281413989f9053e 0x5443d9871b1296 0x1b43d08461037e 0x1f0200dc7c1027e)) (q (w 0x6e00d816f808a 0x1ecc00d816f0371 0x33200dc2730326 0xb52066c6db0336) (w 0x1e04067416f9046 0x1b8a0dfc2730f0e 0x110423c41df84ea 0x82e00d81df0a4a))) (q (q (w 0x82a13ac0cd02ca 0x33413a800702d6 0x5041d280d682d7 0xc7c19b836e8417) (w 0xea41f8820b130a 0x861818021003e 0x9cc0a0837b081d 0x18c376816e84eb)) (q (w 0x18e13980650146 0x5be3bf867f0eed 0x162445942bb884a 0x1bd42a6838f05fb) (w 0x132414582bb0e0e 0x4fc3c088230422 0x6c066815100c6 0xafc3f2406383be))))) (q (q (q (q (w 0x52c0b1827500c6 0xb8435c831905d6 0x11bc06681b1036a 0x223a031c2730752) (w 0xd8c504414b84e6 0xc0c1d4831f04e6 0x198c37a41b58036 0x8463dc87070e06)) (q (w 0x1c0c37a838f13fd 0xe3c01e42758e0e 0x1b8424f86d309a2 0xacc0b7821104ea) (w 0x6c0b18375053e 0x1c0ef80cd02a2 0xc7c1a181b50296 0xc0c01083a900c6))) (q (q (w 0x6c40b5847508de 0x6e00d80cd04e6 0x1e6a010c2bd04d1 0x3341398149127e) (w 0x70412f82d4807b 0x7c0df80bd0f06 0x1e040668273000e 0x1e5c00d803d0f0a)) (q (w 0x7e11188e68037 0xb7201ec2ff089d 0x1a7446c4063826a 0x194432a83b90cce) (w 0x126c2a0845f0d1e 0x46c1f640bd82fa 0x5260d08502819b 0x14f20a5c3a30ecd)))) (q (q (q (w 0x58e13c84730746 0x1de20b5c4e9025d 0x233a0b7c4590ffa 0x208a0d8c5410d42) (w 0x122c43241b580e2 0x6fe2238861115e 0x19d41c3809304cd 0x16dc12e409382ee)) (q (w 0x1084183850083bf 0x84620884d111fe 0x87a111c1930c5d 0x434131425d80fa) (w 0x97e0a08146821b 0x1402134c22d05b5 0x1e3a12ec50304ba 0xf644104273853e))) (q (q (w 0x229c20884de84eb 0x3342b842bb8842 0x287428040cd8ade 0x1c7a18cc4910852) (w 0x3ac3ee432584ce 0x129430d433381da 0x87a1a2c5430aaa 0x10921a5c50103e2)) (q (w 0x340654357925a 0x422065c2e70022 0x2c605880ff07ca 0xdfa07fc9750359) (w 0x231c424435f8766 0x188c127825886c7 0x1fc2127c8bb0e52 0xab4058436f878a)))))) (q (q (q (q (q (w 0x66c4f640b18246 0xdd615c85708337 0x1ab21bdc3510a15 0x1b521c4c39b0732) (w 0xf2600d83c38002 0xbf6268854d05f9 0x6ba1f2c21b0f6d 0xf7c2fe44298bf2)) (q (w 0x213c26e89790cba 0x1044428843d03f2 0x10ee0fb818287bf 0x23ba21fc1fb087d) (w 0x1ec06443dd87ba 0x1a242c6802f0626 0xba203dc6870c22 0x1c9436743139446))) (q (q (w 0x150445980bc8897 0x117c32a869d09a2 0x11864568534817b 0x17d426480b51111) (w 0x117c37385df0ca6 0x90c33b445f8ca6 0x2f437344678a8e 0x119c36b86e10412)) (q (w 0x104413d86a708be 0x1aec23088c90daa 0x2f6370853904f2 0x1b9439285cb0d9d) (w 0x118446486d5017a 0x14e413c86bb0dc2 0x2f43f786dc817b 0x25f431040bd8db2)))) (q (q (q (w 0x11c405e4209862e 0x258435840bd8db2 0xaee15d850288bf 0x1ac2230ca1f081d) (w 0x21b2233c6cf0d8e 0x155428085650772 0x150434a866b0d3a 0x4bc476859c88e3)) (q (w 0x212c20e8666890b 0x8742838315049a 0xab4242835109d2 0x9361ca80330556) (w 0x96c29081a10845 0x324126880710f2 0xcc1ca80b5018e 0x211c404424d910a))) (q (q (w 0x93212dc25309d2 0x17342f0860d0c96 0x1b5435384710b66 0x93636e849b0a82) (w 0x22fc0718415076d 0x1d8409784850772 0xd441a3840f110e 0x47c44588530686)) (q (w 0xe5405a80c9018e 0x126c2a086a70066 0xa7c26684d50dba 0x38e2b186d5055a) (w 0xdfc1dc86250709 0xe5405a80c7012e 0x1b5407182e1076f 0x126c2a086a70066))))) (q (q (q (q (w 0xc52071c5630dba 0x184444a84fd072a 0x264c327864d0ba2 0x1076019815d05ca) (w 0x1a9c2b183950709 0x1dfc2c5888504b6 0x16bc2d885b50c46 0x1b54353841d01c6)) (q (w 0x93426a86dd0936 0x204448f83b681c7 0x91c133425b8a82 0x19cc2f28175100e) (w 0x273c1a8850b0b92 0x96c1f483e71072 0xb8424d8033016a 0x5d636e86a705c6))) (q (q (w 0x5742df81a106f5 0x1c7c21385210e2a 0x1a7c2f2877f0c1e 0x68624d86a30d36) (w 0x87439486ff0b35 0x270418a88530c16 0xe541f483e7083a 0x38c0ba81a11022)) (q (w 0x126c12684d5099a 0xcc46486dd0daa 0x1a9c05e89270d76 0x1e4c37240e38f56) (w 0x6861d787aa82eb 0x2f2126c3d10975 0x155a12dc6d9074e 0x8dc36743518956)))) (q (q (q (w 0xede49186d4875f 0x1b6220ec6a704e2 0x1d3c0b74471874e 0x5be39986bb074e) (w 0x9c436a827b0d4e 0x121e49186ba890b 0x5be15f816f0da9 0x5bc255c72d0d4d)) (q (w 0x1b5428682d682df 0x14dc39386bb1246 0x1b640b783ab0d4e 0x5be24287a5074e) (w 0x2f434187ab0839 0x5bc29c86bb02de 0x3320b7c16f1336 0x114c22343ab8992))) (q (q (w 0x13243c486d51246 0x5bc37082ff11c2 0xbec34c441d860a 0x1b8420e866b0c1a) (w 0x282c219448582de 0xbe417084850867 0x19ac3068699062a 0x67c1a6838b083a)) (q (w 0x1076019816f0dc2 0x254429986330359 0x17441b786b11272 0x1a6417c86710c82) (w 0xd34335860d0f7a 0xcc339816f0dc2 0x13b419444858716 0xf462ad83d1019a)))))))) (q (q (q (q (q (q (q (w 0x1412242c4850dca 0x20721d5c74b0756 0xeac37244bb8936 0x1b841a683ab8976) (w 0x107620e86dd02de 0x19ac242860d1201 0xd341c58033083a 0xf6a20ec16f0dc2)) (q (w 0x195c21e81f905c6 0xbec4ad802f061e 0x188c328860d1202 0x1b841a686670cd6) (w 0x1b743e4841102de 0x11b436e83ab08da 0xd341c5841d0d76 0x18aa187c16f0dc2))) (q (q (w 0xb3c1f643ab816a 0xeac36a8731108a 0x184434c86bb04f2 0xb3e17d816f0dc2) (w 0x166a1edc62711f1 0xf641f1857513a6 0x2d44b7848d07b6 0xae44d3825687b7)) (q (w 0x47c16e841d853e 0x1e2436a80b507b6 0xf6e0b786e104f2 0x11ec32488710da9) (w 0x7b426483db0d76 0xb3c2f18659087a 0xc141c5841105f6 0x5bc20d830f0426)))) (q (q (q (w 0x90c09387d083db 0xae439d86d70d62 0x2d42b8829f0582 0x111c29987890daa) (w 0x84c182838b05fe 0xc3c3e486bb0066 0x13121edc1ed059f 0x1440e98059107e)) (q (w 0x204c415879d0586 0x1d6c3da893905b6 0xdbc434850088f7 0x264437244858936) (w 0x13b423d86b1090a 0x1b3c1ed84c909de 0x7b43e486bb0432 0xc141c580c30836))) (q (q (w 0x84c0b786e1069a 0x11b421941ed861e 0xbe418a82e105f6 0xf1431e81ff0c1a) (w 0xd341c5812706de 0x1b3c3ba86e50066 0xc3c23686bb0432 0x5bc37081ed0dba)) (q (w 0x14400a805683ff 0x16426183690116 0x20ac3ce82c303a6 0x13bc276893905b6) (w 0x1b5418280c3090e 0x1aec10c86cf0d8e 0x1b840f686dd08da 0x1ac4187821302de))))) (q (q (q (q (w 0x1b5424382cf03fe 0x1b3c0ff86b10d8e 0x1b7423686bb0432 0x5bc370830f03da) (w 0x5d200ac3a308e2 0x1aec49186e507a2 0x232436a853904f2 0x26d2028c015017a)) (q (w 0x31c0648097023e 0x132420e857080af 0x16d4394860f0a02 0x3320e9c34d0b5e) (w 0x74c02b87b509da 0x33636e849b060a 0x1ac409388b506dd 0x336019834d019a))) (q (q (w 0x20cc3de813508c1 0x188c20e869283a7 0x2d41ca85af0e52 0x1bc1ae832883db) (w 0x20cc2b981d307d6 0x3a406441d38f7a 0x1ac40f680c701d3 0x7b601980b5072a)) (q (w 0x74c20e85dd00ad 0x14406681ed079e 0x1aec01989230ece 0x14e436a8279016a) (w 0x5bc37083951192 0x12ac00a80bd060a 0x1464eb86d6802b 0x18ea02bc453037d)))) (q (q (q (w 0x1ac43ad86e51172 0xe6c4d680c9024e 0x1f2435d8033069a 0x21ac12d80150dce) (w 0x1f2415680570dba 0xbfc4b6804b07c2 0xe6c27b824b060a 0x2d400a86e704b6)) (q (w 0xacc086879880af 0x2f602b86d504e2 0x18ec14a83c508cd 0x1b5413887590dba) (w 0x96c182896d00ae 0x2f436b80150dce 0x6ac0aa88c0819b 0x2a4130817309d2))) (q (q (w 0x15a406488c7053e 0x1a5c2c685d112fa 0x49c1fe86390c8a 0x334372875b0d62) (w 0xcc05e86d70a9a 0x1d643e486dd0d76 0xf8402b86d504e2 0xe6c1a6830512da)) (q (w 0x12ac00a86e704b6 0x1d7a05ec1a100af 0x21d436740cd8152 0x121c13c8764821b) (w 0x15c1d188c90daa 0x2f605e86a704b6 0x38e0ba83a301c5 0x15c00a86e7017a)))))) (q (q (q (q (q (w 0x1b9c02b80e2817b 0x15c05e814b002a 0x15c3ae86e080af 0xc1449189bc817b) (w 0x1aec05e86d504b6 0x2f602b86e10cca 0x2f4071c7450d4d 0x1ccc02b86e108ca)) (q (w 0xdaa05ec0570dc2 0x5cc28c89810112 0x23442648279047a 0x248c05a89550d76) (w 0x104412d830507c2 0x21c436a80bd0dba 0x15c37080150dce 0x248c0b186ba8297))) (q (q (w 0x21c436a825b0296 0x38e07180570dc2 0x47c16e829f0761 0x1a74316858d0192) (w 0x334019839b0e9a 0x62436b854d04e2 0x18a42dd895b02e6 0x248c36a80bd0dba)) (q (w 0x1b8407184730d76 0x96c39686a700ae 0x8b2066c0150dce 0x256c0b980cd0232) (w 0x2f436e86290b76 0x1aec49186d504e2 0x1b8435380e308e6 0x24bc396825b00ae)))) (q (q (q (w 0xe6c00a86e707c2 0x2f639686a704b6 0x2f41d188c9076d 0x11cc35d872d0d4e) (w 0x15c370825b01c6 0x1b5c01a82da817b 0x1ed40258751053e 0x25c08f81270d62)) (q (w 0x2d443580c70192 0xe8c3fe87c307c2 0x21c436a86830716 0x9ec353803308b2) (w 0x2f43e486bb0f4a 0x5437380570dc2 0xe5c371401584b6 0xf042504035802a))) (q (q (w 0xeec4c485448097 0x19fc397867d0d2e 0x27202bc6870c82 0x87447c856b01f6) (w 0x107c42584fb1316 0x1a5c1a68033062a 0x184434485d10cfa 0x124c29886870c82)) (q (w 0x241c1409d893a 0x22cc1ee856b0a3e 0x261f086970c46 0x205a05ec6df0d75) (w 0x1a0440e40cd87c6 0x128c28140e38fa6 0x46608e806e81f7 0x21408ec79b0339))))) (q (q (q (q (w 0x26041b5808900da 0x126c0d8406d8a32 0x2260b486ce810b 0x1b3a0a5c1670d9d) (w 0x3344784163840a 0x238c2b5856502f6 0xd24311869707c2 0x278a0b3c4d106a6)) (q (w 0x149a0b4c46f02d2 0xd44370416f907a 0x14ac37141898dca 0x7c428041a1802a) (w 0x12e436741b18a16 0x25a436f82fe837f 0x7b611c86ce83a7 0x5320ffc82305ad))) (q (q (w 0x127c345414d817e 0x8e610c88de840b 0x17d212dc2190d9d 0x194407242618e6a) (w 0x1a603485da81cb 0xe5c072872b0e81 0x396353817d016a 0x19f432885f50db9)) (q (w 0x96c28142718a5a 0x156412dc4910982 0x1a1430786e506ee 0x19f432885f504e2) (w 0x72408c42798a5a 0x7243c082da8233 0x194438b829f01ca 0x78c296867d0e52)))) (q (q (q (w 0x9c436784b9046e 0xf6408c405180a2 0x1b9c3fc89590dae 0x14409b85a30a22) (w 0x1a5c072823703c6 0x1d0405486870c82 0x194438b829f02fa 0x12e4296867d0e52)) (q (w 0x14613c82710d9e 0x69c03a81ef00d1 0x54425a80508233 0x40c3c684f70232) (w 0x1ca438b817d0e82 0x9c4296867d0ca2 0xff4075812c80a3 0xef414e411987f2))) (q (q (w 0x13fc3e585450b4e 0x19842f782870232 0x19040f7821d0b3e 0x69c00581608233) (w 0x405c83810232 0x1e3407280c30dc2 0x17d433f872f0d0e 0x5f43a081030886)) (q (w 0x106428e87290e2e 0x19f43288749082e 0xda005c0510a5a 0xe0400185931262) (w 0x30c0ac802b0172 0x1904308862301ca 0x1ca43a084430d0e 0x19f432887490832))))))) (q (q (q (q (q (q (w 0x1e34296800b13ea 0xa5413c402b82fa 0x2c3a081030562 0xac0d381ef00ea) (w 0x194438b817d0f1a 0x4296867d0e52 0x1cdc39a87168017 0x2e1c7800a8057)) (q (w 0xc8201bc7d90d9d 0x14636c82fb1256 0x14208cc2610db9 0x5f408c86e10176) (w 0x146181800b01ca 0x1da05dc2ef0fb1 0x20b40154077843a 0x39400581410426))) (q (q (w 0x162c34285288057 0x3fc4cf832e8233 0x110c03b85090616 0x19f434286510c1e) (w 0x30c0be802b0a52 0x464028800b01ca 0x14401581ac80a3 0x15c2015c11902fa)) (q (w 0x228a028c02b0992 0x6b203bc02d1282 0x1ce096807300f2 0x5f439483230dcd) (w 0x1f5414f80510cfa 0x146121867d0e52 0x14a203cc0350d4d 0x1ac4a7405180a2)))) (q (q (q (w 0x226a035c6790182 0x134401540c18a92 0x3fe0f086ce81cb 0x1b3a08cc19b13bd) (w 0xcdc1b6412d8392 0x27d20acc40d0812 0xacc45b419b8066 0x72611a86ce834f)) (q (w 0x1b3a0f0c2330d9d 0x12b436741ef897a 0x7ae0f586ce8467 0x1b3a0f1c1e30d9d) (w 0x17436742358986 0x7960f286ce80bb 0x1b3a030c1d500c1 0x72c367422f845e))) (q (q (w 0x16e02d86ce8397 0x1b3a11bc1d5098d 0x73436742618962 0x89611286ce839b) (w 0x1b3a02cc0590d9d 0x1e8c36742718f2a 0x9ee41d86ce84f3 0x1b3a143c66d0d9d)) (q (w 0x196c367429d8e3a 0xb3e39c86ce855b 0x1b3a185c8cd0d9d 0x1854367430f88ee) (w 0xcbe3be86ce8647 0x1b3a041c0830d9d 0x10c436743379052 0xd4e4d086ce86a3))))) (q (q (q (q (w 0x1b3a047c08f0d9d 0x27c4367435d8966 0xdb63b686ce86d3 0x1b3a1bbc9730d9d) (w 0x6cc367437d86fa 0xe063b986ce8367 0x1b3a1cdc7eb0d9d 0x276436740dd81ba)) (q (w 0x5b60b686ce877b 0x1b3a1e8c7e70d9d 0x89c36743db93c2 0x7560ea8952844f) (w 0x1b3a00fc01f0d9d 0x5a4367441d8856 0x2ee05d86ce82d3 0x244a20fc2970dad))) (q (q (w 0x4740e0442b8936 0x7061ad89fc823b 0x18a0f7c1ef0651 0x8f4234826d12ce) (w 0x10b4270866e80c7 0xd6e1ad84b68863 0x31605780990189 0x18fa01bc14b006d)) (q (w 0x114441b44338132 0x13241ba86d688a7 0xebc229800b00a2 0x1762229c6e7037e) (w 0x9c11080b51236 0x22a40d580750ff6 0x41c490407582fa 0x58405a83850672)))) (q (q (q (w 0x5f412280ad004e 0x1a405a897a82c3 0x58444e81ad03e2 0xf6403b416182fa) (w 0xb6c2ba82b1023e 0x96414f810303f6 0x17442c681610faa 0x1ca427b84c902fa)) (q (w 0x1a1c32086890c46 0x14400583af0dce 0xe74295867d0ca2 0x1ca427b800b00ea) (w 0x14ac34485d10cfa 0x9fc39d400b873a 0x1d61d7819f002a 0x1de35982430b7d))) (q (q (w 0x190448383d91401 0x40e1ce852b0d0e 0x40c35b815d00ed 0x1e74160807100ea) (w 0x92c06182730f1e 0xe74295867d0e52 0x1a203ac4e706ea 0x1acc42582a30fc2)) (q (w 0x13dc03881030d6a 0x1a242e8867d0e52 0x1a203bc39d0a56 0xa8c3f081039282) (w 0x241c35a86b31096 0x1dc3ce857507b2 0x174433e872909ee 0x14ac34386410d12)))))) (q (q (q (q (q (w 0x17ec2738375073a 0x1dc13f895680ef 0x541d7800b00ea 0x92c0cf86e70186) (w 0x281c143400b88a6 0x1de11783da80eb 0x127447986c50ec1 0x1e9c10e81a30926)) (q (w 0x59c1ee817b0a12 0x1a5c32884d11086 0x59e091876082c3 0xa1a0bdc54f0c6d) (w 0x129c48841a38282 0x6b6397877f1162 0xaea0b4c22f02d1 0x1a14307867f0efe))) (q (q (w 0x8860df87f283e3 0x9661a683990629 0x10840af81570aed 0x41406442738846) (w 0x218c0e481e2820b 0xf2c20542878396 0x184442d83188577 0xb84342860f0d0e)) (q (w 0xdd609a82ce8633 0x61a1e5c2770d75 0x22a445588850b8e 0x19fc2e8877f0a7e) (w 0x61e24f815b0d12 0x142209ec13d0d61 0x128c40e43dd868e 0xf3c35844538432)))) (q (q (q (w 0x11663ad86b0879f 0x1d0a041c0830d61 0x28c3584461926a 0xee41e2837f0147) (w 0x119e0a5800688cb 0x41e21f810704b9 0x28b209cc1390d61 0xbbc01b443f845a)) (q (w 0x9dc11482d488db 0x11be00a86e28453 0x108a238c3cb1459 0x2092239c4130932) (w 0x106449444778282 0x4b409a836888f7 0x121e0618642890b 0xee137803b0f81))) (q (q (w 0x123a246c7930df9 0x9840b641998332 0xf841c8886e891f 0x3d607a86b08723) (w 0x11da24cc67901a1 0x224217449d847a 0xc9e19389168943 0x93e1cb80b5049d)) (q (w 0xcea255c9f71005 0x9bc01040818102 0x8fe11f84f08043 0x1fb2047c1e1011d) (w 0x3445e433b873e 0x52e0a58286895b 0x10da031c01b00c5 0xe4c4d442878726))))) (q (q (q (q (w 0x2761cf809c886f 0x1b9a163c2c70dcd 0x139c373439f8ada 0x12ce27186e68963) (w 0x1b9a25ac4eb0dcd 0xae437342bf857e 0x12de27786e68573 0x1b9a166c2cd0dcd)) (q (w 0xb0c37342c18582 0xb2e16586e68587 0x1b9a164c2c90dcd 0xfac37344b989da) (w 0x12f62ba86e687d7 0x1b9a260c5710dcd 0x15bc37344c38ae6 0xfbe2af83ee898b))) (q (q (w 0x13d2263c55f09e5 0x36c35844db8abe 0xf4e1e986b081b7 0x1ac202ec05d0d61) (w 0x4dc35843d587aa 0x4ee09d86b0826f 0x1ac2053c0a70d61 0x16c35840a18142)) (q (w 0x16602c86b080b7 0x1ac2098c1310d61 0x3cc35840f181e2 0x3be07786b081e7) (w 0xf5a02fc0e100bd 0x12d426040e181c2 0x138e119822687af 0x7aa1b1c10106c5)))) (q (q (q (w 0x5cc05644e780ba 0x13ae25c803c89d3 0x10602080a101ad 0x1ca276c4c90979) (w 0xf64262407381fa 0x4442640fd8992 0x4618987610052 0xdfa014c395101d)) (q (w 0x1302277c0a3079e 0x128c25044f1858e 0xe5418844a18922 0x28c07a439585f6) (w 0x16407a44f38772 0x13ee02c80f289eb 0x273227ec2e30ec1 0x37c077445b88b6))) (q (q (w 0x9dc09b82de89ff 0x1302283c23d0a0b 0xafc261450d857e 0x6b60d6878a8a23) (w 0xaf41b383ef0819 0xaf60a082bf1046 0x8aa254c33f0951 0x131426084010236)) (q (w 0xd843b4411b88ba 0xb04037422b88ea 0x100602282c18586 0x83e10784db023a) (w 0x54a119c2330651 0x1af435f84db8486 0x15f405c81828a2b 0x188c32f83870b86)))))))))) (q (q (q (q (q (w 0x19f40fc84dd02be 0xbec0c087f7028a 0x10441c986470642 0x13dc37e86cb0236) (w 0xa6423784910f26 0x8dc2458483079e 0x1c1205cc793067e 0xf3c3c980b90532)) (q (w 0x8ca05cc33f0466 0x46e1e78299067e 0x6ac21383090705 0x188c2e8877f07b2) (w 0x1a2433f84c502e6 0x25dc29684eb0cfa 0x1c14245815b0726 0x46c37e8329065e))) (q (q (w 0x1e4c19f84910172 0x1b9205cc4a908de 0x10fa0a2c7930236 0xf2010c26f0042) (w 0x634461418182e6 0x7600e80f4831b 0x8ce01988731101 0x28920ecc1d703b1)) (q (w 0x742774237865a 0xcfe096828a803b 0x28602d80a101e9 0x130221fc2bf05b9) (w 0x90416e44838962 0xfc1ac808a8917 0x1f5c2e7867a807f 0x664227408b8066)))) (q (q (q (w 0x16a43eb41998972 0x231a12cc03304b2 0x11ec0d541df83be 0x5de2be82fb02ee) (w 0x145a0d5c2c10905 0xfcc235435986ca 0x272c10443658686 0x19f434b86870c82)) (q (w 0x1e0c1f584c28413 0x4a2235c2dd07e7 0x682094c46f0726 0x11ee237838f1306) (w 0x11bc254c8590dc1 0x13764fd846e898b 0x15a41ec81410819 0x1b64262836109ba))) (q (q (w 0x11ec237838b0726 0x12944df8344898b 0xfa41f388390b0a 0x4f40628722868b) (w 0x57419886a7023e 0x1084420825f0816 0x124408d88850f72 0x10441b083af0a2e)) (q (w 0x1dfc4af86890b1a 0x135c26486dd0cfe 0x68433e8697056a 0xcc623787930dca) (w 0xbec4ad80930f61 0xf9c1a283310db2 0x15a426b84d907b2 0x1dfc3978611056a))))) (q (q (q (q (w 0x1a1c31186510d2e 0x1b940d0867d0cfe 0x11bc4d586e10f26 0x24e36e841108f6) (w 0x24c198c4c500f1 0x10740b680068127 0x2ee18580ba868b 0xe4c36c895d0951)) (q (w 0xec2254c09308de 0x1b52262c7930b12 0x149c33e88310882 0x12a423789ab0dc2) (w 0x14764ae86e08883 0x1ec43f80af02ed 0xcb441c861700fa 0xbec5088033072a))) (q (q (w 0x13641f3851d0db2 0x184415a856909ae 0x1a1c32886970ba2 0x28a4295867d0d12) (w 0x110435384a90126 0x1314372407b88de 0x1ee23784a900f6 0x1272049c47b0f25)) (q (w 0x149c33e86970c62 0x24c4d586e10dca 0x1ec35d846f0662 0x1b5447286d680f7) (w 0x1a9c41182b70127 0x102420583a506ce 0x2be14f881107b2 0xcf41a084350db9)))) (q (q (w 0x1c6435380610116 0x3cc14780a3014e 0xa5436b80db01e2 0x1aec109822d075e) (w 0x11bc4f582db144e 0x1dc4204408b827a 0x204439483d90cfa 0x27ec14f846f015e)) (w 0x4f4045817788de 0x117 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,69827109330999),(1,216056316706820),(4,1022576859903239988253286826056),(5,4888372713153348899902964938121241),(8,3122248624135179281622317895966904054012166169),(10,249),(11,9187509983536232071320),(12,1026932878649893001),(13,12282306713),(14,4624934148539240101460451114352668),(15,55617339998826774261727276),(16,8892186428073659539552),(17,60755754297986471634763909),(20,10330505474288394600456),(21,544996034964021289),(24,10920981438528873611281),(26,729113),(27,125907236053036),(29,7969817686545534066790),(30,130855306838118),(31,61964864639088881522802821),(32,65289410679057909309022236),(37,14020088513050473930829),(40,544992183720534057),(43,113945944534685604280754264),(44,79724055724060),(45,77524495597596),(46,112709404557340),(47,918813498284212253),(48,918813498284212269),(49,72846230141391558111731808),(50,7416419872882147139732),(52,4132291374184401190928),(53,12550848663),(54,40047821160970891077406837174342312033),(57,732889216942446093442117500952),(58,842273745900716076),(59,842274296730222636),(60,1245273),(61,689120570164174910),(63,126940162754778232313184264),(64,131955422724237),(65,102815276302364),(66,314474553079777633937912463448),(67,544994935452770340),(68,125905424130092),(69,72845897771199718574596124),(71,1085493418237698092),(72,84628054144111048271233043),(73,1396218151281090585),(74,15237235799160585879571),(78,2576165635309445455106062946738201),(80,8117288052494147354652),(81,10268876828),(83,10000310300),(86,1396146123604959251),(87,7748648064265193097167625708871776),(88,130881457555898974932819993),(92,8892398118149148360800),(93,15369576492),(94,125907571097640),(95,10403119255),(96,1720444884228071486),(98,10330573015638689914899),(101,802269773511268712308472545305),(102,1540284404780752927),(106,65288783480757152201777297),(109,102815008776220),(110,12550692908),(112,1135028615823237149),(113,4464621031975742414896),(114,4686017992406457573417),(116,84628054130599149676175368),(119,720660612707876892),(120,990879889287708700),(121,990879889287643164),(122,990879888884989980),(125,13577366650333440639021),(126,8456626271),(127,792727003912568876),(128,15237582624162864029737),(129,7139685508374107424295333069684766),(130,84628312650732408519467016),(131,500955129352617457869479009351193952878632),(132,130869688240410236721250326),(133,12550856873),(134,101167351988268),(135,3383611),(138,7748194939520391748891875901423632),(140,12550742169),(141,1085497817156264032),(142,574459795531526292528778248295),(146,84628054184644544429195281),(148,891767707773763608),(150,102816082649132),(151,3541982045879048306704),(152,10805829660),(154,11678261344),(155,10805780508),(156,88520954478620),(157,10805714972),(158,10805313564),(160,10805780576),(161,10805715040),(162,132507057758304),(163,1085488469965537376),(164,111225344864161877822070821),(165,1062975418691510316),(166,57430876338229554359500903),(169,544969643463688217),(172,72543740504133958936690784),(176,562207620320585607720049520206461656178713),(177,1085493417767387180),(179,262472608100382505166482645008),(180,1031434826929086508),(181,49183727994025491638721517259887706137),(182,129757741097004),(183,4686022500404601536600),(184,12550856858),(186,1015904),(187,72845898059449338260594784),(188,1022608597452744421979722276889),(189,1860045476754579506),(191,767566651718205333346030133252),(192,130855306313767),(194,8117540280463371935840),(195,7646780415622829706377716973281321),(196,8322416736),(197,828762948092846232),(198,8670811980693547278438),(200,72844791187259170500190310),(201,100616656707686),(202,100616522457190),(203,842273747377504358),(204,71335294218790557849731174),(205,10920801279150616002585),(206,819750800901554279),(208,3080280),(209,842273745900666924),(211,842274297670336615),(212,49187399125021451172422494496911278088),(213,132500815855718),(214,37783396429937145226305577),(215,38085627938888943636160553),(216,1657386792527724591),(217,842266049990410284),(218,12819292177),(223,132507057823788),(224,1085486271210717280),(228,11879456812),(229,102815814148140),(230,129205167022124),(231,15772115119),(233,125906363687014),(234,16911917101),(236,1603336997244903469),(237,1657386792661655589),(239,36573252854964684270542853),(240,132503030800428),(241,1062946280492531756),(242,8707655929794820931628),(243,4685981958111746170921),(244,13577312605488510935113),(245,1062946280089681964),(246,1085498365838499884),(247,132507057864748),(248,7647374630770769416655106912682030),(254,7010591510957722353766),(255,101167352119440),(256,125907571646627),(257,1080995317913362535),(258,13577312600538829135913),(259,572023677089407014),(260,513166913285939590696668284374251670700104),(261,828746454008922208),(263,39715433032383527419405056704624402535),(264,7464813206811026975952273454964809),(266,13577312605488040763437),(271,1807988108998335512592),(272,1085493415284359212),(273,104465886945382),(274,11879702572),(275,8892402629995650072620),(276,855780147810533529),(277,1085498365570261088),(278,16174686366),(279,11879653420),(280,4686036011203685032028),(281,49187115389203436296807182495226527769),(282,130307497500716),(283,3911115112127941615620),(284,13577312605488040747049),(287,1085497266058633361),(294,16980517069),(295,15237555592119739269145),(296,13208332666024256495639),(300,36574175444392491486617625),(301,111230510524526194458476585),(302,911158025127214105867518803998),(303,1085488469965480032),(304,130307900350508),(306,104465886863513),(307,32040260867454665727688722),(308,132503903142046),(312,8892362069009083990060),(313,881445952695004048154979311634),(314,122603667513417),(316,102816619552812),(317,129205368479788),(318,136902687924377),(323,1022594089789506734667122663497),(328,12987079847173117673545),(334,11879563308),(337,1396148323769114649),(338,594277717746996138682736648340),(339,1720444884227678255),(340,945870819507272897992268652564),(342,855776848671612972),(344,4648863265240255807504),(346,1720444885033402430),(347,12819325072),(348,12819325054),(349,999913480244166752),(350,8892303526063158534240),(351,12819292286),(352,12818972798),(353,12819095678),(355,105015911309438),(356,105015911243902),(357,105015911112830),(358,105015642808446),(359,132503903141932),(360,10920963424130632589337),(374,132506722279625),(379,4538444037067868143652),(382,38387859393793703260389435),(384,13423403111),(385,1630311),(389,15369281580),(390,4464621028127384379433),(391,125907840032812),(393,3911160153072286081028),(395,12986944728738600517649),(396,7647055273373572719143816627093577),(398,12987079838376688615449),(400,25233924169),(401,104466155331628),(402,59153181393435701942421842524952084498),(403,132506722279629),(407,16175177772),(409,4464530948983514931222),(411,1085493415619903532),(412,11437445230550092947478),(413,84629271813875194875027476),(415,104466155429932),(418,15369257004),(421,7464206541236642041302070602219536),(424,1085493417432391724),(425,1058473471150161964),(426,3542139693309100163076),(427,4464575992130573991972),(428,8892402629995180458129),(429,8892375604549393973344),(430,16980344876),(431,74961518284327128849875041),(432,132505178546272),(433,4605485020851311693071028081000836911771885588),(434,63475525443822035717792034835623714849),(435,132505178087520),(436,9150440844555434786860),(437,941364485729419361),(438,8892402629993032368172),(439,106390084249003342497554457),(440,455617247499285302854078365769),(441,127558718529700),(442,1085471975478657068),(443,1085496715362746412),(444,106389641527148872540069905),(445,13577312604386650095633),(446,102816619372588),(448,1031432078149599276),(452,1116976276981882953),(454,15237582624166085443646),(456,124830150736484893251608601),(458,12101528023251823042568),(461,1062975417483051052),(463,131406606360702),(464,14564270176),(465,16711884896),(466,14563876960),(469,15827770334387825467417),(470,119310501748832),(471,16174686252),(472,1720444884831969342),(473,1117012018022514785),(475,819711761929543705),(478,102816686481452),(481,100064081944673),(484,761192458188955745),(485,12416393256),(486,16980353120),(487,14831845404),(488,8892393607402762870828),(489,14832738332),(490,16980353052),(491,132503903264894),(493,842274297199984684),(494,13577312605486430363696),(495,59485224703725016194567747304640004112),(498,13577312604388260683793),(501,122606217838688),(502,14966571105),(503,14966571135),(504,120959769190533),(505,855781247321882720),(512,860280447829090430),(513,122609573568608),(514,999920078052524128),(515,8191345279406278180960),(516,999920078052130912),(517,999920077515260000),(518,999917878492004448),(519,990910679237263456),(526,15906676780),(527,12483272733),(530,1603338098971279396),(532,4464621028124632916009),(533,114861087508182335404867652),(536,8892407133596888637542),(537,10330573013989153988616),(539,4686017986906886234150),(540,1049464614775734312),(541,10846969271807239315490),(543,828762948562583678),(546,128106528039079),(547,130857454583910),(548,130857454321766),(549,2072620),(550,127554489729095),(551,130855172620390),(552,132506789388390),(553,111225787599524400567001129),(554,128108474212454),(555,128108473950310),(556,2072604),(557,8892402610752048996454),(558,132506788896870),(559,10872856604),(560,7464206541236346879883892672765956),(561,128106594902118),(562,7969876229490519842909),(563,125905155424300),(565,7010591503260536782944),(566,125907571597356),(567,120),(568,855780696492081192),(569,1603340297994346532),(571,96768365895776),(572,9150666052578913615975),(574,9150634524630863642727),(575,9150666052577034305639),(577,132503902863462),(578,614075690361882343953763401772),(579,109959283679257),(580,126035018195834416413818922),(581,1085471976150270097),(582,109959485063240),(583,129207985283116),(588,65288709594693968510222472),(590,132502493798496),(592,8560320667433021874285),(597,4686017992406457950281),(598,2804229396312858165257),(599,2072805),(600,132507191197798),(601,132507192090750),(602,132507191599230),(603,131403384602726),(604,131407411134566),(605,111225787599526601201098800),(606,130856783429758),(607,693273020175810062936724152342),(608,15973466238),(609,14899724414),(611,1080995317913337983),(615,13577312604388931788841),(617,13208377720163478659113),(621,544969643732164633),(622,383),(624,132507192090726),(625,8892402629445894258732),(627,8707786537482548772892),(628,1396207697396965395),(629,1058455874735947878),(630,122058542399599),(631,972885281919991836),(632,130854434562174),(633,720660062414807068),(634,8117288049746173591580),(637,8117288053044708474908),(638,262473817026188621642031415312),(639,6862909458231684333596),(642,96768365895708),(643,132502493798428),(646,15973408894),(648,14899667070),(650,56221765983594348913426457),(653,8892393603552794452064),(654,15369576560),(657,101166882168977),(669,995365345026842732),(673,1711436585059000412),(674,1711436585126076507),(683,16980476000),(699,2804229396312455528452),(700,213862125879372),(701,63478101039937523131317251725955874857),(704,220459195646028),(705,224852409729028),(707,544992186539212836),(710,3547417),(714,3006729),(717,215507366297616),(718,217706389553168),(720,15384809751750262292499),(726,3252501),(732,106389641527147772021833753),(734,1720444884831445023),(735,767541564736506847820750389252),(737,3252519),(744,3547433),(745,3350827),(746,3547437),(755,1540282755513245721),(760,3350845),(761,3187007),(763,4464621025928092917792),(764,38387859393792600929837097),(766,216061149134924),(767,3252549),(768,14966546529),(775,3481969),(776,3514697),(777,131403519107230),(779,217710416576588),(780,10920688689159931633669),(781,224307486343244),(783,1860053723226349618),(785,3383639),(794,4612231016111485452324),(800,3514721),(801,109961364316249),(808,3383655),(811,1612350796187099206),(823,15705350341),(832,3088753),(838,227055057289238),(840,881451091367652223018865459236),(843,3383679),(844,99136086609449551411879961),(865,13577312605488510509097),(866,10330573032681254363144),(877,12282306720),(896,128658431582372),(902,1044943977483362406),(904,106389641527145573267013661),(905,13208377720165357772847),(906,1396170314471628838),(911,13134644792563807830084),(912,572025880273846364),(913,3911115109376611991556),(916,3383607),(918,2039961),(919,3416445),(926,100067035111527),(931,15369576617),(937,126044536783330444550307876),(938,3449209),(939,572023680042541129),(944,3911115109377417396240),(945,911158025053404639615177326622),(955,25233924193),(957,4464548965585007542304),(959,3416421),(960,11678261401),(961,11879653534),(969,2072672),(975,1031445275444060308),(980,70124745022643749386526856),(982,1396185707433091094),(991,1085496718383169638),(993,1085496718383431782),(994,127558718136453),(995,125907571605606),(997,34156065550755547924774942),(998,104464947290257),(999,7261835529744121383076156460572708),(1001,206716306989129),(1002,11437445230550093021225),(1003,206716306792473),(1005,4464440851152175808532),(1006,4464508400198784040980),(1007,12483518615),(1008,1396148323769245737),(1009,7748194942241286634894017040171084),(1012,104465953980465),(1018,6161757504555635253284),(1019,4464598511229095051300),(1023,14966800539),(1024,1612349146651205702),(1026,1612345298024734758),(1027,1396149973036711961),(1028,16624427273292065200537604),(1029,33854018603831619093774352),(1030,855785096552505513),(1032,1720444885033271358),(1036,1085471976150343840),(1037,1603343596932341796),(1041,12819292304),(1050,1657456062096048208),(1056,4686036011203349413976),(1057,13208440776058035019814),(1061,10920801280799883427865),(1064,1612345298226036774),(1066,7261835535184361484421271174586404),(1067,3763460089245669244944),(1070,7464241205069932540334253399195678),(1085,14093884496544566927454),(1086,1720444883153936415),(1087,10920783266401373855749),(1088,10920801276951391404057),(1089,2292187135104995111894308496736260),(1090,1603340847750127651),(1093,12751994929),(1094,129757741654118),(1096,732949363068065809792615391240),(1097,1333091880732483592),(1098,10920927381589449711621),(1099,94905178111042243969409047),(1100,13577312604384502489105),(1102,84628386437721347741392904),(1103,94905362862214706264096794),(1104,4686017992406457606199),(1106,3726688208735562776580),(1107,1603340848153272388),(1109,1603340297994346537),(1111,8560181062994285076582),(1112,13134644785966536302633),(1115,7010605022307299950695),(1120,1697253590914048327684),(1122,94906986324346615494041650),(1123,84628054184646193965113349),(1125,1135009372893569078),(1129,59485244978705466755867151271760887812),(1130,2072817),(1131,1860043276859023382),(1133,101166412464273),(1138,1396185707433091097),(1141,15237474524029119815705),(1146,12987512183940648140832),(1147,1603336998922854436),(1148,106389641527148872540430368),(1150,855784545454309478),(1153,34156213151728635316871185),(1154,105015642693728),(1155,106390084249006641569308697),(1156,111225861386506744732852297),(1158,13577312601638340780073),(1159,4685981958111075434569),(1161,114861087508179586625798212),(1162,12483272749),(1164,118760410349661),(1166,129758077427876),(1170,279807093454690226723447029777),(1177,206716306989081),(1179,13208440776058034995270),(1181,8560081976655388672039),(1182,106393699936947527475265565),(1184,12986944728738331762705),(1185,1720444883154198590),(1186,106390158035981287140098077),(1187,36574175471429483755839529),(1188,4464598510128710705188),(1189,102816619503718),(1190,13134644792563942072356),(1191,12550619280),(1197,1612345298226061350),(1198,16175112393),(1201,842274297670394025),(1202,102816686727334),(1211,36573991003988746660323369),(1213,84628386437713650757320721),(1214,1720444884831944751),(1215,129205166956698),(1219,3448953),(1222,8449581673792694198408),(1223,38387859348741211493384233),(1225,13134644792563807584292),(1227,13909241388481083113480),(1230,1031445275443667077),(1233,1860043277261799497),(1237,38387896323316145659248702),(1238,10330613570575056158737),(1239,1860053722890461203),(1241,14500536991908744052740),(1243,8744328716818601181272),(1244,1860035029313708057),(1245,12618144956902229458966),(1249,855785096552423587),(1250,84628054144112147782852616),(1253,945892580172179104599559045151),(1255,34156065519222651804262430),(1256,5679312400108075778818017776025620),(1258,132503433453664),(1262,13577366650331427348521),(1266,7748791698854010249872355459932189),(1267,13577312604388260651025),(1269,132503903215776),(1273,1085497267938001065),(1281,132503030735001),(1286,846781817947984523285066137616),(1287,22079807576),(1288,4464472393944773500953),(1290,102815679848497),(1291,999917878022119520),(1293,13208332667673523937303),(1295,15705284704),(1296,1769956439830863876),(1297,178677753790540),(1298,3911115109379162546180),(1300,4686036011203685048382),(1301,4612231010613926928420),(1302,855785096082563168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2429678,get4 s2429678 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2429678 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9c16d82b7083d 0x21fa15bc7930dca 0xcb4189876100fa 0x1aec0198a11072a) (w 0x7dc14f86d500c6 0xad405a86dd082e 0x1844400843d0886 0x194434b868d0ba2)) (q (w 0xf9c33e86890d0e 0xbec0b7852707d2 0x1e4c372846f0a82 0x138419440638db2) (w 0xe841d286a700c6 0xada03ec4c90716 0x102420683cf0a1e 0x4d4272832883ef))) (q (q (w 0x159203ec07d03ee 0x150403e83d909ba 0x1f626487930dca 0xcfa0fbc0db0519) (w 0xb2c0fb42b78592 0x98e166826283ef 0x4d2165c14311b5 0x89616b82d9044a)) (q (w 0x7fa166c13b00dd 0x434098813b053a 0x253c06d806e83ff 0x14bc34080fa8627) (w 0x16f43ee433189a2 0x17407a433d93a2 0x12dc260405d87a6 0xd0604b833c867f)))) (q (q (q (w 0x9a606d813d04d1 0x105e264802b0961 0x46c28b443d8982 0xe7c20544418816) (w 0x12a6116852288f7 0x43608689050449 0xb6a25bc2b90985 0xae426044c58582)) (q (w 0xb6c1f5829c89b3 0x138615c84c309bb 0x374272c05b000d 0x37c27d450f81ea) (w 0x72291c3cf01bf 0x761e783a50146 0x3c418d87ff080d 0x28c277801d01ae))) (q (q (w 0xb52299c3cf074a 0x14de117853584da 0xb6429cc2c30539 0x14fe15b806e8a7b) (w 0x9ea2a4c13b0262 0xb04260454b858e 0x4f415c82d88a9f 0xafc136846a8ab3)) (q (w 0x994116446b827a 0xb522adc26f05ba 0x258c189813b0476 0x15861378a2c8abf) (w 0x4d208dc11b0809 0x101615f826d101a 0x10fc3c183eb0a21 0x4d22b2c26d080a))))) (q (q (q (q (w 0x9b4159853712c6 0x15ae22d81aa8acf 0x72164c2c907ad 0x20c00343d78272) (w 0x1aba2b7c0a70adb 0xb1c19145718f26 0x13c626484f0858f 0xdb2206c3eb0819)) (q (w 0x63c131436d8962 0x7de0fb853e831f 0x46e1b0811b0a35 0x1312131c26f03fd) (w 0x10241f5829d0a46 0x4f41e783a309c2 0x3c418d84988747 0x28c00e84ef081e))) (q (q (w 0x10261e7813d074a 0x9fc1b4853905bd 0xe8e09e83a30812 0x82c19a831b0031) (w 0x28c13784ef081e 0x661e7813d074a 0x1d82105c13505b5 0xafc16c431b82f6)) (q (w 0x13b219ac14104de 0x84c14e850307d6 0x126612583a2881f 0x7b60f684e30651) (w 0x1316370841706ce 0x142c14e83430819 0x5041d2888b05b6 0x1b5c15c822504fe)))) (q (q (q (w 0x126c342860f052e 0x92c112c5250a52 0xb0c26282c0881b 0x13b621e86e0898b) (w 0x126436e840d098a 0x1302206c6bb08de 0x103437244998972 0x1a9c1258408881b)) (q (w 0x102414c840c8813 0xafc36a44098dca 0x1b54137810c881b 0x12e61d78560821b) (w 0x131637784b3143d 0x12e636a84b90dc1 0x143228dc13d05b5 0x4343534523896a))) (q (q (w 0x99414e410d8812 0x102400c86d48a73 0x66353810d0532 0x642b883350de1) (w 0xe5c2f340198812 0x285c243410d87b2 0x8941d1438b8716 0x82a112c6dd08de)) (q (w 0x146c14b86d704f2 0x14c4342860f081e 0x126c11282bf006a 0x89600c846f0dba) (w 0x1f8403488950b7d 0x432034c2430546 0xe5c296867d0c46 0x105c1b38440821b)))))) (q (q (q (q (q (w 0xe8c03486f68747 0x19f434487290ba2 0xa7c086838b0a5a 0x1c4161829d0572) (w 0x7b2034c2c10286 0x102a086c367073e 0xd9c0868441098a 0xa740a180690dde)) (q (w 0x1a636e82c30582 0x7b616d82b70269 0x12d411384e303dd 0x100c27686ef03df) (w 0xfac14e82db026a 0x1372034c0690986 0x148c3704227857e 0x8940348227026a))) (q (q (w 0x1a4288846f0032 0x1a600c846f044a 0xa7c15c82bf0a29 0x7b414b86be844b) (w 0x1a14307840f0a36 0x1b74112849b0a52 0xfac08682c083db 0x4d420181ee821b)) (q (w 0xebc08682db07d6 0x82a086c1ed0dc2 0x8940f7c4bd096a 0x7b437083af021a) (w 0x1a600c846f00d2 0xae415f84290dd1 0x8e426484c1052a 0x1bba086c9870cd6)))) (q (q (q (w 0x1c5437541ed900e 0xbfc22781731102 0x1dfc45881ed0ad6 0x1a2433f87290ba2) (w 0x25dc29689490cfa 0x4340ad84a7072e 0x7b615f839f053e 0x8b437b84db0ddd)) (q (w 0xae414f810d03da 0x1bba0f6c2c3057e 0x56c253894902a6 0x12c411684408417) (w 0xe2c4bb820b06ce 0xb0c160814303da 0x434253829f057e 0x82e4bb848283db))) (q (q (w 0x82c23783970031 0x7b408684a70dc2 0x11bc00c80690dba 0x35200cc6e50d76) (w 0xa5c1e7406984ee 0x436242828a81ab 0x24541e787ff09f5 0x107c16081430572)) (q (w 0x54c46541ed8572 0xee406f41538a3e 0x1cbc35381530aaa 0x1b8424d85290cfe) (w 0xf3c20540df8dba 0x50c14f80df06ce 0xae4237878308ee 0xb0400c82c3057e))))) (q (q (q (q (w 0x37e15c891503da 0x37e06f82b9083d 0x4320a1c3f30a35 0x50c29282770532) (w 0x43414c8076821b 0x640a1841f0286 0x179a03bc0df08de 0xfcc21f410d87b2)) (q (w 0x37c03b826d080a 0x8bc28d40198032 0x37e1d2815880ef 0x663c980190dc9) (w 0xf042098a230195 0x163434884270846 0x1cbc2a2877f0d12 0x32e1ce85310cfe))) (q (q (w 0xffc2a182371225 0x183c10241538a8a 0x8e02d802282b3 0x150c095812309f9) (w 0x15141ce877b1226 0x142a0f6c34d0936 0x4ac091820b8696 0x4c51281530692)) (q (w 0xe7448986910a86 0x1402112c49b0a8a 0x3f61a688f901fa 0xe2113c3b90ef5) (w 0x47211bc1f10b2a 0x12b44e242398f52 0x108438883e504e6 0x16343bf86410c1e)))) (q (q (q (w 0x1a2433f86870d0a 0x127c1ce81270a5e 0x8e416e434b8822 0x1921c5c23d08ea) (w 0x19613b81370146 0x4cc25a83ed0979 0x11d41c58239023a 0x12413b801b047a)) (q (w 0x9f4371411d8032 0x6c09f80688267 0xd0c28084c90a9e 0x183c21082e1063e) (w 0x14bc33f86850efe 0x10441d48303071e 0x1b84099849f0092 0x12636e8019023a))) (q (q (w 0x28aa034c2990dc9 0x235435d86e502b6 0xafc2ad411d8dba 0x12408e846e8267) (w 0xe3c4a3411d8dc2 0x994037413f8d76 0x9bc15f87810916 0x9961c787f68473)) (q (w 0xb0c160822d06b1 0x56c13284910982 0x12d411c4265882e 0x11bc09f811c8473) (w 0x12602480190dba 0x47616184a90581 0x1b8209fc2b905a9 0x5cc4ad427d91aa))))))) (q (q (q (q (q (q (w 0x54428582130376 0x194430786bb0796 0x19f434289470fee 0x1b643e98399069a) (w 0x9f427b849f08f2 0x1b7429280490032 0xa6428341bb88de 0xc7e37086bb0dca)) (q (w 0xe641acc4a70fed 0xc7c0ad86d90dca 0xf2c09b813e863f 0x251c14c82130dae) (w 0x1b941cc80e3052a 0x6ec18f849f0db2 0x12400c86dd08de 0xb5c50182d88093))) (q (q (w 0x444166411d823a 0xae416482db0986 0xb5c08886128377 0xae426c84c305b2) (w 0xb2615c88b68223 0x1a14320860f01f9 0x127c1a581a10d0e 0x1a9c09388d50dc2)) (q (w 0x12400c845900f2 0x1b6218fc46f0dba 0x9960ad87cf04ca 0x1434259824d0651) (w 0x19442e882650daa 0x1b841ab867d0d12 0x1e435389471266 0x12400c831f02b6)))) (q (q (q (w 0x6ea126c46f0dba 0xf042564265847a 0x166a18fc1530192 0x21421a5c2b11366) (w 0xc1418484791276 0x22743c1831f004a 0x234c1a580f70246 0x108400c85250e26)) (q (w 0x3de37086dd0822 0xc2615c826d0abd 0xf9418480f70da9 0x190430782650dc2) (w 0x19442c6877f0e5e 0x1a1436b86bb0e52 0x19f4344867f0d0e 0x5440ad815702be))) (q (q (w 0xd6414c81a1052a 0x1e435386e5094e 0x6436e846f049a 0x4ec16040498092) (w 0xb6207bc2d705be 0x6aa0d0c2c10262 0x99448a424d8276 0xb5e22c86e504cb)) (q (w 0x8a416a823b0625 0xf2c14a86d70572 0xb32114c6bb026e 0xfdc065423b8262) (w 0x14c433f877f0d22 0x183c28081db059b 0x76e25385310d0a 0x17f409181b10b35))))) (q (q (q (q (w 0x11cc06582cd0096 0x1cbc2a2877f05ee 0x129c342860f07ca 0x8da16cc5310cfe) (w 0x20241a5889d095a 0x1a242c6867d0e52 0x1a14307850b0692 0x7e40568882846f)) (q (w 0x142c1a4823700ce 0xb640ab815f03ae 0xa5433e872903b6 0x183c1f2872f0a8a) (w 0x14c433f84a70d0a 0x11cc0b388f8815b 0x12f41e081d707b2 0x14040d884c903da))) (q (q (w 0x1b54056834d0976 0xf9436b82b90612 0x190430782950a8a 0x1a1c342877f0e5e) (w 0x1e435385310cfe 0x1b8435d84a70452 0x1b9436e86bb05ae 0x2b600c846f08b2)) (q (w 0x6bc1fa81870a61 0x18d433589dd0d86 0x1b840ad84a7130e 0x75436b82b90906) (w 0x1b7422c86e5015a 0x2b623780490032 0x1aec08c82930dad 0x164c20a800282cf)))) (q (q (q (w 0x26c04c803904e6 0x1a242c687dd0192 0xe298867f0efe 0x1b5415f826d03f9) (w 0x3f400180a9016a 0x1904307871107ca 0x14c409386870d0a 0x127c0b380790d4e)) (q (w 0x6436e88d50dc2 0x1aec056846f0092 0x1b52001c0ad00d2 0x1b0c264850d035e) (w 0x1b8424f89870cd6 0x11bc001806911aa 0x13fa001c0ad0dba 0xae416182c100b2))) (q (q (w 0x8bc28240398006 0x12c41d7856a8093 0x266098806e80d3 0x26e14f817f0581) (w 0x1ba056c0030895 0x14dc098813b031e 0x113207ec2bf04da 0xadc3c0416782e6)) (q (w 0x5fe36b82b9055a 0x14f2056c0ad0dc9 0x1a920c3c0f7026e 0x61e0c380f7045e) (w 0x1a9a0c7c1c903ed 0x152416a41af8796 0x6bc0c341d58572 0xa5c05641878006)))))) (q (q (q (q (q (w 0x1a9c00186bb02fe 0x1cbc3a9417f830e 0xb6c0518038830f 0xe609b8003075e) (w 0x1f8436c84df03d1 0x17c4232829b0752 0xb842fe861b0cba 0x264c40d894d0782)) (q (w 0x1dfc33e8729030e 0x126c2a286850c1e 0x61e294867f0e5e 0xb8c00380230db1) (w 0x28c04185ef0b02 0x151c17086d70536 0x1dfc2a185550856 0x19fc397849b0a8a))) (q (q (w 0x225c04a40238a52 0x7c404f81c7139e 0x186c32e85ad0ba6 0x229c45285fd0c2e) (w 0x221433e810f0842 0x12f204ac67f0efe 0x1b64300834d106a 0x25417084650752)) (q (w 0x1b5c2a382430fc2 0xb0407880d90ada 0x13cc02c805b0146 0x57401183b90782) (w 0x126c2a2818702a2 0x4dc36a80390dc2 0x1cbc33e87290006 0x14a4342860f0cfe)))) (q (q (q (w 0x5fc237801904de 0x10f201cc6dd015a 0x222c28140958572 0xcfc26c87810992) (w 0x294003409f8572 0xdfc19580e0814b 0xb8418283a9144a 0xb8c09089ce81c3)) (q (w 0x38436c80e30bee 0x10ac2a2815d014a 0x254370849b0c6a 0x150c36b82b90646) (w 0xe41e286d5052e 0x14a433f877f0e5e 0x2b42a8800304de 0x5fc36e846f0032))) (q (q (w 0xebc07b40398d4e 0x61e0c781d481c3 0x1b8431a81510045 0xea4027402381c2) (w 0xa7408980d3019e 0x28c16080f105aa 0xee4279805900b6 0x14e416a404f826e)) (q (w 0x67c0278022819f 0x8c1de841e8047 0x5fc23780390d4e 0x2b400180190dba) (w 0xdac0db84e68047 0x1ba01cc5170a26 0xb6c098813b0a46 0x7240d0829c809f))))) (q (q (q (q (w 0x187c034406f81ee 0x13a422440698db2 0x12c4209841504ce 0x1fdc211842708ba) (w 0x13ec46280fe81ef 0xda414f82c100b2 0x187c1264113875e 0x1a407b81510226)) (q (w 0x151c2a285550772 0x1cbc3bf810f0486 0x14ac33e87290cfe 0x1b5c23786d500f2) (w 0x38435d826d0376 0x1a600a80c3075e 0xd0c16d811f0ef5 0xebc11f83d10582))) (q (q (w 0xd3c18383de81ef 0xb6c08f877b07f6 0x26204dc2e50136 0xb0401c82db096a) (w 0x161c0a881eb00b2 0xdb407b86d90136 0x12442a98497094a 0x1ca4328864100d2)) (q (w 0x1b5c33e86870486 0x9b436a81bb0a56 0x11bc06180790d76 0xe637080e1075e) (w 0x2c13f840d009d 0xebc0708039033e 0x11bc06180150dc2 0x4ac0d887608073)))) (q (q (q (w 0x1dfc06582cd1036 0x1cbc2a286850c1e 0x13e24d85310cfe 0x1a609583f70415) (w 0x324150800f08c1 0x13c05a82570fba 0x12c12186890b1a 0x1cbc2a3855500d2)) (q (w 0x19f439482a30cfe 0x14c4342860f0daa 0x11bc24d80c300f2 0x2d44d6821e801f) (w 0x3c071834d0362 0x19f4394849b0546 0x1a1430786890b1a 0x11bc06180790a62))) (q (q (w 0x1dfc112400f8daa 0x1a1c320867f0e5e 0x143a034c6850c1e 0x20c1dc854908be) (w 0xd340d881ec8133 0x3c36b809900d2 0x19fc397877f0936 0xe429886850c1e)) (q (w 0x3f4061807908de 0xc05680230d76 0xc6a007c6dd0032 0xa8c02580b5124a) (w 0x1ca42a382430fc2 0x19fc39785450cfa 0x30c03c849b0a62 0x1b5a04cc6d508de)))))))) (q (q (q (q (q (q (q (w 0x30c00a827f030e 0x26601c8099033e 0x1d842cd8a21114d 0x4ac1fb81b10137) (w 0xa24046809081c3 0x1c8c0fa81fb0492 0x26c10b84cf0a06 0x43c027815d01c2)) (q (w 0x2214344858d0cfa 0x183c4f385450efe 0x151c2aa804b0d0a 0x14c433f872f0936) (w 0xff40d28104809f 0x7c2046c1230a16 0x289432e80ab097e 0x1a242c685fd0e46))) (q (q (w 0x19c33f877f110a 0x26bc2bb406782ba 0x5740338413114e 0x12c02781230196) (w 0x1dfc442867d0a8e 0x14c433f872f0a8a 0x4ec01f404f8936 0xca42b681c900b2)) (q (w 0x13c36b854b03ee 0xe406180790db2 0x111a01fc09908de 0x132417c89cf0996) (w 0x48c0468232809f 0x1a242e8858d0936 0x1a1430786870c82 0x1404027834d0a62)))) (q (q (q (w 0x12ec34c82e30902 0xfc1828259069a 0x183c2a28099057e 0x1a1c342872f0c22) (w 0x3c0cf85310cfe 0xc01c84f70936 0x30c03c80150dba 0x64056846f0046)) (q (w 0xd0c19783d0801f 0x11bc06180790ef6 0x3c09380ad078a 0xe600180190046) (w 0x241c36b83d9096d 0xfe3438641052e 0x1e401c86d90fa6 0x3c23780230186))) (q (q (w 0x1a201cc0ad0032 0x49c1e285310bee 0x1b7435d80390dc2 0x8c06180790006) (w 0x2b400c800f08de 0x2c28886d48073 0x17dc0a9404f88de 0xf6402786e10936)) (q (w 0x1dfc3978641120e 0x77c298867f0d0e 0x3c1e281270072 0x8c061846f00f2) (w 0x1b7405680030032 0xa3406d822c8007 0x8ec40c400f85b6 0x97c00e401992c6))))) (q (q (q (q (w 0x1b8446a86e48047 0x13e1e486ba8073 0x19e45583e10fc5 0xeec1e086970efe) (w 0x21c390867d0cfe 0x129c027815b0a52 0xe400185410dba 0x135c244404f88de)) (q (w 0xbc1a7807e80d3 0xf0c001402f8256 0x62046c46f00ff 0x1aec04682b304da) (w 0xe414a86d70dc2 0x644bb80668033 0xeec1e086970efe 0x24cc420867d0cfe))) (q (q (w 0xe42a086dd094e 0x1e4353846f0006 0xee40114019809e 0x129c00181390e42) (w 0xee40bb40238dba 0x56c0ee404f8dc2 0xa3c35d8053038a 0x9a44f5821301e6)) (q (w 0x175409e804f0a36 0xa5434483b90dae 0x8c03c852b1082 0xe436e84a70dc2) (w 0x6600c846f0006 0x6600c82990071 0x8e09e83cf028d 0x10840af821b06a9)))) (q (q (q (w 0x13e000846e8073 0x33442b40538006 0x13541d883e50706 0x5bc31186970c1e) (w 0x149c17b867d0d0a 0xe42033c3e1071e 0x1b7424f87f708c6 0x1a9c499867d00f2)) (q (w 0xc23780190036 0x215c46089ba811b 0x55c0af81831086 0xf942ce85c3011a) (w 0x1a5c307887d054e 0x19f434286230ca2 0x1a9c03c854d1266 0x1b54085801b0dae))) (q (q (w 0x11bc36e849f0d76 0x1b6402980190006 0xc2fc846e811b 0x19a048c6dd0032) (w 0xc0f3815b093e 0x23436e846f0032 0x140c01c850080cf 0x127c26884110fee)) (q (w 0x1a14307867f0efe 0x11bc36e80190a4e 0x19c0ba40398006 0x1b540c9803c80cf) (w 0x140435d84c900a6 0x1a143078909040a 0x1b7424f87d3069a 0xc1400c800308de)))))) (q (q (q (q (q (w 0xf603386e50f26 0x842029c4d50429 0x6400186dd093e 0x19fc3bf867d0ca2) (w 0x1b72033c6850c1e 0x14e00c800300a6 0x1f4c1a681590d09 0xe603c8038811b)) (q (w 0x1aec01e829900c9 0x2c436a40658db2 0x1344307885d1296 0x1a2434281d709aa) (w 0xb640ed83bb0cfa 0x1e436b88410a4e 0x1b7424f82950d4e 0xf400c800308de))) (q (q (w 0x1c0a8818c8133 0xbac17889930652 0xcf404b837f05c2 0x1dfc30780b500a6) (w 0x1a1436a86970b1a 0x252c33e86890cfe 0x1e41e786d70a4e 0xe8414c82950d4e)) (q (w 0x150400c846f0dba 0x26401c8003007a 0xe603286bb0db2 0xc1401e829907ad) (w 0x190c01c846f0732 0x19601c830508de 0x4dc00e8a1501c5 0x11bc36e8019093e)))) (q (q (q (w 0xc9200ec039060a 0xed42908245048e 0x1b740608569100e 0xc01e85410032) (w 0x140418381d88133 0xe1c1c285630a06 0x1dfc33e8623093e 0x149c342860f0cfe)) (q (w 0xc23786dd0032 0x1a5c39480b50132 0x149c33e867f0efe 0x11bc01e80391082) (w 0xc00c86dd093e 0x252c36a801d0d4e 0x149c03382990dae 0xf42378065052a))) (q (q (w 0x11ba00ec6bb0072 0x7436e830d071e 0x6a201cc46f0032 0x28942fe800d0b82) (w 0x864048808d00ae 0x221434485d103ce 0x23dc4c988ab093e 0x6b40ad867f0efe)) (q (w 0x1a143078053007a 0x7400c80390a4e 0xc34001846f0dba 0x1b7400c846f003a) (w 0xdd42428190801b 0x23940bc86d7053e 0x784001845d05fe 0x1b644758729001a))))) (q (q (q (q (w 0x1b54243852b0cfa 0x1b8400a86a713aa 0xf6403c816e8033 0xe84115811b0992) (w 0xc0ba85410032 0x11bc370800d03c2 0x6635d86e1093a 0x1b6436e84ab0005)) (q (w 0x208c22f84f4803b 0x1b5413685370316 0xc14b88e5027a 0x3d201cc6a7001a) (w 0x4f401ec45f09ca 0x28a4083887a80a7 0x1504006841109a2 0x19f434b86510936))) (q (q (w 0xc29486850c1e 0x2fc14740658dba 0x19e0968197058a 0x19f41dc87290071) (w 0x159c29388410dae 0xc24d800d00f2 0xf341ae40398dba 0x341ae408d8dca)) (q (w 0x3411784768123 0x6cc19980528133 0x1e436a8065016a 0xc39083b90d4e) (w 0x6436e81750936 0x1a9a029c00d0ace 0x14a433e87290126 0x5d401c80530006)))) (q (q (q (w 0x1aec04c846f0032 0xacc13c83748033 0x14e006808c8073 0x1634353833b0db1) (w 0x1c8434480eb01da 0x1b7424d80030a52 0xa2032c0530032 0x1a242c686d90066)) (q (w 0xa72049c0190a52 0xa7c36b82d501b6 0x3c417f817911ca 0x9fc36a8093012e) (w 0xf3c00684f70902 0x19f4394801d027a 0x1a9c0cf85250a52 0x24e00c800300ca))) (q (q (w 0x9ac26a817302d5 0x92c14082b30af6 0x2b610e837a8133 0x26409782a70dad) (w 0x31c19d80a901f2 0x1a04cc0ad0066 0x3d417f805b0e1a 0x183c0498099012e)) (q (w 0x1a1434b858d0ba2 0x14a400e867d0d12 0x4f435380790db2 0x342408065079e) (w 0x150400c8525033e 0x1b7424d84f70006 0xd8c36a401d80a6 0x1c8407680eb00f2))))))) (q (q (q (q (q (q (w 0x2214344858d0cfa 0xc294867f0efe 0x19635386dd0936 0x133439180ab0135) (w 0xccc463812509aa 0x3ac00180790af6 0x1a9c36e888501da 0x1a5c2c6877f0c1e)) (q (w 0x1a1414b83c7077e 0x1c8433e86890cfe 0x126c00185410a52 0x19412583050dba) (w 0x1b5c04b850e80cb 0x40405a87ad067a 0x641e78003001a 0x143a049c6970e52))) (q (q (w 0x61441140998ade 0x524421409b91fa 0x1b7400184d1010e 0xe8404d803c810f) (w 0x3c201ec13d079e 0x2a419e8097017e 0x1b5c1538087007a 0x183c04986d50132)) (q (w 0x1a1432886970b1a 0x1e4294867d0d12 0x1941e7813d0d4e 0x1b74006849b003a) (w 0xc02985410032 0xebc1ed841e803b 0x67c00686e104fe 0x5dc16d403d8a4a)))) (q (q (q (w 0xf3c09e86e1075e 0x107a032c00d0006 0x34370803d0072 0x64029801d00ca) (w 0x4f41e7850e803b 0xf600680dc8073 0x29200ec01d08dd 0x21e006801d01ba)) (q (w 0x1d8439180b70b41 0x1c7c453815d0a42 0x21c1bf82e11326 0x1dfc3078885015a) (w 0xf1c1df80ed0202 0x19f433f868501ce 0x1b6436a85290e42 0x126c0018019074a))) (q (q (w 0x740d186dd011a 0x126c001853b001a 0x21e36e800d011a 0x21c006841f0119) (w 0xfc401e8006810f 0x1b7424d80030a76 0x107c0438053003a 0x2bc167403d80a6)) (q (w 0x3400e81410006 0x78c0a88854810f 0xa5c36b81cd06ee 0x70404381450652) (w 0x174437086d9075e 0x1b5439486510d2e 0x504294867d0d12 0x1b74006801d074a))))) (q (q (q (q (w 0x66029803d0032 0x92c37082bd0971 0xf4006801d074a 0x51403e8516810f) (w 0xebc0e0825f06c2 0xf404380190dc2 0x741d281410006 0x1a00cc46f001a)) (q (w 0x227c0b981c5029e 0x1b5436b8151040e 0xb841eb83f11326 0x150407880d909de) (w 0x1dfc137867d021e 0x14cc02985290cfe 0xf3c1d280a30a1e 0x3400c801d0282))) (q (q (w 0x14c03286dd0006 0x45200cc46f0032 0x874448401d80e2 0xb62e0859b005a) (w 0x11bc01ec07f0031 0xc11886dc80a7 0x1c61ea809080cb 0x14c353800d04c5)) (q (w 0x22942bb842080ff 0x4c17340878dba 0x160420988a70846 0x1b742f685ef0bfe) (w 0x1a414282b48027 0xc2a0849709ae 0x7fa046c6dd0822 0x14c00686bb04da)))) (q (q (q (w 0xc1f080188123 0xb443e829a8127 0x17bc049897d0fc6 0x150400685810bfa) (w 0x1a242e8867d0d2e 0xf041dd80031266 0x1b14157402d8032 0x17a400985f30066)) (q (w 0x16341ce800d0536 0x24cc33f877f0d12 0xa0c0bd40138032 0x24c408897d0026) (w 0xeec1e0802d092e 0x24cc33e86970a82 0xb600186dd0032 0x5bc4be83171015))) (q (q (w 0x1942a189cb0126 0x1a5c2a0839d005a 0x190433f872f0cfa 0x1b7400c89330d0e) (w 0x7cc009402d8006 0x135c0468069056a 0x19f434b8541092e 0x104400189330cfe)) (q (w 0x641e083bb0dba 0x225436281028027 0x16341ce800d004e 0x1a1c32086890ba2) (w 0x9e36e80191266 0x1c0e589af0dad 0x12440f581e300b6 0x5440aa87230842)))))) (q (q (q (q (q (w 0xc2a0800d084a 0xf041dd86dd0822 0x250401740658032 0x289401986c50ec2) (w 0x25f4013805500ca 0x15e42cb80931022 0x15041dd83c10026 0x19fc3bf86970eaa)) (q (w 0x1b841d786870c82 0x1634125802d02c2 0x19f4342860f0d12 0xe7400186dd1266) (w 0x4e006807f0032 0xfe4182847d06c9 0x1294049820907f6 0x4c2aa85430922))) (q (q (w 0xb40b086e1075e 0x15041ce85250496 0x163433e8697033e 0x190433f872f0d12) (w 0x24cc342860f0d0e 0xc03f86dd0032 0x1b940298091001a 0x72009c07108de)) (q (w 0xc14f88231286 0x190418e401d8032 0xc09389330d0e 0x1a9c0098019078a) (w 0x1f2c11340278dca 0x97424884930aba 0xa9c00e822309a2 0x1b8436b871110fa)))) (q (q (q (w 0x9c35d88d50216 0x1a14307867d0d2e 0x24cc3438641128a 0x4c09380030dba) (w 0x3401e86a7073a 0x13e41fe401d8032 0x1c4404e83e10012 0x19f40b086870c82)) (q (w 0x49c1ce86850c1e 0x24cc344858d0026 0x2636e80030032 0x4c09380c5010d) (w 0x24c47c402d8032 0x1c440048885005a 0x19fc3bf88d50dc2 0x231c3438641128a))) (q (q (w 0x1a242c68013024e 0xe7436e80031266 0x9c353801d0032 0x641f08a0c8013) (w 0xe3c1f083790006 0x4c18286e1054e 0x7600c800310fa 0x4c0068075083d)) (q (w 0x125c2528208804f 0x1ddc3ab8841010a 0xf14013838f07c2 0x6400180130a82) (w 0x279436c40278dba 0x1a5c320860f003a 0x19f434386850c46 0x64001838f0a4e))))) (q (q (q (q (w 0x1b84009837d0dae 0x3401386e511aa 0x4c1c782fc8027 0xdf446a86d70dc2) (w 0x6400180270dca 0x11bc01e8009001a 0xa004c41b0007 0xe6c35d400d8a3a)) (q (w 0x1b62009c003037e 0x3400083cf0116 0x116c17f40198dc2 0x12c40d584470482) (w 0x10e436a8019003b 0x4c14c80030dc2 0xc62009c46f0dc2 0x1b641cd8381069a))) (q (q (w 0x223200cc0030d76 0xe6a013c003083a 0xb600186bb083a 0xdca017c0bd0005) (w 0xfbc003840702ca 0x3c407a80db0102 0x5e4155833d012e 0x115c3e282ff016a)) (q (w 0x121c27b86bb0dae 0xc34b83cf005e 0xa5433e86890b1a 0xb401784870a56) (w 0xb62a08001027a 0x1aec00c82ef0701 0x594380402f8006 0xae4145800703a2)))) (q (q (q (w 0x1aec22b87c50dae 0xe74499802f052a 0xa7c26d402f8006 0x30c27083690dae) (w 0x50a01ec13d0daa 0xa5435d86d70572 0x1b54016802f007a 0x1284420402d8026)) (q (w 0xbe00186bb08ae 0xd401780b50665 0x434261402f8daa 0x188c14b86d70572) (w 0x1b5401a852b0cfa 0x11bc009802d005e 0xc228801c8027 0xbfc03e8446803b))) (q (q (w 0xc9c00e80010046 0x600186d508a2 0x115445782f91371 0x19f401a819f0f8e) (w 0x8e00186d50a52 0xb84016c0370689 0x8c36c845304b2 0xc29486850c1e)) (q (w 0x2d41a0879e8047 0xc1e780350742 0x4bc2518898805f 0x32404b85bd0072) (w 0x239405a80290dae 0x40401786d90066 0x1a5c39480350a82 0x183c344858d0cfa))))))))) (q (q (q (q (q (q (q (w 0xbe36a85290d0a 0x156436b829500dd 0x43708023005e 0x6061819f04fe) (w 0x6fc1d784310a25 0x9a011c00308a2 0x3a4014402f8532 0xbc36c8033016a)) (q (w 0x14a4344858d006a 0x1122000c6d50002 0x1f1c22a81510fea 0x52c00340298006) (w 0x4009402f82da 0x101a000c6e508de 0x3c428787ff054a 0x5041d280a3079e))) (q (q (w 0x107c01780028027 0x8c0098003083a 0xc2c0014023804e 0x1b540278022805f) (w 0xe6400c87d28047 0x5a419b86d90dc2 0x66001846f033e 0xc20e81990651)) (q (w 0x28c09b805d05fe 0xc8c1a24035804e 0xd414b86d70572 0xb7200cc0190006) (w 0x8bc13b81c30802 0xd600184570112 0x19bc0cc844509d5 0x119c0018435085e)))) (q (q (q (w 0xd4001841d02da 0x8c01380190282 0xfbc08b897e8033 0xa9414a84070dae) (w 0xc1d2879f0282 0x8c22887c28047 0x1c179832905fe 0xf3c277879f133a)) (q (w 0xa6400183a50146 0x8e00c86d5009e 0x1a1436b860f013d 0x1b842518529052a) (w 0x11bc00c8023003a 0x637280010d4e 0xc4200cc1d30005 0xcc170888102ce))) (q (q (w 0x88436c842d02a2 0x1e43538163037e 0x184434485d108a2 0xbb200ec0030d0e) (w 0xca2011c00308a2 0x1b640cd81730f7e 0x1a242e8801d0046 0x1a9c35d846f0a56)) (q (w 0xc228832700f2 0x2464148401d8032 0xb842b786d90766 0x6435d86d904b2) (w 0x1402011c46f0d4e 0xa9c00884cd092a 0xdbc01186d710fa 0x9c36c8259069a))))) (q (q (q (q (w 0x19f434b80570096 0x19fc39786890b1a 0x1a1430786870c82 0x7437086bb0a62) (w 0x1504353801900f2 0x2472008c00908de 0x5cc4408151083a 0xbfc03384c7089e)) (q (w 0x6435d82b304f6 0xc01386d90d4e 0x208c47e80068047 0x3d405f805b00b2) (w 0x9aa01ac13d01e2 0x65409780a9036a 0x117c19d87db0552 0x35414b8035012e))) (q (q (w 0x1b6401186d7054e 0x19f434b8011004e 0x14c434485d10b1a 0x1e400e86e10d76) (w 0x4623786a70032 0xa436c81810335 0x4410c80fb0992 0x1a1430786890ba2)) (q (w 0x7437086bb0a62 0x1a9c00c807908de 0xc16383448023 0xb8401680028047) (w 0x1a9c01386d904b2 0xa5c01a402788de 0xa5c22f402981aa 0x1264194830f0052)))) (q (q (q (w 0x1aec01186d7004e 0xafc00c801d0dc2 0x1b5a011c0030022 0x9e14a80fb09e2) (w 0x183c00880230432 0x7437085310d0a 0x6435d846f00f2 0x1b9414b82628023)) (q (w 0x1b8200ec0750dae 0x183c223845308a2 0x1f4c0b786850992 0xe3c2a086d905fe) (w 0x8e00183e108de 0x22341d48465136d 0x1aec1c7802305de 0x8e001846f0032))) (q (q (w 0x1c0ca89651229 0x8c1d281410076 0xec003402384de 0xea414c89c3026e) (w 0x9bc07186d90f8e 0x6435d821908de 0x1b8419a80030946 0x7401182bf0906)) (q (w 0x637280010022 0xa008c2ef0005 0x10d4001401988d2 0x8e2168002803b) (w 0xa014c2f50005 0x24174402d846a 0xde1308002806b 0xa01cc2710005)))))) (q (q (q (q (q (w 0x5c001403b931a 0xf61a88002802f 0xa025c3530005 0x1e7c001404f811e) (w 0x1564ae800280a7 0xa02bc2010005 0x12bc001405b883a 0x19e0b6800280cb)) (q (w 0xa034c25b0005 0x11b4001406f8112 0x1d61ad800280e3 0xa03ec7470005) (w 0x123c001407f93e6 0xe05d80028103 0x2004c0090251 0x14c0094001802a))) (q (q (w 0x4e1d280a3079e 0x21624383890d51 0x7600e80370651 0x265a00cc0190dc1) (w 0x201bc5310066 0x29c1af400180ca 0xb419440878052 0x1b82016c08100ce)) (q (w 0x1a9c36c86bb0d32 0x20c050800680cf 0xb601680068103 0xce41f181fb0561) (w 0xac05a824f12f6 0x1a9c35d805102fa 0x19f400087290daa 0x20e29586890b1a)))) (q (q (q (w 0x14436b40898786 0x14600086d50d76 0x11bc1c7807d0111 0xf8c06c81088113) (w 0x5c409180b3019a 0x86448a85450ec6 0x1a2402a86e10946 0x19fc397867d0c46)) (q (w 0xe3c29586850c1e 0xb435d80010d4e 0x40a68170805b 0xb403889150566) (w 0x1f404486e508de 0x258c11d86da805b 0xb4c007405584da 0x2260dd82b9001f))) (q (q (w 0x28c02e802f0039 0x1aea00ec1370022 0x11c189402f80fa 0xca403581cf01a2) (w 0xea4051805307a6 0xbc0cf8051026e 0x11c03080ee80bb 0x35c0d383d30fbe)) (q (w 0x28c029804101a6 0xbc0cf81370752 0x74000805d04de 0x106044811c803b) (w 0x76237801d0059 0xf3c038845f06fd 0x1562008c0110742 0x1b5413f805101ca))))) (q (q (q (q (w 0x9a016c001033e 0x1e410c802d0662 0x183c00680278002 0x4403c852d0d0a) (w 0x11bc372801d005e 0x28c1e78052801b 0x3600e800d075a 0xec02b8043000d)) (q (w 0x3418183a7002e 0x1e006872d0002 0xa006c2c90001 0x1b52001c0070532) (w 0x1b92003c6bb01ca 0x1c00040038006 0xe0328002800f 0x16439e804d0379))) (q (q (w 0x1bc0f5802903c6 0x8f4001832f007a 0x1d5c36c40118002 0x761688840802f) (w 0xc000801708dd 0xa64d18000802f 0xb61a1807f0d75 0x2c35d80190021)) (q (w 0x1b5437286e10d4e 0xcbc016402f802e 0x1a9c36a836f0016 0x190401786e50dc2) (w 0x21400b852d0d0e 0xd0c47a400b8006 0x190425a8517097a 0xb6c343811f0476)))) (q (q (q (w 0x1b8419783af0a4e 0x2c15f8003010a 0xfc293400b802e 0x2c016c6e50d4e) (w 0x2e0018085002e 0x1b9404182650dc1 0x2c0018085002e 0xc0428017005a)) (q (w 0x6ec0078110805f 0x1b943708915057e 0xb400b802f0016 0x2e00b8003010a) (w 0xb7403684b3041d 0xc13b8019047a 0x104028400f8002 0x3e09b86e1001e))) (q (q (w 0x1b5404a83cb0779 0x1b8414b86d70532 0x2c00b800f0dca 0x4dc320893c801f) (w 0x8e434384bd023e 0x1b841cc87d30266 0xafc00186e50db2 0x11bc00b800b001e)) (q (w 0xeac353400b84fa 0x1f4c34383990daa 0x3e00080030db2 0x1640dc873d01fd) (w 0x4dc15682c1008a 0x4117806f04ee 0x47c15c82ac805b 0xf1414b83ff0dae))))))) (q (q (q (q (q (q (w 0x84c09f402d805a 0xa6407186d7026e 0x9dc01684a3052a 0x1a1c320834d0732) (w 0xb600186d90fa6 0xee41ff807307f1 0xbe06181370102 0xac43ea8a1b0671)) (q (w 0xbc1e283ff0242 0x114c486817d0062 0xb402886bb0502 0x1744320860f001e) (w 0x1a1c34287290ca2 0xd343e9867d0d12 0x1b9436c86d50732 0x400580170006))) (q (q (w 0x21c026400f80ca 0x8ec2dc801f0772 0x8bc16a811f0276 0x15436b829500de) (w 0x1b64353834d06de 0x9b400b82bf0dca 0x21429786870c82 0x2c001800f0036)) (q (w 0x1b6417d8066803f 0x1a1c308801f09ee 0x2c00180850a5e 0x4dc067402d8002) (w 0x114c00686d7052e 0x1aec3e986850c1e 0xafc00186e50db2 0x5c00f802d04de)))) (q (q (q (w 0x1f4a006c00f0016 0x1b6447c863d0eaa 0xafc26183d90006 0x21422c86a7024e) (w 0x5c006800b0006 0xa4333401f801e 0xe641a682190a12 0x7c00d86d90d76)) (q (w 0x130c28683d90992 0x3c15f800d0896 0x11bc00580170006 0x1dc41180108017) (w 0x13c1b380190092 0x3e14f82ac801b 0x6740f2800500bd 0x6f4136873d041a))) (q (q (w 0xd9c18a80250072 0x144c03a82e10686 0x6401e804f00de 0x283c00083af065e) (w 0xc36c86bb001a 0x9b414340058dc2 0x1a9c46b80b50daa 0xc32186d90d76)) (q (w 0x190c293867d0002 0x1a9c47586d4801b 0x400186430db2 0xc321852b0cfa) (w 0x1aec00589d50023 0xc00640178dc2 0x24002400d802e 0x30c00080030602))))) (q (q (q (q (w 0x3c2a089aa800b 0xc0435d80090dca 0x3e00080c30006 0x94c35e826f06e1) (w 0x3c00240178886 0x1ea002c1410f26 0x8f42a08a2d053e 0x1e4c35d86e50796)) (q (w 0x1fa2007c6e10002 0x2403d8331053e 0x150406180030602 0x140a082770002) (w 0x2c00686bb001e 0x1bac45086f2800b 0xf742fe40098002 0x10ec16e85c10426))) (q (q (w 0x110c20c829f04a6 0x235c49b838d0cae 0x46400482fb121e 0x19f434286510c1e) (w 0x13440a080030a5e 0x2600082770036 0xc00483930919 0x5c1c64009801e)) (q (w 0x14bc33e865111ae 0x24360839305f6 0x3400784d1000a 0x16000800b0006) (w 0xebc28b84c900c5 0x260008003065e 0x2400e83b90115 0x1a9c0058a110686)))) (q (q (q (w 0x1b6417d86890ba2 0xc32180050a52 0xd0c00482990002 0x1a9c37082fb1422) (w 0x190c002800b0db2 0x17f2004c0010006 0x195c269859b068e 0x1a9c17d89031422)) (q (w 0xfa400086430db2 0x24268887b07ce 0x14a433e86510d2e 0x400280030a82) (w 0x3600581748013 0x148440240098012 0x1b6436a817d131e 0x14a433e86510006))) (q (q (w 0x5cc010400f8002 0x3c03d8437053e 0x400186d90a82 0x13dc009400f8dc2) (w 0x1c0d186d7052e 0xcc2009c00f033e 0x4c10c86d90726 0x140058003001e)) (q (w 0x2007c0010012 0x1a42ab4013850e 0x1c13780130cce 0x67c00186d90dca) (w 0x3c000818909a2 0x1600580050012 0x1b5400188eb0db1 0x19f400086bb0aca)))))) (q (q (q (q (w 0x1b6403c86a70fae 0x1e00580050006 0x1fc28c80b908f5 0x8f400182c106ce) (w 0x1b641db86a68013 0x3e00180070002 0xca409a83d90575 0x145c25984b50052)) (q (w 0xebc17d8a110686 0x1b64296867d00b6 0xa2009c0010006 0xf3c205801787b2) (w 0xd0c09e80030db2 0x14b433e82fb1422 0xc36c800b0c86 0x7ba00dc0010d4e))) (q (q (w 0xc36c8017057e 0x160c3018034802f 0x5c10986191126 0x10cc1ca8a11065a) (w 0xcc009801b05f6 0x19f436c86a70dc2 0x184434485d10b1a 0x190c003852d0d0e)) (q (w 0x14005800f0006 0x12c10140078002 0x212c1f58151097a 0xafc28d8213053a) (w 0x1aec23f80270002 0x1a242e884f708d6 0x190c29386850c1e 0x44003800b000a)))) (q (q (q (w 0x435380030db2 0x8bc2028534801f 0xb840114013857e 0x1b6432182fb006e) (w 0x11fc00086a70006 0xc02d80130d76 0x2c008800709ee 0x3c14c8001000a)) (q (w 0x242384007801a 0x5040cf8019047a 0xa7c13a84bc8013 0x1ca4328825104aa) (w 0xbec1c9867d0d1a 0x105c006c0010642 0x1b8400486bb02fa 0x436a80030db2))) (q (q (w 0x1e0c1f580de8013 0xc0a087cd05ba 0xb02007c27709ee 0x3e13b800f0596) (w 0x5f401584c90019 0x1b54004800f0d76 0x1400080030db2 0x1c19a800b000e)) (w 0x54237800b000a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h28 h30 h52 h58 h59 h64 h73 h90 h96 h105 h107 h109 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u43 := (R (R (R Z4026 u26 26) u90 90) u107 107)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2429678 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u71 Z1163 71),Z2463,Z3639⟩,⟨(R u71 Z364 71),Z1447,Z2699,Z3860⟩,⟨(R u7 Z720 7),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z2880 u52 52) u64 64),Z4151⟩,⟨Z935,(R u43 Z2188 43),Z3324,Z935⟩⟩,⟨⟨(R u65 Z71 65),(R Z1206 u32 32),(R (R Z2562 u52 52) u58 58),Z3696⟩,⟨Z477,Z1564,Z2767,Z3885⟩,⟨Z762,Z1868,(R u57 Z2927 57),Z762⟩,⟨Z971,(R u106 Z2260 106),Z3388,Z971⟩⟩,⟨⟨Z182,(R u96 Z1228 96),(R (R Z2618 u52 52) u59 59),Z3762⟩,⟨(R (R (R Z545 u67 67) u73 73) u107 107),(R u96 Z1588 96),Z2797,Z3987⟩,⟨(R u96 Z803 96),(R u101 Z1941 101),(R u57 Z3106 57),(R u96 Z803 96)⟩,⟨Z1021,Z2343,Z3500,Z1021⟩⟩,⟨⟨(R Z296 u69 69),(R Z1388 u89 89),Z2682,Z3823⟩,⟨Z652,Z1712,Z2833,(R (R Z4030 u26 26) u90 90)⟩,⟨(R Z889 u26 26),Z2054,Z3226,(R Z889 u26 26)⟩,⟨(R Z1123 u94 94),(R u43 Z2388 43),Z3575,(R Z1123 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u71 Z1171 71),(R Z2484 u128 128),Z3651⟩,⟨(R u71 Z370 71),Z1473,Z2722,Z3864⟩,⟨Z728,Z1822,(R (R Z2884 u52 52) u64 64),Z4160⟩,⟨Z944,(R (R u43 Z2195 43) u59 59),Z3333,Z944⟩⟩,⟨⟨Z156,(R u96 Z1213 96),Z2579,Z3721⟩,⟨Z493,Z1569,Z2780,Z3948⟩,⟨Z773,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z773⟩,⟨(R Z993 u52 52),(R u106 Z2264 106),Z3403,(R Z993 u52 52)⟩⟩,⟨⟨Z187,(R u57 Z1254 57),(R (R Z2642 u113 113) u123 123),Z3776⟩,⟨(R Z571 u28 28),Z1594,Z2806,Z3995⟩,⟨(R u65 Z840 65),Z2025,(R u57 Z3116 57),(R u65 Z840 65)⟩,⟨Z1051,(R Z2354 u42 42),Z3508,Z1051⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1392 u123 123),Z2686,Z3827⟩,⟨(R u30 Z664 30),(R (R Z1737 u33 33) u42 42),Z2839,Z4034⟩,⟨Z903,(R Z2058 u103 103),(R (R Z3234 u59 59) u64 64),Z903⟩,⟨(R Z1127 u94 94),(R u43 Z2401 43),Z3598,(R Z1127 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1177,(R u57 Z2490 57),Z3658⟩,⟨(R u1 Z398 1),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2753,Z3874⟩,⟨(R u71 Z740 71),(R Z1842 u52 52),Z2904,(R u71 Z740 71)⟩,⟨Z950,(R u43 Z2230 43),Z3351,Z950⟩⟩,⟨⟨Z160,Z1220,(R Z2590 u113 113),Z3737⟩,⟨Z499,(R Z1577 u32 32),Z2786,(R (R Z3962 u26 26) u90 90)⟩,⟨(R u96 Z787 96),(R u37 Z1910 37),(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64),(R u96 Z787 96)⟩,⟨Z1000,Z2269,Z3433,Z1000⟩⟩,⟨⟨(R Z191 u67 67),Z1355,Z2674,Z3784⟩,⟨Z594,(R u96 Z1638 96),Z2811,Z4001⟩,⟨Z864,Z2030,Z3158,Z864⟩,⟨Z1067,(R u106 Z2372 106),Z3515,Z1067⟩⟩,⟨⟨Z334,(R u96 Z1427 96),Z2690,Z3831⟩,⟨(R Z701 u94 94),(R u106 Z1753 106),(R Z2855 u103 103),Z4048⟩,⟨(R Z916 u90 90),(R u106 (R u105 Z2144 105) 106),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z916 u90 90)⟩,⟨(R u7 Z1139 7),Z2435,Z3604,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1195,(R u57 Z2503 57),Z3666⟩,⟨Z441,(R u30 Z1520 30),Z2760,Z3881⟩,⟨(R u71 Z748 71),Z1856,(R Z2910 u128 128),(R u71 Z748 71)⟩,⟨(R Z964 u67 67),Z2240,Z3382,(R Z964 u67 67)⟩⟩,⟨⟨(R Z164 u3 3),Z1224,Z2606,Z3758⟩,⟨(R u43 Z509 43),(R u96 Z1583 96),Z2792,Z3979⟩,⟨Z797,(R u101 Z1934 101),(R (R (R Z3101 u122 122) u123 123) u128 128),Z797⟩,⟨Z1017,Z2329,Z3439,Z1017⟩⟩,⟨⟨Z287,(R (R Z1365 u28 28) u59 59),Z2678,Z3791⟩,⟨Z599,(R (R u96 (R Z1655 u94 94) 96) u128 128),Z2824,(R (R Z4022 u26 26) u90 90)⟩,⟨Z876,Z2050,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),Z876⟩,⟨(R u30 Z1091 30),Z2382,Z3546,(R u30 Z1091 30)⟩⟩,⟨⟨(R u7 Z342 7),(R u96 Z1438 96),Z2694,Z3837⟩,⟨(R u7 Z710 7),Z1765,Z2862,Z4064⟩,⟨Z922,(R u106 (R u105 Z2152 105) 106),Z3318,Z922⟩,⟨(R u7 Z1148 7),(R Z2456 u64 64),Z3620,(R u7 Z1148 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u71 Z1165 71),Z2470,Z3641⟩,⟨(R u71 Z366 71),(R u30 Z1448 30),Z2700,Z3861⟩,⟨(R u7 Z722 7),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),(R (R Z2881 u52 52) u64 64),Z4154⟩,⟨(R Z938 u3 3),(R (R u43 (R Z2191 u41 41) 43) u59 59),Z3327,(R Z938 u3 3)⟩⟩,⟨⟨Z87,Z1209,(R (R Z2563 u52 52) u58 58),Z3716⟩,⟨(R u106 Z479 106),Z1565,Z2768,Z3886⟩,⟨Z765,Z1870,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z765⟩,⟨Z976,(R u106 Z2261 106),Z3390,Z976⟩⟩,⟨⟨Z183,(R u57 Z1248 57),(R (R Z2619 u52 52) u59 59),Z3763⟩,⟨Z546,(R u96 Z1589 96),Z2798,Z3992⟩,⟨(R u96 Z804 96),Z2011,(R u57 Z3110 57),(R u96 Z804 96)⟩,⟨Z1022,Z2344,Z3501,Z1022⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1389 u89 89) u123 123),Z2683,Z3824⟩,⟨Z653,Z1724,Z2834,(R (R Z4031 u26 26) u90 90)⟩,⟨Z891,Z2055,Z3231,Z891⟩,⟨(R Z1124 u94 94),(R u43 Z2389 43),Z3578,(R Z1124 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1172 71),(R Z2485 u128 128),Z3652⟩,⟨Z386,(R (R (R Z1495 u89 89) u94 94) u125 125),(R u101 Z2729 101),Z3866⟩,⟨(R u71 Z733 71),Z1825,(R (R Z2885 u52 52) u64 64),Z4162⟩,⟨Z945,Z2223,Z3335,Z945⟩⟩,⟨⟨Z157,Z1215,Z2580,Z3722⟩,⟨Z494,Z1571,Z2781,Z3956⟩,⟨Z776,Z1905,(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64),Z776⟩,⟨(R (R Z994 u28 28) u52 52),(R u106 Z2265 106),Z3413,(R (R Z994 u28 28) u52 52)⟩⟩,⟨⟨(R Z188 u67 67),Z1341,(R Z2643 u113 113),Z3778⟩,⟨(R Z572 u28 28),Z1595,Z2807,Z3997⟩,⟨(R u65 Z843 65),Z2026,(R u57 Z3117 57),(R u65 Z843 65)⟩,⟨Z1054,(R u106 Z2366 106),Z3509,Z1054⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1393 u89 89) u123 123),Z2687,Z3828⟩,⟨(R u30 Z668 30),(R u106 Z1749 106),Z2841,Z4038⟩,⟨Z906,(R Z2059 u103 103),(R (R Z3236 u59 59) u64 64),Z906⟩,⟨(R Z1128 u94 94),Z2418,Z3599,(R Z1128 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1182,(R u57 Z2493 57),Z3661⟩,⟨(R u1 Z401 1),(R u30 Z1508 30),Z2754,Z3875⟩,⟨(R u71 Z742 71),(R Z1843 u52 52),(R Z2907 u128 128),(R u71 Z742 71)⟩,⟨Z952,(R u43 Z2231 43),Z3352,Z952⟩⟩,⟨⟨Z161,Z1221,(R (R Z2591 u113 113) u122 122),Z3739⟩,⟨(R u43 Z500 43),(R u96 Z1580 96),Z2788,Z3964⟩,⟨(R u96 Z790 96),(R u37 Z1913 37),Z3098,(R u96 Z790 96)⟩,⟨Z1001,(R Z2274 u107 107),Z3434,Z1001⟩⟩,⟨⟨Z247,Z1358,Z2675,Z3786⟩,⟨Z595,(R u96 Z1649 96),Z2813,Z4016⟩,⟨Z865,Z2031,(R u30 Z3178 30),Z865⟩,⟨(R Z1075 u69 69),(R u106 Z2373 106),Z3525,(R Z1075 u69 69)⟩⟩,⟨⟨(R u7 Z339 7),Z1428,Z2691,Z3832⟩,⟨(R Z702 u94 94),(R u106 Z1755 106),(R Z2856 u103 103),Z4053⟩,⟨Z917,(R u106 (R u105 Z2145 105) 106),(R (R (R Z3260 u123 123) u125 125) u128 128),Z917⟩,⟨(R u7 Z1143 7),Z2444,Z3606,(R u7 Z1143 7)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1198,Z2541,Z3670⟩,⟨Z451,(R (R u30 (R Z1521 u26 26) 30) u32 32),Z2764,Z3882⟩,⟨(R u71 Z751 71),Z1857,(R Z2911 u128 128),(R u71 Z751 71)⟩,⟨(R Z966 u67 67),Z2241,Z3384,(R Z966 u67 67)⟩⟩,⟨⟨Z178,(R u96 Z1225 96),Z2613,Z3759⟩,⟨(R u43 Z512 43),(R u96 Z1584 96),Z2793,(R (R Z3981 u26 26) u90 90)⟩,⟨(R u96 Z798 96),(R u101 Z1935 101),(R (R Z3102 u122 122) u123 123),(R u96 Z798 96)⟩,⟨Z1018,Z2332,Z3467,Z1018⟩⟩,⟨⟨Z290,(R (R Z1366 u28 28) u59 59),Z2679,Z3803⟩,⟨Z628,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z2829 u39 39),(R (R Z4027 u26 26) u90 90)⟩,⟨Z877,Z2051,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),Z877⟩,⟨(R u30 Z1094 30),(R u43 Z2383 43),Z3550,(R u30 Z1094 30)⟩⟩,⟨⟨(R u7 Z343 7),(R u96 Z1439 96),Z2696,Z3854⟩,⟨(R u7 Z713 7),(R u43 Z1773 43),Z2863,Z4110⟩,⟨Z924,(R u106 Z2154 106),Z3319,Z924⟩,⟨(R u7 Z1149 7),(R Z2458 u64 64),Z3632,(R u7 Z1149 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1167 71),(R Z2482 u128 128),Z3644⟩,⟨(R u71 Z367 71),(R u30 Z1449 30),(R u37 Z2703 37),Z3862⟩,⟨(R u7 Z723 7),Z1818,(R Z2882 u52 52),Z4156⟩,⟨(R Z940 u3 3),(R (R u43 (R Z2193 u41 41) 43) u59 59),Z3328,(R Z940 u3 3)⟩⟩,⟨⟨Z141,(R u96 Z1210 96),(R (R Z2565 u52 52) u58 58),Z3718⟩,⟨(R u106 Z481 106),Z1566,Z2770,Z3940⟩,⟨Z769,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3052,Z769⟩,⟨Z982,(R u106 Z2262 106),Z3394,Z982⟩⟩,⟨⟨Z184,(R u57 Z1250 57),Z2630,Z3764⟩,⟨(R Z569 u28 28),Z1590,Z2800,Z3993⟩,⟨(R u1 Z814 1),Z2022,(R u57 Z3111 57),(R u1 Z814 1)⟩,⟨Z1023,Z2345,Z3505,Z1023⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1390 u89 89) u123 123),Z2684,Z3825⟩,⟨(R u30 Z655 30),Z1728,Z2836,(R (R Z4032 u26 26) u90 90)⟩,⟨Z894,Z2056,(R (R Z3232 u59 59) u64 64),Z894⟩,⟨Z1125,Z2392,Z3579,Z1125⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u71 Z1174 71),(R Z2486 u128 128),Z3654⟩,⟨(R u1 Z392 1),(R (R (R Z1496 u89 89) u94 94) u125 125),(R u101 Z2742 101),Z3868⟩,⟨(R u71 Z736 71),Z1831,Z2892,Z4163⟩,⟨Z947,(R u43 Z2228 43),Z3339,Z947⟩⟩,⟨⟨Z158,(R u96 Z1217 96),(R (R Z2588 u113 113) u122 122),Z3724⟩,⟨Z496,Z1572,Z2783,Z3957⟩,⟨(R Z779 u32 32),(R u37 Z1906 37),(R (R (R (R Z3076 u28 28) u52 52) u58 58) u59 59),(R Z779 u32 32)⟩,⟨(R (R Z995 u28 28) u52 52),Z2267,Z3415,(R (R Z995 u28 28) u52 52)⟩⟩,⟨⟨(R Z189 u67 67),Z1352,(R (R Z2644 u113 113) u123 123),Z3782⟩,⟨Z577,Z1597,Z2808,Z3998⟩,⟨(R u65 Z849 65),Z2028,(R u57 Z3118 57),(R u65 Z849 65)⟩,⟨Z1058,(R u106 Z2367 106),Z3510,Z1058⟩⟩,⟨⟨(R u71 Z321 71),(R u96 Z1425 96),Z2688,Z3829⟩,⟨(R u30 Z671 30),Z1750,Z2843,Z4044⟩,⟨Z909,(R Z2060 u103 103),Z3257,Z909⟩,⟨(R u7 Z1135 7),(R (R (R Z2430 u103 103) u107 107) u109 109),Z3601,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1186,(R u57 Z2497 57),Z3663⟩,⟨(R Z410 u41 41),(R u30 Z1509 30),Z2755,Z3876⟩,⟨(R u71 Z745 71),(R Z1844 u52 52),Z2908,(R u71 Z745 71)⟩,⟨Z958,(R u43 Z2232 43),Z3359,Z958⟩⟩,⟨⟨(R Z162 u3 3),(R u96 Z1222 96),(R (R Z2592 u113 113) u122 122),Z3742⟩,⟨(R u43 Z503 43),(R u96 Z1581 96),Z2790,Z3968⟩,⟨(R u96 Z794 96),(R u101 Z1932 101),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u96 Z794 96)⟩,⟨Z1009,(R u37 Z2278 37),Z3436,Z1009⟩⟩,⟨⟨(R Z272 u5 5),(R (R Z1363 u28 28) u59 59),Z2676,Z3787⟩,⟨Z597,(R u96 (R Z1653 u94 94) 96),Z2815,(R (R Z4017 u26 26) u90 90)⟩,⟨Z868,(R Z2033 u39 39),(R (R Z3179 u58 58) u64 64),Z868⟩,⟨Z1076,(R u106 Z2374 106),Z3534,Z1076⟩⟩,⟨⟨(R u7 Z340 7),Z1430,Z2692,Z3833⟩,⟨(R Z704 u94 94),(R u106 Z1758 106),(R Z2858 u103 103),Z4059⟩,⟨Z919,(R u106 (R u105 Z2148 105) 106),(R (R Z3262 u123 123) u128 128),Z919⟩,⟨(R u7 Z1145 7),Z2446,Z3610,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1201,Z2551,Z3689⟩,⟨(R (R Z465 u26 26) u42 42),(R (R u30 (R Z1526 u26 26) 30) u32 32),Z2765,Z3883⟩,⟨Z754,Z1865,(R u57 Z2923 57),Z754⟩,⟨(R Z969 u67 67),Z2242,Z3385,(R Z969 u67 67)⟩⟩,⟨⟨Z179,(R u96 Z1226 96),(R (R Z2615 u52 52) u59 59),Z3760⟩,⟨Z525,(R u96 Z1585 96),Z2795,Z3982⟩,⟨(R u96 Z800 96),(R u101 Z1938 101),(R (R Z3103 u123 123) u128 128),(R u96 Z800 96)⟩,⟨Z1019,Z2333,Z3469,Z1019⟩⟩,⟨⟨Z293,Z1373,Z2680,Z3820⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R (R u96 Z1657 96) u128 128),(R Z2830 u39 39),(R (R Z4028 u26 26) u90 90)⟩,⟨Z880,Z2052,(R (R (R Z3209 u94 94) u122 122) u125 125),Z880⟩,⟨Z1099,Z2385,Z3572,Z1099⟩⟩,⟨⟨(R u7 Z344 7),Z1440,Z2697,Z3858⟩,⟨(R u7 Z714 7),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2869,Z4112⟩,⟨Z926,(R u106 Z2161 106),Z3321,Z926⟩,⟨(R u71 Z1158 71),(R Z2460 u64 64),Z3633,(R u71 Z1158 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R u71 Z1169 71),Z2483,Z3645⟩,⟨(R u71 Z368 71),(R u30 Z1450 30),(R u37 Z2712 37),Z3863⟩,⟨(R u7 Z725 7),Z1819,(R Z2883 u64 64),Z4157⟩,⟨(R Z943 u3 3),(R (R u43 (R Z2194 u41 41) 43) u59 59),Z3331,(R Z943 u3 3)⟩⟩,⟨⟨Z155,Z1212,(R (R Z2567 u52 52) u58 58),Z3719⟩,⟨(R u106 Z484 106),Z1568,Z2771,(R (R Z3942 u26 26) u90 90)⟩,⟨Z771,(R u101 Z1892 101),(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64),Z771⟩,⟨(R (R Z992 u28 28) u52 52),(R u106 Z2263 106),Z3401,(R (R Z992 u28 28) u52 52)⟩⟩,⟨⟨Z185,(R u57 Z1251 57),(R (R Z2641 u113 113) u123 123),Z3775⟩,⟨(R Z570 u28 28),Z1592,Z2804,Z3994⟩,⟨(R u1 Z821 1),Z2023,(R u57 Z3112 57),(R u1 Z821 1)⟩,⟨(R Z1046 u5 5),Z2349,Z3506,(R Z1046 u5 5)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z1391 u89 89) u123 123),Z2685,Z3826⟩,⟨(R u30 Z662 30),(R (R Z1734 u33 33) u42 42),Z2837,(R (R Z4033 u26 26) u90 90)⟩,⟨Z897,Z2057,(R (R Z3233 u59 59) u64 64),Z897⟩,⟨(R Z1126 u94 94),(R u43 Z2394 43),Z3589,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u71 Z1175 71),(R Z2487 u128 128),Z3656⟩,⟨(R u1 Z395 1),(R (R Z1497 u94 94) u125 125),(R (R Z2748 u113 113) u125 125),Z3873⟩,⟨(R u71 Z739 71),(R Z1839 u52 52),Z2895,Z4164⟩,⟨Z948,(R u43 Z2229 43),Z3341,Z948⟩⟩,⟨⟨Z159,(R u96 Z1219 96),(R (R Z2589 u113 113) u122 122),Z3735⟩,⟨(R u43 Z497 43),(R Z1574 u32 32),Z2784,Z3958⟩,⟨(R Z782 u32 32),(R u37 Z1908 37),(R (R (R (R Z3077 u28 28) u52 52) u59 59) u64 64),(R Z782 u32 32)⟩,⟨(R (R Z996 u28 28) u52 52),Z2268,Z3432,(R (R Z996 u28 28) u52 52)⟩⟩,⟨⟨(R Z190 u67 67),Z1353,(R (R Z2646 u113 113) u123 123),Z3783⟩,⟨Z593,Z1598,Z2810,(R (R Z3999 u26 26) u90 90)⟩,⟨(R (R Z859 u89 89) u113 113),Z2029,(R u57 Z3123 57),(R (R Z859 u89 89) u113 113)⟩,⟨Z1064,(R u106 Z2368 106),Z3512,Z1064⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u96 Z1426 96),Z2689,Z3830⟩,⟨(R Z699 u94 94),(R u106 Z1752 106),Z2850,Z4046⟩,⟨(R Z912 u90 90),(R Z2061 u103 103),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z912 u90 90)⟩,⟨(R u7 Z1137 7),(R (R (R Z2434 u103 103) u107 107) u109 109),Z3602,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1189,(R u57 Z2499 57),Z3665⟩,⟨Z440,(R u30 Z1510 30),Z2758,Z3880⟩,⟨(R u71 Z746 71),Z1850,(R Z2909 u128 128),(R u71 Z746 71)⟩,⟨Z961,(R u43 Z2233 43),Z3372,Z961⟩⟩,⟨⟨(R Z163 u3 3),(R u96 Z1223 96),Z2594,Z3756⟩,⟨Z505,(R u96 Z1582 96),Z2791,Z3974⟩,⟨(R u96 Z796 96),(R u101 Z1933 101),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u96 Z796 96)⟩,⟨Z1011,(R Z2299 u41 41),Z3437,Z1011⟩⟩,⟨⟨Z284,(R (R Z1364 u28 28) u59 59),Z2677,Z3789⟩,⟨Z598,(R (R u96 (R Z1654 u94 94) 96) u128 128),Z2817,(R (R Z4018 u26 26) u90 90)⟩,⟨Z871,(R Z2034 u39 39),(R (R (R Z3205 u122 122) u125 125) u128 128),Z871⟩,⟨(R u30 Z1087 30),(R Z2379 u109 109),Z3545,(R u30 Z1087 30)⟩⟩,⟨⟨(R u7 Z341 7),(R u96 Z1437 96),Z2693,Z3835⟩,⟨Z705,(R Z1761 u97 97),Z2859,Z4061⟩,⟨Z921,(R u106 (R u105 Z2150 105) 106),Z3317,Z921⟩,⟨(R u7 Z1146 7),Z2450,Z3613,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1203 u32 32),Z2560,Z3691⟩,⟨(R (R Z466 u26 26) u42 42),Z1553,Z2766,Z3884⟩,⟨Z758,Z1866,(R u57 Z2925 57),Z758⟩,⟨Z970,Z2243,Z3386,Z970⟩⟩,⟨⟨Z180,Z1227,(R (R Z2616 u52 52) u59 59),Z3761⟩,⟨(R (R (R Z541 u67 67) u73 73) u107 107),(R u96 Z1586 96),Z2796,Z3983⟩,⟨(R u96 Z801 96),(R u101 Z1939 101),(R (R Z3104 u122 122) u128 128),(R u96 Z801 96)⟩,⟨Z1020,Z2339,Z3488,Z1020⟩⟩,⟨⟨(R Z295 u69 69),Z1384,Z2681,Z3821⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z2832 u39 39),(R (R Z4029 u26 26) u90 90)⟩,⟨Z883,Z2053,Z3211,Z883⟩,⟨Z1105,Z2386,Z3574,Z1105⟩⟩,⟨⟨Z360,(R Z1444 u90 90),Z2698,Z3859⟩,⟨(R u7 Z716 7),(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),Z2875,Z4148⟩,⟨Z932,(R (R u106 Z2169 106) u122 122),Z3322,Z932⟩,⟨(R u71 Z1161 71),(R Z2461 u64 64),Z3635,(R u71 Z1161 71)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
