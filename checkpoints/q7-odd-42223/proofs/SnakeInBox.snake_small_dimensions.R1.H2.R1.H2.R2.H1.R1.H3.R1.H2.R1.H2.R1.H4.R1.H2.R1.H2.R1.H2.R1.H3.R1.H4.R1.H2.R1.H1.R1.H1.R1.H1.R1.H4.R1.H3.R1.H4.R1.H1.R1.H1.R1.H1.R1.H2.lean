import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117659958689846) (lf 155653) (lf 155653)) (lf 15369314437) (lf 13758931085) (lf 974935)) (node (node (lf 385041) (lf 139653010145376) (lf 385041) (lf 385041)) (lf 7449485359) (lf 123159866572952) (lf 3195149)) (node (lf 118207768879251) (lf 101717107875993) (lf 6778806307) (lf 3178861)) (node (lf 10805829783) (lf 97926681115943859833552900) (lf 1639370194860933196) (lf 11544002588))) (node (node (node (lf 4630683653) (lf 13422362691) (lf 4630683653) (lf 4630683653)) (lf 88859811120685952419553286) (lf 53331750363153) (lf 1007723)) (node (lf 1187857) (lf 1369129474381430800) (lf 123160135041180) (lf 3326235)) (node (lf 17593863946248) (lf 4362510365) (lf 4353927054535982596166) (lf 11274616839)) (node (lf 35736342700049) (lf 8486466157489704943750) (lf 17114718439) (lf 98967321215016))) (node (node (node (lf 22541666164741) (lf 17047249022) (lf 22541666164741) (lf 22541666164741)) (lf 26391030841352) (lf 5839151123) (lf 572024230805094462)) (node (lf 1812127763) (lf 7084346957107568115856) (lf 123710025162911) (lf 3227955)) (node (lf 1270064574955216914) (lf 35738356162593) (lf 57731273498697) (lf 1105999)) (node (lf 106113677893777) (lf 128106595147913) (lf 1153052362330144944) (lf 12886310976))) (node (node (node (lf 110511187435657) (lf 15302516836) (lf 110511187435657) (lf 110511187435657)) (lf 11745468587) (lf 531476438915268630) (lf 141304291655872)) (node (lf 46731190509573) (lf 279253416822489110) (lf 123710025113761) (lf 3162443)) (node (lf 87971467575436) (lf 680003) (lf 15638241449) (lf 11543969816)) (node (lf 441380254091886627) (lf 1794255) (lf 2023669) (lf 109963242962996)))) (node (node (node (node (lf 1335429) (lf 139650191573046) (lf 1335429) (lf 1335429)) (lf 15369412741) (lf 1695823) (lf 8523800631)) (node (lf 647215) (lf 7449600047) (lf 549490837693284378) (lf 3260687)) (node (lf 118209782145171) (lf 106115288604825) (lf 15772459235) (lf 3211631)) (node (lf 14966579351) (lf 1026932878649893058) (lf 15906676909) (lf 10469531676))) (node (node (node (lf 13221601413) (lf 1695939) (lf 13221601413) (lf 13221601413)) (lf 100617059377319) (lf 123709085556881) (lf 17114816747)) (node (lf 3288604689) (lf 106114751783081) (lf 53332690034719) (lf 3293473)) (node (lf 119307817394327) (lf 173727132581916) (lf 128108608413863) (lf 12080021511)) (node (lf 87045020344130017658339344) (lf 44535120453641) (lf 131407411994799) (lf 13087604776))) (node (node (node (lf 40133852274697) (lf 117661166649416) (lf 40133852274697) (lf 40133852274697)) (lf 57177826205704) (lf 14698569875) (lf 141304358887647)) (node (lf 115459056910483) (lf 3691405347) (lf 9371950412022486253726) (lf 3277117)) (node (lf 10671579283) (lf 141300197695665) (lf 57731273269289) (lf 14362001415)) (node (lf 123705863905425) (lf 8560262138234951729288) (lf 1153051262549885104) (lf 1409103))) (node (node (node (lf 7379382255801213173892) (lf 17047347326) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15772016811) (lf 8191327264458147414166) (lf 3219847)) (node (lf 83418980732527781374738436) (lf 531458844581478422) (lf 141302345474257) (lf 3293515)) (node (lf 120956816408716) (lf 1728707) (lf 1925227) (lf 10201096216)) (node (lf 11476983971) (lf 1925339) (lf 2056439) (lf 117659824472116)))) (node (node (node (node (lf 1335443) (lf 12885549120) (lf 1335443) (lf 1335443)) (lf 1026919682631073924) (lf 909391) (lf 17114783975)) (node (lf 1433745) (lf 11745452199) (lf 14832853147) (lf 3195157)) (node (lf 7896026205551422750854) (lf 864792845361676440) (lf 59930162520133) (lf 3342703)) (node (lf 53328528793629) (lf 1630279) (lf 69826438324327) (lf 13892812828))) (node (node (node (lf 188423) (lf 14362894422) (lf 188423) (lf 188423)) (lf 127005875298467) (lf 14027399313) (lf 2056411)) (node (lf 10805715085) (lf 11879686313) (lf 69825364451415) (lf 3260711)) (node (lf 119309428072601) (lf 69823350956079) (lf 9076870068535266394310) (lf 12885426183)) (node (lf 106113677910173) (lf 468414498119122952) (lf 17248936173) (lf 11274977320))) (node (node (node (lf 79791760605864921497911300) (lf 139651399532616) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12416589993) (lf 46734747664404) (lf 1153061709118619870)) (node (lf 46731190509587) (lf 3557179412) (lf 6510329888) (lf 3350935)) (node (lf 2214830107) (lf 140750441873584) (lf 7047028777) (lf 15301640199)) (node (lf 8265006124671624773784) (lf 745549) (lf 974899) (lf 15033794656))) (node (node (node (lf 95117487743109) (lf 15435874388) (lf 95117487743109) (lf 95117487743109)) (lf 97318390292621) (lf 9076798001593970114710) (lf 3285391)) (node (lf 30238650343447) (lf 135252279746710) (lf 8302034753247350751392) (lf 3244369)) (node (lf 6375612447) (lf 55530505183301) (lf 7449960547) (lf 13892780056)) (node (lf 12148121763) (lf 7315529805) (lf 2056403) (lf 139650057355316)))) (node (node (node (node (lf 1089541) (lf 123158187999296) (lf 1089541) (lf 1089541)) (lf 56627600613411) (lf 1958095) (lf 16577781943)) (node (lf 1433759) (lf 1450033) (lf 123709890863261) (lf 3227927)) (node (lf 18143619768329) (lf 2048154) (lf 57181383442500) (lf 10200743943)) (node (lf 18143888220177) (lf 98531217821735768159698950) (lf 13503584176538449985582) (lf 125354795368476))) (node (node (node (lf 1237127) (lf 15302418532) (lf 1237127) (lf 1237127)) (lf 8486322021408760414342) (lf 5839167571) (lf 69827243663423)) (node (lf 7674638256168252833928) (lf 106114751733905) (lf 105785658223678075989245982) (lf 3211569)) (node (lf 972878684850667656) (lf 11732417495893667069982) (lf 9076870068535266164902) (lf 1597575)) (node (lf 123708011454623) (lf 128107132035271) (lf 17248936145) (lf 126455112319016))) (node (node (node (lf 92919001325701) (lf 14362992726) (lf 92919001325701) (lf 92919001325701)) (lf 15637881001) (lf 52232641372183) (lf 17249067233)) (node (lf 46731190542357) (lf 34638307680295) (lf 123710025212113) (lf 3211591)) (node (lf 88521223397517) (lf 1153027619828400288) (lf 15638257865) (lf 17046683655)) (node (lf 1335331) (lf 1695949) (lf 811091) (lf 100067638165556))) (node (node (node (lf 95118293049477) (lf 126458199326806) (lf 95118293049477) (lf 95118293049477)) (lf 1062946280693907596) (lf 123709622395033) (lf 3211529)) (node (lf 84022336846697872777953286) (lf 101717107974313) (lf 9445746396616225063072) (lf 3162463)) (node (lf 6375596055) (lf 55531042086981) (lf 9224444023324234498218) (lf 125354526933016)) (node (lf 11611218053) (lf 15906513101) (lf 16443539636) (lf 109963377180726))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123157516910646) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12148121733) (lf 15906611405) (lf 974903)) (node (node (lf 647185) (lf 126459138850916) (lf 647185) (lf 647185)) (lf 4228243499) (lf 1794139) (lf 3162383)) (node (lf 100615985504407) (lf 106115288703145) (lf 7181492323) (lf 3195245)) (node (lf 14966595743) (lf 125907840344261) (lf 15906726117) (lf 98966515908636))) (node (node (node (lf 1122437) (lf 13423370312) (lf 1122437) (lf 1122437)) (lf 88859811120685952352403462) (lf 12396576851988690042896) (lf 1007707)) (node (lf 2214731785) (lf 97318524526761) (lf 1826911) (lf 3178785)) (node (lf 17593863929864) (lf 532533) (lf 4353927054535982596134) (lf 11275395112)) (node (lf 53328528744465) (lf 1646665) (lf 16040911023) (lf 100066832859176))) (node (node (node (lf 40133852209157) (lf 13422420040) (lf 40133852209157) (lf 40133852209157)) (lf 57177826205734) (lf 102157552558725185994768402) (lf 572024230804963390)) (node (lf 3025491222364862709779) (lf 3691421747) (lf 140202833862815) (lf 3277107)) (node (lf 10671595675) (lf 4362477601) (lf 57731273498665) (lf 1695879)) (node (lf 123705863938193) (lf 8560262142083443769540) (lf 1071986469257216176) (lf 1409091))) (node (node (node (lf 110512261177481) (lf 15435874383) (lf 110512261177481) (lf 110512261177481)) (lf 11611234467) (lf 119311441748167) (lf 3162371)) (node (lf 46732801187861) (lf 531458844581576742) (lf 141302345490593) (lf 3195211)) (node (lf 990879889489084556) (lf 811075) (lf 128108474212521) (lf 98966247473176)) (node (lf 1368227) (lf 1925327) (lf 2056437) (lf 12080242740)))) (node (node (node (node (lf 1597573) (lf 12885450816) (lf 1597573) (lf 1597573)) (lf 1026919682631073954) (lf 663631) (lf 7986798679)) (node (lf 9961593105864873607174) (lf 11879702699) (lf 14967087323) (lf 3293455)) (node (lf 118209782210711) (lf 864792845495992488) (lf 15772475619) (lf 3244399)) (node (lf 999887088878043286) (lf 918844288368394372) (lf 15906480301) (lf 13087506460))) (node (node (node (lf 1613957) (lf 688195) (lf 1613957) (lf 1613957)) (lf 127005338443943) (lf 14027432081) (lf 17114816731)) (node (lf 5436088337) (lf 11879702697) (lf 69825498701911) (lf 3326241)) (node (lf 101715094462601) (lf 35738356211759) (lf 131407143526599) (lf 12080701492)) (node (lf 87046200935750735069642768) (lf 44535120437257) (lf 140203773452463) (lf 109962437656616))) (node (node (node (lf 40134926016521) (lf 123158724870216) (lf 40134926016521) (lf 40134926016521)) (lf 11879653543) (lf 46734814781461) (lf 140204310388959)) (node (lf 15944596496403) (lf 3691405331) (lf 1843297) (lf 3309885)) (node (lf 14698111123) (lf 141300197695649) (lf 7047258185) (lf 14362402902)) (node (lf 123708011454617) (lf 8560262142083443769480) (lf 1007735) (lf 1695916))) (node (node (node (lf 7379454313395251101828) (lf 14362001492) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15771984035) (lf 9076798002144061571222) (lf 3227907)) (node (lf 1237015) (lf 101717107859607) (lf 141302345474209) (lf 3342667)) (node (lf 120957017759884) (lf 1859779) (lf 7449976939) (lf 13087473688)) (node (lf 11611218083) (lf 1053962173398220994) (lf 2023651) (lf 123157382692916)))) (node (node (node (node (lf 1597587) (lf 13893107776) (lf 1597587) (lf 1597587)) (lf 1368103) (lf 1712335) (lf 17114783959)) (node (lf 1695889) (lf 16040452267) (lf 14967070875) (lf 3277077)) (node (lf 1253401) (lf 16845725851) (lf 59930430971973) (lf 3252619)) (node (lf 35736342749209) (lf 56630687899719) (lf 69826438324271) (lf 10469670940))) (node (node (node (lf 319495) (lf 15033172035) (lf 319495) (lf 319495)) (lf 127005875364007) (lf 15101206673) (lf 1007725)) (node (lf 10805715081) (lf 106114751766673) (lf 69825364418591) (lf 3195179)) (node (lf 828750302635278472) (lf 69823350956063) (lf 9076870068535266394278) (lf 12886007872)) (node (lf 123705863954589) (lf 468418346611163144) (lf 16040960209) (lf 117659019165736))) (node (node (node (lf 84122371432581) (lf 688207) (lf 84122371432581) (lf 84122371432581)) (lf 11879653513) (lf 5704810516) (lf 1153061709118554334)) (node (lf 46732801122323) (lf 16443187381) (lf 53332622835744) (lf 3178821)) (node (lf 1946378261) (lf 140750441873568) (lf 15638257893) (lf 15301927012)) (node (lf 8265006124671624773776) (lf 745551) (lf 1007715) (lf 15302230116))) (node (node (node (lf 95118293082253) (lf 17046683732) (lf 95118293082253) (lf 95118293082253)) (lf 11611234445) (lf 123709622509769) (lf 3326211)) (node (lf 47830836387863) (lf 1107986675685179542) (lf 9445746397716005191840) (lf 3293521)) (node (lf 2080595991) (lf 55531042054213) (lf 16040960235) (lf 10201235480)) (node (lf 15369347235) (lf 7315497029) (lf 1859795) (lf 105565330604086)))) (node (node (node (node (lf 1409359877) (lf 125357211287616) (lf 1409359877) (lf 1409359877)) (lf 30239724216359) (lf 1712209) (lf 16577650871)) (node (lf 1695903) (lf 35737416622121) (lf 123160135155916) (lf 3277079)) (node (lf 18143619751945) (lf 16778608794) (lf 9003074085041039229124) (lf 10201653272)) (node (lf 53328528777241) (lf 127008023060679) (lf 16040943847) (lf 126454307012636))) (node (node (node (lf 1368199) (lf 15435874371) (lf 1368199) (lf 1368199)) (lf 8486322024707295297670) (lf 6107603027) (lf 69827243532351)) (node (lf 1204243) (lf 12953460905) (lf 123710025195735) (lf 3260721)) (node (lf 7969822190145161576584) (lf 1581121) (lf 9076870067985174806694) (lf 13422362631)) (node (lf 88521223381137) (lf 114912455614601) (lf 17248919785) (lf 139649252048936))) (node (node (node (lf 110511187370117) (lf 15033172047) (lf 110511187370117) (lf 110511187370117)) (lf 8560118009301034123400) (lf 531476438915366982) (lf 17249067201)) (node (lf 29138736029701) (lf 34638307680279) (lf 141302345490653) (lf 3227975)) (node (lf 121506840682651) (lf 1597507) (lf 15638257833) (lf 17046757502)) (node (lf 3422871587) (lf 1679555) (lf 811059) (lf 105565196386356))) (node (node (node (lf 112710479093893) (lf 139652339056726) (lf 112710479093893) (lf 112710479093893)) (lf 1433647) (lf 123159866687688) (lf 3227913)) (node (lf 84023517438318590189256710) (lf 101717107974297) (lf 1859683) (lf 3211615)) (node (lf 6375858207) (lf 55531042021381) (lf 1941613) (lf 126454038577176)) (node (lf 15369347241) (lf 14027432077) (lf 2023543) (lf 12214460470))))) (node (node (node (node (node (lf 1106053) (lf 125356540198966) (lf 1106053) (lf 1106053)) (lf 15369412781) (lf 14832738445) (lf 8523800679)) (node (node (lf 385055) (lf 139653278580836) (lf 385055) (lf 385055)) (lf 4228243495) (lf 6376087635) (lf 3211535)) (node (lf 118208171548823) (lf 106115288703129) (lf 6913024035) (lf 3244397)) (node (lf 10671579287) (lf 112713432342661) (lf 15906726061) (lf 100066027552796))) (node (node (node (lf 13221568645) (lf 1695811) (lf 13221568645) (lf 13221568645)) (lf 100616656707747) (lf 14027432137) (lf 8523833451)) (node (lf 3288473609) (lf 106114751783085) (lf 53332690034775) (lf 3244321)) (node (lf 88520954929289) (lf 532509) (lf 4353900032388126785574) (lf 1409031)) (node (lf 53330676293657) (lf 44535120453701) (lf 17114718383) (lf 105564391079976))) (node (node (node (lf 40134925950981) (lf 13893173320) (lf 40134925950981) (lf 40134925950981)) (lf 57177356419080) (lf 14698602707) (lf 572024230268092478)) (node (lf 10403111059) (lf 3557187619) (lf 8265145767599913156766) (lf 3195197)) (node (lf 10537361555) (lf 35738289045536) (lf 7047274569) (lf 688135)) (node (lf 123708011454621) (lf 7969930299079227113608) (lf 1153052362329948336) (lf 1597612))) (node (node (node (lf 110512261243017) (lf 15436734566) (lf 110512261243017) (lf 110512261243017)) (lf 15772000427) (lf 122609976533143) (lf 3187075)) (node (lf 46732801122309) (lf 531458844581576726) (lf 141302345474265) (lf 3244363)) (node (lf 120957017759898) (lf 1614019) (lf 15638012073) (lf 100065759117336)) (node (lf 1400995) (lf 1794243) (lf 2007267) (lf 13893009460)))) (node (node (node (node (lf 1204359) (lf 13087801408) (lf 1204359) (lf 1204359)) (lf 1026915284316078212) (lf 647239) (lf 7986798647)) (node (lf 1187975) (lf 11879702695) (lf 14832853203) (lf 3326223)) (node (lf 6715326495144419672198) (lf 833265998702641304) (lf 15504007331) (lf 3285391)) (node (lf 1318945) (lf 1026930679425286276) (lf 1067481769849749676) (lf 109961632350236))) (node (node (node (lf 1105927) (lf 1597524) (lf 1105927) (lf 1105927)) (lf 127005875314855) (lf 15101206729) (lf 2089211)) (node (lf 5436219409) (lf 12953460911) (lf 53332690001951) (lf 3211559)) (node (lf 119309428007063) (lf 35738356211743) (lf 131407143526567) (lf 12214255623)) (node (lf 87046201075363972919820304) (lf 57729796874249) (lf 9372022478413690945710) (lf 11274936360))) (node (node (node (lf 40134926082057) (lf 125357748158536) (lf 40134926082057) (lf 40134926082057)) (lf 11342766217) (lf 5704925252) (lf 9445881521099734106334)) (node (lf 29138736029715) (lf 11289650596080848748562) (lf 53332689952801) (lf 3326269)) (node (lf 981871590655615122) (lf 141300197630113) (lf 7047258153) (lf 15033171975)) (node (lf 123708011454609) (lf 8560262142083443753096) (lf 974947) (lf 1409108))) (node (node (node (lf 1207006482650996740) (lf 15033172052) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1053937981860438178) (lf 9076770979996205891734) (lf 3252619)) (node (lf 30238247673875) (lf 101167352037526) (lf 141302345441441) (lf 3178833)) (node (lf 2214846487) (lf 1613893) (lf 7315742819) (lf 109961363914776)) (node (lf 12148088995) (lf 1679437) (lf 2023635) (lf 125356405981236)))) (node (node (node (node (lf 1597603) (lf 12885590080) (lf 1597603) (lf 1597603)) (lf 25841275035683) (lf 1695943) (lf 17114783927)) (node (lf 1302663) (lf 16040452263) (lf 9224371956933029675162) (lf 3326229)) (node (lf 18143619768341) (lf 1392794) (lf 486445941139456068) (lf 3187075)) (node (lf 53328528793625) (lf 98530627489893313900199942) (lf 69826438291503) (lf 117658213859356))) (node (node (node (lf 581639) (lf 15033983072) (lf 581639) (lf 581639)) (lf 6715398561535624495238) (lf 8265082710607389065360) (lf 999532)) (node (lf 11879587985) (lf 12953460909) (lf 105784551419033653416149022) (lf 3309867)) (node (lf 972865490711134344) (lf 69823216672815) (lf 8781695141208057757862) (lf 1597447)) (node (lf 106113677910169) (lf 468418346611146760) (lf 16040960177) (lf 123156577386536))) (node (node (node (lf 92918464454789) (lf 1695828) (lf 92918464454789) (lf 92918464454789)) (lf 15637815465) (lf 1761367) (lf 1153061708850118878)) (node (lf 15944596496389) (lf 16376070325) (lf 6510215200) (lf 3195205)) (node (lf 2214830101) (lf 140750441808032) (lf 128108608659657) (lf 15435874311)) (node (lf 8265006124671624741008) (lf 876623) (lf 1007699) (lf 15436447846))) (node (node (node (lf 112710479126669) (lf 123159664394326) (lf 112710479126669) (lf 112710479126669)) (lf 15906218155) (lf 123709622509721) (lf 3350935)) (node (lf 47832447000599) (lf 135252212498582) (lf 9445746397716005126304) (lf 3342673)) (node (lf 6375596059) (lf 46734143692805) (lf 15906726059) (lf 117657945423896)) (node (lf 15369412771) (lf 14027432133) (lf 1126035163149254866) (lf 12214362166)))) (node (node (node (node (lf 4630585349) (lf 126456722931776) (lf 4630585349) (lf 4630585349)) (lf 56628540153895) (lf 53331750395977) (lf 2056315)) (node (lf 1695919) (lf 35737416572945) (lf 123160135155868) (lf 3326231)) (node (lf 17593863946260) (lf 16778608794) (lf 1892455) (lf 10469212167)) (node (lf 53328528777233) (lf 7896134315035445444742) (lf 17114718443) (lf 139648446742556))) (node (node (node (lf 1630343) (lf 15436636262) (lf 1630343) (lf 1630343)) (lf 1384489) (lf 5704933395) (lf 69826438225983)) (node (lf 1543675923) (lf 11879653521) (lf 140202833862875) (lf 3309873)) (node (lf 972878685320454280) (lf 4362592305) (lf 1908841) (lf 13422878792)) (node (lf 106113677893785) (lf 128107668906183) (lf 17248886961) (lf 12081004596))) (node (node (node (lf 110512261111941) (lf 15034081376) (lf 110512261111941) (lf 110512261111941)) (lf 1400875) (lf 531476438915366934) (lf 141304358772929)) (node (lf 46730922074117) (lf 30239992635415) (lf 123710025212065) (lf 3260743)) (node (lf 121506572230797) (lf 565315) (lf 128108608430249) (lf 85772107743256)) (node (lf 6644097059) (lf 1794253) (lf 679987) (lf 12080144436))) (node (node (node (lf 112711552966797) (lf 125359358771296) (lf 112711552966797) (lf 112711552966797)) (lf 3288719399) (lf 123159866687640) (lf 3293449)) (node (lf 84023517546408279781031942) (lf 106115288719529) (lf 6913040483) (lf 3277151)) (node (lf 3468267126628559306774) (lf 97926090784102505085681668) (lf 7315742821) (lf 139648178307096)) (node (lf 12148088965) (lf 14832738501) (lf 1040503) (lf 13893025846))))) (node (node (node (node (node (lf 1204357) (lf 126456051843126) (lf 1204357) (lf 1204357)) (lf 15369347205) (lf 8707854109071898083468) (lf 8523800663)) (node (node (lf 647199) (lf 139653412798566) (lf 647199) (lf 647199)) (lf 7449468967) (lf 6376087579) (lf 3244303)) (node (lf 118209782161559) (lf 101716973658265) (lf 15504023779) (lf 3260781)) (node (lf 14966579355) (lf 125907571875973) (lf 15906676941) (lf 105563585773596))) (node (node (node (lf 1155205) (lf 1597519) (lf 1155205) (lf 1155205)) (lf 127004935774371) (lf 15101206733) (lf 8523833435)) (node (lf 5435957257) (lf 11879702701) (lf 69825498701915) (lf 3277089)) (node (lf 101715631349911) (lf 434205) (lf 4353927054535982366758) (lf 1409159)) (node (lf 53330676293649) (lf 40136939708425) (lf 140203773485287) (lf 11274838056))) (node (node (node (lf 22541666230281) (lf 13422461000) (lf 22541666230281) (lf 22541666230281)) (lf 468400752277372936) (lf 14430134419) (lf 572022031244836926)) (node (lf 14161240211) (lf 3557187603) (lf 9371954918371161129118) (lf 3244349)) (node (lf 14698127515) (lf 106115288670369) (lf 7047274537) (lf 1106004)) (node (lf 106113677861009) (lf 8560226109437932765320) (lf 1153052362061512880) (lf 13423181896))) (node (node (node (lf 6198790635083801870468) (lf 17046683727) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11745452195) (lf 9076798002144061571270) (lf 3195139)) (node (lf 83417800140907063963435012) (lf 531454995955236886) (lf 123709890961569) (lf 3260747)) (node (lf 990879889489084556) (lf 1630403) (lf 1049465172316979368) (lf 105563317338136)) (node (lf 1859747) (lf 1925315) (lf 2007251) (lf 12080283700)))) (node (node (node (node (lf 1335431) (lf 109964048269376) (lf 1335431) (lf 1335431)) (lf 1026919682362589316) (lf 778319) (lf 7986667575)) (node (lf 1302673) (lf 16040468655) (lf 16846135515) (lf 3178773)) (node (lf 7895918115861830975622) (lf 864792845495894168) (lf 1876069) (lf 3309935)) (node (lf 18144022470681) (lf 1026932878448541828) (lf 1957999) (lf 10469629980))) (node (node (node (lf 73735) (lf 14362001475) (lf 73735) (lf 73735)) (lf 100617059360931) (lf 123709085524113) (lf 2056427)) (node (lf 9731940489) (lf 106114751766697) (lf 69825498701855) (lf 3227943)) (node (lf 119307817394313) (lf 69823350956087) (lf 135805726941383) (lf 12214919222)) (node (lf 88521357631641) (lf 468418346611163204) (lf 16040960233) (lf 13892911144))) (node (node (node (lf 79791760533807327459983364) (lf 126457259802696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 101716705222823) (lf 5704925204) (lf 1153061709118619886)) (node (lf 46730922074131) (lf 1482805) (lf 6510329936) (lf 3277119)) (node (lf 1286173) (lf 106115221553312) (lf 57731139051561) (lf 15033491552)) (node (lf 8264866511433774596240) (lf 647245) (lf 974931) (lf 14362706006))) (node (node (node (lf 86321394720901) (lf 15301640276) (lf 86321394720901) (lf 86321394720901)) (lf 11879686315) (lf 9076798002144061472918) (lf 3260675)) (node (lf 47830433718291) (lf 135252279746726) (lf 9445746397716005191888) (lf 3211601)) (node (lf 4228128799) (lf 46734412161093) (lf 7315742763) (lf 10201194520)) (node (lf 15369314467) (lf 5436448837) (lf 2056419) (lf 126455917625396)))) (node (node (node (node (lf 873787397950718084) (lf 117660629778496) (lf 873787397950718084) (lf 873787397950718084)) (lf 30239321546787) (lf 1827023) (lf 16577781975)) (node (lf 1433735) (lf 1071953480082866342) (lf 123709890977949) (lf 3211543)) (node (lf 13745439023113) (lf 2048170) (lf 59380608049250) (lf 3219847)) (node (lf 53330676293663) (lf 98531217785703672605851654) (lf 13503516619794991923246) (lf 123155772080156))) (node (node (node (lf 1122439) (lf 15301640259) (lf 1122439) (lf 1122439)) (lf 8486285992611741450374) (lf 1728595) (lf 2089087)) (node (lf 14027071633) (lf 11879686289) (lf 105785658228184424664121374) (lf 3178801)) (node (lf 972878685320454294) (lf 69823216672799) (lf 9076843046387410583718) (lf 1105987)) (node (lf 123705863954585) (lf 119311039013063) (lf 17248936169) (lf 125355600674856))) (node (node (node (lf 110510650499205) (lf 14362001487) (lf 110510650499205) (lf 110510650499205)) (lf 12416524425) (lf 47834326425623) (lf 1148555360443678942)) (node (lf 29139004497941) (lf 1499191) (lf 123710025212121) (lf 3227973)) (node (lf 144131132739452940) (lf 1153027619828400288) (lf 128108608659625) (lf 15436144742)) (node (lf 8265006124671490523280) (lf 12175328519692063703106) (lf 1007667) (lf 17047060606))) (node (node (node (lf 112711552868493) (lf 125358687682646) (lf 112711552868493) (lf 112711552868493)) (lf 130303739125901) (lf 119311441666201) (lf 3178761)) (node (lf 47832447049751) (lf 106115288719541) (lf 9445746397715736690848) (lf 3277139)) (node (lf 4228112407) (lf 55530236715013) (lf 16040943787) (lf 123155503644696)) (node (lf 12148121769) (lf 14832771277) (lf 16443547829) (lf 13087719478)))) (node (node (node (node (lf 4630618117) (lf 139650862661696) (lf 4630618117) (lf 4630618117)) (lf 56628540137507) (lf 53331750395921) (lf 1040507)) (node (lf 927837191354318982) (lf 1369121227842846736) (lf 121510666272924) (lf 3195163)) (node (lf 13745371906056) (lf 16778608794) (lf 61029808136231) (lf 10470088732)) (node (lf 53330676293661) (lf 8486430125394151096454) (lf 16040943791) (lf 11544100904))) (node (node (node (lf 1122313) (lf 17046683715) (lf 1122313) (lf 1122313)) (lf 26940786663433) (lf 6107619411) (lf 572024230805094494)) (node (lf 3422724115) (lf 12953460881) (lf 140202833862871) (lf 3326257)) (node (lf 1269787) (lf 4362592289) (lf 7047274597) (lf 1695751)) (node (lf 123705863938201) (lf 119310502125705) (lf 1153052362330144976) (lf 12215222326))) (node (node (node (lf 92919001391241) (lf 15301640271) (lf 92919001391241) (lf 92919001391241)) (lf 163834346455083) (lf 531472590289027094) (lf 17248821441)) (node (lf 46732801155093) (lf 34638307581975) (lf 123710025179297) (lf 3342663)) (node (lf 121506840682637) (lf 581699) (lf 15638241481) (lf 92369177608216)) (node (lf 3422904355) (lf 1925325) (lf 549504032302579762) (lf 13087703092))) (node (node (node (lf 918828891648401540) (lf 126458870415456) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228259887) (lf 119311374549144) (lf 3326217)) (node (lf 100615582834835) (lf 106115288719513) (lf 7181475939) (lf 3318163)) (node (lf 10805829787) (lf 97926681079912863791333380) (lf 7315693645) (lf 92369446043676)) (node (lf 15369412777) (lf 15906480325) (lf 974951) (lf 12214501430))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb92444c4a509a1 0xcb4445c45d0bba 0xb8a446c0f7095a 0x223e10e85230bb6) (w 0x11321f3c3e7002d 0x8b412d489186e6 0x7f400b48938ab6 0x7141aa489583da)) (q (w 0x70c0d9809e912f 0x1a0c38a86b69133 0x19ca14fc08b053e 0x1b9244dc0030cea) (w 0xc1eb866b0e26 0x19aa44fc379113b 0x1a12336c0030cda 0x22c33388a18e2e))) (q (q (w 0x4410648a38006 0xc0c1a848a5800e 0x223e306888e914f 0x27a454c21d05c5) (w 0xd52455c1b9039a 0x7a411d48ad856a 0x22be03980b88477 0x19d604586750d19)) (q (w 0x176c173468d8dbe 0xc62458c60d0a46 0x10e422748b38286 0x22de14c8242916b) (w 0x27a45cc547109d 0xc8c3f048bb8392 0x126424b83ea917b 0x230610e8522917f)))) (q (q (q (w 0x1342461c4a30c7d 0x31408648c58956 0x67c26848c7830a 0x232e07580c89193) (w 0x233634287170dc5 0x532467c08b07ae 0x1c3435848d1830e 0xc1418387a48d63)) (q (w 0x23562af87ec91a7 0x235e3a38855013d 0x236627e853f0a31 0x5a46dc42d0795) (w 0x7dc3e9482d905a 0x1ace38b86b291bb 0x237e15882bb0f81 0x14da34fc7170d3d))) (q (q (w 0x197c2e448e18736 0x238e2c482b5085a 0xf2c1e483f5071d 0x179c064889491cb) (w 0x23a6154809e91cf 0xaa6154822904b5 0xb8a475c22905d9 0x23be30188ed8586)) (q (w 0x23c61b283670791 0x185432748f3802e 0x23de16182d091eb 0xc6247cc22505e5) (w 0x23f617888fb8bd2 0x23fe1cd861708d9 0xbc236ec70d0db9 0x141c28d49018c2a))))) (q (q (q (q (w 0x2416114809e9207 0xc5a483c1e304b5 0x5fc18c490984c2 0x243625586429217) (w 0x4d2487c14311f9 0x98c18e4911837e 0x24562f8846a9227 0x194248bc143013d)) (q (w 0xc6a48cc4bf0c26 0x9dc0b3491b84da 0x247630b853684ef 0x27a48fc6e307ad) (w 0xe6c238492184c2 0x249613089169247 0x249e48488b3013d 0x1eda494c43708d5))) (q (q (w 0x11e4488492b91b2 0x178c03989269223 0x17442eb8642925b 0x191c2e58644925f) (w 0x6ec0d7809e8b97 0x1916139826102d6 0x191e1d880a7075d 0x131a498c43908b9)) (q (w 0x1452499c1870926 0xd122b8c56b0ae2 0x75a49ac0a50146 0x195a0e8c1d1011e) (w 0x199a0ebc3190926 0x13f428b49378e2e 0x199437083d69273 0x1b8438a86d28ccb)))) (q (q (q (w 0x11341eb80e506fe 0x17543118621089e 0xab404f493b8c6a 0x11941e2493d857e) (w 0x24fe2f7864e88cb 0x25062c185090a35 0x27a155c2ab013d 0x111423349438206)) (q (w 0x130c32a49458976 0x168430885c7127a 0x81c0f98016928f 0x198c38a868e9293) (w 0x27a4a5c00301d2 0x253e0c1894d816a 0x2546344870d0d9d 0x71c15c830906ad))) (q (q (w 0x82c004821092a7 0x8742a482448417 0x18c40c2814c8423 0x90a4aac317062a) (w 0xb9a4abc543043a 0x22a24acc0310066 0x155429b48a98c1a 0x256e28386170736)) (q (w 0x145a45dc1b71175 0x13408f495d8ba6 0xf5c33886e692bf 0x1b9e11282ee8ce3) (w 0x5aa4b0c5650b91 0xc04178496380fa 0x1340914965820e 0x25a61b6845292cf)))))) (q (q (q (q (q (w 0xbc24b5c19b12cd 0xdcc229496d820e 0x14642ec845092df 0x25ce0d2811c92e3) (w 0x11b24bac03f0491 0x17c42f48977820e 0x25ee27e851492f3 0xf5a4bec4390899)) (q (w 0x180c404497f8dca 0x260e08482f29303 0x9224c2c3910a61 0x3644b54987809a) (w 0x262e11682ee9313 0x14824c6c1070271 0x1a14045498f89fa 0x1712334c6691323))) (q (q (w 0x66c26a49938b1e 0xacc152809e932b 0x26661c98524932f 0x266e07a860f05c9) (w 0x14924cec213048d 0x1774227499f8432 0xdcc4bd49a185a2 0x3c407688a292f7)) (q (w 0x26962ea844e9347 0x2514298850b07d5 0x141444e49a78736 0x1941e449a98a06) (w 0x10e41b984509357 0x26be075811c935b 0x48a4d8c0df0245 0xc8c3f849b381ae)))) (q (q (q (w 0x2cc0118068936b 0x17cc29d49b78eb6 0x26ee31783189373 0x26dc2b2802300cd) (w 0xbb24dbc75b0166 0x178416a424d849a 0x11ac1df8470937b 0x3221dfc5e10bce)) (q (w 0x22560bf8895088e 0xb7c1a282990b8d 0x14fc29085250b1e 0x13841c8888709fa) (w 0x11b447f888509c6 0x17842f385f7077e 0x207c0ea847305aa 0x21ec44a8603031a))) (q (q (w 0x1df4126880901ea 0x1d6c059884101d6 0x71449988e689c7 0xefc43980d90f3a) (w 0xb543ad884110d2 0x202407a887b09c6 0x95c075877d049a 0x1a403381230242)) (q (w 0x63401f877d0eb6 0x95e01189b70166 0x6c4271c323103d 0x239e21083b2912b) (w 0x1fc44d988950f39 0x1df40c6803f04ae 0x225616182e684af 0x1e724d9c21305e9))))) (q (q (q (q (w 0x1bac1eb49b7864e 0x1e74192881e937f 0x95e12b81af036a 0x131a466c8cd0115) (w 0x2706236846f088a 0x126a4e1c2fd11d5 0x58424689c5880a 0x168429849c782ca)) (q (w 0x257431a49c98c22 0x19ee389867a92bb 0x23324e5c06504b5 0x1b5a466c3d702de) (w 0x198c00149cd8e26 0x18841eb46638e2a 0x6ec0b549cf8c46 0x178c493892d13a3))) (q (q (w 0x274603989d093a7 0x116a4eac61f0c85 0x14ca4ebc43f094a 0x17842f2822b0b46) (w 0x276e0a2816493b3 0x27224eec57704d9 0xf7424e49df8a0e 0x157c28d449d8942)) (q (w 0xf6c1f2849a8943 0x278e21c845e93c3 0x171a4f2c5d50899 0x194a4f3c4190826) (w 0x117a329c6550bd2 0x27a32ac4390726 0xae447449e9820a 0x23a607188b48573)))) (q (q (q (w 0x27ae39185510e79 0x27b649e84c30ca5 0xf0a45cc8b90f55 0x1ee24f7c36506ce) (w 0x22e645c85510a8a 0x27c63d488bf0efd 0x19744a384d90ca5 0xf429c49478b42)) (q (w 0x16342df49f38076 0x251c1ec841307c6 0x1684308865d13e6 0x141c20a89c88b1b) (w 0x15644f9858d128e 0x194a2c6c6110b42 0x230a4a3c419082e 0x141c298846f0b1e))) (q (q (w 0xf0a4f9c6170736 0x11ba4fac3fd07ee 0x136421785a913d2 0x27d41e589a707d6) (w 0x11e430b839b128a 0x1234245846689b3 0x185c1cd89f50936 0x163c32045a988ee)) (q (w 0x117c0758132928b 0x6f40e5849c934f 0x100c2b983ea93d3 0xbba4fbc5c70b92) (w 0x40c48249f98452 0x206a482c2f105de 0x207429f89fb83f6 0x13642d449fd8f82))))))) (q (q (q (q (q (q (w 0x113428989fa89b3 0x27f426c88170872 0x204c406861f0c6a 0x19429e87c10e66) (w 0x144e245865689b3 0x170c21683f70936 0x18b429e88df0b42 0x144c1f549ff8c22)) (q (w 0x204c40685a10b0a 0x100c308862d0f82 0x136440f89fd13fe 0x144e06f88f689b3) (w 0x1fcc26c89fd8ece 0x27fe2bd895c89b3 0x1462500c10108d5 0x177a501c5d90896))) (q (q (w 0x11343198a058a22 0x18d2503ca0312ba 0x281c47b4a098baa 0xc5a503c6030586) (w 0x57418e4a0b84ca 0x283e2488318941b 0x281c4fd4a118936 0x13663f984d90f82)) (q (w 0x1602509c62f07d5 0x15b436b87130e0a 0x112c1f985df06fe 0x3ac01f81388daf) (w 0x207250ac2e7048a 0x2854109821d12b6 0x113421c881708ee 0x202c1d186330dae)))) (q (q (q (w 0x1d9c07282c30c06 0x285640d88f701be 0x18d41f6861d1421 0x202c1d18a151276) (w 0x18bc18b493b9022 0xfac50ac2651423 0x24ec50bc499092e 0x1e1c3e08813101a)) (q (w 0x24ee50388f701c6 0x14cc2f4826f0af1 0xa9c4a48011046a 0xfac216859b0b86) (w 0x286628385890936 0x170c29982a70469 0x116c25588189437 0x10e419387870932))) (q (q (w 0x256c29b88170722 0x16842d1881f046a 0x146c0f985e11436 0x180c39983fd07ee) (w 0x141c3e085890a7a 0x153440d8547103a 0x1fcc167830b1276 0x283a50dc4d90f4a)) (q (w 0x286c50c8a0f891e 0x14f43998813101a 0x153440d8547103a 0x1fcc167830b1276) (w 0x13663e084d90f4a 0x22ac49dc5a50ca5 0x11e41864a1989ba 0x15940e2835909ee))))) (q (q (q (q (w 0xad420b89e70f22 0x53c24f4a1b885a 0xf641f08a1b143b 0x15ec49c87d29437) (w 0x27dc2e2853d0abe 0x16744f687cb0f8a 0x1c9c3e28497117e 0x1e124f6c42d0f96)) (q (w 0x16842e34a1f864e 0x244438d4a218ab2 0x244601c80370e3e 0x37c4888a1906a9) (w 0x268432f82b501c6 0x286632f82cf1436 0x27b4511c3270f01 0x197c50c858d0faa))) (q (q (w 0xdfc4e687048b1b 0xfcc28880e50b02 0x10e44be85df089e 0x130449e835493db) (w 0x27b43e7847309ee 0x71445f86350ad2 0x197c1d183270f02 0x1c9c3e287c3085a)) (q (w 0xb0c2fe861f0f96 0x16362c687d70f7e 0x28664f7838f0799 0x123c295852f0be9) (w 0xf44fb83a1091a 0xe3a295c5c706ce 0x14ac1e3438f86ca 0x17e450c8473071e)))) (q (q (q (w 0x15942e48403059e 0x159447181f9085a 0x197c15a82cf1436 0x139e27383548a57) (w 0x13dc45582930635 0x27dc24784910916 0x197c2e384e713de 0x15942958037085a)) (q (w 0xb3c32f8a1b056a 0x1014039849e8637 0x27bc4fb449f8172 0x197c4f4835489cf) (w 0x162c2e2452b856a 0x22ae18683508a5f 0x14ac15a865f059e 0x58218dc58d0636))) (q (q (w 0xc241a7458d80e6 0x27a44f7c2bb11c7 0x22be21888ae9433 0x286e30086031001) (w 0x28961ec83e10935 0x170c0b085a3122d 0xf1a48bc58b080a 0xff445789170742)) (q (w 0x1274507849b07ee 0x9e248bca2513c2 0x10140b08925924a 0x289424e8a0f0936) (w 0x22bc48b85bb144f 0x15b44f645bb893a 0x10e448bc6350bbe 0x1cbc3a5861f0586)))))) (q (q (q (q (q (w 0x196c2dd87370eb6 0xe8c23b8a1b06aa 0x16ee18d89e9056a 0x16a2514c2c31151) (w 0x100c24d45a98ab2 0x4d2513ca0f144e 0x28ae10e82e701d6 0xad424e88af144d)) (q (w 0xe409a4a2d93d2 0xc6c4f485bb145a 0x1f5c30f89168b77 0x1f0c21c83550cb6) (w 0x16a451587d4922f 0x28ae30182c308ee 0x241f4848f1235 0x584202807f0936))) (q (q (w 0xafc49e82ad0286 0xb0c51587cf122e 0x1c9c3df879f0c06 0x12741d18a190b76) (w 0x123e4f4831b144a 0x1844f482b5144d 0x16ee18d848f006e 0xc5c3e985ef0941)) (q (w 0x5c2a38267140e 0x5143ea83bf013e 0x5842d489330286 0x245c32d812b0f9e) (w 0x28941d18355069e 0x1943cf806113d2 0x101420183fd0586 0x278401b8a0f0936)))) (q (q (q (w 0x4ae24e860300b6 0x24f41dfc14302c1 0x283c24d84050256 0x123c01b85bb0f7e) (w 0xc6c512849d13d2 0x123e2fe89808257 0x16a615a81c1115d 0xc522ddc57b0c69)) (q (w 0x6c404f891784c2 0x12745128a2702b6 0x168449f89c89237 0x260606f89a0927f) (w 0xad448d4a198e36 0x1cbc289871a9457 0x4ac24e85a91456 0x144c3b04a2d8636))) (q (q (w 0xc341a74a2f8f7e 0xdc51581c100c6 0x4ac51782b5145a 0x18e167831b093a) (w 0x4ae24d849102c1 0x1a2218dc4590a49 0x254404546898e1a 0xc54138816092a3)) (q (w 0x3ac09b4a2b8286 0x185c1cd846e945b 0x11a42f6846e9463 0x11be0a7891088d3) (w 0x9e2519c5a70c9d 0x18c26c4a358b76 0x126c1fb849e80c7 0x1ccc5138a0f00be))))) (q (q (q (q (w 0x6bc490827889b3 0x13640afc15f0376 0x1ccc51286350af6 0xdcc4fd44d9893a) (w 0x136626c85d5089a 0x584490c1451291 0x2784513807313f7 0x16240af849d0e66)) (q (w 0x1e942a88a071036 0x12743998a2509b2 0x28ae0d78a2a89b3 0x136415b82a7013e) (w 0x136624e8733144a 0x1a8e34187150d45 0x27f251bc08b0352 0x18c3f9880f09b2))) (q (q (w 0x28e64f4834e89b3 0x281c2a6854b0f55 0x5c13182789477 0x51424f80530806) (w 0x1cc24d816107ee 0x27a44f08a27141e 0x141c29a4a27893a 0x22a432087570b1e)) (q (w 0x1aea51ec03d0076 0x3ec150869b0e1a 0xb9c10882430096 0x247235dc959043a) (w 0x34c35d87570a0e 0x28f419b83351342 0x1cf401e803b0586 0x34c35d491d88aa)))) (q (q (q (w 0x22a419b83351342 0x1d6c48e85530eae 0x27a408983550cb6 0x27ac22a873d0586) (w 0xdc09a847b0e46 0x28ec3a989e90072 0x24765138a390612 0x97451dc21703c1)) (q (w 0x101433582790006 0x1b9424d87130806 0x34c1b789cf141e 0x1754227844d01ca) (w 0x1cf4391891d0ba6 0xc2451387410e6e 0x1cbc16189591472 0x19ae26c8063144e))) (q (q (w 0x5140f581f9002d 0x1cc1a78161061a 0x2784167891b0382 0x184c26346e5893a) (w 0x1d2c234846d0916 0x37c22784370872 0xe401e80950e36 0x289433584810dca)) (q (w 0x14ea335c06309b2 0x11a2372c5070c2e 0x19aa48ec74b0946 0x281a335c4d9056a) (w 0xe9422d49cf8a96 0xcd435d4a27899e 0x1a8c0454a39866e 0xdcc4a488048d47)))))))) (q (q (q (q (q (q (q (w 0x10140b08145089a 0x27844f48a0f0936 0x170251ec72f093a 0x1d9251fc65b0b42) (w 0x136422780df147a 0x180c03187f90b9e 0x70448d44d98cd6 0x25f42558a268cd7)) (q (w 0xa40954a3d8872 0x278424e83fd0716 0x4ae51c88a88053 0xfdc13682930b85) (w 0xc5c24d81e507be 0x154c28d85e3141e 0xa409587d50a0e 0x1f4c16188f701a6))) (q (q (w 0x1f044f48113139e 0x28f430f86350af6 0x1f1c2a887d10c06 0x1f044f488e30f3e) (w 0x27140b040298fae 0x50c082818b0916 0x12743938a25127a 0x28f43e7802913d2)) (q (w 0x1f1c30187c10fae 0x196c1aa40298fa2 0x62e3e089e90257 0x18b44e2c8b31279) (w 0x2894014818b139f 0x28bc24e87c10e4e 0xa603184d90f7e 0xdcc0c5ca030899)))) (q (q (q (w 0x5144a4881b0a96 0x1ccc40689a102c2 0x9943178a0d09b3 0xc9c3c388bf037e) (w 0x18c4068813101e 0x197c1aa40638052 0x233a506c2b51293 0xa2517c4b30962)) (q (w 0x1d9a031c0630a56 0x28e6031852b9302 0x1d72520c1c51419 0x29161938a439302) (w 0x18c0148a391482 0x28e64e7835480c7 0x1c9c31789c51291 0x1f2c3e288bf038a))) (q (q (w 0xa603187c10052 0x15d63178575062d 0xa603180291445 0xfdc031c023093d) (w 0x56c0a2849b002e 0xc6450782b704c6 0x27843168927062e 0x1d9a24fc733144a)) (q (w 0x13644d0815f01be 0x2894507849b080a 0x187c31a857b0e66 0xc420afc49f103e) (w 0x27c08582f11456 0x57c46f82b7054e 0xb3c51e88170c36 0x17f40148733144a))))) (q (q (q (q (w 0x57e40c849f103e 0x9e42ac82930b59 0xfdc20289f70b8a 0x2784507849b07be) (w 0x9bc18a44d9944a 0xadc153809f0286 0x15ec0af880f09b2 0x19843998a250c6a)) (q (w 0x57e24f881f0c3e 0x246c4fd8063041d 0x9e40f283f713c2 0x19ac24d84050806) (w 0xb3c335834f05fa 0x6c41df4063941e 0x18c15282b3013e 0x283c24d8405144a))) (q (q (w 0xbb417f8a1880c7 0x18e03180390076 0x127e1fb84030b89 0x18e0af80630051) (w 0x170a0afc59d0c9d 0x285a26cc5c109d2 0x13a60318813101a 0xbb2335c65f112d)) (q (w 0x27c44bc0390076 0x246e0838468917f 0x18e0318a4109d1 0x18c274c3270f0d) (w 0x27162a6881a9293 0x27a44f0c2ff069d 0x27ee30a82f493ef 0x285e01c803b0eb6)))) (q (q (q (w 0x9e250cc9f71489 0x2862515c403080a 0x42c1784a19856a 0x28644a44a458c36) (w 0xd4a031c02900c6 0x27a64f4894985fe 0x27a450cc9810ec1 0x27de4fb8a1893d3)) (q (w 0xd2449e8103121d 0x27dc4f487270f96 0x18c3e08a231432 0x10b427840298052) (w 0x1c5c384406388f2 0x1b8e1eb85970dc6 0x22ba487c4a30c85 0x9dc18a48af80c2))) (q (q (w 0x162c2c283eb028e 0xc5c0a38a1284ef 0xa44e849e9862a 0x167e2cf857893ef) (w 0x5c1f581e70c5e 0x51403e8079013e 0x5ac3228143028e 0x204c406827702ca)) (q (w 0x79e01489f70e66 0x27a2322c92502cd 0x2744322807d04e6 0x249613183168c8b) (w 0x15ec31a861d062d 0xc540ac827913d3 0x6ec0d7809f04c2 0x27de399881303ce)))))) (q (q (q (q (q (w 0x284e075821305cd 0x27a13bc2770c89 0x6bc322c2b7054e 0x204c39989f703ce) (w 0x27de318831883cf 0x27f2504ca09089d 0x27f627487f303ce 0x2034014827709d1)) (q (w 0x28d2523c7331026 0x18bc13083eb00fa 0x249c04f861d0c62 0x204c40681bb035e) (w 0x28d652384e90e66 0x1b8438a87010b01 0x1cc0b546e187ae 0xfac0a383148e03))) (q (q (w 0x28540b5807d04e6 0x292608482f0948f 0xa41938a470f0d 0x18d2525c813101a) (w 0x28d42954a4d8c3e 0x293e2ed8516946b 0xbba528c58b04f1 0xa8c14685e90622)) (q (w 0xc42151c09f124e 0x60417882f5049e 0x2d449382a30bd2 0x1ccc40982cf03ce) (w 0x13a45258a3513fa 0x93e1b983ae83cf 0x1904109858f052d 0x154c29842a385c6)))) (q (q (q (w 0x20c441e86170b46 0xdac51e85510d76 0xc5a35dc27b06ce 0x208c2af851b0bc6) (w 0x83c15183370d76 0x5940a1809f04c2 0x15ec4e889a101a6 0x1ea4161861f149a)) (q (w 0x5441a87f71082 0x9dc1b583650016 0x44c01482cf091e 0x196c0f3834f0612) (w 0x281a13bc1e706aa 0x29c12442a38a9a 0xb940bc89d48d77 0x87412249fd866e))) (q (q (w 0xd5432f8276940f 0x9de0f389e103ce 0xa8c430892102c9 0x248641488e30f5e) (w 0x13d251ac3730761 0x27843fe4a3d8cbe 0x79c01482771242 0x24864c0876a84ef)) (q (w 0xa525c4a313a9 0x8ac14b4a538cce 0xa44908a468457 0x254419c492184ee) (w 0x291e316865692a3 0x26043b84a558c2a 0x26da13bc2771242 0xe9c36b49218256))))) (q (q (q (q (w 0x148c12285d9089a 0x79a36bc21d0a4e 0x287a490c2771242 0x1b4438849b78c06) (w 0x86c07d85970d3a 0xb9445484ab0ad6 0x187c4ea864105c6 0xc49b8696943f)) (q (w 0xb9c0f080fb126f 0xec4025866894af 0xc3c683910cce 0x84c10b895b0a6e) (w 0x154c283861714ae 0x12ac3cd844b0f2a 0x15b431f86d70bbe 0x1e2438e856b0ade))) (q (q (w 0x22a334c7990f1e 0x29434d86898d12 0xb9c121824501f6 0x22c1f9864694af) (w 0x1c5c375868507ae 0xe4433986670da2 0x256c29b80030f1a 0x185c52b8213042e)) (q (w 0x1e6c3ca85530a0e 0x18fc36b84ab094e 0x1e643c787890e3a 0x228438146678cd2) (w 0xfc405585810116 0x199c31e84d1099e 0xcd43c7871d0cd2 0x256c50989f28ccf)))) (q (q (q (w 0x15ac31f466988ee 0x19a43ca84ab13da 0x151c2a8879b0f1a 0x1e6450f86670a7a) (w 0x187c08986350546 0xc9c3c787890e3a 0x34c07282c313fa 0xa8c32f87968547)) (q (w 0x238c3bf88f706aa 0x26dc1938785064e 0x199e1cd89aa8547 0x9dc0f382a31241) (w 0x11720f3c1e713c2 0x14c2151c43901ea 0x290a334c6170736 0x79e19381e704ee))) (q (q (w 0x231a13bc4fd0a45 0x105c49946738072 0x1b5e14989dc8d0b 0x8e21cfc367073d) (w 0x10642d642398076 0xe761b3839c8b5b 0x13121d0c3670741 0x105c26444c5882e)) (q (w 0xe361b2838c8993 0x131a1c4c3650711 0xec11a44c7882e 0x8de01d8236846b) (w 0x43211dc2910475 0xe4088410d8072 0x43e01c810e8223 0x1a221ac4130869))))))) (q (q (q (q (q (q (w 0xdc0334069806e 0x1ae01b806a80cf 0x253a1c5c3650715 0x156c4ec46eb882e) (w 0x3ee01880fa8e07 0xe5207ec03101f9 0xd41cb4395806a 0xe6601a8398872f)) (q (w 0x142027c02f009d 0xd741be4051805e 0xe061ae838086fb 0x12d225bc40f096d) (w 0x103c25c44b5881e 0x165e20885968973 0x108a1bfc35d06fd 0x10442cc44238816))) (q (q (w 0x110e1b084428b33 0x3e2110c0330441 0xcc11140f98062 0xaa617e82a88447) (w 0x27c2450c53f1271 0x23c447248c78f5e 0x75e31881d691cb 0x1b8a478c3631351)) (q (w 0x183c44646e38822 0x248601889a2911b 0x2412273c9e709cd 0x19bc00149058602) (w 0x19be343808a8007 0x22a341c6830115 0x1b0c166408b8d16 0xb3636082cc8d0f)))) (q (q (q (w 0x110a1ebc6e907ad 0x1c5437c44438dee 0x1a0e38a86828d17 0x1a42340c7170d01) (w 0x1c5c36246918e2e 0x1b0e38b86d48d83 0x247a362c71714a5 0x1c4c36d46d58e2e)) (q (w 0x1a6638986988db7 0xb32357c7130d5d 0x1c3438342cd8e26 0xe38680028dd3) (w 0x1bca33ec6ff0cf9 0x1bfc35446f38dfe 0x22e37f808a8d53 0x19fa1ebc6ff07ad))) (q (q (w 0x1b4434a467f8da2 0x1a76368869c8d2b 0x1aaa350c6d10d41 0x1b4435f46ab8da2) (w 0x1b3636886cc8d7f 0x5a1b5c36b002d 0xf6c00b436586ca 0xda61b4801687b7)) (q (w 0x5a1adc35b002d 0xf9400b436786ce 0x1b4639a801687cb 0x5a37bc827002d) (w 0x208c00b46f99052 0x1c1e3e280168dff 0x5a386c7a9002d 0x20e400b47139082))))) (q (q (q (q (w 0x1c5e3c580168e2b 0x5a39ac83d002d 0x1f7c00b478b9062 0x1f1640680168f53) (w 0x5a3efc7f7002d 0x20d400b476b8ed6 0x4e00983ea802f 0xfaa005c00b07d5)) (q (w 0x1ce41f54015802a 0xe561af839487d7 0xe621cbc35f072d 0x10341ca439986be) (w 0xe5e2068396872b 0x1be21ccc40d0731 0x10541cf46f98e86 0xe7620a839c873f))) (q (q (w 0x8ea1d0c4150741 0x1cdc1ad423b8076 0xd9e01e836686b7 0x1bda368c02d0da1) (w 0x1d0c1f546f78e82 0x1bfe39e86fe87d7 0x1c32383c7270e0d 0x1d6c389470d8e46)) (q (w 0x1c563a987148e27 0x1cd238bc71f0e2d 0x1d2c3c5471f8eae 0x1ce63a3882c8e6b) (w 0x1f123a3c72b0f51 0x1cbc3ef478b8e66 0x1dae38d876a8f53 0xa8a00bc74f002d)))) (q (q (q (w 0x196c51c42a38c1e 0x54005820e8f8b 0x1f7e13c85850b12 0x98413186f9013d) (w 0x203600987388fef 0x215413182650016 0x209e0a583e49047 0x14d629a85eb0a71)) (q (w 0xc72414c2c305c9 0xc52248c4910c62 0x20c604f882d8286 0x110c44d85010bbd) (w 0x129c25589bf0ce2 0x20d627f85de8887 0x20c615282b31061 0x2e241cc62d0631))) (q (q (w 0x18b418b405580aa 0x18c44138318907b 0xb14163866c9083 0x247e0a389f6858b) (w 0x24ce03084310171 0xe7a232c46509e1 0x24e6234846b0c2e 0xc6224ac6310929)) (q (w 0x2854009494f8bc6 0x98c50880149347 0xc5c13182369353 0xbb417885e90c32) (w 0x238e15788e29357 0xa944cb81031355 0x26de17f88e3069e 0x27661ad86f71145)))))) (q (q (q (q (q (w 0x4460c280c50221 0x277643e854d0f69 0x169e30885a70a61 0x1a36206868d0731) (w 0x24824f0c37508a5 0x128c32849e7842e 0x13424f8c2a313db 0x86c4f349f38946)) (q (w 0x203600a880c93cf 0x27f600a80130e2d 0x1c1a508c5f308cd 0x165a509c013002a) (w 0x1e2a50fc08b0e1e 0x28e600a80130016 0x54009800b0e8d 0x295e21e844e94a7))) (q (q (w 0x30a509c00b1425 0x912061c43d01da 0x11c4904a598082 0x11c252dc123023a) (w 0x68c09149b99372 0x12bc4674a5d808e 0xdcc4b84a5f894e 0x13f42924a618a9e)) (q (w 0x298a532c21d14c7 0x298e306821d0a86 0x299e33786db072d 0x297a486c6071219) (w 0x1462534c421083a 0x3642274a6b86e6 0x2c00987a894db 0x294a537c7fd002a)))) (q (q (q (w 0x19943764a538fca 0xccc3374a718846 0x163c2984a738662 0xbc08f4a758722) (w 0x2c4fe4a778062 0x29e621c8a6c93fb 0xbd251cc8131471 0x21e253dc21301d6)) (q (w 0x2c4064a7d94f2 0x29fe0398066901b 0x113a250c3830941 0x4c3864a818876) (w 0x2a0e3d7800b002a 0x2a161b083630bbd 0x2a1e208840f0c7d 0x190a0d6c6a30359))) (q (q (w 0x3f2351c16f02e2 0x129c2444937926e 0x5e408e4a898876 0xd12546c1931517) (w 0x12d2547c29d0342 0xd7422846fb8df6 0x2a0425a4a9186c2 0x2a4e0208248896b)) (q (w 0x134a54ac3f308a5 0x17d254bc40b081e 0x114a54cc36906d6 0x108c26a4a9b87de) (w 0x2a7e25484d0953b 0x482550c2f705a9 0x1492551c031005e 0x1341224aa58a0a))))) (q (q (q (q (w 0x92408d8344954f 0x1f44102887c9553 0x2ab60ce84d49557 0x68602381a10245) (w 0x2642557c1770239 0x1f62558c337066a 0x10b427a4ab38c06 0x2ade3008930956b)) (q (w 0x2ae602381990245 0x203255dc42709e9 0xbdc177480d90aa 0x91a55fc615157b) (w 0x1f42034ac194f6 0x2b160cd811c9587 0x482563c3950a49 0x279c1724ac19582))) (q (q (w 0xbdc1a94ac985c6 0x248e30b89229597 0x217c41b8751119d 0x29dc54888ce959b) (w 0x145e28085169523 0x48c229804106fd 0x25643964acf92ce 0x2b4e10287be95a3)) (q (w 0x2b561b0835d0899 0xb9c56bc1170489 0x102c20784ce95b3 0x2b7602683b295b7) (w 0x2b7e0ca80f10241 0x1132570c5930c81 0x2a40914ae38876 0x2b9e35e82a095cb)))) (q (q (q (w 0xdec4b84ae98116 0x2bb616f824695d7 0x19b2577c2b503cd 0xbba578c97f0a02) (w 0x177a579c2430426 0xa043714af58a06 0x2be6140824295ef 0x10f42ef4afb850e)) (q (w 0x5b40bc84d095fb 0x227e28b889e95ff 0x135422683ef0845 0xe6c43a4b01834a) (w 0x4542684b039096 0x181c255844f08ba 0x8243834b058872 0x14542ec844c960f))) (q (q (w 0x2c2e1b9854f1613 0xd62586c2950469 0x29d431f4359856a 0x18fa53ac60708b6) (w 0x190a587c6070956 0x187c588c32f0c12 0x2c5610e82469627 0x14be15b842b0a5d)) (q (w 0x2c5e16482cb0d89 0x3be07980ef1145 0x250a58cc2fb05e5 0xbfc17782f10466) (w 0x2c6e2eb86409287 0x2c7602080d50245 0x25fa58fc42d0799 0x2c8e1ca8b218db6))))))))) (q (q (q (q (q (q (q (q (w 0x2c96161832f05c9 0x9b2155c2bd0555 0x51418c42bd83d2 0xaf614882bc964f) (w 0x3ea594c425080d 0xb8c00181770d36 0x141c29b4b2b85ce 0x261e2a78986965b)) (q (w 0x1482597c1a50689 0xac1c54b318726 0x17742e78ac89667 0x16fc14785ac966b) (w 0x189c31f428f8b92 0x2ce62ec8520966f 0x233a59dc0eb08d1 0x24bc1714b3d8c4e))) (q (q (w 0x2d0621c845a967f 0x146a59ec6251679 0x29144e04b339666 0x2d162e986349687) (w 0x113a07cc0bd01f1 0x33c07e4b47886e 0x13425a4c1230242 0x37c2274b4b8336)) (q (w 0x2d165a28514969b 0x2d3e25684a5119d 0x233a5a8c18d069d 0x2c5c1734b5387de) (w 0x2bb6576812096ab 0x2d5e06780dd0d89 0x3d432a4b59823e 0x177422f46558c1a)))) (q (q (q (w 0x2d7658b899096b7 0x228a5afc1a509a1 0x1182451c21b042e 0x3343624b618726) (w 0x1bf425c4b6381b6 0xac42e04b658ce2 0x29c05184d296cf 0x1684308864e96d3)) (q (w 0x277e2a989de96d7 0x141c4ad8b0d0cd1 0x584202807e96db 0x6c404f4b6f82ca) (w 0x166c285866896e3 0x2dc60e08b7096e7 0x193a5bac32f13a9 0x18644a145ab8b56))) (q (q (w 0x2dde0aa84d49287 0x2bc22d5c6110b55 0x129c2684af189fe 0xb1c06682d096f3) (w 0xb1e32d8350819b 0x11c423384750219 0xd9c39a84bf0c26 0xfac009801506d2)) (q (w 0x2dee18282d4821b 0x185c2ae839b0a71 0x25360bf894c8a73 0x14da3c8c79113f9) (w 0x141c10081ef06ce 0x38c06b877293fb 0x96012838e96fb 0xe7a5bfc009046d))))) (q (q (q (q (w 0xef429d45298a52 0x6140874b818a66 0x26442578642830b 0x193a5c1c6091562) (w 0x121c0a04b858b4a 0x2e1e1cd83c8890f 0x195a5c4cb71069d 0x7f43894b8b8dae)) (q (w 0x16543204b8d83da 0x6125c7c6050662 0xec1794185818a 0x18b43274b918072) (w 0x2e5630f863e9727 0x1d9a5cbc68508e1 0x2e6e3b18b998646 0x12ac48685d508b5))) (q (q (w 0xdc41bb889c973b 0x150427e899886ef 0x2e7e0a281689333 0x13525d0c42109a5) (w 0x11c25d1c421034e 0x25ba5d2c4470212 0x1a41544ba781b2 0xf41ce40698122)) (q (w 0xaa40118068873b 0x2cb62ab8b2c80d3 0x2c8a2f5c5eb1315 0x2382591c4ab094e) (w 0x17ae116855d0bd6 0x238623883bd08d5 0x6122f5c6190bd5 0x18645964ba98c36)))) (q (q (q (w 0x2ce422f4bab845a 0x4400388409673 0x101c0ad814c9083 0x9bc13a83190172) (w 0x1c4003802b0046 0x540098712975b 0x3d45624baf90d2 0x95e12b81d2958b)) (q (w 0x29aa5d8c2650639 0x4da535c4fd0a82 0x2d725d9c0eb031a 0x8da5dac0470082) (w 0x11e458f4bb783d2 0x21a40058bae963f 0x1e40a28712975f 0xe7a5dcc16b02ca))) (q (q (w 0xf41d0439f807a 0x14a601d85288743 0x169a509c7cb1425 0x15645b945a78a16) (w 0x2e9630d8ba496e7 0x1a324c1c61b1305 0x161c250468d806a 0x2a263138a888943)) (q (w 0x25da5ddc5f705a9 0x196c5c249778c36 0x25ee2a0897a970b 0x2db2061c2cb0185) (w 0x184449f4b6d8aaa 0x155e2ab89fc927f 0x2c8a12bc0b304ad 0xbf42f549fd881e)))))) (q (q (q (q (q (w 0x2c8e3058b388bd7 0x297a232c47308c9 0x1b444ec4a5f881e 0x2ce6303863e93b3) (w 0x3ba517c40f145d 0xd8459a40ef8062 0x228e01988a2966b 0x2d3a445c60f1115)) (q (w 0x181c5ce4b4f881e 0x29a62078a688c0f 0x2ed21bbc35d06ed 0x103c2214b9d805e) (w 0xec01e85348887 0x21060068840976b 0x27f2061c0cf0185 0x12447349fd86be))) (q (q (w 0x110e54284428093 0x4ca542c5e116f5 0x12525dec30900be 0x166c2bc4495828e) (w 0x2c922bcc2650b0a 0x8741734b258c12 0x22a25dfc2c30c1a 0x3d41cc4bc1925e)) (q (w 0x2f1617f82f09787 0x143447a85ab0469 0x184429a85310bde 0x2f1e02681208b57) (w 0x2f26442832f1009 0x2f2e344869b01f9 0x28024edc1bf13b5 0x1bc0b54a01888e)))) (q (q (q (w 0x51c18c4bcd8382 0xc5c13587a8979f 0x9a418b4bd1964e 0x1ffa5eac62f17a7) (w 0x57a5ebc33b0052 0x9c0b0415f8c52 0x2f6e045870e97b3 0x4825eec2030f7d)) (q (w 0x2f860d18bdf808e 0x26fc5f1c6cd0651 0x53c3fd87f517cb 0x190c144863e97cf) (w 0x2fae569880497d3 0x129c5f34bed8afa 0x18dc247861f17d2 0x1f644018a4d17da))) (q (q (w 0x4fc202816097cf 0x2a262418a890936 0x134432181a31199 0x68c0238b48919b) (w 0x1a6446684af14be 0x1cb43fa8be712fe 0x29345f6861f0ff6 0x123c5448b050fb2)) (q (w 0x23363ff88030c6e 0x1efa544c57f17d5 0x1d94182834f056a 0x2934544833b119a) (w 0x1efa466cbd70fb2 0x1a645a44be783ee 0x12ac52f897f014e 0x1d9413d84a7095e))))) (q (q (q (q (w 0x6f45b884d509a2 0x2f9c3d188cd031a 0x1fd45268bed1512 0x1cbc3fe87fb0e5a) (w 0x2f5c3ec88030ffe 0x2f5c5ee87d8919b 0x1cbc3fe89ce9513 0x122c24f849a939f)) (q (w 0xd545b885a50ca6 0x233440489cf0cb6 0x19ac466c72f0ffa 0x2a2403f83be8cd7) (w 0x1cbc49e82b5057e 0x71424c866b0ffa 0x50c0b2407f919a 0x29bc3178bd0877f))) (q (q (w 0x1614537466b828e 0x19ac0b248cd8b16 0x1efc0b5807d00f2 0x233413c407f80fe) (w 0x98418a814702b2 0x171c1fc85c08cd7 0x23363168b8487f3 0x273e18c85e305a9)) (q (w 0x24f45b8866b0f7d 0x1fc3fe872f0362 0x19ae05686ba80ff 0x88e36286ad0445) (w 0x2baa356c0cf14ad 0x18c448946bb81ba 0x2d8c4c84913828e 0x116a52bcbe1023e)))) (q (q (q (w 0x149429385d90c7a 0x8741c9860f1152 0x12c4734a898a92 0x9e42c587de91cf) (w 0x69419187628fbf 0x1fac19188189693 0x2d265a4834496c7 0x207a5e8c61f1219)) (q (w 0xc8c40e49b5936a 0x26a25f5c7ef17af 0x2e24d4c91300fa 0x1734171497592ea) (w 0x15344374bed8bb6 0x28ac0b54bef8f62 0x244c4d487de97e3 0x191413181f103d6))) (q (q (w 0x2fce131882d001e 0x19125fac0291029 0x3c48987df105a 0x7ac16789a904c6) (w 0x7cc0f887ec83d7 0x1744170482d83d6 0x46412342e185d2 0x191452842e985c2)) (q (w 0x244e19187a08ba3 0x2404f814316dd 0x26e2004cbf3001e 0x26cc12249a98c2e) (w 0xb2c07682e69367 0x294619187e49373 0xb9a5b7c2750f95 0x51437c4bf7817a))))))) (q (q (q (q (q (q (w 0x251e32d894697f3 0x27a25fdc57b1499 0x2d4426849e996de 0x186c4b64b518956) (w 0x21625fec2ff16df 0x196c4348bfd16a2 0x16f642e82ff0b7a 0x17145ffc2b50f95)) (q (w 0x104c20c85bd1803 0x197c60045bd93d2 0x104c20c85bd1803 0x106460045bd93d2) (w 0x26aa601c41313d2 0x6341a5811d01d6 0x106415a85c503ce 0x27a43a1809d0826))) (q (q (w 0x1f2c06f823d1026 0x80c37c434b90aa 0xd2c3f287cb03e2 0x1dc420a8417174a) (w 0x21521a5c8130b7a 0x251c43489ab960a 0x300c42e834b10b2 0xd2e40985bd0ee2)) (q (w 0x219410980eb1351 0x106445482e305ca 0x2dea2dec415082e 0x216430b853b0bca) (w 0x105420c830516a2 0x11c433983189353 0x2162601c415082e 0x17cc60189ab9356)))) (q (q (q (w 0x105420c853b0bde 0x300e3b8894710d2 0x1dc460186171355 0x26a64a388691352) (w 0x295c36f8bc311cd 0x36c56f889b1146 0x1cfc204804d019a 0x86c10e8217104a)) (q (w 0x79c42a49ab91ee 0x1e444d58771037a 0x26a43f283270f96 0x8744328559108a) (w 0x14f45ff87430426 0x1ff41f183e107b2 0x3a24d4c8130696 0x12c05e8b830d22))) (q (q (w 0x91419382e7008a 0x1cfc20482c311ee 0xc145a840e98c3e 0x1e440de81e69357) (w 0xc9c0748a578f96 0xf8c1ec8559108a 0x180c409874307c2 0x1492074c1130a7a)) (q (w 0x218427e85df08ae 0x219454488450abe 0x1f9416182e701d2 0x180c48683351356) (w 0x251c434861f0a7a 0x295a074c81317fe 0xf8c1ec8855064e 0x115e409874307c2))))) (q (q (q (q (w 0x105c2f085e708e1 0x105618282d5082a 0xd3c0de814d139d 0x1f9418284150202) (w 0x26c074885908ae 0xd2c3fe83e117fe 0x2e74122409b9026 0xb8419a833701d3)) (q (w 0x1056412840905ce 0x914121804715d1 0x3c439f8409066a 0x180c4a38869082a) (w 0xd2c3fe853d1026 0x3a222bc09b0ee2 0x3c429e88250812 0x1564026884481d3))) (q (q (w 0x16541408865048e 0x115c32085bd01d2 0x26c3b8841510b2 0x180c4a388690c3e) (w 0x14f4409834b0ffa 0x26c3b8841501ea 0x14f44a388691352 0xd2c3fe86031026)) (q (w 0x26c600885c8137 0x204c4f484130832 0x211453588548137 0x156c2b2886110ca) (w 0x26e04d87af0ac2 0x7c41018bf90629 0xc943c880e984de 0xf841f183d90f96)))) (q (q (q (w 0x102610e82e08697 0x18dc330834b0b89 0xcec4f484130832 0x1f2a1a5c4cb0136) (w 0x9cc18e44158562 0x1be40a28b9f08af 0x1e4451281f10406 0xf6419287cb0c5a)) (q (w 0x19d22dec3e107c6 0x16f4434473f834e 0xd2e04d84cb0696 0x17140b084eb02d1) (w 0x104c20c826f04e6 0x1be40a2831513d2 0x1f2c3c8820303e2 0xf841f183d9064a))) (q (q (w 0xd2e1a5885d0136 0x194a2deca110a75 0xd2c52846f98cb2 0x19ec337409b8136) (w 0xbec16a434b809e 0xad452a86608e87 0x1dc620b84190f96 0x105e20b8419148d)) (q (w 0x219410e85470485 0xac43d782990c22 0xad433084170ffa 0x10642e185bf0ee2) (w 0x1f2c04d89e90826 0x1dc61b9897c882f 0x104c4f484150b85 0x3a43f244158832)))))) (q (q (q (q (q (w 0xb0419283230f22 0x105c32f8813082a 0x27404983e307b2 0x26c2df85c307c2) (w 0x24e20c841313d2 0x8d204dc0eb08c1 0x14040f0409d83d2 0xb0633d804e81d3)) (q (w 0xd3a1ecc155089d 0xbb21f0c2ff037a 0x13421f1c2ef1752 0xa14121441382aa) (w 0x105e03c8168882b 0x238a20cc39308b5 0x226c36f47af837a 0x1f9630d89648f97))) (q (q (w 0x4823fec69901f9 0x37c1684813847e 0x142c317857885a3 0xa8435f86de8a17) (w 0xc9c19187868af3 0x209619187c08d7f 0x21163c2860f0f29 0x11aa42ac07d17e1)) (q (w 0xe145c348598d0a 0x1f2c1cc405d80ba 0x2186049889890bb 0x249a04fc093013d) (w 0x24c45d48658126 0x2266049892c90d3 0x274a45dc0931279 0x24c4e048e38126)))) (q (q (q (w 0x19160498644924f 0x241245fc093117d 0x24c3e249058126 0x24b604989b68f8b) (w 0x20c200ac0930029 0x24c4cb48318126 0x251e04989a2927b 0x2a009c0930025)) (q (w 0x24c155400b8126 0x250e04989428557 0x2d0a4b2c09316e1 0x24c08649978126) (w 0x2536049894c821b 0x1f7a4d1c0931711 0x24c15c47df8126 0x26a60498bf28573))) (q (q (w 0x20b20f5c09303d5 0x24c2e8482d8126 0x2604980088ba3 0xc62049c1e30469) (w 0x84c17649ab830a 0x27062fe84e2936f 0x27224e9c0150dfd 0x3ac09049c98ab2)) (q (w 0xc8c5a6881493d3 0x8c41774a118b9e 0x294601f83c4944b 0x16aa52bc6590ca1) (w 0x196c1cd85a10ab2 0x2ba62fe88729513 0x4c00a800b0e3d 0x196c2d088f49687))))) (q (q (q (q (w 0x63445687d491eb 0x2e1e21184ce96e3 0x1fc5c4c8f51421 0x2ea657486031422) (w 0x2e144568a1712c9 0x2ea440387d50cb6 0x17fc50885fd0bf6 0x1e12508cae90c06)) (q (w 0x2ba430183271712 0xc9c3cd4b859422 0x28462ff8a11170a 0x2e162a8854d1099) (w 0x2846574862d1421 0x284406f85cf089d 0x2c00a80169423 0x5439a4ae98026))) (q (q (w 0x1f5a5c4c00b0026 0x24625d4cbaf142a 0x2c40ea4bc38cba 0x2c60b281690302) (w 0x1e125f8c14715d1 0xc8c40a407f80fe 0x2fe6191881697e7 0x2ffe2ad85a10a69)) (q (w 0x2bda600c9d110c9 0x16409c4c038ad6 0x207c30487f2980b 0x30262e78890980f) (w 0x194a605c061013d 0x2412606c58f0946 0x2c3b549059722 0x30461188536981f)))) (q (q (q (w 0x22ba600c62d1801 0x224a457c2b70376 0x2c08648938556 0x304e5078494821b) (w 0x2c00980150e29 0x305e0dd809e982b 0x2d9a60cc0130ed5 0x6d404f4b678ab6)) (q (w 0x18b45934c1b838e 0x28ce3148a32983b 0x219260fc1031201 0x2f144e04c21915e) (w 0x21ec24781070bf6 0x17f4508877d0c02 0x14c0dd81349383 0x2e22612c8651847))) (q (q (w 0x52613c4970932 0x3002614c6290c56 0xc9c3c387c1142e 0x1d9c3f988150052) (w 0x180c2fe8a110646 0x5460c4c2b9382 0x1d40b54c198016 0x24f40f38772985b)) (q (w 0x242450b814312ca 0x1d743b0862d0632 0x28443b2833b064e 0x30ac4e086030bfa) (w 0x1f3c0de892c9383 0x25b2508c3270f2a 0xbfc44b8a110bf6 0x27064e086011856)))))))) (q (q (q (q (q (q (q (w 0x30ac301832700fd 0x51406449c19382 0x8c01583c69423 0x30462868c109857) (w 0x111c08488590191 0x30be101871290b3 0x30ce3eb8c3183e2 0x42406486851749)) (q (w 0x4c41784c35888e 0x186411982f4986f 0x30e4459809e9873 0x32461b89c69877) (w 0xbc24e3c0ff028a 0x1b8c31f41298252 0x18641774c3797d2 0x30fe1808c3d845a))) (q (q (w 0x1d1a331c6630d1d 0x1864178468f8646 0x310e0cb84d09883 0x25ba622c3750899) (w 0x1fb4623c3730316 0x15443de82071893 0x244c19187e10e8e 0x1ef2625c619138e)) (q (w 0x312c4d48c4d8646 0x313e19187e69897 0xc943c14c4b9896 0x312e6258c518d7e) (w 0x65c629c0f9089d 0xfbc5904c558872 0x133c3128627072e 0x12ac486860712fa)))) (q (q (q (w 0xd44f187489643 0x181c4174c578062 0x1439a4c5986be 0x26a44578865001a) (w 0x299e2068a66915f 0x134262dc4ab1681 0xe5c36f869d18aa 0x1f9c2558c5b156e)) (q (w 0x11dc19187f10fd2 0xb5c0898c4b0746 0xc8c3f54c4b8a3a 0x1052625cc4b18ab) (w 0x164c20ac64104fe 0x13341d7836f137e 0xe6430f8be9094e 0x1a9c35586db0d12))) (q (q (w 0x115428e81a90d4a 0x154440587311022 0x12bc0b789d48d57 0x203c40f847b0d56) (w 0x12c12446ab9032 0x203c2a886ab0152 0x1b7c34e8c528d57 0x316c55b839702da)) (q (w 0x11dc40b84ab0872 0xb5c08986ab0746 0x1aae40c881f0a3a 0x17243208285116d) (w 0x107437085530b26 0x13542bd84a70836 0x198430f863517d2 0x311c40d814f0d56))))) (q (q (q (q (w 0x154440f880b1022 0x29a245bc819101e 0x275432084d50ad6 0x1b3c19c861f0c6a) (w 0x1aac16b88b70d12 0x202c3988811029e 0x20643d2880f103e 0x12bc26843399896)) (q (w 0x312c40c881f0d9f 0xce421084d4916f 0x1aac40c880f116e 0xce662587a5029e) (w 0xce423b88c5102d 0x206440f87a50d56 0x312c40a814f1896 0xce662587db0d7e))) (q (q (w 0xce2355c19d1741 0x187c3204339987e 0xce417d82ee916f 0xf9424d4ba18c32) (w 0x2bc029816b07b6 0x4cc5c88c3b138e 0x4a630c82fb0252 0xbec08382d50bc6)) (q (w 0x30ee5d082310672 0x80c3e74c4b88f6 0x643e54c538e6a 0x1ce4437839701d2) (w 0x17741b084410e8a 0x12ac22e8ab708c2 0x3ac18b825d18a6 0x271c2f185f70252)))) (q (q (q (w 0xbec30c851d05aa 0x312c1d182310426 0x4a65d083391876 0x1f2e38982030fad) (w 0xce430c8129138e 0x1f42094cba10462 0x30ee4e380170406 0x18645d082310252)) (q (w 0x311c3cc41298672 0x2e1419287930f1a 0xc943bf42318bee 0x8c63a182311743) (w 0x8c2625c3250f2d 0x8c619c84770252 0x1c5a62ec3250f39 0xbec6204c5f864a))) (q (q (w 0x12ac55b4c418672 0xc943c9879518c3 0x8c40948c4101d6 0x4a4625812918ba) (w 0x2eec623881a8463 0x20544078c418aa2 0x2542631c2fb08ee 0x13445f48191033a)) (q (w 0x318c40b84ab17a2 0x204419c82d70c3e 0x4a43c387a50e62 0x4a61188819103e) (w 0x8c60fa82090f15 0xce417d898b0251 0xa4411b41298c32 0xc5a19cc2f5062e)))))) (q (q (q (q (q (w 0x29ca4c5c2f503d2 0x134407c81a70d32 0xccc25588b5156e 0x163404f4c6395b6) (w 0x302a2c6c00d028a 0x1a6c07c4c0b806e 0x65c0d38689089e 0x12ac2e5859509a2)) (q (w 0x1182632c40d0872 0x1e32633c031006a 0xce2634c79b0726 0x31843e74c6b9316) (w 0x31be0d7816098db 0x2ac34c86a50351 0x13442678aff01f2 0x12ac22d4c71916a))) (q (q (w 0x31ce1af8361105e 0x275463ac33f09a1 0x2fc57a88ce98ef 0x113400c80e706de) (w 0x10dc3a38691089e 0x12bc2388ba51322 0x26a463b84a3094e 0xe7c3f08c4d1746)) (q (w 0x186c08384770fce 0x1f74394814f0226 0x1fbc30f8b8f0fc6 0x2f4463187e6817f) (w 0x1ca43f880bf0fd2 0x4a416b81130646 0x28da05fcc5518a2 0x133c3518af58156)))) (q (q (q (w 0x27a62acbe909a2 0x22cc484800513a2 0x11c45d285f10f16 0xe7c0148c550946) (w 0x186c0838477102a 0x187c39888110226 0x31524e8c7871352 0x274463cc8170956)) (q (w 0x1cc44088113104a 0x207c40c83270c3e 0x2fe09480bf0fb6 0xbbc094c291176d) (w 0xbec4b649d1862e 0x26a44e38c5292db 0x25b419287950f9e 0xc943ca4c53817e))) (q (q (w 0x31f62f0874298f7 0x2f42629c0bf18a6 0x314e62984ab18ea 0x2fc4b6c61b12d9) (w 0x225c471874298ff 0x32063c987cd11c7 0x29a2641c4ab18ed 0x178461d4c858b22)) (q (w 0xc943cb82d51352 0x314c05f82fb0fa2 0x13441ec8c549877 0x205c255843918a7) (w 0x2044089861f18fe 0x205461d88190e62 0x271c6184c3b9876 0x317417d89bd0fae))))) (q (q (q (q (w 0x2fe61d881f017e 0x19045c7859114bd 0x17544878470937b 0x6bc60b490f886e) (w 0x305e1918782938f 0x4ca618c3230fd1 0xec261dc05f0376 0x12ac6184c7f8726)) (q (w 0x32265f987e6990f 0x1fbc3f08b610fd1 0x27a5b0cc870646 0x26dc2924c87835e) (w 0x1cd24dbc45b0bb2 0x1ce2645c1ed03fa 0x322c63081ed03fa 0x30ee61d8c86991b))) (q (q (w 0x117a643c5e105e1 0x1aa220c441017a 0x6bc09a82f516fe 0xe7c4938099011e) (w 0x1352035c1070c36 0xac1e68b7f8836 0xda40f182f4991f 0x3246083861b12ee)) (q (w 0x19142bd86610b89 0x26ca105c20b1142 0x163c10549b3807e 0x23542af84fd0a42) (w 0xe443d085470772 0x8bc3a3420b807a 0x27c30d8c8f05ea 0x4d40c681bb0416)))) (q (q (q (w 0x147403588591366 0x151c30d8927007a 0xbec05f81070f42 0xbd45db831e8417) (w 0xf044bc84690d0a 0x8be083861b0a3a 0x41c09a805b1921 0x1fb218fc61b10b2)) (q (w 0x163c2e187bd0b12 0x1494293829909fa 0xeec17a8213048e 0xfc117831f0722) (w 0x25404c81af026a 0x186c28e806b0416 0x41c19187a10a8e 0x2272035c0bf05f6))) (q (q (w 0x149429082190b22 0x34407083ef11e2 0x10dc1c8844f089a 0x1354251846b08d2) (w 0x1e0c0cf88c916f2 0x1f8c3d0854700d6 0x41c19187290fba 0x30c417d80bf0c36)) (q (w 0x11aa035cc8305f6 0x17c43188099098e 0x2454635420b846e 0x186c30f8c550946) (w 0x8be0a787311022 0x205c2558c71156d 0x13a416b814f045e 0x1f6c28e80bf0226))))))) (q (q (q (q (q (q (w 0x205a117c06b05f6 0x8bc075810718c2 0x82c635406b80d6 0x82e4d4861b05ea) (w 0x1f9a117c0ad09a5 0x1ae17d832300d6 0x31e4083820b1049 0x147405f81130f0e)) (q (w 0xc9c30f87311022 0x1ae03582fb0fb6 0x2f42105c4ab08b9 0xc7e39487e918c6) (w 0x7c417880ff0e69 0x1d0c3e785e10406 0x44c18f8b6f1906 0x21aa18fcb6f05ae))) (q (q (w 0xc8c5b7831f1906 0xc943c9431f80d6 0x4dc0c684d08773 0x2dbc40b8ab701d6) (w 0x2dbc40b84ab102a 0x1ae18f806b017e 0xb542f085e313a1 0x1fac17d851d063f)) (q (w 0x1ae03588190646 0x27c274c14318dd 0x1d1c00280791846 0x216461c8c4d1352) (w 0x1fbc3f48619020e 0x232603580bf0646 0x320c46486bf0f05 0x22bc3e748c9864a)))) (q (q (q (w 0x21dc2a68c471092 0xb542f185f710d6 0x2dbc64182fb0f2a 0x2126464832505f6) (w 0x22be21c8a2712f9 0xbec5b78c830f65 0xda2424c8491192 0x11ac2f88447184a)) (q (w 0x12ac4d48817020e 0x315435f88250946 0x2fc089861f064e 0x186439987311022) (w 0x21243ed806b103a 0x10e430f8c529193 0x1cc4408811311e3 0x25b440b88150956))) (q (q (w 0x2d8c424c8491192 0x245607f82f09193 0x1f4410181f1002e 0x21fc464861905f6) (w 0x265a035c06b1092 0x26c4db4849820e 0x23261098b188137 0x23ca493c0ff0271)) (q (w 0x7bc1e48387122a 0x7be03283010ac6 0xd9a1c3c0370271 0x21244c188f9180a) (w 0x8b430c8301020e 0x25e661f806a8ac7 0x26e2a283930135 0x4e24cbc7e500d5))))) (q (q (q (q (w 0x26ce0358301017e 0x26de2558ab717e5 0x3ac4db8ab70fcd 0x265c61884ab1366) (w 0x27c0d781369367 0x1945b080eb11d6 0x2fc4d9803700be 0x31444cb806b0602)) (q (w 0x12ac47841af92f2 0x44c3f28817102a 0x6bc398881100d6 0x3ac64641af96c6) (w 0xc04493813911d7 0x25e6075813891e3 0xe7c42488f1035d 0x23c605f806b0602))) (q (q (w 0x21d41c9897913c5 0x23c443f886d1096 0x2fc03583011092 0xc0416a48f1873e) (w 0x6bc47889798bc2 0x7f447248f180d6 0x1f941d081ef0aca 0x1ac18081af1722)) (q (w 0x23920f7c8f1017e 0xe840fe856503fe 0x6bc47881ef0c36 0xc0461e80bf00d6) (w 0x23ac47c41ef80d6 0x12ac180809b0dfe 0x23ac373871e91d7 0x19402c8c8b0602)))) (q (q (q (w 0x14fc1c98a3480b3 0x21b4425887510fa 0x6bc0ff805910fe 0x1941cf8849007e) (w 0x2fc035830103de 0x25e40358301122a 0xc0461e806b035e 0x1ae271805980d6)) (q (w 0x6be20d83c510a1 0x30cc12280ff1191 0x6ba0f7c7430bc2 0x117c26a8391074a) (w 0x4e409e80eb031a 0x153444241af86da 0xfc3a181ef0bee 0x21ec21c897d035e))) (q (q (w 0x1ac3f882fb12da 0x16444080bf0f76 0x10e40d7897c80d7 0x1f9443d81af8602) (w 0x16405f806b1102 0x30ec13d868883df 0x113c07c81370d36 0xecc25680eb0842)) (q (w 0x15141c9845b13c6 0x7bc01f806510a2 0x221c3f2887b0872 0x1d6405f82d70226) (w 0x1ac180875b10ce 0x207c44083210f3a 0x6bc440432180b2 0x1ac190856310f6)))))) (q (q (q (q (q (w 0x22120d7c059017e 0x21441ce8b2d0ee2 0x158c43d81af00ca 0x2fc1908619045a) (w 0xbba0d7c06b00b2 0x249c5c643218bc2 0x1a4434b43a58602 0x2f401080f901ce)) (q (w 0x116c227844d02f2 0x3e621c839308be 0x3e42b1cc3d110d 0x21ec1d2806510a2) (w 0xb5c089814f16de 0x278a1d2c7f10602 0x2dbc43d8393145a 0x19412b88510ac6))) (q (q (w 0xc040d783a503de 0x1ae02c80bf00d6 0xe7a05fca6b1109 0x1ac43941af8782) (w 0xcbc569405980b2 0x7be2238a1080d7 0x95e10481f50e1a 0xe962238b970191)) (q (w 0x81410481f50e0e 0x1ffc44888048783 0x1a2414e82428ac7 0x12bc424c0fb0d36) (w 0x24bc01884110b2a 0x22a4204888f0596 0x243c2b188c9843a 0x158e02c81130a92)))) (q (q (q (w 0x1ffc1b984fd0a31 0x1642b1832f1792 0x158e1d1839f0a92 0xcbc1b9890f0899) (w 0x158c3d187b10f6e 0xe8c1cf80590782 0x158e50887a88783 0x8240fa85491192)) (q (w 0x201212bc06b04ae 0x152446487ff14d6 0x2f2453587fe91d7 0x29ac3db48f1865e) (w 0x95c47888eb0f62 0x16408983c10bda 0x8c4535881a84af 0x95e12b881503de))) (q (q (w 0xf0610481f50e19 0x4b41d1825708f5 0x232212bc0590616 0x1fe43d5832f1172) (w 0x151c19788c891d7 0x11dc40087b311e3 0x205a475c11311d6 0x95c475880f08ee)) (q (w 0x7bc38f425780b2 0x220a47cc20903ea 0x213c45c88f9188e 0x95c43c887108ee) (w 0x95e02c830b025a 0x22a422e8c650ffd 0x2434303892f0baa 0x172a303c4ab18ce))))) (q (q (q (q (w 0x175c1718c5b0a3e 0x44c30348f99622 0x1ec419788f8921f 0x1ffa47cc4ab0f46) (w 0x243c197872d18c6 0x95c47c80590226 0x17c4064490f80b2 0x148a493c145164e)) (q (w 0x206c27e85df0c72 0x24c416d89270462 0x8742a384391782 0x243c3f987a5102a) (w 0x12ac02c830b025a 0xcbc59042db84ae 0x218c40e8871100e 0x11ec1d182db1076))) (q (q (w 0x95e02c825708aa 0x7d42b184470f51 0x154462342db8412 0x1fe416d88050ac7) (w 0x4b440087ff08ee 0x84c23186e485b7 0x1874171858f0bea 0x141c588892f0b96)) (q (w 0xec1b444638c2e 0x185c1d284710dca 0xe940f78366874b 0x128c30f86410b1e) (w 0x7d43e7812d08c6 0xe962fb82050412 0x1f1a231c05905b6 0x1f1a31cc7d306e6)))) (q (q (q (w 0x80c487c7d3188e 0x2e144874979970a 0xb9405e844e921f 0x2b543628b17087a) (w 0x26ce0f78714932f 0x7bc37f49b7988e 0x25e448781f1136e 0x80c3e64979970a)) (q (w 0x7c40f78738936f 0x25e64bc89b70f9a 0x25e24d9c82d1365 0x2baa4bcc12d08ee) (w 0x19bc33d804f0036 0x9240cb81a70436 0x26de2a683450486 0x2c5c508c37b0a31))) (q (w 0x1a6407d82e50bb6 0x1cd433789910176 0x275410181f1095e 0x26dc14e829b0f9e) (w 0x1534417874910ae 0x21ac43b83a3144f 0xb6c089897908f6 0x5b7)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372529668),(4,783715956098834576),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1008895386771816544),(18,125358017388681),(20,121501739647029),(36,3837359656632313913361),(39,9740205143287027277828),(40,9740205152083120300036),(42,62870636635070970534658181),(44,9371954901326381654134),(46,574474001664461018863875989637),(49,8302034753246343725209),(51,756688309946753156),(52,70125077104573321095487640),(53,8449428540405481742399),(63,106115086336028),(69,14942214005766452543494),(73,100067236446375),(77,55617339742085306919870537),(78,819750801170038951),(79,95668115996806),(88,67707963330589116440182935),(95,9371972879435638153289),(97,382836206641291283),(102,3556974611),(116,454891052973998115),(119,1764762774112797123438590556241924),(124,2393579375176262750265583146860568),(125,10256777031044749778962),(126,10256777044239291965458),(134,631420150498008126055739801686),(135,963857191877664914),(136,117659959255191),(148,126455314186407),(149,140200685994144),(175,140754603131115),(194,117658147291287),(197,468429892288544789),(208,292756517445337105),(214,1947304459941199242945950717706246),(215,128108541304969),(232,1008911880453062808),(235,140204243271899),(243,53199119357142800555049013),(245,95118695833653),(247,118208037306515),(261,4686004472810408919062),(264,463910897484898312),(272,10847144912193109426215),(273,2068969203979851894350259825983492),(277,8781690607368437842089),(279,436900844190040081),(280,1031429879932010560),(282,819750800968704162),(283,1035923583082487970),(284,1035927981128999074),(285,126456052408487),(294,828762948092739721),(295,3837377677628564643910),(299,2832507737213742042647953482610133569056456801),(315,4353927054535982620710),(327,77380624464303882124443856),(335,23575861470592067547824134),(337,423386199433338905),(340,8560158545546373832840),(341,97318121750662),(348,869292046204256390),(350,128654404575399),(352,14647039066893768007684),(354,14647012061241271173124),(355,140200686059696),(358,14646958017495987142674),(360,46732801359897),(365,1397803569793151868403570430310235074225443837768475590697),(368,34088551759894),(372,257510268550921167363929022489),(397,292185285143130409415026720791),(399,1035929081647374504),(400,134702523932838),(412,75566940559927119403303062),(421,1582206226354241226135316910358532),(428,1153027619828375712),(429,89070240825411),(434,887298196832829572),(435,109412279795844),(436,950348591616016516),(437,1022406185653944452),(443,2150185509078721673959301611405318),(446,11953868503918762827780),(447,11953940561512800755716),(448,11953940565911115702276),(451,972878684850667655),(452,125358017413317),(453,112163609419908),(454,125357748953220),(455,125358017388676),(458,179226167279687),(459,179227241021511),(460,179227241136199),(462,14362935495),(463,15436677319),(464,15436792007),(466,1557188345161633643798642368661350464636897686048616202295),(476,10469670977),(479,120957017776285),(480,1031423831745642536),(491,14942340130748496445506),(492,46734747377693),(493,923326993851793540),(496,869295345208893593),(497,828762947891454104),(498,986377388634980484),(499,1058434982672908420),(501,128657491853447),(508,1153052362061488304),(516,463904850170945558),(521,53332622417941),(522,38387896309803697576468521),(523,990887036314665093),(524,4353895523839958990921),(529,1513254010118275088),(538,1008921229187940496),(544,531472589483319315),(545,11602029752402043787644045980056605914803732529156),(555,137450564567181),(561,12756486923564102810008006855448354917606681171253966360002601),(562,4564086919426348967861356447588488),(564,999917878962077846),(567,1013420427614150680),(579,1270067323734286354),(583,17047142519),(584,14832853162),(586,999920078253867165),(590,15034196124),(591,1153052361323290800),(592,1099004218328064201),(602,105784551419031454325391380),(603,12913288357932669026334),(604,12913288357382577635358),(610,1008928926708973726),(611,1144037465621479582),(612,1144036915530088606),(620,8781713156156256133296),(625,139650862661685),(627,633895425966095133300089233584),(628,87421711753356),(645,15772475565),(649,46732935602201),(651,59380608049187),(660,128106528039079),(661,864774697043623989),(663,1153052360249286801),(666,1071984270166769830),(668,8781690628810659405990),(683,9076838541684446118034),(689,55531042054185),(696,499958389490360388),(698,1941739),(700,1472712265810952208),(710,6420246148357993767059),(715,1648378493627318318),(716,1648386740300103726),(719,9224435015574619545770),(723,1148547113166889158),(724,7416460407477615337608),(725,77380661366798129219289256),(726,1144045712696983726),(733,1941626),(734,609138438938069845619039060134),(741,69826371108926),(744,7563944286425543966854),(757,8523364146487569604777),(771,30242513062311482560970472705256398872),(796,1026930677746671685),(802,97318390186118),(803,468414498119122961),(809,140754603065566),(810,3800421139085892444185),(817,10219793473103403728900),(818,14352044320389790793794),(819,574474001664461016664517189785),(820,8781695141208057897161),(821,57180040798225),(822,14647012050793696116740),(823,14610172612439680614406),(824,14794766178158820032578),(825,100065961246871),(826,15089787958356128956422),(829,3252489),(830,3318025),(831,3350793),(832,3219725),(833,14351918195407746891782),(834,139653010940059),(835,14757638481938244452370),(836,14794640053176776130566),(837,3187039),(838,3763523139640452431888),(839,810737003167514689),(840,3219733),(842,3350805),(844,3252503),(846,3350807),(847,3219739),(848,3350811),(849,572024230804463647),(852,3318049),(853,436900845800628241),(854,5704458259),(855,3252519),(856,3285287),(857,3219755),(861,468429892288192517),(863,12886179893),(864,3219773),(865,3219781),(866,14499438098204019703812),(870,3350845),(871,69825498185759),(872,89070240825351),(874,14499618272979467206722),(875,131403183644834),(877,3252551),(878,3285319),(880,32947139744651717431099458),(881,33551602663466231138893870),(882,8781690636508180562086),(883,1107986675685204131),(884,3285357),(885,1004400035360940166),(889,3318097),(891,89070240825423),(892,140203706294494),(893,14462679751585358856222),(895,900808995714924616),(896,990887036516016273),(897,134705677983913),(899,94568872820868),(902,756693807639068712),(905,1144003375592931454),(906,1026909785281298532),(907,729668911339962396),(911,1035916984536039526),(922,963859390498111574),(924,89070240825428),(927,1012664271464551554390421651462),(929,134152700993689),(931,810737003167514676),(949,729666712316706840),(952,55531176370249),(965,864780198695960640),(968,1053962173263609884),(980,819744202422255670),(983,869289847180992665),(994,1148524018590261382),(997,1144013822027251838),(1007,65893098789592479042961548),(1010,118209782292633),(1019,52292351196454935610835076),(1022,14647102133782165250066),(1030,128657491853396),(1033,1807965588250882678806),(1041,981896880564035668),(1042,12886310965),(1043,986377389238960260),(1044,531458844581601302),(1046,95118695833700),(1048,7121240444705097097350),(1050,4501537037571811065906),(1052,2089114),(1054,2089130),(1056,1794195),(1058,963870386285371420),(1060,1159755820419104635621332376426052761833062406),(1066,7563957798874498990237),(1068,76775866352538295909933203),(1070,252565762539074205341745987588),(1072,1013405584475791494),(1074,1125995025135698054),(1076,1013405584475758726),(1092,53332421566496),(1093,423386197889835030),(1094,436896996973273119),(1095,4058752127206357917737),(1096,55531042127945),(1097,69822255308815611099938950),(1098,531454996156563478),(1099,12349530247),(1100,1103477026998820998),(1101,15089733908562725355524),(1102,2150158270771006118228631549427716),(1103,1204384537726240818980212047056993556944175108),(1104,7248601189),(1105,1582191373794258791636246970105860),(1106,125355869667475),(1107,1153027619627073705),(1108,463904850171019305),(1109,77378373718302819108585624),(1110,140750441783456),(1111,4353868502242194792521),(1112,4058752127205888016406),(1113,16778518685),(1114,5839167508),(1115,69826908110910),(1116,126457260343401),(1117,106114751643782),(1118,109963242963009),(1119,828762948428349584),(1120,35667370430758769427669033),(1121,1004372544080232558),(1122,69825498636320),(1123,8634089657919538003996),(1124,21103604058729286973118767725164175384),(1125,115459056885783),(1126,140204242903215),(1127,2150158270771006118235229424582662),(1128,1004422574141300882),(1129,833265447134036008),(1130,1049449226176331828),(1131,95668115996756),(1132,6913040452),(1133,8560302678878136615048),(1134,125356473655396),(1135,11879653440),(1136,74357535088955371766227094),(1137,66497709304881978946068633),(1138,70126110225834137407783044),(1139,3837359656632314044433),(1140,47834460495901),(1141,313095836568463594193259596712884562362433),(1142,531458844581601318),(1143,34088551882790),(1144,314467903397397362131052339224),(1145,574469467638996418572978274436),(1146,1148555359436677303),(1147,3691421716),(1148,3691814534105552573220731363008552),(1149,2023578),(1150,101167351939222),(1151,8523368657784919367830),(1152,140200082071702),(1153,9003074085041173471428),(1154,9076626847213192159376),(1155,8560118009301034098824),(1156,16778649773),(1157,16778535071),(1158,572024229395619902),(1159,1026930677746671657),(1160,1013420426136879128),(1161,98967321321512),(1162,1107986675685073043),(1163,11745468570),(1164,1153061709118447831),(1165,8191327264457341984921),(1166,7969885235041178214486),(1167,1794205),(1168,1582191373794443236556237485244420),(1169,8523395679382683590806),(1170,16778633379),(1171,10537320595),(1172,9076798002144061079635),(1173,1026913080929976360),(1174,7121267466302190198918),(1175,69825297104947),(1176,531476438915391510),(1177,7416383839136856023180),(1178,35738288791561),(1179,1744450650320982405170890815881220),(1180,67103352950441143751065734),(1181,140754602934447),(1182,869292046472691846),(1183,1153061707910537414),(1184,1099007517265797316),(1185,8523265057397478129798),(1186,1076430138118160446),(1187,119860459053203),(1188,1153027619761160345),(1189,1703885825068828578298268649308164),(1190,797232802361991302),(1191,2007194),(1192,193137991266166129909121024006),(1193,1153027618821578897),(1194,93468958580882),(1195,463926290647744553),(1196,64874877435911),(1197,1040457422434017446),(1198,7248609381),(1199,328785314464317460),(1200,9445795929614049476777),(1201,990904629574500509),(1202,869290396399935622),(1203,328785314934104084),(1204,13221142548),(1205,3578997135614385790996),(1206,118209782390937),(1207,55531042054164),(1208,468429892288544788),(1209,436884899660742676),(1210,515036254982392440547541647401),(1211,7969961829224420925593),(1213,486445391383535689),(1214,5839167556),(1215,14610298737421724516418),(1216,5704687641),(1217,968375087236694163),(1218,9076870068535266394183),(1219,454903697760395289),(1220,3579051196402905620505),(1221,1126035159055098006),(1222,7969961814929762885768),(1223,4353927054535982620742),(1224,14462598659850004201478),(1225,1153051260939010159),(1226,53331682893849),(1227,973056537326213273577737732100),(1228,4353895527688249614374),(1229,391847256133091353),(1230,752158315597078536),(1231,35667149065323534627446819),(1232,5704687636),(1233,7121271971552024567942),(1234,8255086612),(1235,455610297135120767311336325190),(1236,11611168925),(1237,137453316014231),(1238,454911396825079828),(1239,83015275585556),(1240,382835107532316680),(1241,68916704597194615330734180),(1242,139650863104126),(1243,1126319676208791454218206531319930503280394246),(1244,531454995149824019),(1245,1925274),(1246,1416263397509954253663455898288411655410941958),(1247,15053020595190753755202),(1248,974901),(1249,869295345141883030),(1250,1026926275203694633),(1251,783714856385847430),(1252,1148544913740734662),(1253,70125113957525223174881433),(1254,3252549),(1255,12349513882),(1256,9224480048819295674536),(1257,70730204146716229030150216),(1258,69826907979838),(1259,531478088451285062),(1260,3286111874179291240596150509764612),(1261,1013430872974762131),(1262,1026943871617933408),(1263,140203236565190),(1264,46734143291397),(1265,531472590490353686),(1266,8255086660),(1267,1582191373794258791633498526580740),(1268,83015275585544),(1269,109962438172777),(1270,1153061709118619743),(1271,106114214789273),(1272,633902378359595103555808583705),(1273,14966071328),(1274,8560284664479895593158),(1275,1794202),(1276,1107986675685253289),(1277,140200014823574),(1278,38387305919409498479984711),(1279,15905652837),(1280,9076798002144061104275),(1281,468429892288667669),(1282,36876591420795475506798642),(1283,468430989786685448),(1284,7248453652),(1285,16779141293),(1286,123708011552928),(1287,1810651),(1288,468429893161099269),(1289,128657491853484),(1290,1925293),(1291,12282028158),(1292,94568201232437),(1293,14362787959),(1294,121510666272797),(1295,274854729019061305799199555590),(1296,9445881510651823202480),(1297,11544002613),(1298,1108012514275680419),(1299,160150346052602626948355824845496818795019675363516440),(1300,463904850171043881),(1301,995408229403304106),(1303,2576128491667288936085706539925510),(1304,8523395679932774949014),(1305,1153061708850094311),(1307,1582186419313723367543556622385158),(1308,1053962173263904832),(1309,3615809563917187096611),(1310,8302034753246813757600),(1311,9408902454662783312048),(1312,123708011552925),(1313,702645110458195996),(1314,118209849516191),(1315,140204243271902),(1316,1108003718182658195),(1317,122604070289470),(1318,1040492),(1319,59380608049203),(1320,7969930299079227113481),(1321,1053962173263806516),(1322,140203706269879),(1323,1148555360443572446),(1324,468396903785242629),(1325,12961311734124079252163651856108781572),(1326,436871705521192977),(1327,2576128492272046993798200480104454),(1328,454910296507883540),(1329,463926291654434857),(1330,35667149065325183895003177),(1331,30830265051100522454581254),(1332,2576128492272047016320048250077190),(1333,56631627522121),(1334,46734747344921),(1335,1053962173263822902),(1336,262470492148165809933201719312),(1337,119688341966159519812812806),(1338,4990047236500343923828957760905298),(1339,1677885447),(1340,47834460299289),(1341,135252211458071),(1342,8486466100307448537113),(1343,52292240511490192059736196),(1344,6107602964),(1345,1053962173263708200),(1346,135802639523993),(1347,69827176611919),(1348,9408879927316784357544),(1349,427859558866821140),(1350,427877700808679444),(1351,292768063391211537),(1352,17614096571487847502423012084151386128),(1353,468400752277266437),(1354,59929088598036),(1355,6510207008),(1356,75566940622965967837773956),(1357,46734680629268),(1358,12396648908482947579920),(1359,53332421115935),(1360,134153372098741),(1361,2147688455),(1362,4353900032386247475235),(1363,468414496172720153),(1364,31434469665959508711776277),(1365,123157449834592),(1366,53331682893841),(1367,283744370790965268),(1368,118479416146543790589607942),(1369,100067638698036),(1370,9445746397716005068960),(1371,51682885672982),(1372,184663529318678545),(1373,9445746397716005101728),(1374,1107991623487627430),(1375,1148524020133961894),(1376,609121811521793427190948503560),(1377,71334740861516989100040349),(1378,3579060193705750372372),(1379,807172572763133262769930436646),(1380,19607695129203419520865495694713159684),(1381,1153027619761332384),(1382,564532698138107373520033136656),(1383,802215371738705572508440141844),(1384,100063477383175),(1386,696387),(1387,3837107435808707764245),(1388,292185283372026775866693591061),(1389,794703),(1390,3837283095438648746009),(1391,436879402505281544),(1392,4686022498755132506159),(1393,6107603012),(1394,220690126978818056),(1395,1819489437118480400),(1396,1053965472738410592),(1397,468429892288151557),(1398,257510570782376071020819980296),(1399,58337054090504974547550261),(1400,2048768509300306193827614299308036),(1401,9076626847208829222953),(1402,1643068315886424186586741948481542),(1403,33551602663466231138893873),(1404,499956736397221926),(1405,61029875048489),(1406,4501537032622934736915),(1407,6509813783),(1408,831925025987217026776547139600),(1409,8523404677778193956936),(1410,572010484829167641),(1411,1031423832014209170),(1412,486445941139349572),(1413,486444290798067753),(1414,1076460377775333538),(1415,572024230268117079),(1416,572024229194113079),(1417,69825297129527),(1418,3837386668332997222408),(1419,14499438109751106387972),(1421,572022031244574771),(1422,184665178854596613),(1423,8560302670631463493768),(1424,2576118588751437603389817395626046),(1425,4058752127208035762198),(1426,571992890495377430),(1427,16778502291),(1428,8707854107422362206348),(1429,160627567726412864958653021312499385942020),(1431,436884902143983641),(1432,35667370430758769427931209),(1433,73753182904656193365049544),(1434,205521622862499596563317391364),(1435,572022031244836955),(1436,572024230268092503),(1437,999917878962077719),(1438,2576170576490284032236265043787782),(1439,4686004471159463534630),(1440,531476438915391558),(1441,1053968771273293926),(1442,59380608049220),(1443,14160666644),(1444,6641512467009475428400),(1445,53332622417945),(1446,46734747541529),(1447,2150175607069896720337866078683142),(1448,7121271971548869959767),(1449,17614096561584326929975633642000613382),(1450,973056536625205464232729034756),(1451,118780098020886115820675078),(1452,973046562987099060803037364230),(1453,531472589483565078),(1454,1582191373794627758042918418432004),(1455,53332622712857),(1458,2555846082063747991168796903096350),(1459,9445804952208480247977),(1460,53332622319625),(1461,140754603163879),(1462,69823915659915026832359586),(1463,118209849516185),(1464,1153047961396887585),(1465,129208120172745),(1466,572022030170857527),(1467,53331682893845),(1468,69825498669088),(1469,134153372082329),(1470,83566440718357),(1471,14026547232),(1472,74357719596934553291792550),(1473,7951019038277249810684646955024390),(1474,125357748199465),(1475,12396648918378820993040),(1476,1053962173935091798),(1477,77078245480477030331277474),(1479,572024229798092847),(1480,135252279746695),(1481,140754603131118),(1482,69826908110942),(1484,105563317248024),(1485,105565197107224),(1486,1582191373794627758048966672064521),(1487,120956816351372),(1488,92369446248488),(1489,53331213426705),(1490,999917328065290387),(1491,454910296507785241),(1492,139652608131198),(1493,1040457421293019305),(1494,5071142205641752596034361224208517),(1495,1144042962843959422),(1496,137454725472410),(1497,972878684849709079),(1498,130857454854279),(1500,76774906892133191512203390),(1501,15369437365),(1502,7121204408760111644817),(1503,463901001746030614),(1504,4685936917165052977193),(1505,1148555359034204353),(1506,1107991623487398038),(1507,328785314934104086),(1508,9371972910221762240575),(1509,1744480360882367976155257424183302),(1510,990898031430869125),(1511,16779010205),(1512,69825498636350),(1513,16779141295),(1514,1925295),(1515,126456722931765),(1516,87971467575429),(1517,13540261456164526620678),(1518,100067705921590),(1519,184665178586136593),(1520,436871705521209361),(1521,224854423273500),(1522,262470492037476332793594544156),(1523,100067706216502),(1524,572024230804963375),(1525,126456723570790),(1526,54429986775078),(1527,125355600715860),(1528,8634085144973324542048),(1529,12885590069),(1530,121508920295477),(1531,4353679326865300561939),(1532,117660629778485),(1533,1941631),(1534,118210453495961),(1535,1148544911861424294),(1536,9408830364628185981062),(1537,33551713343930673396203569),(1539,1144019870683160640),(1540,65427720544329),(1541,905319193217540233),(1542,140754602025055),(1543,70730204146695338711990296),(1544,9076843046385531412643),(1545,122060489244829),(1546,1053967671761666148),(1547,98966516015132),(1548,1053962173263577112),(1549,869290396399902854),(1550,17114046611),(1551,1148519072331456665),(1552,9224277355498170425478),(1555,8634089657922625970262),(1556,140204578537635),(1557,1044949476249747589),(1558,990904628702060689),(1559,9371761236095634915454),(1560,117659824472129),(1561,139650124628094),(1562,9371954913971772252307),(1563,2576168112700570624422408457125954),(1564,127005875363990),(1566,127005942538409),(1568,58035228558519592198602793),(1569,53332622712863),(1570,46734747705349),(1571,57181383336009),(1572,8412526002724791722036),(1573,123155772080193),(1574,12081004609),(1575,12080283713),(1577,172883715516336981417867634206484530921478),(1578,21103969179240354176954260094869241862),(1579,117655663714311),(1580,963840145755758654),(1581,4686004472810408943686),(1582,139648446742593),(1583,729668911339962433),(1584,572010484829167638),(1587,64877494984711),(1588,8486403079599613861916),(1589,9224480048819228442774),(1590,7895981152509094436886),(1593,963840147165290563),(1594,53332622712895),(1595,572022030372421697),(1597,117658213859393),(1598,135801968435353),(1599,3837386685926861209608),(1600,66497709304881977603293212),(1601,572022030372364353),(1602,21103746035596512866925192324785225734),(1603,134702523932822),(1604,12886376532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479550 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18945688411143d 0x25e6588892f0b96 0x164185846305b5 0x80c3d442db84ae) (w 0x1efc50fc9a908c7 0xb6c197880103de 0xb6e02c830b025a 0x316462d840d1641)) (q (w 0x156429a4a2d88aa 0x172c10983910b1e 0x175c2ea82e308b6 0x28b43ff84ab1622) (w 0x14d251ac3a30a3a 0x115a569c58f0426 0x51406481610be2 0x95c02c8a349633))) (q (q (w 0x28d616d845508f6 0x316c53381a709a1 0xccc198872d0ffe 0x11ec1d18a35065e) (w 0x16416d84550956 0xc2a16dc2570a3a 0x1e8c1978257074a 0x311a1d2c2db00b2)) (q (w 0x1ec43db8a358a96 0x1ecc23b87ab074a 0xe8c23d43a585b6 0xcbc1d28455145a) (w 0x16416d87a30f62 0x1f0216dc2570a3a 0x26a43e043a58406 0x4b40f783a50f16)))) (q (q (q (w 0xb8c10d85969643 0x243449785cb0c4a 0x2a41174b2d8956 0x91c11889c4845f) (w 0x299c5b4822f124e 0x1c2c596833505be 0x316c07b83970db6 0x205c1d184ab1262)) (q (w 0x1e9440a8b2108f6 0x147416d87310fe6 0x4b402c830b04ae 0x5e42ca8848845f) (w 0x2f04204888f0596 0x95e197821d1152 0x2f042048bed0635 0x2c3216dc21d0a8e))) (q (q (w 0xc6e29b853103c6 0x19042b58379145d 0x293c28c829d0536 0xb8c5f682430bae) (w 0xcbc171892f065e 0x24c61bc897c9093 0x80c4d48b19002d 0xc2c098812d0fa2)) (q (w 0x1f42096c22f00b2 0xc8c3ec4131840a 0x1a6400080fa845f 0x2bfc4c8866f132e) (w 0x81c1c540019746 0x23264648bea8717 0x8bc23d84550226 0x21e2117c8b900b2))))) (q (q (q (q (w 0x181c51648eb91d6 0x265c3038870932f 0x8bc1d1847711d6 0x39a117c0590226) (w 0x240a475c0030d26 0x1b842a983ed0716 0x15ec253856b0fda 0x18d44ea8641188e)) (q (w 0x1f8c62687e10c3e 0xe2e11783230fba 0xdbc2a98985075d 0x163c2b586e1083a) (w 0x18d44ea8641094e 0x1f743f187e10c3e 0x17e4191836f8a1e 0x11ec30b838b0bca))) (q (q (w 0x154445e438b845e 0x1334321438b8716 0x8fc20e8345167a 0x2bfc34683b1075e) (w 0xe2c644423f9746 0x14745168c308717 0x25e2266c4770746 0x22f6268821b034e)) (q (w 0x21ac25588ed111a 0x11dc26687ff0fce 0x164117851d0716 0xe444738a36845f) (w 0x163c53486e509aa 0x27543208aff0ad6 0x311c40d861f0c6a 0x53c23d880f0aa2)))) (q (q (q (w 0x2054398880b1022 0x84c514881d1052 0x2cb21c5c8ed0436 0x316c1cb86db0e16) (w 0xe2c1d18477102e 0x1fcc3ed88151452 0x8be02c8113045e 0x15445dd8c471009)) (q (w 0x311c38a438b8ff2 0x40462389b2899b 0x7c426682031776 0x2eec5c2890f0406) (w 0x15fc25386d4899b 0xa7414d8b830afa 0x26dc30f863513aa 0x1cec4108843109a))) (q (q (w 0xe2c5dd8113099a 0x133608081ee8717 0x1f3410181f10e72 0x21da1c5c47b0716) (w 0x265c4008bbb144e 0xe2c23b83a30226 0x1cee2558b128dcb 0x11dc37287ff10d6)) (q (w 0x4b402c822f0716 0x7945ee87a88717 0xb542f18b27062e 0xe2c19783230fb2) (w 0x205a1c5c12d00b2 0x3104407847717a2 0xe2c40a812d045e 0x1334103878a845f)))))) (q (q (q (q (q (w 0x206c372c8251352 0x11ec4078551188e 0x2bd42674829902a 0x205c255890f89a2) (w 0x53c089882908ee 0xcd419b87311022 0x1e2a414c0590fe6 0xc5c0f283a5874a)) (q (w 0x1f6c16a85e3164e 0x4b41c5822f1052 0x1ecc47c8a2c845f 0xcbc3d883a308ee) (w 0x80c386438b8f46 0x20a63cf84cd1352 0xe2c23d83230f42 0x8be02c822f0f4a))) (q (q (w 0xe2e43685631095 0x212443f82131701 0x178423b887505b6 0xb541c589dd0bca) (w 0xc8c3f58bbb10fa 0x4b430f86410b1e 0xcbc436874d1066 0x206402c88030f6a)) (q (w 0x1cec3d9412d845e 0xcc170422f8f46 0x2794320438b8062 0x311c10287988e77) (w 0x11dc424c78d0aa2 0x1e4c6418c7b0f02 0x4b435f83250f06 0x65e0cb873e930b)))) (q (q (q (w 0x1cfe09689851741 0x1b824c2c0e31341 0x154426a841d188e 0x12ac20988b4932f) (w 0x158c4078477102e 0x1f043ed82051036 0x1e943c38815064e 0x312a39fc12d0e7e)) (q (w 0x4b639f8819025a 0x25e239fc21d1331 0x133450f4979850e 0x200419187d90f7e) (w 0x268664180590f0a 0xa741a186cf1145 0x23dc4db80d301ca 0x210c3f0884d11da))) (q (q (w 0x1b3e197838b1042 0x252c0f580190e71 0x23dc10b87cd017a 0x1f9c59288ed099a) (w 0xcbc1c581131056 0x1c7c02d813883d7 0x2c9426689a901d6 0x16f202dc7ef0faa)) (q (w 0x24bc32084a30b1e 0xb8417282130bae 0x1a5c07d45bd8c2e 0xcbc45c88c89297) (w 0x1f842a8836e9193 0x232430b83230a0e 0xdbe22a832f0226 0x31343f7882d16d9))))) (q (q (q (q (w 0x313c1b783230a1e 0xdbe089845511e2 0x2e1436783231891 0x3ac5258a308d9f) (w 0x1b3c02d839b0b7a 0x1154478832f025a 0xc2c1b781eb0226 0x16e48989a100b2)) (q (w 0x223430388bd11d9 0xcbc43587e70956 0x2adc5d988c483d7 0x44c0f58c310956) (w 0x268402c830b025a 0x22bc51641eb80b6 0x1ec43d984ab11f2 0xcbc02c805b03d6))) (q (q (w 0x1774622405b9342 0x44c882e5162e 0x1c52000c38b1746 0x85c00041eb8406) (w 0x16f2000c40f0436 0xdbe1cd8a3101d6 0x8142dec1f5160d 0x2367c4cd0c0f)) (q (w 0x2bec344400195aa 0x11a434d839111ce 0xb2c075864101f6 0x417182e10bae) (w 0x128c197838b08aa 0x90a000c4af081e 0x15f43718af70436 0x18d4416c57f0c82)))) (q (q (q (w 0x4410884d0c3e 0x1154478832f170a 0x15344164001894e 0x20ec441861f0c6a) (w 0x128c253800106de 0x1154478832f16ea 0x268409686cf0226 0x23c4438400180b6)) (q (w 0x297c59e88348d9f 0xb8c10d823f06e2 0xdda11fc4af065e 0x293c32085190ad6) (w 0x175c2ed82c90596 0x11ac21b823e86e3 0xdc417280eb1746 0x129c2518455065e))) (q (q (w 0xdc610287cc847f 0x128c1b7823f108d 0xdc45f7886f13aa 0x214c367851d0c2e) (w 0x44c00087451056 0x16c4d0832f025a 0xac1e4400188aa 0xe44292423f91ca)) (q (w 0xf26075846906ef 0x13f42a1821d0812 0x16c00088288d9f 0x2dd425587ce8003) (w 0x311c5134821840a 0x2dd425588770a9a 0x21aa410c821065e 0xcbc089882117a2))))))) (q (q (q (q (q (q (w 0x8bc000805b1342 0x2122000c0590002 0x128c3c0879b06de 0x2f444ea8c7b11e2) (w 0x43bf8793182e 0x4b408989a1065e 0x2b414f4001864a 0xa0458d82e280b7)) (q (w 0x8c43ed422f84fa 0x12ac40b84cd0dca 0x1b963c389d5053f 0x20741b78c47101d) (w 0x128c25588170d9e 0x1b9440d854d13aa 0x1b3e40a80590fe6 0x2044089829f121d))) (q (q (w 0xcd419b87870e62 0x1fcc09687a50d9e 0x9da14fc00100b2 0x156418d4277843a) (w 0x185c1cd84670be6 0x311c4078277103a 0x128c255863d102e 0xa7c40d854d121e)) (q (w 0x44c3678337066a 0x1fcc3988811025a 0x440a80590f4a 0x113410d8b52853f) (w 0x189c171819d0322 0x134426785d50c4a 0xf220c8c643125e 0x8742a3840917da)))) (q (q (q (w 0x5544b7881a8793 0x1f6c2b589970462 0x187c31a83270c82 0x185c1b78a01101e) (w 0x12ac40b83c9103a 0x20440c884a3094e 0x1643f987311016 0x10ec3704155902a)) (q (w 0x2e5462983f10ad6 0x133c287861f0c6a 0x2054398880b1022 0x25f41bc84228323) (w 0x2e542be85968793 0xe54532861f0c6a 0x206c2a68c470792 0x1c3c37686df0322))) (q (q (w 0x67404586830cea 0x204408984d1099e 0xcd419b88150e62 0x64602c87f302aa) (w 0x149c45883911675 0x27a0cec21d0a8e 0x28c4082895504c2 0x1f04467880f0142)) (q (w 0x18d42be85630afe 0x185c50082311036 0x26143ed819d103a 0x12ac31e863b102e) (w 0xcd40c884a3094e 0xa7c0a78155066e 0x1fcc3d28733102a 0x4408880b0e62))))) (q (q (q (q (w 0x4a000c12d00b2 0x3ea096c1451762 0x1e7a0aac439087a 0x107c33a4191840a) (w 0xa7e2cb86e30e22 0x172c26982870a3e 0x189c171888d08b6 0x2c442eb85d50c4a)) (q (w 0x12221e4c4ab065e 0xb6c12b441f887e 0xc6212bc32f0a8e 0x80c0f88017018e) (w 0xc8c3f587d10be2 0x9cc248849a85b7 0x12460b0816500fa 0x5c0a280c9024e))) (q (q (w 0x1f4416a89a90406 0xc8c3f583250f2e 0x2c9c00b412785b6 0x1f444d482db8406) (w 0xc943cb81270bc6 0x440c83230fd6 0x4e403289388003 0x49e18384470202)) (q (w 0x134e208840f0b95 0x39c14380210e75 0x1a5c34d86910d12 0x18ee26980bd01f6) (w 0x190434d82870d11 0x18ec22785d502aa 0x147c171463b89a6 0x28b462d85cb125e)))) (q (q (q (w 0x1352367c32f0956 0x1b960d38345015a 0x172c0d3839312f1 0xf24367888d18b6) (w 0xcbc269838b0956 0xf2613e805a834f 0xd1426a828100b5 0x1b3e2578c4280b7)) (q (w 0x113c226837b11d5 0xb92388c5dd0592 0x2cfa31dc2e30c76 0x69e19784ab034e) (w 0x67c1a283c909a9 0x1b9436782e30c76 0xd744be419f865e 0x134c1c5819f034e))) (q (q (w 0x14fc4c7419f865e 0x7b426687068793 0x18ee3c08c4d03fa 0x1d1c38882070fd9) (w 0x67c16584cd1352 0x44c3c187290fba 0x7e43c5419f847a 0x31542558817099a)) (q (w 0x204408988251352 0x1cee30f87870e62 0x20863ed81f70f81 0xc9c410473b8e76) (w 0xc8c5f387d89053 0x67a41ac7f3105b 0x20d431d832303ee 0x18ee0fb87ce833f)))))) (q (q (q (q (q (w 0xcbc62c81a71862 0x67e1928835033e 0x1640cf88290e75 0x7dc3e6419f8002) (w 0x67c40a83230fce 0x34093419f8002 0x69e18382d4824f 0x1fac39dc1f70fa1)) (q (w 0x206400088298646 0x1b641cb4001833e 0x12e02588a2833f 0x177a0cfc19f13c5) (w 0x20d628b85010c66 0x8407386930006 0x21ec21c88b512fa 0x153405d84cd0e22))) (q (q (w 0x81410188850e26 0x44c192879d1352 0x69c3dd883f0eb2 0x30ba0d3c7d70fe2) (w 0x1c463ce89a9164e 0x138c3f881a70bc6 0x16440488730fae 0x207c1928001103e)) (q (w 0x7dc3eb40018002 0x2bca0d3c7bb00b3 0x31d43214849867a 0x190a457c627094e) (w 0x190245ec627094e 0x51c60c405b80b6 0x239602081229193 0x108c028867f0de9)))) (q (q (q (w 0x48c0538a9b0756 0x148a028c45309aa 0x1bd45c3467f850a 0x14aa476c67514be) (w 0x14ae19188150002 0x16b2478c9bd0ef5 0x7402848f98526 0x7c028490f8246)) (q (w 0x24e60268422803f 0x114a4aacb171591 0x170a4bcc123003a 0x216424083bd076e) (w 0x300a1dec61b186a 0x1b943208b49137a 0x172242cc4d507e2 0x2914424853d0c8a))) (q (q (w 0x216419787d90c36 0x1ca439587a10622 0x31dc2bd861f0fba 0x69426a841b115e) (w 0x1b3c02d48598ec6 0x1f8451a87ec80b7 0xac42e485650ac2 0x1354618841b10b2)) (q (w 0x18d4626857b160a 0x21663b181a50c3e 0x28d42bf8afb11d9 0x15ac10287790a9a) (w 0x1d8432086e50d9e 0x1c643af861f0c6a 0x1712457c76f0ed2 0x163c31a857b16fe))))) (q (q (q (q (w 0xa640d2861f0c82 0x198442c88af165e 0x23b2457c0010a56 0x28d42be8249014e) (w 0xfc410287790a9a 0xcfc19e876109aa 0x1c643af861f0c6a 0xcc4199876f0ed2)) (q (w 0x3f45e38422930b 0x29cc33a86990dea 0x263e1988333065e 0xbd430c861b10f1) (w 0x265c0358804932f 0x3ac10985470a9a 0x11c5f082410492 0x1ab426a83f1131e))) (q (q (w 0x18d419e8a87160a 0x1ae30f81a5065e 0x18d2120c57f0c69 0x904467898f8afa) (w 0x1aa4cbc61f16f2 0x482035c1a51546 0x15f4053897f0ffa 0x2de426a89970afe)) (q (w 0x1edc64186ad0ffb 0x1eb430f8635040a 0xcbc035879f0f4e 0x69455183310666) (w 0x1342a8824880d7 0x22bc0358984932f 0x4295866110b2 0x2d9c2bf88f080d7)))) (q (q (q (w 0x1b942c782050ef2 0x18d42bd89d50c82 0x1da438c87610c3e 0x190c207805a8ed3) (w 0x1da40d28aa30c3e 0x7dc3b0405b847a 0x177411081e08c87 0xea45ab844d0a42)) (q (w 0x4844b983ab075a 0x1abc37680fd0846 0x29cc34189910d32 0x6941988333065e) (w 0xa3a1d6c6ad15aa 0x88428e85210a7a 0xe5422685dd03c2 0x2d5c35886dd06fe))) (q (q (w 0x3f434b869b0d86 0x2e8c091812101ba 0x15b42b783ad014e 0xccc19786e10ad2) (w 0x1ab456a857b0662 0x13541f8841b16f2 0x1ab431e87fd034a 0x2a1c63b8c8315aa)) (q (w 0xccc197823d0c6a 0x2a8c30f81a50662 0x1ac02d8643034a 0x4295866110b2) (w 0x111c084846a80b7 0x78613087de80d7 0x2f2a110c0dd11c9 0xcec02d428f8062)))))))) (q (q (q (q (q (q (q (w 0xb34539405b8c6e 0x9242ef804703b6 0x113419e85110486 0x1d3442d852b149a) (w 0x280c067861f065e 0x1ddc11e89dd10fa 0xcec31b800100b6 0xa3c19f811c859b)) (q (w 0xb340d088b50d5a 0xccc198832f10b6 0x18dc000805b0eee 0x14ac3f581310676) (w 0x4c602d86370676 0x4b2166c81305c1 0x32403e85f10892 0x2c60a280b1173e))) (q (q (w 0xa741de8a2f10e9 0x12440c683450532 0x80c57d8017028a 0x18dc2bd857f0ad6) (w 0x26a42c788330e9a 0x81443e823d13ba 0xb542f182da875b 0x26a452683ad061e)) (q (w 0x2754320833b047a 0x14ac3f5861f1896 0x18dc000805b0262 0x4c602d87d10676) (w 0x1fac098873b0f69 0x16c31b833b0a56 0x3fc64382d480b7 0x80c0f8870c8263)))) (q (q (q (w 0x7f438342db8f3e 0xb6c1d6c1f703da 0xef60ff83c085b7 0x14821e0c4390831) (w 0x21da235c35f06c6 0x159446d449194d6 0x15be0fb87c68a57 0x302a357c1f70fa9)) (q (w 0x21a409b813d0206 0xe4422f413788f2 0x1da620d83c48d63 0x4f2040c0810355) (w 0x41c1d041ab837e 0x11e4032852b0272 0x14ae24c816a8273 0x4b6096862f0025))) (q (q (w 0x4b23fec4970932 0x2e7c03e83190c62 0x1c7c409c1450ffa 0x148a42cc9a90406) (w 0x91a434c44f0bb2 0x1ff40b248af809a 0x5143a348db828a 0x26a40b5816500f2)) (q (w 0x23c640982da91cb 0x1f7c0b081430c89 0x294c3a3826500f2 0x239424b84990ffa) (w 0xc943c189a9037e 0x21643ea49858e56 0x1f409648598f36 0xb6c3fe89a1973e))))) (q (q (q (q (w 0x12524d9c77f0f3e 0x26cc16d84970892 0x103c59c49b38efe 0x14c05c49b78822) (w 0x26de4db885680a7 0x274a4dec02b0719 0x16fa4e2c0130016 0x26ac19c49d38af6)) (q (w 0x26ae10287608673 0x212250fc49914a5 0x2392424c61905f6 0x1e43864a1f943e) (w 0x29ec0904a2782d6 0x258e24c8962945b 0xb6a321c6430ec5 0x285450f4a458262))) (q (q (w 0x1e0c3de81bf123e 0x8f43218301148a 0x299603281aa9497 0xbc418c80c505b5) (w 0xbe416a85e10bc6 0x1e42954a69847a 0x2a045484a7b94de 0x7742ef4a91951a)) (q (w 0x299623c8a649537 0x27a579cb1705c9 0x272085c0390216 0x1864608409d8522) (w 0x28ce3088a3295eb 0x2ef2035c61b00d5 0x182c4cc4b07838e 0x299e01a8a669333)))) (q (q (q (w 0x4c21e0c60b0781 0x196c1a9413185f6 0x22564e08894961b 0x199a02ec55d00b9) (w 0xc04482466788ee 0x1cfe307873e920b 0x2ee213bc54304ed 0xd8c57845439352)) (q (w 0xa7e208829e95e3 0x2eb21b7c60906dd 0x2b6c4764b13811e 0x199e2ae866691db) (w 0x9da482c6151209 0x18340ce42778c1a 0xf761ee8b12833b 0xb92244c43b0911))) (q (q (w 0x5ce0ba8173125e 0x5b435185d705c9 0x5d660583c482db 0x1c02084c10903dd) (w 0x2c6c4cd41ef90c2 0xbe461e47018c12 0x5ac03c87a89627 0x2c6e2bf85149633)) (q (w 0xc7e28e823d063d 0xc7c590c6430ebd 0x1e245178794964b 0x26a446d81ea965b) (w 0x236c16d41eb8fa6 0x2ce63bf81bf0f3e 0x4e42b780f90921 0x16c28e8b3912da)))))) (q (q (q (q (q (w 0xc7c1928bbb0bfa 0x14fc42640f9964a 0x70c2c641398a8a 0x22cc43289090ed6) (w 0x26a416a85e30406 0x16c192875d0ec2 0x1dec30c8b910bfa 0x80c46d871e863f)) (q (w 0x1f543cd89a9037e 0x4dc448878c8923 0x10e416a85e31212 0x17f402d87810f2a) (w 0x11e431c844c826f 0x8320d5c0230356 0x1f3c21c81ab144a 0x1dc439a41ab8c32))) (q (q (w 0x236c61082030dfe 0xb542f181ab1352 0x8f402d8137037e 0x2dbc2fe86191722) (w 0xc942fe805b0922 0x1e640df81ea826f 0xc942fe805b026e 0x1ee209bcbbb063e)) (q (w 0x30f459c41ab8d5e 0x285448f8c1883d7 0x12e022804a863f 0x124624b84990015) (w 0xb823b8c02b06c9 0x1c0607a870115a6 0x2246213858b1585 0x266a22ec43f08b9)))) (q (q (q (w 0x267a512c0f516b6 0x7dc187499f872a 0x276c4d48b189587 0x22424edc785037e) (w 0x1d843ae831f137a 0x3e409b8a4495a7 0xcbc5698b1985f6 0xbec4714b25859e)) (q (w 0x2c943b987cd0f26 0x276c3df48e3864a 0xc94471876513b7 0x6fc47248e3865e) (w 0x30da592c7bd0f06 0x1bee54386d50df6 0xc8c592c3251649 0xcec4718b9b1673))) (q (q (w 0x2e7c1c2876a91c7 0xc7c4d4807d1122 0x2cee19287610eba 0x14fc5f78b1310e1) (w 0xb3c1978b189627 0x276e19789da9633 0x276c17d8b191901 0x2ce44718b3b064a)) (q (w 0x4da471c8e31676 0x4de16782fb01f2 0xcec000805b0ee5 0x1d824edc5fd0c6e) (w 0xc943ae8499063e 0x6aa58cc9db11c6 0xc9407c81ab83d6 0xcbc16782fb026e))))) (q (q (q (q (w 0x26120f5c9db1632 0x31341918b399496 0x2c644ed81eb064a 0x1efc50a8a6e83d7) (w 0xc943c284970932 0x238c0f58b3b865e 0x21244e841eb93b6 0x292c52285e10bc6)) (q (w 0xbec589832505aa 0x21bc58c89db059e 0x322419781eb0ffe 0xf6a0f5c33b03d6) (w 0x2e7c56983851222 0xc7c03e84991122 0xc7e3ae87611352 0xe1600680050ed5))) (q (q (w 0xc7e192831f13b5 0xb5c09b82fb0355 0xb5c4ed82fb01f2 0x313207cc325063e) (w 0xc7c4ed80f91672 0x1daa07cc323064a 0x178c4d48203164e 0x1d8c3b0875d05aa)) (q (w 0x8f41878323064a 0x21437141378676 0xc8c59041ab8df6 0x236c2314137826e) (w 0x6fc3df87d91352 0xc7e19287850646 0xd12424c5fd04ad 0x2bdc37186a70102)))) (q (q (q (w 0x134c25884b30ce2 0x17f432081ab0103 0xdcc2b88ae315aa 0x187c320824113aa) (w 0x12440b541ab8bfa 0x236c28586ff00f2 0x1f1c42781bf1352 0x15a450944918f1a)) (q (w 0x1f3c24b84990102 0x1f540df836f00c6 0x11e425184cb0f02 0x9044c780808d4f) (w 0x21244ea861f0c82 0x132c2fe84d30716 0x142c613806291c7 0xdbc4718795037e))) (q (q (w 0x8f4353898510b2 0x19044ea84a30482 0x6ac24884790c3e 0x134c1c588490646) (w 0x18e26585fd0a9a 0x20ec1b7897d105d 0x124423c806306ba 0x132c4ea84a30356)) (q (w 0x1534269838b1092 0x276c192831f0bfa 0x20b43d14063826e 0xc7e0f580f900c6) (w 0x1f82269c9b30f41 0xdb446c456f8ade 0x15bc2b28065163e 0x1a9e1918a6b09a6))))))) (q (q (q (q (q (q (w 0xc1c53281f70f01 0xdbc2858b88905b 0x1fbc04084970932 0x1f743c187bd164a) (w 0x2c7c1b68571105a 0x134c23c856500ca 0x128c35381ab0922 0x132c4ea86410482)) (q (w 0x206191861f0bfa 0x125c24c850b14a5 0x1e0c3de8b250fde 0x289a0d5c323105a) (w 0x6fc4d488c711b6 0x1e7c3dc877f0a16 0x14fc2a584910356 0x4dc4ed83250102))) (q (q (w 0xc7c0f580f900c6 0x1fbc1cd87e880c7 0x125c24c8c148103 0x236c38a807902d6) (w 0x6fc3e989a90a16 0x276c3bc83250f32 0x3e440282571106 0x18c2fe875110be)) (q (w 0xc8c46e87ec81f3 0x18e03180f90f6e 0x236c07cc2030e71 0x1f345f987e71352) (w 0xc943c981bf0676 0x18e03189db0ee6 0x4de19d89ab1735 0x7fc0c841ab80c6)))) (q (q (q (w 0x3bc0ed8a9a8323 0x88409087cf0872 0xc3c14e83430212 0x265c1228afb0e0e) (w 0x190410481f51776 0x8f42fe833b0226 0x187c3e487c30f02 0x3be0268551040a)) (q (w 0x1f1c077833d132d 0x128450940ef840a 0x1c1c59385ef0c5e 0x17dc0fa891f0412) (w 0xc9407782050f02 0x22d425a40ef8322 0x68454686890dfa 0x187c543805b0996))) (q (q (w 0x81c3a341918bfa 0x1e0c4d4881303d7 0x3bc626805b0646 0x642077c3250bfa) (w 0x17f430f89d5171e 0x51c32281e084af 0x23940b481b310c2 0xadc43241e18e56)) (q (w 0x294c31782650fbe 0x1e40f084970932 0x1e0c39589a9041e 0x17f411e805b0646) (w 0x1d1a0f0cc4d01de 0x1e0c4d481f91026 0x16c4898323189a 0x78619281e10bfa))))) (q (q (q (q (w 0xa742c88a2f1711 0xbac121885908e2 0x27c14b82130466 0x9e4187807315f6) (w 0x178c2f4831305aa 0x2754251823d0676 0x17f430f86410b1e 0x7bc3fb42eb8286)) (q (w 0xbac18b81ef84c2 0x19141b483db07ce 0x50c101835b06ce 0x1462175c9a9028a) (w 0x92218fcae315e2 0x1cd45178047053a 0xf142be847315f6 0xdcc37f8a4d085a))) (q (q (w 0xbac01b831f06da 0x2754543805b0226 0xd9c06e80cf0c82 0x1c54120854d06b6) (w 0x5144d481e10406 0x1b442fe861f01de 0x26a40f081450406 0xf1427685c486df)) (q (w 0xc7c1b986ff085a 0x1c5414c854d0482 0x19c551834506ce 0x1cc0c6812d071e) (w 0x5a420b816500fa 0x3bc02d811306de 0x163c543823d1352 0x33c2fe861f0c82)))) (q (q (q (w 0x115c0b4436f81ba 0xdbe1b781470c62 0xe32175c14705d5 0xfac5da88910ab2) (w 0x90428582eb08af 0x80c38a871f0a9a 0x26a402d8147028a 0x17f430f86410b1e)) (q (w 0x1fdc322827885d7 0x12460b381c30366 0x14c453085590dfd 0x9cc1b3831d0bd2) (w 0x105c4d4836b0922 0x1c5438f850b08ae 0x115e4d084171352 0x21641b3803b0a75))) (q (q (w 0x17cc2f6844906d2 0xbac20b8457092a 0x163c1b78a7704ae 0x44c4ea86410946) (w 0x78407785fd00b6 0x5a212bc61f1352 0x612175c31504e6 0x10b41e282f508e6)) (q (w 0x265c12186ff0426 0xc5c03985e900ce 0xd9432281ef04f2 0xd9c0a1823d0226) (w 0x7be4d482eb028a 0x18641b688d90e3d 0xec1f582f51122 0x153450a81ef0072)))))) (q (q (q (q (q (w 0x51410187150f52 0xcbc19e891f05d6 0x3bc2fe805b04ae 0xb6a0f7c9a903c2) (w 0x7840f782eb028a 0x90c10c871e83df 0x276421683c70ab2 0xfc02680470dfe)) (q (w 0xcfc59d88fb1582 0x16c1998331067a 0x153435d83670d5a 0x95e2fe80ef0e2a) (w 0x13940b08a7f0789 0x2aa414c85c509d6 0x2bec37f8191085a 0x19042c7831f06e6))) (q (q (w 0x1aec120825713aa 0x1b441b387150a9a 0x26a40778113071e 0x1ab402d87fd0932) (w 0x17f430f8a87047a 0x25d212bc1e10406 0x191413c87f70866 0x125c19e8a1507d6)) (q (w 0x17f402d87fd0932 0x11a401f89e885d7 0x28bc2728735078a 0xa6414e83430b8a) (w 0x1bfc0c8842d1552 0x163c18f837315f6 0xbac4ea86410946 0x153435d82410afa)))) (q (q (q (w 0xe3c36883670e2a 0x56c0ae81430406 0x187c5268a8704ae 0x12644d481e101de) (w 0x1ab456a805b0ffa 0x7bc3fe82db0bfa 0x2fec2fe81e100b6 0x95e0f8871683df)) (q (w 0x1e42175c62f1761 0x782175c2eb13ee 0x9cc18a436f8406 0x47445a828e871f) (w 0xcbc1998331067e 0x76c33641a18342 0x112c02385df14e6 0xcf40d082490486))) (q (q (w 0x9042a686bb063e 0x10220d0c5fd0c3e 0x1ac3cd87851196 0x2cb42ac84e5088e) (w 0xa6414e84d90b8a 0x163c57d81911552 0x6844ea86410946 0x1e3431a857d0a22)) (q (w 0xc7c1b68373080e 0xdbc12b80bb071e 0x78402d82eb084e 0x90438e87890f1e) (w 0x1e642a686bb0c3e 0x1aa0c8c5fd01de 0x275459684a308e6 0x228419e829d0afa))))) (q (q (q (q (w 0x30e4109879b0486 0x17a416a830f05ea 0x17f419d83170bc6 0x9ec2a6823d0e3a) (w 0x251c03b809f04c2 0x6bc23442eb801a 0x13ac27285590172 0x2bec24f85c3165a)) (q (w 0x275432084a30b1e 0x18d42be85110342 0x27c3c880a1080e 0xbac13c826104ca) (w 0xdb41b9878d085a 0x5240a5831f0c8a 0x95c00680bb018a 0x153435d819106de))) (q (q (w 0x1e3c0f0805b0226 0x1e64120871d0f12 0x17f40f7861f01de 0x6440fb877e8323) (w 0x6465fd81ef03c2 0x6be10681e50629 0x125c24c89bb1425 0x8f40d7416982d2)) (q (w 0x9c0b441af81de 0x9e2fe805b035e 0x96412884270b85 0x178c31782d51426) (w 0x7b418a83190dae 0x5a63cf82db1082 0x16a0d7c63908a5 0x17f401381e102d2)))) (q (q (q (w 0xc5a013cbfb0322 0x18bc383816984d6 0x1bc5e9809e83df 0x284c31781ef000a) (w 0x6bc067831e83df 0xbd40c284650c72 0x19c187854d0d76 0xb540f682db03c6)) (q (w 0x44c18b85e30bd2 0x2a1c0f0805b0676 0x3bc3e982410e4a 0x99c38385fd0c3e) (w 0x1d403d87070012 0x5640f784270802 0x51c2fe805b02ba 0x5a2033c1450286))) (q (q (w 0x29a43cf415d8c5e 0x29cc33685010342 0x2a1c0f0805b1676 0x3bc3e987c30e4a) (w 0x5a630f85fd0d5a 0x2e454882991551 0xc7c31c805715f6 0x9043928a870a9a)) (q (w 0x275405080190fa6 0x15e2fe861f0c82 0x15c3cf82ab00a9 0x28421986ad02d2) (w 0x9a4430809f02d6 0x3bc2fe805b062e 0x64002862f0ad2 0x5140a1815d0e0e))))))))) (q (q (q (q (q (q (q (q (w 0x144431a401980ce 0xc7c34380558bbe 0x4740678a030006 0x1aec16b82f501d6) (w 0xb6c0f1830f0a9a 0x178c2f482d503da 0xb3c19d8113062e 0x187c1208a8703c2)) (q (w 0x218413381d90bfa 0x5142fe805b001e 0x3bc3e987c30e4a 0x16ec2034057831a) (w 0x16c213861f0056 0x5ac02b87070bfa 0x19c00c8a130932 0x17f40a2814700b6))) (q (q (w 0x6443c08191004e 0x187c5434019864a 0x15e47287bc804f 0x18b4033c6591231) (w 0x1f5c3e887cf01df 0x5a612f80e882bb 0xb9a0c8c6230911 0xaf20d0c5cd03ba)) (q (w 0x12642a141dd8aee 0x22043eb879d175e 0x786316862f0c62 0x7be4178749119d) (w 0x193c03784db02d5 0x258c086406f94aa 0x2e22128c803021b 0x219403980670a56)))) (q (q (q (w 0xc5c1328251142e 0x78448f83190286 0x95e101801684a3 0x2c9c0ae892504a2) (w 0x1bc383425183c2 0x27ec4c5809f03ba 0x1f443df8a170c2a 0xc640a18b27062e)) (q (w 0x200c53d87a880df 0x168432c864e83bb 0x24044fd82f90252 0x48c02187c68253) (w 0x13c43368b5708e6 0x284214866f1322 0x3c0ec8499013e 0xa4c2bb86d71426))) (q (q (w 0x1f3c30984bf0cae 0x10e55187d10f86 0x2494132810d04ad 0x4fc18b80c30086) (w 0x50c593891f05ae 0x1b5c37c40438632 0x19b4050866e821b 0x4340ec82670012)) (q (w 0x128c061811d01ba 0x1f4439287c3156e 0x3d418c813f062e 0xaae31185de84b3) (w 0x19b458b84b70342 0x1a2433789910dfa 0x27c4b183ea857b 0xd7c06e82bd0142))))) (q (q (q (q (w 0x30c62b845f023a 0x247c09f8019156e 0x10e422a83190286 0x984132860f01ea) (w 0xcac196804304b2 0x249412b8317067e 0xcac19f804304b2 0x2182021cb27065a)) (q (w 0x195c14986d7001e 0x1f443e78613097e 0x2464276846884b3 0x1401e8735097e) (w 0x2494130825710c2 0x966593831704b2 0x4340078267013d 0x1f440e18ab70946))) (q (q (w 0x19cc12c8143062e 0x11c16d42eb8632 0x47409080dd057a 0x2adc01687370186) (w 0xcac09f833f10c2 0x98421c8b27065a 0x3d430782eb062e 0x6416b867304b2)) (q (w 0x95c18c80430226 0x96407a82eb124a 0xb5c3398b270086 0x1c5a021c1130632) (w 0x9663c089250406 0x482175c3250086 0x12dc57182bd003a 0x28434486fd156e)))) (q (q (q (w 0x3405d8149013e 0x211421c80f505d6 0x1e5c13080670f2a 0x10c3c4871d0f02) (w 0x6416b832b065a 0xc5c18c8325067e 0xa44430806e8087 0x57422a818513f6)) (q (w 0xc5c18c87bf142e 0x1cbc43081dc80df 0x285c430825082bb 0x30542a6824283bb) (w 0x8140b58499118e 0x24044fd82f90426 0x1cc0ee8455030a 0x57450b886510c2))) (q (q (w 0x1bc492826504c2 0xc6419280190226 0x776593891f062e 0x7743e8892504ad) (w 0x61409441dd964e 0x1e143cb861500ce 0xcf4089804303ba 0x10e18b8319064a)) (q (w 0x247c5d7886112c5 0x1f5c3ce826504c2 0xc5c021875b1102 0xf6a021c3250032) (w 0x98418a81450406 0x1e745d788611352 0x7843ad88810fae 0x10c316862f0c62)))))) (q (q (q (q (q (w 0x2d7a021c3250032 0x4a632b80678946 0x178416a81fd061d 0xa4c383812903bb) (w 0xc5c19d811304ce 0x1b120f0c2d7164e 0x26445ab80c312f2 0x3c0ec809f0142)) (q (w 0x195a128c7c30e4a 0x1c1c26884a303ba 0xcb40f082510dae 0xcec08982d70656) (w 0x4fc18b8043067e 0x77618c8143164e 0xa4c0f0c06714a9 0x1b5c0f04251862e))) (q (q (w 0x24e426a41e1862e 0x4745ab86ef0242 0x3ac1f682f90f3e 0x9ac4c5801507c6) (w 0x2840f081d903d2 0x285c30a8251013e 0x1c943e181dd0f7e 0x10c19f80190226)) (q (w 0xc640a1891f062e 0x1c5413b82da83bb 0x1684101871f040a 0x249459386570b1e) (w 0xaf656182d483d3 0x134425181e90bc2 0xcfc19d811305ae 0xf1a175c1dd0086)))) (q (q (q (w 0x1bfc52a86510b6e 0x2b04268804d0946 0x2cc05b82db0a9a 0xd94039849b02d6) (w 0x1c5450b886507b6 0x247c26587a906ce 0x80c1028925164e 0x185423143338032)) (q (w 0x77449282eb0666 0x10c19f833d164e 0x966192825883bb 0x108c20383a30719) (w 0x106c32b86510b62 0x1bd426884d50946 0xfb403b80a10cea 0x52c4a38205013e))) (q (q (w 0x964003800d0292 0x127438e8319067e 0x1e0413080430996 0xcac18b832503ba) (w 0xfc3b44007865a 0x117c09084d518d2 0x10e407a897d06da 0x18443ca847d0742)) (q (w 0x44c00385fb0c26 0x10c2658325067e 0x7dc635400783ba 0x16841018717018a) (w 0x185426884a314aa 0x1e0449280070f0a 0x10c192833f03ba 0x1c443eb40078632))))) (q (q (q (q (w 0x1e1928019000e 0x10e430086b10789 0x424428887b08fa 0x7dc3dd830f130e) (w 0xff40c081d50166 0x584075888507ee 0xb5449382050162 0x1f41018713028a)) (q (w 0x1f5c3ce8baf1352 0x178c316862f0c62 0xc9402184cb000e 0x6419d8113067a) (w 0x27c24c8c2c800f 0x99c135801510c2 0x2c624988d08087 0x215a059c6011681))) (q (q (w 0x103420780b301de 0x2a5a077c01910ce 0x3bc0a5c85b034a 0x2d0442b4007800e) (w 0x7ba0eac40d01df 0x6842ef41dd90ae 0x218450f41a1962e 0x9660b78aae83df)) (q (w 0xf72175c40f03a9 0xcb652987470856 0x21944d48147028a 0x20f418c8783142a) (w 0x1c3958325189a 0x2c9c1ee80168667 0x10ac3a789a90ba2 0xc8c199436f80ea)))) (q (q (q (w 0x61c24984c48667 0x26d43168332871b 0x1e00c833b000e 0x13ca199c4991575) (w 0x2a621c7cab508fe 0x21943ea4401964e 0x183c51244178eae 0x11c4470839e8853)) (q (w 0x11961cb89e288af 0x122644185f70fdd 0x12463bf88f10f3d 0x26a459381f90e8d) (w 0x140078706892b 0xa4c32b449f801a 0x2c9c1d644b5862e 0x1be16b806e875b))) (q (q (w 0x132c19d82d5061e 0xb5225bc0190226 0xe401d89fb061e 0x1022269c33b0226) (w 0x2e24537885901ea 0xf9c30986150c22 0x134c1f28a9907b6 0x26a410188130922)) (q (w 0x53c00383ad096e 0x79436b812887cf 0x2d72094c7d1107a 0xd1406e893504fa) (w 0xd7c44682e105ca 0x10a40a589730242 0x2a8c3e787bf01ea 0x4a42fd86130c2a))))))) (q (q (q (q (q (q (w 0x4a600387d1034a 0xb541878a170801 0x6419d811303ee 0x52e09482031352) (w 0x4a40a586150579 0x4a619d811307ce 0x1cac130826503dd 0x4a4626891f062e)) (q (w 0x7be48784528297 0xaf609484951899 0xfbc211804d15bd 0x255422686ef1322) (w 0x88426a829b166a 0x1f643018b49151e 0x1f743f187290226 0xcb2187c007034a))) (q (q (w 0x285445f8b27123e 0xc3c484883d1166 0x1fac15e89130622 0x4a462689a90296) (w 0x1f3a094c33b0226 0x52e25184bf0546 0xc5a086c10d062d 0x10a15ec5e11716)) (q (w 0x240478317123e 0x52c25a8861021a 0x127c09485e10f7e 0x43c25f82bc8013) (w 0x24044598b270dce 0x1784089800905f2 0x2c5c37740438252 0x10e0fb8042811f)))) (q (q (q (w 0x43624c849707d5 0x64089806f0011 0x19644f640098996 0x226c2be89bf0322) (w 0x175c1648a4f0482 0x30c35d8a8f1592 0x1c5437b835b0a9a 0x180c10182db0da2)) (q (w 0x4fc130826502ba 0x1c18c8317123e 0x26a426585f70bc2 0x1684327406f9026) (w 0x12fc26d80c38672 0x5ac52b89a90226 0x242450b88611132 0x64021800900de))) (q (q (w 0xaf2004c1290bc2 0xc5c0f287d100ce 0x7a2021c0090252 0x1d2a033cb5f0946) (w 0x179c2f0803d08e2 0x95c033846280df 0x10c2f089a9164e 0x108a021c0090252)) (q (w 0xc7c26a86ef06e6 0xfb435d80cf16ae 0x2840758015023a 0x15340ec898b04d6) (w 0x1f4c0f0879f013e 0x94439287c30f92 0xeb40d288b3107a 0xdbc57440678fa2))))) (q (q (q (q (w 0x168416989d0821f 0x43a09fc5e114aa 0x219450a88b316be 0x19c0fb813f0946) (w 0x285c2f085f7123e 0x4a400480430032 0x26a459381ea8013 0x4a40048c4d0bf2)) (q (w 0x1c5478ac88013 0x2619180088087 0x1b52033caff051d 0x1a0c28b84a90afa) (w 0x1bbc37683790cda 0x280c580844d0de2 0xa6c3568b5f009a 0xa6c49082cc821f))) (q (q (w 0xba2094ca8f068a 0x4a40c983431146 0x1aec02182cb0592 0x81454787990a9a) (w 0x1e3c3c480070efe 0x1e0c0fb87850c06 0x30a09fc3250f02 0x249430a86591232)) (q (w 0xc943c081f70226 0x80c06287168187 0x128c52a85a118d6 0x7dc061879716be) (w 0x4fc30a8319124a 0x1afc19287830f02 0x26316833b0012 0x30e4d48813185d)))) (q (q (q (w 0x4fe00c8009034d 0x88409482c90085 0x30c44081a5027e 0x219c0038809091e) (w 0x2400c87d7107e 0x2d5c3778b008087 0x18d428b8b0b0baa 0x2441f87591412)) (q (w 0x482094c54d0032 0x2a445a7810f00ce 0xa6c094857d0afe 0x2cbc54786ad16be) (w 0x7dc3dd854d0d76 0x22040d28205110a 0x1f5c02182d70186 0x20fc4338759000e))) (q (q (w 0x6462e80190012 0x2419d89b50012 0x8b45ff40078032 0x662c385c88013) (w 0x10e2088bdb0b31 0x18041c985450a49 0x30e0f182ee80cf 0x43e10481f506d1)) (q (w 0xe1a094c5a10a75 0x1844094413f8072 0x52e06c8ac48253 0x9e20aec91712c9) (w 0x251a0c9c2651062 0x178c48441a7923e 0x7a6310898e83c3 0xca20f5cc070001)))))) (q (q (q (q (q (w 0xa245ce42518d82 0x874204827705ce 0xa3e0c3831884d7 0x163c2d082771039) (w 0xb362a488ae857b 0x1b62174c0dd13c1 0x299c1cb804716b2 0x85c10e821b02f6)) (q (w 0x117c15182e71336 0x294217cc0f50872 0x16845c9430f8722 0x270430087e8865b) (w 0x1ccc191872a8673 0xb8c0bb80fa8687 0x40423640fb85ce 0x1344d8436f888e))) (q (q (w 0x1e40a2878a870f 0xeb64d4816b02ca 0x98441e43e797ea 0xf9c0df89c70002) (w 0xf9e4e087c10e66 0xf9c3b389811029 0xeb61d6882487cf 0x10061208373063d)) (q (w 0x11c26a80ad0491 0x65426844098346 0x1052231c8ed14be 0x1004204846315f6) (w 0x153435d824103d2 0x1d9c35682051036 0x207c2fe861f0002 0x1f6c39888111016)))) (q (q (q (w 0x105640a84cb07ce 0x2a04378811b1539 0x92410a889d0cda 0x85620486ad0486) (w 0x46c54088b516c9 0x1bba231c4cf09aa 0x914231842304a2 0x1024042821504fa)) (q (w 0x1bcc0ca8a9c842b 0x124635b86bd0d06 0x118e26a819508c5 0x2a04341811b153d) (w 0x118c2118a710dda 0x85424882a10492 0x206a10ac54d0812 0x1d9c10a8463840a))) (q (q (w 0x53c39888111016 0x18dc1f387db102a 0xb043524215882a 0x2a445181a9048a) (w 0x106c26784d502e2 0x204440582bd0b86 0x275c40b44958532 0x14d444e83910736)) (q (w 0x255c1098217103a 0x180c15e84950486 0x1e2c05d81310fe6 0x1cc4408880b1352) (w 0x80c0898415029e 0x81440d854d0af6 0xaf61f387db101e 0x166405282c10e15))))) (q (q (q (q (w 0x8744ab8afb048a 0x30c3c542c184ee 0x125617d86150262 0xaf42ac82c11039) (w 0x153410184950fe6 0x85408982051036 0x105431b83e70fb6 0x62c4b84215901e)) (q (w 0x153440a837b0317 0xaf42bf8214857b 0xf9c3ed84630afa 0xf9c10287da842b) (w 0xaf42b1881a857b 0x8c210ac815042a 0x1d0c0f58231983a 0x8543e041eb8bee))) (q (q (w 0x206c2a6889e842b 0x1ab422680dd0462 0x175431086231412 0x1d9c526881f0c6a) (w 0x1f6c39888111016 0x8c610a881507ce 0x188c226837917c9 0x202c31a85d50c42)) (q (w 0x8541f3814f1022 0x7ac40d4215902a 0x1f6c2658231042a 0x161c00541eb87ce) (w 0x25945ec42158b06 0x9e410782610626 0x18c43178b4300fa 0x1e6c5eb82b51352)))) (q (q (q (w 0x1d5c2bd87d5064e 0x187431a4231859e 0x20c2118c23d0462 0xa40f381670626) (w 0x6f44c0877a857b 0x2f5c1918757057a 0x18c43178b4300fa 0x21c4193879b0faa)) (q (w 0x18c43178b42857b 0x59e0ae81668583 0xf9e10181f10e3d 0x10560fe81ed0e3d) (w 0x2452231c1fd0e3d 0xc9440e449585f6 0x12541f387d48953 0x1256003887087cf))) (q (q (w 0x18c3bd82fb1775 0x207424a8887103a 0x125430a83e6892b 0x207443880070ef6) (w 0x274224acaa107cf 0x2924061871f03fa 0xbdc30d84950bc6 0x178455041fd87ce)) (q (w 0x12561f382f713a2 0xbb41f180ff0829 0x12541f3831905ee 0x61407f8462882b) (w 0x89455085e105e2 0xbdc18c8495082a 0x2a820fec3e703fa 0x7f61f381fd0bc6)))))))) (q (q (q (q (q (w 0x896137828b04d9 0x21fa136c37b0cd9 0xad43ea43e78cbe 0x122416a4415869e) (w 0xab41a84463859e 0x1256309864e855b 0x2cd413f84910541 0xa641a883e714da)) (q (w 0x279c4b8824306f2 0x36455c811d12ce 0xcec431883b0eaa 0x153435d8415031a) (w 0x21c43dc81fd100e 0xb540f0896487cf 0x10543ab83e70f36 0x7a452f43e78faa))) (q (q (w 0x20ec3aa865b110e 0x306c0f08b7a8923 0x1d5c3ea83e70ef6 0x2b821f3c6af082a) (w 0x1a0c33284b9066a 0xfbc1bf86d30d16 0xeac05380f1003a 0x2a044d284d1132a)) (q (w 0x364091811d08a6 0xf9c231401d8c06 0x105613e868c87cf 0x221a231c6e30c81) (w 0x12d630e861f1786 0x47225bc62d1785 0x2f7a25cc0f1031e 0x5c444541998332)))) (q (q (q (w 0x5c6078811d04b2 0x213c0268b710241 0xc143bd83030f72 0x3643cd425987ce) (w 0xd540c681c50246 0x96416f82470532 0x1dec42788b9009a 0x197c18187b9060a)) (q (w 0x9661f381fd100e 0x63416fca0d0fa9 0x22ea269c0d90246 0x197c1aa84f70982) (w 0xdfa26cc473085a 0xfcc46786c303d2 0x2ae42298a811562 0x8843cd80d9149a))) (q (q (w 0xe8c26c818d038a 0x20ec3ab875504b2 0x1ee4182877b10c6 0xcdc19a83e70606) (w 0x7f440384b7110e 0x134c438425990e2 0x17121bfc84f009a 0x1e6c1bf842d17f6)) (q (w 0x1dec16f8347038a 0x197c18187b9060a 0x12d412c86410b1e 0x221c0fe88070c06) (w 0x21c212cc3e7096e 0xb0419984a3156e 0xd5445d81430632 0x3d432f8757038a))))) (q (q (q (q (w 0xc143bd825910f2 0xb7e1f381fd100e 0xb7c3cd8a7910e1 0xc143bd825910f2) (w 0x9d43ea425987ce 0x15ec5268887107a 0xb9c047842284eb 0x48406588a3009a)) (q (w 0x3d456284ad0332 0x18b4328861310f2 0x2c74431883b0eaa 0x73a047c4a30336) (w 0x17142d680910132 0x2463ea82b506aa 0x2d2c26a841b011e 0xc0c3dc879b0336))) (q (q (w 0xc143bd825910fe 0x7f440383e70c06 0x23e1f683df04ea 0xad413c88f90b89) (w 0xf7c20d87d500fa 0x21fc5b884d48197 0x23c13a80cb04b2 0xa4c4f986528197)) (q (w 0x1f1441e818d12ca 0x21fc3ab808f0196 0x50c45d408f84b2 0x23c16087570632) (w 0x2f4c4b283548197 0x32c04782c10eae 0x32c48f8b428197 0x18dc04840cb811e)))) (q (w 0x1dec0cd84d50836 0x21c2048c87f0f36 0x221c328861314fa 0xb045a584a30122) (w 0x24643f877b0f36 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1144037463540572278),(1,14794586003383372529668),(3,5704785945),(4,1148544911861538985),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1008895386771816544),(12,9445777926760882086064),(14,136129065402321976787519673158081850843142),(15,240186059840861427951269478413),(18,125358017388681),(19,8523792463),(20,121501739647029),(33,38085258972452033805811718),(36,3837359656632313913361),(37,1582208708279871308746537518120969),(39,9740205143287027277828),(40,29319587252308867069149188),(41,62870636594534725597626501),(42,4501537034272001007666),(43,990890884806713396),(44,139650124816510),(45,1008876143438897217),(46,69823436044571310682349701),(49,125352848924696),(51,463924643527991334),(52,70125077104573321095487640),(53,999917878961954963),(55,1103503964563890262),(63,106115086336028),(64,7416487432919978786868),(69,14942214005766452543494),(71,9445768906366480982118),(72,42540083093209229612387872769815281766),(73,100067236446375),(77,55617339742085306919870537),(78,100067035119783),(79,95668115996806),(88,122606016749714),(89,51682885673030),(95,9371972879435638153289),(97,135252279746723),(101,9445768899768605712486),(102,3556974611),(116,454891052973998115),(119,7895737939986469216326),(124,815246651182694484),(125,688330328327437770552456183826),(126,10256777044239291965458),(132,118209782194323),(133,968374536876777616),(134,1053966022695166087),(135,1031440325292474502),(136,117659959255191),(147,67103352950425198752112787),(148,1148544913740710054),(149,140200685994144),(150,981896880563921043),(152,100617461899411),(155,125904282460184),(156,125357748199527),(159,118759605084295),(165,3579060210200169652249),(170,10256772556582583205911),(174,7121222423708645408902),(175,140754603131115),(179,66498041301226114029551750),(180,90068884725924553182986275),(182,4686004453566807547935),(184,391843406231576596),(185,4686004453566807531547),(186,534852968530387177594783252633),(194,117658147291287),(197,57181383336004),(200,51683154108442),(201,71335294196267611172470918),(203,123616244075262640916799494),(206,67103352950386161659338793),(207,118479084213250051027828758),(208,65300800039084272446061023127299735556),(211,112161797152915),(213,83571407069208),(214,1947304459941199242945950717706246),(215,1026930677746671636),(232,1008911880453062808),(234,963835197752254543),(235,140204243271899),(238,529870376669163829950157144080),(240,16443105453),(243,53199119357142800555049013),(244,876645),(245,864777446627999785),(247,3579051178260359749652),(254,126456119599206),(261,4686004472810408919062),(264,463910897484898312),(266,130307497607301),(272,382828510462550021),(273,2068969203979851894350259825983492),(274,128654740119714),(277,8781690607368437842089),(279,4686004453566807679023),(280,9261301478267661230121),(282,819750800968704162),(283,1035923583082487970),(284,1035927981128999074),(285,126456052408487),(287,8560316189677018726536),(288,8188108877),(294,828762948092739721),(295,3837377677628564643910),(296,216058330251292),(299,8264956591673061818464),(300,1035951622306832486),(309,160630393045845194110829033518820856348681),(310,982954919705794484847643869190),(314,15906685030),(315,495452590638030889),(327,16779042975),(335,18445188629502782599727253331441336326),(337,423386199433338905),(340,8560158545546373832840),(341,531478638207057970),(342,140750441873583),(348,869292046204256390),(350,138004145160245),(352,138004145995878),(354,14647012061241271173124),(355,140200686059696),(358,3800358068347996520473),(360,46732801359897),(365,12147900456),(368,34088551759894),(372,46734143332357),(373,117655663714383),(380,19607877717934596599143690807701348358),(391,7969930299079091871753),(397,74357498236005667501949096),(399,2109620688360261072103368692908036),(400,134702523932838),(406,140754603131111),(412,14362771575),(417,12886376583),(421,1582206226354241226135316910358532),(428,1153027619828375712),(429,89070240825411),(434,887298196832829572),(435,109412279795844),(436,950348591616016516),(437,1022406185653944452),(439,9076770979995400216723),(440,15369412692),(443,7342335623273948921894),(446,11953868503918762827780),(448,11953940565911115702276),(450,89070643503128),(451,3136275284443231682585),(452,125358017413317),(453,4161200135),(454,123160269340827),(455,77379554490089514397335704),(458,179226167279687),(459,179227241021511),(460,179227241136199),(462,14362935495),(463,15436677319),(464,15436792007),(466,864790645130281024),(470,8117432171532124684341),(476,10469670977),(478,125906229280808),(479,120957017776285),(480,463922444504834121),(484,531485236082286662),(491,14942340130748496445506),(492,46734747377693),(493,923326993851793540),(494,75565538494782029436166277),(496,869295345208893593),(497,828762947891454104),(498,986377388634980484),(499,1035934029516808294),(501,128657491853447),(508,1153052362061488304),(512,2474711493702188393901565277159428),(516,468427690312146961),(521,53332622417941),(522,30830781559936236193562640),(523,1126026361217089638),(524,4353895523839958990921),(527,549490837693325338),(529,1513254010118275088),(532,391851654649405465),(538,1008921229187940496),(544,531472589483319315),(545,11602029752402043787644045980056605914803732529156),(555,74357535124988017411506326),(558,531476439183843350),(561,21103969179243074555250347985013817390),(562,98531808189608669645176854),(564,999917878962077846),(565,531485236149411907),(567,1013420427614150680),(579,1270067323734286354),(580,1103508359388889140),(583,17047142519),(584,42706114796674948800468473119406145552),(586,1153061709118554327),(590,15034196124),(591,1409159),(592,1099004218328064201),(596,126456722931741),(604,247715023881969684),(610,1008928926708973726),(611,1144037465621479582),(612,1144036915530088606),(614,118208037331091),(625,139650862661685),(627,633895425966095133300089233584),(628,87421711753356),(645,15772475565),(649,46732935602201),(651,59380608049187),(660,128106528039079),(663,1153052360249286801),(666,1071984270166769830),(668,8781690628810659405990),(673,9371936876480968237182),(683,9076838541684446118034),(689,55531042054185),(695,109962504765492),(696,499958389490360388),(698,1941739),(700,1472712265810952208),(710,6420246148357993767059),(715,1648378493627318318),(716,1648386740300103726),(719,9224435015574619545770),(723,1148547113166889158),(724,7416460407477615337608),(725,77380661366798129219289256),(733,1941626),(734,125906229493906),(741,69826371108926),(744,7563944286425543966854),(757,8523364146487569604777),(771,15369412754),(796,1026930677746671685),(797,117659892260950),(801,92918933520408),(802,97318390186118),(803,468414498119122961),(809,140754603065566),(810,3800421139085892444185),(817,10219793473103403728900),(819,8523364146487770816665),(820,8781695141208057897161),(821,57180040798225),(822,14647012050793696116740),(823,14610172612439680614406),(824,14794766178158820032578),(826,15089787958356128956422),(829,3252489),(830,3318025),(831,35667370430758769427734575),(832,3219725),(833,14351918195407746891782),(834,139653010940059),(835,14757638481938244452370),(836,14794640053176776130566),(839,810737003167514689),(840,3219733),(842,3350805),(844,3252503),(846,3350807),(847,3219739),(848,3350811),(849,572024230804463647),(852,3318049),(853,436900845800628241),(854,5704458259),(857,3219755),(861,468429892288192517),(863,12886179893),(864,3219773),(866,14499438098204019703812),(870,3350845),(871,69825498456095),(872,89070240825351),(874,14499618272979467206722),(875,131403183644834),(877,3252551),(878,3285319),(880,32947139744651717431099458),(882,53330676531217),(884,3285357),(885,1004400035360940166),(891,89070240825423),(893,172883715516359266756832274683508545830942),(895,900808995714924616),(896,574474000999981850562608422937),(897,134705677983913),(899,94568872820868),(902,756693807639068712),(905,1144003375592931454),(906,1026909785281298532),(907,729668911339962396),(911,1035916984536039526),(922,963859390498111574),(924,89070240825428),(925,123157450399840),(927,3800484190580187258921),(929,134152700993689),(931,810737003167514676),(949,729666712316706840),(952,108312768168070),(965,864780198695960640),(968,1053962173263609884),(980,819744202422255670),(983,869289847180992665),(994,1148524018590261382),(997,1144013822027251838),(1007,65893098789592479042961548),(1010,118209782292633),(1030,128657491853396),(1040,105564458188852),(1041,981896880564035668),(1042,12886310965),(1043,986377389238960260),(1044,123156644495425),(1048,7121240444705097097350),(1050,4353900031287541252131),(1052,2089114),(1054,2089130),(1056,1794195),(1066,7563957798874498990237),(1068,1035951621500878876),(1070,252565762539074205341745987588),(1074,1125995025135698054),(1076,35667370430758768555114516),(1092,53332421566496),(1093,423386197889835030),(1095,4058752127206357917737),(1097,69822255308815611099938950),(1098,30240126844950),(1099,12349530247),(1101,15089733908562725355524),(1102,2150158270771006118228631549427716),(1104,7248601189),(1105,1582191373794258791636246970105860),(1106,125355869667475),(1107,1153027619627073705),(1108,463904850171019305),(1109,77378373718302819108585624),(1110,140750441783456),(1112,4058752127205888016406),(1113,16778518685),(1114,5839167508),(1115,69826908110910),(1116,126457260343401),(1117,106114751643782),(1118,572022030372397118),(1120,35667370430758769427669033),(1121,1004372544080232558),(1122,69825498636320),(1124,8633995047142119637016),(1126,140204242903215),(1127,2150158270771006118235229424582662),(1129,833265447134036008),(1130,1049449226176331828),(1131,95668115996756),(1132,6913040452),(1134,125356473655396),(1135,11879653440),(1139,3837359656632314044433),(1140,47834460495901),(1141,1338767789881998520019520950681604),(1142,21103644608686866427977736255699025926),(1143,34088551882790),(1145,574469467638996418572978274436),(1146,1148555359436677303),(1147,3691421716),(1148,1144045712696983723),(1149,2023578),(1150,101167351939222),(1151,8523368657784919367830),(1152,140200082071702),(1153,9003074085041173471428),(1154,1148518521636069520),(1155,8560118009301034098824),(1156,16778649773),(1157,16778535071),(1158,572024229395619902),(1165,8191327264457341984921),(1166,7969885235041178214486),(1167,1794205),(1168,1582191373794443236556237485244420),(1169,8523395679382683590806),(1170,16778633379),(1171,10537320595),(1172,9076798002144061079635),(1173,1026913080929976360),(1174,7121267466302190198918),(1175,69825297104947),(1176,55531176370253),(1177,7416383839136856023180),(1179,1744450650320982405170890815881220),(1181,140754602934447),(1182,869292046472691846),(1183,1153061707910537414),(1184,1099007517265797316),(1185,8523265057397478129798),(1186,1076430138118160446),(1187,119860459053203),(1188,1153027619761160345),(1189,14462634679850527547410),(1190,797232802361991302),(1191,2007194),(1192,193137991266166129909121024006),(1193,1153027618821578897),(1195,463926290647744553),(1196,64874877435911),(1197,1040457422434017446),(1198,7248609381),(1199,328785314464317460),(1200,9445795929614049476777),(1202,869290396399935622),(1203,328785314934104084),(1204,13221142548),(1205,3578997135614385790996),(1206,118209782390937),(1207,55531042054164),(1211,7969961829224420925593),(1213,486445391383535689),(1214,5839167556),(1215,14610298737421724516418),(1216,5704687641),(1217,968375087236694163),(1220,3579051196402905620505),(1222,7969961814929762885768),(1224,14462598659850004201478),(1225,1153051260939010159),(1226,53331682893849),(1227,40135395975193),(1228,463926292795432998),(1230,752158315597078536),(1231,6612357716075587688611270137028643),(1232,990911776400056467),(1233,7121271971552024567942),(1234,8255086612),(1235,455610297135120767311336325190),(1236,11611168925),(1238,454911396825079828),(1239,83015275585556),(1243,117656267997263),(1244,531454995149824019),(1245,1925274),(1246,15302459589),(1247,15053020595190753755202),(1248,974901),(1249,869295345141883030),(1250,1053962173263970376),(1251,783714856385847430),(1252,1148544913740734662),(1253,70125113957525223174881433),(1254,3252549),(1255,12349513882),(1256,9224480048819295674536),(1257,1153052362061512813),(1258,69826907979838),(1261,123153825669144),(1262,1026943871617933408),(1263,140203236565190),(1265,531472590490353686),(1266,8255086660),(1267,1582191373794258791633498526580740),(1269,109962438172777),(1271,106114214789273),(1272,633902378359595103555808583705),(1273,14966071328),(1274,8560284664479895593158),(1276,1107986675685253289),(1277,140200014823574),(1278,38387305919409498479984711),(1279,15905652837),(1280,9076798002144061104275),(1281,468429892288667669),(1282,36876591420795475506798642),(1283,468430989786685448),(1284,7248453652),(1285,16779141293),(1286,123708011552928),(1287,1810651),(1288,468429893161099269),(1289,128657491853484),(1290,1925293),(1292,94568201232437),(1293,14362787959),(1294,121510666272797),(1296,9445881510651823202480),(1297,11544002613),(1300,463904850171043881),(1301,995408229403304106),(1302,9076622264439532625928),(1303,2576128491667288936085706539925510),(1304,8523395679932774949014),(1305,140754603040999),(1306,6778691657),(1307,1582186419313723367543556622385158),(1308,1053962173263904832),(1309,3615809563917187096611),(1310,8302034753246813757600),(1311,9408902454662783312048),(1312,123708011552925),(1313,702645110458195996),(1315,140204243271902),(1316,1108003718182658195),(1318,1040492),(1321,1053962173263806516),(1324,468396903785242629),(1325,12961311734124079252163651856108781572),(1326,436871705521192977),(1327,2576128492272046993798200480104454),(1329,463926291654434857),(1332,12282405033),(1333,56631627522121),(1334,46734747344921),(1335,1053962173263822902),(1336,262470492148165809933201719312),(1338,4990047236500343923828957760905298),(1339,1677885447),(1340,47834460299289),(1344,6107602964),(1345,1053962173263708200),(1346,135802639523993),(1348,9408879927316784357544),(1349,427859558866821140),(1353,468400752277266437),(1354,59929088598036),(1356,75566940622965967837773956),(1360,134153372098741),(1361,2147688455),(1362,4353900032386247475235),(1363,468414496172720153),(1365,123157449834592),(1366,53331682893841),(1368,118479416146543790589607942),(1369,100067638698036),(1370,9445746397716005068960),(1371,51682885672982),(1372,184663529318678545),(1374,1107991623487627430),(1375,1148524020133961894),(1378,3579060193705750372372),(1379,807172572763133262769930436646),(1380,19607695129203419520865495694713159684),(1381,1153027619761332384),(1382,564532698138107373520033136656),(1383,802215371738705572508440141844),(1384,100063477383175),(1386,696387),(1387,3837107435808707764245),(1388,292185283372026775866693591061),(1389,794703),(1390,3837283095438648746009),(1391,436879402505281544),(1393,6107603012),(1394,220690126978818056),(1395,1819489437118480400),(1397,468429892288151557),(1398,257510570782376071020819980296),(1399,58337054090504974547550261),(1400,250093812170447533423001124868),(1401,973056536625236998775969464324),(1402,1044962120432017571),(1404,499956736397221926),(1405,61029875048489),(1406,4501537032622934736915),(1407,6509813783),(1409,8523404677778193956936),(1410,572010484829167641),(1411,869287647083937937),(1412,486445941139349572),(1414,140200686059680),(1415,572024230268117079),(1416,572024229194113079),(1418,3837386668332997222408),(1419,14499438109751106387972),(1421,468429893161033796),(1422,184665178854596613),(1425,4058752127208035762198),(1427,16778502291),(1428,8707854107422362206348),(1429,160627567726412864958653021312499385942020),(1431,436884902143983641),(1432,35667370430758769427931209),(1433,73753182904656193365049544),(1434,205521622862499596563317391364),(1435,572022031244836955),(1441,1053968771273293926),(1442,59380608049220),(1443,14160666644),(1445,53332622417945),(1446,46734747541529),(1447,2150175607069896720337866078683142),(1448,7121271971548869959767),(1450,973056536625205464232729034756),(1451,118780098020886115820675078),(1455,53332622712857),(1461,140754603163879),(1462,69823915659915026832359586),(1465,129208120172745),(1466,572022030170857527),(1467,53331682893845),(1468,69825498669088),(1469,134153372082329),(1470,83566440718357),(1473,7951019038277249810684646955024390),(1474,125357748199465),(1482,69826908110942),(1484,105563317248024),(1487,120956816351372),(1490,999917328065290387),(1491,454910296507785241),(1492,139652608131198),(1493,1040457421293019305),(1495,1144042962843959422),(1501,15369437365),(1503,463901001746030614),(1506,1107991623487398038),(1508,9371972910221762240575),(1510,990898031430869125),(1511,16779010205),(1514,1925295),(1521,224854423273500),(1524,572024230804963375),(1525,126456723570790),(1527,125355600715860),(1528,8634085144973324542048),(1529,12885590069),(1530,121508920295477),(1531,4353679326865300561939),(1532,117660629778485),(1533,1941631),(1534,118210453495961),(1536,9408830364628185981062),(1540,65427720544329),(1541,905319193217540233),(1542,140754602025055),(1543,70730204146695338711990296),(1545,122060489244829),(1546,1053967671761666148),(1548,1053962173263577112),(1549,869290396399902854),(1550,17114046611),(1551,1148519072331456665),(1556,140204578537635),(1557,1044949476249747589),(1561,139650124628094),(1563,2576168112700570624422408457125954),(1566,127005942538409),(1571,57181383336009),(1574,12081004609),(1575,12080283713),(1579,117655663714311),(1583,729668911339962433),(1584,572010484829167638),(1587,64877494984711),(1589,9224480048819228442774),(1590,7895981152509094436886),(1593,963840147165290563),(1598,135801968435353),(1599,3837386685926861209608),(1602,21103746035596512866925192324785225734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479550 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2440ccca0b0fa9 0x9d404780cb0582 0x23e1f3830504b2 0x2461ef82c10331) (w 0x18d2065c0230171 0x81444141998c46 0x2b4576864084eb 0x15f4248829f008e)) (q (w 0x129c25787d504ea 0x1d5426a84d107e2 0x187c18187b91076 0x21fc047865b110e) (w 0x180c182877b04b2 0x9d60fe880707ce 0x68c0ca82511321 0x218c3aa82750336))) (q (q (w 0x96443f833b059e 0x9d61f383050ef6 0xcd410d8af90c81 0x187c18187b904ea) (w 0x180c047865b110e 0x9d60fe880707ce 0xa4e2f784a10581 0x2d0c0cd81470f35)) (q (w 0x170c20d842509aa 0xa4c18b831911f2 0x153445c88830912 0x1ee416782750a7a) (w 0x196c04883490606 0x1dec12c887f011e 0x18d42bd83e7060a 0x23c32d88870c3e)))) (q (q (q (w 0x3074101871e811f 0x201c301805b110e 0x1f544d484cb03fa 0x23c40e83250f36) (w 0x23c254409190e2 0x23e048887f10b2 0x9e2048c33b17d6 0x25940ae826102b2)) (q (w 0x1c7c0a2816083fb 0xad40fe89a9040e 0x9663ab881d0b12 0x1f438f82c1164d) (w 0x1f544d4825900f2 0x23c3f783270f36 0x241212cc8830122 0x2c9a13ac65b12a6))) (q (q (w 0x1fbc193879b057a 0x7e438f4293811e 0x1e6c3ea89a90526 0xa4e04787ef064e) (w 0xab61a982ad12c9 0x105c10780230b51 0x1f544d4850f0462 0x24440e83270f36)) (q (w 0x1fbc12c82930f72 0x28d4438408f811e 0x23e12c808f109e 0xc62048c0df12dd) (w 0x46008820f8162 0x194400886d7062d 0x235a008c62d0c9e 0x2c1446b42318052))))) (q (q (q (q (w 0x3c002800d002e 0x23404b89fb0eb6 0x1d2c01c803b012a 0x212cc72f0c36) (w 0x27ec12c871b05fe 0x225c2fd80390076 0xbec1a142598e5e 0xa4e44b871b05fe)) (q (w 0x343c5800711ad 0x254046800f000a 0x28f215ec293012e 0xe4c02683b30836) (w 0x197c55a42c1838a 0x1d2c14982c10e7a 0x225c17e87230a8e 0x13240e28619011e))) (q (q (w 0xe401d89fb123e 0x96439782bd0c36 0x1cac19d8231012a 0x23404b82bd05ee) (w 0x8c63978897012a 0x8c412cc3270e2d 0x225c15e82f70e56 0x1cbc0078005001a)) (q (w 0x1cbc01d803905ea 0xa4e192878a8463 0x1d2a15ec3270e55 0xf14234836d12fa) (w 0x135439e84a30836 0xdc01c856309a2 0x4fc1838723007a 0xb7e10287528583)))) (q (q (q (w 0x1ce40c6849f0582 0x3c002800d002e 0xb0601b8039026a 0xe445a891d09a1) (w 0x7ec3934333807a 0xf1439e83730ea6 0x1d2c185897d06da 0x106c38b8469037a)) (q (w 0x134426a80e30946 0xe40c6813f0666 0x5c16b803d006e 0x1439c82c10e56) (w 0x4d4118800f001a 0x194209fc0370072 0x196c38942c18cb6 0x1400682a30956))) (q (q (w 0x1c3998231001e 0x19b436383288617 0x1cdc01683338592 0x87439143478462) (w 0x184416a808f0606 0xd1c17389f10bc2 0x33c06e80f50616 0x37c39580070e66)) (q (w 0x12ac389814b116a 0x3411886030546 0x3400b800f000a 0x3c09f8385000a) (w 0xc2e2a987528297 0x25c04a814b11ad 0x122c0b2414b811a 0x9121a4c685098e)))))) (q (q (q (q (q (w 0x1c8c1e288a313d6 0xc0c1b680210236 0x1ab416a844d089e 0x11b439c85e7086e) (w 0x1cdc3a083490c26 0x68c0c68095006e 0x1ccc267841b032a 0x13440cd8717034a)) (q (w 0xf401c84690946 0x5c09f83850462 0x46e002800d001e 0x11b439c84371699) (w 0x3c0028039001a 0x184c1a4437f807a 0x1c5c08d872b06fe 0x128c268818d0336))) (q (q (w 0xe40a5874b08d2 0x3400b8095007a 0x3c09f8385000a 0x12ac15188d68237) (w 0x8c404b8095011a 0xe42f4846d0e96 0x1c4a0a5c03d0be2 0xe1408d814b0c5a)) (q (w 0x140068017027e 0x16e432b411b801e 0x115423e413f8ca2 0x2604194414b8236) (w 0x1a24364819b034a 0x1d040d1802d050a 0x5c1c28739032a 0xb9c0078005001a)))) (q (q (q (w 0xd26118860305ca 0xdfe3a9895b0ead 0xd541a982bb0619 0x45447b823087cf) (w 0x45600783850692 0xc0c15d856504b5 0x1d4a20bc03b006e 0x279c3ab86bb12b6)) (q (w 0x1cdc3a08245043a 0xdfa23ec2310076 0x11f401d854d0a8e 0x1d2c39c84170e46) (w 0x69439981a30296 0x464002800d002e 0x1cac00783850692 0x120408d4115822a))) (q (q (w 0x10541224115822a 0x46602689970422 0x15442a583bd0ea5 0x13450341a3801a) (w 0xdfe4518ad88693 0x2bc41e3855f0ea5 0x11342ef80dd06da 0xdc3a0802d089e)) (q (w 0x9da1dec6ad007a 0x1c8c3a988a90c7a 0x105611885650abe 0x23643a982050e0d) (w 0x23c20a83c706da 0xfc41de84371246 0x3430f8a4d094e 0xdc00780050072))))) (q (q (q (q (w 0x128c1188603007a 0x5ec1bf43bd8836 0x14f439184091592 0xdb416a83c70606) (w 0x10dc227844d01ba 0xef4389861308e2 0x1ab4251841b00de 0x1d0401c84d109aa)) (q (w 0x1d2c01e80370e6e 0x46c24081150296 0x180c39c80070e66 0x3400b83850462) (w 0x1caa08ac00f000a 0x3439c81150a26 0x8c40078385000a 0x1c1618346822b))) (q (q (w 0xb2c06e85dd14da 0x341c287390462 0x52e08a800f000a 0x17740a5844f11ad) (w 0x25c04a808d022a 0x914052804e822b 0x19ec33682170486 0x52e1188737005a)) (q (w 0xd1e12180a50489 0x1cac1bfc3050265 0xef60de80370072 0x3400283230f15) (w 0x844754415801e 0xb24165844f089a 0x8c439b802d0bba 0x1c8c0fb849e882f)))) (q (q (q (w 0x1d0405e847d9146 0x2f639582310e6e 0x2f4227843d08f9 0x1cac11887370e82) (w 0x127c1bd82de817b 0x1d4a23ec45305bf 0x81439e87230ac6 0x1d2c24f847703ee)) (q (w 0x1ce408a811b12fa 0x1400684150e56 0xb7c05e4489801e 0xb94171848915fe) (w 0x1b9420a872b082e 0x1e2c39c81150226 0x3c002800d002e 0x11c205ec2310c06))) (q (q (w 0x10dc19f861313e6 0x25f422682df8e96 0x5c39c803d0072 0xb960078005001a) (w 0x8447b847d0e55 0x1400687390462 0x22d416f4415801e 0x1ce401e8039089e)) (q (w 0x3c002800d002e 0x166413b839685bf 0x1b5422086db0e12 0x1d2c252889d12fe) (w 0x158c41a873d08ee 0x1d4c1f781e90a9a 0x81426a84d10e46 0x127c19f841703ee))))))) (q (q (q (q (q (q (w 0x1d0401683430646 0x16c089811b0e6e 0xb7c22584150656 0x405e82e5002e) (w 0x1e2c11881150c06 0x3c00680050e72 0x1f450a83ea80b7 0x6f40b2816b028e)) (q (w 0x1c1c39c833b0052 0x45438b805b077a 0x16e006800f000a 0x114c06880e1063d) (w 0x1c8c3a9854d0482 0x1cac38381f7040a 0x16c3a0802d064e 0x3c00680050e72))) (q (q (w 0x34002873913ca 0xa4c02d40bd801e 0x46e007800d000a 0x25fc29e814b05b5) (w 0x22d425283c701a2 0xdcc1bd806f0e7a 0x7a420d83ef0946 0x17dc26a84d10ea6)) (q (w 0xe409982d5031a 0xf401b87370e82 0xdb439c805b0226 0x46c08a8305017a) (w 0x3c002800d002e 0xdfa02dc05b057a 0x16c0e580370072 0x14d205eca790e36)))) (q (q (q (w 0xf1a08ac7570b36 0x46e01e8037085a 0x46c39e86550229 0x456118803d0076) (w 0x19541b9830b0ead 0xccc17c411b8462 0xb61188737005a 0x1cf401685650e45)) (q (w 0x3741b681150236 0x434356897d116a 0x3438b83bd070a 0xcec05e800f000a) (w 0x8c4301805b059e 0x11541c7805a805b 0x3c1c282a30946 0xb40e2865f0462))) (q (q (w 0x2f438b82cf077a 0x16c002800d001e 0x342378c5e805b 0x2f6003800f000a) (w 0xf0410e8c0d0a4d 0x19644ef808f0726 0x2f439e8231007a 0xc1c39182310c06)) (q (w 0xe402d81bf0266 0x1c38d8717006e 0x1400687130f16 0x13ec28c410d801e) (w 0xdcc39f87570252 0xf401d810d0ea6 0xc1c39180bd0e7a 0xe402d81bf0266))))) (q (q (q (q (w 0x8c41928717006e 0xb43c580070e36 0x3c002800d0e26 0x18c102849e8077) (w 0xc1c4f5803b000e 0xc9438b81bf0266 0x16c01b8039017a 0xb43c580070e36)) (q (w 0xb6007800d000a 0x11d40e583050275 0x11b201bc0370072 0x11a405888fb168e) (w 0x53c01e8039001a 0xec41ba88a28077 0x1cdc3a08119048a 0x257c076804d0462))) (q (q (w 0xc0c0d187231572 0x11cc39e84b905aa 0xdc1c280d90076 0xb43a58231001e) (w 0x83c037403780b6 0x340a780370bc6 0x1c9a01bc02d0072 0x3c38b81c5141a)) (q (w 0xdc02d8005001a 0x2dd43ad40378e66 0x11d423484a3097e 0x1d2c01b80070e36) (w 0x180c01e8039005a 0x25446b805b0462 0x1cca016c08d012e 0x964393805b1482)))) (q (q (q (w 0x1cac0078005001a 0xb41a14005805a 0x1722002c0050676 0x1252006c2bb0ac2) (w 0x154c047400f8c5a 0xde28e839e805b 0xe8201cc51d0471 0x141c047403b8a3a)) (q (w 0x16e296808e807b 0x23a037c5a1011d 0x14dc047408d8a62 0x25e299808e812b) (w 0x23a058c535011d 0x147411b40bd8a76 0x45628e823a821b 0x23a08cc559011d))) (q (q (w 0x1864047411b8aaa 0x52e28e85668253 0x23a0d1c55d011d 0x185c047420f8ab6) (w 0x8de308808e8463 0x23a116c22d011d 0x168c04742398a1a 0x9661cd808e8477)) (q (w 0x23a113c227011d 0x23fc04742338466 0xb7e4ad808e857b 0x22e2172ca21011d) (w 0x8ac04742f98a3a 0xc2e381808e8457 0x23a1a1c5a7011d 0x2c0c047437f947e)))))) (q (q (q (q (q (w 0xe3e4a1808e870b 0x23a1cdca75011d 0x2dcc047439f96d6 0xef65b6808e8743) (w 0x23a1e3c93f011d 0x155c04743eb8cd2 0x105e29c808e882b 0x23a21bc50b011d)) (q (w 0x17ac04744418b56 0x11be518808e88d3 0x23a02ec05d011d 0x2bd4047447d8cce) (w 0x124647a808e8913 0x23a24aca89011d 0x240c047449f9392 0x12d6519808e8953))) (q (q (w 0x23a25bc893011d 0x1474635431b8636 0x134e28e89d08973 0x23a26ccbab011d) (w 0x1c0404744db987a 0x26004808e89cb 0x23a22bc51d08ad 0x1c39c408f865a)) (q (w 0x1ea430a8a98865b 0x1a8c26844eb800a 0x1fc3f944ed895e 0x13ee018893680ff) (w 0x98418983dd013d 0x50c0ad893d10aa 0x2272189c00507ee 0x140635d8a810d5a)))) (q (q (q (w 0x27a283c3951549 0x14432409f800a 0x143600286ea8a17 0x191228cc0051175) (w 0x143e2451d800a 0x79e00281e68a57 0xf6a296c0051259 0x1441843db800a)) (q (w 0xda600283688a63 0xf92299c00511e5 0x141b543e5800a 0xd96002836486d7) (w 0x209a29ac0051279 0x1454c4537800a 0xe3e002838e8a73 0x253229dc00512c9))) (q (q (w 0x144d14553800a 0xae600282b88aab 0x12da2abc0050ba1 0x1460d44b7800a) (w 0x156e0028c008ab3 0x271a2aec0050ee1 0x140ae4567800a 0x43e002810e82bb)) (q (w 0x59a0c9c0050325 0x140fe4167800a 0xab600282ac83fb 0xd3a002c00515dd) (w 0x14d22bbc09f1216 0x166e1ac8351036a 0x91413f80a50695 0xb9c514817712ae))))) (q (q (q (q (w 0x29610e82c31382 0xa340c080b5013d 0x98404f40b586a6 0xc0426d428d862e) (w 0x168608182ec8697 0x168e29e853f06fd 0x193209dc5590275 0x9641b745a780de)) (q (w 0x16a60da851886df 0x50c0b345ab86a2 0x59e298853504e2 0x16622d6c3091395) (w 0xbf426d45998512 0x16e629d852a89b7 0x2425b80650739 0x71c1c740098602))) (q (q (w 0xe3e0758926838f 0x196c46685b90021 0x12de0fb87ea8023 0x5742c5858517e1) (w 0x21b22dcc7d103fa 0x206415785b903ce 0x20a439d87eb0fa2 0x174419387968ba3)) (q (w 0x6040bf88fc8ba3 0x1f442e884b68baf 0x174615788a6896f 0x7c41018131002d) (w 0xc1416345eb8fa2 0x10e44d345ed856a 0xe441c28933015e 0x12dc1d181190636)))) (q (q (q (w 0x1f4415a85eb10da 0x1fac1928819060a 0x38420040af864e 0x15dc057884b12de) (w 0x17842f181e10ab2 0x5c05d8b7b0bca 0x216c3a683050406 0x27740f8887d0bfa)) (q (w 0x21b430f84b7040a 0x206415a83270fd6 0x118a057c7d1064a 0x30dc37d817b010a) (w 0x1ddc06c8a791502 0x21f412081e9015e 0x21b43e88833040a 0xc9c3f585fd0c3e))) (q (q (w 0x86436c8ac6810b 0xdcc28086d5015f 0x1764540845303d2 0xfcc5558385889e) (w 0x1ddc06c8a7908a6 0x151c42d88330e9a 0x1af2231c4b70f6a 0x284150804f0cfa)) (q (w 0x15dc5358957048a 0x2dec2ca85e303c2 0x13f4508821d04ee 0x8142f5887d1006) (w 0x18d42318113060a 0x187c2fe80850a8e 0x1fac43684b70f6a 0xc9440c82b5064e)))))))) (q (q (q (q (q (q (q (w 0x163c43440858fa2 0x200c43a821d001e 0x17fc2a382f7116a 0x1ddc1cf835101b2) (w 0x22042f6862d0cb6 0xc9440c82b5010a 0x1ed43e883270fd6 0x5a042c86d096e)) (q (w 0x1f40b08203028a 0x5a231c7d11352 0x1f444d48079034e 0x5ac0a3849a802f) (w 0x1fac231801702c2 0x1e5c43685b9000a 0x1f440428819056a 0x5e4368777000e))) (q (q (w 0x8844b380cf0801 0x276c0de8004834f 0x21b43e888810002 0x5c08980850f2e) (w 0x26a460e82568003 0xc141a742218fa2 0x1e5c0de87d1056a 0x2704095800084af)) (q (w 0xad40de82570fd6 0x5c04287970fa2 0xc8c11087ea8003 0x206408989db1102) (w 0x5c04287970002 0x5e13785308003 0x236410883a714c5 0x23e11b808e810b)))) (q (q (q (w 0x190431f8335145d 0x84620e84d48257 0x88620684110a41 0x9a12bc2bb0b59) (w 0x71429543a79382 0x1e3a200c3231022 0xe9c4338401064e 0xe9c56d8000874f)) (q (w 0x102c2a0824e874f 0x154456e4401881a 0x12de013886688c7 0xdb4206840b075d) (w 0x8c412c80948a63 0x4c00586f6812b 0x3c1c645ad802a 0x24ec31683190b4a))) (q (q (w 0x14ac0e2865b0a76 0x7160e28000801f 0x21c6c65d0001 0x135c000452b8cbe) (w 0x70e0e1800089af 0x20dfc1bf0001 0x126400045b98cb2 0x109e21380008933)) (q (w 0x225fc4bf0001 0x130c00044bd897a 0x130626080008987 0x226ec4dd0001) (w 0x10bc000442d885a 0x13862708000885f 0x2219c4330001 0x11cc000447988f2))))) (q (q (q (q (w 0x11d623a800088e7 0x226fc4df0001 0x125c00041cb8396 0x12ee25d8000892f) (w 0x20dcc1b90001 0x6cc00041b7836e 0x7360e680008367 0x20e4c1c90001)) (q (w 0x13bc00044f989f2 0x13ce279800089df 0x227ac4f50001 0x13dc00044f189e2) (w 0x1276265849c8003 0x131a262c4cb0989 0x132c0e844c78996 0x10d6265843483a3))) (q (q (w 0x74a24dc4cb0935 0x132c0e741d38996 0x12062658480839f 0x198223dc4cb08f5) (w 0x196c49d44cb8996 0x17ae17e835289ef 0x95a1b7c47706dd 0x182c20c42578aca)) (q (w 0x16ae17f85aa8833 0xd220b9c60902e5 0x5bc0b643498a92 0x1619d800482db) (w 0x7204dc6050135 0x1824095401d8336 0x5be306826a8257 0x27c28c823b0b8d)))) (q (q (q (w 0x103c20680b284d7 0x93e2a5824e8a93 0x17222f9c40d0816 0x17fc11045f9885a) (w 0x9a306c53f09fa 0x7d437b46118bfa 0x184630888668c2f 0x1866206840b08c5)) (q (w 0x12da110c4fd0441 0x14fc1104645897e 0x2b6c2dc84b68443 0x1c4b6876e896f) (w 0x7743fd838d1022 0x17f4300860310ce 0xe9c3f18adb096e 0xf3c04480870106))) (q (q (w 0x12de42983d507a6 0x302c1e584cf085d 0x102c2378105013e 0x41623b8259081e) (w 0x27c605842f0795 0x41456d84770982 0xb7c01e83eb052a 0x215a082c11b04b2)) (q (w 0x103408280b38166 0x214a082c853081e 0x1254408442f8a92 0x77411e8853000e) (w 0xf4c082876f085e 0x20c0448087079e 0x9a237c61107aa 0x1742d640278c06)))))) (q (q (q (q (q (w 0x119c222844706d2 0x9c4338343097e 0x89c3fd8adb08e6 0x8c412c82df08d2) (w 0x21c041842f03ba 0xf541e983cf0112 0x1dbc00388110236 0x11bc3d68853020a)) (q (w 0xe9c0ff87e280bb 0x46e1048616820b 0xbac23a84bf1402 0x2b6c433876f046e) (w 0x214c30180270c32 0x4143d683a70fc6 0x14c2013c05d1086 0x210c08287ad0aa2))) (q (q (w 0x18ac308405d80ba 0x161c2d684490bea 0x46c02e89410a36 0x9c3fd8129005a) (w 0xf41d387e30bee 0x1762f98852804f 0x82612c84730785 0x464429840f03aa)) (q (w 0xf1a0eacadb085a 0x180443381dd04b2 0x22404380830bfa 0x12dc1ea83d3079e) (w 0x143427741dd8232 0x17cc421847309f2 0x8ec433861f136e 0xffc2df85c900de)))) (q (q (q (w 0x217c25b885307fa 0x96405942df804e 0x214c207840d0796 0xbac23980b285d7) (w 0x103416f8389004a 0x2ce0138853081e 0xb7e08c805d1085 0x9c42f8adb0166)) (q (w 0x9c16f885e8167 0xdcc4e9851485bf 0x219c421806f0a96 0x214c2e685fd03ba) (w 0xb7c013885f096e 0x9c02e885e83bb 0x1740ea884280bb 0x10b202ec0b303ba))) (q (q (w 0x210a02ec05d15b6 0x1034205805d049e 0x9e013885f10a6 0x17fc08d822110bd) (w 0x17601383a70fc6 0x172059c60d004d 0x149a02ec47300d6 0x1034035c547043a)) (q (w 0x46e01385ff0822 0xe9c3f181ff0f59 0x1fec0598acd00d6 0x20c208840d00ba) (w 0xf4c1e78089010e 0x17601385ff07aa 0x9c20081051599 0xf3c1e9808710a6))))) (q (q (q (q (w 0x1ae1ea80830112 0x1dbc3fd84751235 0x1ac3d686190236 0x9c02e8843006e) (w 0x3bc01385ff0c8a 0x17fc206840f10a6 0x2372013cadb004e 0x1c3e0405d83fe)) (q (w 0x2674179406b8ec2 0x7a412085008107 0x21e013854d134a 0x3d40b8816f023d) (w 0x16ac4a44089804e 0x8b44c1839c8167 0x78c08640ef89b2 0x4360138920820b))) (q (q (w 0x19ba08dc02714b5 0x9c4bf416f804e 0x756013868282e3 0x2642045c0270115) (w 0x9c33a41dd804e 0x93e01389be8443 0x19c216fc0270da9 0x9c1eb42eb804e)) (q (w 0xd0e01386e085e7 0x2ac21c4c027119d 0x9c56443a7804e 0x6b601381ac878f) (w 0x228a1e7c0271669 0x9c5c143d3804e 0xf5e0138a3687ab 0x65a1ffc02712a1)))) (q (q (q (w 0x9c5784197804e 0x12e013804a8803 0xc7a205c0271139 0x9c538431f804e) (w 0x76013801c881b 0xe12052c0270149 0x9c0d34385804e 0x69e05181ac804f)) (q (w 0x26a409682030659 0x103e4e68170835b 0x8dc2d3437d86fa 0x73415f83548823) (w 0x7340dc826a857f 0x27d4012426b8a56 0x9ac10484f90796 0x10b408c847304b2))) (q (q (w 0x10be24984c6804b 0x111631786311019 0x6b624c84970359 0x80c2038b9f06c9) (w 0x2034213858b00fa 0x12643f389a9123e 0x1e4c48f880d17e6 0x3e2223c815064a)) (q (w 0x11264d4891f1342 0x1942234c62d0a15 0x17e2237c613097e 0x161440644b78aca) (w 0x7141aa44d98b16 0xc5c29788228a03 0x17d2285c4930c5a 0xbc44fd82d300b6))))))) (q (q (q (q (q (q (w 0xe7a02dc62d0972 0x1ec402d87ff04ee 0x163c437862d03ee 0x80c39c80c7018a) (w 0x81449286490c96 0xee202dc62d0632 0x7c41018739028a 0xb4c32d881485a7)) (q (w 0x16c285828c85a7 0x16e0c3862d05a6 0xaf4122804d108d 0x137c3b982130072) (w 0xd545508b7b052e 0x2fbc19288150a6a 0x51406287930f62 0x80c0f881f70e72))) (q (q (w 0x124c26384c9040a 0xc5c2f885e3030e 0x182431f403984c2 0xa5406282f50ffe) (w 0x80c01c87390b1e 0xc5c2f4861d03e2 0xe643984a304c2 0xa3629a81cd06a9)) (q (w 0xc943c981ad0891 0x2c443ff429580c6 0x205414a8872857b 0x81401c809f051a) (w 0x16c0c38493098e 0x12740d881608073 0x1374456405b898e 0x18c441c840500b6)))) (q (q (q (w 0x16e01c8319088a 0x7360dc81cd013d 0xe418a8261115a 0xc145a58772851b) (w 0xa34263818306b2 0x18c402d84490f26 0xe425188390632 0xbec5af877280b7)) (q (w 0x17f44ea832f0ffe 0xbc415e428d902a 0x18743168873051a 0x128c0c4831911f6) (w 0x11241dc428d902a 0xaf640a84c70916 0xaf2169c51d0b89 0x16c01c828d1072))) (q (q (w 0x21cc1028294851b 0xa3440a83190c5a 0x21ba01cc03900b6 0x1ec413b805b840a) (w 0x22c2146c7ff03ee 0xa5610e854701ea 0x194c30a858f0519 0xe431684110ca2)) (q (w 0x424462886a8073 0xc942238793034a 0x8140f8873900c6 0x1ffc50a833b0406) (w 0x7dc5f7428d865e 0xa6c52f42bd840a 0x13441468409165e 0x7dc3d881ad034a))))) (q (q (q (q (w 0x112431a81e90afe 0xee430f87451056 0x8144378063057a 0x14d20d6c03910e6) (w 0xbdc1ac83510bae 0xaf6182859a851b 0x18d42bd81fd06a9 0xe443982b50c3e)) (q (w 0x8ea17ac1ad102a 0x109c169858f04ee 0x27c1308317088a 0x251416942bf857e) (w 0x28405b82df074e 0x20ac15f81cf16f2 0xd540c686090e8a 0x32407c40b7856a))) (q (q (w 0x242c0c0817f0be2 0x1ffc30f8355016e 0xe443982bd051a 0x205415a81f105ea) (w 0x15f443787b1035a 0x20542bd85d110de 0x13541f88205035a 0x205415a8355031a)) (q (w 0xafc02d40b7835a 0x1ec41aa80b70372 0xa343ff857b0ba2 0x16e0d68815056a) (w 0xe402d8a4d10e5 0x16e15889608073 0xd441a981b90571 0x7b411240b78606)))) (q (q (q (w 0x242c0bf862f062a 0xc0c1a883530572 0x26e255809a81f3 0x60627983f70001) (w 0x201cc0390f99 0x10420d6c1b90982 0x175c28c41cf897a 0xbdc0f6cacb06a2)) (q (w 0x146c1fa85be844b 0xafe0e1809e851b 0x10a17ac5451661 0x191c0bc82870ae2) (w 0xf044f189990a42 0x10e1c984fd06e6 0xf8a1acc52b06b1 0x64a1dcc31907c2))) (q (q (w 0x11e427c41938b0a 0x1c4a1f0c42d037e 0xfd64d481450626 0x5e00b81fd02c1) (w 0xfd60a383f5175d 0xfd418a8273002d 0x12342458c12802f 0x5e00b8403175e)) (q (w 0x51c1308557175d 0x5740bf853b02b2 0x64a00bc0170a86 0xfa4096871300f2) (w 0x5e4d4801707be 0x145450883790815 0x7a428b86350ba6 0x10041648a3a825b)))))) (q (q (q (q (q (w 0x384575417f8cda 0x97c14182e281c3 0x1ad40bf81df042e 0x15fc17981710816) (w 0x27a096c1e9025a 0x1b120bfc3190292 0x2bcc17180ed042e 0x1b6c28340ed962e)) (q (w 0x3d4078816f021a 0x36e06d88f6821b 0x5be3eb80170f39 0x69c08f4193864e) (w 0x14ac1a8411f823a 0x2c520d3c2fd0576 0x72c1ab41df853a 0xf5c268425f8a56))) (q (q (w 0xa7614f84ce8507 0xa72055c0ab099d 0xb8c22d82870a3e 0x3dc2ea86270c4a) (w 0x222c48685cb125e 0x1154301838b18e6 0x15ac2cb40f78956 0x2ae05584d0850f)) (q (w 0x234c3b383030ebd 0x2ac2bf88ec853b 0xe2214fc1e9149a 0x5442b5841d083e) (w 0x13443558a4d099e 0xe220a8c61f0956 0xf5c20e80f508ba 0x134405584cf0ad6)))) (q (q (q (w 0xcbc2558603149a 0xe2e07b8335066e 0x2e52128c251074d 0xe2a1efc4ab0c06) (w 0x12ac633845518e6 0x1f321c5c3df0c06 0x5445ca43df8892 0x12ac633845518e6)) (q (w 0xcd419b86030716 0xfc4526415181ee 0x1bb426781510846 0x319c19a80ab03aa) (w 0x3dc19b84ab0c06 0x5460f5878681ef 0x16fa0f5c0ab0505 0x24c0584283885a))) (q (q (w 0x2c629588ac8127 0xe2e35f81cb0f02 0x187c1208055063d 0x3dc1c540558a9a) (w 0x14ac1a987868717 0x3dc18281cb0676 0x18a1f4c38b0f06 0x1e041fac113040a)) (q (w 0xe2c3c183e90f0e 0x17142c7812a8717 0x1e64216857f0afa 0x11c02682050f1a) (w 0xd543bf818d0242 0x15ec29582b5016e 0x1e1c30f871d0f12 0x1c3c08a4d01ea))))) (q (q (q (q (w 0xe2c3ae80f70f26 0x1e0c2898792808f 0x11e1c5875d008e 0x146205bc52b0a01) (w 0x4ae0e280b7077e 0x4aa1c5c42d09f1 0xc141a9412b81ee 0x13cc216847e877f)) (q (w 0x89c04a43e989ea 0x6dc04f42278472 0xfc41d741b78392 0x26c38941c987e6) (w 0x9321d7c7350dfe 0x1564099424d8602 0x4ea1f9c3011386 0x26c3e7413b9386))) (q (q (w 0x21ac04d825e880b 0xfcc13a810710e6 0x95426d8301108e 0x4ee180813a84ab) (w 0xd3a12ac56504a9 0xc041f981030572 0x95612a82a90ab2 0x8a42ac8301069d)) (q (w 0x11ec0d342a98496 0x4f20d3c2a904ae 0x10460d383010396 0x2fa20ecc6110a1) (w 0x156205fc41d0136 0x16dc09e841d852e 0x168415c825b0166 0x7940d382a90602)))) (q (q (q (w 0x7e405f87ce83cb 0x136c12b8275075e 0x4ec07f80eb0552 0xc040f282550822) (w 0x23a438b40bf834e 0x7fc10087470e6a 0xc0409e81bd017e 0x9540d3813b01fe)) (q (w 0x41c1f940bf83ca 0x4941a740bf817e 0x2fc1298301049a 0x18ec3f48bf9017f) (w 0x4ee21980b8824b 0x10a092c7e50249 0x41409441a78a82 0x40c04c82ed05e2))) (q (q (w 0xbec178410385f6 0x3fe07f8c3283cb 0x3fe07f8c7d03c9 0x13fc33b8a11009d) (w 0x7562568b4f03aa 0x23ea0f2c4311855 0x7341ab424d87c6 0x12ac1cd42538a56)) (q (w 0x2a843de42558872 0x27604e831684eb 0x2fa405584ed07ad 0xaa6253862716f2) (w 0x22176c1ff0fa5 0xbb40d3812508aa 0x307c09286010e4a 0x2603582fb0fae))))))))) (q (q (q (q (q (q (q (q (w 0x2400381ff00c5 0x1f4a004c7c70f82 0x1e7c3a185f70ac6 0x1ef403587c70012) (w 0x1ac09882da8013 0x69e5dd88a4824b 0xe4409f84790789 0x117c14d84a303aa)) (q (w 0x90c1228023156e 0x180421c8931068e 0x84c106855d01d6 0xbbc06182f10f9e) (w 0x18543a185e312da 0x1f4c031854d0fae 0x49411e81a70c0e 0x1f0400387c30e4a))) (q (q (w 0x241d1806b05f6 0x68c11340098f7a 0x209400487cc824b 0x4fe29584b68013) (w 0x1f34075810718d9 0xd4c145853a820f 0xa441dc41a786a2 0x75618b834d0a76)) (q (w 0x69c0ea8519069d 0x69e00483171166 0x288a0dcc1b90a31 0xd420d3c7bd034e) (w 0x6e41a840b5816a 0x75629581b986a6 0x15543c041ff8012 0xbbc536824b0452)))) (q (q (q (w 0xb6c3de82d10bba 0x29243e680090f3e 0x26043de420d8c36 0x15e41ca42278f9a) (w 0x16f43e984fd0a4a 0x90c1a3827b044e 0x151c1778213020a 0x2419d820d047a)) (q (w 0x186c52484550746 0x11dc4c641058bfe 0x42c08c81e4841b 0x96417782f10466) (w 0x8c1068761020a 0x186c52480c30e0e 0x41632d80b48047 0x2455b84ab0fae))) (q (q (w 0x8c3e781ff0f9a 0x42e0048abd01d6 0x180430a820b0fad 0x89a0f2c7cd0872) (w 0x1f3c0ff81e50216 0x1f32085c0eb0046 0x178413a41e59302 0x2408581e505e2)) (q (w 0x41c5428bc48217 0x24085876103fe 0x1f5c30a80108417 0x69a105c0090416) (w 0x2f12106c20b0c5a 0x2adc0d380eb0bd2 0x82c10687d70956 0x8c3e7810b0ec2))))) (q (q (q (q (w 0x8e3e6800903fe 0x1f1c094861b0809 0x69e178810b8046 0x1f4a105c551154d) (w 0x1e7c116820114d6 0x1f3c52487070416 0x8c3e387cd18c2 0x84c06181a701d6)) (q (w 0x1d82011c10b05de 0x8e0d38023020e 0x1f5c004865b0165 0x7943b040c38046) (w 0x41448040c38186 0x30c3de8107957a 0x2401187d70c2a 0x14641aa402383fe))) (q (q (w 0xbfc50c87bc8187 0x243e6802305ee 0x2447b87be8013 0x1742a3879e8047) (w 0x1f4c2fb853d0952 0x69e01684a88217 0x42c02e879f1182 0x180c01187bd0bee)) (q (w 0x15b400487bf0af6 0x8e2be87d30ad6 0x148453588b50729 0xaec36d85c10b1e) (w 0x180c089806b0f3e 0x17627e80090f7e 0x1742b28a6b0f8d 0x1e7c15d85a30cb6)))) (q (q (q (w 0xdfa02ec11300d6 0xaec1a1805d041e 0x5c4089806b0af6 0x1f5c3cf8a950f86) (w 0x8dc53c838480bb 0x1c9400780110f02 0x1534089806b0f86 0x1f5c00487bf0c06)) (q (w 0x17454a87c30686 0xe1401286388023 0x180c3e1872508a6 0x153428780090f7e) (w 0x44c035852b0f9e 0x42e1d383c680bb 0x180c0438a5d0592 0x1192043c54d15d6))) (q (q (w 0x1744d680f50112 0xb7c3018343010e 0x4454a81710db6 0x1c943e180090f7e) (w 0x23dc0cd83288023 0x1c229837b00a2 0x243df82f30d96 0x2a543e183430022)) (q (w 0x14409f81ae80a3 0x1e7c1a188df0a1e 0x1c2bd87c30022 0x4654a811300d6) (w 0x42011c9690045 0x1142008c0231502 0x177416482cb04da 0x1e7c037841680a3)))))) (q (q (q (q (q (w 0x1efc1098217043e 0x1f1c33680fb0012 0x177421e87cf0d32 0x5c41a1837306f6) (w 0x2a54229844f116a 0x180c3e187251502 0x1f5c00880090f7e 0xd0c28781ae80bb)) (q (w 0x21e54087c3152a 0x113c109843d01f5 0x21c09f825701ee 0x1a643b0857b11be) (w 0x1f04392817100a2 0x2a541a1850f00c6 0x1efc3018a810f86 0x4602e80110012))) (q (q (w 0x1c94227843d0259 0x15345758a810f86 0x1e7c00487bf0c06 0x2a0454a83430022) (w 0xb2c57e40118f86 0x180c2a388c080a3 0x46011801080bb 0x2092011c299048d)) (q (w 0x445044087801e 0x237c18182c68023 0x4bc12d40898676 0x131c08a8457024e) (w 0x5244f783170616 0x40458380c90aee 0xb6c07b88410f9e 0x14ac2f085e30bce)))) (q (q (q (w 0x2243eb835105aa 0x243df80d90ec2 0x237c181823d0022 0x1c9419940898676) (w 0x32600487bf0f86 0xb542f18b270f01 0xc0c11e808905b6 0xb6c60e87d68113)) (q (w 0x8f43c08bbb00c6 0x1ac18387c1000e 0x22604487c1064a 0x198a080c54d0259) (w 0x1442ef80e70592 0x112c01085110c66 0x1f0c392895d022b 0x153400882cf064a))) (q (q (w 0x1c00487bf0c06 0x4b2093c0890f3e 0x11342ec843d1422 0x1c942a6812715c6) (w 0x1e7c30187c10f86 0x49e00487bf0112 0xb2410b838f05cd 0x8407386930006)) (q (w 0x2ec26687cf12fa 0x180c3e187250b7a 0x1e0400487bf059e 0x1c03581270fa6) (w 0x1f04044879f064a 0x87456b406b8022 0x49e2a380090f7e 0x36409380c905cd))))) (q (q (q (q (w 0x445dd83050ec2 0x874035833b059e 0x1efc30180890f3e 0x2fda093c7d30012) (w 0x6c122412f8596 0x52658d831e8037 0x1ae416f8b170555 0xd1c57d857d0542)) (q (w 0x112c1bc89571142 0x49c27e82770292 0x8742a3812f0036 0x4430187c30e4a) (w 0x243df80890f3e 0x13a093c06b0676 0x2c5c064867901b2 0xa641bf87d700aa))) (q (q (w 0x4bc1218245068e 0xcec16787c30e4a 0x1efc3018a0300d6 0x2243cf854d0012) (w 0x15ec1b980110042 0x49c28786390232 0x1f5c24a87ce809f 0xb6416e864113c6)) (q (w 0x188c14383970bbe 0x226c205870b0dbe 0x180c3e187250cda 0x86c10b812700d6) (w 0x2243cf80090f7e 0x6f458687d680ab 0x1d843c0861f060a 0x15406780d100a2)))) (q (q (q (w 0x1ac2be8511009e 0x243df86031406 0x84044879f0a9a 0x18e41b983790022) (w 0x1e7c2a6895d0a1e 0x44501844d0112 0x13e044879f0a9a 0x11342ec843d0291)) (q (w 0x1884311817080ab 0x1f4c2fb81a68193 0xdb402781270b76 0x17d4063810e819f) (w 0x187c3eb82371072 0x43e01e85f70c3a 0x13410b885d0761 0xef43e385510416))) (q (q (w 0x1d8406e897d0f9e 0x7d42de80bb16f6 0x2243cf87c30e4a 0x33c2fb80090f7e) (w 0x49c02787d3021e 0xa5a027c01100d6 0x1e7c133821d0476 0x1d44f78707013e)) (q (w 0x1efc2b48a1300f6 0x84c28c81bd0012 0x10ec5028ae280d7 0x3ec035840b0b02) (w 0x4ac0a381450286 0x6f4014816502d6 0xb0c31a8825189a 0x38c3c080df0ec2))))))) (q (q (q (q (q (q (w 0x1c1400487bf0c06 0x19b406486c50d2e 0x1ef406980e50e4a 0x1ae3e18011009e) (w 0x4407180870f01 0x1f5c03ac04f0f7a 0x146405b406b80d6 0x9a42cf40878286)) (q (w 0x13540d480a1013e 0x18bc284808709da 0x51c0a187d31426 0x594120857b07e2) (w 0x6f4014861f149a 0x1d44128c4d0fae 0x19b4352806b07da 0x34c07287c30e4a))) (q (q (w 0x38c3c080df0ec2 0x13c3de86030022 0x284a004c0090f7e 0x2f3403d809f17aa) (w 0x51c0a281430e0e 0x6f4014816b02ca 0x37c3b08825189a 0x1ef400880e30f02)) (q (w 0x2600481d9009e 0x93a008c4a30831 0x13e0f486350afe 0x1f32035c187085d) (w 0x1c03140098012 0x5cc257817c80eb 0x5a4362407b81e2 0x23bc0bb81dd0d66)))) (q (q (q (w 0x11ba043c2c3112a 0x42a044c62d0b72 0x61c26240b78d8a 0x2c7408d40c98926) (w 0xb9c1a3810c819f 0x1b640768b170512 0x87413b8a63072a 0x1ea069c54d0c06)) (q (w 0x75203dc195066e 0x3dc3f440e3861a 0x3dc3ff40e58fb2 0x6cc15f40ed90d6) (w 0x43e144867e8217 0xe2208dc4a7166d 0x1064230843f01e6 0x103c1c040f38726))) (q (q (w 0x464104412786ba 0x1024206412b885a 0x2ac5f488ec82d3 0x26a460e8746832b) (w 0xc946268783040e 0x6be28e87de834f 0x1d8a0ecc2b50011 0x7d63f381e5800e)) (q (w 0x153c1b986bb00a9 0xe9c1e98b5480ab 0x220ffc609066e 0x1b745634201840e) (w 0x13ec34d85050432 0x2fa414f40fd81fa 0x81e2fe804f094e 0x7765f480ab03b9))))) (q (q (q (q (w 0x22d44be802101cd 0x2f3c50a8a528043 0x1fb42a587e08413 0x83e0db8000841b) (w 0x126a0fac47903e9 0x2210dc3db07ca 0x1c43541fb83f6 0x8e41b542278eea)) (q (w 0x92e00387788467 0x54005801306cd 0x7ce0f9800884b7 0x2dec1a781e10ab1) (w 0x96443b4267860a 0x67a134c54d170a 0x220cfc0f516ae 0x196c1cf4205840a))) (q (q (w 0x5cc0b6817c84db 0x5b6257833715fe 0x59c2bd81fd03cd 0x83a0b3c0290c6a) (w 0x17fc1e44173885a 0x83e2c4800882fb 0x9061bc89e50481 0xfaa08ac6030229)) (q (w 0x2c9c11942758232 0xc943ae80090406 0x1df42f784910ece 0x27043b185ff0bfa) (w 0x302409b87788467 0xa2e2978008850f 0x8cc13a82870ed9 0x1dd42fe877d00de)))) (q (q (q (w 0x8ce3b985ff0c02 0x41a05ac0b505e1 0x17ec119876705ee 0x17f43be89c10ec6) (w 0x8ce2c3828c820f 0x9ae216811904d5 0x67213ac1ab0ecd 0x1de2143c61f1186)) (q (w 0xd52146c277040a 0x59c00442918a56 0x1d745cc832302cf 0x174c3b18773064e) (w 0x532146c28d00ba 0x22c57342978a6e 0x10400d8ae48537 0x1b6436f86c50442))) (q (q (w 0x9fc0788349072a 0x151c10e80310486 0x174293888f0a0a 0x180c4dc88b108d6) (w 0xa54146821d0a8e 0x9fc14d40f1851a 0x5dc0188243068e 0x151c447821d1162)) (q (w 0x8e01f802284ff 0x29e0ef80a709a9 0xe541d4833d048d 0x29c11086df09aa) (w 0xc410e8547067e 0x180c293832b02ee 0x223c13f821d1162 0xd0426840318a8e)))))) (q (q (q (q (q (w 0x9fc01884590486 0x180c4588527111e 0x223a018c21d0a8e 0x6c05240a78a8e) (w 0x5de01c87e6814b 0x1f840efc3930a4d 0xf84407427f8fd2 0x22b2146c0290f0e)) (q (w 0xc9c191828d0396 0x8740ef803101e2 0xa3600486030a8e 0x157c1e580230b91) (w 0xa344238479085a 0xc407880090b12 0x180c2a3821d03be 0x116431f84e28047))) (q (q (w 0x2efc02e85270ba6 0x151c301852b0b72 0x21ba14ac031043a 0x13f414a8023051a) (w 0x157c2e4402380ba 0x72c058428d885a 0xc40788323102e 0x8e01d80230012)) (q (w 0xc4058c30503a9 0xd64004429581e2 0x81413b8876853f 0x1fb2155c0230fd2) (w 0xad6011829504ee 0xf0c1b6897d0fcd 0x9fc46a8479085a 0x180c15a850f052a)))) (q (q (q (w 0xc4078821d0a8e 0x9fe15580230076 0x29c19781a70fe1 0x81413f80230fb6) (w 0x130c60581348047 0xc5c13081b702e6 0x22c4316800901d6 0x206c23c8bc90b72)) (q (w 0x8c0538277109a 0xb5c15581df04fe 0x3c410e85470c06 0x14ac06140238062) (w 0x18fc191881f0396 0x174c25184bf0982 0x11d4301805d033a 0x17607880310046))) (q (q (w 0x29c19780890fe1 0x22602e80310046 0xa1a053c0310a55 0xc401184750c06) (w 0xfdc529413581e2 0x13cc00086290c56 0x4d43f884bf08de 0x72c02e802308ea)) (q (w 0x1f6c05380f10062 0x176102805d0112 0xa1c02e82771109 0xc401184750c06) (w 0x11d40ce405d81e2 0x8c02e84bf01e2 0x150c00440238062 0x55434e824e80bb))))) (q (q (q (q (w 0x3d43ca40898876 0x130c29a85010eba 0x29e1c68653097e 0x3c61af83630a49) (w 0xf5c05180a9048d 0x14ac26080c28147 0x4d60c984e28153 0x256410e80a511ed)) (q (w 0x22052c2c31382 0x7dc004415584c2 0x6760f880088327 0x69e214839109c9) (w 0xa820efc1ff05c1 0x148c1a3824315f6 0xb7c20586b90432 0x220f8c5ff0a8e))) (q (q (w 0xacc00441f78a5a 0x986158800883ff 0x22101c2030011 0x162c00441f983f2) (w 0x1de03b800884ff 0x2203ec07d0011 0xabc004427984f2 0x98e1318008850f)) (q (w 0x2203cc0790011 0xa94004426584ca 0xa961538008852b 0x22153c2b70011) (w 0x9bc004427184e2 0x9ce139800884df 0x22038c0710011 0x2424004407380e6)))) (q (q (q (w 0xabe50a80088557 0x22158c51d0011 0x28ac00441e783ce 0xad64a380088567) (w 0x2215bc8ad0011 0x249400442bf87ba 0xb664d4800885a3 0x22176c5570011)) (q (w 0x163400442ef8ab6 0xc063d7800885e7 0x220aec15d0011 0xc4c00441e183c2) (w 0x1600280088617 0x22189c4370011 0x17b400441fd83fa 0xcce2cd80088657))) (q (q (w 0x2219bc4690011 0xfd400442bd857a 0x16e02d8008867b 0x221a0c4d90011) (w 0x5c00442d385a6 0x6be0d78008802f 0x22104c2090011 0x29c004426784ce)) (q (w 0x29e125881a8013 0x4c005832d0ed5 0x29e053886e8497 0x1d92196c57b0a2d) (w 0xd263f987ff000e 0x2a0418282930229 0x1ea4028812d05aa 0xd6c08982cf0e86)))))))) (q (q (q (q (q (q (w 0x62c288837b0da2 0xb6c2a6873912ba 0x4ba149c2050e2a 0x13ac24f812d043a) (w 0x188c30f89a50e26 0x62c1bd82930c3a 0x1b441ad836706d6 0x1c5416d854d0e72)) (q (w 0x25dc3d44293840a 0xa4c30086030e6a 0xa4a1a6c36706d2 0xd3423b87350c02) (w 0xb5408088d28527 0xbac34980e7064a 0x90405d8113059e 0xdec0f4844f15aa))) (q (q (w 0x452073c439089a 0x39c0cc84a50826 0x315c56a844f089a 0x39e21c8113059e) (w 0x113a080c2930dfd 0x3f2068c43d01a2 0xdcc18f40fd95fe 0x5412542938a9a)) (q (w 0xd3609a87f08497 0x61425c435980b2 0x1c42341858632 0x8643d1435b8eda) (w 0x10ac24d4219843e 0xd8e13f8a8286bf 0x158417e806904a5 0x109c00c40698576)))) (q (q (q (w 0x22141bc83848033 0x4ac1e685470abe 0x173c1b68473085a 0x114c43d8851007e) (w 0x22d44b38123089e 0x1eec41f875901b2 0x48e09a87f100b2 0x5e0038017103d)) (q (w 0x48e43981230f3a 0x94e09a82050fe1 0x1534069821d14b1 0x5be0b7881e86cf) (w 0x1214439800714da 0x5a21b4c12309a2 0xca20b4c54d00aa 0x13540b48acf01b2))) (q (q (w 0x27343668873000e 0x1d641b48171049e 0x48c02c87bb107e 0x22120b4c1350fe2) (w 0x4d43f881e9040a 0x22142a68b4486d3 0x13541f883ef04a6 0x1fc409180590f76)) (q (w 0x48e1b48169026a 0x8920b4c00710e5 0x34c01242258a56 0x89453c880910f6) (w 0x15442880170f3a 0x20fc3ac88730d76 0x207c29588850a9a 0x94c1ac87bb02d2))))) (q (q (q (q (w 0x66c0b74017869a 0x5e0918017034a 0x544069c3270fb5 0x48c0038c4e8247) (w 0xb41bf4123840a 0x82c156878c82d3 0x170420d855f132a 0xc410e858f0b8a)) (q (w 0x48c32d81d902d2 0x44c1078205061a 0x48e16b823d002e 0xa840868b550d71) (w 0xd1c121802f0082 0x180c0788afb048a 0x1d42020c547043a 0x10d201ac03514c6))) (q (q (w 0xa6c2e383f90142 0xb340a58adf0502 0x87411e83a3009a 0xc401a80410b1e) (w 0x76400b865b0676 0x2c0098532806b 0x18ac61483b70776 0xb9422083f902be)) (q (w 0x1bc32d811904da 0xd40474041846e 0xd609180170cb6 0xffa047c07d02d5) (w 0x3c645e84a717d2 0x572086c1c703ed 0x7f42ba827f1192 0x48e0ec8005037a)))) (q (q (q (w 0x57e2ac86310555 0x8ec20e85290b85 0x28042388477006e 0x2f1403f80f70f2a) (w 0x4d403585e907f6 0x20f418b82ed04fe 0x53406282b5018e 0x6d40aa831502be)) (q (w 0x76419d81cb0ab2 0x143c9406b864e 0x110a002c06b064e 0x13b416f81dd1302) (w 0x1ae0b882c51382 0x1c3c043821f0b2d 0x2ac04586c507fe 0x129c08d828903ba))) (q (q (w 0x2704276806b117a 0x265c13e829a80d7 0x1e1a043c4210416 0x22e1918327000a) (w 0x1452140c58eba 0x2455b8794800b 0x13dc2d284a3097e 0xd5417b81cd0f0a)) (q (w 0x1e0c19581d903aa 0x1d72004c38d000a 0xc143bf8785006a 0x143c1830305ee) (w 0x22063c79d0012 0x1e0a004c79d006a 0x243bf80050326 0x24040828abe8013)))))) (q (q (q (q (q (w 0x1e0c00480c70f0a 0xb1a004c79d000a 0x31c3ce8b0d0b52 0x1e0a004c0090eba) (w 0x31e0ec800504ce 0x7541a7818d16f1 0x1aec38b80bb03e2 0x64c3bf8203033a)) (q (w 0x13f42be857f03b2 0xcec3c4871d0a7e 0x1d7400480050f06 0x2eec3cc4105818e) (w 0x4160028783020a 0x4160828a4d0011 0x13c08dc2050f31 0xdcc1b341358f12))) (q (q (w 0x4d41e88ae30b02 0xca436486cd0dd2 0x164452680470c3e 0xc0c3bf871d0046) (w 0xbdc3c283050eba 0x1400481050f06 0xa5a002c7890676 0x4c41688203183e)) (q (w 0x18b43c182fb0632 0x52408a8a808013 0x13f45088051025a 0x11e2a386330bfe) (w 0x11c3ce80090f09 0x1c74102879900ea 0x1e0c0c9877f0f12 0x1e1c003875d0646)))) (q (q (q (w 0x1e0c08d88a1000a 0x1600287870646 0x14da004c261096d 0x2604062404783f2) (w 0x14ac13582b6818b 0x9fc21382d2820b 0x194c31587910986 0x16e4037839f096a)) (q (w 0x1bc11b81d6822b 0x81400280750f3a 0x4b606287830f0e 0x170c20381191379) (w 0x9fc153842b00ee 0x61c0aa809e80ef 0x1dc5238319062e 0x45424e812d0f22))) (q (q (w 0x8dc03783130c5a 0x1e1c10280750f3a 0x4b60628783000a 0x1043ae80550f19) (w 0x8f4002871d0656 0x2f8c103404183b2 0x1e7430f85fd09da 0xcec3c4871d0082)) (q (w 0x3143c1812d0ac6 0x187c08a879c8083 0x9c3ae4115800a 0x7541aa8305031a) (w 0x14ac2a6871d022a 0x1e341358354804f 0x7642958005004e 0x4b406287830082))))) (q (q (q (q (w 0x1606287830236 0x9e11d81550455 0x1e0c00281930efd 0x31c3ae40059302) (w 0x14ca002c12d000a 0x68c032812506de 0x1600287928083 0xada062c1cd06a9)) (q (w 0x234c3d040c7839a 0x156208ac33b0612 0xb542f1834f0556 0xbdc0ec80170efa) (w 0x5e00b877c8237 0x40426680e710f5 0x39e16c83a30406 0x39c2f18b270f95))) (q (q (w 0x123c192800505b2 0x1c3be80ff1012 0x125c5d440e790e6 0x1df40df805d0932) (w 0xc94002405d800e 0x21cc073805d01ff 0x714002405d910a 0x444139831c81cf)) (q (w 0x4f4099893308ee 0x15640bf81ff00c2 0xc1416a85e303c2 0x46c00b82030e26) (w 0x5e02e881f033a 0x153400b8c4710a1 0x21cc02c87bb110a 0x10200bc34d040a)))) (q (q (w 0x2252020c4770462 0x16610b88f715ae 0x5a02ec1bf0009 0x1c3d84061839e) (w 0x23a088c75f0203 0x14ec541870d0616 0x20e43168bcf183a 0x20f40aa826304ca)) (q (w 0x55c00f8452811f 0xb0200fc19b01b2 0x23c0028b4b0946 0x4443d2875f0c5a) (w 0x44400787a4811f 0x1f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9445732883617782431840),(1,14794586003383372529668),(2,1277980),(3,5704785945),(4,1153051260469190752),(5,128657491853445),(6,9445795941159391469737),(7,1148510274493546536),(8,1004359347591594057),(9,128657491853459),(10,128657491853475),(11,2080894),(12,9445777926760680521824),(13,468396903785209861),(14,2028481146727829771642927361236998),(15,3579051178260158431257),(16,83419091669712796024766482),(17,60480052191273),(18,77379665139018312492826720),(19,96768768680038),(20,121501739647029),(22,15638241382),(24,495452590369595433),(26,7121010719334940876825),(27,13423403111),(28,17181352020),(29,14362927207),(30,15369789542),(32,7933005268139209949286),(33,2555875795345253617333169390428166),(35,120407865966747),(36,3837359656632313913361),(37,180759195041015678651917811721),(39,1837535724955189314),(40,4501537032622934777875),(41,62870636594534725597626501),(42,3726625148992582000646),(43,990890884806713396),(44,3837170494450901999641),(45,1153051260939215017),(46,88520954478620),(48,9445858986051112845408),(49,125352848924696),(51,463924643527991334),(52,69218382739862348811665504),(53,11602029736067659326759993499687226645786191249412),(55,17114718310),(56,9731940485),(57,10537279629),(58,125352849088577),(59,8781677120760824602726),(60,10537246853),(61,572010482681241625),(62,13758603405),(63,100059853537308),(64,7416487432919978786868),(65,609122116668293296292033273864),(66,463926291855761449),(67,240184851062723857250965987334),(68,262468981064669255241939746839),(69,10470236213),(70,9076870068534930620518),(71,9408947455469382541352),(72,454910296507981849),(73,71939646448133430582771814),(74,8560307181928007909478),(75,9076870068534930358374),(77,55617339782617703767531593),(78,137451168661671),(79,11678236816),(81,17281262133321416560663844531669762054),(82,257522661737780766182893494296),(83,125357211713636),(84,1004420927356928096),(85,6510329873),(87,7950996749916597936591788721905699),(88,106115020038240),(89,140750441865369),(90,9445840957362845180071),(91,1416257944351127874002426289137878434924511236),(94,9076870065234516426854),(95,106115154387097),(97,140750441676958),(98,1153027619291512928),(99,140750441791584),(100,122609909063777),(101,7674638256168252833925),(102,3556974611),(103,1338775221149491351533018643898388),(104,5704491027),(105,105565196386333),(109,30240126738437),(112,468429892288225285),(113,7121262966551390388320),(114,7896026217644439642164),(115,106113677393948),(116,454891052973998115),(118,963870384339034196),(119,69218382699329952165290086),(120,21103969179240354066210739760404758534),(121,1315888263552598450917190089326914755518136326),(123,69825498636343),(124,140750441849001),(125,688330328327437770552456183826),(126,1315885541293723928161204074642488987777908740),(127,1278017),(128,92363339137049),(129,824258248886706329),(130,110513871437920),(131,100615515463704),(132,118209782194323),(133,95668317429856),(134,106115154255974),(135,4353900032388126728239),(136,92369177813032),(138,869296443176157224),(140,15638012006),(143,1947269792179342745701316231856134),(145,869281045449973784),(147,32040223973972566092587012),(148,16577388646),(149,968384433957421152),(151,531454995149791251),(155,125904282460184),(156,125357748199527),(157,6493974569610130817120),(159,8707768532430694457440),(165,1049464070926041191),(168,864744459064385564),(170,1433771),(174,106113677893786),(179,7121150344669298163765),(182,572022030372102175),(185,77379443782593026330927200),(186,534852968530387177594783252633),(187,17180557364),(190,60480052568134),(191,137450631618704),(192,9445732883617581105248),(194,75566940487869525365293159),(197,57181383336004),(200,51683154108442),(201,1482921),(202,172883715516359265245601150130835203276806),(203,15089873537195483340806),(204,884827),(206,1482915),(207,160630226608409319519566150775684569669638),(208,65300800039084272446061023127299735556),(211,70122383470058209267867673),(213,83571407069208),(214,77379222417164391754752096),(215,8043591157540055138444),(217,88521357631584),(219,95668317397088),(220,140750441873504),(225,88521223315552),(228,490949539156009030),(229,106113677860960),(230,106114550341728),(232,864779649611399265),(233,7084274890716363227233),(234,12953518176),(236,1581233),(238,970583378696047932070993051654),(239,21102833208305177705690436478886264836),(240,2007215),(242,810731501515186228),(243,792721501052207157),(244,876645),(245,240188779739515140628271005702),(246,1153027619828457653),(247,3579051178260359749652),(249,1876131),(250,8006792250477536354356),(251,106115154313369),(252,1384581),(253,1876137),(255,12953460881),(256,1876101),(257,1482885),(258,1876149),(260,1126012069109538868),(261,40134926188569),(262,1026930678283706420),(263,1941733),(264,53331481927712),(266,130307497607301),(268,819747498070695971),(269,995384587889705057),(272,1841997538375368710),(273,2068969203979851894350259825983492),(274,106115154485344),(275,117657945423937),(278,100616656707686),(279,4686004453566807679023),(280,16577650790),(281,77380255538428507475165389),(282,819750800968704162),(283,17114783846),(284,15235047526),(287,8560316189677018726536),(288,6778691661),(293,1053962173263577153),(294,1112490275312550040),(295,1837526928123854914),(296,314456115116137903747263234054),(298,4990047234985534171455083749498965),(299,905329639316308121),(300,118210990497894),(301,128657491853511),(303,869295894964674656),(304,1450153),(305,1400995),(306,1925291),(307,106115020226713),(308,8412611571668608532521),(309,905329638778912864),(311,1450155),(312,11879669901),(313,1400973),(314,105563317854232),(315,495452590638030889),(316,129754184630412),(319,1941709),(321,9445804952208547586144),(323,12953460905),(325,140753461944465),(326,9445795941158921568352),(327,16779042975),(328,106114684551264),(329,250089580413547510917431869444),(330,12953460911),(333,2361403943107344596998),(334,833265441161150488),(335,106115221422176),(337,423386199433338905),(338,1450159),(339,1450129),(340,314472436869243434437026447366),(341,2048175),(343,235),(344,1450142),(345,121509793628330),(347,17181450400),(348,106114751733918),(350,140750441848985),(351,9224308898288687521925),(360,2048163),(361,1153052362329948318),(364,1335453),(365,12147900456),(367,1769972933713297474),(368,34088551759894),(372,46734143332357),(373,1806001730732261442),(374,112711351648396),(375,140202497777817),(377,783714306697175187),(378,4353927053985891147849),(380,109962437927015),(384,106114214764697),(391,7969930299079091871753),(393,1925222),(397,74357498213472275128451174),(399,257522056684593170052586455044),(400,134702523932838),(406,130299108040739),(409,140750441873561),(411,17114046608),(412,14362771575),(414,99516071010369),(416,15906586708),(417,4021867644610805334082),(420,105565331324982),(421,100616656592998),(429,109961363914817),(431,995415378443247713),(433,1067481769178365992),(434,108312768168068),(437,124805442584708),(439,9076766468696171503718),(440,15369412692),(443,7342335623273948921894),(446,262470492258837264976979705860),(451,3136275284443231682585),(452,262470491963644309505084358662),(453,9445723876418057928800),(454,141304358510688),(458,179226167279687),(459,179227241021511),(460,179227241136199),(462,14362935495),(464,129207046316134),(466,864790645130281024),(467,14462819345579271913478),(470,8117432171532124684341),(479,1153027619626942617),(480,463922444504834121),(487,25087498400989216531152900),(489,163424709428498568361369796612),(490,970583378695953333385852747782),(492,46734747377693),(493,112710814679172),(495,120958427045972),(499,9445602260535011967128),(500,77379443800614570726457440),(501,8781695138458540515430),(512,30529029805961730265759748),(516,468427690312146961),(517,262470491963644302907209203716),(518,32039854998554296940249104),(521,53332622417941),(522,9076829501499641053286),(529,1513254010118275088),(534,14027399264),(537,14026940512),(546,16845996116),(561,360328107062009881),(569,119311441666144),(570,119311441272928),(572,119310501748832),(574,7933005282983690838118),(576,119310434631777),(579,1270067323734286354),(580,1044943977483362406),(587,121510732996704),(588,121509793472608),(589,121510666272865),(590,14832336993),(592,1099004218328064201),(605,122610245099616),(606,140202699612256),(607,140202699579488),(609,140202699120736),(611,1144036915529629793),(613,141304291393633),(614,118208037331091),(617,9224480023530461003879),(619,122610379333728),(621,106115154387046),(622,122610378874976),(624,122609573568608),(627,633895425966095133300089233584),(628,87421711753356),(630,572024230804987935),(631,9445732885817342951520),(632,8191345279406278180960),(633,9445732885817342558304),(634,9445732885816805687392),(636,9445723876418527690848),(651,59380608049187),(652,12953460894),(661,17248559200),(667,120407396147332),(668,9224480056514400370820),(681,97318457319579),(684,106114550341785),(691,95668317429913),(695,109962504765492),(698,1941739),(716,1648386740300103743),(732,17249067104),(741,69826371108926),(757,1153027619761234080),(801,92918933520408),(809,140754603065566),(821,57180040798225),(822,14647012050793696116740),(832,3219725),(835,14757638481938244452370),(839,810737003167514689),(840,3219733),(842,3350805),(846,3350807),(847,3219739),(848,3350811),(852,3318049),(854,5704458259),(861,468429892288192517),(863,12886179893),(864,3219773),(870,3350845),(871,69825498456095),(877,3252551),(882,53330676531217),(893,172883715516359266756832274683508545830942),(906,1026909785281298532),(924,89070240825428),(929,134152700993689),(931,810737003167514676),(949,729666712316706840),(965,864780198695960640),(980,819744202422255670),(1030,128657491853396),(1040,105564458188852),(1054,2089130),(1092,53332421566496),(1104,7248601189),(1108,463904850171019305),(1109,77378373718302819108585624),(1114,5839167508),(1115,69826908110910),(1130,1049449226176331828),(1135,11879653440),(1139,3837359656632314044433),(1147,3691421716),(1149,2023578),(1155,8560118009301034098824),(1157,16778535071),(1167,1794205),(1172,9076798002144061079635),(1173,1026913080929976360),(1188,1153027619761160345),(1189,14462634679850527547410),(1191,2007194),(1196,64874877435911),(1198,7248609381),(1199,328785314464317460),(1203,328785314934104084),(1205,3578997135614385790996),(1206,118209782390937),(1207,55531042054164),(1213,486445391383535689),(1214,5839167556),(1216,5704687641),(1220,3579051196402905620505),(1225,1153051260939010159),(1226,53331682893849),(1231,6612357716075587688611270137028643),(1239,83015275585556),(1245,1925274),(1248,974901),(1250,1053962173263970376),(1255,12349513882),(1265,531472590490353686),(1276,1107986675685253289),(1278,38387305919409498479984711),(1279,15905652837),(1281,468429892288667669),(1284,7248453652),(1287,1810651),(1293,14362787959),(1294,121510666272797),(1300,463904850171043881),(1302,9076622264439532625928),(1306,6778691657),(1308,1053962173263904832),(1316,1108003718182658195),(1318,1040492),(1321,1053962173263806516),(1324,468396903785242629),(1326,436871705521192977),(1332,12282405033),(1335,1053962173263822902),(1339,1677885447),(1340,47834460299289),(1344,6107602964),(1345,1053962173263708200),(1349,427859558866821140),(1353,468400752277266437),(1354,59929088598036),(1360,134153372098741),(1361,2147688455),(1366,53331682893841),(1369,100067638698036),(1372,184663529318678545),(1374,1107991623487627430),(1378,3579060193705750372372),(1384,100063477383175),(1386,696387),(1393,6107603012),(1407,6509813783),(1410,572010484829167641),(1412,486445941139349572),(1415,572024230268117079),(1416,572024229194113079),(1419,14499438109751106387972),(1422,184665178854596613),(1425,4058752127208035762198),(1427,16778502291),(1428,8707854107422362206348),(1429,160627567726412864958653021312499385942020),(1433,73753182904656193365049544),(1442,59380608049220),(1445,53332622417945),(1448,7121271971548869959767),(1467,53331682893845),(1468,69825498669088),(1470,83566440718357),(1474,125357748199465),(1490,999917328065290387),(1491,454910296507785241),(1506,1107991623487398038),(1521,224854423273500),(1524,572024230804963375),(1527,125355600715860),(1530,121508920295477),(1533,1941631),(1534,118210453495961),(1541,905319193217540233),(1543,70730204146695338711990296),(1546,1053967671761666148),(1548,1053962173263577112),(1550,17114046611),(1557,1044949476249747589),(1563,2576168112700570624422408457125954),(1571,57181383336009),(1579,117655663714311),(1584,572010484829167638),(1587,64877494984711),(1599,3837386685926861209608),(1602,21103746035596512866925192324785225734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2479550 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7a41f783ab06f9 0x8143d387b71256 0x2b14444812101aa 0x140cd8a79132a) (w 0x8dc3d980f5001e 0xbdc3d1808f0c26 0x3e3af81110f4a 0x5740b082730629)) (q (w 0x35608087a4811f 0x1ec2047c145011e 0x13c3508141003e 0x66c5a58b79095e) (w 0x187c3d3808f000a 0x1edc16d80bb002e 0x3e3af800f040a 0x2aca00fc1510f49))) (q (q (w 0x5540d7408f9382 0x4465fa87da8203 0x16542e9810f0b95 0x43e56881eb17d2) (w 0xc4087863d1451 0x89c40b403182da 0x46e1ad880e821f 0x1eda090c11504bd)) (q (w 0x21ba092c53f0a8e 0x1f9a096c81b00ea 0xf9a098c0d901ae 0x12099c155039a) (w 0x2c3a09ac3270602 0x1f4594413d8c3e 0x178c04e80948283 0x8c418d40958bca)))) (q (q (q (w 0x2c9c6158538813b 0x109404e85ef0472 0x8c4002891f182a 0x20dc3a8801d0742) (w 0x201407b8877012a 0x52648f8004813b 0x120a0c3830281 0x52451c414d82ce)) (q (w 0xc9c10780050282 0x50618981110fb6 0x22a0a8c327003d 0x2045c1130246) (w 0x92091c4730976 0x5ac00240258a56 0x187c193814c82bb 0x12fc00b414d8676))) (q (q (w 0x59e2dc801682bf 0x125c24c82af0495 0x1f9c08980ff07be 0x3fc1b8806281ff) (w 0x1f9c0bb85b9002e 0xcec31b81770996 0x80c39c40638646 0xc9400282d9183a)) (q (w 0xc8c3f38063002e 0x3fe19387e680c7 0x28404f815505d9 0x9bc02941698442) (w 0x27c00b83db107a 0x9ec198856705e6 0x5ec03e84e902d2 0x13542688a530836))))) (q (q (q (q (w 0x1ca419f891f055e 0x18c003876305b2 0x51c1af805282d3 0x13a40b0809f0562) (w 0x1fa20b6c56700f2 0x1405d84cd0042 0x9ec0b640218ec6 0x1a5401087470ec6)) (q (w 0x18c0038ad5049e 0xc9400282d90646 0x159c029809e8177 0xa6400b862d0556) (w 0x13541a286cf0836 0x1e437281970442 0x2ec2b3816a80a7 0x1e4274805304f6))) (q (q (w 0x1a540b480210e8e 0xb643948ad5049e 0x18c00383230ec6 0x1fb2029c325000a) (w 0x18c12080bb8402 0x12ac0ee41698646 0x5c348861f09da 0x133460e80210fd2)) (q (w 0x863b18729000a 0x15a05dc1e90175 0x13a4080856702da 0x14c24181f900f2) (w 0x843a381690176 0xc8c002876305b2 0x860318007064a 0x1d1c10483f7057d)))) (q (q (q (w 0xcdc31682d905de 0xc940028109107a 0x23c19c8107002e 0x1c01089c10bfa) (w 0x2d455e402180c6 0x12f400b405385ee 0x2d6085800480af 0x18a05dc0631029)) (q (w 0x186c524407580ea 0x41e118836e8203 0x9a2084c2bb027d 0xd84044410b8a8e) (w 0x4fe23c81728113 0x1afa0b4c35d06f9 0x182c17a416b875a 0x1a605f806882db))) (q (q (w 0x18fa0b7c335045d 0x182c02141718bfa 0x47e53b811e8087 0x7720b9c60f033d) (w 0x319c079417b89da 0x61e316801681e7 0x5a0cbc615002d 0x18a400b419f8c26)) (q (w 0x69631580168347 0x5a0d7c237002d 0x1bc00b41b58cb6 0x6fe2ce801680df) (w 0x5a0e2c5a5002d 0x130c00b41c7871a 0x75e3298016839f 0x5a0eec64f002d)))))) (q (q (q (q (q (w 0x193400b41eb8ca2 0x5e32b801683e3 0x132a0fec637098d 0x51400242078c6e) (w 0x5660ac8004828b 0x120a1c1430009 0x51c002415b82b6 0x1f603e8004828f)) (q (w 0x120dec1bd0009 0x70400241bb8376 0x1e603c80048383 0x12039c0730009) (w 0x125c00241b18362 0x87e24c80048413 0x120e1c1c30009 0x59400241b38366))) (q (q (w 0x58e0b1800482cb 0x1272002c1610009 0x53c0e84161829e 0x53e0a781d283a3) (w 0x163c03784fd02d9 0x74e0e281dc82db 0x13d2110c57505a5 0x27a115c1c30412)) (q (w 0xf0440b422f8366 0x2e211bc4a302be 0x5144dd40b980e6 0x8ee2c781d68473) (w 0x7f2129c1450f15 0x5a0c4c46d0312 0x46414141fd830e 0x13d40d982b084bf)))) (q (q (q (w 0x156418642698b92 0x772136c35106aa 0x1bc0da826f835e 0x96c0464273830e) (w 0x6bc2f781a50346 0x10b408c83cc8503 0xa260cb81ea8507 0x3052059c52b0165)) (q (w 0x28e214bc1a50346 0x7140eb42a18496 0xa7e0e6829e855b 0x1eaa15aca4d00dd) (w 0x10e3db87b30086 0x8c3fc897b1009 0x1bc17c8c570086 0x11e401c8a1b149a))) (q (q (w 0x1ba021c58f08ea 0x2a0c51c8023067a 0x10c000848b14de 0x16c42c784030af6) (w 0x2c410785b30ae6 0x712021c1b70326 0x15ec02180b1949a 0x1d7c13b806e8087)) (q (w 0xafe2c7800700ea 0xafc3d280230569 0xa7c01c8349014e 0x16c42c7857b0162) (w 0x10e0c98043041e 0x206c52688a100dd 0x3052058c20f0af6 0x29a4104812512ba))))) (q (q (q (q (w 0x15ec03a806f064a 0x83c02185730806 0x10e02182250162 0xc943b380d91411) (w 0x15ec15082090072 0x2c62b985b10806 0x287214fc57b0569 0x2a0a15ac403141e)) (q (w 0xad41048a6f0046 0x15cc2c78403053e 0x10c058830705f6 0xa7401187648087) (w 0x3160e280c48163 0x16d42d8857b149a 0xdac05e40438086 0x2c12d80150026))) (q (q (w 0x137415681cc817b 0x65c0ee429f8a56 0x57c0cf81f0855b 0xad6193820883e3) (w 0x2c24160c1770682 0xdcc16042c58af6 0x2712160c167058a 0x182162c1a50346)) (q (w 0xb142bd89c51142 0x15d416081670806 0x1bc140826e8583 0x100c160853d0272) (w 0x15d460a413982ce 0x9be0b3840300c2 0x9bc1e084a303ad 0x21340b381f110ee)))) (q (q (q (w 0x100c09c829710de 0x305415a87ec84df 0x4e413785730086 0x75a09cc20f0806) (w 0x135c0eb426f82be 0x5400983650786 0x160c2af821504b6 0x4e421681670806)) (q (w 0x76423c82a0842b 0x96c21685c70786 0x54009800b06ca 0x4642bd88a08017) (w 0x59c2018c150016 0x2e2ba82150272 0x75a009c1cf03ad 0x2e0b3800b0916))) (q (q (w 0x11e4406824b0051 0x59c20184e714a6 0x15cc2d78139085a 0x85600580430b6a) (w 0xa43f48a790ec5 0x96c193817684b7 0x10b4088829f0246 0x122c09f82090086)) (q (w 0x2c0e28139042a 0x854104832502ce 0x10e00380628017 0x2fec00540638356) (w 0x48e0a281648017 0x27e209cc3ef02d1 0x5720b4c229049a 0x71c1ab41ab80f2))))))) (q (q (q (q (q (q (w 0x1bc0da81dc842b 0x1c41fb80ca8453 0x2340f8839c80e3 0x93603781dc8197) (w 0x7aa12dc39502f9 0x73c15c429782be 0x6562768194853f 0x1b7c58b869d01f5)) (q (w 0x141459540fb8db2 0x3ec1ca85250bb6 0x151c10e812f0036 0x1d8c07a84608037) (w 0x9fc52940fb8fb2 0x2b4549412f8aea 0x31fc1f781270712 0x1a43d0804d08c6))) (q (q (w 0x1fb428182850fb2 0x148429388b701ea 0x12cc2588b2302fa 0x1f742a2839302e2) (w 0x1f8430f85fd0e52 0x2b6039809e80d3 0xaaa093c1430631 0x61c0934171830e)) (q (w 0x514101871482fb 0x27c03981bb000a 0x5c419282d102fa 0xcec09680a7030e) (w 0x29c0ea881a814f 0xa160e0809e825b 0x21bc00e8145139d 0x3dc101819d0e2a)))) (q (q (q (w 0x4b609688370ea2 0x206c09681ed1009 0x65c029412d814e 0x154c0c3831880a7) (w 0x206c1a88353052a 0x8ea096c12d014e 0x14644c941ed8946 0x11cc01281ad0046)) (q (w 0x14ac40d41ad885a 0x27a11dc12d014e 0x1215ac3190286 0x1c5403982b9828a) (w 0x178c0f08203056a 0x25608c80948583 0xb02162ca790039 0x1c540bf82c50382))) (q (q (w 0x178c43781e10406 0x206c41b875105aa 0x5fe0ce823b014e 0x206c0f183211541) (w 0x78e0bf8805014e 0x4b405381b51035 0x2c1408088768477 0x80c38a886f0476)) (q (w 0x14ac0f1817f100a 0x4b6053881b025a 0x5720bfc2170815 0x67c06441e380fa) (w 0x3260c381d703ba 0x30e0a180e70185 0x7762c7802300dd 0x85e1aa84e10b89))))) (q (q (q (q (w 0x8ee30f84a70329 0x9fc27784bb1829 0x11cc0d6800b0aea 0x1edc17b8805085a) (w 0x29c40d852b0606 0x259c06c886e835b 0xc0c3db81ad109a 0x206c073818d025a)) (q (w 0x29e443741ad814e 0xd5407381ad10ee 0x29c40d81d90a56 0x5be0b7829a835b) (w 0x29742278251079d 0xf4c0b7824684a3 0xc0c20487b6848f 0x29c40d812d035a))) (q (q (w 0xf4c08b81de8537 0x2a4a08bc251048e 0xd403d829b02de 0x180c0d683030f6e) (w 0x4b440d82f7100a 0x45a0efc751014e 0x1d4443782c50d5a 0x77c03d8603059e)) (q (w 0x6b401a88370536 0xbdc40283030f6e 0x77e053881b025a 0x3dc085809d10dd) (w 0x4943db8b850a7a 0x20140d6830303be 0x29c40d812d05ee 0x6b418187b7006a)))) (q (q (q (w 0x206c09682f7100a 0x6d415e409d814e 0x29c0ec881a8217 0x1de4053881b04ce) (w 0x12c124409d813a 0xd540e785188097 0x7fc14a82b4814f 0xd3a092c81b06aa)) (q (w 0x1de2096c28705fa 0x61c09281bd1302 0x206c437809d0fda 0x86a092c81b036a) (w 0x9c400241ad84c6 0xd3c28c8143062a 0x1c40d641df837a 0x51c0a2849b0566))) (q (q (w 0x6b6039815d000a 0x49404e814d0fd9 0x27a092c81b10de 0x7040d8821b82e2) (w 0x27c0aa82b2848f 0x50e0a381430936 0x2743f683230249 0x27419387ec824b)) (q (w 0x73c09f409d824a 0x65c4fc81cc824b 0x71c2f5813f85fa 0x98e2bd810884a3) (w 0x5aa0e9c18703a5 0x2b40ae42718052 0x27a056c17d02e2 0xb420bec17102fa)))))) (q (q (q (q (q (w 0x61c1564295830e 0x18414580bc8537 0xa6c189817d046a 0x59c0b8818705a2) (w 0x2284030c06f035e 0x10cc15385c8817b 0x59c030817d0296 0x18604e80bd0af6)) (q (w 0x71460580b9013d 0x2c0e782b105a6 0x11e421684f90002 0x18602e816700c2) (w 0x884169827f1471 0x86a05cc057038a 0xb4a05ec1b30386 0xdcc407842d0026))) (q (q (w 0x6fc0f8881712fa 0x87c00582a10346 0x2b20a5c1670412 0x2ec0a580ad817a) (w 0x88205ec061013a 0xdcc1ad842d0026 0x6fc0f8822712fa 0x82410f824b0346)) (q (w 0x2f405d80ad02ce 0xe2a009c061013a 0x7740eb406188f2 0x25b43f940ad82be) (w 0x2b600980d3015a 0x5d204cc0990249 0xb4c0e2806f0076 0x11e4005842d0132)))) (q (q (q (w 0x25f41b68373101e 0x2ec04e80ad102e 0x6dc0e2826e8077 0x2b60af847509e6) (w 0x26427780b9036d 0x203c23c842d00c2 0x2b440b897d06e6 0x59c05d809d0076)) (q (w 0x113c07589288077 0x10b4000818d023a 0x205c3988055101e 0x1544078473116a) (w 0x205c0af819f0e62 0x2ec06c8167116a 0x27401d87670026 0x4e19280128003))) (q (q (w 0x4c3d240018002 0x1740b540018002 0x8ac11784f48027 0x9fc0e28a3900ae) (w 0x10b400485c70aea 0x1d9c048880f0aca 0x2ec3ed81110026 0x404e819311be)) (q (w 0x2004c32702ce 0x2600487db0326 0x67c01dc18703d5 0x17c09d406182be) (w 0x5f4130805d00e6 0xc8c321405f864a 0x2402f80bb000e 0x72c4a440018002))))) (q (q (q (q (w 0x71c15b4009838e 0x4048c0e700bf 0x2b619387628133 0x264000805f0396) (w 0x26619387a080bf 0x2e60e381cb077d 0x15c2ba827f1831 0x7740ec81d7042e)) (q (w 0x17c05c875f038e 0xbfc03f405f8002 0x40e3833b0372 0xc9c05987d8817b) (w 0x2ce00080b9017a 0xc9c05cc0e706a9 0x71c029876303b2 0x17c05987650002))) (q (q (w 0x2e406b88f680bf 0x2b5419680ce8167 0x5dc06c81dd042e 0x2e4059854d038e) (w 0xd540e6827b031a 0x2ce0e381cf0a32 0xb4c110827f14dd 0x73427080b3038a)) (q (w 0x73c02b851906aa 0x71406340b3838e 0x40e380b303ae 0x71c05340b3813a) (w 0x29c0e981cc814f 0x71c02f80b3032e 0x61c14440a78002 0x40e380b3014e)))) (q (q (q (w 0x8841b1405f80be 0x73427081c505a6 0xd5402b81cf038e 0x15e00081d9038e) (w 0x76402b80c503ad 0x15e00081c700be 0x61c0e38133062d 0x29e143835080bf)) (q (w 0x71c07c830900bd 0x1fa2053c1c7014e 0x29c00040b382da 0x15c000825100ae) (w 0x15e0cf82968003 0x71c144829f0429 0x5f415381ac814f 0x5443ed40bd864a))) (q (q (w 0x102a063c021018b 0x170c241857b0a2e 0x1cc418981191472 0x6a067c54d1016) (w 0x113c1ec840b1112 0x180c45485dd0592 0x1dc06740d781a2 0x274158809f0862)) (q (w 0x1dc147801680ef 0x1de0b88187035e 0x19b458b825d01d1 0x16643858709062e) (w 0x1dc011821d01ae 0x3840f48373101e 0x9040c5818701a2 0x1fcc0b0854d03ba)))))))) (q (q (q (q (q (q (q (w 0x1cc4405801f0f4a 0x33e04e80bb0002 0x33c05ec0bd0001 0x134c037807681af) (w 0x3440f4880f030e 0x62c120837b06e6 0x5840cb80c505f6 0x153400080bb003e)) (q (w 0x1de3b387a5013a 0x6ea05ec0d7017a 0x242c0a740d7864a 0x35c074c18702fa) (w 0x2a0400d8118824b 0x10341ad85c31112 0x28415383730af6 0x3a4301818b12ba))) (q (q (w 0x4941a48719057e 0x2b540f484d50836 0x2ec000854d0482 0x33c05e818d013a) (w 0x33e0dd817c8143 0x7143a185e3002d 0x65c08180d7013e 0x5e0c684d10946)) (q (w 0x5140a38407181d 0xdb40f585b102b6 0x7f4157831900e6 0x5f414a818b030e) (w 0x106c251801703a2 0x842a684d509a2 0x2740cb818d0176 0x28403b80bd0002)))) (q (q (q (w 0x1e9419280ce802f 0x5e05e80170ebe 0x9045408ab90819 0x13540f480d91312) (w 0x7c05d80778336 0x27400b80011016 0x7a409c8b448143 0x2ea05ec19909aa)) (q (w 0x28600b80a1000e 0x35e0268a2d0415 0x5e00b80a101a9 0x79a050c1af0499) (w 0xc9c46f87db019e 0x1d9c05d81930fb6 0x2ec4c08820819f 0x66c06c81ee81ab))) (q (q (w 0x33c06a801681d3 0x64c01040cf802e 0x5e06780170002 0xd540f581830509) (w 0x33e0da818703a6 0xa1206ac1b50665 0x14c03f41038362 0x6f41a9407f8676)) (q (w 0xd44143875e824b 0x7640f34125824a 0x4960da81248267 0x6f409cc1b5056d) (w 0xf9a0a5c0170277 0x30620a7c1b5048e 0xc6418b814704ca 0x1d7c17e814e82a3))))) (q (q (q (q (w 0x5c09280170296 0x2b41938114824b 0x5a0a5c125002e 0x4940a580ad01aa) (w 0x153404280a4815b 0x7640b8826c810b 0xbfc052c23d036a 0x572056c0ad002e)) (q (w 0x1cc0e083db00e2 0x5f40a8814503fe 0xc9c0c382950632 0x1c600b80ad0ec6) (w 0x1ce0da81d906a1 0x53a038c01700e2 0x27c0e2829b0226 0x6d409c81b10382))) (q (q (w 0x4960ff817c815b 0x33e0928197019d 0x5a092c1590629 0xc9c056c071015a) (w 0x7ac02388fa8273 0x9fc2ba84a314a6 0x61c168805b1696 0x66c09c84d50836)) (q (w 0x6d40008071015a 0x67c0594047802e 0x128c0c381eb03ae 0x27402387e11696) (w 0x4056813900e2 0x4e43d08017036a 0xd414487d8808f 0x2d2c2518187036a)))) (q (q (q (w 0x1c409c80ad008e 0x1ec2023c0170002 0x163c05840718326 0x28402980c906a2) (w 0xc6419d81b503b2 0x11c000810b030e 0xc0c00740a1802e 0x40898073001f)) (q (w 0x1ce0508017008e 0x40398035002d 0x6d403f40ad8142 0x1fe00b8047015a) (w 0x14c0bb87f500ed 0x14e01a82cf036a 0x1b40ab80c1090d 0x108c37786810d3e))) (q (q (w 0x47457f80bd0afe 0x134458e896b14ba 0x1b62a689950336 0x284039805300fd) (w 0x2740008017008e 0x16406d80b68003 0x11f200bc5fd0586 0x14fc10680410056)) (q (w 0x5a4081402b813a 0x11e16b80948083 0x14e3f9896d102d 0x16a02cc18908cd) (w 0x293426a857b0836 0x63400082070002 0x16c51a880e80b7 0x16e410809d03ce)))))) (q (q (q (q (q (w 0x16a039cbe3009d 0x403a87a511be 0x13f41bb823e80b7 0x1fa408384770056) (w 0x241c10980f70e8e 0x19412b87d903f2 0x17f404e81930aca 0x2fc18481d90002)) (q (w 0x28d4045856e8057 0x16c04e808b0056 0x1960a680008057 0x1ca4039c23b00e5) (w 0x15f4120861f0bfa 0x27456a8001149a 0x19432180e90326 0x403a805b0056))) (q (q (w 0x1d8c5d3832880ff 0x2b8c02781930d9a 0x19403f837315aa 0x187c04e80750056) (w 0x16a015c05b0002 0x864205404f8116 0x27f411d80510a4a 0x15f42bf819506f6)) (q (w 0x13f429f86350316 0x430f85fd013a 0x41c16d405185ae 0x1c843d383a300a2) (w 0x3dc3d9804f0f42 0x2f1203fc02b0002 0x1ecc2f08c6101d6 0x1fc3d1896d05aa)))) (q (q (q (w 0x1e8408a8a350f56 0x16c000809d009e 0x11c16a404f8056 0x1e9c07b80510f66) (w 0x451a87ab0e42 0x40416d4047813a 0x15fc0ca84ab0f66 0x11c3d186350afa)) (q (w 0x26043d0800f146a 0x1e9c390804f0ebe 0x17f404e805b0056 0x2ea007c0010c3e) (w 0x1c43f3402b826a 0xae00787b10056 0x94a023c58f04b5 0x13e0ae816500f2))) (q (q (w 0x764028c52b0171 0x1fe0ec829080b7 0x4aa04ac32501a5 0x102c1b686d9133e) (w 0x114c407840105be 0x1aec02a86ad1502 0x293440b857d0afe 0x17f404e854d116a)) (q (w 0x36403a87311016 0x1e9202ac0bb0002 0x9d402a80a18326 0x1d4069800100ea) (w 0xb7c05740558002 0x2b645a8a810816 0x1a1c0c884b10035 0xe2fe80030816))))) (q (q (q (q (w 0x76c122830f0a49 0x280c0a985df0006 0x430f85fd015a 0x34418f836d0526) (w 0xe04e854d01c2 0x9f40ed82dd0445 0x92412289e30bbe 0x205c01f83910872)) (q (w 0x46409582830786 0x144423c842d0006 0xa4c18f880f06da 0x44c398880b01a2) (w 0x3842bf857d00aa 0x27403a85fd0a9a 0x293405d80010c3e 0x1d406982cf0002))) (q (q (w 0x28406940038002 0xe00080750006 0xc0e5803f80fe 0x1d8c5d387e080ab) (w 0x1e82050c09d064e 0x2841938a4d04c6 0x2be00180550002 0x36413584fd0159)) (q (w 0x1f74394876301a2 0x15f42bf832701c2 0x28401f8a4d0746 0x402a80030bfa) (w 0xfe04e80af0a9a 0x3e43af8ba70f55 0xfc001809d0a56 0x1b6402340a180aa)))) (q (q (q (w 0x1ecc16f85c5004a 0x764295842d0212 0x15fc56a8a791502 0x364526857b0afa) (w 0xe8c0008003013a 0xa740ea40258142 0xfc0008075004a 0x63c54540258006)) (q (w 0x100405686fb186e 0x1ab456a8a8112de 0x17f406c8a7714f2 0x29342bf857d0c3e) (w 0x942a6800101c2 0x9dc08c4047813a 0x10b42e285c90b1e 0x1db406882928143))) (q (q (w 0x11c38c87650142 0x29342bd857f01c2 0x15340ec852b044a 0x402a803f004a) (w 0xe2012c003013a 0x3fc01280030a56 0x9602d8003804a 0xe60aa812504f1)) (q (w 0xfe00180b5054a 0x9fc2ba81490541 0xfe0128003007e 0x87c10482af0541) (w 0x26043ed819d009e 0x9413a803f0006 0xe9201fc00100ea 0x87c1048a390472))))))) (q (q (q (q (q (q (w 0xc02e819d009e 0x403a87db007e 0x1d40128271004a 0x4001803f00ba) (w 0xfe0a287388007 0x11e0ae816500f2 0xe00180250175 0x962f181e10569)) (q (w 0x129c5bc80ab0351 0x1b2436582eb0d52 0xca4001800100ea 0x29342bf857d00ea) (w 0x27430f84ed15aa 0x13e00180010bfa 0x2ddc253866b0819 0x15600180010826))) (q (q (w 0x2244ac817f05cd 0x2b54540844f0bba 0x16c51a805480b7 0x29342bf857d0226) (w 0x38430f84ed15aa 0x17f404e80d10a9a 0x200203cc0030002 0x1fe402a80ad020e)) (q (w 0x8ec20087a916a2 0x80c182819d188e 0x15f403c87d90e5a 0x76456a8a4d0afe) (w 0x22c02780d101c2 0x17f404e81130a9a 0x1fa203cc0030002 0xbfc5a8826717fa)))) (q (q (q (w 0xc0ec808b00f2 0x15402d40798002 0x3e007800280b7 0x13b4255805b00a5) (w 0x384623819501a2 0x1534526857d0afe 0x202c39880d30bfa 0x2740898079003e)) (q (w 0xc000861f00ea 0x5ea029c00f047a 0x1940274079894e 0x26046238072809f) (w 0x15fc2be861f00ea 0x17f456a854d149a 0x3c001809d0002 0xbc019824480cb))) (q (q (w 0x3c2a6804f00ca 0x16c3b2402f813a 0x187c276857f0afa 0x2b5462380d101c2) (w 0x2742a685fd149a 0xce0018001001e 0xbdc08082030ed5 0x65425587750066)) (q (w 0x1c643b18c47033a 0x2b54526857f0afa 0x2742a6802f064e 0x430f85fd001e) (w 0x2b5401780770006 0x14c0078003013a 0x202c03b8274805f 0x274029802f003e))))) (q (q (q (q (w 0x8f400080750006 0x1f4222400f801e 0x50c18c8005005f 0x1600181ad001e) (w 0x11c03e81470029 0xc4c002815d02ca 0x6f400ac00f03b2 0x1b0403c82ea8067)) (q (w 0x7a4194857f0d92 0xc2fe809d149a 0x1dca027c0010c3e 0xa019c00f0066) (w 0x9c04f402b8056 0x77a013c1b10382 0xac04287e7060a 0x3c04e87730ffe))) (q (q (w 0x6f40fb402b8066 0xae00787730056 0x11c0ae802f05a1 0xe404f402f801e) (w 0xce0d881c10a32 0x40668409002d 0x3c01580030e8a 0x1d14027809d0a9a)) (q (w 0x5200bc33b001e 0x5c3d88287004e 0xba00ac00f0ffe 0x27fc0194005800a) (w 0x1ec41438005013a 0x5c00a809d0a7e 0x1aa002c00f0ffe 0x187c52681e90afe)))) (q (q (q (w 0x5604e80010006 0x4b200bc593116d 0xac08982fd0082 0x2a4c13e8a58804f) (w 0x542bf80f10712 0x18d40f484ed0812 0x9e0138004802b 0x3c3a2833b009d)) (q (w 0xbc0668014805f 0x1d1401387b117de 0xb5c19d800f0c3e 0x42fe809d000a) (w 0xbc2002c02b0006 0x20ac0024015935e 0x3c05d4005801e 0x21c02a4005800a))) (q (q (w 0x1b426a8aa309da 0x153430f800f0336 0xc00080050bfa 0x1141d84003813a) (w 0x15fc0018070804f 0x1dcc3f38a4d0afa 0x6000809d001e 0x4001c3270009)) (q (w 0xae0ec82668003 0xc00780bb0fce 0xc9400240018002 0x4007882a8007) (w 0xe28780018006 0x294a002c2050001 0x352007c1a50346 0xe0c000402f8612)))))) (q (q (q (q (q (w 0x1062b080008073 0x2023c20f0001 0x157c000404f8a36 0x15600188d480a7) (w 0x202dc0030685 0x105400040658942 0x1b6100800080d7 0x2038c1370001)) (q (w 0x7ec00040739666 0xb6016800080eb 0x200ec0030039 0x3bc000403d807a) (w 0x1e6119800080ef 0x2042c1f30001 0x640004089851a 0x3600680008033))) (q (q (w 0xb12000c1410001 0x96418d40038006 0x276118803d0232 0x1d8c3f089890f41) (w 0x286193809f8fce 0x76403981ad0049 0x7641a74025805a 0xf5400b824e815b)) (q (w 0xe6447381c9074e 0x1b1c36086cd0db6 0x187c2a88a4d0652 0x1f7439487e10f42) (w 0x9200bc5fd0fb2 0x5340764025807a 0x1d404e40af81ca 0x45c25380aa8163)))) (q (q (q (w 0xba403d8551002e 0x1f843d0809f0d5a 0x1d8c3ec87dd0e52 0x2b203dc5fd0fce) (w 0xcec03d83270066 0x11540588075061a 0xaa400b407b97f6 0x90a00bc7290bfa)) (q (w 0xe44473816f0096 0x17f401e802d0636 0x3442a880750676 0x1f843d084ed002e) (w 0x1f9c3ec87dd0e52 0x187c03a833b0bfa 0x21415c83da802f 0x6f4012806d00fa))) (q (q (w 0x2c40898017064e 0x2bc03d823108aa 0x31200bc00517f6 0x14012c02100ea) (w 0x140128273002e 0x1bc0168096802f 0x5ca025c1af007a 0x47c36c80dd0342)) (q (w 0x278c2598335072e 0x10e407a82a3034e 0x27e0f287da80f7 0xf403781670195) (w 0x1e414040ab835e 0x178c01e806f02ce 0x11c2e440798156 0x2ae295842d03b2))))) (q (q (q (q (w 0x38a056c0170209 0x294a057c075002e 0x13c4058c209043e 0x10b41898b110946) (w 0x7d404f861f00ba 0x2ce05d87db0fb2 0x205c03d801304e9 0x1cc4088861f013a)) (q (w 0x2cc19187f31016 0xe8c08c80ad0176 0x1ee03a808f002e 0x1ca013c375004d) (w 0x604061800b129e 0xf423a80a909e6 0x2e295802d01ce 0xe7406188fb0635))) (q (q (w 0xf4016852b0016 0x1ec03a8017015e 0x24c15285c28017 0x9c1da83910836) (w 0x11c0168375008a 0x2c5c0bc894a804f 0x84c17182e10596 0xf43f48231012e)) (q (w 0xaaa022c7290fba 0xe7404680930bd2 0x163c013804508aa 0x15440168b110c82) (w 0x1e84003832f0c3e 0xf43ed87d90fc2 0x9d2003c0bb011e 0x9e0c6805d070e)))) (q (q (q (w 0x44440787a502d6 0x2c05d80070646 0x1e03a801700f6 0x1bc0b3804704bd) (w 0x11601680788017 0x82410f80291019 0x2e00580448053 0xc32003c017000e)) (q (w 0x5c0ea807f0396 0x1c19287db00ea 0x5c1938006802f 0x1b429b4007800a) (w 0x5e31882d10632 0x13c042803f129d 0x203401c827f00da 0xfe08c803d055e))) (q (q (w 0x128c5d2806d0e8d 0xfac244858f0c7e 0x46401e87e90102 0x187c12a814d008b) (w 0x4642fe8129007a 0x1c00b8025007e 0xc9c12a8044802f 0x46400b80ff0c3e)) (q (w 0x17f40038129007a 0x58c1fe804e802f 0x21439c8145129e 0x1f413f803d00da) (w 0x203413f8033005a 0xb60128149055e 0x1b6c1cc80870765 0x154402683290d8e))))))))) (q (q (q (q (q (q (w 0x1d8c3d087e1160a 0x187c27680630e52 0x136c016814d0bfa 0xb60128017000e) (w 0x8b417e807700d5 0x5c01680a1007b 0x5e0038129004a 0xabc406802903c5)) (q (w 0x18c3f3814901ce 0x294c10f81e28053 0xb60a480e7055e 0xb407380630265) (w 0x4a401e40298052 0xa600b8028805b 0x20a000c0630001 0x257c0f380eb0532))) (q (q (w 0xc442a8804d004e 0x440780750f4a 0x2ec3ed827501be 0x18c00381290052) (w 0x29e40224001802e 0x187c2fe87e70ec6 0x9e0008007064e 0x4c44b3818d00fd)) (q (w 0xc9c3b187e10f42 0x5c0038027005a 0x18c00080d30002 0xcec12381328003) (w 0x4a40c38228802f 0x12a013c0070002 0x1c010801f045a 0x400580270002)))) (q (q (q (w 0x9c05d809f064e 0x408680068003 0x21409187468017 0x17418980b10356) (w 0x7c02e4025804a 0x94191811102d6 0x1c000834b0016 0x1e19287da8003)) (q (w 0x1400580950001 0xad428c81ac8003 0x2005c2ab024e 0x192012c187030a) (w 0xcc00585ef0bc6 0x524157880d04fe 0x178c02a804e804f 0xcc01c800b0bde))) (q (q (w 0xabc0a4812f14a6 0xa40a680168053 0x16a00bc005004e 0x14c0554027952a) (w 0x1f6200bc0170053 0x1ca43b187e7003a 0x5c22a83270fba 0x66c06c8014803b)) (q (w 0xc9c17e861b0ec6 0x5600e801701fe 0x2c7408e86ad01f9 0x3640cd8547005b) (w 0x1d8c3f387a10bfe 0x5419380010fba 0x5c1d1801d05ae 0x1fa200ac00508aa))))) (q (q (q (q (w 0x761938131116a 0x1d8c3ba8b7d1169 0x5c00a80ff003a 0x2a040134015800a) (w 0x1f9c01185910036 0x18d43ee87290fb2 0x42ff861f064e 0x11541d18099014a)) (q (w 0x44c00b807517fa 0x39200dc0150056 0x6c017801d864e 0x5c04c8017002a) (w 0x9c00e80a4804f 0x5c200ec0170036 0x6342ac84d10956 0x7419387e903ee))) (q (q (w 0xac00d8015002e 0x61c2694015802a 0x5600a8028802f 0x6e09f82fd014d) (w 0x7640238033069d 0x1654642401d861a 0x1d8c01189951696 0x1ca43d087d90fc2)) (q (w 0x5419380010fba 0xc200ec075003a 0x1f9c3ff87b10586 0x181400a833b05f2) (w 0x400e811300ea 0x1644079402781fe 0x1f8404d87e88053 0x1654014402b8002)))) (q (q (q (w 0xe4c09e84ab0092 0x17c42f4805910d6 0xfb413f80330016 0x1dcc0a482af101a) (w 0x20ac30280370902 0x54423832705f2 0xa600080750fce 0xbfc04d8bfd10d5)) (q (w 0x9c00a88470052 0x17c400540278002 0xdc0a4803300b2 0x284000861b002a) (w 0x15ec00e848100ea 0x1d8c58287e9149a 0x9a005c027002a 0x16a005c00b029a))) (q (q (w 0x13b415480a30422 0x7600086050c3e 0x874302816f0485 0x108455640298002) (w 0x16542c8801d0052 0x1f743ec8023043a 0x15142768a4d0e52 0x43d086050c3e)) (q (w 0xbfc5fe802a803b 0x44c19d8075003a 0x2c04580150fc2 0x343d0400b804e) (w 0x2c0a7400d8836 0xd4023800c803b 0x1d8c3ec8995036a 0x36005801d064e)))))) (q (q (q (q (q (w 0xea00ec00b019e 0x1d8c0da8b4b0946 0x2c0068197064e 0x454199400d803a) (w 0x4ea00ec1b5014a 0x2c006801d064e 0xbfc05f8016803b 0x3400e8001032e)) (q (w 0x764028800b8016 0x72c03f400d864e 0x3403a87a0802f 0xadc0c680d6803b) (w 0x764455861b0a56 0x543f0801d047a 0x1fa4005852b0ec6 0x163c0344023801a))) (q (q (w 0x76405c85c514f2 0x42958015008e 0x1d8c1c984630836 0x8c00e800b0fc2) (w 0x760068001002a 0x5e00e800b002d 0x2c8a00ec1c700c1 0xe4c07a80fb03da)) (q (w 0x6c3ec801d0fd2 0x10415d8019001e 0x1f843d087630a8a 0x5c0e385ff002a) (w 0x3600680010016 0x17a007c1970049 0x3a00cc00b002e 0x8f40e3818700ae)))) (q (q (q (w 0x5c00c800b001a 0x8f415d8120801b 0x176400881d6801f 0x1fa2008c00100ce) (w 0x8740ee801104de 0x1f840e3800f0f42 0x3e00087d9002a 0x5c00783270121)) (q (w 0x34004800b001a 0x26002800b002e 0x9d405d8981013d 0xac2005c0050012) (w 0x10b40448269039e 0x360b3804700a6 0x8dc0c6806107d1 0x37c006811b12ce))) (q (q (w 0x140b387db0222 0x2ec03a87a5003e 0x24000800b0ece 0xc53c802c801b) (w 0x3642a3819b1312 0x43a000c0010bfe 0x40b38a7900c2 0x2c03a87a50176)) (q (w 0x343b387311016 0x10c03840018012 0x2406340018002 0x1b4347878a8007) (w 0x4a005c0850012 0x1f6c0008009064e 0x2403a80030222 0x17405881648007))))) (w 0xc8c00381450472 0xc01080090002 0x50016 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  intro h22 h28 h30 h44 h46 h56 h58 h60 h62 h64 h74 h82 h89 h93 h95 h106 h120 h126 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4042,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u82 Z906 82),(R u101 Z1938 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u7 Z305 7),Z4152,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1139 7),(R (R Z2275 u106 106) u124 124),Z3373⟩,⟨Z523,Z1428,(R u57 Z2497 57),Z3810⟩,⟨(R u71 Z736 71),Z1737,(R (R Z2776 u22 22) u56 56),(R Z3961 u22 22)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4079,(R u1 Z44 1),(R u1 Z44 1)⟩,Z942,Z2029,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z334,(R (R Z1206 u22 22) u56 56),(R (R Z2381 u106 106) u126 126),Z3449⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u30 Z1512 30),(R Z2615 u179 179),Z3899⟩,⟨Z775,Z1817,(R u120 Z2837 120),Z3981⟩⟩,⟨⟨⟨Z155,Z4102,Z155,Z155⟩,(R (R (R Z991 u18 18) u28 28) u148 148),(R u57 Z2080 57),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u1 Z398 1),Z1229,Z2415,Z3557⟩,⟨(R (R Z625 u5 5) u29 29),Z1614,Z2650,Z3919⟩,⟨Z798,Z1854,(R u120 Z2907 120),(R Z4002 u22 22)⟩⟩,⟨⟨⟨Z185,Z4121,Z185,Z185⟩,(R u93 Z1051 93),(R (R Z2195 u44 44) u171 171),(R (R Z3313 u124 124) u126 126)⟩,⟨Z458,(R (R Z1362 u28 28) u155 155),Z2470,Z3661⟩,⟨(R (R Z699 u74 74) u94 94),(R u37 (R u1 Z1677 1) 37),(R u120 Z2686 120),(R Z3941 u22 22)⟩,⟨(R (R Z833 u18 18) u145 145),(R u101 Z1895 101),(R u121 Z2930 121),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4049,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u82 Z910 82),Z1958,(R u57 Z3012 57)⟩,⟨(R u7 Z316 7),(R u7 Z1149 7),(R (R Z2299 u46 46) u173 173),Z3386⟩,⟨Z535,Z1437,(R u121 Z2519 121),Z3820⟩,⟨(R u71 Z749 71),(R Z1759 u106 106),(R u120 Z2792 120),Z3966⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4084,(R u65 Z68 65),(R u65 Z68 65)⟩,Z948,Z2052,(R u121 Z3142 121)⟩,⟨(R u7 Z342 7),Z1213,Z2386,Z3473⟩,⟨Z579,(R u30 (R (R Z1521 u22 22) u29 29) 30),Z2630,Z3903⟩,⟨Z779,Z1825,Z2845,Z3986⟩⟩,⟨⟨⟨Z159,Z4106,Z159,Z159⟩,(R (R (R Z996 u18 18) u28 28) u148 148),(R u121 Z2109 121),Z3245⟩,⟨(R (R Z436 u74 74) u89 89),(R u57 Z1250 57),Z2434,Z3602⟩,⟨(R u93 Z637 93),Z1650,Z2657,Z3923⟩,⟨Z802,Z1868,(R u120 Z2911 120),(R Z4006 u22 22)⟩⟩,⟨⟨⟨Z189,Z4131,Z189,Z189⟩,(R u93 Z1064 93),Z2218,Z3320⟩,⟨Z462,(R (R Z1366 u28 28) u155 155),Z2475,Z3668⟩,⟨(R (R Z703 u74 74) u94 94),(R u101 (R u65 Z1703 65) 101),Z2700,Z3946⟩,⟨(R u65 Z849 65),(R u101 Z1901 101),(R u121 Z2935 121),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4068,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z916 82),(R u37 (R u7 Z1974 7) 37),(R u121 Z3036 121)⟩,⟨(R u71 Z321 71),(R u71 Z1167 71),(R u101 Z2311 101),Z3413⟩,⟨Z545,(R Z1446 u124 124),Z2547,Z3825⟩,⟨Z762,Z1765,Z2817,Z3970⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4088,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z958,(R u120 Z2056 120),(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u71 Z362 71),(R u120 Z1221 120),Z2394,Z3503⟩,⟨Z591,Z1562,Z2641,Z3909⟩,⟨Z787,(R (R Z1842 u44 44) u164 164),(R u120 Z2887 120),(R Z3990 u106 106)⟩⟩,⟨⟨⟨Z164,Z4113,Z164,Z164⟩,(R u82 Z1007 82),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3260 u95 95)⟩,⟨Z447,(R (R (R (R Z1312 u18 18) u28 28) u58 58) u154 154),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3613⟩,⟨(R u30 Z655 30),(R (R Z1654 u94 94) u95 95),(R u60 Z2667 60),Z3927⟩,⟨Z807,(R u37 Z1875 37),(R u57 Z2922 57),(R Z4010 u22 22)⟩⟩,⟨⟨⟨Z285,(R Z4135 u106 106),Z285,Z285⟩,Z1105,Z2222,Z3324⟩,⟨Z499,(R (R Z1390 u89 89) u95 95),Z2483,Z3691⟩,⟨(R u7 Z714 7),Z1724,(R u37 Z2712 37),Z3950⟩,⟨(R u82 Z895 82),(R u37 Z1908 37),(R u121 Z2940 121),Z4033⟩⟩⟩,⟨⟨⟨⟨Z35,Z4072,Z35,Z35⟩,Z921,(R u101 (R u71 Z2000 71) 101),(R u121 Z3040 121)⟩,⟨(R u71 Z330 71),Z1182,Z2370,Z3425⟩,⟨Z551,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u95 95),(R (R (R Z2565 u18 18) u58 58) u178 178),Z3895⟩,⟨Z769,Z1791,(R Z2830 u56 56),Z3974⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4092,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z967,(R u57 Z2067 57),Z3226⟩,⟨Z386,Z1225,Z2408,Z3546⟩,⟨(R Z596 u74 74),(R Z1574 u29 29),Z2645,Z3914⟩,⟨Z794,Z1850,(R u120 Z2893 120),Z3994⟩⟩,⟨⟨⟨Z181,Z4117,Z181,Z181⟩,(R u82 Z1011 82),Z2188,(R u120 Z3298 120)⟩,⟨Z453,Z1352,Z2463,Z3644⟩,⟨Z680,(R Z1658 u94 94),(R u120 Z2679 120),Z3937⟩,⟨Z811,(R u101 Z1889 101),(R u57 Z2926 57),Z4017⟩⟩,⟨⟨⟨Z290,Z4142,Z290,Z290⟩,(R Z1126 u94 94),Z2267,Z3352⟩,⟨Z514,Z1422,Z2487,Z3750⟩,⟨(R u7 Z723 7),Z1729,Z2748,Z3954⟩,⟨(R u82 Z902 82),(R u101 Z1934 101),(R (R (R Z2998 u106 106) u124 124) u126 126),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4043,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u82 Z907 82),(R u101 Z1939 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u7 Z306 7),Z4153,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1143 7),Z2276,Z3382⟩,⟨Z525,Z1431,(R u57 Z2499 57),Z3811⟩,⟨(R u71 Z740 71),Z1750,(R u120 Z2780 120),Z3962⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4080,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,Z943,(R Z2034 u56 56),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u7 Z339 7),Z1209,Z2382,Z3469⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u62 (R u30 Z1513 30) 62),(R Z2616 u179 179),Z3900⟩,⟨Z776,Z1818,(R u120 Z2839 120),Z3982⟩⟩,⟨⟨⟨Z156,Z4103,Z156,Z156⟩,(R (R (R Z992 u18 18) u28 28) u148 148),Z2086,(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z410 u137 137),(R u57 Z1239 57),Z2418,Z3559⟩,⟨(R u93 Z628 93),(R u30 Z1620 30),Z2651,Z3920⟩,⟨Z799,Z1865,(R u120 Z2908 120),(R Z4003 u22 22)⟩⟩,⟨⟨⟨Z186,Z4122,Z186,Z186⟩,(R u93 Z1054 93),Z2198,Z3317⟩,⟨Z459,(R (R Z1363 u28 28) u155 155),Z2471,Z3663⟩,⟨(R Z700 u74 74),(R u37 (R u1 Z1678 1) 37),Z2689,Z3942⟩,⟨(R u82 (R u65 Z840 65) 82),(R u101 Z1896 101),(R u121 Z2931 121),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4065,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u82 Z912 82),(R u37 (R u7 Z1962 7) 37),(R u57 Z3013 57)⟩,⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1158 71),(R u101 Z2304 101),Z3388⟩,⟨Z538,(R Z1442 u124 124),(R u121 Z2525 121),Z3821⟩,⟨(R Z754 u95 95),(R Z1760 u106 106),(R u120 Z2795 120),Z3967⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4085 u106 106),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,Z950,(R u120 Z2053 120),(R u121 Z3143 121)⟩,⟨(R u7 Z343 7),(R u120 Z1215 120),Z2388,Z3475⟩,⟨Z580,Z1558,Z2632,Z3904⟩,⟨Z780,Z1831,Z2850,Z3987⟩⟩,⟨⟨⟨Z160,Z4107,Z160,Z160⟩,(R u82 Z997 82),Z2126,Z3254⟩,⟨Z441,(R u57 Z1251 57),Z2435,Z3603⟩,⟨(R u93 Z644 93),Z1651,(R u60 Z2661 60),Z3924⟩,⟨Z803,Z1869,(R u57 Z2919 57),(R Z4007 u22 22)⟩⟩,⟨⟨⟨Z190,(R Z4132 u106 106),Z190,Z190⟩,(R u93 Z1067 93),Z2219,Z3321⟩,⟨Z493,Z1375,Z2477,Z3670⟩,⟨(R (R Z704 u74 74) u94 94),(R u101 (R u65 Z1704 65) 101),(R u37 Z2703 37),Z3947⟩,⟨(R u82 Z891 82),(R u101 (R Z1904 u69 69) 101),(R u121 Z2936 121),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4069,(R u65 Z32 65),(R u65 Z32 65)⟩,Z917,(R u101 (R u71 Z1988 71) 101),(R u121 Z3037 121)⟩,⟨(R u71 Z322 71),(R u71 Z1171 71),(R u101 Z2317 101),Z3417⟩,⟨Z546,(R u93 Z1493 93),Z2553,Z3854⟩,⟨Z764,Z1773,Z2821,(R Z3971 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4089,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z961,(R u120 Z2057 120),(R u62 (R u30 Z3167 30) 62)⟩,⟨(R u71 Z365 71),Z1222,Z2401,Z3519⟩,⟨(R Z593 u74 74),Z1563,Z2642,Z3910⟩,⟨Z788,(R (R Z1843 u44 44) u164 164),(R u120 Z2888 120),Z3991⟩⟩,⟨⟨⟨Z178,(R Z4114 u106 106),Z178,Z178⟩,(R u82 Z1008 82),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R Z3261 u95 95)⟩,⟨Z450,(R u82 Z1329 82),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3632⟩,⟨(R u30 Z658 30),(R (R Z1655 u94 94) u95 95),(R u120 Z2674 120),Z3928⟩,⟨Z808,(R u37 Z1879 37),(R u57 Z2923 57),(R Z4011 u22 22)⟩⟩,⟨⟨⟨Z287,(R Z4139 u106 106),Z287,Z287⟩,(R u82 Z1108 82),Z2254,Z3327⟩,⟨Z500,(R Z1391 u89 89),Z2484,Z3694⟩,⟨(R u7 Z716 7),Z1726,(R u101 Z2729 101),(R Z3951 u106 106)⟩,⟨(R u82 Z897 82),(R u37 Z1911 37),(R u121 Z2942 121),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4073,(R u1 Z37 1),(R u1 Z37 1)⟩,Z922,Z2011,(R u121 Z3041 121)⟩,⟨(R u71 Z331 71),Z1187,(R (R Z2376 u106 106) u126 126),Z3427⟩,⟨Z557,(R (R (R u93 Z1497 93) u94 94) u95 95),Z2588,Z3896⟩,⟨Z771,Z1799,(R u120 Z2833 120),Z3975⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4093,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z969,(R u57 Z2070 57),Z3227⟩,⟨Z387,(R u120 Z1226 120),Z2409,Z3548⟩,⟨Z597,Z1606,Z2646,Z3915⟩,⟨Z795,Z1851,(R u120 Z2896 120),Z3998⟩⟩,⟨⟨⟨Z182,Z4118,Z182,Z182⟩,Z1021,(R (R Z2191 u44 44) u171 171),(R u120 Z3299 120)⟩,⟨Z454,Z1353,Z2464,Z3645⟩,⟨Z682,Z1659,(R u120 Z2680 120),Z3938⟩,⟨(R u1 Z825 1),(R u101 Z1890 101),(R u57 Z2927 57),Z4019⟩⟩,⟨⟨⟨Z291,Z4146,Z291,Z291⟩,Z1129,(R (R Z2270 u106 106) u124 124),Z3353⟩,⟨Z515,Z1423,Z2488,Z3752⟩,⟨(R u7 Z725 7),Z1732,Z2753,Z3955⟩,⟨(R u82 Z903 82),(R u101 Z1935 101),Z2999,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4044,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u82 Z908 82),(R u101 Z1940 101),(R u57 Z3010 57)⟩,⟨⟨(R u7 Z314 7),Z4157,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1146 7),(R u37 Z2287 37),Z3384⟩,⟨Z526,Z1432,(R u57 Z2503 57),Z3813⟩,⟨(R u71 Z742 71),Z1751,(R u120 Z2783 120),Z3963⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4082,(R u65 Z65 65),(R u65 Z65 65)⟩,Z945,(R u120 Z2049 120),(R u57 Z3116 57)⟩,⟨(R u7 Z340 7),Z1210,Z2383,Z3471⟩,⟨Z577,(R u62 (R u30 Z1516 30) 62),(R Z2618 u179 179),(R Z3901 u22 22)⟩,⟨Z777,Z1819,(R u120 Z2841 120),Z3984⟩⟩,⟨⟨⟨Z157,Z4104,Z157,Z157⟩,(R (R (R Z994 u18 18) u28 28) u148 148),(R u121 Z2102 121),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u65 Z424 65),(R u57 Z1244 57),Z2430,Z3599⟩,⟨(R u93 Z631 93),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u60 Z2655 60),(R Z3921 u106 106)⟩,⟨Z800,Z1866,(R u120 Z2909 120),(R Z4004 u22 22)⟩⟩,⟨⟨⟨Z187,Z4123,Z187,Z187⟩,(R u93 Z1058 93),Z2214,Z3318⟩,⟨Z460,(R (R Z1364 u28 28) u155 155),Z2473,Z3665⟩,⟨(R (R Z701 u74 74) u94 94),(R u101 (R u65 Z1692 65) 101),(R u120 Z2692 120),Z3943⟩,⟨(R u82 (R u65 Z843 65) 82),(R u101 Z1898 101),(R u121 Z2932 121),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4066,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z913 82),(R u37 (R u7 Z1971 7) 37),(R u57 Z3014 57)⟩,⟨(R u71 Z319 71),(R u71 Z1161 71),(R u101 Z2307 101),Z3390⟩,⟨Z540,(R Z1444 u124 124),(R u121 Z2529 121),Z3823⟩,⟨Z758,(R Z1762 u106 106),(R Z2804 u126 126),Z3968⟩⟩,⟨⟨⟨Z88,(R Z4086 u106 106),Z88,Z88⟩,Z952,(R u120 Z2054 120),(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u7 Z344 7),(R u120 Z1217 120),Z2389,Z3500⟩,⟨Z582,Z1559,Z2633,Z3905⟩,⟨Z782,Z1837,Z2858,Z3988⟩⟩,⟨⟨⟨Z161,Z4108,Z161,Z161⟩,(R u82 Z999 82),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3258⟩,⟨Z443,(R Z1256 u29 29),Z2444,Z3604⟩,⟨(R Z647 u69 69),Z1652,(R u60 Z2662 60),Z3925⟩,⟨Z804,Z1870,(R u57 Z2920 57),(R (R Z4008 u22 22) u106 106)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),(R Z4133 u106 106),(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R Z1072 u69 69),Z2220,Z3322⟩,⟨Z496,(R (R Z1388 u89 89) u95 95),Z2480,Z3689⟩,⟨(R u7 Z710 7),Z1712,(R u37 Z2706 37),Z3948⟩,⟨(R u82 Z892 82),Z1905,(R u121 Z2937 121),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4070 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,Z918,(R u101 (R u71 Z1997 71) 101),(R u121 Z3038 121)⟩,⟨(R u71 Z327 71),(R u71 Z1174 71),Z2325,Z3420⟩,⟨Z547,(R (R (R u93 (R Z1494 u89 89) 93) u94 94) u95 95),(R (R Z2562 u58 58) u178 178),Z3866⟩,⟨Z765,Z1787,Z2824,Z3972⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4090,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z964,Z2059,(R (R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨(R u71 Z368 71),(R u120 Z1223 120),Z2404,Z3524⟩,⟨(R Z594 u74 74),Z1571,Z2643,Z3912⟩,⟨Z790,(R (R Z1844 u44 44) u164 164),(R u120 Z2889 120),Z3992⟩⟩,⟨⟨⟨Z179,(R Z4115 u106 106),Z179,Z179⟩,(R u82 Z1009 82),Z2170,(R Z3262 u95 95)⟩,⟨Z451,(R (R (R Z1337 u74 74) u89 89) u94 94),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3633⟩,⟨(R u30 Z664 30),(R (R Z1656 u94 94) u95 95),Z2676,Z3929⟩,⟨Z809,(R u37 Z1880 37),(R u57 Z2924 57),(R Z4012 u22 22)⟩⟩,⟨⟨⟨Z288,Z4140,Z288,Z288⟩,(R u82 Z1109 82),Z2256,Z3328⟩,⟨Z503,(R (R Z1393 u89 89) u95 95),Z2485,Z3696⟩,⟨(R u7 Z720 7),Z1727,(R u101 Z2736 101),Z3952⟩,⟨(R u82 Z899 82),(R u101 Z1932 101),(R u121 (R Z2945 u89 89) 121),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4074,(R u1 Z39 1),(R u1 Z39 1)⟩,Z926,Z2022,Z3105⟩,⟨(R u71 Z332 71),Z1199,(R (R Z2378 u106 106) u126 126),Z3430⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R u93 (R Z1498 u89 89) 93) u94 94),Z2594,Z3897⟩,⟨Z773,Z1813,(R u120 Z2834 120),Z3979⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4094,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z970,(R u57 Z2074 57),Z3231⟩,⟨(R u1 Z389 1),(R u120 Z1227 120),Z2411,Z3550⟩,⟨(R Z598 u74 74),(R u30 Z1608 30),Z2647,Z3916⟩,⟨Z796,Z1852,(R u120 Z2903 120),(R Z3999 u22 22)⟩⟩,⟨⟨⟨Z183,Z4119,Z183,Z183⟩,Z1023,(R (R Z2193 u44 44) u171 171),Z3300⟩,⟨Z455,Z1355,Z2465,Z3647⟩,⟨Z687,(R u37 (R u1 Z1666 1) 37),Z2683,Z3939⟩,⟨(R u1 Z827 1),(R u101 Z1891 101),(R u57 Z2928 57),Z4020⟩⟩,⟨⟨⟨Z293,Z4147,Z293,Z293⟩,(R u7 Z1135 7),(R (R Z2272 u106 106) u124 124),Z3357⟩,⟨Z519,Z1425,(R u57 Z2490 57),Z3754⟩,⟨(R Z728 u143 143),Z1734,(R u62 Z2758 62),Z3959⟩,⟨(R u82 Z904 82),(R u101 Z1936 101),(R u60 (R u57 Z3000 57) 60),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4045,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u82 Z909 82),Z1957,(R u57 Z3011 57)⟩,⟨⟨(R u7 Z315 7),Z4161,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1148 7),(R u37 Z2291 37),Z3385⟩,⟨Z529,Z1434,(R u121 Z2516 121),Z3814⟩,⟨(R u71 Z746 71),Z1754,(R u120 Z2791 120),Z3965⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4083,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,Z947,(R u120 Z2051 120),(R u57 Z3117 57)⟩,⟨(R u7 Z341 7),(R u120 Z1212 120),Z2385,Z3472⟩,⟨Z578,(R u62 (R u30 Z1519 30) 62),(R Z2619 u179 179),(R Z3902 u22 22)⟩,⟨Z778,Z1822,Z2843,Z3985⟩⟩,⟨⟨⟨Z158,(R Z4105 u106 106),Z158,Z158⟩,(R (R Z995 u28 28) u148 148),(R u121 Z2106 121),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u65 Z431 65),(R u57 Z1245 57),Z2432,Z3601⟩,⟨(R u93 Z635 93),Z1649,(R u60 Z2656 60),(R Z3922 u106 106)⟩,⟨Z801,Z1867,(R u120 Z2910 120),(R Z4005 u22 22)⟩⟩,⟨⟨⟨Z188,Z4130,Z188,Z188⟩,(R u93 Z1060 93),Z2217,Z3319⟩,⟨Z461,(R (R Z1365 u28 28) u155 155),Z2474,Z3666⟩,⟨(R Z702 u94 94),(R u101 (R u65 Z1698 65) 101),(R Z2697 u124 124),Z3945⟩,⟨(R u82 (R u65 Z847 65) 82),(R u101 Z1899 101),(R u121 Z2933 121),(R Z4025 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4067,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z914 82),(R u37 (R u7 Z1973 7) 37),(R u57 Z3015 57)⟩,⟨(R u71 Z320 71),(R u71 Z1165 71),(R u101 Z2310 101),Z3412⟩,⟨Z541,(R Z1445 u124 124),Z2541,Z3824⟩,⟨Z759,(R Z1763 u106 106),Z2806,Z3969⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4087,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z954,Z2055,(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u71 Z361 71),Z1219,Z2392,Z3501⟩,⟨Z590,Z1560,Z2637,Z3906⟩,⟨Z785,(R (R Z1839 u44 44) u164 164),(R u120 Z2886 120),Z3989⟩⟩,⟨⟨⟨Z163,Z4109,Z163,Z163⟩,Z1001,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R Z3259 u95 95)⟩,⟨Z444,Z1288,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3610⟩,⟨Z652,(R (R Z1653 u94 94) u95 95),Z2663,Z3926⟩,⟨Z806,(R u37 Z1873 37),(R u57 Z2921 57),(R Z4009 u22 22)⟩⟩,⟨⟨⟨Z284,(R Z4134 u106 106),Z284,Z284⟩,(R u82 Z1103 82),Z2221,Z3323⟩,⟨Z497,(R (R Z1389 u89 89) u95 95),Z2482,Z3690⟩,⟨(R u7 Z713 7),Z1723,(R u37 Z2710 37),Z3949⟩,⟨(R u82 Z894 82),(R u37 Z1906 37),(R u121 Z2939 121),Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4071,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z919,(R u101 (R u71 Z1999 71) 101),(R u121 Z3039 121)⟩,⟨(R u71 Z328 71),(R Z1177 u95 95),Z2359,Z3424⟩,⟨Z548,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u95 95),(R (R (R Z2563 u18 18) u58 58) u178 178),Z3868⟩,⟨Z768,Z1788,(R Z2829 u56 56),Z3973⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4091,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z966,Z2064,Z3211⟩,⟨(R u71 Z369 71),(R u120 Z1224 120),Z2406,Z3545⟩,⟨(R Z595 u74 74),Z1572,Z2644,Z3913⟩,⟨Z791,Z1849,(R u120 Z2890 120),Z3993⟩⟩,⟨⟨⟨Z180,Z4116,Z180,Z180⟩,(R u82 Z1010 82),Z2185,(R Z3263 u95 95)⟩,⟨Z452,Z1341,Z2462,Z3635⟩,⟨(R (R Z674 u46 46) u142 142),(R Z1657 u95 95),Z2677,Z3930⟩,⟨Z810,(R u37 (R Z1888 u5 5) 37),(R u57 Z2925 57),(R Z4016 u22 22)⟩⟩,⟨⟨⟨Z289,Z4141,Z289,Z289⟩,Z1112,Z2258,Z3351⟩,⟨Z512,Z1421,Z2486,Z3703⟩,⟨(R u7 Z722 7),Z1728,(R u101 Z2742 101),Z3953⟩,⟨(R u82 Z901 82),(R u101 Z1933 101),(R u121 Z2981 121),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4078,(R u1 Z42 1),(R u1 Z42 1)⟩,Z932,Z2026,(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R Z1205 u22 22) u56 56),(R (R Z2380 u106 106) u126 126),Z3443⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R u93 (R Z1499 u89 89) 93) u95 95),Z2613,Z3898⟩,⟨Z774,Z1814,(R u120 Z2836 120),(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z141,Z4101,Z141,Z141⟩,Z976,(R u57 Z2076 57),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u1 Z395 1),(R u120 Z1228 120),Z2414,Z3551⟩,⟨Z599,(R u30 Z1609 30),(R u60 Z2649 60),Z3918⟩,⟨Z797,Z1853,(R u120 Z2906 120),(R Z4000 u22 22)⟩⟩,⟨⟨⟨Z184,Z4120,Z184,Z184⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),(R (R Z2194 u44 44) u171 171),(R u120 Z3310 120)⟩,⟨Z456,Z1358,Z2468,Z3651⟩,⟨Z693,(R u37 (R u1 Z1672 1) 37),(R u120 Z2685 120),Z3940⟩,⟨(R u1 Z828 1),(R u101 Z1892 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4021⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4148,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1137 7),(R (R Z2273 u106 106) u124 124),Z3359⟩,⟨Z522,Z1426,(R u57 Z2493 57),Z3756⟩,⟨(R u71 Z733 71),Z1735,(R u62 Z2770 62),Z3960⟩,⟨(R u82 Z905 82),(R u101 Z1937 101),(R u60 (R u57 Z3001 57) 60),(R Z4041 u106 106)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
