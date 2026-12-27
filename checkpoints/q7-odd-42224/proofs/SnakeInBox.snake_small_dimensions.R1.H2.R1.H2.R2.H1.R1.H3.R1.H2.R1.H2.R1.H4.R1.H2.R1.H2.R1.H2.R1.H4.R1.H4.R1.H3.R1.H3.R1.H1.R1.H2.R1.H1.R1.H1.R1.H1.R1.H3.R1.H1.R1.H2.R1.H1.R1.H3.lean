import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2480239 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 1433647) (lf 1062977070778040484) (lf 1409103)) (node (lf 14026940553) (lf 516157) (lf 139104127590573) (lf 16107044943)) (node (lf 51131384569877) (lf 8560262138234951729288) (lf 141304358772929) (lf 51131384569877)) (node (lf 11476983971) (lf 123159866687688) (lf 1474695) (lf 11476983971))) (node (node (lf 10000375941) (lf 8781505959783715651750) (lf 7047274597) (lf 15033860192)) (node (lf 1946329093) (lf 1581121) (lf 9372026984762097385646) (lf 131956697071716)) (node (lf 6375596055) (lf 7315529805) (lf 3178761) (lf 6375596055)) (node (lf 125905424130181) (lf 139103322218701) (lf 11543969816) (lf 125905424130181))) (node (node (lf 92919001325701) (lf 106114751766697) (lf 132506789404901) (lf 2064566)) (node (lf 118209782161559) (lf 140750441808032) (lf 9445818464107209818288) (lf 118209782161559)) (node (lf 53330676293661) (lf 1712209) (lf 3350935) (lf 53330676293661)) (node (lf 127005875364007) (lf 8265145767599913156766) (lf 12215091228) (lf 127005875364007))) (node (node (lf 253969) (lf 12148162724) (lf 15772442795) (lf 15033983072)) (node (lf 88520954912905) (lf 56630687899719) (lf 141304224653533) (lf 88520954912905)) (node (lf 106113677861009) (lf 753684) (lf 3277151) (lf 106113677861009)) (node (lf 1044928033423917192) (lf 9445746397715736690848) (lf 13087604776) (lf 1044928033423917192)))) (node (node (node (lf 1597573) (lf 7449468971) (lf 1892455) (lf 15302230116)) (node (lf 7674638256168252833928) (lf 173727132655644) (lf 62129856897071) (lf 2080847)) (node (lf 86322065875085) (lf 1695949) (lf 141303419248833) (lf 86322065875085)) (node (lf 55528088969251) (lf 14832853147) (lf 13422878792) (lf 55528088969251))) (node (node (lf 13221798021) (lf 62126769446959) (lf 7047274569) (lf 2064564)) (node (lf 86321931657349) (lf 35738221944865) (lf 62129722499121) (lf 16913317990)) (node (lf 14966595743) (lf 14832771277) (lf 3162383) (lf 14966595743)) (node (lf 8412490009117514285188) (lf 1008927827197264028) (lf 13087473688) (lf 8412490009117514285188))) (node (node (lf 110511187435657) (lf 132504104607917) (lf 132506789404841) (lf 12885549120)) (node (lf 1253401) (lf 1859779) (lf 2023635) (lf 1253401)) (node (lf 53330676293649) (lf 101553310987325458780586000) (lf 3342663) (lf 53330676293649)) (node (lf 26940786647049) (lf 53332689952801) (lf 13892812828) (lf 26940786647049))) (node (node (lf 1216014783430770704) (lf 12148048020) (lf 200118633341004) (lf 2064579)) (node (lf 972865490711134344) (lf 7896134315035445444742) (lf 16980476124) (lf 972865490711134344)) (node (lf 8265006124671624773784) (lf 6308945990) (lf 3195245) (lf 8265006124671624773784)) (node (lf 129204361732267) (lf 15772475619) (lf 117659019165736) (lf 129204361732267)))) (node (node (node (lf 1597603) (lf 11879702699) (lf 9076870068535266394310) (lf 2080940)) (node (lf 14161191059) (lf 106115691372719) (lf 140203907735787) (lf 131955757547606)) (node (lf 990879889489084564) (lf 1794255) (lf 3162371) (lf 990879889489084564)) (node (lf 125905424130211) (lf 1810525) (lf 15033491552) (lf 125905424130211))) (node (node (lf 1630343) (lf 62126769446929) (lf 62129454227497) (lf 13423263816)) (node (lf 702645114753925252) (lf 292768064666468384) (lf 508967238012370992) (lf 2081020)) (node (lf 1318945) (lf 663631) (lf 3293455) (lf 1318945)) (node (lf 56628003282983) (lf 53332690001951) (lf 125354526933016) (lf 56628003282983))) (node (node (lf 1155085) (lf 132503030800529) (lf 128108474212521) (lf 125357211287616)) (node (lf 17593863946260) (lf 6778560517) (lf 1728691) (lf 17593863946260)) (node (lf 106113677910169) (lf 123709085524113) (lf 3260747) (lf 106113677910169)) (node (lf 468400752277356552) (lf 53332622835744) (lf 126454307012636) (lf 468400752277356552))) (node (node (lf 927837191354318982) (lf 105015642742935) (lf 139104127639781) (lf 126457259802696)) (node (lf 120407060603027) (lf 468418346611163204) (lf 1153061708849987774) (lf 120407060603027)) (node (lf 2617548835) (lf 8191327264458147414166) (lf 3309935) (lf 2617548835)) (node (lf 128654538793122) (lf 59930162274341) (lf 131952670539816) (lf 128654538793122)))) (node (node (node (lf 4630814725) (lf 11745452199) (lf 9076870068535266164902) (lf 13423247432)) (node (lf 1677893651) (lf 140200686117023) (lf 140203773452463) (lf 126458870415456)) (node (lf 1302559) (lf 1925339) (lf 3252619) (lf 1302559)) (node (lf 95119098552453) (lf 1567305453124812828) (lf 2064519) (lf 95119098552453))) (node (node (lf 40134926082057) (lf 132503030849709) (lf 7584161865) (lf 15033876576)) (node (lf 47830836387863) (lf 106115624206496) (lf 141303419314385) (lf 47830836387863)) (node (lf 53330676293663) (lf 1712335) (lf 3195163) (lf 53330676293663)) (node (lf 100617059377319) (lf 140202833862871) (lf 17046896664) (lf 100617059377319))) (node (node (lf 112710479126669) (lf 12148170915) (lf 16040960235) (lf 17047224384)) (node (lf 88520954929301) (lf 125907571875973) (lf 17114783927) (lf 88520954929301)) (node (lf 106113677893785) (lf 14698602707) (lf 3244369) (lf 106113677893785)) (node (lf 97318121808009) (lf 141302345441441) (lf 11544100904) (lf 97318121808009))) (node (node (lf 5436088337) (lf 1107989974220161174) (lf 139104396091597) (lf 14362001487)) (node (lf 51129237069845) (lf 128107668906183) (lf 141304359002337) (lf 51129237069845)) (node (lf 11208532131) (lf 9076798001593970114710) (lf 10201653272) (lf 11208532131)) (node (lf 8707655931444491223180) (lf 486445941139210276) (lf 1491116) (lf 8707655931444491223180))))) (node (node (node (node (lf 1106053) (lf 4228259887) (lf 1044961022799544484) (lf 1695916)) (node (lf 11879587985) (lf 499755) (lf 139104127393965) (lf 16107823216)) (node (lf 3394471143134332141588) (lf 8560262142083443769480) (lf 141304224686305) (lf 3394471143134332141588)) (node (lf 15235080355) (lf 123159866687640) (lf 1491079) (lf 15235080355))) (node (node (lf 11074117765) (lf 1450033) (lf 57731273498697) (lf 15302295652)) (node (lf 86321931657363) (lf 35738356260913) (lf 1974385) (lf 16913301604)) (node (lf 6375858207) (lf 6241755205) (lf 3211529) (lf 6375858207)) (node (lf 99517413499013) (lf 123709890863261) (lf 12080840728) (lf 99517413499013))) (node (node (lf 110511187370117) (lf 97318390276241) (lf 128108608659657) (lf 2080950)) (node (lf 100615985488019) (lf 1614019) (lf 9445818464106941382832) (lf 100615985488019)) (node (lf 35736342700049) (lf 62128917192781) (lf 3178821) (lf 35736342700049)) (node (lf 8486285992611741450374) (lf 9371954918371161129118) (lf 105563585773596) (lf 8486285992611741450374))) (node (node (lf 647185) (lf 12148162708) (lf 1071986469458690218) (lf 15302418532)) (node (lf 720660063086346376) (lf 1468220762757857351) (lf 140754468831452) (lf 720660063086346376)) (node (lf 123705863905425) (lf 557076) (lf 3318163) (lf 123705863905425)) (node (lf 1044931881915957384) (lf 9445746396616225063072) (lf 109962437656616) (lf 1044931881915957384)))) (node (node (node (lf 1335431) (lf 4228243495) (lf 60480119693382) (lf 15436447846)) (node (lf 1204243) (lf 1564735) (lf 1648379043718479918) (lf 2080975)) (node (lf 121506572230797) (lf 1679555) (lf 1157564759124345056) (lf 121506572230797)) (node (lf 55528088969221) (lf 14967070931) (lf 1105999) (lf 55528088969221))) (node (node (lf 1122439) (lf 35737416572945) (lf 7047274537) (lf 2080948)) (node (lf 99516339658901) (lf 292768064666468384) (lf 508967238281003088) (lf 17047535718)) (node (lf 12819095707) (lf 14832738501) (lf 3211535) (lf 12819095707)) (node (lf 1368103) (lf 1135030266232520860) (lf 10201194520) (lf 1368103))) (node (node (lf 110512261177481) (lf 132503030833297) (lf 128108608430249) (lf 13893107776)) (node (lf 18143619768341) (lf 1613893) (lf 2023603) (lf 18143619768341)) (node (lf 88521357631641) (lf 101553901283135817486237712) (lf 3162443) (lf 88521357631641)) (node (lf 468400752277372964) (lf 53332555735073) (lf 117658213859356) (lf 468400752277372964))) (node (node (lf 1302673) (lf 105015642841255) (lf 200118431940684) (lf 2080963)) (node (lf 972865490711117960) (lf 8486430125394151096454) (lf 140754468831452) (lf 972865490711117960)) (node (lf 8265006124671624741008) (lf 6308945942) (lf 3244397) (lf 8265006124671624741008)) (node (lf 129204227498147) (lf 15504007331) (lf 123156577386536) (lf 129204227498147)))) (node (node (node (lf 873787397950718084) (lf 11879702695) (lf 9076870068535266394278) (lf 1491124)) (node (lf 10403111059) (lf 106115691372703) (lf 140203907735783) (lf 16913186902)) (node (lf 990879889489084556) (lf 1925327) (lf 3187075) (lf 990879889489084556)) (node (lf 99517413499043) (lf 6510321741) (lf 15301927012) (lf 99517413499043))) (node (node (lf 1122313) (lf 11216124826914795094032) (lf 7047258185) (lf 1491023)) (node (lf 1237015) (lf 35738289045536) (lf 508966138500743216) (lf 1237015)) (node (lf 35736342749213) (lf 647239) (lf 3326223) (lf 35736342749213)) (node (lf 1324114368627269666) (lf 1576312652513787934) (lf 126454038577176) (lf 1324114368627269666))) (node (node (lf 86321394720901) (lf 132504104607889) (lf 132506789159081) (lf 126456722931776)) (node (lf 13745371906056) (lf 11953940561512800755716) (lf 135255098540210) (lf 13745371906056)) (node (lf 123705863954585) (lf 132505178546321) (lf 3342667) (lf 123705863954585)) (node (lf 97318121824421) (lf 53332488618016) (lf 131951865233436) (lf 97318121824421))) (node (node (lf 1187857) (lf 135802505322663) (lf 139104127639725) (lf 131954818023496)) (node (lf 119857371906203) (lf 468414498119122952) (lf 1153061708313116862) (lf 119857371906203)) (node (lf 2885984291) (lf 9076798002144061571222) (lf 3252619) (lf 2885984291)) (node (lf 130303739076749) (lf 59380608049220) (lf 16912810024) (lf 130303739076749)))) (node (node (node (lf 10000343173) (lf 12819226791) (lf 9076870067985174806694) (lf 1474639)) (node (lf 1946329107) (lf 140200551833775) (lf 9372026984762366017742) (lf 131956428636256)) (node (lf 2214846487) (lf 1053962173398220994) (lf 3285391) (lf 2214846487)) (node (lf 125905692598437) (lf 139103322218715) (lf 2080903) (lf 125905692598437))) (node (node (lf 9740205143287027277828) (lf 106114751783081) (lf 7584161833) (lf 15302312036)) (node (lf 1252047977422446610) (lf 140750441922736) (lf 9445818464107210014928) (lf 1252047977422446610)) (node (lf 35736342732825) (lf 1695943) (lf 3227943) (lf 35736342732825)) (node (lf 127005338443943) (lf 123710025162911) (lf 92369446043676) (lf 127005338443943))) (node (node (lf 95118293049477) (lf 12148170899) (lf 15906726115) (lf 13423370312)) (node (lf 84122774184073) (lf 918844288368394372) (lf 16577781975) (lf 84122774184073)) (node (lf 123705863938201) (lf 14430134419) (lf 3178845) (lf 123705863938201)) (node (lf 128104447385737) (lf 141302345375905) (lf 12080971816) (lf 128104447385737))) (node (node (lf 5436219409) (lf 1107986125593821334) (lf 139104396091565) (lf 15033172047)) (node (lf 33537319477269) (lf 8560262142083443769540) (lf 141304359002305) (lf 33537319477269)) (node (lf 11476967587) (lf 123709622509721) (lf 10470088732) (lf 11476967587)) (node (lf 1062946280693907596) (lf 130307497681061) (lf 12886310976) (lf 1062946280693907596))))) (node (node (node (node (lf 1204357) (lf 7449485359) (lf 1062975421309026468) (lf 14362706006)) (node (lf 14027071633) (lf 34088887336986) (lf 8855504637150434525356) (lf 2064463)) (node (lf 3394471143134332092428) (lf 647245) (lf 141304224686273) (lf 3394471143134332092428)) (node (lf 15235113123) (lf 123159866572952) (lf 12886007872) (lf 15235113123))) (node (node (lf 11074183301) (lf 35737416622121) (lf 7584161895) (lf 15436513382)) (node (lf 99516071190675) (lf 35738356260897) (lf 62129856946257) (lf 17047519332)) (node (lf 10805829783) (lf 7315497029) (lf 3227913) (lf 10805829783)) (node (lf 125906229502117) (lf 139103322218653) (lf 12215058456) (lf 125906229502117))) (node (node (lf 110512261111941) (lf 132503030833321) (lf 128108608659625) (lf 13087801408)) (node (lf 118209782145171) (lf 1630403) (lf 9445818463007429755056) (lf 118209782145171)) (node (lf 53328528744465) (lf 62128917192777) (lf 3211591) (lf 53328528744465)) (node (lf 1384489) (lf 1843297) (lf 13087506460) (lf 1384489))) (node (node (lf 647199) (lf 99517749035156) (lf 1941613) (lf 15436636262)) (node (lf 972865490711134356) (lf 1468229558850879559) (lf 17181941996) (lf 972865490711134356)) (node (lf 123708011454617) (lf 6174572564) (lf 3342687) (lf 123708011454617)) (node (lf 1044931881915941000) (lf 15504023779) (lf 11274936360) (lf 1044931881915941000)))) (node (node (node (lf 1335443) (lf 7449468967) (lf 60480119693350) (lf 16107536496)) (node (lf 1812127763) (lf 4362592303) (lf 1648378493358686254) (lf 123159664394326)) (node (lf 121506572181645) (lf 1794253) (lf 1157564758318907584) (lf 121506572181645)) (node (lf 95119098552483) (lf 14967070875) (lf 1695879) (lf 95119098552483))) (node (node (lf 1237127) (lf 62126769446953) (lf 7584161893) (lf 12886392896)) (node (lf 99516071190661) (lf 35738289143856) (lf 508967238281003056) (lf 16913399920)) (node (lf 14966579355) (lf 15906611405) (lf 3244303) (lf 14966579355)) (node (lf 25841275035683) (lf 1135030266232406172) (lf 13892780056) (lf 25841275035683))) (node (node (lf 110512261243017) (lf 106114751733905) (lf 132506789388489) (lf 117660629778496)) (node (lf 13745439023113) (lf 6778593349) (lf 1859795) (lf 13745439023113)) (node (lf 106113677910173) (lf 132506252353741) (lf 3195211) (lf 106113677910173)) (node (lf 468396903785332744) (lf 53332622934096) (lf 123155772080156) (lf 468396903785332744))) (node (node (lf 1433745) (lf 105015642841239) (lf 139104396091627) (lf 13422420040)) (node (lf 1270031589472165906) (lf 8486466157489704943750) (lf 1153061708850118878) (lf 1270031589472165906)) (node (lf 8265006124671490523280) (lf 5839044630) (lf 3309933) (lf 8265006124671490523280)) (node (lf 95669055742114) (lf 15772442787) (lf 125355600674856) (lf 95669055742114)))) (node (node (node (lf 2483101701) (lf 12819243183) (lf 8781695141208057757862) (lf 12886376512)) (node (lf 7748434236364146507923) (lf 140200686117047) (lf 140203907735727) (lf 17047404630)) (node (lf 990878240020267148) (lf 1794243) (lf 3195139) (lf 990878240020267148)) (node (lf 125906229436579) (lf 6510321693) (lf 15436144742) (lf 125906229436579))) (node (node (lf 22541666164741) (lf 97318524526761) (lf 7047258153) (lf 1695926)) (node (lf 17044108140563) (lf 35738154827808) (lf 141303419363565) (lf 17044108140563)) (node (lf 35736342749209) (lf 778319) (lf 3211543) (lf 35736342749209)) (node (lf 100616656707747) (lf 1576312102153994270) (lf 131951596797976) (lf 100616656707747))) (node (node (lf 95117487743109) (lf 8855301943827497287824) (lf 1080992019110461640) (lf 131954281152576)) (node (lf 17593863946248) (lf 125907840344261) (lf 17114783975) (lf 17593863946248)) (node (lf 123708011454623) (lf 132506252353681) (lf 3178833) (lf 123708011454623)) (node (lf 92919941079177) (lf 123710025212065) (lf 16912711708) (lf 92919941079177))) (node (node (lf 1140957193) (lf 855784546461073558) (lf 139104396091621) (lf 16913072200)) (node (lf 119857371898002) (lf 468418346611146760) (lf 1148553160883421374) (lf 119857371898002)) (node (lf 2886000675) (lf 9076770979996205891734) (lf 3187075) (lf 2886000675)) (node (lf 792728653582860428) (lf 59380608049188) (lf 17047027752) (lf 792728653582860428)))) (node (node (node (lf 11074084997) (lf 16040452263) (lf 1908841) (lf 1695924)) (node (lf 1946361877) (lf 140200551833759) (lf 8855513644349823500462) (lf 16913268832)) (node (lf 2080595991) (lf 5436448837) (lf 3326211) (lf 2080595991)) (node (lf 99517145063557) (lf 123709890977949) (lf 85772107743256) (lf 99517145063557))) (node (node (lf 9740205152083120300036) (lf 132503030849705) (lf 62129453998121) (lf 15436529766)) (node (lf 100615582834835) (lf 140750441922720) (lf 9445818464107210014896) (lf 100615582834835)) (node (lf 53328528777241) (lf 1827023) (lf 3178801) (lf 53328528777241)) (node (lf 127005875314855) (lf 140202833862815) (lf 11544002588) (lf 127005875314855))) (node (node (lf 112711552966797) (lf 12282388643) (lf 16040943843) (lf 1597519)) (node (lf 88520954929289) (lf 1026932878448541828) (lf 16577781943) (lf 88520954929289)) (node (lf 106113677893777) (lf 6241689621) (lf 3277149) (lf 106113677893777)) (node (lf 792726454291169416) (lf 9445746397716005191888) (lf 12215189544) (lf 792726454291169416))) (node (node (lf 2951695242168969035784) (lf 1107989974220062870) (lf 132507057627309) (lf 15034081376)) (node (lf 51129505521685) (lf 7969930299079227113608) (lf 141304358904033) (lf 51129505521685)) (node (lf 12013838499) (lf 119311441666201) (lf 11275395112) (lf 12013838499)) (node (lf 1062944631225090188) (lf 130307766132901) (lf 1597612) (lf 1062944631225090188))))) (node (node (node (node (lf 1335429) (lf 3154468903) (lf 1062977070777794724) (lf 15033794656)) (node (lf 14027202705) (lf 4362575901) (lf 1957999) (lf 2064591)) (node (lf 88521223397525) (lf 22146564172) (lf 141304224555201) (lf 88521223397525)) (node (lf 1351717) (lf 14967087323) (lf 1597575) (lf 1351717))) (node (node (lf 13221666949) (lf 62125695688745) (lf 62129454243881) (lf 16107602032)) (node (lf 99516339626131) (lf 35738356162593) (lf 62129856716849) (lf 131956831289446)) (node (lf 12819112095) (lf 7315628109) (lf 3326217) (lf 12819112095)) (node (lf 125906229436549) (lf 139103053652125) (lf 105563317338136) (lf 125906229436549))) (node (node (lf 92919001391241) (lf 106114751766673) (lf 132506789404873) (lf 109964048269376)) (node (lf 118209782210711) (lf 1728707) (lf 2023651) (lf 118209782210711)) (node (lf 53330676293657) (lf 62128917192721) (lf 3227975) (lf 53330676293657)) (node (lf 26940786663433) (lf 53332690051153) (lf 10469629980) (lf 26940786663433))) (node (node (lf 647215) (lf 99517749035156) (lf 62129722662989) (lf 16107724912)) (node (lf 972861642219094152) (lf 127008023060679) (lf 17181941980) (lf 972861642219094152)) (node (lf 123708011454609) (lf 1761367) (lf 3178861) (lf 123708011454609)) (node (lf 3154468899) (lf 15369789603) (lf 13892911144) (lf 3154468899)))) (node (node (node (lf 1597587) (lf 7449600047) (lf 57181517430822) (lf 2064556)) (node (lf 10134659219) (lf 4362592287) (lf 132507192090855) (lf 125358687682646)) (node (lf 720662262378037388) (lf 1925325) (lf 1157563658807279808) (lf 720662262378037388)) (node (lf 99517145063587) (lf 999920078253867162) (lf 14362402902) (lf 99517145063587))) (node (node (lf 1368199) (lf 62125695639569) (lf 62129454227529) (lf 1597622)) (node (lf 99516339626117) (lf 35738289143840) (lf 4169459615997977296944) (lf 17047617648)) (node (lf 14966841503) (lf 15906480269) (lf 3260687) (lf 14966841503)) (node (lf 56627600613411) (lf 1826911) (lf 123155503644696) (lf 56627600613411))) (node (node (lf 6198790635083801870468) (lf 132504104607913) (lf 132506789388457) (lf 123158187999296)) (node (lf 18143619751945) (lf 6778626117) (lf 1859763) (lf 18143619751945)) (node (lf 123705863954589) (lf 132506252353737) (lf 3244363) (lf 123705863954589)) (node (lf 468400752277372936) (lf 53332622934048) (lf 125354795368476) (lf 468400752277372936))) (node (node (lf 1433759) (lf 100617327796375) (lf 132507057873069) (lf 117661166649416)) (node (lf 87421711769747) (lf 40136939708425) (lf 1153061708850118846) (lf 87421711769747)) (node (lf 1335331) (lf 9076798002144061571270) (lf 3285391) (lf 1335331)) (node (lf 128654404575394) (lf 8634112179769926238370) (lf 126455112319016) (lf 128654404575394)))) (node (node (node (lf 4630585349) (lf 16040468655) (lf 9076843046387410583718) (lf 1597620)) (node (lf 1220629) (lf 140200686117039) (lf 140203773485287) (lf 125359358771296)) (node (lf 990879889489035404) (lf 1925315) (lf 3227907) (lf 990879889489035404)) (node (lf 99517413531813) (lf 6241755165) (lf 16107233392) (lf 99517413531813))) (node (node (lf 22541666230281) (lf 106114751783085) (lf 57731139051561) (lf 14362787926)) (node (lf 47830433718291) (lf 141300197744817) (lf 132507192107217) (lf 47830433718291)) (node (lf 53328528793625) (lf 909391) (lf 3277079) (lf 53328528793625)) (node (lf 127004935774371) (lf 140202833862875) (lf 16912678936) (lf 127004935774371))) (node (node (lf 95118293082253) (lf 12282405043) (lf 1080992019110461608) (lf 16913006656)) (node (lf 17593863929864) (lf 112713432342661) (lf 17114783959) (lf 17593863929864)) (node (lf 88521223381137) (lf 8855446076609906966672) (lf 3211601) (lf 88521223381137)) (node (lf 97318121824393) (lf 141302345490593) (lf 17046929436) (lf 97318121824393))) (node (node (lf 5435957257) (lf 1107989974220161190) (lf 132507057823917) (lf 17047289928)) (node (lf 1286173) (lf 119311039013063) (lf 141304359002353) (lf 1286173)) (node (lf 23092294615075) (lf 9076798002144061472918) (lf 3219847) (lf 23092294615075)) (node (lf 1062946280693907620) (lf 57181383196708) (lf 1474732) (lf 1062946280693907620)))) (node (node (node (lf 13221568645) (lf 16040583343) (lf 62129454243941) (lf 14362771542)) (node (lf 1677893637) (lf 864796144030826654) (lf 9372026984762365821102) (lf 17047486560)) (node (lf 4228112407) (lf 6241787981) (lf 3350935) (lf 4228112407)) (node (lf 125906229469349) (lf 139103053766813) (lf 92369177608216) (lf 125906229469349))) (node (node (lf 92918464454789) (lf 132504104607919) (lf 7047028777) (lf 16107618416)) (node (lf 100615985504407) (lf 1153027620231053472) (lf 8892402629997261095088) (lf 100615985504407)) (node (lf 35736342732817) (lf 1958095) (lf 3326269) (lf 35736342732817)) (node (lf 127005875298467) (lf 140202699612375) (lf 12080873500) (lf 127005875298467))) (node (node (lf 918828891648401540) (lf 12282388627) (lf 16040943787) (lf 14362894422)) (node (lf 119307817394327) (lf 1630279) (lf 16577650871) (lf 119307817394327)) (node (lf 123705863938193) (lf 753732) (lf 3211615) (lf 123705863938193)) (node (lf 1044931881915957412) (lf 9445746397716005126304) (lf 105564391079976) (lf 1044931881915957412))) (node (node (lf 10805715081) (lf 9076653868811560468630) (lf 139104127590605) (lf 15301640271)) (node (lf 51131384602653) (lf 8560226109437932765320) (lf 141304358904001) (lf 51131384602653)) (node (lf 15235063971) (lf 123709622395033) (lf 1409159) (lf 15235063971)) (node (lf 1062946280693858444) (lf 1062977070778040516) (lf 13423181896) (lf 1062946280693858444))))))
set_option maxRecDepth 524288 in
private def p2480239 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3423d1c14500fb00dc117834700f91e861fc82cf0a611e662f387988f3f045c382805b0ad2096c13381f309d11e760d182688f37119c2a747998012004400785688f2f0a4c11f43ff86960f4216ac2d508860ffa3cac06f00d609523c9c2c1057a0a4c3aa46998f0a1a623c8c5bd0f0a181a3c7c1ab016609fa32dc64b0cb5164e00485928f1b144c2aa465d8c3a19723c5c45909390bd616682f48f13051c09d85cc8f0f18d40088009001e16223c2c09d0e8d086e10d81c28e3b0694130466b87260c1a334c34107bd199e28e854705c910de21b8665859a0fda331c47b09d5198601b814501ad197e01c843d03a11786301860d08f200242f0465d8022003c00485868cb7004400780090b09191612c858a8c5f096c05382628c2f0d0c36a45fd822e044c05380f48bc3003c00885628b8b08b415945a9830e1ada2c9c011001e15da2c8c2870b79104626a84970821163e24b83e908c510662a08518882b105426384188027165c009458d8b22196a2c5c5990c8915e62bc85a88b13160c31745858b0a185a2c3c5810bf915fe2c785e08af716542e245778af615da2bac5930ae915ce2cd85728ad315f42b445638afe158a2a6c5890a990cee19d871c8637163418d45418b161502162c03105890bb619d82ec85d30cec17442eb86760baa172c33305c90b8e19982e28637161c18d401180220c6a004c0090635003e007831a8027199c009465b8cc2004a322c669002516a62d480128c5f18bc00946178c8a004a2fec6170025178632f80128b8b199400945778b8a004a2bac663002515ce33580128ad3178400945638bfa004a2a6c65b0025150632e8012862b0c5400942c5858a004a163c2c700250c2e185801285870b0c00942c98592004a000c541000114fe2a0853e8a4f150429340698ac601a229dc5730a75151e2b985468a6315dc2a645158aee1452296c5770ad114a62ba852880d314c403445298a5201a228ec52d00d1000628e80008e4710841fa471d858a1c72382c2590e091c2e227870a89170cdc245434b86620d2a246c33709190ed619a83b487670cd41d9434986620d2237fc33f0e450d5e12c86fe85b70b0c16d433986720d5a0e1c02f0385127619f849c87870cf41e1449b867e126a24fc33f093d128619f84a087df0b241f743c1867a0f02176c2c505d90ba616282e885d70b14175404f8056013a38dc33d0e350dc6279837107bd1e0e14a84ff057d1e0626d82e7082114be29780688a2b1454000477f807e07723bec43508761a823bdc3af09e91de616682f08dd7020c3754777818a09e211cc24b047201c23bac4df018e09e23b9c38709e11ce6016802f0b36136413f41fb818207ea264c73901d50dde1f3840486e30d0424384b083f70dc426483768217042c0fd473189b60b9c1bb456f812e1cc2297c56f0a5d0b7616182dc8987111c24984c28ee3124423784c08e1b09e413b80bf0e191dbe05e80e28edb06e413b432986560ca417d476b85260a4403846e7849a1b9a3b4c4d909e11d9e14d829d00e11d9606080e88ec7011c04443ad85be0db20e6c03303990eae1d6830d075514462ba851100011d8602681e28a4b15cc292455389aa124c20840e189aa0fac269404f80fe006c070804e860f154c183475f835609fa3aec46509d1049e13d82790436049a3adc27503aa09923acc2cd07e51d5e170840e8eab091c11b80708ea704f41e9452b8a5601a2096c12d01e91d461a5874f80d215542ba85288e9b0a1c367474b837a09da3a4c14105691d1e1ca83608e8b067c1304743834a099a3a0c44108011cfe1a283d28e7b025c131473b818a09ea35fc2870d7d153e2a783068d7f04ec157454b860e1afc2a5437581820dd239cc03303a11cde0a380d08e6b0b341b14733818209e2398c2cb06c91cbe01c80d68e5b03740ee472b890613aa2a8c1b504ed146e183851b0aa1034e01c80d288070b64201472981660342393c0c104f51c9605f8070847b08f4038423f84a608fc03847238106085c03845138a26152c183472181820b9c1ba471f84620d1c259471d85da112c174416d871a13d20b4c16900d605b238dc12d071a0f0a179c2f300ee0bc238cc4df04f115362a683068e2f095c131471589b209e2389c4f90e230ee426b84f08e1f0a5c14c80708e1b06e4038470b848a066c0f2470983220782383c3e507fd1c160c982668e070694380c48108011bfe0c982608dfb136414e82788df706f40f046f58dea194237cc1b504ba09ea37bc29509b213ba37ac42107ed1bce12b82608de306e4374c6e905221bbe265827c8ddb06d412e82748dd70854093c12700e11ba614882748dcf08ec03846e5831e0982371c25904c11b8623d84e48a7315dc29c46df84b6029413146dd8902139236dc39506c91b6627c864e8daf122436ac069060e14ac2bb854c8da70e54368c141079d1b3e09d82b48d9b01a401e85290aea1482299c5490a3f01a428f85328d9705540b380708d930b2c1b146c788ee069420046c5828e0aba361c0ab04c51b0602b81fe8d7f144c2b384688d7b050415746bb800a00340d44519800201a428a85770a55145e00085190a2d1ae61ac83788d6f025c133453d80020c1c28b85730a9d08ce03482330a5215d429e46b5832e09820a7c15f029e01c2359c449037a078a18bc3170025) (q (ReplayFast.packedGroup 6 0x25c3d040ed8b6e1ab4116874d0baa18a434280ed0d46197c30740ed81da08b41048035806a062c0e842098e6a008c116874d0a860a0c10481ca850708b40c4855b0a35081e089830682ef00640bb81e9886a1a8c21586a907ca10ec356841d0c1e1b1c314417183a205c40e7417780320d9435687c10b6e1e3c1038097013a175408881170c52046403085990d0e0a3c09a87a1055e1a8c307805d00ae016c03886b10c1e02742ea809f01321ab4343868509fa1a74141874f0a2e05bc0c481770b160fd40d780f1001e119435481e90b1d1d3e2ac854f0e9e1eee16782cd06ba1eea103c0610d5a1a1435884fd09fe1a7432b81370f4a1cbc1e783d1063e081a3dcc28f026a0aca3c7c6290b6e1e3c3dc87c28f9308ac11287c48f8f0b3c23447c38d5a1a143e187c10cc20894191478f8f1e1f1c35147a18f4209a23e3c64104ae09843d0c1a50c1d1e3e35685b70f1e1f0c2db87c7006e07440c387a10c1d1f1e04f80990d0a1f143e08535828e14d23e2c51f0a3a145c0c483f7059e0c1a3c7c6ad0f1e1f0e34e84fd0d611e3e35686850f1e1f0632b84ff0d611e3e330814705660a341914365803218a400c83650c1d1b8e3c781ce86cb00642db83650dc61a8c0d286f30c811e8604b809d04ce175412d8259022e016c2c5474f87260d7a371c6570e9e140432b84a3078a142c37186850f411b8e09b86e30f720342371c0b301721a4c32084d70dc51e8611782270a561f04233c7a108ce14c23e0c227045e14740c581890a2e0264191474f8cae1d3c280c69d0a021ac23dcc0970e2e19023a7c4a3078a142c3a781cb0356190426c8257052a09da3a7c685031606242ad868509660d0c29e809906c20f2c068864101661364371c257052a09e21b2c0190b6e08b43a685d506ca1a8c32fc1a50dc5156e23383f1060e000404c836286cb00642db822d0e9a128c150850f078a150c3428364873312b4259820d0e9e0d221b2c22d06ca197c0e581d1006e08261cc84670a62155c295834904110e6625687a1041a14aa1b2c22d030e09a404b851b08ce0fc428983650ab60e6228dc4b30a7e146a3dbc68700220024007858a8dc709a405780a70dc6162a00cc01909cd1eae23a84e28bc317843afc47b09061a0c0088009001e004a36cc62708ea188a144c47b05111af60598278891b06241fa42d385161d7a011c03705a5006600c8022865f1c5c2d2407d850e1af2011c5b909f613e427b85a70b5e16d411681f30b3a008c04b85a300fa13a2011c0230b4d00560e58015039d07ce143874880fb09a408b81f30b41008e3ae843b045a12cc1b083cb0f71006603e8019012e027404c809f0f56008a02fc1d1019e0aca011c6db0f5e10ec36c822d0a861edc08b84e904d212340f9832f004601cc02f47b78b9a13e42eb448d89d209a42328187096612b40e58331041a14ac03485710a2a06bc24647ab813a025c3d584e90f8213ec2eb86110f6e045a3e0c5c304d217ec0f981168f6f1c140f9805b0ae6096c13347ab813a025c07687ab086a1eda3dfc1d10f7b061c13447ab8f5609a23dbc097013a03b413481870f6d1eee1a583d28f571eac27447b789d209a423283f50f571edc3d584f70c191ee62e2828105691ede0d281f3022e173a00cc019006e19843d786d905a7050c06b401980321b6c3d782d30db11ebe27d85070d3d1b6636c86588db7157435785030d3d157627c84f70d350b4e21d822d0a860b4c2a2c331066e12c22a1c28f026a1712169c43b045a0b4c2748465096614fe18f831d06c90b4e169813b0a37146c1b045398eba12ca28dc3990a361572169c43b045a1cbc2e2828d0a5213a42aa8465069212ca144c4810d41083e01a80d684170b1c16484d282eb089c105820f03960fc425640198032019409b872f01a2035c08f8121016a047401a83d1079e0e541c98175056608b4103c78d069505d63d7843b06c60c1c289853f0002150c169818907ea12a40e5828902ea0a1200cc019028e081c1128535851a0aca103c1470646079e198833507a103b60a3822d056a0a0415940198a0a1ebc21d8323044e00642988343072612cc1928364803310ec29a82270a8a0d8c0898019060e144c2a182d301da081c256800107e2079c0d681768a6b089c01c8345039e082610684b0840f044c2898543060e14fc21d822706c600643c2836105a603b425884ad07960fc406881cb05120234103820b050903b608985130a860d8c21d822700320b4c183853f0f0a0d8410784890412083417281cb07e212cc14483c707960a141b480ed01a1006601a801903a1141634484fb0c910c8e29581130a6105b61a183930799044e1b0832306c503fe28385050d3503b604680bb0a6a14e429880ed07261b6c18e83d2812703fc1b0407d8226025c04e8099013e186c31587ad0b7e13e427b86210c4e051c1168117022217dc159805100b60a2c146828f00fa184c29584d90a2a05bc2c3825f012609e2089c7ad0c5613e427b86210c4e051c21d822d01a20ad405982870bee16fc159828b0c26136413c825f04ba13a42c3846508e6120c02d84ad0cba044c243816c8f6b0a3c15747b38cf6140c34047b1844a0a3415647af8f5e196427b86548f5f13ec28286ae8f5b18ac27d86148f57184435287a9890213a23d3c22b02860aca3d2c1350242) (ReplayFast.packedGroup 6 0x1df42f847f782620aca288c5110a411fd614582ac8fe7061c1fa47f18c4e08b42ed47ef890611cc00847ed89ca0cb427347eb81320d823f3c0f70c5e1f9c14147e9874a139a141c26904c2096414147e78bf2068c1b287e704c515c6034857084a70b0415e82530e1d1f9e05381930b111f96272874d073e11b43c3453788da139205dc52f0a6e02ea3f1c1930346162a23ec47d08de1eda3f0c42d09611f7e23d86108fbb011c07146bf806e1afa390c4df0e410e662a283988803151420047c3866e14f23a7c1e70e9d05d621881748ab70cc42ad43b1866a0ec22e3c5c70da9049e3e481268e430df439045c9888a1722213c227084d1dfe121877e84df132c137442388461d62022c45100891eee22887c28f4713fc3d1455189b215421bac4df06e91d061f2874085ab0f9416a473b89be1cea3afc4df0f75123e223848e888311d4220441188e61d7a19dc3e9082100c6018833a85db00c417642eb80620baa3e8c68b00121f420c0c18103851f6e21186648fb302b43ebc19d04c91f5623984e48fa70b8433b47d18d16004400785728f9f11cc27547cd837a1374128477f83321dfa128c44504a109be268826f06f10ba601882e88f971dac3ba80708f770d6c06283788eaf108c3ab45cf8b9e02bc3dd42c7831e067416347c9805a00bc13d444d84b611322a8c1b9053609da00ec1df003a078a01fc243007e06640f242d984ba1542022c04505b20bfa3e2c1bd04f500ce01982fe8f8701143e0c1a103c91efe0c7819d0ae51b9612c86e48f7715d405385ce8f730e4427347a3852e125427744a7894e10323d0c33f067a13b220fc41f08191e7e02681e48f2f012c0f2478f876e13c200dc0e5003603a200fc01f05b91e3612e82c48e77097c39d45c987ca06840c882c5082d164e2e485928ddf08b415642758dde09d2065c4d7019509f6126823b0ed601c405f827c8a8713742a14781817e03a23a7c20307a60f3c03d81230a3914ee29d851c8e0f13dc273444188821c1a3a6c3a708f213a2392c15d0e49123e24783e90f011c960a680708c2f0a5426c82bd0576185c37f471f89261354276812f09dd1c5617083688dc702741b046d7848a12f2364c13701a9157e2af83b28d7f051406a46a785c20db2339c099013e145232fc22b02920ad21d8c3b10da9185e09484f08b1f0e441b04427884e163a2e8c01b004a07822c7c489096106fe12e84dd037e09fa2bec18704cd156e1a38616887b0d1421e84b08ab3051c159425187ca105a11ec251047902c601280b08a67103420581b10a660b8a2a1c76b04ee09e40e087248a6b095c13d4519817202dc28c451b87ce1b1a261c26304d2096c12c81a5034e158a255c5bd0c5e158a1bbc5d1015e0dda141c2830b8111360538266880312cc256834706861b5a1efc0970e2d0dde2e880a70af50dc635086730d4e06940bb424984920b0208dc11b02420f3a102c20d040a072a1b2c25b04b216221a6c49109d9062e168818b07ed0c1e0a182b485eb0ebc22f84f485a70a5438a4283815e1622104c5cd014e02bc2c641f584ae1c5c13081a7034a06542b180a70b7907a619883350799071e38b863a830b0cc419b84aa82ef0f9422184008213025c364405d8cfe1b52028c01900a217cc02e84e681db0a2c157405d8be601742f985f1085a17b427484810bb1032e1ac84d280a3014427385f280a317cc028805d89ee17d2028c5f300a2177c27d85f480a3167c2f985db00a2025c04e85bb0f3e1762028c5f10be6176c2be85f509f217ac0a380cb00a20a3c3dc805d0d7e088c2f485dd0b76176426b825709d21e7c2418473014e02bc3cc820b077e0d641c7819309a604240c281f480a301442f2832281971d7438f4051845214d200cc01903d2014202ec0b901a101460bb801900a20172030c2c10f2e0af202ec6570d62190414a82bc80a300642db81770c52014407680970196018409a87b90f421a8c358860f013a175404b811700ba088c25181c70d3a0a0c1ef8771076e1eda0e3c09f01321a143a7851703120fdc167878d0f75032e06586b0819b1ef402f40cb8b6e027c04c80970c521a1406587c90f421a8a065c5b7012e071c34e80cb07be0d3c33a80390f7d032e1d783b90d260dac05980cd019619040e782b309b2095c16941c78b6e027c04c80970d0a051c29a82b3051619043d084d904ae1a8c3e2803702231b8c06a40ed803205dc02885b70c52166401180ed0f4a0a3c09a87b90d7e1cbc06880d704461ac430785d50cea02e40e481c702221a8c3d0844d0d8e029c05783e705910446349872f07ee0b3c08883d10d3a0a0c1dc83de822319d425183410696130c2ac86a90a8e0b8c20740ed803216dc0bb80510c52166434386850d6203b434e81110d460bd410082250e9a17543078477034a082413483df014e02bc1a7834d0b160b6c1bb42f58d0a16dc011832282231a14076869d0d62008c31485990d0e0a0c1ef8111040208943a685d50412183a141c341069e19d401c82f484130ef41db807100ae17f2088c685064503b60118323044a14d2028c5b70d5a08b43a685d50a8618a434280ed012e044408b805104121a8c307805705061a7435885b7013e026404b822d0b321a1c342830700e208043e280370f7d0c1e1de812b06e10a0e04f8099045a1e8c29a87c48413))) (q (ReplayFast.packedGroup 6 0x183242dc0b30e3121663f1860e90a708ac42d484f80520b0a422c5d50f8b211430741a7815a069c132411d833a213a046c11d011a02ea3aac4dd0f890f6e38c84df04c2098c3728755018a0094105404f87b6013a412c0090022082a361c6c30156096c42c4701904a17da222c4450e01209620e8425085a2192398c61f0c4a18640608730900b095c42982608fef014411687f684a3137412846c989b2201218fc1e7063d152e05c86c888370cc42a540038006106a128c44504a102a600180a88017002c412481189ba2042386c32d0e190076265801c84a713fc12940c384be030a433c39f0f511f760b087dc902f02ac40b484389be210a401c4d5100511f623d847c86cb095c1b248658c461894380c3e50e01218e02381dc90c310ec0e74349895a12c4190834890bf00b4063807090bb08c442dc13f056921662b4826890af04ec04e80d090ab1e9436a433d82860cf2423c0b306d905c60b886728e4f137c393482d826a211a3e3c7c707ed1b2e2ff86cb105921062c8872b09ce2104272472b87421caa420c4730f2f0e6c2c940ef8baa029c42040c3818603bc04a423d88a608f43cb807090a71b7c2b44851808e03aa40bc0a3102d213e0c7858a872f0e5c167835e909b15d41ab86089097095c424c6b50c091d2e26e874a8ad315a40cb818f033a158a2b4c5d90346064c2b44847828614aa0d9c10d073e06cc36581eb03f9210642085d4908b0984131862f004a064c2c546c78e86133c363420f813e083a421c35b018a0dca420c0af0b15144e1d385128413095c372820904c5206e1ab881a907f029c0578012907b095c35a45ad89be16b23d5c4830cb5144e23f84e88883144c29042db8f560b6c220483b87260d0c1e94839874e144624184e8816b1b3401e80b50a211c9627384e50fda1c943e8839f106f0a1c2eb473d8e7a190a2c6c6df0b1920d604b82689067108420548318dbe0c442c248018bf2184c35a819710020d92417c5c1050618bc0c7819d0b110a0e2e0862f0505206e2e682090c5e206c134454b8642152a381c3570e0609823cec0ad0f39005600a803a8e07068c2bd43f988860f94381400180020b92193c2cf06be0c9c1fc482d88e6003c004854c9057068c13345598ab20f3a3dac7db0d491bee09c87b48b9306f426e84450b921bea414c11f06d501fe26f80c101ce039403f8126904f13443c68374904b06340ee8235048601c2411c2870b7d20860018041015208d40cc81b903b9052e056826481530104054881f01c6052c038481f808e055c071480d8296203238dc25f0e351fbe3aa87ef04e91cf634f862b04ae0cfc2eb83950c6b1cf41b0421b843614d210cc7ed0d3611b41cf8792830308640c0402b805618d240ec0a5015a161240dc1a30b1920663bf8586902f02a42c34815826604fc28e46678f52181a18fc31f0a610cae199866685b70cac16d480f89ce13a423d850c8e830f0c1bc4475859a0d7a16dc44108ea0b6c01487408e370d6c06280950e361d7a2d6c25f06b603142d680948c2f0a543aa86168ba30024008880e84a306f42e882510f1a09ea409c1bd04e91bf605f86fc902306f413e415182c2054403846d788921b5a380c19b0e01203e0078578901b055c038480b8012003c00885748e1b16ec38685d8901308f43594499893200c225dc4bb010e12f2403c48108091dd6038861d0ee920163e4861d0bcd1c260da87088c6b012403845d1808206f413a827b003a174431a80e28837010400d80e70c6a00940ee410f821e1842209c4f909d900c620d80310825105622484930829200e24b83e90835185e27d86168ff71e142e047f9873e0e9c3c3401d899e06f420b801d0f191fbe0dc80708f970d6c269478d84be1e322bfc009001e00442bf4793801e0024008858c8ed713e427e86ac8aa7111c2a94767875e1ee41e746f7892a01c230bc6170ded1d56016802f04e91c9623986108e1f1a7c1d285d68e1b0e7c23987988d83119436046b9877e1ae2375c22d056906ce0d987fa8dcf06cc37346cb83661fba129c1b304a509f60d9827c8d1706cc3e5468783661c922a1c1b30a8508f60d9823c80c306cc030468383661e4a004c1b30011003e0d9800e8cfb06cc3aa401183660042325c1b30ed518d60d986ea8c3b06cc3b3460383661c3a2f3c1b30e1908e60d98238824f06cc093423f836608fa1c4c1b30d9501c60d98070829f06cc0a7410f873e11cc3e840f5821e045c1c480f48b5b1c6c1b94559872213a22a4c43107e914ee1658300863f0f3c18f83d08367180c30e81b304ae18d20d9c61d0d6a06ca183c231060d0cf611882b28627052411882b4800300042a44311833a20020d9c5e7036618d2184c0b306d506ce0d984d90d1506ce34381b30c961fe4345413d827a0f3a0d9c309067a18d207dc53b0365024e07d8092809f013c17e43098d0e18d42ac8683045a0c4418983090b8a04c415682870c3a164c1d2833f00311566341822d06220c4c184867d0ab20cf415981410b26187419fc0ab0e2d0cf6145868b067a0cfc40145598d0619f4116833d067e16b42ac828b0d16200e26c84f4900302b413447ff826201423d0c0bd04f51cce26f87328d0718d434186870d1613643d047fd832e09a2058c6f301621c5a3d0c4f70f411fee1d3839f00211fe627d87a08efb) (q (ReplayFast.packedGroup 6 0xf6c03ac5f50ffe06ca01cc0230c56008c3588075020a13a4143802305161a54358808d078a060c12b83db0bea137c150850d07220a9415186890bae1d341cf87d1051a0a3c30880c7086a062c3f581f90222025c01c803704ce19dc28e8187091e145c0e581af0d5507e606886610175031e2eb859b018e1a92082c287037d01d6011868903f2051c08285d7072a0a3403a4105811a0a8401181f9078a14340c182570d2a137c358859b01921d34274839f0fa2041404b861110561c142b9871b06b616b406184d3070a0be417b823908ba12fa0fcc18304ae008c34a86b1051606fc42d8856837f1c3c274408d8046023431541038fd2175a046c0230d621c9401181030d3e0a2c35881470306095c34a808d03660f6c2fa41b38dd61f7c357410584ae008c34a828b10b61cda03ac09d00ea035a081c0230d621fa42eb828b050e04ec0c18695011a095c1ed84e70fda17d41cd87d10dd611b4357408d804613943584075813a04ec42b8103020a01d404641838046190a0c0c34707a505fe243877a82e310ec38085da82470e441d383cf05ea1972011c28100450476212843b087210b42f785e30bda0fe42ec410b876a044c1ff40f1887e10ac21a828906e101ce20e84350a361a8a029c2870ba900d61d786d28047008c07880530c3600d43108147023e0ad4101807309ee189c183883b024614aa039c61309b20a2c3b34035804603c4029861309b2186c14584f90f1e13c427783af018a16fc03980350c4d01ce04e882902760c1c1b486cf0406035c1b182ef002e1bac366403589f2124401a865c80a70a2c0398053021604743c486eb0f2220f443e87850b75047612b84d909f2032a085c4d90516042c27883af0612095c13c410b89ee15743c285d2819713bc273877301171fb408e84e480a701cc26c811f01160c1c029836b02160cd4065412387620c7a08ec45901a5022e062828b00e6136412b8739023a1a6c045810b87be1cda045c4d9011501ce08584f900e61fec31c40738216048c27c807282d320e4069412389ee18fa085c28b024618e40a387b90f0a0f3c2e083af021613ca091c7e90b8202743dc836081a70c6c069410b89ce139422c87f881e30a2c314864109b2095c04588571089032e146851f0aca0eca045c2570d79014e12b828b0d79008e14580530046187c31b808b0d22032c2e5813b0dd6212c2f440cb81161a4412b80c50d1a051c37588490bd1031627c87e88117095c39c84d909ee13c427783af092204742e5808b0da61a32045c4f70f1e15fc01ac4790742138a011c053051e0a3414587130046186c3108147006a0c4c28f85650cd60ed41e7403585161c4c310814709ae189c27b876680470a2c38984d7051e0a340648023018a095c39c808b0262051c15387890cf620b41ed85eb00a210ec1c887eb0c0e031c34b80350a2a062423340c7834a1d0c22681b310e1022e14580c504ae1ce438986eb0116179443e80cb018e16ea065c6eb0bca032c1c8873f056a08c43f5883b079e02ec42a80d5013e1b32065c6eb09ae032402884e908ca032c2ec88390f5211cc06985ed077e0d641c787f310d9032e26b8425085a17bc2f6851308e20f9406580d2818b1c4c31c8633018a1704063c09d028e1d240688231011a21ea062c71300e718e40a386eb0bba03dc41740238516008c0a380c680470a2c14680730116095c39c871305420324062816900a20e44039808b01e213dc34085d30be202740118103011a215a078c71309ae1fb43b983a8818b095c26b811d10f2004c18c839f077e0d64065805109d20e3c08380f104ce0fec0bf84851056082a009c87904ae135c06982b50216183406284111056004c274410b84461834208882b09d2004c053835b09a60254230810a8027183418b801303661c1208ec4f70e9a1c1c27787730922034e0078824818f1c4c26b855d02461a6a045c2570e72135c38c82d901660314105819d10e60992039c71309ae18fc31c84f7028e1d9a034c5d507461a72029c69309ae18a4147828d05160a8402983c5028e01a4251850f018e13ba034c28d051e014c0a383c50c821a4c14582a1019201cc15a806902d20eac02840698be61ab432082570d261a14147828d0516088c11580690a56183c2b680d30116029c05d87430d4610d40688673091a06243e340d38fc6095c41582670b16025c39484d704fe06fc0c0818303ee032c23e407384ae1a140e287190aa2217c03982330569031e320825709ae166437585f30e321d2c16c85510eea031424e858b023a117c22c82b50c1e088c02a81f880a70a2c34984d70d3a0ee427a84870e221dac3208685019220d4098813b02860a9c41685290aaa014c2f9805108760e443f58349017600e40b880d280a7175412b84d70b321c6416c8551018e03142c580ef0eea014c07a48358c82095c37585f30e3202cc06280d1023a20d243ec6eb0bd521ee1ca810290f320e4306487790b209a23b3c76709e1048e27884ef0fda0efc2488792823f047c091836a90eb19e436a46f789fa13c427783bd0ded20ae057882a90e7025c0684871815e082a436c10704d11b1e43686268a37183c28d80ef0d8d21b6281886c90df1894173861e90db1fa42df486b859a1cd407e835e90d3095c306826103461b7c009486584ae1cca009c0130326) (ReplayFast.packedGroup 6 0x2cc06a800d06ee139c34c83d9009d0356062825704c21c5c0128595016215ec34381790dd102de12b82610dbe02da067c7170de6035426f80c5004a15ec01e873b0522033c0e140d586ae182a069c0a50edd031632986ab018a033c12b84d9019a1c0c30540cf907a182a066c257001a02f410d8278816f02dc30540c784ba06d443186c8818b004c2d940b78346064c2bd400186d60da405b8000806f051401b83d300f6074205dc38d025902e6224801d0e9502d62fd809f88e61eaa005c1b5001502760dd8498813306542b1408b84ae1f5a039c17902fa09da02fc1630e7901661708429081d015e12b827680a70cdc2b8848a807b097c3bb4023837a105200bc19103bd004e00b862b002e008c029869f028e0acc00b80530d3e051c00986b10e4a0a84308880f07220a1c01e82570bae031c2fa83cf0fd6143425186890192088c115822500ae025c3a186a5086a042c06a835f01760b3c1d84057802e004c35882870bae00f406385f5044a08ac029869f054218444078391028e0f4c41c839f0fa214fc0884053802e004c3588725050e175c01180c9078a0e9436d803d018e1fdc2fa403d802e190a01cc0af014e15ca00bc013002e208c00980170b22014c01c803d0f12004c01182870ba617140c185c0807b13e41438840802f014c009805f00b2005c0a38621055217dc27c83a50e5602743e784eb08ca05c42c0808b0cb9005e02c85f700be014c01180730b8a176c06286210566088c02b8623004605c4159822910760cf430d85c51072080c00b84e907220e7c3f583cf0cba04441d8809f020600f200bc83b0c36119400b809f07e60d7436a811b007b0354220803c802f005c06b40578b02136424088670f52066c0fb81ff0246015c30e407380a6016404e85f700be136404c405980be03dc02980130046032406280590262051c154811f00e610ec00c839106c2025c066405980a6031402f825709b203dc01180590b8a047c05a883d023a0acc19e82290172025c1348743030e17b406783d309521fca05cc83b0bca20e406b811101a6219c2f68203002f0d8c00b803d0a4e081a05ac0f70bb21c5c37280af0955016602980c500be095c011807300b21a04087860d01e202e404b82690e860acc3d381870d420894067847502160f3c1e9835f01aa048418e875080bf017c30940998c4e13dc3318391074e0e7c04c409d81ee1b1a02fc053018a017c0a3863880bf017c01180530b8a03dc04e80b504b615a414140b58bf2079c41d8023056608a419e88390b8a20ac1318097014e034406b81110b1205bc3c388670c761cd41b182d1016904460f3847310aa156204ec053018a18e202fc05f00a501ce2ae807309cd0266310865d079e0ebc1a640738432139202fc63f0e0e13dc3f240598e0e13dc1cf809d09c9014e00980530d0a18a432082570c1e03dc01182a10192016434e814700be17cc2e286ad00e60acc3d3820f0446089405c809701321d0c351810b01aa02ec2a585190a52062424685670f8d042e0e480cf07a6106c1fa40cf86ba0fda05dc10301760e441ae811900a20fcc1fb81b302d502e60a38023056608943d380d1019e02e419140cf828e03443978023056608943d385c5019e046c3d2839307a20d2c18f8556819f1cbc29785290ac21554085405f89b2065c134809701de1ca437c40598c52190412b860f004603241e281050be601642e2843b045a04c409a814300320e441b0835f012e033c02f8743039e1a8c1f882cf059a0e6202cc5990d5a1dac088806b02be092c02c41058c52190441e860e8207046c05d409d88221784236860c807313dc3704013802618ac00986b1004602742fa86ef002600e4082869f0db604ec081409d802602742eb80c70026190a0a7c5ff09061b2a088c4d90c3a1bda065c4230ce9004e009809d82760412009c013037e004c2df80c5035d022e26c83a5076e1e3c209829b090e053c33484ae8027008c0fc809d03f206bc0118265002608cc37786c5023d004e132825709b206bc01184e709ca1fb4065839f01a60a74045845b09da134c1e0835b00261bbc088870d058e0982009c4e7073e095c26c80cb053a022c27683c109ca1fb4069846d0462165c0a3801284cb008c362863884671b142ae42318f2611b434d42098862123429e4203828e1cfc21783910eba1d620fcc1af09f21fa401181f90406174c3778182840706bc27c87e90a6e080c27c84e684070e843cb41f9835e13e43f485c0835f06bc314404b80960bfa0dfc0390c4106ce0c386c082e705cc14241af8c82175412b87c480b3016400c8355073a1dc43db41838b7620f42de411f841217aa088c2570f9101661868058821f17c438b86e5107d01661d180590bf9041601182ae813b1e2415740398d8a008e14080230c5600e404e813b00461ac403a8183036617d4046c83d0c2101d62c784e88073008c35880c90bae023401c84e10c8601d4063c2570e2e029c3df8260807300e4011811f0d621a240df84e9028e0e4415a835f07a6080c03d831d0da9023601186b109ce1fb408784e48073008c31580c7004620dc01186b1011a00e427086950b360a2c15080c90306095c1ed80510c22203c239848310560f5c1ec87d110860d641c78315020e1c12063c0230d62023401c84e10d2a0a2c064864304ae)))) (q (q (ReplayFast.packedGroup 6 0x3ee0c983068087010c07d420980861e6a0fcc043041107a6021853c8383010c40a41bf808614ca0ddc04308cd06de02186d4835f010c2984185808614aa0b8c0430a5105be021854e82bf010c28e40638f5e018a0a3c1670509050e1b08363072a0b2c1a980e1869e0bf2033c38b09a50196055804f0156004c05780a706ae15e2027c5a1002617ea021c685009e010c34087b300ce14dc0324067809e010c3d986810cc61802032c04f06460e72021c043009e05c4251868909ae0c5419d84f109da087c12884e480c70c8c275404f828616ac30d80e10dca0c14033806500c60cc40a385410c5e013c2e341478c360384182806700ca018c0ce8269015e171c1ca81e88287186c07086e50dbe0c442a040e18bca0384215804281c30bdc021405d869a1312021c689008619b4182806700ca018c0a3805d028613dc07085048287018c033830500ca010c336814700ba050c272414786660cc4184414388ca08a4185868081c31a0421c8545045a08ac2f240438c360614324833706620384021814702de057c16b868081c305ac3194043830a192400985ab01c2010c1be817081c3061432480130b561a2405280ad0a820964070814302e30cd433c4143835e06143248337066206ec1ac8143037e07e40b881b70d02070416bc5e5045a1f8433f4043830a192400985ab0d120c14033806500c60e6c131825b04b21504021833510ea06ec1b781bf06020efc16b817087370614324830500ce019403184cd09a20cd443a81bb06b206fc0fc81710d02070433f833706620c4c2f286b50c010cd619a833306d1061619a818506620e6c2738391079906161cd818509ce1fb41cec35d02e106161cd84e508ca11b434081850c360c14033806500c610ec21685e500ba1d140cf86e5023a096c140854087370a84282429f850e0a7a1ccc1c50d850be622982f887130f142854381878a0e021c1c3c507050e161e283a886730f1419c437f878a0f0a1bdc3c5078102c61f080b086ef0f74058437587c602c20b1c1630161059e0b380b082a7054c058415582aa02c21b8c39d01610d761cd80b082cb0594058435586f602c21a9c37f01610d461aa80b0869f0d44058434d869e02c21a5c3d501610d261dd80b0868f0ef4058433d876e02c219dc3b901610c8e1d080b0863f13f4058415b82b602c218ec3a501610c6e28480b0862f140c058431589f202c2189c22d0fc1070623f81c0845708ac30041718022003c0048540828705c40dd8142861710e40c2430988661de217cc24f0ec10bde1998337081501ee1e983cf00f60ec2107c4ff041d08d6121823500e102e60a881b90e5a1bc2017c0b9005d0bd6229879e855b097c3d0428188a2100a129c16110a1083e12982bb02c20a0207fc2570de21f740a882850eb6038a011c023041e013417440b185ee193c34e80b101fe1a6c370860681630ab42d782f5072202c437185cc816318843178607055a188440d80f7016218e217ac69d05ea199c34b42f58d3a13a423282f50bd6188431c86f3030e152217bc2f9055b181c17b86388297068c0a540938566024c15642f78c421c5c1ab82f6834f095c0d34307826a13b217cc0130b5d0bde31080ad0b190bd631c8621107a181a13fc28504fd0bbe0a880e885db06bc0b5825d09a50a7e1478133055d085627784ed097a12ec097821505060a7a05cc0b9008e0a1215bc2b705aa0bae05f8274842702fc03840cf857a084c092808300e100b601680ce81ab00b406a40df805a037a062c02d01890b9e016880c85b700b4427423d805a08f210dc02d043505460168150841f00b410741f7805a07da16ac02d0dcd094e016825284fb00b413e42c9805a1a2a0e1c02d0385082e016820a80c300b403042c7805a1a0a161c02d0cf90aa601682c2854f00b416442a3805a0c5214ec02d062d0a26016830a850b00b43254283805a1872140c02d0c0509fe01685e6847300b411c4265805a1bfa11fc02d047d01c60168070819b137c1ba80c106f61d02025c45306a6012a04ec4090199003604e800c817302e4006425188121e2a011c0230019092e3aa800c84671d2c00642318f9a0032115c445001908a616d800c84471724006421b9022003200ec01d0019086636b800c841f2024006420790260032101c803001907e62a9800c83ef09440064031806200320f3c7210019077e38f800c8387150c00641c185aa00320bbc177001906fe19d800c81c3038400641bd838200320dbc1b7001906ee173800c8367125c00641af87d600320cac1bd0019064e26a800c82e3136c006416f889600320b5c4dd0019057e221800c828f111c0064143882e003209dc409093504d6249800c825b1024250412388120fba08fc3e9001904761f2800c82231024176410f8812115a085c40908a9040e20482ea805f1acc006402d8b0600b426c859a805b160c017802d04f6160c12b858081ab013406080d50de20542078c19b100d037e0a880df0de103561be8764818b093c3c184d90f46054205bc0410f81005e0da8016801b1894006863c809f0e543a9400d816e16cc06282570d52098438b80250b2a003437283770af6023c378804f0d32141c067c2c1057a0a4c373404f8b2a0e2434c400d816e16cc3548717012e033c17685ef06c20d8c1c882cb003204c439780d10ce2) (q (ReplayFast.packedGroup 6 0x30426f801b06fa000c08181950a6a18ac02280c109be006c1be80030206065429a86f90e760b1403f800785061dfc2fb40038006011403f825f0e7606e404a80a5005a030c2df400380fe011406084df01220de409780030df2001c15180c306fe15dc0438282800f01140608003000e010406280a9017204c40a080e3015a16fa062c0450182137c03f81b9053614d431540b9800e011405c807e8187000c1ca8007008a030426f809106f2030c17b862a81870bdc0464091808a13441ad84df01821be410587d90e4e06e4054800300fe0a2c0038091055e05042df401b80fe006c0228131000e02e604880ec803701fc02280c101d2006c0268047104e1c9c0dc8195017201c2001c07f008a137c06083550006209c39381b9032a028c093807100ce02e6097810303f5028e023816301d1000e022835500fe137c060801b0006058c135812680ff011426f80c10e66134403f8355104e0dcc00d834902c61fba03fc0450182081c13a81b903561ccc26f803d10ca001c37c807f0842103c16f826f075e1b4c2c380a90b7d01fe03f80450e66133c432837d104e0a04311407f800e0114060820710ca09d40dc8733099e137c01e86f9020609bc1d7807f01520aa414e82a3051215d43db80f10ac501fe36985be800f0114003861509be030437c800704ae092c29a8719103a06e403f837d020602543ec8584812b03041ad80a3012a1d7c095838d01e5024626f80c10df2001c04888310122001c30a409189be030437c82870122208c2fb802d1042161a048c1c50732060a045c5bf010f205c40f40458c0a20f430f40318f76021c022402d84be1c9c1ad81b90145007600e85ff0c32008605287fc803b19dc00e80210a9a097406386c9048617fa010c619015a022a00ec1d503861532006c1b900e1001e00e800703b202e406e8020800f007400681d303ca001c06a80c109be1c9c39d8103019a048c13a86f909a20de40128355052a0a8c1bf400783a6079416a801d0186048c05e8007005a009415185730b1613ec0eb402d800e030c09180bd003a00b40cf81a10b0d00b60e9800d003a061c01682f9018a0242016c0c304a603ac0ac81310062007409180bd000e0b6c016800d0222074c0f282d503c6042c17e834106720c341878289033203640eb84fb07a60e542ea40d9852204ec0f78220800f00b4061800d0222074c0f282d503c60074003817b02fa064406f845301b200c412982910aa2088409d830f05ba0ce417e40d983a6079416a801d031a030c09180d90445037e00e81910186048c05981d303ca0b540f1841d001a061c08580c501be1f4c1b640df8d1e199433740918f6a19da016c09101be059401640df803a063c3d7862881230074061816501d6009409180bd001a04440e981e505aa061c16d80df0aea1f6c2a682fd069e024206fc01d004a02f40ed40c383a6079416a81e3001a007411d819d04be02f415686f105a6131c120812d01860d4c085819b07fa07b423186b10f5e0832061c2410476067405e825f05a6030c06f82a102c200b2120c1d305f20e0416b423b803a063406f81d303ca0b54111c2b904370a54308421386a2042a0cec01d038a06742b48586833b00740ce820f833217da0e9c1d3052a023414a862a841b138c191835d001d074e00e81b902a2074c15c41e585260baa0edc19b0ac5075e14a8769057e0dec0b241d5831a17fa0e1c1990bfd048e37882ee819b1bc40a880e2817300740ea8047050a09d2033c04d06a603a200ec01d005a08ec05c4021808e024200ec021003a06e40a8806701d2011c0eb8091850a0ae2033c01d0372054405f827105aa0ae2018c15104a6084c072401d856e00740ee4021804200be3d78500804300bc0e18021049a08341c040218062070c00680df005e093c179820f050a0a4c02381dd03ca06d41388273089e12e407187630042040c1c0820b01221d7c06683190246019a0e1c1c3049e0bd20e1c02f0062093436486f3054205863d683888063037c15082b9052a0e2437987ac805f00bc01881dd017209ac15c403184ae09042fb402f899600740eb827c803b011c14280b9057100360b58195043600740ee8041008e070c14284cf040e02fc0608071001a088a00ec21b005e011c0ed801d038500be0b08233052a00bc0c68610805f06540b0872704660a540b5827b017a0c2c036821b005e00c40cc861080630a74153849f00610586185816100d6134412f825d04da030410380e3052a00943c682a3019909b612e825f099e0c2c0b0806d043600bc0ca816b00620c4414a826d093e038c012829c86230c2c0b0821b05710c2e0b581c3050a133c12b8207017e0304038800d0c550c2612b8626860f058c0a98070860b15dc1ab85bc85e7093c15c423b84760542140c1a1050101e603c83ce85e3025c3a3407980f20f3216bc24f05ae0c6c15d42d786360b5a164c6130fce170213fc25b0f95092636f879d06ae15ca046c08d0c85083626f82850eda0b2207fc31b0491014e17082cd0e2a0db43ab840b08460bcc1788121041a129402940c3814a02f407f40a3817a028c40f80c300e1088e13f825d04be15ca0fbc1f7017a088a07dc33d01f50c0612b86fc85ef0ebc368833a85af0a140b3802c847308e4260422b82aa059c038405d88a60172114c32108d1) (ReplayFast.packedGroup 6 0x5c40af85670a8e184c1d784d909ea006c2438619095a11ac1d8861f05c60df441987308287176c37d865f0f6206dc3158629022e028c0974117872608b421d834309660c941af40d7830e072406b40f5863e001a06ec33b000d020e06e8795042209540f88083061e0c6407a838480c3045c0224023863601840a3802282770e7c022405580aa0112097c0cd0c4d04960928656804f09dc13c81bd004d04b60d581cc80d30c5c03440fb86ba197202ac0f700a9035e35b80d681c7004c2ef408d81f6001a03ac15b008901360c3817680730d4c02680e2800f18ac35880070b7201d404687af00721e14022408d8b72004c32c4075817e01d435240398c861c5c039803880eb1ac404685f5086a190c38b80970de6061c1fa846500e904ae191810881ff06240f4406380fe018a025c4e709ca0d7404c804a808b01142e180130b3a17042df825701fe1b7c18240e38f0200360068070808f011c0a8829101c60aea08dc3b106d20dac08d832a825301cc40e8262824f061c2658266824b004c2db412387da0384231412181360d8208cc059007e1012089c1130e2e1622089c0ab05e215da085c25706ca02b42d2404f8c5a004c2d24021809e194200bc021002d0426288801681ff052c00b40f38f3a005a078c219002d03b60b4801681d711f400b40e98e3a005a073c2c3002d0396382801681c708dc00b40e183d6005a02dc05b002d037e0fe801681bb07fc00b40db88de005a06cc245002d03561238016819f096c05287f304cd033631f80cd10d216d2066c6ad0c7e004c32a86170d5d031e31f8309002e1ad431340c5832e005a061c6df0b1502fe36e8016813f005c27284e706ba027a05ec0ff002d01de116843d039e12b4258807706420054235852d0a4502e63a18016816f1694054c0a90b4e185c2dc40a98b46023c043859f015216d411681f300c902a62dc80a389ee01a2047c08f062a16e2047c4e7012a023a04cc473002d02563ea8016811f0d74047409185c220ca034c06909c9023e19185d0805300a413c408b8d6a005a044c1a3002d01962ce82a100ca0cba043c83d002d01fe241801680e70d5c00b406d8f52005a035c477002d01261a6804880d311ec00b40678472005a02fc0050c25010631386d909ee010202cc1a5002d01561b8804a809f004c2d8404b80960c8c034404b8f6e0c742c94049860e02c2023c2c7002d01162ea85c10c2e175a020c1df032604d425e823f042900fe2408016806b0714134826304b615a2016c15504ca0aea015c425080100960a48180802b005443040178bf217dc00b802d0056095c30884d905a601cc38b8025011e158a018c7af09cd00b610d801680470c6c15e8023057500361a9806d0092003408480ea80571bcc2fb4029819e0aea013c12500e1008e0aa823e802f17dc011804f0de6009c0e2861109b200a400b8257067e1c5c2de8097015a06a40bc80730e4e14d414186050166036c1d681428053029426186ba804f201402740238bee013c2ff825704c21b7c38b8017012e1cd4304401b868a10f40bf83cc802f069c0d28098801b01c4015816301c203a416f884680170c04003c2490c2100160038005002e17dc006800b0145003600b85f7000e058c02380050c460d4c30c800b01c6025c39a400b808e01ac005823502c602f400d8587032a00fc02a800d011100760d582ac802f005c31584d9000e1b24141825f04ba13bc2788587068e010403881b90039005e3158007062a18a2006c34f042500160068003005a01040fb8007000a114430c80230232054c0718097002e1c52011c00508a21864001802d008207dc00380350c561c540908017012e038c0b182830fdd005e08981af0abd00160168005002e00a40168041034207840dc8031094607dc003806b02a6038c013840704a218ac1a38022806300b402086270e1617da016c007000618ac01681ab036a06542c3825f017a1b240b1806700b21862016c62b09b20ab42c3800d0df1005e05b80170b0d00a611a85f68047136414184f4803702fc05e80470efe002c2c34007800e02f4016801b04e217dc0188818803700b40038003001a18ac31180b3003602f416c85870046189c1b583af09ea121c2fb877f0356107c0ca4023805a01b40038003001a18ac31180bf06ce008c088842100a618640258029047900c60168047000e02fc00585f6805b001c315801b017e02f4038828303720b640168586801b02fc05e80b300060d9c01a804d08a207dc38481110b0e0684018800d03c100d61b382e90c321a9c118402d8006010400380b30c5613641b583af09ea007610b820f03b9001e00386ed04ea06e400e85bf05ce205c016401d8006001c103836704ea06ac3768045008e0bc4016801d01ce020c26c827904be161c1c087bb0c4610842068487006a13d2022c2f1000e1fbc001820704ea06ac3768367005a04a431584d90d92133c12f84f50b0e121c02080e707020a043118421081900b6001836700590076023805f01c5001e00e8007036a06e40018367050e16fc1738817005b0394071804d0701007600381b50c560a0c0458395028206540d580030506011c1b381110516016400e82b106be0f4c165834100960bfc313841d094d001e003802d0b0e006c156402d8df2006e26c862a800f001c3154003808a))) (q (ReplayFast.packedGroup 6 0x8400d8125086a03040068155072a05040c5812100fa0a1c14f804105160ad432f818510ca14543498189064e01ea006c18710b2034c09682ac800b006c09280c1025e08b400281f302a900160c38859003a072a001c0050006008c01782bd001a05841a584e68047000c017812302ce03541604011804210b403b400d805a0af2002c003005e190401486288007003400180630026023c00881c5100a0012008c00d00c6000c0098801011d001601580428007008400680630026008c07a80c7014a1904001842d000a095c00a8011050e0e5c01c80490ce9008e00980a50c82000c01f804b018e008c018404b850e000c2168397000a095c008803900d2012616680530e6a0d7c03c809b014203e40f4828b02e60fda01cc3070072000a01fc0150009008e06c8353069a008c02e40318cea10cc048805301e202340754015818a0552008c0c1037201c2006c00d0be600ac272812b09ce0d7404c8798801b018c00980a5009a018c0258011005603d4010800d019a0a1c02a400d819a1a4c14386eb10ba21ac33a8641045a024c145801304ae03040068277040206ac0e0852500290036005800c80230134031804b0022028c097803100d60d5406e8149026a19040fd8049020500c6010869300de19d41a9834d006200fc0118066807f05240064023804603ac01f837680df10d41668735012e1ef41fb4011845a004407680dd050e1fd40b240558dde0a2c4328640802308b4010843500aa0a1c037812b09ca139c232809907220d74007801100120d7c1b0809305a2026c15a813f026612340ba841880df08b434980930516190412b800b018209e413b800d016608741b583af02c10156010805500d319d427284e706ba053a026c04d005618a2026c02100c601a407680dd06aa18a4026806b02ca087c183811480d3018c010804b00de18a430f8069009a1fc4049828b0c2603040b18165090e0ebc189836906820b7c14386eb02620d4c0348375064603ec05e810f02b501be03780cb025d01be30c8055859a1cd41af810101fa1baa018c06f0061012e02a809f0095029604785b6813f004c04781248097012c32b4075886a1c8c246800080ab015402585f280ab01d404f806901ea18a406d8353069a0dd4058805502be029206dc0ab00421ef403484370ce9027e031812f013e012e015804a813f18a40558021013e0d4c3de80da822b0374058806b0682121c18940db815610d403a822d0991027e055802100ea19d421b8187013e018402d80db04cd027e33a811b0041018e32b802b013d00c60af80488043188c35180210ca204543d78031012a018c4054115822a18ec38b80730b9d045631d82f10e2d01c60a98276804f055c0388153004d02960a3811480430a840e38021015a02944264155815609a206dc25b0c8900a6060814b005102f6194801e8047008c07a8391017a0e1c0b484cb0c6a032e0348628817b036c034832d0f6d01ae06e80ed02d1008e05e802300d6055403484b508ca052409a86a301d60e1c02480ca82ab01a409240bd82aa052405e804e82ab0524183806b096e116425a832d08ca055405883870f0d05561a981350c62108c31d40bd845602f2091c15902aa01c208fc0c10296059200fc2fb003e0c0a08dc39108e900de21b8435031613a41c887eb006e0fdc167811f0c9a046c11381cb035a07a208fc785023b13a408e813b02d6196c08f815b024609fc0b78585011209a20b6c16b02d905be05780a70b0905b609d865a822b036c0334091890e024409a40f781ee0e12022c115008905360a68044821b0434022405b80b60112057c0af0089041e083804482bb0574022415782ae0112053c0a7008902ae055804482d70e9c022400789ea001a0b4c4ed000d0596278800682c713bc003416189e6001a0afc347000d056e0d9800682b30a640034155852e001a0a9c29b000d05461df800682970a540034149892a001a0a3c491000d04d609a8006828713fc003413989f6001a08ec193000d03b626b800681831364003400d860e003200ac43b0029009e0b5802680930d4c02440a380d20332018c35d006100f626f803c80f3095c1194077818e1df2026c069025d010e27384e50fda026407d4041844a0a34155403f867a001a015c315000d00a612b802900ad006e00985a300be18a40a1801b000e028c09787f1027218a42ed80411046004c0b68007008601e41e683450c3200ac311803f036e0134256807708d606c4060856a809b0814244804c80570f341a28079000e05b4020801301da1234256802b091203040b7402b879a0d1403c8139002605c4290802a81db0f341a28079000e05b409c8013036e01041048525018206c400a40c18326186402085a30a8e1494172801506d206ac30f886f0c2603040f382030d72134407640438272176c0208391008617141e5853880870a34152855b07a100ae01580430029006e31485db0082006c1c883c7000e028c09787f10a71006e31485db0082006c08b87f08083107421a843b000e10ac020401b8bb618a400d812f022f028c003401b8272009400d828b0b8a0f2425884b3022e06dc2328427040a061c1af82cb07e2188c08e84048037001c09c8147022e006a09cc139051e0aca0a3c3af051a17141e484b1084e121c0c984f48037001c01280130b46) (q (ReplayFast.packedGroup 5 0x1e0fa8000800b0f9c0004003811202bc13340018002000c0108009000a001c00584350c8203040a58057035600a412b827901661afc0a186ad001e09a443b8187007a0fdc0e58693059e089c1d8836a801f03240e2809701a204c42c780508017002400285b701e601cc06140078012001400185f3000e16dc3c28009000a17cc01a807301dd001e0018009006a025c3a38014800b000400180050f0a04e427387ed012a00a409d8786800b045c008800100060084002813909ce13943f6846501ee0fd40c38007016d002631480090016000c0008139072a184c054811f075e04f2005c0010272011c30940098c520004002c139001203540738123029a0012004c2bb0582057409140078dbe09a413080ad04b20a8a002c13905790006002800100060024003801a8013032402f80c50116042c1344007810e013a002c0010c2a021c31640018002038c00085df0006167c00d88050bb9000600380050002004c08b86548003001c009800700061e1400280210006001c0648615086a128c3168257001200041b3800b021e00640b684e1001e00740c3826702de043407080de803b04dc0a28021086a1bd421b82cf037e12240db4019803213a423280b50e4605441ac8187071e041c133400f804210d441d818b07221cfc1e987eb0c8e003c1af83f103f1003e1a08021086a1bd439182cb094a12a441981d105be00ca005c257023a119405a835905da0fd40b7857c800300840028007000618b4064861504ae10d425183830c9a000408780530222191c005839102d602f41af8339010214ea005c00309460064084801f010a0ce2000c61500120324000813100320e4427083610b5200da000c615001210d40c5883b001613a4232848d0002089c11780d7086e0ec403a4001895a12cc1a28001078e1fac3e1400b872213843f580ff006d002627384e5027602d2003c023000a000c08b812f045a07cc00e802300ca00740028117025e008c010800301560394007800709d20e4409d816b08ea00240058025086a062c116802703a1001e055843508ca001c09383f48017061c133825b053a016c0054027807606ec291400781560394116843508ca01fc04c84e1095a121c00480cf0546016c0308045026202ec2e2828b000d003e05580e509ce13943f6813b01320026004800f0225007600e80238c2a169c316800d84ae04a2005c0e509d2020c06f40058be6190432b800d0006008400e8435024a002c09880050946008c1ca828700fa04840c58853053e0f4c3a487b10e9e061428b852d04521232011c25701820554013809d10b1007600d8002801b17cc32086570006) (ReplayFast.packedGroup 3 0x2c0088005000600340038009000200ac3798141050e1bac2ee400d825e045c00340018016000400a40038016000c082800900e6003c009802a800b0014005c6290032006c00e400180160034000401382260002007c0f30001000e00b80018016000400981250152013a000c00b00c6002c2d387850016195c00c80110006003c1348001072215ba00cc00b0c290056316800b8032001e314800b0c81001600382c880070054267800500060a9a00ec02b0011005612d80a70029006609c80088017095c00540018232000200ac0b90001004602c8000801f01b4000400b81d20002004c0bf0001)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480239 : (runProg 6 (evenMask 217) (s2480239,get4 s2480239 0) p2480239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h22 h26 h27 h28 h29 h33 h42 h44 h58 h60 h61 h64 h92 h93 h94 h106 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u124 := (R u60 Z3052 60)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u61 (R u57 (R u29 Z3112 29) 57) 61)
  have u63 := (R u61 (R u57 (R u29 Z3118 29) 57) 61)
  have u53 := (R u61 (R u57 (R u29 Z3123 29) 57) 61)
  have u45 := (R u61 (R u57 (R u29 Z3124 29) 57) 61)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2480239 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1129,(R Z2589 u122 122),(R Z4006 u22 22)⟩,⟨(R u71 Z367 71),(R u61 (R u29 Z1451 29) 61),Z2797,Z4124⟩,⟨Z671,Z1868,Z3300,Z671⟩,⟨(R u65 Z849 65),(R (R Z2270 u106 106) u124 124),(R Z3904 u26 26),(R u65 Z849 65)⟩⟩,⟨⟨(R u65 Z66 65),Z1177,(R u60 Z2649 60),(R Z4027 u26 26)⟩,⟨(R u42 Z458 42),Z1606,Z2857,Z4154⟩,⟨(R u7 Z723 7),(R u37 Z1908 37),Z3351,(R u7 Z723 7)⟩,⟨Z906,Z2369,(R Z3941 u22 22),Z906⟩⟩,⟨⟨Z181,Z1219,Z2674,(R (R Z4048 u27 27) u62 62)⟩,⟨Z529,(R (R Z1658 u92 92) u94 94),Z2909,Z529⟩,⟨Z774,Z2011,Z3613,Z774⟩,⟨Z961,Z2430,(R Z3963 u27 27),Z961⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z1336 u92 92) u94 94) u122 122),(R u101 Z2745 101),Z4090⟩,⟨Z583,Z1773,Z3198,Z583⟩,⟨Z801,(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58) u170 170),Z3754,Z801⟩,⟨(R Z1020 u92 92),Z2486,Z3986,(R Z1020 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u7 Z1145 7),Z2594,(R Z4011 u22 22)⟩,⟨Z386,(R (R (R Z1526 u22 22) u26 26) u62 62),Z2813,(R Z4130 u63 63)⟩,⟨Z683,(R u101 Z1889 101),Z3310,Z683⟩,⟨Z868,(R u101 Z2311 101),Z3916,Z868⟩⟩,⟨⟨(R u65 Z71 65),Z1191,(R u60 Z2655 60),(R (R Z4032 u26 26) u62 62)⟩,⟨Z477,Z1620,Z2875,(R Z4160 u62 62)⟩,⟨(R u71 Z740 71),(R u101 Z1933 101),Z3382,(R u71 Z740 71)⟩,⟨Z913,(R Z2377 u106 106),Z3947,Z913⟩⟩,⟨⟨Z185,Z1223,Z2680,Z4068⟩,⟨Z546,(R u101 (R u65 Z1704 65) 101),(R u121 Z2937 121),Z546⟩,⟨Z778,Z2033,Z3651,Z778⟩,⟨Z982,Z2444,Z3970,Z982⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z2777 u22 22) u53 53) u62 62),(R Z4100 u62 62)⟩,⟨(R Z597 u92 92),Z1813,(R (R (R Z3209 u94 94) u122 122) u125 125),(R Z597 u92 92)⟩,⟨Z807,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3811,Z807⟩,⟨Z1053,(R u121 Z2525 121),Z3991,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1158 71),Z2641,(R (R Z4016 u22 22) u63 63)⟩,⟨(R u65 Z422 65),Z1584,Z2834,Z4143⟩,⟨(R Z701 u94 94),(R u101 Z1895 101),Z3317,(R Z701 u94 94)⟩,⟨Z894,Z2329,Z3926,Z894⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1202,Z2660,(R Z4038 u27 27)⟩,⟨(R Z488 u106 106),(R (R Z1630 u64 64) u160 160),(R (R Z2884 u64 64) u184 184),(R (R Z4167 u62 62) u63 63)⟩,⟨Z758,(R u37 (R u7 Z1962 7) 37),Z3388,Z758⟩,⟨Z924,Z2389,Z3954,Z924⟩⟩,⟨⟨Z247,Z1227,Z2689,Z4073⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u42 Z1732 42),(R u121 Z2944 121),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z790,Z2055,Z3666,Z790⟩,⟨(R (R Z996 u28 28) u148 148),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3975,(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1384,Z2784,Z4109⟩,⟨Z632,(R (R Z1839 u44 44) u164 164),(R Z3260 u125 125),Z632⟩,⟨(R u1 Z814 1),Z2218,Z3824,(R u1 Z814 1)⟩,⟨(R (R Z1075 u69 69) u93 93),Z2560,Z3995,(R (R Z1075 u69 69) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u71 Z1167 71),Z2645,(R Z4022 u26 26)⟩,⟨(R u42 Z444 42),Z1589,Z2850,Z4148⟩,⟨Z705,(R u101 Z1901 101),Z3322,Z705⟩,⟨Z902,(R (R Z2353 u45 45) u62 62),(R Z3936 u62 62),Z902⟩⟩,⟨⟨Z161,Z1212,(R u60 Z2664 60),(R Z4043 u27 27)⟩,⟨Z500,(R (R Z1653 u92 92) u94 94),Z2902,Z500⟩,⟨Z768,(R u101 (R u71 Z1988 71) 101),Z3443,Z768⟩,⟨Z948,Z2414,(R Z3959 u63 63),Z948⟩⟩,⟨⟨Z288,(R u121 Z1270 121),(R u101 Z2729 101),(R Z4078 u63 63)⟩,⟨Z573,Z1754,(R u121 Z3038 121),Z573⟩,⟨Z796,(R u121 Z2102 121),Z3691,Z796⟩,⟨Z1008,Z2480,(R Z3980 u22 22),Z1008⟩⟩,⟨⟨(R u7 Z343 7),(R Z1390 u92 92),Z2793,Z4116⟩,⟨Z659,Z1852,Z3293,Z659⟩,⟨(R u65 Z840 65),Z2222,Z3896,(R u65 Z840 65)⟩,⟨Z1125,(R (R Z2567 u58 58) u178 178),(R (R Z4000 u22 22) u27 27),Z1125⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u7 Z1137 7),(R Z2591 u122 122),(R Z4007 u22 22)⟩,⟨(R u71 Z368 71),(R u61 (R u29 Z1456 29) 61),Z2799,Z4125⟩,⟨(R Z675 u142 142),Z1869,Z3304,(R Z675 u142 142)⟩,⟨(R u65 Z853 65),(R (R Z2272 u106 106) u124 124),(R Z3906 u27 27),(R u65 Z853 65)⟩⟩,⟨⟨(R u65 Z67 65),Z1182,Z2650,(R Z4028 u26 26)⟩,⟨Z467,Z1608,Z2859,(R Z4156 u62 62)⟩,⟨(R u7 Z725 7),(R u37 Z1910 37),Z3352,(R u7 Z725 7)⟩,⟨Z907,Z2370,(R Z3942 u26 26),Z907⟩⟩,⟨⟨Z182,Z1220,Z2676,(R (R Z4049 u27 27) u63 63)⟩,⟨Z531,(R u101 (R u65 Z1692 65) 101),Z2910,Z531⟩,⟨Z775,Z2025,Z3632,Z775⟩,⟨Z966,Z2432,Z3965,Z966⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z2748 u125 125),Z4092⟩,⟨(R Z593 u92 92),(R (R Z1787 u3 3) u33 33),(R (R Z3205 u122 122) u125 125),(R Z593 u92 92)⟩,⟨Z802,(R (R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58) u170 170),Z3756,Z802⟩,⟨(R Z1021 u92 92),Z2487,Z3987,(R Z1021 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u7 Z1146 7),(R (R (R Z2615 u49 49) u59 59) u179 179),(R Z4012 u22 22)⟩,⟨Z387,Z1553,(R (R Z2830 u53 53) u63 63),(R Z4131 u63 63)⟩,⟨Z687,(R u101 Z1890 101),(R Z3311 u124 124),Z687⟩,⟨Z880,(R u101 Z2313 101),Z3919,Z880⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1199,(R u60 Z2656 60),(R (R Z4033 u26 26) u63 63)⟩,⟨Z478,(R (R Z1627 u28 28) u160 160),(R (R Z2880 u64 64) u184 184),(R Z4161 u63 63)⟩,⟨(R u71 Z745 71),(R u101 Z1936 101),Z3384,(R u71 Z745 71)⟩,⟨Z917,(R Z2378 u106 106),Z3949,Z917⟩⟩,⟨⟨Z186,Z1224,Z2683,Z4069⟩,⟨Z547,Z1712,(R u121 Z2938 121),Z547⟩,⟨Z785,Z2034,Z3661,Z785⟩,⟨(R (R Z992 u28 28) u148 148),Z2450,Z3972,(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z320 71),Z1378,(R (R (R Z2778 u22 22) u53 53) u62 62),(R Z4102 u63 63)⟩,⟨(R Z598 u92 92),Z1814,(R (R Z3210 u94 94) u122 122),(R Z598 u92 92)⟩,⟨Z809,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3813,Z809⟩,⟨Z1056,(R u121 Z2529 121),Z3992,Z1056⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1161 71),Z2642,(R (R Z4017 u26 26) u27 27)⟩,⟨(R u65 Z424 65),Z1585,Z2837,(R Z4145 u62 62)⟩,⟨(R Z702 u94 94),(R u101 Z1896 101),Z3318,(R Z702 u94 94)⟩,⟨Z895,(R u42 Z2340 42),Z3928,Z895⟩⟩,⟨⟨Z141,(R Z1205 u22 22),(R u60 Z2661 60),(R Z4039 u27 27)⟩,⟨Z493,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2885 u64 64) u184 184),Z493⟩,⟨Z761,(R u37 (R u7 Z1971 7) 37),Z3390,Z761⟩,⟨(R (R Z943 u3 3) u27 27),(R (R Z2406 u45 45) u63 63),Z3955,(R (R Z943 u3 3) u27 27)⟩⟩,⟨⟨Z284,Z1228,Z2692,Z4074⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z1735 u33 33),(R (R (R u121 Z2945 121) u122 122) u125 125),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z791,Z2056,Z3670,Z791⟩,⟨Z997,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3976,Z997⟩⟩,⟨⟨Z334,Z1385,Z2788,Z4110⟩,⟨(R (R Z649 u69 69) u93 93),(R (R Z1842 u44 44) u164 164),(R Z3261 u125 125),(R (R Z649 u69 69) u93 93)⟩,⟨(R u1 Z817 1),Z2219,Z3854,(R u1 Z817 1)⟩,⟨Z1121,(R (R (R Z2562 u49 49) u58 58) u178 178),(R Z3997 u62 62),Z1121⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u71 Z1172 71),Z2646,(R Z4023 u26 26)⟩,⟨(R u42 Z447 42),Z1597,Z2853,Z4149⟩,⟨(R u7 Z710 7),(R u101 (R Z1904 u69 69) 101),Z3324,(R u7 Z710 7)⟩,⟨Z903,Z2358,(R Z3938 u63 63),Z903⟩⟩,⟨⟨(R Z163 u3 3),Z1213,(R u60 Z2665 60),(R Z4044 u27 27)⟩,⟨(R (R Z519 u3 3) u27 27),(R (R Z1654 u92 92) u94 94),Z2906,(R (R Z519 u3 3) u27 27)⟩,⟨Z770,(R u101 (R u71 Z1997 71) 101),Z3501,Z770⟩,⟨Z950,Z2415,Z3960,Z950⟩⟩,⟨⟨Z290,(R u121 Z1271 121),(R u101 Z2732 101),Z4080⟩,⟨Z574,(R Z1760 u106 106),(R u121 Z3039 121),Z574⟩,⟨Z797,(R u121 Z2106 121),Z3742,Z797⟩,⟨Z1012,Z2481,(R Z3981 u26 26),Z1012⟩⟩,⟨⟨(R u7 Z344 7),(R Z1391 u92 92),Z2794,Z4118⟩,⟨Z664,Z1865,Z3294,Z664⟩,⟨(R u65 Z843 65),Z2256,Z3898,(R u65 Z843 65)⟩,⟨(R Z1126 u94 94),Z2574,(R Z4002 u22 22),(R Z1126 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1139 7),(R Z2592 u122 122),(R Z4009 u22 22)⟩,⟨(R u71 Z369 71),(R (R u29 (R Z1468 u25 25) 29) u157 157),Z2802,(R Z4128 u62 62)⟩,⟨(R Z678 u142 142),(R u37 Z1873 37),Z3305,(R Z678 u142 142)⟩,⟨(R u65 Z856 65),(R (R Z2275 u106 106) u124 124),Z3910,(R u65 Z856 65)⟩⟩,⟨⟨(R u65 Z69 65),Z1187,(R u60 Z2652 60),(R Z4029 u26 26)⟩,⟨Z469,Z1609,Z2862,(R Z4157 u63 63)⟩,⟨(R u71 Z736 71),(R u37 Z1911 37),Z3353,(R u71 Z736 71)⟩,⟨Z908,Z2371,(R Z3943 u27 27),Z908⟩⟩,⟨⟨Z183,Z1221,Z2677,Z4066⟩,⟨Z535,(R u101 (R u65 Z1698 65) 101),Z2911,Z535⟩,⟨Z776,Z2028,Z3644,Z776⟩,⟨Z970,Z2435,Z3967,Z970⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1338 u92 92) u122 122),Z2753,Z4094⟩,⟨(R Z595 u92 92),(R (R Z1788 u3 3) u33 33),(R (R (R Z3206 u94 94) u122 122) u125 125),(R Z595 u92 92)⟩,⟨Z803,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3757,Z803⟩,⟨(R Z1022 u92 92),(R u121 Z2516 121),Z3988,(R Z1022 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1148 7),(R (R (R Z2616 u49 49) u59 59) u179 179),(R Z4013 u22 22)⟩,⟨(R u1 Z398 1),(R u29 Z1555 29),(R (R Z2832 u53 53) u63 63),Z4140⟩,⟨Z696,(R u101 Z1891 101),(R Z3315 u124 124),Z696⟩,⟨Z891,(R u101 Z2317 101),Z3920,Z891⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1200,(R u60 Z2658 60),(R Z4035 u27 27)⟩,⟨Z480,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2881 u64 64) u184 184),(R Z4163 u62 62)⟩,⟨(R u71 Z746 71),(R u101 Z1939 101),Z3385,(R u71 Z746 71)⟩,⟨Z918,(R Z2381 u106 106),Z3950,Z918⟩⟩,⟨⟨Z187,Z1225,Z2685,Z4071⟩,⟨Z548,(R u42 Z1726 42),(R u121 Z2942 121),Z548⟩,⟨Z787,Z2051,Z3663,Z787⟩,⟨(R (R Z994 u28 28) u148 148),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3973,(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z321 71),Z1379,Z2781,Z4103⟩,⟨(R (R Z621 u5 5) u45 45),Z1817,(R Z3258 u125 125),(R (R Z621 u5 5) u45 45)⟩,⟨Z810,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3816,Z810⟩,⟨(R (R Z1070 u69 69) u93 93),(R u121 Z2532 121),Z3993,(R (R Z1070 u69 69) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1163 71),Z2643,(R Z4019 u26 26)⟩,⟨Z436,Z1586,Z2841,(R Z4146 u63 63)⟩,⟨(R Z703 u94 94),(R u101 Z1898 101),Z3319,(R Z703 u94 94)⟩,⟨Z899,(R u42 Z2342 42),Z3930,Z899⟩⟩,⟨⟨Z155,Z1209,(R u60 Z2662 60),(R Z4040 u27 27)⟩,⟨Z494,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2887,Z494⟩,⟨Z764,(R u37 (R u7 Z1973 7) 37),Z3424,Z764⟩,⟨Z945,(R (R Z2408 u45 45) u63 63),Z3956,Z945⟩⟩,⟨⟨Z285,Z1233,(R Z2694 u124 124),Z4075⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1750,(R u121 Z3036 121),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z794,Z2057,Z3689,Z794⟩,⟨Z999,Z2465,(R Z3978 u62 62),Z999⟩⟩,⟨⟨(R u7 Z335 7),(R Z1388 u92 92),Z2790,(R Z4112 u62 62)⟩,⟨(R (R Z651 u69 69) u93 93),(R (R Z1844 u44 44) u164 164),(R Z3263 u125 125),(R (R Z651 u69 69) u93 93)⟩,⟨(R u1 Z823 1),Z2220,Z3866,(R u1 Z823 1)⟩,⟨(R Z1123 u94 94),(R (R (R Z2563 u49 49) u58 58) u178 178),(R Z3998 u63 63),(R Z1123 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u71 Z1174 71),Z2647,(R Z4024 u26 26)⟩,⟨(R u42 Z453 42),Z1598,Z2855,(R Z4151 u62 62)⟩,⟨(R u7 Z716 7),(R u37 Z1906 37),Z3327,(R u7 Z716 7)⟩,⟨Z904,Z2359,Z3939,Z904⟩⟩,⟨⟨(R Z164 u3 3),Z1215,Z2666,(R Z4045 u27 27)⟩,⟨Z522,(R (R Z1655 u92 92) u94 94),Z2907,Z522⟩,⟨Z771,(R u101 (R u71 Z1999 71) 101),Z3545,Z771⟩,⟨Z952,Z2418,(R Z3961 u22 22),Z952⟩⟩,⟨⟨Z293,(R u121 Z1276 121),(R u101 Z2738 101),Z4083⟩,⟨Z577,(R Z1763 u106 106),(R u121 Z3040 121),Z577⟩,⟨Z798,(R u42 Z2135 42),Z3746,Z798⟩,⟨(R Z1017 u92 92),Z2482,(R Z3982 u27 27),(R Z1017 u92 92)⟩⟩,⟨⟨(R Z360 u136 136),(R Z1392 u92 92),Z2795,Z4119⟩,⟨Z665,Z1866,Z3298,Z665⟩,⟨(R u65 Z845 65),Z2258,Z3900,(R u65 Z845 65)⟩,⟨(R Z1127 u94 94),Z2580,(R Z4004 u22 22),(R Z1127 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u7 Z1141 7),(R Z2593 u122 122),(R Z4010 u22 22)⟩,⟨(R u71 Z370 71),(R u29 Z1503 29),Z2806,(R Z4129 u62 62)⟩,⟨Z679,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u45 45) u53 53),Z3306,Z679⟩,⟨Z864,(R u101 Z2304 101),Z3914,Z864⟩⟩,⟨⟨(R u65 Z70 65),Z1189,Z2654,(R Z4030 u26 26)⟩,⟨Z472,Z1614,Z2869,Z4158⟩,⟨(R u71 Z739 71),(R u37 Z1913 37),Z3359,(R u71 Z739 71)⟩,⟨Z910,Z2375,Z3945,Z910⟩⟩,⟨⟨Z184,Z1222,Z2679,Z4067⟩,⟨Z538,(R u101 (R u65 Z1703 65) 101),(R u121 Z2936 121),Z538⟩,⟨Z777,Z2031,Z3645,Z777⟩,⟨Z976,Z2437,Z3969,Z976⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1339 u94 94) u122 122),Z2765,Z4096⟩,⟨(R Z596 u92 92),Z1799,(R (R (R Z3207 u94 94) u122 122) u125 125),(R Z596 u92 92)⟩,⟨Z804,Z2170,Z3810,Z804⟩,⟨(R u29 Z1034 29),(R u121 Z2523 121),Z3989,(R u29 Z1034 29)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u7 Z1149 7),(R (R (R Z2618 u49 49) u59 59) u179 179),(R (R Z4015 u22 22) u62 62)⟩,⟨(R u65 Z415 65),(R u29 Z1556 29),Z2833,Z4141⟩,⟨(R Z699 u94 94),(R u101 Z1892 101),(R Z3316 u124 124),(R Z699 u94 94)⟩,⟨Z892,(R Z2325 u125 125),Z3924,Z892⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1201,Z2659,(R Z4037 u27 27)⟩,⟨Z483,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2882 u184 184),(R Z4164 u63 63)⟩,⟨(R u71 Z751 71),(R u101 Z1941 101),Z3386,(R u71 Z751 71)⟩,⟨Z921,Z2382,Z3953,Z921⟩⟩,⟨⟨Z188,Z1226,Z2686,Z4072⟩,⟨Z557,(R u42 Z1729 42),(R u121 Z2943 121),Z557⟩,⟨Z788,Z2054,Z3665,Z788⟩,⟨(R (R Z995 u28 28) u148 148),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3974,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z330 71),Z1381,Z2783,Z4106⟩,⟨Z626,Z1822,(R Z3259 u125 125),Z626⟩,⟨Z811,Z2217,Z3823,Z811⟩,⟨(R (R Z1074 u69 69) u93 93),Z2537,Z3994,(R (R Z1074 u69 69) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u71 Z1165 71),Z2644,(R Z4021 u26 26)⟩,⟨Z440,Z1588,Z2843,Z4147⟩,⟨(R Z704 u94 94),(R u101 Z1899 101),Z3321,(R Z704 u94 94)⟩,⟨Z901,(R u42 Z2347 42),Z3932,Z901⟩⟩,⟨⟨Z158,Z1210,Z2663,(R Z4042 u27 27)⟩,⟨Z497,Z1641,Z2888,Z497⟩,⟨Z765,(R u37 (R u7 Z1974 7) 37),Z3427,Z765⟩,⟨Z947,Z2411,(R Z3958 u62 62),Z947⟩⟩,⟨⟨Z287,(R u121 Z1265 121),(R Z2695 u124 124),(R Z4077 u62 62)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1751,(R u121 Z3037 121),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z795,Z2061,Z3690,Z795⟩,⟨Z1002,Z2471,(R Z3979 u63 63),Z1002⟩⟩,⟨⟨(R u7 Z341 7),(R Z1389 u92 92),Z2792,(R Z4113 u63 63)⟩,⟨Z652,Z1849,Z3292,Z652⟩,⟨(R (R (R Z833 u25 25) u49 49) u145 145),Z2221,Z3868,(R (R (R Z833 u25 25) u49 49) u145 145)⟩,⟨(R Z1124 u94 94),(R (R (R Z2565 u49 49) u58 58) u178 178),(R (R Z3999 u22 22) u26 26),(R Z1124 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u71 Z1175 71),Z2648,(R Z4026 u26 26)⟩,⟨(R u42 Z455 42),(R Z1600 u93 93),Z2856,(R Z4152 u63 63)⟩,⟨(R u7 Z722 7),(R u37 Z1907 37),Z3328,(R u7 Z722 7)⟩,⟨Z905,Z2365,Z3940,Z905⟩⟩,⟨⟨Z179,Z1217,(R u60 Z2667 60),(R Z4046 u27 27)⟩,⟨Z525,(R Z1657 u92 92),Z2908,Z525⟩,⟨Z772,(R u101 (R u71 Z2000 71) 101),Z3604,Z772⟩,⟨Z958,Z2420,(R Z3962 u26 26),Z958⟩⟩,⟨⟨(R Z296 u69 69),(R u121 Z1277 121),(R u101 Z2742 101),Z4088⟩,⟨Z579,Z1765,(R u121 Z3041 121),Z579⟩,⟨Z799,(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58) u170 170),Z3752,Z799⟩,⟨(R Z1018 u92 92),Z2485,Z3984,(R Z1018 u92 92)⟩⟩,⟨⟨(R u71 Z365 71),Z1393,Z2796,Z4120⟩,⟨Z668,Z1867,Z3299,Z668⟩,⟨(R u65 Z847 65),Z2267,(R Z3902 u22 22),(R u65 Z847 65)⟩,⟨(R Z1128 u94 94),(R Z2588 u122 122),(R Z4005 u22 22),(R Z1128 u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480239 ok2480239)
