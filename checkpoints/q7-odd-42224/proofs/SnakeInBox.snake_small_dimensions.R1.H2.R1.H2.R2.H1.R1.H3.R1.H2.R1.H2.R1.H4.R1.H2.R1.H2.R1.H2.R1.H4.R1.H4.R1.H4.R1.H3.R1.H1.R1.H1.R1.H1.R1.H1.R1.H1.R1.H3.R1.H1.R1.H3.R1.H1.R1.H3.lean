import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2487461 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 105563317338136) (lf 286725) (lf 286725)) (lf 2886000675) (lf 1728707) (lf 16712007896)) (node (node (lf 95118293049477) (lf 126456320278586) (lf 95118293049477) (lf 95118293049477)) (lf 58826892337187) (lf 14698602707) (lf 3293443)) (node (lf 99516339658901) (lf 106114751766673) (lf 1135028616763637916) (lf 3359035)) (node (lf 981871590655615122) (lf 1126004372998078618) (lf 16040960235) (lf 3408241))) (node (node (node (lf 872488965) (lf 13087506460) (lf 872488965) (lf 872488965)) (lf 1315079681447600132) (lf 180326886850628) (lf 16980598971)) (node (node (lf 1433735) (lf 14362894422) (lf 1433735) (lf 1433735)) (lf 24741897609229) (lf 119311441748167) (lf 3326223)) (node (lf 84023517546408279781031942) (lf 12148170899) (lf 193520355475488) (lf 3342663)) (node (lf 990879889489035404) (lf 69823216705591) (lf 15906726061) (lf 3391869))) (node (node (node (lf 13221601413) (lf 126455380754476) (lf 13221601413) (lf 13221601413)) (lf 12148056197) (lf 1925315) (lf 140754468946140)) (node (node (lf 7674638256168252833928) (lf 16913129596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719399) (lf 6241869851) (lf 3522845)) (node (lf 18143619768329) (lf 99517749035156) (lf 15638225061) (lf 3539285)) (node (lf 14966579355) (lf 105015911309487) (lf 140203773485287) (lf 10470088732))) (node (node (node (lf 1677795333) (lf 102266795671606) (lf 1677795333) (lf 1677795333)) (lf 11208532105) (lf 14832738445) (lf 1153061708313116862)) (node (lf 1677893651) (lf 16040452263) (lf 8389369947) (lf 3391789)) (node (lf 972865490711134344) (lf 100617260679318) (lf 1071984270166769830) (lf 3490145)) (node (lf 2214797329) (lf 1441187619047604256) (lf 1007699) (lf 1695879)))) (node (node (node (node (lf 9518817198302440767492) (lf 13892780056) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 87650737709102135901454371) (lf 565253) (lf 8389615723)) (node (node (lf 918828891648401540) (lf 12885450816) (lf 918828891648401540) (lf 918828891648401540)) (lf 102816082665643) (lf 6241804309) (lf 3449251)) (node (lf 810731505810817156) (lf 3691421747) (lf 8523604059) (lf 3522875)) (node (lf 10478164982626875818004) (lf 1564735) (lf 16040943787) (lf 3506545))) (node (node (node (lf 2483134469) (lf 16644276252) (lf 2483134469) (lf 2483134469)) (lf 99517413499043) (lf 630851) (lf 16846250171)) (node (node (lf 927837191354318982) (lf 2031811) (lf 927837191354318982) (lf 927837191354318982)) (lf 11068532859376786292748) (lf 119311441649815) (lf 3277079)) (node (lf 100615985504407) (lf 12550824099) (lf 1859683) (lf 3457353)) (node (lf 4228128799) (lf 69823216672799) (lf 15906480301) (lf 3506557))) (node (node (node (lf 7231862348606289805445) (lf 100067638165556) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540203047) (lf 6241755205) (lf 69826438225983)) (node (node (lf 1812127763) (lf 16644751446) (lf 1812127763) (lf 1812127763)) (lf 4228243499) (lf 104576584825608357357961242) (lf 3178789)) (node (lf 1261025489527685128) (lf 1396149973036711974) (lf 129757540286628) (lf 3473751)) (node (lf 8191210140627843104918) (lf 140200551866527) (lf 1144045712696983758) (lf 12080701492))) (node (node (node (lf 9731907717) (lf 13893025846) (lf 9731907717) (lf 9731907717)) (lf 15637733513) (lf 778319) (lf 141304358969537)) (node (lf 1946361877) (lf 35737416622125) (lf 761885) (lf 3178801)) (node (lf 32437539397651) (lf 34638576050203) (lf 16712016103) (lf 3359079)) (node (lf 88521357631641) (lf 106115624206496) (lf 679987) (lf 15436144742)))) (node (node (node (node (lf 1597573) (lf 138548666662936) (lf 1597573) (lf 1597573)) (lf 11476983971) (lf 6912925767) (lf 8523833435)) (node (node (lf 647185) (lf 117660629778496) (lf 647185) (lf 647185)) (lf 102816082649251) (lf 186922480205844) (lf 3227913)) (node (lf 47830433718291) (lf 3959873587) (lf 105785658223678075989245982) (lf 3375425)) (node (lf 88521223397517) (lf 69823350956091) (lf 8389501035) (lf 3424627))) (node (node (node (lf 4630814725) (lf 100067101294636) (lf 4630814725) (lf 4630814725)) (lf 11611185285) (lf 12175328519692063703106) (lf 208915598884972)) (node (node (lf 2214731785) (lf 17047249022) (lf 2214731785) (lf 2214731785)) (lf 130303739125925) (lf 972895731106496662) (lf 3424537)) (node (lf 118209782145171) (lf 169328347856932) (lf 13060772241828601151522) (lf 3244363)) (node (lf 6375596055) (lf 106115691405487) (lf 7449960551) (lf 3408255))) (node (node (node (lf 319495) (lf 13087703092) (lf 319495) (lf 319495)) (lf 12282290339) (lf 7315496973) (lf 1720444884026638398)) (node (node (lf 14161191059) (lf 138553901154406) (lf 14161191059) (lf 14161191059)) (lf 11879702699) (lf 14832853147) (lf 3326245)) (node (lf 119307817394327) (lf 11437260579116744491030) (lf 13208364209916567371846) (lf 3539291)) (node (lf 2214846489) (lf 9371810785588483047582) (lf 7449976881) (lf 12483354682))) (node (node (node (lf 24740152582149) (lf 138550679928886) (lf 24740152582149) (lf 24740152582149)) (lf 127555161342116) (lf 1827023) (lf 141304291852480)) (node (lf 1946329093) (lf 4362477613) (lf 8389369933) (lf 3473717)) (node (lf 10404369013426501148690) (lf 11585104751532957843482) (lf 1925227) (lf 3506535)) (node (lf 106113677893785) (lf 140750441808032) (lf 2056371) (lf 16912539772)))) (node (node (node (node (lf 1597587) (lf 100066027552796) (lf 1597587) (lf 1597587)) (lf 1351717) (lf 7047012421) (lf 114248139091603012690067514)) (node (node (lf 1302673) (lf 139650862661696) (lf 1302673) (lf 1302673)) (lf 1053944579064430763) (lf 1540282755446358086) (lf 3211535)) (node (lf 47832446984211) (lf 3959840787) (lf 1004422578034032798) (lf 3506497)) (node (lf 8117288054694580748428) (lf 69823350956079) (lf 8389500973) (lf 3187075))) (node (node (node (lf 11074084997) (lf 13087637548) (lf 11074084997) (lf 11074084997)) (lf 1351813) (lf 1925325) (lf 141304224768237)) (node (node (lf 10805715085) (lf 15436734566) (lf 10805715085) (lf 10805715085)) (lf 1062946280693907620) (lf 16644776150) (lf 3195163)) (node (lf 7896026205551422750854) (lf 169328347742228) (lf 15772475619) (lf 3391829)) (node (lf 12819112095) (lf 106115691372703) (lf 8523735087) (lf 3539327))) (node (node (node (lf 1368199) (lf 126455917625396) (lf 1368199) (lf 1368199)) (lf 15503646887) (lf 14832738501) (lf 141304358756543)) (node (node (lf 12013756563) (lf 139654889193596) (lf 12013756563) (lf 12013756563)) (lf 11745452199) (lf 1810525) (lf 3309863)) (node (lf 119307817394313) (lf 105015642742935) (lf 131407277777063) (lf 3375457)) (node (lf 35736342732817) (lf 1441187619047604256) (lf 202317522370608) (lf 1105987))) (node (node (node (lf 86321394720901) (lf 13087752250) (lf 86321394720901) (lf 86321394720901)) (lf 127555161325704) (lf 712787) (lf 3227907)) (node (lf 86321931657363) (lf 11879702701) (lf 139103053652125) (lf 3408183)) (node (lf 120407060603027) (lf 138001528610971) (lf 8255299691) (lf 3539307)) (node (lf 864779649745617040) (lf 680003) (lf 137454121795762) (lf 94568200896536))))) (node (node (node (node (node (lf 286727) (lf 10201096216) (lf 286727) (lf 286727)) (lf 3422871587) (lf 1859779) (lf 140754200363224)) (node (node (lf 112710479093893) (lf 16644522042) (lf 112710479093893) (lf 112710479093893)) (lf 58827831877675) (lf 14430134419) (lf 3326211)) (node (lf 99516071190661) (lf 12953460881) (lf 138553297830044) (lf 3391803)) (node (lf 981886983952629915) (lf 1126004372998013082) (lf 15906726059) (lf 3441009))) (node (node (node (lf 1409359877) (lf 10469629980) (lf 1409359877) (lf 1409359877)) (lf 11611185315) (lf 180324605132808) (lf 17114816747)) (node (node (lf 1433759) (lf 15435874371) (lf 1433759) (lf 1433759)) (lf 11068262641749675245580) (lf 119311441748119) (lf 3195157)) (node (lf 87421443301523) (lf 12550856883) (lf 193520355475488) (lf 3375433)) (node (lf 1302559) (lf 69823216705583) (lf 139104127639725) (lf 3416479))) (node (node (node (lf 11074183301) (lf 16644407340) (lf 11074183301) (lf 11074183301)) (lf 1368103) (lf 1925339) (lf 139105000063196)) (node (node (lf 1204243) (lf 17046683727) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 8255168603) (lf 3178785)) (node (lf 18143619751945) (lf 12148048020) (lf 129757943185604) (lf 3359063)) (node (lf 12819095703) (lf 105015911309471) (lf 131407411994799) (lf 11543085063))) (node (node (node (lf 1677860873) (lf 105565330604086) (lf 1677860873) (lf 1677860873)) (lf 15637733541) (lf 15906480269) (lf 1148555359906676926)) (node (lf 1946329107) (lf 16040583343) (lf 68725718605853) (lf 3440941)) (node (lf 972865490711117960) (lf 104465886920854) (lf 1071983720075411622) (lf 3514795)) (node (lf 4362346521) (lf 175926222913568) (lf 1007667) (lf 14362001415)))) (node (node (node (node (lf 1106053) (lf 117657945423896) (lf 1106053) (lf 1106053)) (lf 11208532131) (lf 13758931077) (lf 8389615707)) (node (node (lf 918828892453732493) (lf 13087801408) (lf 918828892453732493) (lf 918828892453732493)) (lf 102815948431523) (lf 6241689621) (lf 3490053)) (node (lf 810733704834072708) (lf 3959857203) (lf 8523604055) (lf 3244351)) (node (lf 10478164980977407000588) (lf 35738356244535) (lf 15772442795) (lf 3539313))) (node (node (node (lf 4630618117) (lf 138548935098396) (lf 4630618117) (lf 4630618117)) (lf 11611185315) (lf 876621) (lf 16846119099)) (node (node (lf 1187857) (lf 16912449603) (lf 1187857) (lf 1187857)) (lf 11068532859376786243596) (lf 122609976533143) (lf 3326231)) (node (lf 118208171548823) (lf 12550824083) (lf 7181492323) (lf 3490121)) (node (lf 6375612447) (lf 96111964126363120197550110) (lf 139104127393965) (lf 3539325))) (node (node (node (lf 1105927) (lf 102266661453876) (lf 1105927) (lf 1105927)) (lf 10846928735012479320070) (lf 7315497029) (lf 1720444884832075870)) (node (node (lf 10134659219) (lf 138552827412566) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 14967087323) (lf 3195173)) (node (lf 1261025489527668744) (lf 1396149973036711958) (lf 129757942939812) (lf 3490135)) (node (lf 1318945) (lf 140200551833775) (lf 1076488969238724782) (lf 12214255623))) (node (node (node (lf 10268778629) (lf 117659958689846) (lf 10268778629) (lf 10268778629)) (lf 15637815461) (lf 909391) (lf 141304224751809)) (node (lf 29138736029701) (lf 3288719405) (lf 8389369933) (lf 3375413)) (node (lf 50031738724379) (lf 11584834533905444192282) (lf 1908967) (lf 3408231)) (node (lf 106113677910173) (lf 140750441922736) (lf 1666398938913718322) (lf 2031623)))) (node (node (node (node (lf 1204359) (lf 139648178307096) (lf 1204359) (lf 1204359)) (lf 12013854883) (lf 98531217821735768159698950) (lf 8523833403)) (node (node (lf 385055) (lf 126456722931776) (lf 385055) (lf 385055)) (lf 129205167055019) (lf 1531274456344330260) (lf 3178765)) (node (lf 30238650343447) (lf 3691405347) (lf 140202699612375) (lf 3408193)) (node (lf 121506572230805) (lf 35738356211759) (lf 7315742765) (lf 3473779))) (node (node (node (lf 78582687194285503361908741) (lf 102266124582956) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1417381) (lf 1695949) (lf 208915598884956)) (node (node (lf 3288473609) (lf 14362001487) (lf 3288473609) (lf 3288473609)) (lf 130303739125901) (lf 999917878962077846) (lf 3473689)) (node (lf 118209782210711) (lf 169328347856916) (lf 1892579) (lf 3260747)) (node (lf 6375858207) (lf 106115691405471) (lf 8523735147) (lf 3441023))) (node (node (node (lf 581639) (lf 12080242740) (lf 581639) (lf 581639)) (lf 15503515811) (lf 14027432133) (lf 14093884496544365527102)) (node (node (lf 10403111059) (lf 139653412798566) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 14967070875) (lf 3211559)) (node (lf 119307280507017) (lf 105015642841255) (lf 13208364209916567371814) (lf 3277151)) (node (lf 4362346527) (lf 9371806279240076607646) (lf 7449944113) (lf 12885426183))) (node (node (node (lf 24740957921293) (lf 139650191573046) (lf 24740957921293) (lf 24740957921293)) (lf 1044931881714614408) (lf 1958095) (lf 141304157634752)) (node (lf 3557007381) (lf 3288702993) (lf 8389369885) (lf 3506485)) (node (lf 87421711769747) (lf 11585104749883086422042) (lf 7315742819) (lf 3539303)) (node (lf 106113677893777) (lf 1597507) (lf 1859795) (lf 17046683655)))) (node (node (node (node (lf 1597603) (lf 102265050841116) (lf 1597603) (lf 1597603)) (lf 29140078338083) (lf 4765294601) (lf 17114833147)) (node (node (lf 1433745) (lf 1695811) (lf 1433745) (lf 1433745)) (lf 1053944579064422562) (lf 1540282755446358038) (lf 3244303)) (node (lf 47832447049751) (lf 12282405043) (lf 1144036915530023070) (lf 3522881)) (node (lf 990879889489084564) (lf 69823350956063) (lf 7315497005) (lf 3219847))) (node (node (node (lf 13221568645) (lf 11543371820) (lf 13221568645) (lf 13221568645)) (lf 99517413499013) (lf 1794255) (lf 141304224653533)) (node (node (lf 10805715081) (lf 2031695) (lf 10805715081) (lf 10805715081)) (lf 1062944631225090188) (lf 14564376728) (lf 3244315)) (node (lf 1253401) (lf 12148162724) (lf 15504007331) (lf 3424597)) (node (lf 14966595743) (lf 140200686117047) (lf 69826438324327) (lf 10200743943))) (node (node (node (lf 1630343) (lf 16644472884) (lf 1630343) (lf 1630343)) (lf 127005875364007) (lf 15906480325) (lf 1153061709118554334)) (node (lf 14161240211) (lf 12819226795) (lf 761947) (lf 3195179)) (node (lf 720660063086346376) (lf 855784546461073558) (lf 1071984270166999238) (lf 3408225)) (node (lf 2214830097) (lf 175926223028272) (lf 202317522337840) (lf 1597575))) (node (node (node (lf 95118293082253) (lf 12482895930) (lf 95118293082253) (lf 95118293082253)) (lf 1400875) (lf 745555) (lf 3252619)) (node (lf 99516071190675) (lf 12953460911) (lf 138553297944780) (lf 3424567)) (node (lf 120409073885339) (lf 102816351084699) (lf 7449960491) (lf 3244399)) (node (lf 2617548835) (lf 811075) (lf 141303956185305) (lf 98966247473176))))) (node (node (node (node (node (lf 286739) (lf 13087473688) (lf 286739) (lf 286739)) (lf 6644097059) (lf 1613893) (lf 2056315)) (node (node (lf 112711552966797) (lf 138550948364346) (lf 112711552966797) (lf 112711552966797)) (lf 58827831861283) (lf 14698569875) (lf 3350935)) (node (lf 99516339626117) (lf 864788446912544912) (lf 1826911) (lf 3440955)) (node (lf 981886983952621714) (lf 1126002723126591642) (lf 16040943843) (lf 3457393))) (node (node (node (lf 2483101701) (lf 117658213859356) (lf 2483101701) (lf 2483101701)) (lf 12148056227) (lf 180326886850568) (lf 17114816731)) (node (node (lf 1695903) (lf 15436636262) (lf 1695903) (lf 1695903)) (lf 11068532859376786292772) (lf 122610110881991) (lf 3211543)) (node (lf 100615582834835) (lf 12282388643) (lf 23623090208) (lf 3408201)) (node (lf 2214846491) (lf 69823216705567) (lf 16980484301) (lf 3441021))) (node (node (node (lf 13221666949) (lf 138550008840236) (lf 13221666949) (lf 13221666949)) (lf 30239724199971) (lf 1053962173398220994) (lf 140754468831452)) (node (node (lf 1543675923) (lf 17047347326) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 6376087579) (lf 3244321)) (node (lf 1261025489527685140) (lf 1499191) (lf 129757943185572) (lf 3408215)) (node (lf 14966579351) (lf 140200551866551) (lf 140203773485231) (lf 11543830572))) (node (node (node (lf 9739988966106397196292) (lf 13087719478) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11879637129) (lf 1695823) (lf 141304359002361)) (node (lf 3556941843) (lf 8781505959783715651750) (lf 761933) (lf 3457325)) (node (lf 1269787) (lf 855784546461073558) (lf 1908841) (lf 3539297)) (node (lf 4362346513) (lf 141300197744817) (lf 811091) (lf 14362402902)))) (node (node (node (node (lf 1204357) (lf 126454038577176) (lf 1204357) (lf 1204357)) (lf 11476967587) (lf 112163408068740) (lf 8389615675)) (node (node (lf 253969) (lf 12885549120) (lf 253969) (lf 253969)) (lf 129204227498147) (lf 186923151409220) (lf 3514795)) (node (lf 1237015) (lf 3557187619) (lf 6376054815) (lf 3277119)) (node (lf 10478164982626875768844) (lf 35738356244527) (lf 9224444023324234498218) (lf 3359091))) (node (node (node (lf 2483200005) (lf 139648446742556) (lf 2483200005) (lf 2483200005)) (lf 12148056227) (lf 876611) (lf 2072701)) (node (node (lf 1140957193) (lf 16913031292) (lf 1140957193) (lf 1140957193)) (lf 130304007577771) (lf 999917878962176198) (lf 3375385)) (node (lf 118209782161559) (lf 6863008549520194945170) (lf 6913024035) (lf 3539273)) (node (lf 4228112411) (lf 96114251522628260181950494) (lf 1135037413930401964) (lf 3359103))) (node (node (node (lf 73735) (lf 105565196386356) (lf 73735) (lf 73735)) (lf 10847144907794593103878) (lf 5167947789) (lf 1720444884832075838)) (node (node (lf 10403094675) (lf 139652339056726) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 14832853203) (lf 3227941)) (node (lf 119307280507029) (lf 1396146124410372118) (lf 1892455) (lf 3539287)) (node (lf 35736342749213) (lf 140200551833759) (lf 1144045712696787118) (lf 12214919222))) (node (node (node (lf 10268844169) (lf 126456051843126) (lf 10268844169) (lf 10268844169)) (lf 15637717129) (lf 1712335) (lf 141304291885304)) (node (lf 1677893637) (lf 4362477615) (lf 6241755165) (lf 3391797)) (node (lf 10404224882845128286226) (lf 11585104751532957909034) (lf 16712016103) (lf 3424615)) (node (lf 106113677910169) (lf 140750441922720) (lf 2056419) (lf 2031751)))) (node (node (node (node (lf 1335431) (lf 94568469331996) (lf 1335431) (lf 1335431)) (lf 15235080355) (lf 963883583311200390) (lf 8255266875)) (node (node (lf 9961593105864873607174) (lf 16644571200) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129205167022243) (lf 186923151294484) (lf 3195149)) (node (lf 47830836387863) (lf 3691405331) (lf 122610245099679) (lf 3440961)) (node (lf 121506572181645) (lf 35738356211743) (lf 68726792478765) (lf 3252619))) (node (node (node (lf 9463472261) (lf 105564659515436) (lf 9463472261) (lf 9463472261)) (lf 12148056197) (lf 1679555) (lf 1711436586065690716)) (node (node (lf 3288604689) (lf 14362992726) (lf 3288604689) (lf 3288604689)) (lf 130303739076749) (lf 999917328870719638) (lf 3490073)) (node (lf 6715326495144419672198) (lf 1387137825643986964) (lf 1925347) (lf 3342667)) (node (lf 10805829787) (lf 140200686117051) (lf 8523735143) (lf 3473791))) (node (node (node (lf 1122439) (lf 13893009460) (lf 1122439) (lf 1122439)) (lf 12282355879) (lf 14832771277) (lf 141304358985967)) (node (node (lf 12013723795) (lf 16913465468) (lf 12013723795) (lf 12013723795)) (lf 12819243183) (lf 14698569883) (lf 3227943)) (node (lf 119307817394325) (lf 105015642841239) (lf 13208337187768711561254) (lf 3318163)) (node (lf 35736342732825) (lf 1581121) (lf 202317522370664) (lf 12886007872))) (node (node (node (lf 9887797112474236461060) (lf 105565599039546) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127554490237064) (lf 14027440332) (lf 3162371)) (node (lf 3556941829) (lf 4362477585) (lf 68725718491165) (lf 3522869)) (node (lf 102815008792731) (lf 105015911276699) (lf 7315742763) (lf 3391851)) (node (lf 106113677861009) (lf 565315) (lf 1859763) (lf 17046757502)))) (node (node (node (node (lf 873787397950718084) (lf 105563585773596) (lf 873787397950718084) (lf 873787397950718084)) (lf 29140078338053) (lf 7047012361) (lf 16980599019)) (node (node (lf 1695889) (lf 1695939) (lf 1695889) (lf 1695889)) (lf 1417261) (lf 1540278906820018198) (lf 3260687)) (node (lf 84022336846697872777953286) (lf 12550840499) (lf 6376103969) (lf 3547567)) (node (lf 990879889489084556) (lf 34638576148527) (lf 68726792233005) (lf 3277179))) (node (node (node (lf 10000375941) (lf 13892943916) (lf 10000375941) (lf 10000375941)) (lf 12148121765) (lf 1925327) (lf 1153060609606910172)) (node (node (lf 11879456905) (lf 2031823) (lf 11879456905) (lf 11879456905)) (lf 1062946280693858444) (lf 16644776088) (lf 3277083)) (node (lf 18143619768341) (lf 12148162708) (lf 15772442787) (lf 3473749)) (node (lf 10671579287) (lf 140200686117039) (lf 69826438291503) (lf 10201653272))) (node (node (node (lf 1122313) (lf 138550545711156) (lf 1122313) (lf 1122313)) (lf 8486322024707295297670) (lf 13758931085) (lf 1153061709118554302)) (node (lf 7748434236364146507923) (lf 16040452267) (lf 8389369947) (lf 3244331)) (node (lf 972865490711134356) (lf 104465887019174) (lf 1071984270166999206) (lf 3440993)) (node (lf 4362346525) (lf 175926223028256) (lf 202317388120112) (lf 1695751))) (node (node (node (lf 112710479126669) (lf 13893058618) (lf 112710479126669) (lf 112710479126669)) (lf 32438747504683) (lf 679955) (lf 3260675)) (node (lf 99516339626131) (lf 12953460909) (lf 121510666272924) (lf 3506487)) (node (lf 120409073901723) (lf 855786745484361882) (lf 7181459499) (lf 3285391)) (node (lf 2885984291) (lf 1614019) (lf 17181909224) (lf 100065759117336))))) (node (node (node (node (node (lf 548899) (lf 10201194520) (lf 548899) (lf 548899)) (lf 6644129827) (lf 630853) (lf 8523849851)) (node (node (lf 918820095555379332) (lf 139650460008506) (lf 918820095555379332) (lf 918820095555379332)) (lf 10994736881380318601250) (lf 981902380672499858) (lf 3416479)) (node (lf 702645114753925252) (lf 1466419) (lf 6376087639) (lf 3506491)) (node (lf 1286173) (lf 9224227823600260169882) (lf 16846282987) (lf 3482023))) (node (node (node (lf 4630585349) (lf 126454307012636) (lf 4630585349) (lf 4630585349)) (lf 1351843) (lf 180326886834184) (lf 17114816699)) (node (node (lf 1695919) (lf 2031683) (lf 1695919) (lf 1695919)) (lf 90673421184014633310388236) (lf 122610110881943) (lf 3227927)) (node (lf 118207768879251) (lf 12282388627) (lf 23623073824) (lf 3424585)) (node (lf 2214846487) (lf 69823216672815) (lf 16980484269) (lf 3473789))) (node (node (node (lf 13221798021) (lf 139649520484396) (lf 13221798021) (lf 13221798021)) (lf 56628540137507) (lf 1679437) (lf 2089087)) (node (node (lf 5570207763) (lf 126458199326806) (lf 5570207763) (lf 5570207763)) (lf 3154468903) (lf 6107586587) (lf 3359011)) (node (lf 1261021641035644936) (lf 34638307581975) (lf 127558517031076) (lf 3424599)) (node (lf 14966841503) (lf 140200551866543) (lf 140203773452463) (lf 12080021511))) (node (node (node (lf 84122371432581) (lf 12214460470) (lf 84122371432581) (lf 84122371432581)) (lf 15637815463) (lf 647239) (lf 141304359002305)) (node (lf 29139004497941) (lf 1450033) (lf 1024093) (lf 3522861)) (node (lf 32437673631771) (lf 1531963) (lf 860263) (lf 3228003)) (node (lf 87045020344130017658339344) (lf 141300197744801) (lf 811059) (lf 15435874311)))) (node (node (node (node (lf 1335429) (lf 16644243480) (lf 1335429) (lf 1335429)) (lf 12013838499) (lf 1630279) (lf 8523833451)) (node (node (lf 385041) (lf 13893107776) (lf 385041) (lf 385041)) (lf 129205167038635) (lf 186923151409172) (lf 3547567)) (node (lf 30238247673875) (lf 3557187603) (lf 8523603999) (lf 3350935)) (node (lf 88521223397525) (lf 35738356244511) (lf 1941613) (lf 3391859))) (node (node (node (lf 4630683653) (lf 98967589650476) (lf 4630683653) (lf 4630683653)) (lf 12148121765) (lf 876635) (lf 1711436586065690716)) (node (node (lf 2214731789) (lf 17046683715) (lf 2214731789) (lf 2214731789)) (lf 95119232770189) (lf 999917878962176150) (lf 3408153)) (node (lf 100615985488019) (lf 1482805) (lf 7181459491) (lf 3195211)) (node (lf 4228112407) (lf 106115691405495) (lf 1957999) (lf 3383707))) (node (node (node (lf 188423) (lf 12080144436) (lf 188423) (lf 188423)) (lf 11745419427) (lf 7315628109) (lf 1720444884831944766)) (node (node (lf 12013707411) (lf 16644882534) (lf 12013707411) (lf 12013707411)) (lf 7449600047) (lf 16846135515) (lf 3309861)) (node (lf 88520954929289) (lf 1396149973036613654) (lf 61029808136231) (lf 3359067)) (node (lf 2214846493) (lf 9371810785588751483038) (lf 1144045712428351662) (lf 12482723847))) (node (node (node (lf 684626317392527492) (lf 16644489270) (lf 684626317392527492) (lf 684626317392527492)) (lf 96768164659336) (lf 1695943) (lf 141304291885248)) (node (lf 3556974613) (lf 35737416605713) (lf 8389369885) (lf 3424565)) (node (lf 10404368998033204142098) (lf 11585104751532957909018) (lf 2040041) (lf 3457383)) (node (lf 88521223381137) (lf 1153027620231053472) (lf 2056403) (lf 16912449543)))) (node (node (node (node (lf 1335443) (lf 98966515908636) (lf 1335443) (lf 1335443)) (lf 8338730055520019054755) (lf 1035941177349128326) (lf 8255135803)) (node (node (lf 1187975) (lf 138551351017536) (lf 1187975) (lf 1187975)) (lf 1053937981860438178) (lf 1761367) (lf 3162383)) (node (lf 47832447000599) (lf 3959840803) (lf 140202699579551) (lf 3473729)) (node (lf 720662262378037388) (lf 69823350956087) (lf 8389501005) (lf 3449251))) (node (node (node (lf 10000343173) (lf 11543273516) (lf 10000343173) (lf 10000343173)) (lf 1482917) (lf 1794253) (lf 208915598770268)) (node (node (lf 9731940489) (lf 15435874383) (lf 9731940489) (lf 9731940489)) (lf 792728653582860428) (lf 136903762043033) (lf 3522841)) (node (lf 7895918115861830975622) (lf 1387137825643986964) (lf 1859747) (lf 3375445)) (node (lf 10805829783) (lf 106115691372719) (lf 7449927727) (lf 3506559))) (node (node (node (lf 1237127) (lf 117659824472116) (lf 1237127) (lf 1237127)) (lf 15503581351) (lf 15906513101) (lf 141304358887615)) (node (node (lf 14161207443) (lf 17047683198) (lf 14161207443) (lf 14161207443)) (lf 16040468655) (lf 9224371956933029675162) (lf 3260711)) (node (lf 119307280490633) (lf 100617327796375) (lf 13208364209366475784230) (lf 3342687)) (node (lf 2214830105) (lf 35738356162593) (lf 1657385143260479536) (lf 1597447))) (node (node (node (lf 9887797121270329483268) (lf 12482797626) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127555161342088) (lf 1728595) (lf 3195139)) (node (lf 83417800140907063963435012) (lf 11215908654132681342992) (lf 139103053766813) (lf 3359031)) (node (lf 102814874558611) (lf 105015911211163) (lf 7449960547) (lf 3441003)) (node (lf 864779649745649808) (lf 581699) (lf 1728691) (lf 85772107743256)))) (node (node (node (node (lf 1089541) (lf 10469531676) (lf 1089541) (lf 1089541)) (lf 1315075282931302404) (lf 7046995977) (lf 16980599003)) (node (node (lf 1302663) (lf 14362001475) (lf 1302663) (lf 1302663)) (lf 59926672416811) (lf 1540282755446259734) (lf 3293455)) (node (lf 84023517438318590189256710) (lf 12148170915) (lf 23623090268) (lf 3227975)) (node (lf 990878240020267148) (lf 34638576148511) (lf 16980484331) (lf 3375485))) (node (node (node (lf 11074117765) (lf 117659287601196) (lf 11074117765) (lf 11074117765)) (lf 11611185285) (lf 1794243) (lf 140754468946156)) (node (node (lf 11879587985) (lf 16912449615) (lf 11879587985) (lf 11879587985)) (lf 3288719403) (lf 1794139) (lf 3391773)) (node (lf 13745439023113) (lf 99517749035156) (lf 15906709731) (lf 3490133)) (node (lf 12819095707) (lf 140200686117023) (lf 110621361574202983892762670) (lf 10469212167))) (node (node (node (lf 13745036271621) (lf 139650057355316) (lf 13745036271621) (lf 13745036271621)) (lf 11879637157) (lf 15906611405) (lf 1153061709118423230)) (node (lf 1220629) (lf 12819226791) (lf 6241869853) (lf 3375405)) (node (lf 972861642219094152) (lf 104465887019158) (lf 1044962122311188646) (lf 3473761)) (node (lf 35736342700049) (lf 1441187619047604256) (lf 1007715) (lf 1105999))) (node (node (node (lf 112711552868493) (lf 117660227125306) (lf 112711552868493) (lf 112711552868493)) (lf 32438613270563) (lf 6107619411) (lf 3285391)) (node (lf 86321931657349) (lf 11879686289) (lf 138553297944732) (lf 3522871)) (node (lf 120409073868947) (lf 1126004372998078634) (lf 109412288176133265261609002) (lf 3375473)) (node (lf 6644080675) (lf 1630403) (lf 17181909208) (lf 102264782405656))))))
set_option maxRecDepth 524288 in
private def p2487461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cfe247873f0ec61ea43194a6f866a29b62f4848e94d7141425a499f8c6a267c2474a698c62299e4a185dc94cb045c1a54a638ade151a374c4110aa90bde17b86e90129263e0eb85268d631ac43cb875d0a4d1ade4c786b48d331e5c358468f8d1e1ada168c69901290a6616882988d0f1a1c2f88a61846e0cea52fc45d0a91294e4a78526949f075427485268e631cc4218492583aa0f7239cc9250e71274609684b08d0f186c45888c513a2169434349e58a3a051246fc0ef0ddb078c0a2468d853e0db2343ca4f0c36235c42f8621110e0c2c45888c513a2187419886ed0d0e1c4c529882d11be1a3406f80ef1026297c4f2889894bf19ac52149e58c3622c446289d10bda15bc2a285430466117442389e50396297617883e293cb186c458861d118a237c0d0468d8c36235c52e866b1132294c416885f0c42221c1858a4f06621bcc346873f0dda1a1c38988b1118a17c42f6856f0a862794202884705e20f6c4d4849107120e2c0f1847910e6204c52388cc94bb186c52dc96311ad29660f183dc94af0e241ae4a55896e17fa529c61b10be1884443830b149e0cc446b80f30de61a3439f85ed09d215bc2a18405092929460a2810d06bd293e30d88d70bda086449e4a4d83e20682525c13106c129260778490948f04b41af4a4587120b9c1f44a4383e2191423181a0829f053c1374a418b4a1512399c25106b919fe218867f0e6528fe04282bc947b0b64108829a94771d8c35a48fd91fa1ac251cc28f057528de11c82750a8a151c22d803b081928d609683609467013c028834c927f178c49f4a3192020f6a517c0ef06711d0e3d78742945b0c8c1d7838094570334514c4d10301289e04a83ad0d3a1df43864a258ade288e11c8274944306ec05f80a8943f04a40544a1d83960f7250dc39707b5248e49187008f5b1eb43d786ea943323fc3cf4a1784b2157a50ac2590ab9284e05f82d7015128463cd8676941f0bd42ee4a0d8c0e18c2505c7970f4928262c085cd05c60b741bf4a07816602c41f041c18382134c28d4a0588f2126a501c61306d928062f1864e93ff0b8416b8276933f1e9439dc7970e751a2637786f30d121a343d2873f133d27f61d0834a93f7178c31949f993de02a44fbc17507860e024f7c28913dd27d616f827693e716d42ea49e5846627924f8c5ed0c851cbe397843093df0f041bf49ed86360cf24f5c175039127a6185833693cf0f1c1e480a893cb169c2a285ed0a6a237c32149e3844609ba4f0c32706bd277e145838493bb0a441bf49938762264a4edc50b0c9d06d60da89b787020e140dc89b693b30be405449d7878a0d7a4eac25507820d6a2bac2a3055615d414349d381fa0cf24e8c61d0c3e11124e7c9c7138a20424e6c9390f3d272e1de83bf0151272613b820b04f1271e2738526938b19ac2fe495b89b2149a3b4c95b0ed1270e183830906161ff43ff89c1875e0d7a4dfc255015126f64908490937708cc13c49b992420cda4dbc2db015126d61138274936714cc2a149b18b4e15124d7c22906751afe3d186be935b14cc2a349ab84b209d231ec61b0c7926a619c8945928a1bb24d3c0fb067d26963138386928b1a1c4a249a389e626863068632933f124c2f08632933b0944192836093370c2419a49998cd617fa4cbc3bb0cb9265618d833a93270ecc054499184aa0edc1b1498f8ec61ea24c6c2d5131706e4054498985f6095413b46c18d1e1b024c3c7a70dcb1e1c372498585f602a24c1c31f06752606343897f8eb6149a4bec6890eb925ee23c849092f31a9435cc79b0d7125de38986e18f461b824bac32101f60cf24b9c527128f251c39c497185fa08bc137496f8b4e18fa4b6c8e70e251b6e3cd86da921f243c35f496b863a0cea43cc8790fa200724b4c2370685259e344873b09292596426885d0cd6216a36bc77d0dad24fe49f83da92c715bc2fe49618c96257e49c875892bb17d42a3495b8f5e1dfa4acc3a10c9d1bde37b87af0d59255e04a84310d321e6c397495586ba0d840e1813692a715a42fe495192160f8a481c90307b5253e38c894d8ec61d824a5c52112931e844a3c7a30eb5251638983e2928724243c0494192721dfa49fc64d125324a43d6476d8f2e1db237fc68f0dfd24f62b78544927713a40ee852092731ebc3d6493786360d7a49ac6210bf124ce299856b0ab924c60de80d302691bee3cb86fa925f126c496c7b312571e5c3a349298f5e1c4237ac68f0de9249e37689258f461aba3c6c5eb0c661e34491c7af0f3d248648a86f2923f13cc319491d8f1a17aa390c07b05791a863908685812a1a14350491b89de148248cc21104b9245e47587a4922b1a3439f491386160cca486c1e31219244648583dc921f1e8c389490d87ba18cc485c71312131e8c3d04907846e0cfa242c4850bf124163d7876892070d24480c71111ff1ebc37b48fd8f2e1c5247dc009012a19dc3cd86988cf7002433cc67b0cf123e6185833091ef0c2419848f586120cca1ecc74107b21c6e347871a91e71e8c39c48f1801210c433c87950e6123be38a88ed86120cc4475c6890ddd1a0e00486850d0523a60bd838491cf1e8c37646e98d2e1e6437448e5845e0cea471c32506bd1106220801c91c3179c1a448df89ee13e422248dd849216dc2a944ed89da149a26fc4df0a0e148246dc2f107b5) (q (ReplayFast.packedGroup 6 0x64008877c9633041407e878693a70c844e94b178c82191430e861f0b56004258ac16f12f2047a576c4270917122c2934a0b8c82191430e861f0b5624624d2c01b003221e248cc01b00321e1a47ec40909291a8623386a1082522c62b48533115b151c2a2845b081922a647e814a914b17042ad48a1837a034c09c489d85da16444ab488b85fe0be4576486585fa0fa2428c28b15f2006a41cc32b14160062410c3090f360ccc402c8e70df11f6e31584d68faf14d42fc47c186460f144d242b386560ca421f42b185660ac402447af861a0c3c33d47958c561e541c040c180d203023d1c993015205d41be479789a218ac3cb879d86520e123cdc30906951e6618483488f2f18ac21f879506560e123cac17f087d1e4e144828b0e5e02a20dac09f036900763f8801c8f1f1ef43c747878fda1e1a3c2c7cd0f091df63ea877c8ef31f243bc47778fca1dda3bac7e90ee91dbe3e0876e8ec71fd43b147558f8a1d52222c7e108891c3e025870e87ff016c1ff43f38fb20fca3c8c059123110562378414882f11bc20b472f8fc21cba209c46707ee104a222c7db0889006e00d84448023004422240198032111200ec8ad00391e3e402801c8f0f22a400e478590ca00723bec88b00391de6428801c8eef228400e4775914a00723b7c82100391d8e458801c8eab20e400e472f913a0072387c7d7003910fe21f801c87ff0ffc00e43f387e60072200c401003910d621a801c87fb0ff400e440388060072368c70f0da11aae38786aa812b1d5404a40098eaa002233ec77d0cf914c63ca85308dab1e5436a46cd8f2a1b32353c7950d4d1c7e3ca871e8e3b1e6c39746778f3619da351c79b0d451a563cd86948d171e6434546e78e3a1b9a3a7c7970e9d1c9e3cb87268d8f1e8c363469b8f461a6a381c7a30e0500ce3b180328e971d8c3a5472b8ec61caa3b3c7870f091d463c3876e8e531e1c39444c98f5e1322104c7af041118663ce86188bd71e4c2f5474f8f2217aa363c78f0bd515fe3bb857e8d3f1de42bf469b8eea15fa298c7670a6113263a784c88d2f1d4426442098d8e082204ac69f01291a2e34b80948d031a6c04a40338d1600ca004c681001119f633e800894f3101c53c4a71809e29c251bc011146d27e619189f894ef0fec53b4a0988e628220dac0a50369290e27c8a4296130c8c1af4a398b4628e24f7c32313dd275619189d493fb0c444fe424b80a2092a08ec04f02390936028824c8a630fec29845bf88d616fa288c4690a21019602680648827014c2094121809e048208fc04f023d29ee1e28b089443015453d4a1388e6284a4d7c471144111d618f89ae881b0ff4206406f80aa01ba236c46d08e904de02b81368273015c09c413580ae04d248cc2d91231172e23985ca84bb016412e451b88e2146a243c401090d172623985c88b9b11cc2e645cf88e6173a28cc4710a3110561ff8414882f0ffc20b4aad85ba2ab2515c1931455070623881c09263015c4984b1394e618ca588c25904e12c3e23c811709352c36354838387060252508c00914221a92365c4f30d952c2e2d786629613189c33149ad8ad626b2583c5330a8919de33b8008960b01a41374b038a0a198a384c71d0e111c063d78700931b02fc4c64b01833a03340d049d985fe276257fc537042d1b26098835e8ceb002410f86750f321b22569cad314e924763d7891c95fb05bc1b94afb85160dfa57cc62906fd19e60b780090cf21aea1bbc377056d2bde035816095eb14142564af382660d7a578c5f10cbd133e26784cb0cbd29b6536833295df04b42594aed956202a4191835a956321f45584aeb8646282e314828f06fd1bbe50586ee86b7015c02c835a95d30ed41f64ae78c52160432e46c380da056a0f3c09503ce1a5c3cc86c295cb08cc2a54ab3813602641e946cb81e62aca34ec79b0d950e0e3be869c86fb0e0c2f8837c95c7142c5524a0b94162682570c4cf09a20e0256fc8870a1621fa56ec07b032d2b6e118827895b303cc54a4ad78c0e18ca56ac4050a952b4e2f0862e95a308cc4d64acf88f2123a566c03b0a8d2b2e239846f0ac126fe1af835d025226fa54dca9b01b92b2612a835c955f181c557410b8086042a563c3890b5e19321dbc3b9076e02a2562c05900b61582561c30313092b061e583cd01512afe03680c0957b14d42a24a918f4a2a4255dc5990c6d2ae63198ab78bc2123255ac4790939140e12b85c70ab913fe299855a886f140c21b84fe95672abc1994ab18fa202a2557c6ef141618ca257c10d0a0a12ba556c589052d2aae11c85449553088c14582b6954f0a2c10b447f88fe141c24c4aa58c0e193a551c07b03de0682550c0ef01e6079a348c7950d212a7e2b38411153b108424c87430e4525f6290874792fa1d1a54dc19b032e133423084fa930312c425984810a351e864c087a095330bf41f54a9781e611e454ac3331527248424747618a4e1d843b1871907b91cd638d83dc88631cd42184a918b1e18da547c14911fa0f8a546c58f0c852a2e0778a8582961ad654286b495130c24543c0ef06652a163b186f306652a0e184834c93170d841af82df13152a061ad8261067d29fe3148a2c94fb0c6c19f4a7b807601ba53cc567081229dc2aa8551048e16c44784a778a5614b44784a7589ce123a539c5e1091d29c6089810f11f5) (ReplayFast.packedGroup 6 0x1014125420392c630842fd86650a0a2b7c25b87ff040610142f588810a66150c2a38bf70c7618e424084d70bf20364107823910f117ae203840510f621dc3e789630cca221c5d9887503c62ca45fc824b0efe1e2c57689050e36106c61485510a562c8a125c5db0baa0bc42c78ae51065080e43d88770f9e258c332888718422b7c5d98875096e1ffc0f185fb16522fe4284850f184e080c3948767084e176c02e824a8407078c3e7887710f61c5c3af87b51852149c34082d109ca1b5438e8c250c1e14ac1c4839710c230cc213805d0406154c482877f0bb6092e17382f1186209e2101c6b30486092c1b18203021a17ac2448144986714ac3918727120a1e0c2a985db04860b9c1788271186308cc4194c2f884215444828722984f21ec43b87cf17f2143c2858881184e1c5c61486a108421c9c3c185db0baa0bc42c78c2d906630ae1198b3898530e6417683e0984f1ca43b384210bb60bb43504bf98a1e142c2da85b90b661a8459184e5080e149c5fc84209653078c17a806315da176c2da864911020f84594871695db1e2c3c187890d1e1c9c4a68aed029530962da8b270ca2183c5914c238c22255a610c56f0c01307e4af8524983b18443254c1b822e29942f4849a9833126c2f089da808f011c20646b58d6a05124f2c30913c91da63b485da92030f84480879a982f141432d4c1583ba03cc1f18c1392da0cca3b8c8f3091d1da63b485508edb15443b8876d0e961ecc24c85e117912ece2b789c4930b30445d983b703d626141f54c1183e60c0c1f849e581de27945434c0f88f2123c24c8c0d91e61d12605c8e7150d208607788208e730754247873902893026208887e967f13a40ee8b3e980f126c5a18144980b09c413a80bd00dd300e22c854a98031d2c3b84bff8cca19725fec235044a21e259fc527167e17725fdc6650bfd2fe6394875e97ef21f42cf85a513492fd6299855e97e70e540e983dc97e3078c5454bef85e216641ef85dd17db1d9c38b4be787ba25b45ba48a985be0b8432e40eb81d626a41f1802511510b6616c8be6937b03ac4de814b0d5e239c4798335006229224dec025004e26f25f5cbe9003a2bee1948afa97d30cac0bb838097cf084414b4be586120e5c1a54be3845e25aa5f0c7170ece176a5efc043020d270619189c0937b26f419a4bdd831206340d680770d2a0b425edc0d50271287e2f1864c84b70edc1ae835f04b6287a18ac295042d0456192832707f9044608a811111f50c4e18983150ced2f664be8b0e92a3254431b4bd791ca08f41a185f506420c7c2a4804510f12f563258bd3928217525e8c5c50cb92f3e5068bcd9286175a5e5c6990eb92e3643c8b8d06420cf25e4c50b0c952f1e31889430ba92f16318891706612d463a1893909322d443254bc3892a2d842038956978325042ed496192c2147a4aec23d12ba23925dfc81513a61d52390c827020a1c825dec819020a1e124b3c4e712ce18ba5dcc9a312922ee25ddc1e1138d2ee60eb89c6976f139c23c850b14ea126c09e8520976b19a42fe4bb3876e0fb2486c4e712190e7e1cf839d0d01259e4b387a497631e9439d848c8e43209c07e877486030c043904baf834e06c429041a5871e0f740d2836e975b17942aa4afd8bd211f457e4b8b86760d0c190831f17152eae190878e97530e8432641df83be0f8a51fca3f08192e9e1dd835e974b13c42cb862e974711a428f4ba186421e125cfc3f907ea12325bdcb5716f6255a5cec06302952e6e29b85489733178430a8617089210c25cbc0e111e12e56460801b0022006400e4b938a0a193a5c8c61d0c3e2c725c7c3a9074e0b425c6c0fd1717041443c41db83b6149a5c4c1dd07b92e1e07e81050f1d2e1626d85209707013c02681489703100420185f896ff11a42924b7d89ca147a224c48f089212425bdc3f907ea12425bcc84716ef169c3214b7581de244a264c47b09b614242644a11942204825b9c1a90356193a5b8c46b08d2192a5b7c3f907f624725afc6130a1e2d7a5b6c613074616e432649f193e215223a7c5af0ab91b5e3a787b28d7b184c1c5831107ba1c4447f8701127227f41a48a0306de2da4327864d021e044c1668201098a05bc12686d70d792dae0778b5296d30e4459b4b6783ae13a45974b65801e04225b1c5b50c952d8623d84db091d2d7e1d2864e96bb25042eb4b5b8c3a167c3214925872224925acc10d06c92c6e4478b1a96a7244c1c88b5296af013c026814696ab25144894b5392da0f725a0cb4109612d4620785af0ab52d3e2878120969b0e641cd8680969716942cf8b1c9693184c1c889da963b215458e4b478b02172a5a2c8690036004400c878496871d0c3564b418266146c2564b2f965e176a59fc94d0f112cf607484e9091d2cee30989da967314cc2b48544966f184c5934b358ab6157c17085cc9667192c49684989663136c27284309253184c1c883db12522c9a597c789165b25342934b2b8b721a02594c5330e521d9c2ee85db0b1e16bc2a1855b080a103c2104b278b6a19324f2c11708f21bac3798743147624544f24b258e4e1e0a4f2cb0f13ca123a4d2c01113492c5e0df81c709ad24660088918900b201419a4a0b917a2c5c5054b238a12143c4ab420984fe14b41044b2188fa123a58fc66b0cca226258ec01b003200443bc4b1b8036))) (q (ReplayFast.packedGroup 6 0x21ec62188750cd2221c303890911ce0cc41998a0d123618cc01681fb09ba1b42621c3ab10c20c24389890911ce008c44287cf10ee21ec1988333005a07ec6218393072a3114624c4dd188f182c3194c458e26242448d81fb0e2e1d9c368863709d61cc44ab86d5141e159c12646d18b32165c10f86d10861310e38989090e2223fc1d58861004622143e7887710f60d2c062867b0d06246c227860b0862310627585970c6d113e3198631089e13743984c3f8c0e1be437d89090f6618cc28e8aa4987b17745338a690f16137427586090e3630e261dc8f30919250e303862f128627ca61cc3db07c62fcc1c981e512ad30de0e2813897af24243a247478e8e147a5dbc50d0a0e255a578c1b703762bc21d5c3ab12c5299e5338636952703bc54987ab0f4a1bd439d8a6c952703bc4fd8633150e17845494ad589ce12521d5cad5075621d256fc1e30a4d246e2c8891a942f0bb444e89571237182431843ab87562edc12c8881092e285c3ff8023110a19a44438adf0c0e16d432587b10f6e24244a68bd71236163c2cc881b060220ca61ac5b90b66255a618c47909ce1cfa4a5c94b0c652fbe01b804304e92ede1d58497142e1ffc011888517de21d4334888715be30c43d887b711e61d2c4a68bb697df15bc1d58497142e1ffc01188850fa20f54337841517de22043b8855f0cae17d41ae4bef83c6159c5f785f5064e0c9451b887897df21f43e8835d06c20e24560810d07ba2fbc38a88330d320bfc0a4805d04ed30c601188850c0e2a945e483890b5e16d41ae88810bea15b42ae4c2b8ade08cc1384bd7804628344424b518ace27ca48dc1d71235288601188850b1e16645eb8832942b1e7c49c8b268ee315b42b0470d8cae0b8c1e746a18ee21d6a180c56f05fa08cc13c83011442152a2e9c023110a1664419858f0ace30aa1d5c023110a2b5443a84e70cd2221c3038a170ffe1f3c43b887b0c661e9c3d48767129a2eec1d585270a3e0744284856f0ba6163c2cb85910b32255c41985b90466176c59c85671101174e53485d90ace16bc440853314290eae50b87ff15aa21d4011888509ce19a444386070c661ea44a68bbb0f4a1c9c3cf8939068a1f3c43b887b0a4e147c0e8850916a20e0c38683ab0c9a2c9c2d985d30d42255c203842096a316e4161864c95ab15bc50b87ff03c6008c44284e7138e1d6c47989090c6e18cc2c785990bc220cc246823315a925264e389490c6d285e0118885184212dc2fd887f09ce11e450b88750cd2221c56f86070a3e25843ac85b5110214cc5a84a178046221461084e7096e21fc3e884150bf604ec3e7887710f630c42ef86090c16285c3d2875d0c6e147c293858f0b2e166428681e5086220cc342889d186630ae61588809867159c20885b70ed1285e23c84e7068a21dc43d873b125629d424684070e621a9c50b88810822126424e850d018a0472618c47909ce18cc3cf87a50f521d0c393873b129a29d4246852701be072c618805d0836056c0868ab4986330b44408a178a66285a616c56708221092613c4e7110e2b7c3038c130c65308e4a6851e8cb304b44e884b30bee19641af4c198c5e304e4a4851e8e8f1d1c24c4bf98a66157c2a38259043208dc4308bf791ee212a5f6c4e70c6d2bc6578835e978310342d284591653190c2f6854495db14dc2a385450b4a10324a3c4b1095a07140658134925f304c52c47358e6a1ee238fc6fd0df61d2c3d98c188d27253c292468b896612c44c085f7038e2bca2f5c35d06c20e24086892f0ca1132659c80470a85092e345869300e9080e2b686008047258c3328887176621d401185eb0496080c1cd850f03a614943ac876512721c6c32885d307c1092e0118963184217ec5d988750cca221c38f8adf096e1ffc0f1856709ca2204293853309921d9412588330e360bc41f0471f96fa1d6449c802312c630842fd8bb310ea1994443871f10fe11e4248471f8ace124444085e10a66092c32745eb8046258c61085fb0cca221c25f85090bd61d6c479856709b611ec440848d0a662fdc20285428bd7136c28f441385ea0f8a101c02312c630842fd8bb310ea19944438567110214cc101860f0b66104c264883305e217643bf8939179221fc25b824b0ffe078c24544c98b4e30aa245c3e117da1762209c58f0b2630b2101c8810a66221c3e7887710f61cc438e871f04062b7c28584b708261ffc0f1824b09162c8c2dc82ed18521c4c38b88e70ece17642c78b39043208dc517884a8917078c17a806307c21c5438c86990e4e25340a5848b0845092e1c4839710c209641b184a90abd080e29987d10f9e21ec10182d103ca0bd429287590eca23fc49c871b0bd60f842af8389072e105443084a906c5080e1cc85b905da05b632887b90e360f6a011c963184217ec5d988750cca221c3e7887710f6080c12581d303c607740f287ff096e21fc23c849109921a0416886910d72008c0b6871c89930e642dc82ed17821942248c4e5080e2df44a3848c82db184426d851f0eb21d0c2648a05019205b2011c4790c1e16cc5e487b10f6e1ed4479872b0ece083c213849100460192359c60f1845092e292875911fe24e412585af0b6a22042f585330ab918e623c84988bd7090c12c8861072e28041a4424b8a4a1d7c3b3875d0e4e176c17382f1106626ec02e8427041f) (q (ReplayFast.packedGroup 6 0xf5c1b681fd057e23ea525c1bd026d272e37988eb122a1e94589487b864a0ffa05ec271017a09d220ac2590ada21ec4e5835d06c617d402b84150abd272e2b689cb04b20b8c32b8a218abe27fe02d84148caf254c12c8656939709642b68771158a10524ddc50b03ba181c4a5c4ef129526be303891e90f7096443d8983864e292a43dc56d0c0222744a9825910f609d413b89ff04b2195c2af84a906c20d8c192832307ca0ffc386823101320c1232bc5f50a720d7432b85cc913b09642b687710aba12a42fa8360910714cc11c822707fe157a43dc56d0c02096443d84a906c217d41928a3707fd21ee02a82590ada2b2c3b8855f0bda17d429d836106ba2e040e182e300d202a243cc31d07011db6208850b0eda177c2f28b3290ef22f42cf85a512312186310862b172920ce16d82df042d118e2318a5e845b08b44c1481b803600640088445065a2e02330c30305f60edc05484e382520d8a20fc4e3188d0eae0948160841f058c0db815e827f09641ae413d83e607ac05440779106008e2b7813d00ba008c442841f00ee21d42cc883305fa26ea03bc077041e0eac43083970cc201dc1d58861072e04f402e88ff10360b9c50d871311ce23cc09f824304ea086411b8bf6827f0eac430813d041e008c442834f069204fc2f48a7490370eac430813d00ba09e413b82430f32315220fc13d00ba107c17382790432008c44280770c0e18c43d4894d0f561bd41078023110a28bc4e38b8d1095107e011888500ee181c09e820f09ce2a4c4258bfd12ce107c53346618e22296203bc887187a1984173813d00ba0eac43080770612212c1788833045e1f3e2b7827880ef21ec43b87cf004622141d588610cc204f4059820f03c6227443c89af07260e543e882d10f561ea434a86f50d822534199884b05e220cc1178b8b103613bc0c6806109da01da4d7c023110a083c0f183dd189e1c4a44ec6f911fe242438887d107b921e610781e30cc221e43d4894d188921e6107813d027e008c44280b3075621843e7887710f60d2c3e8c3950fa2137462548058c12165431847d18c6618dc305889c8cc3083c01188850cc21c644a686ad83c6271a330c20f0c93078c1f1413d8046221409e8875041e21e40f183e30e3225344e343d38ea6144209ec023110a0f4c3e8887d0cc2221c303830305f602a40d182fd1066166443c820f0f9e21dc43d84e70c5e1e7c3d287a70f5224e439d8767129a2eec09e864901de1ab2324cb610c92192c5be8c348c9319242ec413d87a6083c01188850fa221f433088870c0e0bf4419859909ce18bc3d4894d17761e9439d879f12720c0c17d80a903461f3c43b887b100a19342dc85b3138e04f45e14805841e0eac430879f0f5623fc347879b028e1ab65fe884a8cc30c0c17d866913960fb44d7865f0cc2188c4a985ca87a7083c011888509ce0f4c33488870c0e20141f481cb0d5a083c011888517fa28840a586b70c5d20161d588610cd2008c44284e7041e04ec1c4856f156631441218c5304f208644028c55846e212a402c30901de20143cc4c53841e04ec011888504c201bc01b83430d5b2a4c42543d3841e0eac4308023110a21f43e883eb07e20e240e581b907a6272c60880bb103603a40a586ad0d5e23fc4798a750bd20d24121856f04ed0f4e107813b07560f4c04d82df0ade31461388277007201ba43cc20f10f2212c0118885189b139c549487985ce313406f856f046e09e419f85f5159a21e2627c90911e6139c5894c4d841e008c44284e7171a052c3578c4391e624245894b8d841e075c5c6881a97fb037c1a1833d06422ff2613c2f5113b165c44e449f8e86127a5fcc1c502692e365c5822d04822e3243cc31f064221e25aec1e3164b139c2904a918c9e257c29046d196ba19322e9c0e101da19da213cb25084d174659385b516b9083e3ff86d10ba6008c4428c271096258c3348875075621843e887cf10ee21ec273856f184212dc43f841508f2083c44085330abe090c2e88405091a1cdc39d88ff0f4a1d743cc891b0c6e147c4e383930b2e07945db45d18a662fe42a188eb1521083e23c83ab10c2008c44284e706121f3c43b887b0ace10446218a75091a00bc072840717ae29e453b876b120a1b1c484877f0c1218dc10785d118712f5e305847f17ae18ca621c4110ace11e418487370e821cf43a189050dea1ca423f849d066610840628a788ba7309c2e98c3d90ea30262b78bb48ba7174c1d5886118860e4c61e83e305ea3022625c4eb142d30f61d5886107260794604c56f0046221448d87cf10ee21ec3008c09096e1c9c43f84e70eba147c31b8597176d174e3d287a70f521c9c3b3894d0ba6310c62283d71879311601189c7110930f60118885075621843e887cf10ee21ec61e85d90aca159c2d78601110212dc29984150ab5310e1ed83dd05e20774419881b045e2e2a613cc271841250e2738942984f008c44284b7184d1b463ff87130e2a242439386d110963026011888517da174e2c782370ade174c2a58b390c02101444084b718121082368c3ab10c20c2438c894d0e26242438888ff004622143e7887710f61b443cc834d035e258c62188750726246c27389c70c6618dc0f2860b0b2e255a621c023110a19a444386070e26242427386328da3258c1d5886106121c4c011888510ee) (ReplayFast.packedGroup 6 0x90c128887100fa225c1788a310f310b9608482431205093e33789628213089c2b78c0080fb230415a879d070e234400a87a3045a21c449e866911b216d42b385d705ce093c1c4899307ce01f408484a10c9a1dfc2ef89050aa6090c113856f017904263da876713e501f6007801710c20de403e819d032e115455f8108849f0ca400a8c45049e0a441bf82e50c52172249ecc11132604f22ebc79d11820ca400a82270ade151c2a2845b0b5a2be41c489930156175a3cec58f0da3089c49e45d78b6a22ac45f87ef001e175c368877f0bbe241449c88dd184a111c113856f099b10342a344a191820ca400a82e70942277462244a1876a27cc46c43878f3a14ec129856d0abe15745658329002e0e1c31086010bf2254c67384a10cca255450484cc8a0732241e080a8870f1e742b68951070e19bc4a9438784a62b2c553853b06520054313850313ce02a46008175041a0e1a4a8c2530ada089c05e479d8a76094c2b6855f0aba0ca45da860119ce1e7425085f90c5233d4679809b18a11e7629d82531441170e2738950899b14ec19485ef0c86133427c801b052a1e742c685c306fe05d41e849d9835e051215ac9df002a0a2c15a8ced1552263411189d9057605d467b496d92da23d2676c28b056a33b41be49df802a003c4ef828b056a006c676879c94df03bc273862f0f561e9437a873b14dd249e493814490a30ad4554801505160ad4428832913b205d41be8385131a218467bc45f033933d631486270b9912be257864e99e70b5c2e64cf1973e039433b4cef81de203a428c28b056a088c15d42b5802a003c4ef8085056a2142553c253154d33b60ba89d9802a27645544ce984560aec419c5a119d114f61848a64856b0a2c00a800f13be0ca4042807b0036264c4f3853d0f3a18a40df89f907a220cc17182b50b1933ae44c876d112533a62d4801a99cf12dc4ff4ce58cca186c671c63f08be1902670c3a1069127ee473890913f60cca66fc31d0679277e0bd862b0566277a66ec0ef091d336e0708b2099b3020415e4ba1863e2e8266bc8f314dd1e76314879c99ab0a2415b4cd38c5633460bd838095f3160c57c4ccf80f20682275c4eb0c6d3336105801c986b274c1168c5b00392a9e194853b04462a9a37bc1490dee0d3a3a7c2430e9d2a5e2748a96982705ec3ed473981d21ce257ec47b15f922762b6889c82ff004c0bf43158a7a0c524d2c6270c4618944d24bc389ce181c319850b1825285e17a8a1694bf297c5e14a7987ea29e257ec5e115f92ede2358c34964711a45db4111809e0442578c46916452a4e0098a9295db003c5764851865221424c5cc791315220e2b58882879b0f345784209862e08220bfc62b02fd329617f8ca4862b0ca418a41b5813206d25c3c101170d229629c88a4934b21f44d24919917a2462430c62910c1105e02d841699970f6c1f1838d03ca1a02659c8c5002232ca39cc4f30e711cae37586f3120a1cac53c8cb89993017413a4cc780d6289413c82d304b933160818cc3846a0cfa61dcc3b0e4933061078138997f0a3c1c24cbd83ba149a2d1c5a30c7d32ee2088cb98ace108265bc59918e532d648b86369967231400d80190ec532c63b68856971b313446c490193a608b462d87628f2b0e5c480417f82fe0cac00b800d08861e545c68384995f02d42ec4cad864e1e1a655c25917e932a62d382bc960b0c0c5824ca7875e0c8c1ae4bd397a61942652c23116092fd62b58bf499471874650c59f0c7d32762fb8357096926264c4825505f6327401c8270993f1bd43b2495598f22552264c5330ab62cd421c85810991327604d806f1311326e1db8af301510f06191825507820d7264cc94d0a49325e29d8402992b13e43224c938bee12b209ec3eb07da0bec09e476d8ace16d43b64037801e00dc5f7804504f2151c169853304b93246202854697272e4c25a4c8f890604c425a489d913a1802646c1e50a4d322e28589db0bc21262644c36103860d72643c1c70969321612e800f190701bc4e4457f8b620a0c2bf4c818c36197c32d82e30b96160431f4c7f890e17e263ec079032d31ee11282350801252627781dd12912ae64798909157131e602b805906c131de1a18c75845a2ef2639c1d709de2522600c271017a0c1224ec5df0bc21554600849c98e301746164c6f84e200e413b4c6d846620d256dc2ff00d22b6a399c3250e652eb65d6849c91d30a5c4744c3d987a1cfa635c21b0cf529fe2cc8a0c9497034c525470d84b215741ae836103861c323d1c323075e0d7c1ae825504a2311417e830301521e8c0de8a7f052d31a61cc85bd0c99319e2d3829698cb08e413c46a183ba13a43504bab86860cf411282351755318e11282350ec5316e0828c5a98c30e8459d4c5f8b5e176262ec62110f1316640c89d318b20c7c3c28bbd18b708d41a14c599032274c19d833d044a2ef236bc61316920c4436b4c5789b2190262ac5af0ac1314e44882f1107d2c7e62582f1163e225a625c8450cca211a623c89305e22102569c9150f4a2b4a622c13d07d130f62f489cb066d308e484862e97fb0e8459b4bf78b162e3616d8296971730c43bb4b7d8cca17f2599cb8f05a2143c32746a18d421482589cc230f6d2b162748a9095270c9c1db8a9301512ace273848c952704bc1af4a5f87f20fd424942bf83ca)))) (q (q (ReplayFast.packedGroup 6 0x22f62c7859918da2ce245ccbf909590016002893c8a07001428142b5800a0ad245ac005158520ce0028832913700146744851800a2142447c005188919860028660827b001409e481b800a206a3d1c0050f45222e0028a9290fb001464d4869800a2612345c0050d15096e002825a802300140084019800a006242ac0051115006e002801a876f00141db483d800a263241cc0051581202600289e68fbb00144df4795800a262a39ac00513011cbe00289b68e3f00144fc469d800a264a054c0050151175617683da830b065c0d084d1030917262d4823f0816152a2d1c00515c200640088445170111ce0028aeb107200445c0447187121942237c56b0a66220c51b8c0488cb0bc44a28a86887b0114020819e887731344684433955e0cc218ac61d0c3e2462111c481182505b630e85a2814f03240b78979024102961c883dc813b0c8c1b04005917a00140b6406f8a161c7a002c735116a055c45a869d062a11cc037809d113a22e42b385b51012223c00288c10b4e029a04ec06f0b1e202418a869d111e226c3ee846510d20e5c0f1816d0b6a159c2ea8bd309161dfc3c4850f05ea0bb449c894d0d0a3094293842b166101be45a8963062a1a74447816d0a9a16d42b3806f000a230440481e3062a029c04e82e70bb602943c485c9129a256c32140a783c6029c21e883d05e202941c485c907221ccc43e8297026b0c8c1bf409d88e211bc6478809062a191c21d809d026a2d042fd822319061cba111c23104f200d415e413583c60014460843b086617dc2f788e510aa2dac43e864304461e4c27e406f90121a7444781e3062a029c04e8869072e01bc4ef85fb014a0b9c6428c50814b2f841f0406f8d3a21a4404888f03c60c5423780a7014a027423884b5095a043409a85fb001a005c037825d04ee09d41738305045e1e5442a48c5861203bc49747358eda0c5234ec005176623022ebc66b0c7d0c5600288c1118a186c18a45c9800a230430d8621118a0e4443e441383ca104a2cbc47901e6123a27fc1f110c9133611a8a08898f32741af4005800a22f224cc90915ad0c7e2b38942800b00140b6c5c911710016002888f0ade2ed44628607063e28343cf893916c61264404850b02d9126624c8c4d10a90c7e002888f0ade2ed4462809d0b1e166441e823305fa152c13c803b063e01ba24cc005111e15bc2e48237176a22e4462860709322c9c3d889090c62163c2cc8545107a17d4472449992d621f41d0899510d10c7e3b6816d916a055e25b8c20800b027445e856f02da001418f8237006e180424c827502ae01ba24cc56f046e00dc2e480a70866097410a84cc863f001445e82370ade0cfc2fa831f0642175c51b872e842716d45e7416d800a031e18d8a60800b001445c846f08e615ac27f40058c5a10f421988bd0ade2154109887d0616139c4d087ab0dea0cc410c80c70a8a16b414e8913005a1e7c380860d0e3606943ee8465000a0f6c1f18ccb071a07740f286cd05a2087c35c81ff03fa2bf43c640058c5a10f421988bd0ade2154109887d0616139c4d087ab0dea0cc410c80c70a8a16b414e858f122600b43cf87010c1a1c6c0d287dd08ca0bd417682d10d721a7410f800503fe07f43c68373098e25240b740c790aa084c43e830b09ce26843d586f50662244c016879f0e02183438d81a502da226c3ee846508e211cc29485ed0f1a198c063838907ba0afc1ed444f882212620b6c21310fa2154462839116d205b439a421390aa084c1ea862d0cde258c45e416d889e21a446286070b2e05b456b879f12722c9c45c82590ad62b2a2cbc60708de11cc506879f12722c9c45c82590ee222f20b6c8c511361f74232859703a6079428e84dd184e2edc0b6444f918a078c61f88090f361e640868243117a11bc23884730ee222e43b688b5096e12ca109c47308e229ec109801710d2113c60082f1107a0b9c05388bd0b920974615421388e611c453d8869089e3004178883d05ce084c45e43e783f623ea109c47308e229ec43483670866269421d80a707ce0f740f188090b92308461584b704ba08541098c7e889f21a4388871311fe239c48488f711ea0f9c016891b11361f74232879b0f3203140fd867b089e182c620873098030f9c1ed44f58b2e13d431b4bdf8b3218c2554c6ab166128c62c782a6944318843214a0982060d0a4efc46f014a11c44ef45c98ad217224efc4b3090604d24eec5ef09690f9e238843308e60f9a4a8c12506c1240e1c58b888fc3079434242af855e0e123c9c23119b1088e3f080a5013a1cbc3c9822305711e761888ce08da326545ef89ec8baf11bc05384730bea0c6c18f855b04b91726237847309fd1286184839706910f9e1c4838b134a198a1c3c71d05d20bbc16842e599d62242108c211042f14dc3684211842222e410b863b12c5085e310822d10aa10ec05380a5087a10cc32383d50c82085c5a283d1072e0c2457d883d05e20b9210bc22708de029c2388329001e09441c3828b042e17cc1f3876d11690f9e2568a350bf630121c3c251021108461ea83870b3e08421c3c62106f313e42d2864285231db441f4211856a1884194801b02f60e141088291021101f603e82270ade2bb218ac47308e22314332865a80fb14dc116885d11820ad44228329044e15bc2a2854708b616b457c83150712) (q (ReplayFast.packedGroup 6 0x12dc1088859118e11e42858d03104e03fc07c877484231db406f84b710ae344441281dd021313a405fc52714da1d6a032cc1f096e343c17280bf183e12dc68780650afa1db40a98129024a12dc41281dd09d215bc08487330eee08e413c82e70ace16d45974065817e0544094812500ae043460f84b71a1e019446384791a72142c24d874312561d643d98b4900ee0f04054851f04221364667877480cb02fc60f876d02a604a40928057096e15bc08487330eee01941ab8a2280cb007c3f188b302760d743ee8243015601e411c827900920b9c16a8405169a159c2da86910bb6019421342d585ce159c2da85db0efe241449c85530bbe2c9a084c05706b209dc16a80a905fe04245128776817f307c25b8d0f017e0b921e1c15b1a92342c0f48d45136d02fe60f84b71a1e02fc193835f07120f0c3e78859118e281441347cf8eda12dc1e1897d064e0d7c1c48013104a0774634815b0f2a20f405587ce98d30c9c1af836104aa004c006806d04c209a405481bf03ed25f642b88170a1625f23e7c7cf096e08643b687e3113e209469f80f309d225cc24a848f080e17a42f083370f5a31a21e1c32706c20954009800d1a923424054815b02e6098413481f781ba17cc45640bf983e267425b83c303ee01ac05f457d90b2231c2b4882683ef1de43bb85690edd02fe1e18c1f133a12dc0ad857d00460e440fb836306be09542fa8d210472258c2b78279017e19bc4d8830483ef06e40fb83ce8afb056c1e18c1f133a12dc1918c7906be0e2441e857d1a431de43bb876f140b142c69f457d84721f3a1e1cc1f133a12dc68783c30046184c1c88d2110b21f9c45188b7118e1dd41858479140a142c5a4801f1a7a1ee43d884e509b61c24363836f06da15f410380c911e1348660f83c30046267425b8d2100d61ddc5a484110f6e1d2c31c4d21983e35240ad8d1503d226dc2b78d4493ab095413743c39a920c8c4ea8b09078631e40544d099a92353260fcc1f0636348460f8d0f1a1135465e188d49a13105c25c831b133a34746848d1e9a9f2f0c4154c8b92721d0c5528c8b1195307e60f88949a8f01ac07f8d469a9b07a40544d4b8eda233a645c4111915352603681ef02b5351e0ad8c6d83d231b2684c3271a1126de4bc89b706c535161918353079e350e16a8276983f12e40968d0f082e307c6a185f7064612d4282885b105201dc1c88d3e972711dc2f08b929a87343c60f84b9025a105c1af838910b620a40ee84e901e634fc28284b508ee35064b9848e98d3193463485bb15e134fe27481dd152217846814c1f897204b460f80f901fe26041b08c8784a21e1a60fc4b9025a105c64385f7064e0c9419184b50a0a1e1c03b806b0c260e440ad864f0396307a69ec8810eea01ac309839102b6072c5484c87825a31e41af83611a2a342412882df02b601ac0368401190e02a24bec41103ba13a44be8638958b07745624d3b81e62a5c2f18c309a732f0c4684a6d91ce23cc536411d8d52047269bc1e9032d2fd627b8bf49a6b13e46594add802605dc56e80a89a6713dc0cd494b83ba252a2cbc4e90b2d34c607f87788c97142c12c89db0c960e242d7835d0bea2a4a31cc50b0c710fde49c874307ee322c44f4d2f809e014c55a87e29a5b19c43204d2b92722d22694c51b0969349e15f83da9a4b13e404181a09a47074c2904d21824a053468fcd07067d347607d81030f0d346e310863e940b142c59d892d1409343e12c8d0f025a26fc1b04d0f8972158612c8ce70ada15822b4c50b1a1d13262b484c89a3316cc5984d1781ea0afa68ac1511a15344e07c80ff0039344607c80ff0eed343e23c8d029a1b102c0244d0b83de1e52684c483026203740e08c8e9a0f089411a878699fb08b419e8cfd067534160bb80dc937f17d412c8b69137d340e07986a09a0301142a34c6f8022006c6374bf589f20042239c44508e52f3e12c8bcf17ea21ec1b04cff84b2198267ec0430f0d33ee12c866104ed33e6035816299ef189c5f44cf588b213ea679c05d01be056a676c25906c533a6036816099c307d40f680a899b304b44e04ccb93f220a2210c725084132b60158bdc993708e4642c2270f0d26c611989b0990716a42d089188c0712dc3014c6f80321e3a2eac3930ba931b60f780a897ff186c5ff4c5583de056c628c0ff01f21e1a622c7ed06c20d8c5a98980987f171c54949e3994a0bfc4f187869823169c2a44aa38c4e2a8a585cb0b0bb1301663c88390fb926d612889b4980308e403c804897f32fd4673820297df12dc32c85fe83ef026c0fb494f929e0f8a5e9c0ff00ce058a15fc1d3057d2f365e68630979f01ac12c836306c2277c5f7883d02b52da62b58a3696a701ac57b815f107a010c13746578c0215b420b45618abe15842fa835d05c6195a5a0c1dd16a52b2e121840f18a92b0e5d88ad695472a8c38f4ac193021b243c34aaf84b20d74193846e952727fc2b14a7b89ee13e45a249f989ee13e448c47a38f46016465349e78b3e15224efc5f504b2157c637887a8faf188c3eb49d7878a0c8c1b249bf84b221ec5fa49b784aa02a24d2c4830bf121ee193887a9327004400c801b0eed263600c801b131700443ba49858646275a4c0c325195925e602b805906c525165258380927b0bc4324469383c61a4c1ee48c18ece17620a1c1430845) (ReplayFast.packedGroup 6 0x2b5c21983f70f56086403580ff0f661c6c50e42ef82760bbc34846cb86121b2a4bec39703ba25b4599885a8e0b216c1178343020220a236bc2b50ef11a46414885b02020d0c11b885a8a9f354446442ef91aa2f0c17744b391aa181c273863300ee03243cf42ef91aa139c17743f7942a0ad43c3411987ee04642a784b719ce22442648cea814b0e5c1848b790149046657183970a9e04641168975099a0ffc348876f188a14142858777096e324c25984ad0676015c63d4691820225a208ccae3072e153c08c81dd12da30840c384b719ce25f4264885882332b8c2a78065023230821fdc69110490fde610854e823312dc673811909922b1208cc4b7072e04ec1848b7907ee008c052c0a50a1611e469c8b491a0a1b5c08c87b907f61c6c37a8709122603d466740a58c260e5c1848b791166227c06486eb0e221d6448988f9014a2fcc1ed80f501ca079415f87050e061bec3d88be5011a12821fbcce7096e26ac1fb8a050eda132441343f7872e0fdc5d7c71111b50fde1cb8d390236142c682830916f224e41fb88db1a6e1c640f28c98940b12dc6738a050ade169c1198cf5162b2f042a54a05899228124d5c4b7104a12dc6738397135620fc26488c711b6314c2b38be0935718b442889ab19ea1dda2a7c54f112923ee29a859f0a8919460fd824c8a9f2ccc2a742ef85de210a2a7c54f10b503de1a480f70695153e5718397192e20a45d788c91a72046408d8d270a161fac45388bb072e23ec47f87431272356425086390ca2153c2b588ce8193184c184839711fe1c0449c8be506de2d7c32780c9098a2c52696c6eb0e2223d45f980e511f52ebe5718397192e20a409d8baf1a4f35744214a23944601da691c50f1a45333e30980a51a4e23e2490c92109292ebe24b82ef09b22c36696861f10ee356a177c7eb114e22ec1848397048a0bbc3888bf311f50bbe18482450fd622ec1cb88ff12722f9425082ef0e261c64536894d01ea2eba177c3db17e60bbc1748b0d023d2ebe3f588a711762ebc646808c848b0394667408d811a047c1228b0c9a0f08b44ba84cd0ef92cce1168d1d06860cf41908d06956f07742748a5317111a8e68383428c1f2e2440b40f788d603dc24785e11a66193435482cd070503de23580c5023e1a9435486a3070603dc166802f156d0236341867d0cee1aa408f8093011a2ebc599860f1661357e47c87ad1691325e0ee8c969abb169c6ad89f90c3a19c44b7446b88d611a43284d5b8ce2191247dc6eb0e2223d447b83db01ea086c17782e911f53566285839711fe1d0c49c8acb094218e4328854f119d2f862da8be09aab13a40ee8d2095c735540328ae31841355e0e5852495c712dc6738ae310d53556032886e99ab0be466a4d5385e234826a6c81918ef274c63b4d4b8f5e351610d83309a7f142c28f4d3d91fe24e4257879a9a1f0dfc68783849223077427789109a7301bc3cd4acb91fe1d0c49c8aca988b13a40ee8a910bc23112359cbb70d661932308c6510c9e18445db4d378ca2193c2dc85e109221aca699c47908fa047a590c0e51641348652983de9a1f06fc0c0448586561212685cd39118d2b2e3cc8639159619424d5c62101f20cac0bb8be9070a0a3c14489ab032e066c04284f700313416233846b116618e4496865096f32de43f14d03865605dc65f801899eb18845bb84f709f2020411f8a390021333e23e8a94943f0b041628a1f0691325e42d896d81e625b41ee4a1581f22852634c4590819311630986a10046037c66f49bb90e226ec4354883903220ac41283971105307e07988f48fc3074c3f0491192222b5a55bcab70c990d3e0278051069d2de6027806f14652b8e264876d10d9288e3108d2c942b0cac093849a935f0cac24d49ab83720f4249ac17b1a6524ae18e89349107142c2738b1315c50abe0bb80dd032e17bc15747b3810206840cb804909a233d224dc4831a0901960328c210936235a345c4d909ce23643438b788937126c0328c208c97142c5b14503942a26ba24dc8950a06019451183cf0d1620a40ee88c90a160964622810d09361d64292449b8a161d0c49c849b0bc2192a2f5c2590ad6220c4d5450380ca288c1e7868b04b23114464810d024a142c12c8479093624ac3d98b4900ee0c8c28185eb00da07bc2d78163152603fc64b468b84b204b4345898319da26745a983fe970b2aac2068542965f03442fc43cf80ae016404f80a112f202741e74a2380ca105c3458a22958b32c442c4a239a962322502c29110811f3e29a858c8d231db4413468b825a1a2a26ac4d5090d15f60ba8d36884f04b40af815d01761e5216ac50917090846536871283ef17dc43d89d080cb343c03288d30422233416a81f710be15f407d8103029a109a2bec1f713da217a172c4e9105907de44c82e5105a07dc0a680ff01f2109e4ce876283ef10440fb810d02a62ad43a487290ade04943fa89b50ec628941ac83570fba30041e1c40519710b9623c826983ba03cc2748d4083ef26743fa8d4905ca01ac3b1832706c209541308269015205cc0fb42e58ade0f0a16ac06511ad084625b88d680cb307c6878065042233ac28589ed063631e407d81010206053449b899d07122e043b786051589084625b89ed01f6040c0a6899d0eed019660f84b71a1e01940a6899d0422224c3b688908423))) (q (ReplayFast.packedGroup 6 0x19440080ef145e1bcc4a686eb127224541c384d90c422dda26bc6210fa622245ad85a5163605ec24084d70a0a18440f08524893f1f4c44486130c9e067428e8b9c870f1f4c446848f0bc2193c326850f0b7216cc29381e114bd08463108b5b0b4a23a458d41f993b6193459388910b5e2274449419d8c9a08443274027893e009c12740c992e61252062c47b08fa05ba048c64119c607e2013c7ff07360e5c1c4849f0192078c5b5802301de019401380910e261abc3ad8413018a1bb45bf8b4d021a1a9c2c5856909d20e1a048c62101de239c4798a6d150e28bc1608b6109b213a427283070bc6179c2f486430f7e208c1bf8a490b1e09ec01887af11061cc2013c7ff072e0e2424f80c903c62dac011862101de2fa401387130d5e24f4376810d10a20672013c7ff072e03240f180ef00ca239c4798091150e0b0449e87110e2a1c643a18699129a031437680270295162e584881883f32b8427e419d961220c2048c7ff072e0e2424f80c903c62dac01180910f9611cc3e14091893e03240f18b6b00461ffc1c4862117d2019447982c1072e03bc41d80910156162c15a84cd08e61e1400f8081113e086451c8a7b168a05ec1c0819d0bee07e40dd8c12913f23cc5b088e70c42128419a84d909ca0c1c2f185e70f5e190c1bf87310b1e09ec441c5b30d35162e479862101de20c4191837f0b1613643218af905b20d722c5c1e3091e149c23b87650bf21a3c2c586ed05b22d6241dc1e316d6008c1c4862117d20e641cd83971076214615a847319ea1e12239c621099a0ad41918aeb070205ec239483b83c62dac011862111e603bc316883b10621a14191837f00fa0f0414b85711662297a3ffc0c900ca078c07783dd125e1c4438987150bc617a4184830d061e24e447388f30d32276c3278a49145e0b0406286ed0a1e00c450847b389ca149a397c56d162118e65db86390d651c162da8c250c730bb424542118a1e2eda064c49f00ca03241cb87fd0722008c191862107120e040b2821115d618e43fb80f303ba1b76274869183121afc4bf46398c4213340bd8c6e84230e440118621072e1ff41918389070205943fc82110fee03cc0ee849389d2062435f871314b908461c483970ffa0e4401183230c420dfc31689f717d20f0403e835f052e04dc2c585f909463082064c211093e019424987ff0c7203243fb463981e62d02064c187019208642d3856f0a8a2ca429a84b389f213dc63740c98c26357c47c880b0dd624e406486910ff9124e03287bb1006201c25987f701e607742748b890e221c4c49c86bf11ce23cc0c68339066600a42f185e9061a0c3c500864d09261a0c28485b3089a10c2259c06509660842064cd2b01910846032849f0ff2153c10886390ffd1a46593864d101a16bc44e46398c260bc446d89290e22203449c8b3b0c9a202c06485af113a1ff22a7c1dd09d2354a108c065093e153c3fb80f309d208445c4454f8ff2236c38988e705e21eec40188070a9e29b41998339061a0c3c49f821d0d0634622a7c7f90c5a037c2a782190ade01f431c84f909ee23ec63746398c42190c5ad85a518de05ec0bf8935033e1e3c02080790016151c2fa872e8a9f03d43dd8803100e153c0e981e505e2236c38988e706621ebc595893e8a9f18841b387bb10060f7438887130e3224e437088e7129a0cc42f1830d0f5e193436e895b0c86163c17885b30b720a1c15244cd89f216ac32144b38c4218b44288b7719ea13e427b8d030f1d12864738cd6893f127c032880f189a235224fc065101e127c26c81e316d6288a24fc065101e03bc0f180be870f0484122c30f0489009e2f4830d061e292401386770d4a106c2928639169d0b061fc83f51492200a062c04f11be1eea046cbf3018901960468065049e235a062c387187100b6016879b018a0b02032c08d00ca0f9e42f834f845a25d46318a090ec50bbe07d81030ec50b165f9811b0a1a127c3884065811a0f9c0328c2111320b1442382ef069d0b164398309096e233454b882d19ce1a1c31684a107120e2c443807d17d21d8c26482390589128646188af0fe634b446d88ff0e261c543cc88e70e4e090c47b82190ade132413a8c7111a50f9e04688d685830f6c1ee8799016a0b041f34433801e0b121fbc321134d0d3e2b785a704662c52177cce7001e08c426482c58ade331a157c53513cd046629a859f155503de3b6886a814b0e5c48880a4811b0464177808d1842225c25b8bc3112102962738ad70f52253469187a50e762e7c1cb86070f3e24e4326846b0f561c6c47f834f1436323416280f705a217a41898a75005e1232046c11905de019461084b7011a07744dd839712da0abc259408d896e04ec44183f7014a0abc273839706122f0c5bc82451166227c56b879f0f561ea447f89390e361bd44a68be5094232345f988f501ea0232157cbc310ae08b426689750eed02961cb84b702761fc446584b3014a34e42198023021a21446898d49055e153c0ad8d0905f21db413c856d1a15153e689815900d60074195817715350abe42887f1046200741958177055e03742f7872e8967217411684cd12ea0072219c8451196142c45f87ef11560e5c6968c8b0ade2b2c68543f790e22f0c43542ef8232019444a886f12fa153c43783970276125c46a882909ce0bbc38283090966) (q (ReplayFast.packedGroup 6 0x29616a80a5033b0f5432381f8814b0b5427380710432191c1ea802700ca1eec4018bc315ae1e7c49c80a50ffa29f406f83e100460e4455284e715ae1e7c49c8607072214243d4894d191a1e9439d8495080e06721f0c21912d508a619d833d13a6010c114801c87a3010c66642d58d5a139c090c4990eb501c632383d5024201c4127416d925a2802090c065004e01c442d812102da203c46a84e715ae1eac38d893c82db0e440b68842854f1afc3574121901e2354303890c814f0c6c3108c5d05aa0dfa03ec4e907220482038c071093e078c03e851d014e0e241cb8391004631740b282a701d2124a16ac9ed019a183a153c31d0c420dfc62e8cdf019a183c63a40a7814e0606274812183022e22053c1e3054e008c30983dd0e221c4c38a87190e0224e44798699129a11ac5af8b3b05aa0f441a2831b13da265406f8145021a029c1b0836f06e2082c2f4831905061e142478aa902410f460f186bd18b10a9e66f80df09160d1418e862103c60bc41f087130e2a1c5c37086990ece052c02e84d70e1a02b426c843d0c86163c50782a70aca09ec1c281bf07a20b7c6a144d783c6037c38a8699028a044c38c894d0f660b54388893908d6135c310818109b2190c2c78639045a1e12245ccdf01be0c7431081e305e20f8438987150dc21a640a58145021a191438680ad09b2190c2c7848b054e16d413d8385019a08b43908bbd04b20272322c1e301be1c5434c8145021a1c644a687b317061c4449c846b063a18840c084d90c86163c116878518b21c141b082590e411476038807d0a3a0e241cb83910046188418e8c5d06fe337c066860f17c620c2307c995079e010c1068b808a3b127c03e851d03c60bd41f087150d3219145ce451d893e01f4038851d09b61394274860f0c9e184c30886710e221c4c38a893911e61a642358b5f0c9a2db42d98b7a8ce3184c0f183e105ce19c41168c5909ae1e140ce87b90d1e1bfc0a5879d00ba090c1378043045e2efa3c2c81f01fa04141f9464f80460c742748611045a2f8c327833a8c1f191403e451d83c614743228a53140e183c646470d85ea348228ec51d0046078c52989250e1a1f0c26b87bf0f9627b423a89d3020a1c3a386c51d0046078c3098a910a1e142432286f795be1d643ad893911e6193424a83f5080e2eda338c611045a2654039864f80862efa322c0df0c2308b41a1833d046a08bc19087548c1f2f2c0a5458b8a1e348c548875b0a6b23cc539451d863a188419e822d17c60cec0218755019a034462e838517ee24aa26bc04f009a014437b449b8042092a21ec621063a0dfc321827b146101c60388391072e0e2403e886f00ee317418d8cdf019a33f2155c3e3121e06220e0c84300e70c6c472407180e220a4274849f01d21fac45381e303822e2438887130e3224e435f88f3129a063424a8a7305aa1134039819c8383210c038882909d2127c0f1807d14a620a4492816d97c601da038c49f0ce222ec45387eb02da210c17881e307c21c4438987150e3224e43708699129a0b543d9818109b219042b486450c0a01dc2c78071033906060f18a5282db282c0b689f880e30aac1528071015a0a0c13f8b970295046618e849b1a3d01f626b802700ca04641c483970722212401183230c420dfc1af83c10e660e040de80d30382292c03e81811452110c6338a208233009c24f8119102e293c28e87648233009c24f84d703c614d426c843d0eca1c6c1f082f1023220ba21ec027093e135c29a84d903c60e1e292850b10ae14140c381e30ade01f40118119105e0bc435e8929109221641c38952823308cc21e407d8ade18b403e8223023114d656f87650e36296208cc6211696190c27c8b1d0a6a04643bc832b1349147638d860e89af009c42d422389ee088a24fc065004e1fec26b849f09d21fdc263c4c71755135e1c483970ffa0c6c49b835d067a0cec065820b00861e3a24fc02703f201943fd87bb1006201c24f80df098e1fdc0ee8c450a12143c29387590eca1d6c49c871b11e60f84614849505ea101c35944c7845a2e1a24fc02700ca2eac3fd41f980ca203a013c065004e20040fc8285989a225a108c62b02f60acc1c041f983f20194013880101de162c10884c71002061c43a83a110c60e240778b750dd61bcc3808939147624544a6849f0509084640080ef0422131e40e810983ae0422108c3890421127e39988750616184c2b78963070e224c20b85b516c62f24282851d11222a140a28c8f00ba04343be84c714490e1e29989bf0e190a1666d8495091e1f4c444888d16da0e94204852703c20b4452f86b90cee0a1457e42118ade18b43108be900fa1df408c82390c2208420fcc065004e135c40080ef0b1607e427284db070e21d45ba86eb0de624e451d849e870f07e4274881d09b20864316862100fa0846108864283f303bc536875b0f620e1c3a086f5150e23d42f181f8887b15bc2d38b28842318842b7859f16ee169458d817b02fe1df410885f5087a151a108c59f0b4a2c6c0bd862116ee0e1410882db0701184627c84f71635162e013889489af009c26b45698c4219020fcc1f910c5135e032880101de225451786f3129a1bac49c8915070e13a440e84e509b22d8451d849f10ea28842b4858b10c620844f2811309ae22422c5c62d00fa0c8c1e082108ad3) (ReplayFast.packedGroup 6 0x19042c48ae1132504660f18181071200840ef831d07a6199408c441d87061d4c5b08888823304ec1c48c5d126205944378393072a046407486dc823322ec18e837f04f6317441488e919a604640ba893d05e2037c0fc8a2b0e261c5414a801b151a1b8434c8447055202b40a541818042077c010831d07120e040b28c3517c620ac42282f103010626274818887a70dfc32f865d19c6190428985890036168a0efc61b0c4e2212010c07103be0084102cc4d10bd077e0ef86050839077e62681e309ce0cfc0108205092e077c1c4884b064604ec37b4205989a081203fc07f10aa1e4c22b80c0840b139c0f18205067f183419f420580ee008442b84e703c6214c0ef838900e2193c28281b30cc608141f187131212112c62483d28c9f139c0f18b5d11de1d943ad80df01d21c6c48488170c9224f431b864f05ce20bc2c787930dad182624b8d2f16862d5a2e9c3230d85032e0d980ca8ab306a44ec4451989223c2102c02107120c8c178882f027e27bc57585ca83bf008410283950726107462688530f8e213c0f184e70a4e1d943ad871b121231040ef441d83c6139c19fc7a10c650c4e2ab841d0aa50816626884883bf182c30481de835f174c18982050d8d032e0d481af180d02960778a89022e249a027cc831085008606585f107120084302813b06ba0d7c08680a508a2013c2ac833e88a3232461880df120d02962f8835f021a04c4052804f14f9029605281e305e21142027c0df189e1abc3764021809e008403b41df92ae285c0ef455984c612ec30040cb809e01dc1c5838900420c6c1ae893700ee183436889ed132a037c065804304162e2a1adc9d306b5146618d835d126e197c32e85fd115207142ac85190886172a368c937027604c4368893702620d6e0c3831b06b61ccc5c085c3046b08d453e4739926e197c25385fe80430e341c5860d10ce078c27386330f561c6c1f182f11062008440c822f18ed0906339865e809f0e24027846903c6090441180e911dd090603888c30c4e0c745f4837f03c61f7c23488ef01be0d0410682411701170e0828bbd06b62e022cec10d130913c60828cc2889b13c422641738086082c3b1404f83c6013a03ac2a9054a00a403a404f809e05cc228c5990b8511362ce8636840b08141a6417385e2013e47481730e26013c16183e282e703a4627404f91d2008627980e900420f8c38988f3121229cc48f402182e6013c27980e908a21eac3d2868f0d821cec0a5818d092a02cc010844d17b911460b9804f09e603a448f863714e61d0434786c102960634059802108a22f720b9c1730bc21ce2477cc4f0eb62c92474cbe3113f08b45df8c5b102922766248c41142d222628885248897242462488f30c6618dc55c8b9f0c12112c33f4031806228ba441cb710c0e22fa43ac0df13d9214618b827f140520ee166864c904318a465f42d588ba0b523ffc2b50ee91e763c2833981ea087419c47859a9619ea3a7c31b148d1c861a4834b0492091c53841c185e20702386c0e90d4101be08b850b00dd122e18d848a870f19244bb82a482db210415a83870ee901be0378a6502da306a382c8ff175d1bde4a2835e89bb13742a845958af60aa22a8c59d0b2a10c2270c4e108f61cfa1bbc377032d1096295855080a7014c0268424895f24e447f8613095e27f233ecc351055047633e811c8d9b23bc46d46c384b20d9235ec8f510dd1ade1af833b067a08b44bc813100862e02066c621063a0dfc62e86b706760cf411689790086033422046b780e60b641b146a3845a274c58c86a28d6713a44b944d593a633f206dc0db09a91ab6008801b170119c668088ac8c9f04c44d745618ac2080a0d3c1a716e6178c1a544938ad6124a322c0f519e102b602680ac886708e4219457f8b2615fa235c46b0d65126e26e8bd6815b02b424d463980162d4a307c56b179d15fe30a857e806f08e401b45d78016351a2c5c069180114d62998b68825f0c9c097451d864627da26bc56b15a1131e0fa86c2844b0404112449f8c42175a24cc31b1741124e29989b0866701b4137430f81ca0c3c19941d983b20f8a245c9d312a9113e0ea80e9028910f62b58b0687371eb45ba4399891223d20b9c1d501d205cc48f4397840209321c8c86119a22e52018c0310f5d0e1e6818629003105ce35b8144825f04bc0b980dc85571ccc560424f80da058a112c0f91a61088611b896a833b11e422740d38086032c08340a5845e089411a875480fb23fc49c879d0e9e1932038c64707aa009c03e885b07aa191c032802700fa1fec0f180a500e221740698a590e32253429384d9033a0e1c40b419d83c61f1c07484e9149e162c3ad85350879034e1cb88490722212c191838906ba096442c85b506be1ccc1e0862107360e643fd81e310a6213c3e487c707020dfc0de80a901562d3434285670d9a034c14e82f1052e176c2b8878916622cb2069c73306460d7c310838101a61de400f82208303078c07484e9055501f603882190686060403e8829045a2c620c0c19d049e06020cec07d033910f60f1870d1522142437b407d87aa191c032824f087a008c245807d00e208644ca8d4d03c61af2245c4c7156e1fda21ec3e100e1093e0388391043225ac03b40a587aa191c01380a5049e216a16ac0410819093e316864707aa093a0fccb191051))))) (q (q (q (ReplayFast.packedGroup 6 0x1c44668389015a0c6c49b835d026226540b989ec815b01c401081e300122364343838910e60e2c03b8c5d1442059426c8091105a03a43484091863a23641bf8c5d17d2064c1a0820d09e21d8a018c00900e200c41a2802111b21a1c048885f01de029462b8a6c814b078c0388009115e230c3f987130d5e03ac324409180e2002401088d90d0e0e24018831b119a235c2ff85fd126e128c2fc853f001201c401088d90d0e18fa018c071001221cc1c4802111b21a1c1c58887006201a642f80ef072a0e4c54486f311d624544a6871500bf078c03888c30fe601a2018c31d18ba02440bd8ce3006218fa026c00900e2235a018caf91965002609d80090062013424b82a8809b078c05680a500ee2dd4379894d122a28ec1c6804d068a04ec16080ef16ae2dfc02f40a580e20e240048687006201343328323038101fe2ce88de809b0024018807107121a1c332865f17fe078c026886b0a2608a2026c0ad15121bcc4a6807100620e2400486870cca197c2828c570a4100c60f188a7015a013405280ef08f2032c304807100fe1abc34c88e711e61c545438b7512f60f8c01882c30e160eb203fc8a7117602b4077804d08f2032c3048145029601fc03b838d16ea0c2c5aa86eb0de626f454a80b30e022454088868508922e6448e852f040e2dec260837280ff013405680ef028a0434052898510dd01360f1804d015a1fac03888a700fe1abc34c88e711e61c543ae8a8716ea0f8c2f482c3149200c438583ad0366149203fc8a7117602b43f580ef0ab2051403f80eb8586017a03fc0eb07c61c4c473830f031e2a1a02fc0ef0296156402f8b7516aa02cc1c7405f80e2289c1d6841300be1c2c0d18712809b02b41c9839501de2a24475871506122a141f188bb009a02cc1c78a888013078c01080ad0012077c1c588710be201fa004c1e3001200841e88871064a0c9c00e8323110a02b40778307150e1bcc51d86eb120a2a140a2821f021a0e34056802107120d8c121825911a2017400f88ab117e03bc2328b55108a0b9c17a823104f204442b2852d0dd1087e004802107a221c41918885071a02b40778307150e1bcc51d855911d61c544a68915117e1fbc038806988261072004c1e3015a03bc034802108f2032c1e88871115622fc3f7807f05620b3c16182c9135203ac1f187130e36239c479830f150e2d8422485e30bce0c3447880090d3e1b3c2c9821e8563008445588bf0fde01c451383ad08260bd4385871301d6068e3d78c0a80d300840f183d110e202b4077807f110a068c03483d310561abc2748a6c8347008445587ef01de024c16180eb07c61c4c38a88e70d320c3c5438145031f0c34508407f81de0e245ba86f314762942034c1e3004221c445f87f10fde0e24038836707a61abc34c88e711e61c5454383e3127a104c2f482e7108a289c5248beb15d61c7c0d1840500d21e4c1bf838107220ac40c7807e87a7008443880ef071229421e8c0ad13ca02b454488eb0e2a1bcc4a6891506120e541c98071004222fc3f780ef03c62fc41f180b308390e3e0f186f3129a2454077807108390d6e2ed85250b5e2c0a16ec6650381038618d86b6819b0e2c43840ad819a0384056885b019a038424b813b055312ec5fd42158cca339431f85811639070632e8641099e338c31f858106d106062c482dd0b9502b60388687092e0e2405685190382078c32487150d32060443a814483030e240c080ac83f3190431f858113f102b6038868707120d6c10a866510de0e2c1c9839500ee0c7462e837f02ca09ec153882919ee334c056829503f2347a056c82903c622ec4fc89191442111c266858f108624f41788713151e1b8405682a8854f078c074844f054e062210ac35b00e21a1c23c83890cbe19741c780770716085440c844f0d5e23cc59e438f863a31741bf84d319c616241b4c44508950d6e038868708f20e2408b886f0cca2ffc32f8505042a1c3440c422999c60f4a10ac6410c7e160453d4119842a005c63f40e18042217445f87ef019a125c1c48119126e04341ad86050c4a188c0ef8b95071a111c0f180e1105603a422784e90d5e1a6435f88f30e2a063424a893d082632b2070c1e3071e0e341c48937021a0c6c01088ab117e1fbc23c81870452211449e82f10e261c5438d8a8f0dc21a6405686ed01be03840768a7d04320a8c141836904fe23c426d85070d2d0d6e09d8021071224dc525810d117e1fbc0f184ed110a0e341e88389068a0d6a276c38910f1046601088bf0fde21c41c9811703c604641e8c82b01d2113c27486af0d321afc47987150eba063424a893d082613b46564119804230d2066c0cd07160e2403881190d0e0f4442b886b11921466332851887a3046406683d110b6046426ac66512c50f461c4838b07a1112e00c86ac87a301c4343844b07a2070432487150d320c6c1af810d09aa113c414444b80e21a1c437866517fe197c2898ce507a718fc2c08b4487a3199439c411980422174066838b11960e24438831b06ba24dc09889ed07a22652066c02103be033442b884b0232216a111c513044504661c4802110ba199432f85130cca339431f8ae71639033603b8021071204ec08c83d31196317452580cc87a70c7401081df07121ada0c0c10d126d046618e802103be0e2408c88cb06fe23243328bff19ca) (q (ReplayFast.packedGroup 6 0x272c60f413180ca04c446740a780ca233c053813111a1029e1d688591126139c20c882701e6029c20d44198832311c1d688591126139c1228065087622dc45187e90fce1334551879f0f561ea444087010dea2534185860d014a23e468b89c68833224c273848b119e10ec26781cb03ba058c0ad8827096e04344638479099a1e7c3d287430e762ad42468419080a299c26ec58f0b32078c42044cd89ce019421d87e9098218dc44085990999133e4a785268917122c03244cd95462102260c4e71341122e036848b064e301225dc16d034112be1198c10894733840a8899089171fa4035806d0eea20e439941bd83360fa40de88b488e71fa409684c7133a2644670888b02b601ac3ba443b8876233a232c80d08a30eb46268858887715bc21d444f8262234a21dc5fd08760eb442c844911a2139c06f844f0bc6178454a444f89ce310c3ad851f0a0a105c618873f118e11dc25b84ac889b03e407f87fe8897182c270443b875a21644068009112619ac21d44498cd61994032442580d63192048c2510121108603d8081010a1a743ba831317d10846185837282db21043f4808100f602140b688090421107e48d8c41189230e220ec599167d106e2738cbc87c3184c4ac43dd891a14a464843d394aa231a1d6c237045a0d0c19d85f506421dd402283ad0a8d0f461a1833b0bea19c21e5c61f0c3a26321d6c56f119d0e4633588ce871f13a44c7438787e20fb41dc88b486cf234c038889286cb25cc246434d864a09441998c04868304941938d4918090cd61b789230c610c4e315862913190c364198b9a85cb0ad41e2832315d633dc669898a859718cc26e8630859308646644147861e114208bc805089a31243984095822e03bc18487370e8223fc3a186f50d1e14f41a68ab5066a051c0a28559059602c404a84110db21942160c483024e12c2158c4ef15750abe1f883eb03ea1a720ecc91b083e13d44ab8a1703b10aa63118bd08417082c54942a7896e28d42fb89d084f70e8425742298c262ea20f0c12d1309052603181e1029103b607688fc835f1bcc4758ad2804f009c44c406f89ce181c285847900de045c5ec8b0f07520e9c0f0874d0e8a0b4437f88f314ea03b40d7421f9572108210ac6290bf108364848a7e83f316c421241cd883e0f6c1ee81cd142d078e2b78ae483ab01c40048812838316a42d08018836301c4421866b1069068e660815e8327095c61f418f83621e6a0b9cce100c905961c483d7161504de1c982e907b504c6332861b0c8104662d08abc822317c433140eb864e1b22070c71909de2cb2069c1fd0ce9032e47388f4816708cc15740ad8716268c4858b88814f27ec3ad40a59342245c4894091844e09c203fc3090d6901a622f85ac80bf1d9c2ee40338c1a2f7a018c25507960d92012c40900650026038803103c600241ee8719129a1ecc38a86990e2623cc4738711120a22bc46187f300be20b4480885f01de2a1c517830f1512237c0a58b61060e179c2f4830d004a21cc0868a4911e20d84121825911a616c420d8556806300c402fc4e903aa00243b04031801200c402f80ef00fe19940488069078a078c52c87eb0e221c4c38a890511ce23cc53686991176229c1878a2f150e2d8427288df029600942f3830d021a23c44eb85d30486233c2d8831280d30cbc0048a590e26239c034409183c600245f3807680bf00c402f80910cca216a048c05f102e01c401886870012078c1ee8719129a216c04884d909ee148428282150cb5024603880310d0e190202fc03100be20a4332807f80e200240f180310d0e0f7438c894d12b6190202fc05f00621994351405f8062017c004895319021414349405f80e21a1c32084d9001207e40f183dd0e32253460b85208063002402f803110ba078c048887111aa0f745f3871500461a6403f409180122312034c85b151221ba02fc0310cf901361e2835c806300240f184e70ec1008635188288013013401084e901d207540388009017e217a010c04d030e00241c4807102760084443838b10e624dc4ca80d313d90086026803100e2008400488d907120f5462e80a702ca21cc08b82a6809b0024038882d006211e424b802111b21a1c1c4813b00be078c026885f01de27944398069110e0c2c54a84650d1501a65f4851d064611cc09b836506fe2be416c404d905a0e2409d804d110e0e2c439831b132a27b4056848a80bf00c423c80710042002446c868711861fcc02f885f01de2794065864309b229b454a87130616104c32482c3144d017e03880090042236401884970d0e1fd41c4813b0c8613e404884f7110e32cc1c58873063626544f6848b13a6010c08c8440806301c4010800911b200c442f80ef00be1a1c1c48069014a239c5368b75150e221c1838af905ca334c1bc8cb280d301c4004803100d101365f48c6312d500c60388021001223644668687071200c407084e901d2078c0388021001223641c48873071601dc62e81650d2100c6038804d0042002446c805f0d0e0e244168031068a0c6c4ca89ed06ba02b64e9820b0b8500c603880210062002446c858f0d0e0e241ea8873071601dc18e8cd306fe2be4659827b0b56211c58f83e1070d017e0048071015a217c077802111b21a1c32184d914da1c4c357875b014a15641c98a890de6245402f40ad8012) (ReplayFast.packedGroup 6 0x131a1c3c83b0f3106d604e8097036a0fa2005c00b070d04c600581308947002c2514173801605ca276c00b18d90abe00582ae88a3002c276444f80163382222c00b08a11106005844e800b002c002443f8016223a21ac00b0cc104f6005813c883f002c43e4417801621a208ac00b0229096e005825a8807002c5c042b380160aca1fec00b07f910060058402876f002c21f43a980161102153c00b080106be00584348327002c1db4165801620f20a3c00b107102a600588088143002c3ee409f8016284a04ec00b0d39025e00580a880b7002c45a405983ee04b457b4057841a0ddc2a340558bf6107a025c12d1a51005645c84b0802713cc0798013035e0cda009c5e30bd2267a005c7ed0ade028400a800b00261fb404f805b00ae025c0b2876300961db40c9404b802a004c005878f012e016402a87ed04ee0bf43aa81650ec602842da82e7013a051c3ec87df0096271400e86070b32159c5a882a70ba22f543c08789088a0ea41d38509121225342b88ba51776255a153c0150016004c05085b500b6015c3b685670eee2f542408a6a81431fb4050805b00b20ddc20b82a70b0a17340b2809683271ddc25b8734830315340c0402d832600b2105c20b005910f621e802c8a4315345a3407d80fa00b228ec561005904fe09f802c8a3332ac0164493892600b2280c72f005913fe4d6802c87f715341fd44338a9a10ca278c5eb00591326264802c89db33fc01644e1926600b226ec9bf0059135e557802c899b22f401644bb93be00b2239cced005911be5fc802c88cb135c016445199f600b2227c60f0059113629a802c88932a4c016443b88de00b221bcaa700591086458802c882b1054016441f966a00b220cc9b30059105e3b8802c8407080c016425b84b600b21eecb3900590f4e452802c84af095c016425384a600b21e7c5c700590f2e2e0802c875b14ec016425984b200b21c8c56b00590dde2b6802c86cf15343c843338a9a172a12ec54d04b90c4e2b1802c85cb157401642a78abe00b213ac55b005908be2a685ce842f14e4016420d8a6600b20dec54d082d05b64a9802c828f1fb40a3856f012f1fb400a801300161df40388763013a028404b805900aa1f643ef804b04ee09d45be8305043208bc3f887c911da107a0b2cbb50fd9051e0a387e50fda10e460487ed0142016c02c87f50b9a1db43b887e8828f1fb460487ed0872028404f805b00b2015402b87f50b9a1cd43b8802d0ace16d40b2866b0bf61fc413b82e705fa176c3e2820d0f0104d61848ad8813b1f3400a800b002606f404e8763077625e204ec0590f9a015c0de809d06c217c43098147026a1ef43f6805700b20d8c1c4805b0cd60a9c3f2850b13b6315c58941358f9a015c02c81350f9202741b1838906c217d4309805b16ea1bac49c816c837b1f340de8647079d06f600a800b00261d8c0a387ed0cca05964b187ec828f1fc40b287d5028e1f943e6805900ae0d8c1dd8bc30fe905b632685af0ac62cdc016416587aa028404b805900aa1fb42b7827704ea08cc18241478fe21f3402d8059002a002c00981470efa00243de82a70fd9051e04e87cd00b6016402b836106c617dc1c483bb096a1fd42828aa5139a130209ac7cd0016126463c409d8f9a028404f809700b2015c04e8ab082630abc1f683030d3902fe20281e2814f186c1dd86670cbd00b6467802d014e2342016c3ad10b204c4440802d09b226843d586f511f208643d2873b0c1a0c2c05f880d119e055c2b788c708f20f743c64131826200b426c88410b3218dc3d4894d0f4e1d9c3d5871b017e203446789c70a3e14140ab856f118e142c4698627176a224c623816507b504c631680bf101a00b40988065046604d421b802d08be0a743f4844d02da33542be8c6d01520bfc2368abe826b04d405f880d005a01ac4678c6903c504d60988233017e2034032862d119e00b42b781e3042e09e413a8459086e0be4172825c826318b405f880d026a08cc17e802d0fd20af409882b908c21404144831309a2338451688650f220ccc34e413585fa02fc406862d005a1fa422f8313046604c428084d1145a233c2198c2b0f221e5a098c2fd03e213fc226813106ed02fe05f83ad10b20024626889307222342073c3af026902fe0a3882703ae0eb442c80e7005a136405f414788a2234401684f709f20f2c650898c82630ad43f48420805b04c4468802d08c904c646780a7814e19ac3328366814f258c467402d875a216446780a711a200b422483d3087604c441385970e761d742748d3f089d04c652183cb0c81029e053886d087600b44678473118e2f0c09840a7875a2164273802d119e10ec20c882703e2029c0988bc3118e1be40f884b702ba04341d688590fd21e6c1c481bc8263302446940a789ce10ec4848ad7098218dc0d088d3110216640b6402d875a216446788b711461f9c4498065014e21b409888d109ce091420c8827091603d420f88eb0df623dc0a3802d0e26242455c8637080a1372016c43b075a216445b88a30fce104c5f985d5005a0f8c340838b03961e1425d8880828f0eb442c87e7114622dc20f88eb11ee1bec07a84e7028e1eac3d4871b129a2fcc01683d787ae149a0a3c2f5083e23ac47b86fb123631043e8814703f61e6220fc7150f4a2fcc44e841e8917272c47a441981e6))) (q (ReplayFast.packedGroup 6 0x235442d8d3b10510eb601e83ad1842235a1d6c03d0182095402c844f049e096c1aac76d0415096e61088c8849f04b4674841e82bb113c127853d02b90306271826f00da064c02c80a0807b128c10581bd01820e240c983bb075e0f94036807704de09e412883590bf6315426388d71052037c30984e9097200f446a82650e7e1ec45c9403d837a16d401e89610f0e141464740c189460304094852e818301641af403d808a00f4060846d08ae11544f8405980b2096c137814f06a60fa2132c4f318850456022811484b7016c0f680590252056c21a82670bea340421a82670bea04542a3405980b2099421a4059829e0c9c192806b00b21d8c2e1898080b30c9c192806b04161db43bb8059096e2602105c25908a2082c280826f00d601b44c0825a84171144105806d04da12ec12d420b8d16026c12c8355027e28d41b083bb024a11141d6820b0b9a110c2c384870aad111612c8355146a04fc1dd8361024a1a2c04d868d008607d40b1844506ee12e2346c3a90802173422443558d1607d404c85f7064e0c941aa812d08e6056c1dd804310f60edc0254355864a0c9c2fa868b03ea026c12c84490d1a0eec1aa85cd02b6010c1d4468d8d1607d422883e88d17114412c825b032617d42398129025a025c224802d0b5e0fa4096844506ee1a340f888d7105201dc46486130a1613a44b0411792121a2c08b46ab8c4e03e45f480a9078e0f240f78adc8d4705f41be469f85f6113a34ec20d0a891a6662c88488d2f0bb461946938bf6009a346c259194d09c617e856f04660ae4138836707b9167627380ef14de178c4dc8a728aab13dc69a441f83262b2420f434f869e204c0048899046e24044b5882d110e296c46b866b17722362164c8d909ce0b221f3c0fb024a1672097c12501f23524097809685930f9c46b8157119a15bc2af856708221a34416859701e61cdc39e89cb1862241439485e30bbe1554616833704860b22346c8d700ca157c0ab88cd03e21a3431b869188221e7c3d287430e4e1cec55a8c2d159e0434679468d8ade163c2cc884704660bf40f18425147d1a2e187879c8d0b03fc07c87628aa30c94193876289e3110409284f089d71544275468193e6250459b42db857a0ae405c81b905b519fe1068237072228dc45642db85b6025a2f4c4d30a35119e05b826e803718b434385e9003601c411b856f004e156207bc30b01e60cdc37586f3120a24e448a848f0bca16d42a98229164e090c52b80f68037119c00d889488cf01c434342cb88ce0b2a037c46700dd02562338094822f119c08b41d988ce07620e6c4670399154623385508ce3119c478466188ce1c82046c4670119195e23387e083cf119c0f342f788ce0bda328c4670e550afe23382be8c9f119c598464988ce3092125c467049518c62338c388c3f119c52f439f88ce0e7a307c467171d182623389568bd7119c33f453588ce1c72262c4670d090e0e233838285a3119c168445d88ce1cc2229c4670d0110c62338c2686a3119c53b431588ce29e200dc01b06290a7e28c8259130627fa061c25909c1006e30485e90d0e18843028239044e08cc0d780771086216c185801b0aca0e4413185b50eda23244c1886f074208a43dc87b50e121d9c1b68b51053e176a00dc60910b6188403b85e90466210c18588a70472089c0d780c30036111c10c86870c0a17bc2f6854308ba1164229853510de0e84307880f08620cdc375893918c20d42218c0df01e617aa1a8c467074223fc380893906de0db45af83e104522c9c26282830b5e138421882430d56047c1a8460f90b604ec54389e5097a1bac69e88c88a6b14d440789890212222c41481f31601182611b85e88037187c43b861f0c3a169400c868700e2004400d8bb30ef917ae52688288bd317ac343861f0bda17a45d98877062a15242a2843d08c6114c20585650c11042607981088c1306f431080770c36187c30285ef0eda2324304886f0a6a12f415584ad0772146a304c5b506160e8411487b90f6a1c243b385db16a20b9c15e868d108517a634380710c3e18742f685e88bd71a1c03885f10c5a29842ac45e9912a2c6c2b78a408ab325944b1885a8a6b14d42f885588ba7163c5a845d18202174c2e880fd020a11d43be45d3820217440808009020a03f423a878e8ba31fe400488348b97139c55d44698b6e0bac2ed4467917615bc2fe85cb117e11a423388068b97172c2b788ba8b9722ec5be88c300e2172a19ac60d066901563348054834f06a40d3453583ea14d20b9c09b02e5117e22f8c028b9f08cc21e402796fa271401344698c5a0024273888d174619a43ac88c31272220a233c60108d2119c25b88b309ce11e43a345cb938a22322e3c12b0391009e013806503a901f61d0807c8b8719a41dd83ee85ff0bfc17c8096829f113c12a814f132102fe2c780be8b8304944c245ab80da30122d1c32712a1093e0fa824e8b3b0c6c4c884c7089e064c540815a8b0b12dc32b8bee893b159c208849c8adb0c8c026456b8ace158e2cc89428ac314dc200455f8406339c264455d841a17e22adc16302b6071409cc4b7027115660c980a08aaf0eb419285f88a9b02741c044e387ca138c02d453f8bae14f609480968a772b1c1ae45398e8624145d6453586062afa299c01705160ad4687452f80b60fa2296c79b021a) (q (ReplayFast.packedGroup 6 0xc601484970016225403888d7007a0c9c6028125006213b4414806d039612e423c84e902be037c6a0403d81ee002c44a807111ae00a424b803d064e0494602806d0972058207bc00b112a01c446b83250b5603da01ec78700d6042c4f1824304b200f468e8234807b00a42088497001622540858adb0aca01ac01784b902c2058c0868c510a7200f4414410b80d608c40688029092e025c25c83aa81ef005c192825113c6301200cc5a50b3e0062078c2590052125c60281470bea0d8c016853c8193051c0888c04805f03c4035885b00e2217c014802f021a28944b18c2109e2090c1ac866502a2053442e80c909ce127440b8691123d03c642d807110be00bc0928779064a3014036856f1369032601781250e661de4064885b00d62892064c02f0252043412a8259012e00a42088ab50e921ca41e1858a805f00bc471836304aa032440b84ed044a03c2064c029005e238c23c84e901ee01b408580f1019202e44c2835f10960c9c3bc812f04720122085c187005e216c1af85f5064e04540858a6281ef047407b8187005200bc471835f0bea0c9c08a877902162bdc24b8a630971047607b802f136e061c239836304aa06ec0c28c050bea17c419381150cc6042c290854881ef00bc4db84e9005211e4239836304aa238c24b80f1037606144c28c05079a212c2fa85f1064e198c3bc806b02be061425c85fb025e14842a140f191c6056c03589e10ef10326036817302b500be064825904a20e240148185130a051c42580ab027e077423c84e9005e0d9442787c7023a21742948405095e20bc203852b03ba03c438c870707be03dc174816b02ce1822078c4e908f224544a6848f09be03c40718350823b13a40ee833e805f03241288185028e04fc274802908f2261442582590f8e213c09d834510b6104426a885d0c1a1304096878d1862252c3cf802f062e1d0c55a83190a1a0472097c85b080a04b426a885c825b2ec426040f78bce177c1b740d386d6178c1b840c9819226742d187788193003c1c4809b028e329409f854f105d026e00580648053026c0968029037a1102014c1830136055425b80c90712053c09684b50a0a05a4193898301ee095409780df01f601c446b882910b626140ee84e900ee24ec3b2875b0dea1b0447989e9031a00a4069418580e2217a0b4c09b025a055425b899d0f0e026c0968183096a01ac00f80c90a0a026c0aa84b70712053c096899d00e2235c4c2814700ee315441481dd12761d6c47987650182034e27487eb114e216c0798a7301e60c2c27486f50e121b044f4818d031205a41b682a101a5060e04d8155096e053c096899d0bee11dc2f78483146a100c12a8cc50bae216c134882882ab026c0c28a3504b20554064818301360614213812d0f2a07bc06f81b9029e14140df89d10902146c5f784770d4220a20dfc09b030a28d40de8258830b032404d812d06a618e40fb41838192026c096816115ee01b40fb8a3504aa096404b81c702ab06f457740c9813604b4239836304aa291c2f885f501d61d3c0a7899d001601c40c284b710b61e1c46b81bd00d6175c11c8c9d1052145c28980f303ba13a44db80c902b604542a488770a4219cc32e40c9847201ac0aa80b900921014064414f8136002c0a7800b013604b44ce81830efa01ac0b081850c7206e412a8259012e06f40b986590bfe22520c2c12d148e11cc2fb81bd13a1060e005809b1306096424181bd13a2053e25b8894825f04b4241812f01ba323c0df84d30bd226140c1413f902e08946a4409b829e026c1928251044e301405e856f1191026e09f887f029e002c448809b0eee23244b18665119613043d4894d0836209468883408137026c0a78c05119217d411c806b13fe14640058891144a15bc12a8357084a15142eb82e70b1e159c59f8824813700344ff8519027e026c04c820b104a13b468880790309082e0a7800b112223244b1856f0cca109456d88cb05ce20fc2b3841c827f053c2e083c50e661ddc191813f180a23244b1856f0cca109456d88cb05ce20fc0fac5670b3205762738a66829f002c4488071119903de1938a350906095409740d185f22752060c103046902866068596809720946a7882c8087181c61e403d8e6e165a005c00b0432082c0de803d025a33644c880c1133a01dc227816102b612dc06f8043114e1fac68e8c5113021e1c155885b10522e9c20f80d1191e0e241dc830b09d2235c055804b0a0a0cdc30984bf0dd61bcc3808939122a0dbc329849502ce16ec2de84070c1100f6005803d024a326c01e80a1094604a402d81250016082c2e18239044e053c3bb40a19842057407b81f50326002c050824f847226020aec00b007201b413681930c02260405040f78016058c021803d024a3084642403d807a002c4c8844f0182056c0218981174e235c1aa88c8807b00f4060c00b04c201b40c98362807b2644227815b00162644227803d0cd2170c13585fc807b002c02189c100ee267401e8551069e0d8442f8263004e0b2201ec20b01ee030427480df0c2600f4208850b181d03de342876d1a2103061fd882c807b13a400580430432082c3bb88cd07ce033c2b380f710ad002e01e80c10015053e3b6876281831a7c0a740598eda235a01ec059007a030412a8251089e0574127825b075a199c3348d1d18a2) (ReplayFast.packedGroup 6 0x1e943d387a90a1224e43938767129a2d445dd89c70992072c0a0840f0312108a0d6c16910be01c427480e9071e1d6c6218558831b160413a414989ce181c1a281830c5e30643cf87ab0f4a1e9c3d4850f0a1224e434787270e761d9c4a6814916a2149c26481cb081e050c0c4c407176e193452285d88287050c56a403b8ade0bf4232823304f200ec21041838b1e16640b9c271005d05160eb80e9071e2f2c0a2416982d21fec4b1866510ba302442684e7030605cc017818585e2166453386370ace1e9c3b381570bb227fc2d7816a830705a43fd8479030505ce0b487fb02e6060e0ab885682e705cc203840512c6199442e84e71812213442787c708ca159c20887470a1a141c05081e282e7258c332885d02d21fec273848d0e7a1ca43b381570ade08cc42b89ff197605ac1ee84210b5e163c21282e70bb105a6604816882d708341bb827482d300244264161929a072c4e3410b8baa042c3884155878e0dfa0a8c8a1032d053e2fb85ef0902120c1bf8afb08060a3c2e48010828f2ecc00b413f8a12307209ac1d303ca0b42099c30b085e0a0c30a821106da06b433c412f87421a02096c76716a104a6335816c824b005c437411d8c2601f208ac69f026104461d88380821b02ac17a81e501520d6a085c90511fe2374124839311c103de1ca834a81e324d407f82b281cf0f2c33140d78daa114a05ec01b0c81013600d855c807b085c10a402f817a227c06b803d03ae0134017884481af013442280bd1346088403b40bd905e01344228c4d0079029e1bb8418809b18b40268963108500f601e87f8809b210c42281b1189500f6421856f007a210c0268b7d108e06c43018290809b2114421803d106e1f0c0ab883f009a08dc05388350ace139c23c8411043e1d1c24d8405080e14342a580a18b1e0282053c157107e2ed45e18846809b2114417803d1086055c41f88370f86258c27384790822013441a80650936159c3a385050a1a087c2028409080e02842c785910862150c22e85290bda1ebc34b87690f1a2c8c2d7860d0156198c0548076814318dc533879f05ea241417681f90c1101363348291108d00f6421803d0116157c28e8831105e0c2410683770c02339c13a85af02ae20fc23c846f04a6095c121816d108a139c3348655106a04d40268815091601242fc84ed01be163c1ee8b85047209840d780d702b5022e1bb8059846e0f42026c30702da19a441a820d06ee180467382750b5e055c41f84790a3a20c4237825304ae090c42284e7026a205424584ed01be01242c783dd170a08e413081af01aa056a024c4e70c6e1e7c3d387a911fe1d9c4a6834907ae176201ec84306ee2df401e81b1108d00f60b68842802f031c00b402f89de1e8200bc017005e012401e804d101e016446a8c4d10b50166128825500b201dc1d783230c4210fc1f481b501ce02e40458297046632a2045c3af0646188421c844315f213f4321405984aa0164333861b132e105c29083330872110c27e863c80b3216c12a824311ae01641c483a3074a235c407876d037a12f4464808b15e604cc2fb84b08117235c3b688c9037a159c30985b50fd6229c04b80ab098a022c24084ad0a0a2d8c4b08bd50f6a193c3a885730aa5022e46b876d119206f428d84ad08ee17bc18580ef152a136443b864280b30164407405f8466119c654405980b2216a026c02f007a031c42d8017009a0d74407838907760ebc03b805991ae0e6c59b404d818e216c00b803d0092203c1838327009a064c64d826f00ba0fa40e58a8a809b0c9c4c08c9b16090126173802f002e00f417e805b10860ee4024885b009a0d8c09981c5191223242b3805f014e016202fc32300ee17c446a85990c1a084c46b80a10cc5013617e884305f6016c173824304be099c02685f50be217dc191835700ee017c46a85990c1a151c2028cef12cd017e0de805f11ae1db446484bd0961017e33389970a421512026c3b915e623240268059174e0714053404d87722bcc46484110ace23542cc821311ae2e9c08685390efe1772024c03d00b6012412f899480930c6c644403d912a005c004880e805f005c407802f0063002444a402f802e096426b8391053e064c64d80bc802f00f412780311086002c44a803d00e2235c0148c0500da012400b812506be31541c48237005e20a4178805e8093326c01ec031007a210c005889500e2235c4c08c0500da0bc401480490f0e0134092802f06be31541c4882900bf07741ec8596809301244c0800b112a01c446b8251069a2bfc14c84390b0610345cd404d87ee1e1a024c9810016225403888d70b82321c026403d806200f4005889500e2235c07885670052104460285f1028e01ac23c80f70092101402f826f060a0b5c33185051539017e6028029092e0d5c25c815e809301ac07b80490016225403888d7180a00a40788567082217d40a3884305e21524231858f011614fc05189b7021a2ad402f874881ef002c44a807111ae301407885670bea003c42182f118a2011441485490b1e2cfa01ec03d0052125c4ff8518814316bc5e6403d8052125c0058895082212e401e81cb03de042c414403d80d6003c00588950052058c0b0810318a20434017882901422ad2018c0f700621e1c01e806b0462034427688290396002c44a80290217030401786b30b2d)))) (q (q (ReplayFast.packedGroup 6 0x78a0e3c1491026236403288d7069e217c04d83090cd6295446681c7152e00620e3c8d70d0e19ac3208ca30aa90526004889911ae0d3c42f8bb31719038600d80e0828f2fcc229409b8136226400480651025026e439800b1026026c46c834f0409026e43981470136204a0a3c873027607540a38898805314644ff8497005205220d8cc190a4e06ac0f3416f85c209ba0b5c28d0579050e262875681a7104c30440a1820633e2049c70111fe0c2c1c58349049a024c06982c702de185c1b64019803220a2024c4e701d500660248019176620aa025c20d040605b402a818d07b90066024856f176a20b431683d500321efc273804b15ae055c3cf87a50f4e1ea43fb89390e4e1cec3b3894d0a4e2eec0e880a10992015c20784050285028630385b50ace0c7c59385db0b320b0c17b40498ade207c3df881d00e220b400487f702ae20945be89ff1056139c23c80eb009210442b3821f09361d1c20284070a1a02840f14049903a01c4416856f00121fdc5be815713fe20ac27380eb0076001400c851d02d611bc1ee88190b5e090c2c78309009103ae17885990c6e299c3d385670ece317c0b540198ade086411b8227018608e4002876f0032207403882f1105a2df441584e70b3218dc53387ab0ace1bd414f88f71031006611b80050ade0064013882a803315bc5da882d0032008c3098237000a0c2c06182190421006611382390ede030c038881d003220ac30385990362283440c879f082a0ebc07589390c96209200cc49f02fe00620d8c237000a0c2406182190c0e08420a5c6b10295046e1058234820f1ae416840f7823603da080c657038d03ee185860d09ce1e32071c009102102c6058827680e7232c30388cc80df11f4071848e8077258c01d806f01f619ac080803b065e01cc4388699045625ac156410180de04040ea8231036208ec408410180de00ec33480fb80e602b643180090ff901be01d861102061264155403b84aa01bc3088107036200ec33280fb1022174405640fb8c2203ec080806f020e06c401d8665060a0a9c27384c10f5225341128cbd0edd0a9e30880fb044a0072083c30500de184406f86690cd608945c3810705de25d4309801d07fe0a9c3b789a318621e7c3bb8939096e2bd41f04107844a041c3c7430580de184408281030fee08c440889a30f561c6c48181b10cd208ee012881280df041c11d806e855b2ee403b423b84760cec3088045047617d4531410786420aaa037c13b068a1844083822507e60ff438783ff054e1744334866b0ec600740378777002a17ec1564301902202fc3fb40ad815a1fda01dc071069d00be01d802e80bf017c017414f829e00ba068c0d1005d0bfe654802e85fb1aac01742db85b600ba17cc533005d0bd617f802e85db173c01742e988ca00ba14ec437005d01a614e806883c7078c01741c1838200ba171ccd5005d02ce059802e80e701cc0174119823200ba16cc821005d0b36249802e856b0ad401742cb8b9200ba164cafb005d0af644d802e82ff0a740bf42bb95b600ba15cca99005d0ade615802e855f0a7416c42ad92ba00ba155c8e5005d0a66432802e852f0a74556429192e200ba03dc07b005d0a3e156802e851b0a34017428b853a16b2144c5a1005d0206040802e84e30a2c017426d85fa00ba044c29d011109ae14e830484d30a7414b4267857600ba042c085005d098e2d4802e84c30ae4017425f857a00ba12dc5a7005d08ee11d802e847f08fc017425985c60cca12ac07717c600ba0a0c141005d093e144802e822b045415741b3859a0b3c3cc418f8366063a11ec2b7005d08d6186802e846319943358230846708cc40984d5101d08ce407807117662002118c81300e22002115c23d005d089623a802e81c32ddc01740bf900213bc0708cbd05e21d6c4a4802f017e2ae2070c1dd01c20f8a10bc4b30ad1034e1ce88ff0e021e6416380d2842b0ecc351421387120faa108c5991789082e115802e83ef166465a88f683971bbc47c41c7900a0b2c30584eb0c61071624b89ff0c8e13220dfc6690eda23620dac30b152d050600d896e818708cc01740b193920972012c3d5004a1fec021c2370ade0f42012c0430fee00945e1880a8087139c30386330f4e1d9c3d2873b01e615bc0218495043210142a585d300ad0096303864709ce20043dd81870ade30840a08c19063e18bc282850f0a1200ec264879f0f4a1e9c3d4802f09521c0449c873b0ece25344e180c31642273c3fe802500ee02c42ec8caf05d6079a058c1cb030e16bc2dc84e103ce095c055809d13d6025a012c8030f760e845b68851066a079c33c80af0162087407a80248363341c40041ad8a5615fa061c0c304b2137429d4189835214920c1c00510b505a618883a1140504f631380a90cc501f62738c22800b05a442f80050ff601f40ab8cb080fb05a4002855f0ff500160b4885f00e221340d68817000a01f442e896502da04f42b383890d02163c31f8c95172101f60b4885f000a184c0d68817027601c442684e7028218bc48484e702d2217c002861300e2213409d81ad102e0504317879f0ade1e045a8820d00fa21240a4c29f04b210ea0a0c58f0b320c04017400580ee05a442f8071109a06b440b800512ca1e8c273816910be181c038884d109e1f1c4248183029218bc60c81130f3e) (q (ReplayFast.packedGroup 6 0xdcc07d838d020e0312049c00907aa001c01f80c31022139c038809b0602200c3dd809307120f141e480a9015a0bd403d830904be163c31b879f0f5623fc37a8349061e23d447b81fb01ea19d2049c00907aa01c404d8007060200fc15a80c30ade046467b878f059631bc669817b0bea00e41be8545051e09e203ac1a7082617540a3402b89d2307c64f8cbc800f01c4001c4d5013500060c180070612000438887130e2e1c6438088e70ece253460f8339061e0cc40d380190432086c35d86770d0600d436980750f32000c09980930c9e092409a85268007060c00087170ece1c644a6871311ce0ce41848007034e307c00c8331043200d403a879904860c3c10d867700e2026c03b8003005611bc1248453026a03dc0e8866512b615a2015c0090055000e038809b03be01dc0c180090156079405480030a4e00fc26c86650ad101d6038809b030600241c4838b07260e5403b81df08a6000c015c03f0cca328c10b400380e2026c00881630ade055c4ff810d0ace1a7402b83d308b60a2a000c183000e0c2446d838b07260e5400088e7034e104c229400185e2060c00383e307260c241ca841308a6069c47587a502021bc437286eb0f02305426282d10d2a01d4038800100060874122867a80070c241c983950826114c0d386f10dca1bcc48a82f1182a1314168869500ea1b6c2ba800301ea00ac24a400385a21b6c2ba81a9049610ac143400187260e5422986a706120bc460a875b0012000410d81a904020a041038a831a662474001851e83530a94151859b0495069e19c830f18d60cc203ac30909ca193c2c985d90af615e42bb80750dbe1b8c48e88eb0731001e038809b114e068c38988db0716001c03b41a387ea0fe4479856f16fa2acc455400786120bc460a80190012200c008842d0852001c46d85d508260f8c1c481350d2a1b6c14381631156139c2cc8637130e01d20b1c62705b9050e23d84790912144464681428007001c00184c30c320e0c2f584e51919057e1c5834882b3310448d8c4917e6034a068c56f018610cc03582bb01a214fa0a8c5d709da05420aac24f02a90526105832504a20d3464482f4827b18341858b6e8273110c27d41178d7a060a078c26d047903ae2b682af0f81039e11582251a3a0d0a071c1a1003102d627b801881330a441368a3d047901ce071889680d309fc141867080cb101c338403f9022166417888030f7600d4389878107b60f8c0d485cb0f561bd419c830f0f0a104c22982cf0bb100d6473811680230cac19480110bea1e1c03980350efa00fc26a801c807f0ff41ff84e714c603ac061403580e607c43348ae8803f0bec1f44011806a019407f8011112a01a403583e902b6058c02d812b0971004609e8035063a019404c80f101fe3494008803f02b20c8c2f883070bea069c07386630b5e160432184d9003e216c45387eb10de0bc45558565099e042c12285db026a1e2c33b86f51a89026601a83d5007e019407f815f0be2069c120403f80ca03fc1958323007d01a60d1809c807f01ac0b1815b094e30da01ac06501fe0cac191803500d6156a01ac06506560c8c01a809901fe352409c8bd2806b019401a80ff19f100e62fa8039159900d601f832902b217c407f806500e6069c331829703b206fc2fd84b7006a02d403481a0816b17d4555403580ca03fc19185f1006a05240ad403f8be203fc0328073034e06fc0ac81d90cd20ca41918439088602d407384fb012e09ac12e8175033200d401f820f0bf609ca0ecc0ff00ca01cc0d3832b064617c432f806b02b6295461b41bf80e6019407f85f101e2349433280110c7e2b9c0d3c0a903470dd463e4159810203fc032819706f615f417a823f0479019627681a703e20c8c0ac806b00ca07bc27680ff0472020c0d1828b087a10cc33985f100e2026c054865d11520b5c13741a381fe01ac11c808304720a2c21e84331129020e0418d0c82b317c41bc806517ea01ac0f880ff06560c8c2fa801102f6067c01f804114c62c3411184b9034504f6038809a80cb13b42fa806502b207bc0f880ff00d6095c224831305ca0ddc09e815f8236026a09ec13d094a12ac0af415989da0a4c2f885f500ca16342cf84ed03de056404d80a9055207c419184330ce5069e040823f05c50566323807303e2046a032c4ed03e21714032411b80e2225205ac5c5027901f60c781a70a4901ce04d80b5096e046c01d81bf0abe16d403981cd02b22f242cc807d0f6106fe5d9806480e7026c3b680728237001405a809b00ca157c2b785fd096e1a4c08d8159178606fa0acc56b1195048607988f304ca165c465411b801610cc2b7826d01860adc45682790a6e056412e82df07d102d610181d9013606f405a85b50582139c303831f0b1e16644b08505095a324c2f984770bde12042738ac3080a152408d823f080502d6273860700e216d418f876d0ace16644b087e30a1e04844e38ad70f3e1e9c49c8767164e176c16180b505ed07660ec899900c9076604d855f03ab1db40e8c157119507363b688ca829322841c2837d03862f6a096c12d0f4d026e0a485670135052646b81490abe204a0e3c7150f4a175427a81d9072a073204dc1c709ce0d3c42f81491026026c24580f30032235c273862d12c6055c2af866f119a07c42088691043e18dc202858f0b32) (ReplayFast.packedGroup 6 0x9e206ec0dd036d040e1c88a61045a25a411b8321006e0ff427f40a1841a19fc4ba823704ae094c2a3844f07fa0284081842500d612e402d812b02b5054e11b843c826304cc09841118a62117206cc38902ca027206ac62b09022c5c0f6812b0a2a05f40e440b782a6057c04e81a0801f05dc0a38110801b003400740158962035400a408981b203540ba815b016e02220dbc25709c106d60698140835b00ec0d4c0130003000400240318062203a0acc5d502b1069605b823c831b0ebc0c640d78c8202d406b4165815611aa028c0e302ca02140408139028e24643c3862900a1064e03d819280e301c4076418d8782270414c81b70319068e53687b08343025c127837c833f27a43d68228824f313401240c993b6257c69f40c5824e1e1a034c06902d102ee2dd869a817314d430740998192031203ac0c901d60432024c22b04da0ae41f880db01e2012405c80bb00ea160c04c419d899605e20b0c26d02c1066e06880d311a906660af818c832f03440b6419586220e7c330410781fa04141d4409f817e036c083810d07da0fac0dd809e83231a1c069830300b603c4073810c82cf070c0dc815a816327d4058416385e23052090c081047e099c12f858905ea039c090402787520cac01340f981fe03e43c3415182a2058c04b40958fd623240c1809510dd035e671881a807f0db41b7827d007e059c06b40c5818a24620b7c03b005a203a07dc0fb030e025a080c0bf0202026c16b816e81db004c44a4043817e0ca4021406581de1dfc3c0893911e6128409f8b21092a03b410d8064820f036c08341438a9a050c04b418d82a6025a07dc0bf01f606320c3c0bf0202061a0c6c143070103360668884830f093c1bf409588f2025466e40f780da03c607b80f1012d003e007832c830b0abc14b82e48147110c0518269042905ee4648077036a060a0bbc443028e05fc2a6838502a609a45b2816482c305341f840a786ee0634053404384e201440a38384804f04e416c4013804e225c0098801008605da013c56f0086009c42640138ade010c426802702ae224423c817b002615bc44b84e7082205842c7854b080a30ec65c416182c2225a0bdc0c3043215bc021884d004e225c2cc816102f620020b0c01302ae139c5f688910f520584348417b8ade010c42680270b3a225a009c56f008621340138897099a08340bd88011842055c2738ce7112209d423c85af0026015c2108405084a123417388c10e79004e44b84e70fa60864061801317da1e9c3d48767129a17644e3851f05d60bcc28681e682f715bc021884d004e0a120bcc12104b204320bbcc4d1099021e0c380868033065c00c4175833200620b5c19f003105960cd801882c707a400c415f83d6006203dc07b003105560ca80188103020400c407980f2006207fc0ff00310416082801882a707cc00c415183de00620a6c1f1003103e607c801881fb03f400c4085810a00620a4c4f90031051e0bd8018828705d400c413d8322006209cc177003104ce323866c8247191c117409b8cc6026a090c65b0135043632f809a820f197404d4101878e026a07dc3c9013503de1df809a81e30ef404d40eb8a26026a073c517013503761e7809a81b70ed404d40d38cce026a068c66901350326312809a818b188c04d40bf8c4e026a056c42d026502a61d38a1e80bf09b402f40938622057a025c3770095020e315848480eb08ac0784067888605aa028c32905f101260b282da8083002c4c440118c3a004201fc2c7072d00b601d80e68023167c3e7400789e603cc60f88eb0d120fd40e34001800e00fc000801903ba055c274812112fd000601f800700e2026c0208627002200040f083c5130a17040168c21180a1ccc68a814d02a6100c11c808300f20124075813903310126313817b01b61f5c1b4402d8022189c17e82b502aa100c276823f010203fc2be81970342025c0bd8067010613ea000c03f00820044038809b0c4e000417e82b5005a03442014001807e01c46108ce702ae001c04d80490612000437c86fd11fe239c0d1874b0e2234bc03a400186120cbc5198000809301244384041807e010402884e70309014602082f100ee001c01f807101360f543f788ab0ade055c46580510a3a159c20880930e461c9c3a18783035a067423f84690bb61774282850d0b5e166c06480ab0c11024e28e8157119630b465d805d080a26d46898341003a10942c58a2505a609aa028c7ef065e21c41c587050001010603b803f000e01c404d804100a221c428e814901a2344c1a0801c80a301dc020803f00e2026c260879f0e86014427384c10f52253429381d30f4a1cec590851f0f561c6c3cf813d0e02183418580a5039603d415f867507b607fc1c6814301f501463e585851a5d010602084e70126130405281cb00a207ec3cf80f501ca04f433a4041868a001c01f807101361fbc455856f02ae308406188cb08f200b42b384330822042c45682c50a5217cc2fa85370802344c020854b038205e406e812302a60bd413c40418822159c202840d19762a7c61784470e5a141c2d8871b01a500b6061815705d208340168421008201140a840938612057c50c84c0807f0024003881107aa02fc40187bb007e139c049807709820c2c30681cb014a1e7c3d580f501ca1c0438d8675034a104c0fe81ff06da))) (q (q (ReplayFast.packedGroup 6 0x12e069801b032204341f785051aad0056073812b13ba026a008c00304da030c0a6829901e201b403d826f06ce08f2007c0510306003c0058003114e005400f88f30e06239c35f85b50fd621bc184801101e613a419b806f092a123c5398b61043a086c20385e512c201a433d86710a1e1aec2c980bb02e20a840c5401f8006159c392875b0f021ec40294011800604ec2b385b50fd60f5402684d900221edc3da894d0ece149c28f85db08d2143c17981e68023000c026814908da332c26c814d0eda23242b388a70fd6006c009804b00ee1e2400f894d0246147c0088505052a03e402a8303157e01e406284c680ab053404e8143012e0dec2e3404d800605343b688c90b6a006c321858f10ee2d44240877f1272004c03b814701aa1f6c02d850508e20fa200ac00b00aa000c070825b04da030c17f826108c20d9c02f826f00d6021a007c0170006060c407805119de013408485670b6a229c3f5886f001e1364665857100ca068c025400f800621bc0288183101e33bc0268109097a1db4464801b037a190c2c7887716a212043bf827b00ee0054007404d8006159c2da87eb07aa038426c805503ae05141c78b6702961d6403188ff12720494089804c80ab0384665826d018602cc16a82fe80a7000c2da813f16a2014c2ed84690b36164c17986490c122bc40c440518006235430385b50ace04cc023800d0006181c13681610426140a026c0a905ed012e00185b5027e2d442ed84690b36164c17980b90c91011e2cc8bc6807f030c0cc80b7027a0b8a01ec00308860672017c0d3003100a600b8116804303444b1401d81f20554033401397fa000a006c8d5030631344074003801a004c00e80710005007600681290027003400e8029002606a40d682f1007a00bc01f8d5500420332017c013005e06b201ec073005f16644a44029801a0ddc10685fd0c0200a40068377005e17f4068801d09d200f440880e903ae149c3ad88f3092a101411b8056807b00ec2cc8c73004900be0068005005e007401e8109102100f6017800d009a065a014cce704ea015421c858117090076014800d0116007201bc32101fa0cf200ec00d03520074017c00d06ee08340b6860119ce01540258439008e029a00ec00d0352065c0068005005e013440880ef10e200340d48377003a08e401b844d00ae0f7412b82d508160a2c0cc8443011e038a00ec00d0352071446588ab0fde00141bb820d08420864113899b003a1bac379848311fe24e408e8915129a01f403b8b61065604e42fc803d0c0a21840c2844706fa0e241c380d8809b00340d48127000900be006802f0351003600b800c8033006405e403f818225d4116801c80430c741068391046e3314456401f8762007a00ccca3199500360818019030621bc18482cd004200340b18894801b013400c818310de0c2401084e9059a03cc0408877001a034c03b818301e613a418487eb183e05ec54a8a6d0dd601d42f086f90e020e240788799015600fa026c019030621bc184802109d203cc0408877041a020c64d84ff080a12543a080398dea307a010c019059a060c4378309001a229c3f5802100ee00e42c7809f112a0e2c17888db0e221c4c38b88ff0e02239c3b388f7061e0ce40d385d9043602b43bd81b30b7d00e6010807700320b340c1800d10de10f410c809f112a0e2c3664021801a03741c88019041a008443b80b5028e020c04f8c9b006213fc456815105aa03fc0ba400d8206016403b861310de0e840c1830900321fac106839100a213a407980390192143c464808110ee013400688ad04320cdc0cf86f30b7216cc48a894d03b6187a040c391087a106410c840512420cda028c11b01020e4402c80770c2621bc1d0805103060c2400c88a7029a00842d28877097e02d4044804d119211e42858c6109221ee43d887090d8e05a4428828302210136240804c81130e44106800d115a089c64d80f90111020602c8077030621bc106880f15121bac1c8811c80b3014400c811b01020162010c01b0042190a040c01b041a0e4408a80810c8621dc0bf8c9b115a2bb421280a300b5020631d802080b301440c180190236203c084839100b2332c2cf802080b3006c321887702fe003c0a38c9b056613fc02282d502d5014616680188073147c4af83e08043083420c84591709006602c88d50042225443788a70fd6060c01c818311aa008444a886f09ce122c07a80f301be091408d8009101e235427388a70fd60e4406e80c302a2006403b84c103961e7c33a88ff03f6024a01cc0350e26139c245813717e6172c0fb84130f4a086c168873b0c890066028808f09a20064040807b056603ea010c8d509ce08341c88039044208dc0a980210a8e01dc050858f080a1834407863501d21e9439d8ad4807323540988038811f117c27d4039830621bc01c830907aa139c45387eb0b96166401a87ab0eb61e0437a86e711ea069c362877b138e147c0d58aa1011e32bc17980af0b2a16fa01cc0dd0722139c01c844f01ed00e6061826d03060e44106880f19de02540528077017e036c176829d029e013c04185f90f0e00e413c413191aa181c0c1839109ce21bc10686cb189a2b5c407879f029a0474098807680b30e4402c40d794c225a41168321006e0ff204fc0d30036328c04f80d681ef09b4061829901ee) (ReplayFast.packedGroup 5 0x1400780010061003e00280ec801b010c05f82890242009a005c071000b0014010800e800b0014005800c800b003c4b180030026003c002800d06360aac33588111156007c47980110ade13a4074838f092a1d7c2028767046e174c2a5401380060014006831b0ad60aaa007c017001b003c010800d16660012006c00d001e066c4b188d5003618fc01e8640801b003c002800d0026258c0248cb7101d004e002822100ee003c0688bb9101d004633e8004801f003c008886f176621c2008c003000a088403b823700261ed43b38b510b1e004400d822d14c20d0c31f85f5064219ac2a480450f0d0046001800f000a2d442c7823711aa15bc06b854a801f000c007800d09de00440168004801f000c00684ef001e004655d85990259003e001876d000a06f401d82ab0c2217dc25e8947119100360028037045a08dc1a18105020e0f440d783b70ade2462002c00d0042003c006800500322ecc00840198ad6000a008c157039a000a007c00f00160012007c003001a001400c800f03a90016001800d0ace0044012800517662042002c011001a00140848003001a00142b380250eda00bc45588cb0052007c4738023078206640194023800a2dd40114033875e0c8c1f48af300b500be5d9800c8053000c2b38025115621c400f80ef019500962b180028023003400c8011004a2042008c00d000a042400680110ade063413680c30082024408c819905360a640c9823c8023000c00680050ace16d400780ef0022075c2748b670ade052c173805d018609e2008c003001a00644388567000605cc008858f025e008a00cc66b02810046001856f04da030c01f82b707d209e41b381a50139003e0018567001a181c2da8bc70b1e05ca006c011001e034c00c818300a200340bd812501a6006400d81910052012c01c87648053049401486f911ce307a014c003002e03c403680b1071204940268799048609bc64d8541019e2cba008c00d0306003c46a8011005e00a4158402f802223540178077134600a63cf87a50f52241439d894d0006049427785670a4e147c0ed81cf0b2e000c3f580f3089629d428885e50ea623741c140118006235400885990ace0f540148077006618343d4804714d225342db82f302761fac27381b08023005c008402f84da030c06d80bf05320b242278187049e0cac130837d0f0e013c03584d3020100a6001814d0ace036c1f482e702b900360c1800f101e00340da802f01de075c02880770006060c0928309101e229c3f5802900fe2a14375810f00c6018447f81950cc219ec1a3821b04110146069801b1a3615a401ec03d10ed01361c4852d01e1)) (q (ReplayFast.packedGroup 4 0x2454541861f00461912004c00f03060014437830900020bc460a88a70fd60e2c46d87110e261c6447f870111ce2534049834b061e0ce401180250d0619dc05686a5026a193c008818f0a45001e005801b0c8621dc0a380088003003c0018183000a21bc015800b0186096c0708ccb029202cc00e801f05aa103412f826700420bd401b80410052000425c4003800a21bc007800511aa003401a803903061fac00384e7008601dc0098003048a232400c849b004e087a006c00f000a229c3f587730ed61c6c48481588007002c05f80c3001a000c00a80e704c6021417a825e806b003c0c18309000a229c3f580350b961c4c3d5841317e6175437a81a708a5010e00784e7000a229c3f58183134202940e5838b0f3e03d447f879901ca008c33a40158016026448c80eb0005000600a8000803b00740004005800a06a2020c1670001000e0bc8002807f32ec001403d8216000a01dc975000100e60028672806f0604001403383f2000a018cb33000100be0018433000100b632880028053083c0004027862a000a012c2490005008e1238002804301ac000401f837a000a00cc4110005004e2b380028023004408f400981d612043ed4001800a002400080728013003c00482328003000c007800105e207d2000c00102de0046004800e8003) (ReplayFast.packedGroup 3 0x1018e000c000803b046e15bc01785611159000e0188001800a005c007800510de060c3f58001000601dc1c5800911b6006438887130e2a1d0c48288e70e4e11fc1878027007d000e007800510de060c009803d00020bc418488a70fd6001c464847900320b140018245099e1d1c0f2850708a600b40d34003801e001400388c9003221bc00082f10006004c00d88a70fd6136426d84e50c86163c2ee877f0f16241438d80330119001e007800510de060c009803d061200041788c150006229c3f58497000e13646658245099e15c40e981e5026a0e0c22986a9034e004437586f311fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2487461 : (runProg 6 (evenMask 217) (s2487461,get4 s2487461 0) p2487461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h36 h42 h44 h48 h56 h58 h59 h60 h64 h84 h92 h94 h100 h106 h114 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u50 := (R u114 Z2541 114)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2487461 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3945,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z823 1),(R u101 (R u65 Z1703 65) 101),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z290,Z4060,Z290,Z290⟩,Z1030,(R u121 Z2102 121),Z3325⟩,⟨Z478,Z1222,(R Z2379 u112 112),Z3589⟩,⟨(R Z647 u69 69),(R Z1496 u94 94),(R u101 Z2729 101),Z3827⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3967,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z890 u20 20) u50 50),(R (R (R u36 Z1839 36) u40 40) u44 44),(R u121 Z3138 121)⟩,⟨⟨(R u71 Z328 71),Z4088,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1082,Z2198,Z3390⟩,⟨Z519,(R u121 Z1271 121),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3651⟩,⟨(R Z704 u94 94),Z1566,(R u114 Z2786 114),Z3874⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4012,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u114 Z910 114),(R u101 Z1899 101),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z386,Z4129,Z386,Z386⟩,(R u7 Z1135 7),(R u37 Z2285 37),Z3458⟩,⟨Z551,(R (R Z1339 u94 94) u122 122),(R u114 Z2571 114),Z3715⟩,⟨(R u71 Z746 71),Z1590,Z2843,Z3898⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4034,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u84 Z999 84),(R u101 Z1940 101),(R Z3262 u123 123)⟩,⟨(R u42 Z444 42),(R u71 Z1174 71),(R u42 Z2335 42),Z3528⟩,⟨(R Z597 u92 92),(R (R Z1391 u92 92) u123 123),(R Z2645 u123 123),Z3762⟩,⟨(R u48 Z776 48),(R (R Z1631 u28 28) u64 64),(R u57 Z2924 57),Z3920⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3950,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z833,(R u42 (R u36 Z1727 36) 42),(R u57 Z3110 57)⟩,⟨⟨(R Z296 u69 69),Z4065,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1051,(R u42 Z2124 42),Z3333⟩,⟨(R Z490 u106 106),(R u57 Z1239 57),(R u48 Z2385 48),Z3596⟩,⟨(R Z675 u30 30),Z1553,(R u101 Z2742 101),Z3831⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3977 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,Z895,(R u37 Z1874 37),(R u121 Z3149 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4098 u60 60),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1100 u30 30),Z2205,Z3427⟩,⟨Z525,(R u121 Z1279 121),Z2488,Z3656⟩,⟨(R u7 Z713 7),Z1572,(R u114 Z2798 114),Z3878⟩⟩,⟨⟨⟨Z87,Z4017,Z87,Z87⟩,Z935,(R u37 Z1910 37),Z3231⟩,⟨⟨(R u1 Z398 1),(R Z4144 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1143 7),Z2299,Z3488⟩,⟨(R (R Z571 u28 28) u44 44),(R (R Z1363 u28 28) u59 59),(R (R u114 Z2592 114) u122 122),Z3721⟩,⟨Z754,Z1595,(R Z2853 u120 120),Z3904⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4040,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z1006 84),(R u37 (R u7 Z1973 7) 37),Z3297⟩,⟨(R u42 Z453 42),Z1184,(R u48 (R u42 Z2342 42) 48),Z3545⟩,⟨Z605,Z1461,(R u114 Z2675 114),Z3784⟩,⟨Z785,(R (R Z1653 u92 92) u94 94),(R u57 Z2928 57),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3958,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z849 65),(R u36 Z1773 36),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z306 7),Z4071,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1060,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3353⟩,⟨Z497,(R u57 Z1248 57),Z2408,Z3614⟩,⟨Z680,Z1557,(R u56 Z2755 56),Z3837⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4000,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z902 84),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z339 7),Z4102,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1109,(R Z2220 u123 123),Z3434⟩,⟨Z535,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2511 u50 50),Z3665⟩,⟨(R u7 Z723 7),Z1581,(R u56 Z2807 56),Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4021,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z945 84),(R u37 Z1915 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z422 65),Z4160,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1158 71),(R u101 Z2311 101),Z3496⟩,⟨Z579,(R Z1367 u59 59),(R Z2615 u59 59),Z3741⟩,⟨(R u48 Z765 48),Z1604,(R u56 Z2863 56),Z3908⟩⟩,⟨⟨⟨Z259,Z4048,Z259,Z259⟩,(R (R u84 Z1018 84) u92 92),(R u101 (R u71 Z1999 71) 101),(R (R Z3315 u112 112) u120 120)⟩,⟨(R u42 Z458 42),(R u56 Z1197 56),(R u42 Z2346 42),Z3568⟩,⟨(R Z625 u5 5),(R Z1471 u30 30),Z2700,Z3791⟩,⟨Z796,(R (R Z1658 u92 92) u94 94),(R u121 Z2941 121),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3963,(R u65 Z32 65),(R u65 Z32 65)⟩,Z864,(R u36 Z1821 36),Z3129⟩,⟨⟨(R u71 Z320 71),Z4078,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1073 u69 69),(R (R Z2191 u44 44) u59 59),Z3384⟩,⟨Z509,(R u57 Z1254 57),(R Z2430 u112 112),Z3618⟩,⟨Z700,Z1562,(R u56 Z2768 56),Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4004,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u114 (R u84 Z906 84) 114),(R u101 Z1892 101),Z3186⟩,⟨⟨(R u71 Z362 71),Z4123,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1124 u94 94),(R (R (R Z2270 u100 100) u106 106) u112 112),Z3443⟩,⟨Z545,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u121 Z2525 121),Z3708⟩,⟨(R u71 Z739 71),Z1585,(R u56 Z2815 56),Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4029,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z952 84),(R u101 Z1936 101),Z3247⟩,⟨⟨(R u65 Z430 65),Z4167,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1167 71),Z2329,Z3505⟩,⟨Z590,Z1384,Z2627,Z3758⟩,⟨Z772,(R (R Z1627 u28 28) u30 30),(R (R u56 (R Z2883 u40 40) 56) u64 64),Z3913⟩⟩,⟨⟨⟨Z284,Z4052,Z284,Z284⟩,(R (R u84 Z1022 84) u92 92),(R u57 (R u42 Z2067 42) 57),Z3321⟩,⟨Z467,(R u84 Z1209 84),Z2375,Z3574⟩,⟨Z632,Z1489,(R u37 Z2714 37),Z3809⟩,⟨(R Z809 u112 112),(R u37 (R u1 Z1677 1) 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3946,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u1 Z825 1),(R u101 (R u65 Z1704 65) 101),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z291,(R Z4062 u60 60),Z291,Z291⟩,Z1032,(R u121 Z2106 121),Z3327⟩,⟨Z480,(R u84 Z1225 84),(R (R Z2381 u106 106) u112 112),Z3591⟩,⟨(R Z649 u69 69),(R Z1497 u94 94),(R u101 Z2736 101),Z3828⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3969,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z891 84),(R (R (R u36 Z1840 36) u40 40) u44 44),(R u121 Z3142 121)⟩,⟨⟨(R u71 Z330 71),Z4093,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1097 u30 30),Z2200,Z3413⟩,⟨Z520,(R u121 Z1274 121),(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3652⟩,⟨Z705,Z1568,Z2788,Z3875⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4014 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,Z917,(R u101 Z1901 101),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z387,Z4130,Z387,Z387⟩,(R u7 Z1137 7),(R u37 Z2290 37),Z3469⟩,⟨Z557,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R u114 Z2588 114) u122 122),Z3716⟩,⟨(R u71 Z748 71),Z1591,Z2845,Z3901⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4035,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u84 Z1000 84),(R u101 Z1941 101),(R Z3263 u123 123)⟩,⟨(R u42 Z447 42),(R u71 Z1175 71),Z2339,Z3530⟩,⟨(R Z598 u92 92),(R (R Z1392 u92 92) u123 123),(R Z2646 u123 123),Z3763⟩,⟨(R u48 Z777 48),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z2925 57),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3952,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z840 65),(R u114 Z1757 114),(R u57 Z3111 57)⟩,⟨⟨(R Z297 u69 69),Z4066,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1054,(R u42 Z2135 42),Z3336⟩,⟨(R Z491 u106 106),(R u57 Z1242 57),(R u48 Z2388 48),Z3609⟩,⟨(R Z677 u30 30),Z1554,(R u101 Z2745 101),Z3832⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3978,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u114 Z897 114),(R u37 Z1876 37),(R u121 Z3150 121)⟩,⟨⟨Z334,Z4099,Z334,Z334⟩,(R Z1102 u30 30),Z2214,Z3430⟩,⟨Z526,(R u121 Z1280 121),(R u57 Z2499 57),Z3658⟩,⟨(R u7 Z714 7),Z1574,Z2799,Z3879⟩⟩,⟨⟨⟨Z88,Z4018,Z88,Z88⟩,(R Z938 u20 20),(R u37 Z1911 37),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u65 Z415 65),Z4145,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1146 7),(R u101 Z2304 101),Z3489⟩,⟨(R (R Z572 u28 28) u44 44),(R (R Z1364 u28 28) u59 59),(R (R u114 Z2593 114) u122 122),Z3722⟩,⟨Z758,Z1597,(R Z2855 u120 120),Z3905⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4042,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1009 84),(R u37 (R u7 Z1974 7) 37),Z3303⟩,⟨Z454,(R u56 Z1186 56),(R u48 Z2343 48),Z3563⟩,⟨Z609,(R Z1468 u30 30),(R u114 (R u84 Z2677 84) 114),Z3786⟩,⟨Z787,(R (R Z1654 u92 92) u94 94),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3933 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3959,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z851 65),Z1791,(R u57 Z3118 57)⟩,⟨⟨(R u7 Z314 7),Z4074,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1064,(R (R u42 Z2142 42) u58 58),Z3372⟩,⟨Z499,(R u57 Z1250 57),Z2420,Z3615⟩,⟨Z685,Z1558,(R u56 Z2757 56),Z3839⟩⟩,⟨⟨⟨Z61,Z4001,Z61,Z61⟩,(R u114 (R u84 Z903 84) 114),(R u101 Z1889 101),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z340 7),Z4116,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1112,(R Z2221 u123 123),Z3436⟩,⟨Z538,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u121 (R u114 Z2516 114) 121),Z3666⟩,⟨(R u7 Z725 7),Z1582,(R u56 Z2808 56),Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4023,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z947 84),(R u101 Z1932 101),(R Z3237 u59 59)⟩,⟨⟨(R u65 Z424 65),Z4161,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1161 71),(R u101 Z2317 101),Z3500⟩,⟨Z581,Z1378,(R Z2616 u59 59),Z3754⟩,⟨(R u48 Z768 48),Z1605,(R u56 Z2866 56),Z3909⟩⟩,⟨⟨⟨Z261,Z4049,Z261,Z261⟩,(R u84 Z1019 84),(R u101 (R u71 Z2000 71) 101),(R (R Z3316 u112 112) u120 120)⟩,⟨(R u42 Z459 42),(R u56 Z1198 56),(R u42 Z2348 42),Z3569⟩,⟨Z626,(R Z1472 u30 30),(R u37 Z2706 37),Z3792⟩,⟨Z798,Z1659,(R u121 Z2942 121),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3964,(R u65 Z33 65),(R u65 Z33 65)⟩,Z869,(R u36 Z1822 36),(R u121 Z3132 121)⟩,⟨⟨(R u71 Z321 71),Z4082,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1075 u69 69),(R (R Z2193 u44 44) u59 59),Z3385⟩,⟨Z512,(R u121 Z1265 121),(R Z2432 u112 112),Z3619⟩,⟨(R Z701 u94 94),Z1563,(R u56 Z2769 56),Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4006,(R u65 Z65 65),(R u65 Z65 65)⟩,Z907,(R u101 Z1895 101),Z3198⟩,⟨⟨(R u71 Z365 71),(R Z4126 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1127 u94 94),(R (R (R Z2271 u100 100) u106 106) u112 112),Z3445⟩,⟨Z546,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u121 Z2529 121),Z3710⟩,⟨(R u71 Z740 71),Z1586,Z2817,Z3895⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4031 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z961,(R u101 Z1937 101),(R Z3258 u123 123)⟩,⟨(R u65 Z431 65),(R u71 Z1169 71),(R u48 (R u42 Z2330 42) 48),Z3519⟩,⟨(R Z593 u92 92),(R Z1388 u92 92),(R Z2641 u123 123),Z3759⟩,⟨(R u48 Z773 48),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R u56 (R Z2884 u40 40) 56) u64 64),Z3914⟩⟩,⟨⟨⟨Z287,Z4054,Z287,Z287⟩,Z1023,(R u57 (R u42 Z2070 42) 57),Z3322⟩,⟨Z469,(R u84 Z1213 84),(R (R Z2376 u106 106) u112 112),Z3575⟩,⟨Z635,Z1490,(R u37 Z2716 37),Z3821⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1678 1) 37),Z3095,Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3947,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z827 1),Z1712,Z3105⟩,⟨⟨Z293,Z4063,Z293,Z293⟩,Z1041,(R u121 Z2109 121),Z3328⟩,⟨Z483,(R Z1232 u120 120),Z2382,Z3593⟩,⟨(R Z651 u69 69),(R Z1498 u94 94),(R u101 Z2738 101),Z3829⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3972,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z892 84),(R (R (R u36 Z1843 36) u40 40) u44 44),(R u121 Z3143 121)⟩,⟨⟨(R u71 Z331 71),Z4094,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1098 u30 30),Z2201,Z3424⟩,⟨Z522,(R u121 Z1276 121),(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3653⟩,⟨(R u7 Z707 7),Z1569,(R u114 Z2796 114),Z3876⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4015,(R u65 Z70 65),(R u65 Z70 65)⟩,Z928,(R u101 (R Z1904 u69 69) 101),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u1 Z389 1),Z4131,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1139 7),(R u37 Z2291 37),Z3471⟩,⟨(R (R Z569 u28 28) u44 44),Z1341,(R (R u114 Z2589 114) u122 122),Z3718⟩,⟨(R u71 Z749 71),Z1592,Z2847,Z3902⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4037,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z1002 84),Z1958,Z3291⟩,⟨(R u42 Z450 42),Z1177,(R u48 (R u42 Z2340 42) 48),Z3531⟩,⟨Z599,(R Z1393 u123 123),Z2647,Z3764⟩,⟨(R u48 Z778 48),Z1641,(R u57 Z2926 57),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3955,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z843 65),(R (R Z1760 u100 100) u106 106),(R u57 Z3112 57)⟩,⟨⟨(R u7 Z304 7),Z4068,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1056,(R (R (R u42 Z2138 42) u44 44) u58 58),Z3337⟩,⟨Z493,(R u57 Z1244 57),(R u48 Z2389 48),Z3610⟩,⟨(R Z678 u30 30),Z1555,Z2748,Z3833⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3979,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u114 Z899 114),(R u37 Z1883 37),Z3158⟩,⟨⟨(R u7 Z335 7),Z4100,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1106,(R Z2217 u123 123),Z3432⟩,⟨Z529,Z1282,(R u57 Z2503 57),Z3660⟩,⟨(R u7 Z719 7),Z1579,(R Z2803 u120 120),Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4019,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z940 u20 20),(R u37 Z1912 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u65 Z418 65),Z4146,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1148 7),(R u101 Z2307 101),Z3491⟩,⟨Z576,(R (R Z1365 u28 28) u59 59),Z2594,Z3724⟩,⟨Z761,Z1598,(R Z2856 u120 120),Z3906⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4045,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1012 84),(R u101 (R u71 Z1988 71) 101),(R (R Z3311 u112 112) u120 120)⟩,⟨(R u42 Z455 42),(R u56 Z1191 56),(R u48 Z2344 48),Z3564⟩,⟨(R Z620 u5 5),(R Z1469 u30 30),(R u84 Z2682 84),Z3787⟩,⟨Z790,(R (R Z1655 u92 92) u94 94),(R u121 Z2939 121),(R Z3934 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3961,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z853 65),(R Z1813 u100 100),(R u57 Z3123 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4076 u60 60),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1067,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3373⟩,⟨Z500,(R u57 Z1251 57),Z2421,Z3616⟩,⟨Z696,Z1559,Z2762,Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4002,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u84 Z904 84),(R u101 Z1890 101),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u7 Z342 7),Z4117,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1121,(R Z2222 u123 123),Z3437⟩,⟨Z540,(R (R Z1312 u28 28) u58 58),(R u121 (R u114 Z2519 114) 121),Z3670⟩,⟨(R u71 Z733 71),Z1583,(R u56 Z2811 56),Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4024,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z948 84),(R u101 Z1933 101),Z3239⟩,⟨⟨(R u65 Z427 65),(R Z4165 u60 60),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1163 71),(R u101 Z2320 101),Z3501⟩,⟨Z585,Z1379,(R Z2618 u59 59),Z3756⟩,⟨Z770,Z1606,(R (R u56 (R Z2880 u40 40) 56) u64 64),Z3910⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4050,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R u84 Z1020 84) u92 92),(R (R (R Z2058 u100 100) u112 112) u120 120),Z3317⟩,⟨(R u42 Z460 42),(R u56 Z1202 56),Z2349,Z3570⟩,⟨Z628,Z1485,(R u37 Z2710 37),Z3803⟩,⟨Z801,(R u37 (R u1 Z1666 1) 37),(R u121 Z2943 121),Z3938⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3965,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z881,(R u36 Z1828 36),(R u121 Z3136 121)⟩,⟨⟨(R u71 Z322 71),Z4084,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1076,(R (R Z2194 u44 44) u59 59),Z3386⟩,⟨Z514,(R u121 Z1268 121),(R u48 Z2439 48),Z3620⟩,⟨(R Z702 u94 94),Z1564,Z2773,Z3870⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4007,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u114 Z908 114),(R u101 Z1896 101),(R Z3205 u122 122)⟩,⟨⟨(R u71 Z366 71),(R Z4127 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1128 u94 94),(R (R (R Z2275 u100 100) u106 106) u112 112),Z3446⟩,⟨Z547,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u121 Z2532 121),Z3712⟩,⟨(R u71 Z742 71),Z1588,Z2824,Z3896⟩⟩,⟨⟨⟨Z141,Z4032,Z141,Z141⟩,Z969,(R u101 Z1938 101),(R Z3259 u123 123)⟩,⟨Z436,(R u71 Z1171 71),(R u48 Z2332 48),Z3521⟩,⟨(R Z595 u92 92),(R (R Z1389 u92 92) u123 123),(R Z2642 u123 123),Z3760⟩,⟨(R u48 Z774 48),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R u56 (R Z2885 u40 40) 56) u64 64),Z3918⟩⟩,⟨⟨⟨Z288,Z4055,Z288,Z288⟩,Z1025,(R u57 (R u42 Z2074 42) 57),Z3323⟩,⟨Z472,(R u84 Z1219 84),(R (R Z2377 u106 106) u112 112),Z3578⟩,⟨Z641,(R Z1494 u94 94),(R u37 Z2719 37),Z3823⟩,⟨(R u1 Z817 1),(R u101 (R u65 Z1692 65) 101),(R (R (R Z3100 u92 92) u122 122) u123 123),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3949,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u1 Z830 1),(R u42 (R u36 Z1723 36) 42),(R u57 Z3106 57)⟩,⟨⟨(R Z295 u69 69),Z4064,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1049 u5 5),(R Z2112 u106 106),Z3331⟩,⟨(R Z488 u106 106),Z1235,(R u48 Z2383 48),Z3595⟩,⟨Z652,Z1499,(R u101 Z2740 101),Z3830⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3975,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u114 (R u84 Z894 84) 114),(R (R (R u36 Z1844 36) u40 40) u44 44),(R u121 Z3144 121)⟩,⟨⟨(R u71 Z332 71),(R Z4097 u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1099,Z2203,Z3425⟩,⟨Z523,(R u121 Z1277 121),(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3654⟩,⟨(R u7 Z710 7),Z1571,(R u114 Z2797 114),Z3877⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4016,(R u65 Z71 65),(R u65 Z71 65)⟩,Z932,Z1905,Z3211⟩,⟨⟨(R u1 Z396 1),Z4142,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1141 7),(R u37 Z2294 37),Z3477⟩,⟨(R (R Z570 u28 28) u44 44),Z1358,(R (R u114 Z2591 114) u122 122),Z3719⟩,⟨(R u71 Z751 71),Z1594,Z2850,Z3903⟩⟩,⟨⟨⟨Z178,Z4039,Z178,Z178⟩,(R u84 Z1003 84),(R u37 (R u7 Z1971 7) 37),Z3294⟩,⟨Z452,Z1182,(R u48 (R u42 Z2341 42) 48),Z3534⟩,⟨Z602,Z1447,(R u56 (R u36 Z2653 36) 56),Z3769⟩,⟨Z779,Z1642,(R u57 Z2927 57),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3957 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z845 65),Z1765,(R u57 Z3116 57)⟩,⟨⟨(R u7 Z305 7),Z4069,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1058,(R (R (R u42 Z2140 42) u44 44) u58 58),Z3339⟩,⟨Z496,(R u57 Z1245 57),(R u48 Z2392 48),Z3613⟩,⟨Z679,Z1556,Z2753,Z3835⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3999,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z901 84),(R u37 Z1885 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u7 Z336 7),Z4101,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1108,(R Z2219 u123 123),Z3433⟩,⟨Z531,Z1288,(R u57 Z2506 57),Z3663⟩,⟨(R u7 Z722 7),Z1580,Z2806,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4020,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z944 84),(R u37 Z1913 37),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u65 Z421 65),(R Z4159 u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1149 7),(R u101 Z2310 101),Z3495⟩,⟨Z577,(R (R Z1366 u28 28) u59 59),Z2613,Z3733⟩,⟨(R u48 Z762 48),Z1603,(R Z2857 u120 120),Z3907⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4047 u60 60),(R Z189 u100 100),(R Z189 u100 100)⟩,(R (R u84 Z1017 84) u92 92),(R u101 (R u71 Z1997 71) 101),(R (R Z3314 u112 112) u120 120)⟩,⟨(R u42 Z456 42),Z1196,(R u48 Z2345 48),Z3566⟩,⟨(R Z621 u5 5),(R Z1470 u30 30),(R u114 (R u84 Z2688 84) 114),Z3789⟩,⟨Z795,(R Z1657 u92 92),(R u121 Z2940 121),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3962,(R u65 Z31 65),(R u65 Z31 65)⟩,Z859,(R Z1814 u100 100),(R u57 Z3124 57)⟩,⟨⟨(R u71 Z319 71),Z4077,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1072 u69 69),Z2170,Z3382⟩,⟨Z503,(R u57 Z1253 57),Z2427,Z3617⟩,⟨(R Z699 u94 94),Z1560,(R u56 Z2767 56),Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4003,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u114 (R u84 Z905 84) 114),(R u101 Z1891 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z361 71),Z4122,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1123 u94 94),Z2259,Z3439⟩,⟨Z541,(R (R Z1313 u30 30) u58 58),(R u121 (R u114 Z2523 114) 121),Z3707⟩,⟨(R u71 Z736 71),Z1584,(R u56 Z2813 56),Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4026,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z950 84),(R u101 Z1934 101),Z3246⟩,⟨⟨(R u65 Z428 65),(R Z4166 u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1165 71),Z2325,Z3503⟩,⟨Z587,Z1381,(R Z2620 u59 59),Z3757⟩,⟨(R u48 Z771 48),Z1614,(R (R u56 Z2881 56) u64 64),Z3912⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4051,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R u84 Z1021 84) u92 92),Z2064,Z3319⟩,⟨Z461,(R Z1203 u20 20),Z2365,Z3572⟩,⟨Z631,Z1487,(R u37 Z2712 37),Z3805⟩,⟨(R Z808 u112 112),(R u37 (R u1 Z1672 1) 37),(R u121 Z2944 121),Z3939⟩⟩⟩,⟨⟨⟨⟨Z35,Z3966,Z35,Z35⟩,(R (R Z887 u20 20) u50 50),(R u36 Z1834 36),(R u121 Z3137 121)⟩,⟨⟨(R u71 Z327 71),Z4087,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1080,(R (R Z2195 u44 44) u59 59),Z3388⟩,⟨Z515,(R u121 Z1270 121),(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3645⟩,⟨(R Z703 u94 94),Z1565,(R u114 Z2784 114),Z3873⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4009,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u114 Z909 114),(R u101 Z1898 101),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R u71 Z368 71),Z4128,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1132 7),Z2276,Z3452⟩,⟨Z548,(R (R Z1338 u92 92) u122 122),(R u114 Z2568 114),Z3713⟩,⟨(R u71 Z745 71),Z1589,Z2832,Z3897⟩⟩,⟨⟨⟨Z152,Z4033,Z152,Z152⟩,(R u84 Z997 84),(R u101 Z1939 101),(R Z3260 u123 123)⟩,⟨Z440,(R u71 Z1172 71),(R u48 Z2333 48),Z3527⟩,⟨(R Z596 u92 92),(R (R Z1390 u92 92) u123 123),(R Z2644 u123 123),Z3761⟩,⟨Z775,(R (R Z1630 u30 30) u64 64),(R u57 Z2923 57),Z3919⟩⟩,⟨⟨⟨Z289,Z4057,Z289,Z289⟩,Z1028,(R u57 Z2076 57),Z3324⟩,⟨Z477,(R u84 Z1220 84),(R (R Z2378 u106 106) u112 112),Z3579⟩,⟨Z644,(R Z1495 u94 94),Z2722,Z3826⟩,⟨(R u1 Z821 1),(R u101 (R u65 Z1698 65) 101),(R (R (R Z3101 u92 92) u122 122) u123 123),Z3944⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2487461 ok2487461)
