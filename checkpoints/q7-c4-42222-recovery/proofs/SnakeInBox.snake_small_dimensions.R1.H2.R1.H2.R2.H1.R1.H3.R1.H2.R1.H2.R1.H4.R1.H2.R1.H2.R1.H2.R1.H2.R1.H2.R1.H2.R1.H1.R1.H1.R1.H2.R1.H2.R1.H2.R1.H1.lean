import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 105564659515436) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894275589) (lf 936859236700815496) (lf 1007699)) (node (node (lf 95118293082253) (lf 15302418532) (lf 95118293082253) (lf 95118293082253)) (lf 32438747488291) (lf 121510330671253) (lf 3326223)) (node (lf 6641530511650192507012) (lf 169328347856916) (lf 139103322218701) (lf 3490121)) (node (lf 1302559) (lf 140200686117039) (lf 7047274537) (lf 12080021511))) (node (node (node (lf 2483200005) (lf 123157382692916) (lf 2483200005) (lf 2483200005)) (lf 8412490009117514285188) (lf 6241755149) (lf 13798705064517816729654)) (node (node (lf 9731940489) (lf 16912449615) (lf 9731940489) (lf 9731940489)) (lf 7449468967) (lf 53332287348821) (lf 3440925)) (node (lf 118209782161559) (lf 105015642841255) (lf 123709823778976) (lf 3359067)) (node (lf 53328528793629) (lf 680003) (lf 128108608430249) (lf 1106040))) (node (node (node (lf 1237127) (lf 138550679928886) (lf 1237127) (lf 1237127)) (lf 127005338443943) (lf 1712209) (lf 8389599297)) (node (node (lf 10403111059) (lf 125359358771296) (lf 10403111059) (lf 10403111059)) (lf 3288670225) (lf 66526963769417) (lf 3522857)) (node (lf 88520954929289) (lf 12953542813) (lf 13134568226422339960868) (lf 3506535)) (node (lf 123708011454621) (lf 97926681115943859833552900) (lf 8389501005) (lf 138548666662936))) (node (node (node (lf 110512261111941) (lf 109964048269376) (lf 110512261111941) (lf 110512261111941)) (lf 97318121824393) (lf 14698586323) (lf 3416479)) (node (lf 46731190509573) (lf 3959873587) (lf 51133398294557) (lf 3522871)) (node (lf 120407060603027) (lf 864793395117523100) (lf 108203214782563847118569510) (lf 3449251)) (node (lf 1351717) (lf 98530627489893313900199942) (lf 61030076833839) (lf 138548935098396)))) (node (node (node (node (lf 1597573) (lf 11543707692) (lf 1597573) (lf 1597573)) (lf 125905692565667) (lf 1044949476249731208) (lf 679987)) (node (node (lf 385041) (lf 16913031292) (lf 385041) (lf 385041)) (lf 95669055742114) (lf 990909030104334484) (lf 3211543)) (node (lf 30238247673875) (lf 12148170917) (lf 139103053717661) (lf 3293515)) (node (lf 4228112411) (lf 140200551866543) (lf 8121032805) (lf 12885426183))) (node (node (node (lf 10000343173) (lf 17047126068) (lf 10000343173) (lf 10000343173)) (lf 25841275035683) (lf 14832738501) (lf 8255266875)) (node (node (lf 14026940553) (lf 117661971955796) (lf 14026940553) (lf 14026940553)) (lf 12819226791) (lf 53332287348809) (lf 3277089)) (node (lf 7895918115861830975622) (lf 100617260679318) (lf 6778806307) (lf 3408225)) (node (lf 53328528777241) (lf 1728707) (lf 7181459499) (lf 85772107743256))) (node (node (node (lf 22541666164741) (lf 109963645616186) (lf 22541666164741) (lf 22541666164741)) (lf 6715398561535624495238) (lf 123709085556937) (lf 991329)) (node (node (lf 29138736029715) (lf 15301804132) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766697) (lf 1794139) (lf 3457325)) (node (lf 87971199107220) (lf 12550774941) (lf 128108474179749) (lf 3285391)) (node (lf 123708011454609) (lf 125908377215173) (lf 68726792429613) (lf 98966515908636))) (node (node (node (lf 110512261243017) (lf 117660629778496) (lf 110512261243017) (lf 110512261243017)) (lf 792726454291169416) (lf 14698569875) (lf 3514795)) (node (lf 99516071190675) (lf 12282405043) (lf 68725718556749) (lf 3350935)) (node (lf 1286173) (lf 1564735) (lf 131407143526599) (lf 3187075)) (node (lf 29140078338083) (lf 8486430125394151096454) (lf 131407076245678) (lf 102265856147496)))) (node (node (node (node (lf 1597587) (lf 102266661453876) (lf 1597587) (lf 1597587)) (lf 99517145063557) (lf 1794253) (lf 1728691)) (node (node (lf 1302663) (lf 123158724870216) (lf 1302663) (lf 1302663)) (lf 11068532859376786292772) (lf 103367511432038939215151126) (lf 3424537)) (node (lf 47832447000599) (lf 99517749035156) (lf 12913153249393756454942) (lf 3391829)) (node (lf 6375858207) (lf 7084410014100092207262) (lf 66527500738601) (lf 1105999))) (node (node (node (lf 13221666949) (lf 109963377180726) (lf 13221666949) (lf 13221666949)) (lf 56628540153895) (lf 15906480269) (lf 16980484317)) (node (node (lf 7674638256168252833928) (lf 138552693194836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1450033) (lf 48934106505241) (lf 3211559)) (node (lf 13745439023113) (lf 11585104751532957909018) (lf 15504023779) (lf 3375461)) (node (lf 123705863954589) (lf 55530505183301) (lf 8389501035) (lf 105563317338136))) (node (node (node (lf 40134926082057) (lf 123157785346106) (lf 40134926082057) (lf 40134926082057)) (lf 10920940892388331929636) (lf 941365585509941392) (lf 3162371)) (node (node (lf 46732801122323) (lf 17047535718) (lf 46732801122323) (lf 46732801122323)) (lf 864788446912544936) (lf 104576584825608357357961242) (lf 3424565)) (node (lf 1269787) (lf 12953493661) (lf 1044961022799544484) (lf 3482023)) (node (lf 6644129827) (lf 117111747289221) (lf 139104127590573) (lf 13087506460))) (node (node (node (lf 7379454317793767399558) (lf 12885884992) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1044931881915957384) (lf 46734814781461) (lf 3293449)) (node (lf 86321931657349) (lf 12550856883) (lf 105181121531399715726917660) (lf 3178821)) (node (lf 51129505521677) (lf 35738356211743) (lf 1044962122311188646) (lf 3416479)) (node (lf 24741763391493) (lf 99135754527527676485877828) (lf 893033) (lf 123156577386536)))) (node (node (node (node (lf 872488965) (lf 109963242962996) (lf 872488965) (lf 872488965)) (lf 125905692565637) (lf 5436448837) (lf 8121147447)) (node (node (lf 1140957193) (lf 17047289928) (lf 1140957193) (lf 1140957193)) (lf 3288719399) (lf 14430126230) (lf 3195163)) (node (lf 100615582834835) (lf 11437512784544503578646) (lf 15101296848) (lf 3539285)) (node (lf 12819095707) (lf 12953575585) (lf 7047028777) (lf 14362402902))) (node (node (node (lf 188423) (lf 123157516910646) (lf 188423) (lf 188423)) (lf 88859811120685952352403462) (lf 909391) (lf 2089150)) (node (node (lf 10134659219) (lf 126458199326806) (lf 10134659219) (lf 10134659219)) (lf 26941055115281) (lf 53332287332377) (lf 3408169)) (node (lf 10330573011789929414664) (lf 12819325083) (lf 59930162274341) (lf 3506533)) (node (lf 88521223381137) (lf 55531042086981) (lf 68726792478765) (lf 123155503644696))) (node (node (node (lf 84122371432581) (lf 138550948364346) (lf 84122371432581) (lf 84122371432581)) (lf 10920940892388331913224) (lf 5704933395) (lf 3252619)) (node (lf 29138736029701) (lf 3691421747) (lf 1810525) (lf 3359031)) (node (lf 50031738724379) (lf 16980123805) (lf 108203214782563847118798918) (lf 3252619)) (node (lf 12013838499) (lf 8412634141899923931268) (lf 138554371571884) (lf 123155772080156))) (node (node (node (lf 42334217805837) (lf 1597519) (lf 42334217805837) (lf 42334217805837)) (lf 32438747504683) (lf 12544182333624451366932) (lf 3211535)) (node (lf 117110136316053) (lf 12550824083) (lf 139103053766869) (lf 3211591)) (node (lf 10805813403) (lf 140200686117051) (lf 66527500755045) (lf 3539325)) (node (lf 55528088969221) (lf 114912455614601) (lf 974947) (lf 17047027752))))) (node (node (node (node (node (lf 1106053) (lf 109962706092076) (lf 1106053) (lf 1106053)) (lf 95119098552483) (lf 8560226109437932765320) (lf 1007667)) (node (node (lf 112710479093893) (lf 983107) (lf 112710479093893) (lf 112710479093893)) (lf 58827831894059) (lf 120960574963908) (lf 3358995)) (node (lf 7822230220957683957892) (lf 1387137825643986964) (lf 123709890863261) (lf 3162443)) (node (lf 2214846487) (lf 140200686117023) (lf 66527500755017) (lf 12080701492))) (node (node (node (lf 4630683653) (lf 125356405981236) (lf 4630683653) (lf 4630683653)) (lf 8412526040113556504708) (lf 14027432133) (lf 8121147481)) (node (node (lf 11879456909) (lf 16913129596) (lf 11879456909) (lf 11879456909)) (lf 11879702699) (lf 48934106603593) (lf 3490077)) (node (lf 118209782145171) (lf 105015642742935) (lf 1859683) (lf 3244381)) (node (lf 35736342749209) (lf 811075) (lf 128108474212521) (lf 16912449543))) (node (node (node (lf 1368199) (lf 17047142454) (lf 1368199) (lf 1368199)) (lf 127005875314855) (lf 5436448841) (lf 1024097)) (node (node (lf 12013723795) (lf 15033368672) (lf 12013723795) (lf 12013723795)) (lf 97318524526761) (lf 53332287234073) (lf 3309867)) (node (lf 88520954912905) (lf 16980123835) (lf 130307497681093) (lf 3539303)) (node (lf 106113677861009) (lf 117111747322053) (lf 8389500973) (lf 17046896664))) (node (node (node (lf 92919001391241) (lf 12885549120) (lf 92919001391241) (lf 92919001391241)) (lf 97318121808009) (lf 14295916691) (lf 3449251)) (node (lf 46732801187861) (lf 3691405331) (lf 68725718605853) (lf 3359035)) (node (lf 837756402579759250) (lf 1135012671697289372) (lf 131407277777095) (lf 3473785)) (node (lf 24741763391523) (lf 98531217785703672605851654) (lf 13503516619794991923246) (lf 17046929436)))) (node (node (node (node (lf 1204359) (lf 138550008840236) (lf 1204359) (lf 1204359)) (lf 125906229436579) (lf 876635) (lf 13651140118577370775602)) (node (node (lf 9961593105864873607174) (lf 2080963) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102266259734699) (lf 120960574849172) (lf 3277079)) (node (lf 47830433718291) (lf 12148170901) (lf 8265136760400524181660) (lf 3342667)) (node (lf 6375596059) (lf 140200551866527) (lf 7047258185) (lf 12886007872))) (node (node (node (lf 11074084997) (lf 102266795671606) (lf 11074084997) (lf 11074084997)) (lf 30239321546787) (lf 15906480325) (lf 8255135803)) (node (node (lf 11879587985) (lf 123159530176596) (lf 11879587985) (lf 11879587985)) (lf 16040452263) (lf 66526963769431) (lf 3359011)) (node (lf 7896026205551489900678) (lf 104465886920854) (lf 7181492323) (lf 3490145)) (node (lf 35736342700049) (lf 1859779) (lf 109412288176133265261609002) (lf 92369177608216))) (node (node (node (lf 40134925950981) (lf 13893058618) (lf 40134925950981) (lf 40134925950981)) (lf 8486285992611741450374) (lf 123709085556881) (lf 991297)) (node (node (lf 46730922074131) (lf 138553766936676) (lf 46730922074131) (lf 46730922074131)) (lf 97318390276241) (lf 6376104027) (lf 3522861)) (node (lf 84122707067016) (lf 16980074669) (lf 1062977070778040516) (lf 3342703)) (node (lf 7084274890716363292816) (lf 117111478853765) (lf 59930162339885) (lf 100066027552796))) (node (node (node (lf 6198790635083801870468) (lf 123158187999296) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1044931881915957412) (lf 8043744303020015894674) (lf 3547567)) (node (lf 117108257235091) (lf 12550840499) (lf 51132995575837) (lf 3408193)) (node (lf 18143888236557) (lf 35738356244527) (lf 131407143297191) (lf 3219847)) (node (lf 55528357404707) (lf 8486466157489704943750) (lf 139654017433774) (lf 105564391079976)))) (node (node (node (node (lf 1597603) (lf 105565196386356) (lf 1597603) (lf 1597603)) (lf 125906229469349) (lf 1794243) (lf 15168323762)) (node (node (lf 1433759) (lf 125357748158536) (lf 1433759) (lf 1433759)) (lf 11068532859376786243596) (lf 103367511405016791359471638) (lf 3473689)) (node (lf 47832446984211) (lf 1499191) (lf 12913148743045081579550) (lf 3424597)) (node (lf 10805829783) (lf 1581121) (lf 57731139051561) (lf 1695879))) (node (node (node (lf 13221798021) (lf 13893025846) (lf 13221798021) (lf 13221798021)) (lf 30239724199971) (lf 663631) (lf 16980476124)) (node (node (lf 1204243) (lf 17047388244) (lf 1204243) (lf 1204243)) (lf 26941189365801) (lf 66526426882073) (lf 3227943)) (node (lf 48930482233353) (lf 11585104749883086422042) (lf 15369789603) (lf 3391845)) (node (lf 106113677910169) (lf 55531042054213) (lf 7315742765) (lf 13087473688))) (node (node (node (lf 79790579942186610048679940) (lf 125356808634426) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 89464347790445215167578120) (lf 1728595) (lf 3187075)) (node (node (lf 15944596496389) (lf 16912449656) (lf 15944596496389) (lf 15944596496389)) (lf 797232803100295312) (lf 14832853203) (lf 3473717)) (node (lf 32437673631771) (lf 16980123829) (lf 1062975421309026468) (lf 3359091)) (node (lf 87650737709102135901454371) (lf 125908377182341) (lf 130307497500845) (lf 109961632350236))) (node (node (node (lf 1155085) (lf 138551351017536) (lf 1155085) (lf 1155085)) (lf 1044931881915941000) (lf 51133264076821) (lf 3178765)) (node (lf 117108525703317) (lf 12282388643) (lf 123709890978005) (lf 3195205)) (node (lf 51129237020685) (lf 34638576148527) (lf 1071983720075411622) (lf 3441021)) (node (lf 55528357437477) (lf 99135754527523827993837576) (lf 892977) (lf 125355600674856)))) (node (node (node (node (lf 2483101701) (lf 13893009460) (lf 2483101701) (lf 2483101701)) (lf 125906229436549) (lf 6241755205) (lf 7986798679)) (node (node (lf 2214731785) (lf 14228774996) (lf 2214731785) (lf 2214731785)) (lf 7449485359) (lf 118211594469526) (lf 3244315)) (node (lf 118207768879251) (lf 11437512780695877238806) (lf 15101296800) (lf 3359063)) (node (lf 12819095703) (lf 106115624206496) (lf 66527500509225) (lf 15033491552))) (node (node (node (lf 319495) (lf 125356540198966) (lf 319495) (lf 319495)) (lf 100616656707747) (lf 1712335) (lf 17114710206)) (node (node (lf 10403094675) (lf 14362280022) (lf 10403094675) (lf 10403094675)) (lf 3288703017) (lf 66526426865737) (lf 3424553)) (node (lf 10330573015638421454856) (lf 855786745484361882) (lf 13134568226422340206660) (lf 3539301)) (node (lf 106113677893785) (lf 55531042021381) (lf 8389501029) (lf 125354526933016))) (node (node (node (lf 92918464454789) (lf 17047175226) (lf 92918464454789) (lf 92918464454789)) (lf 97318121824421) (lf 6107619411) (lf 3326211)) (node (lf 46730922074117) (lf 3959857203) (lf 53332555817045) (lf 3408183)) (node (lf 50031738740763) (lf 16980025517) (lf 108203214782563847118798886) (lf 3375481)) (node (lf 15235063971) (lf 8412670172895966150788) (lf 1957999) (lf 125354795368476))) (node (node (node (lf 9887797112474236461060) (lf 14228676692) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 58827026571307) (lf 12544200348022960848916) (lf 3244303)) (node (lf 117108525670533) (lf 6863008549520194945170) (lf 123709890928845) (lf 3227975)) (node (lf 10805813397) (lf 106115691372719) (lf 57731273498697) (lf 3383707)) (node (lf 29140078338053) (lf 128107132035269) (lf 974931) (lf 98967589650476))))) (node (node (node (node (node (lf 1204357) (lf 116559775957036) (lf 1204357) (lf 1204357)) (lf 99517145063587) (lf 1044945627757707400) (lf 811091)) (node (node (lf 918828892453707908) (lf 1597560) (lf 918828892453707908) (lf 918828892453707908)) (lf 58827831861283) (lf 120960574963860) (lf 3490067)) (node (lf 1237015) (lf 1387137825643986964) (lf 139103322218653) (lf 3195211)) (node (lf 4228128799) (lf 105015911309487) (lf 66527500754985) (lf 12214919222))) (node (node (node (lf 4630814725) (lf 12080578612) (lf 4630814725) (lf 4630814725)) (lf 8412526040113757855876) (lf 14832771277) (lf 1693419988264484952)) (node (node (lf 10805715081) (lf 2080847) (lf 10805715081) (lf 10805715081)) (lf 12819243183) (lf 66526426882133) (lf 3522845)) (node (lf 118209782210711) (lf 104465887019174) (lf 6913040483) (lf 3211615)) (node (lf 18143888220177) (lf 1614019) (lf 128108541542600) (lf 16912539772))) (node (node (node (lf 1630343) (lf 105565599039546) (lf 1630343) (lf 1630343)) (lf 127005875298467) (lf 6510223433) (lf 1024065)) (node (node (lf 12013756563) (lf 138553498501216) (lf 12013756563) (lf 12013756563)) (lf 106114751783085) (lf 66526963769369) (lf 3391789)) (node (lf 720660063086346376) (lf 12550840477) (lf 130307497681061) (lf 3441003)) (node (lf 123705863905425) (lf 125907840344261) (lf 7315497005) (lf 92369446043676))) (node (node (node (lf 110511187435657) (lf 13893107776) (lf 110511187435657) (lf 110511187435657)) (lf 128104984289445) (lf 14698602707) (lf 3482023)) (node (lf 46732801122309) (lf 3959840803) (lf 53332555767837) (lf 3391803)) (node (lf 981871590655615122) (lf 1135009372759752860) (lf 131407277777063) (lf 3506553)) (node (lf 29139809902627) (lf 127008023060679) (lf 140203773452463) (lf 98967321215016)))) (node (node (node (node (lf 1335431) (lf 17047060524) (lf 1335431) (lf 1335431)) (lf 95119098552453) (lf 12175328519692063703106) (lf 1859795)) (node (node (lf 1302673) (lf 116561655005256) (lf 1302673) (lf 1302673)) (lf 1417261) (lf 1761367) (lf 3375385)) (node (lf 30238650343447) (lf 99517816152213) (lf 9298154428528259072156) (lf 3211601)) (node (lf 4228112407) (lf 140200551833775) (lf 7047258153) (lf 1597575))) (node (node (node (lf 13221568645) (lf 105565330604086) (lf 13221568645) (lf 13221568645)) (lf 56627600613411) (lf 13758931085) (lf 2072701)) (node (node (lf 14027071633) (lf 125358553464916) (lf 14027071633) (lf 14027071633)) (lf 16040583343) (lf 53332287348761) (lf 3457315)) (node (lf 7896026205551422750854) (lf 855784546461073558) (lf 6913024035) (lf 3514795)) (node (lf 87046201075363972919820304) (lf 1613893) (lf 1941613) (lf 100065759117336))) (node (node (node (lf 22541666230281) (lf 116560715481146) (lf 22541666230281) (lf 22541666230281)) (lf 1384489) (lf 123709085524113) (lf 8120967233)) (node (node (lf 29139004465171) (lf 17047519332) (lf 29139004465171) (lf 29139004465171)) (lf 106114751766673) (lf 6241869851) (lf 3375413)) (node (lf 87971199107208) (lf 16980074653) (lf 1062977070778040484) (lf 3441009)) (node (lf 2617548835) (lf 125907571875973) (lf 68726792233005) (lf 102265050841116))) (node (node (node (lf 7379382255801213173892) (lf 125357211287616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560081976655523119240) (lf 1744981) (lf 3178761)) (node (lf 117108525670547) (lf 12148170915) (lf 68725718556701) (lf 3440961)) (node (lf 51129237069837) (lf 35738356244511) (lf 1071984270166999238) (lf 3375485)) (node (lf 55528894275619) (lf 1646665) (lf 909393) (lf 109962437656616)))) (node (node (node (node (lf 873787397950718084) (lf 12080144436) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905424130181) (lf 119860593524930) (lf 8121147495)) (node (node (lf 927837191354318982) (lf 13422755912) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906250925) (lf 103367511432038939215052822) (lf 3490073)) (node (lf 47832447049751) (lf 11437260579116744491030) (lf 1843297) (lf 3473749)) (node (lf 12819112095) (lf 1441187619047604256) (lf 8121032777) (lf 14228185172))) (node (node (node (lf 7231862348606289805445) (lf 116560447045686) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88858040197222780681601030) (lf 647239) (lf 2089198)) (node (node (lf 1812127763) (lf 123159664394326) (lf 1812127763) (lf 1812127763)) (lf 3288719401) (lf 53332287332425) (lf 3309863)) (node (lf 10330320810210796666888) (lf 12819325107) (lf 15504007331) (lf 3424613)) (node (lf 123705863954585) (lf 46734143692805) (lf 68726792478821) (lf 109961363914776))) (node (node (node (lf 79791760533807327459983364) (lf 126456320278586) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10920940888539839889416) (lf 5839167571) (lf 3195139)) (node (node (lf 29139004497941) (lf 2080888) (lf 29139004497941) (lf 29139004497941)) (lf 864788446778294416) (lf 14698569883) (lf 3506485)) (node (lf 32437539397651) (lf 12953428125) (lf 1062977070777794724) (lf 3539315)) (node (lf 11208532131) (lf 8412670172896167502018) (lf 139104127393965) (lf 13892812828))) (node (node (node (lf 24740957921293) (lf 17047224384) (lf 24740957921293) (lf 24740957921293)) (lf 1400875) (lf 12544200349672429731908) (lf 3244301)) (node (lf 99516071190661) (lf 12282388627) (lf 139103322218715) (lf 3227973)) (node (lf 10478164982626875818004) (lf 34638576148511) (lf 1908841) (lf 3473789)) (node (lf 29139809902597) (lf 99135754527527676485877768) (lf 13577299093589848621104) (lf 11275272232)))) (node (node (node (node (lf 4630585349) (lf 116560312827956) (lf 4630585349) (lf 4630585349)) (lf 6641602578041397330052) (lf 7315497029) (lf 7986798647)) (node (node (lf 5435957257) (lf 983119) (lf 5435957257) (lf 5435957257)) (lf 3154468903) (lf 14430027926) (lf 3277083)) (node (lf 100615985504407) (lf 11437512784544503480342) (lf 123709823778976) (lf 3490135)) (node (lf 1318945) (lf 565315) (lf 128108608659657) (lf 15301927012))) (node (node (node (lf 581639) (lf 126456051843126) (lf 581639) (lf 581639)) (lf 127004935774371) (lf 1695943) (lf 1024121)) (node (node (lf 12013707411) (lf 138552827412566) (lf 12013707411) (lf 12013707411)) (lf 4362477613) (lf 48933972287513) (lf 3457321)) (node (lf 10330573015638421438472) (lf 12953542837) (lf 13134568226422340206628) (lf 3359079)) (node (lf 123705863938201) (lf 97926090784102505085681668) (lf 7315693645) (lf 126454038577176))) (node (node (node (lf 92919001325701) (lf 12885450816) (lf 92919001325701) (lf 92919001325701)) (lf 92919941079177) (lf 5839151123) (lf 3350935)) (node (lf 46732801155093) (lf 3557187619) (lf 53332555816989) (lf 3424567)) (node (lf 10404368998033204142098) (lf 16980025501) (lf 108202919607636519910162470) (lf 3408249)) (node (lf 12013854883) (lf 1630279) (lf 7449960551) (lf 126454307012636))) (node (node (node (lf 9887797121270329483268) (lf 14362894422) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 32438613270563) (lf 12544200349672429617172) (lf 3260687)) (node (lf 117110136348821) (lf 1482805) (lf 139103322218709) (lf 3342663)) (node (lf 14832345237) (lf 106115691372703) (lf 57731273498665) (lf 10201653272)) (node (lf 55528894341157) (lf 114912455598217) (lf 974899) (lf 100067101294636))))) (node (node (node (node (node (lf 1335429) (lf 123156845821996) (lf 1335429) (lf 1335429)) (lf 125905424130211) (lf 1044949476249747592) (lf 811059)) (node (node (lf 139271) (lf 16912449603) (lf 139271) (lf 139271)) (lf 10994736874783114616866) (lf 117112082825364) (lf 3522835)) (node (lf 17044108140563) (lf 169328347742228) (lf 139103053717709) (lf 3244363)) (node (lf 2080595991) (lf 140200551866551) (lf 57731273269289) (lf 12483354682))) (node (node (node (lf 78582687194285503361908741) (lf 138550545711156) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1368103) (lf 15906513101) (lf 8389615675)) (node (node (lf 11879456905) (lf 2080975) (lf 11879456905) (lf 11879456905)) (lf 16040468655) (lf 48934106603545) (lf 3244321)) (node (lf 6715326495144419672198) (lf 104465887019158) (lf 7181475939) (lf 3318163)) (node (lf 35736342732825) (lf 1630403) (lf 128108407095464) (lf 2080903))) (node (node (node (lf 1122313) (lf 13087752250) (lf 1122313) (lf 1122313)) (lf 127005875364007) (lf 101553310987325458780586000) (lf 8389402689)) (node (node (lf 1220629) (lf 17047486560) (lf 1220629) (lf 1220629)) (lf 106114751783081) (lf 66526426767385) (lf 3440941)) (node (lf 720660063086346376) (lf 16980074677) (lf 130307766132933) (lf 3211631)) (node (lf 123708011454617) (lf 112713432342661) (lf 68726792429645) (lf 94568469331996))) (node (node (node (lf 110512261177481) (lf 116561118134336) (lf 110512261177481) (lf 110512261177481)) (lf 128104447385737) (lf 14430134419) (lf 3490053)) (node (lf 86321931657363) (lf 3959840787) (lf 68725987057693) (lf 3440955)) (node (lf 981886983952621714) (lf 1135012671294636188) (lf 128108608413863) (lf 3539321)) (node (lf 55528088969251) (lf 7896134315035445444742) (lf 139654017630414) (lf 100066832859176)))) (node (node (node (node (lf 1335443) (lf 100067638165556) (lf 1335443) (lf 1335443)) (lf 125905692598437) (lf 1679555) (lf 1859763)) (node (node (lf 1433745) (lf 117661166649416) (lf 1433745) (lf 1433745)) (lf 11068262641749675245580) (lf 103367511432038939215151174) (lf 3408153)) (node (lf 47830836387863) (lf 12148056213) (lf 52232909938719) (lf 3375445)) (node (lf 6375596055) (lf 140200551833759) (lf 66527500738633) (lf 13422878792))) (node (node (node (lf 11074183301) (lf 13087719478) (lf 11074183301) (lf 11074183301)) (lf 30239724216359) (lf 15906611405) (lf 1711436586065690716)) (node (node (lf 14027202705) (lf 14228062292) (lf 14027202705) (lf 14027202705)) (lf 8781505959783715651750) (lf 66526426882121) (lf 3162407)) (node (lf 1253401) (lf 11585104751532957909034) (lf 106993846205060452603936802) (lf 3342691)) (node (lf 87046201075363972919787536) (lf 46734412161093) (lf 7315742821) (lf 102264782405656))) (node (node (node (lf 40134926016521) (lf 117660227125306) (lf 40134926016521) (lf 40134926016521)) (lf 22542605918217) (lf 1008921229322191048) (lf 794689)) (node (node (lf 46731190509587) (lf 15436021862) (lf 46731190509587) (lf 46731190509587)) (lf 106114751733905) (lf 6376087579) (lf 3391797)) (node (lf 87971199090824) (lf 12953493677) (lf 8707908163813707907236) (lf 3457393)) (node (lf 2886000675) (lf 125908377247941) (lf 139104127590605) (lf 105563585773596))) (node (node (node (lf 7379454313395251101828) (lf 126456722931776) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1044928033423917192) (lf 51132995624981) (lf 3211529)) (node (lf 117110136283283) (lf 12148170899) (lf 68725718491165) (lf 3547567)) (node (lf 51129505521685) (lf 35738356211759) (lf 1071984270166999206) (lf 3391869)) (node (lf 29140078370853) (lf 40136939708425) (lf 909361) (lf 116559507521576)))) (node (node (node (node (lf 1089541) (lf 13087703092) (lf 1089541) (lf 1089541)) (lf 125906229502117) (lf 1679437) (lf 8121147479)) (node (node (lf 1187857) (lf 138551887888456) (lf 1187857) (lf 1187857)) (lf 15906218149) (lf 14430126278) (lf 3522841)) (node (lf 84023517546408279781031942) (lf 11437512784544503578662) (lf 106389051217826615441096736) (lf 3490133)) (node (lf 10671579287) (lf 12953575601) (lf 8121032745) (lf 14362001415))) (node (node (node (lf 73735) (lf 117659958689846) (lf 73735) (lf 73735)) (lf 88859811084653856798556166) (lf 778319) (lf 17114710206)) (node (node (lf 82814444134824463330082835) (lf 125358687682646) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416605737) (lf 66526963769429) (lf 3326247)) (node (lf 10330573015638421454868) (lf 12819325099) (lf 1876069) (lf 3457381)) (node (lf 123708011454623) (lf 55530236715013) (lf 59930565189677) (lf 117657945423896))) (node (node (node (lf 79791760605864921497911300) (lf 12483231802) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10920940892388331929608) (lf 6107603027) (lf 3227907)) (node (node (lf 46731190542357) (lf 17047715964) (lf 46731190542357) (lf 46731190542357)) (lf 1466419) (lf 120960977617050) (lf 3522869)) (node (lf 50029725442067) (lf 16980123821) (lf 1892455) (lf 3228023)) (node (lf 11476967587) (lf 7822338331541218279556) (lf 130307430383788) (lf 116558702215196))) (node (node (node (lf 24740957888517) (lf 13423370312) (lf 24740957888517) (lf 24740957888517)) (lf 25841543503907) (lf 12544200349672429731860) (lf 3162383)) (node (lf 117108257235077) (lf 12550824099) (lf 123709890977949) (lf 3342661)) (node (lf 10478164982626875768844) (lf 106115691405495) (lf 7047274597) (lf 3506557)) (node (lf 55528894308389) (lf 114912455614661) (lf 1007735) (lf 138549740404776)))) (node (node (node (node (lf 4630618117) (lf 117659824472116) (lf 4630618117) (lf 4630618117)) (lf 8412526040113757855906) (lf 5167947789) (lf 7986667575)) (node (node (lf 3288604689) (lf 1695864) (lf 3288604689) (lf 3288604689)) (lf 4228243495) (lf 118211594469526) (lf 3375389)) (node (lf 118208171548823) (lf 93696104730988573316399126) (lf 15101198496) (lf 3539287)) (node (lf 18144022470681) (lf 581699) (lf 128108608659625) (lf 983047))) (node (node (node (lf 1122439) (lf 12214796342) (lf 1122439) (lf 1122439)) (lf 100617059377319) (lf 1958095) (lf 8389599329)) (node (node (lf 14161191059) (lf 17047404630) (lf 14161191059) (lf 14161191059)) (lf 4362477609) (lf 66526426865689) (lf 3506473)) (node (lf 88520954929301) (lf 12953542829) (lf 13134550210374361710628) (lf 3457383)) (node (lf 123705863938193) (lf 97926681079912863791333380) (lf 7315693613) (lf 10201530392))) (node (node (node (lf 110511187370117) (lf 13087801408) (lf 110511187370117) (lf 110511187370117)) (lf 128104447402149) (lf 14430150867) (lf 3391749)) (node (lf 29139004465157) (lf 3557187603) (lf 68725718605909) (lf 3506487)) (node (lf 10404369013426501148690) (lf 16979959965) (lf 108203214755541699262988326) (lf 3424633)) (node (lf 8338730055520019054755) (lf 56630687899719) (lf 7449927727) (lf 10469965852))) (node (node (node (lf 95117487743109) (lf 15033983072) (lf 95117487743109) (lf 95117487743109)) (lf 58827831877675) (lf 117112149942421) (lf 3293455)) (node (lf 117110136283269) (lf 169328347856932) (lf 123709890928797) (lf 3375433)) (node (lf 8117288054694580748428) (lf 140200686117047) (lf 8121032807) (lf 10470088732)) (node (lf 55528357404677) (lf 1044949476249747652) (lf 1007715) (lf 102266124582956))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22aa46cc3c90905 0x1eda46dc8a90956 0x224246ec4ab098a 0x223a46fc8b5095e) (w 0x12ae46f84ab0982 0x237e0df81b10129 0x1d74470c7710d9d 0x23963b8875c91c7)) (q (w 0x18ca473c6630da1 0x1d6438348e989fa 0x23ae000840d0cae 0x23b6046808f0721) (w 0x23be27a85010829 0xd82478c7710e21 0xc02479c37f070e 0x119424f48f585b2))) (q (q (w 0x23e63a8873691ef 0x23f629e88fb8da6 0x432bc6590cad 0x1f40aa86750cb3) (w 0x19e203ec17702ea 0x404586550ed6 0x1dc0aa815311ff 0x882480c17702ea)) (q (w 0x1b62110c005001e 0x1dec39e49038ef6 0x184a482c7310e7b 0x240c3ad490788d2) (w 0x1dbe3b8876e9213 0x1c5a485c2db0601 0x239c3b9490d8cd2 0x24463178301121f)))) (q (q (q (w 0x7dc17f491385b6 0x18943358766922b 0x72404a49178dae 0x7f417f4919836e) (w 0x24760f782fe9237 0x1976045865d0d01 0x15c33b87690cd9 0x1d4c30546818116)) (q (w 0x247e0e280948ea7 0x248607584630909 0x18e2491c90d0da9 0x1dc4347492586fe) (w 0x1b3e09c868f8d9e 0x1b5a493c45f092d 0x12cc44746d78cd6 0x1b763b086dc911f))) (q (q (w 0x15ba494c45f0931 0x184a495c5310b3e 0x1d843af492d88c6 0x24be0a883308ebf) (w 0x126a370c66b0dc1 0x1cb4395493188be 0x24ce27e84848e57 0x184a49ac3690c71)) (q (w 0x66c09449378a66 0x176249cc3250652 0x1dac382493b885e 0x24f6045840d0cf2) (w 0x1b6636c877b0d19 0x24fe2d1821304dd 0x524a0c1c70299 0x1cd2423c8470f0e))))) (q (q (q (q (w 0x3ac00a47358ec2 0x21ee43d80149287 0x11e44a2c8f10eb9 0x2526075814a928f) (w 0x1b124a5c8e10dd5 0x1dac34c46c58ee2 0x25361f285708d33 0x11e24a7c4ed0c5d)) (q (w 0x254e252895188aa 0x18342998943090d 0x101421183da9287 0x11842424407880e) (w 0x255e1bc863892ab 0x9cc13881d50445 0x256e3b8873292b3 0x1cca4aec2c70129))) (q (q (w 0x1d4436448e591ca 0x1a9633586a48d93 0x9c24afc6650da5 0xca24b0c2c7047e) (w 0x2524b1c23b05e6 0xa961528965832a 0x8fc4b3c37b0655 0x1cdc3a8871492d3)) (q (w 0x25b616c831692d7 0x25be18188fb0a7d 0x25c61d283a70809 0xdfc31b4973802a) (w 0x14942bc853e92eb 0x25e616c830292ef 0x15424bdc6d70605 0x25dc436497d8792)))) (q (q (q (w 0x1d443ba497f90de 0x1c4c3b086a08eeb 0x260e482855e9303 0x126a4c2c463090d) (w 0x19943b1498787ca 0x262e31c88c69313 0x18ca4c6c24304dd 0xc9a4c7c42b0852)) (q (w 0x17442a64991871e 0x152a4cac2171327 0x1b4c18349978a62 0x14fc4ccc7370cca) (w 0x2676103826e9337 0x11e24cfc9230609 0x8fc04a49a19246 0x9c40ea82729347))) (q (q (w 0xe041c18094934b 0x26a632487d8934f 0xc9a4d5c4490a41 0x117c24249ad870e) (w 0x3cc4d8c509135f 0x26d610182689367 0x2524dbc63910e9 0x25e21c4c3890716)) (q (w 0x262a1c5c7190dae 0xc424c5c1b5032a 0x1b5418349b98426 0x1a8a38bc7170cd2) (w 0x1c1420646698cd2 0x1c16299854c8d47 0x26d24ddc3c90a95 0x1d8438949bd8592)))))) (q (q (q (q (q (w 0xaac15382708e27 0x20940fb88c8854f 0x270647d82fe937f 0x182423c49c38a7e) (w 0x271606e84bd0602 0xf9a4e3c19902c5 0x19524e4c3eb0b42 0x149429e49cb8ed6)) (q (w 0x273e16d82fe939b 0x10324e8c121130d 0x249a329c6530e06 0x12ec3e9470387ca) (w 0x24943e749d38fae 0x1f8c30c87cb0c96 0x113427e89d293ab 0x2540e4851f0a36))) (q (q (w 0x18d431c82ad0706 0x192c31e87cf0fc2 0x26a64d487d50efe 0x1f824e9c64b0f9d) (w 0x26a431249d78c7a 0x121a4d4c9d50fc6 0x81c2a649d581ee 0x276e230848293b3)) (q (w 0x125a4eec11d0129 0x113428e49df88ca 0x17941c18399012a 0x1f743e786350c72) (w 0x1f543bf857f0c96 0x1f8c4d486490fb2 0x1f643ea87d111de 0x15423eec9d70c92)))) (q (q (q (w 0x1f4a477c21507a6 0x1f4e4d487dd0b2a 0x15423eec45f0c25 0x26a629883c90b3a) (w 0x9ba4f0c4610911 0xb3c1cd49e3842a 0x1c11249e58386 0x1dec38d421f843e)) (q (w 0x1c6e06e8306844b 0xbfa4f0c4f913c1 0x161c12a49e791c6 0x65c0b245878462) (w 0x27a6309833b08c2 0x27ae2be823104a1 0x15c24f6c59f04d5 0x27be29883e50b3a))) (q (q (w 0x247a4f8c1210651 0xb41eb41b5836a 0x9bc2a685510856 0x276248fc8ef042a) (w 0x24724ecc5310b3e 0x17fc29e49f385b6 0x1dcc39b89f58c5e 0x1b4436986630cca)) (q (w 0x1b461e685508cc7 0xc5a34ac72d0d29 0x9624fbc22f06e6 0x8ec19249f983e2) (w 0x27f60a0826893f7 0x12ec4ffc5830c49 0xd5c4064a018c2a 0x281606e84789407))))) (q (q (q (q (w 0x2342503c59f0a99 0x14409e4a098c2a 0x282a506c4bd1417 0x4841934a0b8352) (w 0x28461d9847c941f 0x28424a8c3b312a1 0x181423c4a11896a 0x16fc29e4a138a7e)) (q (w 0x28462728a10942b 0x162c2a04a1781c6 0x48424d4a198766 0x2876292853a9437) (w 0x1a4a50fc95b0d71 0x4f4349c6bd0ea2 0x288615f805104b2 0x1c4638887331425))) (q (q (w 0x210a383c7070819 0x48c19447338c32 0x14fc4b584789447 0x1d7431285f90bf6) (w 0x154a330c7110cc2 0x1d8435d4711885a 0x18944a284768d77 0xc92512c61708aa)) (q (w 0xa8c1454a278486 0x199633286bc8547 0x18924c4c9890d79 0x23ec18249e793ce) (w 0x28ae347813c9453 0x1a5a33cc6790115 0x1d84348466b8cd6 0x1a5e2618a0a8d23)))) (q (q (q (w 0x25239bc7750e6d 0x157a162c2cd058a 0x187c18c42cd87be 0x8ec49c47618222) (w 0x282e11382568eeb 0x127a35ec95f0d79 0x182423b495f820a 0x2872517c303145b)) (q (w 0x42447f4a1d8766 0xb6417f4a31821a 0x28d630084769467 0x14f251bc0690809) (w 0x180c303862f0e6e 0xc4430884869473 0x28f60ca83269477 0x259251fc2890675))) (q (q (w 0x259619483270552 0xc02520c4f909ad 0x14242424a4381aa 0x291e16c831a948b) (w 0x292609e868f0601 0x15f44f58a1f0a79 0x163412c4a1f8a4a 0x3745244a4b83ee)) (q (w 0x1a3c09a4a4d8972 0x1c2c20641358602 0x293e06a8a488e17 0x2946180892308ed) (w 0x294014814300d5 0x294e29a86128287 0x4e24a2c94508e9 0x1d6437a4a558222))))))) (q (q (q (q (q (q (w 0x1da432880008deb 0x295e16d83048ca3 0x198252cc06704e1 0xe1c31c4a5b8976) (w 0x17f42fd8a5094bb 0x278e03089e294bf 0x15ba530c2430655 0x124a531c2410bca)) (q (w 0x18c0584a6588aa 0x29a64d3863894cf 0x4840a64a6b889a 0x29be226851e94db) (w 0x29c61c6838f0129 0x24724aec2cf12b9 0x7bc3f94a7385b2 0x198c17f47f383fa))) (q (q (w 0x29ac28f4a759472 0xdf41bd809494d7 0x29e6269849694ef 0x268a53dc02f0205) (w 0x268e1938325023a 0x153a53ec45508ed 0x12622a7c20f0a62 0x11c429f4a7f8236)) (q (w 0x1af412844718c0a 0x7dc4f34a818606 0x2a0e16c86190b22 0xf6a542c1690a19) (w 0x186441b43db874a 0x129445a48378c2e 0x1d2433e4a87896e 0x1d261f2849c8cfb)))) (q (q (q (w 0x1e363c687930829 0x22423c9c78714d5 0x18ea25bc4bb096e 0x255c3f14a6b8bb6) (w 0x2a2e0ee86129513 0x231a546c58f0c49 0xdfc1954a8f86fe 0x1a40a74a918f4e)) (q (w 0x1e9c4538a769527 0x48424e4a9586fe 0xfc0818144952f 0x2a6600580410006) (w 0xc9a516ca2d0601 0x195c34d4125824a 0x1cba32bc15d0002 0x4297865b0dd2))) (q (q (w 0x1a6e3bd87528a5f 0xc9a397c59b0c49 0x181c29e47538246 0x2a7629981de9537) (w 0xa9254fc2610289 0x1dec37142a58156 0x2a8619886cd0dc7 0x2a8e3b188f90a81)) (q (w 0x2552c05b04d1 0x7d432c46558caa 0x1a22553c2df05ba 0x22a344c0011396) (w 0xf9451b467d8cfa 0x115408884909397 0x2aa61f2856c946f 0x50a555c5250ab5))))) (q (q (q (q (w 0xe9c1f44143807e 0xf9e1d383e687d3 0x17aa1f5c3a707d5 0x10fc2f345eb887e) (w 0xf661d283d88bcf 0x11aa1eac3a507a9 0x2a1c46d446b8752 0x926021824891b7)) (q (w 0x92a2f4c43f0bd1 0x104095424b8086 0x49e02081268257 0x4a2096c0410259) (w 0x10ec22741298082 0x10ee21d8450889f 0x1b2038c03f00e1 0xfc035406d807e))) (q (q (w 0x1be01f806e80d7 0x45a1ebc3a507ad 0x10cc22341178072 0xf8601e83e08867) (w 0x14a1f1c03d07c5 0xdc02a4053806e 0x15e01b805680ab 0xf021dec39d0779)) (q (w 0x10dc28843c1873a 0x114621b8512888f 0xefa21cc4390bc5 0xec11b43bf873a) (w 0x8d601d8234846f 0x24fa11cc03b0471 0xe9c4e4451180d2 0x178e2bc89cc8a27)))) (q (q (q (w 0x153a49fc4611481 0x129c51b454f8b3e 0x1a0601b86809393 0x250a203c971080d) (w 0x129451249438756 0x247e004891e92e3 0x28c24e6c5991441 0x196c0004a218072)) (q (w 0x196e32f80268003 0x22a013c667004d 0x19dc045465f8cf6 0x22e33f808a8ccf) (w 0x2da33bc685016d 0x1a1c05b467b8d06 0x19fe35681d2816f 0x10320e9c6ab03a5))) (q (q (w 0x1c84268440d8e12 0x16ae3a285aa89a3 0x1882305c7550c15 0x1dec33d46218eae) (w 0x74e3bd81d28cf7 0x1cfa268c77b09a1 0x1d443a746838ea2 0x19fe3a8867e8d0b)) (q (w 0x1c72343c72d0e01 0x1cb401346ab8e5a 0x19de3968676804f 0x196a356c7710dc9) (w 0x1bbc365465b8ee2 0x1b0637786c08d97 0x1aba05bc6ef016d 0x1da433346af8ed2)))))) (q (q (q (q (q (w 0x1b963b586f28ccf 0x1a8a32ac76b0ca9 0x1d6437d46a38ed6 0x1ace3ac86b28ddf) (w 0x19c2310c7590c41 0x1c9c04546718e4e 0x1036393840c8117 0x235bc6e90d6d)) (q (w 0xeac00a40018dd2 0xe961d280148757 0x52207c40f0029 0xe9c00a43a98752) (w 0x104e2098014874f 0x52374c8790029 0x222c00a46f390ee 0x1c0644080148df7))) (q (q (w 0x52384c7d10029 0x205c00a471d90fa 0x1c9e42f80148e43 0x52396c82f0029) (w 0x1ecc00a473f910a 0x1d3e44480148e8b 0x105200ac87f0029 0x2420a40118022)) (q (w 0x4e00984148013 0xf8a1f0c39f07c1 0x10d41f043e3873e 0xf8e21a83e287c3) (w 0xf9a1f4c43d07d1 0x10f41f543e7887a 0xe9e02283a687d7 0x144a20ac7910dd1)))) (q (q (q (w 0x1e3c379443d887a 0x1ba63d386fa8a27 0x1c22379c79d0e01 0x1e6438e46fb8efe) (w 0x1c263ca887a8e03 0x1c9a38ec7830e41 0x1e1439647218f16 0x1cb63d0873e8e4f)) (q (w 0x1d3a39fc77d0e89 0x1e6c00a47458f4a 0x1d3e30f89c8802b 0x1c223a8c84b0f25) (w 0xb6418c47558022 0x1d6630884888eaf 0x1da616e82df0cb1 0x1dae17c82f70825))) (q (q (w 0x1dc626284c10f69 0x1dc43dc84c71121 0x12bc26387b68ee3 0x1dec44787b48ef7) (w 0x1f0c26388988ef7 0x1e3e47086da8eff 0x1e4616c87570602 0x237445a84b30f71)) (q (w 0x54262873e8f27 0x1e6623084d68f2b 0xb4a3cec1f304b1 0x78c12a47b3811a) (w 0xacc12b47d18456 0x124a159ca21045e 0x11f240bc6df0d56 0x8ac510482f876a))))) (q (q (q (q (w 0x4c008872c90bf 0x217e117885e90ef 0xed402581f10cb5 0x1d520f8c0e100ee) (w 0x4437d465b8026 0x4442347558026 0x183424b48798026 0x119c00983a890f7)) (q (w 0x127424c804508ca 0x21fe176874490fb 0xc02440c5bf1431 0x24390488581ba) (w 0x1c72444c0130022 0x222e00980110012 0x223e15c80750525 0x19ee22c81090cf5))) (q (q (w 0x74a46ec04904a9 0x962296c27d0a5a 0x22544e4c0510b32 0x21de0048876944b) (w 0xf8a43cc00910f1 0x17aa518c65f0dde 0x28de2b685710556 0x12e406b84e508ed)) (q (w 0x1a36112868c9483 0x4c00480110e4d 0x2e409447279066 0x20ce19283290336) (w 0x222a543c1f30a79 0x18ca40dc5cf1036 0x15f429e488b8b5a 0x7bc4e44aad8a4a)))) (q (q (q (w 0x2ac635e8258955f 0x14f23aac0090ea9 0x2194444488b9116 0x554083867690cb) (w 0x1c2c32c865d08b2 0x9f413c827f0e0e 0x19ca083c0dd05b6 0xa4403d827f0ca6)) (q (w 0x1dc08348898526 0x223c149829100f2 0x1c6c36986c90daa 0x1824502410783de) (w 0x1ce436b890d0606 0x29aa559c53f0e76 0x2432d4a6b86d2 0x2ad615685ea8cb7))) (q (q (w 0x2ade1e2859d0a95 0x136e22b84db08ed 0x16be2d785270a79 0x20fc55cc92511a9) (w 0x2af61af87de9577 0x1a8a55fc2db1109 0x2b062d785410772 0x2b0e1d083a30d35)) (q (w 0x115422c8689022d 0x115c26584768d13 0x115c0ac84e109a2 0x11dc20d84788997) (w 0x184a562c6a309a3 0x1f3a563c3a90756 0x952564c35306ba 0x6ac09e4acb80a2)))))))) (q (q (q (q (q (q (q (w 0x79c29e4acd809a 0xaec15f880083cf 0x2b461b48636959f 0x4f2569c619101d) (w 0x96256ac04d034a 0x226c32d42b98572 0x2400887448cb7 0xc9a44dc8a30026)) (q (w 0x16f435148a386fe 0xc62560c5af1582 0x7e412c4ad786ea 0x14cc2a94ad98092) (w 0xf861f0855e95b7 0x217e18b885f0631 0x2b760f1822b04a1 0x184a4fcc04913f1))) (q (q (w 0x24943f34adf88ca 0x16742a64ae18c32 0x14a40f34ae38a62 0x14be297869a83cf) (w 0x2b961d0839d08e9 0x1962573c4c71119 0x157a574c7070a52 0x43456b4aeb8c0a)) (q (w 0xb844fb4ad785c2 0x2bb6293853a93ef 0x9420c1c1830271 0xefa14dc2a10536) (w 0x149c5434aef8dee 0x2bce22c847895e3 0x2bd644883e51169 0x2bde23482ef0c25)))) (q (q (q (w 0x2be61ba83730cbd 0x2bee0a9819f02e9 0x2bf617782ed0e59 0x261a57fc2e90621) (w 0x1b7a580c12308ce 0x69c5064b038d56 0xaac1244b0581ae 0x2c1e2b8856d0493)) (q (w 0x24f2584c5c9150d 0x12d423e84db075e 0x154430684869617 0x16fc50f4b0d8792) (w 0xe6a50fc1f30576 0x2c3e0e3806514ee 0x43e087810b11fd 0x143e383850f0cbd))) (q (q (w 0x2c4617982f50749 0x23aa498c1211261 0xca222dc45b08ba 0x16dc5784b1385d2) (w 0xc9c12389dc95e3 0x146a4eeca77064a 0x13ec4d54b1589e6 0x48458789409357)) (q (w 0x2c3e01883d89283 0x64c0934b17890a 0x2ace0fb8ab29633 0x181458dc9a10605) (w 0x2ace0fb8ab30c0e 0x271647088f11389 0x1d3a58ec3830c71 0x2c6a581c7611606))))) (q (q (q (q (w 0xc0a58dc01b003a 0xaac31b4b1f8402 0x248c18042a98552 0x2c8e1e983a49643) (w 0x2c8a592c5310ae1 0xc4451d82ef05da 0x2c9e06284d69647 0x4ea594c2bf1391)) (q (w 0x164c02882590d26 0x2cae37683948d27 0x4da3a0c6ab0e81 0x2f43094b2d8352) (w 0x1dd61768774965f 0x2aca598c9350631 0x13d443c4ab381ba 0x1b044e448798a02))) (q (q (w 0x1af44e44b338e76 0x2cde06e8790966b 0x18e431a82ad0bd1 0x2cee15d89c89673) (w 0x1b6618d86d90271 0x2cf6415892510b5 0x18e459fc38d0bd1 0xb6448a4b418c6a)) (q (w 0x2ab60fb8aac922b 0x12125a1c3cb13a9 0x18142ac4b4589f2 0x2d2622f8482968f) (w 0x199e333867300f5 0xf5a339c4fd0a35 0x14cc2a8854d0b9e 0xbcc122832c9697)))) (q (q (q (w 0x2d3e22f88d8969b 0x2d46014802f04dd 0x2a9e1838aa70601 0xbfa559c3b31565) (w 0x23844ad8a9b9536 0x16ec0fb8a4b0d72 0x28ae515830696a7 0x1502341c6830e29)) (q (w 0xfbc2af47158b76 0xfbe30e82310b0e 0x122a2c3c1fd0ffd 0x36c32a4b5581e6) (w 0x2d6609c8b578196 0x18e25adc6090925 0x127423381270336 0xeb42414b5d892e))) (q (q (w 0x2d86127813896bf 0x23fe117822b11fd 0xb6406e86cf1109 0x9ba367c4a70222) (w 0x23943124b63844e 0x2d9e31e885696cb 0x2aa25b4c3810c71 0x2dae29889ef0492)) (q (w 0x15025b6c58910ad 0x181c29f4b6f83ee 0x184424c4b7185fe 0xecc25d847896e7) (w 0x114c22f884d01c6 0x249c4274b7590ae 0x189450084af109a 0x125a5bbc8570c2a)))))) (q (q (q (q (q (w 0x192c42b4b7596ea 0x31c1d6899a96f3 0x266e27e84850906 0x216a5bdc11d0299) (w 0x2de442281c70ea2 0x17941c0863696fb 0x2e06472853c96ff 0x2e0e32886f10779)) (q (w 0x2df45c2c64910a1 0x176c4ba4b7d90ae 0xfbc1ef882b0ab2 0x256c5ba8977109e) (w 0x1d7439e86c111e2 0x21145bb875b0ece 0x21240fb859116f2 0xfa429288570c2a))) (q (q (w 0xfbe5be87870aae 0x38c52dc3b314b5 0x216a5bac1f70b22 0x18921f7c7e907de) (w 0x185c25782511312 0x4841cd884f0562 0xc9419381c3044e 0x215c425878713ba)) (q (w 0x2144499885896ef 0x211c07b86490c7a 0x2ddc30882f305ea 0x19ca5bbc85706fe) (w 0x2a0c2608851038e 0x2ddc4158b6710b2 0x21141f7885510b6 0x21340fb859116f2)))) (q (q (q (w 0x1fa45be884916ea 0x192442b43ef90ae 0x215c30c8b3c96eb 0x40405c8986967b) (w 0x120c29283cb10aa 0x13f422f899b090a 0x12cc424884d109e 0x5a417e84c7097e)) (q (w 0x2dd44288b6710b2 0x16440fb83ef0f5e 0xc1a5bac8570fd2 0x18945bbc7670dae) (w 0x1ebc06a8b3d16ea 0x1fa42c881f707de 0xfbe5bc884510ae 0x14f442685ad11d1))) (q (q (w 0xbfc183860701c6 0x1b5c1ab87ff03fa 0x21143ae895b0ece 0x1fa642b858916f2) (w 0x1fa43ffcb6710b1 0x212c48c851a8fd3 0x2dfc3188b678f0e 0x1d444244b7590b6)) (q (w 0x216c474884d0976 0x23a4426475190ae 0x1d440e387af097e 0x2cf442b862516ea) (w 0xd5c2c3899a8ea3 0x12cc426884f08be 0x215c5b68625097e 0x21143ff8b3d0fd2))))) (q (q (q (q (w 0x4143c8458796f2 0x1a44a0814d1056 0x12ec2528849109e 0xda4339884d01c6) (w 0x161c3d781c70736 0x1e1c3a888550a4a 0x2db431283ef1096 0x1ffc59e87e910ae)) (q (w 0x2d9a2c3cb79108a 0x1ffc2c382c710f2 0xfbc5bc88451096 0x161e0fe8a7487df) (w 0xcaa339c1191291 0x29dc04a8751823a 0x2ba23c3c2cf058e 0x89c13447af8a4e))) (q (q (w 0x215c1f78b848fd3 0x181c5c0862487df 0x181429d47ff8bfa 0x2d8418d484988f2) (w 0x213607189709097 0x2b1a427c43f0c69 0x44004878d05f6 0xb6430c89e685f7)) (q (w 0x11a405d84d690ab 0xbee00982fa90f3 0x1c041d3804111ed 0x10c438848f78826) (w 0x227c2e788768e23 0x266e32488c69283 0x15c23aac7d50ea9 0x14c410a8207074e)))) (q (q (q (w 0x288e17a8a228fab 0x29e13580a704dd 0x2ace25e85931565 0xfa2574c2f3074d) (w 0xa40a645678ace 0x1bc0a64b3d8292 0xbcc122832880df 0x1c1c141865e96c3)) (q (w 0x65e0cb81288507 0x20e078808302fd 0x24f40ae86290661 0x11ea0aec67d0d3a) (w 0x9ca34ec3a1073a 0x15dc29e4b6780d2 0x249442045778a4a 0xfc021827096db))) (q (q (w 0x120c07783a496eb 0x8541394b7d890a 0x19c53b4b8180c2 0x2dd65ba832504e2) (w 0xca2060c0c1032d 0xf3420141978486 0x2bac249406180c2 0x27ee17989fa8807)) (q (w 0xb2c02d820d04e5 0x9ac015827095d7 0x8fc1c68324970b 0x1040218328970f) (w 0x121421483d89713 0xf4401a4b8b890e 0x81410883a8971b 0x2e3c3088310971f))))))) (q (q (q (q (q (q (w 0x29c431c4b9188c6 0x2e562b186349727 0xcaa5cbc1fd0609 0x15da5ccc0410086) (w 0x28a62df81fd1452 0x18d25cdc5e90c69 0xd7c4004b3f967e 0x204c3e7830503fa)) (q (w 0x177413f85aa973b 0x2e8601883d6973f 0x2e8e194819b0649 0xec61d883b711d5) (w 0xb362bd85250599 0x2e962338123093d 0x2e9e29a823d0add 0x16e167805b04e5))) (q (q (w 0x2ea60fe85bf0aed 0x121401880b90755 0xe141924bab8906 0x9ba5d6c2f1047e) (w 0x252036c0a700da 0xf9a092ca77024a 0x2e2449c43e7808a 0x49630781249273)) (q (w 0x2dd2592c59f1649 0x2dd630782430b42 0x25324f1c5a313c5 0x2dd612185a116ea) (w 0x15c416782c70249 0x168412183e516ea 0x2a961068aa4824b 0x2dd61bb82f10649)))) (q (q (q (w 0x1cb25d7c1fd1011 0x90c59240fb81f6 0x2ece17a872c9763 0x89439e8b470925) (w 0x22ec49888ae968f 0x130c25484b50f7e 0x14942bd853c8953 0x22bc22f88ba9263)) (q (w 0x4c00886e8976b 0x80429f4bb7914e 0x4b40a64bb9876e 0x18ba5ddc08d00c6) (w 0x12b459647378e6e 0x2a40354bbd8222 0x2f061088310977f 0x31c0a54bc381ea))) (q (q (w 0xfcc23c8105008e 0x894343890d0926 0xecc29f87310e72 0xf7c22a85250af6) (w 0x1a0c23c4bc58946 0xf7c25183b30abe 0xbfa2afc52508aa 0x1b8430546838d7a)) (q (w 0x245db460b8ec2 0x1141f446bd914e 0xfae02283ea87d3 0x159a21ec0450879) (w 0x227c43b45678086 0x1e66279879890ef 0x2e0244fc531156d 0x168c0304ab78b46))))) (q (q (q (q (w 0x28762bd8a1c80c3 0x19ea552c2cb1549 0xb9429642e385c6 0x19ee16d8a428a5b) (w 0x1f52521c59d16d5 0x278c48f47d58b3e 0x25965c48964923f 0x116a344c0390d11)) (q (w 0x3c3ba445b8742 0x278e0038b4a8eeb 0x2eaa5a5c39d1705 0x186c5a34b6b8c1a) (w 0x132e31584ca968f 0x2c6a287c4370a1d 0xe4087462b81ca 0x23fe01d88fe821f))) (q (q (w 0x2f121d8c39d0761 0x2b245ce4b1b8c36 0x213e4278a689703 0xb5234ec69d1615) (w 0x24ca168c2d1011e 0x32c17142d588be 0xb8e1d086888197 0x2d4a344c00d0ee9)) (q (w 0x23c2f447758b1a 0x29a603181449267 0x2942585c4f90c65 0x139407184550942) (w 0x164e2c9879c96a7 0x2caa3cec44d0a31 0x2d9454346bb8d76 0x1a2c08b4b2b8a4a)))) (q (q (q (w 0x119c53f41178cfa 0x147c05489a68d17 0x243c3174a7f807e 0x28ba487c62714ae) (w 0xb6c5cb4a2f91e2 0x25ee4bd876696cb 0x21261d984bb1091 0x1d625c1c8f90bc5)) (q (w 0x18f44204b9787a6 0x19543588238973b 0x2ede06e84769757 0x1a5c5e2c68f060d) (w 0x17441b0469781aa 0x16644494bc78c66 0xb643b04bc98b1a 0x21cc32588d29797))) (q (q (w 0x2f3e31e88d6979b 0x16ec4694bd191aa 0x192c4394bd39192 0x2f5e31e882697ab) (w 0x10ca5ecc64510e1 0x3743df44338e1a 0x115408884928e1b 0x2f76347813697b7)) (q (w 0xc525efc63d10e1 0x4da18ac31d0bfa 0x7f44e0418d831a 0x10fc31a88a6863b) (w 0x81c10185d6887f 0x7dc4e08aac914f 0x2f8e47d89ce97c3 0x2f9615b81ef0521)))))) (q (q (q (q (q (w 0x28725c1cb830da5 0x260e29283df1306 0x12ec1d98aa30c49 0x2a8e14c8254943b) (w 0xca25f3c1ef060d 0x6a45274be98232 0x2fb623183a897d7 0x2cda5f7c20b0436)) (q (w 0x3640004bf18222 0x437e40d98192 0x2fce1d98a048dfb 0x22bc3ef850911a5) (w 0x2fde1e4848a97eb 0x22ec44a89ef1191 0xc45884bf9919e 0x1a0c12c4bfb890a))) (q (q (w 0xf341d246838bfa 0xf1c22483fe97fb 0x293e0d38a4e878f 0x2ffe28084f510ed) (w 0x30062df858d150d 0x1cb44a083cd132d 0x167412289df1602 0x233c44a8bf907ca)) (q (w 0x14f2601c8c91176 0x17e46004c058b1a 0x301e34a81389803 0x30260f782bb0d05) (w 0x121406383ad12dd 0x25be2fc85fd0906 0x302e2fd84bd176d 0x14c43ea891f00d9)))) (q (q (q (w 0x12144c78b0e981b 0x141c43b4b0f8906 0x26c43ef4c0f89f2 0x1212608c0c701aa) (w 0x2fca609c4830062 0xf1c3964c159246 0x277c2b8853510ee 0x90c2d08b0107ca)) (q (w 0x305e2cf8c0c878f 0x27b21ecc02d07b1 0x305444249ed8faa 0xf442454c15897a) (w 0x23f647e82fe9833 0x306e28084f50d79 0x25246fc43f11bd 0x10fc48c4095887e))) (q (q (w 0x6d621f81b49233 0x268a4b2c43f12c9 0x10fc4d349a3887e 0xe2621f8388934f) (w 0xa92538c43f14e1 0x10fc53b42a5887e 0x4e21f801294ef 0xb1243ec43f10f9)) (q (w 0x10fc00842c5887e 0x2621f80088023 0x2e4a4eec43f13b9 0x10fc17d4b93887e) (w 0x1e1e21f878685f7 0x4924aec43f12b9 0x10fc53f4125887e 0x29fe27f8b4e887f))))) (q (q (q (q (w 0x1c0260ec3e9124d 0xd5c4034c1f8026 0x308e49a83949843 0x29c2527c5fd149d) (w 0x11431c86351266 0x2fce25e8bf29267 0x1542445c58d1115 0x2fca612c531041e)) (q (w 0x17f45f54c279246 0x30a6492883897d7 0x126a5c9c44d1725 0x2352615c041008a) (w 0x30be43a8c2d8c96 0x230a618c64f10e1 0x30d64388c338c9e 0x30de22f8c0f11b1))) (q (q (w 0x21aa61cc6491869 0x30d461c8c3b8c96 0x2ece1798bb29873 0x1fb261ec3cb0915) (w 0x2a8442b47ed8b2a 0xda40a88339123a 0x174431c893f1012 0x17dc2fe88e91282)) (q (w 0x30fe1a688569543 0x7c0b887df1112 0xda40f78293072a 0xafc26486391012) (w 0x13442d689410ba2 0x13643198acd140a 0x220c44e85fb14be 0x1b54486869501ba)))) (q (q (q (w 0x239c37686d30d92 0x17f455088af110a 0xf946018b5c82e3 0x2b3644a88bb0aae) (w 0x18e431a82ad0bd2 0x22bc0b884a7097a 0x1fd409785371542 0x5c661c8c2f10e2)) (q (w 0x16b436988f91809 0x17e42fe88e905fe 0x13642fc888a9807 0x17ec36a890d176e) (w 0x37418186d311f2 0x17f44648c03115e 0x30e417e8171137e 0x4cc1ca488b8fea))) (q (q (w 0x1b4c33282bf1496 0x17f418188e70dda 0x374445863906d2 0x23244df8c03115e) (w 0x30e461782fd02e2 0x24e20b8c8710fea 0x1914469488b848a 0x5c643881711273)) (q (w 0x13f45a74bb78c96 0x2e40bd81009883 0xb5424c8c130a36 0x21ca16ac45f09fa) (w 0xbf416a8c438c7a 0x311630b8869025e 0x219428084490a31 0x17d2623c3e513be))))))))) (q (q (q (q (q (q (q (q (w 0x16b42e88441159e 0x67434286330a3a 0x297c52486d309b2 0x144559886d110a) (w 0x176c2cb8c4710c2 0x185443785fd0c6a 0x219c06e861710d2 0xbc44d64c45988a)) (q (w 0x2edc6228c42935b 0x188c0b88c39185e 0x192c3f5462382e2 0x5c60b88623176f) (w 0x26ec01789e11281 0x26a42ce83c9043a 0x23245a68a250a62 0x23e409b8c01020a))) (q (q (w 0x1b5436986950cca 0xaec48e80d50352 0xd6440487df03de 0x12b417e85fd06ae) (w 0x20fc1bf861b119e 0x188e46a81710c3e 0x230c512c64311a5 0x30be32188c2969b)) (q (w 0x230c45d86231699 0x30041ab88088c47 0xc0c622c6d311f2 0x30dc60888c9137e) (w 0x5c451282fd0bfa 0x2fac3ef4c11915e 0x1442618a2506b2 0x22bc3118c11112a)))) (q (q (q (w 0x1f7a261c8c302e2 0x297c272862386b2 0x374608ca2517d7 0x230c26181710972) (w 0x30de472853e8987 0x141c623c5cf0c65 0x5c43248c289893 0x20f2625c4c30c32)) (q (w 0x4c1d24c4d924a 0x31463c68c4f8022 0x872629c3d3079e 0x266c2614c558012) (w 0x2400980148987 0x312c2614c578022 0x215c15d81068987 0x16b42e883431012))) (q (q (w 0x297c26c84e10c66 0x3743cf8883113a 0x18741bf883e820f 0x2b34625c8cf0c72) (w 0x1f7c08384a7097a 0x234c55088af06b2 0x41e29b812f11aa 0x117c3098bfb1691)) (q (w 0xf9451b4acd89fa 0x14c430b88bf0b3a 0x30244064a379412 0x22642cd805106ae) (w 0x28de08388d7146e 0x2fee0048011183d 0x311a60fc925106d 0x3140b14c478a02))))) (q (q (q (q (w 0x119456f84d718b3 0x20f4298872709ea 0x18e41bf838306f2 0x18541ac8c47183e) (w 0x18645b68c5b8c32 0x25ba083c107146e 0x280a4b7c4fd08be 0xc0c36988f91802)) (q (w 0x22fc4b788b301ba 0x233430b81f70b22 0x41c2fe88d511ae 0x20fa4b7c1710986) (w 0x2d72501c61f124a 0x18744678a3787ca 0xdfc559883f112a 0x22ec16a8639115e))) (q (q (w 0xbf446988c91406 0x20c25aec107025e 0x2acc48c809514de 0xe0441d88350f0a) (w 0xb5431c837f0706 0x186409782fd183e 0x25bc5ae861916da 0x18f42618171020e)) (q (w 0xbea4b7c8d5020f 0x246428d8b1509f6 0x18e41bf83790702 0x22ec5da8a6f9856) (w 0x2ace17e88af1406 0x112c43b846509ad 0x28dc44a4b5d8a3a 0x2d7426c8c0b16db)))) (q (q (q (w 0x1b8c486833102a2 0x233c45d86cd0daa 0x246430e861f1216 0xe044d3883f10ae) (w 0x18e41b4837f06f2 0x37409785f70bfa 0x130c4b787a11566 0x5c2083c10702e2)) (q (w 0x41c3fa87f915c2 0x5c617a8ae8820f 0x2352261c4670c25 0x8fc04a496f9336) (w 0x90c0b88b249567 0x16542c4889295c3 0xe1c178832c95d3 0x30ae2838c569803))) (q (q (w 0x14c44778ae10c25 0x280c45d4c5d8b3e 0x30e44b78c1f1407 0x18e40cc8c5898bf) (w 0x184c43b8343127e 0xd6422f85311892 0x20240fe8a1498b3 0x23e42fc858b06ae)) (q (w 0x316446483010da6 0x1f7c06a8703112a 0x230c51285fd06b2 0x285662f8c3912de) (w 0x90c2b88b8502e1 0x192450a4b858c1e 0x25bc50a86191852 0x186c4674a159872)))))) (q (q (q (q (q (w 0x185c45c4c5f9176 0x312a45ccc5f0c2a 0x317e4b78c39142a 0x25bc61c86191899) (w 0x285650a8c5f0c2a 0x230c25c8c111869 0x285650a88af01ba 0x18644b78c290c92)) (q (w 0x23524b7cc39142a 0x282446a4a158e66 0x184c29a8b6a9823 0x1f8a5b5c4fd08be) (w 0x1a5409b81a7069a 0x37425f88850daa 0xcb40828b6b1166 0x90c4b785fd05e2))) (q (q (w 0x185c45f87a7020e 0x2dac1964c2991aa 0x1af25b5cacd0c1e 0xf941ff89df0892) (w 0x5845e34c358b42 0x1af43ea846509ae 0x167c29885cf0aa2 0x30d444c8bf3119a)) (q (w 0x243450283ad0c66 0x221452f86d509b2 0x2dac45980dd097e 0xbf42fd85fd1852) (w 0x1e9c083824312de 0x235430b88bf10ea 0xe945808b0e82c3 0x2d246098c5d0a6a)))) (q (q (q (w 0x41c27e845f159a 0x185c45f87a712de 0x2ad42b74acd91aa 0x2fcc466859f0a62) (w 0x28141d68c351132 0x12fc44286d5121a 0x17f40b08acd1166 0x41c121896f0bf6)) (q (w 0x58646a8617117e 0x1e8453884fd0f39 0x3ee07680fa956b 0x175c580c4270a39) (w 0x9a246fc35f11be 0x293c14a8297008e 0x2c9446f87df11e6 0x2ad444a83e70962))) (q (q (w 0x13f44748639071a 0x25bc083824305fa 0x58214ac8bb0f42 0xa5c13648df8c72) (w 0x14740df82a511e6 0x90c2d08067089a 0x293e31987a114e2 0xf9c5f98b251191)) (q (w 0x237c52785fb112a 0x297c36a84d9121a 0x22bc06e84a7110a 0xbf42fe88bb052a) (w 0x25bc0b081070486 0x54c278429590e2 0xcc426884cd0506 0x297c371890d065e))))) (q (q (q (q (w 0x25c25e86cd0daa 0x1c8c06e888510ae 0xda41c38a71112a 0x18e41e38621115e) (w 0x1e8414a848d05aa 0x17f444e88830f3e 0x4bc17e85fb0bee 0xc4c2ab8515020e)) (q (w 0x5864b781610c5a 0xb5414ac64b10d1 0x185c4b7812f05fa 0x13c630b8294899b) (w 0x16841f2887b0ae1 0x1c8e32588668c43 0x8543ea8ae10985 0x90c2cf85310aa2))) (q (q (w 0x192c4308bf310da 0x1b544868a05075a 0x188439184bf110a 0x17f40b084cd09e2) (w 0x58608382430bf6 0x584261c93910e1 0x15cc21e856e899b 0x310c32584cc89e3)) (q (w 0x2b9a0b0c4cd02c2 0xb5426144cd897e 0x25bc45d82fd025e 0x21ee0b0883f0c3e) (w 0x186441b82d51739 0xbf4097896f10f6 0x11944af483782c2 0x311c49a8877062a)))) (q (q (q (w 0x22ec31a856b1272 0x1b34481896f0c3e 0xc5611385fd110a 0x4bc2fd8bf316d9) (w 0x20fc30f88bb142a 0x135c0628ade90f7 0x311c43b8c0d08ca 0x302c26c864511a6)) (q (w 0x14c418a862117f2 0x243443d88c90b3e 0x187c44288bb0daa 0x17f4438883f115e) (w 0x4bc2ab896f020e 0xc5641b8161142a 0x1864310c64b1059 0x30420b0c31502c2))) (q (q (w 0x187441f83159682 0x20f241bc161119e 0x20dc30a8619062a 0x117c537416182c2) (w 0x25bc46a82fd1406 0x24bc5ae431582c2 0xda41bc89a710ae 0x243460584d90c72)) (q (w 0x221436686d50dc6 0x167c2988a631232 0x22543d085f70bfa 0x41c5018925146e) (w 0x4bc4b788d502c2 0x232241bc315115e 0x28dc44a8837182a 0xc544578a03124a))))))) (q (q (q (q (q (q (w 0x235409785fb0bfa 0x58446a8c4b02c2 0x288c0928c16862b 0x17f460a48378486) (w 0x20dc46688990bf6 0x185c45f87a7024a 0xc543998a09025e 0x2822083c10702c2)) (q (w 0x22cc18a8733159a 0x41e18a8bcf020e 0x316c41a8c151075 0xbf42fd85fd05aa) (w 0x307c4928a371062 0x58418a8619020e 0x24945ce812f12de 0xc5430c8161020e))) (q (q (w 0x185430c8107189a 0x1cb2083c161062a 0x9a2092cbb30ea6 0x2cf40a582a5005e) (w 0x167c48f416180ba 0x2d441528144862b 0x90c1958329170a 0x6e40a742a580ba)) (q (w 0x21ee0328094906f 0x53a41bc065106d 0x17f44e1405980b2 0x252c1ca48df8bf2) (w 0x252e11d899c925f 0x257e5c48a711345 0x174c43b84f313b5 0x2a8449c496f8aa6)))) (q (q (q (w 0x26763fa864f1186 0x17d44e1c5991129 0x16b4220844d0bb6 0x13d4319851d0c6a) (w 0x311c369868510ee 0x20240718abc8a3b 0x6d428e89f31216 0xe1c1c68a7110ae)) (q (w 0x1efc3d082bf0c72 0x24e432788c3020e 0x14763fa899d115e 0x10224cec7a11725) (w 0x22544ce8401172a 0x1a0c1d683b3008e 0x22bc15f858d11be 0x22e432788c31806))) (q (q (w 0x1fd428e89bf1192 0x13ec43b451d85fa 0x235428e89388d07 0x140428d451d90e2) (w 0xe3423281b510ee 0x193c46186390932 0x41c3df81210f42 0x21dc225851e91bf)) (q (w 0x18e41c68a71036a 0x191c461849908ca 0x1e8446a88df11a6 0x1efc28e812110e2) (w 0x24cc24e451d820e 0x14245aa46478242 0xb2c4da872c91bf 0x17942784933954a))))) (q (q (q (q (w 0x257c04a860f133b 0x5845d949b58486 0x28563d083290656 0x21dc479898f11bd) (w 0x2c3c3088461064a 0x7f446448df981e 0x24cc05388090b3e 0x47408c89b500c6)) (q (w 0x29e0f082430f42 0xc545528baf1191 0xcac3078bb314e2 0x90c3d080a70652) (w 0x28de1218a14814f 0x13f40814a4f9172 0x168428d8b510a0a 0x237c44088ae94bf))) (q (q (w 0x22541f38b251192 0xc1436988f914be 0xbf42fe814f018e 0x24cc40481c5014e) (w 0x26d403182430232 0x1efc45c8a4f023a 0x193c46187a1020e 0x48451b40a79272)) (q (w 0x177c560867891bf 0x5d42ae815902a6 0x2324272857507ba 0x2adc45782730802) (w 0x227407b802f0062 0x31c034879f1106 0xa04142893c8bbf 0x107c00f82830cb2)))) (q (q (q (w 0x5640a9847b02ee 0x22bc198832f09ca 0x49405980eb06d2 0x243447c85df0e5a) (w 0x1b4c371873d0cd2 0x17f418286cd0daa 0x22742fd85f90bee 0x8ec113879f1106)) (q (w 0x25c0ce814b018e 0x6e43ef80ab015a 0x1efc0908069029a 0x25ac23d401f820e) (w 0xa062fd85f90a76 0x5640a986590505 0x17f4198832f02aa 0x176c56882838bee))) (q (q (w 0x1a7c371873d0aba 0x17e414083b900fa 0x260423d428189ca 0xa042de853900fa) (w 0x22bc20084e507ba 0x22742fd80f70062 0x41c3df879f1106 0x7b40fe8201018e)) (q (w 0xa0c371869e850b 0xf7414085bd00fa 0xda44578a1b09ca 0x1cb409280eb08ce) (w 0x8040fe81ed050a 0x9cc2ba85a31192 0x6e43ef801f03c2 0x227404b80ad0156)))))) (q (q (q (q (q (w 0x26b442b879f1106 0x8ec11388df119e 0x5340ce814b018e 0x1efc053812100d2) (w 0x2dcc4af401f820e 0xfa424e407d8242 0x1f409088df003e 0x7e08387bf014e)) (q (w 0x53400f81c51185 0x29c090807d00c6 0x1cb200fc1070f7e 0x51403ec0f101ce) (w 0x7c50a41258372 0x21c428e80a70242 0x7e46a81070f7e 0x23a43198b0b1855))) (q (q (w 0x4400986f2814f 0x268418041b98012 0x2520f6c5fb0bfa 0x5240a7811f00c6) (w 0xa06008873e8403 0x75456f894115c5 0x14c452189ef03ba 0xa0e1e2855083bb)) (q (w 0x264a142c5d310ed 0x81c396451d841e 0x1c0c5874539842a 0x146a2aec45f181e) (w 0x18d42f281b517fe 0x230c26185bd8f42 0x20fc30e88cf1862 0x235408387bf003e)))) (q (q (q (w 0xb60168b8a803f 0x177e0e181b30129 0xf4c2fcc2190aa5 0x1cb412283248d3f) (w 0xaac04a47039766 0x16744f78aa900ca 0x38c31142ab8a62 0x260655c801e91bf)) (q (w 0x1e62e280790525 0x7c46a8c59115d 0x171641f861f1176 0x264e44a84b517d5) (w 0x31c31c83830556 0x7c3d0814d0292 0x187c45d85bd1186 0x41c3df88d5107e))) (q (q (w 0x264a155c9810b8a 0x16f4461801f03ba 0x235441f861f1176 0x7762e281070f7e) (w 0x2694139802f0e59 0x31c0ee859f12ba 0x47c3d0801f029e 0x41c3df82ab0236)) (q (w 0x260441f861f1176 0x77407187de9327 0x2542e2806306b2 0x187c45d82ab023e) (w 0x41c3df8981107e 0x1e8446a801f16fe 0x18e446a41dd9326 0x22ec2ae88ae8557))))) (q (q (q (q (w 0x12d41d981ec8abb 0x53446f8065112a 0x7b608387bf003e 0x17f44df8c4505fd) (w 0x177c0ee88c905fa 0x41c3df88d516fe 0x22522e2c01f0f42 0x1b542d0890d142e)) (q (w 0x7f4017830500b6 0xd6440487df0206 0x1fd410080c706ae 0x269c0f6811b0b8a) (w 0x230c46485fd0556 0x157423688bb0b7a 0x7744c0883f0c3e 0x23543d08b7f0bbe))) (q (q (w 0xbf400f81070f7e 0x1e1a0f6ca2503bb 0x4744c8455d8486 0x7c50188d48b7b) (w 0x237e21f8c2e8b8b 0x235415581dd11a6 0x7745a64981803e 0x146c240896e9323)) (q (w 0x1cb41b282091322 0x53c08d80f701e6 0x77417e8981029a 0x171415583790a62) (w 0x7c08387bf11aa 0x234c46f814c92df 0x235400f82ab03ba 0x244246fc1070f7e)))) (q (q (q (w 0xc42b185550b5a 0x40c1b289df0432 0x112c063817d0a1a 0x147c26c814f0c6a) (w 0x7b4461851b087e 0x17f44b788df0236 0x41c3df82fd0bee 0xde43d089a70b8a)) (q (w 0x234c00f88d50556 0x2d443fa450d83ba 0x26fc2b585630206 0x243c4ef8b1509ee) (w 0x18d422580c710ee 0x10fc28f84d9029e 0x7b4461868b0a36 0xaac1bc89a710ae))) (q (q (w 0x1e8400f82fd0b76 0x77446981070f7e 0x143446485c511aa 0x7745bf85de83bb) (w 0x1efc3d0801f11aa 0x187455d41dd820e 0x7e00f81dd119e 0xca20eec3d313a9)) (q (w 0x21d20f6cb2502e2 0x10fe00f82ab8c96 0x7b612182a503d9 0xa9600f85971811) (w 0x2034286c357179d 0x53402382a50ad7 0x1ccc30b88bf0242 0x10fc00f81070f86)))))))) (q (q (q (q (q (q (q (w 0x29840318a76854b 0x1e9c0a682a50ff2 0x10fc30b88bf0242 0x7c39981070f86) (w 0x177c1238966854b 0x484152843f0b8b 0x1f0c3d38617117e 0xa9600f8733020e)) (q (w 0x1ec421fc64b003d 0x192400f45f7820e 0x21f22fec43f10d6 0x6d428d85010012) (w 0x126424e8465008a 0x17941c6863a808b 0x18ec0228c428c77 0x10fc434882d0242))) (q (q (w 0x186430b85f70bfa 0xa02022c01f054a 0x112140c0090026 0x20e2152c2a5124a) (w 0x7c30c82a50c92 0x202c1aa87e0887f 0x109427a87268bef 0x1eb40e3851f0a36)) (q (w 0x7c30c8107054a 0x2e72022c045087e 0xa94022801f0c32 0x90c18a8ae0808b) (w 0x191c41e42a58c1e 0x11445c8a090f7a 0x41c00f86150c32 0x3bc07f8ac6803f)))) (q (q (q (w 0x41e007888a808b 0x48e23381230931 0xc5610282110e59 0xe1612383850659) (w 0x10fe07380f10e11 0x17f607480f50e59 0x1e5a21fc0f3087d 0x18ee01c803d14ca)) (q (w 0x214a21ac4351461 0x38c53e464787de 0x3d4390472789ca 0xfc43d473381d2) (w 0xe401e84948f2f 0x1eb6272884c892b 0x1ef647088f11459 0x20f65cc8ab30655))) (q (q (w 0x213632a86b10469 0x25243dc23f04d1 0x80c13482c30596 0x222e0b88a1a90fb) (w 0x7dc4e748cf8c22 0x107620e8b4a91bf 0x2592485c90b1089 0x243e0a58149014a)) (q (w 0x15f458449118242 0x9d40ef49678a4a 0x180c2ff88fc92df 0x260607b872c91fb) (w 0x2ff24c8c0f31489 0x23242d184051296 0x168c202494b8f42 0x268603489938792))))) (q (q (q (q (w 0x90c2cf87d51319 0x26d607b8720931b 0x25264a480f7074d 0x3a44eac1190295) (w 0x2e3c1d284869407 0xc445e18041040a 0x2e2a504c0f90296 0xc44102821317da)) (q (w 0x1a402e803f01f2 0xfc5018a08807f 0x7f4183403f85d2 0x2e2c01984869407) (w 0x14fe1dd853e9413 0x15c42b681d50491 0x15b637e83e28493 0x23d237ecc530911))) (q (q (w 0x14c44ca4a1581c6 0x13e461549958b3a 0x82c10d872c942f 0x14fe0fc853e9437) (w 0x101e20380330809 0x2942516c2311555 0xbe44834a3188b2 0xbde17b8612920f)) (q (w 0x2bca4dac0eb1369 0x39458f4a3781a2 0x28c60688a30948b 0x2914491c92308f9) (w 0x8da522c0e50776 0x2c5c5a44a4f839a 0x29be2cf855094bf 0xc4253bc4611689)))) (q (q (q (w 0xc4253ec2ef01d2 0x13c47f4aa18c1e 0x3445908a3691ff 0x2aae07b89429553) (w 0xf244d48bef090d 0x1b9637283be9567 0x28ba518c2df1461 0x17544324a2f91c2)) (q (w 0x6600c8666956b 0x1a36532868d0271 0x2af6028859b04b1 0x215a01cc039022d) (w 0x82c382411785c2 0x115425284768e0b 0xc5618a87f4959b 0xf7c53287410ac1))) (q (q (w 0x15ec2af45618946 0x1d06031814e8abf 0xf6a568c11f0299 0x73c11b43db931e) (w 0x2b9e34383f295c3 0x2542579c28d0bad 0xb6444249518946 0x2c5e0828a649613)) (q (w 0x2c7e0d380d7026d 0x344590c2df0601 0x2d36302847a968b 0x14725aac06304d1) (w 0xbc41c2451d8a62 0x285e27e8a16870b 0x1d5a4b6c01f12d9 0x70c5344757803e)))))) (q (q (q (q (q (w 0x12a626084a894d3 0xb32260c59f1849 0xf421a42cd8c36 0x10d62988a6e807b) (w 0x157a537c01f166d 0x187c5f8455f8c36 0x41e1798106966f 0x28b243ec00d10f9)) (q (w 0xb7c5544a2d8afa 0x279e00f89e69553 0x2e7a3c8c01f0f21 0x15ec4c14b5d8c52) (w 0x7b62cf81ec8af7 0x1eba0b0c00302c1 0x26400c47af8746 0x158630d85608033))) (q (q (w 0x182a4c1c57d1655 0x16844e5460b8c3e 0x1c9e25087269397 0x2d7230ec61d1459) (w 0x186c2bd4a2d8b66 0x6601b80188af7 0x287201bc6151305 0x167c28e49838b1e)) (q (w 0x1f7c1ae88248a3b 0x240098ac6943b 0x61c05a80389657 0x2d6121832c8073) (w 0xc42196c6b70e95 0x16235bc0f50436 0x12c47f405981ee 0x23fe01983a48097)))) (q (q (q (w 0x2d761e980f70915 0x2c325b5c0f71879 0xf242d1897d1556 0x260607589809557) (w 0xe92341c4f30d05 0x2db62418c1301da 0x1d825becc1316f9 0x2db42424b5b96b6)) (q (w 0x2e2606a879096db 0x2d6e481822516b5 0x2d6a12bc2bf04ad 0x16e43854b5b8222) (w 0x3bc39645b98b9a 0x35451545cd81fe 0xadc35d85929457 0x11546138abe8d77))) (q (q (w 0x1aee02886ba9717 0x2e3e306853516f9 0x1ac01580291619 0xf2420283ff0152) (w 0x120c1e18c508053 0x8ec396406b9826 0x183434188d8961b 0xaf41ad88088d07)) (q (w 0x1cb40ea88329727 0x11844a08553005e 0x2364245861108c6 0xf2427e8c410d06) (w 0x2e563038c368d07 0x202211ac2350ab5 0x4445ee4285850a 0x6160c2818c8ab7))))) (q (q (q (q (w 0x23120c6c4e502e9 0x14b25ccc7e10a06 0x9420f1c1e3045a 0x2caa116c58d03e6) (w 0x115c23b452d8022 0x14b63c6852c9657 0x279a5cec0750d01 0x2ebe0fe8b9f8ffe)) (q (w 0x2f0e4c785cf132d 0x2f1e28085d50c65 0x21225eec9351859 0x23962c7862511ca) (w 0x24e25f5cc1b118d 0x2d5c5624bef8c96 0x16a40e884470e4a 0x77a0c5c4cf0316))) (q (q (w 0x18ec0c541d18516 0x23c4355832f0662 0x1b7c21b83a30d5a 0xc64581860b0db6) (w 0x1154246811105c2 0xc920c5c627094e 0x187c0c543a3870e 0x2094584883e8317)) (q (w 0x111e32587de886f 0xe42267cbef06ba 0x187c5ad45a9832a 0x18ee32588248c17) (w 0xb6c41544cf899e 0xab41c846ab85b2 0x18e428d81950c6a 0x30ca415c34d0723)))) (q (q (q (w 0x141428d4ac58c96 0x202415e8395033a 0x239c376864b17ba 0xd341af8b79157e) (w 0x2b1422384cf17de 0x2b1619c84d6899f 0x202421b82bd125d 0x10de5ee834b068e)) (q (w 0xe4c21b8bff0721 0x192c2678bef034e 0x2e942b48ade886f 0x119426b816305ea) (w 0x30041748360925f 0x65a05ac243016a 0x2d605a88f305d2 0x14620cbcb41086d))) (q (q (w 0x24bc43b4adf8896 0x29c41c3838f15be 0x2ffc31a87a10c72 0x2e2c2d08894871f) (w 0x90c02388c904da 0xb6c52482970a3a 0xafc41283610fea 0x5a41c982b11726)) (q (w 0x9b642b80d7034e 0x1fd4582879d1129 0x2094082835b016a 0x23843488abf163e) (w 0x9b41ca86eb0dda 0x18e41c38a7110ae 0x22ec3d083930c66 0x10dc5f78197071e))))))) (q (q (q (q (q (q (w 0x2f742678169034e 0x21da05acbef17fe 0x11344ef85190a02 0x225445d8a7107ca) (w 0x2d425e84a70c72 0x10dc5f787a1032e 0x2d63258c330c96 0x288c60b8adf0bad)) (q (w 0x1e845138a71078e 0x90c5ff863306b6 0x17a20cbc7f505d2 0x2d446a426d8aae) (w 0x24243b040b58c96 0x2ed424c42b18c4a 0xafe08281111176 0x20aa1c7c55b11e9))) (q (q (w 0x5a43168bf50726 0x28ca1cacc33016a 0xe5449c43c783fa 0x29fc62e8c1c872b) (w 0x2ec459f443788be 0x10dc34183e70c72 0x2d4457812f1866 0x10641db8666886f)) (q (w 0xede2c585410bea 0x22544d58b1510ed 0x19743a58439076e 0x308c0ce81a30356) (w 0xa4c148827f04f2 0x1a1437682bd0aee 0x1b4c47386c911f2 0x29742d68857139e)))) (q (q (q (w 0x22743cf816911d2 0x30cc0fe80b5115e 0xd7441284371192 0xe543fa88091272) (w 0x7f45f18ba8833b 0x12c403b8b9c8347 0xe4c1c841ab8526 0xe4605a88af09fa)) (q (w 0x1e6419cc3390c71 0x4da1cac8e91282 0x1b241b783710356 0x1b4c09a87910d2a) (w 0x23241e381fd0daa 0xb6406a88bb072a 0xe441a3882505aa 0x4bc15f88e90b5a))) (q (q (w 0x2d4457883f113a 0x1f7c61982bd034e 0x4d649c819d1012 0x1fd45c381971735) (w 0x24e40978c3305d2 0xb546194197826a 0x2d4457812f032e 0x13f45be41979272)) (q (w 0x1a240228b911866 0x22bc3d0812f05d2 0x23cc31c4045816a 0x1fd40cb8939008a) (w 0x154a022c135033a 0x35447a413598a6 0x67625688c2832f 0x24fc4e380bb0909))))) (q (q (q (q (w 0x2f1c43b84610c72 0x2ee1a5835f09fa 0x30ca0d5cc0f0c65 0x22bc02289390176) (w 0x1cc0bb4045816a 0xbd43a9407389b2 0x289c30785708177 0xe8424942bf8486)) (q (w 0x7dc12c42d5873e 0xdc6174832486df 0x59a0c7c18f0ead 0x1efa1c8c46308c2) (w 0x6763c988bb033a 0x26a4105821b074d 0xe7e1748bc0872b 0xe8610d820b0751))) (q (q (w 0x21f21dbc2411339 0x131c4f343c78476 0x8b221bc58f0833 0x13f4241422d8576) (w 0x133e4b58950895b 0x2b3a2adc4110bad 0x1ec439089c90412 0xbc0f080f301da)) (q (w 0x15de2e9801081db 0x12cc2f4c5890c49 0xeb44bf898710d2 0x199e43684fd0906) (w 0x199c43584c50bd1 0x211416d843710c2 0x7c107834b10da 0x3ac3d880bf0172)))) (q (q (q (w 0x23843ae86d311f2 0x204c06381e1060e 0x2362333cc43061e 0x1a0e324886b09fa) (w 0x131c344c5950c49 0x199c111868310c2 0x1ec405f801f1886 0x1d74017872101d6)) (q (w 0x204c0f0830711c2 0x199e43880c7061e 0x25fa341c4c71519 0x21a45a483ad129a) (w 0x1a0c43085e90966 0x5f418388e10eba 0x7c06387b10202 0x21d22f4c81310da))) (q (q (w 0x1e2c28d81b514c6 0x18cc2d685e310de 0x3cc1b384fd10da 0x2664435800f0bd2) (w 0x75401780c703c2 0x199c10381db0406 0x6d6438830f1026 0x17a6600838713d1)) (q (w 0x6d643886490369 0x21ac348c64910e1 0x218425788688dd7 0x21bc1d685a11692) (w 0x1b4c47c85e30a82 0x20b42d6897910aa 0x13f42ba85e90c66 0xd9c1b0887110ea)))))) (q (q (q (q (q (w 0x21b400780c701e6 0x5f428d44fd9026 0x1bac27e810102f6 0x75c0ed81d9036a) (w 0x3c10381d50406 0xc3c01781e10cce 0x2c2c624886482f7 0x87414b8c43036b)) (q (w 0x21c40178101001e 0x21a20edc30f02f6 0x189443084b3169e 0x199400f859701da) (w 0xc1c470875d0da6 0x7840bd87eb10e2 0x5f4063830f1026 0x2192076c7b103b6))) (q (q (w 0x31244378a5308c2 0x165c5678a810462 0xd842f4882d05b2 0x8240eb81d906ce) (w 0x3cc390853303aa 0xbc43a80ed01d6 0x7840bd87eb10e2 0x3b6063830f1026)) (q (w 0x192443988e910d5 0x3b410f82970c7a 0x3b6187817b10e2 0x5ee4008acf155d) (w 0x246a0edc2e91371 0x81c5f6421d85b6 0x14c44d488d911de 0x184c1768b7c852f)))) (q (q (q (w 0x155c59c436788be 0xb0415a893c89fb 0x182c5358b468583 0x36c41745e38222) (w 0x182e2c886248bd3 0xf8c0268b590df1 0x8c41178191007a 0x240c18d87610456)) (q (w 0x124c3a787670cd6 0x44422a875b044a 0x8be06a8bbc807b 0x17d21f1c34b1001) (w 0x7bc12846678bb6 0x1bb62e988648dd7 0x354422834d0f9d 0x1be617f830705b6))) (q (q (w 0x2352127c24f149d 0x107c2a0474b808a 0x14b220fc5cb0526 0xea4241474f94ee) (w 0x4c0048011074a 0x183403547538f1a 0x21b425980368f33 0x1fac43887b110de)) (q (w 0x16245d7479d90d2 0x20be55a88009057 0x77a437c8fb1559 0x1d4a3ccc79905e6) (w 0x754278487d8b9e 0x4445c448e9843e 0x23bc10383a691e7 0x23ee55585a31342))))) (q (q (q (q (w 0xf2e1e583c3189d 0x242609f80b91631 0xb3616689051261 0x1ba39bc5c90e6d) (w 0x1cdc4b3406f967a 0x86c55085528e6f 0x464193490587a6 0x46c24d492f86fe)) (q (w 0x85402d449b88ce 0xf7c35a824e80b7 0x6c04d86810116 0x4dc0c2829f1096) (w 0xc6c53283030272 0x89436b866b1796 0x7c38787191206 0x22e08880dd05b2))) (q (q (w 0x2a5c4b189490295 0x281a0a5c0690242 0x168413741858a62 0x324590430380d2) (w 0x256c3b789f48193 0x160c1ef85e29097 0x178e0d48a2a8b07 0x1244247810b0ad9)) (q (w 0x16ec2c5853a8217 0xace3e882b2891f 0xbcc11d8b5512bd 0x15b659c88d08923) (w 0x14a4115827d03a5 0x133e267888083a7 0x1f46086819f026d 0x27e2065c1550195)))) (q (q (q (w 0xb6c19948d18576 0xb6c0fe84369263 0x8c01283049293 0x263c3a743c18782) (w 0x177a3a7c4850c22 0x1a40908a6d12d2 0x254627687bc929b 0x10e24b5c0f71831)) (q (w 0x7f4267432d865a 0x266625d872e92ff 0x2a424cec611093d 0x1ba2020c0430082) (w 0x1043c24043924a 0x1e1632587208083 0x34001800b0082 0x268632480148083))) (q (q (w 0x4ea020c0410f41 0x137c595413b82de 0x1e9631e87a482df 0xc00583590f09) (w 0x279a3c2c7a5001a 0x2c043c649ab83de 0xe6431986490f36 0x1e6e325878b0c72)) (q (w 0x24fc4798a990ef9 0x1e1437d804111ee 0x1e0c001800b001a 0x18e41b483990f36) (w 0x244005834302c6 0x192c3c583530f0a 0x14043c640418f4e 0x2c02089a109ea)))))))))) (q (q (q (q (q (w 0x2942001c00d0006 0x2e0a005c2d901c6 0x3616c891b03fa 0x2cc2001c0030f49) (w 0xc3d040419206 0x2462ab83e88007 0xfaa1f4c5570b49 0x14c42b643eb8aae)) (q (w 0x16962ab85e68a63 0x15b22b8c5710ad9 0x15cc2b6456f8ade 0x92e2ab824a8ae7) (w 0x15b22cec59d0ad9 0x167c2b645a18b42 0x158e2b1856c8b3f 0x15b2121c2430ad9))) (q (q (w 0x15a42b645358a6a 0x17962f2856c8ad3 0x15b22b2c5650ad9 0x9142b643e587ca) (w 0x8f611e856c848b 0x15b2120c2410ad9 0x261c2b64247848e 0x1df64f7856c8bcf)) (q (w 0x15b23c1c9a90ad9 0x153c2b6478593b2 0x1e2e571856c8a9f 0x15b23c6c89f0ad9) (w 0x27742b6479b95ea 0x1e96583856c8f43 0x15b23d3ca430ad9 0x2dfc2b6489f932e)))) (q (q (q (w 0x1f563ea856c91ef 0x15b24c3cb250ad9 0x305c2b6499793a2 0x26a64f6856c9343) (w 0x15b23a4c7490ad9 0x7b42b644f189e2 0x26e64e5856c83db 0x15b2260c4c10ad9)) (q (w 0x1c0c2b649cb98ba 0x17162e2856c8e07 0x30424e8ca610ad9 0x2e142b649d98aae) (w 0xa96152856c93bb 0x22e2495c92b0ad9 0x41c2b648b98aae 0x15762ae856c820f))) (q (q (w 0x15b24f4cb610ad9 0x26542b64385870a 0x926124856c932b 0x15b24c6c98d0ad9) (w 0x2acc2b64435886a 0x147628e856c93db 0x15b24f7cbb10ad9 0x2e9c2b649f5944e)) (q (w 0x281e5c7856c93f3 0x15b2513cbc30ad9 0xe542b642bf857e 0xc0e181856c872b) (w 0x15b22abc5570f39 0x23a42b64185830a 0xede1db856c8f3b 0x18ba14bc2970ad9))))) (q (q (q (q (w 0x12b4384456d946a 0xe941d484bf0f2a 0x21da256c0030e7e 0x103c209873f8c96) (w 0x35459647958006 0x7bc2cd841891d3 0xacc09c4a2b85b6 0x1b043358ad500a2)) (q (w 0x290e25f86248567 0x292646781211679 0x27fa527c1f31305 0xc04a4a53895e) (w 0x250e0018942812b 0x268a48cc0031231 0xc4d349a38006 0xe260018388934f))) (q (q (w 0x103a530c00314e1 0xc1d4440f8006 0x25ce00189728753 0xeaa209c0030825) (w 0xc1d243ab8006 0xb1600182c4874b 0x2b1a3b5c0030ed5 0xc5914a638006)) (q (w 0x1e8600187a094d7 0x213a538c0031621 0xc3c3484f8006 0x2576001895c8f0f) (w 0x17120f6c00303d9 0xc10045c58006 0x177e00185de8403 0x27b22aec0030ab9)))) (q (q (q (w 0xc5be49ed8006 0x281e0018a0694ff 0x23ea546c00316d9 0xc47f48fb8006) (w 0xf2e00183ca91ff 0xe821b3c00306cd 0xc14b43a18006 0xe001894c852f)) (q (w 0x100a167c2cf14cd 0x872201c2250e7a 0xbc080494d8dae 0x28dc07287ae9523) (w 0x28de08e80948f5f 0x1baa54cc2430605 0xd343ec46eb8576 0x249441c897901c6))) (q (q (w 0x2a844e788509543 0x17bc30e49cf8dae 0x4143a445ef93d6 0x18e425b83690eae) (w 0x240c46d87430bde 0x25e436986650d9a 0x1d9c31287d901c6 0x165c45589cf003e)) (w 0xbdf 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725355524),(1,7933005281335363051673),(4,14631403653),(5,27808540860944495893979165),(6,36573991003988744445796397),(8,14631403667),(9,14631403683),(10,1008895386771816544),(12,23576857594766550171230217),(15,974901),(19,129659803073003585993244677),(20,70126147105811485945036952),(22,68916630976875149359480969),(27,36573991003988746660323369),(28,25994783057009696403808272),(30,4203851097823481878875399682963338270123171846),(31,959367338091946137),(32,15238159087663946547222),(33,869295344269279364),(34,1148483880039546905),(37,1582208708279871308746537518120969),(41,9740061028098951421956),(42,9740205143287027277828),(43,9740205152083120300036),(44,959354691828981893),(45,8560320680630114459781),(48,8449545644995675234437),(53,990911779084845257),(54,70125076996477583451422852),(55,7379454322192417996944),(56,900812294652559497),(57,10478746006902391676948),(60,11068393247788337758237),(62,729669461565677688),(65,66498483964537087903080581),(69,6916519578589406715916121169666054),(72,13423403111),(74,11678236816),(83,139104060350560),(90,5704785945),(91,130869245464505973024653331),(93,118210252169363),(96,117658147291287),(100,169328347652115),(101,124824727087445609443172371),(108,123615100264523036400721926),(118,959372284820365376),(125,959355791609077880),(131,963870936511217766),(133,31240913380765589101129951235070679341565734862852),(135,1764762774112797123438590556241924),(139,102262634897459),(145,14429905043),(146,48967288661164842466476152),(147,819742003801809042),(148,963857191877664914),(149,963870386419859607),(150,963870386419851410),(154,8707894651365021622436),(157,693274532771876569179268227080),(161,92369782481033),(165,7933059328928938008729),(174,234970917046957106232311787439121556788302328103043078),(176,7047417435763808321669),(183,12544348970109601751060),(184,109413689352324),(189,732918538042295384257480433689),(193,84628054148616846921859080),(194,1062975417483559014),(197,309514027251132128707582812185),(198,85837312243812533516058644),(199,11437409201753074081823),(203,1387138925356883993),(206,123159664853081),(209,463926290916220973),(213,139104060350584),(218,9335115476717469696064),(220,125358956970084),(232,559605119375428575655932231843),(233,8376885248029760738274355913719843),(237,1031424932129874068),(238,1031441426750316677),(241,15237474508084322050083),(243,13134568226422339739683),(246,8449433037409784873062),(248,126033652970105136648265733),(256,7932883670949740880020),(270,1387164214527172653),(271,1026919682631073957),(272,1026915284316102803),(274,3383639),(278,1333121018059104294),(279,84628386433217749590450201),(282,487333200953225686813293327080006934134818),(283,10847144907794660253730),(284,10847144912193109418018),(286,92919941062758),(288,96218610196582),(289,100616656707686),(290,100616522457190),(291,100617059360870),(292,70126036357782601903415398),(293,783718705347706983),(295,10847144907794593128457),(299,10920940901734180765704),(310,16040444007),(320,119860458881048),(321,8560320698774472695972),(322,1067479020398903340),(330,117660630065238),(331,70126147137343280607731814),(333,10920972448372451778596),(337,102266461061291),(338,1031424931995656294),(339,1076487866035806344),(340,17114194087),(341,17047224441),(344,2454463747326441799827081155461145),(345,39553047818810238426199148487751283344807488028676),(348,89464347776934416151093256),(351,8560181067393338253414),(352,2150158270771006118236879430336518),(354,106114751766686),(358,32644797613785567904186404),(359,62871263824369477196325004),(360,105564995944616),(362,12618104419557713666070),(369,25692736069540179337207812),(379,124258908332195),(381,981896881436541108),(385,7416352317238737576038),(394,815242252062228520),(398,1607840595865649197),(406,1328622920084013102),(412,17114292379),(435,1017934476494938293),(439,89464348029142593159110664),(440,104465887043750),(450,842273747377504358),(452,140200551866512),(453,1535757713060167700),(455,26599578012717786016718868),(456,959382731590189211),(458,69218862391245859177250918),(463,824258248953725061),(464,1031440325292630162),(465,1148520721599053990),(466,108312768168068),(467,109412279795844),(468,116009349562500),(469,124805442584708),(472,2150185509078721673959301611405318),(475,9408857408767146664038),(478,11953868503918762827780),(479,11953940561512800755716),(480,802278236434763903477767118898),(483,6752287546632903573640),(485,119861063262405),(490,1026937276964864197),(491,954875284611965060),(492,1026932878649893001),(493,1139536064278995076),(496,7261909810680061145035885890830374),(497,1139516271390883884),(498,118210990497894),(499,14362935495),(500,128108407095399),(501,14362927207),(503,837725059920863261),(513,8376927351593282970459234346778646),(515,70126110207819738898538632),(518,14942340130748496445506),(519,112710814679172),(521,120407396073604),(522,89070240825423),(524,36573843294901777333518361),(526,269896318663066720822047588356),(527,881503981245039526144649830436),(537,14462679743887837822992),(538,1031432078150107238),(539,36573732614437335076208665),(540,1648378493627318318),(541,114912656949392),(542,128107467563177),(543,729669461565677652),(547,10469515292),(551,123159329734856),(552,1576312102422495262),(557,262469585527588075253608267780),(565,981902380739747986),(568,107598235323379625314517013),(583,13134644785966536532036),(584,77075773301490041740353689),(586,12618104422856315822087),(589,118210788794515),(596,891813338043588681),(597,1008923977697927257),(598,76470535520332593763393625),(603,1008916275814670421),(608,1031432078418583654),(609,16913006712),(613,1022641234502095135462077472788),(614,954873080286224409),(615,30528587061584315644411924),(616,12544182333624451440660),(621,12544222869320035377172),(632,8781668110260619231334),(638,2089063),(646,139650930155641),(647,8032096675049588280127517135863814),(648,8449514108801221181593),(649,900808995714924616),(654,1139536611417333862),(662,14631403698),(663,37726371519691933470824745679074433960165406457860),(664,15369789542),(666,15235047526),(668,1031417234474549368),(671,107598235323386772274356229),(679,8707894634869326946406),(683,4624919286004033131535120814571565),(685,130307430506668),(686,7121267468501817434214),(687,31133566489239492302782484),(688,272378244514514779922241994774),(689,131407277514854),(690,131407277252710),(691,128106528039079),(692,131406874861670),(693,139650929729580),(694,940937193163728710173769506836),(695,1071984269830963302),(696,1044959371652808806),(697,1071980969417031782),(699,1067479020399337619),(701,32644797613785568709779494),(705,8377266552301981898016730900783129),(707,37782916828106975730901037),(713,89464237222574612355031048),(718,128108474212454),(719,128108473950310),(720,128106594902118),(722,17047609447),(724,7084410014100092207265),(725,126941712560545388294848554),(727,1603340298196131876),(732,123315045777652445849600045),(734,1148518522240098457),(738,7121267459704650645606),(742,959366237305086072),(751,106114550341785),(753,29319697991322303774007304),(754,140203772993638),(755,968389382095683686),(756,102762089264516543759458309),(757,17047609518),(759,23295503694157108600639122194354998278272921706532),(763,1135013217291304988),(764,8707894651363544899717),(766,815240603264786552),(773,13872496543862459400233),(784,105565331071030),(785,139101173907484),(789,26599504347338682325344261),(797,12080128052),(803,1026922973514604573),(808,14351864145614343290884),(809,14352044320389790793794),(810,14499438098204019703812),(811,1825580282690812405835944039596036),(812,14647012050793696116740),(813,119860996178004),(814,15089787958356128956422),(815,14610172612439680614406),(816,299612925305010673274476331028),(817,93394131737694472273362980),(818,3481897),(819,13577880057941779415088),(820,3514653),(821,3547417),(824,3318025),(825,959367336212717704),(827,129660319644891343849947155),(828,14462598659850004201478),(829,1387141124380139545),(830,14794640053176776130566),(831,128451984121095870547787811),(832,193140408490553001469529890820),(833,13872496543862459277337),(834,3481969),(835,3514697),(836,1693419988264353865),(837,14429659283),(838,2393542236975084175330592359088136),(839,2531609),(840,12885696576),(841,2048741269480400219812491260272662),(842,3514649),(843,29319144589002841736323097),(844,3219739),(845,15237560108916392214578),(846,3791270979592536053018604915250385118984011782),(847,8707894651364685750405),(849,14499618272979467206722),(850,3547421),(853,102266795630643),(854,3416379),(855,3186983),(857,3252519),(859,1031423832416788613),(861,250085953230210760012963512345),(862,17047437516),(864,3547433),(866,3416365),(868,3481901),(869,3547437),(871,3210116305033915211784),(872,8560320698774203957381),(875,3547445),(876,2393542227302386202213211216969736),(878,3449143),(880,3547447),(881,3383611),(882,14499591243684718878724),(884,139648849559684),(885,10920940895137379459110),(886,8744788135112649056320),(887,3252551),(889,1026909785281298532),(890,3252549),(892,93096623027554059869782041),(893,729668911339962396),(894,8449599697538059485332),(896,963859390498111574),(897,7010586987014646595686),(898,1062977070777671843),(899,14610298737421724516418),(900,954852191243370580),(901,15053020595190753755202),(902,684613119762669589),(904,1031448573240443021),(905,3449173),(906,13134644787616005259300),(907,187470289600532),(909,1387155418031357977),(910,810737003167514676),(912,864780198695960640),(913,116561118437460),(915,12544222867120810532893),(917,3514721),(918,89070240825464),(919,13872496543861586862121),(921,7084364964907732607040),(922,3449189),(923,37783433332437439970910249),(926,3383655),(927,14631403585),(928,761196308224704657),(930,1134996176338190460),(932,118210990096486),(933,65975060070425),(935,1139531666299592852),(936,855784545655709849),(937,120960910532812),(938,119860458913820),(939,1396149973036736534),(940,990909029164671124),(943,3449209),(944,11437373172956055093273),(948,14647012061241271173124),(949,120409074065540),(951,3416445),(952,1008916277895307353),(954,4612140911130032021512),(957,963880281621602393),(958,1031442525658071142),(959,1144024266716422233),(961,1031441426146426982),(962,1062975417483550822),(963,7121267468501817540761),(965,1062975419631042662),(966,1062975419899781222),(967,2548021),(968,279253417023684628),(969,1008923974476701785),(970,89070240825409),(971,905319193217540233),(972,4462669919043212228917087532515491),(973,8265037617429262024776),(974,4827778054639216519737397866684518),(976,7121267469050499432550),(978,70126036357782601903390822),(979,69218936178212807294337126),(982,36573843403006862437031965),(983,3791264174277464075806113353142517223489970182),(985,797232803100295327),(990,15384998937023700443156),(1000,84628054247696038992486420),(1001,206718655995932),(1002,8449369985366539518054),(1006,124259244089522),(1012,792726454156722215),(1014,900812292571865128),(1017,1026913077574344741),(1023,36573991008492346287743012),(1035,93998336303003415255498774),(1037,9335119980317432512564),(1045,4464598510128710721581),(1047,9335119974268372779052),(1049,7896030720147173081237),(1051,905309847033118865),(1054,7010586999660775391376),(1059,837758600931737658),(1060,7221379654700699738004498948890644),(1061,126035128867289459990429732),(1062,1338772745269375909803418336673796),(1063,17114341520),(1066,4464580488581161066532),(1071,421969742677092898114105378711087295365124),(1074,119860459208768),(1079,11400574282943886172201),(1083,14631403640),(1084,120960977117331),(1085,6752301060730723270792),(1086,9335119980317567041749),(1087,9297974263098257735804),(1088,13134536690777708666916),(1090,1387155418031472665),(1092,27404360062709763976092039114932252269254893764612),(1093,7933045808234182680708),(1095,90673421170501635002310673),(1101,138553096503420),(1103,1062977070777794662),(1105,1148524020133937302),(1107,1067465273215590563),(1116,14362271847),(1127,968374537212338308),(1128,10920940890739064381445),(1132,1031445275242807497),(1133,1008923978503233625),(1134,89464347758918368374235141),(1135,1387164214527172649),(1136,3416373),(1137,3088693),(1138,6896318882398371636432019523182612),(1139,3449141),(1140,84628386437720248095547414),(1141,2150158270771006118228631549427716),(1142,864796144299327633),(1143,8560320698775009304709),(1144,3416405),(1145,3210012722242485723161),(1146,169328482099220),(1147,140200685985894),(1148,3481957),(1149,69219342060636069860417682),(1150,4538385488073688784932),(1151,108312969625746),(1152,25942680003081725013854013281011702741382419578886),(1153,3383607),(1154,8707894644215712481413),(1155,124259512311955),(1156,100066363891861),(1157,11364059142792415715348),(1158,3514709),(1159,824256598612557972),(1160,968374537145229460),(1161,37783433354950488090910740),(1162,1387164214258737193),(1163,1391678813230661720),(1164,123708011561121),(1165,1387164214124494893),(1166,1387137825644060713),(1167,8560320698772056490117),(1168,120960574496915),(1169,11400502217102437416980),(1170,17114341559),(1171,14430150854),(1172,14430150806),(1173,1071982616738316390),(1174,124259109585043),(1175,9408708772937214402707),(1176,11585104749883287748634),(1177,52292277445507437858717816),(1178,2089023),(1179,125908175700131),(1180,16912416833),(1181,138554371711148),(1182,2150158270771006118235229424582662),(1183,139102919499930),(1184,1139541013222342776),(1185,8449631219985530691716),(1186,13909259411126936551492),(1187,13909241395078958186516),(1188,36573732614440633812492313),(1189,497711744373063314241794015332),(1190,1950114167948484653),(1191,14020088513050138288157),(1192,126035128777207018860814356),(1193,12544330953511867547668),(1194,120960977641620),(1195,17114341563),(1196,574473093641755076055350182020),(1197,3416421),(1198,106114751733918),(1199,9408663734191557648528),(1200,8560158545546373832840),(1201,100616656674966),(1202,824256599149428880),(1203,13134644787066249257001),(1204,869295345141883030),(1205,990909029768437893),(1206,1396149973036736550),(1207,8338730053320861573163),(1208,4464580490782332067860),(1209,8560194562796574277764),(1210,140203706032311),(1211,13134626772667739963428),(1212,1387138925356941332),(1213,1697886199932551188),(1214,8560320698775009566884),(1215,30528587061584316181356564),(1216,959355791340642424),(1217,36574359961388218787110948),(1218,117111142908051),(1219,1031433177661751398),(1220,3088681),(1221,88521357598816),(1222,8449433037409314996326),(1223,16980222149),(1224,1139527817807241369),(1225,8449568162993812086920),(1226,9335083936124767674470),(1227,7933045818130055766118),(1228,13872496543861385535529),(1229,17047486585),(1230,118210789007510),(1231,1535756613347213332),(1232,69218382631766610765037670),(1233,7010587004609315938448),(1234,1044931881915932808),(1235,140200686117008),(1236,8449401512213265662054),(1237,36573843362455771744149545),(1238,140200283398294),(1239,120960709206164),(1240,1139528917520195732),(1241,1139528917520195737),(1242,7859177755599434850368),(1243,12886458432),(1244,7933005282983690838118),(1245,8707908163813708046537),(1246,7121222428107295973512),(1247,1026919679140372517),(1248,196266382737444),(1249,109959216701481),(1250,15384967403578830790681),(1251,860289793879400594),(1252,10920801280799883427865),(1253,8449568167940607778918),(1254,217899512208696292325005139988),(1255,8782914784274031938727185884815396),(1256,855784545856962662),(1257,105563586240540),(1258,824242854381641864),(1259,138548935073820),(1260,17046626407),(1261,120960977641668),(1262,8560113507351143981158),(1263,14698602694),(1264,1139531116543770772),(1265,76473118411316372855619747),(1266,869299193029795985),(1267,4464580488581026824228),(1268,100616253915238),(1270,8449568162992671064166),(1271,1031433178601300070),(1272,968374537145335961),(1273,1387141124380270633),(1274,855784546461098086),(1275,11437512782895236112425),(1276,1071984266005733478),(1277,104465886945443),(1278,53198971810228306418278551),(1279,13872496543862593617993),(1280,1693419987257696329),(1281,1387164214124453908),(1282,102761941677051505598177305),(1283,1022438075987828838),(1284,8412674679794329493652),(1285,10921224649951651635208),(1286,84627943648301887787311124),(1287,968378385771675801),(1288,102762421346442267177754644),(1289,7221379649562506678158901750562836),(1290,1387155418165714973),(1291,139103053717600),(1292,13134568224771998818340),(1293,1031423831544316024),(1294,139096274403356),(1295,463926290647719977),(1296,1582191373794443236556237485244420),(1297,118209782268051),(1298,16912416865),(1299,1139538264443166822),(1300,3800484171886946000916),(1301,36572699533718812222627865),(1302,15495746963707577983021),(1303,126033911292098154030465044),(1304,414379549934395411),(1305,169328482099236),(1306,12544339963460102823956),(1307,824254399589310608),(1308,37782916828106975730884644),(1309,959374484917485716),(1310,824256599149502614),(1311,57430876315714855898464410),(1312,12544222866021097381913),(1313,13872496543862660702233),(1314,30528771542542449228791813),(1315,11437512780696078565398),(1316,968374537212395673),(1317,10920927384338698674184),(1318,29319587310865558299418632),(1319,299617156803692288304012959785),(1320,27808540860944495759736852),(1321,13872496543862593609801),(1322,84628054391824420939399176),(1323,1387141124380196884),(1324,8560194570494699421841),(1325,36573843421020160629440532),(1326,17114292407),(1327,68916889253817327128510664),(1328,140200551833744),(1329,97867407704196),(1330,103367511405016791560798230),(1331,62870636635070971071570060),(1332,7121204404911619604625),(1333,1031441424804249748),(1334,968374535937269896),(1335,3136225745947647483926),(1336,108314177724548),(1337,1387138925357015081),(1338,37782916828106975730901028),(1339,139102919499924),(1340,121510733471942),(1341,7822230225905956069522),(1342,99516809420947),(1343,990909030104211618),(1344,257507548283359593711190442004),(1345,4464566977782278955049),(1346,9298154428528259072029),(1347,107598382910851810972770345),(1348,106115422715932),(1349,124258908168355),(1350,990909030104055965),(1351,1008912432222363744),(1352,6641571046246063448210),(1353,905316444572688532),(1354,106115691372688),(1355,118210789040281),(1356,7416415369282788204646),(1357,107605761626497342771732516),(1358,8449410519962276364451),(1359,53501203269633363779174548),(1361,89464347794952113531158536),(1362,779215655408902277),(1363,119997251088368065889599494),(1364,396363501016621075),(1366,13134568225872584024105),(1368,11400556238304780255240),(1371,1031434827398979717),(1372,12953510008),(1373,12952993846),(1374,89464975092337560468619289),(1375,1387155418434150425),(1376,7971868418978875625020946746196004),(1377,1860053724232704050),(1378,990912328639176891),(1380,139100368142364),(1381,89464347903035205851840537),(1382,12544330956260780974100),(1383,105564659392553),(1384,968361891486441608),(1385,819754096349077556),(1386,84628054184644544429195281),(1387,11437512782895235981337),(1388,89464348029139843910148101),(1389,1062975419295498403),(1390,89464347821974261319671843),(1392,10847144907794861588519),(1394,1531274456747122755),(1395,129661131472793214655168520),(1396,125357748330601),(1397,1044930232648343685),(1398,13134568228071808999492),(1399,15052993565896005427204),(1400,13134563722822712401961),(1401,130307430383661),(1403,124259512262803),(1404,119686534117683002794442758),(1405,85837127659277656353087508),(1406,99517815881848),(1407,100617461989524),(1412,1387155418165714969),(1413,139104060399829),(1414,6752269531133741400184),(1415,9335079442972648554696),(1417,100617462005910),(1419,103368729025234195102474310),(1421,46245213084450146925223972),(1422,17114341535),(1427,990912328639078547),(1428,10920801290145732263961),(1429,12544200351321898524692),(1431,124258908020883),(1433,13171304057792448725017),(1434,11400416626716331769881),(1435,3210116308882340356121),(1437,10920801279150615986201),(1438,87971199107205),(1441,959382182840967301),(1442,169330495365139),(1443,1022571721747150195846537592854),(1444,120960709206212),(1445,207996898847158477818741964804),(1446,12544231877068844466196),(1447,1031445275377049801),(1448,1044928033423794309),(1449,3579060210200035606557),(1454,1031445275242340485),(1455,120960574963781),(1457,1044928033289469991),(1458,11363649245406598373396),(1459,8560194570494699405465),(1460,17114341551),(1461,990909029500002437),(1463,107598382910851808959569961),(1464,107605761608481292780216356),(1465,14429872278),(1466,106115422937254),(1467,207261498900500),(1469,824246703410585736),(1472,762647535841889497687720689684),(1475,1148518522240229545),(1476,2287643992258494275606),(1478,64382863798220936614838405),(1482,13909313461468149473316),(1483,8449599694786998206597),(1484,9298154421375527026716),(1487,36573991008492346287759396),(1488,954875284611965077),(1489,100617260679327),(1492,1603338098971156525),(1493,2068969203979851894350259825983492),(1494,102816619552937),(1497,100617327509624),(1498,116006530498644),(1499,105564391546920),(1500,107598235323386771469148165),(1501,64684246725421799348256913),(1503,941344691298836612),(1506,154484940767252),(1508,125357748199465),(1509,11437373172956055117849),(1510,16913006716),(1511,17047715961),(1512,2081020),(1513,138553766903917),(1514,138551351017593),(1515,138550545686580),(1516,12885926008),(1517,846786653429897556466059370521),(1519,12885925952),(1520,3984960646211776692265),(1522,90673421260580225223573545),(1523,1387137825308483604),(1524,824256599484997779),(1525,139654957080672),(1527,2064449),(1531,1031445275242733716),(1532,6124859520508660203592),(1533,119861130395734),(1538,13134568224772870971428),(1539,15827702745755375796232),(1543,139103053717624),(1545,120960574963845),(1552,1139533863979843628),(1558,2080833),(1560,12885885025),(1565,123158188204128),(1567,139098757988410),(1569,138551350992960),(1572,139103590588621),(1577,125908712857797),(1578,65893984251321865720864930),(1579,123159933714528)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bac11382310ef9 0x17bc4608357100e 0x38c4bc86d30cca 0x236c41c83590fb2) (w 0x273c3b38625096e 0x17be455801f0b2e 0xbcc154824b132d 0x484507832b0c22)) (q (w 0x236c25b85ef06fe 0x231c4e787670c4a 0x1ee4455801f118a 0x92e4618597049a) (w 0x231412581ef1841 0xaa654a839a8497 0x12de46189251335 0x177c2f7c0630299))) (q (q (w 0x1e440828381134e 0xa9c31b461d86d2 0x230444880690b46 0x177c47b8ba91402) (w 0x18741ab839b100e 0x238447c875d118e 0x12dc41c8a150da6 0x22ac1ac87d901c6)) (q (w 0x2c74463461d9186 0x92c3f8861d12ba 0x2142125c8c50f72 0x1d0e16d861d8686) (w 0x1624448877d1181 0x290c11385950afe 0x22d4481875d062e 0x2c2459b86cd11c2)))) (q (q (q (w 0xb64463863906d2 0x22ac00f84b71072 0x230a125c8c30496 0x230a125c24b1876) (w 0x24454b44b78c96 0x1f620a5c14b1157 0xd5c43548c786b2 0x184a46dc8c5096e)) (q (w 0x2b6a4cbc53505e6 0x5324e7c5cf040e 0x1a415389eb8bbe 0x20ac00684ab13f2) (w 0xa9e4b188390b7e 0x177c05080a914cd 0x1e1c1bd8a95134a 0x17aa050c23b13f6))) (q (q (w 0x24c0cd89f90c72 0x28441c812d001a 0x12aa050c5bf054e 0x7f442a800d0b42) (w 0x20e454789fa801b 0x16242df80a1001a 0x103a006c9cf1182 0x118c22f800d12d6)) (q (w 0x230c43588070906 0xdec4d1400d98ae 0x28630885df0386 0x1502006ca170019) (w 0x7f42c485bf063a 0x70c53342a785b2 0xfc218ec55d0f42 0x1a1c1ef85590bda))))) (q (q (q (q (w 0x1ce445a84ab0e7a 0x14944bb814b0e62 0x163c1d68a71063a 0xa9c41c414b9122) (w 0x108c46081fd0296 0x314c1e583d1085a 0x7c00683ad18ae 0x36403886b1186)) (q (w 0x1bac35c88e11239 0x201c46185850462 0x77a0a5c2d911b6 0x120c10f85350c22) (w 0x10ac4b58c49002a 0x9d450b8c571242 0x29c40385ad0522 0x165c15d86eb044e))) (q (q (w 0x1b2433281ef05fa 0x201c46187f10da6 0x343f8814b054f 0x231412584b711b6) (w 0x1fc441c82d9123a 0x231412584b7001a 0x18720a5c8db100e 0x77400a431d93e6)) (q (w 0xc9430882f305ea 0x2304113899b06fe 0x199447c8ba90dd6 0x165c18e86d3054e) (w 0x230c00687f1100e 0x2314125814b10d6 0x1aa006c8db096e 0x52e22f806b942e)))) (q (q (q (w 0x189444882a78f26 0x2384332875d1392 0x165c15d831d0da6 0x21ac0f787b9003e) (w 0x1ac3b8431d9186 0x1e6c15f406b88be 0x15d42bf859506fe 0x7c03586251336)) (q (w 0x19ec30e406b891a 0x230406386fc864b 0x214416d821d0602 0xc943ec85090682) (w 0x117c03587670dae 0x1d0c180406b8f72 0xc963dc80d510d6 0x27d40b88569123d))) (q (q (w 0x25d412182bf1182 0x266c2bf858906fe 0x23843ae86250aea 0x6741ac87d9064a) (w 0x7c18e87f100d6 0x1ae461880710d6 0x315a0cec2a70ee1 0x15fc2c488c1144e)) (q (w 0x1d740ce86250aea 0x1f6406a88f511c2 0x21ac3dc801f06b2 0x1cba0cec8391186) (w 0x22443b889c91312 0x1ac0ce42a78f72 0x12dc12588c5001a 0x13e446c400d91b6)))))) (q (q (q (q (q (w 0x175c319406b88c2 0x104400f82a700d6 0x201c15d81ef09f2 0x24fc4e38638833b) (w 0xd0c1ac8921054f 0x13e4435819d1336 0xafe5af8540833b 0x81c4f08b2f0029)) (q (w 0x2244477897d0792 0x15d42bf85950a62 0x29c4309401588c2 0x13e424183d30a86) (w 0xc7620885d708c2 0x1b5c47a80d5118d 0x1ee43b886250ece 0x175c00a806b003e))) (q (q (w 0xa9a00ac7f10822 0x2644490899b0686 0x13e418e8839002a 0x230c0ce886b08c2) (w 0x236c00684f90c66 0x36462824b096e 0x231400683531041 0x251c312400d9876)) (q (w 0x1ae17486b6802b 0x126a0cec5310c25 0x2ccc50c424b87ca 0xc760f98880854f) (w 0x27b2006c00d1185 0x121a192c39501de 0x198c182439591fe 0x1be08e806e87a3)))) (q (q (q (w 0x10b607184ed14a1 0xe6a24dc0eb090d 0xbc41d144ab8376 0x29a454a8326896f) (w 0x70c3a0455985d2 0x175e2d186d08ad3 0x15b22f6c24503bd 0x15b63b788f109da)) (q (w 0x257a30ec2f517d1 0x4644d646b780c6 0x11ec302848e8dd7 0x27f44b4447b8766) (w 0xaa2247c5df047e 0xf7457346fd80c6 0xf4651c83d08e83 0x230a3a1c3dd0ae1))) (q (q (w 0x250a006c00d0c7a 0xfdc243476f8792 0x1e4e26389fe8ee3 0x228227ec4fd1149) (w 0xf942b8479b8c7a 0x26e44ef83ca8f73 0x2420a43cb87ca 0x105627a80130022)) (q (w 0x10523ecc5cf0f19 0x23dc48c851b0a02 0x2274324800d114a 0x2274325886309fa) (w 0x7060e0800c882b 0x3227ec5050019 0x6f400641bf837e 0x13fe27f800c837b))))) (q (q (q (q (w 0x32224c4490019 0x140c00645018a02 0x13ee27d800c8a07 0x32226c44d0019) (w 0x71c006444b8896 0x13ce279800c838f 0x3227ac4f50019 0x6dc00644f789ee)) (q (w 0x6c60d8800c836f 0x320e4c1c90019 0x148400641c5838a 0x146628c800c8a0b) (w 0x3228dc51b0019 0x1454227400d8a3e 0x142e28a850a889f 0x294a167c1c3059d))) (q (q (w 0x167c14b45158c36 0x147e2df882a852f 0x74a01dc03b1099 0x12c42c141d383d6) (w 0x160e0e385048a43 0x146230dc2ad04d9 0x125a056c51b015a 0x14c44dd47f187ca)) (q (w 0x3e45df48078b3a 0x10141ff82130436 0xc941e4878313da 0x117c52f43258b3a) (w 0x20861098a7c87ff 0x105620a879b1139 0x1e6e22681c90019 0xca226ac4d50c25)))) (q (q (q (w 0x4f4082809f1416 0x1b04335804d0272 0x4f62268400813f 0x2f9a415c01318a9) (w 0x20e615d81ef166a 0x1ea23d9c0930f65 0x1c0a3d4c7d7110a 0x1ae44e447038232)) (q (w 0x90c51183e6909b 0x71c28d485193de 0x218e25d862490ab 0x290a386c70d115d) (w 0x2402435c0dd12f6 0x10543404881882a 0x224620a8a208d03 0x1c1a32fc4150cbd))) (q (q (w 0x105433c4707882a 0x19f620a867c8cf3 0x1c2a32ec4150cb9 0x1054351470b882a) (w 0x194e20a86528d47 0x2222206c4150819 0x10545604889882a 0x228620a893c913b)) (q (w 0x2be242fc41510bd 0x105408748a5882a 0x1a7620a869c821f 0x57222dc41508b5) (w 0x10541d8415d882a 0x6620a80188763 0xe2025c4150095 0x10544754039882a))))))) (q (q (q (q (q (q (w 0x16e620a85b8916b 0x22a160c4150581 0x1054159408b882a 0x105620a87ae8567) (w 0x11f23d7c1191625 0x15341d681e10e2e 0xf8c48547178a96 0x128c23b43e397ce)) (q (w 0x140443248c188aa 0xd9e50383669187 0x23161de86f50e0d 0x184a3f8c45f0fe1) (w 0x15b442648c785d2 0x20e606a88388adb 0x21362c289d90c49 0x236e23084f311b1))) (q (q (w 0x28240a7802d1475 0x3e40a4402d81f2 0x19454a8a0e91d7 0x4840e3814d1492) (w 0x1be046806e91ef 0xcc2480c1210e91 0x2641b6888902b6 0x107c00e82790032)) (q (w 0xdbc148829316de 0x1b8c33286c911f2 0x237c16d86cd0da6 0x244a00cc1f711fa) (w 0x72404a40998c4e 0x18f4458415b836e 0x242e1f28a7886db 0x18e2136c26d0c69)))) (q (q (q (w 0x56445a491394c2 0xd4c1b6415582aa 0x1fa418f436d8e46 0x5340a78105061e) (w 0xc7e1b48399072e 0x18ca1b6c36d115d 0x109400643978a02 0x16f248ec51b1233)) (q (w 0x6fc04a45bd85d2 0x7b408c898c837f 0x3c407386e883db 0x94011830681cf) (w 0x3a408c85588047 0xaac1a98bce804b 0x7ae0f588b481e3 0x115c22c80e108e2))) (q (q (w 0x23c44ad847508fa 0x1384275870a8557 0x8406784750002 0x150457686050a52) (w 0x163c1d9853b1092 0x16dc0f540218976 0x117c45f41eb8b96 0x11d62d1897c88e3)) (q (w 0x2372294c01f148d 0x19245f5453b83f2 0x198e33189148ab3 0x14fa385c5df029d) (w 0x38607083bb169a 0x2dd221cc4390be9 0x2b421d453f8486 0x194e329866c9093))))) (q (q (q (q (w 0x19b61a383531089 0x175a46ec5310a99 0xb1c2ef45d7842a 0x245650b8920858f) (w 0x1d2411381050a51 0x8f43dc491f8f72 0xce449f493d8a6a 0x7bc2cd89e68673)) (q (w 0x251e22685049287 0x7144b5c44d0019 0xe2415685a892eb 0xe2631a863914c2) (w 0xea24bbc28d06c1 0x262c04a497b88c6 0x123c37e498d838a 0x23524cdc2691323))) (q (q (w 0xe6c0e389ad8c92 0xc1438e49c78aba 0x273e0f080c7005e 0x48404a83b7138d) (w 0x2a5430789d1023a 0x27464f289c78f42 0x13c44e8837f0bd5 0x183c4e3808f0486)) (q (w 0x514017888a93a3 0x70c30889d10242 0x17ac278488b938e 0x70c0a743ab8756) (w 0x1f7c07184ce89e3 0x232445d88af1012 0x13c2267c825112a 0x271c04783ab005e)))) (q (q (q (w 0x27d41bf83290232 0xca6121888b13e2 0x80c29a85eb0f39 0x27d44f8837f0652) (w 0x23c0f682431116 0xdfc1d54329938e 0x94102821113e2 0x23c19482e913ea)) (q (w 0x1e82012c243138e 0x94031826713ba 0x90c2ae899b0aba 0x26441308786804b) (w 0x9864c088ae8423 0x177c2b48a370291 0xe6c5bd895c84cf 0xb1e163848e8653))) (q (q (w 0x47419189e50129 0x123e3c3899a8757 0xeae247823f0755 0x532247c0690299) (w 0x84610882c70756 0x9740318a950655 0x228c46a42c78422 0x177c163814c8757)) (q (w 0x81c1f444f192d2 0xfb4012872d0abb 0x84401784f10232 0x2574194832304e2) (w 0x17ae0a784f1023a 0x22ba3ceca950651 0x2ecc4d1488b9636 0xac0318a951323)))))) (q (q (q (q (q (w 0x222c464402b8422 0x2ecc47f8215090e 0x9445d89a313f6 0x28408c821103c2) (w 0x70c54a84f1027e 0x13c2015c02b0bd6 0xeaa015c02b0242 0x235209fc2f50232)) (q (w 0xbc410881d50746 0x13c60e383288757 0x17ae4b485df0289 0x1cb40178bad04cd) (w 0xeae09f82110756 0x2841bd8b431321 0x225454982670ad2 0x28a440440a18056))) (q (q (w 0x28406382610406 0x14e4464802508da 0x4fc18a882505b6 0x13c2050c24d0422) (w 0x243446a872706fe 0x22bc0718a570daa 0x1f7c1d588570142 0xc45d806903c2)) (q (w 0xc54412802b112a 0x2861268211027e 0x12ac09fc37f11a9 0x1a42f5811d12ba) (w 0xae050802b112a 0x28401589fb00f9 0x1c3c393402b827e 0x4fe4b489ea8143)))) (q (q (q (w 0x17aa133c3e90049 0x99a1bdc11901d6 0x53a133c211040e 0x8541f443ab838e) (w 0x13c601282110957 0xdec27882670085 0x46445188b284cf 0x157438444f185ea)) (q (w 0x13c42558211004a 0x99e108802504ce 0xbc32481c71525 0x157649288b28957) (w 0x1e722b4c2db1451 0x2a4c0798085059e 0x2a542d282ae9117 0x9444581c30bbe))) (q (q (w 0xabc1bf89fa855f 0xfec1e181d70406 0x84412f826511fe 0x11343ce41d78ce6) (w 0xc1f58401038e 0x19240154203804a 0x12ac2ae81d70406 0x75e015821104ce)) (q (w 0x254138832313c9 0xdec021420392ba 0x9961be87508087 0x8440ea87871349) (w 0x17ac08e820283ab 0x8440218203805e 0x842021c1d512c2 0x80e0eb89610406))))) (q (q (q (q (w 0x1c22133c25b0735 0x754021820309e2 0x177c133404383ae 0xaa0eac211047e) (w 0x13d400841d78a1a 0x26b42a286330a02 0x29ec05f83650c26 0x25640738211061e)) (q (w 0x8ec021846d03ae 0xdfc017825b04be 0xc3c0ea832106ee 0xe6a05fc2110bd6) (w 0x96c2ef80bf0646 0x273a05fc211047e 0x299416d871f0dae 0x144c1a083df108e))) (q (q (w 0x84c2d1871d14f6 0x9c423680250c2a 0x41405f826512ba 0x1294108802f0232) (w 0xaa2073c02b0086 0x2c6c2898401089a 0x23fc38080e70de6 0x9944ae804303c2)) (q (w 0x46401283eb017e 0x71c0a7802f027e 0x5f44a340e78422 0x71c0a78329152a) (w 0x11b4073820514f6 0x53c09f81190086 0x81c1f48211038e 0x9c4108802501ce)))) (q (q (q (w 0x192405f826512ba 0x2444ce40438056 0x10c001812113e2 0x1bf2001c025017e) (w 0xc13182c70282 0x192c43040038422 0x21ea021c003004b 0x3d41cf40bf8586)) (q (w 0x3d61518a9c81cf 0x7344f3413f87d2 0x124c150803b0c12 0x89430a8403168e) (w 0x182422e830101be 0x89436b82d50926 0x12bc28a875b0ece 0x1820a0c61507be))) (q (q (w 0xa52030cab7015e 0x12620e6c8bb0006 0x7560e6812108ce 0x25443886490389) (w 0xc0b08195047e 0x80e5b98a0e83af 0x174536812103ae 0x4844b181d50e42)) (q (w 0x80a0eac003039a 0x25920ebc1cd0242 0x2cf40b081c50642 0x5860e681d70242) (w 0x75e03181c50299 0x75c4b2848f1155 0x58446789f10486 0x7520b0c1cd0242)))))))) (q (q (q (q (q (q (q (w 0xcc20b0c1610c9e 0x22820e6c6070bfe 0x220eac15902a6 0xfa2101c4fb09e6) (w 0x2bac03f80b1089a 0x157c0f087e8840b 0xb2c10242119636 0x2c42268042840b)) (q (w 0x11b408180810422 0x75c08c82cb02c2 0x10a040c14f018e 0x10fc37d813d0282) (w 0x1bcc39685790102 0x9341f58205074a 0x18ec0b0848d0626 0x4140a7808d078e))) (q (q (w 0x1e52021c1d70232 0xf1c0218243154a 0x10e0eb8119011a 0x134402984e10ca5) (w 0x1bfc38783f51182 0x177405884030882 0x1fc3ef83df0946 0x225422a8561002e)) (q (w 0x2604457872d00fa 0x15d42d1864b1106 0x7b41348273044e 0x4640638043041e) (w 0x9340eb814f020a 0x18ec00f8161025e 0x2341e382cb012e 0xcac1db8a368087)))) (q (q (q (w 0x12344af8a610c1e 0x1cb2029c24302c2 0x2541e380bf041a 0x235203fc119023a) (w 0x1fc0a640819226 0x1ba2021c0430c96 0x1fc41e8a610c3a 0x2fc106823f078e)) (q (w 0x7144c5864b012a 0x28f40a440438086 0x47417480e900ff 0x2344b2806e8207) (w 0x95a037c11d05d2 0x161442687670d82 0x2a5c1fc800c8283 0x19340a084a5117e))) (q (q (w 0x3e402382451166 0x2cf40a4814d0752 0x259411387f900de 0x47404682e91746) (w 0x502037c1030b7a 0x53445f8047094a 0x6543fc811d0932 0x2cf43744141844e)) (q (w 0x40c08e814113d2 0x2c4c2de819500de 0x4741748327023a 0x22cc07c807e80df) (w 0x16f408e82e900de 0x243a037c5bd11aa 0x14c4463407f85d2 0x47617489108207))))) (q (q (q (q (w 0x14120a0c3e70ae5 0x173c008419589ea 0x8ec499895e8423 0x81211fc00f05e6) (w 0xac43880610c9e 0x83454c83eb00ba 0x252030c161091a 0x2fc030820596f6)) (q (w 0x812030c05d041a 0x81602e820d017e 0x1f420180a10fbd 0x22bc0a6814f020a) (w 0x18ec02184a900b2 0x2bac2ba83e700ba 0x22e40158871040a 0x22540b083df091a))) (q (q (w 0x10c2fe839e8087 0x81449982270486 0x1cb4030872d00ba 0xbcc35b823e8087) (w 0x17bc4af406191aa 0x235402182f50232 0x193c0e2404380c2 0xbd44af804300fb)) (q (w 0x1fd4015887111aa 0x8160158c308143 0x17410680bf131a 0x18402180a10e5a) (w 0x6f43ef40438fea 0x15a406380e31526 0x2d0c31d8857115e 0x21c430882e905e2)))) (q (q (q (w 0xfac02e894b0056 0x1860028161091a 0x71409e8031029d 0xfac102806112be) (w 0x23540b0848d1532 0x146a050c05d1012 0x9b446a40bf89b2 0x8143fa413d811e)) (q (w 0x133c2818082841b 0x834073863b03fa 0x17413480ab08da 0x2440489ef1192) (w 0x123402180a107ce 0x90c25b816702c2 0xac43888d5027a 0x20e002808d0fea))) (q (q (w 0x20c45782611719 0x9a405180070012 0x1fd402e813d0486 0x16602c88ae800f) (w 0xd431d80c712fd 0x16423683d501ce 0x2ac05180070822 0x90c4f782691192)) (q (w 0x20240158871027a 0x2841f3889500ba 0x1fd40b0848d0086 0x16fc5b1857a800f) (w 0x16644a88c907d2 0x2752003c0070101 0x18c11d872d04c2 0x20646a8bb312be)))))) (q (q (q (q (q (w 0x9a2041c53503a1 0x18c1378083027e 0x23545c384b712be 0x31c2b4863a8143) (w 0x284549894b007e 0x2ac39688570106 0x9a430e84b7087a 0x1234457808104de)) (q (w 0x18c5c3880902c2 0x21c446a8bb312be 0x20dc3ef403f8056 0x2062b480c701c6) (w 0x23543758b0d0745 0x29f439640a19766 0x19141ed88d28147 0x28c24880af0802))) (q (q (w 0x14dc02c8081104a 0x23545d9895f00c6 0x28442b803f08da 0xfac404802b10e2) (w 0x124201fc161091a 0x2ecc46a823b01ea 0xfe01f88c90142 0x28c08c812506c1)) (q (w 0x257c031803f0e5a 0xac05088d51766 0x1874041872c807f 0x2e1c050803f0486) (w 0x1fd446a80071766 0x112c45340078086 0xd8427e85050c66 0x1914469864f038a)))) (q (q (q (w 0xac46a895f10e2 0x235403e895e807f 0xbc0a7802b10e2 0x1c18a803f0e5a) (w 0x23544af80630086 0x1f40a2403f8fea 0x1429b82230bfa 0xd82002c00f0232)) (q (w 0x49400288c90426 0x18c01f800f0232 0x21c400388d512be 0x1602187f50056) (w 0x174007c1c5029d 0xbe1028bb3005e 0x1f7c45784ff1519 0xb3401d80cd01a2))) (q (q (w 0x9f43278061112a 0x1cec365829104f2 0xbc0298ba90ad2 0x14e400b88c90b7e) (w 0xbd41798bb30c76 0x215c002861105d2 0x23540b083131106 0x1fd40158871057a)) (q (w 0x1c0f080431012 0xb342028894800b 0xcc46483eb0b7e 0x89c121825d04be) (w 0x1bac1d180a10a72 0x1c0f0800505e2 0x1fd446a8161091a 0x267a002c0431012))))) (q (q (q (q (w 0x135a003c72701c6 0x257452c401789aa 0x21c2015c37d152a 0x143df8ab90e96) (w 0xe6c0e08364800b 0x13d42808876805f 0xee27c89da8067 0xfe38c86d71611)) (q (w 0x11d2021c63d1015 0x192c40440538a66 0x1762d0893c80b3 0xb7416f80230839) (w 0x18617f8b711536 0x4a40608093147d 0x2024325880080fb 0x16840154081924a))) (q (q (w 0x204406402b8486 0x20e31e88088103 0x2ec1ca40a19016 0x166c56540a388be) (w 0x14a414f82368157 0xb6408887610a42 0x245c47a40af9206 0x14c42ec85528177)) (q (w 0x33629982f68183 0x122a068c6b30cbd 0x56c28d40e781f2 0x192450b80f596d2) (w 0x2004404880d0142 0xd4c40040a180b2 0x194385412580b2 0x494021413d81f2)))) (q (q (q (w 0x1e6c4d340439012 0x200440486490c72 0xd64400412580b2 0x1d74344405980b2) (w 0x1f1c50a88e1027f 0x49440184bb00b2 0x201430c80831016 0x202402187fb0142)) (q (w 0x10e40680810ffa 0x20fa02cc1fd0a81 0x89c2944081800a 0x4c422d84928107) (w 0x2861f883f30886 0xf044f0841710c9 0x62432b4125875a 0x9fc3148931065e))) (q (q (w 0x21d2098c2db0816 0xf7c4f7882d015e 0xf9c09281310142 0x1bdc35889b110d2) (w 0x32406380d90caa 0x89436b86870602 0x1d940f481fb0dc6 0x18944f3875b0ece)) (q (w 0x25243f5886d0b2a 0x5a443884c71456 0xb6c42e878907da 0x204c00f834d108a) (w 0x286021835906ba 0x1d7443884af0d11 0x21b2057c01f11c2 0x21a4057821d18a6))))))) (q (q (q (q (q (q (w 0x3cc2458a771366 0x204c05087b10a12 0xd341ae8359108a 0xd6443340a18086) (w 0x21c2050c0a1015f 0x162402c40d986b2 0xafc22f8868824b 0x23e428f85890966)) (q (w 0x3cc5c087b10da6 0xb6c2848169018e 0x29c2d6834d108a 0xd7440981fd0c92) (w 0x253439d413186b2 0x4c424583ad024a 0x204c1a688450a12 0x29c2d6835906ba))) (q (q (w 0x236c43e41258c92 0x1424053812510da 0xd64430864906b2 0x10c05080af01b2) (w 0x11841d081348143 0x2192057c60d08c6 0x184a06cc5cf12aa 0x11b405083610ed6)) (q (w 0xc2c309412588c2 0x17440188543024a 0x173c432846101b2 0x118431884830c62) (w 0xc60da85cf10ca 0x6fa06cc01f1331 0x13d446141258362 0xecc57282aa8263)))) (q (q (q (w 0x172c2db88f10b1e 0x62606a8a0282cf 0x10a0dac67b0c8d 0xd2c02141bf86ae) (w 0x74605f862e838b 0x26820fdc33f0085 0x10a102c8510486 0xfdc28c420d8bf2)) (q (w 0x285c5a489270447 0x8ee15289f4846f 0x1d5211fc52b1459 0x2e6212bc89b09fa) (w 0x10a12bc2570a02 0xb6c5a9420f841e 0x8bc06a8bc484b7 0x1edc05a88a8845f))) (q (q (w 0x374253868c84bf 0x441d342638222 0x10a004c0130012 0x2f408042098412) (w 0x99610d8afc8203 0x10245fb81430a09 0x1d8425388168287 0x95a133c4550222)) (q (w 0x117c016426989ee 0x27a4531402d838e 0x484524824b00be 0x17e44a88bb14da) (w 0x6be33e86a9035d 0x9b62f0827b0b55 0x8ce1b9823312d9 0x25ec1f387d500a5))))) (q (q (q (q (w 0x1b42029c45f08c6 0x10a137c21b0b3a 0x170c2a98217842e 0x140414042718b5a) (w 0x84c141427b89ea 0xa0e1ad80428503 0xa563d8864b0f7d 0x1f0a150c59510c5)) (q (w 0x3d613d829501ea 0x58a13dc9250f85 0x48c26b851b036e 0xac11d412388ca) (w 0x19e45518a4a8057 0x3d20dbc66f00aa 0x9ec3d8823b8c9e 0xa5631e87c084f7))) (q (q (w 0x21a4430823710cd 0xa8e25f84c706ae 0x3e451d83a1090d 0xaa61b6881c854b) (w 0xaae3068b430edd 0xabe0a680b9029d 0x8020c7c191031d 0x10ea049c0930366)) (q (w 0x646006851b084a 0x19ec15ec8e31485 0x18ac34042c3803e 0x1b3c0d2819f06e6) (w 0x35c170838f11e6 0x13415c419f88aa 0xae61a78042834b 0x10a163c3490085)))) (q (q (q (w 0x86402142cb86aa 0xb362e880428433 0xd8a16ac28d06c9 0xa3410f42f3851a) (w 0xbde2ea8042843f 0xa2a185c5d30085 0xa34144428b851a 0xb4e14682d28513)) (q (w 0x10a164c2c90085 0xa342ec431586be 0x21614680848643 0x10a194c9bd0085) (w 0xa3456742c5858a 0xb4614682d08657 0x10a19fc51d0085 0xa340bd43498aee))) (q (q (w 0xd2e376804282f7 0x24ea110c28d0441 0x2654021434f851a 0xd5e2a7804286ab) (w 0x20aa1adc4c10085 0xa343d9435f851a 0xd8e34f804286c3 0xba060c28d0181)) (q (w 0xa34050402f851a 0xd96146855a8143 0x10a03ec28d00f9 0x88453e40438546) (w 0x10ac2178482851b 0xdb64bd84868547 0x36e1dd80db1425 0xdde22c80cf08ed)))))) (q (q (q (q (q (w 0xdee00f86830f61 0x8f410383371539 0x219423484130c72 0x1fac298819d0bae) (w 0x165c2bf8a2710c2 0x21cc43a85750b2a 0x8d219bc64b0c7a 0x10d4358826d0bba)) (q (w 0x22d430186070fd6 0xf8c0f081e90caa 0xc1c011830111ea 0x1d7c39e86d7168a) (w 0x18941d6875b0ece 0x25c4252801509d6 0x16b442e878908aa 0x173c43284c9059a))) (q (q (w 0x7c31e88730c66 0x18e2011c64b0f9e 0x18e20f4c465158a 0x192c43a8337066a) (w 0x219c0718022846b 0x7a443482350672 0x173c432834d0f9e 0x21d431e88730c66)) (q (w 0x192c4db40238c96 0x8d630c82b083d3 0x21cc27a83890a35 0x192c43a86490c7a) (w 0x7a60f4831311da 0x9b63da80b51119 0xac63e080b51161 0x16e219bc1ef0d2d)))) (q (q (q (w 0x13d412b43398cba 0x13b401f847c84af 0x256c030403f81ba 0xdf63c9889880c3) (w 0xe260f985c91095 0x1f321c7c2e110bd 0xab44c643959512 0x27cc00187c4873f)) (q (w 0x1f4c3b386d70f52 0xe8e16d87df08da 0x1f841d2c63d0fbd 0xeee2248504876f) (w 0xb760f282dd13cd 0x95a1e0c4470f9d 0x1043ad42578c5a 0x213a020c7df0fa6))) (q (q (w 0x31c020810514d2 0x1ea418087e30f8a 0x1d9c3e586d714e6 0x11b40df87d30746) (w 0x1f3416d801f0fbe 0x2b22020c7df13a6 0xe8e3e487df0c96 0xd0c3e740418082)) (q (w 0x1061db84470082 0x1a402e824b12e5 0x10ac19043b78b42 0xf1e22f85e68787) (w 0xf5607780ff0f29 0x2421edc2ed126d 0x4f2048c927046e 0x2614152408f811e))))) (q (q (q (q (w 0x29da09ec3c901f2 0x1f3416d8301018e 0xd4c4ab87550f92 0x1d9c36b87e31892) (w 0x1043eb87df0fa6 0x1063ef89d70782 0x1f82152c2b50471 0xad61e083a5037e)) (q (w 0xf0415a821d0729 0x1f6c3e987670dae 0x275c1d187df0082 0x237c1f740418fbe) (w 0x79c1968238856b 0x256c116829b15e2 0x7cc3b3875d0d82 0xd44020429b8b7e))) (q (q (w 0x7060e08040865b 0x23521a8c3150081 0x7bc03c40f181e2 0x38c1e840798576) (w 0x19540db439589da 0x16b415f88cc836f 0x285c0538b4f08be 0x290c25988b3117e)) (q (w 0x23544d685970c4a 0x20e444c81ef003e 0x23843ae86d311f2 0x3c441480d517ce) (w 0x22fa1d2cbd10747 0x12ec252889911ee 0xd9421386bc8783 0x22cc50b80a70a0a)))) (q (q (q (w 0x71c466851f0782 0xf46078882911aa 0x226445f875d0a29 0x236c09188e1132e) (w 0x216c00989f308c2 0x2d741a185cf0dd2 0x235450b80a7122a 0x2f9a091c0f11052)) (q (w 0x7c07183c1122e 0x22ca1e0c0f11052 0xf442cb83c10246 0x2f444d6816911aa) (w 0x30b443a83a50f86 0xe961ac80408247 0x48c616887517a2 0xf060df88748247))) (q (q (w 0x192c43a81230ad5 0x12091c84311aa 0xd0c43a83d18c96 0xf7e091884317a2) (w 0xf4609183d11085 0x15fc466802b1131 0x12fc521851f0b2a 0x1f0c0788829003e)) (q (w 0x210c09187f90006 0x236c1be89ca87c7 0x7c2e786bd08c2 0x20a409187f91086) (w 0x12cc238437d81e2 0x7f428f8589057e 0x29c2d6837d119a 0x1d741f188b3142e))))))))) (q (q (q (q (q (q (q (q (w 0x19ec36988e111f2 0x1040df87c311aa 0xf4443a83590006 0x1fe442180f11052) (w 0xdf61ef885b0246 0xdf446b863d0009 0x102091c1231086 0x23bc029437d89fe)) (q (w 0x167c12185311396 0x26b4091405393de 0xd361a680408247 0x1564325885510e9) (w 0x3ac4c243d18c92 0x26e2075c3c911f6 0xf445e743df879a 0x235c32583c087a3))) (q (q (w 0x247c45f43e38c7a 0x16542988899033e 0xb0c48185750afe 0x2c2402086cd0746) (w 0x12fc1a1885b06b2 0x192c43a81bf0246 0x2f4446680f11052 0x4fa0cfc3d10f86)) (q (w 0x236c47088990efe 0x173c06a86bd11ea 0x22cc05080a70082 0x192c43a81bf033e) (w 0x20a400f88cd17a2 0xf443e1812301e2 0x117c15f413f8c92 0x12cc36988bf11f2)))) (q (q (q (w 0xb6450b851f1236 0x22cc2c486490246 0x16fc078882903fa 0x2f3c1e887c3027e) (w 0x2d41e0419f87c6 0x67c43581fd179e 0xf443e18589003e 0x3c4414812305b2)) (q (w 0xb2c02040f1827e 0x3c607888d48247 0x2eea079c0f30081 0x10209fc063055e) (w 0x1034361419f837a 0xb2e00f860a837b 0xce20b3c1670041 0x18bc13c815902a6))) (q (q (w 0x1b9c3b9832f0662 0x109c57943398c4e 0x3f607e804086b3 0x3c21d1c01f15a5) (w 0x18e407843c18c6e 0x9a60b4826887a3 0xf8e27a850117f5 0x22ba12fc25f10d1)) (q (w 0x9b443043e98e46 0x1fac05a87ee84db 0xfc650b875287d7 0xcbc198827903a9) (w 0xfce06b84ca83ab 0xfd629385b70a79 0x1f9c35584bb1285 0xfde40788351062))))) (q (q (q (q (w 0x8021fcc9170369 0x7fc0f543fb931a 0x23c44ad816683d7 0x26bc09541678976) (w 0x22d2095c1931212 0x1c6a0c9c27d04fe 0x171c31742bd857a 0x5640de440189d2)) (q (w 0x5661978331050e 0x225a0dec5971355 0x16543fb88cb052e 0x21ca143c5970b12) (w 0xf3410642978562 0x11243a9865a841b 0x4043ee42b18a32 0xd9c22f89af1826))) (q (q (w 0xf36123856e8203 0x13ec24184230a31 0x1dec266845f098a 0x24d40784403825e) (w 0xc5432580a0880b 0x24408040a1897e 0x24650b812f0a66 0x24425680b90931)) (q (w 0x28422f8c13135e 0x1dec2018a1707fe 0x24626284cd025e 0x246048863d112d) (w 0xfc2050c5e501e1 0x10205cc0a70b9e 0x1184463410184d2 0xc5607c8a6a84d3)))) (q (q (q (w 0x3ec05e830d1521 0x62441240bd83b2 0x14cc105897c81f7 0x1efc25c88e8861b) (w 0x286c54e872c8807 0x9f4297440b95fa 0xb8422a807704fe 0x22ec14982910c3e)) (q (w 0x24bc12581e1107e 0x17f439683110166 0x2bf415c879f1106 0xcf442b853104de) (w 0x92e464813d115e 0x1c142a883c50641 0x1de4365824b0416 0x189c276862f0eda))) (q (q (w 0x215c45782bb0b86 0x15d419e813d0572 0x2324298862d01e2 0x3a09ecbd90b1a) (w 0xe1c078400f80ca 0x92e15c8bd880cb 0x2f221c3c28311a6 0x121209ec57d027a)) (q (w 0x3c2206c46109e6 0x3545f3441792ae 0x189c16d8ac2883b 0xe4c1f44425803e) (w 0x10f631a80f08877 0x10fe08280c70f21 0x660208019187d 0x1021a2c3450081)))))) (q (q (q (q (q (w 0x297407842c7858e 0x25740d98ad08883 0x28920d9c06916ce 0x270c2c088071282) (w 0xc841a784270286 0x15d41268941050a 0x270c2c088070792 0x11b413080bc8287)) (q (w 0x278451240bd83b2 0x118446d8613017a 0xf2429887830286 0x5da0a1c9c30b02) (w 0x3c20ecc0d70352 0x1dc0aa4443924a 0x8ea0bac17502ee 0x18ca0bbc43b016a))) (q (q (w 0x111e39f82f70a0e 0x301222cc2cd1191 0x18e40a88369039a 0x1b8c47c846109ae) (w 0x237c0fb86cd0da6 0x11422384f908b2 0x7362d6823b01e2 0x2c2c0e681c510ad)) (q (w 0x226a0e6c64b088e 0x4bc0e6423b89e6 0x8ea0e6c0b50876 0x494020423b89f6) (w 0x43c0ab8676824b 0x23145a5845b0c0e 0x14f40f388bb053a 0x2f9420f8b6f07ea)))) (q (q (q (w 0x8dc56c81a504a2 0x225433286c911f2 0x107441c86d50da6 0x16b415b81ef01aa) (w 0x10ec05381cd1106 0x1e7c3278bef016a 0x3c402288c90b1a 0x23242c680190c96)) (q (w 0x1140e682b71106 0x10ec32780a70b5a 0x192c0788bef016a 0x1040bc851a8033) (w 0x236c50b88951072 0x64624873f127e 0x1145f781cd0c9e 0x2d421d864b01e2))) (q (q (w 0x1164bd849a8033 0x5844f7848d07cd 0x3ae15580ea82af 0x2ee41180d50175) (w 0x50629883250281 0x2420b0c5a30501 0x6fc2fb4091898e 0x69614e8ae082f3)) (q (w 0x24120e6c4bd0bd1 0x14c4137423781fe 0xa06071895084df 0x23120e9c2e503a5) (w 0x13940ec42ab873a 0x5ee00c817a83b3 0x293a045c4a70115 0x55c10242e58c32))))) (q (q (q (q (w 0x98e00f8262840b 0x8d2133c61f04cd 0x15fc14342358966 0xe7625d88e4850f) (w 0x10a223c0190df1 0x187c01e40438966 0x42e24a810a807b 0x3c21bfc37f01e1)) (q (w 0xe34078437986f2 0xe061c080f0871b 0x102078c38301e1 0xd04020435d86ba) (w 0x6ee0dd80408683 0x1020bec17d0081 0x140c020438389ee 0x6c60d8804088b3))) (q (q (w 0x58a020c17f0081 0x5a40b2416382d2 0x2160b4808482cb 0x72a0bfc16905a9) (w 0x5a428541cb82d2 0xbce0b482f285ab 0x2520b4c16912ed 0x6c628d80ad0362)) (q (w 0x117621e861b07a1 0x2c2238c4050ec1 0x60c5064475889a 0x10f20c1c4bd00a2) (w 0xeb401d44838aca 0x121e2d6882f16de 0xa8e22f82a307fd 0x29521ffc4d90711)))) (q (q (q (w 0xdf424544918962 0x7dc331449381e6 0x7dc4e08b6e892b 0xa4413a87988937) (w 0x20bc05c832b043e 0x1c84122899708c2 0x285c48a85ad16d6 0x12bc1f48861014e)) (q (w 0x18943248873094a 0x2384364875d0c7a 0xbf412683070da6 0x9d64388597003e) (w 0x1bc436b8b450ca1 0x189420d83bf0ece 0x11542528971002a 0x1e24430878307d2))) (q (q (w 0x21b4438801f10ba 0x2f7c0e288728837 0x1b5c18082db108a 0x106c25786250ece) (w 0x7dc0f781f503ca 0x165c00f827503c2 0x3641f4427590e2 0x19243ae80a70837)) (q (w 0x211416d830111c2 0xb343c58861038a 0x21b40f781e110e2 0x3cc4d744a383ee) (w 0x21c42518c42894f 0x117c20d88608947 0x23843ae84990e92 0x21a409084a3060e))))))) (q (q (q (q (q (q (w 0x1e4213ac87104ea 0xf443a48369020a 0x129406c886910c2 0x21c447a88e10eba) (w 0x18444b782908837 0x26d43f982bf0c1a 0xcac10f82270916 0x2dbc243822d075a)) (q (w 0x29c2d6803110da 0x189420d83e9142e 0x1b2447c875d10e6 0x238431e86490cca) (w 0x9d441688f50da6 0x165c00f82fd049a 0x263c432421f90e2 0x31c53b8a170916))) (q (q (w 0x19244388c43043e 0x95c28d427590e2 0x1a440cf863d10e6 0x87c13a83e901c6) (w 0xdf4242421f90e2 0x1fc4434427581e6 0x12fc25983e9057f 0x16440fb8b9f0122)) (q (w 0x106e10f87b110e2 0xfa443483e50051 0x24425f84b30b3a 0x2bba014c7b110e2) (w 0x1824000847909a2 0x37438d888503ea 0xdf45fb40018192 0x1e0c1a580ed083a)))) (q (q (q (w 0xfb400083e911b6 0x1a443d8885d0f12 0x23c43b386d705ba 0x21b401486250eba) (w 0x93410f85ad0836 0x1ec2064c01f10e2 0x3b6430821f02f6 0x1b0407682cd1885)) (q (w 0x21b401486250ece 0x93410f85ad0836 0x165c064801f10e2 0x165c43840c990e2) (w 0x6b4140887283eb 0x28340c1809f038a 0xb5c41688450d4e 0x2afc553800103de))) (q (q (w 0x23c438d88851612 0x1d9c3ae86d70cd6 0x3740fa82dd0c4a 0x7c42e878907d2) (w 0x14dc34887b110e2 0x6126821f0052 0x154c390890718a5 0x4140f0882d13d2)) (q (w 0x14c409c830711ea 0x27c06a82c6813f 0x21ca04fc53106c6 0x211433d8bdf06a2) (w 0x19ac36080ed013e 0x14439787670dae 0xa4000880710c2 0x87c3d88871003e))))) (q (q (q (q (w 0x2eaa000c0c9049a 0xdbc0558bb90532 0x181c16f86c112b6 0x1d9c3ae8a8305ba) (w 0xdec263843700a2 0x87c3d8885d0f12 0x21b40fb88710b22 0x1b5c03040298002)) (q (w 0xafa030c7670eba 0x11b403086250966 0x2184438801f0f12 0x18415e83e880c3) (w 0x21b42c881f70052 0x7c10f87b10002 0x8c436400190e2 0x2842011c6250b12))) (q (q (w 0xa60fe80e3133e 0x22ec42b825b1049 0x14d45454061915e 0x2ae39f8864813f) (w 0x32607883810129 0xb9444b40ed80c6 0x4e646987f71196 0x35c3ae88f10739)) (q (w 0x234c46588970c4a 0xb8411a41838f82 0x11544a28624835b 0x2d421d41f58c2e) (w 0x600087ea843f 0x96e47387351535 0x210214cc4811741 0xb6c16c88590a7e)))) (q (q (q (w 0x20841378744857f 0x9ac19082c8858f 0x84c0b088dd052e 0x93a135c531064a) (w 0xc6c378829f0d5e 0x1b5c37083bf12f2 0x2994131871f0c56 0x37422a811104ce)) (q (w 0x22c26889530e86 0x185c298845501ba 0xd3c1ad408b8966 0x22c440383c9050e) (w 0xac15f88410116 0x9ac413801910e6 0x165c3fb87a30f82 0x165444b87b9117a))) (q (q (w 0x162446585310aea 0x81c3a2408b8afe 0x23d2127c30316a2 0x89c29486db11c2) (w 0xabc0638105049e 0x21040e383ab091e 0xeda127c06903da 0x93c5ea426387be)) (q (w 0x19242ba8827049f 0x232c2cb87f70afe 0x99e2ca88970b12 0x99c288823d058d) (w 0x1fdc2c488cb0afe 0x99e2ca88970b2e 0x237414b83210571 0x15d4192821302c2)))))) (q (q (q (q (q (w 0x225c2c488cb0a62 0x165c3fb82670b2a 0x134437241618afe 0x22c43378455140a) (w 0x6c04d897d00ae 0x1b644bc813703c2 0x238416c88971196 0x1b7c34a86db11e2)) (q (w 0xa1a00dc1110a52 0x35406e88b106fa 0x209c13387c10c92 0x12cc00d409b82c2) (w 0x9744c9401b8c32 0x175c1d441378f06 0xf9424b826b88ce 0x209c04d801b117a))) (q (q (w 0x8f4121884102c2 0x99c3e0808b044e 0x232c29887f7112e 0x16242bf85970b2a) (w 0xcf442c408b8aea 0xc6c29482e1104e 0x290c04dc75b1206 0x179c4588297020a)) (q (w 0xf9430c8227026e 0x1f04298823d04d6 0x22c121884104c6 0x26c14b41619196) (w 0x1f0430c846d1486 0x21cc0dd814c8137 0x209c458864d0f5a 0x240c2948105049e)))) (q (q (q (w 0x209c25286250eb6 0x3ac03482c71162 0x8f411385a30116 0x53612188410c32) (w 0x209c3b880c70035 0x84c12e840912f6 0x1e0c1e488ef026e 0x1f04088809b1162)) (q (w 0x21040b088bd029a 0x22c113823d0486 0x14c43fb88970b46 0xafc4f3401b9196) (w 0x84c413801910e6 0x26e259878303c2 0x1d6c112874314c9 0xac42081110c4a))) (q (q (w 0x12cc04d88b1052e 0x22f430b808b0f82 0x1fdc44b85a30f72 0x2c5c0a3402b8a62) (w 0x67c4c380c707ba 0x1b5c3248a1511ea 0x18943ad8767044a 0x22c44208827094a)) (q (w 0x3ac03481ed0a22 0x1ee445e86170056 0x168c04585310036 0x6e3fb88971196) (w 0xae19d808d02c9 0xb4a04dc0a10781 0x4de1e0839b0142 0x14434189890b25))))) (q (q (q (q (w 0x9243a086be828f 0x9340f08549157a 0xeb42cd8051098e 0xc8446e414d8a62) (w 0x59600c863a82c3 0x2ba4464858b1129 0x1e543088c12849f 0xfa40b282ed05de)) (q (w 0x49a12ec393016a 0x193c10141818302 0x1e541c980b507d2 0x59412e82ed05de) (w 0x976177887e8407 0x2322133c64b1191 0x110c41d42878c7a 0xabe32488c8853f))) (q (q (w 0x21b414383531195 0x13d4319428784ce 0x140215fc8c90c92 0xafc0dc8633055e) (w 0x2ba42248518855f 0x71c1dd8892857f 0xb0c31287bb0976 0x2854470875d057e)) (q (w 0x14041438823003e 0xb1e06483d0857f 0x2152169c4f510a9 0xaf216bc2af0c62) (w 0xafc0dc42bd803e 0xabc0df8365074a 0xa7c464834310a6 0x2ba404880ba8373)))) (q (q (q (w 0x2ee1438823003e 0x1b3448182db08e1 0x52c45b42bf836a 0xa1c41180bb057e) (w 0x22b414f885306ca 0x232416b87bb0372 0xabc1a183a5037e 0x21b205dc8c90c92)) (q (w 0x58a05dc0bb04ce 0x146a0a5c51b1316 0x109c20441b9833e 0x2ec31e88ca84cf) (w 0xa1e15d8ab08177 0xb1a05dc0bb1191 0x2844c6429f8f36 0xafe31e8bd8855f))) (q (q (w 0x2ea0dcc1010371 0xafc0dc42d78b1a 0x3645ca89e68373 0x7dc2c883b30976) (w 0xb7e15f8bd485bb 0x21c42368645052d 0xd7400c8824852f 0x3d43e042e581ea)) (q (w 0x21c417284c285db 0xb9631e81b98372 0x10f41e882ad0361 0xab6172887304ae) (w 0x6e6156864b0371 0x10f428d839f07a1 0x7dc5bb82ca855b 0xb9609882ac8597)))))))) (q (q (q (q (q (q (q (w 0xb2a177cbdf10e6 0x21bc00042cb897e 0xfa405385ad088e 0xbbc07a80d50596) (w 0x204c0fb8bdf10e6 0x2b40e542cb90e2 0x27421c41cb8a36 0x19bc3a380550112)) (q (w 0x13840678b2a8113 0x74044889d0caa 0x964578854103ce 0x1b04478895b0d0a) (w 0xdc3b3875d0ec6 0x185c25286251306 0x762df81f30b22 0x2b5444e84330be9))) (q (q (w 0x19ac4ad86850536 0x1d9c3ae8763007a 0x185c4b88a4309c2 0x16fc3ff8037054e) (w 0x164406b86610772 0x72a01ec4bf03e6 0xf4424e81310336 0x218401e886907ca)) (q (w 0x3d425f82a7006e 0x21c442e878905ca 0xa0c2df832b03e6 0x3e43a780e6806f) (w 0xf601b83e9142e 0xef408586f50a1d 0x107c0f382790c0a 0x23445438af10a82)))) (q (q (q (w 0x1b044ad888f0522 0x1d9c3ae82250d96 0x12cc0a386250eb6 0x1e2443485570c2e) (w 0x7cc438859110ba 0xa8a044c0bb0b7e 0x2244938b490446 0x285c336803d01ea)) (q (w 0xcac01b83e9014e 0xb2c5ef88730506 0x15201bc0bb0372 0x4f405d403d8ce2) (w 0x226322803680ab 0x234c085c0330559 0x4f601b864b0112 0xbb407a8641052d))) (q (q (w 0xdc1f4813d016a 0x66e3258036828f 0x596322816505d9 0x234a0e5c4b10d25) (w 0x9f408742238506 0x1b14069888f0522 0x72c35c836b139a 0x69c59486bb0962)) (q (w 0x34e2df82b703e6 0x22ec06982b11129 0x220c23680bb06ce 0xd941a38857142e) (w 0xbb4469845d014e 0x2240a381650446 0x66c0dc8037027a 0xdc5db87f4806f))))) (q (q (q (q (w 0x22636b8a14806f 0x7140da40d38ece 0x18943b386d706a2 0xfa417787b1097e) (w 0x7c43880bb0b12 0x2f7c43982831026 0x285c48a814a821f 0x1ec402183f8827b)) (q (w 0x714417893f027a 0x16240878351014e 0x204c00f88710176 0x10e5ef88730506) (w 0x1d74478895b0041 0xd6428c40218542 0x2f7c43981310c66 0x192c26140438086))) (q (q (w 0x42c07a410f8086 0x10c1f4864b016a 0x24e4021410b821e 0xfc409e893e821f) (w 0x43c50b82ac827b 0x1d2c07a410b8216 0x43c01b824d0216 0xde021864b0086)) (q (w 0x29c17b81c50279 0x163405f84948087 0x42e0918036817f 0x222434d80870829) (w 0x394237847309be 0x1dcc5b284010c5e 0x109436b86cb121a 0x1cc439d87390e6a)))) (q (q (q (w 0x7f400f83b3063a 0x189c16d82bb0b92 0xd0442b80bb112a 0x22bc3fa829f006e) (w 0xa7c44a4087806e 0x209404388d281cb 0x21e01b832d0216 0xeac21183fd07b1)) (q (w 0x70407984930a0a 0xef424d410f86fa 0x1ec33a86f50ed2 0x14402482930842) (w 0x96c3ba86c7009a 0x7f42c682bb0b0e 0x234c08787bf0b92 0x20943fa88830f3e))) (q (q (w 0x11b408580370176 0x1ee01b832d010e 0x7dc2c685bb0729 0x43e2218840810f) (w 0x1fd405d80871049 0x19640678880810f 0xdd44528373035e 0x17f400740cf83a6)) (q (w 0xba41b887a1048a 0x22541b480cf107e 0x15041dc83b303aa 0x1cd444780e107ea) (w 0x1b8c35286cb0e26 0x1cdc3b687790ee6 0xcf442b86270c5e 0x7cc2e480551472)))))) (q (q (q (q (q (w 0xe4c05d83870f7e 0x13b43cf8883006e 0x1cd423d80e4801f 0x13b431787730e26) (w 0x2f4c31388af01ae 0xdc05d841710ae 0x234c4578087001e 0x146a007c07b0fea)) (q (w 0x20a043c9290256 0xf9c1d885710226 0x1e7c05d88950b4e 0x71c05f40839176) (w 0x1fd405d80370f7e 0x2f4c1c38825017f 0x33e01b8abb11a6 0x24a416080b30301))) (q (q (w 0x225404189c90762 0xc4c097879f1106 0x20e05d87f503ee 0xb040fd8ad710ad) (w 0x20c1f682ab15b2 0x79c29184e309de 0x1c5460285af092a 0x220c23680370b1a)) (q (w 0x240c0fb801f0f3e 0x1b4c47c86650d9a 0x2ec16c8be1032e 0x3c03d8bd30fea) (w 0x2282041c0cf11a6 0x386170815906ea 0x44424884b10275 0x13ec279887681cb)))) (q (q (q (w 0x24a445d412b810e 0x209209dc1050222 0x20e46980830496 0x1444e482a504a9) (w 0x14ec1528ad8827b 0x1a8c358813d0556 0x23e45b781e70b5e 0x138c27786d30cca)) (q (w 0x26fc06a8a75060e 0x2ec2c68883104a 0x2ec09ecaad0fea 0x35418386d311f2) (w 0xdc15c89bf104a 0x33c0418bd30fea 0x234c007846d00f6 0x2ec2e480be8107))) (q (q (w 0x15041d680e6817f 0x17240f9895b07fe 0x39e0648136819f 0x234047802d0259) (w 0x39a016c1c711d6 0xaec129802d0462 0x53c02380cf0d72 0x209407c828d00aa)) (q (w 0x1fd40f98313017e 0x1efc01b81c70176 0x3c03d80371576 0x39202ac08311a6) (w 0x1ae435f83890d2a 0xaec2c9408f80a2 0x22545e48051011e 0xc4c09588bb0176))))) (q (q (q (q (w 0x45c3b0408f825e 0x141205fc36906f2 0x72422686db07fe 0x16341e880c9017e) (w 0x4bc189812b1176 0x1fd401b80bb011e 0x1b4c47c813c811f 0x1fd4236882501f6)) (q (w 0x15404780bb0b92 0x1ec00788d30106 0x28c1b08128819f 0x56c57f839b0442) (w 0xdc412282470b9a 0xba401b837f064e 0x17ec22d83e08147 0x1bbc32c82e7016e))) (q (q (w 0x1dc0b9816d00a2 0x8fc14982530e0e 0x78c36086cb0576 0x1cd427184ef0e7a) (w 0x15f439b87310e76 0x189c051852512ce 0xc9c42b8227020a 0x33c174833d06e2)) (q (w 0x4bc047883f06fe 0x20c0f985c900aa 0x1fd4441879f11a6 0xdc05d807b001e) (w 0x225a02ac63d001f 0x2c203dc2dd0f36 0x1e5c06f858300e6 0x225c0db81af089a)))) (q (q (q (w 0x22f425781150226 0x41403d88b11252 0x27dc4b687570456 0x2a0c48186690cca) (w 0x25c36686d50da6 0xe0442c82b5058a 0xda41bc80f10192 0x221c3d186190726)) (q (w 0x209c0fb81c70b22 0x146a039c2ed0572 0x1cc1e8407b8476 0x2ec02a87f70216) (w 0x2152039c00f006e 0x752041c0370202 0xcbc03c808f84fe 0x96c47e86e70d8e))) (q (q (w 0x2a12051c5bf03e6 0x22f448580b79232 0x22c409c801d10aa 0x20c0e388870f46) (w 0x287c2df82bb05da 0x1543fb80bb00e6 0x71c03d8037001e 0x7602a82ed006e)) (q (w 0xdc00e8055021d 0x1ce3cd8090803b 0x36c08289291161 0x256c42f831903f2) (w 0x1d7445e890311e2 0xb8431282350eb6 0x32442c809700e6 0x1644443836906f2))))))) (w 0xdc42083d10c32 0x3c02a87f70176 0x3e01b8443003a 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,864783494277496885),(1,106115154387097),(2,12281905192),(3,29319661241958691688972317),(4,14631403719),(5,27808540860944495893979165),(6,13959954528),(7,138553767297120),(8,14631403667),(9,14631403683),(10,299617156656059788919784898580),(11,1017934476763349170),(12,4362510361),(13,76166901973243554691612712),(15,974901),(16,2454463748535847225786475575746566),(17,7626730762625652615511321860374581),(18,109964048670792),(19,129659803073003585993244677),(20,250093207523047754730945486877),(21,539799288004741512511148400669),(22,4624916810426702655141423269159008),(23,623980117481228580915017154605),(24,1139536614101876800),(25,139103052955744),(27,15302393952),(28,3173083200348500451344),(29,139102919499972),(30,14942186972073120833540),(31,309511609325629358112036331545),(32,8117288053044910587932),(33,9335011852136745369629),(34,7859195769997944316036),(37,180759195041015678651917811721),(41,1031441424938508390),(43,9740205152083120300036),(44,107598382910851808959569965),(45,8560320680630114459781),(46,968384432145981542),(47,55314259894589592330485832),(48,64685353606638408487936029),(50,12819325111),(53,1031424932129742981),(54,70125076996477583451422852),(55,6752323574879898247233),(56,900812294652559497),(57,7121096300924752306201),(60,11068393250537116868637),(61,1135024214824157280),(62,4340906128920235752770040612667437),(63,824258247879999636),(64,8053506088),(66,918811848412078109),(67,8117535783462290784352),(68,1950105371587026973),(69,138546787590249),(71,3501383066593370003704218070551929914025705478),(72,109959283679257),(73,7932969239342593810580),(74,11678236816),(76,4612172457768638652436),(77,12752117862),(79,115459929432166),(80,16040452198),(81,1159776235367217083213023656203668380343992326),(83,139104060350560),(85,14631403712),(86,14765138016),(87,1062975420436734133),(90,5704785945),(91,76170481078503495365820445),(92,1139536614437593184),(93,1867876),(94,959365137994784888),(95,93698872323599718291005465),(96,76170776163349484110921773),(100,12953575568),(101,124824727087445609443172371),(102,125908175773859),(104,1328587180855132166),(105,1697903792454279197),(108,13872496525718638207017),(112,234973840362461258291740615715311599298461474951921670),(117,1031441426146467993),(118,869299742785609865),(120,12953575583),(121,117108257234972),(122,139098422247448),(125,93093929478680465532755993),(126,117110136283164),(128,121504357154844),(129,1031439775671165030),(131,963870936511217766),(142,968374537346556052),(145,12952371228),(146,95668316930076),(147,819742003801809042),(149,7933059318481496768608),(152,1139532214645293120),(154,8707894651365021622436),(157,959332695018774551),(159,7896026211599340740753),(160,71939535839743625263366246),(161,1031441420710125609),(166,38053147464695183195453991360865312793),(170,2150123604822501335320604474130436),(171,8449509606301105332326),(172,3501383071578177821898116451357112008846884893),(173,106114550341728),(174,28682973269609710580374689862505882422717125361670),(176,76170886956408315099004973),(177,837756402512576541),(179,69288463701942478093005484225485578246),(180,864793395116482589),(183,12544348970109601751060),(184,109413689352324),(186,3166850113202586542088909032765238270226497542),(187,139102449238081),(188,106111193939996),(189,89467594529998776272494617),(190,14832279580),(191,1135009372758712349),(193,343042512911044133256790529286300074942493),(194,1062975417483559014),(196,11363649242107526488089),(197,309514027251132128707582812185),(198,85837312243812533516058644),(199,1396168114978594847),(200,109961901375584),(201,1825605051164074658084740332044292),(202,1139531116207931488),(203,1387138925356883993),(206,125908175700070),(207,88520954478620),(209,463926290916220973),(210,1324114368425951271),(213,139104060350584),(214,36573843357957120523165721),(216,120957956784156),(217,70125630542929826556444825),(221,106113677860892),(222,4464508411745334042665),(223,16980123692),(224,106113677393948),(227,106113677860960),(228,106113677795424),(230,12544200348022356516869),(232,14020246140687303409760),(234,3501383071578177821898116451357111458084290566),(235,761192459732656224),(236,10478187529762070798348),(237,1031424932129874068),(238,1031441426750316677),(243,13134568226422339739683),(244,986393883993645111),(245,269901457261869364899290955782),(246,8449433037409784758374),(248,126033652970105136648265733),(250,36573843380489414190473284),(256,7932883670949740880020),(257,12013019161),(258,1031434278112927846),(260,125905155678252),(262,8707894651363880116268),(263,125905424130092),(264,1139541013222342803),(267,125906229436460),(268,125905155432492),(270,1387164214527172653),(271,14227611673),(274,3383639),(278,1333121018059104294),(279,29319661106850701928275993),(281,11437247068318063779875),(282,36573843357957120254689305),(283,1062975420436488325),(284,10847144912193109418018),(286,92919941062758),(288,96218610196582),(289,100616656707686),(290,100616522457190),(292,70126036357782601903415398),(295,15302459497),(299,139103052759068),(301,15532644956004581548068),(302,1135006623913246844),(303,963886881375977558),(304,729667262273749076),(305,8449577170191120539750),(306,1031423832483995768),(307,8744801638765309755528),(308,1017933926604660917),(309,69219342069648768820912290),(310,954873085051469896),(311,1031434827734229094),(312,8449626707039047622765),(314,959382179619274780),(317,139100503080984),(320,15385147555811403669533),(322,1067479020398903340),(323,11400556236655512813576),(324,95668988559405),(325,102266259726381),(330,138548666638360),(332,995407681258299541),(335,13490462816),(336,1693419988264329289),(340,14227767348),(341,32039855012065095822385156),(343,1076448831896076384),(345,4828252907569507753503134519829415295063326724),(346,11364032074464669016093),(348,12953493548),(350,4464580486931759267865),(351,1572989),(353,36573843348948271598116889),(355,1581200),(356,106114751733804),(358,139104127590444),(359,7674714822310257369228),(360,105564995911725),(361,1139531115201241184),(362,8154442781860312129565),(363,15301681193),(367,16913006713),(369,25692736069540179337207812),(374,83571205996568),(377,1135012671696248861),(381,981896881436541108),(389,130307497500716),(390,8560320691627378516131),(394,1031441424804249753),(399,51511499814666799983455794818508578866),(400,138554371571757),(402,1031441426146566246),(404,7121204412059317501996),(406,12953493532),(411,29319144589005041095122969),(412,571695147480755868290649956702293539815430),(415,1139536611148349484),(418,12550840348),(420,1067479020399124524),(422,16980074524),(423,138554371711021),(424,16978903068),(426,9335083936124767092780),(427,8707894634869057962028),(430,16980025372),(431,8043699249428670226477),(433,8707894651364685422636),(438,959374483642286212),(443,12544200349672429297683),(444,12953575611),(446,121510329843740),(447,12953575607),(448,12953575599),(449,121510732496924),(450,842273747377504358),(451,12147687468),(453,1535757713060167700),(454,12819292335),(455,51509978324425546684970293619306135556),(456,959382731590189211),(459,139104060285024),(464,1031440325292630162),(465,100067638714487),(466,16980123676),(467,109412279795844),(468,116009349562500),(480,1949886),(481,138554371514413),(483,968391031363125350),(485,7933059328927998353510),(486,8781695138456392818790),(488,190),(490,959366237305086017),(491,954875284611965060),(493,125908175724707),(497,1139532216121688150),(498,118210990497894),(499,14362935495),(500,14228652116),(501,954868685393428505),(503,837725059920863261),(505,1022641234502095135462077472793),(507,4300366068211634319650163846987821),(508,4624849939901554961488907071627289),(509,7932883670949271076960),(512,14020088513049668526157),(513,693292365608613783439096913942),(514,63),(515,70126110207819738898538632),(517,69217681659995409026678904),(518,120410818642016),(519,112710814679172),(521,120407396073604),(523,1581243),(524,36573843294901777333518361),(526,11363433064927097757721),(534,37782178872765186451062813),(538,1031432078150107238),(542,238),(543,680125461510414389),(544,1532087),(545,1581239),(549,114912723607648),(550,114912455172192),(551,114912656949345),(552,1576312102422495262),(556,121509792972828),(558,103),(565,981902380739747986),(568,1396163716932059161),(570,60755016410204726159802464),(573,881516071277998931781018525716),(577,15637733478),(584,84628017435285878737109000),(595,990910129816936476),(613,1022641234502095135462077472788),(621,12544222869320035377172),(633,121510733455456),(634,139103053766752),(637,121510330736736),(642,120960239009888),(652,14765654112),(653,14765260896),(655,544991086155046957),(660,1396146124611698710),(662,14631403698),(664,15369789542),(668,1031417234474549368),(689,131407277514854),(691,128106528039079),(694,170159129823474845088664297130725287862292),(696,1044959371652808806),(697,1071980969417031782),(707,37782916828106975730901037),(718,128108474212454),(719,128108473950310),(720,128106594902118),(724,7084410014100092207265),(738,7121267459704650645606),(742,959366237305086072),(747,1031448572972048517),(753,29319697991322303774007304),(755,968389382095683686),(758,68311061118291729234288742),(766,815240603264786552),(784,105565331071030),(785,139101173907484),(797,12080128052),(810,14499438098204019703812),(812,14647012050793696116740),(818,3481897),(819,13577880057941779415088),(820,3514653),(828,1765436344710070278),(829,1387141124380139545),(831,128451984121095870547787811),(832,21762362033678585266511876),(834,3481969),(837,14429659283),(839,2531609),(840,12885696576),(842,3514649),(844,3219739),(846,462801633251041998659313081271926728556550),(850,3547421),(853,102266795630643),(854,3416379),(864,3547433),(868,3481901),(875,3547445),(876,2393542227302386202213211216969736),(878,3449143),(881,3383611),(897,57430728629159628469370982),(902,954846691939754005),(904,1031448573240443021),(905,3449173),(907,4787223139859364152137491400794132),(912,864780198695960640),(915,12544222867120810532893),(917,3514721),(918,89070240825464),(921,7084364964907732607040),(922,3449189),(930,1134996176338190460),(940,990909029164671124),(944,11437373172956055093273),(949,120409074065540),(958,1031442525658071142),(961,1031441426146426982),(962,1062975417483550822),(965,1062975419631042662),(966,1062975419899781222),(967,2548021),(971,905319193217540233),(973,110513871790176),(978,70126036357782601903390822),(979,69218936178212807294337126),(983,824258248752439443),(990,15384998937023700443156),(1000,84628054247696038992486420),(1002,8449369985366539518054),(1004,1139536613565079654),(1006,124259244089522),(1014,900812292571865128),(1027,1062975420436652134),(1037,9335119980317432512564),(1049,7896030720147173081237),(1052,2693463350283608498201),(1060,990906830678458464),(1066,120959232319584),(1071,51509978324425546537373823031492870148),(1074,119860459208768),(1077,299617156656046260526568996889),(1083,14631403640),(1084,120960977117331),(1088,3166831053069703132748883200831401373210902534),(1095,90673421170501635002310673),(1096,163424709612943488351884935172),(1101,138553096503420),(1103,1062977070777794662),(1106,14610105065593773359110),(1114,262470491963644302907209203716),(1123,124258908299445),(1128,10920940890739064381445),(1132,1031445275242807497),(1133,1031444725486919776),(1136,3416373),(1137,3088693),(1139,3449141),(1143,8560320698775009304709),(1144,3416405),(1145,3210012722242485723161),(1146,169328482099220),(1148,3481957),(1150,4538385488073688784932),(1151,108312969625746),(1152,968384433085423718),(1153,3383607),(1155,124259512311955),(1158,3514709),(1166,13758627936),(1167,767592950393370124673956110389),(1168,120960574496915),(1169,11400502217102437416980),(1171,14430150854),(1172,14430150806),(1173,1071982616738316390),(1174,124259109585043),(1180,16912416833),(1183,139102919499930),(1184,1139541013222342776),(1187,990902429678706784),(1188,36573732614440633812492313),(1191,14020088513050138288157),(1198,106114751733918),(1205,110511657197664),(1206,1396149973036736550),(1210,110511187435616),(1213,117112149655684),(1216,959355791340642424),(1219,1031433177661751398),(1221,88521357598816),(1222,95668317397088),(1227,115461003173990),(1234,1044931881915932808),(1236,8449401512213265662054),(1245,8707908163813708046537),(1250,15384967403578830790681),(1252,10920801280799883427865),(1264,1139531116543770772),(1265,76473118411316372855619747),(1271,1031433178601300070),(1272,968374537145335961),(1275,11437512782895236112425),(1290,1387155418165714973),(1291,139103053717600),(1293,1031423831544316024),(1294,139096274403356),(1298,16912416865),(1299,1139538264443166822),(1303,126033911292098154030465044),(1304,414379549934395411),(1305,169328482099236),(1306,12544339963460102823956),(1312,12544222866021097381913),(1313,13872496543862660702233),(1314,30528771542542449228791813),(1317,10920927384338698674184),(1318,29319587310865558299418632),(1320,27808540860944495759736852),(1323,1387141124380196884),(1325,36573843421020160629440532),(1329,97867407704196),(1335,3136225745947647483926),(1336,108314177724548),(1337,1387138925357015081),(1342,99516809420947),(1343,990909030104211618),(1344,257507548283359593711190442004),(1346,9298154428528259072029),(1359,53501203269633363779174548),(1364,396363501016621075),(1375,1387155418434150425),(1382,12544330956260780974100),(1390,89464347821974261319671843),(1400,13134563722822712401961),(1403,124259512262803),(1405,85837127659277656353087508),(1406,99517815881848),(1407,100617461989524),(1413,139104060399829),(1415,9335079442972648554696),(1427,990912328639078547),(1437,10920801279150615986201),(1444,120960709206212),(1449,3579060210200035606557),(1476,2287643992258494275606),(1483,8449599694786998206597),(1498,116006530498644),(1509,11437373172956055117849),(1510,16913006716),(1513,138553766903917),(1514,138551351017593),(1515,138550545686580),(1516,12885926008),(1517,846786653429897556466059370521),(1532,6124859520508660203592),(1538,13134568224772870971428),(1539,15827702745755375796232),(1543,139103053717624),(1560,12885885025),(1577,125908712857797)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x249c0bf85670651 0x98445789a501f2 0x1dcc389873508f6 0x2f4c26c817d0c5e) (w 0xe041fd80ad018e 0x18c1bc88570c4e 0x25d444a80f112ba 0x2ec01b800f0192)) (q (w 0x93400287bf027e 0xdc06481c9001e 0x100414e815c803b 0x1dcc18b832f02de) (w 0x43436d86e3121a 0x2aa436686d511ce 0xecc55f8a6f138a 0x220c457870d097a))) (q (q (w 0x4bc17086270f3e 0xdf40564055803e 0x25c14f889500aa 0xa742da815880ab) (w 0x1544124083839e 0x10040414055865a 0x1dcc18b832f129e 0x239c45789030dc6)) (q (w 0x2e240cb813b0d9a 0x220c412817f003e 0x20e42b82e10c4e 0x11f40ff8133004d) (w 0x19e40b583b90caa 0x9fc13c888103aa 0xcbc1988afb04fa 0x1ddc37180cb0d4a)))) (q (q (q (w 0x18bc389876d0ef2 0x189c06b84ed0672 0x22ba013c5c905c2 0x20c15c80270256) (w 0x2043cf888300aa 0x25c42b824d000a 0x1e3c10e4027825e 0x48c19688251796)) (q (w 0xcbc277808e80ab 0x1b6c36e86ad0672 0x54c068408f8c4e 0xcbc1988279034a) (w 0xae40478760815b 0x9c45d80550106 0x215c04b82e1003a 0x220c1b483790192))) (q (q (w 0x2ec01b80810f3e 0x761e8800f049a 0x1732013c4fb010d 0x58c26b4055847a) (w 0x13cc230840d10f2 0x23e4a380908107 0x72065c1c9027d 0x5f40d8401d8c7a)) (q (w 0xfbc40840cf87f6 0x25244b5889681a3 0x4fa06dc8590f82 0x5e441380db019e) (w 0x7241c08379065a 0xbb2067c0c911a6 0x22f447980cb8196 0x10fc0eb40db9082))))) (q (q (q (q (w 0x1cc1fc40df87f6 0x209c06d80df0f82 0xde41b488410c32 0x32446985890702) (w 0xdc007801d019e 0x8d406540db8176 0x21641708369117a 0x234c2c4884106f2)) (q (w 0x59c45840cb8192 0xb444b86db09b2 0x1a2c4ba831f0a36 0x221c3d180bb00c6) (w 0xae40e488410c32 0x60c0f58a5a805b 0x221c3d180bb112e 0x1e6c3e088b101ae))) (q (q (w 0x42449488b107e6 0x240c4788319020a 0x1cc312875b0eba 0xae4065802d0f82) (w 0xb842c480cf01b6 0xda41bc80c910b2 0x7446988410c32 0xf4405d8037001e)) (q (w 0x2ea007c0370886 0x247417d401d8b12 0x20e444a402d85a6 0x207a031c7f5104a) (w 0x32e28f880f035a 0x209416b86ab0145 0x3443fa88830f3e 0xe940df83530176)))) (q (q (q (w 0xdfc1b4800f0686 0x33e01b80c9012e 0xd4c1a1802d01e9 0x203c468838e81b7) (w 0x1b0433d87e5102a 0x1d6c3b389030dae 0xe8c06d80730c4a 0xe6404b80cf003a)) (q (w 0x6fc1b4837f0192 0xd0c1a983a501a2 0xf4405d800f006e 0x71c001802c819f) (w 0x33c07a834306a6 0x146a016c00f006e 0x1e6c40c40cf8066 0x20543c082a90042))) (q (q (w 0x33c1d180730a3e 0x16fc1d283530192 0xb405d83d1037e 0x8601b800f0886) (w 0x209441f813b1711 0x7404780ca80e7 0x6fc1b480c900e6 0x2ec1a183a501a2)) (q (w 0x285c221808706a6 0x3c010802d025e 0xf42007c3d1006e 0x3e01b800f0732) (w 0x7604a87970161 0x8624483910081 0x3c3278691001d 0xde23285e6805b)))))) (q (q (q (q (q (w 0x1064f087590a59 0x15c228809d0a2d 0x4fa02bc66f0e4a 0xb2001c0030386) (w 0xe94016407386a6 0x23e324800e810f 0x215a04ec6491449 0xb441284170346)) (q (w 0xb41a9808f0176 0x3c324800f144a 0xf9420381b28163 0xe00182c68197) (w 0x303c58740cf8796 0x168406540db976a 0x1c44a88bb00d2 0xb4007846d0052))) (q (q (w 0x32e05d81fd0162 0xc457848d01b5 0xe01688af019e 0x1b9c48180ad12d9) (w 0xbfc47e825b0d9a 0xa067c2db03fa 0x209416d80b10196 0x215a001c0870fea)) (q (w 0xb400180cb8686 0x1954119815e8007 0x1d402b86810d32 0x28c452287d109b6) (w 0xa40ec818d149a 0x3540d484e50972 0x240c0fe822f05b2 0x243433486950d9a)))) (q (q (q (w 0xa60c486d50e56 0x41406783c7049d 0xda40648319012e 0x16fc00f80b1005a) (w 0x22ec1e882d90176 0x1e7c01488af045e 0x1b34481800f1106 0xc3df80d5060a)) (q (w 0xb6404380bb03fa 0xb406588250102 0xa6321800e8007 0xe001805791a6) (w 0x15a040c8d110bd 0x10140514057810e 0xb6412d86c7111e 0x21e2df81fd0b1a))) (q (q (w 0xf2065c3430059 0x8e42fa86b5088a 0xf041168a4b0bb6 0x21c36983690cca) (w 0xb6c13e82790146 0x1dc06580d1056a 0x1b1c44782930522 0x7f4007825b0e9a)) (q (w 0x1e7c441882500ae 0x2c42c682bb0b7e 0xf609780030176 0x34415584dd02e9) (w 0x2bc430280cb1482 0x23440f38c0500b2 0x243433288f900f2 0x1b5436986a10d8e))))) (q (q (q (q (w 0xcdc06a80fb04b6 0x163401e87bf0352 0x2ec0fe800f0b7e 0x220c41280570006) (w 0x16342c3403d8f3e 0x3c27380bb0b92 0xc412803d11a6 0x2894039808f00ae)) (q (w 0x234a001c08f001e 0xc0df400f86a6 0x23c4694003805a 0x22ea001c0290006) (w 0x9143994029817e 0xb6174811d13e2 0x1c8201ec1970245 0x14dc001405787aa))) (q (q (w 0x15441e7816080b3 0xc4402a806c80e7 0x23bc1098afd0f06 0x18f441287f50b3e) (w 0x156001812f0a62 0xc29882eb0fb9 0x21e27d848880ef 0x23e50d82651259)) (q (w 0x77c051c0a10515 0x8da058c2270282 0xc57e8b97069e 0x14c404782b90622) (w 0x28c205408f8006 0x3bc36c82270282 0x187c04780c701fe 0x4ac02888bb0962)))) (q (q (q (w 0x190c09d8325112a 0xae419e885705c2 0x15431e8825107e 0x15615f8003025e) (w 0x29fa047c2b9104d 0xc4411e847f0532 0x9743c1806d079e 0x167c47782130aa2)) (q (w 0x1ca036c0030a62 0x5a039c0030a62 0x1b6200bc4f308c2 0x9c45e81110162) (w 0x3fc07787451136 0x186400b8311018e 0xc9444b80510122 0xb84097806d0fee))) (q (q (w 0x2104298841710b2 0xd3c3ac40278006 0x9741e980ff0aa6 0x9e0018531004e) (w 0x5c07780871135 0x53412e874512f6 0x225c013821b0416 0x1fdc15d8649064a)) (q (w 0x4bc298808f00da 0x234c5e68003104e 0x3b41cd402780aa 0x167c10782c904e6) (w 0x14c409a40558006 0x18f4412406d8006 0x46c12089a8810f 0x24c0a4820112ba))))))) (q (q (q (q (q (q (w 0x23e00180f30376 0x25ec1f3823d130d 0x167c4778275011e 0x23e00180eb0a62) (w 0x184a049c63d0f7d 0x86c105897b0612 0x14c404980a3862a 0x21e0018087004e)) (q (w 0xc41385310145 0x9e01380870f82 0x18ec40940878886 0xf240014093810e) (w 0x2c61e280028147 0xa05dc2130005 0x154c00140bf8aaa 0x33e2a680028197))) (q (q (w 0xa068c54b0005 0x152400140db87a6 0x3961e7800281bf 0xa073c5cf0005) (w 0x82c00140ed8616 0x3ee10d800281e7 0xa084c2150005 0x151c001410b840e)) (q (w 0x43e2a88002821b 0xa088c8ef0005 0x26ec00141139036 0x45e4f18002822b) (w 0xa08dc7d50005 0x1c44001411d9282 0x4b602c8bf88253 0xa097cc530005)))) (q (q (q (w 0x286c001413383ba 0x16e02d8002826b 0xa09bc3490005 0xe84001413983b6) (w 0x4fe3c68002827b 0xa0a0c4350005 0x1e9c00141478efa 0x52e3c180028293)) (q (w 0xa0a6c59d0005 0x1e2c0014159930e 0x57e513800282bb 0xa0b2c7850005) (w 0x14c40014167913e 0x5b60c2800282d7 0xa0b7c9ef0005 0x167c00141739256))) (q (q (w 0x5e63ec800282eb 0xa035c06b0005 0x7b4001417d8bae 0x60e38b80028303) (w 0xa0c2c8db0005 0x2bc00140318062 0x6264038002815f 0xa0cdc19d0005)) (q (w 0x33400140c18182 0x67629c8002819b 0xa0d1c2110005 0x81400141a584de) (w 0x6b646c8002834f 0xa0d7c2710005 0xd8c00141b18412 0x6d61ab80028367))))) (q (q (q (q (w 0xa0dbc2850005 0x85c00141b9867e 0x70e16680028377 0xa0e2c3550005) (w 0x86400141cb841e 0x7561ed800283a7 0xa075c0eb0005 0xc34001405380a6)) (q (w 0x55e0ab800283af 0xa0a1c1430005 0x83400141d9972e 0x2e605c800283b7) (w 0xa0b0c1610005 0x16400d41038206 0x16613180028037 0x40a001c26b0005))) (q (q (w 0x75c0d281dd92f6 0x3bc02b41d7829a 0x2ac07680ca80af 0x6ec3248017025e) (w 0x82077c2e902d6 0xd403880a5011a 0x4a4060402181b6 0xdf40eb81390042)) (q (w 0x4f406d816b01fa 0xd14081846312f6 0xa2401580708043 0x1f42188385006a) (w 0x2bc4bd80db0156 0x1dc03288c708c6 0x5c0eb813905e6 0x86010816b05d2)))) (q (q (q (w 0x772015c0ff00ad 0x3bc31f802101f6 0x9a2010cbd90056 0x2d24083402b82d6) (w 0xac009812f09f6 0x860108bd90c7e 0x1ac57f80f303b9 0x21c5e6802101f2)) (q (w 0xc82010c0270126 0x7bc59d402781ca 0xd6097810e8057 0x43a02bc5970fd9) (w 0x5d40b5816d004e 0x4dc09780d0804f 0x72c0b58249074e 0x21c2032c1d30362))) (q (q (w 0x58a038c7bf0032 0x135c0788077818a 0x5c279876b07a2 0x5d4088803508c2) (w 0x144603403582d6 0x65c06a87f50daa 0x12c409d8123006a 0x2254038812b1176)) (q (w 0xa1a01ac7bf0296 0x15d453981ef00a2 0xd401380730fea 0x8431e87bf112a) (w 0x20fa01ac14b0c86 0xd601a80738c7a 0x1f60a6818500c9 0x65c45d868f0921)))))) (q (q (q (q (q (w 0x48c028812b01aa 0x1efc44a80710fea 0x72c03e80730c7a 0x14601a86430042) (w 0xf9c08a834f0359 0x4240ba815912f6 0xc82039c16b0216 0x28c0c4814d04ce)) (q (w 0x9644e48047112a 0x1cc3fa81430576 0x240c332831b044e 0x4ec36686d30256) (w 0x20fc3df8a3305b2 0x840f0801f0c7a 0x18b401a864300a2 0x22f425981bc806b))) (q (q (w 0x6c126824907ca 0xfb40a6814b00fa 0x1f0442082d902d6 0x1b5c01e4051806a) (w 0x186404586250ece 0x6443980510122 0xf601a87c11082 0x1fdc01381e10831)) (q (w 0x18943b386c10056 0x225c048803d0116 0x186416c864900a2 0xd43e088410042) (w 0x4658580108057 0x31440981630749 0x24fc10183350332 0x29c089801707a2)))) (q (q (q (w 0xd4c3258030807b 0x1da028c16b007a 0x1ce1e8893f0332 0xd0c1d282fb002e) (w 0x14417e80190062 0x192407a80a701ce 0x29a00bc16b0056 0x66c230864f023a)) (q (w 0x209400788710406 0xd400b88d30f7e 0x278405e819a801f 0x6240a5811d08c2) (w 0x4740b2402b8146 0x5d4088846112f6 0x440ce403182d6 0x460ba815f02da))) (q (q (w 0x66c08e876b00e5 0x5d408880310022 0x6fc01583a500c6 0x1efc00782fd00e2) (w 0xd40b5801711a6 0x460578102801f 0x3a00bc443001d 0x6400b800100a6)) (q (w 0x14c00040178042 0x5e00b82948057 0x5c007844300e1 0x39c29640178042) (w 0xf405382e904d2 0x474008403182d6 0xc4324882504d2 0x3c00b827b02d6))))) (q (q (q (q (w 0x64221802a8023 0x3c00b827b0022 0x460b587a4801f 0x104a00bc4f30a35) (w 0x118448380cd0266 0xae076889a8033 0x6c406f80450e89 0xac0d9806d00ca)) (q (w 0x192c43981c7002e 0x3c0b5863d0c92 0xdb201aca250063 0x1940d880df1302) (w 0x5c0db81b300da 0x2f64007816b038e 0xc601888d3006a 0x4bc207832101a1))) (q (q (w 0x25ec309876b05f2 0x5d408880270216 0x192c000402782d6 0x24e40138417006b) (w 0xc401384170002 0x5fc04740278042 0x18f403d403d801e 0x742022c00f038e)) (q (w 0x29cc31388e70ee6 0x20fc3fa88570b86 0x71c01e804511a6 0x8417e800f0062) (w 0x5ca013c09d004e 0x9c15f40318482 0x110c013c027179a 0x24e401a8020807b)))) (q (q (q (w 0x9c02980210002 0x9e0df8021807a 0x9c02186491861 0x9e0108351001e) (w 0x21422782cf058d 0x5d408883a502be 0x9c007816b01d6 0xec1af403d8042)) (q (w 0x84051814b02f2 0x27c008403b804e 0x47c0b140118ae2 0x129c490893f0932) (w 0x10e22f84f90032 0xee00780eb0075 0x42022c0f703b1 0x764209401182d6))) (q (q (w 0x13e457b819b03aa 0x3c07c816b08c2 0x4f4073806c80a3 0x3e4244804108c6) (w 0x1060078051025e 0x644c58083033d 0x192400bc0b9002e 0x66010800f02d6)) (q (w 0x66c17a80450825 0x3c23084f9132e 0x6401e8c30808b 0x15cc3428666807b) (w 0x2604183809f0da6 0x16b408689e1018e 0x8400c800f02d6 0x7bc15d8b0b08c2)))))))) (q (q (q (q (q (q (q (w 0xf43fa80110286 0x5ac230804307ce 0x20942228027001e 0x6401d88950042) (w 0x9c08e81aa804f 0x102013c0190042 0xee00c8021181e 0x5ac01d8027002d)) (q (w 0x30c2007c021001e 0x2e400c800f0886 0x3e010800f008a 0x5341f2824902b9) (w 0x2ec0b6401782d6 0x8617c819a8033 0x6a013c0a10061 0x2c405f4031849a))) (q (q (w 0x41401b802b0026 0x51c0d882270a52 0x43a015c14d0292 0x5ac067803b8786) (w 0x3cc01d403d829a 0x5340b58149002e 0xc010872c8077 0x860b5817d00ba)) (q (w 0xc12020c4650335 0x59c0f083ad1246 0x272021c17502da 0x12840054045869a) (w 0x20fc01088bb08aa 0x22bc02284e5104a 0x1c9a005c00f0c92 0x57445d81e10716)))) (q (q (q (w 0x22bc02280e3002e 0x209441f800b001e 0x119404f40178c92 0x2d4c45d812d0292) (w 0x1140058017023a 0xb6404e800f115e 0xfb4324883f104a 0x2741d28c308017)) (q (w 0x119400840178c92 0x1efa008c14d07ca 0x128425c88bb00b2 0x1cb2010c00f115e) (w 0xdc020805d0186 0x474030816b02fa 0xb6404e80210086 0x22bc07184e5107e))) (q (q (w 0x20940058017001e 0x4400940218c92 0x5c01080610292 0x27400781790016) (w 0x22438c400b8c92 0x6740a083ad08fa 0x10c08e816b120e 0x2c44a84b501c6)) (q (w 0x20fc16c801709ca 0x27400788af104a 0x25c05640138c92 0x1b8c1b480c912da) (w 0x1b341e886010db6 0x1e7c50a8a510f7a 0x22bc07184e505b2 0x93442b8825001e))))) (q (q (q (q (w 0x5c44a84b50372 0x192400788af107e 0x30c4009800b013a 0x68428b40138c92) (w 0x1ca412c804b031e 0x28bc51886db0d72 0x6fc0f782bb1502 0x1394071864f10e2)) (q (w 0x4c3fa8599002e 0x2c44a84b5088a 0x22bc441882505b2 0x274324883f001e) (w 0x4e1a98c308017 0x2e005809d0c92 0xc200bc4d305a9 0x125a010c3ed0c7a))) (q (q (w 0xe0b583e50006 0x216415088e3157d 0x18f445882ed0062 0x105c00783a317ae) (w 0x2a7c01740418016 0xc5c18d8369020a 0xfec1f38159044e 0x240c36b8301018e)) (q (w 0xc4150875b0ece 0x1aac31e88b11082 0x105c020812317ae 0x494010800f0746) (w 0x8616f800b004e 0xbe11581e504a1 0x402018c1c10a35 0x21ac3e088550c7a)))) (q (q (q (w 0x1fdc04582d903de 0x3c31e88b11082 0x841d1800b0246 0xa82010c2df17ae) (w 0x22c4126801b01a6 0xe8c31e8841001e 0x225a00dcbd70042 0x129406c88bd0056)) (q (w 0x2384481875d0c4a 0x3c4588a150d9a 0x18f404587f71082 0x22f40a6891e8057) (w 0x12ec2528903112e 0xac53981bd0d9a 0x22c442087f705b2 0x845eb801b0c7a))) (q (q (w 0x6e007816b0746 0x10ac010c1610571 0x5d40b580bb021e 0xae400d40198032) (w 0x2f52015c63d17aa 0xf745ed40418032 0xf401d8249117a 0x89425f816b029a)) (q (w 0x18640458a430eb6 0x225c00788b11082 0x234419680d70566 0x12fc52187670d82) (w 0x1864458808b110e 0x210402087f7001e 0xeb41a780d0807b 0x22f426c84a503ea)))))) (q (q (q (q (q (w 0x5ac0a6803b10aa 0x10400788b10116 0x30201dc03d0f82 0x146c054814f0532) (w 0x360c8891d001a 0xec01e87c1038e 0x41445283188087 0x13c05981450cb2)) (q (w 0xc3c12c8745008e 0x10c0f080f301f6 0x240c36081f115ba 0xa843ad87670eba) (w 0x2164170803b112e 0x1f040e3832d067a 0x22c44387a3007a 0x3c15d86191162))) (q (q (w 0x2f5442080410fee 0x2c00d863d0056 0xae08581168037 0x11c2001c05d0005) (w 0x19c23a403b9206 0x66a01ec17d010a 0x16c2098469164e 0xf401582fb09ea)) (q (w 0xf4407880c912ba 0x9c0af815b082e 0x6fc007816b02ea 0x1b04040402b874a) (w 0x290c3ad87671206 0x65417d403d8b2e 0xf4406481c9089a 0x2c00d8179082e)))) (q (q (q (w 0x10e16982fa8083 0xbb2022c0e7072d 0xb8401e80478086 0x207440a87e51022) (w 0x6fc1d1862d001e 0x32404b83690056 0x11a01ec04507a2 0x3c3f7888d1072)) (q (w 0xe9401580450c5a 0x10c3da4047837e 0x23843ae82a11486 0xe8c01e8047142a) (w 0x1140158057074a 0xac020841707ee 0x2c00d800f037e 0x1063258812807b))) (q (q (w 0xee07a803b04bd 0xec4c683e30a35 0xfa41a68a150d9a 0xee013800f05b2) (w 0x192c56684d90045 0x24343ae803b094a 0x38c50a86d511c2 0xd3400783e90082)) (q (w 0xe1d186210006 0x8e1f482a10049 0x1d9c36b8a150c41 0xe8c00180410046) (w 0xe1a6800f07d2 0x16a417d84f50a35 0x114013800307a2 0x8e01a80408007))))) (q (q (q (q (w 0x2c00d803d0006 0x9657b81a28007 0x20b4432834703d1 0xabc21e4027808a) (w 0x9a01ac4f50a36 0x6c00183530c96 0x116443b40038016 0x135c26c81cc8037)) (q (w 0xa740e781511122 0x25b41978331112a 0x240c371890d006e 0x1b3436a810508ca) (w 0x62c55f8a6f1176 0x32442b80970c4e 0x220c1e8836906f2 0xb64005800f115e))) (q (q (w 0xa7a013c003107e 0x112c43b40378016 0x2c00183d10192 0x26426c803b8a0a) (w 0x105c42b81230b86 0x3c386800b0382 0xc41287bf004e 0x22d401787f4804f)) (q (w 0x170c2f885b1036a 0x1dcc31785ad0be6 0xebc1da860108ae 0x28c447386b9075a) (w 0x65c140803f085a 0x225425e802709da 0x220c3cf87bf006e 0x209416c800f115e)))) (q (q (q (w 0x146a013c003107e 0x6c01840378706 0x2c0e380370006 0x2c01d401b804e) (w 0xde4ba82c68063 0xc469800b004e 0x71c0bf80548077 0xbc070403d86f2)) (q (w 0x240c371866513ee 0x17cc2e185b10b82 0x23d404c86cd0da6 0x189c01e87f50b32) (w 0xde40648857012e 0x220c3cf84c907a2 0x9c00f800b107e 0x3c45780e309da))) (q (q (w 0x225446988250036 0x146a017c0030076 0x71c00d802f016e 0x3c00188d3004e) (w 0x9e196801b8016 0x119424f85630041 0x215c093818b1176 0x4d41b4837901e2)) (q (w 0x104457b843d07a2 0x234c00788af02d6 0x2c00d883f0f7e 0x32404d40218006) (w 0xc4017c1c902b6 0x10bc09f403b8016 0x9c010803b150a 0xaec2b6403b801e))))))) (q (q (q (q (q (q (w 0x6bc06581e10376 0xc4542842f0852 0xec44a84bd005e 0x1efc01380d70042) (w 0x234c00788af02d6 0x2c00d80190fea 0x4d400640198006 0x71c0b58af7006e)) (q (w 0x6c00c800b070e 0x2dc018400d8006 0x640e3832d001a 0x2f64007800b0036) (w 0x472006c00311a6 0x21c40bb8019806a 0x3c12b83a50c66 0x6e005800d0006))) (q (q (w 0x240c008802907a1 0x285403186cd10ee 0x1efc03881bf0056 0x11441f800f115e) (w 0x209400d800b001a 0xd443b40118006 0x2c00680450006 0x2c01a800c8037)) (q (w 0x11400188770022 0x1efa005c00b001a 0xd4c43880b50036 0xc457800d0016) (w 0x2e2218003801e 0x360b580a10799 0x1eaa008c17d02e1 0x1a40c0401b87d6)))) (q (q (q (w 0x2c16f402182ae 0x4e40a38832804f 0xa61748243034e 0xae122828b03bd) (w 0x11a41d4811b03bd 0x44004828b0336 0x4121816f02fa 0x5e41a8800d069a)) (q (w 0x9c001816b029a 0x5ec0d387ea8013 0xa843b386c106a2 0x3c1f4800904da) (w 0x7c001802704f6 0x66c23480aa8013 0x76c53881b111fe 0x5ac0e1816702ba))) (q (q (w 0x5a2008c179029a 0xc008802f8882 0x5dc00588130012 0x502008c00f004e) (w 0xeb400082bd03c2 0xbc40cd8453002a 0x9b42ca82c3108a 0x37400f80090022)) (q (w 0x2c1f48813097e 0x9c001817704f6 0x4842e24001801e 0x401080228013) (w 0xa2000c00b0006 0xd7401340118042 0x17b4531401f8002 0x18cc012828b027a))))) (q (q (q (q (w 0x5ac00b800d068e 0xc08182e9001e 0x6940bc81c5029a 0x3600f8001004e) (w 0x34408780250279 0xf44191849c802f 0x185c12f814707ca 0x12fc06b8597002a)) (q (w 0x3c1f4827b0036 0x1fc08c813c802b 0xd4235401b95fe 0x240400d80e90043) (w 0x3400b83ad002a 0x3c0b5814d003e 0x9c081845306a6 0x3600180010022))) (q (q (w 0x3402288490a31 0x87c0988649004e 0x1924007835304f6 0x460018001004e) (w 0x40c0078a7d0041 0x1eba00ac353005a 0x6e081813d0906 0x5c00d864b0029)) (q (w 0x44035804507ae 0x4081800d0c92 0xc007816b004e 0x22ec004805e8003) (w 0x2f62004c0010006 0x3600088d30016 0x460008c31037e 0x70c00880330c65)))) (q (q (q (w 0x32008c00d0002 0xe200ac0010c46 0xa440c382e304ee 0x100c0c68a410e4e) (w 0x19a448686c90b5a 0x60c02680490d2a 0x178c0a686d50da6 0x18c20e84e50352)) (q (w 0x1efc38684b9002a 0x934457831302d6 0xaec41281ef001e 0x440018001000a) (w 0x1a74114867e803f 0x16cc03a815302aa 0x64c148828f0666 0x11f403c8605076a))) (q (q (w 0x132c51a837708ee 0x12d4371890d0d92 0x2436686d50da6 0x38c272800714ae) (w 0xd0c42b82db002a 0x220c3cf82bb003e 0x7bc006800f115e 0x209400180050022)) (q (w 0x1e0008c310002 0x95c03880190c65 0x340008825074a 0x2c0174007800e) (w 0x1e0088003000e 0x1ac1748703064d 0xd4c43880b50f7e 0x400788af001a)))))) (q (q (w 0x32004c003000e 0x2e00080070026 0x263404a844d0039 0x2bfc01585fc8023) (w 0x441eb80170036 0x2c1688045010a 0x1bc1a38009071a 0x1efc1c3806b143a)) (q (w 0xd4c0cd8871016a 0x1c17e82e9001a 0x44578005049a 0x1174007816b0006) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h56 h58 h63 h64 h92 h94 h108 h111 h117 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R (R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4002,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z884,(R Z1866 u108 108),(R u57 Z2924 57)⟩,⟨⟨Z287,Z4092,Z287,Z287⟩,Z1034,Z2161,Z3390⟩,⟨Z487,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2369,Z3658⟩,⟨Z705,Z1588,(R u56 Z2654 56),Z3903⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4027,(R u1 Z43 1),(R u1 Z43 1)⟩,Z913,(R u37 Z1914 37),(R Z3024 u63 63)⟩,⟨⟨(R u71 Z361 71),Z4128,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1148 7),Z2224,Z3454⟩,⟨Z529,Z1378,(R (R Z2487 u108 108) u128 128),Z3733⟩,⟨Z762,(R u37 (R u1 Z1677 1) 37),Z2683,(R Z3934 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4048,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z950,Z2011,(R u64 Z3277 64)⟩,⟨⟨(R u65 Z424 65),Z4147,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u56 Z1201 56),Z2240,Z3515⟩,⟨Z577,(R u94 Z1529 94),(R Z2567 u58 58),Z3791⟩,⟨Z800,Z1737,(R u56 Z2767 56),Z3958⟩⟩,⟨⟨⟨Z183,Z4067,Z183,Z183⟩,Z1002,(R u121 Z2096 121),Z3331⟩,⟨Z458,(R u57 Z1248 57),Z2336,Z3579⟩,⟨Z632,(R u94 Z1547 94),Z2619,Z3861⟩,⟨Z864,Z1787,Z2819,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4014 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,Z897,(R Z1870 u108 108),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z305 7),Z4100,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1072 u69 69) u117 117),(R Z2168 u122 122),Z3424⟩,⟨Z496,(R u94 Z1319 94),Z2374,Z3668⟩,⟨(R u7 Z719 7),Z1594,(R u56 Z2658 56),Z3909⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4033 u63 63),(R u65 Z63 65),(R u65 Z63 65)⟩,Z918,(R u101 Z1936 101),(R u57 Z3123 57)⟩,⟨⟨(R u71 Z367 71),Z4132,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1172 71),Z2228,Z3472⟩,⟨Z541,(R (R Z1391 u92 92) u123 123),(R u57 Z2497 57),Z3759⟩,⟨Z771,(R u101 (R u65 Z1703 65) 101),(R u37 Z2719 37),Z3939⟩⟩,⟨⟨⟨Z155,Z4053,Z155,Z155⟩,Z964,Z2048,(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨Z443,(R Z4155 u124 124),Z443,Z443⟩,Z1219,Z2276,Z3531⟩,⟨(R (R Z595 u92 92) u108 108),(R u94 Z1534 94),Z2583,Z3823⟩,⟨Z804,Z1752,Z2771,Z3962⟩⟩,⟨⟨⟨Z187,Z4071,Z187,Z187⟩,(R Z1017 u92 92),(R u121 Z2109 121),Z3337⟩,⟨Z469,(R u121 Z1265 121),Z2346,Z3613⟩,⟨Z652,Z1553,Z2632,Z3866⟩,⟨Z869,Z1814,(R (R Z2855 u117 117) u120 120),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4018,(R u65 Z32 65),(R u65 Z32 65)⟩,Z904,(R u101 Z1891 101),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z327 71),Z4107,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1098 u30 30),Z2193,Z3434⟩,⟨Z503,(R (R Z1338 u92 92) u122 122),(R Z2406 u63 63),Z3708⟩,⟨(R u7 Z725 7),Z1600,Z2662,Z3919⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4038,(R u65 Z70 65),(R u65 Z70 65)⟩,Z926,(R u101 Z1941 101),(R u94 Z3204 94)⟩,⟨⟨Z386,Z4138,Z386,Z386⟩,Z1182,Z2232,Z3500⟩,⟨Z548,(R Z1470 u30 30),(R u121 Z2516 121),Z3775⟩,⟨Z788,Z1724,(R u56 Z2755 56),Z3945⟩⟩,⟨⟨⟨Z161,Z4058,Z161,Z161⟩,(R Z992 u28 28),(R Z2060 u120 120),Z3317⟩,⟨⟨Z450,(R Z4161 u63 63),Z450,Z450⟩,(R Z1230 u120 120),Z2299,Z3566⟩,⟨Z599,(R u94 Z1538 94),(R Z2591 u122 122),Z3830⟩,⟨(R u1 Z830 1),Z1756,Z2797,Z3967⟩⟩,⟨⟨⟨Z192,(R Z4076 u124 124),Z192,Z192⟩,(R Z1021 u92 92),Z2126,Z3357⟩,⟨Z477,(R u121 Z1274 121),Z2353,Z3632⟩,⟨Z667,Z1559,(R Z2644 u123 123),Z3875⟩,⟨Z876,Z1839,(R u64 (R u56 Z2870 56) 64),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4022,(R u1 Z36 1),(R u1 Z36 1)⟩,Z909,(R u37 Z1906 37),(R u57 Z3003 57)⟩,⟨⟨(R u7 Z335 7),(R Z4113 u63 63),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1135 7),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3443⟩,⟨Z522,(R Z1364 u28 28),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3715⟩,⟨(R u71 Z745 71),(R u94 Z1635 94),(R u56 Z2666 56),Z3924⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4043,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z943,(R u37 (R u7 Z1974 7) 37),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R u65 Z415 65),Z4142,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1194,Z2236,Z3509⟩,⟨(R Z570 u28 28),(R u94 Z1476 94),Z2560,Z3782⟩,⟨Z795,Z1729,Z2762,Z3953⟩⟩,⟨⟨⟨Z178,Z4063,Z178,Z178⟩,(R Z996 u28 28),(R u57 Z2074 57),Z3322⟩,⟨Z454,(R u57 Z1239 57),Z2329,Z3572⟩,⟨Z609,(R u94 Z1542 94),Z2615,Z3854⟩,⟨(R u65 Z845 65),Z1761,(R (R Z2803 u117 117) u120 120),Z3973⟩⟩,⟨⟨⟨Z267,Z4083,Z267,Z267⟩,Z1025,(R Z2141 u58 58),Z3384⟩,⟨Z482,(R u121 Z1280 121),Z2361,Z3644⟩,⟨(R u94 Z681 94),Z1583,Z2649,Z3879⟩,⟨Z880,Z1851,(R u57 Z2920 57),(R Z3998 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4005,(R u65 Z19 65),(R u65 Z19 65)⟩,Z891,Z1867,(R u57 Z2925 57)⟩,⟨⟨Z291,(R Z4097 u124 124),Z291,Z291⟩,Z1038,(R (R Z2164 u108 108) u122 122),Z3401⟩,⟨Z491,(R (R Z1312 u28 28) u58 58),Z2370,Z3661⟩,⟨(R u7 Z710 7),Z1589,Z2655,Z3904⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4028,(R u1 Z44 1),(R u1 Z44 1)⟩,Z915,(R u101 Z1932 101),(R u64 Z3058 64)⟩,⟨⟨(R u71 Z363 71),Z4129,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1158 71),Z2225,Z3456⟩,⟨Z535,Z1384,Z2488,Z3745⟩,⟨Z764,(R u37 (R u1 Z1678 1) 37),Z2689,Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4049 u63 63),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z952,(R u56 Z2023 56),(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨(R u65 Z427 65),(R Z4150 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1209,Z2241,Z3524⟩,⟨Z583,(R u94 Z1530 94),Z2573,Z3792⟩,⟨Z801,Z1749,(R u56 Z2768 56),(R Z3959 u63 63)⟩⟩,⟨⟨⟨Z184,Z4068,Z184,Z184⟩,Z1008,(R u121 Z2100 121),Z3333⟩,⟨Z459,(R u57 Z1251 57),Z2339,Z3589⟩,⟨(R Z646 u69 69),(R u94 Z1550 94),Z2626,Z3862⟩,⟨Z865,Z1788,(R Z2832 u63 63),(R Z3979 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4015,(R u65 Z25 65),(R u65 Z25 65)⟩,Z899,(R u37 Z1885 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4102 u63 63),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1073 u69 69) u117 117),(R (R Z2169 u108 108) u122 122),Z3427⟩,⟨Z497,(R u94 Z1320 94),Z2377,Z3670⟩,⟨(R u7 Z720 7),Z1595,(R u56 Z2659 56),Z3910⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4034,(R u65 Z64 65),(R u65 Z64 65)⟩,Z919,(R u101 Z1937 101),(R u57 Z3124 57)⟩,⟨⟨(R u71 Z368 71),Z4133,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1174 71),Z2229,Z3477⟩,⟨Z544,(R (R Z1392 u92 92) u123 123),(R u57 Z2499 57),Z3762⟩,⟨Z775,(R u101 (R u65 Z1704 65) 101),Z2722,Z3940⟩⟩,⟨⟨⟨Z157,Z4055,Z157,Z157⟩,Z966,Z2052,(R u64 (R u56 Z3282 56) 64)⟩,⟨⟨Z444,Z4156,Z444,Z444⟩,Z1220,(R u37 Z2278 37),Z3534⟩,⟨(R (R Z596 u92 92) u108 108),(R u94 Z1535 94),(R Z2588 u122 122),Z3825⟩,⟨Z805,Z1753,Z2772,Z3963⟩⟩,⟨⟨⟨Z188,Z4072,Z188,Z188⟩,(R Z1018 u92 92),Z2112,Z3339⟩,⟨Z470,(R u121 Z1268 121),Z2347,Z3615⟩,⟨Z654,Z1555,Z2639,Z3868⟩,⟨Z871,Z1817,(R (R Z2856 u117 117) u120 120),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4019,(R u65 Z33 65),(R u65 Z33 65)⟩,Z905,(R u101 Z1898 101),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z330 71),Z4108,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1102 u30 30),Z2194,Z3436⟩,⟨Z509,Z1341,(R Z2408 u63 63),Z3710⟩,⟨(R u71 Z736 71),Z1606,Z2663,Z3920⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4040,(R u65 Z71 65),(R u65 Z71 65)⟩,Z928,(R u37 (R u7 Z1962 7) 37),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z387,(R Z4139 u63 63),Z387,Z387⟩,Z1183,Z2233,Z3501⟩,⟨Z564,(R Z1472 u30 30),(R u121 Z2523 121),Z3776⟩,⟨Z790,Z1726,(R u56 Z2757 56),Z3947⟩⟩,⟨⟨⟨Z162,Z4059,Z162,Z162⟩,Z993,Z2064,Z3318⟩,⟨⟨Z451,(R Z4165 u124 124),Z451,Z451⟩,(R Z1231 u120 120),(R u101 Z2307 101),Z3568⟩,⟨Z602,(R u94 Z1539 94),(R Z2592 u122 122),Z3833⟩,⟨Z833,Z1758,Z2798,Z3968⟩⟩,⟨⟨⟨Z247,Z4077,Z247,Z247⟩,(R Z1022 u92 92),Z2130,Z3372⟩,⟨Z479,(R u121 Z1276 121),Z2356,Z3633⟩,⟨Z670,Z1564,(R Z2646 u123 123),Z3876⟩,⟨Z877,Z1842,(R u64 (R u56 Z2874 56) 64),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4024,(R u1 Z38 1),(R u1 Z38 1)⟩,Z910,(R u37 Z1910 37),(R u57 Z3013 57)⟩,⟨⟨(R u7 Z339 7),Z4115,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1139 7),(R (R Z2220 u108 108) u123 123),Z3445⟩,⟨Z523,(R Z1365 u28 28),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3716⟩,⟨(R u71 Z748 71),(R (R Z1657 u92 92) u128 128),Z2667,Z3926⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4044,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z945,(R u101 (R u71 Z1988 71) 101),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R u65 Z418 65),(R Z4144 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u56 Z1195 56),Z2237,Z3510⟩,⟨(R Z571 u28 28),(R Z1499 u125 125),(R Z2562 u58 58),Z3783⟩,⟨Z796,Z1732,(R u56 Z2764 56),Z3954⟩⟩,⟨⟨⟨Z179,(R Z4064 u63 63),Z179,Z179⟩,Z997,(R u57 Z2076 57),Z3327⟩,⟨Z455,(R u57 Z1242 57),Z2330,Z3574⟩,⟨Z615,(R u94 Z1544 94),Z2616,Z3858⟩,⟨(R u65 Z847 65),Z1763,Z2806,Z3974⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4086,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1027,(R Z2142 u58 58),Z3385⟩,⟨Z484,Z1282,Z2366,Z3645⟩,⟨(R u94 Z690 94),Z1584,Z2650,Z3881⟩,⟨Z881,Z1856,(R u57 Z2921 57),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4008,(R u65 Z21 65),(R u65 Z21 65)⟩,Z892,(R Z1868 u108 108),(R u57 Z2926 57)⟩,⟨⟨(R Z298 u69 69),(R Z4098 u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1041,(R (R Z2166 u108 108) u122 122),Z3408⟩,⟨Z493,(R (R Z1313 u30 30) u58 58),Z2371,Z3663⟩,⟨(R u7 Z713 7),Z1590,Z2656,Z3906⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4031 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,Z916,(R u101 Z1933 101),(R (R Z3076 u28 28) u58 58)⟩,⟨⟨(R u71 Z365 71),(R Z4130 u63 63),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1163 71),Z2226,Z3458⟩,⟨Z538,(R (R Z1389 u92 92) u123 123),(R u57 Z2490 57),Z3752⟩,⟨Z769,(R u101 (R u65 Z1692 65) 101),(R (R Z2694 u120 120) u124 124),Z3936⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4050,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z958,(R u56 Z2028 56),(R u64 (R u56 Z3279 56) 64)⟩,⟨⟨(R u65 Z430 65),Z4151,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1210,Z2242,Z3528⟩,⟨(R Z593 u92 92),(R u94 Z1532 94),Z2574,Z3805⟩,⟨Z802,Z1750,(R u56 Z2769 56),Z3960⟩⟩,⟨⟨⟨Z185,Z4069,Z185,Z185⟩,Z1009,(R u121 Z2102 121),Z3335⟩,⟨Z460,(R u57 Z1253 57),Z2342,Z3591⟩,⟨(R Z647 u69 69),(R u94 Z1551 94),Z2627,Z3863⟩,⟨Z866,Z1799,Z2850,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4016 u63 63),(R u65 Z26 65),(R u65 Z26 65)⟩,Z902,(R u37 (R Z1888 u5 5) 37),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z320 71),Z4105,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1076,Z2170,Z3432⟩,⟨Z499,Z1322,Z2380,Z3690⟩,⟨(R u7 Z722 7),Z1597,(R u56 Z2660 56),Z3914⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4035,(R u65 Z65 65),(R u65 Z65 65)⟩,Z921,(R u101 Z1938 101),Z3158⟩,⟨⟨(R u71 Z369 71),Z4134,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1175 71),Z2230,Z3483⟩,⟨Z545,(R Z1393 u123 123),(R u57 Z2503 57),Z3763⟩,⟨Z782,Z1712,Z2753,Z3943⟩⟩,⟨⟨⟨Z158,Z4056,Z158,Z158⟩,Z970,Z2055,(R u64 Z3283 64)⟩,⟨⟨Z446,(R Z4157 u63 63),Z446,Z446⟩,Z1222,(R u37 Z2285 37),Z3563⟩,⟨(R (R Z597 u92 92) u108 108),(R u94 Z1536 94),(R Z2589 u122 122),Z3828⟩,⟨(R u1 Z814 1),Z1754,Z2773,Z3964⟩⟩,⟨⟨⟨Z189,Z4073,Z189,Z189⟩,Z1019,Z2117,Z3351⟩,⟨Z473,(R u121 Z1270 121),Z2348,Z3616⟩,⟨Z661,Z1556,(R Z2641 u123 123),Z3873⟩,⟨Z873,Z1818,(R u64 (R u56 Z2867 56) 64),Z3987⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4020,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z906,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R u57 Z3001 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4111 u124 124),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u94 Z1117 94),Z2195,Z3437⟩,⟨Z512,(R Z1362 u28 28),Z2435,Z3712⟩,⟨(R u71 Z739 71),(R (R Z1627 u28 28) u30 30),(R u56 Z2664 56),Z3922⟩⟩,⟨⟨⟨Z87,Z4041,Z87,Z87⟩,Z938,(R u37 (R u7 Z1971 7) 37),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R u1 Z398 1),Z4140,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u56 Z1189 56),Z2234,Z3505⟩,⟨(R Z567 u28 28),(R u94 Z1474 94),(R u121 Z2529 121),Z3778⟩,⟨Z791,Z1727,Z2758,Z3948⟩⟩,⟨⟨⟨Z163,Z4060,Z163,Z163⟩,(R Z994 u28 28),(R u57 Z2067 57),Z3319⟩,⟨⟨Z452,(R (R Z4166 u63 63) u124 124),Z452,Z452⟩,(R Z1234 u120 120),(R u101 Z2320 101),Z3569⟩,⟨Z605,(R u94 Z1540 94),(R Z2593 u122 122),Z3841⟩,⟨(R u65 Z840 65),Z1759,Z2799,Z3970⟩⟩,⟨⟨⟨Z261,(R Z4078 u63 63),Z261,Z261⟩,Z1023,(R Z2138 u58 58),Z3375⟩,⟨Z480,(R u121 Z1277 121),Z2358,Z3635⟩,⟨(R Z675 u30 30),Z1565,Z2647,Z3877⟩,⟨Z878,Z1843,(R u56 Z2882 56),(R Z3996 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4025,(R u1 Z39 1),(R u1 Z39 1)⟩,Z911,(R u37 Z1911 37),(R u57 Z3014 57)⟩,⟨⟨(R u7 Z341 7),(R Z4126 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1141 7),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3446⟩,⟨Z525,(R Z1366 u28 28),(R (R Z2485 u111 111) u128 128),Z3722⟩,⟨Z758,(R u37 (R u1 Z1666 1) 37),Z2676,Z3928⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4045,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z947,(R u101 (R u71 Z1997 71) 101),(R u64 (R u56 Z3275 56) 64)⟩,⟨⟨(R u65 Z421 65),Z4145,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u56 Z1197 56),Z2238,Z3512⟩,⟨(R Z572 u28 28),(R u94 Z1527 94),(R Z2563 u58 58),Z3784⟩,⟨Z797,Z1734,(R u56 Z2765 56),Z3955⟩⟩,⟨⟨⟨Z181,Z4065,Z181,Z181⟩,Z999,(R u57 Z2080 57),Z3328⟩,⟨Z456,(R u57 Z1244 57),Z2333,Z3575⟩,⟨(R Z621 u5 5),(R u94 Z1545 94),Z2617,Z3859⟩,⟨(R u65 Z851 65),Z1765,(R u56 Z2807 56),Z3975⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4088,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1028,(R Z2143 u58 58),Z3386⟩,⟨Z485,Z1288,Z2367,Z3651⟩,⟨(R u94 Z697 94),Z1585,Z2651,Z3896⟩,⟨Z882,Z1857,(R u57 Z2922 57),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4010,(R u65 Z22 65),(R u65 Z22 65)⟩,Z894,(R Z1869 u108 108),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z303 7),Z4099,(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z1046 u5 5),(R (R Z2167 u108 108) u122 122),Z3410⟩,⟨Z494,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2372,Z3665⟩,⟨(R u7 Z716 7),Z1592,Z2657,Z3908⟩⟩,⟨⟨⟨Z61,Z4032,Z61,Z61⟩,Z917,(R u101 Z1934 101),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z366 71),(R Z4131 u63 63),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1165 71),Z2227,Z3471⟩,⟨Z540,(R (R Z1390 u92 92) u123 123),(R u57 Z2493 57),Z3756⟩,⟨Z770,(R u101 (R u65 Z1698 65) 101),(R (R Z2699 u120 120) u124 124),(R Z3938 u63 63)⟩⟩,⟨⟨⟨Z141,Z4052,Z141,Z141⟩,Z961,Z2033,(R u64 Z3280 64)⟩,⟨⟨Z440,(R Z4152 u63 63),Z440,Z440⟩,Z1213,Z2243,Z3530⟩,⟨(R Z594 u108 108),(R u94 Z1533 94),Z2579,Z3820⟩,⟨Z803,Z1751,Z2770,Z3961⟩⟩,⟨⟨⟨Z186,Z4070,Z186,Z186⟩,Z1012,(R u121 Z2106 121),Z3336⟩,⟨Z467,(R u57 Z1254 57),Z2345,Z3593⟩,⟨(R Z651 u69 69),(R u94 Z1552 94),Z2630,Z3864⟩,⟨Z868,Z1813,(R (R Z2853 u117 117) u120 120),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4017,(R u65 Z31 65),(R u65 Z31 65)⟩,Z903,(R u101 Z1890 101),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z321 71),Z4106,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1097 u30 30),Z2191,Z3433⟩,⟨Z500,(R u94 Z1331 94),Z2395,Z3707⟩,⟨(R u7 Z723 7),Z1598,Z2661,Z3916⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4037,(R u65 Z69 65),(R u65 Z69 65)⟩,Z922,(R u101 Z1939 101),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u71 Z370 71),(R Z4137 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1177,Z2231,Z3498⟩,⟨Z546,(R Z1469 u30 30),Z2511,Z3774⟩,⟨Z783,Z1723,(R u56 Z2754 56),Z3944⟩⟩,⟨⟨⟨Z160,Z4057,Z160,Z160⟩,Z973,(R Z2058 u120 120),(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨Z447,(R Z4159 u124 124),Z447,Z447⟩,Z1225,(R u37 Z2291 37),Z3564⟩,⟨(R (R Z598 u92 92) u108 108),(R u94 Z1537 94),Z2590,Z3829⟩,⟨(R u1 Z823 1),Z1755,Z2796,Z3965⟩⟩,⟨⟨⟨Z190,Z4074,Z190,Z190⟩,(R Z1020 u92 92),Z2124,Z3352⟩,⟨Z476,(R u121 Z1271 121),Z2349,Z3620⟩,⟨Z665,Z1558,(R Z2642 u123 123),Z3874⟩,⟨Z875,Z1822,(R u64 (R u56 Z2868 56) 64),Z3990⟩⟩⟩,⟨⟨⟨⟨Z35,Z4021,Z35,Z35⟩,Z908,Z1905,(R u57 Z3002 57)⟩,⟨⟨Z334,Z4112,Z334,Z334⟩,(R u94 Z1120 94),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3439⟩,⟨Z519,(R Z1363 u28 28),Z2457,Z3713⟩,⟨(R u71 Z742 71),(R u94 Z1634 94),(R u56 Z2665 56),Z3923⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4042,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z940,(R u37 (R u7 Z1973 7) 37),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z410,Z4141,Z410,Z410⟩,Z1193,Z2235,Z3506⟩,⟨(R Z569 u28 28),(R u94 Z1475 94),Z2541,Z3780⟩,⟨Z794,Z1728,Z2760,Z3952⟩⟩,⟨⟨⟨Z164,(R Z4062 u124 124),Z164,Z164⟩,(R Z995 u28 28),(R u57 Z2070 57),Z3321⟩,⟨⟨Z453,(R Z4167 u63 63),Z453,Z453⟩,Z1235,(R (R Z2325 u111 111) u125 125),Z3570⟩,⟨Z606,(R u94 Z1541 94),Z2594,Z3853⟩,⟨(R u65 Z843 65),Z1760,(R (R Z2802 u117 117) u120 120),Z3971⟩⟩,⟨⟨⟨Z264,Z4080,Z264,Z264⟩,Z1024,(R Z2140 u58 58),Z3382⟩,⟨Z481,(R u121 Z1279 121),Z2359,Z3641⟩,⟨(R Z678 u30 30),Z1580,(R u56 Z2648 56),Z3878⟩,⟨Z879,Z1845,(R u57 Z2919 57),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4026,(R u1 Z42 1),(R u1 Z42 1)⟩,Z912,(R u37 Z1912 37),(R u57 Z3015 57)⟩,⟨⟨(R u7 Z342 7),(R Z4127 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1146 7),(R (R Z2222 u111 111) u123 123),Z3451⟩,⟨Z526,Z1367,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3724⟩,⟨Z759,(R u37 (R u1 Z1672 1) 37),Z2677,(R Z3933 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4047 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z948,(R u101 (R u71 Z2000 71) 101),(R u64 Z3276 64)⟩,⟨⟨(R u65 Z422 65),(R Z4146 u63 63),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u56 Z1200 56),Z2239,Z3514⟩,⟨Z573,(R u94 Z1528 94),(R Z2565 u58 58),Z3789⟩,⟨Z799,Z1735,(R u56 Z2766 56),(R Z3957 u124 124)⟩⟩,⟨⟨⟨Z182,Z4066,Z182,Z182⟩,Z1000,(R u121 Z2093 121),Z3330⟩,⟨Z457,(R u57 Z1245 57),Z2335,Z3578⟩,⟨(R Z625 u5 5),(R u94 Z1546 94),Z2618,Z3860⟩,⟨Z859,Z1773,(R u56 Z2813 56),(R Z3977 u124 124)⟩⟩,⟨⟨⟨Z285,Z4090,Z285,Z285⟩,Z1032,Z2152,Z3388⟩,⟨Z486,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2368,Z3652⟩,⟨Z700,Z1586,(R u56 Z2652 56),Z3898⟩,⟨Z883,(R Z1865 u108 108),(R u57 Z2923 57),Z4001⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
