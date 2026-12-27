import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12080021511) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351717) (lf 106115557187757) (lf 15637979301)) (node (node (lf 918828892453707908) (lf 11274838056) (lf 918828892453707908) (lf 918828892453707908)) (lf 58826892337187) (lf 565315) (lf 111225344864161882050265136)) (node (node (lf 47830836387863) (lf 12483166266) (lf 47830836387863) (lf 47830836387863)) (lf 106114751733905) (lf 909391) (lf 3260687)) (node (node (lf 8117288054694580748428) (lf 16643981424) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 66524279119913) (lf 136903762043081) (lf 3539273))) (node (node (node (lf 2483200005) (lf 15033491552) (lf 2483200005) (lf 2483200005)) (lf 99517145063557) (lf 139100905971869) (lf 1044962122311188646)) (node (node (lf 11879456909) (lf 11543273516) (lf 11879456909) (lf 11879456909)) (lf 97318390243469) (lf 1613957) (lf 16711876792)) (node (node (lf 18143619768329) (lf 13422362691) (lf 18143619768329) (lf 18143619768329)) (lf 3557072917) (lf 1761491) (lf 3440927)) (node (lf 18144022470681) (lf 106115288703145) (lf 14832853147) (lf 3318163))) (node (node (node (lf 1368199) (lf 13087473688) (lf 1368199) (lf 1368199)) (lf 56628540203047) (lf 11732417495893667069982) (lf 136904835915977)) (node (node (lf 12013756563) (lf 13087703092) (lf 12013756563) (lf 12013756563)) (lf 91277957943850287122169894) (lf 99135754527527676485861384) (lf 17114710206)) (node (node (lf 7969822190145161576596) (lf 13422420040) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1499191) (lf 120960776290452) (lf 3391797)) (node (lf 88521357631641) (lf 1414164371881811994) (lf 16980386013) (lf 3375473))) (node (node (node (lf 92919001391241) (lf 13087506460) (lf 92919001391241) (lf 92919001391241)) (lf 89464347826477860678582280) (lf 1581121) (lf 15906480301)) (node (node (lf 12147925139) (lf 12214460470) (lf 12147925139) (lf 12147925139)) (lf 62126769446959) (lf 119860593524930) (lf 3285391)) (node (node (lf 981886983952629915) (lf 2080847) (lf 981886983952629915) (lf 981886983952629915)) (lf 855784546461073558) (lf 66526963769431) (lf 3375425)) (node (lf 8265006124671624773784) (lf 33539064504365) (lf 106390194929469984315408416) (lf 3375485)))) (node (node (node (node (lf 1597573) (lf 12482723847) (lf 1597573) (lf 1597573)) (lf 29140078370853) (lf 139100906021045) (lf 127558517031076)) (node (node (lf 9961593105864873607174) (lf 13892911144) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102815948431523) (lf 1728707) (lf 1859795)) (node (node (lf 100615582834835) (lf 12885450816) (lf 100615582834835) (lf 100615582834835)) (lf 12282405043) (lf 1712209) (lf 3178773)) (node (node (lf 2214846487) (lf 17047683192) (lf 2214846487) (lf 2214846487)) (lf 66524816023577) (lf 16711950553) (lf 3260747))) (node (node (node (lf 11074084997) (lf 16912449543) (lf 11074084997) (lf 11074084997)) (lf 12148121765) (lf 9298023808194401697948) (lf 62129454243913)) (node (node (lf 14026940553) (lf 13892943916) (lf 14026940553) (lf 14026940553)) (lf 6936768500368374268044) (lf 98531217821735768159698950) (lf 14020102025498287898684)) (node (node (lf 84628054252200188107210772) (lf 14362001475) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 103915996995749) (lf 14430134419) (lf 3375401)) (node (lf 53328528793625) (lf 136901614280873) (lf 68725987057755) (lf 3440993))) (node (node (node (lf 40133852209157) (lf 123155503644696) (lf 40133852209157) (lf 40133852209157)) (lf 100617059377319) (lf 140200686117047) (lf 16712016041)) (node (node (lf 29138736029715) (lf 117659824472116) (lf 29138736029715) (lf 29138736029715)) (lf 16040468655) (lf 8560262142083443769540) (lf 70926889525313)) (node (node (lf 1269787) (lf 13422690376) (lf 1269787) (lf 1269787)) (lf 1396146674501730326) (lf 1761367) (lf 3522869)) (node (lf 123708011454623) (lf 105015911276699) (lf 139103322218653) (lf 3482023))) (node (node (node (lf 7379454313395251101828) (lf 117658213859356) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128104984289447) (lf 96718788228421268288176160) (lf 62129856929895)) (node (node (lf 99516071190661) (lf 12214730806) (lf 99516071190661) (lf 99516071190661)) (lf 62126769446957) (lf 14832771277) (lf 3416479)) (node (node (lf 33537319477269) (lf 136353804124246) (lf 33537319477269) (lf 33537319477269)) (lf 31339772813337) (lf 66526426882073) (lf 3506497)) (node (lf 1335331) (lf 68723570860077) (lf 123709823778976) (lf 3473789)))) (node (node (node (node (lf 1597587) (lf 1597575) (lf 1597587) (lf 1597587)) (lf 99517145063587) (lf 106115557138605) (lf 61029808136231)) (node (node (lf 1302663) (lf 11275206696) (lf 1302663) (lf 1302663)) (lf 102266259726498) (lf 13758963909) (lf 1024121)) (node (node (lf 100615985488019) (lf 13893107776) (lf 100615985488019) (lf 100615985488019)) (lf 12550856883) (lf 53331750363153) (lf 3375385)) (node (lf 86441664369572614550798358) (lf 101717107974297) (lf 16711884953) (lf 3424599))) (node (node (node (lf 13221798021) (lf 85772107743256) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 35738356244535) (lf 57731273269289)) (node (node (lf 7674638256168252833928) (lf 11543642156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709974640019669132) (lf 8486466157489704943750) (lf 16980345020)) (node (node (lf 88520954929301) (lf 917571) (lf 88520954929301) (lf 88520954929301)) (lf 103916265447573) (lf 14832787653) (lf 3506473)) (node (lf 53328528777241) (lf 136902151184537) (lf 68725987057693) (lf 3539297))) (node (node (node (lf 40134926016521) (lf 17046896664) (lf 40134926016521) (lf 40134926016521)) (lf 127005875364007) (lf 140200551866551) (lf 1941613)) (node (node (lf 10182728842672787832836) (lf 136351522422836) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12819226791) (lf 8560262142083443753096) (lf 70926620958785)) (node (node (lf 10404368998033204142098) (lf 14362001487) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015642841255) (lf 12617996333166656798742) (lf 3473719)) (node (lf 106113677893777) (lf 855787295844221082) (lf 139103053652125) (lf 3375481))) (node (node (node (lf 24740957888517) (lf 136349911810076) (lf 24740957888517) (lf 24740957888517)) (lf 8560118009301034123428) (lf 106115691421873) (lf 140203773452463)) (node (node (lf 10537312389) (lf 105565599039546) (lf 10537312389) (lf 10537312389)) (lf 62126769446929) (lf 15906480325) (lf 3383707)) (node (node (lf 85837127663781805736230924) (lf 15033303136) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 66524816023607) (lf 66526426767385) (lf 3342661)) (node (lf 11208532131) (lf 68723839311925) (lf 15504007331) (lf 3342721)))) (node (node (node (node (lf 1409359877) (lf 1695879) (lf 1409359877) (lf 1409359877)) (lf 12148056227) (lf 139101174472877) (lf 13208364209916567142438)) (node (node (lf 927837191354318982) (lf 98967589650476) (lf 927837191354318982) (lf 927837191354318982)) (lf 90673421238059478307602444) (lf 13490495621) (lf 13872528070709319761976)) (node (node (lf 7895918115861830975622) (lf 12885819456) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550824083) (lf 123709085556937) (lf 3490073)) (node (lf 10671579287) (lf 136902151184567) (lf 9150593986187843141784) (lf 3277149))) (node (node (node (lf 319495) (lf 100065759117336) (lf 319495) (lf 319495)) (lf 56628003282983) (lf 35738356211743) (lf 66527500509225)) (node (node (lf 10403094675) (lf 100067638165556) (lf 10403094675) (lf 10403094675)) (lf 7449485359) (lf 99135754527527676485877828) (lf 2089198)) (node (node (lf 88520954912905) (lf 16912449603) (lf 88520954912905) (lf 88520954912905)) (lf 846777897163571348) (lf 14832836757) (lf 3457325)) (node (lf 53328528744465) (lf 9150449853405433495704) (lf 16980353243) (lf 3539303))) (node (node (node (lf 92918464454789) (lf 100066027552796) (lf 92918464454789) (lf 92918464454789)) (lf 1384489) (lf 140200551833759) (lf 68727060930605)) (node (node (lf 99516071190675) (lf 105565330604086) (lf 99516071190675) (lf 99516071190675)) (lf 26941189365801) (lf 12175328519692063703106) (lf 3187075)) (node (node (lf 120407060603027) (lf 16643981391) (lf 120407060603027) (lf 120407060603027)) (lf 855785096552530086) (lf 118761685827734) (lf 3391803)) (node (lf 123705863905425) (lf 35738222026805) (lf 12913148743045081579550) (lf 3506553))) (node (node (node (lf 95118293082253) (lf 98967321215016) (lf 95118293082253) (lf 95118293082253)) (lf 8560118009301034107016) (lf 869299194305118368) (lf 62129722695729)) (node (node (lf 1237015) (lf 13893058618) (lf 1237015) (lf 1237015)) (lf 106114751783081) (lf 8707854109071898083468) (lf 3195149)) (node (node (lf 103914386186389) (lf 15435956326) (lf 103914386186389) (lf 103914386186389)) (lf 35737953542185) (lf 14564384921) (lf 3408201)) (node (lf 11476983971) (lf 33538661785629) (lf 15906660517) (lf 11274616839))))) (node (node (node (node (node (lf 1106053) (lf 12080701492) (lf 1106053) (lf 1106053)) (lf 24741763391523) (lf 139101174472891) (lf 15906414757)) (node (node (lf 647185) (lf 13087604776) (lf 647185) (lf 647185)) (lf 58827831877675) (lf 581699) (lf 111225898279995991998988336)) (node (node (lf 47832447000599) (lf 136351925076026) (lf 47832447000599) (lf 47832447000599)) (lf 797232803100295312) (lf 1712335) (lf 3293455)) (node (node (lf 8117414157133615939732) (lf 16912449648) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279119897) (lf 119311441666201) (lf 3162443))) (node (node (node (lf 4630683653) (lf 1106032) (lf 4630683653) (lf 4630683653)) (lf 12148088997) (lf 139100905906333) (lf 1071983720075411622)) (node (node (lf 14026940557) (lf 13087637548) (lf 14026940557) (lf 14026940557)) (lf 130304812916909) (lf 1630279) (lf 136904768684216)) (node (node (lf 31338296188951) (lf 13423370312) (lf 31338296188951) (lf 31338296188951)) (lf 11363464596172608667668) (lf 1794259) (lf 3178785)) (node (lf 35736342749213) (lf 106115288703129) (lf 14698569883) (lf 3342687))) (node (node (node (lf 1630343) (lf 109961363914776) (lf 1630343) (lf 1630343)) (lf 88859811120685952352403462) (lf 140200686117051) (lf 136904835915945)) (node (node (lf 7748434236364146507923) (lf 109963242962996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702699) (lf 114912455614661) (lf 70926889590897)) (node (node (lf 7969822186296669536392) (lf 117661166649416) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638307581975) (lf 118761350267028) (lf 3424565)) (node (lf 106113677910173) (lf 105016045559987) (lf 15101304989) (lf 3408241))) (node (node (node (lf 110512261243017) (lf 109961632350236) (lf 110512261243017) (lf 110512261243017)) (lf 89464347826477860678565896) (lf 96716463925156082222497824) (lf 139104127393965)) (node (node (lf 86321931657349) (lf 13893025846) (lf 86321931657349) (lf 86321931657349)) (lf 35737416605737) (lf 5436448837) (lf 3293443)) (node (node (lf 981886983952621714) (lf 2080975) (lf 981886983952621714) (lf 981886983952621714)) (lf 1515577) (lf 53332287348761) (lf 3408193)) (node (lf 8265006124671624773776) (lf 33539064504349) (lf 123709890961569) (lf 3391869)))) (node (node (node (node (lf 1204359) (lf 12483354682) (lf 1204359) (lf 1204359)) (lf 24741763391493) (lf 103916399599773) (lf 129757540286628)) (node (node (lf 1187975) (lf 117659019165736) (lf 1187975) (lf 1187975)) (lf 102816082649251) (lf 1859779) (lf 1859763)) (node (node (lf 100615985504407) (lf 13087801408) (lf 100615985504407) (lf 100615985504407)) (lf 12550840499) (lf 53331750395977) (lf 3195157)) (node (node (lf 4228128799) (lf 17047715964) (lf 4228128799) (lf 4228128799)) (lf 66524279021593) (lf 15101272217) (lf 3342667))) (node (node (node (lf 13221568645) (lf 16912539772) (lf 13221568645) (lf 13221568645)) (lf 11611185285) (lf 9298023808194401632412) (lf 62129454243881)) (node (node (lf 11879587985) (lf 117659287601196) (lf 11879587985) (lf 11879587985)) (lf 8707709976289488486564) (lf 127008023060679) (lf 139104127525053)) (node (node (lf 84628054252196339615170568) (lf 14362894422) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 103915996995733) (lf 14698569875) (lf 3408169)) (node (lf 53330676293663) (lf 136901614280857) (lf 53332555816989) (lf 3473761))) (node (node (node (lf 40134925950981) (lf 10201464856) (lf 40134925950981) (lf 40134925950981)) (lf 127005875314855) (lf 140200686117039) (lf 15638012073)) (node (node (lf 15944596496389) (lf 123157382692916) (lf 15944596496389) (lf 15944596496389)) (lf 11745452199) (lf 7969930299079227113608) (lf 70926889394241)) (node (node (lf 32437673631771) (lf 136352864600136) (lf 32437673631771) (lf 32437673631771)) (lf 11437260579666835849238) (lf 52232641372183) (lf 3359031)) (node (lf 88521223381137) (lf 105015911211163) (lf 16980353229) (lf 3506545))) (node (node (node (lf 7379454317793297612932) (lf 123155772080156) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 128104447385737) (lf 96718788228421268019740704) (lf 62129856929839)) (node (node (lf 10268876933) (lf 136351656640566) (lf 10268876933) (lf 10268876933)) (lf 35737416572945) (lf 15906513101) (lf 3449251)) (node (node (lf 51129237020685) (lf 138552827412566) (lf 51129237020685) (lf 51129237020685)) (lf 66524279136309) (lf 66526963769417) (lf 3522881)) (node (lf 2617548835) (lf 68723570860061) (lf 123709555343520) (lf 3506557)))) (node (node (node (node (lf 1597603) (lf 13422878792) (lf 1597603) (lf 1597603)) (lf 11342749859) (lf 106115557138589) (lf 1612349146718330950)) (node (node (lf 1433735) (lf 136350717116456) (lf 1433735) (lf 1433735)) (lf 1417261) (lf 13758963909) (lf 991285)) (node (node (lf 118209782145171) (lf 117660629778496) (lf 118209782145171) (lf 118209782145171)) (lf 12282388643) (lf 62127843385361) (lf 3408153)) (node (lf 10805829787) (lf 136901614297269) (lf 136904298930377) (lf 3473751))) (node (node (node (lf 7231862348606289805445) (lf 92369177608216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 30239321546787) (lf 35738356244527) (lf 66528037642313)) (node (node (lf 1204243) (lf 136350985551916) (lf 1204243) (lf 1204243)) (lf 8707709976289488437388) (lf 1646665) (lf 139104060407996)) (node (node (lf 119307280507029) (lf 1597552) (lf 119307280507029) (lf 119307280507029)) (lf 101716973625493) (lf 14832787605) (lf 3522857)) (node (lf 35736342732817) (lf 136901614182553) (lf 12839492372788972978204) (lf 3359079))) (node (node (node (lf 40134926082057) (lf 92369446043676) (lf 40134926082057) (lf 40134926082057)) (lf 6715398561535624495238) (lf 140200551866543) (lf 68727060930667)) (node (node (lf 10182836929063844724740) (lf 138550545711156) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 16040452263) (lf 647245) (lf 70926084087873)) (node (node (lf 87421711769747) (lf 15033172047) (lf 87421711769747) (lf 87421711769747)) (lf 100617327796375) (lf 118761685926086) (lf 3506487)) (node (lf 123705863938193) (lf 846779546229620890) (lf 9298167940976811278492) (lf 3424633))) (node (node (node (lf 9887797112474236461060) (lf 138548935098396) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8560081976655523119240) (lf 106115557171361) (lf 131407076245678)) (node (node (lf 12147990677) (lf 13087752250) (lf 12147990677) (lf 12147990677)) (lf 91882494649641645491191824) (lf 13758931085) (lf 3227913)) (node (node (lf 88521223397525) (lf 136354475212896) (lf 88521223397525) (lf 88521223397525)) (lf 31339772715033) (lf 15101272279) (lf 3227975)) (node (lf 11476967587) (lf 35738221912093) (lf 15906709731) (lf 10201653272)))) (node (node (node (node (lf 2483101701) (lf 14362001415) (lf 2483101701) (lf 2483101701)) (lf 99517413531813) (lf 139101174472861) (lf 131407277777095)) (node (node (lf 5435957257) (lf 100067101294636) (lf 5435957257) (lf 5435957257)) (lf 97318390292645) (lf 13490495621) (lf 136904835801273)) (node (node (lf 7896026205551489900678) (lf 136352327729216) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 6863008549520194945170) (lf 1008921229322191048) (lf 3522841)) (node (lf 12819095707) (lf 101717107875993) (lf 1794139) (lf 3211615))) (node (node (node (lf 581639) (lf 102264782405656) (lf 581639) (lf 581639)) (lf 56628540153895) (lf 34638576148527) (lf 16712016103)) (node (node (lf 12013707411) (lf 102266661453876) (lf 12013707411) (lf 12013707411)) (lf 3154468903) (lf 99135164195684672269221896) (lf 17114710206)) (node (node (lf 119307817394313) (lf 16913031292) (lf 119307817394313) (lf 119307817394313)) (lf 828761849185206420) (lf 14564237461) (lf 3522861)) (node (lf 53330676293657) (lf 9150449853405299277976) (lf 14832853149) (lf 3285391))) (node (node (node (lf 92919001325701) (lf 102265050841116) (lf 92919001325701) (lf 92919001325701)) (lf 89462576903014139050622984) (lf 7084410014100092207262) (lf 62129722466349)) (node (node (lf 10268876947) (lf 12214362166) (lf 10268876947) (lf 10268876947)) (lf 62125695688749) (lf 1679555) (lf 3195139)) (node (node (lf 120409073885339) (lf 16644694136) (lf 120409073885339) (lf 120409073885339)) (lf 855785096552530070) (lf 118211594469526) (lf 3277119)) (node (lf 123708011454617) (lf 35738222026797) (lf 1843297) (lf 3539321))) (node (node (node (lf 95118293049477) (lf 100066832859176) (lf 95118293049477) (lf 95118293049477)) (lf 1400875) (lf 869299194305052832) (lf 70926083956785)) (node (node (lf 30238247673875) (lf 117660227125306) (lf 30238247673875) (lf 30238247673875)) (lf 106114751766697) (lf 663631) (lf 3162383)) (node (node (lf 103914386186381) (lf 136354877866086) (lf 103914386186381) (lf 103914386186381)) (lf 35737953542169) (lf 123709622509769) (lf 3424585)) (node (lf 12013854883) (lf 68723570810909) (lf 15235326117) (lf 11275395112))))) (node (node (node (node (node (lf 1204357) (lf 12214255623) (lf 1204357) (lf 1204357)) (lf 29139809902627) (lf 103916399665325) (lf 129757943185604)) (node (node (lf 647199) (lf 109962437656616) (lf 647199) (lf 647199)) (lf 10994736874783114616866) (lf 1614019) (lf 111225898279995991730552880)) (node (node (lf 47832447049751) (lf 138550948364346) (lf 47832447049751) (lf 47832447049751)) (lf 864788446912544912) (lf 1695943) (lf 3326223)) (node (node (lf 8117414155484147122316) (lf 2080880) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35737953443865) (lf 136903762043033) (lf 3195211))) (node (node (node (lf 4630814725) (lf 16643981319) (lf 4630814725) (lf 4630814725)) (lf 11342749829) (lf 7084401006900703232156) (lf 1908841)) (node (node (lf 10805715081) (lf 109962706092076) (lf 10805715081) (lf 10805715081)) (lf 130304812884133) (lf 56630687899719) (lf 136904768684216)) (node (node (lf 31337759301641) (lf 647235) (lf 31337759301641) (lf 31337759301641)) (lf 103916265447603) (lf 1728659) (lf 3359011)) (node (lf 53328528793629) (lf 136902151184565) (lf 120960977617050) (lf 3375457))) (node (node (node (lf 1122313) (lf 10201194520) (lf 1122313) (lf 1122313)) (lf 100616656707747) (lf 106115691372719) (lf 128108608430249)) (node (node (lf 1220629) (lf 12080242740) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 128107132035269) (lf 70926889590849)) (node (node (lf 7969822190145161576584) (lf 123158724870216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1396149973103861798) (lf 120960373522580) (lf 3473717)) (node (lf 106113677910169) (lf 105016045559979) (lf 139103322218701) (lf 3441009))) (node (node (node (lf 6198790635083801870468) (lf 10469629980) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 92919941079177) (lf 96718788228421268288241712) (lf 138554371571884)) (node (node (lf 99516339658901) (lf 117659958689846) (lf 99516339658901) (lf 99516339658901)) (lf 26941055115281) (lf 7315529805) (lf 3326211)) (node (node (lf 1286173) (lf 123159664394326) (lf 1286173) (lf 1286173)) (lf 35737953558581) (lf 66526426882121) (lf 3440961)) (node (lf 8265006124671624741008) (lf 68723570860085) (lf 123709823844560) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 12885426183) (lf 1335431) (lf 1335431)) (lf 29139809902597) (lf 139100906021037) (lf 129757942939812)) (node (node (lf 1302673) (lf 123156577386536) (lf 1302673) (lf 1302673)) (lf 95669055742114) (lf 1613893) (lf 1728691)) (node (node (lf 118208171548823) (lf 109964048269376) (lf 118208171548823) (lf 118208171548823)) (lf 12148170915) (lf 62128917192781) (lf 3211543)) (node (lf 4228112407) (lf 106115288719541) (lf 16711885001) (lf 3342673))) (node (node (node (lf 11074183301) (lf 2080775) (lf 11074183301) (lf 11074183301)) (lf 12148056197) (lf 9298023808193998979228) (lf 66527500755017)) (node (node (lf 14027071633) (lf 123156845821996) (lf 14027071633) (lf 14027071633)) (lf 8707655931444491223180) (lf 7896134315035445444742) (lf 16980476124)) (node (node (lf 84628054252200188107210760) (lf 15033172035) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 99517816152213) (lf 14564352197) (lf 3424553)) (node (lf 18143888220177) (lf 106115288604825) (lf 68725987057741) (lf 3490145))) (node (node (node (lf 22541666230281) (lf 136349643374616) (lf 22541666230281) (lf 22541666230281)) (lf 100617059360931) (lf 140200686117023) (lf 136904835670185)) (node (node (lf 29139004497941) (lf 126455917625396) (lf 29139004497941) (lf 29139004497941)) (lf 12819226795) (lf 8560226109437932765320) (lf 70926621089889)) (node (node (lf 32437539397651) (lf 138551887888456) (lf 32437539397651) (lf 32437539397651)) (lf 101717107957927) (lf 1540282755513507910) (lf 3408183)) (node (lf 106113677893785) (lf 102816351084699) (lf 14832738461) (lf 3539313))) (node (node (node (lf 7379454317793767399558) (lf 126454307012636) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 128105521225897) (lf 96718788228420168508112928) (lf 62129856897071)) (node (node (lf 12147957909) (lf 138550679928886) (lf 12147957909) (lf 12147957909)) (lf 62126769446953) (lf 14027432077) (lf 3482023)) (node (node (lf 51131384569877) (lf 17047404630) (lf 51131384569877) (lf 51131384569877)) (lf 35737953558569) (lf 53332287234073) (lf 3547567)) (node (lf 2886000675) (lf 35738221977645) (lf 1892579) (lf 3539325)))) (node (node (node (node (lf 873787397950718084) (lf 647175) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517413499043) (lf 139101174472885) (lf 1612349146718330918)) (node (node (lf 1433759) (lf 138549740404776) (lf 1433759) (lf 1433759)) (lf 90673421238059478307651620) (lf 112713432342661) (lf 1024053)) (node (node (lf 118209782210711) (lf 123158187999296) (lf 118209782210711) (lf 118209782210711)) (lf 12282388627) (lf 62128917192721) (lf 3424537)) (node (lf 10805829783) (lf 106115288719529) (lf 136904298930329) (lf 3490135))) (node (node (node (lf 73735) (lf 94568200896536) (lf 73735) (lf 73735)) (lf 56627600613411) (lf 35738356244511) (lf 66528037642281)) (node (node (lf 1543675923) (lf 138550008840236) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 44535120453641) (lf 139104060407996)) (node (node (lf 88520954929289) (lf 16643981379) (lf 88520954929289) (lf 88520954929289)) (lf 103915996881045) (lf 14161584277) (lf 3326251)) (node (lf 53330676293661) (lf 7084382990303170461848) (lf 15101305051) (lf 3457383))) (node (node (node (lf 79791760533807327459983364) (lf 94568469331996) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8486285992611741450374) (lf 140200551866527) (lf 62129722712109)) (node (node (lf 10182836931262867980292) (lf 17047126068) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 16040583343) (lf 745551) (lf 14167680481138641338464)) (node (node (lf 102815008792731) (lf 917583) (lf 102815008792731) (lf 102815008792731)) (lf 105015642742935) (lf 118761685926038) (lf 3522871)) (node (lf 123708011454621) (lf 855786745484361882) (lf 53332690034775) (lf 3449251))) (node (node (node (lf 86321394720901) (lf 17046929436) (lf 86321394720901) (lf 86321394720901)) (lf 8560118005452542083208) (lf 7121298999747529801888) (lf 139654017433774)) (node (node (lf 12147925125) (lf 109963645616186) (lf 12147925125) (lf 12147925125)) (lf 97318524526761) (lf 15906611405) (lf 3326217)) (node (node (lf 103914654638235) (lf 138553498501216) (lf 103914654638235) (lf 103914654638235)) (lf 66524279136297) (lf 14564384969) (lf 3342663)) (node (lf 12013838499) (lf 68723839311917) (lf 15638225061) (lf 10469212167)))) (node (node (node (node (lf 4630585349) (lf 14362402902) (lf 4630585349) (lf 4630585349)) (lf 95119098552453) (lf 103915996946589) (lf 1071984270166999238)) (node (node (lf 82209907429036952849055752) (lf 102266124582956) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 103915460059301) (lf 1679557) (lf 16712007896)) (node (node (lf 7896026205551422750854) (lf 138551351017536) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1482805) (lf 941365585509941392) (lf 3326235)) (node (lf 12819095703) (lf 136901614297257) (lf 6376104027) (lf 3244383))) (node (node (node (lf 1122439) (lf 105563317338136) (lf 1122439) (lf 1122439)) (lf 30239724199971) (lf 34638576148511) (lf 15638257865)) (node (node (lf 14161191059) (lf 105565196386356) (lf 14161191059) (lf 14161191059)) (lf 7449468967) (lf 99135754527523827993837576) (lf 2089150)) (node (node (lf 6789122479188201341064) (lf 2080835) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846776247694688404) (lf 14832672917) (lf 3457327)) (node (lf 53330676293649) (lf 1531963) (lf 139103053766813) (lf 3309935))) (node (node (node (lf 110511187370117) (lf 105563585773596) (lf 110511187370117) (lf 110511187370117)) (lf 89464347826477860678582308) (lf 9371810785588751483038) (lf 16980484301)) (node (node (lf 99516339626131) (lf 13087719478) (lf 99516339626131) (lf 99516339626131)) (lf 35737416622121) (lf 1794253) (lf 3227907)) (node (node (lf 837756402579759250) (lf 16912449615) (lf 837756402579759250) (lf 837756402579759250)) (lf 828762948696850582) (lf 1777753) (lf 3326271)) (node (lf 123708011454609) (lf 35738222026781) (lf 106390194929471084095537232) (lf 3187075))) (node (node (node (lf 112711552966797) (lf 102265856147496) (lf 112711552966797) (lf 112711552966797)) (lf 32438747504683) (lf 869299194036617376) (lf 111225898279995991999184976)) (node (node (lf 47830433718291) (lf 123157785346106) (lf 47830433718291) (lf 47830433718291)) (lf 97318390276241) (lf 647239) (lf 3211535)) (node (node (lf 103914654638229) (lf 138553901154406) (lf 103914654638229) (lf 103914654638229)) (lf 66524816023605) (lf 136904298930391) (lf 3457353)) (node (lf 15235080355) (lf 68723570745373) (lf 15906709701) (lf 11543085063))))) (node (node (node (node (node (lf 1335429) (lf 12214919222) (lf 1335429) (lf 1335429)) (lf 29140078338083) (lf 103916399665309) (lf 129757943185572)) (node (node (lf 647215) (lf 11274936360) (lf 647215) (lf 647215)) (lf 102816082665643) (lf 1630403) (lf 111225898279994892218925104)) (node (node (lf 84023517546408279781031942) (lf 17047175226) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 864788446912512144) (lf 1958095) (lf 3457297)) (node (node (lf 8117414157133615890572) (lf 138555109113976) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 66524816023593) (lf 15101272265) (lf 3244363))) (node (node (node (lf 10000343173) (lf 16644104312) (lf 10000343173) (lf 10000343173)) (lf 99517413499013) (lf 9298023808194401697964) (lf 66528037642343)) (node (node (lf 11879456905) (lf 11543371820) (lf 11879456905) (lf 11879456905)) (lf 130304812884109) (lf 98530627489893313900199942) (lf 2072701)) (node (node (lf 84626873552489231146975240) (lf 1597519) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 101716973740181) (lf 14698602707) (lf 3227943)) (node (lf 35736342749209) (lf 101716973658265) (lf 1810525) (lf 3408225))) (node (node (node (lf 22541666164741) (lf 117657945423896) (lf 22541666164741) (lf 22541666164741)) (lf 127004935774371) (lf 106115691372703) (lf 16712016073)) (node (node (lf 15944596496403) (lf 13893009460) (lf 15944596496403) (lf 15944596496403)) (lf 12819243183) (lf 128107668906121) (lf 70926889525345)) (node (node (lf 7969822190145161560200) (lf 126457259802696) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1396149973103861782) (lf 120960776175764) (lf 3506485)) (node (lf 123705863954585) (lf 105016045559963) (lf 123709890863261) (lf 3457393))) (node (node (node (lf 7379382255801213173892) (lf 13892812828) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 97318121824393) (lf 96718788228421268288241696) (lf 1957999)) (node (node (lf 10537345173) (lf 123157516910646) (lf 10537345173) (lf 10537345173)) (lf 62125695672361) (lf 7315497029) (lf 3350935)) (node (node (lf 51129237069845) (lf 14362214486) (lf 51129237069845) (lf 51129237069845)) (lf 31339772813353) (lf 48934106505241) (lf 3473729)) (node (lf 8265006124671490523280) (lf 33539064438813) (lf 123709823844512) (lf 3441021)))) (node (node (node (node (lf 1335443) (lf 12886007872) (lf 1335443) (lf 1335443)) (lf 95119098552483) (lf 139100906021021) (lf 1892455)) (node (node (lf 1433745) (lf 126455112319016) (lf 1433745) (lf 1433745)) (lf 102266259734699) (lf 1459208065340948484) (lf 15168323762)) (node (node (lf 118209782161559) (lf 12885549120) (lf 118209782161559) (lf 118209782161559)) (lf 12148170899) (lf 62128917192777) (lf 3277079)) (node (lf 6375596055) (lf 101717107974313) (lf 14564270233) (lf 3359063))) (node (node (node (lf 13221666949) (lf 2080903) (lf 13221666949) (lf 13221666949)) (lf 6641602578041397330052) (lf 1564735) (lf 66527500754985)) (node (node (lf 14027202705) (lf 126455380754476) (lf 14027202705) (lf 14027202705)) (lf 8707709976289488486540) (lf 8486430125394151096454) (lf 16980476092)) (node (node (lf 84628054252200188107194376) (lf 15033983072) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 103916265447589) (lf 14564352149) (lf 3457321)) (node (lf 35736342732825) (lf 136902151184553) (lf 53332555702301) (lf 3514795))) (node (node (node (lf 40133852274697) (lf 138548666662936) (lf 40133852274697) (lf 40133852274697)) (lf 127005875298467) (lf 105015911309487) (lf 7449976939)) (node (node (lf 29138736029701) (lf 12080513076) (lf 29138736029701) (lf 29138736029701)) (lf 16040452267) (lf 8560262138234951729288) (lf 70926621089857)) (node (node (lf 50031738724379) (lf 17047289928) (lf 50031738724379) (lf 50031738724379)) (lf 105015777091751) (lf 1540279456911376406) (lf 3424567)) (node (lf 123705863938201) (lf 855787295844221098) (lf 16980353181) (lf 3252619))) (node (node (node (lf 24740152582149) (lf 10469900316) (lf 24740152582149) (lf 24740152582149)) (lf 6789194545579406164104) (lf 106115691421881) (lf 13503516619794991923246)) (node (node (lf 99516339626117) (lf 17047142454) (lf 99516339626117) (lf 99516339626117)) (lf 62125695639569) (lf 14832738501) (lf 3547567)) (node (node (lf 85837127663781805736280084) (lf 126458870415456) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35737953558553) (lf 66526963769369) (lf 3227973)) (node (lf 1306066984232058915) (lf 35738221977629) (lf 1859747) (lf 3383707)))) (node (node (node (node (lf 1089541) (lf 1105999) (lf 1089541) (lf 1089541)) (lf 11611185315) (lf 106115557073053) (lf 1612345848116068390)) (node (node (lf 1695903) (lf 17047027752) (lf 1695903) (lf 1695903)) (lf 90673421238059478307651596) (lf 1646789) (lf 2039929)) (node (node (lf 6715326495144419672198) (lf 126456722931776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12550824099) (lf 101553310987325458780586000) (lf 3473689)) (node (lf 12819112095) (lf 106115288719513) (lf 136903761928345) (lf 3539287))) (node (node (node (lf 188423) (lf 98966247473176) (lf 188423) (lf 188423)) (lf 30239724216359) (lf 35738356211759) (lf 62129453998121)) (node (node (lf 10134659219) (lf 17047060524) (lf 10134659219) (lf 10134659219)) (lf 4228259887) (lf 48933703852041) (lf 139104060407996)) (node (node (lf 119307817394327) (lf 16644595832) (lf 119307817394327) (lf 119307817394327)) (lf 846777897163571364) (lf 14832836805) (lf 3391789)) (node (lf 35736342700049) (lf 9150449853405433594024) (lf 139103322218715) (lf 3506535))) (node (node (node (lf 84122371432581) (lf 98966515908636) (lf 84122371432581) (lf 84122371432581)) (lf 8486322024707295297670) (lf 140200551833775) (lf 68727060930637)) (node (node (lf 86321931657363) (lf 102266795671606) (lf 86321931657363) (lf 86321931657363)) (lf 1450033) (lf 876623) (lf 3162371)) (node (node (lf 102814874558611) (lf 1695856) (lf 102814874558611) (lf 102814874558611)) (lf 7010591510958326464662) (lf 972895731106496662) (lf 3359035)) (node (lf 106113677861009) (lf 1548349) (lf 53332690001951) (lf 3473785))) (node (node (node (lf 95117487743109) (lf 94569274638376) (lf 95117487743109) (lf 95117487743109)) (lf 8560118009301034123400) (lf 869299194305118384) (lf 62129856946225)) (node (node (lf 6641530511650192507012) (lf 12482895930) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751783085) (lf 15906480269) (lf 3178765)) (node (node (lf 121506840682651) (lf 17047486560) (lf 121506840682651) (lf 121506840682651)) (lf 66524279136281) (lf 16711885015) (lf 3375433)) (node (lf 15235063971) (lf 68723839311901) (lf 15906660549) (lf 10470088732)))) (node (node (node (node (lf 2483134469) (lf 15033171975) (lf 2483134469) (lf 2483134469)) (lf 11611218085) (lf 139100905971885) (lf 1071984270166999206)) (node (node (lf 10805715085) (lf 105564659515436) (lf 10805715085) (lf 10805715085)) (lf 130303739125925) (lf 13758931077) (lf 16712007864)) (node (node (lf 1253401) (lf 17047224384) (lf 1253401) (lf 1253401)) (lf 33538661720085) (lf 1008921229322190992) (lf 3522845)) (node (lf 1318945) (lf 136901614297241) (lf 14832853203) (lf 3277151))) (node (node (node (lf 1237127) (lf 10201096216) (lf 1237127) (lf 1237127)) (lf 56628540137507) (lf 11732417495893935505438) (lf 15638257833)) (node (node (lf 10403111059) (lf 12080144436) (lf 10403111059) (lf 10403111059)) (lf 7449600047) (lf 99135754527527676485877768) (lf 17114710206)) (node (node (lf 7969714099905612644488) (lf 2080963) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163456660) (lf 120960776290500) (lf 3309873)) (node (lf 87046200935750735069642768) (lf 1414164371881812010) (lf 15101305037) (lf 3342703))) (node (node (node (lf 110512261111941) (lf 10469531676) (lf 110512261111941) (lf 110512261111941)) (lf 89464347826474012186542088) (lf 9371810785588483047582) (lf 16980484269)) (node (node (lf 10537312403) (lf 109963377180726) (lf 10537312403) (lf 10537312403)) (lf 62125695688745) (lf 1794243) (lf 3252619)) (node (node (lf 981871590655615122) (lf 16913129596) (lf 981871590655615122) (lf 981871590655615122)) (lf 855785096552431766) (lf 53332287348809) (lf 3350935)) (node (lf 7084274890716363292816) (lf 68723839311931) (lf 106390194929471083827036192) (lf 3219847))) (node (node (node (lf 918828891648401540) (lf 105564391079976) (lf 918828891648401540) (lf 918828891648401540)) (lf 32438613270563) (lf 869298094524989600) (lf 111225898279995991999184944)) (node (node (lf 30238650343447) (lf 126456320278586) (lf 30238650343447) (lf 30238650343447)) (lf 106114751766673) (lf 778319) (lf 3244303)) (node (node (lf 6936696433977169445004) (lf 17047535718) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 31339638497305) (lf 123709622509721) (lf 3490121)) (node (lf 8338730055520019054755) (lf 106115557187765) (lf 15906709669) (lf 11543830572))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x201c4078371104d 0xd941b888d0931b 0x26461748464931f 0x22cc4c083db0862) (w 0x125c29f49939206 0x15842b58943132b 0x15bc42349978aba 0x15944a249998ac2)) (q (w 0x15ac4a1499b92ca 0x17824cdc99b0ac2 0x18524cec50d0b5e 0x1a8a4cfc2410cda) (w 0x224446789a18752 0x26963f287409347 0x1d0a4d3c74b068d 0x105435747438dd6))) (q (q (w 0x26ae2e086ac9353 0x136436e87cf0f0d 0x23c22d49ad8002 0x114421249af811a) (w 0x3e41a349b18892 0x172c27049b38ab6 0x1bbc3b549b58b72 0x436f86dc8ed7)) (q (w 0x1b6c3ef86fc8dbb 0x52c36fc0010112 0x5c40b78071029a 0x5363ea876480e3) (w 0x5c6233816f8fa6 0x1d844dbc7ef0e95 0x8ec23183451373 0x1eca4ddc36d05c6)))) (q (q (q (w 0xea434f49bd8fde 0x2706295868e937f 0x1a824e1c3930d3d 0x271e1cf89c58b22) (w 0x1d8c4e4c7e50fc5 0xabc0f982909397 0x14842ad42af8566 0x2243738704939b)) (q (w 0xcf24e7c7750e0b 0x14942a049d181e6 0x112435e49d381b6 0x1d043f2871293ab) (w 0x1d0629085528e27 0x250a3a4c6ef0e91 0x8ec30a49d78ad2 0xf5c32886ae93b3))) (q (q (w 0x277632489be93b7 0x1e424efc5230d1d 0x1f543a749e18faa 0x278e2e786b48e9f) (w 0x524f2c5210aa9 0x524f3c0e101ea 0x11b24f4c219045a 0x2fc08b49eb835e)) (q (w 0xc3400a49ed8332 0x26f43e849ef861e 0x17b431f861e93e3 0x27d6292868e93e7) (w 0xd6a4fbc7d50fa5 0xe1423549f98612 0x1d56377875493f7 0x27f618780e10671))))) (q (q (q (q (w 0x155a3e1c9c90f85 0x1f943d349ff8a42 0x16443514a018fc6 0x18042a14a038756) (w 0x1eb63d787ac940b 0x18ec34f4a078ed2 0x1a7c2fa868e9413 0x28362e085409417)) (q (w 0x1af2507ca050d49 0x173c3584a11885e 0x28562c48a0c9427 0x28162c48a050d39) (w 0x150250bc9b50d61 0x286e2c48a198b86 0xd1a50ec5ef0d1d 0x28862338a1f9372))) (q (q (w 0x28963658a238206 0x289e344852d0c11 0x462514c63b0d39 0x28ae1ac835d033a) (w 0x1e12516c4f50cc9 0x22426c86fd0fbe 0x1d2c3f78710945f 0xd1c519c1291463)) (q (w 0x28de3f787c0946b 0x1ac251cc9b50a89 0x15dc3504a3b8a72 0x28fe2f78608947b) (w 0x1a3a520c9b70e51 0x10c44dd4a438be6 0x291e32486a4948b 0xeac3504a498752)))) (q (q (q (w 0x29361c986a09497 0x192c1d3822304e9 0xeac1d38892949f 0x294e20a86b094a3) (w 0x5252ac6470d49 0x30a479c8f31016 0x36c00a4a578a4a 0x1814344853e94b3)) (q (w 0x165c3524a5b892e 0x297e31388ce94bb 0x107c530c65f0d69 0x163c06d814294c7) (w 0xc8c4d2876294cb 0x29a632f86ae94cf 0x197c535c4190d6d 0x29be06c833894db))) (q (q (w 0x38452b4a71861e 0x1cde3f2873694e7 0x5bc2354a758ec6 0x29562cb8a5494ef) (w 0x1a242f78a590a85 0x29e620c86ae94b3 0x1bac3d44a7b8cbe 0x150253ec5e10dd7)) (q (w 0x110c35e4a7f8a46 0x2a0e18683369503 0xf4a542c211066d 0xbe404c4a8784f6) (w 0x125c52c86089513 0x1ce63e487389517 0x1d1238fc6ef0e3d 0xc4c1ae4a8d8dda)))))) (q (q (q (q (q (w 0x65c04c4a8f848a 0xd5a163c2c71523 0xd7a1abc2450626 0x1782549c249088a) (w 0x112435d47a78f4e 0x2a5e24b8608952b 0xd6a54cc58d0d49 0x14942a14a9b862a)) (q (w 0x2a7e0b7846c953b 0x233a550c4ab0aad 0x1bb43eb4aa38d9e 0x2a9e35e8976954b) (w 0x9d2554c41f066d 0x13bc3564aab8496 0x8545544aad89e2 0x2ac632f8606955f))) (q (q (w 0x85419e4ab38452 0x181255bc41f156b 0xb3404c4ab98bda 0x2af621783d09577) (w 0x2afe1f683f11169 0x262155c2890555 0x28dc3d94ac18492 0x112c22680988f67)) (q (w 0x2272561c479146f 0x25c2562c3ed07b2 0x21ca563c6d10d9e 0x106c3584a17942e) (w 0x19344d04ac98b9e 0x2b2e217835a9343 0x1e9a566c6cf10dd 0x1a242a046e98dd2)))) (q (q (q (w 0x2b3e21086b08f4f 0x2254568c6c91121 0x2b56228835a95a7 0x173c56bc40f0d61) (w 0xf4c0cb8aba95b3 0x2b6e0c98abb87a2 0x1502373c6e70f15 0x2b7607385cf0a42)) (q (w 0x208a56fc28907a5 0x83c1374ae18d9e 0x114c22a809895c7 0x71c0cb8aa695cb) (w 0x2a9e111833a838f 0x11b2573c3db1209 0x1e1426c4ae994ce 0x2bae2f786068f0b))) (q (q (w 0xf3a576c4970c09 0xd945744aef8512 0x2340f34af187de 0x66c0ae41e183c2) (w 0x12c432284ac83cf 0x2bd63ef86da95e7 0x906120823f0dbd 0x1b6636c878309b1)) (q (w 0x1f823c1c0eb0a85 0x84c3034af7936e 0x2bee291853e95f3 0x182257ec5270aa5) (w 0x21ba57fc2250942 0x1a3a580c8630c66 0x2c162f68b038a42 0x20c4431863d1515))))) (q (q (q (q (w 0x2c1443485690aca 0x1fdc43089ef0aba 0x2c02545c69310ae 0x2c063128609092e) (w 0x17b424b863d0c11 0x1b3c529885c960b 0x218443789b5160f 0x21cc349885710ce)) (q (w 0x26a442e4b098d22 0x2c2434c4b0b8d9e 0x2a2e2f68b011516 0x21cc3498b0b10ad) (w 0x21aa580c86f0d22 0x15742b585410b82 0x218c31c8b010d32 0x1a4443984970c06))) (q (q (w 0x384292822310a6 0x215c3fb886113d2 0x14940708a390d26 0x21843fb8a8b13d2) (w 0x21cc349885710ce 0x148c2a24a398d22 0x197427089b51517 0x128411680f50c16)) (q (w 0x219c43085ed1472 0x1a44439869310ae 0x2c0658386989473 0x189c291853f0aba) (w 0x197443784e1136a 0x1a4c42b886710c2 0x28e4436869110e6 0x26d44f38544960f)))) (q (q (q (w 0x2c1c30586890bde 0x215c43388610fee 0x279e34888730d26 0x15c42a080ed1061) (w 0x2c1e34988570aba 0x2c2634886ad10e5 0x105434c86d110b9 0x14f4435833d0ad6)) (q (w 0x27bc34888730b82 0x215c3fb88610942 0x125c431862d0d26 0x27be51c886d13ce) (w 0x13842918b071601 0x218c31689ef10de 0x21844f38497093a 0x21cc349885710ce))) (q (q (w 0x279e51c886d0d22 0x14942a286031611 0x21844f389e901c2 0x26d434988570fee) (w 0x219c430869110e6 0x279e24e853e936b 0x34436b87dd0e11 0x2ac04c40d18002)) (q (w 0x1924112827493d3 0x1c043dd875a93df 0xffc18583368eb7 0xeb423e4a398746) (w 0x1e3a580c1d70602 0x16e4545478f8fde 0x8ec318825e9517 0xdc01c8348960f))))))) (q (q (q (q (q (q (w 0x2c2e31f82709613 0x1882586c23b0689 0x2c3e2f684ab0c7a 0xd72588c5710d31) (w 0x143c25f4b13821e 0x15ac34c4b158c6e 0x17b431f8af8962f 0x2c660a6871495f3)) (q (w 0x1c6258dc49b0c11 0x2c763ec87198f5e 0xa4258fc6990252 0xd12590c2cb03f2) (w 0xaca591c2370876 0x1b843c44b2580fa 0xf6c23246e189b2 0x2c9e10582628f13))) (q (q (w 0xd62594c49d0c15 0x4d41374b2b848a 0x2cb631f8606826b 0x1a72597c053025d) (w 0x6c45974b318c8e 0x2cce2c286a0965f 0x261259ac10f06b5 0x43c2ab4b3785da)) (q (w 0x1cbc3e487169673 0x14c131812f1677 0x6ec59ec2ed070a 0x2d063678698967f) (w 0x119a5a1c6cf1309 0x1e1c26c4b45835e 0x2d161ee8b448f0f 0x17825a3c11306b9)))) (q (q (q (w 0x5343bd4b498a1e 0x5360a6872c9697 0x182a5a6ca4104c1 0x8a419e44f389e6) (w 0x88c1d08336969f 0x1cb63ea872c96a3 0x1a7a5a9c14d04c5 0x2a7c34c4b55874a)) (q (w 0x2d6636881b516af 0xa3a5adc24b06b1 0x1b3c5ab42c38586 0x1bb6376872e96bb) (w 0xac2552caa50e5d 0x190434e4b5f80fa 0x1d943a78b0c96c3 0x1bc408189a696c7))) (q (q (w 0x269e07983388de3 0x10545b2c0ed0671 0x2da61d989c496cf 0x2d625b5c3b11389) (w 0x2db62b7838905d2 0x1c4e1918713025d 0x2d7237ec6fd0111 0x1c6a5aec2e90712)) (q (w 0x1f5438a46ef8dde 0x1c6e2b68b2e8e2b 0x2d22597c411066d 0x6c42f04b6f8ada) (w 0xbfc17b809896e3 0x2dce081834685ef 0x1cba5bac2451455 0x3ec36f472f951a))))) (q (q (q (q (w 0x26e45b94a8d81fe 0xdbc218846316ef 0x2dee209833e96f3 0x143c34c8a7d0fa5) (w 0x1a342a14a7d8d9a 0x1a4c46a4b7d8676 0x2e06346833c96ff 0x1a444c54b838a86)) (q (w 0x2e1e14683d4970b 0xd741ad82d11521 0x2e2628884be9523 0x2e2e2e185870a8d) (w 0x15025c6c5b90b49 0x1d2c1a44b8f8b9e 0x2c64236474b8fde 0xe4c4fc4b91825a))) (q (q (w 0x2e4e34a88d493f3 0xcf25cac6951315 0x119a5cbc30b080a 0x1a444c44b999372) (w 0x1e2e3c584d89737 0x16625cec3a1067d 0x2e7e2a285470a42 0x26f43f04ba18b9e)) (q (w 0x4e40334ba38c2e 0x1f8a09cc0a5004e 0x1ba6354850f0dd2 0x2a4a3f1c3a9067d) (w 0x1bac3c84a93872a 0x1e463c787768dd7 0x17c43474ba58a9a 0x1bce3e786f2974f)))) (q (q (q (w 0x1f125d4c0f90a9d 0x4aa3e9c7d30faa 0x1f3c3b74bab8206 0x1f7436b80008edf) (w 0x1e40e581868daf 0x2ebe2ea854c975b 0x15525d8c28903fd 0x114435e4bb381f2)) (q (w 0x2ede4058098976b 0x18725dcc24b06bd 0x143c3434bbb8bda 0x2efe03080b0977b) (w 0x2f0622b84590131 0x20f2544c3011511 0xe0443d4bc393aa 0x111404c4bc586d6))) (q (q (w 0x167c2a94445888e 0x2f26319894e978f 0x2f2e3138633128d 0xd6c1ac810b1581) (w 0x2f36246860c9583 0x11ea5e7c0f90691 0x11ea200c4010886 0xe0c41c4bd1885e)) (q (w 0x1e40bf4bd386d6 0x2f5e274851e97ab 0x222380c7bb0e01 0xd1221fc43f0eb6) (w 0x2064270475b8462 0x199c34247bb9022 0x206610f860c9023 0x22437d87dd0e45)))))) (q (q (q (q (q (w 0x1c8e33386c08df7 0x4f23eec1fb0d1d 0x11241af4bd980b6 0x23e45db4bdb905e) (w 0x20bc4b18444976f 0x1af44c24bdd8892 0x2f8635e885097bf 0xd825f1c6c31309)) (q (w 0x22da5f2c03f0082 0x1b9c39a4be793aa 0xf42142c28509b2 0x17bc0ff44d982ae) (w 0xb1e05582c68dcf 0x97a39ac7ef0ead 0x16413747578476 0x2fae14882a897d3))) (q (q (w 0x1c3236dc6db0001 0x22257ac00115ea 0x12ac30e47018e02 0x2fbe224847c97db) (w 0x4e24f6c03f13d9 0xb3c1464139807a 0x1ae01e806a97e3 0x12b2257c487095d)) (q (w 0x121c25844ad890e 0x19d628386748963 0x94a12bc04104ad 0x141c33942538082) (w 0x95602082548ce7 0x45a08dc03f0235 0xfc08e4117807e 0x46601f8118823b)))) (q (q (q (w 0x147a28dc5030a35 0x140c28e451f8a06 0x1b601e806c8a3b 0x192033c03d00cd) (w 0xf40344065807a 0x2abe1868aae80d3 0x41a281c50317ad 0x13ec28b4107806e)) (q (w 0x129e01d84a68a2f 0x152254c03b0951 0x12042474055806a 0x176627f85d8891f) (w 0x90a337c5010cdd 0x18c52742438072 0x2ade1868ab6949f 0x2e32579c48715e5))) (q (q (w 0x116435e4b8d8a46 0x29161ed8a4488b3 0x2b6a52cc48b14b1 0xfcc5b64097812e) (w 0x29f63198a7c95b7 0x2cf250bc861142d 0xdc5464b3d8c6e 0x2cfe31b8b3e951b)) (q (w 0x1c2560c39b1581 0x1b94000407187ce 0x6371800087cf 0x222371c6ff0111) (w 0x1c1c04e40898e06 0x6463908190813b 0xb020f7c72503dd 0x1fbc0f742c18e7a))))) (q (q (q (q (w 0x1b963e4877c83df 0x1f1a37fc7c90f69 0x1f2404e47038f92 0xb063e482c0813b) (w 0x1e52383c7af0efd 0x1f943ac47218f5e 0x1cf63ea877a8e4b 0x1cca39dc76d0e75)) (q (w 0x1f7c37c47338eda 0x1c2e3ef870a8df3 0x1e1236dc7df0db5 0x1f3c3b947598fbe) (w 0x1c9e3e787268edb 0x222000c7a10001 0x1d7c37a40898f42 0x1c763af871c8deb))) (q (q (w 0xf9a3aec75f0eb9 0x122c00a43e78ebe 0x121624280148917 0x5226dc4db0029) (w 0x121c00a44898912 0x137e26f8014890f 0x523afc9270029 0x228c00a47739246)) (q (w 0x1df644180148ef7 0x523bfc93f0029 0x24ac00a478590c2 0x1e8646080148f2b) (w 0x523d7c90b0029 0x24dc00a47b591ba 0x1f2642080148f8f 0x523e7c93b0029)))) (q (q (q (w 0x24cc00a47d5925e 0x4600884e0802b 0x1382004c00909c1 0x120c25340138026) (w 0x12a624184a8894f 0x12a2253c4fd094d 0x141425744a989fa 0x12b628284ac895f)) (q (w 0x121a258c5050961 0x205c3af44878086 0x14162828af289c3 0x1dea3afc8130ee5) (w 0x1fec3be47738ffe 0x1df6417877e8ef7 0x1e523bfc7f70f09 0x200c3d04785903a))) (q (q (w 0x1e8640787ae8f2b 0x1f1a3d7c8070f69 0x1fcc3e447b5904e 0x1f2641587ce8f8f) (w 0x523e7c8210fa9 0x24404b40159046 0x1f562b58a7c812f 0x2cfa3efc867142d)) (q (w 0x12142a247e58ada 0x1fde34683170fdf 0x295a40bc68d0a89 0x16405848418632) (w 0xc4422883ce90c3 0x13d427885449107 0xc6418b84de9147 0xc4422883d49183)))))))) (q (q (q (q (q (q (q (w 0x15bc2b5884291bb 0x21242b889449217 0x15c4423490b9216 0x275c42149238aca) (w 0x15c44a749239246 0x15844b6492790a2 0x15a4424492b92ee 0x1f1a497c99912ca)) (q (w 0x1e12499c7cf0ade 0x169249bc7c70ad2 0x1c143d1493b8a46 0x254c40f86de8f47) (w 0x234181493f925a 0x275e58c812e8607 0x227250bc27d077d 0x216a53ec3dd07e6))) (q (q (w 0x29f653e885507b6 0x2bce1b6836f1065 0x273e27e89cf0951 0x2cfe119820304bd) (w 0x2db648c83a5119d 0x1a1c5ebc72d0f89 0x2fd6173868697e7 0x1d4c5fbc7210a9d)) (q (w 0x2fee1d286a097f3 0x2ff600980110f69 0x2dca5ffc1bb16f1 0x284446a4c019422) (w 0x14c2b68b149807 0x4c008877e980b 0x4c00888f2980f 0x1e2617187889813)))) (q (q (q (w 0x1dca605c6510d0d 0x28ba606c0110026 0x37419c4c0f8a1a 0x108c3584c11861e) (w 0x305637287169827 0xcda60bc30d0f91 0x260a60cc30d042a 0x2d2c2604c1b85da)) (q (w 0x3bc06e87b4983b 0x30863998780983f 0x4c00880090f41 0x4400487949847) (w 0x246064c258026 0x7be13f81ee981b 0x4bc094804d1519 0x18dc1314c2786e6))) (q (q (w 0x6e40974c2980a6 0x245fe4c2b809a 0x11fc17f8ac297fb 0x2b0e0048c0885ff) (w 0x1f12604c5811661 0x128c25c4c2d8e7a 0x1ae416a86bc985f 0x19d2619c2551863)) (q (w 0x2c3c30e8c3585a6 0x188261bc4ab0bda 0xcda61ac61d186a 0x1ad261cc3930612) (w 0x8b458d4c3b87ae 0x17b431d8606987b 0xb461688254987f 0x1c42620c0dd0f41))))) (q (q (q (q (w 0x443d74c438f1e 0x238e47180130012 0x31160dd81af10d5 0x462623c6670d71) (w 0xd641ae819d016e 0x31407c812a9893 0x804118833b06ba 0x312e184826304c2)) (q (w 0x1974463c8c71849 0x31361048ae8984b 0x301a627c2091851 0x24446114c078012) (w 0x308e1cc869e9223 0x11fc23c844705ed 0x1bda629c39918a3 0xa5403982830db2))) (q (q (w 0x11409746d98532 0x19d616a86748def 0x3156249863d0c09 0x1a9262bc9d51311) (w 0x2cc22c0c6470b02 0x10646284c598b26 0x4c008877a98a3 0x89c19f4c5b8012)) (q (w 0x317e333861e98bb 0x41a444c88918b5 0x63c0944af595ea 0x298445b4c5b834e) (w 0xb74219846498c3 0x319616b825c98c7 0x177a61bc63d186d 0x1a3a633c4fb09fe)))) (q (q (q (w 0x1a62634c4890916 0x29de31a82ed14ee 0x2152635c7bd0cdd 0x1a12636c41f0842) (w 0xee2637c4fb0a02 0x31c619e833f0612 0x31ce184838d0671 0x21723dfc7bf0cdd)) (q (w 0x98263ac4150842 0x119a63bc25d0036 0x97263cc3dd036a 0x23ca63dc2310402) (w 0x31fe06e8c7d81de 0x3206184838d066d 0x320e17382ed113d 0xe2c17681bb16ad))) (q (q (w 0x15ec2f34c858c6a 0x240088014990f 0x19744abc9570026 0x322e33189569913) (w 0x323602681ad025d 0x119a647c2e504c5 0x443e44c918376 0x324e4af80130012)) (q (w 0xd1a64ac44906b5 0x90c1304c97887a 0x98c0f582608487 0x326e2f7860a9933) (w 0x97264ec1b70dc5 0x2c9a64fc2030466 0x327c36e8b27808e 0x328e0d78b5c9943)))))) (q (q (q (q (q (w 0x21da652c5270d1d 0x1a4c43c4ca785d2 0x13ec280867c9953 0x2c2658488049957) (w 0x1772656c30f0f5d 0x2152657c4fb09fe 0x4b2658c4130822 0x31c2659c1a901fe)) (q (w 0x1cfc1794cb58452 0xf7c1f288bc85e7 0x2cbe1148b2e8e7f 0xcfc187830d18f9) (w 0xd0c1304c7d866e 0x1fd442f8a2e8687 0x325e07f8c96996f 0xaf615e82b904b9))) (q (q (w 0x32e6295830f0d1d 0x10ee21e843b0dc5 0xce401682151881 0x31061c983091872) (w 0x1ed23f3c73d0fcd 0x236265dc30f061a 0x27aa65ec373070a 0x10746204cbf85da)) (q (w 0xe4c184833a9883 0x107406e833c9983 0x44c2948aa09987 0x331e1168772998b) (w 0xcfc187830d0452 0x105c44c4cc98672 0x2fe41a44ccb90ae 0xbfe20882fe999b)))) (q (q (q (w 0x94a667c57d0d39 0x188430e825385a6 0x3346333861285a7 0x23cc63f830f0671) (w 0x216c63e8227042a 0xfd41fb88bb113a 0x1ea263ec3d707e2 0xe9417f4c7f8e2a)) (q (w 0x3356344854299a7 0x1b7a66bc4970c12 0x121236fc10101fa 0x27fa66cc313062a) (w 0xe441ae4cdb821e 0x32c0974cdd8612 0x65408b4047808e 0x337e32488948197))) (q (q (w 0xcda670cbb30251 0x338e10d830b080a 0x1d02672c3990d41 0x7e41464ce78aee) (w 0x136618c84d899d3 0x33a2577c31715dd 0x6c4eb4ce98596 0x6e0678ae908da)) (q (w 0x227a4ebc3a919c5 0x1cfc1f4885d1882 0x1d9a620c8f107d6 0x33ae3438ce38e06) (w 0x22ea63ec3df18f9 0x119a676c3f107be 0x33c621c8cef8356 0x182c679c4a10909))))) (q (q (q (q (w 0xcf4345830f061a 0xcbc1948a0a99eb 0x86411688f30a4a 0x33de2b08b589417) (w 0x1ad267cc58f0a85 0x2b0a67dc5450c06 0x19743588cfd8b72 0x1ac267fc8f90d5e)) (q (w 0x88c5ce4d018b82 0x7d411688f29a07 0x341619c833f13fa 0x33fa683c5cb1585) (w 0x22ec3488905082a 0x32144804d098d26 0x33ea642c6d10ade 0x149464288fd0b82))) (q (q (w 0x29f4116821911e6 0x1a5c12c8cb518e2 0x2a2a642c83b11e2 0x23cc5618cb58942) (w 0x33d4187830d0cba 0x33d647c880b067a 0x23d447e863916b1 0x342e2ae858f0b16)) (q (w 0x150c2a0849d19f9 0x321417185251a16 0x21f444e8a7d11e6 0x88c11682290432) (w 0x23e4682836319ea 0x2d62642c8f110b6 0x148c5614cfd8ad6 0x23e468585411a1b)))) (q (q (q (w 0x33f447e85c1093a 0x125c47a83870c72 0x34465ae89009a1f 0x344e41d81af0ae2) (w 0x23d417186391a1e 0x6bc6884d0f892e 0x345634685409a23 0x345e1d3858b0676)) (q (w 0x346647a86331201 0x88c2e08d171a25 0x344c67e88fc9a27 0x344c17489009a27) (w 0xcec18488d69a27 0x3464689836306e2 0x23d4687887d0446 0x1aac3054d0f892e))) (q (q (w 0x341a689c68b102e 0x18945ae4d1791f2 0x1a242ae86091202 0x6bc68b85450a8e) (w 0x344c19d83a71076 0x107c44e83d70446 0x18946884d1b9516 0x157468586091076)) (q (w 0x345c2a285470d12 0xb8c1c38a8b07ae 0x149468385449a17 0x342c116821911e6) (w 0x343c5458d1b10fa 0x32141eb841f113a 0x23e442d8d0911e2 0x1a4c45d8691120a))))))) (q (q (q (q (q (q (w 0x23cc2928cfa990b 0x108467a822d0432 0x241445d8c850b9e 0x341a642c6910d26) (w 0x23e467d8cf58b72 0x8b410c88f30a4a 0x282e64289031416 0x1a7a684c589141d)) (q (w 0x1f9c3544d0b8c02 0x1b1c32c8b150fcf 0x23d402984a51202 0x15742c8858d1076) (w 0x23ec47f8d0b0a86 0x88c43e8a3d1412 0x23f42d883d7113a 0x149419782291a12))) (q (q (w 0x240c116821911e6 0x282c482885b190a 0x2d4e5a9846c9a13 0x6ec1c280530c62) (w 0x16442c6883b11ea 0x282447f8a0f1a17 0x149410088fd0d96 0xb8c116821911e6)) (q (w 0x8a444e822310fa 0x342420988f11436 0x321448183d7065e 0x8b410c88f30a4a) (w 0x1a3a507ca0b120a 0xb4a50dc5430bf6 0x342c25688ff0bda 0x286c2c6869b0aee)))) (q (q (q (w 0xb8c50288fd0d96 0xe941c988f107ea 0x282c4828a0f1a0a 0x2274479830f0a4a) (w 0x8b4114821910fa 0x240c40582010446 0x17b43104a05990a 0x8c411d88ff1417)) (q (w 0x4b438889b70692 0xea434d887d00a6 0x12945d14a0f8aba 0x23fc43e86a90476) (w 0x18ec32486510d96 0x182c2d389050c4a 0x128440b8d130c12 0x1a2c187830d11e6))) (q (q (w 0x283c19f833b07ae 0x12b447a836f0376 0x23ec081858d1016 0x235c2c8883b0aee) (w 0x32144818a051982 0x1b1c32c86e8941f 0x241444e85b11202 0xf5c20a84110362)) (q (w 0xe945bd833f10b6 0x20ec47a8a0f11e2 0x240c2ae85910b1a 0x33ca374ca05190a) (w 0xcec5be830f061a 0x150c25088f2941f 0x286e346830f061a 0x8ec3548af70691))))) (q (q (q (q (w 0x40c48288ff0d96 0x23ec68b863b0ca2 0x14842cf86090c16 0x151c2a18cd50b4e) (w 0x23c41b18cc111ae 0x20ec1d4887d074a 0x240c4058a0f0756 0x286c19e83d7190a)) (q (w 0x4a2cfca050dd2 0x23fa57bc8f90a46 0x26dc1a4823b174e 0x23ea5d1c12d0e22) (w 0x33ce07c81030aaa 0x330446b8af71746 0xe9447881bb06c6 0x14c2b6849d1436))) (q (q (w 0x21f42cf849711ea 0x283c1d5883b0752 0x202c50288fd0dd2 0x33ca57bcc851206) (w 0x17b43474ba38a4a 0xd2411d88ff19e7 0x2e8c0968711136e 0x14c57b88f30a4a)) (q (w 0x125c25088f50ada 0x20ec0dd8a1b0b3e 0xea41d588f110fa 0x1ba45078363074a) (w 0x330446b880b11fa 0x167e6428903140a 0x23e42a085b51585 0x3332374c49d0b12)))) (q (q (q (w 0x34343744a05894a 0x240c2cf88f9093a 0x16fc56146e9990a 0x162437485470b6a) (w 0x321448188f90b3e 0x23e432e8ac28b3f 0x1ba468386ac8dd3 0x1a5448288f91516)) (q (w 0x23ea50dc59f1176 0x1eb42f0855f0aa6 0x6d41f7846d0ed2 0x143c369837905da) (w 0x23e45614af791fa 0x2e8e50d849d1587 0xc6c666c0c10b49 0x188434781fb19b2))) (q (q (w 0x341640585ed0c76 0x26f4683ccd10d71 0x18a425c89070eee 0x23ec25288fd0a1e) (w 0x12b468288ff1202 0x28542a0855d0aee 0x23d45d185230b72 0x286c24684970942)) (q (w 0x167c45d8695120a 0x167e64289031016 0x11b250ac5770aa5 0xbb46144a1b99c6) (w 0x1b943d54ba3870a 0x98c59d812c990b 0x34163b284629677 0x1eda684c6490d3d)))))) (q (q (q (q (q (w 0x26e42354d0b8e42 0x14ec3524d0d961a 0x6c40944d0f8c1a 0x344e29d869c9a23) (w 0x1a3a68bc59f0c12 0x23cc05e8d1b8176 0x167c57f8d170426 0x23e647c8cf49a2f)) (q (w 0x4a467acc430a9d 0x40c25281bb1a3b 0x163447d88fd11ea 0x1a742ae85770b12) (w 0x23c468b85ed11fe 0xe741d7883b11ae 0x31434f83630766 0x14bc3474d178b3e))) (q (q (w 0x345e3248d169a3f 0x3486186838f16e9 0x6bc0d681a1087d 0x1bfc0948b73133e) (w 0x1e5c3c986ef0eaa 0x235c08183770a9e 0x23dc47d84a51a42 0x216c062880b1012)) (q (w 0x3d4479890101e6 0x18fc47f862501c2 0x20ec32588f50ae2 0x167c34988bb01da) (w 0xc345818d171206 0x38407a88f30bde 0x240c34988bb0b3e 0x10545a841a19a2e)))) (q (q (q (w 0x34642b88b56835b 0x29f424b82e911ea 0x6845598609113a 0x23c40d783890d9e) (w 0xc342f78901035a 0x3d442d883b11e6 0x88c07980ed01c2 0x1a4434989051176)) (q (w 0x6862cf8d171206 0x240c47e8ccf11f5 0x10fe2b8856d0ace 0x20262f78219152d) (w 0x22ea68bc55d0d39 0x240a68cc6931012 0x10fc47a8d191a2e 0x345e60088fa887f))) (q (q (w 0x4ac029858d11e9 0x1a7468b87530e32 0x167c0628103120e 0x23ec21f81a110fa) (w 0x348e2978a1c9a2f 0x235c189859f0d3a 0xd8c34f48d79a2e 0x34962bb869c9a2f)) (q (w 0x328a46bcd1711ae 0x294c4784ca394fa 0x216c29e89011946 0x3cc31c8609113a) (w 0x23d42f782191566 0x1a4c68c89051176 0x10fc46b89030d22 0x10fe0d0887d0b3e))))) (q (q (q (q (w 0x167c34980ed1175 0x345e2c8869c91af 0x10fc41d88d71206 0xcc469186a0887f) (w 0x235e67f859f061a 0x23f43f2841b11e1 0x16442c4883b01ee 0x148c44e853f0412)) (q (w 0x1aac2fe86e90cbe 0x68443e859f018a 0x191c47a8007001e 0x1ab268cc43f1176) (w 0x33fc68c8d2391f2 0x1f9a46bc90111ae 0x129447e8b150b62 0x196447d855d0b12))) (q (q (w 0x227451e86a107ae 0x216c1d28b2f066e 0x3b441d805301e6 0x21f42cf86951176) (w 0x27fc47d47e78342 0x49c2ae856701f2 0x32fc3b28715025e 0x23c41fb8385035e)) (q (w 0x3cc42d80c50fce 0x22ec076883b00a6 0x68443e859f0d2a 0x34662c486a08fcf) (w 0x1b1c47888fd074a 0x240447a87e70d92 0x18ec32388ff095e 0x1a5445d830d0432)))) (q (q (q (w 0x10fc40588d7120a 0x14d4374860a887f 0x1a44482859f0a46 0x1a4c45d82190bde) (w 0xc34347843f1206 0x240c2f786931176 0x3d4479443f887e 0x1a4c45d87e781c2)) (q (w 0x167a46bc43f0b3e 0x18323f3c43f0fce 0x1832693c4a1005a 0x235c481859f1a26) (w 0x3ac06d88f29a27 0x23c2694c43f0b3e 0x29ac47e88f50fca 0x1a7447c85890b1a))) (q (q (w 0x349c6898201045e 0x68443e859f018a 0x20ec46b8903087e 0x1a5448289011a52) (w 0x308458a47e59176 0x23d425280531852 0x16242c688fb11fa 0x1a7447f855d0aee)) (q (w 0x240446b89030bda 0x21f4694883b06fe 0xb430448f98342 0x1a3c05d88f30942) (w 0x227410482e711f2 0x1f94374865f0a46 0x10fc0d0887d0b3e 0x22ec34a89051202))))))))) (q (q (q (q (q (q (q (q (w 0xc8c1eb8cfe8dd3 0xb9c614872b134a 0xdfc480859f018a 0x68443e8d291076) (w 0x191c47a8695120a 0x235c48188bb0dd2 0x23c457b885a8fcb 0x169c29985c10a72)) (q (w 0x1abc35684190846 0x167c3f2889d0cbe 0x241448081a110fa 0x191c25788f50d2a) (w 0x240c374863b1016 0x23ca3f2c8bb11ae 0x182c01785351a36 0x804104889d0cbe))) (q (q (w 0x68443e859f0fca 0x22ec34a8905087e 0x6842f98d228343 0x22ec34a89050dd2) (w 0x1cbc61441a18fce 0x1ae416a8672887f 0x162434e459f8d7a 0x1cbe1d7869e8dd3)) (q (w 0x1f961a48a310255 0x1af435c844b0ce5 0x1ece3d986128fcf 0x27ea405c4570ce5) (w 0x13d435848d78376 0x23e62c68b6091eb 0x1a1247dc5b90d61 0x2cc247fc50f0c6e)))) (q (q (q (w 0xf9c3b849038b2e 0x27ee50f846a87cf 0x1a7a3d9c7b30d09 0x33438d4a6b8c86) (w 0x33fe217846295ef 0x1e0a607c515181d 0x16e42a04d138932 0xae01581429a37)) (q (w 0x14fa691c0eb0a86 0x321425c4d278a42 0x11ac67186829a53 0x2aa610d8aa89a57) (w 0x98a696ca070bbd 0xc7c1314d2f8412 0xc7e3968715025e 0x1ec43d4876b08da))) (q (q (w 0x34ce06285429a63 0x11da69ac50f0bbd 0xfd42324d3785ee 0x33b41c98c7c9a73) (w 0x3b41148a0e9a77 0x34fe375854c9a7b 0x350631484a5097d 0x2faa6a1c5211329)) (q (w 0x9d25f5c21d00f6 0x2a626a2c027005a 0x19b43424d478c9a 0xe745354d498c56) (w 0x35361ce8d089a97 0x7440e184451a6d 0x353e2e185e69a6f 0x17562eb85d5145d))))) (q (q (q (q (w 0x15426a8cd3f0bb9 0x6f42364d538f22 0x18ec3524d5585d6 0x355e07385468d4b) (w 0x10740798b811431 0x1ccc1a1812c9703 0x30b426043438dde 0xdcc1a14c2d8d0e)) (q (w 0x984520834a8687 0x356e0798a189ab3 0x3576186830f11e5 0x45c6afc19d0d79) (w 0x154c2ac8529022f 0x40c2b38a049ac3 0x3e42518556940b 0x26dc4de83490c2e))) (q (q (w 0x358e3c785508aaf 0x2dca6b2cc7f0259 0x192434e4a319462 0x31f41d48cec9acf) (w 0x353e2c48d4e9ad3 0x35ae0dd86cb08d9 0x35b629085770a81 0x1a8a6b7c3a91479)) (q (w 0x95c1374d718aee 0x11dc18681390896 0x86c20883370fc6 0x193453582fb19a6) (w 0x7424741398d3e 0x2c3c1298bec85f7 0x70c04c4b0f8bda 0x6540a141d183a2)))) (q (q (q (w 0x42c0a24bed828e 0xe6c5554d738736 0x5a40b685e09557 0x43c2bc855882d3) (w 0x35d60848a6482db 0x111404c810b06bd 0x11161d6830105f2 0xee26bbc41d13a1)) (q (w 0x35e619e833b0822 0x243dd831b18d1 0x8ec5024d7b8022 0x14ac05c85a49afb) (w 0x35ee0098d7a9aff 0x29be18783a314dd 0x13ca541c2191505 0x15b409744f389ee))) (q (q (w 0x64c4f44d8180a6 0x256c32e8bfc93d3 0xbb41bc84649b07 0x301a6c3c3f11b0b) (w 0x121c310486790ce 0x301e2f682250426 0x24725a3c315168d 0x9d21fdc3fb07de)) (q (w 0x260a053c271014e 0x121a6c4c6cb0da6 0xd9c46c4d8b8626 0xd9443d4d8d86f2) (w 0x20f26c7cd8d10fe 0x20ca6c8c37906fe 0x36466c8887f06f6 0x364e0a080270289)))))) (q (q (q (q (q (w 0x3656189824f06b9 0x4ba506c5731419 0x151a6cbc0cf0092 0x4626ccc0e70b1e) (w 0xe146c041998332 0x1e6c2ec4d9b8376 0xdec3d04d9d8db6 0x107419f4d9f8f2a)) (q (w 0x368e18787a09b43 0xda44734da583f6 0xdbc4774da79196 0x3842424da9923e) (w 0x22ba6d5c5410a7e 0x2372457c91705d2 0x8843f1491797e2 0xc2c20483d09b5b))) (q (q (w 0x2fc65f886c09b5f 0x2a126d6c0ef1b59 0x8843be4a85861a 0x36ce4fe8db18422) (w 0x9e228fc4eb0a3d 0x36de02f8db5844a 0xd7205fc0bf0331 0x126c26641998496)) (q (w 0x1a242a2405f80be 0x2caa24dcaff01e2 0x87413c4b2b8626 0x2dd26dcc2fd00b2) (w 0x87c44f4b758626 0x9c401482769b77 0x342e685854e84ef 0xd626dec2010675)))) (q (q (q (w 0xc126dfc24908ae 0x2372138c271014e 0x28043544dc1817e 0x28060d885b10bc2) (w 0x370e18780dd0675 0xc3430484a10f5d 0x21726e2c68b061e 0x1041ae4dc787d6)) (q (w 0x16ec0044dc9807e 0x126e250849b0b9a 0x1222420c1571081 0xcea6e5c2110442) (w 0x37362928dcb0d1a 0x373e1b18a6b0b3d 0x211a6e8c07502fd 0x186c35c4847894a))) (q (q (w 0x375602184af1ba7 0x15b428786c71401 0xfc020835e9baf 0x376e33986ba9bb3) (w 0x1ae26eec6730d71 0x112c0e8480b9016 0xd626efc47f08ee 0x13026f0c35d033a)) (q (w 0x1bac2a84de38a22 0x102c0ab81848dd7 0x379e29285449bcb 0x36a25bac00f16e9) (w 0xdfc43d4da99b9e 0xdcc43c4de986d2 0x22e26f4cde91172 0x23aa6f5c8d106ee))))) (q (q (q (q (w 0x37ae6f583690706 0x1e526f6c68d0aa5 0x113c1ac4def81e2 0x9d26f8c3110492) (w 0x12b2033c0a700ce 0x17b461a40a78086 0x28ae6e48a2a895b 0xd4e34683530ab5)) (q (w 0x37ce449838310f1 0x37d61c5837f11a1 0x18126fbc63f1415 0x172c4634df98c96) (w 0x2fa610e8be89bf7 0x37da6fec0f10f69 0xc543da4dff8496 0x380e3c7854e9c03))) (q (q (w 0x336c4b44e05894a 0x15742b6855f109a 0x13e40bb815e99b7 0xa6c14f83d10162) (w 0x140188029053a 0x14844b4417780ee 0x32fe1c28cbe8537 0x258c00980110ef9)) (q (w 0x12942b38d1c9c0f 0x16d42df80129a3b 0x382e32886a89c13 0x102445b8a45120d) (w 0x2e641a24e0d883e 0x143c31484b89733 0x40c2b18d109c1f 0x384636386a89a23)))) (q (q (q (w 0x192709c4970a85 0x640684e158152 0x385e052806881a3 0x4b25f6cbed0239) (w 0x14440dc84bf182a 0x3056110833a8a23 0x27bc13c82c504ad 0x28c4094425780b6)) (q (w 0x18ac176825c858b 0x258c0048e0693df 0x10cc0de86e29463 0x12ba703c46508da) (w 0x10c25844af8086 0x141602185048963 0x2ff26aec30b1ab9 0x22a4606495b92b6))) (q (q (w 0x2ff632f88b09153 0x37ca606ccb11995 0x23404b4cb19bea 0x322e64588b0812f) (w 0x24ea4e7c03b139d 0x17b462a4ccb8b6a 0x330e1878cc298ab 0x36da620cd3b1881)) (q (w 0x192c02f4d3b8c96 0x2fa617e8be880bf 0x1fda6dbc3731af9 0x18f458747f78632) (w 0x352616f8d48961f 0x301a5bac00d16e9 0x37245484c078c7e 0x32de4328cb69523))))))) (q (q (q (q (q (q (w 0x348253bc38714ed 0x1c5f54d21801e 0x34361b68d0c97d7 0x1b7a00dc37b0035) (w 0xd944fd46df806e 0x175627f85d493f7 0x303a51ac3691469 0x105c69b4c0f89f6)) (q (w 0x4e61d081389a6f 0x328a288c56d0a21 0xdfc18f4ca382ca 0x32861b98ca0863f) (w 0x29da506c5211419 0x346904a778d9e 0x144602785109a43 0x3712651c2931945))) (q (q (w 0x18409e4dc58612 0x16e43564df3875a 0x125c2c78cd49beb 0x1a243024cd595da) (w 0x386e0ad81849c33 0x2ec262fc23118bd 0x2ec618b85f1041e 0x30445428dad0f91)) (q (w 0x6fe37d81be9b5b 0x1bee10682050db9 0xd640ff82cd08b9 0xe1c58b445d9bc2) (w 0x1c043878106962f 0x387607985448e1f 0xaa270fc15b07a1 0x14c46f4e21850e)))) (q (q (q (w 0x32b61868cac9c47 0xcf2159c07b0565 0x8a46bb4e258432 0xb3616682a89c4f) (w 0xf3a714c4a1102d 0x2a946144e2b8886 0x2652552c6351622 0x230456f4e2d8b1a)) (q (w 0x238a56fc40b02b6 0xce2717c5b90b96 0x27c03f4e318616 0x2e2203fc183030a) (w 0x23d43574e3380a2 0x38d61d48a6a91eb 0x38de2c28597014d 0x38e606681af15d1))) (q (q (w 0x25d471dc6951195 0x38fe34a891c9c7b 0x35da720c6610025 0x1f40094e43842a) (w 0x3916006800715be 0x391e44682ed12e1 0x2ca2724c50f129d 0x21e2594c2170cc2)) (q (w 0xac2725c8cf05da 0x22f2158c2171c82 0x1a4c4c04e4d8d2a 0x13e62e684f89c9f) (w 0x1c56f82890561 0xac6722840b001a 0x234a56fc2471761 0xe0445e4bb18d26))))) (q (q (q (q (w 0x1a4c4c34381870e 0x1b2448f4e4591a6 0x22f41b688b89ca3 0x1a4c4c44d8d9b1a) (w 0x39564db83449ca7 0x252272bc73304c1 0x39444c24e599b6e 0x396e0c681289ca3)) (q (w 0x29a72ec3a91509 0x199272fcd711532 0x1924303860909e2 0x257c15885ef0426) (w 0x141c35c896292bf 0x1ac42de80128a0f 0x257c283840f11ea 0x258e1d08a8492bf))) (q (q (w 0xa52730c3a5066d 0x2de2731c2e30412 0x3b45074e65835e 0x39a605a83489ccf) (w 0x2e72735c3671619 0x8741594e6d8436 0xd2e11d834a8567 0x35aa737c1bd0e09)) (q (w 0x8a45cb4e7185c6 0x39d62b987409ce7 0x31e273bc4090671 0xe4419c4e798862) (w 0x8241914e7b8612 0x39fe084835c9cfb 0x3a0618483910675 0x97a741cce30d09)))) (q (q (q (w 0x2dea742c3491482 0x8045a94e8781ca 0x3a2e074833e9d13 0x1222746c30b134d) (w 0x8641168e8f8a4a 0x3a4e21186b49d23 0x18dc0298d311a69 0x34c60dd82ed06fe)) (q (w 0x11d274ac0e51cf5 0x17045294e97839a 0x3a6e1fb8cbe9d33 0xd2274ec2ed08c9) (w 0x163466b41eb83d6 0x399e2bc8e669d3f 0x2dca750c2211d15 0xbc42364ea386ee))) (q (q (w 0x26c3424ea5837a 0x26461f689908137 0x383a753c4231425 0x10343584ea9894a) (w 0x3ab620686ae9d57 0x3abe1b8843108c9 0x1ac274ac4211d29 0xf6c7574eb18812)) (q (w 0x3ad636782e91d67 0x1a8a741ce8308d5 0xc240d646a3873a 0x3ade6b6896a835b) (w 0x173c2dc85cb10cd 0x17342dd8c929d73 0x173c4c34ebb90e6 0x197c4554ebd90e2)))))) (q (q (q (q (q (w 0x3b0624b85469d7f 0x173c42c4ec38b1a 0x2ff44c14ec591da 0x125428c84c89d8f) (w 0x3b262ba8994892b 0x17b46038aff00cd 0x16e42e5895a9d97 0x14fc01785409d9b)) (q (w 0x256c24a87b49d9f 0x12ac57e86210be2 0x92c322857b198a 0x331631f8eca892b) (w 0x28c2585cc071615 0x2172765c8f50b7a 0xfee1fd887307e2 0x5fc0c385a102c5))) (q (q (w 0x3b4e18b8ba69da3 0x262765cecb0d61 0x141c55d40998a0e 0x2a462838a909577) (w 0x28da560c5071581 0x141c5724a378a0e 0x2f062838bc095cb 0x4a163c507058d)) (q (w 0x141c17b40138a0e 0x46283801085ef 0x3142004c5070011 0x141c6694c518a0e) (w 0xbfe28382fe99a7 0x742629c50718a5 0x141c69b41d18a0e 0x4e628381389a6f)))) (q (q (q (w 0x35ea24dc5070935 0x141c2224d7b8a0e 0x27a628389e8888b 0x3822158c5070561) (w 0x141c6ef4e098a0e 0x39062838e409bbf 0x3b22283c5071511 0x3b562e18a898a42)) (q (w 0x38b276bc4af0e81 0x176270cc4971c32 0x30fa76cc5e10b3a 0x36ee32886591b76) (w 0x3b6e2a385fd0d59 0x14c634485310c15 0x119a76ec6671a55 0x27fa696c1bb1a5a))) (q (q (w 0x4c3c24edf81f2 0x3b8e5eb82609dc3 0x1692772ca270d1d 0x2442773c01102b2) (w 0x7c47724ee98b96 0x1b4c2364ee583f6 0x3bb61748eeb8376 0x42777c6cb08cd)) (q (w 0x3bc632e868f199a 0x1822779c6c912e1 0x3b9a77ac5ed043e 0x6340964ee7893a) (w 0x2d263698b48831b 0x2d5a629cd3718a5 0x16e44ad4d378c6a 0x14847668ec89def))))) (q (q (q (q (w 0x18e431a89489d93 0x3bee100860a9df3 0x1a3a700c3131c01 0x4c3af4efd8622) (w 0x3c0624c85469dff 0x3c0e44286331121 0x350a69bc2ed1a6d 0x3da2bdc57b0b82)) (q (w 0x1ac42f380b702fa 0x170450685551d9e 0x17920bec5210ae6 0xc4456a45198a32) (w 0x1ac447a8ef695ab 0x1274330860c9a87 0x3c162e78a609def 0x23d4783c5b91461))) (q (q (w 0x3c2e1eb8f098d62 0x3c362e5865d0d59 0x3c3e00880130909 0x128424e8f118f76) (w 0x8be004822e9e27 0x1f3a78ac4850c11 0x3c5e00880090026 0x3b8600480111dc1)) (q (w 0x15cc78ccf131a4d 0x4424387409e37 0x16fc2b98e090012 0xc546c54e098b6a) (w 0x3c76294868e9b17 0x1ac2783c5cb1e0d 0x103c1e84f1f8b7a 0x65404f81e49e43)))) (q (q (q (w 0x42791c183030a 0x262792c5cd0b76 0x3ae475d4f278492 0x92c6c58df69e53) (w 0x114418883609e57 0x3cbe2e58f169e5b 0x17b457f8f2b0d1d 0x9dc6c54f318c7e)) (q (w 0x9de345824b0c42 0xf8e47883e310b9 0x2412799c3d911e5 0x1c640944f3587b2) (w 0xfbc1ec885a9e6f 0x3cd448e43e387c6 0x1cfc1f888f09e6b 0x37f239fc31d1e6a))) (q (q (w 0x1b244c04dfd81be 0x188c282861e9e6b 0x190c32684ae8a0b 0xb1c016826e9e73) (w 0x364e02d8d930286 0x4f279dc63f15fd 0xd7413b8d45058e 0x16c1cd824b06be)) (q (w 0x3cf617688fe84ef 0x11b202bc057028d 0xe7c5994f3f940e 0x3d062918f129667) (w 0x3d0e6e48bc11581 0x1527a2c5bf12b5 0x15e42aa4017802e 0x355e2e78d569e8f)))))))) (q (q (q (q (q (q (q (w 0x2fa417e8ae30f69 0x38c06b87b495c7 0x3cba7a4c1cb027a 0x3d2e4d586ad1bea) (w 0x3cf2505c63b1415 0x1bb4381825d18be 0x1ef262fc2ed0c6e 0x16ec78940018002)) (q (w 0x10dc17084648f7b 0x3d3e00887c69e9b 0x256a56ec57915b9 0x87c5584f518cc2) (w 0x3d4e10987b49563 0xa6c2a14f55844a 0x3d6662386829eaf 0x2627adc5090981))) (q (q (w 0x182a7aec1d7038a 0x1ed27afc4a10456 0x12843c14f61805a 0x279608789e48f07) (w 0xd725dcc39b1771 0x2c5a7b1cdf71b16 0x9dc7b14b178c72 0x12e213bc39b0496)) (q (w 0x1b3c4c14f638a12 0x173c7494f658d8a 0x3d9e5fe86ae9d27 0x3d3e00480131e9d) (w 0x27927b4c02f0c11 0x172c7a749e58af2 0x1a2c79d8f2a9ed7 0x38407a8c689e57)))) (q (q (q (w 0xce47b083369edb 0x17344634f61950a 0x44c2aa4f6f8b76 0x8843da41138a52) (w 0x89c3be45298422 0x31e27b9c2151ee3 0x113c1b04f758ec2 0xb8c626425184a2)) (q (w 0x35c07187c8889f 0x12b631d84ac989b 0x12b27bbc39b14d5 0x3a43da4e379c6e) (w 0xa40344f7981b2 0x3dee0468197027a 0x1c2271bce371311 0x1cfc4694f7d8dae))) (q (q (w 0x3ccc3ca4ced99da 0x22ec1ed88989e67 0xfd444c4f7f958a 0x21e255fcabf11a6) (w 0x1a627c0c37d070e 0x2dfc71b4f8382de 0x6d469b89849f0b 0x3e261718cfc9f0f)) (q (w 0xcec10c822d0f91 0x3a545c24f8b8d22 0x3e3e71b8f851f1b 0x39ec06c80e918d1) (w 0xe441848dc90812 0x1dfc63c88f29f23 0xcea7c9c0d901d2 0xf5c73d4f7b9ef6))))) (q (q (q (q (w 0x11b27c9cf9308ce 0x3e4a7cac38705c6 0xd6c6ca842f1f22 0x22da6cac3910612) (w 0x39ec1eb841f1f2a 0xe1c3688d950266 0x1dac5c28875036a 0x163c4a74d958fb6)) (q (w 0xe1c6ca86990c72 0x38dc2ae86d1112e 0x36564bb8f8f1f0a 0x38de06c80e90f41) (w 0x3e3e10c822d0f41 0x122a6cacd95123d 0x14127c8c5f1182a 0x4240998f910cea))) (q (q (w 0x92c66e8359021e 0xc241c88dc91b2a 0xb2c12a45059f0a 0x119212ac361079e) (w 0x5fa165c3ed05c6 0x215233aced10336 0xf8c45d4d9587de 0xd840fc83ce87c7)) (q (w 0x3b4632f8c9a83f3 0x2c0ab8bd50131 0x398e1f68e6297ab 0x3e161f982e316b1) (w 0x21b47c8c4a510c5 0x7e60fc82549f27 0x9565bf85911311 0x22da168c2d119b9)))) (q (q (q (w 0x3a5420f88751f12 0x253c5c283d7070e 0x18bc2c780ed0672 0x9541c883091312) (w 0x25fc44b891f12ee 0xd7a12ac5910a0a 0x4f2282cdd91e4e 0x1fba793c0610396)) (q (w 0x1a445d847ef8912 0x4f40e080989f13 0x70602d80e31e4e 0x3e5e10882210f9d) (w 0x2627ccc24904dd 0x83c13782f505fa 0x3e760768aa69f37 0xe6c72988d50612))) (q (q (w 0x9562c882551f3f 0x2ce63468d8b1671 0x3e520fcc31103f1 0x2945484fa187e6) (w 0x43c548c1430282 0x3e9620483369f47 0xf8a7d3c3ed1cf9 0x101445a43e387ba)) (q (w 0x82453382ca9f53 0x3ba27d5c37907da 0xe7c3504ee98b72 0x3ebe20688989f5b) (w 0x1ed27d8c5cf1db5 0x39c5c74fb381d6 0x3ed601e8142971f 0x18c24b864b099d)))))) (q (q (q (q (q (w 0x18fc6038aaa9f6f 0x3ac2434aab8496 0x4240a14a6594ca 0xf140ff4fb981b2) (w 0x91459585ef08ba 0x117637287d6878b 0xe6c7ce4fbb897a 0x1e447074fbd8612)) (q (w 0x193c2ea47918a9e 0x1a1c6a48d35133a 0x1c0c3d68e3311fe 0x1d943b387690e7a) (w 0x6d4176850f08da 0x17526a4c4a50abe 0x271c7294e0f857a 0x3e1c43a4e3391aa))) (q (q (w 0x1b441c3892b1f1a 0xce41eb8fa312ee 0x24ae1c8830901da 0x38cc49589c71311) (w 0x3e7c48f8255112e 0x3e3c19e4255938e 0x38ce20f8b4e9257 0x3e1e11682190ef5)) (q (w 0x1a3a756c65f1d59 0x17fc3574f8d8616 0x18740f882529f1f 0xb8c69c42538c42) (w 0x117e0cb845e9a73 0x23aa73bc30b1ced 0x246a7cfc36d070e 0x3e7e7cf88d906ea)))) (q (q (q (w 0x3cba737c1ab1cdd 0x31dc02a4f2f8b72 0x1a345d983469f7f 0x86411687b49767) (w 0xac411387b49f83 0xfd40d088b3172e 0x8541554fc387be 0x8ec31786148557)) (q (w 0x1f42de80109f8b 0xa1c22f817f0306 0xc640ab84d907a6 0x226222fc40f01ae) (w 0x27027e3c4210846 0x3a462e49c18632 0x3f260cd815e98bb 0x391618e86951c89))) (q (q (w 0x3f2e45a83df1139 0x3f360da83f708cd 0x227e7c3170d1d 0x117c29184890cc6) (w 0x1eec5c78e930562 0x1ad42788b8f0a46 0x117e6ab840f0b9e 0x2e3e1e78fc907a5)) (q (w 0x1a342928f870675 0x3f262578ce69d27 0x3f4610882210f5d 0x1882710c2f51c41) (w 0x281c2344fd3848e 0xcea503c2e91692 0x5c44da4fd59976 0x3e720b8c87106e2))))) (q (q (q (q (w 0x38c463e4f9d874e 0x8843e44c7d87ae 0x31f419f89fd150a 0x18fc3044fd787ae) (w 0x346e2918d1a9fb3 0x95e32483b304ad 0xcea7edca710f9d 0xcfa7eec30f01b2)) (q (w 0x1c12b4fdf9f2e 0x95e345833a800f 0x27ba359c6630d65 0x17c47e94fe18476) (w 0x117c4834fd38c86 0xfb41ec8875116e 0x3c4a22fc91f07de 0x16440738d571a36))) (q (q (w 0x3f96598894e9fc7 0x25fc31d85ed18be 0x1d943b3872d1fc2 0x3f8c43a81b508da) (w 0x164447783650412 0x3f8e44b82ed0da6 0x22dc2e7842318c1 0x18ec2f68c5e98c3)) (q (w 0x317e3698fe112fe 0x35241a48edf12d9 0x30fc4bf84af0476 0x12cc31b8c5f0402) (w 0x26dc3b3893d105a 0x11b43b2872d0ec2 0x317e17686d3036a 0x33546a4c0eb14b1)))) (q (q (q (w 0x253c323849715da 0x318443a865f18be 0xd944178fe3116e 0x164422f88ef123e) (w 0x1d8222fc985112e 0x33c408285d71ac6 0x317e1d98a46820b 0x25dc729859108be)) (q (w 0x172c518445f84aa 0x33562108a1298c3 0x2e0c678ce910a85 0x253c2c78b83892e) (w 0x3b4368882f162e 0x1dac59b846c9ac7 0xdc43688d630fb6 0x33c45824b37836a))) (q (q (w 0x253c2c78cf1892e 0x3e843b289f7162e 0x383420f897f116e 0x335443a81b5166e) (w 0x20bc44b80ed1e16 0x117c46a825511de 0x247c4bb89890da2 0x36c4745877c966f)) (q (w 0x358e1d38a8514e2 0x1a646fb8bcb1309 0x293c733899b014e 0x8c41d3882f0446) (w 0x1d944db89f7068a 0x241c2188c790ec2 0x358c210840910ea 0x26243688371166e))))))) (q (q (q (q (q (q (w 0x954477891f12ee 0x271212ac45f11aa 0x235412a8b378756 0x84c3be425588be) (w 0x2f2e12a8b8488bf 0x3dca072c0e51b41 0x368620e80e514e2 0x235212ac2551729)) (q (w 0x26242c882551496 0x16f47a742559796 0x1bd43c64bcb8ba2 0x383632e86b48f1b) (w 0x399e18483930671 0x3a2e324865f1031 0x2aa6184838f1551 0x3b7e184838f0671))) (q (q (w 0x88410d830f0ee5 0x39741d487e30672 0x3dce6d4887a9e17 0x3e8611082110029) (w 0x310e2a78c430255 0x98a2e8c5d11c19 0x307a706c0530c72 0xdc3874c1f8562)) (q (w 0x101411483368e1f 0x36b62038dac9fc7 0x307e4598c1f10e1 0x3f9e1c283871099) (w 0x427d2c30b1f49 0x3794061807d0a56 0x2baa295c1571e46 0x8047d24aeb8432)))) (q (q (q (w 0x89c10a877a9e47 0x8843b94fe990ee 0x3fa67f4821b0422 0x3e1a7d4c4091f51) (w 0x8843bf4f878446 0x2541464feb90a6 0xde41c388d09fdb 0x3fbc7c088929fdf)) (q (w 0x86411680149fdf 0x2abc7bc83389fe3 0x8443e44aaf883e 0x2e3c2d183d29fe7) (w 0x7dc2454ff59f1a 0x3fde7cf889283ef 0x36366c78d8d10f1 0x3e7c7fb837110f5))) (q (q (w 0x16840b04f9f88c2 0x35166a280669ff3 0x30e08881530185 0x4460db804f1721) (w 0x9820a9c287060d 0x55c3ca430780a6 0xac40c3818300f6 0x1c543968c4a9ff7)) (q (w 0x90e64c82429897 0x4264ec1a71939 0x2e5a03ecde500fa 0x36dc4644de5844e) (w 0x3ffe38384bc9ffb 0x3bfe00880091dfd 0x2bfa800c65d1151 0x88c0338d4504ae))))) (q (q (q (q (w 0x39ca6a2c6490752 0x234445981a1183e 0xbc4235500387ee 0x6cc2365005836e) (w 0x1a142728516a00f 0x18d413050098cfe 0xe43fc82ed2017 0x309435a4035806a)) (q (w 0x1fe62048fae8073 0x20ca7d7c06104dd 0x2ac2806c84d0c6a 0xc246564ab18bda) (w 0x390e1868e42995b 0x39b2743c3a31d0d 0x10544b14e6d8822 0x946188825092c7))) (q (q (w 0x33b2797c5c11e5d 0x17bc5944ced88c2 0x37ce0eb8df29653 0x3bd266dc56b19b5) (w 0x191c70c4ef58c7e 0xaae20282aa9c33 0x2c5a1f1c16507c5 0xe447dc4b178da2)) (q (w 0x344e2c78d129f73 0x3dca7ecc5ed1fb1 0xc540614f73997a 0x361e3648d868187) (w 0x3a92732c3dd1cc9 0x17b479d4ea58da6 0x3cf63698f3c9e77 0x3e6a7a1c39b1e85)))) (q (q (q (w 0xde41654f9b801a 0x70600181c08597 0x3f827c5cf8b1f11 0x1b2c7e64fe186da) (w 0x36b61d48dac9f9b 0x38e2552c38b1549 0x18fc13b4e3987de 0x364e0018d9284ef)) (q (w 0x2f5269bc6cf1a6d 0xfb42274bd58816 0x3fee2058ffa889f 0x3fd2698c6d31a61) (w 0x6747bd4ff58616 0xf1618983c49ef7 0x5da503c6d3140d 0x85c7684177811a))) (q (q (w 0xf8e23083e29da3 0x38e27f1c30b1fc5 0xe1c69b4e3986f6 0x113e1bc844e9a6f) (w 0x2e62003c225000d 0x15b46984b9986ca 0x3fd62048ff49a63 0x5da1e2c2130789)) (q (w 0x18fc558417789ba 0x403e1448b8e9563 0x31a2808c6510d69 0x2e5a809c0090026) (w 0x22cc60f90158436 0x6661c78198a02f 0x40661c2837b10f1 0x6bc65f8ca708d9)))))) (q (q (q (q (q (w 0x8861108ff2994f 0x32fe074822d0675 0x3fce07a80e10f8d 0x10842a0868d0671) (w 0x14aa80dc0f30b9e 0x14242f2452b9e4a 0x407635486870b4e 0x15a12ac59504a9)) (q (w 0xaec142405781d6 0xc4242428583da 0x33ce67984ae8577 0x401a80fc0eb0a8d) (w 0x128480f500785d6 0x2a5c6a48cd6a03f 0x408624b864b1a93 0x39527d9c0db1f65))) (q (q (w 0x16d47a24e558462 0x408e079833e9e8b 0x2592812c21b083a 0x52813c56d0ace) (w 0x3fa2814c0f501c2 0x37c242502b8a4a 0x12fa816c53f1d9e 0x36aa817c5df190a)) (q (w 0x3d43e450319d9e 0xb8c5a9503393fa 0x3345338466a06b 0x40ba533c37b035e) (w 0x61a817c4fb09fa 0x40b42a0503781e2 0x9e438a86f6a05b 0xdbc7b946f78eca)))) (q (q (q (w 0x18ac442503988c2 0x18dc4a3503b8c52 0x3c6a447d03b111e 0x36dc4b7494795fa) (w 0x25be4a2896511ce 0x94c1698a271f9d 0x250a57ec63b0bda 0x409c4a290270ac6)) (q (w 0x3d407087ce9e37 0x119c10086f6a04f 0x1bde0d780cd14ce 0x3d4070848b0c11) (w 0x1a8c1118cc10a76 0xc343e74a678c92 0x40f620389d0a077 0x251a7b0c9fd1ec1))) (q (q (w 0x251e2b9852119e6 0x389a679c3f52005 0xfc46794e278612 0x3843da4cf387be) (w 0xc2c81e500381ea 0x156c4f685a4a07b 0x40fe2dc88c68ab7 0x21b2820c0cd0e25)) (q (w 0x410e43488591b6e 0x1c4a822c421134d 0x28ec73b50478412 0x190c34e50498812) (w 0x34b62878d2ca097 0x40f40c181570a51 0xe3c7b0504d81e6 0xba44484f618612))))) (q (q (q (q (w 0x1a242f89030a09f 0xa40138cd6a0a3 0x133c26480a900ca 0x12447884065892e) (w 0x192788cecf0a7e 0xa52829c58d0c8e 0x3db253aceeb14ea 0x3cbc35850558bde)) (q (w 0x182482a8cd6a0af 0x416624b864b0446 0x161c3448f451329 0x15142f78dfc9e8b) (w 0x416e24b8a27152e 0x84c6fe8de70fdd 0x209c325849b20b6 0x102435a4de7892e))) (q (q (w 0x41760a48b8ca0b7 0xeec3da81f11891 0x182c6fc8fc1005a 0x1a3429285231b06) (w 0x161c7a289950a8e 0x37e624b85c10af6 0x3d1600580030f8d 0x2b9e7e583f515cd)) (q (w 0xe241b7903911d5 0xa5400f80729f97 0x206c517401f852e 0x8b419e40739252) (w 0x39c282fc0ef2073 0x3d444594e71870a 0x35862be8d609ea3 0x396a039c95100e5)))) (q (q (q (w 0x373c80c4e5b8316 0x41861008aa4a033 0x171e43985c712e9 0x29a2831c0112025) (w 0x1eec8315065883e 0xcf429483b8a0c7 0xb3c3394e779cee 0x41a647a9062a0cf)) (q (w 0x23b2835c8f5118d 0x1e8c2ec506d8862 0x23f421888e68f47 0x406680c88d0a0df) (w 0x1e8e69a804f0f45 0x2ab6556865d1571 0xee279ac6c51e69 0x19644c0507184da))) (q (q (w 0x37241c787faa0e7 0x18d47c18464a0eb 0xc2483a4f8385da 0x41de14781fea0eb) (w 0x3bca83cc45106b1 0x1b2474e507b8d96 0x1d6e3ad8d449d3b 0x1a74350864d0769)) (q (w 0x11446ed507d8b26 0x34b63698d2c9bb7 0x147283fc19708b5 0x26be2f489af09d6) (w 0x26ba2adc5270ab5 0x116a4d7c6bd190e 0x65c22dc6b905aa 0x156a4d7c6bd135e)))))))))) (q (q (q (q (q (q (w 0x1a4c4674c87895e 0x26be4d786aca103 0x92c24a8b471989 0x374c66744959126) (w 0x28a42cf4ccf9ac2 0x344458c84669ba7 0x6bc476896b1b12 0x98411c86dea107)) (q (w 0x338c23250859932 0xe241bd9018a10f 0x19ce3078672a033 0x31f426c84510771) (w 0x11844388c1f1f86 0x6841fa83f707ae 0x8740194c1f87be 0x405c60f405980b2))) (q (q (w 0xf7c0d083f507ee 0x149e2938554983f 0x13c4430817300b1 0x26417e82b309d6) (w 0xa1c463815500f6 0xf3c70f83d10f2a 0x5ce158880309b2 0x167a159c1031469)) (q (w 0xfd47f443d1999e 0x60a278c2590442 0xa32430c185013e 0x55c26c83d308a6) (w 0x2fc21e9c21109e2 0xb3c1544a3583e6 0x2faa167c07b17d6 0x182a166c07b059a)))) (q (q (q (w 0xb3c35d4beb9c82 0xfb442b42cd859a 0x365444c42cf87e6 0x5cc43c4bf1859e) (w 0x92422b836082e7 0xabc03c809898fb 0x3bc06e877c855f 0x3be0ab886081bb)) (q (w 0x1552667ce4511a1 0x40c4b4829b0ae6 0x55c543429b81f2 0x40f41008529052a) (w 0x1cdc66784070616 0xba432c846d0ec6 0x22cc4c383f51302 0x1a544c142959126))) (q (q (w 0xc2c1d489a68a53 0x28445104a87880e 0x3f0e32486e89b2b 0x3f0c4734e3d9c7a) (w 0x42265438e3c9fd3 0x356c81e85251f0d 0x223468c8589076a 0x118408f82952112)) (q (w 0x10c414d8a20852b 0x25c2845c8eb12e6 0x26dc3ad508d9a32 0x239c233875b8ec2) (w 0xea46a38d1920de 0x222a847cae7023e 0x119c6b687610de2 0x223407984310b86))))) (q (q (q (q (w 0x2b9c845908f10f6 0x3462378c2950342 0x1bc471e888d076a 0xa540d08ae72116) (w 0x261a14ac461023e 0x25d2378c2951e6a 0xa545698fc31de6 0x101c82642958de2)) (q (w 0x287e50f89908de3 0x1bc446889811422 0x22cc14d819f0b86 0x1fdc4fa4ad392e6) (w 0x1fde4138dfd0fde 0x23ac4498ad30529 0x26dc3b0899295a7 0x2b4c0d08431068e))) (q (q (w 0x3cd447589730536 0x3f0c4ba4993930e 0xba43ad846495a7 0xea46a389710d92) (w 0x25d44568e3b0862 0x2b9c7f4811f1f86 0x22323add0890342 0x67c4c9875b1a9e)) (q (w 0x88c81e4295852a 0x1bc04e475b9126 0x3ec4a586dd009e 0x2a246078787145e) (w 0x16b42d48c97068e 0x19641748e110b4e 0x24d44ac88251302 0xa0c3b189c90ece)))) (q (q (q (w 0x1cd41df827d04fe 0x1d844db8b7312d2 0xfd436581bb08ce 0x1be3ad81a10862) (w 0x40b42a98ed3095d 0x1bc667409d8a42 0xa5445988eb130e 0xf3c51a89d080df)) (q (w 0x10c40d084070616 0xc343c2427f885e 0x35c424d8dc30676 0x3cc1d486490446) (w 0x35b43de85428eb7 0x1d6c44585770a42 0x26dc5b9875b81e6 0xfd43dec4670ec2))) (q (q (w 0x264e13f81bb0d96 0x281c5bc85a71d6d 0x260c4a682e90ada 0xea40d08ae71a8e) (w 0x264c44a8dad01e6 0x1ef24c9c27f0376 0x21dc3658a871ad2 0x6ec13f8993116a)) (q (w 0x276544809c84ff 0x23243dec6491a49 0x26dc34a8b7310f2 0x1b2c0dd84670ec2) (w 0x3ca404e49939422 0x27641581650aee 0x295c1ea8fed0235 0x1f2406f831902ae)))))) (q (q (q (q (q (w 0x192424d809d12be 0x47c21784310342 0x40c6c48a20813b 0x2afc0dd87bd12d6) (w 0x2afc4c98895013a 0x27614a806f04fe 0x9fe2e685bb1151 0xcea14ac6951131)) (q (w 0xea432482231b8a 0x23b24afc87b01e6 0x257c45c89938d2a 0x360a037c06f013a) (w 0x1c941e08149171a 0x25a42188b730e9a 0x26ac4d783d70342 0x23ac2308a1315b2))) (q (q (w 0x2760b286a71d7a 0x5943538ebd159d 0x23046fe8cb492bf 0x1ad46c18e1f062e) (w 0x10bc21881a1081e 0x16746ce440f904e 0x15b45038d2d0036 0x20942a48a891296)) (q (w 0xba436981bb126a 0x3cec3fb81a0946b 0x7b44bd83bf0bda 0x25a451a81e9047e) (w 0x3ec08180ff0e6a 0x3bb450f8b990ec2 0x234420789810da6 0x1a9c75e88eb12be)))) (q (q (q (w 0x2744b981bb02ca 0x25c07781e483db 0x3cc18586f11cee 0xfb41ed88d10342) (w 0x3af404e81ed07ae 0x118408f88931166 0x27603786a702ca 0x2322077c6511a55)) (q (w 0x1ba42bb88cb17fe 0x233c32482e90d3a 0x41741e041e590f2 0x2dcc3a6872503db) (w 0x1a74374857712ca 0x162429f423f8862 0x8fc32485fd111a 0x1ae211fc5230d5a))) (q (q (w 0x143c17486d31dba 0xc6a207c94312ce 0x277c13981fb1de2 0x4b42fb8603008a) (w 0xb5c06287191516 0x2dcc5bc82b30ea6 0x15742bb840f0206 0x10c432886490d3a)) (q (w 0x1ab46bd85231c5a 0x222a207c1bb1e1a 0x224451e82e916f2 0x8fc0dd840f076a) (w 0x47c7868d7b03ca 0x12945fc41e588c2 0x40c5b98567047f 0x412c46188c9119a))))) (q (q (q (q (w 0x47c2c4907d02fa 0x2b640f281a0881f 0x1bc04e8cd50b9e 0x1bc61eb8a1283cb) (w 0x1d9c28787031eb1 0x3bac46f86d30fef 0x1ba4174858d11ce 0x194432488e90d3a)) (q (w 0x21ec76288cd8d5a 0x1a9c0b286f103ca 0x288a0f2c06f013a 0x22ac378c1bb0da6) (w 0x1a743748577115a 0x10c435386491d8e 0x2b6456286ad0342 0x226c43b88990b9e))) (q (q (w 0x1bc04e8cd503ca 0xe3c0798aa680df 0x3cc476b409d8612 0x79629085731daa) (w 0x1bc449809d199d 0x1af46ff880a813b 0x7960f28df9014e 0x1a1a405c4211ec1)) (q (w 0x252c4bd850f0c52 0x257e2908a891e62 0x25ea50fcde70b31 0x37fc34186df0cda) (w 0x252c053850f009e 0x28d64b4893512b2 0x192c4ca8689152d 0xc84094812f146a)))) (q (q (w 0x25a42b18201040e 0x91410981fe840f 0x1a3429284a10f6a 0x3142a085470f4e) (w 0x81c53a8ae904f6 0x25a42b18a1f0036 0xba42e7811f12be 0x1d9438a86d30376)) (w 0xfb477687670e06 0x81e4b9880b11a2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,13540207406371123019780),(3,9187514476688552697989),(4,14631403653),(8,14631403667),(9,14631403683),(10,89070240825456),(11,9740479889253112872969),(13,2596366326361586457937370323034117),(15,49851485795126144171606686325478227984),(21,65289263105101471140708485),(26,89466709302489007018934279),(28,9335043413074439995444),(35,693273020434064477219677478917),(42,9740205143287027277828),(43,7969822190145161535621),(44,59243748495756043683463301),(47,936859236700594309),(50,8560262138234951499928),(51,574464631308560197744541761668),(52,900812294115631236),(53,900812294652502148),(54,900812294652559497),(55,5172465111095078898062504841510937),(56,25942680003081725013854013281011702741382419578886),(57,529870376669163829950157144080),(62,66498963701488990584733843),(63,544755279439118144216222564484),(68,14942214005766452543494),(75,846779546229547167),(76,95668115996806),(77,911162558709727164254541455369),(78,42374254146934562758365836996208033817),(83,14362935495),(95,117658147291287),(97,7748456757111532191891),(101,819743653069250706),(104,163418362088262686699541307398),(110,1144013822027341973),(114,6789217065776431997081),(119,39380975803365097438896713696402604064),(130,21269615544193951812132519698879668255),(131,10256777044239291965458),(136,21269432965362668307553994996195704849),(137,118761685704851),(139,1148517970739388562),(140,963857191877664914),(141,963870386419859607),(142,963870386419851410),(154,455615133428830169469295992983),(156,631424682789077917966160699526),(166,2629929),(169,58035339221018021035573392),(180,871548476862200092713994657813),(182,118210789040281),(183,3088705),(184,5030423857685895887438568615051292),(185,3854123346672512380119641135415336),(187,34564086254850300066267488124841107589),(190,1139534415212740760),(198,693273020692386448246155976712),(200,126940679326662691903455254),(204,8523220020303370723478),(208,1523770),(214,1139516820879220905),(223,1947304454500553425822304321011718),(224,55617007930405251917725829),(227,88521357598816),(232,869290396399935622),(240,1008911880453062808),(242,42374274429360185968702023897600688248),(243,860289793879400594),(245,11437233557518107828246),(246,11585694809396007632955),(247,15237276342003666550819),(251,1022407834921386116),(252,69520245237368733740368022),(259,23112760237622930471045732521580306567939439829017),(272,9297974257601974780028),(279,65893984251321865720864930),(287,11474338732993310957590),(288,17115392637104586048600636859390935044),(289,49187399129987718734583328971937882120),(296,1040434330542137494),(297,70126220951332925597876389),(298,1144051209113960601),(299,1022418282630906004),(312,574462213456943489783199744164),(315,8523220013704623079558),(319,121507578880044),(322,262470492037476332792252293159),(330,98967590248492),(333,9150598436450484822039),(341,8707705475438841536675),(343,4787114188138110172750569282969734),(344,102815948365981),(345,217903743338447538825491324948),(349,887299847174111366),(350,89464606297072073175277604),(352,128452426897000134244384806),(353,102266461061291),(354,1785067465428599140553771607834644),(355,105015240040582),(357,96718788228421267818389545),(358,5172479970607491906299768809431173),(359,810733699196231725),(360,569510151031485099876788936854),(361,70126220951332925597876386),(377,122105640140007374858846224),(379,869292046472691846),(381,178125984538633),(383,77076142272406910624071814),(385,797232803100295327),(387,732891938021731965830582026265),(399,69952732866675862573834055676009324552),(417,71946574860353840919886549875855400968),(421,93695551328666912121233430),(425,968382783818195111),(427,7010591510957722460310),(448,864790092622274601),(482,76773873946534753986748579),(488,9408960997608574599320),(489,2843688048679161916246478803697372292062912573),(497,837768491099987997),(499,11990680904179520684036),(509,1135012669683114037),(512,9408708775136103604384),(519,2821383226240009136873120125779820471162142745),(541,119686534117683002794442758),(543,765081099126245985893602328601),(546,58337423101966889293914246),(551,38688024543113237846294548),(556,17114259615),(557,9408704273736170651806),(558,3088713),(559,1144007225158811780),(578,887298196832829572),(579,109412279795844),(580,950348591616016516),(581,1022406185653944452),(583,178125984538628),(586,5030609578013774392863454850383912),(589,127554691506309),(595,179226167279687),(596,179227241136199),(598,139654688727238),(599,15436677319),(600,15436792007),(620,855787295844049043),(621,923326993851793540),(623,986377388634980484),(624,89070240825423),(632,76169005118275377397506109),(633,124258572599437),(636,8707800064226497896588),(641,123160135082128),(642,57430765657765662059315344),(643,869292046204256390),(648,257520847316024669460018413585),(651,12396644407632368042000),(652,1013430876934611145),(653,123159329734856),(654,114912656949392),(655,130307161989264),(659,120411020517526),(660,16912351285),(661,37222278570143524183218062134084796563),(664,129757204865188),(683,8377170021392622074597237208834086),(685,8117553798961385881752),(701,139103322169545),(704,136903627710648),(719,2089190),(739,9298154421375527026716),(744,139101979771037),(746,2150175607069896720337866078683142),(748,1576312102422495262),(823,1648378493627318318),(825,16040444007),(826,472949921383446610264605212812),(849,1121523865061089449),(850,136904701575352),(857,1139531665762648237),(875,14351864145614343290884),(876,224496517633718386492145986908729745885438107503951876),(877,14499438098204019703812),(878,14647012050793696116740),(879,1764762774112797123438590556241924),(880,14794766178158820032578),(881,14610172612439680614406),(882,3481929),(883,801734203301724323),(884,16712007905),(885,13023824702788266934294),(886,3481897),(887,3547417),(888,2292152471876795054283302621339673),(889,3252489),(890,3350793),(891,21193825649443225981400412348158280433644823879705),(892,3219725),(893,119988322805682997972582406),(894,14462598659850004201478),(895,3481959),(896,14794640053176776130566),(897,3481969),(898,15089787958356128956422),(899,3514697),(901,3219733),(903,212949262803023434589264822288),(905,1785000614852978234564148115701768),(906,3449113),(908,3514649),(909,693275741144415467583658205204),(910,3350811),(911,3547421),(912,3514711),(913,17114316911),(914,3416379),(915,3252519),(918,3449129),(919,136904768495785),(921,3547433),(922,3383611),(923,3416365),(924,3481901),(925,3547437),(926,3449161),(927,1135012671696379957),(928,14497276102),(929,3449141),(932,3547445),(933,1860017436120891414),(935,3449143),(938,3547447),(939,732891939128536614101445804040),(940,14499618272979467206722),(941,1121495823554363432),(942,3350847),(943,900808995714924616),(949,3547457),(950,3252551),(951,3252549),(953,774708206148550700),(957,756693807639068712),(958,139648849559684),(959,729668911339962396),(961,118761349914757),(962,963859390498111574),(963,14610298737421724516418),(964,792320313167227029267520266281),(965,15053020595190753755202),(966,2760969),(967,3383639),(968,2292167330180429690707703436443670),(970,810737003167514676),(976,864780198695960640),(977,2157849512833412652930105949924568384436562015976371068934),(982,3514721),(983,819744202422255670),(985,316946806270213590855927250992),(986,1116981777828708472),(989,14631403655),(990,16711868585),(991,1837529677976879150),(993,3121521),(995,729666712316706840),(996,1134996176338190460),(999,1008895386771816544),(1001,3088753),(1002,36574175444402937182748704),(1006,124258908168355),(1007,103364563009564),(1009,9187325324954447413396),(1010,217894373905014531829954412552),(1011,17114644673),(1015,8117297056945496178820),(1019,794834578965090018102801408048),(1020,1139514622123343916),(1028,127556839186595),(1029,76473708499944104191565944),(1032,111229993524735998929010736),(1035,120959433859220),(1036,1062977068563013801),(1056,842259452048605331),(1059,7895891067320796766232),(1072,8117414155484147122321),(1075,119860458913820),(1089,1148521271623344298),(1092,119860459012136),(1095,1035937876733206633),(1105,130306222432404),(1108,119860459044908),(1111,8486367059600433004593),(1120,986391134744920196),(1123,119860459110452),(1126,2843689419944662389850392740593764683697463321),(1131,792320314347832162432544219161),(1134,1148520721598988442),(1137,119860459126838),(1145,837758600931737658),(1146,16980222140),(1148,16711999689),(1149,16980336828),(1151,911162558709727160407928733737),(1153,16711753881),(1157,1008916277895307353),(1160,119860459208768),(1163,77077839386373590229467290),(1169,963880281621602393),(1171,1144024266716422233),(1173,58035376132523314199543872),(1175,1008923974476701785),(1177,67705823328126532246773849),(1179,64683508779089959310008409),(1181,14765744282),(1183,554626153516774707917492453380),(1187,1013430876867461298),(1195,14631403632),(1197,136354073247864),(1201,1139516820744904867),(1207,569520125813280629222543794201),(1222,1116998272919068729),(1223,1116991667996926007),(1224,792320314938127972791786840109),(1225,138550679355445),(1226,120960776290505),(1227,8117531278209301880921),(1228,963853891261964377),(1229,1008923977697927257),(1230,871548477452536439868466921501),(1231,13208377720715449131055),(1232,1121515067961417897),(1233,9187523502575679078440),(1234,3416373),(1235,846777897163571357),(1236,139104060186805),(1237,16980476129),(1238,2150158270771006118228631549427716),(1239,631425892895660308791559667894),(1240,77076068507949713904205980),(1241,93699684065950233707085879),(1242,1693439229918904348),(1243,3383607),(1244,2629943),(1245,255035295425023585710525194272),(1246,3383655),(1247,136904768397481),(1248,124259512311955),(1249,136904768413877),(1250,16711614617),(1251,16711606425),(1252,3416445),(1253,3121473),(1254,14430027926),(1255,3763523139640452431888),(1256,846776247694688413),(1257,120960775823507),(1258,17114341559),(1259,1121499123700572329),(1260,13208364209916567019561),(1261,16979435581),(1262,16711590057),(1263,15168397490),(1264,3449175),(1265,139104060145821),(1266,14429905049),(1267,120960776290509),(1268,797232802361991302),(1269,792320313167218020418461081625),(1270,100065961246871),(1271,732894659211671279963491057700),(1272,3088743),(1273,130857387237542),(1274,15168061587),(1275,3449209),(1276,1121500773102297238),(1277,316932297389270080358034178070),(1278,103366442524819),(1279,118761685827734),(1280,2596457946921811353640012016230425),(1281,136904768397465),(1282,31133049917339089525587993),(1283,18777313062001057206856292859377983520),(1284,16711999672),(1285,136904701427878),(1286,139103322169492),(1287,7969822201690771849350),(1288,2089023),(1289,16980082845),(1290,136903627784390),(1291,11584834534455804026925),(1292,1013428677508309140),(1293,111528129518699375898263584),(1294,14094319779),(1296,316932297389292600005908234262),(1297,2596363850481581705682712344657945),(1298,20771155043292078894044525664435175449),(1299,127557913174180),(1300,16711999704),(1301,64684320575458385446764690),(1302,138554371711148),(1303,2150158270771006118235229424582662),(1304,17047437516),(1305,93997229354213564211183636),(1307,1148524020670529670),(1308,869297544567750809),(1309,139102785077397),(1310,16711868600),(1311,127556503503011),(1312,2548009),(1313,130307765977266),(1314,31132238197548901095252000),(1315,136903694680233),(1316,136903694655657),(1317,136903694655641),(1318,136903694672053),(1319,905323042246541465),(1320,833265447134494760),(1321,139102986444981),(1322,136902688047257),(1323,801725406134829203),(1324,8375794694746056736900),(1325,1062977070173978825),(1326,1121523864054464665),(1327,810714460427444276),(1328,139102986404013),(1329,139102986346669),(1330,497712046641380184698345660552),(1331,9187302806956310544518),(1332,16980082861),(1333,136904701313193),(1334,139102986444973),(1335,869298094323474579),(1336,846777897163366547),(1337,815249399424925843),(1339,36574175403855696391118880),(1340,139104060186797),(1341,16980123821),(1342,837764099160416317),(1343,120960977666196),(1344,17114341563),(1345,103366442524835),(1346,846777897163497635),(1348,14765711561),(1349,139102919360660),(1350,1582191373794443236556237485244420),(1351,828762948092846230),(1352,65288783485265699161686164),(1353,869295345141883030),(1354,140203706032311),(1355,127558517072036),(1356,136904768561336),(1357,855785096552300691),(1358,118760410349715),(1359,113945981157928634247675936),(1360,8523368657784919367830),(1361,810718859547385908),(1362,316949224232393642728898199577),(1363,828761849185247380),(1364,1139511323186798761),(1365,8523220013704623046792),(1366,139103792062669),(1367,626472620068435594633603653752),(1368,139103724478633),(1369,1139538264241643693),(1370,6936791021115491508372),(1371,1139510223138218132),(1372,129757943226564),(1373,56826413405900393277423750),(1374,846779546229489727),(1375,1135006073687121981),(1376,57430728741759516167766150),(1377,119860459159610),(1378,837764093053476917),(1379,123153960345665),(1380,16980123805),(1381,828762948696719423),(1382,702632468490493980),(1383,139102986346653),(1384,756675664287375400),(1385,1135044006637437024),(1386,1148520721666203798),(1387,139102986395805),(1388,16980074653),(1389,299615645498825792032363225113),(1390,139102650605721),(1391,1040434329870999715),(1392,74225692909633),(1393,5030493195932348730587519055364216),(1394,1148522920890466438),(1395,1135009372222005309),(1396,2596309379608474481973849087016980),(1397,129757942816931),(1398,129757943185609),(1399,855787295844180131),(1400,2596309378097206504466524886245396),(1401,756688304644497463),(1402,1744450650320982405170890815881220),(1403,693275741144415474181533311001),(1404,129757875609763),(1405,120960977666244),(1406,75264155644162703279702184),(1407,127558516809861),(1408,869299193029795985),(1409,15168364722),(1410,15503794340),(1411,732891635790277066021579030536),(1412,170436516577287),(1413,8523224521153615020178),(1414,11437445230550160171049),(1415,8523364146486831284386),(1416,113643749955250746483474457),(1417,7932928714643804045465),(1418,812122821504678280811744927752),(1419,13872496532315708071977),(1420,2629913),(1421,1044959371854119045),(1422,3088665),(1423,2596448042192239065448278172811284),(1424,12483649703),(1425,11437247068867953811497),(1426,71334187369106840803901597),(1427,732891937394506636878170759173),(1428,13758734499),(1429,855785096552456355),(1430,1062976520820433060),(1431,869295895300423853),(1432,16711876809),(1433,136903627563161),(1434,7932955736791659724953),(1435,16711590041),(1436,7969961814379738636420),(1437,17281748935912820717339926705188552712),(1438,2292130184724847454198364400459796),(1439,732891937394538162075562434568),(1440,113643491664804918537494584),(1441,139646634762305),(1442,792320313167227029267520135193),(1443,968375087236694163),(1444,871543943390394556651951104032),(1445,2695489),(1446,93997819650032720083730440),(1447,846776247694762132),(1448,869298094323679401),(1449,21269757464107774800830190233114116104),(1450,136904768495797),(1451,2596448042192239105996070062522400),(1452,2454429082889721525773491677560861),(1453,8523251547150365376681),(1454,2454451367926048846944040179204121),(1455,71334187369105191335133341),(1456,136904701575369),(1457,11843273600171770306601),(1458,846777897163571353),(1459,9334921797192333541529),(1460,16711491737),(1461,16711688345),(1462,1121498019557539892),(1463,871548477452536442067221741593),(1464,871548476862218111511825719321),(1465,11437373172956122243097),(1466,7896035226495780937880),(1467,11843201542577732378649),(1468,215421214094099937019488895001),(1469,7121271974300132548756),(1470,7969876246536708718740),(1471,17047126137),(1472,8302007710206223745181),(1473,7969898766733868695686),(1474,17047715961),(1475,57430876315714855898464410),(1476,812120101421584147896101642248),(1477,1013420430231576724),(1478,16980336794),(1479,65893393987040003075834002),(1480,21269432945554116374103402128552935432),(1481,17047126141),(1482,17047715893),(1483,842272647731773588),(1484,316932297389292599456018251808),(1485,17047683197),(1486,7121289988698977632404),(1487,74961665948353913049776276),(1488,626472621544260698817818722452),(1489,89464679944441726964629529),(1490,1481735960357691462),(1491,127007687327907),(1492,1540314091594899526),(1493,693273021577830176428195479560),(1494,66497856833785376866992273),(1495,12618009845614873600070),(1496,138550545711225),(1497,93699720981945933902577719),(1498,17114292407),(1499,837765198806908986),(1500,8523251546599669833878),(1501,130857454854342),(1502,911162558709718157058575507504),(1503,62870636635070971071570060),(1504,1148522920622030982),(1505,1148518520494489624),(1506,819747499278802997),(1507,995415928669397190),(1508,1144024264635981929),(1509,1139532212296941592),(1510,129757942677573),(1511,1396198901371297830),(1512,869298093987987519),(1513,819738703185780789),(1514,463042169349179571497212215443),(1515,3023145),(1516,55616823422429918951276677),(1517,7121271975399778336903),(1518,106115691372688),(1519,1556592),(1520,12751929368),(1521,139646634795129),(1522,104465887019143),(1523,106115154411564),(1524,6789181034780523896965),(1525,8338910213799234797731),(1526,4381530368342877960579801465110664),(1527,9408708773487305949344),(1528,810742501396193341),(1529,89767464981835224367890480),(1530,911162558709718157057434427433),(1531,1932092624492609558),(1533,136903694753973),(1534,139104126631980),(1536,11438129791437415833625),(1537,12080111668),(1538,99136086609449551411879961),(1539,1040424433796554898),(1540,16711868617),(1541,111229919737759704090804272),(1542,869298635421351964),(1543,2292174757820739162940200003551238),(1544,846777897163399315),(1545,139102986281117),(1546,6789217068525546537093),(1547,9297974263098257735804),(1548,846777897163530403),(1549,1134975280180764713),(1550,97020134343202075430125576),(1551,631424380114766017761133469757),(1552,2695465),(1553,136904768495799),(1554,1139541012483833908),(1555,3122224120148755144278218918196238449356472324),(1556,732894658104826098746225098777),(1557,693275741697817789794676277265),(1558,21269940112270350409158223820442959880),(1559,99139259480963673854910532),(1560,2089135),(1561,1148544360092328098),(1562,1144041864204927174),(1563,139653480636617),(1564,1121499673590669476),(1565,139104060407869),(1566,1044959371854258309),(1567,136905037242532),(1568,9187343342102675169341),(1569,217903743633599932210637602824),(1570,1008892082800304153),(1571,2089071),(1572,64684320575458385446764693),(1573,573066081850892548735194810884646171254792),(1574,9297888682611179692156),(1575,6003873039194735423450923040841753),(1576,76471679362600695548346502),(1577,616552477171720317420596076678),(1578,129757875904713),(1579,136352395354232),(1580,16711950537),(1581,693275137234948523123475161108),(1582,6936804533563640979589),(1583,136903694557337),(1584,139654957080794),(1585,792320313167218022068265541673),(1586,89467041267289802433413156),(1587,12987084341976047935520),(1588,801729803912790148),(1589,1819515279467397166),(1590,1139514621720625180),(1591,13577380161131920351280),(1592,614076294861681134167680811156),(1593,869298094457921684),(1594,1139514621720789020),(1595,89464347826477860678582277),(1596,792320314347832162433282539549),(1597,89466672607154294797762601),(1598,9408663734191960432790),(1599,2892057),(1600,869298094457921700),(1601,864785694038827049),(1602,2892105),(1603,69521352181640139065704600),(1604,139104127500400),(1605,1139541012483276844),(1606,693273020434064475570141560849),(1607,732891937394493123879929782280),(1608,792320314347832162433349648409),(1609,138553096503420),(1610,9408708773487305965718),(1611,11437247068867953680409),(1612,89464347826477860678557704),(1613,129755526758563),(1614,119686534126683053747281926),(1615,732891937394538163725098360867),(1616,540417582215828345356596821566431277760518),(1617,3772827801924709484113824456089625),(1618,124259512541362),(1619,53172608821835005998837569461376229401),(1620,98967321780264),(1621,13577380161132188991567),(1622,99517815881782),(1623,12987084341976316444751),(1624,1116991674909138969),(1625,693275741697817797491660365832),(1627,386269332112014665571836854288),(1628,124259512262803),(1629,1116992225403764856),(1630,864791187838803993),(1631,828761849185116293),(1632,1121496924677243028),(1633,815246651317002387),(1634,69822845609129569969963154),(1635,6678496064539347533868),(1636,846777897163325484),(1637,15101288602),(1638,990912328639078547),(1639,138555109572728),(1640,1612420065218322502),(1641,77078208348275562740187270),(1642,16980025501),(1643,1044953874295980180),(1644,887309743919513732),(1645,9150476873897981190217),(1646,824258248752439446),(1647,1135044010932404264),(1648,5679609544106949836128818615754772),(1649,3023169),(1650,136903694753975),(1651,16711868614),(1652,11544125607),(1653,97021019899522999416127536),(1654,1135009372758876221),(1655,792320314347832162433349648415),(1656,8523368650086391382150),(1657,1116961435118215229),(1658,1265559879641776150),(1659,2454429082889684632285344258457629),(1660,945866435820986516),(1661,9335043408676393361556),(1662,2454429082889168123451280391012381),(1663,96721112518173455911616544),(1664,16980385980),(1665,869298094323605652),(1666,126939609415521811590152224),(1667,1612428861311344710),(1668,16711614633),(1669,1616840650576674838),(1670,316943782295268410074354491424),(1671,9187541525775114338453),(1672,693275741660924309344107044884),(1673,115462211051653),(1674,120960776036500),(1675,16712007833),(1676,16711950520),(1677,139102919524500),(1678,255041944922841808748360679444),(1679,124259378020501),(1680,7896030721796641939608),(1681,7969939296929612742789),(1683,120960776331460),(1684,106691540900119108827791428),(1687,732891937394529156525843619848),(1688,279803768797938281252567457817),(1689,118761350266901),(1690,871548477452536443167740338208),(1691,36574175403855696256901152),(1692,792320315380849830560816013353),(1693,905324691983769733),(1694,7969822201691375870086),(1695,1589822351414583366),(1696,812122821726039217393512292360),(1697,139104865452152),(1698,9187379368149975875736),(1699,136902688047273),(1700,70125667436419622907355270),(1701,136904701305001),(1702,16711606441),(1704,316941969976585270539126964294),(1705,12138380987250208456726),(1706,792320314347832161333569462289),(1707,1139529466135158937),(1708,2109524120271635943892842774183944),(1709,1013428677508505757),(1710,99517815881786),(1711,17114062999),(1712,77078208492409444191617176),(1713,1144017671593205913),(1714,106690950460167170545598472),(1715,16711876777),(1716,9187316311155169304637),(1717,792319407653467450361688490009),(1718,136903963369620),(1719,136903627546793),(1720,136904768676024),(1721,65288746528717261757423752),(1722,7416419880578258722952),(1723,815249400700108957),(1724,5030488246590375301226297874907284),(1725,981896881436541108),(1726,31133049917339089525612569),(1727,120960977117331),(1728,693275741144415467583859531796),(1729,1139547061073166456),(1730,792320314938127972792055275561),(1731,96718677764131257546350633),(1732,138547122937921),(1733,109413689352324),(1734,864791196094234681),(1735,864791195288018997),(1736,864783497632882741),(1737,534847829968333896031388483717),(1738,631388108060118584682044719126),(1739,693273021061321341265286209541),(1740,990902432094724249),(1741,84628386370172851560062996),(1743,58035080899032148666163225),(1744,9371774751293301825689),(1745,7084364974254185283648),(1746,7084364974254520827968),(1747,8264961099116549971993),(1748,9187343339902711832601),(1749,66498890018099885557989508),(1751,1139515171880214682),(1752,1144013822497169554),(1753,9371792767341615718565),(1754,8560118009301033877637),(1755,3800421132487614603289),(1756,8560118007651766509701),(1757,616563962114513023103157510208),(1758,828761849185075237),(1759,9408668240540568248489),(1760,77076917049169904617586839),(1762,1044934631366098998),(1763,7084252354570109820987),(1764,101167352135815),(1765,7785341243557791547526),(1766,7785354760954011877510),(1767,140204444033081),(1768,56825417187140972093513861),(1769,17114800344),(1770,140203370545351),(1771,309519165960682791220285775897),(1772,104465954168967),(1773,1148544361367527598),(1774,17114644654),(1775,77076142290422958602297478),(1776,828762948696850591),(1777,812120101421584147895967424520),(1778,842272647731642501),(1779,74961518360891072435167352),(1780,819754099502686233),(1781,1116992775226073113),(1782,118761685827763),(1783,6641557535996735799348),(1784,842274297670394025),(1785,7121204404911619604625),(1786,16980476123),(1787,127006881947814),(1789,1139532216390811700),(1790,1116981778567045240),(1791,127006882062505),(1792,1116993324915392632),(1793,1860035030454681622),(1794,15237474524030059487254),(1795,4415983132008337702685806902937016710415499270),(1796,15101305047),(1797,14020592919508079575100),(1798,732897075956465328004574511129),(1799,221503636490463051304178511962529654795622759914405894),(1800,114852565058374337016070204),(1801,118761350307988),(1802,941344691298836612),(1803,900812295256481924),(1804,136905037152457),(1805,66499000599488434212601996),(1806,990907379897245853),(1808,56826413392396192471875724),(1809,7379517314305567694857),(1810,846776247694680212),(1811,100617462063261),(1812,120958292754565),(1813,9408708775686597656746),(1814,136903963328713),(1815,139103053463606),(1816,846779546632364180),(1817,1139510223473844372),(1818,136904701288617),(1819,7084364964907732607040),(1820,38688024543114886778167321),(1822,1135044007376003168),(1823,138551350526005),(1824,130306759041187),(1825,99517413482653),(1826,16913465397),(1827,1008898681950707761),(1828,1144024264098979921),(1829,810740296265924657),(1830,105565196886080),(1831,16643915829),(1832,139650862686333),(1833,17047683125),(1834,1860078459486142519),(1835,130870057148278909912268808),(1836,60450423515322563741163545),(1837,84628054283738580041015316),(1838,1121499673456353443),(1839,136904768544952),(1840,9187347846801680384164),(1841,90673421260580225223573545),(1842,26296534919090384597655577),(1843,1121499673590669460),(1844,11437233557518174822419),(1845,11437445230550093045801),(1846,869294245496037524),(1847,123616244075262640916799494),(1848,792319407653467450360950235161),(1849,102816485318804),(1850,15101255878),(1852,792320314347832160783813763101),(1853,846777347407552660),(1854,93089501971846010809688084),(1855,6789226075724599992467),(1856,824258248618221716),(1857,21269940117222110271084279698156814368),(1858,257508455162160218573373620232),(1859,869294244891959449),(1860,27417923819004332722244637584863264776),(1861,1139547608077148329),(1862,846779546632364189),(1863,116009349464196),(1864,116010624786566),(1865,7785354760953944768552),(1866,1139511323186667673),(1867,58337681405931764137042073),(1868,139103321989301),(1869,792320315381066004991190474777),(1870,792319408243763261820174270505),(1871,1121523864054300820),(1872,6936804533563372544133),(1873,11437526309087750840345),(1874,96718234970215894344990737),(1875,16979959965),(1876,812122821726079750340384202820),(1877,139102986395821),(1878,16980074669),(1879,792320315233275876871829381168),(1880,139102986395829),(1881,792320315233275876321805074477),(1882,96718530190178667668627501),(1884,16980353052),(1885,138553297174556),(1886,1117014211945234460),(1887,1139541012214628396),(1888,120960776216724),(1889,136903963254932),(1891,130300450308140),(1892,1139547059596632184),(1893,139654956810397),(1894,139104865722488),(1895,120960776290437),(1896,139101375668387),(1900,58493130974839546505876635378340069406),(1901,1139538813595091092),(1903,846777347407683732),(1904,119861130395734),(1905,111527244034444843116969992),(1906,1044959372927885475),(1907,990907379964158099),(1908,139103053545536),(1909,792315780876008606474164371481),(1910,792315780876008606474164346905),(1911,792319407653467451461468618784),(1914,127006747762857),(1915,127557107556516),(1916,109959283810345),(1917,129757540286501),(1918,124258908332215),(1919,119860459274312),(1920,990910678767403141),(1921,900812292571865128),(1922,139100838797469),(1923,17047724253),(1924,17047724220),(1925,9187325324954447282220),(1926,2072781),(1927,981896882174345348),(1928,990911779286171849),(1929,1786053),(1930,70126036204649217979891844),(1931,123159933714528),(1932,120960910557399),(1933,1008923977697665049),(1934,124259243802771),(1935,139102919295133),(1936,9334908288042517373082),(1937,1139513522411446309),(1938,14832345235),(1939,55616823408919120069165201),(1940,14832074780),(1941,127005875396777),(1942,1148520721598955670),(1943,16980353120),(1944,127007687368873),(1945,56221692169610204904169533),(1946,136348099911745),(1947,129660541032845124865015828),(1948,136904835653801),(1949,15503532165),(1950,111225344864155832655814697),(1951,106692426240240859199438880),(1952,1728709),(1953,9408663734191557648528),(1954,89070643503128),(1955,118211594100886),(1956,5030493192607359946244923663122552),(1957,16980476000),(1958,792320314938127971692275228719),(1959,119860458881048),(1960,1117023014346489900),(1961,9150346259616471482488),(1962,1116985627394588792),(1963,9150557945841522245718),(1965,99139628415845147576139784),(1966,869290396399902854),(1967,129757540098181),(1968,9150431837907345285240),(1969,99139628415845147576156228),(1970,138547123134529),(1971,139100838297644),(1972,1044959369370968197),(1973,1139532216390582296),(1974,815249399961788550),(1975,121508115750964),(1976,9371761236095836373138),(1977,9187343339895195615257),(1978,1020101281576342133014721396765),(1979,1121523313090568345),(1980,9150400301163202388088),(1981,4056954869442607325415189937070228),(1982,10219793473103403728900),(1983,837768498280669245),(1984,810740300024127545),(1985,2596448044912322200130085485740073),(1986,2454429082889721525771291916050461),(1987,99516876472360),(1988,16912908409),(1989,9297987773347518365817),(1990,124258908332213),(1991,139103858819237),(1992,7379400247656378327068),(1993,8486403079599613861916),(1994,792320315233275876870889742368),(1995,8264956589474239889504),(1996,55617340003333672759754888),(1997,55616971036922052972101768),(1998,99517749076121),(1999,1116992774420832313),(2000,815244452360765552),(2001,65289927187904619238072468),(2002,1139513522411446436),(2003,93089686439286747905204244),(2004,851283146057941036),(2005,38688024583650032807649300),(2006,136903694672025),(2007,55617081717386495296479377),(2008,1139538813326172308),(2009,1116981778298609784),(2010,7969822186296669536391),(2011,972888033719558297),(2012,7969817698090406273160),(2013,113945095817803035383988232),(2014,100617462030489),(2015,402938189067800922036604726386664038072329),(2016,1116992224464355448),(2017,16711950505),(2018,13208413752811002978345),(2019,1139514620110077996),(2020,136904634458312),(2021,100059920670745),(2022,96718677692073663508447261),(2023,124258908332195),(2024,6715430087282637553718),(2025,1121523314097201315),(2026,74960190033167836387508344),(2027,76169115852785214340735037),(2028,127006747730084),(2029,554653963902589310454398484576),(2030,828761848245592211),(2031,554653963902589314302353752160),(2032,89464680079549716725309476),(2033,102816686710957),(2034,139654688604232),(2035,1116976274834137129),(2036,1121496374115565622),(2037,54709981492775205646696476),(2038,94569476931743),(2039,1116991674909204537),(2040,99516876472432),(2041,815240603197677592),(2042,76472896861219259547877522),(2043,9150449851755226136633),(2044,995397782834741403),(2045,544750141209241382111973376052),(2046,529892742276383488166712385561),(2047,129661131472793214655168520),(2048,1139541012483768364),(2049,1116992224263053432),(2050,792320314938127972791786610705),(2051,792320313167218020417991319569),(2052,61151303012679763385051158056427454480),(2053,732897077432204853901338656776),(2054,9150341748867803717656),(2055,539798683541831706846969430162),(2056,139102986403949),(2057,981896880899375238),(2058,842272647731814548),(2059,74960300713635025544118300),(2060,1148516865388519449),(2061,1139529465330049181),(2062,517290346771709560203318530740648017362992),(2063,120960775823493),(2064,7969898756287367422086),(2065,846777897163456669),(2066,828761848849703069),(2067,1008905833206161504),(2068,99516675170416),(2069,950359038250811432),(2070,8117540285411308576902),(2071,2596405950115504683263244881887240),(2072,8117540285412583686278),(2073,76169263440255200909238396),(2074,21269757464107774800816679434232004616),(2075,8117414157133615825029),(2076,846776247694557317),(2077,8264956594970522845280),(2078,102816485245085),(2079,1139532215451287604),(2080,1785000614852978234564148384178184),(2081,569517102317941753621516615705),(2082,1139511872942653597),(2083,14622725036875598029631430935873486856),(2084,1139530015287214261),(2087,756640474814849064),(2088,8523418200130002002054),(2089,1121506821422776472),(2090,1022416633162014854),(2091,16980082784),(2092,7969898762885376843910),(2093,1139540462862295221),(2095,846776247694631045),(2096,408558903055024171581301923865),(2097,14631403698),(2098,16980025517),(2099,16040902827),(2100,139102852186290),(2101,1139530565110104116),(2102,9297978736455878959163),(2103,8264979114614571147327),(2104,74961997863638202978803864),(2105,1116961435118575661),(2106,100617461751848),(2107,559605119375428575655932231843),(2108,9408681751889541742758),(2109,123153960378433),(2111,7084410014100092207265),(2112,12080586864),(2113,2810185206963395002235929020310858184297488404),(2114,221502997050022458877900482694169319042982900651851780),(2115,111528129518700475678392368),(2118,136901546606688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x167437087990b65 0x6ec2b68d351692 0x192c52d43218da6 0x196c190894b1bce) (w 0x1eb410386510caa 0x7944b98eed0ed2 0x594230811f1302 0x173c353893512b2)) (q (w 0x27440588d107da 0x27603788931166 0x79611180f31981 0x81e0378d4d0139) (w 0x56446e842710c1 0xc8629285451e26 0xba4776862919d5 0x1a5443c44278a1e))) (q (q (w 0x196e2c48a4d0b67 0x3a4c34785fb0a89 0xe4c18480f30676 0x1aa42d3869510f2) (w 0x223477687631392 0xfd444886c90cb6 0x1b8432c88908dc3 0x2740378207112a)) (q (w 0xa3413f8320840f 0x37c061800b0132 0x1dcc18a8dbf0a4a 0x79424d8d7116ea) (w 0x27443b839d0c92 0x81c08f846100de 0x1ba42fe853e83cb 0x1fdc77642078b12)))) (q (q (q (w 0x2214103888d0da6 0x222417485231c5a 0x1ab43288f0d1122 0x353443b85cf04ff) (w 0x7945da8cd51efe 0x4162037c06f013a 0x7ac14c409d8b0e 0x31c0b586fd0db6)) (q (w 0x2e4409481110092 0x1d8c39b8761136e 0xfcc23687650e2a 0x251c4b441e5835e) (w 0x2744a581e50ace 0x10e421881a10616 0x25cc14d8347086e 0x272435485a70b62))) (q (q (w 0x11b43b08763136e 0x20944c086c905d2 0x23ac49a8959104e 0x41cc45983f3035e) (w 0x333c4598871130e 0x15dc4b2409d80de 0x40c0668d1c83d7 0x25e41d48967119e)) (q (w 0x190c846894919ce 0xa66474864d1e72 0x40a2190c6e912e1 0xc2c347833b0bde) (w 0x3974814833e8db7 0x268c51386db0856 0x1b6e18e83a90446 0x118436d8695119d))))) (q (q (q (q (w 0x260c04e864900de 0x1b867e1886a8db7 0xd1c21b843903c9 0x35c44b28f1b0206) (w 0x24b44a9881f0c92 0x26dc6a38d19128a 0x1d8c4e486a90ec2 0xfdc0d782e908da)) (q (w 0x38f41d486590d92 0x79468c88ac83cb 0x2b4c7f48e3d0752 0x2eec43641e58dc2) (w 0x189431486671cbe 0x218c28786870d06 0x1d9c1d487031a8e 0x19641748eed10ae))) (q (q (w 0x21cc42a869507ea 0x272c70847998da6 0x22ba3d3c6591dda 0x19e433b82310c2a) (w 0x35ac6a28223187e 0x1ec432889bd0ed6 0x15b45a48dd70f4a 0x47c1d48d47114a)) (q (w 0x16c43d381bb08c2 0x16c43d3829507ee 0x40c1a4467987ee 0x35c4118896b0fef) (w 0xea46a386491a8a 0x1d844db88ed023e 0x3382405c3f31dda 0x28b430648af8ada)))) (q (q (q (w 0x22bc4a68a89092e 0x19244b585770a42 0x33471c8d110402 0x1d9438a880b11a6) (w 0x23b41f982e91dda 0x1b4c3cc8679116a 0x27436d81e50376 0x39944b4409d80de)) (q (w 0x23ac23081a1135e 0xf1c35e41e58b82 0x1ac44d58d831996 0x79617481e50b82) (w 0x8f4140866b0581 0x1e743cd86dd0eb2 0x12407d85d9086e 0x4bc0948c5b0f46))) (q (q (w 0x1b4c2b68d3505d2 0x17b4643895a847b 0x12742508cbb0d1e 0x16ac11e80c5173e) (w 0x15b45a4899d0b4e 0x2564412811f1296 0x1b4c0d788eb126a 0x1eb43b287150ece)) (q (w 0xfcc4b98eed0ed2 0x79476485210a92 0xc2c111833c8503 0x2de406281a10812) (w 0x23ac14089691a22 0x1d9438a82e9035e 0xfcc0f289731dda 0x26742d5823c8503)))))) (q (q (q (q (q (w 0x1b4c0d7856d1692 0x34443b487ad0ece 0xfcc77687650e2a 0x8f4764894a847b) (w 0x23440668d1112d2 0x3bb43b287150502 0xfcc4c081e512e6 0x24d445988eb10e2)) (q (w 0x274037882512b2 0x1d4437f8d0683cb 0x259c50884a516e6 0x189432685771292) (w 0x38d44df86a112f2 0x339a140c8e90752 0x284415942c19e72 0x3341e3c55d0567))) (q (q (w 0x6bc14c83208bb3 0x3340d782b28533 0x233c4b38f1b0643 0x259a335c5db0c9a) (w 0x1a742ae88cf0642 0x23a43de82990cd6 0x794037886f0502 0x68453e8b788cd7)) (q (w 0xea482486a08cf3 0x1b6c5f88d948db7 0x1ef443481030cf2 0x1b8417481bb0da6) (w 0x794037885510b2 0x259236dc66b013a 0x163459846e19f86 0x1b8411e89430eb3)))) (q (q (q (w 0x206c4a88929019a 0x334159423d9192 0x6bc2ae85891196 0x1ab450880ee8dc3) (w 0x2d2435c85a70cce 0x1da446187ad0a1e 0x1b843698eed0642 0x8f46b3855d0b1a)) (q (w 0x2292077c1af05d2 0x15742b3869d0c9a 0x22ac44c80cd0566 0x3be3de81af01de) (w 0x3bc44d8e2f1199 0x19ac36d89dd17e2 0x276037809d03ca 0x1ba42c486252039))) (q (q (w 0x1c0c35485b1111a 0x329c3b187671392 0x224417486c90cb2 0x214c43b83f31126) (w 0x1ae2077c06f013a 0x796369850f1022 0x1c0c0f28c091109 0xf444468eed0ece)) (q (w 0x1a74448862505d2 0x8f61f9811f0aee 0xc2c35885b920d1 0x176435043218812) (w 0x19e419083b510f2 0x8f4445889105d2 0x21dc0d780ef112a 0x274449887b10a6))))) (q (q (q (q (w 0x2760378461023e 0x454077c0ad03bd 0x15cc2f285550bce 0x1aa42d385b112e6) (w 0x196423687631392 0x47c4c082e90d92 0x6bc45983f308c2 0x4564c3852110e2)) (q (w 0xe3c6df84951bb9 0x377211ec3091126 0x1484347882720a2 0xc241c78dbf1d9a) (w 0x18a4798897a87a3 0xf442ba894b03ca 0x25cc77687670e06 0x21c41f9811f047a))) (q (q (w 0x4544c082e90a42 0x22cc037809d1126 0x252c7668994847b 0x7921e8c521115e) (w 0xf442ba894b0c52 0x1c543818f3112f6 0x25cc77687650ece 0x8f4468817d019a)) (q (w 0xfcc08f898105d2 0x148443881af1166 0x1bc04e8893022a 0x1aec05f8916822b) (w 0x3484215845115aa 0x47c6678f61071e 0x1bc449809d08c2 0x3db4553417d822a)))) (q (q (q (w 0x47c184838f1a42 0x26c435e423d904e 0x5f411e8d4307a3 0x2740378893022a) (w 0xfcc2d887a6822b 0x4546a6809c82fb 0x5f432d888c847b 0x214c08a809d1122)) (q (w 0x27611e887700de 0x7c40fe8d1f1981 0xc241c9800f1456 0x3c342dc888882fb) (w 0x21dc42983f304fe 0x1bc11e809d112a 0xb3465d406f822a 0x21c480b841d1aee))) (q (q (w 0x126a04ec21b0526 0x35dc8118cbb04da 0x86c438809d083a 0x45614d8d94813b) (w 0xc2c5cb82ab1ed9 0x3f3416b84310342 0x2d243d8876b1ad6 0x209c6eb856d0ca2)) (q (w 0x16c40d7811f183e 0x192c3458a96847b 0x252c2ba905904db 0x6bc08a8973047a) (w 0x307c10d8827013a 0x23ac4c08f35023e 0x3c4c3054115930e 0x9fe34a88d0847b))))))) (q (q (q (q (q (q (w 0x261c449806f022a 0x2e5c5778f6c822b 0x10c40d084050616 0x6bc510829b885e) (w 0x25a40818827013a 0x307c10d8f3511d6 0x261a04ec11f130e 0x27466742cd8d2a)) (q (w 0x276449806f022a 0x4567868df51af5 0x350c206841f0cbe 0x119a04ec06f013a) (w 0x49c38a87651e6a 0x3e42178f9b008a 0x9145478b2b1bc2 0x3d407081af0f6a))) (q (q (w 0x107419d8871018a 0xc241c7821b183e 0x25ca24ac11f1ec2 0x15cc2f345d98ac6) (w 0x261c24a827e8c9b 0x2760378893013a 0x197c13fcecd0d59 0x288204ec06f013a)) (q (w 0x26e45a244958862 0x124c831465b96e6 0x102c26c8dee8927 0x27a4154466b8562) (w 0x1ec7108185079a 0x5cc3f78ffb043a 0x102c26c866b1ede 0x40920b9c8030562)))) (q (q (q (w 0x6ec512466b8752 0x22e446588c90862 0x3714687833a8cf3 0x23a446f8dd70ca2) (w 0x16c45a446db90b2 0x3f0c4ee86788f33 0x1e6e0d08d690f7a 0xf7484182c11ae1)) (q (w 0xa6c0d0887312ea 0x86c4eb866b1a32 0x20ac47688d30752 0x6ec2b182c48537) (w 0x3f0c46542c18206 0x22e43de88c90582 0x10bc04e806f13ae 0x1bc14d86bd0f36))) (q (q (w 0x3dbc430429b813a 0x1e52160c40b0796 0xb04154821d1082 0x2b9408d82fd00f2) (w 0xac4205817308aa 0x2ddc7e641739006 0x1af42178fc31196 0x1ef4464817310ae)) (q (w 0x47c4eb88b911a6 0xa6c062809d00de 0x41bc511896482e7 0x192436d42c191ce) (w 0x59c5a442c58752 0xf0443489671286 0x26dc39a87ad16e6 0x10c423387610ed2))))) (q (q (q (q (w 0x311483d82c1058a 0x1b4c32d41679e36 0x25d4439896b0862 0x351c0b388ed1306) (w 0x86c3358fd71a32 0x19e20b3c0c50752 0x59c4698ced1f86 0xa6c0b981a10f7a)) (q (w 0x2746a6809d00de 0x126c2458f1482cf 0x1ef404e4173843e 0xb0634a87c88537) (w 0x148c83142c581be 0xb1607882c48cb7 0x19ae03d84a10065 0x386a33ccd670139))) (q (q (w 0xbc408846db8b76 0x102c18c852a8223 0x61c04b80988a57 0x127c2e68059102e) (w 0x87403d8e210006 0x1ec36d80090816 0x1624162852b0582 0x47c158840b0cf2)) (q (w 0x59c04e806f08c2 0x25f40818d1c812f 0xb0634a896b129a 0x41450281110481) (w 0x3e4c431886d0206 0x1fd4432886910de 0x33406780c910be 0x311423083fb0582)))) (q (q (q (w 0x128446041059e36 0x188478989df0082 0x4463248ef50bda 0xc7443586e103d5) (w 0x362408242418b12 0x2742c685890482 0x163405389930222 0x27403780970cf2)) (q (w 0x27204bc29b02ce 0x1bc44b541059f86 0x10c434a898312ea 0x68439f81051326) (w 0x59c230829b012e 0x37c45ad8dda812f 0x25c1ce831108a2 0x17dc1564105813a))) (q (q (w 0x2642a282fd00f2 0x2c84124868f0b76 0x289c18a80c30022 0x126c523817300ce) (w 0x351c10f86491dee 0x37c0b940c3873a 0x20ac08f86490186 0xc5457f84de8187)) (q (w 0xbf437b41118d16 0x4441ad842f1782 0x87c3248ef71926 0x25d44c186d31056) (w 0x347407c839d1a32 0x352c439897d019a 0x25ac4a681bb0186 0x2dd478d869512ea)))))) (q (q (q (q (q (w 0x351c082873f0536 0x59c04b839d1a32 0x2740378461023e 0xc2c82a8e72812f) (w 0x3db44ef900e8187 0x39cc061903d01c2 0x1bc18584050452 0x22542d980970ff6)) (q (w 0x194c14240c3812e 0x16c435483450cae 0x28a425741058d92 0x412088cd6118b2) (w 0x214c1df83c1029e 0x1d6c4db87351392 0x119c43c87610ec6 0x44444681bb0d2a))) (q (q (w 0xa4c08f88910d92 0xf7c440888700de 0x2742bb8549112a 0x68404b887b0862) (w 0x1a947e441058186 0x16cc2bb83930b02 0x41404e8097112a 0x2e048158a18820b)) (q (w 0x44607982930b12 0x2d120a7c1bb1ddd 0x2dcc4db876115a2 0x21ec21881051116) (w 0x25c44a80c30342 0xed4088885282cf 0x53c4468d1902ce 0x10c45b989b70ec2)))) (q (q (q (w 0x1bc230811f10f6 0x30c0d083df013a 0x25c082888b112a 0x390429a8c9a8187) (w 0x1dec2f789df0d1e 0x8a466080f501c2 0x25c04e806f0612 0x25c44a85b30186)) (q (w 0x27414088ce812f 0x30c55488ce8187 0xaca061c09700de 0x6bc082c0cd0ac6) (w 0x23a443789670532 0x30c6a68ea70f7a 0x30e04b806f013a 0x275c47a903f0d61))) (q (q (w 0x28ec3f14111881a 0xea410d841f0d42 0x1b4c20788ca82cf 0x2dcc4db8761168a) (w 0x1ef445c88c90862 0x3a9c0b3885708c2 0x44608881a11a9a 0x3ae479781051dc1)) (q (w 0x1ac462285b91c5e 0x3a9c2068d0111ea 0x5ce0818494820b 0x90604b865f00dd) (w 0x452140c5cb1af5 0x59c3de81050482 0x27404b80c30222 0x27604e8d4d00de))))) (q (q (q (q (w 0x30e7868df51111 0x27403780970cbe 0x17940ca80ee813b 0x15cc29085550c9a) (w 0x15cc2908d5b1c12 0x4162188ea281df 0x882088c6910139 0x2414203903d09b2)) (q (w 0x25f208ac42f0862 0x18cc313894d160a 0x26dc08a8b7282cf 0x1a640d787d110e6) (w 0x88c4c1816716ba 0x45604e896b0ad2 0x55c0c188611575 0x3cc2e1903d09e2))) (q (q (w 0x2b9c1f9830b10e6 0x47c077811507ae 0x23b445a882b08c2 0x3d9404e8f890222) (w 0x88c0b340ef813a 0x6ec7c4898316ba 0xf4c81e41158ade 0x2afc1f9830b10e6)) (q (w 0x25d408a83d715ce 0x2740778111116a 0x4460c5818c81df 0x456184838d06b1) (w 0x55e252862d0c2d 0xd620b3ca091865 0x58a0c5c1f103ea 0x418a0b1c5250a46)))) (q (q (q (w 0x1764426418d8b9a 0x20ca0f8c92f12d2 0x20f2110c389070e 0x886110887f0716) (w 0x121a120c1950231 0xa165828219045a 0x6362dd83090319 0x305214cc1bb1f29)) (q (w 0x372214dc309071e 0xc243da8c690726 0x2f9401881f68567 0x114481e8efd09b2) (w 0x3cc2a28309080e 0xb8c8274031831a 0xb0610c848883ef 0x1364018905f17ca))) (q (q (w 0xc242038451207a 0x23403680328063 0x1b20bdc16302f6 0x74e0c0803303a6) (w 0x5ec0e984f30011 0xc41c8838f1716 0x3cc184905f0a46 0x1a24250822d031a)) (q (w 0x418c279803282f7 0x12843048599098e 0x1284116854702f6 0x1484292852318d2) (w 0x63418480f30d12 0x12120bdc3910726 0x5ec2a284a11dce 0x20aa0bdc18d01e6)))))))) (q (q (q (q (q (q (q (w 0x41da0e9c17b0d22 0xc24162c457069e 0x8642f78e270062 0x33ea0e9c6bd03a6) (w 0x274407985d10cb6 0x63456743bf8842 0x17bc16286bc87a7 0x74c413817b0432)) (q (w 0x389c01883d30726 0x27d415d40318612 0x3cc19d82190bf6 0x5ee18480311b92) (w 0x15120e9c22d0581 0x37240c6817b1d22 0x3cc18480310676 0x5ee2188b0c8063))) (q (q (w 0x24520c6c6911129 0x3ed2160c8e706e2 0x2fb40a142c5807e 0x12563488826881f) (w 0x3e6a24dc691109d 0x170429f44c7848a 0x14ae2bb8d2689e3 0x1e822d9c58d0d41)) (q (w 0x176601680e10432 0x22f22fdc91d1c9a 0x15dc053464d8d26 0x196e77486b08ca7) (w 0x1e8461482171905 0x80407380df107a 0x1a4c48d4679805a 0x17ee32d85fa8dc3)))) (q (q (q (w 0x1a72378c5d90c99 0x17e434746f78a72 0x1bdc05d80bd0d5a 0x246c01687a10c92) (w 0x87c21645f98de2 0x37c2fd85d90bf2 0x17e6109802d0f42 0x10b434785330d59)) (q (w 0x17bc10b81f50bfe 0x39c2c887a10d3a 0x17ec2ec802d01b6 0x26ac46e8428885b) (w 0x2e448a8d19076a 0x3dc14e82a50e36 0x30a433c8c8310ba 0x1d1c3a287190dda))) (q (q (w 0x36443ac8323121a 0x246448f842d107a 0x22f401680c50402 0x21fc2fd83d70bb2) (w 0x3c3448840b98bf2 0x2e4370429d9bea 0x276205cc5d9117a 0x173c42e42a58e46)) (q (w 0x28242cf4429819a 0x227c6418c4e885b 0x17e602987128a67 0x2a9a2fdc6491031) (w 0x11b233cc309071e 0x19d2378c1b507e6 0x142218a3700ea 0x1d63348612800b))))) (q (q (q (q (w 0x31e2221c5b91ed5 0x110c35846138ed6 0x2bfc1098e8e8ceb 0x1bde2f68b05132a) (w 0x183c35e84531bb9 0xf3c83386ba8e27 0x1d6e3e281e48e8f 0x1aa23cdc60f0b3d)) (q (w 0x10b23d1c65907fa 0xcf2216c91f0756 0x3b6c34e47e387ae 0xc3c18687a09017) (w 0x36a465e887e9023 0x206e1868ab49033 0xc1a2fcc2090bf1 0x14b434743078c62))) (q (q (w 0x3642420c5ed1452 0x27840c848659b9e 0x52e2eb814b0aa2 0x1a020c8c0cd1a21) (w 0x82412e486d8cce 0x22be44f8c831113 0x17f43558afb1221 0x23346fa8910919b)) (q (w 0x196e34e8f0d0cb6 0x1862466c2ef04c1 0xd7246ec66d0472 0x225a48bc68d1752) (w 0x2744b689890f7a 0x24b668d90629253 0x4424284890a7d 0x251e3dd80130012)))) (q (q (q (w 0x161c4afc5231329 0x294c48f49658b82 0x161c28c894692f3 0x1a2478845198b82) (w 0x14664b2851892f7 0x1b3c34c87d30d0d 0x19744a3496585d2 0x1a34248892c92fb)) (q (w 0x39aa4c9c5410a8e 0x84c243499d9372 0x40843258fb715fe 0x12642488f0e9347) (w 0x4c405b80ca8923 0x8b412b860a8197 0x1b1c3d141318942 0x82c4d642578b62))) (q (q (w 0x29940a142038406 0xe6c087816d151e 0x2cb23d1c0630af2 0x191413a49ab8bda) (w 0x1484709464580c6 0xc3410889d0935b 0x14945f58488935f 0x191c74f49b18d12)) (q (w 0x27866e7809c93af 0x25f24f4c3af1a11 0x25f629f8c9b0a46 0x28662508a8b0011) (w 0x287e24b85cf1b31 0x3d0a510c07b206d 0xe6c08483151e4e 0x9147d78f429447)))))) (q (q (q (q (q (w 0x11b2512c39b0626 0x25fa51ac1b507de 0x16345fd459f8b3e 0x424168835a92ff) (w 0xb461c88309001e 0x26c629185351361 0x11fc23c84470a0d 0x299607a833e94b7)) (q (w 0x2c9a4d9c9b71365 0x19645fa4a7585ce 0x29ce1878a72950f 0x2aa62b680532081) (w 0x2ad624b858f1a91 0x2b3e29085790a81 0x3c82568c05b1b69 0x100c358415582aa))) (q (q (w 0x3bac58c8d9a8807 0xbb47754ad385da 0x2c661cc8c5295cf 0x3eda590c2ed1469) (w 0x4dc5494b2d8b1e 0x6d43cc41379eba 0x1b4c79f8b488f33 0x2dde6238f3c96b7)) (q (w 0x223e3128a5d111d 0x22444b38e5911d1 0x3e244684a5d9096 0x20ba5c5c6951703) (w 0x10401f8bb71e5a 0x201c04980910116 0x10c01f89cc905f 0x2e5e3618822939b)))) (q (q (q (w 0x33745cfc6951005 0x20ac4038041007e 0x28ac1848b9e976b 0x20ac4e688070082) (w 0x2e7a4e6c00b176a 0x20ac40389cd0726 0x372224ac82b092a 0x201c0018cad071a)) (q (w 0xfc1cc8bda871b 0x27543be49cd8082 0x201c00680030016 0x28ac57087a09457) (w 0x28ae00680030016 0x2b863e786cd1045 0x201c51589cd104d 0x1e843698822939b))) (q (q (w 0x34001800b139a 0x3c3429187ba939b 0x20842e086ad040e 0x12545158827139a) (w 0x191c5bb8812840f 0x81c6c287670e06 0x2c1598f331006 0x20bc1de8003001a)) (q (w 0xd7c21788270d3e 0x208c403803f0082 0x201c6a687fa939b 0x2c3d089cd104e) (w 0x20824e6c003001a 0x273641389cd1a32 0x2c3be85891ba5 0x3baa515c00d0006))))) (q (q (q (q (w 0x2e7e31b81e519c6 0x1d64411881305da 0x1f3c0068f450ff6 0xd8c1cf839d1456) (w 0x209c1598f33139a 0x1e8441783bd100e 0x34001800b0efa 0x1f6c2178612939b)) (q (w 0xf4c34c83610efe 0xfc1dd8933195a 0x125441788070082 0xc00587a1040e) (w 0xd8c4e68697001a 0x1a4c40146138bb6 0xfc5daccdd1457 0x208a5dbc8070082))) (q (q (w 0x9645db86130c6a 0x41d45154613939a 0x27344038613176f 0x2ede5db88068c27) (w 0xd843bf842f1689 0x3d141dd8cad07a6 0x20bc4038041007e 0x1f6c3b582590d2e)) (q (w 0x1e845db86390d32 0x1464409856506c6 0x208473a881d092a 0x34001800b0c26) (w 0x2ed410389cd0086 0x27344038041007e 0xd741848a2a840f 0x10401f89cd040e)))) (q (q (q (w 0x1a4c4134207900e 0x27fc49b435d8732 0xe341ae880286c3 0x2c3be84491bb2) (w 0x201c103800d0006 0x1fec0768d02840f 0x26341ba87f3082a 0x1a5c103834106ee)) (q (w 0x1a4441586931006 0xe362dc87ba86bb 0xeee20a86b111ea 0x1a4441585cb0719) (w 0xe36348882b0d62 0x23cc3ff8eb51045 0x1e841c68409083e 0x2c3ed876b0776))) (q (q (w 0x200c103800d0006 0xe36348882b0d26 0xe9c31289330d31 0x2c111826f04e6) (w 0x10401e800d0006 0xe341ae86931006 0x24cc076813e8777 0xeec3fd8a770aba)) (q (w 0xfc3e781e3036a 0x10843bf8091007a 0x1e8420488f30862 0x81c006800b0006) (w 0x24c20f83051046 0x1a4c40184150116 0x204a1ddc6911056 0x2b3c760881d0aca))))))) (q (q (q (q (q (q (w 0x1574349880301da 0x3e0c2ae836107a7 0xf5c1ae8043007e 0x1e8410388230862) (w 0x200c20488f3082a 0x34001800b0d26 0x1a4441583bb0b82 0x28344918698840f)) (q (w 0xcc41d386250c96 0x1fec7c3826f04e6 0x107c18283bb040e 0x10401e800b082a) (w 0x1a4441586931006 0xe341ae808b0126 0x15c42bd88128127 0xc0058933126e))) (q (q (w 0x347a286911056 0x204c3198822840f 0x140c28f86b684e7 0x125c26684cf0b0e) (w 0x10c01e862504e6 0x9ce04586911056 0x173c2e083a303c5 0x3b41e982c5027e)) (q (w 0x9cc34c855d040e 0x20ac1ae838d0126 0xfc34986911006 0xf6048808b007a) (w 0x147201fc0530ead 0x2844751408b89da 0x24e5cb882a8123 0x1b3c4078a531455)))) (q (q (q (w 0x1eea09fc03d1046 0x4fc57085b70b8a 0xf400680030016 0x1df201ec03d0126) (w 0x3400580030f36 0x2e4ce8d868007 0x209c02180411415 0x28242cf400d807a)) (q (w 0x10630784ae807b 0x167a021c60f0961 0x18742cf40938bda 0x81e310859e827f) (w 0x167a139c61f0b3d 0x18f42cf42c58c46 0xd76320859e860b 0x167a1b0c6430b3d))) (q (q (w 0x18ec2cf438d8c7e 0xf4e30d859e8777 0x167a125c24b0b3d 0x19c42cf44958be2) (w 0x12ae255859e895f 0x167a127c24f0b3d 0x28a42cf4247848e 0x1336550859e8963)) (q (w 0x167a276cb050b3d 0x2e9c2cf450395f2 0x147e61b859e8a33 0x167a2bdcc3f0b3d) (w 0xb4c2cf45c198aa 0x17b6352859e85a7 0x167a2f8ca6b0b3d 0x2c3c2cf461391f2))))) (q (q (q (q (w 0x187655c859e8c37 0x1f9a30fcc350b3d 0x352c2cf46218c1e 0x18ee603859e8c47) (w 0x167a31ecdf70b3d 0x2b7c2cf463f9c6a 0x190e662859e8c83 0x167a338cb0b0b3d)) (q (w 0x9dc2cf46a59e76 0x1d5e77a859e84ef 0x167a3ddcf310b3d 0x36ec2cf47e79772) (w 0x1fee795859e8fe7 0x167a3ffc9f30b3d 0x12b42cf425184a2 0x94e129859e895b))) (q (q (w 0x167a0fcc60f03f1 0x183c00348039556 0x201e7e9859e800f 0x167a407cfd90b3d) (w 0x2ac42cf481399e2 0x20866ff859e903b 0x167a0ccc1990b3d 0x2d842cf48239eee)) (q (w 0x20ae57e859e904f 0x25ba417c60f2085 0x2ab42cf48f98c1e 0xa16142859e92df) (w 0x1d1a322c6450b3d 0x21042cf47478c1e 0x26364d5859e9083 0xb4237bc6f70b3d)))) (q (q (q (w 0x183c44742d18c1e 0xc006859e8c1f 0x3662386808007 0x24ca2cfc4311a19) (w 0x1214244855d09e2 0x18d47c344f18006 0x1e5430486051912 0x122c34886930f92)) (q (w 0xc312848509be 0x33479487ee911f 0x1e52499c003018a 0x411c3b9499d8d26) (w 0x1f3c75380530376 0x15742c480f70ebe 0x24cc4a387ef0b1a 0x27543d08d9f013a))) (q (q (w 0x1a3c358831b07ae 0x137c3ca899d0f6a 0x1a9c244848b09b6 0x28ca4d5c003023e) (w 0x1a624e6c1050206 0xcac358488f911e 0x137c4d587ef2026 0x251a4d5c00309b6)) (q (w 0x27ce2ed858b1e5e 0x28262c4869312b5 0x170c079902d0f2a 0x122426d84df1417) (w 0x1a444ad4a0d8006 0xc9c74c8d190f92 0x136c26f8a0d01ee 0x24dc79b4a0d8006)))))) (q (q (q (q (q (w 0x34641a3895b0ea6 0xc9c7e584310206 0x3dc0d78309195a 0x31426d84df0efe) (w 0x121c3e38e750f0a 0x136c26f8a0b0006 0x24de00187a10912 0x3dc2e18a092059)) (q (w 0x283449b8d5d0f2a 0xc24484db09be 0x28260019012926f 0x24de001893718d1) (w 0x26ac79786d1111d 0x31a2447c3890efa 0x26dc0828a0b995a 0x3e34479888f0fa2))) (q (q (w 0xc244848b133a 0x23ce7c68ac2911f 0x13c608f84f1111d 0x10c473c89b30ec1) (w 0x13c43c28c69195a 0x3ae44ce8489090e 0x13c60018f2f0da2 0x122c26d84df11e5)) (q (w 0x26aa447c0030912 0x1df444783bd09e2 0x24dc2e944f1933a 0x137c6d5854301e6) (w 0x1e5435384db090a 0xc244811f0d2a 0x36dc1dd82d2911f 0x122c447858d0ebe)))) (q (q (q (w 0x1a9c3be809704b2 0x1a443da8a150f0a 0xc3d784870912 0x1a4434a87950566) (w 0xe146e7877a812f 0x1a443da877d012e 0x367c656868e812f 0x1184244848b06de)) (q (w 0xbb400a42b38006 0x285475c87851cca 0x3e346ae8cad1356 0x25c3e4868f090e) (w 0x1df404e848b0912 0x223e00182b30d2e 0x1a843c28c45078d 0xed450a8ad91a32))) (q (q (w 0x137c24383411af6 0x47c230848909b6 0x1a5c3be809d04b2 0x223c3ca89330566) (w 0xf1e00180970f92 0x1c0c3058f3d1915 0x199c38b82010412 0x1d7c35c8af71552)) (q (w 0x6ec07b85430b1a 0x26ac7978eb90b9e 0xf1c3d78efd1e66 0x1df404e888f0f2a) (w 0x122c24284df0d2e 0x25c3e4811f0912 0x256a1e3c0030566 0x1f2415983c709e2))))) (q (q (q (q (w 0xc26d84df012e 0x3ca407387ee812f 0x282a159c0030efe 0x1f5400a43c78006) (w 0x1fbc2c785a70ebe 0x1a4c3ca80ed0a86 0xacc0da8489090a 0x1f1c4f987cf0d4e)) (q (w 0xc26f84db012e 0x13c62c68542890f 0x13e201bc03715e9 0xfe473e44f9893e) (w 0x23ce2538616911f 0x24ce04983bb0c11 0x26249bc69b05a5 0xc52c40998006))) (q (q (w 0x26ce0018aba9357 0x28da4f9c0031581 0xc5724a0b8006 0x28560018bc0941b) (w 0x136a163c003058d 0xc24444db8006 0x137e00184de8913 0x1212245c0030915)) (q (w 0xc17b44858006 0x230600188c085ef 0x31a2514c00318a1 0xc5074a2b8006) (w 0x28ce0018cd2941f 0x336217fc00305fd 0xc0e84a378006 0x29660018d3c83a3)))) (q (q (q (w 0x372a09cc0030271 0xc2224a6b8006 0x2a860018dde888b 0x3db2283c0030a0d) (w 0xc13b4aab8006 0x2ab60018f5c84ef 0x37323f7c0030fdd 0xc5c14ab18006)) (q (w 0x204e00188129573 0x40b255dc0032061 0xc82c4ac18006 0x299e0018a669587) (w 0x12157c003055d 0xc4d140058006 0xaee00182ba9347 0x74a248c0030921))) (q (q (w 0xc37b41d38006 0x26c600189b08def 0x2c6255ac0031569 0xc09b4adf8006) (w 0xe0018a5a826f 0x255e2e585b912ad 0x296e18b83190029 0x2e3a570c3a316cd)) (q (w 0x2b9600782890562 0x5257ac301177d 0x4b257cc0e914de 0x27e407c8afd99ea) (w 0x2c2e0278b88960b 0x3012587c0ed159d 0x3da58ccb6f190a 0x197c7a540f7805a))))))))) (q (q (q (q (q (q (q (q (w 0x2c3452089ee96c3 0x8242588a418476 0x1ca44de89d896cf 0xeec11d89ef1707) (w 0x2d9c21786bb0cce 0x25c4104869d0c4a 0x22344738b61115a 0x2da44e389151b1e)) (q (w 0x2d9e4bb8b6b0b22 0x1bb45d187591289 0x334104888f0e8a 0x103482b4b8986f6) (w 0x25c45c4806e972f 0x212434b891510ca 0x22b456c886b16ce 0x25dc5408977172e))) (q (q (w 0x153c252803c9713 0x2dcc4a287530e42 0x15740f5858d0206 0x112435088e71b4e) (w 0x153e18e842f08de 0x21241bf8dcf1119 0x415c2a786bc8e43 0x184c4a2454f9092)) (q (w 0x1fc436a8c290ce6 0x1944731827d0e0a 0x31140d385cf0d5a 0x1ce43b28463036e) (w 0xc8c3a287430dda 0xf8440f89531f56 0x2454037820905c6 0x21245c481a10a9e)))) (q (q (q (w 0x22b45b387210d2e 0x1af421786b905aa 0x184a13ec97512ee 0xd3c10343e18ce6) (w 0xf41dd8093076a 0x35b41f080a70ce6 0x314066886b0b9e 0x1ae435e82d504fa)) (q (w 0x24540378259063a 0x1c8434b88490a9e 0x2d844bb897516ce 0x42c04c406f92ea) (w 0x92c32241c18382 0xb9c444427d8736 0x1bc3498972869f 0xf865ee847c80df))) (q (q (w 0x153e3d1804102d9 0x191624a83130d1d 0x27ca36ac58f1345 0x1494338472197ba) (w 0xd62338c24b0f76 0x3e5c53241fd83fa 0xe844b189fd0f9e 0x1bc4658975082a)) (q (w 0x232c0748fda8e73 0x15d4266474380de 0x151424b8598899b 0x17bc5558f2f1576) (w 0x1bc46586890d16 0xfcc5ab47f192ea 0x346c079886b188a 0x22b478b863305d2))))) (q (q (q (q (w 0x2acc24e89450b32 0x1bc4658609152e 0x7c4367838912ea 0x207e34b88490fe2) (w 0x10844568ca310d5 0x232c35a905b083e 0x3c5a444c97500de 0x222432e85fd15f6)) (q (w 0x166431289751e5e 0x1a5c0f8881f0c96 0x1ce448a89711092 0x207e03788cb0446) (w 0x2226170843708d5 0x31144a9c3f316b9 0x12843e749a390d6 0x27445d089af061e))) (q (q (w 0x22b44d180f30842 0x2514485863314c6 0x88c40f8f2f1512 0x1a5c03788cb12ea) (w 0x25c439c89151092 0x29c43a18fde903f 0x1bc46583a7150a 0x1a642ae8d228e87)) (q (w 0x25141a3863301f2 0x1d9468989b713ee 0x25c43678eb50ec2 0x239c160906f0f9e) (w 0x24543468309061a 0x22b420488fd0e72 0x25d47ee8743083e 0x1bc465881f074e)))) (q (q (q (w 0x1ce6076833a8583 0x232c40f83a70582 0x1bc465822300de 0x1d0e66a8c448583) (w 0x207e23083b91d19 0x26be03780311195 0x32fa559c5791f45 0x40e25b0c3910612)) (q (w 0x3cbc5674b6781d2 0x31dc50b893e9713 0x1d4439286ed193e 0x2c340d181b30e9a) (w 0x239c837823b148a 0xb8c1c3862f05a2 0x2cc47e83db111a 0x6ce049868e8347))) (q (q (w 0xb0418785250346 0x3e0a0d1c06f1196 0x13b41c8899b20de 0xe1c34781d30676) (w 0x232c07682c1111a 0x3e0a392c09300de 0xca483784ed1336 0x1bc46587250612)) (q (w 0x1c96160888d070e 0x148458187832075 0x25c456387250af2 0x1c9603788cb0126) (w 0x232c0768b8912e9 0x1aac40b474d80de 0xc943e781310942 0x1bc4658975061a)))))) (q (q (q (q (q (w 0x1974344860a927f 0x2a2c7978f170a8a 0x1bc465822d0942 0x3ad44b84a1792ea) (w 0x41bc58689b70ec2 0x86419d839111ce 0x68c392893f0f9e 0xe1c4ba842110d6)) (q (w 0x23f41ed82c1111a 0x1bc46580ed142e 0x2ae43a6899a8347 0x41bc3678f830aba) (w 0x3b40d18e7b12e2 0x22341c3806f1196 0x68e47e83db0582 0x31c4392cf2f19f5))) (q (q (w 0x268a3a6c52501c2 0x18bc54489711216 0x1a3c04987f11e5e 0x14941878849111a) (w 0xb04230874d0842 0x25d403788cb0d2e 0x1d0c522474d8346 0x24bc14287408e87)) (q (w 0x2b1c7c1855d1216 0x239c837874312e2 0xe1c03788cb12ea 0x23f41ed82c1111a) (w 0x1d0e3a681a31092 0x25c40f886351345 0x223434b80931606 0xc240d188490582)))) (q (q (q (w 0x1d0c4d7806f1196 0x24bc7978a8883e3 0x25c44d1874d9216 0x1d0c4d781f10c5e) (w 0xb0444681a31092 0xc440f41a392ea 0x1a5c08f874d1346 0x68c20489710c6a)) (q (w 0x22344ba806f1196 0x149439241f18582 0x2d9c19e82190f9e 0x10240f8884901da) (w 0x1bc46581a30616 0x18e458841a392ea 0x68e0d1897683e3 0x232c4ba8f2f14c5))) (q (q (w 0x68c45682c180de 0x1c961ee8eae8347 0x415a3a1cf2f12e9 0x68c48a874d882a) (w 0x68e03788cb12ea 0x1bc4658a5312e9 0x3e3c19f47438e86 0x1fc612c89e08f9f)) (q (w 0x25cc0378b371195 0x1d9467f481f8346 0xf462584a5160a 0x6845bc88e70726) (w 0xe142ae81eb0642 0x18dc0298e47188a 0x1fc44468759128a 0xb0445683f312e2))))) (q (q (q (q (w 0x212466a886b12ee 0x232c0d18973103e 0x1d0c48a897500de 0x102455e8d588643) (w 0x68407c89ed0616 0x23e4522823b13fe 0x293425888e70082 0x22b402986370642)) (q (w 0x25c41608e47128a 0x33543ac8385188a 0x207c42487f1111a 0x25cc3a1891512ee) (w 0x25d403788cb0346 0xccc51f902680df 0x160432384970a86 0x10467341a38a42))) (q (q (w 0x11b20d1c1a30583 0x21ac622876507ee 0x14c1c980311896 0x414c4a28f1b11f2) (w 0x25c431581a30086 0xe14723806f20f6 0x1a5c08f87f1111a 0x204a0d1cbfb122a)) (q (w 0x12c2190c28501c2 0x11f20d1c9770346 0x3c12081190606 0x27e408a8167049a) (w 0xc2459789770892 0xe146258d04822b 0xfdc582842f1c8e 0x25dc018886b188a)))) (q (q (q (w 0x18c408a8915070a 0x1bc44688f900a6 0x12942bb855d023e 0x68c0f5858d128a) (w 0x23e4446411593ba 0x15dc08a83930752 0x1a3a08ac1a30b1a 0x94c1698a27061a)) (q (w 0xeec1c983a902cf 0x15dc2c680a70126 0x90629d833a83d7 0x93629281d3144d) (w 0x68c08a81eb0079 0x12544ef8ae4822b 0x45459b88488347 0x7ae1b68e9c822b))) (q (q (w 0x1a3418682bb0a85 0x3b42c88339067e 0x151229dc3ab14e2 0x1d0e24b8cd7144e) (w 0x3c4a40fc69500dd 0x13a42684849994a 0xc4483c44ef89de 0x454348897290d7)) (q (w 0x22362c78812822b 0x232a456c64b1635 0x1be037881f022a 0x154a08ac24f03fd) (w 0xe8419d481f8956 0xcea465c30d0422 0x3ba473c309071e 0x39fa077c6a70062))))))) (q (q (q (q (q (q (w 0x1847a148f9862a 0x242e0848ad491fb 0x11443a349158736 0x26cc0c1492f8622) (w 0x4d4549418390c2 0xf8209acaad0492 0xbd404c43e180c2 0x128c7ff486185fa)) (q (w 0x25161d18c5c927f 0x35024b8c3df1d5d 0x3d46f249738ace 0xeec611825292eb) (w 0x163c4d549778126 0xdf441e499b892e 0x1b4c21343838706 0x22dc35689850ca2))) (q (q (w 0x23ba213cea70b9e 0x24a438a8d4d0322 0x3bb42278765112e 0x3340dd89890da6) (w 0x37d463086ac8323 0x64445b865f1253 0x109e2138875130a 0x17824d1c2092069)) (q (w 0x1a72285c50b0b5a 0x319a329c6130ca6 0x26ae2b781bb0da2 0x25824d7c6cd12a9) (w 0x2e9425f49b38f36 0x13f427d80530c62 0x286c63749e189fe 0x1b1c4aa49f985da)))) (q (q (q (w 0x243c04e896093ff 0x96434b8363075e 0xd8434f83b3108a 0x16442584a179366) (w 0xf2513c9b31437 0x164c0374a459366 0x298e4d986128b27 0x33c11983e7091d)) (q (w 0x4ac1a484bb0192 0x1e4c37787550dca 0x159c08185510f2e 0x205427f84fd09f6) (w 0x23841bf892509a6 0x221c531894100a6 0x33e5138845142e 0x25444d985770961))) (q (q (w 0x33e5228399019e 0x4ae03783bb0dd1 0x25521f3c63712a9 0x13fc374806f1a62) (w 0x184c4a08a17110e 0x289c42280cf121e 0x33e4d983bb1366 0x12ee067869312b1)) (q (w 0x1382374c521103d 0x205600980110012 0x20522e0c65d0b81 0x161c037481f8b72) (w 0x7560ea806e8b0f 0x1ba2c4c58900dd 0x1654037457d8afa 0x162e2c5806e8b2b))))) (q (q (q (q (w 0x1ba2e4c5c900dd 0x170c03741cf839e 0x17162e2806e8b87 0x1ba2dfc5bf00dd) (w 0x15cc037457f8afe 0x76e0ed806e8ae7 0x1ba2f1c5e300dd 0x16dc03745b58b6a)) (q (w 0x7260e4806e8b6f 0x1ba0eec1dd00dd 0x179403741d983b2 0x179e2f3806e8bcb) (w 0x1ba2f4c5e900dd 0x176c0f0406f8bd6 0x146e2ed851a83c3 0x174a2ccc5db0b31))) (q (q (w 0x176c0f145d38bb6 0x176e3538b8a83c7 0xa2f5c58d1341 0x75c57a4003872a) (w 0x24961cc8bee872b 0x23724d0c3f51ce1 0xe3437b48dd8c56 0x285e1bf8af68def)) (q (w 0x4d2522c56d1615 0xe145734135875a 0x1fce3f9891894c7 0xefa1fac3f50f4d) (w 0xde459043bf8b9e 0xfe318803e8f4f 0x5f2520c36d1481 0xdfc299417d8b22)))) (q (q (q (w 0x2aa61bf8aa88a67 0x3ba0a5c1a50295 0x22b427040ef84b2 0x88c4b18093061e) (w 0x105431a888716a2 0xaea0d2c4bb118a 0x148419f854303ea 0x3b457083a314de)) (q (w 0x15bc2b0884500e6 0x134c04380850106 0x157420a84d709aa 0x17142db8814957b) (w 0x231455e881594a6 0x20544624abd8976 0x32ac4aa4ac78976 0x1eac38186af0ca2))) (q (q (w 0x13fc27d85a70bba 0x105455e8ac70d62 0x25522eec4bb118a 0x20520d2c5dd034a) (w 0x12ec46281a5135e 0x25641ae8b54834b 0x69625d88c5034a 0x26aa1aec61312b1)) (q (w 0x161c42289511a7e 0x13f42ae858f0aea 0x207c54445dd89fe 0x13f42a680730b82) (w 0x21c042808309fe 0x1e3c26b84d509a6 0xd742b789ab0f4a 0x1922a6c1a5121e)))))) (q (q (q (q (q (w 0x153479786f70642 0x243c1ae85dd108a 0x3b44094065834a 0xd740d2890f0bba) (w 0x2312032c30500ca 0x1961ae80650d26 0x69647a881f0d61 0x2a921aeca4b1089)) (q (w 0x4aa2a6c6cf05da 0x18dc1c289f90da6 0x25643f88955110e 0x32dc0d783d712c2) (w 0x21426984d50842 0x243c26b8083010e 0x12ec46281a5082a 0x2d722eec0651282))) (q (q (w 0x17742b889550c66 0x107c45383d7035e 0x108465b8415121e 0x250425d88c5034a) (w 0x21426984d500ca 0x177626b8083010e 0x3e44a885650aa1 0x13f412581991626)) (q (w 0x23141c8830909fe 0x2cd403941998976 0x1e2434c842f0aca 0xe440cc8887070e) (w 0x27dc75788e10612 0x1f343e2878f0ed6 0x18cc3678c6f0f82 0x134c04380850106)))) (q (q (q (w 0x12ec46284d709aa 0xeac01e407385d2 0x229c1eb807312b2 0x23dc20a890f083e) (w 0x12ec46281a50812 0x177442280651282 0x1a82032c9b312aa 0xb5433940738b2a)) (q (w 0x179c05685e48107 0xc140498aec810b 0x8b40768e14810f 0x204c26784c90446) (w 0x161c190849709da 0x221c31f89588333 0x6644a086370c66 0x69631284bb118a))) (q (q (w 0x256444385891491 0x23140d286270c56 0x2fec48741a58976 0x1944ae86c90643) (w 0x31bc17683208993 0x18644de87c10992 0x12c447088870476 0x13f42c48a4d1492)) (q (w 0x69425d88c50a02 0x6661828198834b 0x25540d2869112b1 0x38aa0d2c06512ba) (w 0x5740ef80990516 0x3b407983310326 0x2142d2800f061a 0x16d42f38abb0a82))))) (q (q (q (q (w 0x1a444ae41df8a46 0x24c424428b80ca 0x7c61c581f08643 0x3841998a3f09c1) (w 0x191c2c084f101ea 0x256406788c5092e 0x319a25dc5210516 0x23840dd81030dd6)) (q (w 0x13f41d28393121e 0x256406788c509fe 0x13260d285630516 0x17b42f5804320a5) (w 0x47c25d89510992 0x25642c680cf118a 0x2cdc42244bb8516 0x256406788c50976))) (q (q (w 0xe9451e44bb8516 0x13fc81781bb121e 0x256406788c5034a 0xf9c25d89410516) (w 0xf9e25d894100a6 0x21141f38d6f110d 0xa2c4ac80cf118a 0x12346948cae87cf)) (q (w 0x2b3c2a186250b4e 0x13ec1f380ed1406 0x33c46281a509fa 0x15dc29084bb1282) (w 0xd721f3c28b12b2 0x6942bb83e70ada 0xa2c4ac80cf118a 0x2562067c4bb1282)))) (q (q (q (w 0xeea1aec28b144e 0x2564324888713c2 0x33c4a8855f0516 0x21140d284bb1282) (w 0x2114264869f06ba 0x2564067895106ba 0x25740d289ff0516 0x88c7ee406580ca)) (q (w 0x6960e48098819f 0xa2e33682db0d09 0x1a3a16dc6911099 0x13ac2f4435d8b46) (w 0x8be009822e87cf 0xb9c104843f111d 0x10fc19144bb86fe 0xc0e04a8302887f))) (q (q (w 0x1ffa264c4151901 0x2d1c05344cf8496 0x1c2269c8210496 0x194546407180ca) (w 0x135e0328c2689ab 0x1e1a270c0650dc5 0x19404444eb80ca 0x13ee03286fc8113)) (q (w 0x1c1227ec0650e01 0x1943c544ff80ca 0x154603286d88a03 0x10ea2c0c065145d) (w 0x19436f443b80ca 0x17760328e068b47 0x39ba0dfc065037d 0x19438745eb80ca)))))))) (q (q (q (q (q (q (w 0x1b660328c9c8c7f 0x80a36fc0652109 0x1714488406580ca 0x1b8e333813e8407) (w 0x1f146a086810126 0x14c398872d0e0e 0x1bde64186370a66 0x2bfc4ef8ccd0f41)) (q (w 0x21fc29188070126 0x29c2c4850f0dee 0x24642ae858d121a 0x244c2c8883d117a) (w 0x2fda37ec65b0aee 0x1d4c6004701894a 0x40c37e891f0e02 0x1bdc43f839d11b2))) (q (q (w 0x244c48680a70a1e 0x15dc2c6869b107a 0x3ba42ae85890b22 0x197432f89110cb6) (w 0x22f448c829d0ca2 0x27445b46f786c6 0x1a7237ec2ed05d2 0x1c3e36987058b12)) (q (w 0x1f343b58eeb0e09 0x19241f6870f0d0e 0x1bf404e8897116e 0x16247f247058d2e) (w 0x1dac3998eeb1852 0x253c062843e8ea7 0x1d6479785891db6 0x1f3434386d30e1e)))) (q (q (q (w 0x22dc1f682090ea6 0x10fe38286970dfa 0x323a9cf0d20c5 0xd8c21f86970dfa) (w 0x1624062880a801b 0x82477583231e5e 0x339c455443f87da 0x10fc452805312e6)) (q (w 0x1d2439e87590082 0x343e687c50ed6 0xd8c37b86fd0e0a 0x16242f2400d8d2e) (w 0x1d64452850f1e5e 0x3cbc2f2443f8a12 0x218c0628fb08e0b 0x1b4c287844f1c72))) (q (q (w 0x142434e87050376 0x2eba3c3c7590412 0x15441a7867f0c22 0x1cdc39687030342) (w 0x1d9c2e78ad70f1e 0x218c3b087630eca 0x250c00d8e391242 0x143c775850d0a2a)) (q (w 0x16242bb81bb0da6 0xfb43ac87870aba 0x1a5c37e843f0412 0x16242c68e488037) (w 0x27444b86490d3a 0x1bdc00686970036 0x64443a400d86c6 0xfb435685cf1e5e))))) (q (q (q (q (w 0x6e3288697116e 0x1abc1da85cf07a1 0x47c00d87f10d5a 0x1bdc00686510d2e) (w 0x1b4c5de400d86c6 0x6462ca8a4a8037 0xf4617686cf08d9 0x13aa21fc0ed1035)) (q (w 0x10545ce44eb8ede 0x57c7f68b8e8a1b 0x15b455c894a8aa3 0x210a308c55d0ade) (w 0x1844426856b1572 0x2a2c00846118aba 0x174400846fd892e 0x1e2e184868e8f0f))) (q (q (w 0x1eae6148c211809 0x12ea3ffc4131821 0xb9c3d544bb819a 0x26521bfc20906fe) (w 0x5023d5c5230b6a 0x1df2405c0ed0746 0x56c0c1481381b6 0x60e20b8ade82b7)) (q (w 0x82c16c82e509a9 0x14c01f8307167e 0x1574625420b8476 0x270c1c98a4d0c4a) (w 0x105e50686bc85b3 0x19ca40ac6730d71 0x11da22bc6b908ae 0x7240ee82f71416)))) (q (q (q (w 0xdb45b18e9c88ef 0x33ba339c3df0862 0x285435e4435886a 0x6d45088468903f) (w 0x128c16248458da6 0x53418348498462 0x221e1188616829b 0x10c40bd89b90f11)) (q (w 0x424401488f86da 0x15f42a9427784ee 0xdb61b683489007 0x229e18983150ef9) (w 0xc8a067c3a7019d 0x1c82011c0250046 0x1aac5c24721914e 0x1df409884a1102e))) (q (q (w 0xcec2c8830d1312 0x33c6b180ed141e 0x262a453c3a70446 0x16dc51848c597c6) (w 0x238620a8a5311ea 0x21d41ef8cd51315 0x23de2188e7908ce 0x243e34890491315)) (q (w 0x88c31686a500cd 0x8c43128575129e 0x4141a2869912da 0x1d843b289b713ee) (w 0x243c483843111ee 0x26241bb86d10376 0x23bc453885113ba 0x2d0c5a246a58aba)))))) (q (q (q (q (q (w 0x1a444c58cd510ea 0x10c408289b70ec2 0x25b44ee898906ee 0x214447786a50ae6) (w 0x243c48346a5914e 0x1a964ee89890d4a 0x23de2048db31f49 0x23de47b8b9b1315)) (q (w 0x9d2487ca89124d 0x1a6402282758c4a 0x25b4118890f025e 0x1c544fb8105068a) (w 0x2d143b08765136e 0x21440d7843106ee 0x150406283351686 0x241c4c488ef114e))) (q (q (w 0x1ac480d887511ee 0x1a944ee8b9b1316 0x15a44e6490f923e 0x1484558896d018a) (w 0x23bc453885106ee 0x2504783890e9283 0x262c80d8875035e 0x1a9447b89071736)) (q (w 0x27744c488a710a2 0x3c1c4c546a5923e 0x23de4ee89890d22 0x15a42a0852112d9) (w 0x15cc496490f8aba 0x26dc082865d12da 0x10c41bb8b450ec2 0x15d45e449419686)))) (q (q (q (w 0x19744b68985125a 0x26dc4fb81050d32 0x1b4463c87610eca 0xcc4192890f1282) (w 0x335435686b110ea 0xddc21886911316 0x2e122bac8511312 0x23dc2ba89071d62)) (q (w 0x23bc453891f0d4a 0x1df22bac9dd1312 0x2a146d886a594ca 0x24c30448f793fa) (w 0x2e6a487c223092e 0x10544c5492d93ba 0x15d41d088f7125a 0x6b648f81ad0aeb))) (q (q (w 0x6b60d6892d1315 0x3d407083c5012d 0x6b423088f70cf2 0x229c4288575071e) (w 0x218431d8270835b 0x1fec6f085250592 0x1eec267838d0ce2 0x192c54b42718496)) (q (w 0x133e02688cc878b 0x9ca2bac9fd0ef9 0x1ad2139c3bb0126 0x19c632f841f1e0e) (w 0x288456085250ef9 0x1fee20e85891c86 0x214443a83ab1b41 0x1df2453c1bb036a))))) (q (q (q (q (w 0x23365388c5d1832 0x1fea47bc8a70321 0x21440d788750b86 0x1fee0cf88a711ee) (w 0x41c386870b01a9 0x8b45bd4107816a 0x2a0c60880dd0efa 0x1c2e83288b681bb)) (q (w 0x253c029826105ce 0x25b40d688970a3e 0x13843b688f28a3f 0x262a386c10301fe) (w 0xb9c45b86910ce2 0x25e2338c69311aa 0x262c36786cd1e5e 0x229e31a86910d32))) (q (q (w 0x1f6c3998671060d 0x47c493823b114e 0x19c634988d5129e 0x1f5c25f867b0d31) (w 0x19ee39886ed0e0e 0x273c33d851f1709 0x249c31a82df05de 0x23544a78053023e)) (q (w 0x40c07f86710d26 0xc3c78e451f91de 0x19ee3638bbc8ce3 0x2992453c0850a39) (w 0x30644fe877f044e 0x38407a84da91e7 0x24b654f89b491ef 0x25064c18421119d)))) (q (w 0x22b24a8c0930c0d 0x4c2a848ad844a 0x3d450c45518022 0x25662c7899492ab) (w 0x3a5a17cc2f91559 0x1bec270495d8746 0x162c79789d292c3 0x12f3)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,13540207406371123019780),(1,869298094457823392),(2,631407757753843346914694824069),(3,9187298296758539427943),(4,14631403653),(5,309519165776071229247465103401),(6,344407131440039266655143617398893936287769),(8,14631403667),(9,14631403683),(10,89070240825456),(11,9740479889253112872969),(13,911158025053409143213663985712),(15,49851485795126144171606686325478227984),(17,11363505130768479723525),(21,65289263105101471140708485),(24,140200014946461),(26,89466709302489007018934279),(27,212945636025510547506212257796),(28,9335043413074439995444),(30,16711614566),(31,732891635790277066021579030553),(32,13423403111),(33,14362927207),(35,693273020434064477219677478917),(42,9740205143287027277828),(43,7969822190145161535621),(44,59243748495756043683463301),(47,936859236700594309),(50,2150158270166174178968100162125830),(51,574464631308560197744541761668),(52,900812294115631236),(53,900812294652502148),(54,900812294652559497),(55,118761215754336),(56,3166831053069703132748883200831401373210902534),(57,136901546942560),(58,13208377722364784074822),(62,66498963701488990584733843),(63,544755279439118144216222564484),(65,16040583271),(66,120960775757920),(67,15839338598),(68,1823983139865886726),(69,114912388055181),(72,11438129810131193880601),(73,1859686),(75,729663412841750553),(76,11678236816),(77,911162558709727164254541455369),(78,9408379945285042110489),(83,14362935495),(92,105564190449728),(95,117658147291287),(97,139104059981864),(101,100066363891861),(103,99517144965267),(104,163418362088262686699541307398),(110,9371815287538977251485),(114,6789217065776431997081),(119,5172462635215443215825896238153753),(123,6641571046246063448210),(130,93696215524048504420229145),(131,212942009174246711825828847620),(136,84628054283738580041015304),(137,118761685704851),(138,68311061118291729234288742),(139,1148517970739388562),(140,963857191877664914),(141,963870386419859607),(142,963870386419851410),(149,16710942816),(152,1062950679277109381),(154,58337423097463289532391577),(155,8006756223334684565657),(156,77078208348276113032978601),(159,1071984269831225446),(165,1967611635297845658095384078295062),(166,794788637754546075918244560921),(167,792319407653467451461468618777),(169,58035339221018021035573392),(170,9334908288042517389469),(171,13208413748961638686758),(173,66499000599488435621961876),(177,116010960273563),(179,574472490544003414885435506790),(180,871548476862200092713994657813),(182,118210789040281),(183,3088705),(184,5030423857685895887438568615051292),(185,2596363850481507914202817879080985),(187,34564086254850300066267488124841107589),(189,93695551342179360338010153),(190,9187455947486522679459),(193,1121502422369673373),(197,855785096552423587),(198,138549740380200),(200,136901345615968),(204,110513066131552),(208,1523770),(209,6936818042713255731302),(210,869290396399829088),(214,17047134377),(217,14094319718),(223,237698391407338813264566026246),(224,455617249233495442757501714565),(227,88521357598816),(228,106113677910112),(231,88521223381088),(232,106114550341789),(233,116010624786578),(234,106113677893728),(236,88520954880096),(237,106113677860960),(238,106113677795424),(239,9408825884669937885280),(240,864779649611399265),(241,7084274890716363227233),(242,911200942104472903286461571120),(243,860289793879400594),(245,792319408243763261820174262313),(246,11585694809396007632955),(247,15237276342003666550819),(248,13872528070707239002137),(251,92363339210797),(252,57430913249740347497693287),(254,8375677594560688963747),(257,9335047916674335113280),(259,1044959371652808806),(261,402911604487605293018183310578057482543127),(272,864783497633407033),(279,8043699249428938686629),(286,129757540466852),(287,11474338732993310957590),(288,8006774238283755307172),(289,49187399129987718734583328971937882120),(291,92919941062758),(293,100616656707686),(294,127557913174197),(295,100616522457190),(296,842273747377504358),(297,70126036357782601903415398),(298,1144051209113960601),(299,14020088508101597437981),(310,110512932462756),(312,864792295807197286),(313,136905170927718),(314,6789163018732612681833),(315,824251650810118246),(318,7416415369282788204646),(319,139104865845368),(320,9335047916673933164724),(322,905332938656333926),(325,911162558709700142109169147949),(330,98967590248492),(332,6490688022392176597473290923352089),(333,824258248953725061),(334,139104060178496),(338,108208269550728013725229097),(341,8707705475438841536675),(343,584364524919202901947090976925),(344,102815948365981),(345,5977434210898090623004),(349,108312969625746),(350,89464606297072073175277604),(352,136903627702375),(353,102266461061291),(354,1071980969417031782),(355,12819243169),(357,96718788228421267818389545),(358,138555109081141),(359,810733699196231725),(360,6752323574879495544935),(361,70126036357782601903390822),(364,8539510992591951588810630319251464),(365,136349643415576),(377,122105640140007374858846224),(379,106114751766686),(380,869292046204280985),(381,178125984538633),(383,9408708773487171707040),(385,97318323159199),(386,15638012006),(387,732891635790277062173288349721),(399,69952732866675862573834055676009324552),(400,118210721890406),(417,71946574860353840919886549875855400968),(421,93695551328666912121233430),(423,732894659248524234065264844838),(425,968382783818195111),(427,7010591510957722460310),(430,124259512238235),(432,136904835407974),(438,11437274089915022622742),(447,279803768023161512760277540889),(448,864790092622274601),(449,864774699459485749),(454,15637749862),(458,7674714822310257369228),(477,16712015974),(479,139100369076381),(482,124258304204964),(483,815240602794885174),(488,792318199317943646091219378208),(489,131407277514854),(496,477900472504160116484682752137),(497,837768491099987997),(499,1067474071724490848),(506,309519165554831899202223972377),(509,1135012669683114037),(512,9408708775136103604384),(513,139102986444987),(519,534854781291855219797137703048),(523,17114292368),(531,345768924061184374248707066315741210255385),(532,76472712416232191306178581),(534,1121501872479477824),(538,792320314347832161333770911775),(541,14610105065593773359110),(543,846776247359135897),(545,139103053217816),(546,7121267468501817540761),(551,38688024543113237846294548),(555,140200551833703),(556,17114259615),(557,9408704273736170651806),(558,3088713),(559,1144007225158811780),(571,77076142290422958401003616),(578,108312768168068),(579,76470535493303298679119928),(580,116009349562500),(581,124805442584708),(583,178125984538628),(584,14631379141),(585,119860257923250),(586,15235047526),(589,138548666638360),(595,179226167279687),(596,179227241136199),(597,118210990497894),(598,139654688456806),(599,140203772993638),(600,16711876710),(605,34154847867463557793947673),(611,55617339989819574940057736),(612,1139516820879220900),(614,968389382095683686),(615,732894659248524227467725185041),(617,7379526392431913361510),(618,163424709612943488351884935172),(619,381130873798179934303072853734261856043012),(620,855787295844049043),(621,112710814679172),(623,120407396073604),(624,1783450743219552262),(629,1463728159052103746),(630,13490225254),(631,8560284664479895593096),(632,1121511769426657428),(633,124258572599437),(636,8707800064223880511621),(637,1765436344710070278),(638,1805968741356404742),(639,1841997538375368710),(640,1837526928123854914),(641,129753714810982),(642,57430765657765662059315344),(643,106114751733918),(645,871548477895258297637496496160),(646,9334921795542260678804),(648,257520847316024669460018413585),(651,12396644407632368042000),(652,115460667629670),(653,114912656949345),(654,114912656949392),(655,345760119183266265283942935660562768666647),(659,120411020517526),(660,16912351285),(661,136903963369668),(664,129757204865188),(665,6004068663643959567901621242634265),(669,136901815607449),(678,36574175336301700571234329),(679,968374536541249639),(680,539803519282044188657116741787),(683,8377170021392622074597237208834086),(685,8117553798961385881752),(697,14564384864),(698,9371792767341615661188),(701,136905036693606),(702,136903762042976),(703,119311441272928),(704,262470491963644309505084358662),(707,14564270176),(708,16711884896),(709,14563876960),(713,136903761928288),(714,136903761535072),(716,9150562459340244189281),(719,316943782295254899275472379936),(721,215421515808933400127878594564),(729,16711753912),(730,14832853088),(731,139103053766752),(735,14832738400),(736,139101979877478),(737,14832345184),(738,139103053652064),(739,9298154421375527026716),(740,139103053258848),(744,139101979771037),(745,9298154428527721807969),(746,2150175607069896720337866078683142),(748,864790645331632192),(749,16644472957),(750,539060440918986532043195152262647452516358),(753,121510598811744),(754,120960776274016),(755,120960775880800),(756,120960239009888),(757,15089873537195483340806),(758,136903694680166),(760,136901547073638),(764,14622988718104872805160619947348664340),(765,1121526062742085801),(775,75262421429518648862384231),(776,74960337607113828993867865),(777,16711753830),(781,7933005275287042408550),(782,129757942939750),(783,1144041863869153382),(784,17114341479),(785,136901479964774),(797,761199607564877926),(798,108862993907814),(799,25993897577256564964868112),(800,842268249416818790),(801,60453080143750190542766182),(802,115461003173990),(806,105565196853312),(809,136904768544870),(813,1139547609419481152),(821,6383312126163989627013),(823,1648378493627318318),(824,124259243827347),(825,37783101291024319775170601),(826,139100838625304),(828,100617462030484),(829,911161652015353446086694477872),(849,1121523865061089449),(850,76773726350062515630915730),(857,1139531665762648237),(874,1017924028046975122),(875,14351864145614343290884),(876,14610114065644726198278),(877,8080520683829603762316),(878,14647012050793696116740),(879,27038940069582819443830034803662372305639823179780),(880,136352327270453),(881,1044959371652358246),(882,3481929),(883,801734203301724323),(884,118761685852262),(885,13023824702788266934294),(886,3481897),(887,3547417),(888,792320314347832159134009368605),(889,3252489),(890,3350793),(891,9335174003169781252160),(892,3219725),(893,119988322805682997972582406),(894,1139522869400862867),(895,3481959),(896,15827770334388765138966),(897,3481969),(898,139102718132320),(899,3514697),(901,139654956752940),(902,487301631483995552752106627066691789651974),(903,1121523859222044737),(905,17114292327),(906,3449113),(908,3514649),(909,693275741144415467583658205204),(910,3350811),(911,3547421),(912,76773910812993055290949764),(913,17114316911),(914,792320315233275876321805074461),(915,3252519),(918,3449129),(919,136904768495785),(921,3547433),(922,3383611),(923,3416365),(924,828761849185206425),(925,3547437),(926,3449161),(927,1135012671696379957),(928,14497276102),(929,1044956073319235732),(931,9408695264887715545191),(932,3547445),(933,1860017436120891414),(934,139101174407264),(935,3449143),(937,16980328626),(938,3547447),(939,107763750740070),(940,2040009),(941,1039946706190152451875970490416),(942,3350847),(943,900808995714924616),(949,3547457),(950,3252551),(951,3252549),(953,774708206148550700),(957,756693807639068712),(958,139648849559684),(959,729668911339962396),(961,118761349914757),(962,963859390498111574),(963,1139530565109915795),(964,792320313167227029267520266281),(965,124258908299445),(966,2760969),(967,3383639),(968,2292167330180429690707703436443670),(970,810737003167514676),(972,871547570758171728896317726749),(973,2089063),(976,864780198695960640),(977,968384433085554841),(979,792320314938272089628928712733),(981,120411020402784),(982,3514721),(983,819744202422255670),(985,316946806270213590855927250992),(986,1116981777828708472),(989,115461003223142),(990,16711868585),(991,1837529677976879150),(993,3121521),(995,729666712316706840),(996,1134996176338190460),(999,9335101943376652968084),(1001,3088753),(1002,36574175444402937182748704),(1006,124258908168355),(1007,103364563009564),(1009,815249400095998013),(1010,217894373905014531829954412552),(1011,7010586999660439847014),(1015,990880988396667012),(1016,9408960966815872720921),(1017,75262716581912034411331648),(1019,11437373169657520111641),(1020,1139514622123343916),(1021,9372067485269080154145),(1023,869295895300251795),(1025,1121514518809722976),(1027,1121505170209136742),(1028,127556839186595),(1029,7969862734087149789334),(1031,107763482263654),(1032,864790646271017024),(1033,1144003376062832772),(1034,17114185831),(1035,120959433859220),(1036,9187343339895665401881),(1037,846776247359135892),(1038,139099832131686),(1039,17114259600),(1040,108863933456486),(1041,1121496923871846502),(1043,136903694819430),(1045,75263639049754198842605670),(1047,529893348694783285178199670809),(1056,136902419562598),(1058,792358698333044854105695453213),(1059,7895891067320796766232),(1060,1071980962973802535),(1072,97318390276254),(1074,9408960979462403858485),(1075,119860458913820),(1077,1148520721666203814),(1078,111229993457179255739383856),(1089,1148521271623344298),(1091,1612380482799722566),(1092,792320314938127969493184798752),(1094,905323041172652134),(1095,38689426549713732821688361),(1105,130306222432404),(1107,8117540284864371687520),(1108,119860459044908),(1110,124258304204933),(1111,49185330492571317923948215439724978214),(1120,120409074065540),(1122,139654889218169),(1123,119860459110452),(1125,869294245227552916),(1126,9371792767341615751321),(1131,792320314347832162432544219161),(1134,13208377720163478659113),(1136,1144053406526513248),(1137,119860459126838),(1139,824258248953856148),(1145,6936804533563641004060),(1146,16980222140),(1147,112712089878677),(1148,828762947891437715),(1149,16980336828),(1150,9408663734191557648521),(1151,911162558709727160407928733737),(1153,16711753881),(1157,9408681751889541537939),(1159,1044945626616635494),(1160,119860459208768),(1162,9408681751338846199955),(1163,846814764497410848842261913670),(1169,963880281621602393),(1170,9408960980014241022112),(1171,1144024266716422233),(1172,17047724268),(1173,58035376132523314199543872),(1174,3164372847392122033805027342286876),(1175,1148521271623344231),(1177,136902352339046),(1179,5050879605798554385459939581902950),(1181,14765744282),(1183,129664636426233060046438408),(1184,851266649558220852),(1186,7121289988699245977733),(1187,120960910557388),(1192,129757942677606),(1193,2454451367926048846935792969555993),(1194,139101912604805),(1195,16980353136),(1196,120960373563545),(1197,136354073247864),(1198,58337681405930114869600409),(1199,120960977666249),(1200,1338770269389334223521617679613958),(1201,1139516820744904867),(1202,2454451369135565065962815947735085),(1207,139103791849574),(1208,792320315381102033789417611312),(1209,812122821726034709945124069384),(1210,102816485318789),(1211,9187370367547723784294),(1212,139098489774176),(1213,1022438076323659977),(1214,9335043411975465107619),(1215,136902688121013),(1222,129753714819174),(1223,1116991667996926007),(1224,792320314938127972791786840109),(1225,1139531666500952212),(1226,120960776290505),(1227,8117531278209301880921),(1228,963853891261964377),(1229,124808059887748),(1230,810737003167514745),(1231,13208377720715449131055),(1232,96718677692073662367473689),(1233,21269757464107774800852710430609768456),(1234,3416373),(1235,846777897163571357),(1236,139104060186805),(1238,118761685852308),(1240,950354640138051716),(1242,1693439229918904348),(1243,3383607),(1244,2629943),(1245,255035295425023585710525194272),(1246,3383655),(1247,136904768397481),(1248,124259512311955),(1249,136904768413877),(1250,16711614617),(1251,16711606425),(1252,3416445),(1253,3121473),(1255,3763523139640452431888),(1256,846776247694688413),(1257,120960775823507),(1258,17114341559),(1259,136902687883412),(1260,13208364209916567019561),(1261,16979435581),(1263,15168397490),(1265,139104060145821),(1266,14429905049),(1267,120960776290509),(1268,16711688361),(1269,792320313167218020418461081625),(1270,100065961246871),(1271,732894659211671279963491057700),(1272,3088743),(1273,7010587004609315938448),(1274,15168061587),(1275,3449209),(1277,316932297389270080358034178070),(1278,103366442524819),(1280,2596457946921811353640012016230425),(1282,31133049917339089525587993),(1283,18777313062001057206856292859377983520),(1284,119860459094162),(1285,140200686117008),(1286,140200551866512),(1287,972878686729830548),(1288,2089023),(1289,16980082845),(1290,140200551833744),(1291,84628386370166254490329113),(1292,139101912334469),(1293,16711360614),(1294,14094319779),(1295,139101711081625),(1296,8117414164280642871429),(1297,77075773269958246540673171),(1298,77075773301490041740353689),(1300,9334921797192467718304),(1301,97867407704196),(1302,138554371711148),(1304,17047437516),(1305,9408960980014106779808),(1306,792320314347832159134344937501),(1307,108314177724548),(1308,869297544567750809),(1309,139102785077397),(1310,16711868600),(1311,127556503503011),(1312,34155954726160522683949092),(1313,130307765977266),(1314,99135754568056224639819793),(1315,136903694680233),(1317,136903694655641),(1318,136903694672053),(1319,905323042246541465),(1320,833265447134494760),(1321,139102986444981),(1322,136902688047257),(1323,801725406134829203),(1324,972878686729904281),(1325,102816350765168),(1326,64684910866759646027055207),(1327,810714460427444276),(1328,139102986404013),(1329,96718234970215894344867865),(1330,846777897163456645),(1331,1121496924677284002),(1332,16980082861),(1333,950359038520238226),(1334,139102986444973),(1335,869298094323474579),(1336,846777897163366547),(1337,99516138307731),(1338,732894659248524229666949767173),(1339,36574175403855696391118880),(1340,139104060186797),(1341,16980123821),(1342,837764099160416317),(1343,120960977666196),(1344,17114341563),(1345,103366442524835),(1346,846777897163497635),(1347,911162559152462532824600518697),(1348,14765711561),(1349,139102919360660),(1351,828762948092846230),(1352,65288783485265699161686164),(1353,869295345141883030),(1354,140203706032311),(1356,136904768561336),(1357,855785096552300691),(1358,118760410349715),(1360,9408708775686396313757),(1361,810718859547385908),(1362,316949224232393642728898199577),(1363,828761849185247380),(1364,1967574488935790530401647559155737),(1365,99517749018773),(1366,106114550341785),(1367,626472620068435594633603653752),(1369,7932928714643803938964),(1370,127556839047321),(1371,1139510223138218132),(1372,972888033048567956),(1373,990910679371653282),(1375,1135006073687121981),(1377,972888032578781353),(1378,837764093053476917),(1380,16980123805),(1381,828762948696719423),(1382,702632468490493980),(1383,120960708714644),(1384,8560118009301034016901),(1385,2292152467645554676622701224992788),(1386,1148520721666203798),(1387,139102986395805),(1388,16980074653),(1389,299615645498825792032363225113),(1390,139102650605721),(1392,1139516820744978585),(1393,5030493195932348730587519055364216),(1394,8043627195683594150051),(1396,2596309379608474481973849087016980),(1397,129757942816931),(1399,855787295844180131),(1400,2596309378097206504466524886245396),(1401,756688304644497463),(1404,58337607587418175735767152),(1405,120960977666244),(1406,217903743633599936059129643016),(1407,127558516809861),(1408,869299193029795985),(1409,15168364722),(1411,732891635790277066021579030536),(1412,170436516577287),(1414,11437445230550160171049),(1415,120960708944025),(1416,113643749955250746483474457),(1417,7932928714643804045465),(1418,812122821504678280811744927752),(1419,13872496532315708071977),(1420,2596428233036137965572953867550745),(1421,1044959371854119045),(1422,3088665),(1423,2596448042192239065448278172811284),(1425,11437247068867953811497),(1426,71334187369106840803901597),(1427,732891937394506636878170759173),(1428,13758734499),(1429,855785096552456355),(1430,110514207531161),(1431,869295895300423853),(1432,16711876809),(1433,136903627563161),(1434,7932955736791659724953),(1435,16711590041),(1436,7969961814379738636420),(1437,17281748935912820717339926705188552712),(1438,2292130184724847454198364400459796),(1440,113643491664804918537494584),(1441,139646634762305),(1442,792320313167227029267520135193),(1444,871543943390394556651951104032),(1445,2695489),(1446,93997819650032720083730440),(1447,846776247694762132),(1449,21269757464107774800830190233114116104),(1451,2596448042192239105996070062522400),(1452,2454429082889721525773491677560861),(1453,18777313062001057206856291759597944864),(1455,71334187369105191335133341),(1456,100617461899397),(1457,11843273600171770306601),(1458,846777897163571353),(1460,16711491737),(1461,16711688345),(1462,1121498019557539892),(1463,871548477452536442067221741593),(1464,871548476862218111511825719321),(1465,11437373172956122243097),(1466,7896035226495780937880),(1467,111230583752983565050585129),(1468,215421214094099937019488895001),(1470,7969876246536708718740),(1471,17047126137),(1472,138555109572660),(1473,10957861432924001722409),(1474,17047715961),(1475,57430876315714855898464410),(1478,16980336794),(1480,21269432945554116374103402128552935432),(1481,17047126141),(1482,17047715893),(1483,139100771688544),(1484,316932297389292599456018251808),(1487,42371434518111839003485472748130869273),(1489,89464679944441726964629529),(1492,1540314091594899526),(1493,693273021577830176428195479560),(1494,66497856833785376866992273),(1495,12618009845614873600070),(1496,138550545711225),(1497,93699720981945933902577719),(1503,62870636635070971071570060),(1505,1148518520494489624),(1506,819747499278802997),(1507,995415928669397190),(1509,1139532212296941592),(1510,129757942677573),(1511,1396198901371297830),(1512,869298093987987519),(1513,819738703185780789),(1514,463042169349179571497212215443),(1515,3023145),(1516,55616823422429918951276677),(1518,106115691372688),(1519,1556592),(1520,12751929368),(1523,106115154411564),(1524,6789181034780523896965),(1528,810742501396193341),(1529,89767464981835224367890480),(1533,136903694753973),(1534,139104126631980),(1537,12080111668),(1538,99136086609449551411879961),(1541,111229919737759704090804272),(1542,869298635421351964),(1543,2292174757820739162940200003551238),(1545,139102986281117),(1547,9297974263098257735804),(1548,846777897163530403),(1549,1134975280180764713),(1550,97020134343202075430125576),(1553,136904768495799),(1554,1139541012483833908),(1556,732894658104826098746225098777),(1557,693275741697817789794676277265),(1558,21269940112270350409158223820442959880),(1559,99139259480963673854910532),(1560,2089135),(1564,1121499673590669476),(1565,139104060407869),(1566,1044959371854258309),(1568,9187343342102675169341),(1569,217903743633599932210637602824),(1572,64684320575458385446764693),(1573,573066081850892548735194810884646171254792),(1574,9297888682611179692156),(1579,136352395354232),(1582,6936804533563640979589),(1583,136903694557337),(1585,792320313167218022068265541673),(1586,89467041267289802433413156),(1589,1819515279467397166),(1590,1139514621720625180),(1592,614076294861681134167680811156),(1593,869298094457921684),(1594,1139514621720789020),(1595,89464347826477860678582277),(1597,89466672607154294797762601),(1598,9408663734191960432790),(1599,2892057),(1601,864785694038827049),(1604,139104127500400),(1606,693273020434064475570141560849),(1607,732891937394493123879929782280),(1608,792320314347832162433349648409),(1609,138553096503420),(1610,9408708773487305965718),(1611,11437247068867953680409),(1612,89464347826477860678557704),(1615,732891937394538163725098360867),(1616,540417582215828345356596821566431277760518),(1617,3772827801924709484113824456089625),(1620,98967321780264),(1622,99517815881782),(1624,1116991674909138969),(1625,693275741697817797491660365832),(1628,124259512262803),(1629,1116992225403764856),(1632,1121496924677243028),(1633,815246651317002387),(1635,6678496064539347533868),(1636,846777897163325484),(1640,1612420065218322502),(1645,9150476873897981190217),(1647,1135044010932404264),(1649,3023169),(1650,136903694753975),(1651,16711868614),(1652,11544125607),(1654,1135009372758876221),(1657,1116961435118215229),(1659,2454429082889684632285344258457629),(1660,945866435820986516),(1661,9335043408676393361556),(1662,2454429082889168123451280391012381),(1668,16711614633),(1669,1616840650576674838),(1670,316943782295268410074354491424),(1673,115462211051653),(1674,120960776036500),(1675,16712007833),(1677,139102919524500),(1683,120960776331460),(1687,732891937394529156525843619848),(1688,279803768797938281252567457817),(1689,118761350266901),(1690,871548477452536443167740338208),(1691,36574175403855696256901152),(1692,792320315380849830560816013353),(1693,905324691983769733),(1696,812122821726039217393512292360),(1697,139104865452152),(1698,9187379368149975875736),(1702,16711606441),(1704,316941969976585270539126964294),(1705,12138380987250208456726),(1706,792320314347832161333569462289),(1707,1139529466135158937),(1711,17114062999),(1714,106690950460167170545598472),(1718,136903963369620),(1721,65288746528717261757423752),(1722,7416419880578258722952),(1724,5030488246590375301226297874907284),(1725,981896881436541108),(1726,31133049917339089525612569),(1727,120960977117331),(1728,693275741144415467583859531796),(1729,1139547061073166456),(1730,792320314938127972792055275561),(1732,138547122937921),(1733,109413689352324),(1734,864791196094234681),(1735,864791195288018997),(1737,534847829968333896031388483717),(1739,693273021061321341265286209541),(1740,990902432094724249),(1741,84628386370172851560062996),(1745,7084364974254185283648),(1746,7084364974254520827968),(1751,1139515171880214682),(1755,3800421132487614603289),(1756,8560118007651766509701),(1758,828761849185075237),(1759,9408668240540568248489),(1760,77076917049169904617586839),(1763,7084252354570109820987),(1768,56825417187140972093513861),(1770,140203370545351),(1771,309519165960682791220285775897),(1776,828762948696850591),(1777,812120101421584147895967424520),(1780,819754099502686233),(1781,1116992775226073113),(1782,118761685827763),(1785,7121204404911619604625),(1786,16980476123),(1789,1139532216390811700),(1790,1116981778567045240),(1792,1116993324915392632),(1793,1860035030454681622),(1794,15237474524030059487254),(1797,14020592919508079575100),(1798,732897075956465328004574511129),(1799,221503636490463051304178511962529654795622759914405894),(1800,114852565058374337016070204),(1801,118761350307988),(1803,900812295256481924),(1804,136905037152457),(1806,990907379897245853),(1808,56826413392396192471875724),(1809,7379517314305567694857),(1810,846776247694680212),(1812,120958292754565),(1814,136903963328713),(1816,846779546632364180),(1817,1139510223473844372),(1819,7084364964907732607040),(1820,38688024543114886778167321),(1823,138551350526005),(1825,99517413482653),(1826,16913465397),(1829,810740296265924657),(1830,105565196886080),(1831,16643915829),(1832,139650862686333),(1833,17047683125),(1834,1860078459486142519),(1835,130870057148278909912268808),(1837,84628054283738580041015316),(1838,1121499673456353443),(1840,9187347846801680384164),(1842,26296534919090384597655577),(1843,1121499673590669460),(1844,11437233557518174822419),(1845,11437445230550093045801),(1846,869294245496037524),(1849,102816485318804),(1852,792320314347832160783813763101),(1856,824258248618221716),(1857,21269940117222110271084279698156814368),(1858,257508455162160218573373620232),(1859,869294244891959449),(1860,27417923819004332722244637584863264776),(1861,1139547608077148329),(1866,1139511323186667673),(1869,792320315381066004991190474777),(1872,6936804533563372544133),(1874,96718234970215894344990737),(1875,16979959965),(1876,812122821726079750340384202820),(1877,139102986395821),(1878,16980074669),(1879,792320315233275876871829381168),(1880,139102986395829),(1881,792320315233275876321805074477),(1882,96718530190178667668627501),(1884,16980353052),(1885,138553297174556),(1886,1117014211945234460),(1887,1139541012214628396),(1888,120960776216724),(1889,136903963254932),(1891,130300450308140),(1893,139654956810397),(1894,139104865722488),(1895,120960776290437),(1896,139101375668387),(1900,58493130974839546505876635378340069406),(1903,846777347407683732),(1904,119861130395734),(1905,111527244034444843116969992),(1906,1044959372927885475),(1908,139103053545536),(1909,792315780876008606474164371481),(1910,792315780876008606474164346905),(1915,127557107556516),(1916,109959283810345),(1917,129757540286501),(1919,119860459274312),(1920,990910678767403141),(1921,900812292571865128),(1922,139100838797469),(1923,17047724253),(1924,17047724220),(1925,9187325324954447282220),(1926,2072781),(1929,1786053),(1932,120960910557399),(1935,139102919295133),(1937,1139513522411446309),(1938,14832345235),(1940,14832074780),(1943,16980353120),(1946,136348099911745),(1950,111225344864155832655814697),(1952,1728709),(1953,9408663734191557648528),(1955,118211594100886),(1956,5030493192607359946244923663122552),(1957,16980476000),(1958,792320314938127971692275228719),(1959,119860458881048),(1960,1117023014346489900),(1961,9150346259616471482488),(1962,1116985627394588792),(1963,9150557945841522245718),(1965,99139628415845147576139784),(1967,129757540098181),(1969,99139628415845147576156228),(1970,138547123134529),(1971,139100838297644),(1972,1044959369370968197),(1976,9371761236095836373138),(1977,9187343339895195615257),(1978,1020101281576342133014721396765),(1980,9150400301163202388088),(1981,4056954869442607325415189937070228),(1982,10219793473103403728900),(1983,837768498280669245),(1984,810740300024127545),(1985,2596448044912322200130085485740073),(1986,2454429082889721525771291916050461),(1987,99516876472360),(1988,16912908409),(1989,9297987773347518365817),(1991,139103858819237),(1992,7379400247656378327068),(1996,55617340003333672759754888),(1997,55616971036922052972101768),(1998,99517749076121),(1999,1116992774420832313),(2000,815244452360765552),(2002,1139513522411446436),(2003,93089686439286747905204244),(2004,851283146057941036),(2005,38688024583650032807649300),(2006,136903694672025),(2009,1116981778298609784),(2012,7969817698090406273160),(2013,113945095817803035383988232),(2014,100617462030489),(2015,402938189067800922036604726386664038072329),(2016,1116992224464355448),(2018,13208413752811002978345),(2019,1139514620110077996),(2021,100059920670745),(2022,96718677692073663508447261),(2023,124258908332195),(2024,6715430087282637553718),(2026,74960190033167836387508344),(2030,828761848245592211),(2032,89464680079549716725309476),(2033,102816686710957),(2035,1116976274834137129),(2037,54709981492775205646696476),(2039,1116991674909204537),(2040,99516876472432),(2041,815240603197677592),(2042,76472896861219259547877522),(2043,9150449851755226136633),(2044,995397782834741403),(2046,529892742276383488166712385561),(2048,1139541012483768364),(2049,1116992224263053432),(2050,792320314938127972791786610705),(2051,792320313167218020417991319569),(2052,61151303012679763385051158056427454480),(2053,732897077432204853901338656776),(2054,9150341748867803717656),(2056,139102986403949),(2058,842272647731814548),(2060,1148516865388519449),(2061,1139529465330049181),(2063,120960775823493),(2065,846777897163456669),(2068,99516675170416),(2073,76169263440255200909238396),(2082,1139511872942653597),(2091,16980082784),(2093,1139540462862295221),(2096,408558903055024171581301923865),(2097,14631403698),(2098,16980025517),(2101,1139530565110104116),(2102,9297978736455878959163),(2104,74961997863638202978803864),(2108,9408681751889541742758),(2111,7084410014100092207265),(2112,12080586864),(2115,111528129518700475678392368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2624d5c58b0bcd 0x179c04281c71862 0x149424c8488935f 0x11540e58bd49367) (w 0x35c26c8a0d08a6 0x116c5ef40d78816 0x1af222ac98508c2 0x2a40a9445b8106)) (q (w 0x198427c8b5f164a 0x1ec01986db0012 0x2522054c40b0942 0x1834316868b0926) (w 0x189464489510c0e 0x256428e85e482a7 0xb5483f440b8b16 0x1ae435e8a15141a))) (q (q (w 0x136604285e70927 0x1ab227cc2930849 0x1494244451d9912 0x2cb402182768c0f) (w 0x262031c0630f46 0x1a3a13bc1d9038e 0x192c3a1460d862a 0x1d0e2b987408c97)) (q (w 0x255c54447a392ce 0x1ada4acc9671292 0x4d41f046b79e5e 0x26221f0c39b04de) (w 0x26224e6c9850d9a 0x4d423e48c5918a 0x27760308bdd0736 0x99e4ee82670889)))) (q (q (q (w 0x1a2c7b483010e41 0x42c09e844504d2 0x141c0e282670736 0xbe0178a36838b) (w 0x141c22386bd0389 0x4d41a8847c838b 0xe6c13381c504de 0x12946858156838b)) (q (w 0x112458041578aca 0x4d2133c1c51e86 0x11c44f9413585f2 0x4d400181c50602) (w 0x37cc07588128007 0x11f41228bdd06aa 0x99c1cd800307c2 0x2f741af4003826a))) (q (q (w 0xc1cd826500c2 0x380464a8988826b 0x4d409e802d16d2 0xc5498aad0736) (w 0x136c2e98946826b 0xe6c52341c589be 0xb409a81091ea6 0x996001839b028e)) (q (w 0x2f743518e0113e5 0xc014806104d6 0x99e1128e008053 0x75c5ee800313e6) (w 0xa6672802904ca 0xc492822508bd 0x4dc08585070212 0xa014c1350052))))) (q (q (q (q (w 0xa409a81091eaa 0x76c2c581468007 0x4d634988c28053 0x3d0a09bc4590131) (w 0xbd47cc41d78626 0x3a6074829a84cb 0x1e12134c2c30dcd 0x75e02d806103ae)) (q (w 0x23243498b6912d1 0x17a074c0e904d7 0x1e1202fcd3b015e 0x114448a8b2b01d2) (w 0x702057c96d0736 0x33c13541c18736 0xa3a074c0e90f0a 0x36fc6f086e71f36))) (q (q (w 0xc4c122821303ae 0x25b41cd80e9001e 0x16547d640af815e 0x160c020835281d3) (w 0xd7c59a868d0aaa 0x2bc08787e70736 0x1840ec814483af 0xd446c98b3884d7)) (q (w 0x75c057810f0736 0x2c4c2a7824a821f 0x15e4057839b021e 0x89413740af815e) (w 0x16c075813d058e 0xe6c47c410f8736 0x75c547879483af 0x2052087c10f0736)))) (q (q (q (w 0x43c46a824b0492 0x12841128032821f 0x1164282809f03af 0x16c075813d11aa) (w 0x1e52161c10f0736 0xe6c1ab82c31536 0x131c3ca410f821e 0x4241cd806117d2)) (q (w 0x285436042c38216 0x9bc05080990592 0x16c075822503ae 0xb0c14740a18736) (w 0x36fc7a190790dce 0x2843ca83130426 0x20840ab823111aa 0x234403180a71186))) (q (q (w 0x3e4084810b138e 0x2bc2a4839b021e 0x2862c5826a80c7 0x43e2df85b50011) (w 0x9e432486931f65 0xbf40318147043e 0x55e1cd808d098e 0x164058848d1ec5)) (q (w 0x42409987b500ee 0xe6c04684c705fa 0x162c0ab41338aba 0x896349806282af) (w 0x99410e80e90f69 0x4240858099098e 0x207c4c4426b8736 0x9ac0a285950587)))))) (q (q (q (q (q (w 0x55e1cd8157044a 0x141450a88f90ef9 0x87412484c704d6 0x1a4c1cd809904ca) (w 0x18c0ab81d9038e 0x3dec2c7814082af 0xc24076835b032e 0x2a420cbc3910216)) (q (w 0x3e0a112c3910612 0x1e2a124c3870d9e 0x86419d426b8126 0xb261c8830901da) (w 0x18e4317888d129d 0xaec2a342f581da 0xbe62c589791e5e 0x21d445b82e319ee))) (q (q (w 0x1a444c58e95083e 0xf5c4b682c905ea 0x3b45b28ab30676 0x225c59b8989070e) (w 0x1ae2164c3910612 0x132c021835187a6 0x78c15d80ad09a2 0x1144a181471f72)) (q (w 0x2d645a9855d0ac2 0x2acc018838708c2 0x1b441008b6507ae 0xe4419d82f9036a) (w 0x151a0f1c0ed0612 0x42415d8a090b96 0x3b419d8d1b044a 0x2522112c3090722)))) (q (q (q (w 0x78c31a82250b1e 0x1bc43b289f7162e 0xcec1c382f90da2 0xb8c184839101da) (w 0x10ac4858f8a83c7 0x3b45b2803108c2 0x89614983090722 0x96c1598639002d)) (q (w 0xd6c118810904ba 0x177421786f306b2 0x1f6c3b587330f12 0x24b44da81bd0356) (w 0x78c36887f510b6 0x47c112840905f2 0x2d941eb8031070e 0xe44076833b0402))) (q (q (w 0xb1200bc2e30612 0x86400b41e3814e 0xc241c880ed0676 0x8966368872802f) (w 0x2d8411482190ee5 0xb4429281b284b7 0x3b419d801704b6 0x5e0cb83910612)) (q (w 0x1e2a0cbc5b70bd1 0xf1c16880930a4a 0xd041118b610432 0x96e18483910676) (w 0xc4c1228ae31e85 0x3ecc02c4353801e 0x1dc6dc8bbf098a 0x35ca02cc39b05fa))))) (q (q (q (q (w 0x99402c80990b1e 0x1661cd805b043a 0x26408580eb0279 0xe6c02d821d04ca) (w 0x4cc70187768217 0x15c7d9813d01f2 0xe6c6dc862500b6 0x55c66d80af094a)) (q (w 0x152408580a700b6 0xa6a02bc94b015e 0x2b8c12580571ef2 0x1ed402d839b0216) (w 0xd4a02bc7b500b2 0x26241cd831311fa 0x18406d813c80b3 0x15c18a81091e86))) (q (q (w 0x15e02c89890736 0x87c13c8a430559 0xbf404f85250522 0x245463e8f4300c2) (w 0x26241cd83150212 0x15e449805700b2 0x3ecc0eb8077026d 0x87413280591312)) (q (w 0x15c3da805b0736 0x17a02bc89300b2 0x152413e80430736 0x1a346894043815e) (w 0x10e4c480431e86 0x208404788151311 0x2bc2a48043014e 0x1ad2021c2c31126)))) (q (q (q (w 0x16c44c3868f0be6 0x67c0558a0704f2 0x5842d0855d0b16 0x21c42128bf1085e) (w 0x295c0a1813d1296 0x149451188e706b6 0x3ecc08489151aea 0x22cc1cd82450f6a)) (q (w 0x38047a18061011a 0x166001891b1312 0x3d0c030826904dd 0x1ed44c4839b10d6) (w 0x38041cd805911f2 0x10e02b88930086 0x33ea02cc8931eaa 0x261c2928a571ff2))) (q (q (w 0x1d8c4e482571f66 0xba436981b508d2 0x21c400781a107b6 0x10bc11184250142) (w 0x3c084835b1e92 0x3d0c046806100b2 0x246c02189890736 0x15c45988930006)) (q (w 0xe021889304ce 0x10c001890b1ea9 0x260444989890736 0xdec04e89888007) (w 0x15e1ae85a48087 0x234202cc5211439 0x213448d80430446 0xcec02fc8930006))))))) (q (q (q (q (q (q (w 0xe3c18482452006 0x213448d804311a2 0x400a030c8930006 0x17c4738c4900b2) (w 0x2344184838f00c2 0x2134449891b0086 0x11f2001cc570006 0x69423e404383ba)) (q (w 0x370456a40438086 0x1862e185e680bf 0x1de45987f1116d 0x1e42047cb691165) (w 0x345c459409f81f2 0x12c4508800a8143 0x22dc52588990017 0x226c2c8808f10ee))) (q (q (w 0x42e41a88b3138e 0x22cc0858b6b113d 0x2dac459410b906a 0x17fc4be87728267) (w 0x25e47a5901f0bfa 0x28445985911e5e 0x55e2dc8afa826f 0x34320b0c5fd1152)) (q (w 0x173c42a81b51422 0x3c3425881610d5a 0x69636988b3116e 0x37d40ebc5cb1151) (w 0x69409b41dd8d5a 0x22d4099889f1906 0x164404788770216 0x28445989c71136)))) (q (q (q (w 0x22a2047c8b1106a 0x1e9a050c5b70b8a 0x1484401410b8da6 0x226c1c982948267) (w 0x10409988ab1b6e 0x21dc3ac88a50962 0x23c2c486a100ee 0x22d209bc8b3113e)) (q (w 0xe4c44c8137001a 0x4cc4558db71136 0x1d6425888a50082 0x1a8403b88771162) (w 0x23c2c4869d0c4a 0x4aa09bc8b3113e 0xe9414a41a59b6e 0x4de459813704cf))) (q (q (w 0x22cc35085891165 0x19740b04137826e 0x4dc45a869d1e96 0x4de45985891166) (w 0x1abc35885bd2001 0xadc4b041618836 0x39ac58384cf060e 0x3fc07d89b70dda)) (q (w 0x285c3f287110e2e 0x8ec45880530ada 0x189432383bb114a 0x4dc45988a10ffa) (w 0x3ee04780cd06e6 0x133c6f18bfd1799 0x804102820d09aa 0x2c1c3f28307056e))))) (q (q (q (q (w 0xdcc318823b1cd6 0x1822102c56d00a6 0x1304251848d04a6 0x22c431b850f162a) (w 0x1bb437282050126 0x285c3888717136e 0x228445280530ada 0x3ec04780cd026e)) (q (w 0x21543ac88771136 0x3ee5f388b302c2 0xe9401e8621116d 0x27a445980fb1132) (w 0x3d43b940fb9166 0x16e4454416193fa 0x9a6358820591ea 0x1b4c641859f1135))) (q (q (w 0x163430988b1149a 0x21dc09b81bb1166 0x23c07d889f00ee 0x1a9c1348fa9113a) (w 0x22c46418b9e84df 0x9a41eb826f114a 0x21dc1c288b7026e 0x3ec44f808f00ee)) (q (w 0x1dac18f8a6284d3 0x18dc0f287cd0f8a 0x15b402981bb1906 0x21dc45b81371162) (w 0x23c07d889f00ee 0x229207dc2691132 0x22cc07d82698eb2 0x9a613488b281f7)))) (q (q (q (w 0xb6446b83431135 0x6ec3e687c50ed6 0x21dc1c288b3026e 0x298a137c08f00ee) (w 0x1f34137876b157e 0x14c2b6863716ee 0x22dc43b82ed04d2 0x4dc363808f00ee)) (q (w 0x187203bc0fb116a 0x194c12942698776 0x3ec34a88b484df 0x3cc66442799132) (w 0x2dbc0d88855181a 0x22d409b86c7011e 0x9e41d2831d01f6 0x9f603b889f1166))) (q (q (w 0x408c0fa82bb102d 0x303407987ff134e 0x9f42d385b110aa 0xc7407d88b5026e) (w 0x9e403b889f074a 0x350401e427d9166 0x28f43d488ab0e7a 0x4dc287856d04fa)) (q (w 0x9e41d2808f00a6 0x23e03b889f1166 0x227c04789e910ed 0x22ca047c8b300ee) (w 0x99c04788a50b66 0x22d44598077113e 0x2a6203bc8b101f6 0x16344eb8ab9065e)))))) (q (q (q (q (q (w 0x1a4c44c408f8c8e 0x22da09bc07701f7 0x1dc43b86a7002e 0x22d43488076802f) (w 0x22647de801704cf 0x9f669b88b084f3 0xe3c54281611dbd 0xa462f783c482c3)) (q (w 0xa4214ac6cf1161 0x3d404b8161066a 0x58633c883501c2 0x125c54581d70a89) (w 0x331a14dc52501c2 0xf5c13e42ad8432 0xab2161c1af00ee 0x79c5c642d98536))) (q (q (w 0x148434781fd12f6 0x15bc2b48f2f1156 0x25c13e80770aba 0xcec7d283d701ea) (w 0x6bc14d82d9066e 0x20d4184904510aa 0x79e0b0887700ee 0x27420fec1af008d)) (q (w 0x7e214dc85518da 0x2d6482b41f988a2 0x168c16e81f914fa 0x3140948c8d01f2) (w 0x5941c4869718e2 0x3d9a0fcc62f035e 0x1c643ec86990d9e 0xe2445082c303f2)))) (q (q (q (w 0x21dc03b862f106a 0x584184829b116e 0x99c44c889f04f2 0x1b3c5fe8f4a83f3) (w 0x1c643ec86990da2 0xe2431781f903fa 0x58443b8077106a 0x99c14d889f04f2)) (q (w 0x22ac27688990612 0x2264184805903d2 0x7e619886b080b3 0x3cbc45585210a82) (w 0x1642ae856f0ad2 0x99c0f3883500ee 0x16644f889904f2 0x3cbc45585211575))) (q (q (w 0x1dc2ae856f0ad2 0x1fe45558c7083cf 0x7f453e827c83fb 0x5940d7805903ce) (w 0x20d418486970536 0x99c0b0887700ee 0x16644f889904f2 0x6bc4588a1114ed)) (q (w 0x21dc03b803110aa 0x26cc2a341e783ce 0x9f679785871576 0x58441a81e7116d) (w 0x226444f827904ce 0x16644c80590432 0x4b408882dd0c7d 0x401c5ac8467018e))))) (q (q (q (q (w 0x21dc1eb871b00a6 0xc241a088e7067a 0x1f6c377876b035e 0xe242b886d10d32) (w 0x1534458416180ee 0x21da0f3c20100ee 0x21540b081e70cf2 0x1dc31685490062)) (q (w 0x79e1c78a8e82c3 0x360458f887701f2 0x1bbc0b080c51556 0xc2436886990fb6) (w 0x1dc2b883890c5a 0x5860188855035e 0x20d40b085730aa5 0x2294135804102da))) (q (q (w 0x2aac2fb854482c3 0x1a3c7978f4b0bde 0x346c0eb42798612 0x17bc1848aab1576) (w 0x1a5c08f82790b32 0x1dc0b083090d1e 0x75e076825a82c3 0x16445b8161106a)) (q (w 0x2aaa0b0c89f1132 0x29ac19d80ed16ea 0x14842928309071e 0x1ad41eb8d3684b7) (w 0x215429881af1162 0x1dc1df81d32002 0x5c41a85230a4a 0x22ac2b2825b10ee)))) (q (q (q (w 0x227c03b81610a42 0x16445288990612 0x16634888b4802f 0x2e1a00bc077002e) (w 0x2fe08c80bf012a 0x275403b8693002d 0x4661898a1c802f 0x263200bc017116d)) (q (w 0xb5c13041618446 0x64010825e8537 0x16fc2da88a88033 0x22c212fc0770ad6) (w 0x21420542c38c66 0x97c6938521093a 0x15c42b588ab106a 0x97e03b855d0aca))) (q (q (w 0x4da16cc69300ed 0xc7e56782fd81da 0xdc444c8415113d 0x226c03b86990d26) (w 0x1b8c33e432f802e 0xd4e32885fd0bee 0x1c0c25c84a50d5a 0xcbc3ec87d70e0e)) (q (w 0x15042c5850f0d9a 0xc7c05388ab04be 0x1dc45886330966 0x1ac417e8f41091a) (w 0x182c15680fa863f 0x151480086890a4a 0x1dc18f82fd1516 0xc7e0e9833c85fb)))))))) (q (q (q (q (q (q (q (w 0xcbe03b82fd00b1 0x1dcc1aac30d01f5 0x10419080c106af 0x1a5c2cc85a50ab6) (w 0x5c03b832f0966 0x1da190c5230942 0x24600b889b0122 0x1dc2f783550d1d)) (q (w 0x24411f809286ab 0xd543b980c10d1e 0x40c29185a504be 0x20d453f85731156) (w 0xc8400b889b065e 0x1dca048c4a114fe 0xd5a190c5ef1afe 0x244190868f0176))) (q (q (w 0x24629184a100ee 0x1dc1bb82c31621 0x22da161c0171136 0x182a048cf130122) (w 0x3f3a190c0930cca 0xc2c55543558bde 0xd5e2a28355026e 0x74c305900100b1)) (q (w 0x1a242928523026e 0x4de048807706ae 0x22ac42a85211c39 0x26dc3b58b73168a) (w 0x10c416187d10fb6 0x294c458889f0d9e 0xcbc41a837704ce 0x4dc44e809100ee)))) (q (q (q (w 0x1dc07d80171136 0x12402784d48123 0x99e3688e78826f 0x163c44c80f31571) (w 0x20d4161c2fd114a 0x11ac1eb8ac50376 0x1dc1b886d11d5e 0x5c44d8431077a)) (q (w 0xa54757432f8b9e 0x2154197905707ae 0xcbe00b889b00ee 0x67c0d789ab1069) (w 0xf7413384631e5e 0x10c403b8371065e 0x25c2197c0171136 0xcbc45a43578d8a))) (q (q (w 0x1dc00b889b06ae 0x162c68a8f9c865f 0x31b45a2883501da 0x5c44d843106e2) (w 0xbb443b80770d9e 0x1dc82b80fb065e 0xb0a050c0a11162 0x192a07dcfc70b9e)) (q (w 0x2441dc88a50446 0x3f1c07980fb1992 0x1dc23086971132 0x124207dc5cf002e) (w 0x22942c78d9914fe 0x6ec41a82fd01ce 0x173c07d83d908ce 0x284368826710aa))))) (q (q (q (q (w 0x226c218807706e2 0x28603b8059002e 0x97c452826d1585 0x22c431386990aba) (w 0x27dc34988990446 0x26dc58688770eca 0x1dc1b880a10ec2 0xa5400b889b0862)) (q (w 0x13b4452426d80ee 0x29cc2dc8091055a 0x1a4c1e088990292 0x2292048c0772002) (w 0xab412484ed04be 0x5240b08a7310ee 0x1cd434983c11132 0x1d844db834701f2))) (q (q (w 0x22c413683710862 0x5c44d80770142 0xd1c07c87350122 0x10c41b88761136e) (w 0x1dc0508691116a 0x5e13680171136 0x5c53e8ac501f5 0x1dc34888b5077a)) (q (w 0x1ac434987f8802f 0x5c44e80770b72 0x151a00bc1dd2002 0x3efc805409181da) (w 0x3ee4de899e8143 0x15020eec5870f55 0x16212fc5210ae6 0x294a00bc077002e)))) (q (q (q (w 0x5c44f8415040a 0x126407a8542802f 0x1dc00b8058840b 0x135a00bc2d91132) (w 0x148408e4059808e 0x16c45b840778a4a 0xddc0d887d484db 0xab62b98554852b)) (q (w 0xc47542c38a42 0x1e1c009848885b3 0x173c50c8a8b0a8a 0xcbe5f98c2885fb) (w 0xd5e2b6856b1099 0x5644e8830d0fdd 0xbf403f8f130c06 0x173c2e880f312aa))) (q (q (w 0x164432d407f93c6 0x21fa17ec6e102b3 0x244c252837f1a12 0x1bdc32d8577007a) (w 0x1b8441e88bd1232 0x106c21088bd05fa 0x108437088bc85fb 0x162432d435b8836)) (q (w 0x284c17e841b06b6 0x2f4c42642fd802e 0x17a21adc31d1bd6 0x2b2448640a38146) (w 0xd7e350835d8b1a 0x3b021dfcac91235 0x2b2448688bd01e6 0x173c17e83bf06ba)))))) (q (q (q (q (q (w 0x2b2418e86f686bb 0xefc1ae82fd06be 0xd6c6f5883685fb 0x106c210864c86b7) (w 0x8f217ec2fd1426 0x1a24292852303a6 0xc3418787ee86bb 0x50470b814286bf)) (q (w 0x148c1af868e8287 0x151425085f70c9a 0xd7e32e89110a46 0x3d41958a1d0f41) (w 0x2444291835f01c2 0xa7432686ab0cba 0xd7e2e48c12853b 0x197c35685b70405))) (q (q (w 0x6ac0de84fa8407 0x17842ce85de837b 0xf162049056877f 0xf1e24084eb091d) (w 0xc461888b031331 0x27f47f58a650efd 0xf86348887287a7 0x5a205c5890d41)) (q (w 0x3ae435844258832 0x96454283d2888b 0xd861b0861e87a7 0x1d642bb8ffd1185) (w 0x7aa223c879106e 0xf3a22cce111396 0x1ae446a43cf88a6 0x3d3407d876088bf)))) (q (q (q (w 0x235422d845e88cf 0x119222dc8c3104e 0x1c0c369801b13b6 0x117e4db87610ea2) (w 0x19441eb90870035 0x11a636986ad0d62 0x2162da8085103d 0x40427082dd0dbd)) (q (w 0x318a235c0fd0dba 0x53616e8239029a 0x13040b48025020d 0x4440968ba31a82) (w 0x1eb453188d71b36 0x1dac37787330e7a 0x7943e687c50f96 0x15b428781bb0da6))) (q (q (w 0x9602986372032 0xf5c82b892f19d9 0x84289846a820f 0x1cf40978c991a82) (w 0x11b43b287150e5a 0x14c31b8afd16a6 0x215a010c4a50ace 0x840cf81af00c2)) (q (w 0x406445f88010d92 0x4466128f4a80c3 0x41c088806111a5 0x233c1a08025010a) (w 0x10401281331192 0x1a841da83410776 0x21e408f88cf0d3a 0x22f434b87f11c96))))) (q (q (q (q (w 0x3cf2012c45b0966 0x81c33382311dc6 0x18dc04983bb027e 0x350439e875a80c3) (w 0x18dc029850f00c2 0x163446480a71186 0x942ae85770b12 0x1fc480c88791c96)) (q (w 0x964678697117a 0x1944083cdf5118d 0xeec09f41119e1a 0x22e46db81698126) (w 0x1a040f2c667152a 0x18dc28780250222 0x15dc05388c9119e 0x79447f42dd8966))) (q (q (w 0x29c16e88d30d8e 0x9446785771192 0x275445c41e58966 0x22e46f48b0c85bb) (w 0x1af412c842f0892 0x7943e089b7004a 0x11c64bb893288d7 0x1304251848d08d6)) (q (w 0x7943e2873d180a 0x964287855d004a 0x79602988cf0c6e 0x21e2235c5b91bf5) (w 0x79601281e513d2 0x11c2244c6eb1a69 0x15dc464447193d2 0x13042468471094a)))) (q (q (q (w 0x1ea458c873d0946 0x15740d8826d0b62 0x1b1c02986370a1e 0xb9c00b8a7b11a6) (w 0x940f289e910f2 0x47c2234499919e 0x1ac0138004888f 0x1e4330851b0162)) (q (w 0x1004505844d055e 0x111c25781d108f6 0x60c45c84b3023e 0x21e41738c0d002e) (w 0x79416b88cf13d2 0x1ae4012849910ae 0x142c688c2800b 0x27a40d28878800b))) (q (q (w 0x23242c988c3004a 0x9416e80050afa 0x6c46b2826c800b 0x21e46db84b0804f) (w 0x339435088b9075e 0x96002845b004a 0x116c34e84b31ba9 0x944648ce7000a)) (q (w 0x3cbc4538704800b 0x1e6c50d40259e1a 0x5a2002c005106e 0x31ec2bd406b8cce) (w 0x1446a407984e6 0x134c1258642800b 0x5a651480168163 0x17920c1c0051701))))))) (q (q (q (q (q (q (w 0x3cbc69387410986 0x2324461818303a3 0x15742b785690ae2 0x179a0f2c00511a2) (w 0x172443342af9e5e 0x17142e342dd9926 0xa840bf42dd85ba 0x7120bfc0f3067e)) (q (w 0xcfa150c0f50a72 0x27f460c82a11ee2 0x66c0bf840b0543 0xbfc23f847905ee) (w 0xa820bfc3a50822 0xb1c0e481c30d7a 0x70e1d2841105ee 0x136c26f85d30815))) (q (q (w 0x27f460c833f044e 0x1a820e4c3a50822 0x7261d281c90a72 0x7248118aa11ee1) (w 0x104460c89fd0386 0x21ea0bfc17f074a 0xbb45ad41c39c46 0xa86216883c8393)) (q (w 0x1046db8ce71225 0x2364216883d121a 0xbde04e8832858f 0x1d8c2bd89c91c15) (w 0xf7c2188e7916c6 0x100608c9028875f 0x15b41c281bb0391 0x2a1c3e186a88393)))) (q (q (q (w 0x87c00b44478cb2 0x116e24a848a843f 0xcfa23dc093040d 0x194c103448b9f82) (w 0x8ec31282310126 0x218c31b886e8933 0x210c31b884a8987 0x148c27a8a08898b)) (q (w 0x384c760868d0a4a 0x85e10b8016898f 0x6ec08185631721 0x13461168cba8997) (w 0xcfa18dc0bb0635 0x29bc5418ff115f2 0x12e2269c4150746 0x22e225fc4bf05f6))) (q (q (w 0x23441b88f8100c6 0x23441c48837000a 0x2a8c34c4063800a 0x1e5405d81b289af) (w 0x309454582130a46 0x22b4043849709da 0x18d431988791186 0x1446888cf0126)) (q (w 0x14468869111a6 0x135c00288d114be 0x135e031800511a2 0x8fa083cf0d020d) (w 0x19f211fcb730206 0xce215cc6870572 0x20c226dc3370172 0x13ae1748eed0de2))))) (q (q (q (q (w 0x20f227dc58d1ca5 0x110c234415982b2 0x11a6425801705d2 0x197c7458df51e25) (w 0x1d8472a863c8a0b 0x5c23489910c52 0x1c3c4218505014e 0x1a74425858d0b12)) (q (w 0x10c434f83b30f7a 0x566324815906ca 0x3f32234cbcb15ad 0x18ec148450596c6) (w 0x14842928607014e 0x8b41828b1a8a0f 0x2c5c3e98f3c8a63 0x154e11480168a9f))) (q (q (w 0x156e32886590c16 0x160e2db85c51e9d 0x160c35645938d62 0x17f40ab8f4e8b07) (w 0x16247a5869d1e1a 0x160e32f85828b3b 0x167e2ce86931099 0x20da2d9c9d510a1)) (q (w 0x24ec7a7459f8b3e 0x3d2c1e081490cba 0x11943b087351e5e 0x1b3c204883b07ae) (w 0x20f4174859d109a 0x5c2cf8593082a 0x3fca0a4c84b0b06 0x160e12d86790232)))) (q (q (q (w 0x88441e83711072 0x1674426842f0292 0x1af42cf8593082a 0x160c41b414990a2) (w 0xe0e23082210706 0x164e42880311061 0xc4430885ef1fe5 0xbb434b83f316b2)) (q (w 0xc4620481491096 0x7f4221829f20b5 0x5c5778017063a 0x102422888830622) (w 0xc2442884611076 0xe0c4258697201a 0x7f62c985831066 0x148408c8ff31c25))) (q (q (w 0x2d64421855d1332 0x164c0fe83dd19fa 0x20cc425900d05da 0xe0c0a486970b06) (w 0x177417084e08233 0x20da0fecea5086a 0x2f0c08c829f8d26 0x29ec00b411990a2)) (q (w 0x17c422b8be085c3 0x464426839d10a2 0xe0e20f80168623 0x33042ff84430d59) (w 0x2134184817d1556 0x199c47f417d8232 0xe763b386b90e06 0x20dc35e842f1b0a)))))) (q (q (q (q (q (w 0x19d41eb8a3d02fa 0x52435082ed0da6 0x191c42183111066 0x214408c884d0d3e) (w 0x5f642585b3107a 0xd8c217839d08c9 0xc4441982ed0da6 0x21341cc883d10a2)) (q (w 0x211a1cec1490232 0x3142e787b31ada 0x20c475380171f4e 0x1f343b58749146a) (w 0xe7435d86671e7a 0x1b4c1b1862b0a1e 0xc4441982ed0292 0x21441c988371096))) (q (q (w 0x21340be8399107a 0x1d6442143118232 0xc4608c884d0622 0xf5c1ec892f0341) (w 0x20f441b88510622 0x21340be83990726 0xd3410343118232 0x3c347a7865313be)) (q (w 0x213418880930776 0x211208cc17d0232 0x3d3a0bec7cd0ed6 0x294a188c41511ea) (w 0x5a188c3110b72 0x26f47e2434d85ce 0x3df4069439d8fa2 0x389200cc0191cd2)))) (q (q (q (w 0xc4424d40d3861a 0x27bc791883a88af 0x1f6c4db873302f6 0x2a2224dc23b0fa2) (w 0x126c34c89990886 0x1b44425854f1086 0xee4348884f0292 0xd0434b8457107a)) (q (w 0xa7c317837504b2 0x1ee43aa87f6853f 0x1f444de86148887 0x259c544894888af) (w 0x160e2df8c928937 0x126e4c18f2f0935 0x18bc5c145938ae2 0x16ce3a1896a8b3b))) (q (q (w 0x126c25980410f45 0x29b414e8a608937 0xb9c17685bd802e 0x171611d8375060e) (w 0x171e02087431285 0x161c4ca868d0ea5 0x17142e385d183ba 0x171614f859d1e5e)) (q (w 0x1ee42aa8755179d 0x25ac4ec85210ae6 0x8ec31783750b8a 0x160c544449b8936) (w 0x160e4b5894d03ba 0x3cbc54480410e85 0x17142e889228b8b 0x22417945c59e5e))))) (q (q (q (q (w 0x126e348849a85e7 0x18bc1ba84430c29 0x41c46944438476 0x1234305868b1af2) (w 0xbcc6158de3018a 0x14c12c80171d8e 0x120c24084bc820f 0xadc10081070416)) (q (w 0xd040298307007e 0x260a01fc0ff0476 0x2c341a4803f12b2 0x1bbc3aa87071612) (w 0x1b4436687b90f6e 0x1a4434c869313b2 0x126c2b7859d073a 0xd0434b829f0886))) (q (q (w 0xfe11d862f06ea 0x260c46784d31231 0x1a6436886cd0d26 0xfc31783750d22) (w 0x25741008c6481ff 0x19fa083c4131d0e 0x82e328865f069a 0x4f423a80450535)) (q (w 0x1dd437a80a0827b 0x23fc34284a70a2a 0x3b642ef429b8d9a 0x18bc22b80fe853f) (w 0x2a244a640ff8476 0x15644b342b792d6 0x3f144de87c10536 0x8ec17584a30aba)))) (q (q (q (w 0x10dc27f83750c5e 0xfc08f80f90076 0x158425387750872 0x276201dc0ff0ad6) (w 0xa6e31787510dfe 0xd243dc87330075 0x8ec317837513b2 0x3b455c403b8536)) (q (w 0x25244c1840905d7 0x1bcc27042f3919e 0x31dc130851500aa 0x2c2417982ed0d0a) (w 0x1f0434886930342 0x18643dc89bd0e66 0x10c421c84370076 0x8ec31783750682))) (q (q (w 0x15ac2ae803f023e 0x2c34368829b01fe 0x2c3201dc3750536 0x26b202ac29b06ea) (w 0x3e244b5894d01da 0xe8c0a142f38d22 0x1e0c0768e13121a 0x11ac54443078a42)) (q (w 0x96418388c3069b 0x232420a82ea860f 0xbcc18389131286 0xdd4349834901f2) (w 0x15ac2ae803f0476 0xa6c01d80ff0ac2 0x2df40e985428077 0x147207fc3a301da))))))))) (q (q (q (q (q (q (q (q (w 0x162c79780ed1a36 0xec01f8693119e 0x344c4cd42eb9306 0x1a4417543078d12) (w 0x26e177809a85d7 0xbbe28b878d0141 0x15944ec89f10d31 0x29e21cec62f06ea)) (q (w 0x5c4b589131d7e 0xb5c5e88054886f 0x10e601f803b03b6 0x10e420c84111f11) (w 0xbac17380170873 0x197c14e86ae8887 0xb9c00b8443123a 0x1a4417582ed0887))) (q (q (w 0x139425b82ee88af 0x1f0404d867f0d0a 0xdd434c89d9137a 0xfc08f823b0c5e) (w 0x4022177c59d0076 0x1a1425a80a10f1a 0x26f438186190136 0x115c17787d10fae)) (q (w 0x47c11d862f06ea 0x1674175803b007e 0x38dc2c58ab88137 0x243448e841f087e) (w 0xe743498439117a 0xbb41738437002e 0xdd42ce809b04c2 0xec01f823b0c5e)))) (q (q (q (w 0x182a04dc69105d6 0xe8c17f40a1898e 0x24744c581db1f12 0x1b3c348844285df) (w 0xbba17fc2eb0136 0xbac04d86cf0d22 0xd3a177c03f0076 0x8ec31783750b3a)) (q (w 0x11341818042873b 0x16741304043812a 0x76c17f8145008a 0x5c1ce88d30746) (w 0x26c367891d05de 0xec348858b05d6 0xdd4317823b007e 0x1145a68348812b))) (q (q (w 0x3e408e80d9028e 0xe8c021858b012a 0xbbc00b839d11a6 0xd0448e898b03b6) (w 0x8ec317837504b2 0x1b3c348803b007e 0x10e17f82eb0136 0x3f74100859d04b9)) (q (w 0xfc11d862f06ea 0x2dc0a3409585fe 0x162c01f40b7828a 0x80c45740d98076) (w 0x36405b81db117a 0x2542ce8261008a 0x1b3c01d803f0476 0x10c317837505fe))))) (q (q (q (q (w 0xc0a04ac09b05d6 0x67423e84790832 0xd0406c8145023a 0x254021803f04b2) (w 0xdd42ce8261008a 0x2de17f862f0476 0x51208ecd5f0239 0x2dc48f811d0b16)) (q (w 0xd042ce8261008a 0xfc11d862f06ea 0xbac17f86cf0076 0x415a04ac0950136) (w 0x2540ed80b7853a 0x10c367803b007e 0x2da04ac09b05d6 0xbac02186cf0076))) (q (q (w 0x257c012409b8136 0x106400b839d184a 0x3647978f4b20ae 0xec01f809b0746) (w 0x9604a82eb0086 0x128c6f68bc720c5 0x10e3a886ff0c32 0x2563498c0300a9)) (q (w 0x9840228bcf0289 0x1674217847d05ae 0x8ec317837500aa 0xec0ed80250afe) (w 0xa6c01f80950746 0x2de218891e8137 0x154204dc09b00aa 0x3ac447a85a10b92)))) (q (q (q (w 0x262c83284091b5e 0x15421786910616 0x26c48380950076 0x3e4293906280ab) (w 0x10c274834b1766 0x10bc11d862f06ea 0x9dc2f3806f09d2 0x15435e86b905aa)) (q (w 0xec01f80250afe 0x2c342178723004b 0xee1ba87d1136e 0xfe21786bd016d) (w 0x262c34988e111a9 0x199c348803f0d7e 0x26dc586842f004a 0x1fba01fc3750fa2))) (q (q (w 0x28840798e431986 0x15624186168087 0x8ec267850f0e19 0x147c259870c80df) (w 0x1bc14f812104c2 0x261426784fd0f3e 0x1f643d687db0e66 0x10f41a08b091646)) (q (w 0x40c31789bd161a 0xec428856f0692 0x8ec1ba87d1136e 0x41c5bf403f807e) (w 0x18bc21787db0e66 0x26dc58680b7007e 0x1be11d83750fa2 0x169c172801900e1)))))) (q (q (q (q (q (w 0x8042a2825d03de 0x4f419f82bb033e 0x29bc346830d002e 0x2b8420a88cd01da) (w 0x2c2459188d50746 0xd2407c842f0682 0x2dc08f89bd00aa 0x1a4c11d89b7161a)) (q (w 0x1a444c5806f10ea 0xdd43ed87330e3e 0xec01f862f0fa2 0x10fc53787c88033) (w 0xee1d1841118ba 0x2a0c07f84a10909 0x41aa01fc3a314de 0x230c4648a890b72))) (q (q (w 0x1561798693007e 0x1054461834d1191 0x15ac2b082f300aa 0x3e2202ac55d0d26) (w 0x804742406f855e 0xa450780f9008a 0x1bc1d180ed1016 0x76c11d862f06ea)) (q (w 0x20da014c55d00aa 0x17142c1404583ca 0x1a642b781f10ad2 0x1561ba862f0d22) (w 0x1a4402a8311109d 0xdd434c8693008a 0x6434c80290c5e 0x26d2014c3750c5e)))) (q (q (q (w 0xbb42e18d0d035e 0x171448e82b70862 0x15bc0f885690b26 0x6434c80290d22) (w 0x99a02ac62f06ea 0x5244db88310ec2 0x20f4427817b2036 0x1a5c02283b900aa)) (q (w 0x1a4434982590682 0xdd400c86990aba 0x26d2022c0290c5e 0x1d8420f8e791e0a) (w 0x5ec44789b7002e 0x2ae202ac3750032 0x3b402a890d053a 0x15ac02280290aba))) (q (q (w 0x18bc1ba80190d32 0x26dc7ba89b480ab 0x230c0bd8431143e 0x1a642b58055117a) (w 0xdd431780190d26 0x26d202ac0450052 0x392c3b0835f0e4a 0x5ec44789b7002e)) (q (w 0x643498259117a 0x1be02a802906ea 0x107c55b82f90679 0xa74495407181da) (w 0x34540388017111e 0x3cbc4bc806f01da 0x6434c855d00aa 0x114014862f06ea))))) (q (q (q (q (w 0x15ac2b082f280ab 0xc1c050406f8aba 0x1c611480ed092e 0x1c44a685650b65) (w 0x1bfc30b84a300de 0x5ec4478751002e 0x11402a891d1f12 0x1a64348855d0052)) (q (w 0x8ec31783750032 0xa601581428033 0xae46c80af10fd 0x5a022c4850a85) (w 0xa1c00b40558552 0x1c6534801680df 0x27f48148fa10a19 0x138204ac963082a))) (q (q (w 0x3e8204dc43b0296 0x2da442540a193fa 0x246434b89850fe2 0xc2c19d40d993d2) (w 0x29c400a41078446 0x364727411d950a 0x2860509022827b 0x51606c86911301)) (q (w 0x88c19f86911281 0x3644c0813d119e 0xe9c840414781ce 0x51e06c8981028e) (w 0x250420e80ef1309 0x1a4c46781471096 0x260a077c0d91302 0x246407781451426)))) (q (q (q (w 0x51e348898281df 0x17a2077c36301dd 0x233a045c0a30116 0x28407783a1027a) (w 0x1a4c46781451282 0x19e2050c0d91302 0x1a4c467825b0802 0x1152051c0d91302)) (q (w 0x32245c68bdf0336 0x10ac0518f2f0d5a 0x51a077c9190142 0x1a4c46780ef083e) (w 0x124a077c0d91302 0x2f6400a414583b2 0x260200ac30d0656 0x4720a5c0d9028e))) (q (q (w 0x415c0a3411d9d42 0x3be07780d91302 0x1a644c181ed02a5 0x88c1ee856f0d22) (w 0x1cd42188693119e 0x39e43b289f70ec2 0x3644c086d106e2 0x28443780a311d2)) (q (w 0x4ec13a869882a7 0xcec507856b002a 0x33c52780ed1292 0x54c42583a7023a) (w 0xd1c1a280f90462 0x1d843b289b713ee 0x23a41b884311cf2 0x2404050886f0146))))))) (q (q (q (q (q (q (w 0x233c11180ef0da2 0x3644c089190d26 0xe8404a8146802b 0x3644c0813d119e) (w 0x255c7584015802a 0x3644c08693119e 0xaac00b4015802a 0x5600a814a812b)) (q (w 0x5a050c04d191d 0x104400b40a3a0ca 0x3be20e801681b3 0x5a08ec21b002d) (w 0x89c00b413b8456 0x51e10a8016827b 0x5a0a5c20f002d 0x101400b4153843a))) (q (q (w 0x7662068016833b 0x10aa0f6c65f002d 0x198c00b41ef8526 0x83e33080168407) (w 0xa3210ac293051d 0x108c00b421b8526 0x89e1448016843b 0x5a03dc07b002d)) (q (w 0xa9c00b42298546 0x96e14986648457 0x5a040c2930101 0x2eb400b4275956e) (w 0xa1e1498c8284ef 0x5a144cb2f002d 0xa4c674428d9466 0xa6e52c8016851f)))) (q (q (q (w 0x5a09cc139002d 0x2ca400b42a39b72 0x5de0bb8016854f 0x5a154caef002d) (w 0x2d3c00b42ab9c86 0xade7398016855f 0x5a16ace6d002d 0x3a9c00b42b18562)) (q (w 0xb9677b801685af 0x3dfa175ced1002d 0x2abc00b42ef8526 0x396072801685e7) (w 0x5a17cce33002d 0x207400b42ff9fc6 0xd2e75680168607 0x5a1a6ce21002d))) (q (q (w 0x206c00b435f8cd6 0x10061498532873b 0x28b2202c5fb002d 0x288400b440d8526) (w 0x106675580168823 0x5a20ec641002d 0x26c400b441f9832 0x10ae3ab80168847)) (q (w 0x5a117c293045d 0x2b9400b443790c2 0x68e0d180168873 0x5a21dc975002d) (w 0x317400b443d928a 0x11565cb80168887 0x5a22bcd79002d 0x2a400b443f887e))))) (q (q (q (q (w 0x1f603e80168153 0x5a235cf5f002d 0x1acc00b447591e6 0x35e06b801688fb) (w 0x32249c7fb002d 0x405400b400d8526 0x11de23b80168937 0x5a03fc29300fd)) (q (w 0xa4c190426584ca 0xbf614982fc8643 0x5a05fc293017d 0x10c00b417f82fe) (w 0x5e01d80168087 0x170c07985890a81 0x151c15d833c8077 0x3cc155868d0a4a))) (q (q (w 0x1624077803b0b86 0xa4e0a382ba8077 0x20e2253c3df1b8d 0x206415044b39ee6) (w 0x1f60ad807c896b 0x12c415780411bd9 0x12de2c48b3082b7 0x1046db874112d9)) (q (w 0x214444b894f11de 0xeac2c484b70962 0x12de20583930752 0xe9406c84770519) (w 0x2f408b428d896e 0x56c02088030ab2 0x102c1d583931662 0x244a08bc57d096e)))) (q (q (q (w 0x2cc408b890d034a 0xea443f82a10b12 0xa34205839311b2 0x69609e860682b7) (w 0x20520adc15b0255 0x12dc185874708a6 0x19cc47244538256 0x2cc408b8a5d1116)) (q (w 0xe4c09584530342 0x162420583ab0752 0x2cc452e411782b6 0x152434b82f70ce6) (w 0x162408b88e908ef 0xe4c25b83630752 0x131e0ad840b0756 0x326402385130b45))) (q (q (w 0x159c0a68d411722 0x1cf459888df0386 0x3a6c3b287150e5a 0x6bc26386c905da) (w 0x11dc41c885911b6 0x1a74312803b0726 0xea41d582f70b12 0x1a5c25b840b06c6)) (q (w 0x12c40ad83df022e 0x16fc00840478b12 0x10e43038abb1456 0x11c0d0830b0876) (w 0x12dc205858903be 0x1d8460d8462808f 0x45e218817b136e 0x39944b583510265)))))) (q (q (q (q (q (w 0xf7408b898305da 0x162434e84530342 0x1a5c1b183a905ee 0x21cc0d7839311da) (w 0x11c42784b70076 0x415c0ad840b0756 0x4ac59882c68077 0x102c1d4839310fe)) (q (w 0x6bc01040478b12 0x201447288db11be 0x1b2417686731072 0x2cc4020874314ba) (w 0x102c1b182f70b12 0x68402383930d2e 0xa3401d83d7033a 0x12dc20583a90322))) (q (q (w 0x213c0d78116829b 0xbdc1c9814d11da 0xe0c0ce81a1008e 0xd8c146803b07ae) (w 0x12dc20583a90322 0x19cc43741178d2e 0xe4c08b8859044a 0x6740d0804705ee)) (q (w 0xd8c146803b01de 0x12dc20583a90322 0xee2c484b10d2e 0x1a343038aab1e01) (w 0x5ca023c58d1576 0x277c789411787be 0x51c24a814d9266 0x24c0a6415b861a)))) (q (q (q (w 0x25c3e3414d8aa6 0x5cc07a8e2882e7 0x1a341878abb0b22 0x12c20a6c15b029a) (w 0x5342a989330a6e 0x218c4178830829b 0x118457984b282b7 0x5363cd814c8323)) (q (w 0x5ca0e1c6070d1d 0xcf20efc0110012 0x8f20d2c39d034a 0x10e4303428d8aa6) (w 0x181a163c19d0876 0x221a8c13d028e 0x53438543dd8b72 0x30e408b88ee8873))) (q (q (w 0xb1c1a8896d0342 0x124c34685230a42 0xec21c898b0d96 0x225c29d8851070a) (w 0x25a163c14d035a 0x30e420f89fd027a 0x53429d88510726 0x3d4250854286a3)) (q (w 0x107e186830f0efa 0xb1c20f8aab055d 0x10bc2824453829a 0x6820d1c1a30552) (w 0x21d42d881a3075e 0x107c22981470556 0xec21c898b0d96 0x225c29d8851070a))))) (q (q (q (q (w 0xd4447782c7035a 0x20ac0d041a3829a 0x29c4a781171b6e 0x68c2bb858d12da) (w 0x21441c2835111de 0x6b444b84930a76 0x53421c898b0d96 0x1d644a741178076)) (q (w 0x2cdc42889850392 0xf5c07788750b62 0x225c21c898b022e 0x45e01d814d035a) (w 0xc3448f80d91cc1 0x45c48f414d822e 0x3644fe86a48347 0x5360a681a3074a))) (q (q (w 0x68c1d280d90ae9 0x5360a6813d028e 0xf20d1c1171dd1 0x1d7c3bd8ee11b6e) (w 0x137c3d081390aee 0x2aec0238ff311ee 0xc341848cad064e 0x3d40a681170d1a)) (q (w 0xe94144413981c2 0xa2663f8d80829b 0x6c41b1826d10fe 0x2434363850f1cba) (w 0x24743d0885d09b6 0x16340a689190542 0x31408b803b0aba 0x53607980e101ea)))) (q (q (q (w 0x2652144c28916dd 0x21fc144890d0846 0x1b1c0d885b106c6 0x176442e84db1cba) (w 0x71448c82a1123a 0x3cc09c814d17f6 0xec06280f501c2 0x4e6358853b022e)) (q (w 0x53640b81a50a89 0x4b40cf85530085 0x217426087810dde 0x143c31b8053004e) (w 0x243436385630206 0x21fc25a88d91226 0xec48c82a1123a 0x399c78586b1022e))) (q (q (w 0x12341ce80471ada 0xcfa013c139029a 0x9c1d289fd0526 0x1e82013c139029a) (w 0x154c19e830f0942 0x9c08b853717f6 0x36dc49b4043873a 0x4f40538913067e)) (q (w 0x13c43d08577121a 0x1a2c346830f0a86 0x21fc1508043073a 0x399c08b88d91e16) (w 0xb840bf4043855e 0x2432021c0270086 0x1b1c43f82891662 0x247472e81b1096a)))))))) (q (q (q (q (q (q (w 0x68c3d0885d1872 0x2fec48c82a10bb2 0x3d407080f30a72 0x9c2d38043018a) (w 0xa32013c1170076 0x375c32885ef13be 0xe0c48e83d70076 0x3bc42e82a11232)) (q (w 0x3d407087a10656 0x10e08b802701b2 0x163401383310d41 0x36408b8043121a) (w 0x11e0478043804e 0x4b619d81311021 0x276458686770685 0x4b41d4887f00a6))) (q (q (w 0x330431484b511b2 0x154c2bd89b7137a 0x2dbc32887a50f62 0x11c486856d1bae) (w 0x1b1c0d885b10086 0x247448c82a110ba 0xf5c1c180d901de 0x9e01d8117004e)) (q (w 0xee185819d066d 0x10e2a981ed0c15 0x77a023c2fd05ad 0x5444841178026) (w 0x4e611d8556825b 0x28f40bfc69516d9 0x1a820d1c6c70d96 0x5fe36386cb02fe)))) (q (q (q (w 0x69600a89d514b9 0x7164c28b6b007a 0x11ec29687dd05a5 0x71434d84710126) (w 0x163405381a513aa 0x24645b581a302fe 0x1b1c4c280150d96 0x68e3778a1682ff)) (q (w 0x120d2c4850c11 0x7161f283e9004e 0x8240d883f91551 0x906120860883bf) (w 0x253a149c5b705b9 0xaa647788971b6e 0xaba032c0c700c9 0xaba155c30f01c2))) (q (q (w 0xb1e07a846b0d16 0xdb216ec48d1eb5 0xecc34f432b8e1a 0x21d43f888310663) (w 0x1cbc324869710ba 0xb040ad43518c92 0x56e1a888530eb2 0x81c49981fb1081)) (q (w 0x7ee32982d304a6 0xd44160c3bb0126 0xb3c038415b82b6 0xb3e00283d707f6) (w 0x3240c7854b006d 0x2c545c88c991b2e 0x14c2b68d311b36 0xbb442f88630986))))) (q (q (q (q (w 0x1cb438a81bb0da6 0x21bc53187650e7a 0xb3c3ac835110a6 0x20c442e80050682) (w 0x217c3fa8020806f 0xd44429886f05da 0x8e472b87b88043 0x8c247418f91ba)) (q (w 0x1c1c6a084bd09c6 0xb3e3958731134a 0x1bec2d180c91885 0xb3c5d18c99041a) (w 0x6dc0d384e10ede 0xbb4029818f0ace 0x3d2c00681ec8193 0x32401086c910e6))) (q (q (w 0x10409988691f22 0x1fd43ac84b110c6 0xd44429886f10be 0x162434e8625000a) (w 0x21741b18393006e 0x86418815b0732 0x841eb905707f5 0xe641c98005006e)) (q (w 0x1ac2010c36302b6 0x26ba01bc6a70526 0x8443a85950d56 0xa4c3564037806e) (w 0x21ca01bc6a7006e 0x21bc2ca80370016 0xe7c42c835110a6 0x217443a83ab000a)))) (q (q (q (w 0x21ca005c0210762 0x841d580050d2a 0x10bc4de82a4806f 0x29040c7c72902b7) (w 0x69e11d8209069e 0x684218845f02f5 0x218c26181a70696 0x21641b189030582)) (q (w 0xbb41d58005073e 0x2c437835110a6 0xec442e8875006e 0x21d43cd803d0042) (w 0x86345860a8017 0x5c41788189037d 0x1fd42188eaf068e 0x1f6c3b587d1136e))) (q (q (w 0x21c43678371136a 0x2f40e940378016 0x24c2648c730f16 0x5c675a886e817b) (w 0x21c2044c08918d5 0x21cc0c4c00b0d22 0x18cc4878862836f 0x6fe00588710c4a)) (q (w 0xdc4757816f1369 0xba442d827110b2 0x62443982251f4a 0x1b3c1e983d70446) (w 0x21bc42e800b10e2 0x83620483e082df 0x21ca138c00b10e2 0x116c0f986911fea)))))) (q (q (q (w 0xcdc41880f5012e 0x9c45b289fd1c62 0x9c600588710616 0x93c12e8aab1b79) (w 0x10bc18483590462 0x18d475a878910b2 0x1f6c399876b0d9e 0x2c4388387136a)) (q (w 0x9c6138885b05c6 0x38407a80971fe5 0x9c4437409781da 0x5be0b7885310ba) (w 0x5bc23a86910449 0x218a0b7c00b10e2 0x1c9c12180530332 0xe444188eeb0db2))) (q (q (w 0xf447578c6310b2 0x1f6c399876b0fea 0x18d43678363136a 0x90e176800b10e2) (w 0x90c25383d70fbd 0x9c642e816f10b6 0xee422d82270229 0xccc07680e1012e)) (w 0x9c415b843b0616 0x2c437816f04b2 0x11590ba 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,13540207406371123019780),(1,136351723749416),(2,16711581748),(3,9187298296758539427943),(4,14631403653),(5,16711385116),(6,344407131440039266652966861065246451539993),(8,14631403667),(9,14631403683),(10,1384560),(11,9298028307393767505964),(12,4722911475053365747753),(13,911158025053409143213663985712),(15,49851485795126144171606686325478227984),(16,129755526881444),(17,11363505130768479723525),(18,544996034964021289),(19,16711589932),(20,534850550531110929957402099860),(21,7084238822330750910504),(23,108314177724565),(24,140200014946461),(26,89466709302489007018934279),(27,25922238067795206961618925682400919576),(28,9335043413074439995444),(29,842274297536086060),(30,16711614566),(31,972883635002056857),(32,13423403111),(33,1139534963693494316),(34,7969939284834649260164),(35,16979828800),(42,6936768498718703976492),(43,1017934476763349170),(44,3122224118154710326504808592136288386691571732),(47,77076917049170455245963416),(48,338954138138315240577173096763186301181960),(49,98960409042996),(50,144294678931057040376681894124528865550342),(51,574464631308560197744541761668),(52,900812294115631236),(53,136902486122598),(54,900812294652559497),(55,102816082649132),(56,16980082732),(57,136901546942560),(58,13208377722364784074822),(59,116010691838103),(60,6004209808760252163568953045942313),(61,86321126219820),(62,544750443698973219149466198060),(63,1139514071965737005),(64,918820095353978925),(65,16040583271),(66,1148538315999731808),(67,15839338598),(68,33551602663442038795665414),(69,990901879922860128),(71,136902688022676),(72,990910678432129177),(73,1859686),(74,8707705475438841454636),(75,99516675170369),(76,11678236816),(77,4415679593490701402746927489742404079704997894),(78,9408379945285042110489),(79,3062923655733699649749763911893060),(80,732891937394493123879929847825),(81,16980025388),(83,14362935495),(84,475425498566497694902075301932),(87,100616656592982),(88,7379526392431913402470),(91,1144019862696714295),(92,105564190449728),(94,9334921799391491039334),(95,4340906128920235752770040612667437),(97,139104059981864),(100,692765815919953332004468208801923669254042232208398426118),(101,100066363891861),(103,99517144965267),(104,163418362088262686699541307398),(105,103366241050772),(107,9408681737044121247788),(108,106115557138476),(110,9371815287538977251485),(114,6789217060828159877164),(116,136901479833696),(119,103915996815404),(123,6641571046246063448210),(125,15237519568823499808815),(127,7969876251484510953618),(130,93696215524048504420229145),(131,842274297536127124),(133,96718234970215893875105821),(135,14832148576),(136,139100301402164),(137,118761685704851),(138,58035117765474503159521308),(139,119860458881089),(140,139100503080984),(141,963870386419859607),(142,99517145063468),(149,16710942816),(150,917544),(152,1062950679277109381),(153,136903627685984),(154,109963243364424),(155,180759195041038193900940091401),(156,8377170021392622074597237208834089),(157,11074052140),(158,99516876365868),(159,1071984269831225446),(161,534850550051423518200377278596),(162,1148523468901523552),(163,99516876611628),(164,139098422247448),(165,92919806844972),(166,8117450201325408256044),(167,792319407653467451461468618777),(169,92919806599212),(170,9334908288042517389469),(171,139102919524548),(172,626472922594984294845860192280),(173,124830999183119044483407913),(176,129754520166502),(177,116010960273563),(179,574472490544003414885435506790),(180,9334921797192467611692),(182,118210789040281),(183,7084378486152176123932),(184,792328777714013178726027993116),(185,729666712316706881),(187,34564086254850300066258477625709207596),(189,93695551342179360338010153),(190,913676822183012121045809627165),(191,136897855725665),(193,16912908340),(196,10470006812),(197,855785096552423587),(198,138549740380200),(199,89772150414294798416928809),(200,9187298296208715948089),(203,1139531116207931488),(204,110513066131552),(206,103916399665196),(208,1523770),(209,130869798970425820422840345),(210,8560307153887843991684),(211,42371434535452066497109891367599185961),(214,17047134377),(217,14094319718),(219,16912711708),(222,14462684238689358585862),(223,54710129039682555307933724),(224,55314776475501594624000133),(225,124256760643716),(226,136897586765883),(227,88521357598816),(228,279803768724151304958199013401),(231,88521223381088),(232,1139529467410587744),(233,116010624786578),(234,106113677893728),(235,12282405017),(236,139100906020908),(237,106113677860960),(238,14698487904),(239,29319144589005041095122969),(240,864779649611399265),(241,8781668110262699606118),(242,98962019614745),(243,824258248953847958),(245,792319408243763261820174262313),(246,16980484140),(247,9298023808194401501229),(248,13872528070707239002137),(251,92363339210797),(252,1139531664420413589),(253,9187523508077935788134),(254,65803276479373310033696693517390643206),(257,139104127393836),(258,972892981723308165),(259,1044959371652808806),(261,911200342216463721441476280361),(262,6973711532508801081372),(263,15906480172),(266,102266259726381),(267,11074297900),(269,95668988559405),(270,139100905775148),(271,11342749740),(272,864783497633407033),(274,6973684497164993396764),(276,130304812916780),(277,130304812621868),(279,8043699249428670226477),(286,129757540466852),(287,255042247670882124157942161433),(288,70126036443352095207604388),(289,30742068904935888688118589766014148636),(291,92919941062758),(292,36574175403855696391274537),(293,100616656707686),(294,127557913174197),(295,100616522457190),(296,842273747377504358),(297,70126036357782601903415398),(298,1144051209113960601),(299,14020088508101597437981),(301,138554371571757),(303,120960708673632),(306,55617339998826774261727276),(307,792318198727647835182758027293),(308,136905036955750),(309,115461003321446),(310,871548477895258297637697462297),(311,75264192578174449976909926),(313,136905170927718),(314,1139510222467006508),(315,66497856761725583470239788),(316,1139526166728056928),(318,9334957824338809749600),(319,139104865845368),(320,9335047916673933164724),(322,905332938656333926),(323,864753254150807593),(324,21269940085032042213910587688192516116),(325,911162558709700142109169147949),(326,1062973771504590892),(327,11476983853),(328,110512261333155),(330,299615645240548861401010249753),(332,6490688022392176597473290923352089),(333,972878686729740332),(334,1139516271525568576),(335,7140274777202093047804346660814878),(336,1121501872478748696),(337,8560118005451132543020),(339,13758652460),(340,76774169062905934485577753),(341,103366240919596),(342,118211594076256),(343,846776247694557228),(344,102815277228076),(345,5977434210898090623004),(347,102816485113900),(348,111225898279994892218925103),(349,108312969625746),(350,89464606297072073175277604),(352,136901412847718),(353,14429634656),(354,1071980969417031782),(355,1062952878300241964),(356,9371770247693338878017),(357,96718788228421267818389545),(358,138555109081141),(360,6752323574879495544935),(361,70126036357782601903390822),(362,869294245227429932),(363,16979828780),(364,136347495350312),(365,136349643415576),(366,99139628834688710021292040),(368,16980123692),(370,127557107482668),(373,139101375586348),(375,837768491099988013),(377,626472620068435594632261206060),(378,9371761225097766838313),(379,77075219791054494717378600),(380,1139510223473639468),(381,178125984538633),(382,139098757529645),(383,102816686710828),(385,139099563147308),(386,15638012006),(387,15235358873),(392,1139516820744765464),(397,6863008549520194945173),(399,7785372775353125339282),(400,9298077855236743807021),(405,32704555892359304951444958053441241052700133687302),(407,174243349399718708133714199318589193093145),(408,136904768299161),(417,71946574860353840919886549875855400968),(421,16980074540),(422,56826413392393993112879148),(425,7464513577571532650874958059978832),(426,14094393507),(427,1116976276981882953),(429,1116992775226851385),(430,15839420597),(431,6051239202691218448428),(432,9372067510009770352742),(447,279803768023161512760277540889),(448,864790092622274601),(449,139100905971756),(454,15637749862),(458,7674714822310257369228),(462,846776246687924268),(477,16712015974),(479,106390194929469434559594528),(482,139100771754080),(483,477431043625361412),(487,9408686257138100986026),(494,139103053643909),(496,138548935073820),(497,837768491099987997),(499,1067474071724490848),(506,309519165554831899202223972377),(512,6004068645810827948521499654430745),(513,139102986444987),(514,1121526062742052908),(517,16711614560),(518,138554371711021),(519,534854781291855219797137703048),(520,8117414157133615767596),(523,17114292368),(524,139102986395692),(526,842266049990410284),(529,950349691328954412),(530,139101174472748),(531,345768924061184374248707066315741210255385),(532,76472712416232191306178581),(533,107763481755692),(534,1121501872479477824),(538,792320314347832161333770911775),(539,97318121750572),(542,7121289988697903636524),(543,846776246687965228),(545,6936804533562298638380),(546,16980082716),(547,2596457948433226900589728927948841),(551,38688024543113237846294548),(554,139100771057708),(555,5030488246590375278706099909460012),(556,20771479613848891484141363119197184041),(557,124804368728166),(558,3088713),(563,2596428235152163942233882963140655),(564,1139513520599269400),(565,129757539770412),(574,1139531665762648108),(578,108312768168068),(579,76470535493303298679119928),(580,21269940085032647230362346397251141654),(581,74960337620640570794983544),(584,14631379141),(586,15235047526),(588,1121454035267035175),(589,842272647463206956),(596,179227241136199),(597,118210990497894),(598,139654688456806),(599,140203772993638),(600,16711876710),(605,34154847867463557793947673),(607,812186592599917373381338013766),(610,900803495404576792),(613,21269615541711422272578462068466982920),(614,968389382095683686),(616,1116992225404035192),(618,163424709612943488351884935172),(619,1693452421843918900),(620,1148538865755619424),(623,120407396073604),(624,1783450743219552262),(629,53172284263667266315122735445707259949),(630,13490225254),(631,8560284664479895593096),(633,124258572599437),(636,7084401006900703100973),(637,139652540997685),(639,1841997538375368710),(640,1837526928123854914),(641,129753714810982),(642,2535556245423401072968342272548893),(643,7785422308351151210598),(645,871548477895258297637496496160),(648,257520847316024669460018413585),(652,115460667629670),(653,114912656949345),(654,139102986649712),(660,16912351285),(661,136903963369668),(664,1017924028852117606),(678,36574175336301700571234329),(679,36574175502952481117708329),(681,12148056108),(685,8338811126357873795181),(697,14564384864),(701,136905036693606),(704,262470491963644309505084358662),(707,14564270176),(708,16711884896),(709,14563876960),(714,136903761535072),(716,9150562459340244189281),(719,1139509671972569112),(730,14832853088),(734,1139531660124487724),(735,14832738400),(736,139101979877478),(737,14832345184),(745,9298154428527721807969),(746,2150175607069896720337866078683142),(749,16644472957),(753,121510598811744),(755,120960775880800),(757,15089873537195483340806),(758,136903694680166),(764,14622988718104872805160619947348664340),(771,14161297540),(774,124258908299411),(775,75262421429518648862384231),(781,7933005275287042408550),(782,129757942939750),(785,136901479964774),(798,108862993907814),(802,115461003173990),(809,136904768544870),(813,1139547609419481152),(823,1648378493627318318),(824,124259243827347),(825,37783101291024319775170601),(828,100617462030484),(829,911161652015353446086694477872),(859,139104060145760),(874,1017924028046975122),(875,14351864145614343290884),(877,8080520683829603762316),(878,14647012050793696116740),(880,136352327270453),(882,3481929),(883,801734203301724323),(884,118761685852262),(886,3481897),(887,3547417),(888,792320314347832159134009368605),(891,9335174003169781252160),(892,3219725),(894,1139522869400862867),(896,15827770334388765138966),(897,3481969),(899,3514697),(901,139654956752940),(905,17114292327),(906,3449113),(909,693275741144415467583658205204),(910,3350811),(918,3449129),(921,3547433),(922,3383611),(923,3416365),(924,828761849185206425),(925,3547437),(926,3449161),(927,1135012671696379957),(928,14497276102),(929,14430027872),(933,1860017436120891414),(934,139101174407264),(935,3449143),(940,2040009),(942,3350847),(943,900808995714924616),(949,3547457),(950,3252551),(951,3252549),(959,729668911339962396),(961,118761349914757),(962,963859390498111574),(965,124258908299445),(967,3383639),(970,810737003167514676),(972,871547570758171728896317726749),(976,864780198695960640),(979,792320314938272089628928712733),(982,3514721),(983,819744202422255670),(986,1116981777828708472),(989,115461003223142),(991,1837529677976879150),(996,1134996176338190460),(999,9335101943376652968084),(1002,36574175444402937182748704),(1006,124258908168355),(1007,103364563009564),(1009,815249400095998013),(1010,217894373905014531829954412552),(1017,75262716581912034411331648),(1027,1121505170209136742),(1028,127556839186595),(1031,107763482263654),(1035,120959433859220),(1036,9187343339895665401881),(1040,108863933456486),(1041,1121496923871846502),(1060,1071980962973802535),(1074,9408960979462403858485),(1075,119860458913820),(1077,1148520721666203814),(1078,111229993457179255739383856),(1091,1612380482799722566),(1092,792320314938127969493184798752),(1094,905323041172652134),(1105,130306222432404),(1120,120409074065540),(1122,139654890193025),(1123,119860459110452),(1125,869294245227552916),(1131,792320314347832162432544219161),(1137,119860459126838),(1146,16980222140),(1149,16980336828),(1151,911162558709727160407928733737),(1153,16711753881),(1160,119860459208768),(1163,846814764497410848842261913670),(1169,963880281621602393),(1171,1144024266716422233),(1172,17047724268),(1177,136902352339046),(1183,129664636426233060046438408),(1187,120960910557388),(1192,129757942677606),(1193,2454451367926048846935792969555993),(1195,16980353136),(1197,136354073247864),(1201,1139516820744904867),(1202,2454451369135565065962815947735085),(1207,139103791849574),(1209,812122821726034709945124069384),(1212,139098489774176),(1215,136902688121013),(1222,129753714819174),(1223,1116991667996926007),(1224,792320314938127972791786840109),(1225,1139531666500952212),(1227,8117531278209301880921),(1228,963853891261964377),(1230,810737003167514745),(1232,96718677692073662367473689),(1233,21269757464107774800852710430609768456),(1234,3416373),(1236,139104060186805),(1238,118761685852308),(1242,1693439229918904348),(1243,3383607),(1244,2629943),(1245,255035295425023585710525194272),(1246,3383655),(1247,136904768397481),(1248,124259512311955),(1249,136904768413877),(1250,16711614617),(1251,16711606425),(1252,3416445),(1254,139654620782689),(1255,3763523139640452431888),(1257,120960775823507),(1258,17114341559),(1263,15168397490),(1266,14429905049),(1267,120960776290509),(1268,16711688361),(1269,792320313167218020418461081625),(1270,100065961246871),(1274,15168061587),(1275,3449209),(1277,316932297389270080358034178070),(1278,103366442524819),(1280,2596457946921811353640012016230425),(1282,31133049917339089525587993),(1286,140200551866512),(1287,972878686729830548),(1288,2089023),(1293,16711360614),(1294,14094319779),(1295,139101711081625),(1297,77075773269958246540673171),(1298,77075773301490041740353689),(1304,17047437516),(1306,792320314347832159134344937501),(1307,108314177724548),(1308,869297544567750809),(1309,139102785077397),(1310,16711868600),(1311,127556503503011),(1314,99135754568056224639819793),(1318,136903694672053),(1320,833265447134494760),(1321,139102986444981),(1322,136902688047257),(1325,102816350765168),(1329,96718234970215894344867865),(1331,1121496924677284002),(1335,869298094323474579),(1336,846777897163366547),(1338,732894659248524229666949767173),(1343,120960977666196),(1344,17114341563),(1346,846777897163497635),(1348,14765711561),(1349,139102919360660),(1356,136904768561336),(1358,118760410349715),(1362,316949224232393642728898199577),(1363,828761849185247380),(1369,7932928714643803938964),(1370,127556839047321),(1373,990910679371653282),(1381,828762948696719423),(1382,702632468490493980),(1383,120960708714644),(1384,8560118009301034016901),(1385,2292152467645554676622701224992788),(1388,16980074653),(1389,299615645498825792032363225113),(1390,139102650605721),(1392,1139516820744978585),(1396,2596309379608474481973849087016980),(1397,129757942816931),(1400,2596309378097206504466524886245396),(1407,127558516809861),(1409,15168364722),(1412,170436516577287),(1415,120960708944025),(1416,113643749955250746483474457),(1419,13872496532315708071977),(1422,3088665),(1425,11437247068867953811497),(1427,732891937394506636878170759173),(1433,136903627563161),(1435,16711590041),(1437,17281748935912820717339926705188552712),(1438,2292130184724847454198364400459796),(1440,113643491664804918537494584),(1441,139646634762305),(1442,792320313167227029267520135193),(1444,871543943390394556651951104032),(1445,2695489),(1451,2596448042192239105996070062522400),(1452,2454429082889721525773491677560861),(1453,18777313062001057206856291759597944864),(1456,100617461899397),(1458,846777897163571353),(1460,16711491737),(1461,16711688345),(1463,871548477452536442067221741593),(1468,215421214094099937019488895001),(1471,17047126137),(1472,138555109572660),(1474,17047715961),(1478,16980336794),(1481,17047126141),(1482,17047715893),(1484,316932297389292599456018251808),(1489,89464679944441726964629529),(1492,1540314091594899526),(1493,693273021577830176428195479560),(1495,12618009845614873600070),(1496,138550545711225),(1506,819747499278802997),(1515,3023145),(1538,99136086609449551411879961),(1541,111229919737759704090804272),(1543,2292174757820739162940200003551238),(1547,9297974263098257735804),(1550,97020134343202075430125576),(1553,136904768495799),(1554,1139541012483833908),(1556,732894658104826098746225098777),(1558,21269940112270350409158223820442959880),(1559,99139259480963673854910532),(1565,139104060407869),(1566,1044959371854258309),(1568,9187343342102675169341),(1572,64684320575458385446764693),(1573,573066081850892548735194810884646171254792),(1574,9297888682611179692156),(1583,136903694557337),(1585,792320313167218022068265541673),(1592,614076294861681134167680811156),(1594,1139514621720789020),(1604,139104127500400),(1608,792320314347832162433349648409),(1609,138553096503420),(1611,11437247068867953680409),(1615,732891937394538163725098360867),(1616,540417582215828345356596821566431277760518),(1617,3772827801924709484113824456089625),(1620,98967321780264),(1624,1116991674909138969),(1625,693275741697817797491660365832),(1628,124259512262803),(1629,1116992225403764856),(1632,1121496924677243028),(1636,846777897163325484),(1640,1612420065218322502),(1647,1135044010932404264),(1649,3023169),(1651,16711868614),(1657,1116961435118215229),(1660,945866435820986516),(1662,2454429082889168123451280391012381),(1673,115462211051653),(1674,120960776036500),(1677,139102919524500),(1683,120960776331460),(1687,732891937394529156525843619848),(1689,118761350266901),(1690,871548477452536443167740338208),(1691,36574175403855696256901152),(1692,792320315380849830560816013353),(1696,812122821726039217393512292360),(1697,139104865452152),(1698,9187379368149975875736),(1702,16711606441),(1704,316941969976585270539126964294),(1705,12138380987250208456726),(1706,792320314347832161333569462289),(1707,1139529466135158937),(1725,981896881436541108),(1726,31133049917339089525612569),(1727,120960977117331),(1729,1139547061073166456),(1730,792320314938127972792055275561),(1732,138547122937921),(1733,109413689352324),(1734,864791196094234681),(1735,864791195288018997),(1741,84628386370172851560062996),(1745,7084364974254185283648),(1746,7084364974254520827968),(1755,3800421132487614603289),(1758,828761849185075237),(1768,56825417187140972093513861),(1771,309519165960682791220285775897),(1776,828762948696850591),(1786,16980476123),(1790,1116981778567045240),(1792,1116993324915392632),(1793,1860035030454681622),(1794,15237474524030059487254),(1798,732897075956465328004574511129),(1799,221503636490463051304178511962529654795622759914405894),(1800,114852565058374337016070204),(1804,136905037152457),(1812,120958292754565),(1814,136903963328713),(1820,38688024543114886778167321),(1823,138551350526005),(1826,16913465397),(1830,105565196886080),(1832,139650862686333),(1833,17047683125),(1837,84628054283738580041015316),(1842,26296534919090384597655577),(1845,11437445230550093045801),(1852,792320314347832160783813763101),(1856,824258248618221716),(1857,21269940117222110271084279698156814368),(1860,27417923819004332722244637584863264776),(1869,792320315381066004991190474777),(1874,96718234970215894344990737),(1876,812122821726079750340384202820),(1881,792320315233275876321805074477),(1882,96718530190178667668627501),(1884,16980353052),(1885,138553297174556),(1886,1117014211945234460),(1888,120960776216724),(1889,136903963254932),(1893,139654956810397),(1894,139104865722488),(1895,120960776290437),(1906,1044959372927885475),(1908,139103053545536),(1910,792315780876008606474164346905),(1916,109959283810345),(1917,129757540286501),(1919,119860459274312),(1921,900812292571865128),(1923,17047724253),(1924,17047724220),(1926,2072781),(1929,1786053),(1932,120960910557399),(1935,139102919295133),(1938,14832345235),(1940,14832074780),(1943,16980353120),(1946,136348099911745),(1950,111225344864155832655814697),(1955,118211594100886),(1957,16980476000),(1959,119860458881048),(1960,1117023014346489900),(1962,1116985627394588792),(1963,9150557945841522245718),(1970,138547123134529),(1980,9150400301163202388088),(1985,2596448044912322200130085485740073),(1986,2454429082889721525771291916050461),(1987,99516876472360),(1991,139103858819237),(1999,1116992774420832313),(2003,93089686439286747905204244),(2005,38688024583650032807649300),(2006,136903694672025),(2009,1116981778298609784),(2013,113945095817803035383988232),(2014,100617462030489),(2016,1116992224464355448),(2021,100059920670745),(2024,6715430087282637553718),(2026,74960190033167836387508344),(2030,828761848245592211),(2032,89464680079549716725309476),(2035,1116976274834137129),(2039,1116991674909204537),(2042,76472896861219259547877522),(2043,9150449851755226136633),(2049,1116992224263053432),(2050,792320314938127972791786610705),(2053,732897077432204853901338656776),(2056,139102986403949),(2063,120960775823493),(2073,76169263440255200909238396),(2091,16980082784),(2096,408558903055024171581301923865),(2097,14631403698),(2102,9297978736455878959163),(2104,74961997863638202978803864),(2112,12080586864)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89e24d841d012d 0x532138cf2f04bd 0x273c2d384b9091a 0x143c0dd888916de) (w 0x116c347429384e2 0xa4c19380e101ea 0x148426688630ae2 0x40141a3886901f2)) (q (w 0x41464b8873044a 0x89c42d86910862 0xe3c0df883110b2 0x26dc08a8853074e) (w 0x1c1c3ed876b0fa2 0xd8c4da87d90f5a 0x21c443786cf02de 0x214a08ac85d0016))) (q (q (w 0x3ad41218859071e 0x26d43ed876b07b6 0x6fe005887106c6 0x21cc75c81f902dd) (w 0xcf40f98ff483f3 0x3c24a830d03f2 0x216c0c488730812 0x5bc4378115037e)) (q (w 0x181c0d941f390ba 0xc2c04b833d045a 0x624439840903e6 0x21bc08a81bf10b6) (w 0x324208ac16f10ba 0x41443482710da2 0x26dc204885b0862 0x26d43ed876b0fa2)))) (q (q (q (w 0x4161eb800b10e2 0x4540b7c69310ad 0x21c208ac00b10e2 0x215c0dfc00b0d26) (w 0x166c607819683e7 0x219c33686690a12 0x194432e867f0d0e 0x21c4313885f0fea)) (q (w 0x2b3443841f98016 0x8fc01b42278016 0x21641b8843108ce 0x1d0c434856504f2) (w 0x77442d88630082 0x219c1e283d70a46 0x21741138f0d20ae 0x21c408a886f0c4e))) (q (q (w 0x6dc0df88570016 0x214c7de8858806f 0xe241c383711062 0x396a0dbc00b10e2) (w 0x1b5c270870901aa 0x28446b8b270dba 0x2cc16888310ade 0x9743bf8239046a)) (q (w 0x1fd41008219045a 0x1dac01b822710be 0x26d43ed87330dde 0x18bc0df8857036e) (w 0xb8c08a800b10e2 0xa62050c85d10a6 0x3a0419e883107ae 0x89c33c88530142))))) (q (q (q (q (w 0x26d43ed876b006e 0x2c438885d036e 0x2860df88570612 0x125c30581f910dd) (w 0x366c4398e5b10c6 0x45417189a111ae 0x1f6c377876b044e 0x6dc4da87d70e06)) (q (w 0x8642f781e1018a 0x20c42b7885d012e 0xdc0df885701da 0x214a06ac00b10e2) (w 0x4a407c80d503ce 0x25c41881bb0ade 0xdc05080c501da 0x6dc4da87db0dde))) (q (q (w 0x21c442e81bf10ae 0x3ec26a40a18016 0x18b4024804f10de 0xa44097812910c6) (w 0x86442981bb0ade 0x25c06a883103d2 0x45442f80c501da 0x1f6c37787d1006e)) (q (w 0x6fc42b81b7136a 0x2164005887110ba 0x5c442d404f8142 0x41419e830b01ab) (w 0x1dac111869110e6 0x21c40db89b50fb6 0xafc19540fb8016 0x235c1a18053009a)))) (q (q (q (w 0x18bc17180250476 0x6ec2b780fb10a6 0xdc11381150fea 0x1dac3e889bd136e) (w 0x215c0db89b50fb6 0x2c438885d037e 0x9602780a110b2 0xc2c100820d0679)) (q (w 0x5ec11d885b04ba 0x26dc08a862f05c6 0x26d43ed87330fa2 0x21740df8857036e) (w 0x28442c800b10e2 0x41c06a4037809e 0x20c401b8853074e 0x28442c804f004a))) (q (q (w 0x6dc4da87db0ed6 0x2c43881bf10ae 0x1a2c235402590ba 0xbe40f682ab0efe) (w 0x1a44439822504ea 0x7cc012800b10e2 0x143c2b584c0806f 0xc24211868e809b)) (q (w 0x21c4235816f0aa6 0x25c0b7404f8016 0x2c438804f0bde 0x13e01b802510ba) (w 0x108c050c30d1439 0x5bc07a809701ab 0x45400c8853043e 0x216401b8025044e)))))) (q (q (q (q (q (w 0x2c438885d009e 0x2548388aea8033 0x215c076809705fe 0x13c00c885b037e) (w 0xdc012885d0016 0x640f683e08033 0x660058871004a 0x3fa012c52503a5)) (q (w 0x125c2c780ed153a 0x13e2b98112806f 0xd4a04ac1890fbd 0x1c0c3ec8707185e) (w 0x5ba07dc48d0fae 0x21cc00c846118ea 0x2c43880950312 0x6631b867a8017))) (q (q (w 0x2c1d2841301b9 0x105451d40959312 0x375a06ec3a50d42 0x3744c5865907fa) (w 0x9c34f8647129e 0x2544c483a5130a 0x375c047894e81bb 0x2614013865907fa)) (q (w 0x10543e7869e81ff 0x3741d280ff1316 0x28fa04ac989012a 0x125c54c80970666) (w 0x19206ec647011e 0x2e8c1df85af0caa 0x7242b6801b0e36 0x3744a786370a1e)))) (q (q (q (w 0x1c5439687030f5a 0x1bc43b287670ed2 0xb9c49e882d07e6 0x26244c286d3004e) (w 0x6ec0d68897070a 0x1fa032c095123e 0x338c33d407f8842 0x262c32c89a101ff)) (q (w 0x23c4a7863700fe 0x6b444b898505ce 0x19400580f3004e 0x1964c48095123e) (w 0x23e48f83a50815 0x25b405382a90959 0x29340208ce7012b 0x3742c481ad0256))) (q (q (w 0x1964c48065011e 0x26240328b3710a1 0x23e0ea800a80cb 0x1a6034808d00ed) (w 0x45a03bcf0714a5 0x254c32e892703ba 0x2c56d81af1e96 0x28c03b891f00fe)) (q (w 0x225c42889850c6a 0x3e0a051c065035a 0x1b3c2b28907016e 0x26144b6894f0812) (w 0x34545878ec1063e 0x25e42c58f2f0a82 0x23bc44b8065070e 0x28c07681ad0592))))) (q (q (q (q (w 0x1c2c03f800b07e6 0x25b205bc077123e 0x15742b0894f135a 0xfcc05b8b5919fa) (w 0x3b403f82e30016 0x247c1c382f50e16 0x6b444b80a300ee 0x1960328b8500ca)) (q (w 0x6d4227407796fe 0x28e0328b9280ff 0x2e5205bc55f1d51 0x37603288d51e12) (w 0x7b442886250019 0x271c350869d0962 0x261403288d51e96 0x253c0f68e18801b))) (q (q (w 0x33438d8fa7020b 0x41e03288d506f2 0x12e43278023078d 0x157c307850f0036) (w 0x253c4b688ff094a 0xe7c2f68a5513ca 0x1cf4381810710a2 0x1d943b389a50e2a)) (q (w 0x1e9c2d785ab0ec6 0xde42308259001a 0x2614176806511aa 0x262406e83d70b4e) (w 0x7b41048e388047 0x8c12a86ad10a2 0xbb4230806511aa 0x262c2d38989130a)))) (q (q (q (w 0x41e7d689888047 0x1fc78382890209 0x214406681af001a 0x11844c58985020e) (w 0x8c03288d506f2 0x2d6c4a741059312 0x21440d7858909f6 0x8c082855d04aa)) (q (w 0x2354230837905da 0xf5c4c4898500ca 0x12ec4a7402381ba 0x261403288d50eb2) (w 0x4142c88850820b 0x247c21283990d42 0x374051898b0046 0x8e47780771312))) (q (q (w 0x247c06ec41b1d95 0xb9c32c8018820f 0x28e051898a8033 0x41e011800b020e) (w 0x157c246809f0051 0x17b40068d57094a 0x39c4c2839f04aa 0x287c4a78add12da)) (q (w 0x118412c88ef1ca6 0x2c083806511aa 0x2e52014c0a30046 0x2c03288d505ae) (w 0x362c4800c813f 0x18dc4d181138376 0x1184761894f00a6 0x23541f6898506f2))))))) (q (q (q (q (q (q (w 0x44c227411580ca 0x1a4c4c48115018a 0x235442884610b9e 0xa404f8b9500ca) (w 0x2354011800b020e 0x262a011c8ef00ca 0x261472886d3001a 0xa62308b431312)) (q (w 0x19446a81051ca5 0xe5c0398e52813f 0x2732039c06511aa 0x27c4288073138e) (w 0x102a039c029123e 0x247c02388c50732 0x11e039800b0052 0x261436380dd1315))) (q (q (w 0x1cc0058029123e 0xb8448f4029808e 0x5fc4c2898b0da6 0x1ac2023c029139a) (w 0x109435081690bc6 0x11c014800d0732 0x19446a8e530146 0x2a006c8ef0046)) (q (w 0x353472940238b86 0x225c477806511aa 0x2bfc283400d801a 0xe3412580930f76) (w 0xbf400540299042 0x2b64005404787f2 0x36c2928cf880e7 0x11a04fc4970daa)))) (q (q (q (w 0xb5c005404787da 0x376078835e8147 0x3c2448f83d7084d 0x262403288d513d2) (w 0x16b4708410580ee 0x24c1b041078cae 0x17f40ab8a308227 0x162434e8f4b0cba)) (q (w 0x1a544c580771312 0x55a08ac06511aa 0x44a095c69d0bfa 0x21440538095020a) (w 0x253c09585910aee 0x197451885231c5a 0x262400683410d56 0x262c784811500ee))) (q (q (w 0x24a403288d50d2a 0x19446a86951316 0x416073800a812b 0xda448f8b6b10a1) (w 0x1dc4c4809506ca 0x3603288d5001a 0xcea032c1cf0015 0x75c11040779f0e)) (q (w 0x1a5c7cf8fef08c2 0x2c210818c812b 0x15c40e888848227 0x22547978b0f1066) (w 0x264a08ac55d0d22 0x15a4442883301da 0x3cbc08a888b0aca 0x45634888950aba))))) (q (q (q (q (w 0x1a4444a8d1b0921 0x15bc41980ed0a86 0x15742b0888b0a42 0x45608a856b110a) (w 0x2541eb81f716b1 0xcd437e8f8682d3 0x4b431384ed0b82 0x45408981691e06)) (q (w 0x2d020b4c18d0706 0x27dc76088850c66 0x2540968eb50eca 0x2a24442416f9e5e) (w 0x328c5bc86331116 0x20cc0d7812d03ee 0x44c1eb816f01da 0x3cbc1c18115077a))) (q (q (w 0x39920b7c169031a 0x162c445883303ee 0xe0c089816f0ae6 0x1da0b7c169031a) (w 0x20cc07689790722 0x4b418486331946 0x1194217818a80ef 0xe443b58e8104fa)) (q (w 0x1a6441987db01da 0x7dc04a83d71946 0x1dc442812d0d9e 0x6341c1816f10f6) (w 0x44c1de811502d2 0x5c4313819882e3 0x44c0968077110a 0xe0c0b48115077a)))) (q (q (q (w 0x1de0b7887b031a 0x1dc43e84090319 0x44e186851880ef 0x63208acdd71065) (w 0x1de03b887f082a 0x4b45b581150815 0x104c00583a507ae 0x4b420a88950cb2)) (q (w 0x45603b8893004e 0x224c08a897f1109 0x28f4449411580ee 0xeac17b416980ee) (w 0x21fc006889306c6 0x17a0b7c077022a 0xc40f7886b051e 0x3401382f70322))) (q (q (w 0x1dc449811510fe 0x2cdc0b781690d4e 0x5f2018c0771126 0x30a02fc00d07ae) (w 0x143c02f86870ca2 0x18942c686d3110a 0x1a7c350800b0816 0x5bc01888950842)) (q (w 0x4b408a887f03ee 0xc603b8893004e 0xe9443f82f70019 0x1f202fc69706c6) (w 0x3cc00540779e4a 0x30e0a9834c80fb 0x3ce00681cb082d 0x3208ac6bb0019)))))) (q (q (q (q (q (w 0xf246e841538d7a 0x24620b4ca0d0786 0xa1c48c416f8032 0x5a435e417185c6) (w 0x38e07180f3001a 0x3ce486816f1239 0x5a64698d2f1129 0x38c18c830b1339)) (q (w 0x16442a1416f862e 0x1ed40bec48501ce 0xc5c071868d02de 0x1446840e38632) (w 0x3cbc2c5894682df 0x32c12f811a8313 0x16d426c40cb832a 0x62e2df89e68237))) (q (q (w 0x248c290856f0aba 0x2844006418d823e 0x3b3c027875e8323 0x248c290856f0aba) (w 0x104322404f823e 0x14842b7804f0e86 0x3bfa027c11f1246 0x15bc15689ed0b4a)) (q (w 0x13c0c689230a42 0x16d477f404f823e 0x13e2b7818d009e 0x6220c6c4af0019) (w 0x2a0cacf4b0cba 0xfdc00541ad8b76 0x6fe291878a836f 0x3b42c583a3141d)))) (q (q (q (w 0x73e64489828397 0x26020e8c3e90341 0x24320eac94b0c6e 0x3da0ebc9190c6e) (w 0x7d46fe80bb065a 0x78637387b481ef 0x28e41ff8a6f1f81 0x32ec7e081e083cf)) (q (w 0x174c02e84ee83c3 0x33e42a385230c0e 0x7ce2a98e8080bb 0x7ca0c3c1870015) (w 0x114400641f381da 0xc340a3873883f3 0x5841148ad0828f 0x162a0b0c893071a))) (q (q (w 0x1eb4507855d0f32 0x252c0b081eb0ed2 0x1a340d084311a26 0xcec01d800b0f6a) (w 0x23ac0728fdd067e 0x51c7bc898103e6 0xce201dc91b0aa6 0xec06c843d1976)) (q (w 0x332201dc1471ef2 0x51c7bc803b07ae 0xbcc2218cba8077 0x32ec5b240e58706) (w 0x8ac01941478886 0x1a2c65d860b00b6 0x19cc449811d0676 0x6740d081f311d6))))) (q (q (q (q (w 0xec0a380d91236 0x3b44c080e5130e 0x3b42508fd482c3 0x19cc449811d02c2) (w 0x3640ce891b0342 0x3944c3803b028e 0xee0f988eb1302 0x148c2c585b50a81)) (q (w 0x4761c18d4281cb 0x51e15584a10f69 0x3b42918545087e 0x1eb43cc898082c3) (w 0x2c0d08e790ed2 0x1b2c0b080ef033a 0x163c4a5811d130e 0x7cc47585410aba))) (q (q (w 0xec1d1891b06c6 0x47607680e50a46 0x68421885050365 0xd8c475819d064a) (w 0x2604328845882c3 0x1ed40d082c70862 0x169c47582ab056e 0x2c0b0843f07ee)) (q (w 0x47476689870b76 0x246c29180ed01ca 0x7cc01d8a510746 0x51c7a88020823b) (w 0x3b421f8553055e 0x162c0c54021823a 0xa34344816112b6 0x2c08e8a511ea2)))) (q (q (q (w 0xe8c48d81f301de 0x841c189870076 0xee540800c8043 0x3208ec415067d) (w 0x378421b41478d72 0x52c1898245144a 0x1bc1e7414b8736 0x1a0c314806a80df)) (q (w 0x1be4141801e80d7 0x355463181bd0b02 0x70200fc46d0356 0x1c02d82a304ca) (w 0x1e1d98649043e 0x18a02dc4070015 0x28340aa416186fa 0x195400f41558132))) (q (q (w 0x1bc475284350b02 0x7e17484650866 0x5520c5c4310689 0x874071806f04ee) (w 0x228c37e825a80df 0x3f042a986072006 0x24c071c531010e 0x75431584ed1012)) (q (w 0x15120aac6251302 0x360c166419d881a 0x7544c0862b010e 0x3da0dec15502de) (w 0xb3207bc1f51f66 0x148c34780f71516 0x125c04984ed037a 0x5bc4c081d50c56)))))))) (q (q (q (q (q (q (q (w 0x2754006415582aa 0x3c406f87c8837b 0x1de18c80768383 0xf5c03b813b0f91) (w 0x118439f82b10382 0xfc41f7800b07da 0x2a609d80a883ab 0x64c23080990186)) (q (w 0x1f2403d81850822 0x30e15881c100ee 0x2ac03d81d500a9 0x1dc3e484110186) (w 0xac41f883d70382 0x2c1f684610e7e 0x5dc06e405587de 0x1b6c1e683cb1926))) (q (q (w 0x70403b87c900f6 0x29405680550562 0x1ec20881850186 0xf5c0e080770f92) (w 0x118439f82b107e2 0x3aec1f683ef0016 0x1ba02ac3ef07e2 0x6841f88f2901ce)) (q (w 0xfb41ec83ef0016 0x45a037c00d00aa 0x1bc35782031e3e 0xfb41eb83ef0016) (w 0x172c23e405580aa 0x1de2af8b4880df 0x45c10185cb0d59 0x16e40f686ac80f7)))) (q (q (q (w 0x2141da407b80f6 0x45a042c5890816 0x16d464940ab841e 0x30e08f807a815b) (w 0x19fc06ec6670229 0x298c5a58d4082ef 0x1624287805300c2 0x151c4a680a70aba)) (q (w 0x25ac4c182ed1d86 0x2ac77d40618a56 0x47c02a85f9167a 0x1a4c1bd800d013a) (w 0x3220c2c5230d12 0x18dc0c284b1094a 0x3404e80550ace 0x2532064c69306f6))) (q (q (w 0x14bc06481858eb2 0x25ac4c189391052 0x261c03080c50a56 0xdec349800d013a) (w 0x2b4c4a640c980aa 0x32429f8e2d0b12 0x27402a8061018a 0x261c4c1837b001a)) (q (w 0x16fc05640618d26 0x3404e80550392 0x169c349898306f6 0x1843498987030a) (w 0x162408d8f1280c3 0x143c60e40c9801a 0x14c31b8a630ada 0x125c4a680c90237))))) (q (q (q (q (w 0x1542308061091a 0x260c1bd800d013a 0x11aa030c693130e 0x182055c11f0156) (w 0x1d644c040618d2a 0x1fc0ef86d31292 0x184061800b019a 0x1a4c1bd800d013a)) (q (w 0x128451b868e80ff 0x2de454588e90bee 0x15dc2fc8967018a 0x1d6409589490aba) (w 0x68464489810a46 0x1543698ad90d5a 0x3404e80c305c6 0x173c0dd869306f6))) (q (q (w 0xed2064c06100fe 0x336347869f146e 0x3344c0811b1295 0x17dc24b84a10bfa) (w 0x45c2918a8b091a 0xc7423086ad1e1a 0x2ba40628259023e 0x82402a81bb0192)) (q (w 0xdec04e80c305c6 0x1a4c006807f0b9e 0x157416e407f80c2 0x1c1c2f381970a8a) (w 0x2c398817502f2 0x252c02984bb1852 0x3cbc104898102aa 0x2e340ee852320ae)))) (q (q (q (w 0x1fc7868117010a 0x96403080c305c6 0xdec349800d013a 0x18618e8461023e) (w 0x3d2c2c4812b0329 0x69c160407f8b3e 0x212c08c84c51072 0x37d40958e2d0b22)) (q (w 0x18400685230b72 0x45a042c37904b2 0x30e042809d9e1a 0xde478681a711c5) (w 0x189425889c7010a 0x3406185910d3a 0x1ca40ad89ba8193 0x8ec005825d036a))) (q (q (w 0x32428e88e90b9e 0x271c34e84b10c4a 0xb8c04280c30b22 0x1fc02a83790412) (w 0x21618e8061001a 0x10403b87411115 0x16444818b69110a 0x271c1604077825a)) (q (w 0x1eb404e8b6900ee 0x2c0da8a350ed2 0x1b4c17485a70b9e 0x18403f8085025a) (w 0x16444a34077863a 0x2712061cf0d1e9e 0x30c04e807706c6 0x1ac00d407780c2)))))) (q (q (q (q (q (w 0x11a427587670e06 0x29c28781591076 0x20cc43281191072 0x19442c885771086) (w 0x16e46fa812b1c5a 0xba436980770a46 0x1542308085025a 0xc74030800d00fe)) (q (w 0x37d44e38d7a80d7 0x1ac0f6807b0696 0x213a035c31d1e1a 0x1de03580610d2a) (w 0x179c2df85b51af5 0x1dc0748595063a 0x11840068077028a 0x165438984b080f7))) (q (q (w 0x1ee006807b00ee 0x34203fc06b0a51 0xc8c13180b31272 0x80410b82bb0d2a) (w 0x19fc328857b04d2 0x126411982730cce 0x2c240bd83450462 0x26dc4d2872d0e06)) (q (w 0x1d843b187650ece 0x18402a82ed1b0a 0x1fc035807b1b12 0x21621883650682) (w 0x27644a8cdf0661 0x21434a806b00ee 0x139c1e3408582ca 0x3aa403a801b0096)))) (q (q (q (w 0x1e043dc87cd1a82 0x18dc176855f0a1e 0x2ea40a040c3894a 0x30c3b5846d033e) (w 0xbb42af8055175e 0x139c17d40c9894a 0x3504754801b0ede 0x1dac372870303fa)) (q (w 0x157c28787970f26 0x164407385ed0192 0x1dc02a82ed0c6e 0x1ec03f806b1b12) (w 0x313451187c88193 0x1e411814b000e 0x1c44a83790191 0x29544a68b3312d6))) (q (q (w 0x1a5441488ed073e 0x1dc035800d010a 0x3244b540078342 0xe7c52a894d1666) (w 0xde4035882900ee 0x2d40688168810b 0x62c1a384990466 0x1d843b289b70e5a)) (q (w 0x23b421882cb1f56 0xc7412c8379010a 0x59403d8d8900c2 0x1fc00382e90342) (w 0x1e03589391052 0x272042c9b91321 0x1a540358077000e 0x8247f08a1a800f))))) (q (q (q (q (w 0x1bb434a88ed112a 0x164462f806b0ea2 0x3f8204ec07f00ee 0x8243158e6b031e) (w 0x1fc03588ed112a 0x1dc50d859118be 0x27634a809d001a 0xac4054860702f9)) (q (w 0x39c62f809d01ae 0x1dc00684610b22 0x19644a64007800e 0x276342867f0a1e) (w 0x164403b8fad000d 0x271c03b400780ee 0x16ac0618a1a8153 0xbb40858b5b0ed6))) (q (q (w 0x25344b588950abe 0x1fc03b806b00aa 0x1ec003800b036a 0x1a5405484611b1e) (w 0x194409c8078816b 0x1c0c342801b0cce 0x1d943b385210e5a 0xbb408586370ec2)) (q (w 0x23b44a688950a1e 0x1dc05a85850d2a 0x1fc035807b1b12 0x11846c780070016) (w 0x13d42e940798152 0x1742a381f513be 0x18141008af1018a 0xbb424b8307156a)))) (q (q (q (w 0x1ac6c488ed112a 0x1c00581b500fe 0x165c32380a900f6 0x2da434a807700f2) (w 0x1524053400780ee 0x27a02ec0af1042 0x162c048406b860e 0x24c0cc81e280ef)) (q (w 0x170c0db86a880f3 0xdac015407b8b4e 0x246a015c8bd0702 0x1fe46c881906ee) (w 0x82027c571009d 0x3f2c03f4021804e 0x17e1d4805e80ff 0x10a201ac0950069))) (q (q (w 0x3d4098409180c2 0x2a60498530813f 0x2e62015c1610055 0xe2c706405580aa) (w 0x2d63648e9a815f 0x2f2061c37104cd 0x18cc02640bd882a 0x3261c38f82809b)) (q (w 0x254a066c0610801 0x17405840d1835e 0x2c61b784ca80bb 0x268a06bc02708ad) (w 0x112400640e786f2 0x46e225800c81d3 0x2a006c44d0019 0x37c005412b8b9a))))))) (q (q (q (q (q (q (w 0x4c6209800a81bf 0x2a09cc41b0015 0x73400541418842 0x3c6078800a828b) (w 0x2a0a5c21d0015 0x60400540ef81de 0x5660b2815c8017 0x2020adc16502bd)) (q (w 0x5940f7408182ca 0x57e0b284f882bb 0x51a0b0c5630e01 0x5a633e81658cce) (w 0x20e0a3808302a5 0x199c0a3c42f0229 0x1a7c4df86f682eb 0x35f441e41798c92))) (q (q (w 0x164401e890d1226 0x196c37b858d0aee 0x5e443f831d1b1e 0x24c0b3417b8682) (w 0x244c0538db70776 0x196c3ac8577121a 0xa841a0817910fe 0x5ee34b817b02de)) (q (w 0x1e0403881a30295 0x143c252897306fe 0x15dc2c4803d1226 0x246445e865b0dee) (w 0x20f43ac890d00a6 0x21fc0bd88d9138e 0x17d4660407182f2 0xe4c48b8c490d1e)))) (q (q (q (w 0x1e3c4de88870612 0xf425289730eee 0x15744e1883d00a6 0x244c48c850f149a) (w 0xe4c2058393147a 0x1d6448681d700e2 0x21fc0bd88d9138e 0x6c4144403d82f2)) (q (w 0x1c62d38eb90122 0x21fc1188d451c99 0x236403f8db7140a 0xf448e8591107a) (w 0x15dc489858d121a 0x16042d48d508123 0x5fc0e281070baa 0x12fc2ea8d5282f3))) (q (q (w 0x195c06e867c82f7 0x5e447881f902f6 0x1edc3f587cb00ea 0x24740bf855d1212) (w 0x1294314850f007a 0x244c48c858d121a 0x1dc404885890aee 0x3760b0880d09fe)) (q (w 0x15dc48984a50a22 0x24642c6890d0c52 0x5862c48591107a 0x5e60d485d70911) (w 0x21fc0bdc6510809 0x301414582b9091a 0x380c3bb87c1016e 0x15740bc816102fb))))) (q (q (q (q (w 0x24740bf8591107a 0x18a42c4850f007a 0x163448684a51232 0xae20b0c5771226) (w 0xf1a0bdc28b02f6 0x1eb45d780750a16 0x1f043e5878f137a 0x74090887f02f6)) (q (w 0x2dc4b98c05091a 0x5fc2c8883d0aba 0x1624287803d123a 0x243425289190c52) (w 0x762bb89130b1a 0x1f1430c82b50d09 0x19b43bb873d137a 0xf448e817f003a))) (q (q (w 0x246431485890a1e 0x244c2c6890d094a 0x7e408a401d8aee 0x27240838c41016f) (w 0x31041e041078ef2 0x54422080b711e2 0x41c280871d0eba 0x40404883411212)) (q (w 0x2ebc39a801d01fa 0x1ddc4de80750f1e 0x18a42bb8913094a 0x157439e87a904da) (w 0x20f401e891d02fe 0x1634486850f0b22 0x26f466889190b12 0x129448c86290eee)))) (q (q (q (w 0x15dc489858d121a 0x7a45338e4c80eb 0x1384024887f0dba 0x1d45228973180a) (w 0x58408080fd003a 0x164441e8909101a 0x1624287803d123a 0x243425289190c52)) (q (w 0x2442bb89130b1a 0x1260808178803b 0x1243148a4501b9 0xf448e817f094a) (w 0x15dc4898591107a 0x15742c4858d121a 0x38143bb40499232 0x24342bb89130092))) (q (q (w 0x3502024c55d0b1a 0x244c2ae812500ea 0x143c2c8883d0aee 0x24642c4858d121a) (w 0x5f4024401d803a 0x157431484a5003a 0x164441e85771226 0x143c01e891d02fe)) (q (w 0x24642c4858d121a 0xf43f9891c803b 0x9340ce82688093 0x2a9a03ac0270776) (w 0x393443f805f1b4a 0x15743d4826d01be 0x24740bf8591107a 0x24642c4850f007a)))))) (q (q (q (q (q (w 0x189457f87a10c7a 0x21fc403890d0126 0x15dc2c680a703ae 0x1d3c1a44091803a) (w 0x236403f82310122 0x75c43f86230c7a 0x20f42bb858d014e 0x1f02048c01d0b22)) (q (w 0x19f446c807f0e96 0x164441e80490c46 0x143c01e891d02fe 0x24448c8589121a) (w 0x81c118813f0cce 0x29c00e83bb0126 0xb4a024c5770b1a 0x24c00785250c1a))) (q (q (w 0xeec2bb858d014e 0x2f5c066400f803a 0x1d409d88bd01e6 0xf448c84a11266) (w 0x20f42c6890d0b12 0x81a03ac01d0b22 0x741dd80931dca 0x2462bb858d014e)) (q (w 0x128403a80b91265 0x3c3d04075803a 0x12443f809100ea 0x12601e8e3e801f) (w 0x48c602854b1a69 0x1f2c625873d0f5a 0xe4c07981710f8a 0x14c024816f004e)))) (q (q (q (w 0x2364311887f0c6e 0x5fc00e800f0206 0x16244868913107a 0x15742c685770b22) (w 0xf448e89190d2e 0x2eaa00ec4b1001f 0x4cc48940498ace 0x10448682a11b6e)) (q (w 0x9845eb80f28083 0x236403f823b0082 0x5c4007803d149a 0x14c48c862b004e) (w 0xa8400e8759121a 0x10b402f86a0803b 0x151a007c00f003a 0x29fa00ec1050046))) (q (q (w 0x3c72640418b6a 0x2b3a007c03d123a 0x3c370403d820a 0xeb40a2847e80bf) (w 0x24624a87dc80eb 0x2f1443c83751171 0x2e606d8a8a816f 0x2442066c1d1130d)) (q (w 0xdac46340db822e 0x20e41b8884c81bb 0x26206fc07f107a 0x283a006c00d0236) (w 0x238a04cc58b01da 0x25aa06ec95b01ba 0x7a409b40f38aca 0x31404b812f0252))))) (q (q (q (q (w 0x406108833c81fb 0x41e0a0807d0671 0x40ca080c30d0201 0x88c5d84117950a) (w 0x2254319894d09da 0x56a08dc6270c6a 0x1a62090c3d5011a 0x1cc2091c6cf012a)) (q (w 0x18040578253127e 0x14c2b882590402 0x2be049848d0c72 0x7c2092c25b12a1) (w 0x14c366804d08ba 0x4a607c82c2809b 0x172c1ee412f868e 0xc6418b87948267))) (q (q (w 0x4ee0308182826f 0x76403783dd0832 0x4fe09d8061026e 0x1dac03183f313d5) (w 0x1840f284d70fb6 0x1b3c174807302a3 0x1840b7813f2102 0x3c471440738276)) (q (w 0x3cbc18a8313090e 0xba477688b902a2 0x18c0b786cf1d6a 0x79426b87db0ed6) (w 0xbbc03088bb0276 0x1840b7908100e6 0x4fe0c88b4481e3 0x1f6c3b580631d72)))) (q (q (q (w 0x22ec09d81e509ae 0x5bc84086cf00e6 0x4fc0a5415180c2 0x1f6c3b580630d62) (w 0x1cc45d81e509ae 0x4ec07881510d9e 0x18e030816f2102 0x1ce17480ff1dd9)) (q (w 0x47c1878e2902e5 0x3c6031830d012e 0xc34187813302e5 0x3fe03180f1023e) (w 0x8b4099c40d0c15 0x260209dc68b0942 0x4ec0b9413f87ea 0x3c408f830d061e))) (q (q (w 0x261a09dc0ff00c6 0x43c0b9413f827e 0x3c408f830d061e 0x1944235410f80c6) (w 0x53c3b189c90d52 0x10c41ef810f0d96 0x4ec01388eb130e 0xc2c34581a101fe)) (q (w 0x47c186830f02e6 0x169c03183091f96 0x81402740ff81e2 0x41b4482410f8aba) (w 0x1f6c3b580c28297 0x1a4434c890511da 0x6b42da86251eca 0x128405580430c12))))))))) (q (q (q (q (q (q (q (q (w 0x3f2c185868b027a 0x3fc08780f10612 0x47c186830f02e6 0x18e09d868d00c6) (w 0x30f4055c30f182d 0x3a408a40c38d16 0x3c629188c681d3 0x47207fc50f065d)) (q (w 0xc04006410f81ea 0x32840638058822b 0x16639986ef193e 0x23fa006c00d02a5) (w 0x71c0ac40c782ca 0x504358411d8bce 0x4f60ba867e8277 0x3cbc2c589790239))) (q (q (w 0x22e0458186823b 0x11540c4811d1719 0x213208ecf4b0406 0x179a010c0270042) (w 0x15cc065c2c30196 0x16fc2da895a829f 0x25a20a8c5730196 0x56e07c81030586)) (q (w 0x32e2b985bf0195 0x16920b0c2472005 0x148c0208d7f02b2 0x12ec4a540418b6a) (w 0x596449898102de 0x205a0b8c46f02a5 0x2a0b9c48d0b4e 0x78a005c54502c6)))) (q (q (q (w 0x2b2a0b1c6890a42 0x143c0b441098212 0x4046d1833c82d3 0x5d60d6895a8203) (w 0x5e6545881720c5 0x1d20bdc30d0909 0xeb409c8479022a 0x3af43584075828a)) (q (w 0x255c52941158d4e 0x252c1b980fe828b 0x127c0a640ff909a 0x94a095c07d0256) (w 0x158c7ab417d8956 0x43c3d7417f8aba 0x258c20a89fd1fa2 0xe8408b410f8742))) (q (q (w 0x1e8208bc0d905aa 0xbc6934097812e 0xdd441c402f9a2a 0x43c43d41818716) (w 0x5e00b88d2821f 0x88c304849d0249 0x19a092c093071a 0x32ec276833b02c2)) (q (w 0xe3457f82230742 0x24c348816f1126 0xb7c8054161823e 0x1e7414f4183846e) (w 0x12a44e7876d0372 0x24c1858b02830b 0xcf4012868e830f 0x4ac0ba41898616))))) (q (q (q (q (w 0xaac15787b51c52 0x13b2095c07d01a6 0xcf20bac09301c6 0x8042238c2d02e6) (w 0x1b1c07f83570a1e 0x252c173865902aa 0x8c047808a81ff 0x5d44a5805301fe)) (q (w 0x4ac0c48981019a 0x24c098807d01a6 0x2802045c8eb023e 0x143c25083eb0ab6) (w 0xadc4c087b50342 0xd5c06980930556 0x16d47a8408f823e 0xabc3da82c71c52))) (q (q (w 0x23a07fc0d30556 0x13b44a58289018a 0x1b1c2d881b10aa6 0xc1440480e2811f) (w 0x19646eb894b09da 0x23e049808f07fa 0x400c07a84230225 0x38a2071c55301fe)) (q (w 0xcf465d84a10266 0x151207fc0e30126 0x13444fa41138b7e 0x24c07f812b9f82) (w 0x4ce0c6821481ff 0x5ce118807903fe 0x400c3f28219061a 0x159c07180ff018a)))) (q (q (q (w 0x252c0a8805312d2 0x23c0ad81990076 0x23ac1b9811f0126 0x16404d408f9302) (w 0x5fc251896909aa 0x186c5918a75193e 0x26dc399833504a6 0x125c27683051012)) (q (w 0x252c3f087ed0a2a 0x1b1c6eb8257088e 0x96404981b10b62 0x23ac1b9882502aa) (w 0x166173865907ae 0x27a04dc1710675 0x32ec1928e29081a 0x24c09580d90136))) (q (q (w 0x1e409981e08137 0x3d407087e50462 0x25a42b3809b018a 0x6644a5815100a6) (w 0xffc0d0805902b6 0x22c4c0808f01b2 0x1a440b788eb06e6 0x31c202cc11f02c2)) (q (w 0x22e2a9807d01de 0x88c08080630679 0x22c049838d15fe 0x22e03e811f01de) (w 0x148c65c80a10909 0x10ac17280db011f 0x154c049838d15fe 0x400c07a80d48137)))))) (q (q (q (q (q (w 0x3562a9809b01ae 0x1f419d89f51f81 0x3be2d8813e81c7 0x1c543b280b51301) (w 0x6bc19d80c5024e 0x3bc0cc894b00a6 0x494449809301c6 0x25a207fc91b00c6)) (q (w 0x80459d856702a2 0x56c4a5805301fe 0x38c0d780ef0332 0x224c1dc815505c6) (w 0x23ac03180d5024a 0x1fc348816f1236 0x16608f809300b2 0x12342d380c50299))) (q (q (w 0xddc02682950e36 0x1f2475d8e2881ab 0xaac03e839d055e 0x35458e8b1081df) (w 0x35631a83770d9a 0xb1c714820f0159 0xaac1ce82af0f92 0x108c055868e815b)) (q (w 0x3bc06a80ad01ea 0x260c2768895129a 0x24c2a980d9022e 0x98206ac8d311da) (w 0x14c60286671092 0xb9c049894d013a 0x14d429e8aba813b 0x19c19d8241048e)))) (q (q (q (w 0xe8430480ab09da 0x24c1c68aff0446 0x2a406181c280cf 0x1c0c04e83051012) (w 0x1f643eb87330e0e 0x15bc36686990fb6 0x30e31a83770126 0x15e2da852300ad)) (q (w 0x3c4c2df83e70c15 0xcf419d84731926 0x1f92077c09300ae 0x32c4b5810302e6) (w 0x3d407087c91926 0xddc02b80ef018a 0x6644a68053009e 0xec08f8067112a))) (q (q (w 0x205a01dc8ed0126 0x128407a860b081a 0xee049803b0156 0x15c07081131925) (w 0x2bc05587c90c0e 0x253401d822d0432 0x260c17380c30332 0x24c06a8067112a)) (q (w 0xee46988ed023e 0x222407e809b01ad 0x1a643ed876b0dde 0x6bc08d804f129a) (w 0x22c7b2898309da 0x23b41bb811f0aa6 0x19e48e8063130e 0x344552807d1b79))))) (q (q (q (q (w 0x30c0cc804f129a 0xb8c7b289830236 0x19c09283b9112a 0x261c01d891d00c6) (w 0x47c02c88ed11a6 0x166049823c8077 0x88c06788cb0349 0x3b4049838d15fe)) (q (w 0x15e4116878480cf 0x29c401f80d3067e 0x122a04dc3a301da 0x36466440af94e2) (w 0x1b1c2d884468187 0x2604066850f0262 0x252c44980af02aa 0x30c01b869103ce))) (q (q (w 0x1a3a01bc0ed0746 0x86401f86070652 0x2642c5803f845a 0xb6c1d18067006e) (w 0xde2ed803b0126 0x33c304817b0675 0xe3457f83a70446 0x82033c0ed0126)) (q (w 0x862ed803b0d22 0x62204cc0ed1119 0x7c0d080af80b6 0x16b42d4876b0e76) (w 0x6422387cd0b62 0x3c4c00e40198a1e 0x7607680e50b16 0x1dac381813d1a71)))) (q (q (q (w 0x196417187ed0fd2 0x1ec7898076803f 0x3b40728659003e 0x26046798f350032) (w 0x3fdc4a5889302aa 0x26434888251236 0xb6c07680670042 0xec04985db006e)) (q (w 0x19bc0598000803f 0x98c15e87c90096 0x2ac19d82010432 0x1a1c3288655013e) (w 0x1ccc3818c9f11fe 0x1b3434c87db0fae 0xdd4414856b0a1e 0x72a000c2e70c72))) (q (q (w 0x260c000858b007e 0x23b404980170746 0x2534033889501da 0x322000c8d30132) (w 0x11ac0a380ab0fc6 0x241200bc0ed0aa6 0x5c7c28eb3015e 0x1dac381801b0ca2)) (q (w 0x153c3ed87d70cce 0xdd40768b170ad6 0xbb44c38f650c72 0x3ca00bc91d1306) (w 0xf5c19280c91606 0xadc056829b0296 0x19c44a80ed0126 0x3d944c18099129a))))))) (q (q (q (q (q (q (w 0x19440bb40218b16 0x1f5c217870300b2 0x15940e981230192 0x61c347896b0a4a) (w 0x253431c80930616 0x260c1768f650132 0x3b40728067112a 0xde00e802107e6)) (q (w 0x15944db812f12d5 0x52c75980c90ec2 0x841f98037120a 0x3d941768017003a) (w 0xdd4000891d1306 0x19c04c8895129a 0x23b44698987109e 0x6049803b003e))) (q (q (w 0x27f47c34017837a 0x181c135401d8062 0xc1440480a9003f 0xc607080968043) (w 0x16c3c5802518e1 0x182a012c09300fa 0xde78980db041e 0x234005403b80ae)) (q (w 0x1284019806d014a 0x2c27983208017 0x1f401180210cf2 0x181c0e984a10126) (w 0x19e4012826b0a4a 0x484036400b80fa 0x13dc12880330436 0x181c25080db017e)))) (q (q (q (w 0x7e43c5852506ba 0x19e419e815d030e 0x24c18480570042 0x3d401840258016) (w 0xec2d881c88063 0xc2404985530116 0x940d78e888067 0x14c01980190016)) (q (w 0x33cc7f382ed1e6a 0x21340aa89811296 0x1a44412891b05b2 0x841a080930062) (w 0x9604981be8033 0x97c02d813300f1 0x8e03e802301a6 0x1e2018c38f00b9))) (q (q (w 0x5ac33381270252 0x1c0c14b86a90cfe 0x1d9c39b89c90e2a 0x6bc05a87630eca) (w 0x196402980730046 0x33cc7f382ed1e6a 0x21340aa89811296 0xdc348891b05b2)) (q (w 0x86412781ff04f6 0x841a080930032 0x7a00cc0250612 0x3b45b08e810432) (w 0x3b474040198032 0x1f2408480c8803f 0xf5c4b582190aca 0xe445b28ab31d02))))) (q (q (q (q (w 0xda019c0ed16c2 0x7e2a9801f0aa6 0x8c4005802303fd 0x1c1c3818261013a) (w 0x1f6c3ec87d70e66 0x14c0f880d10402 0x3d94427804f154a 0x261c04a894d0236)) (q (w 0x7c4c1889505da 0xc2401280210062 0x22540198093123a 0x847b2894d0062) (w 0x644c3891d1306 0x45c08309002e 0x15ec24e825a8003 0x49413780271266))) (q (q (w 0x270c1dd8093004e 0x600080050776 0x2e4c680fb0c11 0x210a00bcef91e05) (w 0x2664374804f06ae 0x18448d40198aba 0x3914000401f909a 0x9606081588047)) (q (w 0x12013c6950001 0x9a002c00f000e 0x1a4449a40078d4e 0x1344674007800e) (w 0x3e43c88371186 0x1ad4242853d04e9 0x9e0f683830556 0x143c019cc0b0c15)))) (q (q (q (w 0x233c43c848d05ce 0xde00b800f1186 0x134173848d0065 0x17044a340338a1e) (w 0xee79781dd0b0e 0x34403e81410679 0x24c005403f80c6 0x1a4c000400b871a)) (q (w 0x11ac01380428097 0x1664699402783da 0xbac2a480490c0e 0x12346598183030a) (w 0x3c2878053180a 0x11ac45c88c310f2 0x1c1c3ed87330dde 0x1b3434c87d90f5a))) (q (q (w 0x9c1ad80192102 0x21c18180170126 0x1c42de404383da 0x184170890d10fe) (w 0x42041ad86cd0086 0x7b41818087004e 0x296c18d40438126 0x6cc01681f5065a)) (q (w 0x13b40e785231516 0x233a024c497010e 0x18c083404d828a 0x233c48c83b91f0a) (w 0x10c00c804d01be 0x12400a8017025a 0xc748404015800e 0x4dc18d4015802a)))))) (q (q (q (q (q (w 0x2a2c0d9802d03ea 0x21c24b8c250a46 0xc3c142402d89da 0x88c30382530366) (w 0x13b401680a91012 0x42016c093060a 0x2a2c61240119bea 0x2ec4b7801101f6)) (q (w 0x84c30387950366 0x24c1c68aff0016 0xdc17390608017 0x1f5c381800b10f2) (w 0x230c28786330d32 0x10c00c809306b6 0x2e01680150d9a 0x88c407808f1e25))) (q (q (w 0xde049838d15fe 0x23ec32881691dfd 0x1c0c20a89a911ea 0xcc48640498fae) (w 0x1f5c381804910fe 0xce00b803f0d9a 0xddc03f8181021d 0x2a94031890c807f)) (q (w 0x7430382e70366 0xee41008219045a 0xfc34c80490066 0xb40058037002e) (w 0x1b3402180190126 0x4042005c693002a 0x3e144b28eb90282 0x37c419884b0a1e)))) (q (q (q (w 0xdc00b8843107a 0x20dc0168311004e 0x1a4c00580190126 0x137c0608b8c8017) (w 0x30941238057002b 0xe3457f80370c7a 0x15a00ccf4b0126 0x1340e7891900c6)) (q (w 0x4e200ecf4b0126 0x66c06088bd02b2 0x54c5c680630786 0x3d2c82b8c2500ae) (w 0x4ec068829c8067 0x5c00e80330e9a 0x415c79780930032 0x3d2c0f6803b009e))) (q (q (w 0x2e340cd80248033 0x35ec02b801d82a6 0x18414e84030272 0x19740538019063a) (w 0xec82b8f4b029e 0x12c0058f2f0292 0x350a012c0070126 0x2c201fc987082a)) (q (w 0x360c7a540438da6 0xfcc4b485230086 0x18c0718b030366 0xb9c01f891b0772) (w 0x252c44980531302 0x5bc0168027006e 0x261c42688eb0126 0x6ca01fc007004a))))) (q (q (q (q (w 0x360c2918a8b01ee 0x10e24b808709da 0x148c3038d830a05 0x126049838d15fe) (w 0x25bc4c680111ea9 0x4e408a4011871a 0x360c460801c8097 0x2bfc02480110366)) (q (w 0x10c0258165071a 0xfc18e801f05c2 0x24c0128987109a 0x1a4c00c4011800e) (w 0x3cbc01d814f014e 0x24d449c883f0016 0x6ca003c0070022 0x9c3038795062a))) (q (q (w 0x2e04981ed08d6 0x2c15380f10c89 0x9aa005c093004e 0x18c45e401186ba) (w 0x36c29181bf0366 0x181c15380128033 0x3eec0f840138a46 0x13c00b888100a6)) (q (w 0x8436189210062 0x24e424084831262 0x1840de8908803b 0x20fc003801d117e) (w 0x230a00ec023126a 0x1c0c47f820b010e 0x18d433386990fae 0x32c407486cd05ce)))) (q (q (q (w 0xa405e804d10f2 0x153200fc56f0016 0x22f4467848d1df6 0x44461800f10f2) (w 0x7c0148093010e 0x3e003801d0232 0x7c007865d0031 0x1c00e81190126)) (q (w 0x6632e9062801f 0xcc7a58309037e 0x360c008401f8126 0x7c007816f037e) (w 0x1c00e81190126 0x1840de805e801f 0x1c00e8119001e 0x7ec1dd8c22800f))) (q (q (w 0x1c1dd809313d2 0x1a743298166801f 0x3c00280371386 0x1604980070776) (w 0x449a86911271 0x1e04982d28003 0x137a007c5b50bcd 0x148c4e083550f06)) (q (w 0x67228000803b 0x1f5477f401f85c2 0x169c2dc8eb9036a 0x1adc7748ecd12ae) (w 0x36340ec841900de 0x24c0138303003e 0x8600081ed010e 0x9241eb83e30889)))))))) (q (q (q (q (q (w 0x230c45d84310ad6 0x1a4c45e88b910f2 0xc0c0f680872102 0x29a011c093004e) (w 0x199c16281631e8e 0x27ec741823101f2 0xbb40da850f00aa 0x68421881550da6)) (q (w 0x224c48d816f1296 0x47401188eb1302 0x1400f8d8d0042 0x7b404380270606) (w 0x7e00080a30126 0x400f86930015 0x380400981b28017 0x7b4235801f0016))) (q (q (w 0x26a005c0010126 0xe540064013882a 0x1d44b780810a36 0x31a00fc38d001b) (w 0x1a6417387d70e06 0x18cc00f80b710f2 0xb436688c30ad6 0x1524009800b009a)) (q (w 0x15e429087830002 0x13b2009c693000a 0x7e049830502fa 0x1ac1c68aff0019) (w 0x400580050126 0x1c0c0888686801b 0x143c17386990fae 0x21e43668561002e)))) (q (q (q (w 0x134464802d1186 0x3405b80010016 0x55c11740218026 0x125c2c784ed0b82) (w 0x8e0058001000a 0x961038091000d 0x1a010c6930041 0xc34053833f1f1e)) (q (w 0x3b420a8ae10746 0x4c00680210132 0x652003c001000a 0x1c2c581db001e) (w 0x562003c001000a 0x50a009c555021a 0x407c2a0840f00d2 0x14035801e8043))) (q (q (w 0x274c0098b8c803f 0x15e42dc801d007a 0xba467e40138a42 0xacc3d080470c66) (w 0xc5c09b83190ebe 0xa0478c40278d4e 0x2c0159081004e 0x1e0c5818549000e)) (q (w 0x4c00f85790a42 0x7e00280010126 0x3b433880a10089 0x15e42908783003e) (w 0x8a00fc0050126 0x6ca011c00500d6 0x18f41238607002a 0x2bfc00f8023014e))))) (q (q (w 0x560008093071a 0x19746bd80dd004d 0x6cc00a8f130c3a 0x2bfc31e82470c0e) (w 0x2c0028093071a 0x8c840801f014e 0x38a200ac0070002 0x37d4000402b81d6)) (q (w 0x960498024805b 0x41401685fd02f1 0x942dc84dd000a 0x8c05380150a46) (w 0x16c001003e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16913465446),(1,136351723749416),(2,1245286),(3,1116998822674767974),(4,14631403653),(5,16643833900),(6,1116998821802197089),(7,120411020066912),(8,129754654482534),(9,1139534965237276825),(10,74960116241690688888815713),(11,109962438058089),(12,139104127500466),(13,911158025053409143213663985712),(14,1017933926806020249),(15,9150553434543501394017),(16,36558151414458365160011322506089758866),(17,136352932200550),(18,8560235114986846093414),(19,23112224976182687607369089775202243223720271740973),(20,12282306662),(21,120958292795525),(22,614084454889598074587783634972),(23,990910679707214003),(26,10921229162901490114567),(28,9335043413074439995444),(32,8080646784069481005085),(33,1139547058656444518),(35,139092314988589),(44,129757003153510),(50,88520954478620),(51,99517144965222),(65,103),(66,770037394230991127843602604077),(68,33551602663442038795665414),(72,115459929432166),(73,1859686),(76,110513066549350),(80,14094344355),(83,14362935495),(92,1139531115402567827),(100,316949224232461206070567075881),(115,2596405940442843590104518431604744),(130,10268876828),(133,96718234970215893875105821),(154,109963243364424),(170,136347495768105),(175,7084401006900702191645),(182,118210789040281),(183,12080578612),(188,1139531665695604884),(197,11437274092115052650534),(202,139102851899488),(208,1523770),(217,14094319718),(222,1581239),(227,88521357598816),(233,116010624786578),(251,92363339210797),(261,911200342216463721441476280361),(319,139104865845368),(334,1139516271525568576),(354,1071980969417031782),(623,120407396073604),(679,36574175502952481117708329),(709,14563876960),(757,15089873537195483340806),(798,108862993907814),(802,115461003173990),(897,3481969),(918,3449129),(921,3547433),(949,3547457),(961,118761349914757),(982,3514721),(991,1837529677976879150),(1078,111229993457179255739383856),(1120,120409074065540),(1202,2454451369135565065962815947735085),(1223,1116991667996926007),(1227,8117531278209301880921),(1230,810737003167514745),(1293,16711360614),(1349,139102919360660),(1409,15168364722),(1451,2596448042192239105996070062522400),(1452,2454429082889721525773491677560861),(1453,18777313062001057206856291759597944864),(1554,1139541012483833908),(1565,139104060407869),(1620,98967321780264),(1628,124259512262803),(1662,2454429082889168123451280391012381),(1691,36574175403855696256901152),(1725,981896881436541108),(1729,1139547061073166456),(1733,109413689352324),(1734,864791196094234681),(1786,16980476123),(1799,221503636490463051304178511962529654795622759914405894),(1812,120958292754565),(1874,96718234970215894344990737),(1884,16980353052),(1886,1117014211945234460),(1894,139104865722488),(1908,139103053545536),(1919,119860459274312),(1929,1786053),(1950,111225344864155832655814697),(1999,1116992774420832313),(2009,1116981778298609784),(2039,1116991674909204537),(2097,14631403698),(2112,12080586864)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0xb14333820b1951 0x17f405c84df0122 0x94016815f0d6a 0x1f5c381802b004e) (w 0x16e40d989970d32 0x2c00280930a46 0x4204366801f014e 0x5400b80071b1a)) (q (w 0xe2016c0230002 0x1514082815f0d26 0x6cc01580271e26 0x3634840800b000a) (w 0x8c0008015000e 0x6435a4031805a 0x195415f80888067 0x4d4287801b0d0a))) (q (q (w 0xd45ab84650356 0x1dac39987031d4a 0x157434c87db0fae 0x7c00281050042) (w 0xedc6c690810d9a 0x7dc1eb8525002e 0xc43468033053a 0x2c00a8007005a)) (q (w 0x250a010c0010046 0x845ac8cfd0ac2 0xcc1eb829d03ee 0x7c00580310d1a) (w 0x5400b80071b1a 0x7e01680230002 0x35ec004802720c5 0x3634016801f0b96)))) (q (q (q (w 0x140119081002a 0x56003800b0002 0x6cc0508e2909bd 0x24c29185b91972) (w 0x16200fc00501da 0x5e429281d30cba 0x7c78980ed0a8a 0x7dc67e4021800a)) (q (w 0x3ba477f8f9f07e6 0x7c01085cb1d72 0x5404c8067002e 0x1c0058001000a) (w 0x71c0208064800f 0x162c0ca800f003a 0x140498007001f 0xac26f40078002))) (q (q (w 0x16e432281b3062a 0x2c0a00ac0050a46 0x140498579005e 0x230c2a78878803b) (w 0x19543df401f917a 0x34dc15f89650bd6 0x30ec2b0850f0192 0x21e4612801f1fde)) (q (w 0x22f446488011186 0x5400e86930d9a 0x8c01480170002 0x1c00581bd2102) (w 0x2c0c3c18d8a802f 0x24c0b685790a42 0x54831401d800a 0x267200fc0010b96))))) (q (q (q (q (w 0x7c18983150012 0x1c00a80170b96 0x6400840098002 0x4600080150612) (w 0x5400880090329 0x1e0008005000e 0x1b4c21880850315 0x18f448d8231131e)) (q (w 0x2604475800b001a 0x24c00980a702de 0xac46081a10046 0x148c0d980050b72) (w 0x21b2004c0070002 0x2443a282c50e06 0x2a2c0628fb30646 0x1404986510bfa))) (q (q (w 0x2c0008047000e 0xd9c1738df50a46 0x224c01281550412 0x148c00980a70012) (w 0x23ac00580050126 0x40b789810a1e 0x2600380231296 0x40048d8304fd)) (q (w 0x3b340104009800e 0x3a006c0070002 0x14049800d0012 0x195470740098002) (w 0x14400d8f3d0bbe 0x1cb438187ad0b5e 0x1d9c3b48b5b01ce 0x82408581b50eca)))) (q (q (w 0x1b4c287855f05ce 0x546c186ac801b 0x3af40048001000e 0x6f448d8fef001a) (w 0x25a449a88250d4e 0x11c4a5800302aa 0x10c00e898102de 0xa4008800b0002)) (w 0x540ca80070012 0x286c00280010012 0x83000a 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h63 h106 h111 h114 h117 h120 h123 h125 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3903,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z864,Z1528,(R u114 Z2583 114)⟩,⟨⟨(R Z298 u69 69),Z3985,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1030,(R u37 (R u1 Z1666 1) 37),Z2882⟩,⟨⟨Z500,(R Z4061 u120 120),Z500,Z500⟩,Z1225,(R u37 (R u7 Z1974 7) 37),Z3386⟩,⟨⟨Z700,(R Z4162 u120 120),Z700,Z700⟩,Z1409,Z2257,Z3660⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3926,(R u1 Z43 1),(R u1 Z43 1)⟩,Z904,Z1545,(R Z2644 u123 123)⟩,⟨⟨(R u71 Z363 71),Z4003,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1114,(R u114 (R u106 Z1758 106) 114),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z551,Z4079,Z551,Z551⟩,(R u58 Z1308 58),(R u121 (R u106 Z2093 106) 121),Z3463⟩,⟨Z759,Z1431,(R u101 Z2311 101),Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3947,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z935,(R Z1578 u63 63),Z2681⟩,⟨⟨(R u65 Z430 65),Z4021,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1151,Z1844,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z595,Z4103,Z595,Z595⟩,Z1341,(R (R u106 Z2166 106) u122 122),Z3564⟩,⟨Z785,(R (R Z1470 u25 25) u61 61),(R u106 Z2367 106),Z3826⟩⟩,⟨⟨⟨Z184,Z3967,Z184,Z184⟩,Z995,Z1606,(R u114 Z2798 114)⟩,⟨⟨(R u106 Z476 106),Z4039,(R u106 Z476 106),(R u106 Z476 106)⟩,Z1191,(R (R u101 (R Z1904 u69 69) 101) u117 117),Z3324⟩,⟨⟨(R Z649 u69 69),(R Z4130 u63 63),(R Z649 u69 69),(R Z649 u69 69)⟩,(R Z1393 u123 123),Z2229,Z3614⟩,⟨Z807,Z1505,Z2461,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3907,(R u65 Z23 65),(R u65 Z23 65)⟩,Z875,Z1533,(R (R u114 Z2591 114) u122 122)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3989,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1054,(R u101 (R u65 Z1703 65) 101),(R u121 Z2942 121)⟩,⟨⟨Z522,Z4065,Z522,Z522⟩,(R u121 Z1265 121),Z2011,Z3412⟩,⟨⟨(R u7 Z710 7),(R Z4166 u63 63),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1413,(R u106 Z2261 106),Z3666⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3935,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u114 Z908 114),Z1549,Z2653⟩,⟨⟨(R u71 Z367 71),Z4007,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1123,Z1791,(R Z3182 u61 61)⟩,⟨⟨Z569,Z4087,Z569,Z569⟩,Z1319,(R u121 Z2106 121),Z3508⟩,⟨Z765,Z1435,Z2332,Z3760⟩⟩,⟨⟨⟨Z156,Z3953,Z156,Z156⟩,Z948,Z1586,(R u114 Z2688 114)⟩,⟨⟨Z443,Z4026,Z443,Z443⟩,(R u71 Z1165 71),Z1865,Z3279⟩,⟨⟨Z599,(R Z4110 u120 120),Z599,Z599⟩,(R (R Z1365 u25 25) u59 59),Z2170,Z3570⟩,⟨Z794,Z1485,Z2371,Z3830⟩⟩,⟨⟨⟨Z190,Z3972,Z190,Z190⟩,Z1003,Z1630,Z2807⟩,⟨⟨Z480,(R Z4046 u120 120),Z480,Z480⟩,Z1197,(R u101 Z1933 101),Z3331⟩,⟨⟨Z664,Z4144,Z664,Z664⟩,Z1397,Z2233,Z3618⟩,⟨Z811,Z1509,(R (R Z2485 u111 111) u128 128),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3914,(R u65 Z32 65),(R u65 Z32 65)⟩,Z892,Z1537,Z2613⟩,⟨⟨(R u71 Z327 71),(R Z3995 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1075 u69 69) u117 117),(R u106 Z1749 106),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z531,Z4069,Z531,Z531⟩,(R u121 Z1274 121),Z2029,Z3432⟩,⟨Z728,Z1423,(R u106 Z2265 106),Z3719⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3939,(R u65 Z71 65),(R u65 Z71 65)⟩,Z917,Z1554,Z2657⟩,⟨⟨Z386,(R Z4013 u120 120),Z386,Z386⟩,Z1127,Z1817,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z573,(R Z4095 u120 120),Z573,Z573⟩,Z1326,(R u106 Z2148 106),Z3514⟩,⟨Z771,Z1439,Z2345,Z3764⟩⟩,⟨⟨⟨Z160,(R Z3959 u63 63),Z160,Z160⟩,Z961,Z1592,Z2753⟩,⟨⟨(R Z462 u42 42),Z4031,(R Z462 u42 42),(R Z462 u42 42)⟩,(R u71 Z1172 71),Z1870,Z3283⟩,⟨⟨(R Z621 u5 5),Z4116,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1378,(R Z2195 u59 59),Z3577⟩,⟨Z798,(R Z1496 u125 125),Z2375,Z3858⟩⟩,⟨⟨⟨Z264,Z3977,Z264,Z264⟩,Z1018,Z1634,Z2850⟩,⟨⟨(R u106 Z484 106),Z4050,(R u106 Z484 106),(R u106 Z484 106)⟩,Z1202,(R u101 Z1937 101),Z3341⟩,⟨⟨Z678,(R Z4149 u120 120),Z678,Z678⟩,Z1401,Z2243,Z3641⟩,⟨(R u65 Z840 65),Z1513,(R u121 Z2529 121),Z3892⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3920,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u114 Z899 114),Z1541,(R Z2619 u59 59)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3999,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1102,(R u106 Z1753 106),(R Z3077 u59 59)⟩,⟨⟨Z541,(R Z4075 u120 120),Z541,Z541⟩,(R u121 Z1280 121),Z2048,Z3437⟩,⟨(R u71 Z742 71),Z1427,Z2274,Z3746⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3943,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z924,Z1559,Z2667⟩,⟨⟨(R u65 Z418 65),Z4017,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1139 7),Z1839,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z583,Z4099,Z583,Z583⟩,(R Z1337 u122 122),(R u106 Z2156 106),Z3531⟩,⟨Z776,Z1445,(R u106 Z2361 106),Z3792⟩⟩,⟨⟨⟨Z179,Z3963,Z179,Z179⟩,Z970,Z1598,Z2768⟩,⟨⟨Z469,Z4035,Z469,Z469⟩,Z1183,(R u37 (R Z1888 u5 5) 37),Z3318⟩,⟨⟨Z632,Z4126,Z632,Z632⟩,(R Z1389 u123 123),(R (R Z2221 u111 111) u123 123),Z3591⟩,⟨Z802,Z1501,(R Z2408 u63 63),Z3863⟩⟩,⟨⟨⟨Z287,Z3981,Z287,Z287⟩,Z1022,(R Z1655 u128 128),Z2872⟩,⟨⟨Z493,Z4055,Z493,Z493⟩,Z1213,Z1957,Z3373⟩,⟨⟨Z684,(R Z4158 u120 120),Z684,Z684⟩,Z1405,(R u106 Z2253 106),Z3653⟩,⟨(R u65 Z849 65),Z1517,(R u114 Z2574 114),Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3904,(R u65 Z19 65),(R u65 Z19 65)⟩,Z865,Z1530,(R u114 Z2586 114)⟩,⟨⟨(R u7 Z306 7),Z3986,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1032,(R u37 (R u1 Z1672 1) 37),Z2883⟩,⟨⟨Z503,Z4062,Z503,Z503⟩,(R Z1231 u120 120),(R u101 (R u71 Z1988 71) 101),Z3388⟩,⟨⟨Z701,(R Z4163 u120 120),Z701,Z701⟩,Z1410,Z2258,Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3932 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u114 Z905 114),Z1546,(R Z2646 u123 123)⟩,⟨⟨(R u71 Z364 71),Z4004,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1117,Z1765,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z552,Z4080,Z552,Z552⟩,(R Z1309 u25 25),(R u121 (R u106 Z2096 106) 121),Z3469⟩,⟨Z761,Z1432,(R u101 Z2320 101),Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3948,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z943,Z1583,Z2682⟩,⟨⟨Z436,Z4022,Z436,Z436⟩,(R u71 Z1158 71),Z1845,Z3275⟩,⟨⟨Z596,Z4106,Z596,Z596⟩,Z1358,(R (R u106 Z2167 106) u122 122),Z3566⟩,⟨Z787,Z1474,(R u106 Z2368 106),Z3827⟩⟩,⟨⟨⟨Z187,Z3968,Z187,Z187⟩,Z996,Z1627,Z2799⟩,⟨⟨Z477,Z4040,Z477,Z477⟩,Z1193,(R u37 Z1906 37),Z3325⟩,⟨⟨(R Z651 u69 69),(R Z4131 u63 63),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1394,Z2230,Z3615⟩,⟨Z808,Z1506,Z2474,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3908,(R u65 Z25 65),(R u65 Z25 65)⟩,Z876,Z1534,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R u71 Z319 71),Z3991,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1060,(R u101 (R u65 Z1704 65) 101),(R u121 Z2943 121)⟩,⟨⟨Z525,Z4066,Z525,Z525⟩,(R u121 Z1268 121),Z2022,Z3413⟩,⟨⟨(R u7 Z713 7),(R Z4167 u63 63),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1414,(R u106 Z2262 106),Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3936,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u114 Z909 114),Z1550,Z2654⟩,⟨⟨(R u71 Z368 71),Z4009,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1124,Z1799,Z3204⟩,⟨⟨Z570,Z4088,Z570,Z570⟩,Z1320,(R u121 Z2109 121),Z3509⟩,⟨Z768,Z1436,Z2333,Z3761⟩⟩,⟨⟨⟨Z157,(R Z3956 u120 120),Z157,Z157⟩,Z952,Z1588,(R u114 Z2689 114)⟩,⟨⟨Z451,Z4027,Z451,Z451⟩,(R u71 Z1167 71),Z1866,Z3280⟩,⟨⟨Z602,Z4111,Z602,Z602⟩,(R Z1366 u59 59),Z2188,Z3572⟩,⟨Z795,Z1487,(R u106 Z2372 106),Z3831⟩⟩,⟨⟨⟨Z191,Z3973,Z191,Z191⟩,Z1012,Z1631,Z2810⟩,⟨⟨(R u106 Z481 106),Z4047,(R u106 Z481 106),(R u106 Z481 106)⟩,Z1199,(R u101 Z1934 101),Z3333⟩,⟨⟨Z670,Z4145,Z670,Z670⟩,Z1398,Z2240,Z3619⟩,⟨(R u1 Z814 1),Z1510,(R (R Z2486 u111 111) u128 128),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3916,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u114 Z894 114),Z1538,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u71 Z328 71),Z3996,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1076,(R u114 Z1750 114),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z535,Z4071,Z535,Z535⟩,(R u121 Z1276 121),Z2030,Z3433⟩,⟨(R u71 Z733 71),Z1424,Z2266,Z3721⟩⟩,⟨⟨⟨Z87,Z3940,Z87,Z87⟩,Z919,Z1555,Z2664⟩,⟨⟨Z387,Z4014,Z387,Z387⟩,Z1128,Z1818,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z576,(R Z4096 u120 120),Z576,Z576⟩,Z1328,(R u106 Z2150 106),Z3515⟩,⟨Z772,Z1440,(R Z2354 u42 42),Z3784⟩⟩,⟨⟨⟨Z161,Z3960,Z161,Z161⟩,Z964,Z1594,Z2755⟩,⟨⟨(R Z464 u42 42),Z4032,(R Z464 u42 42),(R Z464 u42 42)⟩,(R u71 Z1174 71),(R u37 Z1873 37),Z3284⟩,⟨⟨Z626,Z4118,Z626,Z626⟩,Z1381,(R (R Z2217 u111 111) u123 123),Z3578⟩,⟨Z799,(R Z1498 u125 125),Z2379,Z3860⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3978,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1019,Z1644,(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u106 Z485 106),Z4052,(R u106 Z485 106),(R u106 Z485 106)⟩,Z1206,(R u101 Z1938 101),Z3353⟩,⟨⟨Z679,Z4150,Z679,Z679⟩,Z1402,(R u106 Z2250 106),Z3645⟩,⟨(R u65 Z843 65),Z1514,(R u114 Z2568 114),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3923,(R u1 Z38 1),(R u1 Z38 1)⟩,Z901,Z1542,Z2626⟩,⟨⟨(R u7 Z341 7),Z4000,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1103,(R u114 Z1754 114),Z3098⟩,⟨⟨Z544,Z4076,Z544,Z544⟩,Z1282,(R Z2058 u120 120),Z3439⟩,⟨(R u71 Z745 71),Z1428,Z2276,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3944,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z926,Z1564,(R u114 Z2675 114)⟩,⟨⟨(R u65 Z421 65),Z4018,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1141 7),Z1840,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z590,Z4100,Z590,Z590⟩,(R Z1338 u122 122),(R u106 Z2158 106),Z3534⟩,⟨Z777,Z1446,(R u106 Z2362 106),Z3823⟩⟩,⟨⟨⟨Z181,Z3964,Z181,Z181⟩,Z991,Z1600,Z2769⟩,⟨⟨(R u106 Z470 106),Z4036,(R u106 Z470 106),(R u106 Z470 106)⟩,Z1186,(R u101 Z1890 101),Z3319⟩,⟨⟨Z635,Z4127,Z635,Z635⟩,(R Z1390 u123 123),(R (R Z2222 u111 111) u123 123),Z3610⟩,⟨Z803,Z1502,Z2435,Z3864⟩⟩,⟨⟨⟨Z290,Z3982,Z290,Z290⟩,Z1023,(R Z1656 u128 128),Z2879⟩,⟨⟨Z496,Z4057,Z496,Z496⟩,Z1219,(R u37 (R u7 Z1962 7) 37),Z3382⟩,⟨⟨Z686,Z4159,Z686,Z686⟩,Z1406,Z2254,Z3654⟩,⟨(R u65 Z851 65),Z1519,(R u114 Z2577 114),Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3905,(R u65 Z21 65),(R u65 Z21 65)⟩,Z866,Z1531,(R (R u114 Z2588 114) u122 122)⟩,⟨⟨(R u7 Z315 7),Z3987,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1046 u5 5),(R u101 (R u65 Z1692 65) 101),Z2884⟩,⟨⟨Z512,Z4063,Z512,Z512⟩,(R Z1232 u120 120),(R u101 (R u71 Z1997 71) 101),Z3390⟩,⟨⟨Z703,(R (R Z4164 u63 63) u120 120),Z703,Z703⟩,Z1411,Z2259,Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3933,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u114 Z906 114),Z1547,Z2647⟩,⟨⟨(R u71 Z365 71),Z4005,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1120,Z1773,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z554,Z4081,Z554,Z554⟩,Z1315,(R u121 (R u106 Z2100 106) 121),Z3477⟩,⟨Z762,Z1433,(R (R Z2325 u111 111) u125 125),Z3758⟩⟩,⟨⟨⟨Z141,Z3949,Z141,Z141⟩,Z945,Z1584,Z2683⟩,⟨⟨Z440,Z4023,Z440,Z440⟩,(R u71 Z1161 71),Z1856,Z3277⟩,⟨⟨Z597,Z4107,Z597,Z597⟩,(R (R Z1363 u25 25) u59 59),(R (R u106 Z2168 106) u122 122),Z3568⟩,⟨Z790,Z1475,Z2369,Z3828⟩⟩,⟨⟨⟨Z188,Z3969,Z188,Z188⟩,Z999,Z1628,(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z478,Z4042,Z478,Z478⟩,Z1194,(R u37 Z1908 37),Z3327⟩,⟨⟨Z652,Z4140,Z652,Z652⟩,Z1395,Z2231,Z3616⟩,⟨Z809,Z1507,(R (R Z2482 u111 111) u128 128),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3909,(R u65 Z26 65),(R u65 Z26 65)⟩,Z878,Z1535,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R u71 Z320 71),Z3992,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1072 u69 69) u117 117),Z1712,(R u121 Z2944 121)⟩,⟨⟨Z526,Z4067,Z526,Z526⟩,(R u121 Z1270 121),Z2025,Z3424⟩,⟨(R u7 Z722 7),Z1421,(R u106 Z2263 106),Z3696⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3937 u63 63),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u114 Z910 114),Z1552,Z2655⟩,⟨⟨(R u71 Z369 71),Z4010,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1125,Z1813,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z571,Z4089,Z571,Z571⟩,Z1322,(R u106 Z2145 106),Z3510⟩,⟨Z769,Z1437,Z2343,Z3762⟩⟩,⟨⟨⟨Z158,Z3957,Z158,Z158⟩,Z954,Z1589,Z2693⟩,⟨⟨Z452,Z4029,Z452,Z452⟩,(R u71 Z1169 71),Z1867,Z3281⟩,⟨⟨Z605,Z4112,Z605,Z605⟩,Z1369,(R (R Z2191 u41 41) u59 59),Z3574⟩,⟨Z796,Z1490,(R u106 Z2373 106),Z3832⟩⟩,⟨⟨⟨Z192,Z3975,Z192,Z192⟩,Z1014,Z1632,Z2813⟩,⟨⟨(R u106 Z482 106),Z4048,(R u106 Z482 106),(R u106 Z482 106)⟩,Z1200,(R u101 Z1935 101),Z3335⟩,⟨⟨Z671,(R Z4146 u63 63),Z671,Z671⟩,Z1399,Z2241,Z3620⟩,⟨(R u1 Z823 1),Z1511,(R u121 (R u114 Z2516 114) 121),Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3917,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z895,Z1539,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u71 Z330 71),Z3997,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1098,Z1751,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z538,Z4072,Z538,Z538⟩,(R u121 Z1277 121),Z2031,Z3434⟩,⟨(R u71 Z736 71),Z1425,Z2268,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3941,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z921,Z1556,Z2665⟩,⟨⟨(R u1 Z389 1),Z4015,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1135 7),Z1825,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z577,Z4097,Z577,Z577⟩,Z1331,(R u106 Z2152 106),Z3525⟩,⟨Z774,Z1441,(R u106 Z2356 106),Z3789⟩⟩,⟨⟨⟨Z163,Z3961,Z163,Z163⟩,Z966,Z1595,Z2757⟩,⟨⟨(R Z465 u42 42),(R Z4033 u63 63),(R Z465 u42 42),(R Z465 u42 42)⟩,(R u71 Z1175 71),(R u37 Z1879 37),(R Z3285 u63 63)⟩,⟨⟨Z628,(R Z4124 u120 120),Z628,Z628⟩,Z1384,(R (R Z2219 u111 111) u123 123),Z3579⟩,⟨Z800,(R Z1499 u125 125),Z2383,Z3861⟩⟩,⟨⟨⟨Z284,(R Z3979 u63 63),Z284,Z284⟩,Z1020,Z1653,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R u106 Z486 106),Z4053,(R u106 Z486 106),(R u106 Z486 106)⟩,Z1209,(R u101 Z1939 101),Z3359⟩,⟨⟨Z681,Z4151,Z681,Z681⟩,Z1403,(R u106 Z2251 106),Z3651⟩,⟨(R u65 Z845 65),Z1515,(R u114 Z2571 114),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3924,(R u1 Z39 1),(R u1 Z39 1)⟩,Z902,Z1543,(R Z2641 u123 123)⟩,⟨⟨Z360,Z4001,Z360,Z360⟩,Z1107,(R u114 (R u106 Z1755 106) 114),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z545,Z4077,Z545,Z545⟩,Z1288,(R Z2060 u120 120),Z3449⟩,⟨(R u71 Z748 71),Z1429,(R u37 Z2278 37),Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3945,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z928,Z1565,(R u114 Z2676 114)⟩,⟨⟨(R u65 Z422 65),Z4019,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1148 7),Z1842,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z593,(R Z4101 u63 63),Z593,Z593⟩,(R Z1339 u122 122),(R u106 Z2161 106),Z3540⟩,⟨Z778,Z1447,Z2365,Z3824⟩⟩,⟨⟨⟨Z182,Z3965,Z182,Z182⟩,Z992,Z1603,(R u114 Z2796 114)⟩,⟨⟨Z472,Z4037,Z472,Z472⟩,Z1187,(R u101 Z1891 101),Z3321⟩,⟨⟨(R Z646 u69 69),Z4128,(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1391 u123 123),Z2223,Z3612⟩,⟨Z804,Z1503,Z2456,Z3866⟩⟩,⟨⟨⟨Z293,Z3983,Z293,Z293⟩,Z1025,(R Z1657 u128 128),Z2880⟩,⟨⟨Z497,Z4058,Z497,Z497⟩,Z1220,(R u37 (R u7 Z1971 7) 37),Z3384⟩,⟨⟨Z690,Z4160,Z690,Z690⟩,Z1407,Z2255,Z3656⟩,⟨(R u65 Z853 65),Z1520,(R u114 Z2579 114),Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3906,(R u65 Z22 65),(R u65 Z22 65)⟩,Z869,Z1532,(R (R u114 Z2589 114) u122 122)⟩,⟨⟨(R u7 Z316 7),Z3988,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1051,(R u101 (R u65 Z1698 65) 101),Z2885⟩,⟨⟨Z519,(R Z4064 u63 63),Z519,Z519⟩,(R Z1233 u120 120),(R u101 (R u71 Z2000 71) 101),Z3395⟩,⟨⟨Z704,Z4165,Z704,Z704⟩,Z1412,(R u106 Z2260 106),Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3934,(R u65 Z63 65),(R u65 Z63 65)⟩,Z907,Z1548,Z2652⟩,⟨⟨(R u71 Z366 71),Z4006,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1122,Z1787,Z3158⟩,⟨⟨Z567,Z4083,Z567,Z567⟩,Z1317,(R u121 Z2102 121),Z3501⟩,⟨Z764,Z1434,Z2329,Z3759⟩⟩,⟨⟨⟨Z155,Z3952,Z155,Z155⟩,Z947,Z1585,(R u114 Z2687 114)⟩,⟨⟨Z441,Z4024,Z441,Z441⟩,(R u71 Z1163 71),Z1864,Z3278⟩,⟨⟨Z598,Z4109,Z598,Z598⟩,(R (R Z1364 u25 25) u59 59),(R (R u106 Z2169 106) u122 122),Z3569⟩,⟨Z791,Z1476,Z2370,Z3829⟩⟩,⟨⟨⟨Z189,Z3970,Z189,Z189⟩,Z1002,Z1629,Z2806⟩,⟨⟨(R u106 Z479 106),Z4043,(R u106 Z479 106),(R u106 Z479 106)⟩,Z1195,(R u37 Z1911 37),Z3328⟩,⟨⟨Z659,(R Z4143 u120 120),Z659,Z659⟩,Z1396,Z2232,Z3617⟩,⟨Z810,Z1508,(R (R Z2484 u111 111) u128 128),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3910,(R u65 Z31 65),(R u65 Z31 65)⟩,Z891,Z1536,Z2594⟩,⟨⟨(R u71 Z321 71),Z3994,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1073 u69 69) u117 117),(R (R Z1737 u42 42) u50 50),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z529,Z4068,Z529,Z529⟩,(R u121 Z1271 121),Z2028,Z3427⟩,⟨(R u7 Z723 7),Z1422,(R u106 Z2264 106),Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3938 u63 63),(R u65 Z70 65),(R u65 Z70 65)⟩,Z911,Z1553,Z2656⟩,⟨⟨(R u71 Z370 71),Z4012,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1126,Z1814,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z572,Z4090,Z572,Z572⟩,Z1325,(R u106 Z2147 106),Z3512⟩,⟨Z770,Z1438,Z2344,Z3763⟩⟩,⟨⟨⟨Z159,Z3958,Z159,Z159⟩,Z958,Z1590,(R u37 Z2703 37)⟩,⟨⟨Z454,(R Z4030 u120 120),Z454,Z454⟩,(R u71 Z1171 71),Z1868,Z3282⟩,⟨⟨Z609,(R Z4113 u63 63),Z609,Z609⟩,Z1372,(R (R Z2194 u41 41) u59 59),Z3575⟩,⟨Z797,(R Z1495 u125 125),(R u106 Z2374 106),Z3854⟩⟩,⟨⟨⟨Z259,(R Z3976 u120 120),Z259,Z259⟩,Z1017,Z1633,(R Z2832 u63 63)⟩,⟨⟨Z483,(R Z4049 u63 63),Z483,Z483⟩,Z1201,(R u101 Z1936 101),Z3339⟩,⟨⟨Z675,Z4148,Z675,Z675⟩,Z1400,Z2242,Z3635⟩,⟨(R (R Z833 u25 25) u49 49),Z1512,(R u121 (R u114 Z2523 114) 121),Z3881⟩⟩⟩,⟨⟨⟨⟨Z35,Z3919,Z35,Z35⟩,(R u114 Z897 114),Z1540,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u71 Z331 71),(R Z3998 u63 63),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1100,(R u114 (R u106 Z1752 106) 114),Z3052⟩,⟨⟨Z540,Z4074,Z540,Z540⟩,(R u121 Z1279 121),Z2033,Z3436⟩,⟨(R u71 Z739 71),Z1426,Z2269,Z3724⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3942,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z922,Z1558,Z2666⟩,⟨⟨(R u65 Z415 65),(R Z4016 u63 63),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1137 7),Z1836,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z579,Z4098,Z579,Z579⟩,(R Z1336 u122 122),(R u106 Z2154 106),Z3528⟩,⟨Z775,Z1442,Z2358,Z3791⟩⟩,⟨⟨⟨Z178,Z3962,Z178,Z178⟩,Z969,Z1597,Z2767⟩,⟨⟨Z467,Z4034,Z467,Z467⟩,Z1182,(R u37 Z1880 37),Z3317⟩,⟨⟨Z631,(R Z4125 u120 120),Z631,Z631⟩,Z1388,(R Z2220 u123 123),Z3589⟩,⟨Z801,Z1500,Z2389,Z3862⟩⟩,⟨⟨⟨Z285,Z3980,Z285,Z285⟩,Z1021,(R Z1654 u128 128),Z2863⟩,⟨⟨Z487,Z4054,Z487,Z487⟩,Z1210,(R u101 Z1941 101),Z3372⟩,⟨⟨Z682,(R Z4152 u63 63),Z682,Z682⟩,Z1404,(R u106 Z2252 106),Z3652⟩,⟨(R u65 Z847 65),Z1516,(R u114 Z2573 114),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3925,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u114 Z903 114),Z1544,(R Z2642 u123 123)⟩,⟨⟨(R u71 Z362 71),Z4002,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1109,(R u106 Z1756 106),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z546,(R Z4078 u63 63),Z546,Z546⟩,Z1305,(R Z2061 u120 120),Z3458⟩,⟨Z758,Z1430,(R u101 Z2307 101),Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3946,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z932,(R Z1577 u63 63),(R u114 Z2677 114)⟩,⟨⟨(R u65 Z424 65),Z4020,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1149 7),Z1843,(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z594,(R Z4102 u63 63),Z594,Z594⟩,(R Z1340 u122 122),(R (R u106 Z2164 106) u122 122),Z3550⟩,⟨Z780,(R (R Z1469 u25 25) u61 61),(R u106 Z2366 106),Z3825⟩⟩,⟨⟨⟨Z183,Z3966,Z183,Z183⟩,Z994,Z1604,(R u114 Z2797 114)⟩,⟨⟨(R u106 Z473 106),Z4038,(R u106 Z473 106),(R u106 Z473 106)⟩,Z1189,(R u101 Z1898 101),Z3322⟩,⟨⟨(R Z647 u69 69),Z4129,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1392 u123 123),Z2228,Z3613⟩,⟨Z805,Z1504,Z2460,Z3868⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3984,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1028,(R Z1658 u128 128),Z2881⟩,⟨⟨Z499,Z4060,Z499,Z499⟩,Z1222,(R u37 (R u7 Z1973 7) 37),Z3385⟩,⟨⟨Z699,(R Z4161 u63 63),Z699,Z699⟩,Z1408,Z2256,Z3658⟩,⟨Z859,Z1527,(R u114 Z2580 114),Z3902⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
