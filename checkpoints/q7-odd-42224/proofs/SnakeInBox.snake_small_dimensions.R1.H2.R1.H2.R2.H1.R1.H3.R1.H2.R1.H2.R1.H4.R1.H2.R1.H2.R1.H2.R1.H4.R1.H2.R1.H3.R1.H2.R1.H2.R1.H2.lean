import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2468274 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3490139) (lf 286725) (lf 286725)) (node (lf 127005338443943) (lf 15034081376) (lf 127005338443943) (lf 127005338443943)) (lf 1925315) (lf 16040943787)) (node (node (lf 1302673) (lf 10200743943) (lf 1302673) (lf 1302673)) (lf 12953395345) (lf 12544200349672429731908) (lf 974899)) (node (node (lf 118207768879251) (lf 116558702215196) (lf 118207768879251) (lf 118207768879251)) (lf 68723570860077) (lf 53332555767885) (lf 70927023743073)) (node (node (lf 53328528793629) (lf 14227767350) (lf 53328528793629) (lf 53328528793629)) (lf 17248559265) (lf 9445746397715736690848) (lf 3178789))) (node (node (node (lf 4630814725) (lf 3424613) (lf 4630814725) (lf 4630814725)) (node (lf 58827831877675) (lf 138552693194836) (lf 58827831877675) (lf 58827831877675)) (lf 13758931085) (lf 132507057873125)) (node (node (lf 1319057) (lf 1105999) (lf 1319057) (lf 1319057)) (lf 33538661720085) (lf 118761685827734) (lf 974951)) (node (node (lf 50029725442067) (lf 11274936360) (lf 50029725442067) (lf 50029725442067)) (lf 103916399665325) (lf 123709890928797) (lf 141304358772929)) (node (node (lf 106113677861009) (lf 131953878499386) (lf 106113677861009) (lf 106113677861009)) (lf 97926090784102505085681668) (lf 15638241477) (lf 3522869))) (node (node (node (lf 1122439) (lf 3375473) (lf 1122439) (lf 1122439)) (node (lf 11068532857727317475340) (lf 139653278580836) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 53331750395921) (lf 110620845065368920025317422)) (node (node (lf 46730922074131) (lf 17046757502) (lf 46730922074131) (lf 46730922074131)) (lf 3691421721) (lf 5973385241) (lf 8523833435)) (node (node (lf 51131384602653) (lf 11543371820) (lf 51131384602653) (lf 51131384602653)) (lf 35738356244535) (lf 69825498701855) (lf 3350935)) (node (node (lf 55528894275619) (lf 13422362691) (lf 55528894275619) (lf 55528894275619)) (lf 127008023060679) (lf 1908841) (lf 3342663))) (node (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (lf 16040452267) (lf 8265082710607389065360) (lf 62129856946257)) (node (node (lf 86321931657349) (lf 125354526933016) (lf 86321931657349) (lf 86321931657349)) (lf 34638576050203) (lf 6376104027) (lf 115457138711704186634747966)) (node (node (lf 6375596059) (lf 13893009460) (lf 6375596059) (lf 6375596059)) (lf 140200686117023) (lf 53332690018385) (lf 3293455)) (node (node (lf 125905424130181) (lf 17046683715) (lf 125905424130181) (lf 125905424130181)) (lf 8560226109437932765320) (lf 7584161833) (lf 3244369)))) (node (node (node (node (lf 1335429) (lf 3293535) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 15436734566) (lf 1384489) (lf 1384489)) (lf 5436448837) (lf 62129722712109)) (node (node (lf 1433735) (lf 11274616839) (lf 1433735) (lf 1433735)) (lf 1080959579624636560) (lf 121510330671253) (lf 811091)) (node (node (lf 1677910037) (lf 126454307012636) (lf 1677910037) (lf 1677910037)) (lf 35738221912093) (lf 53332555702301) (lf 8658067521)) (node (node (lf 53330676293661) (lf 15435874358) (lf 53330676293661) (lf 53330676293661)) (lf 680003) (lf 6778806307) (lf 3227943))) (node (node (node (lf 13221568645) (lf 3359079) (lf 13221568645) (lf 13221568645)) (node (lf 102815948431523) (lf 126458199326806) (lf 102815948431523) (lf 102815948431523)) (lf 8707854109071898083468) (lf 139104396091597)) (node (node (lf 1543675923) (lf 14362001415) (lf 1543675923) (lf 1543675923)) (lf 103366241058964) (lf 53332287348821) (lf 8523800663)) (node (node (lf 102815008792731) (lf 123156577386536) (lf 102815008792731) (lf 102815008792731)) (lf 139100906021021) (lf 139103053652125) (lf 141303419248833)) (node (node (lf 8265006124671624773776) (lf 13087801408) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 125908377215173) (lf 57731273482311) (lf 3326269))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 11611234445) (lf 138554572243056) (lf 11611234445) (lf 11611234445)) (lf 62127843385361) (lf 140203907735787)) (node (node (lf 46731190542357) (lf 98966247473176) (lf 46731190542357) (lf 46731190542357)) (lf 532535) (lf 5973286937) (lf 2072701)) (node (node (lf 85837127663781805736230924) (lf 125355869110316) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 69823350956063) (lf 140202833862875) (lf 3514795)) (node (node (lf 55528357404677) (lf 14228676692) (lf 55528357404677) (lf 55528357404677)) (lf 1646665) (lf 57731273498665) (lf 3457353))) (node (node (node (lf 42334217805837) (lf 3391869) (lf 42334217805837) (lf 42334217805837)) (lf 11745468585) (lf 6107603027) (lf 13577380161132323242088)) (node (node (lf 117108257235077) (lf 139648178307096) (lf 117108257235077) (lf 117108257235077)) (lf 104466222637226) (lf 6107586587) (lf 140754603065566)) (node (node (lf 10805829783) (lf 125356405981236) (lf 10805829783) (lf 10805829783)) (lf 1144019871287591070) (lf 106390194929469984315408416) (lf 3211543)) (node (node (lf 8412490009117514285188) (lf 116561655005256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 647245) (lf 132506789404873) (lf 3375445)))) (node (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (node (lf 11342766217) (lf 16913129596) (lf 11342766217) (lf 11342766217)) (lf 6241755205) (lf 68727060930661)) (node (node (lf 1187857) (lf 12080701492) (lf 1187857) (lf 1187857)) (lf 3691405331) (lf 103367511432038939215151126) (lf 2072805)) (node (node (lf 720660063086346376) (lf 94569274638376) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723570810925) (lf 68725718556701) (lf 8657969249)) (node (node (lf 106113677910169) (lf 105565599039546) (lf 106113677910169) (lf 106113677910169)) (lf 1613893) (lf 57731139264581) (lf 3522857))) (node (node (node (lf 13221666949) (lf 3506535) (lf 13221666949) (lf 13221666949)) (node (lf 837765199746654370) (lf 125359358771296) (lf 837765199746654370) (lf 837765199746654370)) (lf 909391) (lf 9298226494919463764140)) (node (node (lf 5570256915) (lf 15301927012) (lf 5570256915) (lf 5570256915)) (lf 4228309031) (lf 53332287348809) (lf 7986667575)) (node (node (lf 981871590655615122) (lf 138549740404776) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557073053) (lf 9298154428528259072156) (lf 3162371)) (node (node (lf 3422904355) (lf 116561118134336) (lf 3422904355) (lf 3422904355)) (lf 8412634141899923931268) (lf 108203214755541699262988326) (lf 3178821))) (node (node (node (lf 79791760605864921497911300) (lf 3506547) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449468967) (lf 101553901350691461298487312) (lf 140203773485287)) (node (node (lf 46731190509573) (lf 10201096216) (lf 46731190509573) (lf 46731190509573)) (lf 4362510361) (lf 123709622509769) (lf 14020102025499227422780)) (node (node (lf 8117414157133615939732) (lf 139649520484396) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823216705583) (lf 140202699612375) (lf 3227913)) (node (node (lf 99517145063587) (lf 15301640259) (lf 99517145063587) (lf 99517145063587)) (lf 99135754527527676485877828) (lf 7047274537) (lf 3244363))) (node (node (node (lf 95118293049477) (lf 3506557) (lf 95118293049477) (lf 95118293049477)) (lf 16174669993) (lf 102157552558725185994768402) (lf 16175194349)) (node (node (lf 7822230220957683957892) (lf 10469425180) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 104466155389082) (lf 14967070875) (lf 140203706269886)) (node (node (lf 12819095707) (lf 139650057355316) (lf 12819095707) (lf 12819095707)) (lf 35738356260897) (lf 123709890961617) (lf 3195163)) (node (node (lf 56628003266595) (lf 126457259802696) (lf 56628003266595) (lf 56628003266595)) (lf 12175328519692063703106) (lf 128108474212521) (lf 3490133)))) (node (node (node (node (lf 872488965) (lf 3228003) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 123159530176596) (lf 1400875) (lf 1400875)) (lf 14832771277) (lf 68727060930605)) (node (node (lf 9731940489) (lf 12885426183) (lf 9731940489) (lf 9731940489)) (lf 33538661834789) (lf 119311441649815) (lf 1876149)) (node (node (lf 972865490711117960) (lf 105564391079976) (lf 972865490711117960) (lf 972865490711117960)) (lf 106115557187765) (lf 123709890977949) (lf 141304359002337)) (node (node (lf 106113677893785) (lf 116560715481146) (lf 106113677893785) (lf 106113677893785)) (lf 55530236715013) (lf 13134568226422340206628) (lf 3522861))) (node (node (node (lf 73735) (lf 3244399) (lf 73735) (lf 73735)) (node (lf 59927477723173) (lf 139653010145376) (lf 59927477723173) (lf 59927477723173)) (lf 1958095) (lf 69826572574827)) (node (node (lf 10403111059) (lf 16107233392) (lf 10403111059) (lf 10403111059)) (lf 34638307581975) (lf 53332287332425) (lf 8389615723)) (node (node (lf 18143888236557) (lf 102266124582956) (lf 18143888236557) (lf 18143888236557)) (lf 139100905971885) (lf 69825498701915) (lf 3252619)) (node (node (lf 93469629776035) (lf 126456722931776) (lf 93469629776035) (lf 93469629776035)) (lf 56630687899719) (lf 130857454854310) (lf 3162439))) (node (node (node (lf 110511187435657) (lf 3424633) (lf 110511187435657) (lf 110511187435657)) (lf 1564847) (lf 132506252353737) (lf 9372026984762365821102)) (node (node (lf 86321931657363) (lf 13892780056) (lf 86321931657363) (lf 86321931657363)) (lf 532521) (lf 119311307448473) (lf 1153060608667254972)) (node (node (lf 1302559) (lf 12080144436) (lf 1302559) (lf 1302559)) (lf 106115691405487) (lf 8265145767599913156766) (lf 3162383)) (node (node (lf 99517413531813) (lf 16107044931) (lf 99517413531813) (lf 99517413531813)) (lf 114912455614601) (lf 7047258185) (lf 3457357))) (node (node (node (lf 647199) (lf 3408255) (lf 647199) (lf 647199)) (lf 16174653609) (lf 46734814781461) (lf 9445818464107210014928)) (node (node (lf 47832447049751) (lf 13087506460) (lf 47832447049751) (lf 47832447049751)) (lf 33539064504365) (lf 68725987057755) (lf 70927023841377)) (node (node (lf 14966841503) (lf 1597494) (lf 14966841503) (lf 14966841503)) (lf 11806492703664705601568) (lf 9445746397716005191888) (lf 3211553)) (node (node (lf 88859811084653856798556166) (lf 14227767375) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1925325) (lf 7449960547) (lf 3424599))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211615) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 783718705347707014) (lf 15301640271) (lf 783718705347707014) (lf 783718705347707014)) (lf 1925339) (lf 130857723322538)) (node (node (lf 1433745) (lf 10201653272) (lf 1433745) (lf 1433745)) (lf 16174817449) (lf 12544200349672429731860) (lf 1007715)) (node (node (lf 118208171548823) (lf 117658213859356) (lf 118208171548823) (lf 118208171548823)) (lf 68723570860061) (lf 68725987057749) (lf 70927023611969)) (node (node (lf 53328528777241) (lf 14362001462) (lf 53328528777241) (lf 53328528777241)) (lf 1153027620231151776) (lf 9445746396616225063072) (lf 3309861))) (node (node (node (lf 9463472261) (lf 3457381) (lf 9463472261) (lf 9463472261)) (node (lf 10994736874783114616866) (lf 139652204838996) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15906611405) (lf 139104396091627)) (node (node (lf 14027071633) (lf 1695879) (lf 14027071633) (lf 14027071633)) (lf 11363464594523139899412) (lf 999917878962077846) (lf 974935)) (node (node (lf 50031738724379) (lf 13892911144) (lf 50031738724379) (lf 50031738724379)) (lf 103916399665309) (lf 139103322218701) (lf 141304224686305)) (node (node (lf 123705863905425) (lf 138550948364346) (lf 123705863905425) (lf 123705863905425)) (lf 97926681079912863791333380) (lf 1062977070777794724) (lf 3359031))) (node (node (node (lf 1237127) (lf 3408241) (lf 1237127) (lf 1237127)) (node (lf 11068532865973856059404) (lf 131956831289446) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 62127843418129) (lf 110621361578709332567638062)) (node (node (lf 29139004465171) (lf 85772107743256) (lf 29139004465171) (lf 29139004465171)) (lf 450613) (lf 6510288969) (lf 8523833403)) (node (node (lf 51131384569877) (lf 116559775957036) (lf 51131384569877) (lf 51131384569877)) (lf 69823350956091) (lf 105784551419033653416149022) (lf 3416479)) (node (node (lf 55528357437477) (lf 13423370312) (lf 55528357437477) (lf 55528357437477)) (lf 7896134315035445444742) (lf 62129454243941) (lf 3375433))) (node (node (node (lf 24740957921293) (lf 3187075) (lf 24740957921293) (lf 24740957921293)) (lf 12819226791) (lf 8855378520966094717072) (lf 62129856913489)) (node (node (lf 99516339658901) (lf 126454038577176) (lf 99516339658901) (lf 99516339658901)) (lf 94905178124558541550665770) (lf 6241869907) (lf 115457138711704186634616894)) (node (node (lf 4228112407) (lf 116560312827956) (lf 4228112407) (lf 4228112407)) (lf 140200551866543) (lf 106390194929471084095537232) (lf 3326223)) (node (node (lf 99517413499013) (lf 17047249022) (lf 99517413499013) (lf 99517413499013)) (lf 8560262138234951729288) (lf 132506789404901) (lf 3342673)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 16107044943) (lf 22542605918217) (lf 22542605918217)) (lf 6241787981) (lf 68726792478821)) (node (node (lf 1433759) (lf 11275395112) (lf 1433759) (lf 1433759)) (lf 3959857203) (lf 990910679573102740) (lf 811059)) (node (node (lf 2214797335) (lf 131951865233436) (lf 2214797335) (lf 2214797335)) (lf 68723839311917) (lf 68725987057693) (lf 70926889525345)) (node (node (lf 87045020344130017658339344) (lf 16107044918) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 811075) (lf 7181492323) (lf 3309863))) (node (node (node (lf 11074117765) (lf 3408231) (lf 11074117765) (lf 11074117765)) (node (lf 129205167038635) (lf 131955757547606) (lf 129205167038635) (lf 129205167038635)) (lf 663631) (lf 139104396091565)) (node (node (lf 1812111379) (lf 14362402902) (lf 1812111379) (lf 1812111379)) (lf 4228309043) (lf 48934106603593) (lf 8523800631)) (node (node (lf 102814874558611) (lf 125355600674856) (lf 102814874558611) (lf 102814874558611)) (lf 106115557138605) (lf 9298167940976811344076) (lf 1157564759124345056)) (node (node (lf 1335331) (lf 109964048269376) (lf 1335331) (lf 1335331)) (lf 117111478853765) (lf 61029942616135) (lf 3350935))) (node (node (node (lf 40134925950981) (lf 3359091) (lf 40134925950981) (lf 40134925950981)) (node (lf 11611185293) (lf 139654083887216) (lf 11611185293) (lf 11611185293)) (lf 62128917192721) (lf 140203907735783)) (node (node (lf 46730922074117) (lf 10200989720) (lf 46730922074117) (lf 46730922074117)) (lf 450601) (lf 123709622509781) (lf 70926889492573)) (node (node (lf 121506572230805) (lf 126455380754476) (lf 121506572230805) (lf 121506572230805)) (lf 34638576148527) (lf 140202833862871) (lf 3547567)) (node (node (lf 55528894275589) (lf 14362001475) (lf 55528894275589) (lf 55528894275589)) (lf 44535120453701) (lf 7584161895) (lf 3490121))) (node (node (node (lf 9887797112474236461060) (lf 3416479) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12953444525) (lf 5704933395) (lf 13577380161132323242064)) (node (node (lf 117110136316053) (lf 92369446043676) (lf 117110136316053) (lf 117110136316053)) (lf 104466222637210) (lf 104576584825608357357961242) (lf 140754603065534)) (node (node (lf 12819112095) (lf 126455917625396) (lf 12819112095) (lf 12819112095)) (lf 1144019321196232862) (lf 123710025212121) (lf 3227927)) (node (node (lf 8412526040113556504708) (lf 117661166649416) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 745549) (lf 132506789404841) (lf 3391829)))) (node (node (node (node (lf 1597587) (lf 3440993) (lf 1597587) (lf 1597587)) (node (lf 11342749833) (lf 17046683727) (lf 11342749833) (lf 11342749833)) (lf 7315628109) (lf 62129722662989)) (node (node (lf 5435957261) (lf 442375) (lf 5435957261) (lf 5435957261)) (lf 3959840803) (lf 103367511405016791359471638) (lf 2072789)) (node (node (lf 972865490711134356) (lf 98967321215016) (lf 972865490711134356) (lf 972865490711134356)) (lf 68723570810909) (lf 68725718491165) (lf 8657969217)) (node (node (lf 123705863954585) (lf 13087752250) (lf 123705863954585) (lf 123705863954585)) (lf 46734412161093) (lf 59930430971973) (lf 3195179))) (node (node (node (lf 13221798021) (lf 3441003) (lf 13221798021) (lf 13221798021)) (node (lf 1053937981860438178) (lf 126458870415456) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1712335) (lf 9298240007367613317292)) (node (node (lf 82814444134824463330082835) (lf 15435874311) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228309015) (lf 6510288983) (lf 974953)) (node (node (lf 981886983952621714) (lf 139649252048936) (lf 981886983952621714) (lf 981886983952621714)) (lf 139101174472877) (lf 9298167940976408625308) (lf 3187075)) (node (node (lf 87650737709102135901454371) (lf 117660629778496) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8412670170696942895236) (lf 108203214782563847118569510) (lf 3195205))) (node (node (node (lf 92919001325701) (lf 3252619) (lf 92919001325701) (lf 92919001325701)) (lf 7449600047) (lf 123709085556937) (lf 140203773485231)) (node (node (lf 46732801187861) (lf 13087473688) (lf 46732801187861) (lf 46732801187861)) (lf 532533) (lf 123709622509721) (lf 14020088513050138345532)) (node (node (lf 8117414157133615939724) (lf 12080037940) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 69823216705567) (lf 122610245099679) (lf 3293449)) (node (node (lf 125905424130211) (lf 15302418532) (lf 125905424130211) (lf 125905424130211)) (lf 99135754527523827993837576) (lf 7584161893) (lf 3293515))) (node (node (node (lf 774704907479523460) (lf 3539325) (lf 774704907479523460) (lf 774704907479523460)) (lf 16174817455) (lf 1744981) (lf 16175194321)) (node (node (lf 1237015) (lf 102265050841116) (lf 1237015) (lf 1237015)) (lf 1548349) (lf 122060556427418) (lf 2105473)) (node (node (lf 14966579355) (lf 12482723894) (lf 14966579355) (lf 14966579355)) (lf 4362592289) (lf 141302345474265) (lf 3244315)) (node (node (lf 56628540137507) (lf 131954818023496) (lf 56628540137507) (lf 56628540137507)) (lf 1695949) (lf 132506789159081) (lf 3539285)))) (node (node (node (node (lf 4630585349) (lf 3342691) (lf 4630585349) (lf 4630585349)) (node (lf 32438747504683) (lf 125358553464916) (lf 32438747504683) (lf 32438747504683)) (lf 14027432077) (lf 68726792429613)) (node (node (lf 1187981) (lf 12886007872) (lf 1187981) (lf 1187981)) (lf 4094074917) (lf 122060287959238) (lf 1745077)) (node (node (lf 17044376608787) (lf 11274838056) (lf 17044376608787) (lf 17044376608787)) (lf 106115557187757) (lf 139103053766869) (lf 141304359002305)) (node (node (lf 123705863938201) (lf 123157785346106) (lf 123705863938201) (lf 123705863938201)) (lf 55531042086981) (lf 13134550210374361710628) (lf 3424565))) (node (node (node (lf 188423) (lf 3285391) (lf 188423) (lf 188423)) (node (lf 59926403915789) (lf 126459138850916) (lf 59926403915789) (lf 59926403915789)) (lf 1712209) (lf 69826572574823)) (node (node (lf 84672462880915) (lf 16912449543) (lf 84672462880915) (lf 84672462880915)) (lf 93696104730988573316399126) (lf 6510288981) (lf 8389615707)) (node (node (lf 15944730714125) (lf 105564659515436) (lf 15944730714125) (lf 15944730714125)) (lf 139100905971869) (lf 53332690034719) (lf 3260675)) (node (node (lf 1351717) (lf 131954281152576) (lf 1351717) (lf 1351717)) (lf 98530627489893313900199942) (lf 1071984270166769830) (lf 3211591))) (node (node (node (lf 110512261243017) (lf 3449251) (lf 110512261243017) (lf 110512261243017)) (lf 1958063) (lf 123709085524113) (lf 9372022478413690945710)) (node (node (lf 99516071190675) (lf 116558433779736) (lf 99516071190675) (lf 99516071190675)) (lf 532505) (lf 123709622395033) (lf 2089087)) (node (node (lf 2214846487) (lf 13087703092) (lf 2214846487) (lf 2214846487)) (lf 106115691405471) (lf 9371954918371161129118) (lf 3211535)) (node (node (lf 125905692598437) (lf 16107724912) (lf 125905692598437) (lf 125905692598437)) (lf 119310502109321) (lf 7047258153) (lf 3490125))) (node (node (node (lf 647215) (lf 3441023) (lf 647215) (lf 647215)) (lf 12953428113) (lf 51133264076869) (lf 1007735)) (node (node (lf 84022336846697872777953286) (lf 109961632350236) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 33539064504349) (lf 53332555816989) (lf 8658083953)) (node (node (lf 8191210140627843104918) (lf 13422362678) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12953575613) (lf 8302034753247350751392) (lf 3277089)) (node (node (lf 88859811120685952352403462) (lf 14228774996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1794255) (lf 7449960491) (lf 3473751))))) (node (node (node (node (node (lf 1106053) (lf 3244383) (lf 1106053) (lf 1106053)) (node (lf 1035923583082487942) (lf 15302516836) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1053962173398220994) (lf 1941613)) (node (node (lf 1695889) (lf 10469212167) (lf 1695889) (lf 1695889)) (lf 16174620817) (lf 12544182333624451366932) (lf 1007699)) (node (node (lf 963857191810515078) (lf 123155772080156) (lf 963857191810515078) (lf 963857191810515078)) (lf 35738221977645) (lf 53332555767837) (lf 8658067569)) (node (node (lf 35736342732817) (lf 15033172022) (lf 35736342732817) (lf 35736342732817)) (lf 565315) (lf 6913040483) (lf 3162407))) (node (node (node (lf 10000343173) (lf 3506533) (lf 10000343173) (lf 10000343173)) (node (lf 10994736881380318601250) (lf 123159664394326) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 14832738445) (lf 132507057873069)) (node (node (lf 1712273) (lf 14227767303) (lf 1712273) (lf 1712273)) (lf 12685058213) (lf 122060220711062) (lf 974903)) (node (node (lf 10404224882845128286226) (lf 116559507521576) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139100906021045) (lf 123709890863261) (lf 141304224686273)) (node (node (lf 123708011454617) (lf 139650460008506) (lf 123708011454617) (lf 123708011454617)) (lf 125907840344261) (lf 1892455) (lf 3359035))) (node (node (node (lf 1368199) (lf 3441009) (lf 1368199) (lf 1368199)) (node (lf 11068532865973856010252) (lf 138553901154406) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 62128917192777) (lf 110621361574202983892762670)) (node (node (lf 46731190509587) (lf 92369177608216) (lf 46731190509587) (lf 46731190509587)) (lf 4362526761) (lf 53332287234073) (lf 8255266875)) (node (node (lf 85837127663781805736280084) (lf 117659287601196) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823350956087) (lf 105785658223678075989245982) (lf 3449251)) (node (node (lf 55528088969221) (lf 1597519) (lf 55528088969221) (lf 55528088969221)) (lf 8486430125394151096454) (lf 7047274597) (lf 3408201))) (node (node (node (lf 42333143965709) (lf 3219847) (lf 42333143965709) (lf 42333143965709)) (lf 16040452263) (lf 8855446076609906966672) (lf 62129722695761)) (node (node (lf 117108525703317) (lf 131951596797976) (lf 117108525703317) (lf 117108525703317)) (lf 94905178124558541550665754) (lf 6241869851) (lf 115457138711704186097745982)) (node (node (lf 6375596055) (lf 117659824472116) (lf 6375596055) (lf 6375596055)) (lf 140200551866527) (lf 106390194929471084095537184) (lf 3424531)) (node (node (lf 125906229436549) (lf 13422420040) (lf 125906229436549) (lf 125906229436549)) (lf 8560262142083443769480) (lf 128108608659657) (lf 3195219)))) (node (node (node (node (lf 1204359) (lf 3342687) (lf 1204359) (lf 1204359)) (node (lf 10920940888539839889416) (lf 16107823216) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 7315529805) (lf 59930565189677)) (node (node (lf 1695903) (lf 11543830572) (lf 1695903) (lf 1695903)) (lf 3959873587) (lf 1761367) (lf 679987)) (node (node (lf 2214797333) (lf 138548935098396) (lf 2214797333) (lf 2214797333)) (lf 68723839311901) (lf 68725718556749) (lf 70926889525313)) (node (node (lf 87046201075363972919787536) (lf 16912449590) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 1614019) (lf 106993846205060452603936802) (lf 3326247))) (node (node (node (lf 13221601413) (lf 3424615) (lf 13221601413) (lf 13221601413)) (node (lf 102816082649251) (lf 138552827412566) (lf 102816082649251) (lf 102816082649251)) (lf 647239) (lf 9298240007368016167084)) (node (node (lf 1812127763) (lf 15033491552) (lf 1812127763) (lf 1812127763)) (lf 3691405351) (lf 5973401685) (lf 7986798679)) (node (node (lf 120409073885339) (lf 126455112319016) (lf 120409073885339) (lf 120409073885339)) (lf 106115557138589) (lf 8265136760400524181660) (lf 1157564758318907584)) (node (node (lf 2617548835) (lf 12885549120) (lf 2617548835) (lf 2617548835)) (lf 125907571875973) (lf 108203214782563847118798918) (lf 3522881))) (node (node (node (lf 79790579942186610048679940) (lf 3391859) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7449468971) (lf 139654889193596) (lf 7449468971) (lf 7449468971)) (lf 101553310987325458780586000) (lf 132507192058031)) (node (node (lf 46732801155093) (lf 102264782405656) (lf 46732801155093) (lf 46732801155093)) (lf 450585) (lf 119311441764553) (lf 14020102025499227553884)) (node (node (lf 6936696433977169445004) (lf 131952938975276) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 34638576148511) (lf 123710025162911) (lf 3178761)) (node (node (lf 88253503491431971867082756) (lf 14362894422) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 48933703852101) (lf 62129454243881) (lf 3162443))) (node (node (node (lf 86321394720901) (lf 3441021) (lf 86321394720901) (lf 86321394720901)) (lf 16174669997) (lf 6107619411) (lf 13577380161132323209296)) (node (node (lf 99516339626117) (lf 94568469331996) (lf 99516339626117) (lf 99516339626117)) (lf 855787295844155546) (lf 14967087323) (lf 140754602934462)) (node (node (lf 14966595743) (lf 131953475846196) (lf 14966595743) (lf 14966595743)) (lf 1581121) (lf 123710025212113) (lf 3277079)) (node (node (lf 8412526040113757855876) (lf 123158724870216) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 745551) (lf 128108608430249) (lf 3424597)))) (node (node (node (node (lf 1597603) (lf 3490145) (lf 1597603) (lf 1597603)) (node (lf 128104447385737) (lf 17047347326) (lf 128104447385737) (lf 128104447385737)) (lf 100344827939109294114897932) (lf 62129722662957)) (node (node (lf 5435957257) (lf 1105974) (lf 5435957257) (lf 5435957257)) (lf 3959840787) (lf 103367511432038939215052822) (lf 2072757)) (node (node (lf 972861642219094152) (lf 11274731560) (lf 972861642219094152) (lf 972861642219094152)) (lf 68723570745373) (lf 123709890978005) (lf 8657838145)) (node (node (lf 123708011454623) (lf 109963645616186) (lf 123708011454623) (lf 123708011454623)) (lf 55530505183301) (lf 57731139018789) (lf 3309867))) (node (node (node (lf 7231862348606289805445) (lf 3162479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1053944579064430763) (lf 131956428636256) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1695943) (lf 1957999)) (node (node (lf 10134659219) (lf 15436144742) (lf 10134659219) (lf 10134659219)) (lf 3691307031) (lf 53332287348761) (lf 1693423836555182168)) (node (node (lf 1286173) (lf 98967589650476) (lf 1286173) (lf 1286173)) (lf 139101174472861) (lf 1826911) (lf 3195139)) (node (node (lf 11476967587) (lf 123158187999296) (lf 11476967587) (lf 11476967587)) (lf 8412670172895966150788) (lf 131407143297191) (lf 3227973))) (node (node (node (lf 110511187370117) (lf 3375481) (lf 110511187370117) (lf 110511187370117)) (lf 1433771) (lf 132505178579145) (lf 140203773452463)) (node (node (lf 46732801122309) (lf 109961363914776) (lf 46732801122309) (lf 46732801122309)) (lf 434217) (lf 119311441666201) (lf 14020102025498287898684)) (node (node (lf 8117414155484147122316) (lf 102266661453876) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 69823216672815) (lf 140202699612319) (lf 3326217)) (node (node (lf 99517413499043) (lf 15435874371) (lf 99517413499043) (lf 99517413499043)) (lf 99135754527527676485877768) (lf 62129454227529) (lf 3342667))) (node (node (node (lf 918828891648401540) (lf 3359103) (lf 918828891648401540) (lf 918828891648401540)) (lf 12953428137) (lf 48933972369477) (lf 17248952557)) (node (node (lf 47830433718291) (lf 105563585773596) (lf 47830433718291) (lf 47830433718291)) (lf 35738222026797) (lf 1810525) (lf 8658083965)) (node (node (lf 12819095703) (lf 12885426230) (lf 12819095703) (lf 12819095703)) (lf 4362575905) (lf 123709890961569) (lf 3522845)) (node (node (lf 56628540203047) (lf 138551887888456) (lf 56628540203047) (lf 56628540203047)) (lf 1679555) (lf 7449976939) (lf 3359063)))) (node (node (node (node (lf 2483200005) (lf 3375461) (lf 2483200005) (lf 2483200005)) (node (lf 32438613270563) (lf 126458065109076) (lf 32438613270563) (lf 32438613270563)) (lf 14832738501) (lf 59930162339885)) (node (node (lf 14026940557) (lf 13422362631) (lf 14026940557) (lf 14026940557)) (lf 4094074901) (lf 999917878962077846) (lf 138553767657652)) (node (node (lf 32437673631771) (lf 13087604776) (lf 32437673631771) (lf 32437673631771)) (lf 106115557187741) (lf 139103053766813) (lf 141304358904033)) (node (node (lf 106113677893777) (lf 125356808634426) (lf 106113677893777) (lf 106113677893777)) (lf 46734412128261) (lf 13134568224772871192612) (lf 3473717))) (node (node (node (lf 319495) (lf 3309935) (lf 319495) (lf 319495)) (node (lf 11068316684945203691532) (lf 131956697071716) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 53331750395977) (lf 62129856897071)) (node (node (lf 1220629) (lf 16912539772) (lf 1220629) (lf 1220629)) (lf 4362526773) (lf 53332287332377) (lf 8389615675)) (node (node (lf 18143888187405) (lf 13087637548) (lf 18143888187405) (lf 18143888187405)) (lf 9298010295745849426076) (lf 69825498701911) (lf 3293443)) (node (node (lf 55528088969251) (lf 138551351017536) (lf 55528088969251) (lf 55528088969251)) (lf 98531217785703672605851654) (lf 127558852591782) (lf 3227975))) (node (node (node (lf 6198790635083801870468) (lf 3473785) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11745452199) (lf 132505178546321) (lf 1974385)) (node (node (lf 117108257235091) (lf 117657945423896) (lf 117108257235091) (lf 117108257235091)) (lf 335897) (lf 1008925627905638600) (lf 69827243663423)) (node (node (lf 4228128799) (lf 109963242962996) (lf 4228128799) (lf 4228128799)) (lf 140200686117051) (lf 1843297) (lf 3244303)) (node (node (lf 99517145063557) (lf 16912449603) (lf 99517145063557) (lf 99517145063557)) (lf 8560262142083443769540) (lf 57731139051561) (lf 3178833))) (node (node (node (lf 9961593105864873607174) (lf 3473791) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16174817453) (lf 48933972254741) (lf 974947)) (node (node (lf 84023517438318590189256710) (lf 10469629980) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 68723570860085) (lf 68725718605909) (lf 8658083937)) (node (node (lf 1318945) (lf 647222) (lf 1318945) (lf 1318945)) (lf 17248559295) (lf 9445746397716005191840) (lf 3326241)) (node (node (lf 96218610196643) (lf 14362001487) (lf 96218610196643) (lf 96218610196643)) (lf 1925327) (lf 109412288176133265261609002) (lf 3490135))))) (node (node (node (node (node (lf 1204357) (lf 3277151) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 15435874383) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1679437) (lf 62129722712165)) (node (node (lf 1302663) (lf 10470088732) (lf 1302663) (lf 1302663)) (lf 16174817425) (lf 12544200349672429617172) (lf 1007667)) (node (node (lf 1253401) (lf 125354795368476) (lf 1253401) (lf 1253401)) (lf 68723839311925) (lf 68725987057741) (lf 8658067553)) (node (node (lf 53328528777233) (lf 15301640246) (lf 53328528777233) (lf 53328528777233)) (lf 581699) (lf 7181475939) (lf 3211559))) (node (node (node (lf 11074084997) (lf 3539301) (lf 11074084997) (lf 11074084997)) (node (lf 102816082665643) (lf 125358687682646) (lf 102816082665643) (lf 102816082665643)) (lf 15906480269) (lf 132507057823949)) (node (node (lf 1204243) (lf 14228185172) (lf 1204243) (lf 1204243)) (lf 12685058197) (lf 1777753) (lf 8523800679)) (node (node (lf 10404368998033204142098) (lf 117659019165736) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916399599773) (lf 139103053717709) (lf 141304224555201)) (node (node (lf 123708011454609) (lf 12885450816) (lf 123708011454609) (lf 123708011454609)) (lf 112713432342661) (lf 61029942616163) (lf 3440955))) (node (node (node (lf 1630343) (lf 3457393) (lf 1630343) (lf 1630343)) (node (lf 11611234469) (lf 139653412798566) (lf 11611234469) (lf 11611234469)) (lf 53331750363153) (lf 132507192090855)) (node (node (lf 46732801122323) (lf 94568200896536) (lf 46732801122323) (lf 46732801122323)) (lf 4362526745) (lf 6510288921) (lf 8255135803)) (node (node (lf 85837127663780156267462668) (lf 123156845821996) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 69823350956079) (lf 123710025195735) (lf 3482023)) (node (node (lf 55528894341157) (lf 1695939) (lf 55528894341157) (lf 55528894341157)) (lf 8486466157489704943750) (lf 57731273498697) (lf 3424585))) (node (node (node (lf 24740957888517) (lf 3375485) (lf 24740957888517) (lf 24740957888517)) (lf 16040583343) (lf 5839167571) (lf 111225898279995991999184976)) (node (node (lf 99516071190661) (lf 138548666662936) (lf 99516071190661) (lf 99516071190661)) (lf 94905178115550791936065562) (lf 6376087579) (lf 115457138711701987074490430)) (node (node (lf 10805829787) (lf 123157382692916) (lf 10805829787) (lf 10805829787)) (lf 864796144299262110) (lf 106390194929471083827036192) (lf 3277077)) (node (node (lf 8412526040113757855906) (lf 13893173320) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 8560262142083443753096) (lf 128108608659625) (lf 3342675)))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 1335431) (lf 1335431)) (node (lf 11342766245) (lf 16912449615) (lf 11342766245) (lf 11342766245)) (lf 5436448781) (lf 68726792478765)) (node (node (lf 927837191354318982) (lf 12080021511) (lf 927837191354318982) (lf 927837191354318982)) (lf 3691405347) (lf 103367511432038939215151174) (lf 13651140118577370775602)) (node (node (lf 84628054144109948558278664) (lf 139648446742556) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 33538661785629) (lf 51132995575837) (lf 70926889394241)) (node (node (lf 106113677910173) (lf 17046683702) (lf 106113677910173) (lf 106113677910173)) (lf 1630403) (lf 1876069) (lf 3408169))) (node (node (node (lf 11074183301) (lf 3457383) (lf 11074183301) (lf 11074183301)) (node (lf 129205167022243) (lf 139652339056726) (lf 129205167022243) (lf 129205167022243)) (lf 778319) (lf 9298240007368015970476)) (node (node (lf 3422773267) (lf 15301640199) (lf 3422773267) (lf 3422773267)) (lf 3691405335) (lf 48934106603545) (lf 7986798647)) (node (node (lf 120409073901723) (lf 131952670539816) (lf 120409073901723) (lf 120409073901723)) (lf 139101174472885) (lf 9298167940976811344028) (lf 1157563658807279808)) (node (node (lf 2886000675) (lf 13893107776) (lf 2886000675) (lf 2886000675)) (lf 8412670172896167502018) (lf 108203214782563847118798886) (lf 3547567))) (node (node (node (lf 79791760533807327459983364) (lf 3424627) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228243495) (lf 101553901283135817486237712) (lf 140203907735727)) (node (node (lf 29139004465157) (lf 105563317338136) (lf 29139004465157) (lf 29139004465157)) (lf 4362510377) (lf 119311441764505) (lf 14020102025499227553852)) (node (node (lf 8117288054694580748428) (lf 138550008840236) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 69823216705591) (lf 140202833862815) (lf 3211529)) (node (node (lf 95119098552483) (lf 15033983072) (lf 95119098552483) (lf 95119098552483)) (lf 57729796874309) (lf 7047274569) (lf 3195211))) (node (node (node (lf 112710479126669) (lf 3473789) (lf 112710479126669) (lf 112710479126669)) (lf 12953444521) (lf 5839151123) (lf 13577380161132188991568)) (node (node (lf 117110136348821) (lf 98966515908636) (lf 117110136348821) (lf 117110136348821)) (lf 103366643761306) (lf 14832853147) (lf 1153061708313116862)) (node (node (lf 10671579287) (lf 138550545711156) (lf 10671579287) (lf 10671579287)) (lf 4362592317) (lf 141302345490653) (lf 3522841)) (node (node (lf 1368103) (lf 125357748158536) (lf 1368103) (lf 1368103)) (lf 876623) (lf 132506789388489) (lf 3473749)))) (node (node (node (node (lf 873787397950718084) (lf 3514795) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1044928033423917192) (lf 117661971955796) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 14027432133) (lf 68727060930637)) (node (node (lf 5436088337) (lf 12483354682) (lf 5436088337) (lf 5436088337)) (lf 1482805) (lf 122610110881943) (lf 1876181)) (node (node (lf 972865490711134344) (lf 102265856147496) (lf 972865490711134344) (lf 972865490711134344)) (lf 95507501207548606221221916) (lf 139103322218715) (lf 141304359002353)) (node (node (lf 88521223381137) (lf 13893058618) (lf 88521223381137) (lf 88521223381137)) (lf 55531042054213) (lf 13134568226422340206660) (lf 3457325))) (node (node (node (lf 1105927) (lf 3211631) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 138553498501216) (lf 1417261) (lf 1417261)) (lf 1827023) (lf 62129856929895)) (node (node (lf 10403094675) (lf 16107044871) (lf 10403094675) (lf 10403094675)) (lf 34638307680295) (lf 5973401673) (lf 8523849851)) (node (node (lf 18143888236565) (lf 11543167020) (lf 18143888236565) (lf 18143888236565)) (lf 103915996946589) (lf 53332690034775) (lf 3227907)) (node (node (lf 11476983971) (lf 125357211287616) (lf 11476983971) (lf 11476983971)) (lf 1630279) (lf 130857454854342) (lf 3293509))) (node (node (node (lf 92919001391241) (lf 3408249) (lf 92919001391241) (lf 92919001391241)) (lf 1433767) (lf 132506252353741) (lf 8855513644349823500462)) (node (node (lf 83417800140907063963435012) (lf 10201194520) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 434201) (lf 123709622493337) (lf 16980484285)) (node (node (lf 8117414157133615890572) (lf 105565196386356) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 69823216672799) (lf 140202699579551) (lf 3178765)) (node (node (lf 125906229436579) (lf 15436636262) (lf 125906229436579) (lf 125906229436579)) (lf 99135754527527676485861384) (lf 62129454227497) (lf 3440973))) (node (node (node (lf 647185) (lf 3383707) (lf 647185) (lf 647185)) (lf 11611218065) (lf 51132995625029) (lf 16175177937)) (node (node (lf 47832446984211) (lf 10469531676) (lf 47832446984211) (lf 47832446984211)) (lf 68723839311931) (lf 53332555817045) (lf 70927023841393)) (node (node (lf 14966579351) (lf 548918) (lf 14966579351) (lf 14966579351)) (lf 8657575997) (lf 123709890896033) (lf 3178785)) (node (node (lf 88858040197222780681601030) (lf 139651399532616) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1794253) (lf 7315742763) (lf 3408215)))) (node (node (node (node (lf 4630683653) (lf 3391845) (lf 4630683653) (lf 4630683653)) (node (lf 58826892337187) (lf 131955623329876) (lf 58826892337187) (lf 58826892337187)) (lf 15906480325) (lf 68726792233005)) (node (node (lf 1187977) (lf 13422878792) (lf 1187977) (lf 1187977)) (lf 3557072917) (lf 122060287959190) (lf 1040503)) (node (node (lf 32437539397651) (lf 109962437656616) (lf 32437539397651) (lf 32437539397651)) (lf 139101174472891) (lf 123709890928845) (lf 141304358904001)) (node (node (lf 123708011454621) (lf 126456320278586) (lf 123708011454621) (lf 123708011454621)) (lf 55531042021381) (lf 13134568226422339960868) (lf 3506485))) (node (node (node (lf 581639) (lf 3342703) (lf 581639) (lf 581639)) (node (lf 11068532865973856059428) (lf 138553766936676) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 62128917192781) (lf 69826572574767)) (node (node (lf 15944596496403) (lf 17046683655) (lf 15944596496403) (lf 15944596496403)) (lf 3691421737) (lf 5973385289) (lf 8523833451)) (node (node (lf 33537319477269) (lf 109962706092076) (lf 33537319477269) (lf 33537319477269)) (lf 1564735) (lf 53332690001951) (lf 3326211)) (node (node (lf 55528357404707) (lf 139650862661696) (lf 55528357404707) (lf 55528357404707)) (lf 98531217821735768159698950) (lf 130857387475110) (lf 3293511))) (node (node (node (lf 7379454313395251101828) (lf 3506553) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819226795) (lf 132506252353681) (lf 62129856946281)) (node (node (lf 99516339626131) (lf 123155503644696) (lf 99516339626131) (lf 99516339626131)) (lf 1531963) (lf 1794139) (lf 115457138711704186634747998)) (node (node (lf 6375612447) (lf 12080242740) (lf 6375612447) (lf 6375612447)) (lf 140200686117039) (lf 53332690051153) (lf 3260687)) (node (node (lf 125906229469349) (lf 16913031292) (lf 125906229469349) (lf 125906229469349)) (lf 7969930299079227113608) (lf 7584161865) (lf 3211601))) (node (node (node (lf 1187975) (lf 3506559) (lf 1187975) (lf 1187975)) (lf 16174653585) (lf 51132995510293) (lf 974931)) (node (node (lf 87421443301523) (lf 13892812828) (lf 87421443301523) (lf 87421443301523)) (lf 33539064438813) (lf 51133398294557) (lf 8658083905)) (node (node (lf 35736342749213) (lf 1695798) (lf 35736342749213) (lf 35736342749213)) (lf 12953559201) (lf 9445746397716005126304) (lf 3522851)) (node (node (lf 127004935774371) (lf 14362992726) (lf 127004935774371) (lf 127004935774371)) (lf 1794243) (lf 15906726059) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p2468274 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf9a3e8c60104651ed611481b88e6f04ac0a8472f840219342dc469d88da14dc247455f8d461c1c35a4299936a12cc4d689a7113226ec3858bc10c221cbc222843f0d46174c5e3885510b2215c43b885b10d61fd4425886d103e1a744d8869b12ae2ef436686cf09f2157c39b88530fa20fc42c385990b2e07040e5829907421a3c3d8846f0e63218c39880028e6f1a8c3de87370f6a2f340e081cb00060e842378597091e16141de4bcd8d462d742cc83bd0d12123a5dec6830d761ae42cc859707e2072c3e883a11773214c3da469d97821b242c7847317721a72397c9bb178218444da870b0d921cbc2e98bc710b2216c40988450cce18d45de85630a062f2e4d88bc98d362bc25e3c6a30ba61ad2066c0cd01a6062a5e2c117023202d40824bc390b2216c4224bc1936e1a645784bbf85aa255a3bcc18b0f6621943bc4bbd8a6a14f437489be8ea3214c3a84bbb80b60f9a5dcc9bb0c2226d4385869b136212cc5dbc6a30ba6119c28186b510b2215c42d886b10da1fac40f86d50d9a2e941798683017a16645dac1bb05512ece32585b697631af45d7c50b0da11f563ea83f085fb0bf45874bad865a0aa25d5c6870d161b4c5d4c8230b312e9e02d83e2974b140c2414ba3878216da5d0c68509052e7e1cb8b7c973b1b4c5cdcb4f09052e665608596972f1b3c5cacaa30cdd2e4e1dc85b0961709ec135808e92e3165c411cb0b10451dbe30886ce8e971d2c3b7475b8eb601f23cdc79b12e12e462c285ac971f05cc0994b8d80fa1f74431875897171ad45318b5c96ff2dfc4994b898fa20fc2474c8e9059a263a5c3c6a5131d2e164df8b838592263a5c0c21905c52dfe165898e96fb16142cb4b7b872e17542cf474781721d1a5bcc0d316ef14145b94b758b361a242424b7389722dca56ac39715a92dce1cb84868f3b1a84523479b8586263a3a3c16f02651d163cd879d0e8a1d1c43688230da61a0c2cc4a8d83262a325b8c3c10bca16f2595c6bd0dee0d3c3558b2b0d9d1f3640f88690eaf166434186ce80d710fc22583f100d61f34431875683db21dc3fa41e783ce00240f640b7816e13bc0984b6f8ba6184435a8b6d94ca1b3a5b5c16d0142023a5b4c103093d2d9e2a3849a952b2a543d24b6584e2023a1d5c05507560f8a5b1c28704e6023a5b0c0a104b6023a399c7330f9a0fc25afc63b0a7a1b925aec5850b312d6e225866e96b31adc3674b578bea17e42cb4b5588ce1242373c3d3012a0f42372c6e70cf61b925a9c6c305c51a0634086870dc52d460cc819b13692d3e4368b4d90b61fb25a5c63b0ccd12961e084a49693186c3cb4b478f9e0fc217ac2f513452d1651b830b128d2d0e16488f09683170435a42f992e60be449b4b3f86c60d940474b3d8586260a59dc34f137d2ce64778b37858623c257dc35915f52cd629e86e2964f059c17582ef02d62c9a599c2d316292cc6134808e965f06640cd8b11962226d2596cb0d11912cae3718aa110cd2ca61af8361011d0c1e38585030ad10c161828307129d2a4e54982a2964f097c0474b2592260b0c48a4b2385922452590c2c911952c7e57183e307ca0e942324b1d8592261a3a1c7431637215c35a4b198782128258bc6b70c361b3a53fca7f0b612c56164895296270b244c04b1185922612587c6bd0da12c3616188ca8f2f09143cb86ce961721244374b098b0a17142cd4b0785862252582c2c312fd2c0e00b8b01871a0e3c1f14aff858625ca57ec2c313091d263f886b50e92217a57dc35b011d2be641188490fdd2bde40b887095eb24d4579c2c3126d2bc64ab8aef858625d2576c25902d6023a575c96915d30b0c4c34ae792c62b96161898095c710cc21a83e48eeb1d2c3ba479790de21243cb4a6394c6207a570c26f011d2b7e4218add90d6207a56dc31505fe268a56cc3e507c6105c1da4ad7895a2b56233848495a70f041f24ad18a0a12ec2434acf8ed21dc64328770954b2a943f54acb959609d4566c27913752b2e49d828312991e4e4328792959329c442b4ac783b225224e4c9c9002d2b1622c83e49587229c4fd808e9583216c41049939326225c00b4abf936e06945184abd89b62aee0d28116957324640d28928956f1a5455ac69b14412ace2f881df042d2ac6550880e955f05cc0984aad869e1b8a31ec63d0c6e2aae03e83f10eb621943e74815902e2052554c565154f21a4552c86b10212a8e542884290832a84420482d90b620b2550c87710e92a7e42d8858953b179c2dc4a9b8a6a1b7a54cc87b0ff3216c3fc47a18e961e8254bc68f0da2212c54ac87710cd2a4e543879e95230b4c4ae4a8f8a221b42546c1a3011d2a2e425868e8ec704a4175474180fa1d043b14a898a161592543c7490fe12a16435886895071a5453a4a818586257253fc81d105321dc41447a390ee1e8a53ec007002207a253dc00300fa1cd4432875a94f3000c39cc7390e6d29de42488228f5b1d2c3d64a7592ba29ce161897a94e321ac3f54a6f80060fc439b88530fa129b6201853094d70b244bd4a698e8a1e6a533c6bd0d9d29964348a6390d6215a530c1b504661006200801683eb07d431e85ae94bf10fc284856894bb13ec29b856494b7285c2598a1894b326242e5898a94af295451d85cb147929562e985c51485294e4c385d31315294644a82c91135293e15e82c71191) (q (ReplayFast.packedGroup 6 0x2ace2e28b5c8c8b016c55941fb807a07ea0fbc03d03ed03ee01d80fa83f300f40fc4471871211c22c6c38b0b19190e2188642889f10ac22743a3870a0e8a320c4310c81151621886448a8710bc2a243a1885e150a028c385074100e601c8050809f00e4027404d807201321dfc03f077d0ef601f83bc877700fc1dd444d88561132228c42b08a103f601d80fc8e5f17ac3974a5b88722d82512c43716d5017e020805e80bb010402e44638866118a230c43308c111962198464820b010c0824205808a081232bc4390cad080e0228202840f011410347d1944a296a2adc4370ab50ebe1c683ae87630e341d843b3871a0eca32cc4390cb1156621b8558878f0e3c1e343c3871e0f0a32dc4390cb50f161c783c4829709843e840b7829602da605c4370866302a609c45b011d304631d85850b5d303e5d086d0981b1c842a5857c974f0f045d3475f8ebe01f239ac7350005302e2bd8a009813176c2f08a3c980f14d437847a590ee1e92576c0a115d93016345859895171fac35a427f90ee2a2a136c27f04da023a40dc0030b1a1cfc3d5881a8ee708a4174473981aa049c00187390ee51f3e1f886410f9e219441b4c0395422152600c5350935237625684c111b92ffe27686ec97fb1c1437a8a4a97f72e6c36847ed85ae1fb2425c99710952fe626d8bf780b604625faca650d992fce35085cb0d692fc61e089b897df0a1c5944bed82620baa5f5c47909012fa61ae831d0ec62d8a5f3c28313152f962b183cb091d2f8e455853509392f8625f84bb13d91dde03e818b0eb2218c3bb436b810602041b54bdf8ca21baa5eec437086616025edca650da12f6635b86d089470f042514af387e60fec29840cd819a2bcc5ec8aee8ebf20ec3af4bd984ea2f4a5ebc4bb0982237a512c4bb095a28925eac39108760edc1f04bcd8d461a944c14b878d6e1b8a5a0c2c305ae232a1dac38d07692c3609a853088f31a2423c859a893f040424f41db83b6168a066cbcd019921a623384828e871d0c43447ed85aa2312066c0cd0a570b0c4c540cd819a13d429587ec9267172c2ef89f08fdb1fb425f8a728fdb1fb443ac69f170d1fb618887050c321b54434886b10ae1ad416185df12f514ae27a83110e0a186436a886910d6215c408886710ee21d406687ed0a561a8c25686b5058626144c786b70a7a1b7c33185628f3b05d4047452b89ea0b5c06687ed0d9211cc3ce89330976237c512852b05aa17b4494493389ea0b5c06687ed0d9211cc3ce83110e0a186436a886910d6215c16a8b0d17aa249c499852b0d3e2d025eac4f505ae1b2423987ed019a1e7458685ed167a14ae26a83c115a614ac52cc4ed09351e7618887050c321b54434886b10861e745ea84bb14b12f5630c870514722f54519479d8d3e1e7252cc3110e0a186436a886910d6215c35a82c314b11fb616b8b0d0fda2bba5eac63b0b9619a2569c41d08320f7254dc63515351fb627a83110e0a186436a886d10b61fb40d284db15a62cf423384ad090602f408c805b17a52b861c1817515c12b4e27a83110e0a186436a886910d6210c0668bd30586016c26d86190e0a263c5ea86690cd6170452c843b15a52f5631a863b131217b45d140cd819a2f4e1618bd185aa24525e2c31d11e12c1e1408ae08aef116c2c040cd819a15dc3908aee8aef2f4406682d7160e2c34577856d0ae215dc5ea8aef17a62f5c040805717892f5e2198bd697ab0a0420c843308c609bc02d8abd0086040c0474b0785ae2c340668aef034a0a041378bd50ad62c1c5828bd796521bb25eac581086e153c0478bd38086010408b4bd185062bba536c3f914d92f3e14188c4819b03345e6cb1f15dd2ef6141892a963f0b5457bc2c3104121662c8848090430a0c48a40cd819a2bba3fac6a512e9033616b80cd16190fd62e985990cfa1ad2066c6c908e608dc5e684f515fa03341fa84bb05aa1c1c18887f505862f3a3fac3f50376168c1c8870709760c44161829f1316121c30c87f18fe22bdc36a47eb90b2215c42d886b10da1fac3e6c6d10d0a12021fac4bb0e0e0c442d086d507ea0b0c52943f590da216c3f6886910d6215c35a829f0cfe120a066cafd097611cc06683f48e8b0edc359c4670925168630d861914790fd627a831105860b54383898b14a6261c30c874517561b543e682a310da21ac05e885b1086215c4108bbc819b13d41888afd09760b0c36484730a5e06641fa82d50e0e224c4bb897d12fe22544c58915179e186436a886710d221b443b886b10b61fd4408884310ae1fb44108bd10b4a14cc2d081d303c2005c06c8b1f07222ef435985df12f6016c08880f301fe040404789830122119c5aa8493174a14fc1db83bd07c21ee421d8863019a15a25dec70717a216942af86b50cfa2ef25e8ca5913120ffe35086b4819b1ddc06643f587ea0ffc29545a189ea0c4425d82c30d9211cc11b8bcd05aa1c1c5e883910b422c7e4c589150c321b54434886d10d6216c42b87ed090219fc23386b51306177c52c828112f6016c26a83c1163d2f462d18bcf8b82262c48a86190bce1b544c488690d421d0a5e6c4230c5e2f06201852a977b1b24297819912fe22544c589891306245430c8599130e179c1408533011e040c088805b12f6225e222866e8a67080432a85b88a5f14cc1fb852e9097225c047481f8722) (ReplayFast.packedGroup 6 0xa401982169947060c54440fb815203ea650c815160212025c8c5c30d4e18ec5c84c118b86304264fc67d0d0632765fa86b499370f7c1c88596993311142b34aa5883a0ed21c9c501072630a45528480992f119c2474c1b87a216b441487c28c0f181c60d4c958d821b7a49ec44b12791676344859c8cb719e412d865a8417171c2c2820a992718543344c9186be195a105c7f70ff62b743e487d90b360f4c10585b0991f1a146384b4b8e022d2a646ca710fed322e2cb8af995f21202644caa1139d31de63b86e8990f077c1544c8592e61af44c642f185e20ba418e813099071f5c4364c8188aa10a25b2c12b05d50a161428b6498b311641f34c138afa160c2a78c128523183462c428f851e0a4439a474f80a21ecc3a74c7f89ae152c24d4c7d865a23ca420c6df1082199a329c6530dd531ee5ac8c79954619a263bc6350b5931d6636861b18e729dc43786ce98e31aa429e86de98df1b3c551866696c31aa40f68aa1091e2d8436f4c6d8c362b7a635c5970d121202634c46909fa317c3684c678c322e5a13dc32b04f50cc647783311269319647880ed109112be25788688c7b19bc334844b087e18f2631ca850da1318609184ea98bb01d462e4c5f90da2d342404c5d81be055a62dc46b090931662c38ade84f70e0c13d8b2882b7056c0b2856498af0a4c2c487d298ab1af41818a8e98a7161c2cb4c518c921ba247bcb890b1229e2442c88511ee2aaa627c1fb041931361a786e098970cb419588ec8c2f143430b86cc989310ac217856293a30e241c28480837b16240de48af940627444578aaa988f30cc622c8c518870b3448a4c418c6e16b261fc3bb0b61307e34c8a3e8c27305460f86130fcd2e36334866f04a22e34226485b93f6216a61ec9790c5226ea61dc6a316a930e62a4857e986f1a944a94c3586ae0d543ad41bd837a1662619c2dd18630b2c4654c2f830e15a24e9c66f13a6112c3ad4c2d89ee159238cc32f067623d238bc7190e2e28d2615c42b086219b2614c43f0a02158a2fcc5f90dbd05060a08482984f11a4270848289d711a427b853909d5057e0ae815f0dc53096218842f0dbd308e1c4838b04fd2dbe361854116dd274e3378669087e274a610c6c306a218fc3704c1f982a167c1cd87e69833248c60c4c1d83c60aa260dc6131711306600580150026202260bc63b0d4e1b7a60ac6070b0e16625f2c46909ee120a5b7c3530dc52dae420866890b7002c42d4979935e25e25b0c3b70c6a16da5afc34706921cf25a3c44f0e661f7259ac3d30b362c9e56e87c4935325844d44adf83861662567c97f002a002c009884895332b7c33444bd897a0324282848294f71b0c4e749e38d8627324efc5b70b7a099432c49db8dbe2a6424749d784b6195a4e9c6390fcd273e3548b34939b1a9c31d86e093931cf43de83bc91f3002c47c49c782e205e427949c58a72150455549c380c609124d4c0150026002c41d4979802a004c005884692b718545bd493d887e2aaa48ec15702a6037c09940ad815a049c56780fc91f30054009899290b7005442d48d3843629ea163c4870ad20e4421d83e6858b0b1416388c49183020414448ad8ca216da453c921123629ea451c16f01720412443c6510c0521ae4358a0090ef131c465486b896627fa135c31b04d609ec43148658b0e09fa431cafb011e04a4176485b802620d2429c70516dd0236043808c802f22e400b4851915a2142427c8bd109d2136441884c9093225442448479136211a41dc891107520d645389c8906722ac41a482f916a20ca40cc887105d205e45888189017230440b48099116202a400c88d10111ffe44f88008f5722843d5438f808e0e3a1e3c435078d0f0e21a83c2878b10d41e2440591461ffa1dfc42d077d0ef621683bc877710b41dd43bf870e0efa1dec38707790eee1c383ba802b0054202400b80161012009c0130809005e4ed801690a3273c00b484f93be005a426c8d3002d21264bc8016908f26a400b483b92b6005a41ac9cd002d20ce4eb8016905f23e400b481993a6005a40bc9e3002d202e48e8016901324f400b48019386005a3ffc9c7002d1eae4e28016871f0e3c00b438d871a005a39fc7ab0e7d1ea63d587a88f1b1eac3c6477d8f561df23aac7ab0ea90fc640583f080fb202c03e40039016000a3dbc80b0f6d1d4e40587528ffb202c40447bf90161efa39dc83b0e751636429858c8f13214c3c4476b90a61daa3dec8530f791d9643287648fcf21945a3473590ca1cd23d9c8650f651d6643187588f73218c41a478590c61e123d7c8630f7106ce3d781b28f231ebc3c847998f5e1e623ebc85b0fad02ce42d80b28f8f216c3e347d390d61f4a3bfc8170efd1d7640b875c8fcb205c3fe47cb902e1f2a3b0c8490ec11f6e42488468fb3212441747c990921f22275c87709d51a3e428868e8faf213c34747d3909a1a3a2fec8330bf9163640c858c89d71ffc275477f900213aa238c7e708e11d963f28470882b1f5c20a47618fb210523aec7db08290fc63e983f083671dfc0d940b38eca02ca03ec76100f91d663ac807c8e7b1d7403e40038e7a000a39dc73b00051cfe39f8002960312c45f24ae180862b82035c42b00d51f3e21887ce811b02345934ad996022b622afc4b30abd2d763808b5e83eb1abc0fa41db8bce076a1d5c4d90755))) (q (ReplayFast.packedGroup 6 0x25ec4c187470a8e2d9c1ec857a825b263c35b88750c221c144bf84f50d9a21b45608a9f19c62dec35a898912f6129c25681130232260c3ce83c10ade126a037c19f0a4a262c34a898d0d32261c52987ed175a263c35b88750c221c1444a897f05ba232c03784f50a321b344368ac1153e2dec35a897b094e046402a805915f608ba037c19f0d2a26344c786b710ea14944c58699130e18443828a53112a25fc0ab81510e6e00ac096884903aa06d431682e9067e2bec5b5806f0c6a33f266cc35d05d10bb61ac82ec987318ec54c491d98722472035c06b04811496292889512fe336268fca65162d149613e852499fb180c5674cdf8a0612ec64e4525850e1492638c5d916930e5c25f84848a4b31c429248218c36070c3cb47ed85aa0b744a980e31195149649b8525112a25fc0ab815100c21fb42138cdf131a347c4c786b719fa25cc180882102e20e0c14186f3122a0b544a98bad0d3206ec5a4898699fb04a45b14cdf8e4a33f23f6c52502ae01d43f6882192fe22545b147ed8a4a055c011802b02a205bc14182a902221fb44a94525912a25fc6388b1f12a620843948525033e2d8c13e828719be0e0a410c89512fe20844c78d1f8e3e2fbc66cc18f16c530ae54f86b49043208458f89530d32261c36d8875130a347c4c084bb18561be435b84f50bb61ad442b8a850d9a186c66c4d238dc6094c36f4d2180fa20f268fcb1f1a3b1a6c4a94bef97de0e0a66fc17105520534015807499bb186c1cb8cee99b309f449b4cc794e22a14668422f96ca0ba411788489857263434a8c2a8a3314642928ace98e330ac07188cb05ba2082615cb1f12a5067616e891480db0674036815698171a544a9479d80820e0c12c809f0f391cde06d832303361cda5c6c585122a24dc2e48c7495e72bcc60547b58a96134c2be41cf839e1ed247ec03d1719158635385608c671c3c47e41638a061be435b86d110ce2a8463884a903da119c354853d091e21b45a6848110e2205458089cf04a62d540b18431007615942b180970e7a1ef41de84090eb21f7431d844e8c5b18b41fc863293a71c044e94b8d98562e3231ecc2b0c79324637b8cd88ac31c042b04395870a0e5263dc4a919bd2ffe2018bfe955310c4554493d885624f21c9c4b90725304e5ee8c12954f1bdc63d49db8d52276a4e2c42f13891fc637b87f091fb0c345534731870a1cc2442c8fd1109218e18e8862914f22244534bb186062ec2634c3011921318635d8c68973f1b1c6304b4b8b8e2e7a571cb4b15c532ee3558cdc98971c7c65d44eb8d8213aa61dc4ad18750236040808c932f17a4663433198960cc247cc99711f10f1e02383c6878b011c1e24c5989b63162620c46908d61cfc3e087d50776310268dc22705d1346605a81169a2f1b1c13f4d1582d20412689c60d0c85344638586d49a1f208c3694d0d8102015c08281169a17105c2314d098b0a171c2cc4d0786b20bbc0da82328cd7025c3354d05950a1b32681c5e70b79340630c8a3e99ff20b443d89e28787011c1e14cfd866a14a436c4cfb838e18546704cf985ae0b344a94cf7870609bc66142bf925625a415f898699eb03245bb4cf383fe16e2223c4470acd2e4e2e3858517250e561ca839914dd33c635b86f90dbd17f631b82210bf931ce3f28824898b1314222870b18e533be369886d169a2b046354ced8622071c1514aa78a16062455347cd94e22a143e64ceb90461b52639c1830a162a9e2b48aa70da912d63088c7319c5042625a86f90211335e66b8bfa99d318645ac4a9b87822e8c54d849a8537140c14d829f0daa2d3c5d241098d520422672c1d103ba202a084c53d021129ee1a78a7a8fe3184463d410d8c6a19aa085c0c90a221fc4241410988ce0424086810b19ca2e92017c373005d12be1858b16821312d42818565101e20440f68a7116aa04242574ce7883e0ed266bc68d19ae0a8a672cc8d16a932ee1af8cba99c71844670c5850b861662158c2b11399337e354853d03da2a845aa82b3139d30463538c10949f1a9c66f42d1866e0aa2160c2d1058225d2168c2d1149d337e31d88671052336a66ec28d069e0aea66dc5850b8616ba160c9570582233a5a5c3f3086610d401483dc949f293c4a9456190de1f6c4338aa10b8618ec5a585610dbd336631d8c7a980b301415142cf859e0af648c82bd12290b3e16782bf12e900a601483b499af1e7c5348a8710da303a14cc9b3053226f25d7c50b005d098e35b8bae84bf097c13181b899ab0bfc1724cd3960a2582668cba10d99121624286890b2d333e222856291ef161c47b4ba997522c5a545c4bf072e144454544fb89f614e42b147318e621ec40284ccd94c61662665c65506be1baa0b4c11902d20452664c1c114f1330e0ce8cc2998f191c5d14cc58c8e16e2661c18f011d33060a8814d084a01d2648c3110d32255204ac0950cdd2ffe2768bff19221ba2655ccab0d9d32fe2a5871d0dd132f632586e902f21baa65cc70513421c244c88283197132ee32786ea9973245c65bc2cb12e532d649c861b13392ac63718ab10ac92dae5b586e0996721e456e85969963273431d8b6a964f165c59383d0995f29c42404cad82ee041263bc53518ed32ae3418596972b2e5436a4ca98d061b32653c6f716b12aa631f8639155500be55486d0804b00940178216994b) (q (ReplayFast.packedGroup 6 0x179c2a8897b112a19fc33d86d117f621b405e87c7169a2c142408391009216dc31a8c6f0c0a18640ed893680930edc24c83d500920442594c6a516170b4c4ba43d387a61b9c0264b078d4a21d45e682d5122a225416989750e36332c583836112452c1e14088ad960e1bb22a8c4d50782016c2f68ba7115a0f9420b8acf0aa2126a583c557011d2c162f3853315d92bee0d08191011d2bce2a886e885fb179c26a83c100b62dc458c83e303fe040417e4aed822604640818057011d2b8e0058013002a205a570c0a50cf1065e02c8196951b01640474197832e046250acc790d9d28461de87af0f61283635386ab1311282662f8bd8940b0c4413a89369403280451e85d913e528062ef85d313dd20ce0058013002a20ca417c013002a002c41749ff8c9632fa4fdc64b0bd219e24f3c0150ffd26be4dd8623187925fe31484550cf1258632585b88d5f1abc3568982810b021467b42bd810a0af23cec0850f39248e0428b0691ff02145f748d9810a330a13dc08504f50a160428284801702140054013810a004a435c085161509ae042826a90c702144314015810a00523c1c08515d918b60428b3e88ef02145944439810a2b8221bc08517d109b6042826c886b02145b14433810a2a32205c08515f5023e042808e826705340ab84ef02650c1618289bd062224ea202ca770b2d0fce33e83f287f7175c2cc43f38c2a175c56f42fd875a0e3215bc5650816159a10ac44b185d03b639f87c0810b25fc0428a11058634b206fc1dd1a8102164bf8cfb1a6a021450a8d2b135e037c43587211a6d037e0428a151a5626bc1fd80df10da2a7c506870501da2fcc50440ed810a285450687051a5626bc1fd80df10da2a7c21a8a050ba634cc35a40df8d7a28343828c5511fe037c36682fd0c22258434c8a0481bf021450a8d2b135e10cc21b84f50a0628043908d28810b334c34c8cd3141a281432e86db0d9210e4395855d010a037c69788d90d36129c69589af12461b245718af301c634f410a811881bf34ac4d78a0d0cba1b6c36484390e56069446c84c11a69021669589af124628342e986110cba1b6c36484390e561a7c35b87050d6a214c42a885705e620a45508a7115ba2a1434d86cd13f613d428888ff033e02145d680bd01be03b42428405072e11dc4f3862d141225fc31d8585139a336c15b87d2810b248c04283f303a207640ee8c5d080910e635b8a0d0e0a34ac4d78439160a25846988699140a350c5008bdd1a6e1e0c26984db09ea27fc4f384671a7d350e34f86b711f31c1430885d319bd1e0e2198437034a15fa21cc9fb160a1a6c4b04435924610d421c85e70b6d000e001878303990ff61dc848e82ab03b4038815487f70ff41fd83f311f210dc21c835d0de1341e30c86ce8287341c175413f828604fc2b24141827e050260bc685182d350607382a89a7f0e5c3088481169e1b3269ec0e3175934ee0db820290d710d421b84a7093621aa194c3290db12ed605e8bb49a7307641544d37894e130446c8bdd834a2f7253fc585077229fc5a54d358d3627ea699c6a512fd34c646c8d2f859a25fa696c69512c134ae164897e9a53067c2bf4a0d941a248c4bf82c9050626ba571c9fb094e12fc57189e69247248c165897e99f70b0c4b04a998c2a33ec2e18a9899ef0c741408afb19ed30e6604892e966325a42ed8912859f30e467042bd864e08a400782ef02522cc415e82cf04d62462167c229001e09ac15e82c5859625d215ec32704520bbc0948b310ee60b6415e82cf122a244c0ea82c51a4f038c15442bd86da349c0ea82bc9a4f08a40dc825f0409319605e8cc6859f31940e782ce9a4b03344d84cfd924a03344894c0190522a845c88c17076e3002632c00f045209aa5e0c2cb12a52efe4b782c31319073e0ff81ce9663003c13b8b30971b06ec2cc4b818d362c965928b6785960b544a942bd857a244a591c887123b2c8c48c488785b22efa3f6c96b058626223a3ca4b14921cde35b89ce8adf18442cf45198cf61b3a1ecc3f91781092e36085390dbe19842b1406f80de04b634d898080df14944c581350d2a1a644c6898714a61c14308824b130a067c1ec812d131e21d403789150a321ad442b885d14e22b7454287db0d9a185c27e856f055202f406f8c65090a0e5c4bd862d131218ec334462d83fe17b40dc85b904de180432c456f92fa224c4bb81bb03a207742cc8c150b3e21242c487d5073e029c39f4519894e130425f88cb12f6038c5fb412d8d2a263434c89870a4a294c4c587050c22092c4c2819f112a25fc0968721122a0e0c1408b2887b31a544c68699130e1494529898b0e0a18441258985112a25fc64286b7131e04b4390835d19ee2452125c4bb0a06327c1ec867b0d6a215c56e824b198d0f6628184bb193e337c366867f10da2d345608ba50497166405e822f83762eb2096c2090d2a2634292898b0d32261c308870514a622544bf819f0e420e0c13d833f16520d741b089370c5a026c0528973190a070c48e830109ea14643678b8d1756219c4c487a51702221a037c695131a14944c58699130e18443828a53131e21d435b8cdf130a01bc0dd87ed055101be3f6820900de311c4b9819f175a1a544c6898f0d6e21d4292869914a6261c4c5812d02ae054411788530602092c49b422f894e12fc25681130232) (ReplayFast.packedGroup 6 0x294c2ec872f12f610cc5fc45f98d6e1ad454584a7095a25ec4c185ed153504861b783450b0a17145a58597192225ec1c8898b00b617cc62c40af868a25dc4be88930d6e0d241a387e30aba02f407180e701b623c4424851103561b44433887310da2a843ba8b4d02920514192806700d2018c5af874114f220342358121015e2aac1d085f9152d349e1b682c499a723ac0ee881883af077c0eb4adf8b0a172456f432588ce12b4241404f809e083212fc32519a5078e1a281e306860c8449b41e3868a1b6c1b68bf1058a0d0c49b891503b2097c69682a883ab07540ec81d103ba20020eac91103c607544044bf1868a232a3f1c6db06da1f8a5f4c2db11952f5e19182a8977707740e880168f531ea43ea47e385b600bc590424f849e16ba3aac7550fc5049e234846b024d2ebe1cd848696171b0429c86e288231044209859e959b131c5eb88da85a3038c168477382d20a123a4c30d0616243c693895088e306ec2cf402f805e2e120cbc0db01ce202a017cb11005e1a6c0cb8af0879f0b0c4ab42c78bb22d5a0f2c73f08e1065e017869b166500be01780a19a822602017c1e505e62c2c3b386fd005e25d44de84bb0a06058c1618bd91366255c433886d0f462a7c35a819709aa016c5f881ef058e0a9c05042c78646038c4c8811501e632ea0cbcd43135500be25d82d305e60da43a483cf0592016c37e850317b221c440a886d153e2d340b188951306254c35a802f0b8214d424f8d33042e095c0cb88f103120b1c05e80a1823205a405081a8832f038c0cb8169011d1d26179836902c60f3c26a859d8592260a1e7c2c90dfa0b4c1b482f30a062f644368a9f12f6254c35a85d90d32261a1b4c2c913190a665608b4d0b3a12020f2cb0b0ece1bf40f28299079e26f425d86b7175e1d2416189ab12ae1a644db836912760c545dd816313650da634c89b703b20aa406d80e7108e097c4c8830310a62b3212fc2290ee60bbc12f817106d12eee35b83150c36098c66f88670b8217145508a9b13712ebe4de85030d6e23d4161895701c61a6415489b703b224ec30d8cdf0d9a17042e285d910ce26e44d58aa118f62a6c4d943cf83ca0b2414cc6fd12ea263435b850305a612ec4a9829911e206241868baf17d2098c29a886d10e2127c5a68a9f102a34cc35a85690552170421d80bd090e0e441e78bbb12f50a664c682d312a612ec28180e30552076469989370616058c4c18d2f005d079637e84a703ca351416489bd0e9226ac26a89b30532058c18a827912751d2616189570d3226dc6a3893b03b20aa405e85d90e922dda6a3c31504c60b0c4368957153e1ad46a1c6991a85351628284a70dfa25d44c6818917d20b4c18684d512a6098c4bd886d10e22d3454f88150d6a15a42ec83cf130e2b440ef80bd0551079637e8d451a8e26f447a86b70a060b0c4ab80e30d320aa44db81d91276186c66f86cd0bb2219c4d58c7b03c9351e1648d449a4f07646934d458dfa25d44c688f10d6e0b4c4a980e3055207640ef8937130e0c2c30d816319be260c2ec84d512f534d669a8d3697e3016c2e08645042e26dc69485c517e1350e2ec89b69a830b244d84b0b9a6a2c2c69bc69512ad2c2e1648b0a8d1f2a1c3474c5b818e316a69ac2c316152a6631d8a9896172c2c6054d3383a207744244d318a7a12c43e34d2f8a6a127a42dc2e910b60bba220c93d0c821f3c41f84410e810bde4a782f71271318e1d685a2983b1b9437186c115512ac63f4848090b705c4098470381ce307224ec10309390dd6311885a805f1adc381837506de00ba1bac6b70e062e1c558887906ea318a696c0db01ce2122694cad900660f8a0e2c1c51a5134ae16482d912292fa6381898d13061adc5f443b1858a2462016c02d07611d9e48e82c585b20b12076c0ed07791cee35b86171551035e39d876701ad10163f78683080934a61cf859a99f725241cb893e83cb13544d941d783ca075c4044343868a0d0c4b94b09872e2c2267bc7c910b9305e60b849098bb317435a43a980b60ea42f883e299b7010408a445d88ba0f92669c321129d333e2c285c918d9332e3a186d0998707440ee8850997f1cd43c381f6994307440ee884698f317143a14c6f83a2077441a4c5d902a217a615c5cf185530f61698964828305042b24af98b0a0e5c57c859a985730ac43d420b872e082a617c3870712272c29e848e807700ec01f8494951b01045464c0d8c5226a2099c13302e205325f7c5db0d692fae06d80e7108d2fa629e8baf83120c345d74bdd85e60aa2434c50501a621a25b1c8550d692cfe070883a888f061c2234b298f7e1e2a583c53d192d272621689c8960b00ec01f86b311510f5607283d4940b0b4c16c891293ff0e5c56e8a7117d62dca02fc08102d60444013c02700bd1f1e3808cce8aa3249c0b189248933119c43c887f14e21f9465043d581b2038441a41db82560532024c6a10d4a262435282d710ea0b540248bcd119624542a584d30aa227fc5948721034a30342c084190502118a024c2d50d4a24545948be70d4a21d45e682d711960b5448a855112f601244c385d916522614583898d0e0e19ec3088445140a2e5a024cb290d4a0b5448a8be70d4a21d416b88cb05aa2454583898d165222542f3853315f628144c28bcd0aa225ec2618707088a177c34b89810a06)))) (q (q (ReplayFast.packedGroup 6 0x24241b68989052e281c4ea88b50a0612ec6b086bd0d6e267c52382eb086e04a452189230c220c5c4964d618d4a35846b1c2831ab935865218a550c222b526afc1810ac93576165892c9ab7238c6acc2cd1311355e4968d5585962622655c51106492a5618583278c3632aa113c2e5152a1b3a0a9c327044e054a6a9c7050edd1d5e5428add03861d5a6a8c6110baa165a3d4ca650da90c5e2ed8c9f0cf61a1435c86bb17de215c5388add150a120463686d507361ea418b43a3803e0e8a6a7cc9f0b31353602d85ed042d318e2f88c62971f13c45c74d4b82021282687c50b0e16303a609cc13199d234e36182e516a6047408f88d28bbb1774609c61b1a1d194e37686530ada304a6a4ccf91659351e5908d4591b2233a6a1c8e51a770b344c54c178d5207b45508c16989b1b0c6264d398d7a09fa697c6bd19b934b619188f49a43320c3694d1b92e21b32607c61917270c5436a460b8d72182c36648d9859a25d21acca71150a303a1a9c3591a3505861a982e502c21b8a31bcbc30d690bb631b8b92844f0c9c46c822705d909b635288ca82cf174c2b7415594c6167a038c33704da01c40aa816702ad0d461a882e3049a1b82443c8871231123e37a89bc83d70fdc201863081ff001c00880ff03d6036c08840ed895a119c61d848f01ee03b268cc491091e03e44e445dd8bba31b268ac50b0e0e332a590c2db16412ece2f58bb28eaf186c3ab41159a2a045266dc04319b50bd617a89bd12760c044c84cb58d6a299436886d50d7a32d25edc0eb09ae04622f7c70517b62fca1b8c3710eed11762f7845c9a13068c57d802e9a0310c46908642870f0e1c1c4849299d3186c0e38d089993324c68086688397072c6644c5798ae0e8a4b5ca450d2a25aa66fca3b0d3225aa60fcac5183e25ba659ca6316952ebe1c885c107c1195e2808bae8c0305ac1b345558aaa1bb22d7c5cb0b5d098630082610cad3236234848298b310bc5574c418bf232341a448a993fa22a2557c42d192e27f24e5c4f1155d22a64e588a915551dfe35d84fd0efd309661286b7141d0bde149821d16a507f60fe81b884db001413642f585ee0c2c17a4c2b85a6258a057c0af16252fe62ec84b70d692fc64b583c112c92ea60068005109902be34f80ae974f1adc3b747978b861e5a340c6c3023a15043408cd48c1f187c30787d496bf071c5af4b938b1616b25afc61b17512cfe2e785c513dd2c1e0ee8bf0807f00fc01e85b08f1b1e3441f42cf8d3e0b3a57ccb5f05512b16348869512d106b60d680028eff11a43bf484f8ba6213a2e4c4670b9127fe25c89fe94ff171c57c48f7896e23da304c6ad14fd17f630485fc90d312a44344a5389522b1239dc5ed14a5172633f8c4089631bdc39d44418862110224cc4b10931092e380824a824317240904ad58e0e337a566c6fb17f11d26179874891ef1ab4615438b871623da02fc17500bd29fe2e38a7e8bfb1b142fe42638df2098a562c6a9160d294e26a8ba691ff1c7c47f4577834615da1a4c6ad0691272601f89c893cf1ab45c94155866e0552037c32d00dd1cde37c873693b7038c59f49cd8aba2b32210c32b1a7100b6210802c84bb097469d484f8d2225a23f1c50f00d2051a0cdc4db0335097e4a781d904be073c15480e701b6213a3cbc9cd0b0a32ca3b9c0f30d65066e02d819a8bf312ac56a44af8026002c4f3443393fa119c2168431085e276a168c3850716165a167c2db015f1bfc05782d116422ccc16486991a5610cc32d836d14a21f8c4c384af14d6136c02d82cf1a66036c3b942cf80b6136c2f58217050a05a407382ce8337066c0718118895f34ac25f85d90d6a215c5428d190d6e12bc2fc44338d32346432e8a53130e34ac5628a6b0bda1e5c308886d08662a7c31a86b5095a2e8c2ce4ac59a56177c1b98857150a34643cbc6b70f2e17e62fc8937151623c2219c6b716d50b460578d2b16420dbc1688b3286df0b244c442d18d320dbc32d836d14a21f8c36d847305a233a4535843306d1196e164898a8867016c26d85f308b22b143918c59078e10cc0ee8ce7076a0fe432d44338be6016c26d8433042d33a61688a6b0fc60dbc1648ce88867095c14284331a4f040c08b4ce980b6262c4c385f30b0a171413c8c59126e0e44257861b12e10b4668c82c90d6e261c2e7837319d2215c49b8a8503b20b442fc88f086df1a641b78d198d2a0da21b7c6b706dd33a6257861b10da2b045a5436f939a21e4542836f0bf21e5c5474cb180ae046259fc0d9167d15de26d857697f327346018bf297e307444274bed8a1e0e6c2404185861206141bc4b5f81ce2062562c5f315890dbe2e1861106dd2a3e4838949151707641684797861633a22fcc30d151d0dce25f86b486df1adc658434988ce12ac1fe40af815e0d141a3c2d312a50d0e31d85c30fe10b3e44a820103fe10cc68c884883c70b4c41d41db88062fb2057c345015e06c634a898c8243070c30a82ce815f078c1b783450fc61adc5f88343112625f44bb8d27122a02bc0dd81df1a66261c05380db162e186c43987970f32018411f812111e20c8c0cd81da82431adc1a483470a22019c034806316be29e42c4821f03622aac2348a96815f0d146938915068622541b783730fc602bc15486990646261c4788b170c36219c4368aa115822a7c09089890bf2) (q (ReplayFast.packedGroup 6 0x2c640104201840200822dac5b5004107fe0ff802087830f0401045e38c9a00822dfc655004116f632880208b77191c01045b98bd600822dbc5e7004113762f68020899f179401044058bd20082102c5a50409081e2d28206878f16fc01043c58b7600820edc5b90041075e2de8020811316dc01040878b4a295a03fc64b0041011e2d283c6808716941e240418bc6008201bc39709721c2c2818d3f001f10142404005800a003c45e870511721c2444d889505960a0c445400f912a1a544964005912a24b444a82c900fe022404380371586001444a8041001e226c4b581a517b500de44a82c9006e22ac0028895001e226c4b580410086134c55d4037806e2942022c41b08c500de0228883006e133a022c2cd112900de00288950d4a010402181a502222af405e889f001b17e45648bf8800b242444a86a5008e0114020800f000a010c0068851116a267c4dc8835103214140ed839114a20b0c16581d71122222c35a827510ae217c4468a71150a20544a58801115613741928645017a031400f88b102220aa40be81bb0ad2297401b843b117217cc1f04801801e0014006883509aa227c1cb84cf8d3222c20edca51099e21b40ed88bd001e003400289b9106a214440c85051212225435282c305962244445832f03ae1ad442b8a7115ba2b4424080bd0d120aa464381bb1141075e44a82cb11160b0c4488045008200342e082170506075c47144cf801e003400289b9106a214440c8505133e22d448488950d4a2d3454f848108ce0b2c455888b099e264a0edc00f001a00144dc88351032315440086b71016021c03f808910960d7440c8135001e00140068851112a0b0c16588911116252c66c827503b608ca400c00f001a00144dc88351032214428288950da20c5440082750596222a40cca51000a00340078819133e225416181990082003c02189db022126e644a869b1259267e007896b112922862cd88b0806f217c40a885715ba228401b861514be0e2c2cc4993850622e24c4c3bd165207e245ac00f112a22d44b5c2cd1751252e0078005001a0c64197832d132622f45d888189267184433348b5912a24b4007800d000a22d441a8851121222543528047008a01040218a51022e336c0be8199017a206428289330d6a0b2c2e0888b042e075c1418ad9140124ce48480470086215c42f8a71102a0c945f18564916b22d444a892d85862242484c4a7112a010400780050086003416182cd14a222444418117116a069441a84bb10a1238e45885d3117122d60758cda9167144466540af85b602ba267c00f000a003426784d5106a227c456c5df06e520be18f83830502102a3f6c01113960baa3dac6bd03351d8e2818b0e89f7066402d84d50231111e02487110d6a215c5428add14e2140c30884471a9e0a8436a44478a06184466841cb8e7a072c5554181888a13ec698853d0a12159c2238181155219b21d4c4d90751072e0e58c148d0314146af465387060a1c205436f88ee22b2010c0210fd90a2e14582e686b30d6442b402180420dbc4dc45778d7613e436644438c3219ba18bc6c31559066e1808d06804326240cd82f306320cb4197832b133e2424522894b0d7a1d8c52186190042356c22181a50e0a1b3c4368b4d153e15dc25b84ad13e2287418b8bda8aef1c1424683c70d62214c35a8a3b059624cc49684db00b60ea408c8a1d0a2702f4655444380421d8c521819b0632267c1978a450d7a0bcc519844313121ac414b885319bd110e2598020862f016c6ae402194520084523819b065e1d8c196831714661c842a58443094e356447181a50f6a144c2c08bff078a106463f85308a27152c39088b5034a15dc3da858108ee2ffc20c8653105d110e5148021148e0c5c519854b0e42066c195894b065e29143b18a430c320c644cf86bd0e0a0bcc367886d153e2624352832d10a61ad451d82cd1266238c26881a50f6a1a5c2c08a6d17fe1064417431783360cbc522876314860c644cf86bd0e0a0bcc4c486a514520cb448488b50a16144c18b8ccb0bc20b3449688e300b613541bf8d27124500860cd832b12960cbc522876314860c644cf86bd13120a34196890905e6281c4ea88b3141a0d3c37b84431a1e219c3d28aa10d022d4c1a88cd50dc208840918441062e1af468788670f4a335409186f715421b8417b868110e2205443987990a1618642b4818702722aa401088d28a2727c449984c31a29110e50389d511661bdc1a786190d7a0a346538b2b044e219c4398871023a047c09187a515421e641d08b5305ee0d444018807101a088439f87e70ebe019c289844300431d7401082448ec7358c4c4431789761a6c50e419b93120b340cd8989052e238c3b1869b12d628746ab8a5512120c5c6b08a32862f1a940d28d5d116a0c5c140828308ee2ff252aca5511c606640718d3d1aaa24b41098281087204426abc6bd0d6e267c1ae8a4694ab0df40cdcd5b1aae066c45a826f15f5066e34d819b0ec71a6451d419b943a0e0c34a8a450de626240cd86a51aba0c5e28888b5050609d44918a4314aa252c607886d153e1ad41b984a7095a13044f88a2911c6016c693419b87061a545228909143a1bcc45a831714661ca43908a43148e1adc6aa892d04ea248c4a5819b06021d8c4cf419b93121a9442982cd097e238c0cd89f0862f) (ReplayFast.packedGroup 6 0x28e2be80a30af126d63f6869512bd1c4e3898bf29337152c4544985897e10b421585d9072e0f4467b837292cf235c166897c929724844a3c2cb12f924b63f6895e92530b3c4d64923935a0b244be49098d4a25f20b6c5790b0605b421a46b189b606942c140ed8d6203b21b8c6b11a31089e35e822686a31b0c1a8415d82ba0dc20b0c6c302c1241601e8cbe917b0c445af43fd8d5a0ff2396c4d512451cae3558c4c862f1aac18b46f78dee2e9a189c71f0625020e04188bc8abb157439541a98aba06a2296c55d0a5916062ae872c88c3157423044658aba11922adc55d0ab515662ae85588a5f1574297402f8b0200ba2bdc57b005d15fe2bf802e8afb15f401745798af200ba2c1c583005d068e0d1802e834f069c0174193832600ba0cac195005d151e2a3802e8a2f145c01745158a2a00ba2bac575005d06960d2802e8997132c01744d389a600ba268c4d1005d136e26d802e8ae315c4017445f88be00ba22dc45b005d116622c802e8adb15b4017454d8a9a00ba2a7c54f005d15262a4802e8a97152c017445788ae00ba28fc51f005d148e291802e88a7114c017471d8e3a00ba290c521005d15ae2b5802e8e531ca401745738ae600ba26bc4d7005d1c8e391802e8e431c84017419f833e00ba393c727005d218e045808110c51eae00a801300161eaa47fc3c103ad237e281870718912106217843108561adc37b884090a310c4216842b0b0a171c1cb8c1a8fdb0b0c4be47d1941e1bd46124507896e0ff227dc42d086216b2135c43d0a0e15a2123c24704d510de3dd8c3e805f00bc496426984ee09a4047402f805e09d45884261859a14920a1c67b0d06333435a402f91be2bf44b3802f0d3228c2017cafd12ce050c07380db10a2261421b82cb1252330c017806d83fe220a017c02f11fe2bf44b3814301c624140758a1900da251c30d851109f628d438286d510da261454f82c9136a1a942e986b51582039c06d88510b0a165c23a826113360a3435e87d684c30c641ae87ed19b2098437844fb930a252c1418b10886f23fc4a3861b15fa259c0a180eb1432038c4828511017a01b44c289ed17c20b2c1cb8929090e2d3c21b4143928e23fc27d8a310c36050a27dcafd0d32259a0cdc6bd0e0a066c1ecca651115050e57e8967125a01b447f8b1106da13ec21b83d9094e242408c8b5102850f6627d8afd12ce24b458889d700da261435288ff0fa20f6435a86cf120a215c3418d3d15ba2e320a1c143120913ee57e8967125a2c444eb89850d4a21b454f89df09f61ad24efc4a7121227560b488b093270a3469c489b834232c23e8cb11125a13ee47f870513a910de47f86d50e0a1c2451a828313690f6647f86d50287144434d8a1880db00bc57e8967128e23fc36482f306020c545a2899b120a26d41ae8d3d01c610dc66c869b16ca09540da82331986226c14483d900d900be57e8967130a1a944a388ff0d9200bc1b6892d132624145a8832d1a7a038c661869b09f60c044cd812b02860f640a844fb95fa259c4c286a5005e264c482832d125a1a6c50c80e3190e28c447f8a390dea251c58b886d153e1f4427d89ed0bb20dca3e8c8ff147224b457e8967130a1a940178993120a038c1968c871462251c37a8b1710da2a7c34d87d113be1ad24c9c94711fe0c544968afd12ce2614352802f14721bd435b869b0d3228645188b1710ce21b45508a9f13be1ad425387d117c227c44c989d493e3137432a49df95fa259c34c8a31125a2614352802f13af174c4eac2831469272e5f7875710ad26e637a83110b8a16145af499f8dea347c5fc49978dea2f62124cc4b011d054e135886b049204a40a949938dee30024b5c51119b925860c8843492970b2c494492d92520b2c4c249238782352a484c69b00b62f8450c44cd899a179246fc985059a237a47fcafd12ce1a5451b455588ee155404748e38b76180a38bc65d0e2e01fc2dc86eb0dd22b840bc862d04b20d9a469c40b05d5216e23b86ec905f0bac09488b08b670ad42d940d598b603541c542bd87721ab43598c73169508b634a8a4883fb08b40fe4011802208a415e885a800b00144174653800a194a1b7c00506dd054e0028152917b001468442fd800a0bf245cc00515f522d60028aec810b001404248b1800a248a456c00511fd09ee002827a850b0014142486b800a21aa1c6c005071922ae0028b0288030014200426b800a09aa431c00510c51e0e00287828c5b00143164477800a11da21bc005086d22860028a5a886b001421a489f800a2892205c0050815023e002808e91370014530489584ae080a448c2cd11c92236165892e8f3f0b0c4b646878a5625b22a0c2ff11a514964ba88f10a4a262a0afc54102be15922eac4cd09350c4e327835f0ddd0a8e28880d306261754151879f14d22a1c4368ba10da51756343868d173900de281870b0baa0e5c30880370d0a1a2468d488b8e0a22b22d2c5a513ad09862d2826080432ecc01048839a9a0082425c9610041097e12f8020903333cc01042fd85fa0082405ca9d004120065ef80208e7727ec010472f8e760082251c4a3004112962528020839f073c010465595360082328cd03004119365d180208c97277c0104647932e0082322ccc5004117b665e80208bd72d8401045e98e5e0082299c5330041179e5b880208bcb))) (q (q (ReplayFast.packedGroup 6 0x6640718d3d07060d8423b88b1013629f4099492d8a9e1bb2494c6f50dc1248e58989b113020b2c13a892492430b3446d490991b6237e166898091af06540d3808e9183300c36f48af924a22a6165898086eb18a41ba489f822204642698104910b1a9416182cb059a258c49288db09ba0a0c458805b143e1c142e986b5094e05a407380db106a31bc4f6485188b20f92425c32f14412106075811290031af460947ed832a10d23dfc7bf10791f9e29a85d48e9f01445dc857880731d3c01c47d585a6302a28fc51f0a2a2b3a06ac635011100ce01980d4839700cc0e546078066181a0aec03302b9150601985408fa300cc5a3460f8066183a3e6c03314dd0e2e019838a8eef00cc3bb45c9806617221cac03307291eae01989d28f0700cc61a475f80662aaa309c0330c250fc601983f08e6700cc399475b80661f9a3acc0330fa91d0601987408e7b00cc3af473b80661d6a03ec03300f917b601987588af300cc5c444fb80661cf2268c2d5135111ee25689648867115c2c14431859625ea217c2cb131510b65e0891288570b0c567441f8116230220bc2d5123d0fd616a892487df116c1ef43ed859a239a1f4c30319950dbe0ef8ac686b30a04137836e80f712ec383850306b21ad203cc6d503762f7203bc4bb0e0e140c65a403380ee01e403d83e907da0fbc4eb89f900661fb4350895f07ea12ec51a85c514490fd601987ed12be0fbc03b807b07d20fb403c86a1085a10bc4eb89f907ea27f42568c97082e1fea1fac0330fda257c1f7807700f60fa41f6807913ae27e435083f513ca12fc4288a2487eb25f41fa82c913590fd64be82cb07ea248220bc7d909f628921fac97d07660b3446b43b389a2016c1d7c1a5022e0a7608188b080e3116c0d3802e806726d45078a29140600cc505870500e2242450e407193ae27e41f783ed07d201ec03c8077094e12b425f88a913ca0f0424d83ef00ee01ec03c83e907da275c4fc84ad115212ec5148a030066282c2e989b5141e18444cd854b1082284a019ca29115e275c4fc83ef07da0fa403d807900ee00cc25384ad097612fc45489e50782101422c892907ca00a420e841f0af2160c33c854d114100ce5148a0313ae27e44da842d08560ebc4f285d9072e0f443e18aa10066284c34f87d0806710ac5148a03075e27942ec89d713f20e5c21683d10f8607b41fa807100660a7422b807f07650fd64eb89f9085e27f43518aae876722bc2a58af318a21eaa1d7c071115e275c4fc89b5141e10bc218845508b2237c40781ed1542242462c8cf10c8e277c50940719452280c4eb89f9136a283c03883af12120ecc4f28a330bb624841fa8a130dea1adc3e8843310fe24b440a88de87eb22bc2f68284876724245148a0313ae27e44da8a0f130a1c244d68947050624821d7c5b9129501c60198a29140622bc4da8a0f13ae27e41f783ed07d201ec03c8077085a10ac1c8829d07ea170420285b913ca0ebc1d989210fda248c1e8841d0062257c0e187c30f8a25040f68aa114e201c444285110902121c33f80c918b21f4446b8a1309a6152c2bc429d936a283c4eb89f90a061c1c46f881114e21f3424382f3053a02f4154895e87eb0e4451489d707ea0ebc014841709b6235c16d89ad0506281a20bc8af136a275c4fc842f085a0f941e089fd0d46119c64b87f70ff229c443d84810fa213d450985790b0615243c188010f550fd65148a03115e275c4fc89b5141e107420f867900fe178c50986f50d6e1a7c219898513ca134423d40339452280c45789d713f226d4507842f086206ec49189e507ea282c425840500660ed4673841d082e1cec33c8a130bc61bd435b869f0dbe21fc43d8815153e227c21988df17de0f042688921042634a244fc8af13ae27e425384bb08f7160c44f857887eb26d450789d713f21c1450c86110ba6210c4228add150a2a7c2b7859907ea11ec654484b9452280c0dd892313ca24a44848a330bb6248420289d713f226d42178967155e1fe443d87d11426083c42549679452280c0dd892313ca24a44848a330bb624843978966925310144eb89f907de0fb41f4807b00f201dc25684bb125222a2519ca3508b228ca51ac9b5141e275c4fc870718ba237a519c405115e26d450789d713f210bc4968aaf03da1fe442a887b0d6a1f443848a13135a01fc21a83611463153c377492d878213441ee49298782134422c83dc924726d450789d713f210b421584bf0bb20e5c1e887c514e22b745ba859f0b3611e433e84810d962612457c923125a0fbc03b807b07d20fb403c86f313ae27e445784bb0e52282c4da89090e42284c3e8887d0fb6286451248af8de60fbc1f683e900f601e403b8909115e24a45058a1d146122be49189b51212275c4fc8a0f11be203c55087d114261bcc4098a9f0d6a07b462c8a3313ca0fbc1f683e900f601e403b871f141628745f985e1115e248417e89669467242437989d713f20fbc1f683e900f601e403b8985146328a4457492993ae27e438e87291252284a514c7ed0d32257a512c699115d28762e98637143113ee2e284fa943326d45078431085618442e98666941b08441e24a0785ba24824fdc1a5022513ee2c284fa93370fbc1f683e900f601e403b869f0d46266c50949ed83fe085a4efc07f15e61eaa4ebc7ed0d36257a2eac3c10ba9) (ReplayFast.packedGroup 6 0xb3429e86fd01aa102434186b70d861b0434a893111ce277445d89f51346097c60f839717f2176442a885703da29c456e8c3b0bf2166c2cb80f7003a1d62204c0d5022a119c35282c905860b2c166853d09661bf44e78c7b10f221fc3f4880f10aa1f9435a8c3b14a60abc3e985930d2a10222c9c467093228441d144098a0614144fa890d17f225f21d1c4830902158c2c884090745035608a84670d4a0b2425986fd0d321a542f480d5136e164c4de45e988ce0b2c25986fd0d4a24ac49885938d6e140c63d87e910aa219c24085930d69035608a853d0dfa13742f4885503da2a8452986e5076e03522f4c6950d32045423386a5059a12cc37e86b50bd2238447386b70a0631ec3f488670902164e2c986cc8bd3137434a8115058612cc37e86db00b60a0c2f487f910f61cdc3a38bc7183d17a629e86db1876294c07983b703ae192c10081ff1172044406d80e70801045616482cb0db6045434d8695026626c449282178506157208ac2cd05960b0c164853d09661bf435289631192244c4ab86930d2e25bc4b48b8710f62a7c5fc8bc712ba25b408a85e901ba22e44cd411589661bf424684dd00b6136408a80e9107607fc13a821705061a5c49a81bb12da25a45e386150ba621540a18c889337016c26c8118931f12cc37e85df18ba34c24bec93111ce28fc4b789bd01c60cb46434923812e158a474c95300df01bc478487589861ad2305c70b112d173635085cd0b0a070c30a8ccd17dd026604e809907c1071630581bd0d9a1a0c2cb81c507361f323a4c7070986176466546618c361b52103c257040d0ebe45882810252234a193cadd14e2174c30884848107020c47441ab877216141cb885510ae217c0f6882915ba1f2c1a486b313ce16b45a586e707a205941288b570cc234020cbc43b0cc2326a041c69b1446020c2568a2f064e27dc25384bb00b6263c16483af137d020e19389f70d3229040418a7110ae06ac26d84d5145e065c5e3897c8e7f14145c941ab90ea274c4da86b4832f1c1c39f4083864e27dc02d869b144626b41c889a5010625440d588bf121e1d240cb48bf81c6248a0d5cbfd0e7d065e19389f700b626b41c889a50106254452589d30d36288c34c8a41073e0e6c43a89e1117e1ad442a8829133602f40cb89d7064a120c0d58587145e1724397499b864e27dc4d2805b010604640d28b8492a317cc22c83e681070c9c4fb89a513a61a6c5118699148226b41cf839b00b621d44cd890f0a0a1a5452687070d6a215c56e8a850c16275c0b4811900f2020c30d81a9084225424ebc9e1117e02f40cb8c8d090606ac23587cc934b0c9c4fb869b1446136c26a8a2f13ae266c4878505064a02f439f869b1446266c48785050d322904383855f10ae2b7454280790c3618444a88279149501e603c8d4e933721d434d8a230d322904071899b0d2a29343838ad50d7a050c4d281bb17ad275e34c8a410ba625f64be8a4a93a7016c34c8a410b8a174c525827110ea274c0ff819702d20464041808e93a71a6452085d31496171402d888319ca0a1406d8168935b0c9c4fb805b135a243c5c28a8b01c61a645d6819919ca03fc45849ad864e27dc34d8a23135a02f43a48486935b1a6c51189ad145e119c3a48480935b016c26a8169131e0b2445889be93371a645208a8b12a2186c39f47598c3a18344cd47498a221cfa193c9d3064e1cfe34a8a4c8a1f12fc2ec83970b2e2d242cf8c530d12162400e80c509021cfc27f850f0eb10c9e42b8a8515ba29c434d8a23097e1a6452085d9072e26b44df87090e921fac288890f15160c9c4a849ad8d36288c25f8699148217641cb89ad13ae254430d8b49176a167a4ebc69b14462a2c210890f017a144424349ad85e60c64196832b135a26924e9c69b14461a6452085d910ea0dcc4dacb83137e1a54526828317f926b64a886bd12d6243a23cca7115ba1204243846908d6034423c899b837e1f324c2ca7115ba31aa4bec2831709259e0998c2a8b4b169451888b092bf102c174494b89663452491cb2f023104ce34c8132910b06542a6802e90970b2c14189248f6f0c045334133826626021ccc1c90732166a099c2cb124a04cc164828313610d660ac88b0826704cc4cc8981059624941ac8d4106b715141ad88b08a8b0e0c04688b086b30c646a042a78a8a01443db883c826722a40998a1f1436174c4918943124a0d6438889810d4a212c16486b51362129c4e684c313d2016c153837f0231212e42b8a8505921ed442589b086b3249409982f3143e286c49189430c2a02841978a210e0a1ed44338aa113021c1435e85d30d4a0b3442988db094e06944588b97087600bc29a854f062e288a099ca1b026602841ac88a9124a22144a3c361116122161ac892312862adc50f8a230df61a7c361833f05be0c043da885310ce21b42538aa1153e278c37188df0a6a236c0d2857d005e26041b58419110a118a4a0c11f02461f321acc289124a0b741c181a511b50a261c18195116104ce0508909143e0b7c49181330db60d64480819901c634f41c1825906d60a2421c821302210d6650d892312860bfc55b869f0d861c4449189430c2a1ed4429886d0986158454f89e9110a2602099c909143e0b7c50d85d31246250c511813312020bfc55b86bd13021a9468a82cb096624941ac8a168267)) (q (ReplayFast.packedGroup 6 0xb2447a400d858623bc34a82c311de0214352890d0dea0b2416588f511d6069434d80f7017a039c00684db00b6045c0798699120212b437a80850d4a241c08a8bc70506242a08ac907120212b437a885510ae21740f68a710fb61acc56b83b707222b644a883df0b821374485843b0c7624ca006c0bd120223ec34c800d120d03de47a869b1202069408480f711f5042626d8bf681ef108447686f50d32241c5fc899f0c360e5c2ec885705e62b7423882a881ab116433c4085858600ee07b811501aa0d5c1a783450a7a12cc37e86db0d4a042401d814108ce0b3415582b304be30ec3fb81ed101e215435a808514e21adc28187d30a1215943bc83a2810b26f44d180851219050601d80f7022a03541a78345067e1b6c0a04217859a164a0a0c3af02fa050434d899882831a6c4d881330896157201dc0f7022a03541a78345067e12cc37e86db0076097c0a089bd13460c6410b854480770b3406a82b30556042408a835506ae0d143528ab50a7a12cc37e86b70a1600ec4078811102607b45508a85153e125467886cd0d6a17d432f85ab077a1efc320403b8a161adc29e84b30dfa14242b1864b03da2a84611803b0922125467885ed08da27243ee82b70b56113c35a840d17e9192e35b885510ce1ad43668665081a113c3ee85ed0d362292084c4b30dfa0424336864b0283142c35b853d08ce058c63d87e9101e0502336c109022a03541a286a5137a192c282898f14920a0c12f464b822a03541a286db0d3626c4099884b0ab917e6165893082fb1a6c48041098d3604240be8283022a0b2c12f89248acf0b2c475410981aa05f42fc85670dba03541a28115137a22641aa83570a7a12cc37e869b021226c22fcc17d01aa14f443f87e505960acc61d85a90bd30a0c2c0c69b0141159e06a834f068a0ebc08a833f0a7a1a9467889bd13462434225c2eb025210d20bec6db022a157406a834f02fa268436d81150aba05f406a834513760d3c1d7833f0a8a22320bec0d5069e0d141d784b30dfa1a942ef898f0d6a217c40a817c875f0ebc18c8d2c875f31f44c8417d8dfa12cc29e8c9902fa045406a8345067e0ebc1c189bc875f140c1b8c69b02650ca6165813f8506244a07bc11512de1adc06a834512ae223c19f84b30db61a9409f89630d2e25a416582cd1226232407b865d10a615741798383030309bc45c413f8d6e03541aa8357068a14f425986fd0213119c084816318f6140c3f4880f174a14242b2813f0eed021610b8084822b0b2c08a86950586244a08ac0d5068a04541618d36822b1bf425980d5067e0d141a7811505961a942fc86b510be205442a81ed0302215c5388355075214f414183af06521424233848116020dc21d7c283063e20bc485850506531a4c50f418189661bf435285f90d6a21743ed885f102a0b3408a80d506aa0d5c1a783450a7a1b6c32e81810a12112c27a85670cde061c3028329075e03541a286fd09661a942fc86b506ae0d5408a82cd0302112c42e87db0cda1b7442a82cb0d2631ec49243299322160419488f4875f17a418f82750d220ebc4768615120d17a613a89390c2a17a22fcc69501aa0d1416582c30726174c5624509924615920c0c53d10aa07b401d848d185e217c40a8aa1030227241b8869d191e0ade31c8aa9127a0adc2b185090eed060629e885503da00ec2468c2f10ba1f6c42f881503021ddc64c4115859612cc37e86a5022a215435a82c30b8a2b1208ac11501aa14f40f682b3187517a6348899c8753245c4c882831341045616180d5068a1b2429e84b30dfa1a9456285c50d6a215408a8ab70727244c15cc0f712ad04564148c110572305a07cc6991255035608a80d501f21adc55b40d5822a123406a8047059a0b2c16182c909661bf435289cf159a21ec47b8a9f0d6a17141c98047075216a634d892487530ea42c9c69b11b50ea61d484998d3627a21d4c5c50752102634d8a1a87530ea44d88283143d0e4e4b188c9122625741d48968822b0b0c25986fd0d4a0454204896f0d6e31ec1c98b628813045406a82c909661bf436d86a504be102435a885515421cdc5ae8747050626f2204c0d5058617141c986b7183d0e4e23380d50a7a1bf435289cf10f221fc3f28c3b14a60abc2d487d284bf1a642f441158d2a03e606a82cb05860b2425986fd1226255c07c885515422d7407b40f997e603de141896c81ab0b3416582c309661bf4352811501aa232448980f704be257407c885517f2307a07cc2c301aa097c4ae86a50dfa12cc16482cb059a0454464891301ee25bc4ab888f12b2119c29e81ed154230ec53d80f912aa0c7c141896d0726263c60e8505012223bc205882e84bf0b0c06a86fd09660b2416582cd022a2324489895712b214f41e4805b09ba097c36086bf050625b420481ed154230ec52986e501e60edc1de8635078a1eec100875b117214046148111102202f4538832488130b0c06a82cb12261a9437e84b305920b3408a88c901ee25bc4ab828312da215442786b484bf0b2c16180d512260b3446483c90d4a1bf4259811501ee2564233853d139e31ec43c887f0fd2203c42a87e50d6a30ec52982af077a1f4c3dd859309ee14043ad8587183d03de233853d0d6e2e1c2818c7b10fe12643f4880f0fca2574240856314a6016c26e8bd481ab045435282c30596) (ReplayFast.packedGroup 6 0x1d5e26187c68eab228c082808111a51d4e39e88050e9b150c284434186822cea3a3ccb913451bfe5fe8a48816b045c05a81188dcb04cc4b146b18a2a25e2303c7110cd1141e16588c485131c8414443bf8c761aac42a885d10522a843ed8b910a0e0eec3de86070cd1006600c83be88f317641b9839710ae11e456e873718a50ce619c81de809f07ec02746ad8c2a19ba144c9470511190e2e9895b14c60dca086c43b021917f62c285fc8c171a5446445fd96960c6c40e45f791960b2446745c98d2a2cb22d6c4050c99166e59e896483fb04bc0fe808e8b1b0c543ab458b831a1bb4143847686530ca44a9437788b20dda135c8c10d6906361c38952824f1cf43bd818c81630214261834f051a0c0437a869f0d7a2f64665886710e2173c2ef87a51542205417b82e305ca058458586e106a208843e7864104d620e441b883f0b1a1dc43a0827f030e049c058876488a7116435843a589b60e8c1d2845307ce00bc2a78a8c84a31c842a4825089f327a428189f488df17843828c0f15461142085c3150215114638286190cd10ff62c585fc87a71bd434f8c79162d0e6638885df07122f0c30543898bbe21d21c3c2c912ad0dde1d1802e8497217c40a8857150a215455084f9049615da1b5c28d069e2d4a1a9c7db0cd10cce69185090e750cc628186cc8197032c060838a86371ab41dc81ed105231dc1a4427d84fa077a16fc6231819096612c86ea858f0c6c1a941c58d9a1aec0e2425180e2216a11ec4a90901012e0c0804a83e30e0c1b5817504b2023a0d7c33303bd01de2c2839707361722006c907007e243403b8b3911e204540be86a50d7a18442e98ad5034a0034210810903be066c47d400d8d4a1c142e980bd001a23ec25f8373072e1b92006c1a5081a22c404081030872240c390800d010501de01f890d0d7a241c2e982df05e62cdc4778331065623c435282cd10a6230c0d7890100ee066c25688fb0766240a0d7cb370d3623ba01fc03f11e1012e4a38382807f0b0c34a88ee80331ef43034001877212dc2c286a10bb200fc00081c907322cd440e882715ba012c00c82c910521e6442b81f713ce16b435a87130f12094437f8377107208f412285f70c8500fe1dc84b70b0a1a842ec803f0b362074413882515ba0b2416c82db10521e643e588570e8e0f4c4f385ad0d6a1c4c0d7874d03e21bfc1bb823f0f72344a01fc3b9096e161435085d9038606fc163803f0ff61f2416482db0e8d0b1e1dc84b70ea616142ec882b106220a456e87cb10aa165c1e886e70e26187416d816588a21d541e9403f837e070c1dc84b70b0a1a842ec89e70b5a094401f86e70f8a1f2c56e885f058e1ad438986ff0592190c3c681f6807f279c2ec8585037e070c16483b90d4216b4128803f096e07dc237878b07120e1c03e816507f9132e265849a873317641cc47538ea61c5435085d909861ad43bb839710ae2b7467482c91a3a2602283c539192911be35083b90b5a094401f81f7120a1e2c237807d0926059428347a789ee12023bccc0b1319094e2c988c8849f094c12747778d42176426187150d6a215c56e85850b2e186c3a9c2c90faa26323a3c1f707a61d4c3c547378c3a183453885d9072e274423c44ff88d213fc2404147872e12fc24387f30fde1dd453b8b09169607240df861d047625040a34461814a118237bc2cd119d1b7643088570f422b74602469d965e042223fc5d308fd19b650b80851301199616189628c97185433344a392ca02144a9447f838e167a1b7c4490cdd03b629b80ec800b0604002422f8a6a03cc25141df926e1b7423f893b06de250c34a894f0c96077c26088c7034a12b44a2822f127e24dc16589110cbf0a74206455989b6069408c44f189e205cc2ac434591ae15f42c1854f0689192e25d81de8c7b172c31e45f585da1f322f6c0eb133511fe164893686df24dc161869b126908be25f81df926e1b7449b85ed126e192c0ef80bd126e1a9434c894906de17d430885d30d6a215c56e8a8500f211fc2888167045e23b22fac36d159516ae2ec887513fe215a1b7c36d0e0a2b2a0efc9370d4a16ac2fa81df0e0e140c66388570d6a0b0c16489350d3225242e98aca83bf16ac49b86a50cca25343828af503be144466388570d6a1a642e9894883bf24dc476866d0cbe17d457a869d0cca253438289370d4a34f4071836f03be04242e98cfb0d6a1b96193885681ff22c410980fe8dbb0b0c49a46bf8286214a34ec937034a19b616688c68ccb17d4141865f926e192e164893a8beb24dc2f6c2cb122116ae2d58611129224dc1618699126917ae26a86548b5724dc16582c9159624421abc6df0dc20d5c1d044e98e521fb41c143138e3e0c4c46b857e8797161431d8b910b2e0f2c33341f78b5a16c412881f6828313740a044e588ce12a429e85ea8897135c4fd406380ce018c146844a89c7138c17284e509d23482271c7a70f4a1f5c43384e30da5151652786f682df05bc27944918be61242001c293000515062a485170afd12560478a8d03460fbc08b83b70ee5124602d84db10a111c626b848a88db1adc66b444f82c628fa225c2f70a81103602d84db022d0f7e37d8a408747068c0c9808e868b116c04742b78dd21bb431682670c010aae0d1845b005d097e2bf857d09b6118a0a0c1ff11fd045616688c281ef))))) (q (q (q (ReplayFast.packedGroup 6 0xf4c179830106a623cc48587290ca514e601f890d00e21adc27c86a10b8a2b5427d84eb094e12b425f890311f6069437a85391216048432f88ea8a731ca422c8885086913ee47882cb04ea23aa1a9c63b0d421ad41a9885c89f32cdc477803f121a13e427d890a89f300fc4868b3711de1a64483861b04f901c659b88ef007e243448780710a061c1c25d8489118614f427c85390c32159a27cc36d0d420bcc1d786bd0bde332c48585d109f114e624488c3121e14e42b3c90b12c222b229cc90f00e212ec01f890d0e0e140c59b88ef0b962fcc42b8a850a7114f64878071097600fc48687070a062cdc477827d0096172c5f98857150a13ec29cc079022913ee30881158d32241a038c8f1022a1c8459b88ef034a09ec2b384fb12161c8459b88ef007e24343508473030e23cc0cd88fb09b622c42a780708a57242c27dc8f1059613e614188ea89d7230c244c2cd11e1113e161852487f718443b7882307f511065e28524886f0c64209415d8a061adc37c853d02c6273c2b285091a460c540ae441386660a1c205433392c20e0a18dc44f148105962e383970b0a12ac1dc8333063617f420987c30dce05941e8442f8d3613e2210c011125d0cf600a833c883f12240188aa487d711ac062848286b72fa44ba4077873e01da19ec01300160b6c426433388ce16141cb831b1561077e19981de846f08dc20f40ff846e03fa0a9c15303bd0cde38181de84d309a40ef4247848e077a0e7c1cf03bd0b1e16381de83d708dc0f5432b846e29f2190c23719810bd611b82f4860b08dc18242fb8842077a13dc27b03bd0be643581de829708dc0a5428f846e0be2115c22b03bd09fe11b862e84f308dc31842298452077a0f4c23703d101ce11b807280eb08dc03a4233846e08ca118c237046108d611b823483cf08dc0f34277846e0cf212fc62503bd08b631581de84470c840ef41fd84f2077a0ecc1d903bd07c619b81de812f0cac0ef407995ba319403c404b802210bc49740119a86012c295896d0d2a292400886f30e12061c4dd4017897e17641cb87eb06e50046275852b12da1a54524804b002e196c48589d9116e0c6404b869b0d32262c50f8a3d0d4a14440088289034a292c35b86cd10ce21b45508b4d1582143c4f9805b09b610344f880b50ea90046025852b12da061c34a80110ab9061e18c835a8023012c295896d06321a6c50f84bb13161a9434c86951492025c00b865b121600440ef873f10da2d3454f86b50b8207c429980bd117214e415440178d0e1a8432d890b13b222dc34a8a490d321a6c51e8087143e1614288898b059226ec04b801714961bfc35b86cd10ce21b44148b4d15822a7c2cb850f0d6a11d41cf84ad04fe0ab41478436802f34ec47286951492262c16489bb012e012c18c869b143e1a6404386a10cb6242c14480110e0e12ec0ef86b514ca1cfa008c04b0642076438182a901b6005c114801105de09dc0fe409786da1a642d08aca8097262c161896d0d36262c3cf898b1122025c0c384eb0096262c3528a1f13421a5452486bd045a036c0738bbb002e07fc34c88831402088c4f981df097e0cac14484fa845b1a5452481a5143e108408481df0d32088e4f984bf0cb6242c51e8a0112d5025e0c384eb009626844c5828d0d4a287c32d890b0a0a12ec04b8a4b0d2a292435e870718aa332c43682cd0b822d3447281f1017a1a642998a3d140222e402d811909aa28ac2338859152d07c632d890b19562b4451583910e5e1a64500418785f6268204bc98b13421bf450f84bb0cb6242c02586a513b222dc0328bb104590196282828d10ce21c43d28aa1173e20541b5835102c21cac2fd8641088220fc2b481870e81012e4d0898b0d4a287c32d890b0096292c36180650a0a12ec37e82c312da1a54524830304be332a032c1f10b4a26844c5804b14960d3c361828d0d4a287c275865b1216276445b86f30e4e2924181851118aa219c439886f0f461e94550877506d60b940b083510e561b8c16685fb023e048c1d088051006201c3b587930eb61cf407e8065197607cc53c822301a20e7430f8149012e1d820f8c98b1122262c3cf84eb0b4a28ac02581f105e61d5c2e7873883e3134c27581a503e210341f5475789d6268452586c313161a9450f832f09f612fc39cc3b313e516964d0898b0096292c36186a5143e12b4295896d05f6097c34a84fa8097262c3528a1f1342196c485804b097614ac4b682fb0d2a292435e8d1504bf1a64043404b9316224412f84eb0e42262c025832f0f3d01c60d2872100e211dc2be8a6d0b49097e32d84eb0e42262c39c82cd11ca069414088b10b4a153c1fc8a6d04bd1ce61bd828889f7196c4858a490dfe22ca17dc65b12160bec18184fa8e030d74417465b9a86196c07186868d83040c206465b93161e7c32d89bb03322a2c1968d3d190e14e607f8bba84eb09d40ef44fb845a25b2275c65b1375031e063873888c700bc2be841908c50fae02184a0875733fc608433381b61082135c72d0782016c26e8141075622aa092c4a7098612cc09282c305a625d44c1897b17a60a7402d8181022d04de4c08693131904961618876815711a429c86c107d61a7c380826b0d6a18fc42a885710be2a842758a71102a057c1998be50f4e1d5c284856509f61ecc3b8801f026e02ac53c8c570249) (q (ReplayFast.packedGroup 6 0x8634a8b1f027d0006010800102ca06940a987230a8205c4291869503c710ac4d4417182e200020b2c001004205940b8c3130a9e10d20b2c5c900421c8c000827311ae150434a81530a460b5c4d440218002117c23b87230dda153c12440018e46000401085230866059434a83a303c5059632782588043054c01080a3864225e2010c0010e46152428b857d01460ada000c1530cba05c42a585490d220594314822d135e0054005801310660cf41c784db09ae12bc1ba800100420b6460c41658d2a05940f1c2c10b91059634a81650e2e221c34a81650e2e28120b2c1710d2a152c0b28c3d1365059634886c902ca26dc1698c1e82cb1c8c34981e302e2152c35784db020e1a5429a84a70cba059454889aa82cb31041dc83490fee082c56e8165003a2c220b8c1530e4608cc22b845f0ae21bb4374864f011e1a540b8858b09e60b4c4bc42478b0a171c1cb8b268003000457142338e46054c15a8347048e15fc0d18232868f0ad4391815305b617240d1857f0a820d1a171c69303c50ad60a982e3056a145c1a3c52306430b2456742b58e460ad2171c72302a6091c15ac2b70afd095615a8608848f145c291897882a71c8c32481530dd100061cb800084671724166835a83c7259c4d841538d2a153c14284351645026e18e815302560364597814d01360c820a9c1e3108e054c200823310c622c440482d5107634f434c81e884670954119415383c6211c17181531076091c69e41e383c620ec19189db05b2202415482c91a650b8e1c6883507aa148423841e3852e078a0a9c36d019a054a170c2e1010a2f444a942e192ca0b5449342b380a604640888497195909ee4ab8d251379095e02486ab12a508de0248c368247048c09cc34712e9048e16483ce823b258c167895681df03bc00640fd86021d8a07cc6a5122901f616688c480cb0e4430d85c516f9007e00f85a880c71c143da85df0e85007e6958c4312320cbc4988319122e0cb4006809705e6018c25d8707003e03dc07c401f923208dc00f8083122a12ec35e869f1a2a1c1c3b188891236095c032401f89761444383876310da2d341f58871102a21cc3cc88670f4a1e8c35e888912361b6c48a86a5051a345407e807d067e0d2c1a6801f05ce048c08e8a890a1204e43a0860f0485047636d85350a86201c39e821508421c7c13d401f8a221d8c4368b4d07d621cc3ba88710d7a222448d821d05c20884159811d08d231846138a97003e164440d411d8a8620144018a79023a1d6a159c8150a22222448d877f0a12229c3af811d81a21f8a03ec28d05c60b9415d821d0436048c08e81f90f161ff43a6807c81fb0a34159815b01fa0b8c172876d0ed6086c0918752846f12ec28887070ec621b45a686bd0d46119c4a58481122a0a3454b859101f1018e4628919065e24c418c8917065a003404b82f3157208dc04189150a221bd45ec886d169a219c55087a510e21a7c35e888912360a341a7872b06d60c5c0b0835100c60b9417b82210a6a048c08f84190cba1ca424a86410a62249c1d084d3100a200c0178a790eb610ec1ce861f0eb914c637a869f095a119c66585a7152d125641c883d14f21ff406883250741106614685110dea2f6443387a50d7a0d3c172811f02462a8418b82f70d3e05844368ac11112246c2108257199612b41d08699100a200c4958a790392184a12bc5d301f108de19789310632245c35e832d012e0bcc390823706f624b421a4251895a1a943fc882d0b661aca11bc721126200342888473084208dc3828c0f10ce21b40f68b4d153e095c493854b09a62454017857d0d4a1064298888b04a2247a12bc7050d4612b4233888b0d6a12042f7891f0b820e4426d84950b7e095c0ed433b8a06344219cc4b915ba29c419c833b001a14142d2c7370a1d0a4e05e80e3064a141400640d7852a0a4c06b4567969a2a7c2408baf0d69155639789828a7b020c23980af15dd14ae597800c89131e74089405780ae02d468640e581ca0032041c0830f350e9626a8536868b1484006420d8976034c5f241c587d607120cfc19f0019020e0418b7e812b083404a844c838b184428881c484f701fc377417d8bb6272a08ac5d910e903de350861b0b8a1d0c3db400d966e23bc006817c80e30c2c330403f8b32165c0e481bf0e61003607b8489118600344798b3711de14ac01f890d00e20c6434c89070c2223c435282cb11d609ec1a2811503a2220c47d888b0a72215a1a2c00d11e62cdc4778489118623c416588eb030e0c6434c80db03be0aa41c080fe84f700344798b3711de1224461807111e20b2c475831903fe045406d820f0551045659b88ef001a23cc24488c311e20b2c18c8cd315f10036478800d007e243435e8b3711de14ac35288f90229003659b88ef0a5600fc486807108e614f448788f10d4a0b2416582cd11ea23ac461872104f600340cd85b711f614cc14083a509b60d142aa85308a7b14ac16788f5166e23bc47882cb11d61a64006427b8e42069413d45398ba62b745388b7b176a2d2229bc4dd00b6050439688aa8a5714ac07b44fb81ce014c08c44f9950a2b74636861b195103b607687cc89d71b1443244538a6e30b207bcb4311e901c6478807101ed0d4e394845280e32cdc477811509f613ac27c803f121a01c435b86f50d42171456a81a50a72) (ReplayFast.packedGroup 6 0x18d42dd85e3002a115431482870db20a0c34a841d15a6075c1f084a7036e01744af88b907060cfc116c22d0d86245c16a8954845b095c37e86e110f62a7c35a8bd31661077e0ef80c7080a0a0c000869503ae08865e9831283bf0a0c44a41c1899a11c42ea40c78d2600043488a8302ca088437e80c70c0a08b4572800100922ef42ec8115038e077a063c0011506031c11086fd00921c9434881c105422b941148ae885431c940e080d315c90a2e0e380d316ee0c3c549422996ee2b2408a41df872e05520e0c33505b21b62063c2830d2a031c20b895c818f1a5414180c707ea258a063c6910d2a0a0c15f87250d3e000426182df0c460fe42dd82290b821bf435a885714e20e744e8885f102a2b7442a8aa1015a086434a82830cba0db41cb85ab16e60af424086850d1211ac0af8597018e070c13e40c790aa1e9444489130042070415080c703be0a2c1d442df8d2a0b7a203c2cb12550b7e34882df14e61a4416f8ae50d222ba402480010cba0db437e811510ae29c45bc8335089d0e7627a8505066a1b6216fc001111e25644b189a912ba25a416f869f0dfa101c23c81af066a14141ce4479880e1c9436c84f508f20e7413e429f936e1c142ec84bf053e215c254c7f50d690a7e1cb84bf0c22176456e8a85064e167c2cb829f0d06255c6a982f30a71011e26a804689431bf434f8b6f0bb6185461080ab0f55035620280d4891703941a2848a892f18d429a8456892b1284238c17708e10f5631a8432847b119c11e405580aa038408c41a987aa111a09ac135035111fe09a852c84ef04d413b40f1826a03c20a6c1350a5d01ce09a8072826304d4098400d829a00320a7c14f001905460a8800c83e307c4006418f831e0032070c0e1001906660cc800c863b0c740064335866a0032196c32d0019036606c800c81c7038c00644798a520032094c129001904ae095800c88ef1b6c2ae44718db6156a230c6db0cb1020e378808288af1ba404144538dda020a223c6eb010510ce37780828857153c04144198e42020a1f4c5bd01050d8e1b1808286cb0d94041436186c2020a1afc35f01050f7e2ab808287b316fc041435d86ba020a1eac64f010501fe03f8082879f1c7c04143a18e36020a0a3c2ff028d01e65428078873b12fc23c415d8d5205721c7c7110c79065e3318196871b1aec27143578d560d5a125c70b0495031e06980c681ff03fc13a4389862a25aa1c2c5e10c0d0206040828486ef16e450643758976111a18dc50506350d3635085ae869312a42294341870a1d3a19cc5d70d590c5e26d837685cb1c441c442bd88d21e9a158c61508fd00e600d803885571adc494424789560af20a0c4db055502b631188e2813b07846314065802230e2022c09d008900ee4ba83b113620bcc032803b0ded019634f89b1001a07c412380ad135500ee37a869f0d6e0a5c2888bd9002e219c43689ab15422b0402d803b1366135403284bb11f234544dd85c502822fac0b4828480cb135437a806513760ac426e81410e5e14dc5f58ca504020922158c6b705621512032c4d500b612440fe895100ca0f0201dc05b0dea1a7c35b803b08ce12b426d8a0910a60e444a889ba815b0bcc16688cf052e00341d780e3015a00ec34e40ad8dea2c5c4338aa1062e1e9436d83410d6e0a3417284e70a6a1a7c0b0800d059a233c02d87a3136602b426a849f197622fc65081ef09760f4c4414247848e1bf437d86f506470c8c4de424785e617644d889a711320dcc42b8a7115ba2a1458b89bd06720c8c38c86150a1d06ae4de89b3113226dc4d58467167e12b41cb83b90356091c1e88bf90f8a1b2c65740f7931a261c4c1897312f61c2425b80f68647000402541498c6a301c0414145828a05240338940863703240c18148851318b4041426b86460032115c177022d077e115860283bb1c7404141a399061b3a04dc54b0105021e26c826a80f7026c51e829701be01ec17d82a903a2205c34d8695183e286c19e87110976168428180871a2221b454f838917e61ad44f7872d0b82289c18d8533117203fa043c29700f6307c34a82fb01360c54180800d133a061c380855c80f7037c04d80bd01b6038c0758817001a286c34a81d1147e0cf4043807b062a068a043ca01010e01b204dca3d130e2bac144869b01060f7c50d86ab039e1adc04d81dd017a038c00685110da221b45a68a9f1956222c51383b313dd07764c386ab06da2afc34d8a1b147a0bec08485a113de0f645ac41cf852e307a04dcaeb03460c54180800d133a34f40e881dd0135068e19b81d903be2a3c40b8303133a068c0e7434789aa261c161896903ba039c27d837f05510cf63528986815713dc05542c7859a261a114c4610cf1081611482ee834709d411482c7040a06e202cc4db00b1055e0ab800c80b301640d18118845f0c5c1178cba8653020422d805907ca045c05a83c102090c86516808513190c4e4a9808517e10b8e165898c85b70b2c4c342d98a3a0032160c7050d7a14441f442b7859a25ea15ac3190705088634a8328843b087411087cc84b30b6c46c4233897e29c456e85a4804307243ac400180421c8c17180210002020c34980af046509261d184d3116908ce00086950a7a255a105c0af136d05c634a8b24804300840b2c69516cd054e269854d16d104fe2c3860d0b31))) (q (ReplayFast.packedGroup 6 0x2b7426085d30c220c9c0658596854b1d9c57882a183b207c41038d46850f14ac071810884f714440e6400f8c360e5c0078cdc839b12b435187050c220232045c08b04f506a62e488e68067215c56e8a851529007625f83970bb231c42cf859718a600742c480330e661e040e6416d84ce0d9404740d586c606a2011c45901aa008c0b6427b88560c5a12fc38306c20be205cc0b9171e15ea0d5c34509ae03940d5421388a610ac17c41cf86ba111a03dcaeb039e2c744db825f147a084c03d8857150a09ec04b8d0f065901ee2048b1d136e0b1c470833d0426097c51e82e513de1c1425d86b517e63024495807b068e0e9203dc25f147a084c25d8503163a26dc16388e100f60cb43828097181e21c440a821510da2d3443381ed0f460c644ce89ef130e0cf45138293054a0566146805b110622c41bf81ef02b2044407986b305760d2c4e442138426215c15089868427084c16388e1050e03ac50d8511017a097c51e8705163a26dc5388a85064a303c51382bf82a60be2150c2c711c20a1c0758a1b04be28f458e89b7067a222c4f782cb125601ec04b8213058e238414380eb1436144405e825f147a1c14607886d169a0c945138b1d076626da143cb1d136e0b1c47081a504be28f4382833d04f6025c18c899d0f6a21b454f8987059624ac08489ef1116102213dc98704be0b1c4708b1d136e01ec203421384be0b1c4708b1d136e0cb403d8212804f027c0134279834a136c244855884bf2c7412f89b684e70f3c196819900260e0a12fc2830425095e1e78433085610d211ac6b70e8212c440683568463172c31d8bf317861142116c8d30252023a110c28100a5084e16d892a83cf0694394802e83af22c4215845282ef28b425681a503ce084426d805b081a03cc08286b302ee0edc2bd857d07c610ec379841909ba18ec32581d684231a944c6420b89a610ac24e420781c60aa20a5c14b0105080e4c6830112e507ae04480dd0785009603f83cf088d002600482070049079e2e981d7947e1a645df41af835e2cca0d5c1ab091506be34d80ae835700b40ab419d833a17b207bc67d0cfe012437283971915037604d845681b7026c265402b85c624c2011c67101b600ac000842300460a0c0eb40db8002108c015802303fa1a6413c40238056008c1418d46818f028c0db87090e8e26dc69789aa81470da44de405386c20d7c047402380560a0c015862103ce028c30284f50002048c01181dd0d4e2cfc34d81ae8047188412f81230846014c01581e70806028c30284f500020674063843b0ada117c2b880dd0802036c34d849f02262c34451802304d61abc0508b3f035e06ac16480f6835f028405781af135503760e880dd0d360aa422b80af041600ec4de41b996662bba06ec69b161a038a063c02b033a014c2ff86210c0a000414280dd0ad6031c22b40dd805e05dc089811701ba084410981b90801079e1418d47033a136c02d8109083e25420efc69b024505e647382cd1319014e01582830c42100c01584230c0a00046a3805302f215d42b5857309ae031c2198b0d050a03840ba811082f3096400085f702f206760c9828482f3014c27d811901d20672051c675014600ac30281790cee077a06ec0db01ba06720efc001050609c414282590bee0e8c063802f02ee1534206811707860dda063c2590bee1a7c27a84a703be135c26d80a1041602bc06389bd1356176404641df9a92135c0ce417988ae111c0bc828483af067459986b08147188401584230506028c00085150d3206720e0c6b70dea32720dbc7a90d6906be06382cf06e626f442b86b71a090676599827a818f0b3c247402b988e1d9c59287290846000400a84350cee031c26b802b161905be34d86e4818f069401784ed02ee210458640ad8d3e1bd435b8cca811b01e458d407d8bb613e442b8bee802b0cb42748273002a10d2039c02911950176014819c8057000413e869903d500a6165807c80470aa4006802b00e900560bc831701c6017c154400b8e4a002c03f844700270d8421a400b8e4a031c202808d065e004c4bf800b0506000400a864705c1002e21a800b0046031c0eb85530949004e3398012804705dc0b74013811a1b5c348808d065e031c202800105061a4c00982210052311c26a82e0802b134460c4013818e101404681af066a002c14382830d260dfc2f1808f065e000411082e1002601cc640801507ca1354623401587b601746a5810301e2044a009c3a70852008c1f0400b84e6000406381df0a360704293808d035e0c7c00a8231015a20cc0058013010a212200ac001018e077c28d8527011a0cbc2028015050616ec05681b704420f120efcb1f018e075c0008405011a0cd41e081e709aa0cbc0ef88c883cf2964569847e83bf02341978cf883af0234197859b00020234197808500020b844a9820915ed02361418695018e02341e082e10001023606384050112178c0eb88b90c6a1a5404683f70e4a1a44349800108260e0c1418673067e00a4253822c83af031c202808903ae023434982830bc60fdc3488405040600241da828700ba19cc1f0402987ba00a41f2408d83be031c3928691080a095c1508645050e0a0c34a827d04e610d40f381b9046a102c0468382854310140db85b5015a25fc00a4257818e101404480c7080a002439286910002) (q (ReplayFast.packedGroup 6 0x140c038886710da07b454f82c901ae17141ff40d792f62a7c5a68503097601fc06b85ad1306157c2ca823c81af01fc2dc8b4d13a22b040718297020e0a646a7839f0b2225ec2d68983179a2c142338325041e25cc64280d70345083e13582a9041e34ca0edcd4500061d9c101801100f6064c578858101c61fd44de87070c3612ec281808d0b8217142ec807f135616b44d9897508ce076c36a886710da07b45a6823d0b22264c4c883af05523284107c08902560edc3b980ba83b701fc07182f30552083c0ed42478d6a050c5b642038406091c12ac2c906b5091e1018d4483cf01240f342038006064c03d876704060b4c0c682238d360da405084bb05a606342e987110c2a0c2c0198503176e0b24046819713061a84102c3910e5e25ea101c07b137a1fd403c80a102da079e2e987110c2a0c140e381250d7d064e0f3808b0325007653884bb072e0af456e89850a0200720fbca5f0e6103d60fb80f50775079e69a819282b7056c29f8b5483af0e6c4c24195888a326424b8666832706541b48192832b1d9c0ca825a834f1c3c285830d0da9065e36a8cef10da1a0c5cc41958326000c3b3807b1a8e0b4c58a81d90b020b242e9850b0c220c34688886d153e157c4c184bb006e18cc3898a6b08760f0402d84dd09aa0f920c9c00300f61d9c5e589bd04b601e625d85030fea1c1c2e986110d6a0dd442b807912ad027e25c8a7e804f1f6c19c40038006009c20c81d70006009c1bd828100a6027a0b8c3d9088d009e0b88026813f106404f844680cb01ec2e98064830b0a0c0084027830a009c001805f916210ac02f4185804e0884001417f856e235208dcaff12a903de0d384d700ad02961618a731302066c4b9409f87060654450405f8832114a013c02700be310a04dc10700b9017e16e8027813e263404f88cb013e245400180a5013e01ec2ed811b004e017c16a8419131603dc21a8257085619cc0f3405f8386176c30d841905aa1c142c68843088619a421d86350866026c3828315034a10644a9898301ee017c13d8583190a04cc28f84b502fd009e0528003013e106416a802712a5046e03d80a50386186c04f800308320cfc1ae820312e632144498977164a009c009898b0e0a0fec410868b0b0e162403380691282089a07bc4a709ae136c372800f12f5029604f88cb000603dc592409f8bf2046c3528003083201ec16588c5034a2c94013805f003e0c5448b83830d7a0d840298435014a027c2108853094e00bc08b80b5013604120bfc3e9088d046e0018b250a0e03de04b8419034a097a06ac42b07a902ce18c82e880bf0d7415a4027865a067c07182a904f20e0c195805f004e227a001c0b316661a6c001408b85a60b2460540038166000c1698c0b059202ca001cd470006028405187670116026c059807b0066035400881dd14d609c418b40d580f602cc019876701162ccc269809b14d6016c14380d50d4203da019c7090616186c2ec8397006619f44b8851881ef144403d85850616186c38685c3181e2e54433887310da21bc41487ad15821f6c2cb8cc9073618d40cb8083076e0cfc2d88379030a05fc47e408b814602cc3b3807b01ee00440ee808b179a29ac019c7090bb20e5c019837281ef2f34169818d04aa14ac071810914d61c240cd8643059225cc0dd826b0551037662f86d2816f317c03840039a8e01ec3b380b30146099c050870901ba077400885d30c22091c18685110daa21b45a68ac105a20b24449850f12f6000c35082ac8007091c18687090c22144436a886d153e0b245a68ac10ba60b44449850f12f621bc3ed82090d6a2ccc16980d50b0a2acc2cb839f08ea02dc4b98c8503460a5400140b78136134c24f81930236088c1d18249066e054c2bd80b7040a212206ec25b0e1202842e9861101ba12fc123830d0a2203dc00b40dd859203744bd42ad81aa08da133cb2104ce0282144c5d30c2206da133c0a3048e2ccc12a825b83fa004212ac5d304f61672123cb3303b307640f8820682170c54260810b0a2219fc0db40b38166351a0c9c09b0876116c33386350512020a0b6c69b12ad031e072899a8167048c34d82a501421d9c0c9807b018e1bcc0ee8011053e25d44d585d30c361fd44d388990586255c1438511062a050436a808d1366219c436886f013620a456087db01aa16146718597037e07241c8839b08ea11f44c9899102360e8c36080b282370d8c12d80828167016c26d83a3011e103404883ef01e60edc17685b1055a068c35d88fd0f9a046c05940c781421d9c03d89750586255c063828701ba26cc0a089bb0117022c14241418ba609ea06ec09b0282099c04d80dd02da114a06ac4db09ba0e941e0864d09f6082c45040c78142064c03d89ab0bb212fc063800f8a220c541c48685001d031e05089ab053e26ec4ba807b0326186c3b380c713660f0c06a85b900fe022206ac255048d031e4ba82c312ae038c29580a113560a7c4dd84bf00f617640c9861b0d921d9c3fa809b09a622d42be80d509ea0bd406342678136037422982670c020d9c0ba840c858f215c5388add0a1d064e0c982a59a6a26f20c9cbc903262b2c3b3419380f61d9c05082a515e2144414f85d3039a26ac4d980c90326233a064c7050ba6184428880c90982023433d867f17361b32134c9b3032709a40c986c08197) (ReplayFast.packedGroup 6 0x3c00180f5084206240ba85c51176239c4ee803900662ada0c4c00300f6003c0108047012203d42108615031201bc03d85c50006108438886a1031f0b342c980b78a0602da0c4c29711ce060e166877881eb1a842e283cf01ea060c2638071131a0b340c1c3cf01ea1a842e288e702eb01c40a3c69b139903d662280d7865a0a044588053031e0e0a048c695008f3524010c07b001e000c07a8047012200840e184310986027c0628a49079e060c139409f8e221732010c6a100f61714048800f008e000c01084210c2a1c4404f84c305ca035c42b81bb15ba2d2c0ba811f865a081a04fc00300421084388807b0c2a024402380f5013e047c24c409f801e000c03d832d040e06ec06b84bb0931008600786a100f61714048804701ea000c1e78273086e027c2618071117627744c689a300422ada04fc19313e9024634a804680d30b2c474401380260cca023c0f5001e000c03d86a1008e01a430a809112ba0e644b7406980d2070c04f895d12de130c062c61b0e0e035a04fc2d500d31a842e284210506247c48989310986071c30d87070622091a023c6a100f6171407a8003008e1854048871112ba0454222885d0fb619ba023cb67001e0db404f839280430a3417f84c30d4217142c28505072e01a4023861d0c1a051c06280d100421f3410e8b0903e606cc413409f80f6000c00780f5023229d404f82c302d71a4c4c0411981462c9204fc1c70a0a0a2c346809e81eb003c001807b023205ac30a80f515be2b04165886d0d2a01bc687898c81eb000c0b586a100f6170c08c80f5031224c40d181a100e1068e07a8119003e000c0b5871100f6185410381bb01ae068625d85a882d70464007800300f605ac0d08695034629240d3c61b062a1c1c2858ceb199d068e1e78183886e0b2c4c6818312e50686350807b0b8a03d408c816b001e000c21083cf031224c40c9c07109760dc20c4c6950231060e17f850b100105ae00782730095046659280f5879201ec0078003041203d408784210b861a8408c8695023e05ac0bac071156905ae08c869b000612cc253807b001e03d4104810f0842046434a83c9023e04cc50b816b06fa003a08fc7110d42170c30a85850a0a12ec5f980d700e2215442b885f037e072445d89dd131a07b44148a71130a20540fa83eb0736085439a87bb0e761a040ad853b077617d208cc07b00060824087842101221c4435085c30c2a003c07a8585111e25644a9811912de0c54687807110ce21b425384bb09662b044b28ce1037e072408f816b801e016c0b588b10702349a0b5c00f08a60f7c458411f867e0d7408d828d13260e34113811f03c904f60d08056823301ec0018209021e1084048800f01ea0e84002811b12a60a3408c813b8d26258a08cc09112b2223c38886a10b8618542c2850509762fcc06b885510ae2a7c0df81c9105229c44c283fd00ee0fac1cd8d170f99043e141800e81eb016c10481990506108430a80a30e22031c07a832d01c6081c08c81bb094e035a07ac09112de258c0488959111e1c443508615097623e45f986bb10ba1f6c1ac838e817f0c4419d40a383320e8419a8221070501e64ab803f8d2a26f2019c58519ea0e5c3f987ef0eea29dc5848597047608e418d400f8006003c01f89ab098601ec2ec803303261fd403882a480d311a427f86c70d1d011e1cb85050b0a2d2c645881d104e2094560868508d211ac3d28799150e2ddc0688047043a0b9c09d8242808f01a421e8414807f003c01981930ece000c03d80470e22174c01f80a3137a343c4368a9f0abe26cc03c88cf098e12a203cc079010e0282051cd47007e174c388861501461a4c05040a38fea141425d86b510ae29c44c283910e5e26cc4348d3680a3166407d8a5d071500fe0488957014626f403c858080731a842c285d30e221854263818317e6035c42a886110ae217c42e81bf039220a43a58a7115ba20543ed859714be2d6c09e803f00a200e405f87b1021e1ebc3c282cd01e904f603b84bc814734dc048c7110c2a071c046c12501ad01c630d83150e0e142c0db40479a8e1d9c00885f3079201ec00789a70066064c001805b0fea011c051807f0b5a09c440c89b312ea2fac25986950d3626f4050861b062a1c1c28586d508ce0234433887310da21c40f68799169a2054192823d17da0e442c8859501f615a42b28349087614d41f08083076e01c4359808f055e02440d186b90fa103ee09e82448147003c02387f50066064c001807b0b8a028c34d89bd0142186c383850b016f12ec04640a38d2a011a045c05b09aa045c0818284808f2bc4007cb330b0201ec001819300662ccc0238695097629ac05185d9001d011e12a80471666064c3b3800300f6022c11140479a8e01ec0018767032600cc59986950d360284023861b0145011e02d81070d2a00442f987150612062428284bb008e01fc2d68bcd0592028c44989771306069c319846710ce21cc4368871087602dc2b381ed0f322d3440a839b073e0edc655834902b61acc0db83eb01f616543b4823f0e6a087c3ad40478976171435086b510ae217c4c28815072215a421d804681af17143508b8a80e305d40b58110808f0f9c02383e0806700cc34a8af1011600ce6a3803306d2076a019c76700f6000c0c982030022076c59985810616186c38a84bb0066)))) (q (q (ReplayFast.packedGroup 6 0x160403d85c500061a7c23980af135632cc1b9402b806e01ec000861b001e000c14384db00b60c544a88b17072225c2000c04b0006003c00081af06460a0c015400f809600dc00785e90d3622ba007c00f0102026a007c03b001e141425d80030dfa1a7c03d806f00fa2f3c03d800f00de0c54001826310ce2a8434f84bb00e217041e985050d6e1d2437e807d007611cc1418551123e135435b865481030a0c01d406f807600dc1418695005500ee0018473015e003c28284bb0dfa1a7c03d89a7113201bc4d58081137a0c5403e825902c60f4c48c85f713661cbc01d80310749020634a803680df141408a823310ad00ee02d84d5011605a40408134801f00dc34d8037001e00ec141832d06da00e4492403b801e160401b400f8006003c35b807b0c361bf434f803708e62b5419880af0b8217142ec886700760cb4130800f00f6186c00186b70d3e2b542e085c50bb21bf4198886710e2205455084bb0a0601f403788c51112247c0ae85eb124d01be00186fd00f6003c30d86b7006e1a7c56a85c10b8a17641988867050600ee0018473015e1adc37e83b1135601bc01d82a9194213944d9872d1a8d00ee0018473015e00ec03d406f81c6351a007c06f000606bc007803700de1a54165809080df000c0d7803f006f2c9401b82d508422c7c0914047813e25b201bc003035e0ae2019c5010c3a075a007c98d066a1492005c003035e2bba001c00305ba000c007800b04ea310a001c00f001600cc03d803700061c1c0378047012e2344440826d01462fbc42b8a7115ba2a1413e88e501da164a051c147012f176c28580970026012c30880f901461c1c05b867b0cfe1b344368b4d1582120c5da8d4e81f312ec051c2cb0259004e1e78012808f00dc001800b006601ec007804700ca108407c861104ea028a07cc69b014d011e04b83cf04ea011a037c0f9001e00cc165806e81f3000c01b800b00661c1c14b800f00f609f403284210c2203bc05b86a511d103be07c88c511b603bc17d40f983b216a2076c50b0bb61c1c25d81c481d709f421040e780921c1c0928288814f09d4492405184ea244a01bc0330d2a0b8c01986951262002c13a800e8067002c007802184ea2c92005c00f000601ec010800b052e00dc0288033059623a438885d70c2a070c18a850b1a1e029c5ca846f10e621b421f8799158208fc12283f3182a167c1268067016e0a9a019c03700660b8a06bc36106be2a340828110814f1c1c2ed861b0386130c0a183150a16327c2ee40518096003c010843506c2009201bc003001e002c03d8037006624c430d805100ca16a4051c70701f202da028c01f079e245416680478026231201bc003021e1084388807b0066043c210861500ca011c010800b000600dc0bc83151a1e21b44388a9f102a014405180a7119613144bd40a78d4a0b3417288d48147157c10b88cb1306260426387e719450146085826d016d00de023800f0042002c03d80330006043c21080650c2a014418a850b1a1e21b454f855f006e028c34d898113d21a9443a40a3814e028c50b84d50167016c4ea40a781d6039c1d28a16806f12ec01b80b7032e1a941028bcc80a3014455b40a38302266a028c98d0422277445d86150a0a12ec35a885510c2215c42f87a303da1e645388add0466261440a83eb13ea0e441cf839b042a1cbc5168293064a01441ae80b306320bac15484f103a2052a028c9f511762b6c4d18051037605641544047801e002c03d8033052e000c06b86f3079e10840328615008e23a4352818f07d9011e03d800f0016035c1e784210c2a0194379832d00660a5c001820711d206ec3528047016e028c07686b510ae2b74542859f027e16646a785770d36162421788a518de029c1ca40ed89861262051c07b0006002c007829711d21a9406b86f3079e019405b8199018e03fc6374047801e002c1968207033200cc07f8b0680671a54005cb671a92000c0238913001625bc383807b0c36028c18a850b0daa21b454f8021001e030c11b806500e221d42af84bb12ba259404389628017028c0238021001e000c03d800b00ca3524005896d0e22185407d82370d6a2154430885710be21743cc88150fb6225c07d83a1000a046c11b8953001625b4388861512ba03b44b184d9006503b64ae8add14e207b417f828d12b2223c28283eb130a0e441cf839b0e5e2594233832509d601440df80ec81f7129c25d84c312c600cc4ae40a396ce000c02380a312de003c489810f12da01946a480f58e0e066411b80fb01ea1ad207dc4bb0986258c063895c81eb215c54287b512aa0c74067c26f018b0a0411640a3808e003c05182dd02322322051c91301463522061c3cf00fe073c13b80131a91011e16a804700f6071c024800f0006049404f8065084218543888143177e0c44429409f85062c92048c2831261011e0238021001e002c1d082d5061e019403d81c70092000c21086150e22049416186b51126218442b885f10ba1b743cc8add102a1f6c06980cf01860ac42cc858901f606540fb40479a92046400740338742016c043813d00a605c422988b90456023a010c00f000601ec0108047012200cc04f81a705c5027e0e1829701ea027c06284c70976094a04fc8e71492131c04f40f5865a0db432e803985961492019c6a100f6171404880470042) (q (ReplayFast.packedGroup 6 0x176011891509b6001403d80010c2a000c00a8917093614d459540578046000c000865d00f618540328005001e00c40d2805d13d201bc17983150602081c06f80e3132a07440c387ff0256054405d88d30ae6040402b406f834a017400180050d6e1a7c000807b10a612b44f5806b82a622c202ec005050e016c26d8315016a13ec01984dd11560744036403380f6000c0028343000100c635b86c90d3e2b5423b8132801f008c53a8031001e2c92018c0311649003e01984d7034a000c00286b700021bec32e806500f6185402d800f021202d418a80e91aa600bc43684dd158222ac0ff8883172e06ec21d881f02cd00ce00180050d6e000432e80650d3e01ec019807110a6003c188895c8067000c00286b700f6000430a84b314ea003c18a8d0f0a161584073808712c900c6573802300f6000430a80030d3e197403280050d6e01740d286fb0062070435a88530a22215418881ed12ba00cc26d805b081a015426e803d01e62b643a289648063008c03d80010c2a000c34f865d00ca001435b805d034a1bec25384ad14ea016c084840d00d61374037803100aa0f9c21d8315172d01be0118003000a29d403d80010c2a1a7c32e80650d6e01740d284ad081a01ac26e805b094e2b641d28b3d17e101ae001800500f626e414e896480bb2b5457340238046077c002800100060284057829e8047008c6a340338006001400080278df608c2011c1230d36247409180230006001435b80010df61a7c03d80a1015e26ac26d8287062a05046a989b310ce00bc55089f08047000c00286b70d92000432e80650d3e01ec30a8ad503ce16040c64017822a1114013885c800b00140198178800b008c00b80050002000c37d865d00ca1a7c03d8615006622ec4ee8ab5009b00ec02681bb023d00fe00080030df61974032803f00f5016642e87db10ae2b7442a88290002000c37d865d00ca01ec30a83ca809b0b1c1b94017802e0014022c69505c5005e0268023008a0014019893113ea01645108017034a17b202cc03313ea24c401180450006000437d865d00ca1a7c03d80170c2a069426d805b021202d405e83b3145a12b435a885510ae21740f68a7115ba1f6c2428325072213d40bb4045808a0b2c4c682cb112625dc035816a808b0114026c033131901160118033126227d41f680050006021451680010cba11dc01e818700ba268a01fc63f192500ce34a80048047000c00281af007d00160028023085a0014011896f000606bc4ab888f12b200cc09d87270792000400186fb0cba019434f807b0c2a12fc1b9839710ae26145388add09ea121428780bd066a067c0ab8151008a15fc0b988b08067223c4ac813b0002000c32e8065088a01ec30a86fb0d3e045442e87db0cce18e419c8b5b10be1f2c42b8add14e2130c01d80ab00660e5c63881bf039215e43e683d70ea203040264023858601ec00080030df61a7c0e38643026d001603b8bc100ee00140378962802f0b340d4400580ee254c03b8003035e25bc02c8d491226255c393895d12b2000400186fb0cba019434f805b09b60694002811712aa03cc1a7801709ba00f419489650872119c25682f30d6a008c42a407785aa0b0c09b8059058625ec03d800100061bec32e80650d3e185409c8915131a01dc5a084dd0e4e11cc0e384db034a016c0028329081a042405a828f087202f419a86dd01e21ad401884ad0aa901de03d800100061bec54c405996ce0162035c00100f6070c00186fb0cba019434f8615097602ac5f7885510c2215c42f885d15421e6456e8033102a1f6c25081bd0522167c1f8838516b60ce41cf87950c7e2aa44e282250d0201aa02cc05912f601644a98137168201ec000865d00ca071c30a80030d3e1bec25d86b510ae2b74158839105a221540f6808d112602ac30987bb077a294c039c55512290166540800b00b21994161806f8d2625ba02ec003000218ec37d865d00ca1a7c03d86150d860d3c5b540598006021400086fb0cba019434f807b0c2a12ec35a885715ba0b44161891312ca0efc6a4803d8e5e13541d280310165002e00181af0016255a00bc07b0002000c1a783ab007a005a01bc6350c9900be0018001068601ea015c7a3154208ba011c6ab0f461e940f68cbb06d60bdc249821b1311005e03d80010b86161414680030d861aac30a89e307561e5c43c887d03e61f4c3ec8076802b136c196819f01c6015402c82a903d206d44af400f8332031a000c04b001e0004083828300b9003e12c800180de01cc037800f00561ca41b68037052e10dc00a802302de01ec00080030dea0c5458b886d153e2b0443987990eea219c55087a50d3e186c0078511002e22744e08995123e070c2ed8bef13860a440de859f17560e6c23e816106a2049c0a2402380f6000400186f5001e00dc037802b0e52005418a8b1710ce2a840d2869f0d6e136c22c8353005e13d429a8b870dbe0cfc31a84e90046304c00f406f850600ae01585f680770e5c0aa837280571d9c01b802b0b02000400186f50d3e1adc03d861b006e11cc05789ab0bb212fc1c4839706e6215c56e8a850b3e2d640dd82f3040d00ae01b802b0006000435b807b0c36003c143819d09b6124402d8315014202bc1e089510a2226cc1c884ad08ce0372015c767000601ec2e2858500021bd430d80370056) (ReplayFast.packedGroup 6 0x14144e880ab00560fac42a88290002111411480190b5603442c2863b035a0d32018c017000200c201cc60b11cd00be34a888e805b059400b82e2805701ec2e9801d05aa002c00186fd0d3e12ec35a88551542141442f881510ae29c40698ba102be121c1c884830d12195c4348b79041a08544e883eb15ba20a40158aa903961b841278355119601cc4bd401d802e000c23980af005a00bc03c401980061a7c03d800b09761bf42e986b510be1f2c42b8001072e007400c83d0805f0004016802f00361a5402840378006002c042869f00f612ec37e85d30d6a0efc019c91312ca00f44ae402f800611cc057802d059623a44ba402d852e00a40dc402b8586224a014c297005d006e00b800308e602bc00089bd131a09d42fc4017802e30cc00d4017803608240018473015e005c1d8401b80061adc239800b00f6005434f88f8802f002c28180030df21adc03d869f097623e42ed8ccb0036005c181804b16ce10dc65b401b8006002c3648477000209f200bc00b00061be434f807b09761adc28185db19960bcc47c8473015e00e2005c01b002e22a400d80170142002c000802901de2b9a014c01b11be005e00b82c5002e002c0154017802e000c00d80af15e2000401080178006005c00d80af1232002c00082a0802f0004075800300661bd4005819f000207c434f807b0ba6184400b81d901c6081c48d888903aa013448f84db02260404451892702a213d40e640178016000414b88e904ea00a2005c00b0036005c454400b8016000400d80a7002f005c0168c32802f002c0168037002e231201bc03b0016000401b807b019203aa01dc037005a06a416681b0806f3524016c00b00f60004016827d0096019401d803f04f60b2c01b8982807f00ec022802c807700b4005800104fa012c032807b006609ec00b8927006f000415f403380021a54018c275126100b65b3802c805f0004010402d80160004011c051058609d448a400b858a006c00180af0002246400581fd0841002e6a3801b014201ec00180af0002002c14b8079053e050413489aa8037006c00fc2091701006e00d801f0d36244a00fcbd30037077c00bc00104e90056210800104fa000c21080af123200040fe400f892a126a002c003015e001400789310d2a244a007c0011595001614b8b250002000c0578aca8003000c03d80010d3e1bec002800f03860b5400f8bef02fa215c18a8add02ce0e4400a8473002e00b412984d70915005e00a847300061a7c03d800f00021bec00f8bef10ba1f6c01f800500fa070c32e806510ae2b742088167052218540de82d110c21e4409082cb002e092c1a0875b00361e1c627401580f6003c0e1800100061bec32e80650d3e1854011802d11b600ec00a402d85ba003a00ac0230006000432e807b0c2a0194002801500621a7c00786fb003e2fbc42e87db007e110c03e81c310ae2b7420881bd05a221843c8812111b613f416586130f0e1f7c0fd80948047000c000865d00f618540328005002a00c434f800f0df6007c5f7885d0fb600fc03e81c310ae2b742088291037a0b44430879910aa2a840be8301062a0bcc27a80e30a5605440ab806104820864112879507e2137c27e84e1014226645c3812b02520cfc178401f802a1a6c00782dd003e30c4007401f8006000432e807b0c2a019400280150062003c0e186b70df6041c00f83150046354c633886d079a2b042b7401f803e003c015c2d500d1008e03d800100061bec00781210386001435b865d00ca185418a858d059620846338c75154e1e3c207809300ce162431f844d0fc21d443c4804e803f0b14007401596ce003e001800500021bec32e80650d3e01ec30a8023001e005400f802b038216a401586b510ae222448d8397009a13f428680cb118900ae25f85a8803f005434d80150046003c00180050d6e000437d865d00ca1a7c03d86150062007c03181c10d6a214c27a885705e60c5429c819f1332260449080e3023e00ac0a8401f8046005400784c9097e12dc50b80030002197403d861500ca0014018806b11b500565928003000a1adc000869f00f6005400f885305e60c546a4800f0792008c00280030d3e01ec000861503320e640d5401f9a92003c26184a7002a0f2401180050002197400f8315004601ec00180050d6e00046a988730f421974032800f098612dc37d802d12a6260c45e868b19da02f41378248805b003c25b82c312ca008c261806a803f06941a280e5091606ac44d844b005a342c18e80b9029d00560078003000a1adc00086fb0cba019434f807b0c2a00540e086b510a6215442b885d00b20c443d18a7115ba2a143ed888f12b2258c5bd8c710c2e00fc1cb84fd037e07246a88c5312a61f34337868b0eb602a422487870f0607e415d4015897e2b9a007c0150d36008c0078015188a007c484402b825631ba00fc17f052e001400f831511d20b34002801f05e60c5418080cf1199007e00180050d6e000434f807b10a6237401984dd006e01ba00acd49001f003c34d8023001e0014000865d00ca01ec30a80030062015c48f8925003e0c541808015122d007e26d801f0006001435b80010df61a7c03d8d5310a6219c2568927122a00bc39683c100ba01bc31a83c703de09740a9802b0936245c2a3813105dd01be03d8003000a000432e80650fe1))) (q (q (ReplayFast.packedGroup 6 0x22c402980d508a1002e0058b24802b0004006802300261084382819f164a0b0c20688b10462040c23d401386da00141a9828319f9003e00d8007001a00845df8b6700021c1c28184bb0d422c9404f84210b9618640db831101e900360028ae6800f006c6a44001803e0002001c0b501e1000600d8b250006001c5df8005046e35240dc82c30506260413a801101a614443828c0f10da2d3454f8cab1116260c000897a80072c940078007000a258c4b7851112a608dc001801312ba003425f80110e0a177c44582c110ae25545428c0f00ae0e1a009c96f12a6001c1c3800512c61444001836d050600443828d4904ea004c5a78c0e801f2c94003896f000a02bc4ab86f512c614444a982370006003c18a8bd910da2d3454f82cd1192004c02c895c8027255c0d28209000a258c1e481090a2600ca007c005015e09d44ab4007800e2c92006c03f0019001e0038122801b01fc0ee81ea800f000c00680070412001411b800b0506004413a800f014a2efa007c96312de00540cd895c801b0034003800f002e2efc13a80050506004c0084017846e00144b1896f12ba255413a819b0309003e0018007000a09d46a482830022003c5df80138df608dc35b83110c321b3c4368a9f15ca222c539400f8506004437d8275033e08dc002896312a625bc4ae84bf0c32177c44581c110ba13d427e850d0fb60dbc00783c300260364070883b03fe012a009c31d02a204a4458400f800a258c4ae888b10ae2a1442a8aa1111e256424683590dea2aa411a83550555001e0038122801b06e4002811c800f000c6a4819f009e136c02d80b500aa22ac018806c8007006c091801b003e2c9400282370006013c0038981131a254c09285030e0e352413a8311001a260c007897b0786004a007c4670e0e00a445c827506da0334281804f00b60a0c00880250c32219c436829b03da2d34151823d064a0e4405e811101e6228c359814f076e02641f0841b08c900364a98d4904ea0c4411b8001006e25ea003c04f000a08dc0018bbf19f23524161870712c612ec281800f12ca001c1798275001a0f0c4ae8013811201fc00c400d84ea00144b18503097600a445c8707009e016c00980c30022303c30c886710da21bc0f68b4d0fb60032009c05b07920bcc002896308ce140c01488b9009e0db418e89550d7a03f45fd886710da21bc43880bd03da2d343ed8815022208f40ad80f307221acc1db83bd01120f843e0863500fe10ec3be8011060e062c30c866a800f003c0018d4905862efc11b8013002209d430c800707322572003c0130022013c01488b904ea18644b2800512c6140c25d8707046e016c01e87f71086001c39f886d169a003611e8325072202f408880f30d660edc044810d07c1001e0278707005222e40028963097600f43fb805b04ea004c006800701c200bc01d802d056600d406b8083084e005a006c05b0026004445c82750c3225942818707046e00345a6886d0daa031401c400d897608f41928391017a044407988a30d66054400683b7084a026403a403d80b6004c00882750c32140c5428cc70daa02f401c811106ba228c175400f977e001416189630a0612ec3838d49041208dc001848d0066003c1798275006f0a0c00cc019002100ae30c81b6801f08242468033000200144b1801300220b9442b885f10ba2a1440a87db001e09d2014c3d90099009630c80be801f12ec4b7895d0a0603f44aa835d004a004430c85df088a199c0a485628007007c001801b0245000e00d80050042010401e869f091a000c3028b251a922efc10480010d6e003c0088029009229ca014c00512c600cc2ef8ad4801f00ac01b81e28007008401e869f000a35240078b25177e000c592804f177e00f46a4800f00421bf4002804514e60b0c09283111302140c4cb80ad10da177c5a6805d01a611b456881bb072200a202ec36d088101165df8b25007a3524007802112ba00144b1869f008a01664458184808b1adc37e8857150a0cc430c8184801f13541e0800e807b35240028021007a0106251866d06420c440b18b3c807b100c34f8005007a01045928bbf0007000c1618a73130225cc0cd8be68007258c4a98959111e25544ae8503000501060028b2500820534277831d0502234a020c8b1138e06440818553025e05ea01ec4d5008a19341e080410bca09940818461151a00f4047404d8402013202bc41906ba084a024c0490731000617e80008007000c058404f8b6e0002026c80b0001012e3288000808b133c00040418bce000201fc041000100f622e800080770274000403998d2000201bc621000100c60e98000805f0784000402d875a0002015c627000100a62d18000803f1a44000401d8be2000200dc6990001006630c85df036d005e1f4827e802b244c4aa800b86ba017a002c6970001000e2c78001800206bc0014001800a00044c08001058600144b18695000a1b94001800b08ee197416580148003000414b81b9005200060b6801f0d3600040284005803611cc00c801702ca001200cc01d0032005c0c1401d85ae00660158017007200ac00b800308e602bc03c802d005600c4017802b005a00c4001869f00f6002c25d86fd0ba61ad442b8a71003a14144e880170ef2021400c8695006d006600584bb00061a7c03d86fd0ba61ad442b8a71003a) (ReplayFast.packedGroup 3 0x9c0004005897e0012005c1851225002600f8007001a2c9400086a1001209d40058bbe801b001c4b78b2500021a84001895d04ea002e30c83988013000c5394007830a2c92002c00512c5000e00f801b000e00340d2800b000a000426d8b25003a016c08480090005003600d8bbf00362c9400087070d42002c2858275062a0a0c008800f09760032007c0010b9600aa005c01b177e001c007800b00260b544744013801e001c165800b8002004c21080230c32172c26d819f06da003400588e9122a0c4406688b1192210ac20c857c80170004011801308421c142e580150832002c59282c312aa1ed443787db0502)) (q (ReplayFast.packedGroup 2 0x10ac21984630c6a129c31b8450801f011c592895304ea0884000865d000625742e781a50832010c14088b10856082c219846312ca18d426b83b908a2258c12888448017036c07b400596ce001400380210016003600f8bbe8017000437d85cb0c761adc30c831114290016005800312ba007c4b78051000a) (ReplayFast.packedGroup 1 0x6c5998af1003600340048d49000a003c0038b2500021a84001804304ea00441ae805300160292008c0010e0a172c32e81a508321a8400182811162))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2468274 : (runProg 6 (evenMask 217) (s2468274,get4 s2468274 0) p2468274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h60 h88 h91 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2468274 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z950,Z4119,Z950,Z950⟩,(R u101 Z1899 101),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z320 71),Z3895,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u88 Z1225 88),(R Z2138 u58 58),(R u57 Z2922 57)⟩,⟨⟨Z523,Z3971,Z523,Z523⟩,Z1509,Z2340,Z3272⟩,⟨⟨Z762,(R Z4041 u91 91),Z762,Z762⟩,(R u88 Z1652 88),Z2486,Z3488⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3778,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1032,Z4138,Z1032,Z1032⟩,(R u101 Z1938 101),Z2780⟩,⟨⟨(R u88 (R u71 Z368 71) 88),Z3919,(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,Z1305,(R (R Z2220 u105 105) u123 123),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z606,Z3988,Z606,Z606⟩,Z1531,Z2368,Z3300⟩,⟨⟨Z801,Z4061,Z801,Z801⟩,Z1734,(R u122 Z2581 122),Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3826,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1099 u24 24),Z4157,(R Z1099 u24 24),(R Z1099 u24 24)⟩,Z2026,Z2829⟩,⟨⟨Z444,Z3938,Z444,Z444⟩,(R u28 Z1397 28),(R u60 Z2239 60),(R u57 Z3117 57)⟩,⟨⟨Z668,Z4006,Z668,Z668⟩,Z1554,Z2392,Z3328⟩,⟨⟨Z873,Z4079,Z873,Z873⟩,Z1799,Z2647,Z3651⟩⟩,⟨⟨⟨Z247,Z3864,Z247,Z247⟩,(R u71 Z1171 71),Z2059,Z2862⟩,⟨⟨Z477,Z3954,Z477,Z477⟩,Z1461,(R u37 Z2278 37),Z3233⟩,⟨⟨(R u7 Z720 7),Z4024,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1589,Z2440,Z3388⟩,⟨⟨Z906,Z4101,Z906,Z906⟩,Z1867,(R u60 Z2665 60),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3755,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,Z4123,Z970,Z970⟩,(R u37 Z1906 37),Z2757⟩,⟨⟨(R u71 Z328 71),Z3899,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u88 Z1231 88),Z2161,(R u57 Z2926 57)⟩,⟨⟨(R u28 Z549 28),Z3975,(R u28 Z549 28),(R u28 Z549 28)⟩,Z1514,Z2344,(R u60 Z3277 60)⟩,⟨⟨Z774,(R Z4045 u91 91),Z774,Z774⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2497 57),Z3501⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3784,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1054,Z4142,Z1054,Z1054⟩,Z1957,Z2793⟩,⟨⟨(R u1 Z389 1),Z3923,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1335 u89 89) u92 92),Z2224,(R u57 Z3011 57)⟩,⟨⟨Z628,Z3992,Z628,Z628⟩,Z1536,Z2375,Z3310⟩,⟨⟨Z808,Z4066,Z808,Z808⟩,Z1752,Z2597,Z3604⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨(R u88 Z1105 88),Z4163,(R u88 Z1105 88),(R u88 Z1105 88)⟩,Z2030,Z2834⟩,⟨⟨Z453,Z3942,Z453,Z453⟩,(R u60 (R u28 Z1401 28) 60),(R u60 Z2243 60),Z3158⟩,⟨⟨Z678,Z4011,Z678,Z678⟩,Z1563,Z2411,Z3337⟩,⟨⟨Z883,Z4086,Z883,Z883⟩,Z1818,Z2651,Z3656⟩⟩,⟨⟨⟨Z267,Z3874,Z267,Z267⟩,(R u88 Z1209 88),(R u57 Z2070 57),(R Z2881 u24 24)⟩,⟨⟨Z481,Z3959,Z481,Z481⟩,(R (R Z1495 u89 89) u125 125),(R u37 Z2294 37),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 Z736 71),Z4028,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1604 u91 91),Z2461,Z3424⟩,⟨⟨Z913,Z4105,Z913,Z913⟩,(R u37 Z1873 37),Z2679,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1002 88),Z4129,(R u88 Z1002 88),(R u88 Z1002 88)⟩,(R u37 Z1910 37),Z2764⟩,⟨⟨Z334,Z3904,Z334,Z334⟩,(R u57 Z1251 57),Z2193,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R Z593 u92 92),Z3980,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1518,Z2348,(R u60 Z3281 60)⟩,⟨⟨Z790,Z4050,Z790,Z790⟩,Z1712,Z2544,Z3515⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3791,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1070 u69 69),Z4147,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u37 (R u7 Z1974 7) 37),Z2804⟩,⟨⟨(R u1 Z405 1),Z3928,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u28 Z1346 28),Z2228,(R u57 Z3015 57)⟩,⟨⟨(R Z647 u69 69),Z3997,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1540,Z2380,Z3317⟩,⟨⟨(R u1 Z828 1),Z4070,(R u1 Z828 1),(R u1 Z828 1)⟩,Z1761,Z2618,Z3632⟩⟩,⟨⟨⟨Z164,Z3840,Z164,Z164⟩,(R u7 Z1148 7),Z2035,Z2843⟩,⟨⟨Z458,Z3946,Z458,Z458⟩,(R u28 Z1406 28),Z2254,(R Z3181 u58 58)⟩,⟨⟨Z701,Z4016,Z701,Z701⟩,Z1568,Z2420,Z3353⟩,⟨⟨Z892,Z4091,Z892,Z892⟩,Z1839,(R u60 Z2656 60),Z3665⟩⟩,⟨⟨⟨Z290,Z3878,Z290,Z290⟩,(R u88 Z1215 88),Z2086,(R u88 Z2889 88)⟩,⟨⟨Z491,(R Z3963 u91 91),Z491,Z491⟩,(R (R Z1499 u89 89) u125 125),(R u101 Z2317 101),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z745 71),Z4033,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1609,Z2472,Z3443⟩,⟨⟨Z930,Z4109,Z930,Z930⟩,(R u37 (R Z1888 u5 5) 37),Z2689,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3769,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,Z4133,Z1023,Z1023⟩,(R u101 Z1933 101),Z2768⟩,⟨⟨(R u71 Z361 71),Z3909,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1293,Z2205,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R Z598 u92 92),Z3984,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1527,Z2359,Z3293⟩,⟨⟨Z796,Z4056,Z796,Z796⟩,Z1728,(R Z2563 u58 58),Z3534⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3821,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1094,Z4152,Z1094,Z1094⟩,(R u101 (R u71 Z2000 71) 101),Z2808⟩,⟨⟨(R u65 Z424 65),Z3932,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1358,Z2234,(R u57 Z3110 57)⟩,⟨⟨Z654,Z4001,Z654,Z654⟩,Z1544,Z2385,Z3322⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z4074,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1773,(R (R Z2642 u113 113) u123 123),Z3642⟩⟩,⟨⟨⟨Z185,Z3860,Z185,Z185⟩,(R u88 (R u71 Z1163 71) 88),Z2054,Z2856⟩,⟨⟨Z467,Z3950,Z467,Z467⟩,(R u60 (R u28 Z1412 28) 60),Z2264,(R Z3208 u125 125)⟩,⟨⟨Z705,Z4020,Z705,Z705⟩,Z1581,Z2430,Z3382⟩,⟨⟨Z901,Z4095,Z901,Z901⟩,Z1851,(R u60 Z2661 60),Z3675⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3882,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u88 Z1221 88),Z2126,Z2906⟩,⟨⟨Z512,Z3967,Z512,Z512⟩,Z1505,Z2332,Z3267⟩,⟨⟨(R u71 Z751 71),(R Z4037 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1630 u24 24),Z2482,Z3470⟩,⟨⟨Z940,Z4114,Z940,Z940⟩,(R u101 Z1892 101),(R u37 Z2712 37),Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3752,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z964 u91 91),Z4120,(R Z964 u91 91),(R Z964 u91 91)⟩,(R u101 Z1901 101),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z321 71),Z3896,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u88 Z1226 88),(R Z2140 u58 58),(R u57 Z2923 57)⟩,⟨⟨Z526,Z3972,Z526,Z526⟩,Z1510,Z2341,Z3274⟩,⟨⟨Z771,(R Z4042 u91 91),Z771,Z771⟩,(R Z1655 u92 92),Z2487,Z3495⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3780,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1046 u5 5),Z4139,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u101 Z1939 101),Z2781⟩,⟨⟨(R u71 Z369 71),Z3920,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1313 u58 58),(R Z2221 u123 123),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z609,Z3989,Z609,Z609⟩,Z1532,Z2369,Z3304⟩,⟨⟨Z802,Z4063,Z802,Z802⟩,Z1735,(R Z2590 u113 113),Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3827,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1100 u24 24),Z4158,(R Z1100 u24 24),(R Z1100 u24 24)⟩,Z2027,Z2830⟩,⟨⟨Z446,Z3939,Z446,Z446⟩,(R u60 (R u28 Z1398 28) 60),(R u60 Z2240 60),(R u57 Z3118 57)⟩,⟨⟨Z671,Z4008,Z671,Z671⟩,Z1557,Z2404,Z3331⟩,⟨⟨Z877,Z4080,Z877,Z877⟩,Z1813,Z2648,Z3652⟩⟩,⟨⟨⟨Z261,Z3866,Z261,Z261⟩,(R u71 Z1172 71),Z2060,Z2865⟩,⟨⟨Z478,Z3955,Z478,Z478⟩,Z1469,(R u37 Z2281 37),Z3234⟩,⟨⟨(R u7 Z722 7),Z4025,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1594,Z2456,Z3390⟩,⟨⟨Z907,Z4102,Z907,Z907⟩,Z1868,Z2674,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z973,Z4124,Z973,Z973⟩,(R u37 Z1907 37),Z2758⟩,⟨⟨(R u71 Z330 71),Z3900,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1242 57),(R Z2165 u105 105),(R u57 Z2927 57)⟩,⟨⟨(R u28 Z552 28),Z3976,(R u28 Z552 28),(R u28 Z552 28)⟩,Z1515,Z2345,Z3278⟩,⟨⟨Z779,(R Z4046 u91 91),Z779,Z779⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2499 57),Z3505⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3786,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1058,Z4143,Z1058,Z1058⟩,(R u37 (R u7 Z1962 7) 37),Z2794⟩,⟨⟨(R u1 Z392 1),Z3924,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u28 Z1342 28),Z2225,(R u57 Z3012 57)⟩,⟨⟨Z631,Z3993,Z631,Z631⟩,Z1537,Z2376,(R Z3311 u124 124)⟩,⟨⟨Z811,Z4067,Z811,Z811⟩,Z1753,Z2600,Z3613⟩⟩,⟨⟨⟨Z157,Z3833,Z157,Z157⟩,⟨(R u88 Z1114 88),Z4164,(R u88 Z1114 88),(R u88 Z1114 88)⟩,Z2031,Z2837⟩,⟨⟨Z455,(R Z3943 u91 91),Z455,Z455⟩,(R u60 (R u28 Z1403 28) 60),Z2250,Z3172⟩,⟨⟨Z685,Z4012,Z685,Z685⟩,Z1564,Z2414,Z3339⟩,⟨⟨Z884,Z4087,Z884,Z884⟩,Z1819,(R u60 Z2652 60),Z3658⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3875,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u88 Z1210 88),(R u57 Z2074 57),(R Z2883 u24 24)⟩,⟨⟨Z482,Z3960,Z482,Z482⟩,(R (R Z1496 u89 89) u125 125),Z2299,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z739 71),Z4029,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1605 u91 91),Z2462,Z3425⟩,⟨⟨Z915,Z4106,Z915,Z915⟩,(R u37 Z1875 37),Z2680,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3760,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1008 88),Z4130,(R u88 Z1008 88),(R u88 Z1008 88)⟩,(R u37 Z1913 37),Z2765⟩,⟨⟨(R u7 Z338 7),(R Z3905 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u57 Z1253 57),Z2194,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R Z595 u92 92),Z3981,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1519,Z2349,(R u60 Z3282 60)⟩,⟨⟨Z791,Z4052,Z791,Z791⟩,Z1723,Z2553,Z3519⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3805,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1072 u69 69),Z4148,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u101 (R u71 Z1988 71) 101),Z2805⟩,⟨⟨Z410,Z3929,Z410,Z410⟩,(R u28 Z1347 28),(R u60 Z2229 60),(R u60 (R u28 Z3061 28) 60)⟩,⟨⟨(R Z651 u69 69),Z3998,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1541,Z2381,Z3318⟩,⟨⟨Z833,Z4071,Z833,Z833⟩,Z1762,Z2619,Z3633⟩⟩,⟨⟨⟨Z181,Z3854,Z181,Z181⟩,(R u7 Z1149 7),Z2048,Z2847⟩,⟨⟨Z459,Z3947,Z459,Z459⟩,(R u60 (R u28 Z1407 28) 60),Z2256,(R Z3183 u58 58)⟩,⟨⟨Z702,(R Z4017 u91 91),Z702,Z702⟩,Z1569,Z2421,Z3357⟩,⟨⟨Z894,Z4092,Z894,Z894⟩,Z1842,(R u60 Z2658 60),Z3668⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3879,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u88 Z1217 88),Z2117,(R u88 Z2895 88)⟩,⟨⟨Z493,Z3964,Z493,Z493⟩,Z1500,(R (R Z2325 u105 105) u125 125),Z3264⟩,⟨⟨(R u71 Z746 71),(R Z4034 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u28 Z1612 28),Z2473,Z3445⟩,⟨⟨Z932,Z4110,Z932,Z932⟩,(R u101 Z1889 101),Z2692,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3774,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1025,Z4134,Z1025,Z1025⟩,(R u101 Z1935 101),Z2771⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z3910,(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,(R u28 Z1299 28),(R (R Z2217 u105 105) u123 123),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z600,Z3985,Z600,Z600⟩,Z1528,Z2361,Z3294⟩,⟨⟨Z797,Z4058,Z797,Z797⟩,Z1729,(R Z2565 u58 58),Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1095,Z4153,Z1095,Z1095⟩,Z2011,Z2811⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3935,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1367,(R u60 Z2235 60),(R u57 Z3111 57)⟩,⟨⟨Z657,Z4002,Z657,Z657⟩,Z1545,Z2386,Z3323⟩,⟨⟨Z864,Z4075,Z864,Z864⟩,Z1787,(R Z2643 u113 113),Z3644⟩⟩,⟨⟨⟨Z187,Z3861,Z187,Z187⟩,(R u88 (R u71 Z1165 71) 88),Z2055,Z2858⟩,⟨⟨Z469,Z3951,Z469,Z469⟩,(R u60 (R u28 Z1413 28) 60),Z2267,Z3211⟩,⟨⟨(R u7 Z710 7),Z4021,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1582,Z2432,Z3384⟩,⟨⟨Z903,Z4096,Z903,Z903⟩,Z1859,(R u60 Z2662 60),Z3677⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3883,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u88 Z1222 88),Z2128,(R u57 Z2919 57)⟩,⟨⟨Z514,Z3968,Z514,Z514⟩,Z1506,Z2333,(R u60 Z3269 60)⟩,⟨⟨Z754,(R Z4038 u91 91),Z754,Z754⟩,(R u88 Z1634 88),Z2483,Z3472⟩,⟨⟨Z943,Z4115,Z943,Z943⟩,(R u101 Z1895 101),(R u37 Z2716 37),Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3753,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z968 u91 91),Z4121,(R Z968 u91 91),(R Z968 u91 91)⟩,(R u101 (R Z1904 u69 69) 101),Z2753⟩,⟨⟨(R u71 Z322 71),Z3897,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u88 Z1227 88),(R Z2141 u58 58),(R u57 Z2924 57)⟩,⟨⟨(R Z545 u91 91),Z3973,(R Z545 u91 91),(R Z545 u91 91)⟩,Z1511,Z2342,(R u60 Z3275 60)⟩,⟨⟨Z772,(R Z4043 u91 91),Z772,Z772⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2490 57),Z3498⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3782,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1049 u5 5),Z4140,(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u101 Z1940 101),Z2783⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z3921,(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,(R u122 Z1332 122),(R (R Z2222 u105 105) u123 123),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R Z620 u5 5),Z3990,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1533,Z2370,Z3305⟩,⟨⟨Z803,Z4064,Z803,Z803⟩,Z1750,Z2594,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3828,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1102 u24 24),Z4160,(R Z1102 u24 24),(R Z1102 u24 24)⟩,Z2028,Z2832⟩,⟨⟨Z447,Z3940,Z447,Z447⟩,(R u28 Z1399 28),Z2241,(R u57 Z3123 57)⟩,⟨⟨Z675,Z4009,Z675,Z675⟩,Z1560,Z2408,Z3333⟩,⟨⟨Z880,Z4083,Z880,Z880⟩,Z1814,(R u60 Z2649 60),Z3653⟩⟩,⟨⟨⟨Z262,Z3868,Z262,Z262⟩,(R u71 Z1174 71),Z2061,Z2871⟩,⟨⟨Z479,Z3956,Z479,Z479⟩,Z1470,(R u37 Z2285 37),Z3235⟩,⟨⟨(R u7 Z723 7),Z4026,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1595,Z2458,Z3405⟩,⟨⟨Z910,Z4103,Z910,Z910⟩,Z1869,Z2676,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3757,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z993 u24 24),Z4125,(R Z993 u24 24),(R Z993 u24 24)⟩,(R u37 Z1908 37),Z2760⟩,⟨⟨(R u71 Z331 71),Z3902,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 Z1248 57),Z2170,(R u57 Z2928 57)⟩,⟨⟨(R u28 Z558 28),Z3978,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1516,Z2346,Z3279⟩,⟨⟨Z783,(R Z4048 u91 91),Z783,Z783⟩,(R u101 (R u65 Z1692 65) 101),Z2511,Z3506⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3787,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1060,Z4145,Z1060,Z1060⟩,(R u37 (R u7 Z1971 7) 37),Z2801⟩,⟨⟨(R u1 Z398 1),Z3926,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u28 Z1343 28),(R u60 Z2226 60),(R u57 Z3013 57)⟩,⟨⟨Z635,Z3994,Z635,Z635⟩,Z1538,Z2377,(R Z3315 u124 124)⟩,⟨⟨(R u1 Z814 1),Z4068,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1754,Z2615,Z3619⟩⟩,⟨⟨⟨Z162,Z3835,Z162,Z162⟩,⟨(R u7 Z1145 7),Z4167,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2033,Z2839⟩,⟨⟨Z456,Z3944,Z456,Z456⟩,(R u60 (R u28 Z1404 28) 60),Z2251,(R Z3179 u58 58)⟩,⟨⟨Z699,Z4013,Z699,Z699⟩,Z1565,Z2415,Z3351⟩,⟨⟨Z885,Z4088,Z885,Z885⟩,Z1829,Z2654,Z3661⟩⟩,⟨⟨⟨Z284,Z3876,Z284,Z284⟩,(R u88 Z1212 88),(R u57 Z2076 57),(R Z2884 u24 24)⟩,⟨⟨Z483,Z3961,Z483,Z483⟩,(R Z1497 u125 125),(R u101 Z2304 101),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z740 71),Z4030,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1606,Z2463,Z3427⟩,⟨⟨Z916,Z4107,Z916,Z916⟩,(R u37 Z1879 37),Z2683,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3762,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1012,Z4131,Z1012,Z1012⟩,Z1931,Z2766⟩,⟨⟨(R u7 Z341 7),(R Z3906 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1254 57),Z2195,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R Z596 u92 92),(R Z3982 u91 91),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1520,Z2356,(R u60 Z3283 60)⟩,⟨⟨Z794,Z4053,Z794,Z794⟩,Z1724,Z2557,Z3524⟩⟩,⟨⟨⟨Z87,Z3818,Z87,Z87⟩,⟨(R Z1073 u69 69),Z4149,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u101 (R u71 Z1997 71) 101),Z2806⟩,⟨⟨(R u65 Z415 65),Z3930,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u28 Z1349 28),Z2230,(R u60 (R Z3073 u58 58) 60)⟩,⟨⟨Z652,Z3999,Z652,Z652⟩,Z1542,Z2382,Z3319⟩,⟨⟨(R u65 Z843 65),Z4072,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1763,Z2639,Z3635⟩⟩,⟨⟨⟨Z182,Z3858,Z182,Z182⟩,(R u88 (R u71 Z1158 71) 88),Z2049,Z2850⟩,⟨⟨Z460,Z3948,Z460,Z460⟩,(R u60 (R u28 Z1409 28) 60),Z2258,(R Z3184 u58 58)⟩,⟨⟨Z703,Z4018,Z703,Z703⟩,Z1571,Z2424,Z3359⟩,⟨⟨Z895,Z4093,Z895,Z895⟩,Z1843,Z2659,Z3670⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3880,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u88 Z1219 88),Z2119,(R u88 Z2900 88)⟩,⟨⟨Z497,Z3965,Z497,Z497⟩,Z1502,Z2329,(R u60 Z3265 60)⟩,⟨⟨(R u71 Z748 71),(R Z4035 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u28 Z1618 28),Z2474,Z3458⟩,⟨⟨Z935,Z4112,Z935,Z935⟩,(R u101 Z1890 101),(R u37 Z2703 37),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3775,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1028,Z4135,Z1028,Z1028⟩,(R u101 Z1936 101),Z2772⟩,⟨⟨(R u71 Z364 71),Z3915,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u28 Z1300 28),(R Z2218 u105 105),(R (R u122 Z2998 122) u124 124)⟩,⟨⟨Z602,Z3986,Z602,Z602⟩,Z1529,Z2365,Z3298⟩,⟨⟨Z798,Z4059,Z798,Z798⟩,Z1730,(R Z2566 u58 58),Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3824,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1097 u24 24),Z4154,(R Z1097 u24 24),(R Z1097 u24 24)⟩,Z2022,Z2813⟩,⟨⟨Z440,Z3936,Z440,Z440⟩,(R u28 Z1395 28),Z2236,(R u57 Z3112 57)⟩,⟨⟨Z663,Z4004,Z663,Z663⟩,Z1551,Z2388,Z3325⟩,⟨⟨Z868,Z4077,Z868,Z868⟩,Z1788,(R (R Z2644 u113 113) u123 123),Z3645⟩⟩,⟨⟨⟨Z188,Z3862,Z188,Z188⟩,(R u71 Z1167 71),Z2056,Z2859⟩,⟨⟨Z470,Z3952,Z470,Z470⟩,(R u60 (R u28 Z1414 28) 60),(R Z2270 u124 124),Z3226⟩,⟨⟨(R u7 Z713 7),Z4022,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1583,Z2435,Z3385⟩,⟨⟨Z904,Z4099,Z904,Z904⟩,Z1865,Z2663,Z3689⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3884,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u88 Z1223 88),Z2132,(R u57 Z2920 57)⟩,⟨⟨Z515,Z3969,Z515,Z515⟩,Z1507,Z2335,(R u60 Z3270 60)⟩,⟨⟨Z758,(R Z4039 u91 91),Z758,Z758⟩,(R u88 Z1641 88),Z2484,Z3475⟩,⟨⟨Z944,Z4116,Z944,Z944⟩,(R u101 Z1896 101),Z2722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3754,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z969 u91 91),Z4122,(R Z969 u91 91),(R Z969 u91 91)⟩,Z1905,Z2754⟩,⟨⟨(R u71 Z327 71),Z3898,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u88 Z1228 88),(R Z2143 u58 58),(R u57 Z2925 57)⟩,⟨⟨Z546,Z3974,Z546,Z546⟩,Z1513,Z2343,(R u60 Z3276 60)⟩,⟨⟨Z773,(R Z4044 u91 91),Z773,Z773⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2493 57),Z3500⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3783,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1051,Z4141,Z1051,Z1051⟩,(R u101 Z1941 101),Z2791⟩,⟨⟨Z387,Z3922,Z387,Z387⟩,(R u122 Z1333 122),Z2223,(R u57 Z3010 57)⟩,⟨⟨(R Z621 u5 5),Z3991,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1534,Z2372,Z3306⟩,⟨⟨Z804,Z4065,Z804,Z804⟩,Z1751,Z2595,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3829,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u88 Z1103 88),Z4161,(R u88 Z1103 88),(R u88 Z1103 88)⟩,Z2029,Z2833⟩,⟨⟨Z450,Z3941,Z450,Z450⟩,(R u28 Z1400 28),(R u60 Z2242 60),(R u57 Z3124 57)⟩,⟨⟨Z677,Z4010,Z677,Z677⟩,Z1562,Z2409,Z3335⟩,⟨⟨Z882,Z4084,Z882,Z882⟩,Z1817,Z2650,Z3654⟩⟩,⟨⟨⟨Z264,Z3873,Z264,Z264⟩,(R u71 Z1175 71),(R u57 Z2067 57),Z2880⟩,⟨⟨Z480,Z3958,Z480,Z480⟩,Z1472,(R u37 Z2291 37),Z3236⟩,⟨⟨(R u71 Z733 71),Z4027,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1600 u91 91),Z2460,Z3417⟩,⟨⟨Z912,Z4104,Z912,Z912⟩,Z1870,Z2677,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z997 88),Z4128,(R u88 Z997 88),(R u88 Z997 88)⟩,(R u37 Z1909 37),Z2762⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3903,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1250 57),Z2191,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z568,Z3979,Z568,Z568⟩,Z1517,Z2347,Z3280⟩,⟨⟨Z787,(R Z4049 u91 91),Z787,Z787⟩,(R u101 (R u65 Z1698 65) 101),Z2541,Z3509⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3789,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1067,Z4146,Z1067,Z1067⟩,(R u37 (R u7 Z1973 7) 37),Z2803⟩,⟨⟨(R u1 Z404 1),Z3927,(R u1 Z404 1),(R u1 Z404 1)⟩,(R u28 Z1344 28),Z2227,(R u57 Z3014 57)⟩,⟨⟨Z641,Z3995,Z641,Z641⟩,Z1539,Z2378,(R Z3316 u124 124)⟩,⟨⟨(R u1 Z823 1),Z4069,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1759,Z2616,Z3620⟩⟩,⟨⟨⟨Z163,Z3837,Z163,Z163⟩,(R u7 Z1146 7),Z2034,Z2841⟩,⟨⟨Z457,Z3945,Z457,Z457⟩,(R u28 Z1405 28),Z2253,(R Z3180 u58 58)⟩,⟨⟨Z700,Z4015,Z700,Z700⟩,Z1566,Z2418,Z3352⟩,⟨⟨Z891,Z4090,Z891,Z891⟩,Z1830,(R u60 Z2655 60),Z3663⟩⟩,⟨⟨⟨Z288,Z3877,Z288,Z288⟩,(R u88 Z1213 88),(R u57 Z2080 57),(R Z2885 u24 24)⟩,⟨⟨Z485,Z3962,Z485,Z485⟩,(R (R Z1498 u89 89) u125 125),(R u101 Z2311 101),(R Z3262 u123 123)⟩,⟨⟨(R u71 Z742 71),Z4032,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u28 Z1607 28),Z2464,Z3439⟩,⟨⟨Z917,Z4108,Z917,Z917⟩,(R u37 Z1880 37),Z2685,Z3712⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3763,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1020 u92 92),Z4132,(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R u101 Z1932 101),Z2767⟩,⟨⟨(R u7 Z343 7),Z3908,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1288,Z2203,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R Z597 u92 92),Z3983,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1521,Z2358,Z3292⟩,⟨⟨Z795,Z4055,Z795,Z795⟩,Z1726,(R Z2562 u58 58),Z3531⟩⟩,⟨⟨⟨Z88,Z3820,Z88,Z88⟩,⟨Z1076,Z4151,Z1076,Z1076⟩,(R u101 (R u71 Z1999 71) 101),Z2807⟩,⟨⟨(R u65 Z418 65),Z3931,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1352,(R u60 Z2231 60),(R u57 Z3106 57)⟩,⟨⟨Z653,(R Z4000 u91 91),Z653,Z653⟩,Z1543,Z2383,Z3321⟩,⟨⟨(R u65 Z849 65),Z4073,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1765,(R (R Z2641 u113 113) u123 123),Z3639⟩⟩,⟨⟨⟨Z184,Z3859,Z184,Z184⟩,(R u88 (R u71 Z1161 71) 88),Z2051,Z2855⟩,⟨⟨Z461,Z3949,Z461,Z461⟩,(R u60 (R u28 Z1410 28) 60),Z2262,(R u122 Z3202 122)⟩,⟨⟨Z704,Z4019,Z704,Z704⟩,Z1572,Z2427,Z3372⟩,⟨⟨Z899,Z4094,Z899,Z899⟩,Z1844,Z2660,Z3674⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3881,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u88 Z1220 88),Z2122,(R u88 Z2901 88)⟩,⟨⟨Z509,Z3966,Z509,Z509⟩,Z1504,Z2330,Z3266⟩,⟨⟨(R u71 Z749 71),(R Z4036 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u28 Z1619 28),Z2476,Z3469⟩,⟨⟨Z938,Z4113,Z938,Z938⟩,(R u101 Z1891 101),(R u37 Z2710 37),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3776,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1030,Z4136,Z1030,Z1030⟩,(R u101 Z1937 101),Z2773⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z3916,(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,(R u28 Z1302 28),(R (R Z2219 u105 105) u123 123),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z605,Z3987,Z605,Z605⟩,Z1530,Z2366,Z3299⟩,⟨⟨Z800,Z4060,Z800,Z800⟩,Z1732,(R Z2567 u58 58),Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3825,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1098 u24 24),Z4156,(R Z1098 u24 24),(R Z1098 u24 24)⟩,Z2025,Z2815⟩,⟨⟨Z441,Z3937,Z441,Z441⟩,(R u28 Z1396 28),(R u60 Z2237 60),(R u57 Z3116 57)⟩,⟨⟨Z664,Z4005,Z664,Z664⟩,Z1553,Z2389,Z3327⟩,⟨⟨Z871,Z4078,Z871,Z871⟩,Z1791,(R (R Z2646 u113 113) u123 123),Z3649⟩⟩,⟨⟨⟨Z190,Z3863,Z190,Z190⟩,(R u71 Z1169 71),Z2057,Z2860⟩,⟨⟨Z472,Z3953,Z472,Z472⟩,Z1447,Z2276,Z3232⟩,⟨⟨(R u7 Z714 7),Z4023,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1588,Z2437,Z3386⟩,⟨⟨Z905,Z4100,Z905,Z905⟩,Z1866,(R u60 Z2664 60),Z3690⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3885,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u88 Z1224 88),Z2135,(R u57 Z2921 57)⟩,⟨⟨Z520,Z3970,Z520,Z520⟩,Z1508,Z2336,(R u60 Z3271 60)⟩,⟨⟨Z761,(R Z4040 u91 91),Z761,Z761⟩,(R u88 Z1646 88),Z2485,Z3486⟩,⟨⟨Z947,Z4117,Z947,Z947⟩,(R u101 Z1898 101),(R u101 Z2736 101),Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2468274 ok2468274)
