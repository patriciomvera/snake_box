import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2226918 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3539301) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1400875) (lf 15906611405) (lf 138554573168874)) (node (node (lf 14026940553) (lf 1106020) (lf 14026940553) (lf 14026940553)) (lf 7010591510958326464662) (lf 1777753) (lf 17114800375)) (node (node (lf 84628054252200188107210772) (lf 12214362166) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16980091037) (lf 53332555702301) (lf 141304359002305)) (node (node (lf 10671579287) (lf 117661166649416) (lf 10671579287) (lf 10671579287)) (lf 55531042054213) (lf 61029942616103) (lf 3260711))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (lf 11879702695) (lf 53331750395921) (lf 140203907735783)) (node (node (lf 1220629) (lf 109961363914776) (lf 1220629) (lf 1220629)) (lf 12953526455) (lf 53332287234073) (lf 136904835801273)) (node (node (lf 7969822190145161576584) (lf 109963645616186) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115691405495) (lf 8265136760400524181660) (lf 9482770504547611443392)) (node (node (lf 53330676293657) (lf 16107044943) (lf 53330676293657) (lf 53330676293657)) (lf 44535120437257) (lf 9076870067985174806694) (lf 3350935))) (node (node (node (lf 9887797112474236461060) (lf 3506557) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 62126769446929) (lf 8855446076609906966672) (lf 13577312605488242360368)) (node (node (lf 954848893111279762) (lf 10469531676) (lf 954848893111279762) (lf 954848893111279762)) (lf 1531963) (lf 136903762026697) (lf 2072701)) (node (node (lf 981871590655615122) (lf 116561118134336) (lf 981871590655615122) (lf 981871590655615122)) (lf 9371810785588751483038) (lf 140202699612319) (lf 3162383)) (node (node (lf 123708011454617) (lf 123159664394326) (lf 123708011454617) (lf 123708011454617)) (lf 8560226109437932765320) (lf 136904835915977) (lf 3490121))) (node (node (node (lf 1695919) (lf 12885426183) (lf 1695919) (lf 1695919)) (lf 1548473) (lf 990910679573102740) (lf 2023651)) (node (node (lf 100615985488019) (lf 12885426220) (lf 100615985488019) (lf 100615985488019)) (lf 33539064438813) (lf 14967087323) (lf 210015244632126)) (node (node (lf 121508719763613) (lf 14362001475) (lf 121508719763613) (lf 121508719763613)) (lf 141300197630113) (lf 123710025179297) (lf 3195163)) (node (node (lf 15503581351) (lf 16912449636) (lf 15503581351) (lf 15503581351)) (lf 1925315) (lf 15772442795) (lf 3539287)))) (node (node (node (node (lf 872488965) (lf 3457383) (lf 872488965) (lf 872488965)) (lf 15704899755) (lf 663631) (lf 1957999)) (node (node (lf 7674638256168252833928) (lf 16644104312) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 9076653869361651826838) (lf 53332287348809) (lf 17114783975)) (node (node (lf 88520954929301) (lf 13893025846) (lf 88520954929301) (lf 88520954929301)) (lf 35738356244527) (lf 139103053766869) (lf 141304358904033)) (node (node (lf 14966579351) (lf 131954818023496) (lf 14966579351) (lf 14966579351)) (lf 112163609419970) (lf 1612349146718330918) (lf 3440941))) (node (node (node (lf 40133852209157) (lf 3375481) (lf 40133852209157) (lf 40133852209157)) (lf 12819226795) (lf 62128917192721) (lf 140203773452463)) (node (node (lf 46731190542357) (lf 117657945423896) (lf 46731190542357) (lf 46731190542357)) (lf 16711622839) (lf 119311441764553) (lf 1121531562716496056)) (node (node (lf 32437539397651) (lf 123157785346106) (lf 32437539397651) (lf 32437539397651)) (lf 106115691372719) (lf 69825498701915) (lf 3252619)) (node (node (lf 106113677910173) (lf 16912449615) (lf 106113677910173) (lf 106113677910173)) (lf 99135754527527676485861384) (lf 57731273498697) (lf 3473729))) (node (node (node (lf 13691486349) (lf 3441023) (lf 13691486349) (lf 13691486349)) (lf 12953460881) (lf 14698602707) (lf 132507192107185)) (node (node (lf 30238650343447) (lf 13892812828) (lf 30238650343447) (lf 30238650343447)) (lf 105016045559963) (lf 123709622395033) (lf 139105067180221)) (node (node (lf 51129505521691) (lf 126456722931776) (lf 51129505521691) (lf 51129505521691)) (lf 35738356260921) (lf 9371950412022486253726) (lf 3293455)) (node (node (lf 8265006124671624773784) (lf 136353804124246) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 647245) (lf 16712081641) (lf 3457357))) (node (node (node (lf 5435957261) (lf 1597575) (lf 5435957261) (lf 5435957261)) (lf 1499191) (lf 1540279456911376406) (lf 2056403)) (node (node (lf 6715326495144419672198) (lf 1695788) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 68723839311917) (lf 14967070931) (lf 141304358953151)) (node (node (lf 8117414157133615939724) (lf 1597540) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 9445602264933595480224) (lf 123709622460577) (lf 3391773)) (node (node (lf 1450151) (lf 138553901154406) (lf 1450151) (lf 1450151)) (lf 5436448837) (lf 62129722712109) (lf 3293535)))) (node (node (node (node (lf 1105927) (lf 3457387) (lf 1105927) (lf 1105927)) (lf 11068532865974057410572) (lf 1712335) (lf 62129856897071)) (node (node (lf 1234000593027235859) (lf 17046757502) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 66524816023607) (lf 48934106505241) (lf 16577781943)) (node (node (lf 88520954912905) (lf 12214632502) (lf 88520954912905) (lf 88520954912905)) (lf 35738356211743) (lf 139103322218709) (lf 141304224751809)) (node (node (lf 53328528793629) (lf 14227767375) (lf 53328528793629) (lf 53328528793629)) (lf 98531217785703672605851654) (lf 131407277777063) (lf 3424567))) (node (node (node (lf 13490069641) (lf 3539321) (lf 13490069641) (lf 13490069641)) (lf 16040583343) (lf 132506252353741) (lf 1974385)) (node (node (lf 117108257235091) (lf 131951596797976) (lf 117108257235091) (lf 117108257235091)) (lf 16711688377) (lf 136904298930391) (lf 16980599003)) (node (node (lf 87421711769747) (lf 136351925076026) (lf 87421711769747) (lf 87421711769747)) (lf 140200686117023) (lf 69825364451415) (lf 3482023)) (node (node (lf 123708011454623) (lf 117661971955796) (lf 123708011454623) (lf 123708011454623)) (lf 128107668906183) (lf 66528037642341) (lf 3227973))) (node (node (node (lf 9961593105864873607174) (lf 10200743943) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1080969475564880016) (lf 12544200349672429617172) (lf 141303419117745)) (node (node (lf 84023517438318590189256710) (lf 10469802012) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 9224227824150620029082) (lf 8265118743802991411352) (lf 139104127525053)) (node (node (lf 85837127663781805736280076) (lf 139650862661696) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 96716463925156082222497824) (lf 106389051217826615441096736) (lf 3211543)) (node (node (lf 2886000675) (lf 126458870415456) (lf 2886000675) (lf 2886000675)) (lf 12175328519692063703106) (lf 7449960491) (lf 3342673))) (node (node (node (lf 3288604689) (lf 1105999) (lf 3288604689) (lf 3288604689)) (lf 34638307581975) (lf 122610110881943) (lf 1728691)) (node (node (lf 1253401) (lf 819244) (lf 1253401) (lf 1253401)) (lf 106115557187741) (lf 1810525) (lf 9445881521099734106302)) (node (node (lf 2214846491) (lf 16644595832) (lf 2214846491) (lf 2214846491)) (lf 565315) (lf 9445746397716005191840) (lf 3522845)) (node (node (lf 15637815463) (lf 139654083887216) (lf 15637815463) (lf 15637815463)) (lf 7315628109) (lf 62129722662989) (lf 3440993)))) (node (node (node (node (lf 581639) (lf 3342703) (lf 581639) (lf 581639)) (lf 3154468903) (lf 1712209) (lf 69826438291503)) (node (node (lf 10403111059) (lf 102264782405656) (lf 10403111059) (lf 10403111059)) (lf 12953526455) (lf 53332287332377) (lf 141303956299993)) (node (node (lf 119309428072601) (lf 138550679928886) (lf 119309428072601) (lf 119309428072601)) (lf 34638576148511) (lf 139103053717709) (lf 141303956250849)) (node (node (lf 35736342732817) (lf 15034081376) (lf 35736342732817) (lf 35736342732817)) (lf 8486430125394151096454) (lf 9076870068535266394278) (lf 3277113))) (node (node (node (lf 24740152582149) (lf 3391869) (lf 24740152582149) (lf 24740152582149)) (lf 62126769446959) (lf 132506252353681) (lf 13577312605488510992464)) (node (node (lf 10537345173) (lf 10469343260) (lf 10537345173) (lf 10537345173)) (lf 12953526425) (lf 136903762043033) (lf 17114816699)) (node (node (lf 102815008776339) (lf 13087801408) (lf 102815008776339) (lf 102815008776339)) (lf 140200551866527) (lf 140202833862875) (lf 3178761)) (node (node (lf 106113677893777) (lf 131955623329876) (lf 106113677893777) (lf 106113677893777)) (lf 119310502109321) (lf 13282160193960349040712) (lf 3342663))) (node (node (node (lf 1302663) (lf 1105964) (lf 1302663) (lf 1302663)) (lf 12550856883) (lf 990910679573217476) (lf 9445818464107209818288)) (node (node (lf 118207768879251) (lf 138548935098396) (lf 118207768879251) (lf 118207768879251)) (lf 1548349) (lf 6376104027) (lf 1139548160517701820)) (node (node (lf 103914386186381) (lf 1597519) (lf 103914386186381) (lf 103914386186381)) (lf 11806208975238511067168) (lf 123710025212121) (lf 3424537)) (node (node (lf 56628540203047) (lf 139653010145376) (lf 56628540203047) (lf 56628540203047)) (lf 1925325) (lf 15906726059) (lf 3359063))) (node (node (node (lf 10805715085) (lf 14362001415) (lf 10805715085) (lf 10805715085)) (lf 11437260579666835849238) (lf 9076798002144061571222) (lf 991317)) (node (node (lf 31337759285257) (lf 16912449580) (lf 31337759285257) (lf 31337759285257)) (lf 139100906021021) (lf 53332555767885) (lf 9408965512754617893054)) (node (node (lf 10805829787) (lf 17047249022) (lf 10805829787) (lf 10805829787)) (lf 1728707) (lf 15772475619) (lf 3359011)) (node (lf 1515657) (lf 15906513101) (lf 59930162339885) (lf 3375461))))) (node (node (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (lf 32438747504683) (lf 15906480269) (lf 131957302051020)) (node (node (lf 11879587985) (lf 15436144742) (lf 11879587985) (lf 11879587985)) (lf 9076653869361651925158) (lf 53332287348821) (lf 16712130791)) (node (node (lf 84628054252196339615170568) (lf 13087719478) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1135012671898730652) (lf 68725987057693) (lf 141304358969585)) (node (node (lf 12819095707) (lf 123158724870216) (lf 12819095707) (lf 12819095707)) (lf 55530236715013) (lf 57731273252903) (lf 3309863))) (node (node (node (lf 1122313) (lf 3506545) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 62128917192777) (lf 132507192058031)) (node (node (lf 15944596496403) (lf 10201194520) (lf 15944596496403) (lf 15944596496403)) (lf 106115288719513) (lf 66526963769369) (lf 1153058410315186392)) (node (node (lf 7969822190145161560200) (lf 13893058618) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115691405487) (lf 9298167940976811278492) (lf 9482761497348356702400)) (node (node (lf 53330676293649) (lf 16107823216) (lf 53330676293649) (lf 53330676293649)) (lf 99135754527527676485877828) (lf 1908841) (lf 3375425))) (node (node (node (lf 9887797121270329483268) (lf 3359103) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12953460911) (lf 14430150867) (lf 13577312604388730732592)) (node (node (lf 1237015) (lf 13087506460) (lf 1237015) (lf 1237015)) (lf 34638576050203) (lf 119311307448473) (lf 1711436585126035516)) (node (node (lf 981886983952629915) (lf 117660629778496) (lf 981886983952629915) (lf 981886983952629915)) (lf 9371810785588483047582) (lf 140202699579551) (lf 3211535)) (node (node (lf 123708011454609) (lf 14362116182) (lf 123708011454609) (lf 123708011454609)) (lf 8560262138234951729288) (lf 16712016103) (lf 3195211))) (node (node (node (lf 927837191354318982) (lf 12886007872) (lf 927837191354318982) (lf 927837191354318982)) (lf 12685090965) (lf 1761367) (lf 2023635)) (node (node (lf 118208171532435) (lf 1597484) (lf 118208171532435) (lf 118208171532435)) (lf 68723570860077) (lf 14832853203) (lf 210015244501054)) (node (node (lf 121508719730829) (lf 14362894422) (lf 121508719730829) (lf 121508719730829)) (lf 7121298999747529801888) (lf 123709890961617) (lf 3244315)) (node (node (lf 15503646887) (lf 17046683748) (lf 15503646887) (lf 15503646887)) (lf 1925339) (lf 9224444023324234498218) (lf 3359067)))) (node (node (node (node (lf 1409359877) (lf 3506535) (lf 1409359877) (lf 1409359877)) (lf 11068316686594672508940) (lf 647239) (lf 62129856929895)) (node (node (lf 1204243) (lf 16912449543) (lf 1204243) (lf 1204243)) (lf 9076653868811560468630) (lf 66526963769431) (lf 17114783959)) (node (node (lf 84122774184073) (lf 116560447045686) (lf 84122774184073) (lf 84122774184073)) (lf 35738356244511) (lf 121510733455517) (lf 141304358772929)) (node (node (lf 14966841503) (lf 136352864600136) (lf 14966841503) (lf 14966841503)) (lf 116561924366530) (lf 1612345848116068390) (lf 3457325))) (node (node (node (lf 40133852274697) (lf 3424633) (lf 40133852274697) (lf 40133852274697)) (lf 16040452267) (lf 101553901283135817486237712) (lf 8855513644349823500462)) (node (node (lf 46730922074117) (lf 123155503644696) (lf 46730922074117) (lf 46730922074117)) (lf 136901614297241) (lf 136903762043093) (lf 1153058409375531192)) (node (node (lf 50031738724379) (lf 12483067962) (lf 50031738724379) (lf 50031738724379)) (lf 106115691372703) (lf 69825498701911) (lf 3350935)) (node (node (lf 123705863954589) (lf 16913129596) (lf 123705863954589) (lf 123705863954589)) (lf 119310502125765) (lf 66528037642343) (lf 3506497))) (node (node (node (lf 647185) (lf 3473791) (lf 647185) (lf 647185)) (lf 16174817457) (lf 14430134419) (lf 132507192074417)) (node (node (lf 47830836387863) (lf 116558702215196) (lf 47830836387863) (lf 47830836387863)) (lf 138001528627387) (lf 136904298930329) (lf 139105067049149)) (node (node (lf 15944730714125) (lf 131954281152576) (lf 15944730714125) (lf 15944730714125)) (lf 35738356228145) (lf 1843297) (lf 3326223)) (node (node (lf 8265006124671624773776) (lf 138552827412566) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 745549) (lf 16175145161) (lf 3178833))) (node (node (node (lf 2214731785) (lf 13422362631) (lf 2214731785) (lf 2214731785)) (lf 34638441930791) (lf 12617996333166656798742) (lf 2056371)) (node (node (lf 7895918115861830975622) (lf 14227767340) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723839311901) (lf 16846151899) (lf 141304358887615)) (node (node (lf 8117414155484147122316) (lf 15436636262) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9445602264933327044768) (lf 141302345441441) (lf 3440925)) (node (node (lf 1515687) (lf 139653412798566) (lf 1515687) (lf 1515687)) (lf 6241787981) (lf 59930565189677) (lf 3318163)))) (node (node (node (node (lf 73735) (lf 3539307) (lf 73735) (lf 73735)) (lf 1433647) (lf 1695943) (lf 69826572574767)) (node (node (lf 10134659219) (lf 85772107743256) (lf 10134659219) (lf 10134659219)) (lf 66524279136281) (lf 66526426882073) (lf 16577650871)) (node (node (lf 119307817394325) (lf 126456051843126) (lf 119307817394325) (lf 119307817394325)) (lf 69823350956087) (lf 123709890928797) (lf 141304224686305)) (node (node (lf 35736342749209) (lf 14228774996) (lf 35736342749209) (lf 35736342749209)) (lf 98531217821735768159698950) (lf 131407143526599) (lf 3473719))) (node (node (node (lf 13490135177) (lf 3187075) (lf 13490135177) (lf 13490135177)) (lf 1450033) (lf 132505178579089) (lf 62129856913489)) (node (node (lf 10537312403) (lf 136349643374616) (lf 10537312403) (lf 10537312403)) (lf 1515673) (lf 123709622509721) (lf 16980598971)) (node (node (lf 102815008792731) (lf 138550948364346) (lf 102815008792731) (lf 102815008792731)) (lf 105015911309487) (lf 69825364418591) (lf 3514795)) (node (node (lf 88521223381137) (lf 123159530176596) (lf 88521223381137) (lf 88521223381137)) (lf 119310502125705) (lf 62129454227529) (lf 3162439))) (node (node (node (lf 1187975) (lf 10201653272) (lf 1187975) (lf 1187975)) (lf 1499315) (lf 121510599237829) (lf 9445818464107210014928)) (node (node (lf 84023517546408279781031942) (lf 126454307012636) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 9224227824150619963546) (lf 9150593986187843240088) (lf 1153060609606910172)) (node (node (lf 85837127663781805736230924) (lf 13422362691) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 11806208975238779568176) (lf 12986944728738600517664) (lf 3277079)) (node (node (lf 159432004911139) (lf 131956428636256) (lf 159432004911139) (lf 159432004911139)) (lf 1695949) (lf 1630363545496281130) (lf 3391829))) (node (node (node (lf 5436088337) (lf 1695879) (lf 5436088337) (lf 5436088337)) (lf 1396149973103861798) (lf 119311441649815) (lf 1126035161941164210)) (node (node (lf 48929945346069) (lf 15435874348) (lf 48929945346069) (lf 48929945346069)) (lf 139101174472891) (lf 53332555817045) (lf 9445881521099733975230)) (node (node (lf 4228112411) (lf 16912449603) (lf 4228112411) (lf 4228112411)) (lf 581699) (lf 9445746397716005126304) (lf 3440927)) (node (node (lf 1515697) (lf 138555109113976) (lf 1515697) (lf 1515697)) (lf 100344827939109294114897932) (lf 62129722662957) (lf 3490145)))) (node (node (node (node (lf 1122439) (lf 3375473) (lf 1122439) (lf 1122439)) (lf 7449468971) (lf 53331750395977) (lf 110620845065368920025317422)) (node (node (lf 12013723795) (lf 105563317338136) (lf 12013723795) (lf 12013723795)) (lf 1515703) (lf 48933972287513) (lf 136905775456473)) (node (node (lf 6789122479188201341064) (lf 139650191573046) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 69823216705591) (lf 121510330736797) (lf 141303956250817)) (node (node (lf 53328528777233) (lf 819279) (lf 53328528777233) (lf 53328528777233)) (lf 8486466157489704943750) (lf 8781695141208057757862) (lf 3359035))) (node (node (node (lf 24740957921293) (lf 3416479) (lf 24740957921293) (lf 24740957921293)) (lf 35737416605713) (lf 8855446076609906966728) (lf 13577312605488510992432)) (node (node (lf 117108525703317) (lf 100066027552796) (lf 117108525703317) (lf 117108525703317)) (lf 16711688377) (lf 123709622493385) (lf 16846250171)) (node (node (lf 120407194820755) (lf 109964048269376) (lf 120407194820755) (lf 120407194820755)) (lf 140200551833775) (lf 140202833862871) (lf 3326217)) (node (node (lf 123705863938193) (lf 136353669906516) (lf 123705863938193) (lf 123705863938193)) (lf 128106595131529) (lf 136905372803303) (lf 3375433))) (node (node (node (lf 1433735) (lf 12214255623) (lf 1433735) (lf 1433735)) (lf 12282388627) (lf 990910679573217428) (lf 9445818464106941382832)) (node (node (lf 100615985504407) (lf 139648446742556) (lf 100615985504407) (lf 100615985504407)) (lf 35738222026797) (lf 6241869851) (lf 1153060608667254972)) (node (node (lf 121508719730843) (lf 1695939) (lf 121508719730843) (lf 121508719730843)) (lf 11806208974138999439392) (lf 141302345490653) (lf 3473689)) (node (node (lf 10846928735012479320070) (lf 15435874404) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1794255) (lf 16040943843) (lf 3424599))) (node (node (node (lf 11879456909) (lf 14362402902) (lf 11879456909) (lf 11879456909)) (lf 1396149973036613654) (lf 9076770979996205891734) (lf 1024101)) (node (node (lf 31338296188937) (lf 17046683692) (lf 31338296188937) (lf 31338296188937)) (lf 12953559197) (lf 68725987057749) (lf 141304359002361)) (node (node (lf 10805829783) (lf 13422420040) (lf 10805829783) (lf 10805829783)) (lf 1859779) (lf 128658297348290) (lf 3391779)) (node (lf 1908921) (lf 14832738501) (lf 68726792233005) (lf 3391845))))) (node (node (node (node (node (lf 1597587) (lf 3408231) (lf 1597587) (lf 1597587)) (lf 32438613270563) (lf 8707854109071898083468) (lf 138554371817676)) (node (node (lf 14027071633) (lf 16107233392) (lf 14027071633) (lf 14027071633)) (lf 9076653869361651925142) (lf 48934106603593) (lf 16712130775)) (node (node (lf 84628054252200188107210760) (lf 109963377180726) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1564735) (lf 68725718556701) (lf 141304358969569)) (node (node (lf 14966579355) (lf 13422592072) (lf 14966579355) (lf 14966579355)) (lf 97926681115943859833552900) (lf 61029808136231) (lf 3326247))) (node (node (node (lf 13745036271621) (lf 3539313) (lf 13745036271621) (lf 13745036271621)) (lf 16040468655) (lf 53331750363153) (lf 140203907735727)) (node (node (lf 46730922074131) (lf 13892780056) (lf 46730922074131) (lf 46730922074131)) (lf 136902151184567) (lf 66526426767385) (lf 1153058410315186360)) (node (node (lf 1269787) (lf 116560715481146) (lf 1269787) (lf 1269787)) (lf 106115691405471) (lf 1826911) (lf 3195139)) (node (node (lf 87045020344130017658339344) (lf 16643981391) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 99135754527523827993837576) (lf 62129454243941) (lf 3408193))) (node (node (node (lf 10470162573) (lf 3383707) (lf 10470162573) (lf 10470162573)) (lf 16174686383) (lf 14698586323) (lf 132507192107241)) (node (node (lf 30238247673875) (lf 109961632350236) (lf 30238247673875) (lf 30238247673875)) (lf 1414164371881812010) (lf 136903762026649) (lf 141304224768221)) (node (node (lf 981886983952621714) (lf 123158187999296) (lf 981886983952621714) (lf 981886983952621714)) (lf 9371806279240076607646) (lf 8265145767599913156766) (lf 3244303)) (node (node (lf 7084274890716363292816) (lf 126458199326806) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 8560262142083443769480) (lf 15638257865) (lf 3244363))) (node (node (node (lf 1187857) (lf 1597447) (lf 1187857) (lf 1187857)) (lf 1548437) (lf 1540282755513507910) (lf 2023603)) (node (node (lf 118209782145171) (lf 13422362668) (lf 118209782145171) (lf 118209782145171)) (lf 68723570860061) (lf 16846135515) (lf 1720444884026638398)) (node (node (lf 8117288054694580748428) (lf 15033983072) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9445602264933595545776) (lf 141302345474265) (lf 3277083)) (node (node (lf 127005875364007) (lf 131956831289446) (lf 127005875364007) (lf 127005875364007)) (lf 1053962173398220994) (lf 1941613) (lf 3391835)))) (node (node (node (node (lf 4630585349) (lf 3539303) (lf 4630585349) (lf 4630585349)) (lf 11068532865974057410602) (lf 778319) (lf 69826572574827)) (node (node (lf 1812111379) (lf 16912539772) (lf 1812111379) (lf 1812111379)) (lf 1515577) (lf 53332287348761) (lf 17114783927)) (node (node (lf 119307817394327) (lf 117659958689846) (lf 119307817394327) (lf 119307817394327)) (lf 69823350956091) (lf 139103053766813) (lf 141304224751857)) (node (node (lf 1318945) (lf 138551887888456) (lf 1318945) (lf 1318945)) (lf 1630279) (lf 13208364209916567142438) (lf 3522861))) (node (node (node (lf 9740205138888510980100) (lf 3449251) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12819226791) (lf 132505178579145) (lf 9372026984762365821102)) (node (node (lf 86321931657363) (lf 10201366552) (lf 86321931657363) (lf 86321931657363)) (lf 1581241) (lf 119311441764505) (lf 17114833147)) (node (node (lf 10404368998033204142098) (lf 126456320278586) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 140200686117047) (lf 53332690001951) (lf 3416479)) (node (node (lf 106113677910169) (lf 17046683727) (lf 106113677910169) (lf 106113677910169)) (lf 128107132035271) (lf 62129454243913) (lf 3522881))) (node (node (node (lf 647199) (lf 3506559) (lf 647199) (lf 647199)) (lf 16174686353) (lf 1744981) (lf 141303419363505)) (node (node (lf 47832447000599) (lf 117658213859356) (lf 47832447000599) (lf 47832447000599)) (lf 7010609527555859234970) (lf 136903761928345) (lf 141304224653501)) (node (node (lf 85835946946058649289785356) (lf 136352327729216) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35738356228129) (lf 53332555800657) (lf 3457297)) (node (node (lf 8265006124671624741008) (lf 139652339056726) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 745551) (lf 16712016073) (lf 3211601))) (node (node (node (lf 3288473609) (lf 13422878792) (lf 3288473609) (lf 3288473609)) (lf 34638441930775) (lf 122610110882003) (lf 1859795)) (node (node (lf 7896026205551489900678) (lf 14362001452) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 68723570745373) (lf 14967070875) (lf 141304358756543)) (node (node (lf 8117414157133615890572) (lf 16107724912) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9445602263833815416992) (lf 141302345375905) (lf 3473693)) (node (node (lf 1368201) (lf 136355548954736) (lf 1368201) (lf 1368201)) (lf 5436448781) (lf 68726792478765) (lf 3375457)))) (node (node (node (node (lf 188423) (lf 3211631) (lf 188423) (lf 188423)) (lf 3288719399) (lf 1827023) (lf 69826438324327)) (node (node (lf 10403094675) (lf 10200907800) (lf 10403094675) (lf 10403094675)) (lf 66524816023577) (lf 53332287332425) (lf 2039929)) (node (node (lf 119309428007061) (lf 131953610063926) (lf 119309428007061) (lf 119309428007061)) (lf 69823350956079) (lf 139103322218701) (lf 141304224686273)) (node (node (lf 35736342732825) (lf 14362001487) (lf 35736342732825) (lf 35736342732825)) (lf 127008023060679) (lf 131407143297191) (lf 3506487))) (node (node (node (lf 900803498022609030) (lf 3219847) (lf 900803498022609030) (lf 900803498022609030)) (lf 35737416622125) (lf 132506252353737) (lf 62129722695761)) (node (node (lf 117108525670547) (lf 138548666662936) (lf 117108525670547) (lf 117108525670547)) (lf 2039993) (lf 136903762043081) (lf 17114816747)) (node (node (lf 102814874558611) (lf 139650460008506) (lf 102814874558611) (lf 102814874558611)) (lf 140200551866551) (lf 105784551419033653416149022) (lf 3547567)) (node (node (lf 106113677893785) (lf 14227898452) (lf 106113677893785) (lf 106113677893785)) (lf 119311039013061) (lf 66527500738633) (lf 3211591))) (node (node (node (lf 1302673) (lf 10469212167) (lf 1302673) (lf 1302673)) (lf 1532083) (lf 121510599237781) (lf 9445818464107210014896)) (node (node (lf 87421443301523) (lf 131951865233436) (lf 87421443301523) (lf 87421443301523)) (lf 9224218816401005428890) (lf 9150562459341049888920) (lf 1153060609606910140)) (node (node (lf 103914654638235) (lf 13423370312) (lf 103914654638235) (lf 103914654638235)) (lf 11806208975238779568160) (lf 12986944728738332016672) (lf 3375385)) (node (node (lf 1368103) (lf 136354475212896) (lf 1368103) (lf 1368103)) (lf 1679555) (lf 16040960235) (lf 3424597))) (node (node (node (lf 5436219409) (lf 14227767303) (lf 5436219409) (lf 5436219409)) (lf 1396149973103861782) (lf 9076798002144061571270) (lf 1024121)) (node (node (lf 31337759301641) (lf 16107044908) (lf 31337759301641) (lf 31337759301641)) (lf 12685107357) (lf 68725987057755) (lf 9445881521099197104318)) (node (node (lf 6375596059) (lf 16913031292) (lf 6375596059) (lf 6375596059)) (lf 1614019) (lf 9445746397715736690848) (lf 3490079)) (node (node (lf 1450121) (lf 139654620758136) (lf 1450121) (lf 1450121)) (lf 14027432133) (lf 68727060930605) (lf 3514795)))) (node (node (node (node (lf 1237127) (lf 3408241) (lf 1237127) (lf 1237127)) (lf 7449468967) (lf 62127843418185) (lf 132507192090855)) (node (node (lf 14161207443) (lf 10201096216) (lf 14161207443) (lf 14161207443)) (lf 12416639129) (lf 66526426865689) (lf 136905775325369)) (node (node (lf 7969822190145161576596) (lf 105565599039546) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 69823216705583) (lf 139103053717661) (lf 141303956119745)) (node (node (lf 53330676293661) (lf 1695844) (lf 53330676293661) (lf 53330676293661)) (lf 1646665) (lf 9076843046387410583718) (lf 3440955))) (node (node (node (lf 24740957888517) (lf 3441021) (lf 24740957888517) (lf 24740957888517)) (lf 62126769446957) (lf 8265082710607389065360) (lf 111225344864161882050265136)) (node (node (lf 14295441557) (lf 102265050841116) (lf 14295441557) (lf 14295441557)) (lf 136902151184537) (lf 136904298930389) (lf 16846119099)) (node (node (lf 120409073868947) (lf 12885549120) (lf 120409073868947) (lf 120409073868947)) (lf 140200551833759) (lf 140202833862815) (lf 3178765)) (node (node (lf 106113677861009) (lf 138552693194836) (lf 106113677861009) (lf 106113677861009)) (lf 119311039013001) (lf 132506789404873) (lf 3424585))) (node (node (node (lf 1433759) (lf 12214919222) (lf 1433759) (lf 1433759)) (lf 12550824083) (lf 972894631594852500) (lf 9445818463007429755056)) (node (node (lf 118208171548823) (lf 12214255660) (lf 118208171548823) (lf 118208171548823)) (lf 35738222026781) (lf 6376087579) (lf 2089087)) (node (node (lf 103914654638229) (lf 14227767363) (lf 103914654638229) (lf 103914654638229)) (lf 141300197744829) (lf 123710025212065) (lf 3490073)) (node (node (lf 10847144907794593103878) (lf 16107044964) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1925327) (lf 16846282987) (lf 3473751))) (node (node (node (lf 10805715081) (lf 15033491552) (lf 10805715081) (lf 10805715081)) (lf 105015642742935) (lf 9076798002144061472918) (lf 1024085)) (node (node (lf 84626873552489231146975240) (lf 102266795671606) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 16980123837) (lf 53332555767837) (lf 141304359002353)) (node (node (lf 12819112095) (lf 13893173320) (lf 12819112095) (lf 12819112095)) (lf 1613893) (lf 1603340847951945796) (lf 3211559)) (node (lf 1908873) (lf 15906480325) (lf 139104396091627) (lf 3424613))))) (node (node (node (node (node (lf 13020315782) (lf 3424615) (lf 13020315782) (lf 13020315782)) (lf 58827831877675) (lf 1695823) (lf 138554573168844)) (node (node (lf 14027202705) (lf 16643981319) (lf 14027202705) (lf 14027202705)) (lf 9076626847213796245654) (lf 48934106603545) (lf 16712130743)) (node (node (lf 84628054252200188107194376) (lf 12214460470) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35738356244535) (lf 139103322218715) (lf 141304358969537)) (node (node (lf 12819095703) (lf 126457259802696) (lf 12819095703) (lf 12819095703)) (lf 117111747322053) (lf 1612349146718330950) (lf 3391789))) (node (node (node (lf 40133315338245) (lf 3252619) (lf 40133315338245) (lf 40133315338245)) (lf 11745452199) (lf 62127843385361) (lf 140203773485287)) (node (node (lf 15944596496389) (lf 116558433779736) (lf 15944596496389) (lf 15944596496389)) (lf 12416639129) (lf 123709622509781) (lf 1153058410315055288)) (node (node (lf 32437673631771) (lf 117660227125306) (lf 32437673631771) (lf 32437673631771)) (lf 140200686117051) (lf 53332690034775) (lf 3227907)) (node (node (lf 88521357631641) (lf 16644694136) (lf 88521357631641) (lf 88521357631641)) (lf 99135754527527676485877768) (lf 66527500755045) (lf 3440961))) (node (node (node (lf 13691388045) (lf 3408255) (lf 13691388045) (lf 13691388045)) (lf 132504104607919) (lf 14295916691) (lf 132507192107217)) (node (node (lf 47830433718291) (lf 10469629980) (lf 47830433718291) (lf 47830433718291)) (lf 1414164371881811994) (lf 136904298930377) (lf 139105067180253)) (node (node (lf 1286173) (lf 12885721152) (lf 1286173) (lf 1286173)) (lf 1581121) (lf 9371954918371161129118) (lf 3260687)) (node (node (lf 8264866511433774596240) (lf 131955757547606) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 8560262142083443753096) (lf 136905372803273) (lf 3342667))) (node (node (node (lf 1140957193) (lf 1105987) (lf 1140957193) (lf 1140957193)) (lf 103366442500244) (lf 1540282755513507862) (lf 2056419)) (node (node (lf 118209782210711) (lf 647212) (lf 118209782210711) (lf 118209782210711)) (lf 35738221912093) (lf 14832853147) (lf 1720444884026638398)) (node (node (lf 8117414157133615939732) (lf 819267) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9445602264933595545760) (lf 123709890961569) (lf 3326235)) (node (node (lf 1035927981531652230) (lf 136354877866086) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1679437) (lf 62129722712165) (lf 3539291)))) (node (node (node (node (lf 4630618117) (lf 3178857) (lf 4630618117) (lf 4630618117)) (lf 11068532859376786292748) (lf 909391) (lf 69826572574823)) (node (node (lf 1812127763) (lf 17046683655) (lf 1812127763) (lf 1812127763)) (lf 35737953558553) (lf 66526426882121) (lf 16577781975)) (node (node (lf 119307280507017) (lf 123157516910646) (lf 119307280507017) (lf 119307280507017)) (lf 35738356211759) (lf 123709890928845) (lf 141304224751841)) (node (node (lf 18144022470681) (lf 139651399532616) (lf 18144022470681) (lf 18144022470681)) (lf 56630687899719) (lf 128108608643271) (lf 3359031))) (node (node (node (lf 10268844169) (lf 3506553) (lf 10268844169) (lf 10268844169)) (lf 16040452263) (lf 114912724066449) (lf 9372022478413690945710)) (node (node (lf 10268876947) (lf 126454038577176) (lf 10268876947) (lf 10268876947)) (lf 12953526425) (lf 123709622509769) (lf 16980599019)) (node (node (lf 10404369013426501148690) (lf 131953878499386) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 140200686117039) (lf 69825498701855) (lf 3449251)) (node (node (lf 123705863954585) (lf 17047347326) (lf 123705863954585) (lf 123705863954585)) (lf 114912455614601) (lf 66527500755017) (lf 3547567))) (node (node (node (lf 647215) (lf 3539327) (lf 647215) (lf 647215)) (lf 132504104607889) (lf 6241820693) (lf 132507057660081)) (node (node (lf 47832447049751) (lf 123155772080156) (lf 47832447049751) (lf 47832447049751)) (lf 9224227824150620029098) (lf 9150593986187843240136) (lf 141304224522429)) (node (node (lf 85837127663781805736280084) (lf 138551351017536) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35737953509409) (lf 12986944728738600517712) (lf 3522835)) (node (node (lf 8265006124671490523280) (lf 15033204832) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 876623) (lf 1925227) (lf 3244369))) (node (node (node (lf 5435957257) (lf 1695751) (lf 5435957257) (lf 5435957257)) (lf 31339772698647) (lf 122610110881991) (lf 1859763)) (node (node (lf 7896026205551422750854) (lf 15033172012) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12953559227) (lf 9224371956933029675162) (lf 9445881521099734106334)) (node (node (lf 1302559) (lf 16643981379) (lf 1302559) (lf 1302559)) (lf 1597507) (lf 9445746397716005191888) (lf 3490077)) (node (node (lf 1908903) (lf 138554572243056) (lf 1908903) (lf 1908903)) (lf 5167947789) (lf 68727060930661) (lf 3408225)))) (node (node (node (node (lf 319495) (lf 3285391) (lf 319495) (lf 319495)) (lf 7449485359) (lf 1958095) (lf 69826438324271)) (node (node (lf 14161191059) (lf 100065759117336) (lf 14161191059) (lf 14161191059)) (lf 1405189058732695606) (lf 66526963769429) (lf 1693419987324829752)) (node (node (lf 119307817394313) (lf 136351656640566) (lf 119307817394313) (lf 119307817394313)) (lf 34638576148527) (lf 139103322218653) (lf 141304224555201)) (node (node (lf 53328528777241) (lf 14362992726) (lf 53328528777241) (lf 53328528777241)) (lf 7896134315035445444742) (lf 9076870068535266394310) (lf 3522871))) (node (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (lf 62125695688749) (lf 132505178546321) (lf 62129454063665)) (node (node (lf 14295408787) (lf 139648178307096) (lf 14295408787) (lf 14295408787)) (lf 16711622809) (lf 119311441666201) (lf 17114816731)) (node (node (lf 120409073885339) (lf 12885450816) (lf 120409073885339) (lf 120409073885339)) (lf 140200551866543) (lf 123710025195735) (lf 3383707)) (node (node (lf 123705863938201) (lf 126458065109076) (lf 123705863938201) (lf 123705863938201)) (lf 128107668906181) (lf 66528037642313) (lf 3227975))) (node (node (node (lf 1433745) (lf 10470088732) (lf 1433745) (lf 1433745)) (lf 1466515) (lf 119311307415701) (lf 8892402629997261095088)) (node (node (lf 100615582834835) (lf 136349911810076) (lf 100615582834835) (lf 100615582834835)) (lf 9224227823600260169882) (lf 9150593986187843141784) (lf 1153060609606779068)) (node (node (lf 121506572230805) (lf 1695811) (lf 121506572230805) (lf 121506572230805)) (lf 11806208975238779502624) (lf 12986944727638820388896) (lf 3408153)) (node (node (lf 56628540137507) (lf 138553498501216) (lf 56628540137507) (lf 56628540137507)) (lf 1794253) (lf 15906726115) (lf 3473749))) (node (node (node (lf 82209907429036952849055752) (lf 14228185172) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1396146674501730326) (lf 8191327264458147414166) (lf 991333)) (node (node (lf 31338296188949) (lf 16643981356) (lf 31338296188949) (lf 31338296188949)) (lf 16980091067) (lf 53332555816989) (lf 9445881518900173848766)) (node (node (lf 86441664369572614550798358) (lf 17046683715) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1630403) (lf 9445746396616225063072) (lf 3326241)) (node (node (lf 1908913) (lf 139654889193596) (lf 1908913) (lf 1908913)) (lf 14832771277) (lf 68726792429613) (lf 3539297)))) (node (node (node (node (lf 1368199) (lf 3457393) (lf 1368199) (lf 1368199)) (lf 11879702699) (lf 62128917192781) (lf 140203907735787)) (node (node (lf 7748434236364146507923) (lf 13087473688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16711622839) (lf 66526963769417) (lf 141303956185305)) (node (node (lf 7969822186296669536392) (lf 13087752250) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 69823216705567) (lf 139103053652125) (lf 9482770506746634698944)) (node (node (lf 53328528744465) (lf 15436734566) (lf 53328528744465) (lf 53328528744465)) (lf 57729796874311) (lf 9076870068535266164902) (lf 3522875))) (node (node (node (lf 42334217805837) (lf 3473789) (lf 42334217805837) (lf 42334217805837)) (lf 62125695672337) (lf 8855378520966094717072) (lf 13577312605488510795824)) (node (node (lf 14295474325) (lf 105563585773596) (lf 14295474325) (lf 14295474325)) (lf 16711622809) (lf 123709622493337) (lf 9372081034554964132026)) (node (node (lf 837756402579759250) (lf 13893107776) (lf 837756402579759250) (lf 837756402579759250)) (lf 7084410014100092207262) (lf 140202699612375) (lf 3195149)) (node (node (lf 123705863905425) (lf 139652204838996) (lf 123705863905425) (lf 123705863905425)) (lf 8560262142083443769540) (lf 16175145191) (lf 3457353))) (node (node (node (lf 1695903) (lf 12483354682) (lf 1695903) (lf 1695903)) (lf 1548467) (lf 990909030104334484) (lf 2056439)) (node (node (lf 118209782161559) (lf 12482723884) (lf 118209782161559) (lf 118209782161559)) (lf 68723839311931) (lf 1558297154291458074) (lf 210015244632158)) (node (node (lf 121506840682645) (lf 14228676692) (lf 121506840682645) (lf 121506840682645)) (lf 141300197728417) (lf 123710025179345) (lf 3522841)) (node (node (lf 12282355879) (lf 16643981412) (lf 12282355879) (lf 12282355879)) (lf 1794243) (lf 16040943787) (lf 3490135))) (node (node (node (lf 11879456905) (lf 819207) (lf 11879456905) (lf 11879456905)) (lf 135802505322647) (lf 9076798001593970114710) (lf 827477)) (node (node (lf 84628054144109948558278664) (lf 105565330604086) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 139101174472861) (lf 68725987057741) (lf 141304359002337)) (node (node (lf 14966595743) (lf 116561655005256) (lf 14966595743) (lf 14966595743)) (lf 55530505183301) (lf 1892455) (lf 3227943)) (node (lf 1044936280432230536) (lf 13758931085) (lf 139104396091597) (lf 3506533))))))
set_option maxRecDepth 524288 in
private def p2226918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xacc564888112d2251c4da89ff0cf2277a4ffc2b3099a173435586a902420d7c4ff4aff878a0f0c1fa838a95fb155c57dc72f0fe11e2e36a86db0d5e28d23b6c1530f1620843b64af98a761a2c23c4af791c6216457488f695eb1d443b0c8350ec12bce3d2878790761e1a578c8ad10a6227c00382570cfe229c577c0b7159d2bb617e826686c30d840ff4aeb84ae02bc1334ae9800e1334057811e86c31334355836102412a862ab87d395421f4a572cae511c92b9e564894095cb2b244754a5794ae1da2571cac913752b8615a84c10b9a2b7e38686aa95bb2b240578adb92be001a563cac712fd2b6638786aa95af1c443554ad5899a130c4dd4ad3857e0ae44a64ad190ee264c0314acf888e027a3fec5f30b4a08442be8789105a1ff248fc91f10be001a566c24b03fd2b2e4da8ac9817a130c08f4ac7958e13144c54ac7856602f408f4ac5936626fc38289ba9587052c4c54ac1899a12dc4e44abf8496196a55ec5810dc11e0640b8780951f2a3c1a94abb853e1a1c3534a6f94d20d5a0a5c14b14dd2ae636f8ab795261fb255ac68509561a9a559c84510351e3e3c788450ea92ac6308860b155f01441e88743106a1f0a556c283050e061c075414b82962aae4368955000d29fe3d6835a94db0d54522827482970ad40a54a6b8a26116a51cc4bd155921ae28e86d68b1f1ab436a414b952e23940a5893b05fa2aaa0a5c0b7088e2554535898d14da144428c898302961a044c78a7f114213141c4845c829729ac4c68a6d152e1b2c4aa897d146a13c405b84470602231455782f71242095c16c858f12f6254c4358673130a176c52c8989047a17cc0a58305061a1bc44c7414b86ae1e8c3d287370e5a1e6c3b48787058e0b1410882050406052c01d8a3894db02dc2238a6b131a2a5c17b892104ae163c4aa845f08b6120425e84c50956260c450898107120ff4369865f0d5a28dc52c898f0b462624186852b14d92abe0ca819d1142260c2628aad8a22116a2c7c58f155729ac4c64aa98aa62a9e3d587f38fea1fca552c2b715471314354483990722a8641d87ee953f110c23d4a9d9526206a54bc257016e099a547ca690dc129fe3428687130224142958a7c94d329a44214807905a201a3cbc7350f2d290627e819d0aa5163e52089850cee19fc4c5897f0e1a1bec38787111312263c4c1893b0b1e198c33486710886111c53f89810a562a3c45084c5017a099c36782f708c22394490837d0be60c342be86e30ff22a4e4228842951f2604295886d01e2123453e890514da0c141868285124203ac17b818105a129b653e89050dc6212439787db08ce030c54b82868b1f261433b898b0e2224ec38789830df6263c38689890cfe25fc4aa8a6d1142163c34186850d0e261c4c089050c1e123429580cd062629de53b86e094db131405e845b08ba14641c4458f930a19dc4c5871112761c3c4c186fb131e1c344c4867f12fe06842c7890506260a3c54787370f4629b41ac4a8f851e0c4c3c78a8f04ea12ac06689808b1f261433b898b0e2224ec387898303421bec4c7870d131219fc4bf8a4110da25541298a9315360b64472823d06ae1e8c3d287370e5a210c3fd86e10dc6183c2958987130212ac2c74a9b84ce2a6605b8006952f07540f189870c1e16243708a95900e20b44244a9384a62554182830d050624840f186b305ee0b3c33985e10af52a4612982848d8b1acc339458f84a6290433b898b0d5229fc38789830df6263c38689890cfe25fc292852b130211d42c786730d8a11641be857d0be62392547c8430f1e0c4c13a86e3018603342928479130129064c2867714812a36416882a9517111c3394a8984ae001a543c181013203a2542c7370fb2119a541c52b0aa52a06221847894ff168c436897d12aa19ec33f898d12fe1c3437d870f0e2226244c78983127616944c382b50d52131425588a113020e5c2958a79120a29f61478313019a1b8c13a8a7b90921e46416879094f3094c0f182830b3a167c2bc82310c5929de2338a75909229ce41687da94e311143394a6f92fe19fc4c24a6d847a2392535c67b130929a642287a294cf124c4c04a65888611d2531c0b1088e116a3a5c1bf00c51ce6028802d0e8220cc39c472b80a21cac3a54a618a06154a52fc1b10386018a52ec6810d49296e126802f03fd29662e48a3694af20ec3d24a558f4a294e41d883894a313143534a4f8cf225fa526c2fd14970ab41b24a49853e1a92523c845100529163d18a43908a1e3a520c2b5131528fe2e486a4947b20ac51dc82d0f4d28e60a9814f007a04a409387298002014439288350e851c9e00087290e4d28de15a86a48f5b1cd43d64a358a1214641f24a33818609d2518c83b0fa528be283851507c928b62d389849457015402b833e945300041e88727104e1f12513c5110da5289633b898494470bf436a4a218872093432d4a1f8f1e09d250ec1bb0356018a50dc5bf03c607fa50cc2b50d51285e10483e187c2001a4fec2b313f92856066848d08d1284e286851f07c928460ec86110b11283e067852d08cd283620f8a0b8a02155a504c4f70a4e154a503ca070916127c4c04a079382123c4c14a05940a276c2d589dc940b16c42d389e4940724c447b89ed05b60c1c500c23d06a527fe33289fd84ce27ee057800693f3217443182911111) (q (ReplayFast.packedGroup 6 0x17cc44a47338cea22d20a6c7c307a1044e136802500160024089806b004601b401388a1001a01bc061814d1671194633c88b2829b214c44f85cd15120ad432888a709822a6c35486810d0e22dc44b831312aa0b641ab88930f560534399876e92ab0ad42e684c10d52198c44f885315122a6c5ab80bf02b6116a328c853113e2a242e6844d165a2d7c44944978df61b5a136c0c300de01b4035802700160034004802304da0acc4aa86510172046c0da81b71272218c49d8ae7128a2a2424b8b07129d19464af893b0ca223124afc2b315922b741598ac90cf22b9c4af8a89160a2d624aac26d0186009c0328023162a21b44aa8a8905662b2c05c811b0cf225fc594815513f92b2e436895515120d1c159867912fe02f4565811b023e05e425f81ca962b09b4061802316292c5e16d8932962b0acc58b4b07860227f257bc68d0509240e481800695c71bfc561c53b0d161bca27dc31b12a1125e24b84fb1645293e182831313f60b424ffc51d0886116a4fdc6b30d7227da3b4c32316291cbe29586e28e5b05e416882d502fa2cea136c113018601b4035802700160034004802304da051c5614505911225c4544826684db030c5aa826d0a0a2c1a328c9ff11c914165aa82b30ca222244b88ae3129a2a2458288f713e614144ef426d81862d54159872f12aa21b44c58a8913fa0b640a687690e5a1e940618a4f06ae0c1413689050d0e0a12397c0c316aa0acc328888912e22b8c5448af7029a1dac39787d513f61204264845109fa275257bc97111120b644fe465185662b2426685cd16322c2c3288af696d30be436b4b67866a0a12421c73710861b8a5b2c1df06660a02590c2bf0b9a2cfa574cb211289293e574814c8227009452780c3024a044c4498b571166214c44f8a890cf2229c05f8acf000d2d8e059826696c3214c44f800696af214c44f8a8916ae229c5afcb5b06022d7633e88b496b70ad413380b3000d2d5e15a8b28949f044c09280c3004e008c5618b5712aa21b45274b578186008c1598b571592009c0898ac30cf2257c43b8a8913fa0c045acc67513792d5e01180270186044c56182b3118a2b2433c88ca95870acc5aa80b9023e2b0c2668ad5111225c45448971111219f44fe830113e52d5615988c310ae232446288d7099a17345648af696a71abc35883e496a3147417f86d6969f2a4c41b4b4d865e0cc40314b4b8c86162c559cab310052d261908284968f077c0314b43898a2d0a5a2c6810df61a8a5a1c0bb023d2d0612281fe967f13343554b3d84ba001a59dc22900c51ff601087fc965f20ec3b44113804e009408988a1165e173459c4b2f804a044c5978b39965622ca59bc679114d2cd62f284f10da52cce346833d05092cc61fe83fb0da52cbe012811310a6227c01388a1024a030c037806b001600340118a89056a2ca4596c8a510a6227c4538af70902131c45584fd16472a842284af7856a1aa44ad8afe95e31ab43694ae994ae0d6a3fec95b0d51044e08980c3004e008c3fe886d05662b2456ec67910ed1ff608981250186009c3fe8955149f2a245278acb85662ca24fdc9fb023d0b5e35c82d6958f0e54347847a947b28f41ad47fd8566044c33b81130186008c56543618cf226d2089c06d004e0034004802302260d8443685cd11110d861b0895513162a244fe82d90ffa23921b0c2b3018617341b089de8227030c01380230ca2044a4adc6830d0a0e6a3b6cb2315fd19461598869004221b44448ac9099a2bfa089c0230012002c032802700d6030c092811315e20acc1a3814700da19444aa88e513162b1c54489fd130a14144c6800704ca046c08f809f0996198c0e58a3700ba1c34128465180460024006800b00ca009c03580c302262bc4159834700da2bdc173895b06c2051c26686510242094402e81cb099a047c56e86a915b21414341876c92b70acc5744651899a2b244ad86ab0d5219443418685078e0f141ba839a95e32b0c15981ff003e2bc433f8b2c8adb15b40e54b2d83fe007c574c96915d2277a578c2b315aa2b7408f4113824a030c012811315e12c9626086ab0d521c7438d868316492cae33b88ac96532a6c0038265159d2c9e1b6817d06c92c96342839b16470f141e1838708812c8656c894e963f07042658120963b0cb434686f09637001c58cc37506ee0f0a4adc3d312b61044209838b07812c5e33b8acb8cf22b2a58ac32500c52c360ef8b0d06522c4e33282888ffb17242e1898513121ff44c349ff90da25544ff47d38fa61542588c223161f05f40314b0d86520a02585c41108260f12584c4cd15ad1dc639a87708227030c036806b004e002c004802302262c1e4aa886d127623944ffca8912aa21b4582898d0cea27fa582c2fd13f927fe4368955158e27f417e898d0a0a2612089c0c3004e008c08989ff11c12b96121806293ff0ae442c88e313fe2b94580c67911ed044e061806d00d6019400580090046044a3fdc83b0ff5044e58081130b9a0acc33b83609607080416a43618cfe2b8a089cb0105662b240a3836106ea0ddc1ea895b07be257c49c83c30782141426489750a42110417e87150dae092c1b6866b0226099a1b0cb010cee0d823b6c9e90ffa27ba1b0c3611605141617685f70a0a1db410843618566007c431836111112c0e33f82b315922b9c4ff89ba9603) (ReplayFast.packedGroup 6 0x165a392c0cd08cd0b4e169805080031c94000479f8f5e1e7a3cdc8450f352c460418b10902b039414247c38d760b3a1e8c3d10c361f0c41a88149817149423a4c098d26039c1424c078cd61bca272c4e509c21bca602c01d003e2244346828a97e3037c23b481792462fc2299c5330a622aba3a3c1d503fd11f602b8055068911de23b866308f90b4e40b8746859b0b4c33582cc89cf139427382d0980724a449a852b124d0e2e1ba838a9803105c209859e968f0a1414180db168d2ffe195832900c52b961248ae48bbb1a3437a86f3082e19ac2ee828303c618aa5fec33b067a018a5fdc0df02411bde01780888deb1bdc32f86f497f3105c208865a97ef09240314bf58bee17d44ee4bf38846190a5f8c85f00c52fbe2ef820897db09345f5c03103fd1ec641387b097d300cc0ff43c7899a173401983c697cf16b41c78be587462f8e23287d90f752bee066819708ce154c3edcafb0fb52f8632f8bdf8bfe1b4a586c2a116192f7623d847d0892151a5edc07d022200d256fc5c915bd2f6646d8bd785ce23ea3e3c7c707a12f5633a89f495231a1c5484bd38b9a1aa42608b3a96b727dc59ec67b13c529163c58a4506a925e64bc8891167a0bd45ad4a91853e2a425e8c10514760d6a5e7c5cd0d452f3615d8ad69797198c22c4bc98a3a116a5e3c4430952116a5e2c50909dd2f0e21283a6961f0a1c142822d161d2f062ef8656977f19d44fb4afd83da0a02415c4230d2e2bf441543c3899a173401983c297730a3c1838351176f29143c54bb18b8e131c3554b53819203143944b3b8cfa26fa54dc89112f2001a54cc4b10d4d28d632f8a2f8e3628fa3c5c0cd04e91d7e1c7858a8eb3197c25e871d0d4d1cc6448897917462a644df4263905a1d6208ac6ad13c61ab44d786af12f22e8c4df8a3516a61acc49a8669022a0b643c583fd11f6117c1708bb8822b1ab45d189bf0e6227644bc89af16a604544f885ff145e098c39bc67713e90456356873113b22edc45b8115135e1abc4bc8ba3137e28d45a988910cd21cdc3c583fd11f6116424084bd13ea16c44018bc112a11cd639a875e900708f414a8a3c8e6f1ab439889d9176e22dc08a8ba3137e0bf44a888fb047a098c4fa85b1052a28f424084a51676263a131c6690cbe12f451c82630d4d1cc608a86ad174626fc3598935112225e43358bbf13ea2f145e185cd0b8617244c789e313d627c421182b5156a2a6c4e682d905fa0e3c4a888fb0be608f4321881b103e1cdc39888030f52162c1ab81d517611d0e3a18050978b168c5e1c6ad177e27d432f8a36978319ac1568a9a977f1ab40a24bbd871e161a5ddc2bf14a12ede3568ba3137e19a44d786af12f228d405e845b098a284e4fa81458cee278a08ac6ad135e1abc4bc8ba3137e28d45a9866b031a04540a288b7176e276450988db033a25445dac2fd017a099a509c6ad12f226bc5a98ba3137e1abc51a8145116e19a405d845f07fa0c043c54145822a1ab45d189bf0cd605144a8819511b6100e1808169817e099a0a2c6ad0d5e1ac43598979135e2d4c5d189bf146a04540a289d902d20bf43c541698d5a25e44d78b53174626fc3578a35031a2ed425381150d621b241fc83670ae6062c2a44145831a26bc4bc81970342236c4a88a1305fe0d9c2018169030605b404a8144822b1ab45d189bf12f226bc5a9811507fa1e2c17e83010566254446d8195116d045635689af0d5e25e45d189bf146a19a422f8115116e02fc15688db032a25425dcc0bf11b52ed63348bb4822b19a422c811508bd2ede33484bf176b15dc1fa8458943f1cdc0668a1e976717043514bb18cd6197c18283070506246a5d7c42b00a21f2c4198740975b078c1414a3d947a1a5a517c713145d2eae32f8ba98e221a925d3c2b10d492e96049826697471ab45d0c67f13c52e7e5538556973b1c3452c4b9b8e1e27625ccc4230aad2e5e0728286972b0b745ca47c58f8a0f425cac19506a92e4e06f847a972317345c7c4cd0d512e3624c81a102012dfe04c8b7e971712541c084509427284c17f86da9713037c1424b8789721a9a5c2c2ab1707132c3534b818496197259dc6ad12f226bc5a986af0cd22cea5bfc18102891d763fa875c96fb0a1c14180c3060a04041a88a3b94761d623a5c1af0e952dee06f8286945f1b6c36a86af145d2de6522835296db14245b64b778c1e14ac320846510361f6642287d896eb096419082d096e702542738140964706f41248b2296e305fc041806296df19dc4684b6d888a117a5b5c2fd0b1d2d7e30f85fd0ca52d6606d806291870c4c1a948579186215c0034b578bba19ca5aac24500c52af655e8272967728d45944b37865a1bc2596c5cb0cb92ca61c38458964b0bf436b4247849e091c0314b23855e0daa58ac083044a018a583c60f0a561b92582c24113fb10a4321489f873617141cb41cf830604fa0e4c1c900aa073a035c06d00d60d623eac18509da151a399c3a500de0e8a2b6c22f044a07fa136c82d0fa9044e0bd856c804f0c6c13a4025804a09b4013802300ca044c4fe88b3113e1cca544c22d03fd227e012826d00460194013811313fa22cc44d8853113e2a2415682fd15362cda573c60f0c712b7634982848b1f1c042c74acb872a11fa4fec89b114a214c44f88a10b9a0aec592895f914e255633f88ac8edf))) (q (q (ReplayFast.packedGroup 6 0x1a1c5244ab99572153a65bc8b916c61f8a617c687185d32d6072844b158d1f5e3bc87d69967095c3fa418f824e063c0a74ab18c8618ec214841f156132c618d8caf8e5e32b653d878a86331c1c52e431786320c5c3a244df8256137a655c8d301661f9a0b8c30b02e20d52654c5031195329e059882082e305c41634c8f8192323a652c61f0d6a1bba651c1d50505325629d8c949943095c5b04c9f86361b8230bc6170dc11c264ee89cf0e12278a64ec4a512fd326e30686e095ef0cb457b4c9984ae209a64bc99b12ce21fc5574c95895e15c2649c4490ce532460ca880295971a3c565419383260d52647c31904e932364d580051011322e0d08354906b264c41a4c1593ba26742ff8c14991307542c44c8781860a12533c8a50d5e1ac45334c8585ba06741aa4c8381662d82640c4f30aa531fe00a8013020931f617e8301117d31ee129829904cd31e6204840f0c810fa61f583e908a131de18088b898eb0de41bd867298e71024206855489bf13cc29484de98af14bc62b4c71863a184c3704a998d0a2a62637c6090b3131b6066852b18711e0618383550f46290c3cd8a93004e09cc16282c718d21b8c37080c5019208740e884dd025a07743c0876498d70c343714c69861a306a633c0f508d130760cb84fd0846307262dc4c718b5319616d88f898c7099c630c0b31011317e1828a90974b094c1418287155a0d745d24c5d8b8212d43544c5b8b821aa262cc60f0dbd315e18f86e298ab269c36d86d70bfa17fc358896a98a72a7431d4c51861a2e52627c6090de1313618086d698971a1c15286a4982324fc6084c498d021a1c48d40e781ce11ea623c207155d3116186872e988717543154c4185060a1c0c38c3f812603aa61ec1a1032a233a61dc909000a209a61cc499171a119c61bc7d90ea9039e073854708e9307660e8640986b1fcc4114c3381661faa618c09d0ce530be14f86a8985b1cbc4864c2b8dbe30a653a8464984f13cc27c87c6984b0c34611c353184329a460d4c1f884a106c60b4c1d90461fcc2ab4c1b8c1e1b8260cc7450f660e4260bc5290a5e2aba0e9c20503a5305600287e498271c4437d8950982300143f54bef81661fd25f6c4b50d451d6e3bc875a978b20445b1c25716c52ece20f8aae96331a0c5d94adb8e1a29e62dd86a494cf00145b04975800a247a4b8c00510ad25b618285250de525ae00287f492d31c44387894492cb080c39449638f9211a24adc23d0c8524e649c88b905b622f24acc6830d0a271249cc2dd05ce237a481c2fd0562099a471c6890c4e165a44fc181013203ba439c66908b521c61b787a10e5121a64348a67114121a624784a51151219e23b84790d1e0e6216bc259066a0b5a432c40107fa117a42cc6bd10760b42422c67108bd166e2cd86610b3d20ee09e83de906b0014410483386ea117a416c69114f120ae24f882a8e5b016439647fd88261ff2003c885000d204643e88109013223440447f591121fd2413c85d12051fae43187ea904321dc56d47e990f61fa23f3c8830fcd1f9644087e48fc721643f1481f8d622f123efc413113d0f9643983e48f4321c43ef401180221e821bbc02106ed0dbe433836e9027104c4ad439b88260e6a1cbc413072d0e6620983988727102c1c9439188160e421c9c37307250e461b9839087cb21a41f24005800a0f92003c96d000d20464b28006901325d400347f592e2001a3f5c939000d1fa64b180068fcf25ac00347e592d2001a3f1c8e3000d1f7e4ac80068f43219400343df87be001a1bbc377000d0dbe1b7800686f30de400343d587aa001a1bac375000d0dee1bd80068f0b1e843c247778f421dda3b3c7a10ecd1cee3d0873a80a31fac02847b78fd61fa23bfc8270efd1ece41387b6829b20d40a64001906a000239fc8350e7d1d0641987408f5f20cc3d940918f5e02423c6c7af0f191ef641687bc8e9f20ec3a7474d90761d323a4c7f50e911f263fa87de8f831fd43e0477590421dd21f9c82107e501de41080768f7f208440f477b904220223bcc8210f7d137e42284de83a721140e945d39026174a3bac8110ba5137e3f184de8ee71f9c26f474f8fca137a1f9c7c907e5074e3bc81d28e9b1dec0e941778ee605da3a4c77502ed02463a7809080ef1d3403b40518e9201423a0c74100a11d163a280508edb2c643b64a79853629e25a3c2a7168d2d4e00a8b5287a3103c1e8482b8b6e20aa396c05f0e592bfe58c8afe8e73004c39c4725890e1c923fec3770ff92c2615e8b0897b7172c5f64bc5888a2f125afc6fd16bd227e1bb889e96cb09645b24113810a044a58fc2bd163d076e00b81da83bb005c0ee442b881210aa30dc40f0c3514d62068534870b0dc41c2402d802600b21c9c01907250e4600c839081a7005406940d1802a03425d8c719176128d615d8a34962b105c58a4b71882a2dc24adc37712b500d600d8034887f104421f443d882210f2220c411088110ee208843a81d7007407540ef803a03ba074c01d01d103b600e80ec8c57105c31541e7803e079a2a3c4150a8d0e261ba83888c5b105c316457b86f615ea2a4c4150a91151620a854487370ddc1cd439786ee0e5a317c4170c5d0e661bb8398845708ac5f747318d5a1cc25b9c01b17b5055e0ab8b728fab10543ea4a87803a2a1a607c32d0e160daa606c68f072a) (ReplayFast.packedGroup 6 0xb9446d4c938d6e1a2c6494dc985c20b1a6e3c4f70a52154a6e2c2b90492090c5ff806301b60a220f2c69103c9370e15380db02413706091817b023d36fe3bf87449b7b085c10a85889b77147c2ff86d89b6f06e46db4db98c3a15e42cc4db78352018a6dac2ad06d936ce196868d06ce0d946038b149b63172c32d4daf80620f026d6c4ab0d5136ae25a8a189b531a0c2e18a368e8f110c255845a84ef1d1c13b4da783420d6a6d2c6810e0a1a8a6d1c685146d2dc6124824304960aec3408707169a0d9c5b886f30dea1ad468b862a9b4316946be4d9f856a1a9a6cec615155d35d62e48d749b3729a46454d9985761c743554c5d8d0631726cbc37d08b1365638e8a989acb0ac46b24d93819a12441c784690fc21e5c13b4d918a7611d423b8669089603a40c386f29b1f095c48f4d8d8f2e1e2a6c5c1a10e5e04146c4c735109d361e3718ab70aa5361622184ab0d0a337c54f8d3f0312116c27085469b0703346c0c38f08d129ae05f8a6a98a7314c3704d7f8a7612c423b4d7d9836183c6294d7b8c1e2a4c65d4d798d0a35326bbca93183535d634087030d4935ce3ec84689ae31a043818a589adf1a043828a7e9adb172438d86aa9ad706d405d811c9ad3198c22e458d8c1e16326b3c6810e0e29426b2c6811ac71c1c3534d618a5a149c5574ce7997e06846734d5f8d0e0aa451f4d5d8d0e19ac35a86b70506151437a85910b9218aa603c17b02fe301a6adc4710509351634382a91a8930ae1c78c2a9ab31f642324d578b9a355626086a88c27184c3068aae9aa7108c2d68ae69aa3065c530459f8b86167a6a7c6eb04620d023ebc7d70751353625a8d448b1b306c54a858c9a9716b41c783a68fb71f6c2324d498b4a183c2c34bbd8c1e2ef25acc54707ae13845ac4d478a4a29926a2c5cd0d512e3e15b8b8e99f3171c67c4c07980e0a126a1c2e906a52e0e5c1846a9a83108c2aa4d3f88f611d40c4809301d134f655385549a7711dc23d8bdd0ce2062c6044a7785060a1c18280c314ed1cf61cd84b5073101063a0873d008134e61a082849a6f0c041334d358c1e32ea699c3a30b0e291c3dd4d31862a08e41ac4d2f88861162696c0b904cd34ae55b85549a530e3c6144d278b861aa2692c5790ce5348e12d83769a43142422d4bb388522eca68fcab71975089632e8653044a18ba68ec48d19162a143d14d1b8b9a28da68cca9d160d345e34185c30d49345655986409a271bbc3788525060a155455383589a2314943774d0f8be618ea686c6b10a121b5a685c4950aad2ace55985869a13161c683c80b0f921192550c0a9032e13f45504d058372340e124836c9a031abc36a4bed8d0a2fb267fc17f0a9133f625e86a694fb13f42118495033a29f2648c939192133ee2338c37020133e626386a299d71c3c65c485f90be24ac33f8925016e247a61ac6810d5a19ca601c1970201217e42f89250cfe24aa5f3ca930e5d2e0e3e4880a96ef1bec3784a7f856e2e0a4bac5110e1e1b5a496c5d50da9217e42f8447123d217e495867b126633ac498892310be2f9c5b6845f0a3225d4496891d14fe240a496c92b0cf624cc5f3845f12462db428c897510be24b453fc25707c129f62ab8c350c8524b65bb88fd19d624c45f3845d098a2264147892b056a29f433d893312462db422f851912ea1abc51c89290a3a22f40cb84ab124e1304490867304ce15e416c86cf125a237c51f838f125e285411e8a7f0fc12dde4958ceb12620ad453e867b1266248c5f38b6d08be14644ba86af08ba12ac49384c1124214742628481147224a442f8253120619cc133891d039215e4367804911be24b43528a3f0b520e3c0f781fd03ee24bc21d82830112108c11e8bfd16ee24d253ecceb12622f9c22e84ab124e131444c892b0cf624cc51c86650d021a1c4818935180623f453e891c97cf33ac498892b0cf624cc5f384c108b633de15a8a190b9a199435586cf04cd33d637d86a697cf33c4675893117ce24ac33d89331472217c255839719ea33ac49884ab124e131444c892b0cf624cc49187110df61a7c386891d126a300c53e882d11f933d65f3838919d624c42558927098a2264495867b126628e4598866b0d5a04544818c03123a29f447e8cf38b8629225f3c92119d624c4495867b126628e4494892d19e6249c244838f17ce197c3568935180630ac3078b9d125d33ce2558cf188b60fec1c44be7924224ac1be89290cf624cc675893108c612245f3892f0e1a33be5988388997b0ad456f4be7924e0e3c49484230b5a2f9c1d1852518061eec34086fb148e32f43774ced818614944334ceb8cee24aa674c4c308b932fe16f8cbe9433173450c4ce7847a17d4672c35719c7190c670c7bf0f51337e34284ab14c93376116822f0de1089e113820899b7097409a82d096ab09345aa4cd98d0e0a94353472980521ca266bc67f13c1335617388f899a7094c5488287060a07541ac85890ef61ea25a4c25305051cfe12c8b4882e703340804043829e054c0b980430e7e1d0a550caa1171533462f988f8999f05ec0744b598712116204dc09b01dd07961518bff05060a140f28b58999b094c14e82869997096c1ba4cc9819a124c13c8cc78f2a33163e4846699871b7c54e86389983098c3f84cbf85d2237a65ec6090b0d32ee29586de99731a1425886a29493)) (q (ReplayFast.packedGroup 6 0x38d271fc5cd146e1a0435584c71a2e29244a889f11c6b092c71f81ff17b60ef432d865d0baa18bc02e82311c6938fe6f981e7086e01741168e3586d60d9417d81c686970d2c71d867b1c6937be33d89dc86970d2c6f788b10e1a22d26f7c34b0b9a0a3c71f8c2f1bde245271fc34b0982393c66b870d1bbb19fc4ee4d4d84a60c3442f8c6385ea318a25ac9d70e1a274a1a5c67b115a0a3414789110d0e355c721415f851a37740af84b50d0e355c6a68e3f069626c472ac67f13850d2e14686871aae0d2c4ee89b50e1a394e33e89e086970d2c5d7c67b069e1c346b889f6869f27bc37d89f086970a343438d5706961b0433f8e4e86970a342e68c2f0d0e355c2638e470cf614ac2e68c2f09020e7471d888b135223e41a5834f046a08ec397884d0f921fcc23385550aa6032c1f58bae9ca30ff41c54e4f937a1c344dc4e478cfe26ca71fc5cd096a30bc2638481051a1a1c6a6825302be08cc70f86310766391c5d28e3d1c7e392c36e871f1c9a29dc4b4823d11dd39364a1823d11d9392e600823d1826253a600c8f90df623ea53bc52b1802183c0ea8a769c93250411e88ea974b094c34383470e0e1c445d28e2713ee27844e589e903aa3002723c28d096a1a1c722cd571c31390e33e89b49c830bec63d4e3f929208f44794e3d928e08f44784c018c1e37946628807018621241428305160d0ece2e686870d52078c0ff83b30b362d5c6004e3b9c761c6c38889ee9c77252c386894e9c73380c4a88703129538de38c871d129538d64a3871b13b938b64f2871b129137d64a1871b138d12d614685cd0466387c6ee84b51bea0d1c1a5834f051e376c4858827176235c42608d57088e243c7128dd71c56123429584f11b0d37d625a815f051a17341198e1f1bba38b471984c11bea1fac38888089c67250438889bc9beb173435486850d02198c71580b7152e13c467b89cb1232253c4fb871d05f60bbc71388d910be123429581971be938b6716871d1c6319ec4a34e2d9c5a38be2608e149c5b0a3435486810d061a146f68e2d0cf6270a716ce15167a1234146867b0fca24444ed8947152e1c6c17d82ef13ba234442f8dd50636306a715c45b08b202dc1ba4ded8cf6273a25ac15f1bba173422684b51bda19f4714c44d051a1aa43428de31866152c6cc8ae89bdb0a3c6ed870d1bda246225ac15f1bba120426384b50cfa30cc1478ddb1bdf1c3448c4c33889a389c708871112861c4460988ff0fd614ac12b8c331bde22fa713c96913ad376e1478dda9c4b2544147891a9c471784114c2290411388612b82ed04ce02cc45f4ded851e37b270fc01b003e07fa70eca850fd9057e0af85cd051a1aac70dc4c11c3319f470ac67b1369383e33e894082bf173414686ab0982377470c828f02be29764a08a4d8cfe251a0afc15f0b9a0a3435584c1098e29741198e0f0cca1a1c708865f149a0bf44818e1501821b5404a832305aa17641044e198b9a0a3435584c11c1e1a1c70bce131215385652682fd08fa0db40be81c69c2719fc488415f8b9a0a3435584c11c1e19943438e1102be0c0413380b3104d057e6ee85cd051a1aac26082331c1e1994708865f051e30cc17f86d706da057c4814c33851a0c0461982669c23335c4de4e0f8b9a0a343524a5d8b9a0a3452e4e0d8df61a92703c707146d37767038ddd1c1722d4704c67b11593776388870d113637744584e078b9a0a3435584c112bd38160f381fe9c071c1c38d89f09c03251438d89d29bff250438d89b89bfb26cc4de88cb0a56140c6c34ca9816632a262fcc5f1b0d37ee27e8d869bf31aa46fc86a494f7033418d827b14f61cba6fcc4c70e3d37de20b84150ddd37d618d8d869be7197432d822f0baa18ba6f8c1c706d537be27e8afa9bdb19f44854cc58a56183c6f28cc5101537ae3418959091a274213dc31b04f537a624086ab15ae25a424689429bcf1aac44d88b7115222bc4568d990e3622ac458860f19762a546f2c5a50b11378e2408ddf1b32250444d84871285377e6ef8de1136612344d84de18932121c4e04ddf914e22ac24188a89bbb08f444a4ddb91ba08f448a4dd78d0e1a14486828f115124c617b82fd12620c344a64d278d1a1a4c4fa852b139106060c080ea8c9b345c0f185c30b26349c600864d03fd2d5e12d828304621bac143809d1a4e2d5c3164b9784b62e5a693c66f0af20a0c375862c88e7078c2e1859f0b3211cc33782869803006c0f185c30b3a199c3378c7496b7170c35481e304a60a1c00e8b5b171e11cc6004b8f83c6094c143801d0b862ab45c78397180316743338c7496b7078c1298283050e061c00e85c30d52345c600809301ca035c1338ba51a4e25c40ff8dd70b3e2d6c6a74dd787660e5a5adc5c303c6094c143801d1802345c06b80e5174a0a0c04982671a4e25c40ff81870d52120419982f700c600c41cb859f105a182438c8dd31bae2d6a6ecc67b13ed375e1298283060a375c4eb89cb0a5629da6ebc6e11bab21343f9867b115a273c4e181970a5629826e9c8d11ba319ec46c4d278df60cd4181497184a6078c1418287030e2d54111809304ce039468b85c3105a0d041cb82f718b61c7a464c8c912e12c4e3418d2685032c4c1404d09871e12242958d08957f1c5455f4dcf851e230a6e6c9a70bfe17f44b54dcb8d661af464642e5926a) (ReplayFast.packedGroup 6 0x100434083e30baa14843778ab50a8918a637d86291c15331622383789073140c0ce88388e7b33c422e46298c52057c146873d1989334600e801f050d1cf632682530b861c1438386fb0d021b740f7828705060c1419a8baf0126099c16c873c998b1c1c37d8ba48c531c1c37d815f051a19343148ba5974a2d2a650c1970a0620e62ab88390d852e965d28e3098bf0b647104ba5851e19ec4884b4b92320a3c4a746ed92760a3c48246298d021aa438287070df61b7412986ed050e0a0c00e8305066a2ebc5d280e504ce0e5c16c86290e7b1cf40a5867b128e273c47889db084616b4673473d9c96253c4c689d713d2278460081a106ae108c2d685f319c51bb638286fb0d02007c0f1873d175e2d2c26880e508962a44376847e96971bec383870503c6075436e84ab18be392c4c689d713d2278460089cb08460e3c2d685f31695317e0f181d50e0a1c1c0a5867b139e270c47889db1c7a108c2fa838f0b5a2d2a5d7ccc510110cee0ef833b05052e963828681000602dc04b8093016613445488b5b0dda1cf423f464d8e0619344ee4b5d816e001a326c6dd175d18a6381868103c6166c2ce8b570c52193256cc5db0ce52b5e223809308bd2ae60f18286830302640c0497183c616641a5c283050e061c6a7431f83a2076a18ac3150c321b8214bc0e11665057e1468d79052e22a40af85cd063e22dc1a588b50f3222ac1d9835d115a2d8405b89598cfe229a1d9c2fd0766226a3ccc4c715b10ece1808a6f033a224a1a5c297063e22dc1a5815f0b9a0ecc45584c71b3230bc50c889b112e1a0c18988af115a17bc6d043b3852e0c7c45b86c1051a35e41a5863102be17342a5867d114e13046ab86ab185e1a0c38f8897115e0d1c456860f0b4a379c2f7826b18a50d766508266863f0a3414b85cd0d02355c35288a70df62d7214bc28d0b9a0ecc4ac86871492355c14b8c13063e0c6468f89f6863f383c6f142978b9a256461784c709020a343438d5707660d2c3188d790dba0a5c4a18df91282251418f8c5f032e1fac5b188be863f14ac3438c7d060213f40cb8b5b0aa625246bd87ec852f0ecc34a895904d20a5c3cc85cd185e131c2408a49051a1a1c6ab8253069635e45d48ad705f60bbc1ae8b5b10be0a140618ba519a226f44d8899110ea26dc46589710a56183c281831d063e2ae421482d299a319f44e589e90a56183c2338a750dbd2e964d9867d1c4d2b5e14685cd12b21a1c5d48c2f098e12045248d57069635e463d8ad716b603040018e1b17492b5e63d8ca70cfa31824acc3b3069618c42e6828d12b234646f1831919a227dc6098bab164a0bf456b86d50802130430183e315362d8c2904de392a2253c6eac6811c1934664ac83b3051a34647078d1f8b9a0c6459d4d19851a355c619c68116792ba654b8a9a92b30a3457489590cfa242c6ab86631cc9256657483b306960a3461989591c6133462e68e2892e3232c4d981971bf925664b8866512b2099c66280b71c29331633d87e492b335e42e682fb05de217c18d8e2f0d0636646f68cc51bd625644698dd50e5d331633d8c1b138623442468dd4986719f45744afb96c61fa2574c3b3051a35e42e68ae91aae1a9450c8de31c66131c6194ae986960ecc68f863102be173414686650cbe2bec6688ae915ae131c7394ae9851a33442e68d791bd21a0c4a189411292238406684c10c1e2ba44a385a5198a17cc1358d190c7539ce2e68711164a0bf456b89030daa13042008ca71cbb39743014cd18d060a346bc85cd139626f44a789e9019a130430786ab1b32389c4f0848d0b4a33141358b0710961efc668863a95f72bec66b4e29898e366257dc5cd07660a346bc844d1bc60d2c68f8afb1c521aaa57dc44d0d06197c33286311af2131c34c8e731cc2375c57d4e738cbe250c59282fd0daa10043f4860316c639761f1852095f70334295846714e6212457d8c7d04ce1b7c3078caa9baf13c427e8c7d0dad347e1468d790b9a23fc48689190e222b5c71a84c1098e242c48781971a3d0ece1a5828d1af20a3c72e8dd70766198c343890b1ccb130442e8e2b104e244405b8cf71cc90ece2e68d570d4a28644858481098e26cc1d989b712e226f437d89bf04a629dc4da4e7184561be24b8cd571c290ece2e686a51aae264c43b83470c6235e41d98b8f12e21bec737c9b50cf626f26ebc28d1bae355c4d84e5d851a35e472e8e549cdb19f44e54e5d851a397433e85cd0d021a9437d8cd69cd717cc4f04e698bde23c2731c2f504cd3976147828d1cba398a610cc2106ad398e2e68e630d0e243c2638ad91ccf2444732c67b1231398e50c84c71cc319fc4e74e5d97420d2c0d083470c620a346bc815f0b9a39743438df918be29be16c82f710be31141868a6e98bf094c3438487051a099c62f8e5f14ee32ac5ad8b63171d397e3f280b311a1317e2958487089a051c27e80c10126317a72ec52b0cfa0684243828f051a246471a80a909fa154c3fb8d870ee20c141a4830d029e217c0928e5b8d66095417b82d09c6b22ec1808e1791762d8c4134d1f8a56121c1468a371a2e197c4898e590c1e347c2a9434b8b9a0d2c71a828d0d561304524895f051e385a72cc4f109fa313445d4e358b9a0d2c14686ab098229742e686ab098238d472bcddd137138d62e68a370d021aac2638d171492)))) (q (q (q (ReplayFast.packedGroup 6 0x1d342d4868501f20e3c00b865f0d561204304861900a2076c07a81d10f1208342f285f70ca6246436a86d30ac61cce4af8da08a630b641738e1681eb1ef45398733074a14cc07a40518efa1e0c0a680510a622f8c399426b871e1204066826b0cfe357425e8da10a5611ac53988490dc52e2e1bf83831451297e431885d051e214a510c93f114a0a3c48448078b920b8c6af8a370d0a0a3468b86ab01ee057c51088ad114222dc45488af1136225c2d4838f0626162c40388490e5e28fe67888aa9443120437680f91c4a15841c7874d0b5219fc2c58d5d101612f43e48da113f714ac232495f851e06844888a6f100b19ec5a547d7850e061c141476f831611fa314c6290d062962314c5c9051a1aac31484bd05c629244af8d5d0cfe1d364a3828f122118a62e4828d01ee057c524803485c7172407b815f051a1c6c12586ab1a2e357c1718035806a195432d83f9087a015c3a640358c52197401a862f07b210f43a6c0811c0918a62ea862f006b015c01a856c810b195432d83f9010a10f2171c24b05c607fc01a8057144210e431785d50cb90b8e1258df30ad20dac07dc22d03cd03de1468d7505c603dc314828d110a268c4f78ce3051a18a407b82e313de345c34086a70ede057c4a5828f01f62452171c0f703e319ec6b889dc81ef1dbc14686810c52057c35286a701ee0b8c3a68947051e24440f88253130a168c34089cf084607bc14188f1060a0cd4673474d8cf603da2b0c949051e244a171c0f70c521dbc0af82e28abf19fc4c942e3851a1a04353867b05c50ea60eb82050b161d3440242e389020a344c28881133a23c42fa83a916e20db41b2832f064e297c6db885f139e23441718a3e8753120416c82fb11a228fc4e781f1897a390a07bc28d0c5203dc440899d13c2338c14686810c5203dc4f08d170d4e18c43b7815f128e0a3c48880fb8abe12c42558561187d03de14686810c521a9c35285a31a2e1dbc0af81f1180e356c37680f701f203ec47f83a9128a12f43e9c67f1ab90ea64a4838f0d5a1204318854b09a235ec1d486ef0c12161c40589fb12910ea62928545166e062c62740fb851a345c07b80f90d5a1a0435285a30d4e18c41478913071e19fc48584bd1b42108c6cc86311bb6345207cc943051e243207bc6ad051a1a0435384810d4a168c31884b1095630fc2928d5d1b4203dc72c828f1bad03de21180f701f203ec3e98b8a81ef108c1c087d7075203dc3de87f10aa13686487828f12891f5e1c084230fae2e2a6aec90b051e250261fc6ad0de61bbc1188c3e9ab71ab414686291a2e1a04353863102be094c2af833b096212ac2b086ef187f18ac1ec83e30baa1b4c36a83010a41158634086a704a61a9423881ef050d03d607a846a8abf1a043568df71a2e1a9c35282530ac2099c18081ef03ee07f41418287067a00740758bfd013a19cc2bd83d907c6176c02486ef0abe15122b0c68104a61ab468b86a71ab60cf461f8287003e357463a455f8ac2157c0444d5d8d5a02dc04b84d10ce615ec2ed85d70dde15643694d5b8d02094c19d8a910bba062461f4c0783e218a414686810d4a1a9c3b7815f131a253c5a58253180e07bc1414c07860a0cd442f8c65180d347e2f982889a3303944044c078b46301c47c4ce5816e2022603c23d0be60a244eb84bd0b1f19fc4de42898342108c67241f1851a18a468b863103e20a241978331064e163c44689ab169a301c66b89bd156a303c076868104ca097c4048acf02860f8c35b8a718af629c2607ca971011301e17d8d048b1f0a3434086a70c621ab46fb82fd0b1e1b5c36a80530802180c1f185d50dde15642a284ab17ef19fc56849fb871e1f2450a492d8b0e11ac26dc6091a210a2614686290c6207c434086a70ede057c144824306ca0dac26d86ad05fe1bcc2b08c0689b70a34314824306ca1a0435382fb180e12f470842898d0218c41468d170d4e120435285a30dba0a2408a89fb0d6a1adc44589a912e626344f4891910be18ac64686f507ce149449689cb071e033459b846b0c1618443f087dd0fb21e7c3bc877b0fda19fc2c589bd04d61d644eb8545084605bc0bf83a706ce00ac07d82d9155e154426d82c6925b1a045fb86a685131a04318828d1a2e0a2435384810d4a168c37986f10a4a1824496898d13d2246459b89cb17ef12ac7084b37871e03345c18586925b1a046fb828d19c50a2602d888d0d5a1bc417e892d0c5507c6340832d03e2007400f828883e30cb434086a7181e177420a86a517ee2cdc6db81f106d5303e196805d161a0cec335825b0de611c40754bf78d021a9c54c8bf700ba2c3419d825b01d52fde19685dd082a158429e8bf7181d2cde1968c070bba105459b4c0780ae01741218df0966f0cb434086a50bba2cdc0f8c24903e2018c0c48280966f0cb42ee86810d4e1a941b58c07166e19ac6ad8d5c966f1a04196836b180e177468b86a7166e18ac1f1854508e22a42650c4a1147f108c650476f851a18a468b88af0d0228fc0af8e09116a22b44588d190ede228445888ab08461ab4456828d0d021a942d1867f114e2ad4454838f1a3e366630486f10dde062c2a28d7b87ae0f8c28486030da5347e55986389a330a3434086a719e312f44ac4ce385fa163e35686810d4e28fc5b8858f0dae0db41b284010ace05f45a68d050c06) (ReplayFast.packedGroup 6 0x1b5a67cc65b07f2195235ec71b0d7933de2ff8c3a99e308c432c4ce78bfa1b6a35ec2bb04960db209bc6bd026e0b423e1c5d90f850c8e19182d099c71b546dd850d0bfa30ea669c5fd0da933264f183131221210e64588430f4532a605c8e628f1f1e3c13a4ca7860a0c1c37986b910bd3246082878f04f132262218d3f0e7931be0ea8c6e9907132c15f880098f300d43514c6d822a319e28486d298cb0ae4017811a98b70a7c62d4a77890629da3c0c28f0f011a660158698986738e46194c5f852633221d9c5c3076504f6001813c96b71a445ad46078826105c2cd46018c020f643034c5b8d0e334a558cc791561313e2958d1c9893051c6484c1d8936307234cc4a10d3130ce5908e3e97170dc45c54b3789222cda60fc40d183d2d5e3488b568c27103c3094bb388122eca438c40d1ac114ce2068532802300444384c17881a305a3b6cb0b0ed914c63368530980f0ba462f483985d620e2399c2a10e65300e1478c6c81cf1a4c0734b0f99a22c3a1d9c2a907652ef62d28bbc97c712146c1413d8d7a04f25ebc2a916250cee346833a96b70aa45ad40f581e203d25c9c69317252e9638c8cf88b3f1a0c2cf4b978d06316a5c7c2df18c91cb602a872c955b1a1c6934aa18d262e5a239c69308e52a2e71b8e0094e30af46b34a5f817e329a510c0b91905238e2bc88e292d7269c4b549798d76372a4b4c2551b1d1f7e01087de90270084409439b80420e6a1ccc02107310d2e0ea834a92bf17340198afe806b1a0401a8877974226fa403c9f11c721d6e2e486aa8d3310940cf83a70eb6041212ecdc101dd00d634c868112f200d205acc130dad00d634089350d021a64403839d10ee22dc3318a9b016a1cf434e84bd13b2097416c82fb11f625440d0803490ef198c26280bb0e79201e34c80bf0d02278c34c8663131e130422d851d1bb1044e0198123078a044c08f4805819a123460147db884616b41d14699856a201c34088db100a1f6c4ec8685139a312461989f705fa0bdc47d8951126a067401a8cbd13e208f45dc88b7017a21da01ac6810d0a273462486830d0e1a6c34c84c1098a22dc5dc8233047a00d44f848778cc6116c67b873c90b328ec08048078d022a6c15a8a96900b1a0416c8a9b152e0ac45eb89509003172438c86aa8fff015401780ef02411f6e34089e3097a22443318e2b0a2237623e9c98505c6270a12ec2b516c62a6a114c9bb0886272209ec13d04ba0f8c42c822905a90c8e16a832304111f061c78d728f13096c3fa477d8d2606021d8c47f076211e2399c0f91a0a2ffa376c5f513c115866688aac872f00841cb433384b2077c19982828a63116c049837a8597291c644828283b70bfc28f86da81f30d941b382431b6d03d602880f702be0a343768e2503b60b2c68b85610e9a03d46d084a108460b8c07c8ab51aba19ec5508b4b1c6a12d4147830116c61faa07ac5ad051a2a6407c8bbd10161f043e4867f1aba14c425e86a701ea198c6cb45318a22201207ac38f092216b407a42e38b5a183c68442cb974a057c07b805105961fac0af86ed00a2076c4b48423094203dc71288ff0e9a0b8c36782f718fa217c0cb831b0cfe357405b874701f214ac695872e85c70a3454b87d285971bb414781db051a209c3a68ddb11ba16cc2f9853105963684387880485970a3c0ed8e25051a152c144871f061a38d442f8a7d05ee2a5c6ae41db922a0a3c4a5405185c6014438681db05962e9232bc6851b5912d645d828f117d0d2e2d4858a859718a40ed80510e320b8c2e480f702be30bc268828d0d0e094c66883970b9230bc24087190e1a18c432b89f7096a272c4c6894f101214ac05b8a9705960bd46a6834b0e5e34a44f446578d0e094c66883970b9230bc24087190e1a1ccc13382cb05ea0d2c32b83d7088a142c3afc38908bd195e42f848104a61a1c32b84f11bda38c40d08b3d061a19ec6c3852b13851afe2bd86728caf195c3af86bf151631d23afc3d907c20e24223845e8caf19b42bd845f07b20e221a5c1e30696166a165c68719a217245ad83030ebe111c3be865708be0e241ec83fd07ea0b2a32bc6570a451df61f186bd14e1195e1ec886507ee0b2e2bd867305960a0c0ef81e90c5e195a3afc37507aa0f7c1bc852308bd1cce34380b7017e2a6c5c787e910222aac42b87e70a5635441c787da8c531a1c0ed80510e32172431880f702be0a346d6862912fe26fc7278dff136621dc0d084a104a6208422580e5050e0a140f18305073211cc29287d51b0e32a404f46298d0e076c02887190e1a0b8c31880f702be0a3433e89f7096a26344a7888d0942094c0d0880908960394143828503c60c141cc84730a4a1f5404f80b31bf6236230cc183068111ce22580e508fd0ece34384730d510e96212855484d716a43af41db915a014438681da80a30b8c2e480f702be0a3435586290466357c51b86851442297c5aa816f100e014445b8b61115a33c445484d111562a5c1d981db8cf622d2028c5c9146e1a141468d170d561bb407c8e250ac21d3413588ff11ba209c02883811aba12f43998a9680a30a342e48a3711fe14c468b85610e9a16a434280f9071e1aac24081db0b0e185402885f90afa20043ff878d0f8208441f683a283b7202c3e087c901eb319c1d24051851a172451b88ff0a6224044838d170ac2)) (q (ReplayFast.packedGroup 6 0x39ca73bc70d0d4939d66428a6994d23112739c1b312451f5622580e5013e1f542394e658d5e34924ffc0bf13fd398e05b8c749c8304d404f4e3f8a323842599c0db1665267e0f1899e9c73093c32e4cdb8d72336a717c1bd035a018a03dc07b02c938a635b853f0ddd389e043843c9c4334ec46b4e1b81b2047a70bc30506a9010e00780429c2300145b04df78366018a6f9c0050fc92dde3568b769bb706cc08d80ad0fe937164cb8a1a9b67021c32a4c0980c625e46044d9199a225e449f4d8d954e0d6a6c4c5450df1356e2e185cd073120563c488150fe9327635686ff0ddd1f7e24e8c9c8b4316843ef85989a7b16fc310859a8a3f143428f8c3a9a77143428f896a9a7319bc0f18d230b390eae22d83ab08bd34c637e86d697fb14645fe45b1882627742da8988882716dc2d8898488231134208841291c71ad430f86f88eb311d469f88e30a7e1d6422d4cef82ce05ac0bd80790399332e28686d6998f112c3394bff800a1fa25fec00510212f761f2800506e92e6e3808b5096e31b5c6ae850912d52d9e12c8b6696ab1ae412c8672969b0074010847a968f25e437986f10a8618940314b1d9b662c72588c01d003e0a02587c5cd131d2bd657a8d5a960f278c38289ce95eb1c7438389d895cb2b945cd89f695cb1bec38289d694eb26fc37d89bc94cb1ab43774a1d847a369a4d5c519182103e60d08d3d06a9017e02f80f8934f017c572499f80be3712399c05f0e65267602f8b709333017c69d41e580be07924cbc05f16a9001602f80049327017c5ff497d80be2c424bcc05f17f9255e02f8b4c927f017c5a3492380be2c3a484c05f17b9091e02f82468e97017c3a5476980be1da2416c05f1059018e02f8062914b017c50e486f80be139c00283e518e912be2578cb50fe91dfe28487598a3225aa366ccef08b118de24c849b13050206040808703fd181e27586728c0b1abc358896a87b7171c35540d3811e04b457a80d281cf279c4e48917045226ec4c58ac7072a0f6c00e8a6501ce13ac2708673199611622afc7471385105e4dd88d70a3a27ca20ac55307d61552209c9bd11b2146c2858c8c8823147428485191191101e4e5874713790f7612c828687b719b41ca84a9158e2994073801d09c214c21e9c9e70b92279202fc9a71bb626ac208841500be26643878df3132612f436642f197c636343f0405f80be267c4ce82f1114a0c7c2af42f180be267c30389090eb2123406682f0863f170c3418aa485e30f74178805f133e181c4848413082e167c0ea875900c20f4c13d892280c314ac663405f8eb20f7449f82f107b6104c20882e312fa173430288a502be068402f848d132613041e28c2f004624240668313020a3624583405f87ba24fc1ed82f10eb20b8c4be8605114a06840af860f0a56255c4378407090625e40308b0700be213c426884b0bca1eb43e487f30ef60d6469884670aaa154c03a8637019613cc3a28bb30efe1dd418f858880c30f6c17883dd127e1d64171897d0c0a22944bc89090d0e0aa4186892304b229dc4ce405f87b60bc41ee893f0eb20b8c4be8605114a25e448486870552120c0d0815f0a561b746ed89ab00c2017c583884f109a1eb43e487f306aa119c2a982d9018613c436c866b0d6634e24bcc52b06261c9453a8b068c0b173426686048eb3265c209841512f10f76209841507ba1d644cb897999be37da3accddb13561c4415d8d17133e0bc41ed899d12f217344be82e3133219fc4c98759144d25e66ed89ab0e220aec5d58a2287a7376c1e9897905e21b744d5806100be0d0c17b8d90935f1c4417986d48be3132c2f3c70f0d4d08e612082390bce17c460b42f19bb626ac4d786ad05e1383e00687389bcf0c046f34e0d85220c1c1a94e058342200a3edc38f0fb538060d1824106b537f6149878a87bb0f6c31883dd07a6180a5a4c2a1169137e6662873c9bef264c6f9c67f133937c61c784648c0f078c2e186069bd712e423b477d85061df41404de98bca083a6f3c0b91b6d378e12a81689347180c36d43db934e268c2e489a71346105c20883db0ca61c344d58ddb8cf626726eccbe70f45269e4d386771339372e06b82869b6f094c14e826697131a4c5c44dad860e32126c8c25500c20f7410482ce97f30bdc1334b0b88be116c1db8388957f02fc72048e98d163642366c5110add1b2638d8c4a8c0b00cc58543db91d20f741e98605134636b41ed83dd182a36dc36486cd0cca197c55f86d70cee269c65e82b504ce11542af4abf8e1a372a366cb9d1b951b264918abf127e0b6c36686c91b960f4c1ed83dd0602232417885c91abe29645fc89090d0a08cc4cb8dd7114a320c4cc819d14dd375e0ca8bb8957f104420b8abf0b92372e33b89a69b6f017c35982f704aa0b546db8715164a0ab40ab82669b6f1acc12a82cf0cee269c386806100be0bc46af86dd068536b603083dd0411366615e8b878d0a2e1a6cbc66d08fd341638785170dad1f4e4ed87d3139d0bc601a8417082a26bc37d86ee81f30bc4682876901f1363e32b8d55072d360e26384b1072d15962ac85650ddd302e5238a931a9231641c68c0a9af70b8c4f44d67928a252c49d895105c62522616cc2d121d358637d86ad1abb1b5420086d69ab7254438289449a9b0c6c1394d2b84aa099a693c5090a3230ea68ec5171746) (ReplayFast.packedGroup 6 0x35e43548989130e23942d18751130911de24a8483057e0c040684077804a0b6442d831300020afc23b819d09be2b7c58980771bf614ac47689c7138a1d4e11e8c2080ef0afc18986851af23b8c1cc8dfb0a4a01da3a8c23d0b0317cc6be44df862612e46fd852b1ca911de0128301084319fc46841a38b6617cc211895a81a323146bc88cc804b0094000407788ee11d400e8378804b0afc575867f0fc9000675d8eeb0b02216c26782b3000227e41488edf0a0a235c0128483092a27244c5803305661fd41328e1a804b13f40ce83131b0e149429589c910ce1fd2000c31301e2068c16c830105ee19e44d2896f110e235c42f88f7033a39d464287a30f52290c3cd8a9309be009c6e482c518ae04a41018205040e03443a88753029a0004169803f0842009411d807683470acc33c850480eb068c1ac80750aad160642d84811dc2250443a895d13760c4c1488eed05b20c0417b88cb124a23ac0ce8e75190a26c43d187a70f5612dc521879b15262a343f9897f1a9a0b1437186e10d2e371c10e82070b0216dc1e88c1f14153bb61598aeb10413bae33c894c9dd32bac3f54ee785223afa282ce7f0a093b9611e8b99154e0d5a57dc2b306022bea770c6791d7d3b7e1808d2d96c61fd2616c2b31a591b96207840d0dc9216e26788ff12163b8415f8edf1c6a217c47e8ee515be245442d823d11b9216e16e84fd033a0d5c3d18a9309be315c42d8c2c9dcb120425c8dfb0a562432771c2bf0d0a112c06c86a91ab611ea770c4cf1c9d219e15980af0896036408f803310cd3b7e1598ed184aa3b4276ec19d1db70b9c1aa4ed98ff615f2676cced0dc53b5e5e486711a6d011e1ff80469d9302f47644ed587fa180a766c3011792147433484451d9a3132713ca33158d237e713865485bf23e416f88de9da70bdc42f4d0b8c261b82480c4951731216e480885b06ae1e8c3d58a930fe6306c3708c711226183462e8bb31a162412768cbf9015e209a767c2b70d4d34de05c82b71a6d338e3868ce30dad3b3636c8dcd0e413b2e037855697fb14245fe4ec9856e3b12763c015002e09e256dc68315b53b1612a8bf88d8b09543624ec3800a2aaa47ec313061a23f275fce931375393e48b8679121539062258e40899f133c3ea82ab90ee047626782a70faa04743438a1917ae30bc1cc86a70b920aac38f8e9f0d823a2c75f8e4f1d8319fc4db4e4f8cfe25fc1718e4e9d7f19fc4d847d5854e248c75b8ebc823b133c3ea811d124700cc00d80bd1bf104763ea802f04a60a9c26789230cc639cc05780d7013e0474133817902aa072a491c7d5005e094c15384cf1ce602bc06b892302393af605e811f003a0de41ba845c9ce739cc3fa436186c219fc75dce7313753ae60e581208fab133c15387d51d6f02bc06b811e9d6b19fc410436186c2277a759c5c91d650be617c86d70daa1f0c69d4eb3932e07fa5e4c0bb179126662e589989d63007400f805900b62c441ee83409d5f3aa44794ead84a61a1c5488b838506030c0ea8b829d57108c4bf4b8384d612241c78b82933310dc1e242ab8d0e0aac06f89989d5323b447282e311e926ae28489aa882b10545048aae9d4f1a4c06f811f023a01f44914d238832155a640c529190127ee3388d231725133e26789fb098a21da752c9f71d47172473b49fb9426133e26784c513f63a2e73089b293f7133c26284cd0d0e3a2c75189fb129224ec6b3894105c6296433e8e3a93f714ac26284cd09023a944db87e713f6035c4698a91033a13f41828d869d4b14ac26284cd0d0e12044fd8ea512fe232c171838f033a26e46ac8a590fda29847274ea5899a1a1c25c8e79173a19fc74f49fb9bce27ec7374ea389721a5472a8e8c9d430b8c4dc4e9f8fa62772267c4cf13aa3a7633b89ce899f133c74ac94d0cee251a267c4cf01ae1f563fa85898cee1f92267ce8b0b12133c7498ad4899f279c12982a709020e644c58e9511ae06743ea89c9099e14ac1c780bd08ca099c3ec8a730fda2124530872f1d3724c44f94e998cfa27ca74ac9df1bce3a2633d89f28fab39fc3ea87f48b1316242618e738cf2367633b89b48b1316247458dbd1b3a14ac6fbc677138536f633b89da9b3b16242678253054e02f413384810cee28b44c289c305ee34a4622885e995307541354a2d8cea19dc4f0476f8b5e28b22c4c253054e3a2c34984ad096e3344143828507320754116876f0b12149423f847306f1162618284810cf226dc4c8887512ba25fc46585af033a19d43718d871d2a26f4427884d1096140427b82d91d121eb43f9877b06ae0d041d285891b7a05bc6ce476f84a602e43b7483386f220ca0d9c02f0366046a0d3c1a71bed1f5612d87d48edf037c34982a719a20a141438e730faa08b408d802f06f21dbc03149fb853a094c654885f188a19f442689e9131a1f241c789fa9bf706746fd4e95853a094c74a4e9785b23a5613380af017a2082749c67f13bd3a4620d854e9d1f235c26288ca9d1b272426289b086e70dcc4fd89609d171a44129829d19a2078c66682830fae037c06b810f1b8a0dec2d0823107c218b2744c29d04a6334417b86b31b6e02bc63a4e87988a24aa1d2c19b074930662058c189d0b233462288bc9d07272c62289329d03035c3fa4e7f815e1fd273ec6b30da939ee17488f69cf319f466b4e73821a))) (q (q (ReplayFast.packedGroup 6 0xa7c7588c7480d71cec46e40418e863b84035804080eb2304059836e80d713f46484041834212640208c2d0a5e01ac5b480748a5f1e9c3d582630fe63b2c0834241848210a45cf83588083010442f81a10a5e3144648c2b5196d321605988d48a5f12646c3852f0f561fcc0168c2d81422f0615a826704ae1f8a5dfc8bb122a147c38686da96d3330408343dd8a5e361a020cb6904aa1acc1ee804111ba300c3f188ed012a025c3428e5b05aa388c36243e98bc208221eec2550d661a1c14f873b1d6231d40498095012e0f7416a86c50bc2089a016c4990aae32043d187a50f4e2a4c51882630059005e00a8013002e3242016c49918fe1b94083845107d20dc40164b6984aa0284020c2b504cd00260048040969b094c14d826696771acc12a82cf0db208046f44a5790be396c14d8ec5012a1fd21d0c2e706b6295c0a7402d874205240164afb9202383a3e5c6d91b9a04f43fa474184aa39043fa4617826a1fd2016c42b0f9a1f2c0a686170e81003e27e80a903421264318805106aa1e943d387ab165e28c413187f302a61144007802c94a317f45e04a219cb602545b047d1950e33ba3b0c30114420d723a1c00112a90d7615a835c8e77094c14f826680df18343e2402d893211442ab810700de0fa41d0842b005a1cec3e844f98d662da226fc7610e85052637081490dc5133e6ae84e70a410fee27c841f0aad05262978612822714a437140018002044c0a489f5006a137c0008113167627da0a4c001177e044e2678001123625444ec86c107f600d415b8149137e131455280bd1d92294476b85a3126a1c3446d830705ba27c44f1819d02261b3c47d8e4b08c217cc43ec35706fa21ae76c87a4829300d40a48b9d05b20c0417b89f111b623ec49a823d033a13f418383570f561fcc480898f10c3133450c43fb8002284a0a4c2b302272bac54d4001800221f443589d710c202f415983fb198a19d44ea84c5063e0524089845a90d70004267886105662bec4ea84c510d52bee0008e9c94df030c536493784ae2042430c0011d15052615f814888ef08f4612427b8cf227520a4caeb10210006000827b10c602f41598cc51dd205244a783fb08ee116c33a894d063e044e1cd81130e7911de262867512990526000827b05663ba416c80bd10c6331426788ff18fa3b1448e88e1063605246ec886708b6250c27885191822173c430831f197a11dc0898d6690c314ac4308937127a2534397848b109e21346c3879f0fe606340c8819b1b920b142a781230256080c0198aaf083624ea0a4c861126e24f424084ad0986250c49d852b0e5e213c426879f0fe6372416283a5024e04ac1018207082a2abc0a48e9090cf1114690427b800209ec05e82b307f6219c262831f0736137c3328663140f099c39e811308b5137e5dd84df1549044e59080330b9a044c0b0812293f3331422d486790ce19d44b4c67b13bd219e51689f28a470b6460782d91a5632fa1fdc2b3017a12b4221845d08b62bec1fd896902c2148c270886692d3110c22e8267152e2d32491c65709be2ad213dc001099e09ec26282bf10d70c7c56f847713f2211605e89231d7a111c39e45af990a39d43d189c51aee271a13dc001099e21ac4b480bd056629bc1898dd91d8a16bc14889a512de221c76689c911ae217c295819d188a23dc427884d0f5a1e5c3cf87f306ae0b141638233047608f411a8207024e27b420a8489131600cc56485cb018607fc0ea827a8b5f000405e82b310d6133c4b48a6f062616bc0198ac90246030c0c68a6c8b5f000405e82b31d8a21ac6ec84cf12d229bc1898845179216bc4e48e7510bd16be189819d06aa1e9c54687a31526290c1cb8a070d2e30b42d189810dc209cc2d7860903aa166c4e24dd9817a110c22d850915f6311c433c8671bb12d363328b4d06e9376615989231d79219e0018866988f05fc2a34bc996de235a57dc2b3017a248c091496985b202f415982670ce209545e4893890d7000422684cf090212b42618a6f06262bec295886b033a25a41598c2d052226944b788871316141417b88f710be31146c3884f109a140427b87ad0f3e1fcc1ab8dc9058a0e9411a8127188d30b60ce8c2c92d321ac000844d05ba0acc4b48e9690d70004226886b16de3a3a435c0010986211628e80bb05660c044358267108a1c82616c3131bb20d52435c86b0cd630b2422c66b108a36ec1c44afb89023a344c0829105662bec466819d1c360d543d38a8d0d2e16d44e14e1b919a3a5c16e8255124d29be48b8a0b8cee24424fcc2bf098a01de01985cd07860f141c38076930f11dc3428d7919be2a7c0c4854712b70f5c2848751871234ba000c751000239ba42dc68514311ff62e68033099a28644098afe8ea3000473c44df8b921c7a24ac67913e5009633c8e988003216c00082bf004a2504189849509022b7c4dc8b13136e3bb418082d90ea1125642d802512820c4c00082bf092a0b6426f8adf13722c4c4db83010ea3232c724819d1841137e16c83131322257443a84b9136214ac18082f71196217c475819d188a29bc427884d047608d43cf87f3058a0b1c1038127082912560128eec88ef356c3fe4025804a293203bc44100ae079c040402580020afc42d8313004a0b6403b84810906125456f8b1308ee067426f89c7138a393461044df8d0a) (ReplayFast.packedGroup 6 0x3402309c051116109be3b2826f0dc9109e62987a30f521e6c54987bf1b921b8c321812b02ea109c20e861284df003c3b2826f0ec60a342658b128ec7225c14888b31b521c3c705426f8eca09bc372c44d1dce1134727426f92aa1d94372826f001e132c146867d0ec61a14265844d0736257c0a547638bce28644c6426f8ec6395413788598cfe276a137c26f001e320c6ee485595d61f92137c5ad071e121460d826f109624443bd8bbc8ec71a143b147b79bde27ba3b1c00f09960a343b1458d938e183c4e1876711d909be60d858d109a09bc4b14783805e048a3b3c23d1a1d066617381990ecd1d9633c87648ecf08ec1ab47659d262554146800f0d0e132c3b1c5e71cf11d4e03182310cb51d2e0f185c30d0e2f5c2588d830b3e2d5c69c85608e87170c5eb8d8310591b163628ec5012e0de22ddc7190b76292209cc13900c51b96189828d0cfa1b9447e88971da22462372c67d061a0c14146800f0e961b94575891f051a2bac58882530e862fe44044743817220241f083df0d66396c167814100ba0822372c28d060a2c4418682650e86247c06b828103da077c372474384ca2c4417b874310111d2e44c88b514423b123a1c0d705022d940f686e58e96046a314c6911759186617b88f88a6b233c61e8eda896b290c5498d4d18de1b8223bc7f31201113e0d080a909fa0e82212cab71a810fee45a829513e50fa65f788d687bb0c4c48c436f84ae2022007c67d0dba0d1c226800f19ad0d0e12a8c6285a70b6417482eb196d09ee22580e508f105ce07287f4825b0a6c12986931a320a12081cb2f0ead00566918658801f1d0c00780150206051c0ca8173025a36843438b9d16b6274c47789d1047a0b9c610412d815223bc173819504f6243c15a83550f4e098c169823d13a62e7456f8685090204b2169c2e7032a0d543d18a930f36290c13d890f056a0dbc4e982d305ee0d0a1b7c2b5173a2b7c34284811382033400b42d385ce06541aa87a50f0e1e8c549879b14860b4c1a1c9291a9a323c1628dd718d231c416386e3040a04ac0ee85350f6e1e0a169c6b304aa3b144088095139e0b542f98201041909ee0a3868716b62e7447789d113a60b9c11e8c2282e70c14189830d121e034e42f82530d660bdc0698e5a825b05cc4e04103802a003c467806b8602010615a8bc4805b11a461b8102802f21641ac401584f6003e3a180010932068400b82d906020bdc020885f061a01ac05484fd1b0e149420685290a5600b407a812d002a003c0af8b5b138e0e642398006825b23b4314815f16b623d447288f317322adc60d402d89fa02a418681a1093200b45ca406b85ee217c186830105b2068463b806b096a1a1c5ce8b5b11aa1d4c469406b8602215446088c718ee0bdc42f830d05b2068424c83550f461eac521879b15261fcc62b8e850dc2320403588bb004e353406282c5058e08740e88207025a1d8c3b287670e4e0b4c61380ab0a5d01ae34282f710be0b6463b8301173a2d6c46a847711a5010600b82f706021d0c0d08499008213f4035828d051e0a5448b89311b0e14ac55689c904830994111c2530fea2054072844b1542027c116861880d70c0417b8041160201ac0a4c30d10bd01d614d8c8680d713f405481a1093201aa020c67911ad005e3a1849900023b8400b80f50e76028402081470182024c54883051bf6149420685290a5601d442f82dd04820054007815f16b6088c4e3401585ba12640d084fd07ba08f477283570f461e943d387ab15262cbc51882630fe631c40a9845107f600f401d837102921ce400a80fe8483051c0af8b5b11da088e1cc847280eb1cec0498a910d0e094c1468287045a025c04a86b305aa0fa4362404181ea1cec3438c910082217c61682db061a03d439d82530d0e0a340d0823d06ae1e8c5498c690dc218246558b5b03c60ecc059856080830a34762867f1cbd005e77087430082005c1828313061a01d442f40d38e7602541b7407584aa1acc72d8b69012a0dbc41340178342126400b80a909fa01ae76e802d8a5e00b200bc1a10932005c42f82db06aa1e8c3d387ab0f362a4c13187f318ae1cbc640806b04d21cec050810101a60b1a035c1a109320b6c1aa87ab0fe632043d3826318fe1e8c54986e10e5e315c372879b148601d403580271a9a0b14163821d040e0904062812d020e1d943b382d30a5e00ac1118c268483068416d83550f461e6c03a806b058a290c6a681d115261b8410e82c709321eac3f98c810f4e098c63f872f18ae1b9405580a5025a113c3b187650aae1c9c1698425044725844a9820f856a35e2035c06b122a1ac43578cf7177d01d60d082db0f020ad471a401796d202845cf8c03002e30b434288cd01661fa200bcb6901422e7c13482550d66068424c823d06b21e943d387a90f0e098c3df81070046005c120806709e22cec36c85e5160a083c2d1820105aa060c1a1822d04460ad40ff40178342126405087a704c6040406487ab0fe60fec64087a31526005c03a8d0a973f2da43598b9f00d61a1c616cb9d190a001a5cfcb69034208f41ac81a1093202843d382630202030c3d18a9304aa0ad471a8c1b0d0e0a1c0f18caa805b1eac3f981a109320f740164b69856a3b12035c91519c622ea020cee100820c14189830d10be09543598e5b00d6025446e836f8d0e)) (q (ReplayFast.packedGroup 6 0x2722400c3ff08bd1d364b4898312d212344c045bb8d0a2a7a2adc34701e90b2e44c82cb0b76156a3a1ca93148633b401345bb8956110c672873c8ab70b2c4c689e1113204741a389cb056a156c48c8b4b07ba03342dd89d7189e0b6460745bb897a200458989ef152a27a22adc2cb056a272c4c689e11132047407883470ab6275c2dd80510e8623644af834310be3a0c186884f0f5a148c6454743823a03c41a385bb00a214ac15a8491028e2d6c4f4838f1d5a23e46ac83050f463b722ddc6dd13de1d0c6bd455b8596272c4c689e11132047407886dd068e20642dd85b313d20e3c3078d49148e206c53f42cb91321b741a3867b11020b2c2558443056a248c32b8ab51ab6337c2ad8e2a85970b4c4e1811d11320b2c4e7852b0dba0d1c6138cc90e9a210a613c9c3023a226416589cf0a560ad44c280f10dba0d1c1298c2711a205a417a885f061a210c02887431d3d309e2958491028e35445ad87ed13b61f646f842cb856a270c36e8347097a200458989dd13b60b2c4888cc90e9a32b460d42cb856a12f458989db130a20044ee85ad0d0e094c1a388f11c7a0b2a169c2b505a52b7e54b8856955b0c4c0668c4e94cf095451cc2f502d1206625e8687053e3ac440c8b5d1bf1281e2558685191127e6295884292d3128424889c091330bc4737489781621fd2409c4451b99179e38785110f32179c331865f0d99047608e82b5056622ca3b0c8670a221c4c6e68873144d10962ff8a66823b30b436e8347084a04744dd8889017a000425f876113e614444fc476192d20476212811d098a0d1c3b08d5710891d8626280bd0cca198c4098a068c2700cc39e45f18be2198c51c43dd984e0f7208ecc2d084a047436e834712160c4c00084cb19062c4c4dc89b5136e16944758e490b01109608e8c2d0dba229c45988970626109458988af1c1222d456f8761155a22c444988990c2622ac03385af1152057c62946138e1e1e6455a88ad11422a544544425890212f425584c1115622a4450852b1c1222d43b08893033a2ab444c8c21188a10943094aad98ca3b12155c0bf0a3a0c0422d867104cd047661686dd068e2ab415589bb0faa12fc08e42ab955a30b41a38c7118de1a1c36e89bd0be20aaa638cc2d155a3854637c4c50fa92ab661686dd114e22cc3438d571142382445a8b9d0ec22ab44588b5b1156019c45782e31151319605b8b6098a70b8c4504aad897a2ada494c6871559206638c8cfc8597183c2fa863b18a6206c18282ca8f0b02e405788568c37035c3f4421d94861e6c5498d4d058a1b8410e85d11252186c3c2881898c70bc4630c96913e50a2e34881e30515315e33c8c2c94030b645008c7698830a6c3144ab985361a4455c4c3785362b743498b1101ca31d2619c5e10af5089e35982f704aa0b3c72d829b044e099c588809507c12b7614d8adc844f0a6c11382808f1f0a3c3c78a209407290c3d18a02985b0bc47494a57860a0c3452b40d38dba0d1c182830d01a5309e182831311fa396c7628095104d308e55087f4954f13f40ce8357154e24023a1c7430e3e36a2494c9291a991d2e28288b2802707bc3a540098026002260cc48f1a512e6e3468c18930f1ab45cd497187ee0fe436d441598e6105248fc48d1b151d2e0f1891e8a5f1a444b8419f833e14ba2d7c30d0b5d0be635982f88b7716ec3a540678956261a004c067001121161598844968f1a345a346e58e261b921a1c2b50685141615985048e8716ec3a14c21861a39d260cc2a71b21267e348899e9807199469c4bfd85ba375a5fcc2b5186504c612d813097df0a745754019803230624ccc03113312f5e14e8eb6978b1ab46984b558d1a2d525dfc1bd18c914c600e853084f71a4c13d4bad8a222ff25d2c68b1c512dde3408b76973f1a0467a4b678d1a2d9a4d7c6b3135d2e164098d8e87ff0ffc1c44b7b84a63262556c69113cd29fe3b388f8944306540548100918708f447b47658d262dea178c26f001e113473c870f0cfe1d944ed82f113ba320c2e48d5f115a33ac48889c3073603345c2898517c61f843cb802710be1acc17b8aac8ecb003c73c870f1b510bc633f800f1cf21c3c13786dd056a2a643cc89c3130a230c4568765122233241784765856a0d1c3438a490eca23c471e885f05b63092461c70f0dba0d1c5108a7f122233243328d771a6e1e8c4788e3d11a20b9c4614b858b921c3c5c2476584a61d945fc4b85898e10d45d283bf0cbe234a5b4c3011a092d962eb857a8f3317343cc4b3b8b9a0ad43cc4b3194862a4c13c86e103aa18242cf474b85521d2c6794b01898e351254acc1b152a2ef255bc687053e179a556c6d50dae35742fe85071be5232628388c889f3145c27c4a218d0e2e124afcc6111b124a616281dd83a2077248fc1df03d21632479c71304ca1b92469cb310715163632d865d0bfa18ba137c26f052a163474948c7861a0b74610413181c204c404f48158d262052460c0930fe9163613780f100a237741a3826f01ea003c73c828d0d0e179c263814b068e09bc07a800f1cf21c3c6d480f100a229242d1828d0d0e179c2408a9904a6230476281ef10be0a1c0618859061a306c426884b0f921efc6c0858c91830d1c13780f50d0e0a34078800f1cf21c3c54c8a4904a61d960f78c408ec7145436946e598aa1454283896b1b9a) (ReplayFast.packedGroup 6 0x242c17a830511962a4453080c31c3904e636e8cc913f2270a062c2f11379019e06283b3018a019c00784c7068e0c0c53586631431019e17a8dd305b204740ca80670c32034e33d88f080cf003c06987b7023a003c033823d06b61e8c54982b5160235e45cb813907ba246450f89ca82731b7433d8cc91836276a062c00f098e0b6408e80c510be034c44c8ab70e1e156c17888eb163226e411e8c25136d034e15a8bb0818b0bdc44c4067801e0474078815e801f019c4ef806711ee04e442f806701a608e42c089170626003c221821d033227544c589a5110e25bc08e82db0bf61e8c3d387a915261ef43df86e3034614a406241398472034c0cc82cb001e019c360811d01e20d1c111813911ed088e2c0844d11ae105c05f87d10e8104e603380d30472095449182cb0d66160448b8313043a04744c5819913aa12840d08889110e25bc0788347028e3b740e487a90f561efc3f981a313da088c27885190efe154c2ab85cf0832307c10987f503f607cc0fc804914a2022409c82d484470b2c359806701a61f2a10ec53504de26ea069c06705960c0446b88f705ee217c49882d9023a262c0cc89d50942068400789a5110e25bc36e834713be08e40698edd0f461e9c3d487ab0f7a1efc3f98dc7034608740628916843b0a6c3498222818b2a4c37086e31486128410e8d4d004e16a418a85850c2a075c062852e8333019c165800f111208e42888443094e38aa069c2cb05ee003c033811d0dba0d1c146828f122e032e349824080270c34637400f80ce277c4c5811d139212441cb888712de0b2c36080f10026275426b800f034214ac4dd80d305b23a6c17b830110be23dc46b8c45084e30846c3884f109a27b414784f10f5a1f243f9891703320d5c12982350196279c49485bf1572078c298859c819714ac24885a9071e3424235861501961052069c11d0a6a160448b8313019a0236030878a80270b2c033898b023a272424889a5110e25bc36e834701a6217c18682390c2e1b9416c830111ee235c0ca8013122e0a3c0668bb90f1608d411d87910f2a1e743ae82c5058e04140808205024e023439440138e2614444448253053623cc662845f071217fc5f0843100260a0c3eb899719e20d0230bc23901a6217c1868067139204744f684270a6a160448b8a030f15160614d89228a6b0a34491442780ce0c344c589df0b660b2c443896f023a0b6418088f711ae08f42f98195084e0d5a11cc0671d7d074633f89ba81a70b2c033811d05ee1b944f68c2d1376144449188f7047a034c0c6819511ae03e605f861702cd034e03389c9023a0a6c48b8313051a2edc1ac406f884603e2035c6830b861a8a033c23905961b7415a83b300ce0474165823907661d3415a80d301e20d1c0378cbd00a21c346af8b9d15b6197c1c9885f00d626040e8898280d70ad403585351962308471a4535932a258443c89c3121a271447685a905b6322c3d187a714861e6c54987bd1a9a009c16283150dc61b840eb80c5040e14a42c2852f983e2e2c1d1406b9382243c4778a1f0f4601ac29a439385ee3b1422a86d680df0474165823907661d340378989138e274c295839310be100c622855b109a1f245ae8b4d06022d6c6f889e487270ad45ae8ec480df0b2c11c83b301a60474297885f00de26044c18c450342213c3d688e505b608f41ab41d181ea32c4482406f87661d341a3864101ea16042bf87d303a2308403789c283a306841a380f5056a38d43c08cb105b20b6c46680bf178101be21181a118420b745ca899512c221e448680f90f461eac0e8852915261fcc1c986e1141a1ecc03747d3868e03d44e0890f143e1e8c5ca88cf14020102320c3970dba16042e1882c8b031f4c4b485b305b617cc11e858105122742297c3b30e9a0ad436e83470d660bdc12a8de316962a5c07a88110fd2215c3f18aab0a56108c17380f887670ad425e85e68473034c165811d0dba0d1c54a8b690d0a2e746388c4f10be0bc44da8875132225744d989b9034212842118239136e0ecc07a890b0a5e0e3430681d11195183615a83010b272d8c41041d18b66108c2508b9505ba1e8c3d380f914861e6c54987bd0a52353401382c50dc20e8c06281d10c1a2e2a297c1a10d0a2e744dc852f11961e041808a5f05b62f02297c5c30d0a2e5416e87a301f22cc425a85250186365a1d9cda90b860ad412983b3105a164c29742398b66108c3078c1b109a212c3f987bf1a82354c11c8640989f0ad41a38ec505e226d44d989b911d6297c2d98e490be6232c173828896d30ad4165811d01e2313c2688cbd1626309c61689b1136e0b8c4d94a95856a034c165811d0e1e2a646d48c4f05e226c44da89b7190a217c54a8a7f184e0a3c52c8a1f0cbe1e8c5b48b951195321635982f704aa3b1436b8d5d0daa20842838095000a32062ec82d498e3315c4bf4403938e274c6108cb111aa100c48a4c6f9b363112201c29f04a6100a629c2f11365313e178897e984f0bc44dc4b4b8d0e0a7c39d8eb11cc5034e06982ca94ff242c6af89b892d33abc47740d38d820ad406983dc8f8f11fc54384ee8bf70474645835513aa065446b84a714d517b62fd85ed0f8d088e4b482229473096414d8a38902b0a6c40a4923952e1fd2165c2cb1246277a4b4c0b70fe905ce0b98ab892470b2c7444819902a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x275c12a830505a2049424a834311b223e411e844e8f9719f43a683050f961e0612a89cb0dfe0bdc6ae86d50dae0b3c2ec87808f9719f43a6830509f22b0c37f8494829f13f40a7479d859e1bc46ae87ca8f330c1433e874d18ae1e644f789c7125e0bdc12a868b059e1e741a78b771ac21f2e36b85df10dd1e7633c89ec8f330c1433e87990f391ef666d88088f3b1d344e589270dfa0bdc12a8bc51aba1b5427385fd17fd1e6633e874d10be19fc182867d04aa1a2c3cc89e10dfa0bdc3788bc50c3e21ba3ccc9e10dfa0bdc6ae47818a0e2ffa3a6c6ad0d7224ca394c4b111d11b2e32082828cdb0a7c3828a988c831c140f78a488c2f287446e46059ae224522fdc29b050916be5488253006a31042d7809d01c219cc2bd83e30bb636222f5c5db0af51646129829f05062a4437986f114922aec66e81890b2213442a285c707c618aa2d7c253180a00d463a447195221bcc2388aba884f265c213458585ea14d635c86f104560b3a298c295051e156c48b452f9ae2235a294c8fb01ee23da27cc705158512be0508301169911e610282c4841f1c4c35986d50dae357427c820e884f00c404444258d76320216fc2df05d22c5a20acc57080726d41eec677001d0b2e3578df28557109436d420f8bfa23220a8c00316c1050614e8b111bce0bdc72d8bef1076089c06d81408273094c14e8b8880cf28b4007c067001e277a009c0670026245c189811d051e32ba007c06711ee0b2c033811d0026245c1478313041e04e428889d5195e1134114851d187a1b0420b84f105ce3b743d187a514862cbc007815302a202840928cb30fea28cc04f400f80ce003c165844d0026245c08e828f0626083c28889d5195e272425486c1082e3b743d18a430556279c4d2896f0076066601e827304ea07640eb8b5282730b2c033800f023a004c48b828f062604e44ea8caf139212a42268229062904e6165800f00ce12ec09c8199047308e446b419994d6111c3fa413980ce23dc10781990596003c03386e513da12ec009891706260474147844d047a373c3d187a914861efc09c89e7143e0aae4e482291c4d04e62d2813883330b640338013122e0c4c08e828f05961134107800f05ee217c0cc877f0a221b2c36889d5155a322c4e482290f4612a4521879b1526009c16286e10dc6030c10086090a4a0aac2f1419980ce004c48b82d9023a0a3c165844d1112003c0cc89d5155a272411484a91c550aae33084788333003c16584bb00ce004c48b820f05ee217c18088d706260474147844d111231443d18a430f1608a471540e7824a149440f401380ce083c165801311ae032e18085808027019c4ef819900ce23dc073806713aa04740ca82cb05ce0aac06580130b010d062468a828027019c4ea820f023a24c417b835510be1e8c0098a9313921b8c292827b0fe90c564448e2a8197083c16580671112047436e8347051a14d449882f701962724246852b1b0e13c43fa84471c550aae10782cb00ce003c25489c9055630841a0885e8557019c165800f09522724295848105ce18c408e8195041e26944b7839d051a14d449882f70556217c119823b188a361c426884b0fea0994278850109ee1fcc223855508be10ac1dc87cd143605344f385eb040e18543ba40e780ce23dc03382cb05ce160403389d513da1b7418a820f118604740ca826905961134007839d05ee0aac42f89c9118e1a4c073431580ce23dc03382cb001e12a44e488c3023a065417385810557083c033893105ee0d5c534885e8333019c10782cb001e12ec0cc89ed11e61d820ccc00f059612ec1078511023a065403388890556230c18a853505b20bdc1ab885f0f46231c54986e113ce24a4304819903c612bc2d0431580ce083c1658341062a217a1a0c2f70b010c5608e819505560d643d18a9304a6003c033820f05960c5425d8511111231a449481990ce6111c7318832862b12ec288866916521812178c6b305ee1b62165c0671d7d0aae0338a57041d08e617388f6841f019c4ef80671d1103160338c631375019e007820f00cd02362608a1880cf003c033808d059608e426080c5023a03c40af82b5152e0aac40888270fc61fa442b82e715590b2e0468067056a2a5c5d7426f8cf62022046c0c505e2003c08e80f102be242c4d88313019a22641378c531bbe0232137cb3b001d0316033811d01e20aa40628b5b03c61a1c1298b630ac1031600786870552355c08e80f102be1734033834705e226dc13780c51cee1e646138c530c1e068439d8821136a392404985a518b509be007868705523912120cda715e6083211cc4c70a2225d433486af0d62088e22c821d870e2f720ccc66d1c55019e007820f00cd04e6307876680cf0bc4007811d01e2057c09c82d9073a0bdc18082b510be019c00989b101a2130465e8b130b5d019e08e806702720c0461e82f710be0664178800f01e2057c16c89c11366243c47784c1177232f411e84028333003c08e80f102be04e403382d91a8a13046298c5705ee26c4009885e8273019c16c800f023a03c42e6815f0272275c06284c1185e2464556885b139504e600781990982216c00785cd03321304617811d01e2057c16c821d0cf604e210ec0671bd90666007811d01e2057c107806705b204740788ddf05e226c44d980130a562ab40d0885f1086) (ReplayFast.packedGroup 6 0x1a244e489e7141e149c09940a59cf2315c37f80a5084108e64c681a313c1089e19a8282826f094c14d8cd0825b0a6c6964107843209e207fc49d09322752004cc5700122e82075c301169a02cc54d406d80da1ce2047c6ff0a8900362e68bec8013315c078867d001200945d185310d1a0d241a68295051e0a34182844d04a60a14047810705ee217c29483090616003411384f8801b1a3412982850186315c5d180f111ae26944b788870152310419d89e701d6126427e8819025a1bf44f681370fda1fdc3f787d90e6a1dc4518846901fe054c228838f001a00ec39c413789fa290450485570a4a2ecc37c85cf0c5504b624a86f30fda149454240eb89be275437f86f30de214f4075809d0bd619ca083c267025a2302047c301025a34b2012c0f707f50026004813704aa094c083813704a609540128c57174619e4182885f060e023c48b4137804a315c5d1800905b20c1409681370cf208e2107c9d50dca27b209bc67918ae009400482d9060a2e8c096813710be0b6c47b413798ae0c1400482d9004a2e8c096813682671694558412d806a1bec055410790be0b7418388ba811f1bec1078b76804b00240968025011e118c33e800905b20c1462b8035020e2e3c499804304aa0b3c09982d0820f315c01a867d060a152c38281070b0a2462096c6b905bd023e004867d0086023c33e89cb0cfa04b2047c67d00120b641828919060e1ef4499404399aa2362004c08f008600220cfc2a91baa2e7c081c5cd09a1010e33c804281571bc436b84e500eb357436a85d50585010e62b8ba3090e118c182844d01e2010c08184f9118602ac37f89d50342369c3d3826300ea288408084af11ad01d6182810304a61a3403a40ab820603c4226830508c6315c5d184f90d1a121c37986f10a4a053c46b8195015202ac0618cfa829f0c0462686d50baa34ea081c487060a09b40cf86fb0dfe245c4ea830710be396c17b81250206235c09bccdb0fe9040e0d080a91442040c0a74133826e04cc2a28e70833f315c5d18305033e19943408917060e217c17b82cf1aba1b5c36a84e70bb225aa0cfc26d18ae2e8c24383050de61bc429282f910be0c1c107819f11750be612a8e5b05ee0b3c2768d5d0bbe0b0e1f2844e84db0334709420f8602313436a85d50a3d010e62b8ba308c60c1422680f1008602ac061820f09f227b2107c25318ae30143468ba3090e118c22680f10dfa137423886f311ae14940cf40ab84a61a342fd404398ae2e8c182844d008602ac3328681122e27b418386fd10be0bdc17c86e5099e2f12055c30518ae2e8c33e80ab041e30f413689ed13a60d3c46a86f30152149461c426d98ae2e8c24383050dfa1bcc2928cfb015214ba107cba3060a0c04105891513da0d3c183885f04aa14d2105c3010dfa2f1436a850d1ae23732055c30518ae2e8c24386ff0de6029429280ab033f06540548cfa815722ec46a830710be0bdc10740a586023472021c0cd033d002633c867d1352222c047848708c60c144f9826d1522030c2c886b70d6a1d34646830907ce35c44f786170342002446c80a9144213f43ab8263165e28c43d3815308a228747008042801306841858309060a2a44061867d12e626a44458487028e23e450e823d0f4a1e9c3d68bd10f0e098c0048b8d014a02ac10582070586081451484f30a4e1dca30bc67d060a315c2c245918cfa27cc1828c570b0a152c2d7458584a600d414f82830c82275a136cc57006a19f44d4888b090e246418780cd1ae227bc0838ae5034209b446c80a9144213f43ab8263165e28c43d387f102a6114450e8e01141a010a136c67d060e0d0c49941078cfa0c1c49982550e9a033424383050de6149439287e10e6a28842c288d8811f19f41828c57089a03c40478307020e120424e849904da2e8c26f8ddf121a2adc4e444df95c6243c11389d484db272c48c89f30cda275a083c08f060e0c1462b844d01e2041c5d1826d121a137c27cc2530d1a1bec14f86cb0b21137e33c89c888e30c0423844dd8d1a1bf437886f30b222aec52485590c8a1b4a136c107011e0c14183867904d911c637e8dbb178a1bc4272861f089f001463a426d98ae2e8c571826d089e089c46189d51b4e1e9c1318470892b1bcc2928553148213c462688d688e3094c56e829b01863b7c51088d6889f315c5d18ae30d16243c48b81a10df61bcc72c85250aa61fdc3d6861684db315c5d1819f102a089e34586fb08e1067e3028916820f023c1838106825b0c140964107860a19f44e5812d1231023e33e8305089a03c43a6808f093a126442f8107033e1e046ef419f85ee09543458ae30f3a1bec4ea41079396275c27c89f2811f217c33e830501e2023c08389cb1cb604be0c08226820f095433e874d060a30da047c2550cfa1d34182808f13960bdc167867913921bec5bb8d610dae177c2738bfe811f1e643e58305011e0bdc08381a1025e30f2083c799011e0c1433e874d0d16095417b879d0df61f2c33c8106825f336c408410781e20c1472d8a87024a275448b89a5061e0c4409780a909fa053c3b58b2f04c609b43d287ef020e11447008afa825f235c1f48740811f1f2c33e874d111626a448c89d7061e0c440d084950c320bd450e823d11b21e9c3d580a909fa113c13187f3171a067c2a9808f09ba137c09744958cfa)) (q (ReplayFast.packedGroup 6 0x2447582b51aae23947348ca0814b17d40528a1c82eb002446588d911720ba450e87a9056a1efc6ab8279118903e6465846d119d032e63080cb1ae227ba065c1f118c101964d984ab1381010e37883b10de500e600480cb00721ab407c403981a6032c02182a9007235d45fa8e6b13dd00e6065804305521a342038d571aea019433486b910be0b7c20b81a1017e1cf424087b7047a287412087a50f4e1ea43d58207040a080c3c38a5304c61efc3f9821118fe08e463984770cf61b0c0a589670fca13fc27a8d41011628a401c887080df287467081a280cb032c02182a9080e35d422881a108921a346ab86dd147204dc05f8cc50e7a217c16f8481095616bc182897906aa01943d187a50f521e6c52987bf0f6e08f411c82410d86081c101867b02960b1c27f84f5192e05d403744518086032c2038417855211244eb82a9089237b209ac98d026a27a2203c0091cdd032e0218c610012032c4dd434389ae1b3209ac4230b5a190a021c00906861ab402180f98df6313428e860c80870d0c35686c1028e00241a380f1137623dc20b8407026a0b6416d885f017e095407c87f50e5a010c0e64135880e27540d080091376051c3608417122e1ab462683010dfa1b644f685e5143a08f43d287a90f0e1efc09a885f177227244ff82d389520b4c4c544078012051c36084170d5a1bfc62643439cce3184228834301a7034c47c4343801211c436e80350342121c4de8343017e0ad46b8885f05be355c4f7898d047a12847728bb909e2101a243c00908e2068417483550f461e945218a531c2a02fc3c584771ae22fd223bc6c309e219ec2af4471860e09b442f445198c2113e227800908a226f4236c2b50891114615a84491c3103e617a80f8889f37b44eb44498dba00d43828cfc88430c1465386f1076314943048b3685a308f43b386ed0c7509b617a8255056a2d8c0b48820826b0bd412a87f5041a04d458140799376030c06689c90452129c57c4043826a01e2004c0430012315c5ec867904d904be12c82d1186e04ba1a7c67713b905ae33b8c1482cf08d4036407982d601e40b340438cf2010c749826d069e315c37d80351a36315c01a8ba30012113407882d90df61b5436b8d611ae20ad45cf860309a217542b2434f801224e437d8c571746002416c86d50dae358422682b51b52095454c8b6519261482136c00905b23a4c33f826c85a7068c4ef404385a627cc00482df00120d0c02142d3801239ec16980098012315c5d0420b89d21522052ca550d85009619a8814801303c417c80f705f20024012820b089a03c40cf8e78804b002417c8025028e2d6c210400984160d3c22482f9004a02a4004867d014a113c37d8da8869f112417c83b11b520d3c15a8c5c8893002401281950152082c1d884211bc219f462b82f9006a113405284fd0892113e0ca89191396201451d8354814b378448780a51381112637d8c3f0a4a0fea210c3b10416315c17c8035004a0654004844d056a35e431b834f0cfa335c61f85251cc213f41fdcaa906a90d3e10582f9004a06540048c570df60d5433e83fb13ae1eac1a784fd08ed0fee33e898c84170be4382820b09022aec17c820b09023694243849b01e21c142e68d5b0e522602105c2f90e0a36a410582f90e0a29242d18abb098e00941fd8421053e094c62b80351bba052c33f80a9032a00241a38e3d13b60d445be838f0f460754523858a88430be4105866d1ca90fee17c820b0e0a357a105c2f90e0a36a4078834705f2315c01a8e7917460ec410580251caa029470943ad856a0bdc3628b650da9082e382853b09621ca465c8ae3193a0e641188c43075a1b542ba82f704150ec66b882f8814b0024052434d886e2cb219fc2530d1a139414286f3031220542a2430b83c6308a0e7c68d0dae2bc42fe8dcd089214fc27786f30592073c12d830a82771a2c36b8af11b9a2e94224853f0c4a13bc37982c9039e04ec19f43498baa180a185c57b19250c2623f83b107310be633c8e92815702ac57842dd8bfe1d8a052c0cd0f1d00960528295051a03c433e802501ee3b7c46b42c3867a1512055c68b15c614ec055817d193a08c419f40ab8d162b8c29d8c95145632742b986470155053e3048d12825b10f432c40d1889214fc3e340ab87f210fa052ce79014a02ac5b788d70df6315c00488cf187a2dbc46b8035093203c473c8ba3089a04b46b88a4911aa0d543d487ab0f7e1fcc0a78c77119e067c23180d0829f235446786d71aba13c42908b9909c223142e08c3e825b00244678c3d16de235c73c88bb025a0d543d487bf029e0bdc63b88bd047a2ee4068c2b501a209e60d188d0829f18c462b80351746113436b8d5d0a4213846d48c3e825b2f246b888d4815719e405540ff982a17f44ee40ab9cf20c04052814f01561bec09640ab84a61a341808c571746313436a8d5d015613c4286833d058601d42fe85d70dde19cc292854508da2aec07f89d513da23dc0d08aa91439053e052814f1cf21bec749420b82fa0cfa0a7ce7918ae2e8c105814f18ae00d41808009089a0ad40208a371b522d8c24c85cd187e001c555852500dd09b615a8b630fc9053e62b8ba306021b542f28c4d09e2002410580ff13aa25bc4438917029e27b40d088f713be0d5411e87a30f521eac3ec87bf0fe6154c29286ef0d16) (ReplayFast.packedGroup 6 0xaa46ab8417014b0b9c11e8a1d0f521efc05289e10be604d2052c2e70149032e0ba88ce81930094053806501570aa455a40a7804a00e436e800911d6232c17380a70e062b140648a74814f002401c802500ca2d6c05389b1136e232c0ca88eb05ce0aa4346826901e226d420386ad033e2e7c6ea8a7f160212042d1823d12fe0e3c12984f9060a0d443d187d9148e09ac2c381d50c120a1c64e80c30a4a11aa053c0390012232c47582e7004a019413480ab0df6029a055c0390012232c47582e7004a1b744de80ab0e062b14064c9b9014b140c05240ab801200e40128065119623ac1738269014f002407c8a7e804b019401c88f711ae0b9c0ca80251392029c05586ff0dfa27544f6848d143a1eac3f98a09141a0b9c50e87a50f0e08f400489bb12de2694443858105ee217c3fa808b13be17cc1208211040a081c06540ab91ae23dc00489bb0d5a27240ca82e712de269444488870d1a03c42c0825305ee217c7318cc50fea022c4ef80c913da08f42f980ab13aa287424682410f4a1eac10282070f0e1fcc1088a09141a032e01e8a28815714445138e2b08be219405540c984a60a6c356868d1112398c6628673019203cc26b80fd0a12032a07ecaf1075601e45b240f38d5a094c34688891cc60a6c66280c908b6219c065c77f067e0b0c65240c98a220b743b0845f015712ec1c440a7804a00e400489bb00ca0d1c07888890d1a160414d830306662d9c0c082d7198a08242f08b5480f3078c69e40258072235c47b82e700ca009403c86ff0dfa27544f68a1d0f521efc37e89ed0dfe275400489bb11ee160436782d3015501e647b803900ca00244dd802500f227b446b82e7014e275450e87a90f7e0b4c129829b067622246048055001226ec2c082f710be235c34680c90142219c0a187f501ca2b3a064c2e713da28743d487bf0f4a2cbc11e80091376110c0ca896f110e277c2f980ab09e21dfc1d0818f1cca04ac09989e68157110c18a40a784a60a6c19d86ad0d1a14ec513830b1886327203cc6ad11122d1c126820f04a60a6c0b981cf0efe1b4430f86550fea07bc5504025801226ec1a38581004a0c0a036c399140d019601c80cb00da01e40798195014e03f437d86dd006a1ab415a8da9146e0ecc0648b9f1aae168c240806511ba24144868913121e08f41c78423029e3452032c93910be0c1c0328a4511d9019642f83071272002411e80ab1302019468f89c281fb029c0ca8009068e03c44858e49136202ac37d86dd006a0ad451b8b9f190a040a053c6fb001203c405388eb05ce03e6004800d12fe0ad454c89b500de26ca079c079019601b401c800901e2232c45c88bb01f208f40d080a7119a02ac064c6fb0d5a0ad41c98b9e8157217c49c8bb8814f1bec00680a680f3032c03c806c814f12ac5a28d5b140d01e637d86dd006a1ab40048605056a35c46d48a37173e26e41e985a30b9a12042558989138e1084066838f0f161e4c3ca877b0f9224b2036c0cb007223dc46b806d05ce01e44ea8a1d0f521efc3d382630f4a1e1c3d187d9148608f40ca8917134a1ab405589c9019a12344028bb9141e2f44053885f05ee09544ef85f303460904108820100760b3c39c8305020d02ae48b807913aa03cc1738a1d0f521efc3d287fb001226ec07884430d16277c2f981a3131612a407e89e70b4a04b44d280ab019103f6254868b08860e543ac40c985ce28743d487bf034617cc3d382630f4a2cbc3d18a47148608f42d2864314222c1407e40ab801226ec1738a1d0f521efc0d1898b095217cc22187a5165e1e8c5238a43047a06544b789a5110e030c0648a9f158e0e344f385a51562162c58284f7015503ce1738a1d0f4e098c11e819501e627244028bb90142217c0fd8ec481e7168c1738a1d0f561fcc3d487bf0f4e098c3d287fb165e1e8c5238a43047a065400489bb12de269444384430d16277c2f981a30ece190c582898b0b8a12a44f3861101e603f4096c0a108ba0df42be40fd832a0b9c07e81010a9a054c01e8739062209d2079c4430b46030c0648309153e2ac4292838d09ee154c2c580f3015709c40cc815280f308f400489bb0d5a1bfc28886d705ee00244dd85110dfe245c356834710be02ac5fe89c880db1ab400489bb13da1bf410788d700f2152c48b89a5068e03c409682f70276217c4e4816f073a01b2107ccd316e101b624680cd032a2ff4183823504ea1e543ae8805020a029c03681f18a5a049c3a4416f8dfa1ab40b785190a121dfc6e68b5f0c3e237a0b7c6d310260d0a09dc6fd11121ab4345813b0a121dfc6e6861f194a19542a18996825b152c37e88d7032a00244dd891712de221c356834701e2168c2df85cb13be279c4c584a1025a272426b80cd1b260e3c0ec869902de198c1a184f10a121dfc6e685cf0c3e1b5417b885f17fa0c1c1198a1f0cb21eec3f684190aa20e8c1bf887082df2724066838f0d32364c0eb81d90a961bf400489bb12de269444386ad0842287c3aa88050142029c05188670e4e37343a28af102de1dfc2a28ca4825b1bf444486ad0d1604ec28c85090efe373430f8ca50daa1bc42a182f71456265c09640798012245c4ea820f00f23b4c0ca82e7060e29b2065c0390dba318401a80cb089e05d40f888f905ce28743d487bf001226f415a8d57047107c61758503014a))) (q (q (ReplayFast.packedGroup 6 0x2454d8d6f10a5101e1a88d6511110ede5d183b687df205c4d7888c87cb22441a8888900b2008400d801d00062c7c408854705c637ac43d43d386a20f94448800f07a6218a1f2c3511ae222221e9c3511112172400f801b05762b321dec2bb145d0eee1a88889004200746bf43b78cfa2232068c68b01a10ed61568ec487671c0459243a3817a05c21d0cbe509b634ca09bc85d026e2174343839391120d4633b888085d30ae417982e906ce09243b44343846218ba16ec03301be0b745868e2e863b0c8412c82ce862b36345cc410d9c5e043458642dd896e2fea127c36706da093c3b441dd857a0b7207dc2b905d101f62e5824b06ca0db403e80fb03fd01f60be807d077a1d4a0b8c443095a116a03bc1dd1292220c6de89e7063a003c4f58171062a35bc5528bbb0e06356c26280bd056e01dc6fc431583ba25246de800f13d60c544f343258dfa2bc2191c25715dd077615681dc843f0eec39e42098cae356c66f41dd84120bf40ee415784aa3b141928157084a0c8a104c9db0fce2a5c7604141843e082204ac2ef18f6025450b412f82821acc097433f86da0d9c19589a6867b149418283fa83bb27a433d89da82e321644db4071860e0a443d687970f3e38341aa8273058a05c410a80711b7e0772199c0350e0e1bca18ec9e7001e00d218ac695115e0c4607b8024861f063c4a6430b8b7e300c31440d98896036423d42eb8a06069a107cc55041e1abc3bf42e986da0d940de8768824f0b1c16281270252259216fc68314f10b762e38b3e81bb06f41b64085857a0d1c0428e6f098a29c418f82dd1c5a1c6c71b8a8b05be37d432b84430d0a35e46ad8a9f08ea03745ac42df868e131415e8a71100e0c7c231872f073621343e4807705be262203bc31f098a351403b42df8a5612246f84085857a1c4459082df1372092c2e48c831c3e0bf41b2836d1c5e08c404242df8e220b7659082d3898a2112161c6ad092d09e605b873c84e31ad456c86f084db04240498cce84d719dc478425d87ca00141ba837908b109462fc821107de15f211cc00901e200944df89cd007227d211ac6690417117c4328388839f183c559863a831f073c15a894b0b92368c4a182351276252c2e486ab0902082c0e68a59149236a444d8051006a251c47f8949019a0e3c33f8941097a2514295818f0fc21f643cb87ed004e24741368ec5117e35444a7423592961724355820b17622cfc2608945113601444a08a5917f2292433086650cc6197c29588ff047219f411a872482ef14b4093846b14e605da120c46f072d08e6133869d0ce508d63f0894f0e6a056c63e4227839a03d444d421b819a35ca105c13314b908163428064839f38c471d41cd819629344a080bd056e05642f88000834f17d417686c2833f1aec3394199888638aa0c9c17f0415063e295846a82eb1a34113417385e639f2055c5091c7d00e6055803882df0f74456416398ca099a0b0c68d05062f6c4bc415b815220120acc4c5173d054e18e82c504361b8205ac7310169053e1eb83e30c0504ee35986d6826b12ac6974133816e1faa08fc0d5015e046a00cc46708ca033c00c4107801e23dc38888e0820713146ab873c81fb097408f40c980a6094470f407b817e094c34680fd0536334403d8cc508bd01ee05f82530536099c17a80fd019201ec14d868d1aad01ee05f82530536099c180868d19a203f455f8135070e0dd419d8133198a04c422d8b0b00c612a426183b909760ed403d81e303d2040c0448159159e04b413e800511c6041a03dc28703fe060403d4135817e094c14d826705ea03f4064c3ff07120f5c1fa8133019103f614d868d04a603f46688cc481fb053c0ad851b0a16144c3468253017e051c0a981610262001456786b5026a039433981030bb61be407e84530712351409d41618d1a094c0b086b50ce6094c3fa837b053e33420b0c4110cf637ca0a9c51d145904ee05f845d029e056c28d850b0a2614743468abf04a6098439e8cd102760dd40028acf06761ad407280630ce60e6c08189990e46176c37740fd867a094c05f8003088e25e422f845d02a603f40728acf02b62d3207ec513017e03f439d8db709ad03f61298513017e147455f815b159e035c07e84d682a702fc223845f0a36142c002868d04a61ad433985db0a26147422e8003157e04cc25484c10a8a1bbc3918437029e058c213414f817e2d3209dc05902620dd209ac6b51a4904ce05f8abf0d1a094c14d8b4d067604dc180815502c2069c4528cc508b6117c4198acf026203f407281cd09ae020c03e83b7070e07fc13e81e30206041c09688e3000904b635b84ee820f1c8c2ee41038a8a13ac1f186be81fb1a5407b80cb004a382a065ce31129d0326346825302ca05b45bf8261050a0a1c668897903d207b404440a78622064a052c30f046a350a036ca970fc501ae15485c303c618a4337859c80cb12ac15a8a190cae356c644403989560034035806c804b009403282a90d1a00e405380c91aae2d6c38286fb0c9a032c07e86fb0dba0294079cae50cf62c1a064c0c9004a029c032803916b603cc356868d05521a9422486dd04a604dc66281ef0ce61f5c5b2857b18da176c2a286ee81e700e401280a700ca0aa4224868d1aae357c5ad87b7019603cc07ec8f911e223bc47282eb01f317bc65040f38d1a) (ReplayFast.packedGroup 6 0x2042111cbad044514d635783c7099e178a194c4970e2a092c2fe84cf0ca9014e23c805281ef198c33883df037a0ca407b452f8e2a2f7a074c0e9030e05ec1b440fb85e603ea23ac30b005e075a228c0cd004d109e15d84f4884b1a5414682bb057e252c458800f004a27c2015c02b1785108634284ab0cae356c54f422186ce08840bd808300b1001e54b8006867f0cfc4a54417855e2ed2208c443093a19ca19fc007055a2a5a001c003067d0ba600182e885bb000c16e410d80060432127c003049d03ee00180fa80fb000c03e4095800602520ccc003033105860018160875b000c1d6440780061d0a1fac00319890fbe0018eb287cb000c41943e1800614d21efc0031c5d0f56001852e87a7000c58e405f8006017a1dbc003134d0e860018e2a8727000c399437b800626720f2c00303c90de6001899686eb000c1ba435180060dea12ec0031635091e00183e08437000c1bc41d980060f520ebc003132504de001897c826b000c4bc41278006255a07bc003127d03260018b1480c7000c123405b80061da202cc00300c5014e1708126804312a423a400180060d1c00f8b610dba00041ea83df07c2008420a401f80060f541ef83e1003e016434a805280b3000c02c880906f20dec147829516f61fd40078c351535016607886750fea003c54d80f70cea014e00780251535010e17b813a8043152c25f8bad04b9007e2c4896a803b172c21b8dae8037125c23d81e308d5004617e8db48007000c1c980c916c20fbc3f582bb0022007454d80351ac500461c9800301920d4440883e50036173455587e5003e04dc134805b00b2014c01080110dba0b8c3f48d8517ed004600d83930d361a7c00180c916c20fbc3f583511022173455584a107ca108c00f85a3026e2a6c07b8427084a105c3f480cd1b260e3c1fa80430d3207640eb821b10120c1419387550f76261c42f8d4b10ae00a40cb880502ee028c00840c980060d4440883e50726006c2e68aab0846007c3f285a300b6016402980c9090212e4262869f0d361fa456882e3071e0e041db83a1153503261c982bf00060d4402d805900a6007454d8407173e10842bf8808803b000c1c9801b0b9a2aac00f83e506a2204402c8021003a1b7417184110fd1006e001835110220f9406484511536006c1c9801f026a014c1e984410042161434287e905c62aac1e283c109820e2a2c2c00301920e4c15d835110220f942288a9b003e016c02c8053175220242c28aab05c61fa432b857e8b0b000c1c980c905762ea4404805b00b2014c6ab857f8cfa2b42064c3d30006032200fc3d300060e4c02d8021003e125424d84f908d6176c316845101931fac06483ef16c1105e1c98021003a12ac2dd44118d0a24221a8c39306a2014c02d8059097a105c568435187260d44001857f0fd60fbc007841116c22a6c01a8705177515fe1c9800305761f9421285e704dd0d0e2bf834280fb15fc03e42df8afe30ca03bc2df00ed0c2e1858076861315fc18443ad8afe0eb2035c06b00ed01e603c8076896b12d403b457b8afe1632145c28b00ed15e62bf8b648acb2ae403b455f988201da2adc62900ed153658980768a872b6c03b453d9cca01da29ac99f00ed14be6e280768a5b168403b431f863e01da294cacb00ed149e6d480768a3f2d5c03b451b96b601da112c57f0449142e606807689ff36e403b44f98b3e01da27acd1700ed13ce679807683cb079403b44eb996a01da272cac700ed07860f0807689bf165403b4395872a01da26ec62300ed136e3138076899f187403b41e383c601da257c68900ed1276347807689371a0c03b44978b7e01da24ac5c300ed121e2e2807688f71a4403b44778b7a01da238c57f0c55079e2bf81e688df166c03b446d8b3201da235c59d00ed114e2cb8076889f15fc50244498c4201da1fcc57f0af50f1e2bc8076873715fc1cd43bb8afe18ba1ccc57f0731054650d8076826b0eec0a883f907fa0d444448021003604d443685cd078104d61e38003102205441fe840107b20f5c1a8888900b60164029841715a204d443d854507a6114c22487110576345c227862b0d022992229c00307de1faa224c3d30c0205421f2c3d311090f1e429815107f20ff41eb83511112016c02c805307a60afc1e3888510da105c56884c5063e108420383e500ed05461a8888900060eec0a887eb07de214c15f88811d6a10861a8888900b2014c00d801d098a2d0c75c40c986a2222415f805b01910fbe0018351001e2a6c444813704d2156c012415180060eec40883d306a2222409b805b00b2014c010801b084221ec224886d0b9a1db426084cd104205440af8451112219f465883ee88a30d4444486811c0d11261dd83d700b210842a2887b06a2222415d800310220f4c1ec805b089e1a0438384490c561bbc213c6ad084d113e44283511112016c010801f112218b4171859f110511261a88d17111110861a8888905761084383888100062ad475a442186a2222400183bb07ae0164010854719be1082213c88d07eb19ec44043bb86a222241fa83bb1122003c43182bb1b290fd61a88889000610941fa87eb001e2a6c01a870508922eec146802502a10fd61a88889097a143c1eb805905761c7422486a70a922f2c1fa856e884b000c210c821082f19fc4404411800620841a88889001e)) (q (ReplayFast.packedGroup 6 0x229c066824b00a20dac32d802700c215a202dc2b10e361a9434289b100b6161a127c65f0cca0bbc12783650e5a018a2c3c2b10e361aac2408a491216181c4df863104960d941b582ef031a249418d8085114e014406680270f2a1e443ae8849020a1cbc01181b1038615b402c405b8c120ac438d86a50d0a26c4524890b0d56181c4df80770c620c141a180850baa229c066824b00a219742f6897f09a20e3c4da84390b52016c2c38925101a1e5c01345ed8c620214028824b114e0ac438d86a50d0a26c4524890b0c0e26fc65785ec8c0f1c6c34085c9174d17b62e586208b8f0c0446545c58a0e14541ca45c389da151a176c03505da0ef44f842ed806a0bb44c784c1161e1a8a176c5f505da00d465085bf897a0ac435345a785f62d8a2cac25308f619ca274c4af0b29008624e844300410f3e3d883ce87671ab41d9417182e2298c07e40c5818a26ec5628035081d0096007823d004a23ea241c38f12c5103e26586a680a7015c1dd86588027004c0294071802601c20b3c01302cd103600985ec8817004c514431780260c5a204c013155d0536009814c87a7004c39543cf80261f121e6c0130e890f2621885768097178c025439598220014000438189d2181a111c4ab06110646218850f0add004e4cd80130cf626a2010c3950041013e11185cf0bfa1b4a026c685056212c4353404b8a2a1b6a009c04b127a0ab4009804d134a1c4455a861c809b012c49e82ad05fa1e8454b86168097064400989a5001e0ad44d686fb06222e1c4514013932a18641c0804b1336170c40587c9009a2644523881b0026013c4d085a7134a103420785cd056a25ec17189ad0d5a1bec0ac88e71146068c59b893d120e0bf41e940138b4e269415a899507020f24451848d0c461fb42d389a5081a10246ea89ad002624f42a78711175613c459243c9809e26842d389a50702265430c82b71baa26b400982e3127a2c244bd404f8b4e26942e485a7134a1c341c08995009e120424686ab056e228a027c9950c32012c2e1880b0f9210342058464809b1034205848308c9012e30e8619079e0f341e4804f009a012c2df89a10b4a325a2dfc5a7134a18644cd85a915c225ea2d3c9950702122c30c840d0816171c30c83cf079a0f24027804d0096169a1c0c9950b8a24f41c089a50b7e185a2d3c5a7192d16fe2f182fd0b7d0e062e28619079e0f341e4804f009a012c3138481098e12f44bd89910702325a313c93d0562178c353865f164a144430e45c58322269400780350bd626b42e286a71d9e0a3431345c5899612f42e245dd8a2215bc21a86470d9a198c37745bf8a22186420685bf0dae25ec60c85dc8c4f00944514623881a102c6ac4621886a197230ec9910cfe266a30cc6190322269230cc619135a1bec293461983222694007893d0e22149a30bc679132116fe2e7859d8a221b5a0c8c3cf079a0f24027804d009619dc64b405385c2014a0bbc19102ed0eb61d6852688eb0ae423a42238976088a015c4a10055029e14780a68aff172c2bf42a5854a16fa2cbc2b90b390c460788310866712dc2cb42dd8dba0cca151c2a305b9000e15080028b9f12ec2e741dd8e3607722a5c54b0e3d134e2a584d2838f152c0e341cb8a96072a290c54b0a41135e2a584d689a3152c26845758a961c8221ec54b087911062a584408877152c21d41c98a9607222a3c54b0a8d15162a58544808315d402045738ae601022b8c571008115be2b780408aef15dc02041bf837e01020e1c1c3008106ae0d58040835f06bc02041b18362010229bc5370081141e28380408acf159c02041c183820102253c4a7008115ae2b58040896712cc02044c9899201022b1c563008115a62b48040887310e40204435886a01022aec55d008114e629c80408a7714ec020443188620102287c50f0081145628a80408a27144c02041b7836e01020ddc1bb0081145e28b80408ab3156402046118e32010225fc4bf0081144628880408997132c020460d8e260102302c6ff008117ee38e80408be31c2c02044b18962010225ec4bd008117ae38780408bcf1c1402045e38e2e010225dc4bb00811776206840f0d5a1b7c4d645cf8cd21abc35882228b8b171445144c7898e010202fc05f10bd0e06207840b081216a41c08d328b8f341c2e145c5801226422bfc24b0afd170e205840f0b0d12d618d84b48b8312446a545bf8e0e0cb41b5451f8a3e13e223ac47502a116f624e83951a7d16ee06b8b668b5f096c6e545a1855a0bec0b4459f87ea116a2cec1bd0f050a76129829d161a2efc1ef81d715fa046a2cdc2530ac9166612c81748617078c1508bdb03ae0c2a2bfc2b917d1115615b8aeb017a1314133867106ea1172184c2b50a9901064e7867b1d3a27540208945001e2b9401a89d91d162eec18888aa80830c240208e9d13aa0ac44eb82fd0e221154353865f0daa357465e857f1cb9161636a8d5d0c051156745830908aa1612184c0411d3a275415889d705fa1c4416186d70cd619a432f86b11756240c2cc857f0e220ac435380c1012612542e681f709a2004462383088b33275c17e8e9d13aa1c4436b82b1139e197c35384c51c8d010674e89d513ae0bf402041ad835a018a2cbc39501b1165622486ee8b230b9c401458d892e11ba272c4a909c9161615689d705fa24dc133457f952e) (ReplayFast.packedGroup 6 0x6427884f716de0c04053c8ad136a0acc05c80ea803301c41e58caf17ce20a424586750cee1cbc427879704e6075434b852b109a1f24232838d0b0627842d1846f04ea033c3cf88470fda1b7434a8d870a9e1d3c1cf80190722084c10c87b90f661ddc3e7842b0c6218b435785d5078e177c2358665014e0b641628ed2814f049436a82d50aea217c1a3812b034901c62458be710521cbc427879704e6075434b85a30a5621343e484650b060e34237860908c60dcc42586770fda01c42a7839f00320e4410c87b50f5e203c2dc8635083e1dd40a64071995e2f9c4148679091619d433b872f109e1e5c13986970a5621343e484650b06278413a80cf08c60dcc40d84f1014e01c445689b5056602f4075ca9707c901c63cb8ec705b21e7c17e82f710be01c416288e1040e080c20440a789161a5c2328583071a07542d186770cea19e41f3850107e20fac5b780a70b6e03ac18089e081d719dc4ee846f099e19dc4f088ad136a37cc1598a97017a0dd45b640a783aa168c2c1838d08de182400c8391042a1ebc31f80a5901e16e2039cd8700e6153a001c2a10bc6000c30b81b1076e0d9203bc71b00ed025612b8cc6804b00944f14065816e0e8422f84bb0711009639b8145116e019400489bf004a2a6c14d83f5012a2cf44fb88fb15d20b641298035173a355c4f8898f04f216cc11e85f3095612f45f98289139a206c182838f148e0d2c1414095804a2cf44fb80eb0a361cda032c95107062544012829b014a27dc03282ef012a197c63d873f01262a6a04ac0250536094c19082ef028a2dd418e877d03be0252052c95107da21da032c8db12a20b94032867513ea2bd4176867d00250196052806511f5029601289f117aa380c6af4065828a22dc2fa8ca1131e2f54012829b006a2f4a012c145116e2e844df83b3098e00944a882ad07062ba446d82d911f62f5401a8af51c06355c2fa8ca1131d009626380250d2a2f52012c145116e14c428984c707662e844df891b12ee223c4fa8035056a355c0328ae9131e273416c8491019a14dc49a8a6711b623ec2cf80a5014e0d6c1198025047627c41e985c90c22140c13b883d0fe21b0c504840c84ef098c3c88105004609da2cfc145116e246c5d089bf00ca273406682b5006a355c4c7849115d20b6428984c70f4a1e9c5298263020202841fa873d097a140c4f185f70d8514de1838a448a27131c5d089bf028a22dc29b88db017e0e0c4a881a10a2619d44fa84bd0b3d14de26383b3028a22dc0ca819712a217ec5ea4199894e0662263c9f7098e0ad450944c7828a22dc5d089bf07da38944a8891b15d2131c180893511b60c1c5ca87a314861e2c4e689e30e6e019601a806487db0ab41f644c785ee2ba21d9ca13174226fc48d8145116e00d415a80390a4e1a9c1d98a59139a120425e89e313e2033417689510906208c0d188fa85db0ad417689f707db0bf457442ed8706236c0a288b705da23ea1d9c035161e1a921c1c2ad0b4e2a6a0a2c9e3028a19fc4df437b83c22d0214ec25303c61f5c1ea4145856602f41fa814513ea06ce01a8102826302bc06b829c815b035c05681b302620162195c5110da506ee0dd8058859b143462640e18656038414042c185fa012a042c5070a2a20d201dc2531665004e75d80130d2a016c4a0800f1ae226fa009c085128238544de82fd1b3a26ec1588013124a0b340a04013807602144a08e1500c226f417e8d9d137626e400989b4807702144a08e15137a0bf46ce89bb0562164c4df85371aca0ecc1bd856706d9004e16085270b4a0ac42c988eb0be61b7401d823306ca0db4182817d0026071c034847d084629242e6897e80270ac401d823306ca0c14475823f0b26232c29385a50be621d44ae804d0c2e26c448583ed0ff215f4161897f07062ef4009879f10190fb64538a43148e1e2c5de815f12fd01a65738a9d183500ee293860f11d60ac42c988cb05c216942f9887512ba01a431e881b104a2074549878d0ff608341088251040e080c01d85c680d3149c30785a511d617cc03488250c750b0e2e684c70d5501a6293860f11d60ac42c988cb05c217cc43a895d0f1a0834108820704060fb403482c31526171e2e38c1718b1171e43a895d009a17b44d883050a661b9a161c60f0b4a17cc40d863a810b36744dd800f137e021418888a6810b26d46ce80851376003c01a89bf137223ac767848109962b544bf81a30846209441187ad0fe638644de81150b8e0b0c36a8d5d09e2180c2a785d51a21171e475892505b626fc11e85c7018b0d1c0a3819d06060d5c6a0811512d902164dd800f006a23ac4dc85f3010a0bdc17a89bd1196187445382b71d9e03142408ad51d5620e230ec00f137e0c444dd4619834633841ab4085801e26fc4dd831101090b364de86b302e6055c5924141855a09541b28367076e1cb40bc86bb02820b32093c331024e0edc0e1836c8c2f075c0e180028c0f04a4095840a8bdb0ab41b2836703620eda29bc9bf0a6e26f22c3c2db1c0914de08a83b316d6357430183e30a41093e29b856e810b3bb44534061937a0bf4776405b8b920ac438d86a50d0a29243188061060a021402d86ab00ee092c32d824f0d7a01f42688568849f0bf4737406180b60ac438d86a50d0a26c435584811492242c30389bf0c62093c492831b010a)))) (q (q (q (ReplayFast.packedGroup 6 0xe3c3078c290dcd00ee32d865d0baa0d0a018c03d00fe00c44a6800f13ea00ec459829b0b3200244dd858100f6094c34680790fea09941818aa1088e1cf435684d7010f19cc3028579065501fe01d88b3129a0a6c129800f13ea007c14b803b1166253400489bb0b02003c4fa807b053601e43fa8265088e01fc1818b6716aa026416f82d680ff111c03d82530d1a1ab4762867307f20f8c2ed8143064609f40728271011e1be2018c03b1166253414d800f13ea094c19d80091376160403d868d00fe01e42cc87d700b200c40ff87f504ca0c0c55084470d5a19cc1fc83d907c6176c58585110d9e1514377407f80f200ec45982330116262c04e894d001e00244fa89bb0d1a094c14d81e900f616040b0833b0fae0a0c46b82d913da0164182819511ee01fc04389df0be616940fb87f515420e6c43e83c08117022c04ec3b703d20a8407087f48117253400789f50d1a094c14d81e90fae022c1bc89ec811708cc4a6800f13ea00ec4598253053605d400489bb00f6160418186ad11ee1a341418305050e01e42d682d913be17cc14487f504ca1814288809d065621940324079807622cc0f1847b00f218c401e894d001e00244fa89bb00f6094c14d85650abe16043eb8175060a04d416c80d9046604dc04388f706061ab44ef85f301be262c2d982890c0a14441958573029a180c29d83fd0115037e4a6800f090e1fd4132809d0a7a1dfc1d58ad708de0e1c10e8d4f0c0631b206cc94d001e27d4129855f026a0a6c0f180d91316121c5f540d99166253400489bb0b02003c4fa825303c60a6c0ba807b060622cc4a680091376160416c82530abe0c1414d800f13ea18c446186ad11ee277c2f985b305121814288832b033211ec0f180d90baa175c29640d98c021dfc30183fd0f120a1c045cad70ac100f64ef81d1007a160203cc9ed03c6094c14d85650fea024c550808b129a003c4fa807902c20e5a045c9df169a00f617e8e88807700f44f6803b03c6125c045403b81b2277c0e882530172253400789f5054e00ec346889700f616041fa87f50606035c56786ad0286036e33983e307f1022e05c894d001e27d41538a5b0f122e6a01ec0d904a602e44a6885f001e27d434682a7015a2e6c01787f501ae16bc14281e3060a277c06b8ddb11ae003c4fa868d0b5e075404588f705b608f4443896f0be6169473f8bd7023612040c681bf06ae1e8c3d287ab148e074c3c387fb0fe6379410882511412182c01e840a81b302e44a6800f13ea0a9c2dd87f4815f14e42838572815b036c06f869301b212dc056839903c63332056c0db021e0a9c088825b1542077c05780ac8223036c06c84ad097239ca06cc0db0d2604445c980d90435044606d82a7027204c4753811117ae0dda09cc9fb01b504c608780db01be0a9c0908033005e27ec3b281df03c601640c5839917e1043e09c80da815b0a9c75384b301be112c056809f08e6060c27685c316ce050a085c0b1159d036e08781ef054e036c346810a821f036c34682a71bee27246ea8aa30429042e2d787e881b701844a189cd1bee003a030c0db03da042c08780d701720dd410d86750cf2117403040db817219e406d410989861f5206dc0db0262208206dc0db017219d41298417101103de0e084bf0245036e06b80b101b502e607b8109017204c4555410d8e221a9a084c68702ba0a9c01982a30b9a355c266839b15fd03de09887f481b70a9c58683df023502e615380b901be2c340f683df0242046c25c8e7e8173079406b87f5054e079406d80b9021a043c084815d076e0a9426584c5042603da084c3b70e360fbc13e836a81ef186c0f240b983ca036c1ce815d054e069405c81c101ee0f7c08481df04060fbc66c873d0e0e1c4410982159cda26c2109c1fd0cfe084a0fec9e305c627720d2c1e501ae07f461787f48173079406d83b7054e048c05c81d704ca0d8a05cc1a5042a0a9c09180b903ca036c1db80d7073a076421d804980921bda10ac2a71ada080e74081e4834b07940d2827f03ca035c3fa85fb1d9d069606b81a50bf61fd20f2c2a7161a0f7c0f68121161a0f7c15381ed023639fc26281e5099507b615381ed005e075c14041e58d0e0ef458683df04060792109cea1137d080e38382a503ee312a0f2c02502ba07941718e5683cb04c43f441a5854e0dac6e183b6833713842a2415d87c211d40f1847b054e057402b82530abe04c43b2832d048e0d44316852c82bb094c0f2414d878e1754208852c828b06fc0d78058827705740e2412b8ae615c421a84d481d715242b940cf897610d42bb40ab897e14445314019803228b2053c24307bd006633c8677136a006418d885f0d2a1b7418283130cf2122c33b80a70c6202ac12a852b082e22b414980cd08ce1f6453987ed1052212434b8cbb0c6615542d0819711a102ae35989410aea01c412a813b0daa1f0c4d540a7928e0bcc12a80ab0e2a029a055c2f3027605cc27380fe814f0cfc4dc40a58bfa02aa038c2f705fa247200cc01905220a4c03840738066130c0914071851a19d433b89e1128e0bf442a88ac803314ac2458caf17ce1fb441486790cea1a5c33b872f109e21343cb87c904e611942c189e1003201cc27880a516de0c0403840a583360e942aa839108521ebc05240718cee029a00cccaf0cf219d433b89e100e2) (ReplayFast.packedGroup 6 0x126402f88d1032e02a40288ea31abe1a1448889c3019a14ac67d405f85fe028c07f86d503b60b2a02dc02713c100ee013803b13c1009e02f80270c6202e40c7805b007718c405c818f00ee1c6c0178d710b92037c1258a351abe13045a88219010200ec153857a804f18c405c818f00be016c03b871b156a029408b89cb0b92092c6af80270a5624644c685a904a22cda02fc0a5022e18c405c818f0e3601f42e4805f1396058e34286a480fb113431880b9031e1c6c017854305fa037c7518d5f00fa1a1426840a58c6202e40c7871b005e22d42a180df1d46357c34280a5089a134417e807c814b00bc38d88a702c6029208bcd71006a3a9205ccd71066500be6b886950c6202e413482bf0b920094007818f0e36077406f824b022e109c265829707be092c18e803b005e10f41ec834319f1045e38d80df0996092c0ee85c9057e02e4134823106d6045c1bd856d049d08c638d80df0996092c0ee85c9057e02e41348231049e09aa199c695066502e6318833b0e3602e448880df098a19fc13840b98d2a02e219dc6951ae218c40c78333801e009213bc6dd18da09dc1724323916a00244de4321914200244bf431d83ce07fa14bc2bd052d0c661a68e51003900ee01d836a801b00344a1431782b626d2176ccb110bd0ba605b801e85cb001400fc01f16c10b7e29889050a6e26020adc15b128d0b7612b87e484fb1acc167426f8a22116c432827c82ef0b9c0364127855a0bf40934007800e0d3c4f6412985e20fd41054007800e252c34a826f062222c43408425172204a416989b8825319f4003894b0d2a09bc18888b1084a27bc0ac8e56800f277433f800681471ac466540918252028c04887e108d103ee18b81770799001e1388def084a27bc17e80068083132c020857107ee10fa053c0a701f5097624e83330066121c12e42d7817a053216ac30709f504860908093024506be21a84c90c1a144405e80cf0ade219c0d7854885570bdc12a80431aba1b5427387c31be50a5e1ef836a84771444221823a824f17c409340a585fa0a5c05286d482c719ac4aa88a705fa0ab40b142a780ae01740e34127824e17b2150c2a116710a960b7889a85430a8444d816f006a17ac4aa88a705470ad410142a1915a28fc2f582fd05421b5c32f82b102190a86456851112b10a5e59282fd05550a1e14b82a10a220a1c4538b5f0ac62d1432842a18c1a22b415085ff0bfa384429c82a30ade2cac51f88b2854717fc2fe8e110a721ab436e860d0c8e1bbc01a8b3885431834578429796561724459401585b220c441787ad0fe60d6c1198014850f141c28a8e10850311dc285427f8bfa17fc1ca401589e21b3c00a427d897614443af41338266099a13cc5110db1085e32182170c7109de28c832484e3016c4dc426f93e2003c0c7426b89360af435241bd89fe133c24e839708dd05a6002837682b70024456409d8d2a1a1401a800f1285017e226852b004e263415d809d1232118c078872509a21f7406f86ab0ef627844f78bbd0929009e15d809d1232173459086ab116a057c24084c1019a26f40b4852b08ce1f8439a879702b6009c02f88d882d30aec2e680350d4902c626085cd078600cc1c383c5088206f43ff80b10b2d02760b4851b04d617242e689ef131a02742fd870705c6009204ec26b0b9a26342e489ef13c205a466b89bd0a361a1c10182e313ee02742928253065a2e0c57b426b82d2146c343834704a6292418c85fb1c7627dc171898d1aaa26f453b89e082d30d1c0a382fb072605a471d425b8cfa229c15d871b0b92092c03b86c901be2ad426088a9114222b42d48d0904a31824127c65b19f2020621e808100ae079a121c1cd113508ee21a824f009d08be34284b10d4508860668482826b04d437942198a3214ba10ac71b07b505a615d82130b4e1f9413782fb0576169c0ec82470fca18c438889a305f6147433f8168842723445b78dd111ae0aec46883470e2231f456f82078cfe004a101c4bd0d4d07b61b883cf0709045619586af0d620e5408a41e98d660bdc2ce412f85ee04ba0f2c55709b215520efc30913e506ee1708dc908f2181a0d5c1ab0375074e6d9843c83a3095c12341a5847e27f2072c0e512820bfc0b4c2ad0b2504c6719801281cb0c040b4851d026203920cfc1fd13850616018891682d306140b482b51d29066633b894c830b095c3f541758cce0f1c2c240a7814e0ba20a0c2ef02810586182878a82bb13b40c28544829b110c253845a81cb02fc0724073817a0acc03941398cd2173c4004131855a169c1ba41118b3a1b6c33486af1daa1162087c2fd18f5041e110836481cb0fd422f408784a61a3404340d38a2212ec04cc3f50741023e1e3819e81170fd439e406d84d6034c04c808b11ee23c415882fd00da023a06fc2bb0eb5022e04588e0813b0cb416e86f50cd61ad4238822f0505026644a88f711e2027447d80990cf6300206cc2d908a9027604e88f701b223c42e685c91ab6168c15f800f11c2037c04784cb1089038628886cc81bf23d430788e508463aa434284b9021a23e42f7867d11d6351c66140d991ee0afc0698dd511f6041c35584c511d619fc478409d91e223dc18f808e81331a044788bbb011f19fc475408b91ee003c18888fa80ff0ab4491407b8c2a081c2e9879f058901e62f18010807b)) (q (ReplayFast.packedGroup 6 0x1834025827f018a144408a832b0db610c43348053010a020c02780d1019e0364180808300ca07140bc804508be2b3c1ba404588ae011420240d98ade21cc0bf813a81a30124012804b04fe1834062832b0a2212fc05e8872809f014c0428049004a012c13f80c50a221834032804f026e0de40bd828a810b014c0248025009609fc30680c506561acc3338511022a2f842188085009e15dc2b984bf094e149412082a100361b6c16c80d1092e194a068c233004a009c05d86090c9611ac0ea80d111fa0a5454740d1923a250c47f82d518bd014e3068049004a012c13f80c5022a10c40278052819f05ec136814d01d9014e24b865c809f01243068053086a031428880cf0976013c2b7823b0325031602580c18092009403c80af804e19dc05d40858b9e0caa029c04b0092009405783950bfe18340428013065619a421882250b8a1b6c18081f70cb20eec02b805d01820e8c25380528183012c024860d005a12fc0e280ea810b012c0248025004e0212029c4310bfe012401285c50c1a0f242b7817f06f2014c0e240af80920094013860d07b217f408a8013010b315c74a4079928e315c4da405f8c6217fc60a85b51d85012e306804b0bfa1abc511404b804e012c6e682c112d5012e02f860d05fa1b5436d804b0cd6145c288800504960ab403c826703820302032c66b0da5017e318816a8093049c024805f0a2a0c9202fc6ad018a009c032896b0092017c06f40658092141c192404980ca0124356860d004e373429c85dd01b226ea032c6770bfe012406286ad0c1a37cc29c85dd01b226d2024c0c5004e012429c80650bfe021a032c0490ab20c92024c6ad0c1a012421c808500ca12fc06c8012810f25ac33b8df2810b1a3409a4065804e3a54356860d09d2012421a83990ac610c406282e501a2012421880c505ca183435685630ad2009c095805f103e111432386f503061674626806480930314356860d010a1bcc37a86630c4a021c0248059015e159c0a2817917c213bc17240af8c1a009c0628573015e1454288896b01bf19e441a40498c1a021c06280df0ae602bc28b851505ca093402440df80aa1ab4042860d0de61bd404386250cc603142b381ab028a2f845e2828705ca0024096801300cb0bdc032813e810b0214043c0271d290216072860d018a009c0428009054206fc2b980af01bd021607280c50c1a021c25f81bf010a15ca043c0c50c1a021c13b8012810f0394356860d09d203142ff82e5010e004c2ce82c9103d021e3568a2b0026111404340e5818a1ab430680d900261674288805f097e15cc2ff817d038a0554072881f05c9037e28a867912d5036601382f8818b1ab430680270bfa017c0098e930d5a18342fe805f0cf2004a05fc4dd0cca19bc0f0849708d902ee007894c817302fc01740b1804a0b6441288230f5a1fcc06240a791a60efa023c01d00b10106020867f008d02060db802e8083011c72980410996009c05384b9099a1c444c289c303fa109a020c047008211343fe4041808e19f401389e10082029c15e87111b320434040849a814f1a54012800f0399010634a8025001e07344f085eb008e009c01282bd038233646cc810d0936001c053885f130a24444e1831b090a00f4292804108fa2c8a030c98d05c6272a023c047004a1a540078131008e01840124081833e2612030c4c5004e001c34a800f01e20acc036824308aa02f404080b105fa217c0ef806107ea24644f08613063617cc2d2812300d20d7c2118b211319011e02384c51c31011e0128695001e073402380b18bf60af43558013177602f433180f7043e35a2052c027000d011e02380a481531a54007893b05c60272023c0250d2a003c0238e30814b004c36080270a960294054885f05de3bb2054c0250d2a003c0528dff0d82009c2a5806d1dda018418482fb1216183c0178c9f0a062d3c0d340a58d82009c023854a81030bbc22a4047804e0094003867b008e02042fa806c8103020406c86c281030c7c0138007057a20dc41f8a930f7e34d46a98081014735e44c24081863e018415e8027073602c44c0404780c20af42788503010200bc05d81b51ad61d1c2cb889f008e0592040c4f10a06118405d802e80fb12dc12e407789121f6a026c5fb0099017e302832a80b702f4174405188861392017c02f179100ee34085e7081d00be34a802f057e0aec44988bf0622003c46d402f842622fc34a800f11b60c444498035005e355c169402f91a219fc4654027856a009a016c05b08b1009e31880b9031e00b4013802f00a2096c38d80df097a19f4138402d804e19ec31880b9031e01dc01686310172063c38d8d5e805b0144016803b09420e7431880b9031e1c6c2e4805f0496093c4e186090a5630aa02fc5c90c6202e40c7871b02c5016e1c483d70862064467f857680a318c405c818f006a28ba01dc6310172063c0a58215098200ea016c6310172063c01684bd007709c433e8026805b18c405c818f0e36037a013c6310172063c38d80df004e18c405c818f097a09c433f86310172063c013871b13c2017c46886310172063c03b802f115a1c6c2e4805101be092c6af82c3045e120425e8911130a270c13880cd17c60e3c05487e1005a1cd4011810103fe0c740c6822d06d5009e31880b9031e1c6c0178117004e00ec138805b115a) (ReplayFast.packedGroup 6 0x5e4b3887f0342003c251829b00da08f41ac80170f461e9c3d580a10f362a4c13187f3169a3b1464d810504d624ac0058a0d037502ae25d82b3017a00cc05580fc814f034c20a408787fe0212041c05b0a4501f60138c6080a3385c11c4047804e18c407b80091299008633f8114803b084c1078058803722b414a8946800b1c5400d819f02d60714118823b0426083c0318059003a2c9451184e10bfa05a4002835104ed00762ff84330cb1006e17e82ad00361ac438a8a23003a021c38a824b06da0d940be8477008e196c1d781370041011e26e84df17b60162010c4370c9e2c9c02c401d803a1c54010808703c2011c0b28058808f092c38a804702fa0042023c24b0e2a292a00ec01b0e2a1ac436b84e109c61b541eb8021010e11dc016802708de13743248647014e0c2c2bf84d30a5203a4071838b008d006e00d80870e2a0074002842d0bfe03d200ec6af19a5006e0438715004e086c123835106ee0dd43fa81d900a2127414084dd00360074125807d00b203a423f818b02fe0da2028c15d00590086043802d0e2a04d4686818f0a32020c36a85fd000a0fd41a8802117fe00642ca8d268043014414b802081071c54043818f0a32343409a8477005a197c35786c7000a020c0cc8d270032092c3f48051018a03a20ccc71503ae039a0c7cd0d005a04d467386db0dae08742ff86670cd211640b484a902bb2ffc00c801b187500fe2fc8501007e0dfc1f941338e2a0bf409a40bf85fa1d2a043c0870d621c5412582fd164a288c1568011017e0d945b9817d02ae054409b824c821f0ae40da836c817f092c38a82fd021e0ab41da801115da0d9405f817d0499021e1948027010e1c5417e85ff12e203d624b8b808197166c48840a9801a066204ec1c50b1901c6221815c80d7009c27981e300d6093c0e084f8801b032c0e680f5149a04540c7800d0bd602741ce807107320b8c054894309560a746444071813a0e7400685eb0486073407a8a4d022a088c4a18397056a0a9c47f822719622474038825502650a9e013825303c6147c0274223949a088c08a409d949a045449d84c1013a0c220c4c44300a200842de818910ce090204eca4d022a130400685eb0486073407a809d056a0a740af8a1911fe32c433282c0801b0a9c49d800d149a04542608abb044e23fc12180f5055232c448e807104aa0ad409942a9856a0b0a153c9470486073407a8a4d022a063c1ce852707320a9c4a182e3177a12f40f4880d157624743cb88ff044e1142153c68509562aec64442998a4a08ea07acc13006a28dc5268115057a12f46098299007205ac01a84950d4203d41fa82530ce615e41fc81ef18da176c3eb82218a8a08ea07ac4950b46293408a82991136304c01c8943006a0a9c49d849102d623fc07a82a904420c143ca878a858301c409942bd982600d46cf42a984720ec411842a789822f3a14eca4d022a063c1548d4512760b8c4a18209084206244ad824085331a54569812c852f06241204293868200d2145c1bf02f608e2020c041004e2184590824f006902764a1809d1b550a0e6548282850f0de46d84277892e114a139c1d30cb1051e0a38302838f051c0e341cb828e072a138c1470a4107260a381c88287051c0a1402f8a2e00ba0d4c1a9005d06e60dc802e836b06d4017426d8a3a00ba135c301005d097617f802e84b70bec01740b3816600ba128c6dd0ae9093e36e854a849b1b741a242418dba151a012c6f9004908ee377802484731bcc01242318de20092117c6f5004908b62f88024844b136c012421f8a82009210cc3370049085619c802484270cc4012420f865e00920fec53f004907de193802483bf1ba401241dd865a00920edc6250049074e30f8024838b112401241c18dd600920dfc335004906de37e8024835f1c0401241ab8df600920d3c7070049067e257802483271ad401241918d1600920c6c68d004905ee35c802482db12a4540416b8d5a0092058c23d0161005600a802c82cb093418c415785e6055a063c6b307590246063809082c70a3c29b41598946161a0aac1950b2102a6054803482970a446d6414585360a7209fc00f047104ee0138c54826f125c1bd406b88f601aa09ac027041d03be126834c808303bc02040e58a0e039201dc03b008104c62fe8534825b0564020412b84a6157a093c0d11c65048e0138dcc81eb14c407a404b894a012a08ec6950239045e5388040822b03444a040f591fe03d4149894c81df0afc01d409b81de026c61841078566121c5f44101805a001a07bc8b3004e22c2076c489173103ae302802481cf0a641298b49020e0a12072c5e30d622c9206fc30704e5036617a802e81a3100c4da8d9d1376004c33d8a74819f0b6c03640c589860972060c2b910a902be0e98652810b05b40174083886e38e203cc4a909d61f92032c0d70fc9014e286802e8097012c33a898c8097012c07888690fbe128c24085110ea1012e25180f110d212043ef84430a1e0e82024c31b080d0116191894e805b183402286b10a0e2c94024860d004a00b41038078805b00b430680450a0e1ac436b82cd005e010c02482d9004a009c05d804b128e24ac14a830d18a21e8c3cd8a93058e039c635404f83c611ec2b0402d8c1a011428380490542030422284bf05ae06bc016404b815e0092022c049004a))) (q (q (ReplayFast.packedGroup 6 0x1c406d8144810306344ee8709005a0a2c0a340798a4a01e40408a2c80f3017c02588ad00d601b403c8154810301444e1806b009622b40ca80670002005434a806d05ce277403881b7005a0f8c222821f00860de4495816312220a6c0c6838100b60e841fc845f09ae0ee40a8407980a2270c02f806b009622b40ca801b00da0b9c11e85ab06b61e8c3ec846701860334065405180be012c4568001002a01ac036805103fa19d44f0808100e2104c0aa407182d6277407f81b70da50146000819100be01ac02588ad032a006c00a806d05ce016c5e3867513c205ac0388697100620c44ee87ad036e0142038c16b0ede01e42d8405f809622b400a84930946270c02d814c809700541d180bd0036000403582b307ea117c22d8481098612fc1cb804b122219d44f08ec51256052c3d187a714862a3406f869703aa1dbc04e85b080970acc129818d0095006e000801500d60d1c14682910036244405e825307ea04240c6845f00970e243f283d701ae042c04380850509005600a851114590056278806d00d60b9c1a3819d002a22b400d80670cea128c4f0800102d6142428c8df30096244402f8071033e026c0db8cd281372774227815480e300044f0816b00ce026c1828307125609f452785df0bc2009403886728137128c033835507f61e8c2928a430f1609d44e180c3088611fc0b683990a79017e0358675000227840b584a3033a13c403682e70d9e0bdc495805f02c60c1c4e183fb03220a62025c16b09e20fd40c686730bb6016c5a686cf0095005633a8014810f06340df8284802b02f415983f500d627840008ec51256021c4888291060e052c00a87a30902127c5218613130a09d40618ac8810f142428c8df3056602f4762816b07ea094c5a6818d0ce61f9436785db01ae2b3c11880858306050a00ac9e10a1214646f9800102d60acc05e806b033a13c403682e7002a277411e882b147a26142d581090066130c0cf80c5078e2b246e0809a802b14640b581b70bfa074c36a80150d2e168c05786550066130c6e0837880f306dc03c406b868e021c18b88ad05ba021403680bb05362d3405b82d904d6033c00789df031a009c0528d5717ea08f44c2808b097a12ac4e1839700d616b41c78bf30512206c1828a471946162a067c347010a0b7405d829b0cea02da05dc347010e0c5c45682dd010a01b41fa80bb04c207ac15a81fb13be19d44f0800102d609b436c86d708be0ff4105826f036e180c1d589dd0baa17642eb846f0ce6113c0ef8159059e24aa05dc7e5010e22b42988911068e0c5c16e808500da02dc1338c0701b224ac183867513be081405289c3047a2de43c5408785ba0d1c04282b3010e02dc05d83f50206029a05dc347010a0b741598e19016f27841358266810f0b741a380850566099c13589e1010e00d4053c67513bd021e16e8347010a0acc133826b01e2047451680ba810b1e1405c8316810312a404c4079838a08ea01fc41b007d019e0788257003d017e0e98225089e3124003404b84620cf411d4049800e04fc11e8bfc8047009c4f984d7005900660e28230802f0bbc6074001882a003c1a3806700020a4414a82a5002e04245054017882a003c1a38295054a211420a828d001e008c13582f7003214440ce84f1068e0a541528481002e02b429585530fda2a4c33b8e868033003c20a8347052a0a9405e83f508be116c25f8017015a0e2429581d901ae166c512867718323a1a00bc00f0522282a000c067082a003c1a3801700320004136826b01720124240804b10e6118415286d907fe01e404080848093105405c826d0252105402480b904d609b404382350b3a0fd422f845b07fe017a043c26d04f21b6c439813900bf15ac0424049882a02e4135826d068e217c02f8049054a01e436c866b0cd221cc133845f0232021a03cc26b082a09b40078695068e01e433484450dae09fc12840798172082a02fc415001e1e8c3d38a93151a1cbc34b86770b461dbc4e1849d169a110c48884b50cce082c36c4049819e322a000c019002e019c0008415001e0d1c036805f0f4e2a34024802d0a2216c434b83dd00962614152848f0746270a024c06d00be1e9c54687a315261e6c20a800f068e01e4240804b093e122c152892113021f542218049120901e6007811305ce10541a386970cee217c209876f0b621b8437182c712ce0b140a98525024a08042e883d1103e04c41f383948003019c00b801900da09543598415001e017c3d187a715262a3400080bd016e05bc02586970ede16c433b8351005a1cbc20889c280bf0b9c76e8353005a08f40034001801e105417b80791d8a0d1c34b85a30ede16c40f58001037a04f41ca805f0a320bc203cc481011500661898067001e282c1868305025e217a00bc067082a029c00b829b00460b6417b8149001e1054084816f19161e8c33b8a930e5e1b8c4e18525095209ec2c4401780ce003c33b8017014e003c20a8911062600644e180d300f20674159803300462b2416c8a6e80f32444189800f02de128c03c81771915034e13680b9178d01e6189800f0f461e9c5218a93151a2af434b4017814e1054007801707ba244400c89c3095203140c44023952e000200bc00f0cee0a6c129855b060a166c0618415021205bc0f1847b0fae029c00b89dd07aa01e4011891f1385) (ReplayFast.packedGroup 6 0x433b800100e2020e0528e8880e300340368015000217cc11e8071030a00d415a8085011e02e46ab80830cf622d448c898d00ce16cc0d1808b0512206c2558305148e272c141812a811f19ec0224071801a000400a8071010a3a2405c8269040a0ad4041808701b2217c33d88b5139606840b14087856a0d740338266810b01c400082b31d1202e41fa81b2810311542824079857e04b203bc231045e06442a240259aba1b5401286d6809709ac0b5802d00be1b540298123000d00660cf8018803f02cc00f402d835606dc4f64015805a012c03b82fd045a005400e816b045a0d9c03c822f0aba1b5a03dc6d51aba0d22025c001005a019433b89f30096163a03cc36706ca06c40644077855a00b2032c67b000101260cf8193044a08c2016c0010cee00b2017c05b169900b6038807700ca01c403c806d005a03ac03d82a1005e0a3c02481e910bd01ee134807100f2144425f80bd074602ac045407780ee061203cc07100023a2403bc0f3006a0a8a03ac677000101c6034811480d7071424b865a80d319fc000406581520002031c19f011d00be0b580eb005e017e13586d6801b00344a6404f8bf60aec161404d84b2021c06187c0809708b401a85be80871ac4633403d8d66010c0ab81728007018c06e400180060d840008947007a278417e804f00020ab44a3403d8006029a00dc1dd031a039a00ac1c31a05000e00189e10002251c158806d007a005416c825b0036045c02588ac807b00f4013806d000627845fa89dd0002251c158804d0bf60b0c4e18527130a16b41c781cf0002251c2fd82b1006a080c00d40518492007201ec02700da000c4f08bf513ba00044a382b112ce21fc11b823f002a0b64177825b1256006c08b88ad009601342fd82c3040612f44e185271576261401a85ad1222124418d8069007a107403d85328097009c5fa89dd05d6140c0cb8ca1108226143f98d791aae0a4c4e1401b800638644f040158fca00044a3800313c20ac454b8e42800700044a382b105fa1c4400180150036012c119836506da05f43f28257152e240c01d80970126197c0b586b11756043468d82411ab611fc268404b8002251c17e82b10096013e54b87e4809700044a387110a4e006c45680150006009c4ee82b1002600ec32f816b1756346c30785a3183a261201dc71105fa009c59286d51aba00960a78270803700044a382fd0181005616e8001128e397c48140038002251c02689c30e220bf400a8013056200ec45680e5004e277401283050096240c29382c3000626144888be314e6212400d8c1b0169006e388802713ba14546f98c1b0d5e00d403a801a809700044a38025060a1c4417e82b101ca009c4ee86650cd62ea40868b250daa35742d185670bca37cc1b685d50466006c6be8494804b0bf438885ec80371c4401a823b0ab2043200ac0270a2212f4088400180da00044ef802713ba08f4007806b05ce005400d88ad032a14c41ad87a514a6012c012813e8097009c4ee81ab01e60bac4f040258002003c035806d13be009c4ee823d003622b400a891117fa217c0bd84630a62019c1a38317006a009417b81e90556010c6868215033601d411d402585ce065401389dd047a0d6c3d487bf0f4a294c3d18a43006a278417584bd18f2168c168860902c208c200dc015122201b400089df004e277411e800f006a01ac17382b70076006c4e18025025a05ac0d580d11d9e13344c28aa7060a0c1c155885e804b067401389dd068e278428182eb10821fcc07680411309006e01d802713ba08f401a84b9170e1aa40d585a313c22fd4175883f0f7e2fcc05140158002277c035806d053e00544e180ad13be009c4ee800f05ce0d1c4568317156a06ac07989e117ea328405140158002277c14f806d004e277411e800f006a01ac1738347003600544568317032a0d6c3d287a914a61efc01280f304050096035819500da00044ef802713ba08f400782e7091a0bac4f0816b03562aec52484c10b4626145f98b350629005600089df053e009c4ee800f006a01ac036803b002a06743d287ab14a61fcc025401b8002277c14f802713ba003c01a806b00da006c3d287ab14a61fcc012803b033a012e17589e1025a06ac0688ecf09fa24042668984804b094c00089df004e2774007803500d601b41a388ad062e06540af83f5130a016c39e84bd05d603b44f084f102d606ac36986730af2149a00dc00113be01b401389dd047a01ac1738347002a22b418b815b032a0d5c182815f02560fd4548898500b616b439e80c309220e3c25e87c108461eec3f6881b0c8607941d38077141a17a401481ec802b00044ef829f00da009c4ee823d00d60b9c01d819d06ae0c1400089df00ca2a42000c69506c201b403582e7002a000402588ad00ce065402f8051138601e40388155082616ac0cf8a2d003624ac0b1891105360fd42cd804f0a7a060456b881f0439006e036806b05ce006c02588ad032a01c411e835b0f46290c02f8051138628b400081550b56067c03c8067004a24440df812a804b0bdc0b58dfd060a0094115827c80e301444e1806b009622b40ca8001002a01b417389dd00e224440b1892b145a06dc021407193ba01e4028804b115a019c00080150d2a01ac1a3829b07ea06343f2805b07422a5c22f80810cea135c4f083b902d6)) (q (ReplayFast.packedGroup 6 0x1d40328003001e003400882b1000e00042fd800b097a080c331865f011603841328c0e80030044001800f001a0ac40038001000a17cc0058117002616cc00480150a4e153424a871109562e141538918802b000c007800d000e0044158800b0026001400085f31aa6005440d844309561a146054009801e003415880130846045c1348205072e00542938711001222d44e5885f0a5629ec66181d50c1213e200ac01305c6018417e8a970fd1004e4c682fd152e2aaa005c00b0021001e03280110006003c006804f0006003c00680070022130408b82b10b9a057c6bc8bcd1a8a00244e588b505da2462003c065000d002e000867f0015001e0088003001e003402780030022001c007800d000217342c782b1175600ea008c06513e6000c007800d06c20bf403f400780ca001a005c1270025001e0038003001e0034158825b0b9a002c001800f001a0ac43888bab0041001e001800f000e0032005c95f06de099a003c2ad13e60fa46598aec800b000433d8075000e04040024009855a005a003c075000e01940048003000a003c18782fd0e2a002c0138031055a092c0088365007a05f41268057038d002e09d802700161abc7104009800e002403280048013009c0788003001e02fc1874003800601b2002c9f3004e27ba001c0010cee00040048005003e000400280030a4e3a22002c003033e002400a81af02d6288c59282fd000a10040ba807b0c0608c411d821303360254123400380ea00640018009002a00040128007003e00b4019801b055a007401182e11d1200d435286a71a3612040158029005e03e44824033803a0ab401182d905de217c74480350d4a1a9c68d8481005600a433d802f806a24640ee81ef169100ae4b980f912a500a601a8d1b005e004c01c867b0b4a222c4c689cb084603341c78091075228543ee87790ef617040158a1100521c9c07d402f8cf6335a011c5a50be622cc44e8851116a00d435382eb0a06346c240883f108222843df87f3084619f401f81a50c72085c2a780130c1621c401c88a8803b007c12d82ad004609241db801d03520d9a016c85f03ee0502012c01900f9008e12d836500460db200cc0010cee0062011c1b9003900660b5800905fa06bc6ae8a23002a0ab40108019001206bc0008133040d008617e8d5d1446002c30182ad0042074457640218166091a005c6d50276014c091400380ea000400480030016007e0d38e88801719ec4f98117040d000e00482fd055e06bc001801f0015000e0018365035a0d9a001c2130006007200fc009057200540d7816b14462c9417e84010033009454b82470c05002e0da82b9035e09741b38051021d002600080a900ea007c036801500020024005808318c2006433d823d0be6008408a82b505ce067445a898d094216cc0d184230512206c4128823060a1eb43f98da70aaa14c4292802f025608240a3804d1395006633f82d30229002e00480010016006408a8e89006a023200cc44d0cfa0112005c009000201047444009803e01b41738015033a00040b58019001617cc11e8009004204540118035056a06ac27a80390d4a1a9c063848110be016c04383f5005a228403382df0ce607bc1fc87d707c6176c110402d8162068a011c1851166262c147806e8043113419085b314f900260368015003e0064005823d000217cc0e4816b05ce00840c288b3051e00240338a1d022a1e943d487870f7e008c42f82f7005a3b140f987f503f2083410883f5027a080401b82cf042a086402c8089083210bc321896b0b4a018a016c019004222cc004805b0229008e4598185051e0b9c50e87a50ff6019c004823d0be606745dc822913920644254805b178e11743bf837d0a7a16942be4021806a06ac68d400b8d820b9c0ce8007014a00b407b8047030a00c408a828f026a04fc17b8463091a033442f8bb9060e08cc3c587950eba0414402800b014207c40b3839d0046010c43381228033007c03682e7002a067400082b3003208f40108069022a02f403c8ec5030a262c42f83070c3100860368019047a005400085f30566007c173819d006601a408a8ad5017a020403c83f500e604240b88dc11d8a061467486cf0efe072c42f837d14560c1c02483570b4a21aa00cc007014a00640348115017a0fd402a837903ea141415987f504be047c06a8179013d006601680070566007c00a80330032045456a80bd00e6219c6e0812301de072a00cc007002a05ac01680a50062141417b8019003e0674025805d048a0de40f3802101aa1fd202ec4fd0b9600cc01882b3063a09943fa805700ba076c0e58287045e048408d84190a4a120456080c31c3a1542025c5cb006600c4159804b048a0de40c381e70041015605e8015000e00b405280310a0a0bdc02185ff02460e245b6404382d61b4c021805f0efe015451581d300ed017e0b586d30a321dfc21e827280972a2418e4019833e125c0e28019047628ac0c5837900b201ac67c81e1020e10f2010c2b30066172c0ff837904ca1fd412f811f02f205fc0be809f0cc608e200fc0010cee01c40b5806d002a0034135804b0c62008400f800900ce068408a826d017200bc02f86d9010e245c0a783f50132117c10584a9043a27242ec85d70ce6077c167885f05b6058a00fc26b0e96007c1ae402184d60004040802080e3) (ReplayFast.packedGroup 0 0xda))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2226918 : (runProg 6 (evenMask 217) (s2226918,get4 s2226918 0) p2226918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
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
  intro h58 h64 h82 h84 h90
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u84 (R u82 Z892 82) 84) 90)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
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
  have good : Claims4 f s2226918 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3783,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1023,(R u101 Z1939 101),(R (R Z2801 u86 86) u114 114)⟩,⟨⟨(R u71 Z367 71),(R Z3928 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1388,Z2223,(R u121 Z3026 121)⟩,⟨⟨Z569,Z4036,Z569,Z569⟩,(R u90 Z1545 90),Z2344,Z3294⟩,⟨⟨(R u71 Z742 71),Z4106,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1726,Z2601,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3830,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1161 71),Z2026,Z2837⟩,⟨⟨Z440,Z3948,Z440,Z440⟩,(R u84 Z1425 84),Z2241,Z3098⟩,⟨⟨Z597,Z4053,Z597,Z597⟩,Z1580,Z2377,Z3315⟩,⟨⟨Z777,Z4124,Z777,Z777⟩,Z1831,Z2646,Z3613⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3878,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1202,Z2061,(R Z2884 u64 64)⟩,⟨⟨(R Z488 u66 66),Z3966,(R Z488 u66 66),(R Z488 u66 66)⟩,Z1447,Z2263,Z3158⟩,⟨⟨(R Z647 u69 69),Z4070,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1603,Z2424,Z3382⟩,⟨⟨Z803,Z4140,Z803,Z803⟩,Z1867,Z2681,Z3658⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3909,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u90 (R u82 Z1325 82) 90),(R Z2169 u122 122),(R u121 Z2936 121)⟩,⟨⟨Z531,(R Z4002 u86 86),Z531,Z531⟩,Z1508,(R u101 Z2304 101),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z694,Z4087,Z694,Z694⟩,Z1652,Z2468,Z3443⟩,⟨⟨(R u84 Z950 84),(R Z4156 u114 114),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u101 Z1899 101),(R u101 Z2745 101),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3789,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R Z1072 u69 69) u81 81) u86 86),(R u37 (R u7 Z1962 7) 37),Z2806⟩,⟨⟨Z386,Z3934,Z386,Z386⟩,Z1392,Z2228,(R u121 Z3036 121)⟩,⟨⟨Z573,Z4040,Z573,Z573⟩,Z1555,Z2361,Z3298⟩,⟨⟨(R u71 Z749 71),Z4110,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1761 u66 66) u114 114),(R (R Z2616 u49 49) u59 59),Z3530⟩⟩,⟨⟨⟨Z156,Z3858,Z156,Z156⟩,(R u71 Z1169 71),Z2031,Z2850⟩,⟨⟨Z453,Z3952,Z453,Z453⟩,(R u84 Z1429 84),Z2251,(R Z3102 u122 122)⟩,⟨⟨Z605,Z4058,Z605,Z605⟩,Z1584,Z2385,Z3322⟩,⟨⟨Z787,Z4128,Z787,Z787⟩,Z1844,Z2650,Z3617⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z3883,(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,(R u84 Z1225 84),(R u121 Z2102 121),Z2889⟩,⟨⟨Z499,Z3970,Z499,Z499⟩,Z1476,Z2267,Z3193⟩,⟨⟨Z656,Z4074,Z656,Z656⟩,Z1607,Z2434,Z3388⟩,⟨⟨Z807,Z4144,Z807,Z807⟩,(R u37 Z1873 37),(R u84 Z2691 84),Z3675⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3914,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1341,(R (R Z2194 u41 41) u59 59),(R u121 Z2940 121)⟩,⟨⟨Z540,(R Z4007 u86 86),Z540,Z540⟩,Z1515,(R u101 Z2313 101),Z3244⟩,⟨⟨Z702,(R Z4092 u114 114),Z702,Z702⟩,Z1656,Z2479,Z3452⟩,⟨⟨(R u84 (R u82 Z997 82) 84),Z4160,(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,(R u37 Z1906 37),Z2757,Z3755⟩⟩⟩,⟨⟨⟨⟨Z88,Z3806,Z88,Z88⟩,(R Z1102 u18 18),(R u101 (R u71 Z1988 71) 101),Z2813⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z3938,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,Z1401,Z2232,(R u121 Z3040 121)⟩,⟨⟨Z583,(R Z4044 u114 114),Z583,Z583⟩,Z1559,Z2367,Z3303⟩,⟨⟨Z762,Z4114,Z762,Z762⟩,Z1788,Z2627,Z3575⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3864,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u71 Z1175 71),Z2051,Z2859⟩,⟨⟨Z470,Z3956,Z470,Z470⟩,(R u90 Z1433 90),Z2255,(R u121 Z3137 121)⟩,⟨⟨Z626,Z4062,Z626,Z626⟩,Z1589,Z2394,Z3335⟩,⟨⟨Z794,Z4132,Z794,Z794⟩,Z1852,Z2658,Z3635⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3895,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1232 u86 86),(R Z2139 u41 41),Z2905⟩,⟨⟨Z515,(R Z3974 u114 114),Z515,Z515⟩,Z1496,Z2271,Z3204⟩,⟨⟨Z676,Z4078,Z676,Z676⟩,Z1627,Z2457,Z3424⟩,⟨⟨(R u1 Z823 1),Z4148,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u37 (R Z1888 u5 5) 37),(R u37 Z2716 37),Z3696⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3919,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1358,Z2203,(R u121 Z2944 121)⟩,⟨⟨Z546,(R (R Z4011 u86 86) u114 114),Z546,Z546⟩,Z1529,Z2329,Z3259⟩,⟨⟨(R u7 Z707 7),Z4098,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u37 (R u1 Z1666 1) 37),Z2484,Z3458⟩,⟨⟨(R u84 Z1003 84),Z4164,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u37 Z1913 37),Z2765,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3825,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1141 7),Z2011,Z2824⟩,⟨⟨(R u65 Z424 65),Z3944,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u90 Z1421 90),Z2236,Z3084⟩,⟨⟨Z591,Z4048,Z591,Z591⟩,Z1565,Z2372,Z3307⟩,⟨⟨Z772,Z4119,Z772,Z772⟩,Z1814,Z2642,Z3585⟩⟩,⟨⟨⟨Z259,Z3874,Z259,Z259⟩,Z1191,Z2057,(R Z2880 u64 64)⟩,⟨⟨(R u90 Z478 90),(R Z3961 u86 86),(R u90 Z478 90),(R u90 Z478 90)⟩,(R u84 Z1437 84),Z2259,(R u121 Z3144 121)⟩,⟨⟨Z637,Z4066,Z637,Z637⟩,Z1595,Z2411,Z3351⟩,⟨⟨Z798,Z4136,Z798,Z798⟩,Z1859,(R Z2670 u20 20),Z3651⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z3902 u86 86),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 Z1274 121),(R Z2164 u122 122),Z2909⟩,⟨⟨Z523,Z3978,Z523,Z523⟩,Z1500,(R u37 Z2278 37),(R Z3209 u122 122)⟩,⟨⟨Z686,Z4083,Z686,Z686⟩,(R Z1631 u64 64),Z2462,Z3434⟩,⟨⟨Z935,Z4152,Z935,Z935⟩,(R u101 Z1892 101),(R u101 Z2736 101),Z3716⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3923,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1366 u59 59),Z2219,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z560,(R Z4015 u86 86),Z560,Z560⟩,Z1536,Z2340,Z3263⟩,⟨⟨(R u71 Z733 71),Z4102,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2525 121),Z3477⟩,⟨(R u84 (R u82 Z1010 82) 84),(R u101 Z1934 101),Z2772,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1025,(R u101 Z1941 101),(R (R Z2802 u86 86) u114 114)⟩,⟨⟨(R u71 Z368 71),Z3930,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1389,Z2224,(R u121 Z3027 121)⟩,⟨⟨Z570,Z4037,Z570,Z570⟩,(R Z1550 u86 86),Z2345,Z3295⟩,⟨⟨(R u71 Z745 71),Z4107,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1728,Z2604,Z3505⟩⟩,⟨⟨⟨Z141,Z3831,Z141,Z141⟩,(R u71 Z1163 71),Z2028,Z2839⟩,⟨⟨Z441,Z3949,Z441,Z441⟩,Z1426,Z2242,(R Z3099 u122 122)⟩,⟨⟨Z598,Z4055,Z598,Z598⟩,Z1581,Z2379,Z3316⟩,⟨⟨Z778,Z4125,Z778,Z778⟩,Z1839,Z2647,Z3614⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3880,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u84 Z1213 84),(R u121 Z2093 121),(R Z2885 u64 64)⟩,⟨⟨Z493,Z3967,Z493,Z493⟩,Z1461,Z2264,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z649 u69 69),Z4071,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1604,Z2427,Z3384⟩,⟨⟨Z804,(R Z4141 u114 114),Z804,Z804⟩,Z1868,(R u84 Z2682 84),Z3663⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3910,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u90 Z1326 90),Z2170,(R u121 Z2937 121)⟩,⟨⟨Z532,(R Z4004 u86 86),Z532,Z532⟩,Z1509,(R u101 Z2307 101),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z698,Z4088,Z698,Z698⟩,Z1653,Z2472,Z3445⟩,⟨⟨(R u84 Z952 84),(R Z4157 u114 114),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u101 Z1901 101),Z2748,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3791,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1097 u18 18),(R u37 (R u7 Z1971 7) 37),Z2807⟩,⟨⟨Z387,Z3935,Z387,Z387⟩,Z1393,Z2229,(R u121 Z3037 121)⟩,⟨⟨Z574,Z4041,Z574,Z574⟩,Z1556,Z2362,Z3300⟩,⟨⟨(R u71 Z751 71),Z4111,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1763 u66 66) u114 114),(R (R Z2618 u49 49) u59 59),Z3531⟩⟩,⟨⟨⟨Z159,Z3860,Z159,Z159⟩,(R u71 Z1171 71),Z2034,Z2855⟩,⟨⟨Z455,Z3953,Z455,Z455⟩,Z1430,Z2252,(R Z3104 u122 122)⟩,⟨⟨Z609,(R Z4059 u114 114),Z609,Z609⟩,Z1585,Z2388,Z3328⟩,⟨⟨Z788,Z4129,Z788,Z788⟩,Z1846,Z2652,Z3618⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3884,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u84 Z1226 84),(R u121 Z2106 121),Z2892⟩,⟨⟨Z500,Z3971,Z500,Z500⟩,Z1477,Z2268,Z3194⟩,⟨⟨Z657,Z4075,Z657,Z657⟩,Z1611,Z2435,Z3390⟩,⟨⟨Z808,Z4145,Z808,Z808⟩,(R u37 Z1875 37),(R u84 Z2692 84),Z3689⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3915,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1346,(R Z2195 u59 59),(R u121 Z2941 121)⟩,⟨⟨Z541,(R Z4008 u86 86),Z541,Z541⟩,Z1516,(R u101 Z2316 101),Z3246⟩,⟨⟨Z703,Z4094,Z703,Z703⟩,Z1657,Z2480,Z3454⟩,⟨⟨(R u84 (R u82 Z998 82) 84),Z4161,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,(R u37 Z1907 37),Z2760,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3809,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1129,(R u101 (R u71 Z1997 71) 101),Z2815⟩,⟨⟨(R u65 Z415 65),Z3939,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1404,Z2233,(R u121 Z3041 121)⟩,⟨⟨Z585,Z4045,Z585,Z585⟩,Z1560,Z2368,Z3304⟩,⟨⟨Z764,Z4115,Z764,Z764⟩,Z1791,Z2632,Z3577⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3866,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1182,Z2053,Z2865⟩,⟨⟨(R u90 Z472 90),Z3957,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u90 (R u84 Z1434 84) 90),Z2256,(R u121 Z3138 121)⟩,⟨⟨Z628,Z4063,Z628,Z628⟩,Z1590,Z2401,Z3337⟩,⟨⟨Z795,Z4133,Z795,Z795⟩,Z1853,Z2659,Z3642⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3896,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 (R u90 Z1265 90) 121),Z2154,Z2906⟩,⟨⟨Z519,Z3975,Z519,Z519⟩,Z1497,Z2272,(R Z3205 u122 122)⟩,⟨⟨Z678,Z4079,Z678,Z678⟩,(R Z1628 u64 64),(R Z2458 u64 64),Z3427⟩,⟨⟨(R (R (R Z833 u18 18) u25 25) u49 49),Z4149,(R (R (R Z833 u18 18) u25 25) u49 49),(R (R (R Z833 u18 18) u25 25) u49 49)⟩,(R u101 Z1889 101),(R (R Z2722 u49 49) u61 61),Z3708⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3920,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1363 u25 25) u59 59),Z2205,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z550,(R Z4012 u86 86),Z550,Z550⟩,Z1530,Z2330,Z3260⟩,⟨⟨(R u7 Z719 7),Z4099,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u37 (R u1 Z1672 1) 37),Z2485,Z3463⟩,⟨⟨(R u84 (R u82 Z1007 82) 84),Z4165,(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,Z1931,Z2766,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3826,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1145 7),Z2022,Z2829⟩,⟨⟨(R u65 Z427 65),Z3945,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u90 (R u84 Z1422 84) 90),Z2238,Z3086⟩,⟨⟨Z593,Z4049,Z593,Z593⟩,Z1566,Z2373,Z3308⟩,⟨⟨Z773,(R Z4120 u114 114),Z773,Z773⟩,Z1817,Z2643,Z3589⟩⟩,⟨⟨⟨Z261,Z3875,Z261,Z261⟩,Z1196,Z2058,(R Z2881 u64 64)⟩,⟨⟨Z479,Z3963,Z479,Z479⟩,(R u84 Z1438 84),Z2260,(R u121 Z3149 121)⟩,⟨⟨Z638,Z4067,Z638,Z638⟩,Z1597,Z2414,Z3359⟩,⟨⟨Z799,Z4137,Z799,Z799⟩,Z1860,Z2678,Z3652⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3905,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 Z1277 121),(R Z2166 u122 122),Z2910⟩,⟨⟨Z525,Z3979,Z525,Z525⟩,Z1502,(R u37 Z2285 37),(R Z3210 u122 122)⟩,⟨⟨Z688,Z4084,Z688,Z688⟩,(R Z1632 u64 64),Z2464,Z3436⟩,⟨⟨(R Z938 u20 20),(R Z4153 u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u101 Z1895 101),(R u101 Z2738 101),Z3719⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3924,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1367 u25 25) u59 59),Z2220,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z563,(R Z4016 u86 86),Z563,Z563⟩,(R u90 Z1538 90),Z2341,Z3291⟩,⟨⟨(R u71 Z736 71),Z4103,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2537 u81 81) u114 114),Z3479⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u101 Z1936 101),Z2773,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3786,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1028,Z1957,(R (R Z2804 u86 86) u114 114)⟩,⟨⟨(R u71 Z369 71),Z3932,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1390,Z2225,(R u121 Z3028 121)⟩,⟨⟨Z571,Z4038,Z571,Z571⟩,Z1553,Z2348,Z3296⟩,⟨⟨(R u71 Z746 71),(R Z4108 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1737,Z2613,Z3506⟩⟩,⟨⟨⟨Z152,Z3832,Z152,Z152⟩,(R u71 Z1165 71),Z2029,Z2841⟩,⟨⟨Z444,Z3950,Z444,Z444⟩,Z1427,Z2243,(R Z3100 u122 122)⟩,⟨⟨Z599,Z4056,Z599,Z599⟩,Z1582,Z2382,Z3319⟩,⟨⟨Z779,Z4126,Z779,Z779⟩,Z1842,Z2648,Z3615⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u86 86),Z3881,(R (R (R Z294 u66 66) u69 69) u86 86),(R (R (R Z294 u66 66) u69 69) u86 86)⟩,(R u84 Z1215 84),(R u121 Z2096 121),Z2886⟩,⟨⟨Z496,Z3968,Z496,Z496⟩,(R (R Z1469 u25 25) u61 61),Z2265,Z3187⟩,⟨⟨(R Z651 u69 69),Z4072,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1605,Z2430,Z3385⟩,⟨⟨Z805,Z4142,Z805,Z805⟩,Z1869,(R u84 Z2683 84),Z3665⟩⟩,⟨⟨⟨Z334,Z3912,Z334,Z334⟩,(R u90 (R u82 Z1331 82) 90),(R (R Z2191 u41 41) u59 59),(R u121 Z2938 121)⟩,⟨⟨Z535,(R Z4005 u86 86),Z535,Z535⟩,Z1510,(R u101 Z2310 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z700,Z4090,Z700,Z700⟩,Z1654,Z2473,Z3446⟩,⟨⟨Z961,Z4158,Z961,Z961⟩,(R u101 (R Z1904 u69 69) 101),Z2753,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3792,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1098 u18 18),(R u37 (R u7 Z1973 7) 37),Z2808⟩,⟨⟨(R u1 Z392 1),Z3936,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1394,Z2230,(R u121 Z3038 121)⟩,⟨⟨Z579,Z4042,Z579,Z579⟩,Z1557,Z2365,Z3301⟩,⟨⟨Z758,Z4112,Z758,Z758⟩,Z1765,(R Z2619 u59 59),Z3534⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3861,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u71 Z1172 71),Z2049,Z2856⟩,⟨⟨Z467,(R Z3954 u114 114),Z467,Z467⟩,(R u90 (R u84 Z1431 84) 90),Z2253,(R u121 Z3132 121)⟩,⟨⟨(R Z621 u5 5),Z4060,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1586,Z2389,Z3331⟩,⟨⟨Z790,Z4130,Z790,Z790⟩,Z1850,Z2653,Z3619⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3885,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u84 Z1227 84),Z2117,Z2894⟩,⟨⟨Z503,Z3972,Z503,Z503⟩,Z1494,Z2269,Z3199⟩,⟨⟨Z673,Z4076,Z673,Z673⟩,Z1612,Z2446,Z3395⟩,⟨⟨Z809,Z4146,Z809,Z809⟩,(R u37 Z1879 37),(R u84 Z2693 84),Z3690⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3916,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1347,Z2197,(R u121 Z2942 121)⟩,⟨⟨Z544,(R Z4009 u86 86),Z544,Z544⟩,Z1520,(R u101 Z2317 101),Z3247⟩,⟨⟨Z704,Z4096,Z704,Z704⟩,Z1658,Z2481,Z3455⟩,⟨⟨(R u84 (R u82 Z999 82) 84),Z4162,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,(R u37 Z1909 37),Z2762,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3820,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1135 7),(R u101 (R u71 Z1999 71) 101),Z2817⟩,⟨⟨(R u65 Z418 65),(R Z3941 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1413,Z2234,Z3052⟩,⟨⟨Z588,Z4046,Z588,Z588⟩,Z1562,Z2369,Z3305⟩,⟨⟨Z770,Z4116,Z770,Z770⟩,Z1799,Z2639,Z3578⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3868,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1184,Z2054,Z2871⟩,⟨⟨Z473,Z3958,Z473,Z473⟩,(R u90 (R u84 Z1435 84) 90),Z2257,(R u121 Z3142 121)⟩,⟨⟨Z631,Z4064,Z631,Z631⟩,Z1592,Z2404,Z3339⟩,⟨⟨Z796,(R Z4134 u114 114),Z796,Z796⟩,Z1855,Z2661,Z3644⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3897,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 (R u90 Z1268 90) 121),Z2156,Z2907⟩,⟨⟨Z520,Z3976,Z520,Z520⟩,Z1498,Z2273,(R Z3206 u122 122)⟩,⟨⟨Z681,Z4080,Z681,Z681⟩,(R Z1629 u64 64),(R Z2460 u64 64),Z3432⟩,⟨⟨Z917,Z4150,Z917,Z917⟩,(R u101 Z1890 101),(R u101 Z2729 101),Z3710⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3921,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1364 u25 25) u59 59),Z2217,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z554,(R Z4013 u86 86),Z554,Z554⟩,(R u90 Z1532 90),Z2332,Z3261⟩,⟨⟨(R u7 Z720 7),Z4100,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u101 (R u65 Z1692 65) 101),Z2486,Z3465⟩,⟨⟨(R u84 (R u82 Z1008 82) 84),Z4166,(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,(R u101 Z1932 101),Z2768,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3827,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1148 7),Z2023,Z2833⟩,⟨⟨(R u65 Z428 65),Z3946,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u90 Z1423 90),Z2239,Z3088⟩,⟨⟨Z595,Z4050,Z595,Z595⟩,Z1568,Z2374,Z3309⟩,⟨⟨Z774,(R Z4121 u114 114),Z774,Z774⟩,Z1818,Z2644,Z3593⟩⟩,⟨⟨⟨Z264,Z3876,Z264,Z264⟩,Z1197,Z2059,Z2882⟩,⟨⟨(R u90 Z482 90),Z3964,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1439,Z2261,(R u121 Z3150 121)⟩,⟨⟨Z644,Z4068,Z644,Z644⟩,Z1598,Z2418,Z3372⟩,⟨⟨Z801,Z4138,Z801,Z801⟩,Z1862,Z2679,Z3654⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3906,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1280 121),(R Z2167 u122 122),Z2911⟩,⟨⟨Z526,(R Z4000 u86 86),Z526,Z526⟩,Z1503,(R u37 Z2291 37),Z3211⟩,⟨⟨Z690,Z4085,Z690,Z690⟩,Z1636,Z2465,Z3437⟩,⟨⟨(R Z940 u20 20),(R Z4154 u114 114),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u101 Z1896 101),(R u101 Z2740 101),Z3721⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3926,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1384,Z2221,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z567,Z4034,Z567,Z567⟩,(R u90 Z1539 90),Z2342,Z3292⟩,⟨⟨(R u71 Z739 71),Z4104,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1712,(R (R Z2564 u18 18) u49 49),Z3500⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u101 Z1937 101),Z2781,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3787,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,Z1032,Z1958,(R (R Z2805 u86 86) u114 114)⟩,⟨⟨(R u71 Z370 71),Z3933,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1391,Z2227,(R u121 Z3029 121)⟩,⟨⟨Z572,Z4039,Z572,Z572⟩,Z1554,Z2358,Z3297⟩,⟨⟨(R u71 Z748 71),Z4109,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1749,(R (R Z2615 u49 49) u59 59),Z3528⟩⟩,⟨⟨⟨Z154,Z3854,Z154,Z154⟩,(R u71 Z1167 71),Z2030,Z2843⟩,⟨⟨Z451,Z3951,Z451,Z451⟩,(R u84 Z1428 84),Z2250,(R Z3101 u122 122)⟩,⟨⟨Z602,Z4057,Z602,Z602⟩,Z1583,Z2383,Z3321⟩,⟨⟨Z785,Z4127,Z785,Z785⟩,Z1843,Z2649,Z3616⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z3882,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,Z1217,(R u121 Z2100 121),Z2888⟩,⟨⟨Z497,Z3969,Z497,Z497⟩,(R (R Z1470 u25 25) u61 61),Z2266,Z3192⟩,⟨⟨Z652,(R Z4073 u114 114),Z652,Z652⟩,Z1606,Z2432,Z3386⟩,⟨⟨Z806,Z4143,Z806,Z806⟩,Z1870,Z2690,Z3670⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3913,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R u90 Z1337 90) u122 122),(R (R Z2193 u41 41) u59 59),(R u121 Z2939 121)⟩,⟨⟨Z538,(R Z4006 u86 86),Z538,Z538⟩,Z1514,(R u101 Z2311 101),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z701,(R Z4091 u114 114),Z701,Z701⟩,Z1655,Z2474,Z3449⟩,⟨⟨(R Z969 u81 81),Z4159,(R Z969 u81 81),(R Z969 u81 81)⟩,Z1905,Z2754,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3793,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1099 u18 18),(R u37 (R u7 Z1974 7) 37),Z2811⟩,⟨⟨(R u1 Z398 1),Z3937,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1400,Z2231,(R u121 Z3039 121)⟩,⟨⟨Z581,Z4043,Z581,Z581⟩,Z1558,Z2366,Z3302⟩,⟨⟨Z759,Z4113,Z759,Z759⟩,Z1773,Z2623,Z3572⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3863,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u71 Z1174 71),Z2050,Z2858⟩,⟨⟨(R u90 Z469 90),Z3955,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u90 Z1432 90),Z2254,(R u121 Z3136 121)⟩,⟨⟨(R Z625 u5 5),Z4061,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1588,Z2392,Z3333⟩,⟨⟨Z791,Z4131,Z791,Z791⟩,Z1851,Z2655,Z3620⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3886,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1228,(R u58 Z2136 58),Z2901⟩,⟨⟨Z512,Z3973,Z512,Z512⟩,Z1495,Z2270,Z3200⟩,⟨⟨Z675,Z4077,Z675,Z675⟩,Z1623,(R Z2456 u64 64),Z3410⟩,⟨⟨Z810,(R Z4147 u114 114),Z810,Z810⟩,(R u37 Z1880 37),Z2700,Z3691⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3918,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1349,Z2201,(R u121 Z2943 121)⟩,⟨⟨Z545,(R Z4010 u86 86),Z545,Z545⟩,(R u90 Z1527 90),Z2325,Z3258⟩,⟨⟨Z705,Z4097,Z705,Z705⟩,Z1659,Z2482,Z3456⟩,⟨⟨(R u84 (R u82 Z1000 82) 84),Z4163,(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,(R u37 Z1912 37),Z2764,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1139 7),(R u101 (R u71 Z2000 71) 101),Z2821⟩,⟨⟨(R u65 Z422 65),Z3943,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1416 u20 20) u26 26),Z2235,(R (R Z3077 u59 59) u64 64)⟩,⟨⟨Z590,Z4047,Z590,Z590⟩,Z1564,Z2371,Z3306⟩,⟨⟨Z771,Z4117,Z771,Z771⟩,Z1813,Z2641,Z3579⟩⟩,⟨⟨⟨Z247,Z3873,Z247,Z247⟩,Z1186,Z2056,Z2878⟩,⟨⟨(R u90 Z476 90),Z3959,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u90 Z1436 90),Z2258,(R u121 Z3143 121)⟩,⟨⟨Z635,Z4065,Z635,Z635⟩,Z1594,Z2409,Z3341⟩,⟨⟨Z797,Z4135,Z797,Z797⟩,Z1858,Z2664,Z3645⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3898,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 (R u90 Z1271 90) 121),Z2158,Z2908⟩,⟨⟨Z522,Z3977,Z522,Z522⟩,Z1499,Z2274,(R Z3207 u122 122)⟩,⟨⟨Z685,Z4082,Z685,Z685⟩,(R Z1630 u64 64),(R Z2461 u64 64),Z3433⟩,⟨⟨Z932,Z4151,Z932,Z932⟩,(R u101 Z1891 101),(R u101 Z2732 101),Z3712⟩⟩,⟨⟨⟨Z360,Z3922,Z360,Z360⟩,(R (R Z1365 u25 25) u59 59),Z2218,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z558,(R Z4014 u86 86),Z558,Z558⟩,(R u90 Z1533 90),Z2333,Z3262⟩,⟨⟨Z728,Z4101,Z728,Z728⟩,(R u101 (R u65 Z1698 65) 101),Z2487,Z3475⟩,⟨⟨(R u84 (R u82 Z1009 82) 84),Z4167,(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,(R u101 Z1933 101),Z2771,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3829,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1158 71),Z2025,Z2834⟩,⟨⟨Z436,Z3947,Z436,Z436⟩,(R u90 Z1424 90),Z2240,Z3095⟩,⟨⟨Z596,Z4052,Z596,Z596⟩,Z1569,Z2375,Z3314⟩,⟨⟨Z776,Z4123,Z776,Z776⟩,Z1824,Z2645,Z3596⟩⟩,⟨⟨⟨Z267,Z3877,Z267,Z267⟩,Z1198,Z2060,(R Z2883 u64 64)⟩,⟨⟨(R u90 Z485 90),Z3965,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u84 Z1440 84),Z2262,Z3155⟩,⟨⟨(R Z646 u69 69),Z4069,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1600,Z2420,Z3373⟩,⟨⟨Z802,Z4139,Z802,Z802⟩,Z1865,(R u84 Z2680 84),Z3656⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3908,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u90 (R u82 Z1319 82) 90),(R Z2168 u122 122),(R u121 Z2935 121)⟩,⟨⟨Z529,(R Z4001 u86 86),Z529,Z529⟩,Z1504,(R (R Z2299 u41 41) u61 61),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z691,Z4086,Z691,Z691⟩,Z1648,Z2466,Z3439⟩,⟨⟨(R u84 Z948 84),(R Z4155 u114 114),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u101 Z1898 101),(R u101 Z2742 101),Z3722⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z3927 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1386,Z2222,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z568,Z4035,Z568,Z568⟩,Z1542,Z2343,Z3293⟩,⟨⟨(R u71 Z740 71),Z4105,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1724,Z2594,Z3501⟩,⟨(R u84 Z1021 84),(R u101 Z1938 101),Z2793,Z3782⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2226918 ok2226918)
