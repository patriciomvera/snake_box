import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s2447005 : Store4 := (node (node (node (node (node (lf 1204357) (lf 101167352037526) (lf 128108474179749) (lf 117657945423896)) (node (lf 100615985504407) (lf 106115691372703) (lf 139104127639781) (lf 131953610063926)) (node (lf 123705863905425) (lf 132506252353741) (lf 7986798647) (lf 123705863905425)) (node (lf 1053944578930204834) (lf 977398781112287384) (lf 3391803) (lf 1053944578930204834))) (node (node (lf 110512261111941) (lf 106115288719541) (lf 130857454854342) (lf 123155772080156)) (node (lf 88520954929289) (lf 869299194036617376) (lf 132507192090799) (lf 123158187999296)) (node (lf 125905692565667) (lf 102762974708232082422267924) (lf 2072701) (lf 125905692565667)) (node (lf 12819226791) (lf 139103322218709) (lf 3424613) (lf 12819226791))) (node (node (lf 11678236816) (lf 33539064504349) (lf 7047258185) (lf 126455112319016)) (node (lf 103914386137229) (lf 15436677319) (lf 1085498367919587536) (lf 125358553464916)) (node (lf 100617059377319) (lf 999917878962077846) (lf 8523751521) (lf 100617059377319)) (node (lf 106114751733905) (lf 123710025195679) (lf 3391869) (lf 106114751733905))) (node (node (lf 117108257235091) (lf 106115557138589) (lf 1080992019110461640) (lf 109963242962996)) (node (lf 14966841503) (lf 1794253) (lf 958565) (lf 126459138850916)) (node (lf 128104447402149) (lf 48933972287513) (lf 3375401) (lf 128104447402149)) (node (lf 103915996881045) (lf 1013431976714764496) (lf 1753174) (lf 103915996881045)))) (node (node (node (lf 10000343173) (lf 31339772813353) (lf 1062977070777794724) (lf 131951596797976)) (node (lf 118209782145171) (lf 140200551833775) (lf 132507057823917) (lf 109963645616186)) (node (lf 11208532131) (lf 123709085524113) (lf 860249) (lf 11208532131)) (node (lf 59926403964965) (lf 14967070875) (lf 3408201) (lf 59926403964965))) (node (node (lf 110512261243017) (lf 101717107875993) (lf 1908841) (lf 138548935098396)) (node (lf 119309428007061) (lf 117111747322053) (lf 140203773485287) (lf 138551351017536)) (node (lf 99517145063557) (lf 120960776315076) (lf 139104060407996) (lf 99517145063557)) (node (lf 1450033) (lf 139103053717709) (lf 3359079) (lf 1450033))) (node (node (lf 11879587985) (lf 68723839311925) (lf 7584161833) (lf 100067101294636)) (node (lf 8117288054694580748428) (lf 110514274869385) (lf 1085497268139327664) (lf 139652204838996)) (node (lf 127005875364007) (lf 122060220711062) (lf 925793) (lf 127005875364007)) (node (lf 3691421747) (lf 1144037465621479582) (lf 3539325) (lf 3691421747))) (node (node (lf 86321931657349) (lf 139101174472861) (lf 1941739) (lf 126455917625396)) (node (lf 53328528777241) (lf 14027432133) (lf 8389566549) (lf 138553901154406)) (node (lf 128104984289445) (lf 5973286937) (lf 3375413) (lf 128104984289445)) (node (lf 101167217803412) (lf 1013431976446263456) (lf 1966192) (lf 101167217803412)))) (node (node (node (lf 11074117765) (lf 3825655849) (lf 1892455) (lf 94568469331996)) (node (lf 963870386419851410) (lf 106115691421873) (lf 139104127590605) (lf 125356808634426)) (node (lf 29140078370853) (lf 1008921229187940496) (lf 2072795) (lf 29140078370853)) (node (lf 8707709976289488486540) (lf 68725718556701) (lf 3391829) (lf 8707709976289488486540))) (node (node (lf 95118293082253) (lf 106115288604825) (lf 57731273498665) (lf 100066832859176)) (node (lf 7969822190145161576584) (lf 125908377247941) (lf 1080995317913796782) (lf 123158724870216)) (node (lf 125906229502117) (lf 120960574849172) (lf 17114587327) (lf 125906229502117)) (node (lf 106114751783081) (lf 9298167940976811344076) (lf 3482023) (lf 106114751783081))) (node (node (lf 10403111059) (lf 68723570745373) (lf 128108608659625) (lf 123156845821996)) (node (lf 10805829787) (lf 128106595131529) (lf 974947) (lf 131955757547606)) (node (lf 31339370061861) (lf 5973401685) (lf 3449251) (lf 31339370061861)) (node (lf 93089501971846011145191444) (lf 123710025212113) (lf 1376296) (lf 93089501971846011145191444))) (node (node (lf 117108257235077) (lf 1564735) (lf 1941613) (lf 102266795671606)) (node (lf 106113677910169) (lf 15906480325) (lf 7852433461) (lf 139654889193596)) (node (lf 8560118009301034123428) (lf 123709622509769) (lf 3506485) (lf 8560118009301034123428)) (node (lf 11437512784544570728498) (lf 57731139264549) (lf 92369177608216) (lf 11437512784544570728498)))) (node (node (node (lf 13221798021) (lf 3825639465) (lf 1612353545167503463) (lf 105563585773596)) (node (lf 1261056277933719577) (lf 106115557105825) (lf 1957999) (lf 139650460008506)) (node (lf 95119098552483) (lf 1744981) (lf 2089147) (lf 95119098552483)) (node (lf 11879702695) (lf 139103053766869) (lf 3359063) (lf 11879702695))) (node (node (lf 918828892453707908) (lf 1548349) (lf 57731273269289) (lf 116559507521576)) (node (lf 981886983952621714) (lf 1026932878649892996) (lf 132507192107185) (lf 138551887888456)) (node (lf 8412490009117514285188) (lf 1540295949653041234) (lf 8523849825) (lf 8412490009117514285188)) (node (lf 132503030833321) (lf 1826911) (lf 3449251) (lf 132503030833321))) (node (node (lf 46732801155093) (lf 139101174472891) (lf 132506789388489) (lf 138550008840236)) (node (lf 10671579287) (lf 8560226109437932765320) (lf 811059) (lf 126458870415456)) (node (lf 1333122668064800809) (lf 5973401625) (lf 3383707) (lf 1333122668064800809)) (node (lf 93091568025196665124454420) (lf 123710025113761) (lf 1523770) (lf 93091568025196665124454420))) (node (node (lf 6641530511650192507012) (lf 106115691405487) (lf 68726792429613) (lf 117659958689846)) (node (lf 106113677893785) (lf 15906480269) (lf 974903) (lf 106113677893785)) (node (lf 8560118009301034107016) (lf 123709622493337) (lf 3424567) (lf 8560118009301034107016)) (node (lf 105015642742935) (lf 107598382910851810972958756) (lf 102264782405656) (lf 105015642742935))))) (node (node (node (node (lf 1335429) (lf 855785096552431766) (lf 130307497435301) (lf 123155503644696)) (node (lf 118208171548823) (lf 140200686117047) (lf 130307900350637) (lf 138550679928886)) (node (lf 123708011454617) (lf 123709085556881) (lf 7986667575) (lf 123708011454617)) (node (lf 1053944579064422562) (lf 14967087323) (lf 3440955) (lf 1053944579064422562))) (node (node (lf 92919001391241) (lf 101717107974297) (lf 130857454854310) (lf 125354795368476)) (node (lf 101715631349911) (lf 869298094524989600) (lf 140203907735783) (lf 125357211287616)) (node (lf 125906229436579) (lf 102762974726248130400518164) (lf 8389500989) (lf 125906229436579)) (node (lf 16040452263) (lf 123709890928797) (lf 3457381) (lf 16040452263))) (node (node (lf 10805715081) (lf 68723570860085) (lf 7047258153) (lf 131952670539816)) (node (lf 121508719730837) (lf 15436792007) (lf 1085498367919587504) (lf 126458065109076)) (node (lf 127005875314855) (lf 122060287959190) (lf 1024113) (lf 127005875314855)) (node (lf 132504104607913) (lf 140202833862871) (lf 3416479) (lf 132504104607913))) (node (node (lf 99516339626131) (lf 139101174472885) (lf 1049465172316979368) (lf 116560312827956)) (node (lf 8191210140627843104918) (lf 1925325) (lf 958549) (lf 131956697071716)) (node (lf 97318121824393) (lf 5973385241) (lf 3408169) (lf 97318121824393)) (node (lf 846777897163456660) (lf 8302034753247350751392) (lf 1835104) (lf 846777897163456660)))) (node (node (node (lf 11074084997) (lf 31339772813337) (lf 127558718357668) (lf 138548666662936)) (node (lf 118209782210711) (lf 140200551833759) (lf 139104396091597) (lf 116560715481146)) (node (lf 11476967587) (lf 132505178546321) (lf 13872483031964266987576) (lf 11476967587)) (node (lf 103915460010125) (lf 1810525) (lf 3490121) (lf 103915460010125))) (node (node (lf 756688309946753156) (lf 106115288703145) (lf 62129454243941) (lf 139648446742556)) (node (lf 6789122479188201341064) (lf 125907840344261) (lf 131407411994799) (lf 139650862661696)) (node (lf 125906229469349) (lf 990910679573102740) (lf 2089087) (lf 125906229469349)) (node (lf 62125695672361) (lf 121510330736797) (lf 3408231) (lf 62125695672361))) (node (node (lf 14027071633) (lf 33538661785629) (lf 7047028777) (lf 105564659515436)) (node (lf 8117414157133615939724) (lf 119311039013063) (lf 974965) (lf 123159664394326)) (node (lf 1035923583082487970) (lf 1777753) (lf 925761) (lf 1035923583082487970)) (node (lf 3959857203) (lf 1144036915530088606) (lf 3383707) (lf 3959857203))) (node (node (lf 99516339658901) (lf 139100905971885) (lf 15906726059) (lf 131953475846196)) (node (lf 88521357631641) (lf 14832771277) (lf 8389566517) (lf 139653412798566)) (node (lf 128105521160357) (lf 123709622509781) (lf 3391797) (lf 128105521160357)) (node (lf 103366241058964) (lf 1013430876934635680) (lf 2064508) (lf 103366241058964)))) (node (node (node (lf 13221601413) (lf 3825655833) (lf 13208400242012188368994) (lf 98966515908636)) (node (lf 1253401) (lf 106115691421857) (lf 139104127590573) (lf 126456320278586)) (node (lf 55528357437477) (lf 1080978823225868432) (lf 2072763) (lf 55528357437477)) (node (lf 8707709974640019669132) (lf 123709890978005) (lf 3424597) (lf 8707709974640019669132))) (node (node (lf 112711552868493) (lf 833265998702641304) (lf 7584161895) (lf 102265856147496)) (node (lf 7969822190145161560200) (lf 125907840311429) (lf 1144046262788374702) (lf 125357748158536)) (node (lf 125906229436549) (lf 1761367) (lf 140203773386943) (lf 125906229436549)) (node (lf 132503030849705) (lf 9298167940976811344028) (lf 3359091) (lf 132503030849705))) (node (node (lf 1220629) (lf 106115557187765) (lf 132506789404873) (lf 125355869110316)) (node (lf 10805829783) (lf 128107668971721) (lf 974931) (lf 138552827412566)) (node (lf 1333096279248805924) (lf 48934106603545) (lf 3482023) (lf 1333096279248805924)) (node (lf 93091568025198314593337380) (lf 123710025212065) (lf 1409068) (lf 93091568025198314593337380))) (node (node (lf 117110136316053) (lf 35738356244535) (lf 68727060930661) (lf 105565330604086)) (node (lf 123705863954585) (lf 13758931085) (lf 1040503) (lf 123705863954585)) (node (lf 8560081976655523119240) (lf 123709622509721) (lf 3522869) (lf 8560081976655523119240)) (node (lf 11437512784544570728498) (lf 59930430971973) (lf 94568200896536) (lf 11437512784544570728498)))) (node (node (node (lf 92918464454789) (lf 3825639449) (lf 131407277777063) (lf 109961632350236)) (node (lf 10330573028833030774804) (lf 869299194305118384) (lf 69826572574823) (lf 109964048269376)) (node (lf 99517145063587) (lf 51133264076869) (lf 1925307) (lf 99517145063587)) (node (lf 12819243183) (lf 121510733455517) (lf 3514795) (lf 12819243183))) (node (node (lf 1302673) (lf 35738222026805) (lf 7584161893) (lf 117659019165736)) (node (lf 1286173) (lf 1026937276964839556) (lf 132507192074417) (lf 139651399532616)) (node (lf 8412526040113556504708) (lf 1540295950055702615) (lf 1040497) (lf 8412526040113556504708)) (node (lf 106114751766673) (lf 69825498701911) (lf 3473785) (lf 106114751766673))) (node (node (lf 46732801187861) (lf 103916399665325) (lf 132506789388457) (lf 139649520484396)) (node (lf 14966579355) (lf 8560262138234951729288) (lf 679987) (lf 131956428636256)) (node (lf 10920940896786848227364) (lf 6510288981) (lf 3408153) (lf 10920940896786848227364)) (node (lf 93091568025198314593222676) (lf 123709890961617) (lf 1572928) (lf 93091568025198314593222676))) (node (node (lf 7822122132367603810436) (lf 106115691405471) (lf 132507057873125) (lf 123157516910646)) (node (lf 106113677893777) (lf 8707854109071898083468) (lf 8523800679) (lf 106113677893777)) (node (lf 1400875) (lf 119311307448473) (lf 3473719) (lf 1400875)) (node (lf 855785096552431766) (lf 107598678058756990325784612) (lf 105563317338136) (lf 855785096552431766))))) (node (node (node (node (lf 1335443) (lf 104465886920854) (lf 129757943210180) (lf 125354526933016)) (node (lf 118209782161559) (lf 140200686117039) (lf 139104396091621) (lf 139650191573046)) (node (lf 123708011454609) (lf 132505178579089) (lf 974953) (lf 123708011454609)) (node (lf 1417261) (lf 1810651) (lf 3547567) (lf 1417261))) (node (node (lf 110511187435657) (lf 106115288719529) (lf 127558852591782) (lf 126454307012636)) (node (lf 119307817394327) (lf 1613893) (lf 132507192058031) (lf 126456722931776)) (node (lf 95119098552453) (lf 121510599237829) (lf 14020088509751603462204) (lf 95119098552453)) (node (lf 16040583343) (lf 139103322218701) (lf 3506533) (lf 16040583343))) (node (node (lf 11879456905) (lf 68723570860077) (lf 57731139051561) (lf 138549740404776)) (node (lf 121508719730829) (lf 1477237858288402505) (lf 1085498367919390896) (lf 131955623329876)) (node (lf 100617059360931) (lf 118761685827734) (lf 1024097) (lf 100617059360931)) (node (lf 132503030800529) (lf 123710025162911) (lf 3441021) (lf 132503030800529))) (node (node (lf 117108525670547) (lf 106115557073053) (lf 1080992019110232232) (lf 117659824472116)) (node (lf 1318945) (lf 1925339) (lf 958517) (lf 138553766936676)) (node (lf 128105521160359) (lf 6510288969) (lf 3457321) (lf 128105521160359)) (node (lf 103366442524836) (lf 1013431976714764448) (lf 1867876) (lf 103366442524836)))) (node (node (node (lf 13221568645) (lf 3825655861) (lf 129757741613220) (lf 139648178307096)) (node (lf 819742003801809042) (lf 9371806279240076607646) (lf 139104396091565) (lf 117660227125306)) (node (lf 93469629776035) (lf 132506252353681) (lf 2089213) (lf 93469629776035)) (node (lf 130304812884109) (lf 68725987057749) (lf 3539273) (lf 130304812884109))) (node (node (lf 900803498022609028) (lf 106115288703129) (lf 7047274597) (lf 94569274638376)) (node (lf 7969822190145161576596) (lf 125908377215173) (lf 140203773452463) (lf 116561655005256)) (node (lf 125905424130181) (lf 120960776315028) (lf 17114718431) (lf 125905424130181)) (node (lf 106114751783085) (lf 139103053717661) (lf 3457383) (lf 106114751783085))) (node (node (lf 7674638256168252833928) (lf 68723570810925) (lf 132506789404901) (lf 116559775957036)) (node (lf 8117414155484147122316) (lf 128107132035269) (lf 958563) (lf 125358687682646)) (node (lf 1035927981531652258) (lf 53332287348821) (lf 794689) (lf 1035927981531652258)) (node (lf 3959873587) (lf 1843297) (lf 1245208) (lf 3959873587))) (node (node (lf 117108525703317) (lf 139100905906333) (lf 1958123) (lf 138550545711156)) (node (lf 106113677910173) (lf 15906513101) (lf 7852564565) (lf 138554572243056)) (node (lf 128105521160329) (lf 119311441764553) (lf 3424565) (lf 128105521160329)) (node (lf 1499191) (lf 6913040483) (lf 2080894) (lf 1499191)))) (node (node (node (lf 11074183301) (lf 35737953542169) (lf 13208400242012188368994) (lf 100066027552796)) (node (lf 10330573028833030774804) (lf 106115557171377) (lf 130307497500845) (lf 131953878499386)) (node (lf 55528894308389) (lf 1080987069898653840) (lf 2089195) (lf 55528894308389)) (node (lf 8707709976289488437388) (lf 139103322218715) (lf 3473749) (lf 8707709976289488437388))) (node (node (lf 112711552966797) (lf 11584834534455804051498) (lf 7047274569) (lf 105564391079976)) (node (lf 102815008792731) (lf 125908377182341) (lf 1144045712696983726) (lf 126457259802696)) (node (lf 6641602578041397330052) (lf 12618104422856315822162) (lf 140203706269886) (lf 6641602578041397330052)) (node (lf 132504104607919) (lf 9298154428528259072156) (lf 3375481) (lf 132504104607919))) (node (node (lf 29139004497941) (lf 106115557187757) (lf 132506789404841) (lf 126455380754476)) (node (lf 12819112095) (lf 8560262142083443769540) (lf 974899) (lf 139652339056726)) (node (lf 10920940896786848227364) (lf 6510288983) (lf 3514795) (lf 10920940896786848227364)) (node (lf 93091568025198314593337364) (lf 123710025179345) (lf 1474612) (lf 93091568025198314593337364))) (node (node (lf 117108525670533) (lf 69823216705591) (lf 62129722662957) (lf 109963377180726)) (node (lf 123708011454623) (lf 15906611405) (lf 974951) (lf 123708011454623)) (node (lf 8560118005452542083208) (lf 119311441666201) (lf 3359031) (lf 8560118005452542083208)) (node (lf 1396180759429439538) (lf 107598678076773038304280644) (lf 98966247473176) (lf 1396180759429439538)))) (node (node (node (lf 92919001325701) (lf 4362543145) (lf 128108608413863) (lf 116558702215196)) (node (lf 88520954929301) (lf 869299194305118368) (lf 132507192090855) (lf 116561118134336)) (node (lf 125905424130211) (lf 102762974726248130400632900) (lf 1794235) (lf 125905424130211)) (node (lf 16040468655) (lf 139103053766813) (lf 3375461) (lf 16040468655))) (node (node (lf 1433745) (lf 68723839311931) (lf 62129454227529) (lf 123156577386536)) (node (lf 121506840682651) (lf 127008023060679) (lf 132507191877809) (lf 117661971955796)) (node (lf 8412526040113757855876) (lf 122610110881991) (lf 1040481) (lf 8412526040113757855876)) (node (lf 132504104607917) (lf 123710025195735) (lf 3539321) (lf 132504104607917))) (node (node (lf 86321931657363) (lf 139100906021045) (lf 128108474212521) (lf 100067638165556)) (node (lf 12819095703) (lf 8560262142083443769480) (lf 13651122103079349665842) (lf 138553498501216)) (node (lf 97318121824421) (lf 53332287332377) (lf 3490073) (lf 97318121824421)) (node (lf 103916265447573) (lf 123709890896033) (lf 1638472) (lf 103916265447573))) (node (node (lf 7822230220957683957892) (lf 140200686117051) (lf 139104396091627) (lf 125356540198966)) (node (lf 123708011454621) (lf 1712209) (lf 8523800631) (lf 123708011454621)) (node (lf 102816082665643) (lf 123709622395033) (lf 3522871) (lf 102816082665643)) (node (lf 104465954168998) (lf 107598678076773038304034852) (lf 109961363914776) (lf 104465954168998))))) (node (node (node (node (lf 10872832132) (lf 1515577) (lf 129757943210148) (lf 126454038577176)) (node (lf 100615985488019) (lf 140200686117023) (lf 132507057823949) (lf 105565599039546)) (node (lf 7084274890716363292816) (lf 132506252353737) (lf 974937) (lf 7084274890716363292816)) (node (lf 59926672416811) (lf 1827035) (lf 3375433) (lf 59926672416811))) (node (node (lf 110512261177481) (lf 106115288719513) (lf 130857387475110) (lf 131951865233436)) (node (lf 88520954912905) (lf 55531042054213) (lf 140203907735727) (lf 131954281152576)) (node (lf 125905692598437) (lf 121510330671253) (lf 16980353213) (lf 125905692598437)) (node (lf 8781505959783715651750) (lf 123709890863261) (lf 3539301) (lf 8781505959783715651750))) (node (node (lf 14026940553) (lf 35738221977629) (lf 7584161865) (lf 139649252048936)) (node (lf 6936696433977169445004) (lf 119310502125765) (lf 1085498367650955440) (lf 138552693194836)) (node (lf 127005875298467) (lf 999917878962077846) (lf 1024065) (lf 127005875298467)) (node (lf 132504104607889) (lf 140202833862815) (lf 3473789) (lf 132504104607889))) (node (node (lf 117110136283283) (lf 139101174472877) (lf 16040960235) (lf 125356405981236)) (node (lf 35736342732825) (lf 15705260236) (lf 8389566565) (lf 139653278580836)) (node (lf 97318121808009) (lf 6510288921) (lf 3522857) (lf 97318121808009)) (node (lf 103366442524820) (lf 1013431976714698912) (lf 1884262) (lf 103366442524820)))) (node (node (node (lf 10000375941) (lf 31339772715033) (lf 1062977070777794724) (lf 92369446043676)) (node (lf 963857191877664914) (lf 1581121) (lf 132507057627309) (lf 123157785346106)) (node (lf 1351717) (lf 1080987069898653896) (lf 2072811) (lf 1351717)) (node (lf 8707709976289488486564) (lf 53332555767837) (lf 3375445) (lf 8707709976289488486564))) (node (node (lf 900812294115631236) (lf 101716973658265) (lf 57731273498697) (lf 98967321215016)) (node (lf 7969822186296669536392) (lf 117111478853765) (lf 1144046262788374758) (lf 117661166649416)) (node (lf 99517413499013) (lf 118761551593620) (lf 17114718399) (lf 99517413499013)) (node (lf 132503030849709) (lf 139103053652125) (lf 3539303) (lf 132503030849709))) (node (node (lf 10134659219) (lf 68723570810909) (lf 128108608659657) (lf 117659287601196)) (node (lf 8117414157133615890572) (lf 114912455598217) (lf 958515) (lf 126458199326806)) (node (lf 1384489) (lf 48934106603593) (lf 3416479) (lf 1384489)) (node (lf 1482805) (lf 123710025212121) (lf 1277980) (lf 1482805))) (node (node (lf 99516071190661) (lf 9298010295745849426076) (lf 16040943787) (lf 139650057355316)) (node (lf 123705863954589) (lf 14832738501) (lf 7852564533) (lf 139654083887216)) (node (lf 6789194545579406164104) (lf 119311441764505) (lf 3473717) (lf 6789194545579406164104)) (node (lf 1396149973103861810) (lf 1876069) (lf 85772107743256) (lf 1396149973103861810)))) (node (node (node (lf 13221666949) (lf 31339638497305) (lf 1612353544764842082) (lf 102265050841116)) (node (lf 1261056277933662228) (lf 106115557171361) (lf 9298226494919463764140) (lf 138550948364346)) (node (lf 55528894341157) (lf 5839167571) (lf 2089179) (lf 55528894341157)) (node (lf 11879702699) (lf 123709890977949) (lf 3490133) (lf 11879702699))) (node (node (lf 918828891648401540) (lf 855787295844155546) (lf 7047274537) (lf 109962437656616)) (node (lf 981886983818403986) (lf 954875284611965060) (lf 1974385) (lf 131954818023496)) (node (lf 8412526040113757855906) (lf 12618104422856315822162) (lf 1040509) (lf 8412526040113757855906)) (node (lf 106114751766697) (lf 9298167940976408625308) (lf 3408249) (lf 106114751766697))) (node (node (lf 46731190542357) (lf 106115557187741) (lf 128108608430249) (lf 131952938975276)) (node (lf 14966595743) (lf 7969930299079227113608) (lf 811091) (lf 125359358771296)) (node (lf 1333122668064743460) (lf 5973401673) (lf 3547567) (lf 1333122668064743460)) (node (lf 93091568007182266614972436) (lf 123710025179297) (lf 1490998) (lf 93091568007182266614972436))) (node (node (lf 117110136348821) (lf 106115691405495) (lf 68727060930605) (lf 116560447045686)) (node (lf 88521223381137) (lf 14832738445) (lf 974935) (lf 88521223381137)) (node (lf 8560118009301034123400) (lf 123709622493385) (lf 3408183) (lf 8560118009301034123400)) (node (lf 1396180759832100919) (lf 107598678076773038304280612) (lf 100065759117336) (lf 1396180759832100919)))) (node (node (node (lf 110511187370117) (lf 3825541145) (lf 131407143297191) (lf 117658213859356)) (node (lf 119307280507029) (lf 869299194305052832) (lf 140203907735787) (lf 117660629778496)) (node (lf 99517413499043) (lf 102762974726248130400632852) (lf 1144052859522465978) (lf 99517413499043)) (node (lf 16040452267) (lf 123709890928845) (lf 3391845) (lf 16040452267))) (node (node (lf 1433759) (lf 33539064504365) (lf 62129454227497) (lf 125355600674856)) (node (lf 121506840682645) (lf 14362935495) (lf 132507057856689) (lf 123159530176596)) (node (lf 100616656707747) (lf 122060287959238) (lf 1040449) (lf 100616656707747)) (node (lf 132503030833297) (lf 140202833862875) (lf 3375485) (lf 132503030833297))) (node (node (lf 99516071190675) (lf 106115557138605) (lf 132506789159081) (lf 105565196386356)) (node (lf 14966579351) (lf 8560262142083443753096) (lf 1024117) (lf 139653010145376)) (node (lf 92919941079177) (lf 5973385289) (lf 3522841) (lf 92919941079177)) (node (lf 101716973625493) (lf 123709622460577) (lf 1736788) (lf 101716973625493))) (node (node (lf 100615582834835) (lf 106115691372719) (lf 132507057873069) (lf 126456051843126)) (node (lf 106113677861009) (lf 123709085556937) (lf 7986798679) (lf 106113677861009)) (node (lf 1053944579064430763) (lf 1008925627905638600) (lf 3359035) (lf 1053944579064430763)) (node (lf 104465954168982) (lf 130307766132901) (lf 116558433779736) (lf 104465954168982))))))
set_option maxRecDepth 524288 in
private def p2447005 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x189c214841f0c3214fc31584a30782130220fc7d7020e186c21a86250882188c22386270896183c3ee86210852070c16584c90c56121429b8628820f1f7431087d70852041c31485430a6e151c313862b0c320c1c1658625086e10b43078623038613241e0c4870df90b2e25182c7898e06e63f1828702e70f1c29a41078fae1f74310810706e210a40b987bf05960b1c16187f30fea189c21d8623090210120b9c7d70fba188408384290a1a18ac29d853f0c4e18640b98623090a144420282ab05cd05ce183870f0852110c216860f0c4a06e40e184c70992129424582e702e6067639f83e682e70f041eb8041004e013401c801300220b6420f8172820f041c3ed8626820f041c3eb87dd0c4210a418384330e7a18642a3853f0c5218ac3ec870f07c20fac1e383bf033a0b9c24584c08fb3127c3fa473d8852070c3f1860f01ea10dc1f483eb0c4a0f1c31585370c521c3c23e849d098110ce21484c70992119c39e8625058610b43118487090a0b9c31483bd0a6e151c1f4862b0c3203d408287a6820f1f5c3ee862108521efc3ec8625086610dc21686270c1e188c18382d505ba0aac014802705ce1f9c08381c30992121431485370c56129c1df804101ea0fa2083c619020e151c38786288fcf1304263848503861f9a3ecc7bf0fae1f7431084290fb20c1c16a82dd001a1cf426084c705e21fb437e862a8fdb011429b853f0c52186438781c30fda00aa39ec4a5094618ac29b853f0c52186438783e107d6035c39e47d98fae10a43138421084a068c3ec84b28f7f1f5c3ee862108521efc183862708661fdc31247bf8fae10a43fc8625086610dc21686270c1e188c23d84c90982070c24f87bf0c311fe63eb84290fef1fcc21047f588fa13023f9c49d0952189c29d862a8fe30ef419f47ef810201023f6c10307d51fae08781d28fd306cc02047dd8fba151431447dd8a1a1f723f2c7130fc91f7629e862a8faf1f74279862b0fae1f7427c861509ee187c27a862509e618ac3ed83c30c4e128c29a850d05061f9e31485470c311f76285834b0fba18ac29f853d0a7614dc30c86210c4e18a43f387eb0c361fb42f7836306b2187430f83a1077a0ca415487e88fdb1fac30d83070696040c1f5850f0e1d1fae3f3834b06be0d5c1b4861d0c3e17bc1d083bd02060ca41f582e90fd3143c17347e786961f9c30e83a107ca0f8408183070bde0da430d47e786960d8c1af85ef0fd2186a3eec50b06961f7430f835506ae0d44310861b0fce18723f4c30702060fa23f3c6fd073e1f9615483288fc7071c0da80408fc311f43ef47dd8fba1f5e31085450fad1f7e24582e68fbb0f0c3ee87d90c4d1f763ee86190a8e1f5a3eec6fd06960c041f483e102060e7c2f783630c391f6e29d862b0fb3150c3ebc50d0c510676024819d00811f5627083ed07ed1f4e1618457057d1f4629487cf88fa122c3dc47cd862e0cda075c0eb00811c6638c81d28f97129c0d984c68f9317142c9c5b90b2513f627e827503e51f1e0e486308f8b0f1402040b582fa02d23e1c12b03d11f0613a86aa816b02d4020427b8a261464378427984f209ea3dfc53f0c551ef617f83ea8f77143c3dcc51105cd1ede2a6854b0db51ed6142828700811ece0bb810902f11ec60a080408f5f1d4c19047ad890a101a0dcc1b9091a1322083c3e107d6035c08347ab851607fa3d4c14302e91e9e25380408f4b154c2dd47a3827e001a2e3c5b10b8d1e86156840a8f3f04fc100479d89ca072410681d68f370fb421683fa8f33075c3cbc71907f509ee13d80408f2b168c2d885948f27050413f81fa8f2306c40a081768e0b1c142cf478f836201023c6c5c30b3d1e2e08e8006827705e40bb810902751e2629487878a1e1c4a3c2c351062e0c823c1c489037a0c1c2644781857a10923bfc05f03cd02be1bd8061015d1df6190877b8e2216da3bcc061000d16862dc85a08eef1a8c08186d68eeb0df408180b08ee7199c22c866a8ee318d4081863c8edf08b411786348edb070c263476b89021d7a3b4c3a306591d9e03380068afb155c2be476588a2108a3b1c7270b6915662ac8599066d1d860918133000d1d7e24882e68ebb133426584148eb70e9c1cb82e68eb30d6435747578aae15ca3aac0970ad6170c2ad47538aaa15c23a8c40b080e0bc415b474f8202010235ac4370d691d362d984dc8e9716d42ac85a9083112e60d484bb0972055408784068e93140420a84d903e91d1e0e681f48e8b03c407f80408e8704440e94741822e074a39fc0f50e7b0414020473b88e2149239cc3ed08291cde1a587358ae6142c2ab85bc8e1708c414381c30082008c3854733822a074a2aac5550b2d1cc60e581d4830706540c8810b03051cbe1cf82e68b83170c2e0472d861a0f9a395c7250b691ca62ce87278b9616a2392c5cb0ae91c8e003814b009e080209cc001000a04e2390c5b50e3f156438ec5a908291c6e1fb87198ade1c5e2d885a28e2b07240ea471387320ea417347038e0615a2388c5c30b211c3e1ca83a505cd1c0e2ac87028e1b0b941da470b82ee05e4084814c8e1315442b647078b821c162e185b68e0715d40f947018b6e1bfe2e1856a8dfb145428b82e68df7099407e829e8df3046c09480068def11540a18176873b0e741d782e68deb0d2c1aa83650d5e1af4379c2ad0651) (ReplayFast.packedGroup 6 0x14840e787b5053a14d443a83a7072e21dc23684b090f7150c3404879827a16d243bc53509520b9a43ac51904dd21ce1f483c700811d3e2a186a688ef14840e7847682cb054c2ad81850a42073c3a781c30f92059423bc10304620a84151827d04de0314435846b804601320b2c7c9038609341c584eb0a4217dc27c820d039221cc0b282850e7e0fa41a5846b0992131c23882f5093e149417385c9072e16142f7857300b611da0b2c5f70392083427c81c3030a073c0b2810507d20d2c23584c905ea1bf2439c3c3070618041a8846b0992131c438c2f5093e0b9a235c42908b61cf408b860482cb070c43883d307060f1c1508041094e1f2c262816508d6069a438c5350386129c39f886f853e21b628c86fd074e09ba435c2310f6a0a823a7c1530ab609341c584eb0bf619cc27c820d039221b430c805b03aa15ac2b885c30b3616dc2cb87c910d60d2c1af83510d361a7c22f83c30f961d3c1f4486b8a160c7c21483170f961a7c3a7837310d51c36171870c90db21a40a9486b87860fa2434c3a70df9054e2a2815290cf0c5c19c4865804601022c1c12d000d054e2ad86a10c06160c31e821902a6089c33d88638392044430987038ad2172c2ba84f903e90c4602084a70986131422c82eb0621054e2c1863d0e060864088852106320ecc07c84eb05420a740d482570d1e0adc2b585c30ac6054a430c45908091c0e10c84eb04e209f4141868f0cf6073415b84f90e05160e126838b09d6217c33d84f9041a0724430827104fa1a3c0f985790aea16e42e585830b8a15a411a85250312184a430c2310a420c641d980f90542070c1dbc5430db50ece1db82e10765217e11882830902215e0fe8141083f010404081fe8043008420f455b86c6016410d855b10ae13ac1c5824d10b215142a186db0a6e1b7c42d87310a321a3a42dc38b0a6e1b7c2b5856d0b8616e42db85c50a161494238885b10bb0bac37e485b8852132426081c3094618f421b86d890b31354269884690af086c02c836308ee21461b1805904361d5204dc36306e2026a3e4c3010df911de126838b09d607540ed873109aa136c0e481110f920c7c23884770b22170c2db850b0a6e10a4428869510ab1464377485190a20c341ee83010dfa1a64342864704f20894429c1c30541214626481c30c661464323455b80b2086c275855b071609341b180590436151435084eb0ad615b42b885c30b72166c2db85c50b2e0c7c269850b0a4a150c29b842908e21a9c35588510d3610d435284a30dfa0c04260485186c60e2c02c84eb0ae2166c2cb831f062e1a7c2a286a10a6e1aac1e185430d4e0c1c428809b87d2039404d4851843601641b1838b09d60dc434f8317063e165c2cd85710ab71cc429b86870a321aaa04dc56b0b86156c04d484f8b9615d40fa484d89120652425c1cb04860762424c0b10166013c048483d805205da210c4a308411e4e1128792814f1394292854308e220f2021c0430012029c016484783aa21163a9831e908708ac0f1484184921aaa41fc055104120f626486ee84b7096c0f5480589e2201241dc1c903e920e62418194906f116c373409b8436016404d483580d220ce02e80069063139c26c85250b460fda1c6c4e9071a0c7a417c2bd0841184e0e48612905b04540e481d68e63090c398482b842a076a414c56b0b22075c413c4db063d1f2627485250f920c7a412c50303e5171e0dd81ad0081168e2e385a28abf014c04d45578aae157a411c2e9099120860ea854f8ad6153c2ad809a903f098c03981e6903b0864285473d89ca1cf4285481b81c20f2a40cc73503a9205e19480a906611e961f582e90651064e28685ec8173036c05c4035806a064a2b2c7a50ac9154e2a98564902b1cac2854813828607f2408c54f0e47167c3ea41a1800a013c3918201034207fa3bdc4f7062e142c3bd831e901f04ac11581e4901b0bcc206480989da20242a785b70a16134426983fb0f2a0c82044c0890401202e27c8684901313b42c8859f101110f6042834481b30a9c21e83fc80a3014406c480987f6135c190480789ea1baa402c0590641200e27a835f100310d428547ff822e1b9a3fec0a102dd1fee22f84c88ff301fc00347e58f76143c3f247f7827e07f2158c2b108191fce01a81948fdb0aa41b6832881b3036405c455d8b3615722a8c56d0aa2171429247e786e61f762a286de856f08fc0e58742856b0ad40968175080e102c178800d056d1f6e096878a8e9f03cc3a747d9810a08023ebc50103e11efe21c81568f730f1c3f1473d8e02074a09ec5cb0b3104de09b80030279184e275824d03a511ae17a846b05cd120607f81c104620a8220fc12d02e901260248040820f041c27284df09c2138c30986290c46187420f83a10e261884240854d0e7a1e2220fc10709c61874272861309c2188c20f876100ce1efc198441f820e138c30e84e10c46137c314841f0f711efe08384df0c52138c30e84e1083e188a3dcc10709c2188c206810709c2188c26f870f0c511cf613186188e1f120424887b888770ab4227840a88670ca420fc50f0a220f0615882e6856b04b415a840a820f1f5c21487dd0c42041c30d84470c4e10d431284410c460f0418086fd0c56112c307853f0c3214dc0e18629090a130c24e87b887831f5c083861b086a18942208623088e)) (q (ReplayFast.packedGroup 6 0x1312146c3070e460a3430f47c7849e016c1f94723841a13e4275842908be114c285863b0d9e16dc08a85b30b86148c391473b86e21c0a1f9c1c9041a13e427581d50ad615b42b885c30b72166c2db85c50b2e142c19183f30a490f761e981050e7e1ed4253853481371e0c29b85430a8a0e2c29086ef0db61b8c39d87c707e21b441b8870307ba026a3e3c5430a8a1b6c29b86ef00b621a431347c584620a8a2d9c1c9041a13e426ec443022a1cf21f8c3170392083427c84eb0ef60c7c2c785970b96166c2d9857103ae0fc426e47838a42150c18c85450a6e0c442f4409b8a86151436d85370dde072410684eb07860dc4381810301fa182431380590136093c0ea473b86320d2c1a883630da2182443187028af3142c2adc84f0b690c460de848908b213243c1830b07661b7c3da831104ca03b414f4409857a0cfa12bc1270811054e0a9855b1092095c2ed4559862e0c7a255c8670c750d1e0e481f0851b0e5c4384257868e09340c2838b09d614840e785450a6e1b7c30686bb02060d7c25586470462070c15182a10ab21a1427c820d0392095c214845b0ffe1cf212bc521020608c40e182a30542156412b826f04f2008c186846b02f20bdc008803884af1a1408182a104e20a8c1c5839704ae030c43883db015a03740f9828d0af206942dc84c30b8a1cea2acc1c3020609dc13f828104de0104062830d08d512ae1af85370a8a1b7c081824d09d6044410c844b0956181c28581c9039616dc34286990b86089c13b8829053a016c12b862a895714dc2a286df020613ac27b84f910b21b5434280530fce089c04280ac868f09341c5831909d614841a385450a6e1b7c306810306fa0c1c1f483b907061f1443881c30fc612ac32383c5040e089c08886d50d0a0c5c1a886130ab215a23e2c24d09d610a422f84590c8e1b9c4368219110512ae08181c30fc6191c1e280df0222086436a80ad062e0d44029884503b50d1e27984f709f21dd430686d50d0a114c1ba87c7057a021425582270fb20d1c01281490f8921de0a081fc90e3131c26482f508ce0b9a431c0f902060eca03ec01500f916662e58599067121260a9882f8a86201e29b86ee8fe3037402047c786ea0af42ba83b10f1f0e0c19f477589e6201a255c37d057a1fc42ba82dd105e0b9c1e88309095621f41a3457585de0bac16a43cf850209fc02041658b9615d441d415382ca0f3c163815310f6218c3b8c5430c851c0e1e1885d07d1181e225835f0e79158e3818742858f083410c863082a7054c3c783cf02ca156c1c584eb058e1f1c18386070ac607240e585f70ce2040c1be827d07d20f0c1e386790fc60d443bd829f00b6095c30a4607860e0f34088886d0be21dc422c837d0eea0fa426384c9070621c22b1c1530f1e156c0b283cf0f8e21fc18384eb049a0b1c1e6838b039e074c2b4856b0b96170c2ba85630b6e181c22c88770c0a1ddc370837d07d213d41e1850b06a21b32303c307110e131c2538849046617dc303873f110a0a82443c30703521dd40aa85f0910b09c43eb487f88a61e8a3e3c4eb049a0b1c1c587c70f9221b443f867d110711e4440c8310aa2074a43fc24d09d613e40e486130e7a0d7c359887788f21542436c117022218fa3d1c4a30f460b2a3e4c44d0f920b2a3e3c4eb058e21b42de85850ae614543e3487383921d0a436c86d0cea13e4160850b06960d44357886f87860cfa41dc4f9107521b61af88030a1613e433f47c7849a13ac436805b03b6075408887c690db13ac4368111056e184c28c867090db1d6c30742c7885221ac16384a310921ad635a844b086a1902424c49f02062122435c4290be2112c21b85fd0c0e0c1c1654849860e0df43ba83e909921ee61c182f505cd1ad635a8636858f0b1c3d1c30d07a21ed429a42c788520b1a0b9c7b502e51dd6081837d0f720fa21e7c153079e1dd43c7c1650c6a0864126838b09d6146437e868705de0bd415b856b0ada170c2dc85b70b8a14942a184790d4e1a8c202844d08b21a94401869a8eeb040c1138283053a061429081cf10d90f3e0b281530ab609340c2838b09d614840e785fb0be20a0c10c83cf0a6a146437e886d0bf20bbc17a82b70ada16e42e285250a8611e43048605094e101439f84bb053d0f3e0c28521039e0f4c1e385430c121f8c437416582a6156c0c284eb0a42073c0b283cf0bf60a0c11285190dfa07f41d3814104de1cfc14e441f83821e3a1e7c229083e040c14184810542070c0d8877507a20f3c43947758a6a11b40fe81430961107e20f84f70d3e0dcc23b441f8eea08a43a787a307a6040420f47a38f4608a41c5884907b60f3c20f81c508d60bdc37e441f851614d4253841e8f4708a4011801d051607fc0fe807f0f450a2e144828b0081212605980b100a6021434f8317063e163c2e58599066e0ee43e483e88eeb0d2c1a8869f08ef0f0c042834286270214058416582ca054c2ad847710ee1d3c1ed83dd030a14840e78775030a14840e7874f04620c4c01d802310910c4e11882eb06261ed4014829d10d602ca43ac5430da121ae06188748eeb0f6c1ee82310eea07040118481054602cc13e80c304dd1dd611882eb07ba21ac18981b100521dd443ec083008111de0b2855b08ee21de2a1860888ef05940a981850e9e040c1188477038206c443983cf030a) (ReplayFast.packedGroup 6 0x1a641e7836300b2086c18688590e6215ac2b685c30b7216dc2e2850b0852029a05ec5210632218c11382a1063214841d9838b050609dc1e780bd017e14dc146c70309d6191c34c862b0d76086402d835f0896095e39888590e6902fe14185210632218c38683b3105e008c13f8283044e0c3437b82a308d612d40c684c4816b026c05a8257017e06f41d3817a831f086c10c85f082f7150c29b86fd0ddd02fe37d826501fa02fc10382a2817f150c1418807051a090c07e826507e209c41c584eb0546089c05f852508e209943ad83f3079d02fe12181cb09d616fc2e485cb0b0a15fc2b982350e62074c0bd8059021e02fc244818e851b09dc13280bb0d2a0a341e7847f07e700c418684c508de06421f8c22505450f7601480b286471f4c2114257816a0e9c29b86fd0d5502fe2f881150c0902d62a185db017e026c2ed82650a8a14dc05a82830dbd02d614f80fb01da1f7402080b5094e1bf417582f5098902fe0de80b58a8a1b6a04dc1530ba602d404d831909d614842a185370e1602fc12b86750d021a1430a83dd037a093c02d83f10ce2072c1918207058e142415087b5061a008c1c2859e86470d7c1c5885903aa15ac2e185b71006142c33f84290f45095e1c584eb09f208340e486eb0e060fcc35b862706be016c3e381d50dc615ac2b685710b8616e42cd85b70b8a165c2858525064610a42258471054a095c32143f38dd617741c586070e060d7c0e4820d09f20e2c27583f30e0e142c40181070852112c220805b0f46075432086e10ae2049c207859b054a165c19147078392083427c855a87e70d7c1c5847109120fcc2858803085211043d186e08e07093c12186168dd71c7412a88550e061bac35d470384aa0e2c30386eb84fa0f7414f460786be072410684f909d618ac127805b0f8e0754373856b0ae212242e1859b0b6e165c28583230852112c15282570c8d0fce3838524817f181c05f86b707e61aea303c6810d0a0fce3ad81bd0e461bec18687b4817f02fc0de88690ddd02fe13280fd05461bec1af86eb071602fc11886070d2a182437782430eb601643da83f300621b8c24181270329181e37d875b0c0e1ed418687228c0f072410684eb0c1a1a6402c824310a2075205fc6fb0392083427c835f0dd6099405f86950dde190c121875b0f6a181c2d98031021e20e437140bf8df609c413280bf0e061ed4142830d00621c8c0c147038392083427c835f09d61a6432382430896181c285810f0b6a1c0c0c7471d837a2152385c5370a8602d404d838b09d619cc34d86a70d5613e410681c906be21a430c824f00b61f1c0ea86a30ad615c424485c30b3616dc2cb850b064610a422582a504ae18d2381c5cb02f615fc11a46eb8a361d6a11bc471098902fe23f875a816b02d40a985d2816b026c11b831909d614842ed85450a8614dc358867b0db61b7c27c820d037a1bac3018059016a1a3c121885b0e6102d61d9826504fa0a7c07d80bf01691bae0de81c9041a13e429083b304ca218c151829f046209f43da863d0d1e00c422582430e7a16cc087884d0dad195e25184c2846f0d7c1ad86b0817b0df44318309004a167c1c183e8816b0ecc13280b5017a03b4020817d046d1956279880a8ca70d6c1b186028763045432940b5870a02d417a83b08c9f07243eb40b587660e141d882f7018e02d40c8462d89ee13e433c45a9891e13122cfc04d05ee00c41da4509841a086c2fb43f184aa09f414f428d8eb6185a0dcc4530946131a04dc5db02a60e2c18c84eb0a4215142a185370136192434086850cf606f418883dd060e1c8c33e873b0eb619e430a84f7062e0d4402d831f0b22170c2db81b908a60b2a0dcc67f085a142c103821b058e0a842fb845f0f961c2a04dc5370a8615142ed8153071613ac27c820d0392026c32d86510cae0f7443f873b0caa193c18b835103720fc430841b9860e0e5c3ad849f037221c4262842908be1164238850b0c5a194c2db81151021026e29b85450bb60c64290809b037a0a341d986df04ca1424175830b07621ed41c1829f0a6a03b43d345098a420c641d982650a8a14dc36f87830dae06f4391850906c6180c4318385053e0ec413e8285091e0bdc0c145098a8a06f429b86df0a12083427c84eb0a1616d42db85cb0b8616a42cf86eb08be114c31e86d9022a16cc29187d48dd706f428484c70932128c39c86d88c47039414f4509885210b426384a30db10a363c1820d09f214dc1c58319060e0a343738509072e188c315834b0f8d142618381bd10e210a428446238a6e0e2c1c1839707d218ac08187c706c61832284c307037a0724275852110e2117c22986470dd604541f685090c560ed4127848f03a613142b484990e3d14260de86fb0eb609c423f87d7098a15ec24c85b10b5a1052146c783041a13e4146834b06a21424311462581760ed2311c623037a0c1c391875b039213ac1ee873b07d2187c1c1824f00b621c417381d508a6123c2b486cf098a172c1f684990e39188e36683dd0e050a360de83070e461e0c0e4820d071613ac14683dd0e761b3418b875b0c460fc6127805b108d0a360de83070e460f741c587c7060e1cec146831707e201643128383072e0fa41be85ee8c4b0c1c0e4820d09f213ac43882e70852114c1d3850b0c4a16d41f6874d8b961d32391c49f08fe))) (q (q (ReplayFast.packedGroup 6 0x91c10a42b5889a0cf2010c021056905c611281708e670834442470389de1cca2d0c4e70f951666104882c8a9f072c3f341a18002068228ec4870e05146e1a8873489db087c2d044178a3614721a7c6ff0fd50c861f684ed062e0d3c15384170a9e0c821fdc34f062e13b41f6842f054e0fec2cc859c913f0ab419745a38b4614920edc3ed085e0fda0e8c1d1099e076a212c143084922761538320913709dc0fe488b82861e0622b878080431174010484d88ba10123c5c065000d172e03a80650f15029e053884d079d109622884248b43086c317417188de05040d885a1001605c22d0c03d005a11ba12bc3cf04ae01022c9c88b005a05d21d7c269075e14a2215c4ef022e11d421540a7814e0a6a1d5c42f0b950c7629285c50b26168418e439b87560e6c1734899865e0cb417782b88513050414481fc8f8f05c4005817686731f1c19c489783820f3a44ac12d02f1224e17882ba8ecf1d9c196442b87da10ac1fb4087879e021c020446788ce12d2043c08703fd22460138178911f00bc058488d815a0024058441d883a0b0227dc00d05750d4e1c88352888b0d8422284fa911705c40228174901b016c02a85fe81a30344024451d8a3a0b9a17cc2f91019222609181e4910f08b43bf4885839213e439e484789e2211a2bfc05b0afd1c1626a84d90e0a142a431c4f9041a07241258862910708c41b7c1c103620f3c02082038102080a057c07f015d0d16042836f068921fe07f83ce90fb11c41c5852890df159c3df47058e0a0fda3d4c2290f5121ae15e886e90d308a404080b090cf0cb41948053054a1e5c0ed4863822e1cf2430c2a70935216e08a83fc90b3127421147c581f21f1242bc44d084121561ab874b8e96142a428c56502ad20ae27e88278e0a142a0f9c82703e512ee28585b50e4a07da0b9c1c70fc612ec0b945a5821e102a2cac57d03e1153e2d68594842b085402a80e70a9e20aa27dc2a70b490fc621584fb07e11f3e0a3820487330e641964685822a1a12399c1c90e651e263e78788909b03ec425c1c1054516fe2df81f48b4b01642d2484980e21de2422c76b0819203e131880e908704ac42147ad88b61eb23f4c1c50fd11ebe00a807a8b4b13b410b81150b4a136426b87af03ad169627681150b4920e63eb8829883220462d6857a90170ca419680170571201e1cf830107d5200e1c983bf07c91ffe19782ef06591f9e02a824109ca07522d4c227079e07f40ff81490fdd0c161e782a0837f06fc18285a88fab154c3df47d3837a099414f433d8842128c19e47d1837a097c15147cb88f2181a0f3c26103cd0cf619e8534863b0fd426b831c871b097c3e5435386a615621aec35d07191f36243847b05cd1f2e14e82a303761ed23e3c4d7082d1e161e18784847b08f4121865e8f4f07343eb47a586d21ab23d1c28303fd1e6e0fa85d68f2316f42ab80988c1b18342de478586e20f923c1c2630fa11c1e151870705391dee1e183e68eb70f0c396828b0a691d660d581130892055239dc75f0fbe1b8a39ac4f70f991cc614387e28e3f08840f2471d8442079a097c12f03c51c2e13386ea8e0f0a043f147038556218237ac2ab089e10122d2c3fb0b4e16943ab855503ae136c40246eb85460a7414085c6876304441d846df8b5a15ba342c3ed08620fda306c56702b1181e08983f68c0b013c04745cb87da105a246c267091a14a22e4c4f100b2075206cc47501b1047e08f81e48b871b5c221863c817b09dc05e434783920d1c0ea85bf8dfe15da2d8c5b10eb217f22d8c35706d218022cfc59f0c060da4358459f86ce0d942fe459b85ea0bc4198401b803601322c2c47f05cd15fe271859e8a07140c2bf45678b0a159a2c0c5c30b01162e2cd858a8b5b16c42d645b98452215a146c4f10519167e1a8877a8b2f139c2a8459186b61bd22bfc3530f99036627680d88ae70e7c3d2456d89d6212a2b5c4eb0e6113f621687d489bb138c401449b89c61e12241c1cd09f911be1128790881f13843cd43f385060a821f8c49b0e710ece01183ce835f0f0c1f2417d8b761c5c1fe417b8896142a0a9c1bf035e010205fc49509060b9a04dc1530136174a05ac02308d602cc17b800f0071029e0e081b1053a03b4020409b81360e2c27580b50bb6029c0de81b7017e063c0be87030a861824321817b06c6016417782f510b20a34285842908861014371431186a20d8c3004257811607fa0bec0a7037a146441740bf814e06b40de81bb044e010404087ab105d02f611382550539029e2908319076602f405380bf04ae0f4c188817d0a6a0e141da82f505ee1cfc0d1819f03fa0a5c0c8417d8a6e183410d817c862308940fe81410e7d095e2908319017a029c05f87030a860ecc1c584eb0542081c112817d070a0ed4175831104ae1a543048643039601640ea8859051a15c4285859b0896165c35b831f0e760c5c36842578a420c641da82eb07660e2c438842904ad0c461a5835106c60fa41e1860084af1c0c275825700b22164285828d8b7a16dc2c285c30ae6164441381d484af1c0c27585ef0bf221ac02d825682fb1c0c29b852106320ecc1e6838b09d6183441786990c8e0a341b1805903960c4442c84dd0dcd02fe1d98255053e0e1439f83b502fa0bd417b8190814f148418c83b3071609dc3818277050613ac29b882f0c1a) (ReplayFast.packedGroup 6 0xddc2a181b885bf0e7c35e42b5867e0f8417f82c081d30f941f587bd078e14b418182bf01d2109a10ac4d309aa0ad2074c149008102660328009013203a427a84f709f2143434186e90da60a0c1e185170a6a145425682e70e7e085c10a8444842f0dac2b940e98012019404c84f309a6134426a84cb0eea1bc437384f7022a110c36a80e90d92201402c836310120af41b881d7054a15c42b788a50aaa1c5c377831f08ea0fdc1c582170cb503a61d0836b0b49026626984d509ea13dc27c809901d201641b1850d0a32145428b86830dd21b4c34b82e705060f0c29a84ad0e7e08143bd838b074e211c1208628840b0c0c17682e900821014045841b040903a627b850d0a2a145c36386d300eb0b9c1e0836b073e0ca2032c4d309aa019402c836300ea03a42a28621056b0e441278846842f11c40fbc2670a5103a604c80e90a1a1b72074c09900ea01941b1805909a6135428685190c521a5c1c78241108d01d603280e90a4201d415a82170a8a1b5a03ac06501d207dc1b1805909ea0ad428c85150a2e151436c86b10d1e112c2b585710a86162c36d807511590ad607481f709ee13d415a86d90d960b7c1db42b58a8a03a20fbc4f30fb903a603284f70012026415a81f706ba14342c480e90da50d7615a806506c6016400484d309a2135426586dd0dae170c134811506b907de1b1805909ea073c26984d109aa132c37486e103ee09a4282835d83ae15c42b785550e2e0c7c43e83f6856b0264032836309ee13d428685170dba1ba436982b50d72112c2a486ed089a0d7215ac6dd01d30b7c24a409989e6229c37840659146143403286bf0a8a1b1a032c0650a8a178a032c8a30a1a019428c86dd0d2e18a41b380e880cb228c28684f502420194451851909f213dc004809309a2135426582b50a8a1b2c33d86d70b861a3c14181150486074c2b8856f0aba1c5c21085a10db6194416f87d30b3e02621cdc44b08861aca15ac8a30a1a17aa032c8a30a1a13d4032812188e61ba2032c8a30a2a145c1e085190a1a13e427b8009099601942a286cb0cf61a3c14182430a861b6c22682b5081610141978329021e11c4029838b0aa101d624382e680cb0f0405d86dd0d2e0b9c1cd83670662014c03a8065000e048432c8755056d11ce2a286d881d30904074442189a2132c2394009801218d42a380090813228c28686448013141c27c84f709ea1a8445181cf09aa132c00486a50d3e19cc204869d00b21434354809b0a861a9c25185190eb61a1c072823d1041102627b869f078613e433984f50d4a0dac28686a90a861a9c25185350a2a145c14582e706060e7c1f040098a8e002210ac37108110026004854b0632228c10a84210a1a1112210c4f50842143437486b9089a112c28b835d86ba1f3445644218a1a1bb210ac8a30a9613d410a88a70dd21bb416fc453057a108210ac4f70a1a1b4a004c5470a9613e427b84f50d42228c04981cf0996002416f850d0d8e1b4c35c86e506d6112c08a82150a2a0e6c2d242df89ee13d428686c70dd21b4c1bb886a801300240dc83c30a1a1b1c34186e90dda0dac22684a3068614d40fc842283730afc36788570da100260dc83710f32002416f86ec8f3322ac36142df86e20e8437941b98d7a1b441bb8009855a0c1c22c82df05aa06e416183c30f320cbc1a18009009e01e20dcc43b0372002c3f848ad8946113426082fd058922ae35e86c5057a215a350c8a711561aa42a286a09157229c2a685470db90abe157832a8493092411d827b0d2d112622584490d6d22a62a686d8914f143445142a985520b9a451c4f30bd9210626984d50dca1b1c2c986b8888b191422286b8900b201435d44458dca111436340e989aa132c07448058c8e1b9c22286c886c30d84451479987461632239c11508e60fda3a9c6310d0219f433b8059087d1c6e42086f08b270d842c985c8801b003415c402188a200822c9c7531145005e1948017065900863ed80210b25169626884d509960ca41968053054a1e622c6c36d0de50d7602c84d309aa132c1ae443f89a213542658115087e11cc38d81d68b13085c372435d8b1a16243ab87110b49085e08a821709a613542658059088a075c35c86b10ae215541ae46078dc6201435b447589a2132c23a843f0c0d2296229830705a9201622286c487371b1c1cd86288b4b20140eb82a50b49228e15388049143084c412483f841a184a04cc0e5013103a6074883e910b01fc10047af847214a2327c2630e3e1ebc38e417d86be0a9c0be850a8413082432744fd89fa15ba439c20910e520e608a87190d0920b633384430c5d1f3e2da86698e4a07ba0fbc6e1022a19a20f7c1f709aa07ba051c147000a1f3c0fe80a3011d209e31c84430d811fc6022802a83e3136426881f087e31c9c1f8421d843a086432f47eb87ce178a24ac5490dd90ac62a586ec8243048424a82b0863f016418f47e7898e0bb426144fd8e2e13f223dc47b093e1312398c2a30e620a723eac479063b0a9c18e456d88f6101a2a8c4eb0aa215b20cdc2a3053a066c02287f08f9713841f688270c0d1cd611381fe8b0b1f542bd40db891e1612063c0db018d1c16118802301551a1627786848e070824381459989de16622a7c21b0a9d0c76274831c87f713fc1fd433d8a0220e2123c4cf0e09029e11280a6842b)) (q (ReplayFast.packedGroup 6 0xeda0dcc34d03710fce2778866812b089404a417d89c205f206ec4310f95029e06e80a687cf13bc41c434780120d1a1e4c0090e790ede2188738837313c40dc432189fe0c821d5c4ff07550e3e07f870486870f341a1428b85e60a2a1c0c1c90b910d86238868486bb117c3f4889100810d5601180b2869300540034321885e0c820cfc7f7000d056e225815a8307067c0c1434386ce194c2ff4341800e01bc09981e28673017c0f443238e4a120a18fc42d0e710c0e1fc84cd07f90bb6277885a85bf0064003412f80de04ba165c08306810ae621b84188517004c15c427b91320064197425787f61b9a0cec35509ca06e40ce858e849311443ed87a88487138c2728662847b0fb421885a084770ab422c82d481ef1c9c19c40eb89be13843724069803a01a407b80eb0155085626f84e50cd903de01180f7015508163d881fa83730e3c02d8558833b04f428d41738a6e17aa074c3c9069103562a285ea814f00ec06a80ab0117002c0174009801213d42f34009914613dc00480e90372229c0b98283033a089c08182a1014e022c0d7c8750da50676300860b0786150c0ce853482e7229c07488a303720a3c27c80090c5a17dc3418373020606bc04d8677100605ca045c08506e6022a0dcc4f9114e06e433d85450d0506e627b88a7040a00240dc80e911460a0c0428734840b1b2c2a286d28373180c2a2860a81d3002407482150d420dcc2e6419d89461822074c4f901d21a842eb88a308ee0852074c0090b99029e3f180810f5502660a18882812b050c4418176811b02b4059808310c9022e0ff8531068501d6249840c805b0a2c2dc40218452050c10040098436002404c809509ea13e4010802d037219fc112823c805b025404c802109f2002426984d5033a03a411d8675005a022c34180750cee17242b8855506c219f43e4887a80eb13e4004809500420264049819d01d2022c341802d047619d426a84cb040a01d430a867d00aa11042a181d50d0202340e1845508e2195a045c50d004100b6074850d0d06090c126824f0ce2192430a827d036e1bea010c4f7012a026400484f3012619543ba86d50286222c01086c906d6229c37885430dde115442c81710e7e00b440383bd05cd00b6445845502e21cfc11281430686022c20f86f70f8e00b402383e8804313cc00480950caa08943ba814311361a6404984f70daa222c05380210dce1aec26984d50b25029e11c8241014e18aa010c225028602244458020847b0a2412b873f03820fca11dc37110d508161b580fd074606ba046c3c306d60d0c26884cb0ade1c2438b85c507ea1494152838b065606bc02780f5011901d628a8074812b025427a86a5040a151c3744205812a14343ba4095812a195427c86730a1a151c3414095840a002426984d50286229c11d84f7012a08f434e869f0d5217242b887810aaa1a6c1b086a304921d9211ec009028609ec004823d0f021d942a38840856b0d8c3d2427b8a8e09ea158c3690bb909ee25182b081cf0c8c21340958476229c1028009012a1aa4073824989461d3a073c143084611543a74095801208f4445854701320f0c1b584d509961ae41b4824903aa15c42ae809501ca039c31483a307c909261b5805300aa1da4314423d89ee151c36940758a2e01d211dc8a709e61aac2a386f0840b13cc11d82050e3508ee27982050a421aac11d827b0d31085e36382430d1508160e7850d0a320924354823d0d0d048613480a68133228c04c84f50a1a04820dcc4f509ee1b3a04cc0991146002427c81b901d219ea0dcc54509f2228c0dc8009114603a404c41b98a1a1a0a0cec62d01d3050c141822503f902662ed84f50f6e22a427c80990a9a19ea04cc009114611542518143084501661e0840a801313cc00480590c8e13d427b84f90c8218ec318828301320f0c29a850d09461dc4322409980b218f42a28059081101962a785d880b3002414780650132228c02c84f9013603a41418677072605ce28a872e81d30a3c04d84f50a2e08541e185350a2a1cbc0dc86c280b3002403288a301d2026402c8283050a13e431683c30e7e1ed41f2872d06d61d4a02cc00900ca228c04c84f5033a05cc02c86c30a860ad20b9c00900ca026407488a309ea06740b983c30a6a146410b843f056a1b0c1b18204856b019400488a3013203a40ce8173078614d425684a30c0e1cfc3c242178dc2128c2a186e282e713dc36686bd00b205ca0cec517042a0f0c29a8515033a0b9a10ac4f70bc105ce27b851709ea1b3c28a82e70886045426884d5099610fc0eb86d10ade128c180871705960fdc0b98236833b0f0c1b58217056a12b439f40e981320194004828f114613e428a851701d214c41418287050a18b417380410e7e085c181867701360f9a074c8a30a2e145427a809900ca002414780e9033a026c39786c3078614d40dcc4a30a861b120cec00900ca228c07483c30a6a145c28a851909f213d404c819d00b20d8c10284a3037221ea102c6930eaa15aa0dcc3c30a6a12b439f877b040a0b9a0cec1b9078614d4361867705ce12b4102819c83730dac1e0832881d3228c28b851509ee02640328009051e0b9c074809b05bd03a604c84f71146145c28a82e709ea1b3c316800900ca024c0dc86bd00b20d8c10a861f01fa03a41c085430a3a1b420dcc3c10652) (q (ReplayFast.packedGroup 6 0x143c28883c10b221214206864f0f12043c287851107821a6421485130472099c29384330662205c1a5809f002a04d408482010d4310bc33fc2c70791193e287851107821a642c884590852144c2fc87130bfa193c26a842a8b23143c28883c10d3210a42898465005619fc3dd85f90e261fb43278591085519fe287851107821a64232867f06f6149c37946998a221a4e287868f8ebe101233fc50f0e26193e288850f0ebe14a20efc71d03be068432745a58a22143c17383a90bbd03c607885a48cf703d40204673861204141f44669878e14d232cc2bd06e20b5232bc3e9078e1f8a32ac1030159194e01287b48ca30c1c039822d020602b41f580df07261f8c438443b86ee10ea025c3e500960f82324c3a50a5103861ca83d301c20f2a323c3070991035e1f083eb01ae0414320c0410fc61294263463d86fa18a608183ea8bcf083c3a3432582220c921c4c4e7071113f611884fc876708c41d940f1844e03c2015c3770055178e27f83348b2713fc2c942ad80760ab22cbc45f0bcd0d5611883548a9b03fc2cb4313844e0c4a1c0c2250a99082e1058380879b0ddc3f2407186f601c210ac52104290dfe1e6837e862b0f3418a430f879a0c3a1f4c3e90bc50f8e1f185e287cb0f942f143e187c2178a1f5c3eb0bc5040608085e2820b04142f140ef81de178a079c0f30bc503d607a85e2877b0ef42f14397872e178a1cac3950bc50e4e1c985e28207040c2f143d787ae178a1b5c36b0bc50dce1b985e286e30dc42f1437d86fa178a1eac3d50bc50f6e1ed85e287bf0f7c2f1430d861a178a1ecc3d90bc50c2618485e2860f0c1c2f143d387a6178a1e8c3d10bc50f161e285e2878f0f1c2f143bf877e178a1e1c3c30bc50c0618085e2873f0e7c2f143a7874e178a1d2c3a50bc50bfe17f85e287470e8c2f1437986f2178a1d0c3a10bc503f607e85e286ef0ddc2f1449d893a1fd22afc4910abd188638186df0699187e20c881103e9179e0e185e689d30da4400427584ea13a2305c005000601e227ec74502821ff43c943b3876613f2303c22103d1180e0a581fc86ab03fc1aa452d84a614b222bc4110a6a1d1425c82a08447088c1c783cf03fd025622b8029012913ae126847909d5179e118883c8b130e443ea443b8876019c44f40e181c20a72078c58901e21f8a1fbc22307ed130e271877d0a1500ae389802a88fb11540e1847d093a130a2dcc3cf0b7117163a280b08b87124408e840c8b5314ec0c94197839609040e940d1832e03422c4c5a510fe0a6a1d9c3b30b111696113870681ef08a42c440d3827a03da024c29d0332034c02445a380de167e44380068b2f07042354595845a207a2c9c357100105f6108811302f9162e27183630a15134611f84d0887b112c266436d86da0cfa074c43d010a0dcc074402788be0c2c0134411894e0a1429a41a588220692233c41108cd039e07385e6887710ec2f343b7876e179a2c4c8130bcd109621285e6849309242f340998132179a2b9c4110ee9025604a85e6804300842f340a38146179a2b5c5a90bcd157e37a85e68a07104435a41a1882206820a4c1490bcd051e0a385e6857b0af42f344a5894a179a256c4ad0bcd12a625485e6893b12742f341438286179a22ac4550bcd114622885e688af115c2f344638822118a227c44f0bcd114e22985e6829710440a544b1882212c20a6c4110299109e21385e6895f104425744a38946179a161c411058512d620884b488c3104423042c188220b0227ec6f70bcd113622685e688cb104423244eb83920834281811709f90dd60e1845b099106de14f829d036e08ca193c35f0e6509e611882590a5a0a740e08278864b11e4275859710621d0a0d2c1a509690c4e014808506261e4c3a24127864a0c9c0594075824e01d2052c745014a1e4a189c3750625157614e82a3038e09e22acc2690f8913460e5811709a1119e185803d08be131c23384308aa3007444a43ad875a1214134852889a71384221836681b3134c06c454d8546225c14e454b8f261d1405541e780d608b40f343898b82149205cc3890171004e00982f30575141e2738507047914b6151829b01fe09e228dc88d111d141e23c85a283b70eac39481da8a0b13942708666826f002427b866481cf04dc08480e68a0713bc3a045018886142a0acc43902b113c62be81f4899713bc3cb81d884b7043c12d84ca89d307342ca442b8be208e413382630be617d40e58111085513561a5835f086617fa215c18f07910fc621583f10b390d9e1b3850a89a71e5443044d18882133610d836907910cee19d88790a15132e351864b022618d221dc7610875023e069808e892b04ac22d8178892704240fe4477844207f20f7c27103dd11d62be879a88e70d642f044458a161cac4504387870e0f2a21fc7630a150d4e02b84e906a510c618587fa885f07240e5867085b31dac39d847d0dc5009e01382d888471c8c17344218abe07aa20dc24707910ff61fe840b8a7e064a204c629074e1b721fec5470bd50fe628685190d2d0b6e2b4813d0a05054e0a984c4855b1fa415642af8a3217b2156c0270099011e334856880570aa4194400b855a0b6c16a80470056002c3d04017802e1d9a038c071055d0fde037813303d10ede0a182290fb2039a15cc501057105f6220817c81bb13d406e434d8a02) (ReplayFast.packedGroup 6 0x409a82df00220bec29e853b0602190a000c001000a04d2086c09f0f7603a4387810d05562132086c131021a1752098c70f08b6070c4118404821b09a411c8035021e00ac0c98513021a04c4356861b0cea1a2402d820d0f3a0c8c2b441318262111c2f441318a761b141938680821b064c01a812d023a001c11c870f021e144c11285a90d6e1a540e58131086a133429e810d0c12040c20285b900460bcc17481c1009904c6212814301120afa086c161040201fc11f40e98e1e03463278648813f027c01a812b0ba1027e0c984f3021a03a4068842904c600d40918133021e144c04f8007110e17e410f853b0b161a542de886f0899027e074819309e603442148263006a04c40918133021e027c00388870be6087c428858a813f03a4086835f09c6064c27980d10852098c01a810f02fe06ac3b08887013e087c0ad85650b15027e214809f0bed06ae074819309e6034421481ab043e18342c541ab84c61c740c980d1006a048c0d5853b03ad05fe1af84e3032613cc2148263006a06a40bf85530b76142c1038211043e14f40ea829b054604141e741d78b4618220d5c263006a04ac387802b089a06ac29441d583ae17da0d5c2630a1e03c41ce81de82ff06ac131803502fe07540ebc8870ec107562148263006a04ac387802b03aa1eec30485f7089a0ebc0ef41d5806a043c0d0c21f02ad05fe214810f0422055a086c0e901a200d40958193021a18dc22c816b8a76190a086c4e30852098c01a8123026604ac387802b032614442878513021a113422c8529000e1a241738887075e0e940ef8343013e19d2086c1230266167c2718429025614ec3b086b70c121a542278363013e043434040e981a200ac0c980e90d5a11640a3c53b0d89043611081a10e3903a601a812b005618e413181330246001c44385ff043e144c345850f0a220b9c387810f032614ec362844d075e077c33b858500f10346131870f0a22143c20280d105cd01d6131871e806b01d401a85d4813f13cc108881500f308442414035806a08e40b587ba806b144428782e7013e01e4086803505f2124420682e905de086c15582070566101c0c980e9031e1eb411f410d813e08340c982c70f5a14ec34040e98a1a1444287851303aa075c01e803b01fe05fc0868201083a03a41c3853d0fd504360eb80ff007601fc00381470219075e1e781fd03fe020403f8041028a001a0eac54d0b71027e24884070852103417782e905560a9401a802b00ea090c0c984f30a26027c0eb81d50dfe14f42db850b06960ad41f5810309aa17f20ebc4db03961a2c344835f0985027e24880350056144c04f81cb075e033204fc491081a0ba417c80350056064c28981d70f5a0ebc066809f0a9a16e40f283230b6a14ec083805b0d89075e03c8491081a0acc1558407006a00ac03a824303261434288850f0a2605ac13481d7013f20340838701013d075e0eb853d0205075e066805308520bbc17484f303ae079419185b50a1614f41a583ea83cb185402d867683af089c0eb8081010a01fc1c380070fd60dfc0598147005e043401e817e828f051c0fc84650fc60a820ebc22703fe08040568281083a03a41c3837f0fd505ae248840d01a30bbc29440cd8d16016c30b409f8c3a17242f740798922103417781f7006b00ac03a8243032613cc288850f0a2601e420582e70c6a197c34e868709220be410e81cb081a0aac177869b06be05ec2de8757056e192c3d781d500a6016c30c826d0fe600d406680d1019d01e63d68193081601e203ac07503d6098c027c04f032501e629d86a680eb064c3dd8491081a0bbc03a81dd0a5101d60f28263009d00ae288850f0782211403a83ff0f760ea42948193009e143c28883c10f760ea419881e10056064c134860a80eb143c28883c10d1d00ae287851107821a4c2878511078200ac3af840c8057116c228812d023a05840b5812b00561e1c04f402b8a1e1c4c28685730a1e14441e0819308660cc41a5802b0a7619aa015c10f032600ac027c53f0bb500ae27280530852144c01580750176086c03c850b009e16f41008757085e075a03ac0750a1e14441e0870f081a04b408e807508b6064c3c3809f047f14ec304409f8a1e14441e08779066101d6352802b8a1e14441e08845005609a4287851107821c4c34c83ff0a5100ae0e7802b013e064c2a085a48057143c28883c10e260cc42898075075a1eec30886170922170c11f81cb081a10140878015085200ac0038061099a17ba1d6c50f0a220f0438983310b96211204fc50f0a220f04389833107de1cec2068405002a027c22d811d0f16189a04fc09f012617a41d68484813f143c28883c107de1cec20287130662073c04f844d0c1201b431346a5839e064c05d860b8a7a16961d085a506f210ca2d2c50f0a220f041d0833105ce182c248840d0a5200541338134890b143c28883c10632073c242840d0b4a0cc424680150c1604d2015c50f0a220f040158713066100ae28785110782073c35580bb0e1e10340c98015005601e43588093023a027c226844f0d4900ae287851107821aac387840d021e144c214806105ce0ea4219834b00561a242fe81cb0482086c1e446b18a1e14441e0870f06921032355c1930056186c1d686a58a761ada015c5110a1e00ac327c53d032516461808628813f))))) (q (q (q (ReplayFast.packedGroup 6 0x1b14360866307e21932028c00f02c205a4010822900be014405a812d002a0044230885f0d9214f4081822301660f3c0eb846a816b003c0b08169004208a40038119023a1f64230885f0d9214f429b810304461b1c1e78121061a050c2a64051845201fc044879303f61e8c3a286c9016214f4028814680bf017c07380c1045214f41bc80d900da02d400340f78206088c0ef83ce816b040c0078169004208a408c811d08c2088c1e7830d016a0faa073c5dd001e08a400a80d900420b041b2800f025a217c00a83450a7a1b5407380a504f5039e010800f002205a421484f504520a841e7801b05fa0b14069858681b3040c1bc80b2818301fc030807481331e4c2e240758452152a028c3cf0382003c3c987450452008c05580150366075c235818b0182050a011c00f0452057c01183cf03f5003e02f800f00a201d429d86d080eb017c04c80d9045201d4058853d06e5017e42f85ec801f217c2f6853d0452217c04c838101ce04fc06c8075016202ac02881c305420f3c1b981d7106a11ac00781250a6e00e413386d280a3026406c822900ea02ac029838110be008402f802903fe0a440bc80f701fe014435d86ef064220da028c05101ee08a404c80d900be00a40b1816f0d6d058e02880ff00ea08a404c83810042217c06c80ab0162017c01481ff05220f3c199805303ae11ac0078163024a0c8401c82670a6e1ae20b1c16300a3026411480e701b201d4055813f028201420b7c0210452036404c8075015603fc029832101ee17a40b1c075045202641c0885f01b202ac058805f03fe0a440bc83cf0666075c22d853708d61b94007870b028700e4092c2f7072903fe03a822901320364058805f06f2177a07bc85f019314ec2f6407581ce0264114802302c60c12014c02906fa02c202fc02109fe0364073813f01320e0442f8229019203dc01480b101560d2c1bd80ff0542070c37783ff0d8a0c5c29c86ed106a01d413c86270cd61a5402f81b881ff0f3c1488467081503de19980d9013208a407b80ff079e008c1bf80b081ff0364073809904521204150820502c60dfc43440f781ee0366073814101b103de073813f013208a407b82a1079e21241c740f782c6212405540e781320e041148407083e0a4410140d9810207e424080408193217c25b840a813309b427e409584520a84434841e80d31d1411483550fde02b202fc1cb0b1e09243a6405180d220ca010c22902860264010805102dd00860108051804615aa010c02100be1be2010c56b007a008404c83b3028608a407b87d90506014408c80e708da12ca028c14304521f6407b8283040201fc2b580ff007a00840878099076605d404a8007002a0044092801b01660edc25982e305ca0c3c028837907b603242f484110a7618ac33786bb0daa1b2432d805b01b1109637785370dd9107629d882f0de1104629d86e68817152429e86ee880f08a40b784fd080b008c18243ff89be138427286ed0dc6203c335419186d606421efc10101e601021eec10106120fa21dac30907d50eb6088844b07910ea61bb839d860e0faa1cac2e10602206c3f5433586fa0f72146c307098109b60d8874484bb1dbc2fd822b0be1092609e83bb09ae0cd2117c25d04c61a1a111c103054106ce11281c304da0a6a0bac2250286226a097c7450165047e3bf812f023e001a0a6c055049e00241c88363051a162a00ec12b045e000c00e855107ee05d40d9814c80bf017c03f82228043008403f824886b70c041734343886a1c842c94341845a22243bf8340864f101417484c086471e4428542bd86e20af217dc38b0fd50be63f182910cd10bce07a83c507d10af618383c30ce6104433d83e88567192417342ab87ca0bac1f4426d879e04141c0426984560a6c14e80f5083d090e17783b483230f0c19f41838306064211fc0430545087628585b503ef1c94393874883cb03d4082804083bf0c341f441d7861a0f7c18241d588be191a0e9c3590d7906ae1ca817f874a0b9a0bdc49d072a0b9a0b5c073045a02b20adc1c9022a093c2df81d2826b01cc116827b03d104c618380e8820f0c1c2298371057a03a432c83eb05ba15d427d40e9820a03d432040598ada0162068c5370bd9027e1cf803587260b9a015c04f0003144428782e70e1e034404f802b048600d400040cd8212052a01ac50f0a220b9c2ea819309e609a42938239006a043c01585130432033437f85b70a7603a4098810708921adc1af850a820f09a410c8513005600d40878239019a1bfc2db81070a4e064c279853b01d204c402d85710aaa04d40bd815b03961a220adc02b0a4e04d411c870f006a043c0c983c9085214f42028301054a132424d82990fc61abc1e287ea826b0d2c15a835f06b616442fe413184321a2c35686c5039610f40bd85ff06960d942c8410d86020faa074c1930a7600ac2af851d086e03a436240cd83a607440e580cc81d313cc29d850b0b1614f41a5860905fe18a2000c02b013e090c0c987bb01d20434000851d02d5000601a82670c5e144c31981cb021e08e4015863904d2183c02d81d90ad204f439285270e1e064c00081310c620b1c2414131806a042431b870f026210a422384050c860ba426482950522124a098c02b0c7218dc1af85130c66072c0048239006a043c26683c90856081c3ec84aa8003) (ReplayFast.packedGroup 6 0x2c21b821109f2050c0a3815f8a261a320a3c85506a21a6c2ca85de81c303440058437042213e401580e08287199442a866081c314ac366866710aa1acc1be83070a7e1ddc35183eb07d2098c11680e081e70c1c1be83a100e60ea41f0839901e60f2a064c437042213843ae85af0afa00ac24180c8828310dc10884f906a21d2a09dc4e107da01f409ac3510bbd046e21b821109f204d40e484f081a314f42a28437042213e420c85af0afa07d42f681cd07f1032608d8690807307243cd400b886e084427c81ed0b9a00e4005813b06ce133c3ae84750b5d00e621b821109f20d640a187490eba2052005c0390b9a10dc108814f09f2032426f8543027603442c585470a16002c15a86c50d7a0af434e400b80160b0416181410b19002e1a581910b62002c36841358b5e1062064c5eb005600e2044c211086e13e410e4075886e084427c85610aa61c9c2dd875d0a1500e62e68437042213e409a85b50b16177c108843709f204d42da80750b9a03240a3858b01120da41ac815d0b3a15a401c85b1079a1b4a01cc34d0b5e15f421b821107da00e4376815f07260e7c17385150de2120c20b869682bf0da435c830709c20d2c1d483e107860f141de86f10a7e1aa40f287e306520a9415483f5094208da01cc3ed09c210dc1d0803901320a94029840f07ea166408984710baa174c135852882bb1b9436083cd0d65056e10881f6811310dc10884f90a1603ac3ae85af0a2602242ec4147886e084427c813b06ce134c075853d0a1a1b9a064c4f9028e0d342d7857d0192179c1fc41478b521b920a1c7270b6a16bc2be84f906b207d4267850a80eb01d42e64141873e1bf203ac4df0a8614dc2a38545028201d42d7857d01a2084427c81f5039a14642ec4141886e084427c84d907da1b8c37386a30ab6142c27483590d660af4366400b88b2002a09fc50b00fa16d426c884e827716d409ac727057101f6108807c82630f3c14d412f8a1e06aa074c30708a603a2090c499024104b62268487064d04a60df85d2824f0d2c1f583a90602202a092c4890ba5048627a831e81cf0c1c073411d86e604d208dc5130dc904661d2817a8217098c1a04109860e18f207fc1bb009a0a5c0c140f985ce0e9420440f7860e195a073c3df07d1034e0de85d2818b09542e940c3847a174a060c36b067d02d628485d48163159c03440af86fa040c05940a5845a01cc012812e8143139427c815a813b0e8409883a881330dac1964095860e0fa2044c275032502160b2856880fb13e421b843f00eb13e421b841480d3112c0d0405f853a017c14d404980920a6a02fc0f50fc50146272800906620ca4029834b103100e61b58328805b0c1c1bb843b058608ea014c3790ca9008e25381e500361ed429981de80430c2c156401b803619ec150401b820a0a8200ac02700320d72008c5b509ea034a007c2290022008c007816701421012008c00f0452006c0088085011201d43cf83488023003c008809900fe00e41a480390022026403f800f0b06004411480b301f200e40148015013201fc00d8021001e043c028859710be001c094802c80a3005442f840a8073005400880210586006c1148051083e05dc0148319001e000c085811d0072117c02f806906aa09fc14481a7095e0b8c15d831505ad017e00d822900a2107c0bb803908be00540088099013a017a01cc01b0452014420f800f023a008442f811b00520054008809900fe043c01c80b301f200b6016853d0da900b6016853d04ad00b633086bb005a186a01cc11b023a0c64087807d0a8a156437286b907f61b4a00ac011003608a4028841f02ee003c0108103002a047401c846110be03dc11183cb07060f3c18683ea807308a40078011020602cc04c807f00520c6400a811b00fa08a408180b3012a0e041e780c30769005600780110452040c05980150ff20262008c01b045200e444280108073029400d822900a2107c0148319001e000c08c80af0b2e217c1bf822303ae06cc1e7846b024a00e406283870fd502be007811d014a006c1148051083e05dc010846106fa017e150828308150046052801b0452014420f817700520c64010800f000e0c14096801105a60dfc18684608037003c114814102ba1d1402f81f905410046008801a80bf05043a2805f070101c614185ec80bf003c03a81e100be09dc14183cf002a08a40a08745016205740b0813f00e204ec41a800f03c200ac137407182821d14007815d04521c2c0c5846b00e215140eb882e80e31bc429e853b03ae1bb202fc00f02821d14114815d054100b61dd819c805300a42ef805f08de003c114802d002a01d4040841f008205dc0fc848080bf003c114810906de1eca028c281040500b6060800680530084007822900a20c4c22f8071005202bc01680b500be102a05ac02106260b0c1bd82d702060c241e78094813308a404c405f84520a0c0cf402d845202bc1bd845f001e0b7c166802d08160a0c3fb402d8452040c09383ea805308a4010800f00a20c4c22f845d00e21b142a4810300520df402f8081059a004c15d854d05c20bbc01683cb07c5017e1148021001e0144189845f08ba01c4161810300520df403f82d70df2001c1848119005a017c36440718586006400a80710d8a1524081833480e30dec03880d906aa0b5c175831480bf)) (q (ReplayFast.packedGroup 6 0x940d5852904b21762012c025022203dc10381cb07920d2c07b87e1035614a414b810d05cd03de01287e10a1a17b4279852105ce0e941808649075e00ac11c825904c6173c28280f70b9a087c0aa80650dfe16dc285858b06960da4086815d03ca0a4c14c84c5093212940d1862103fa175a0aac2630ba903de1d2802b01c20c042868103021a1fac1a5837307960e5406f87350baa053c07b86a0804b1f8401282630565009601285d481e30554111402585ce0e9401585050fc20ebc2e7864904b208e4070830102ca18fc319886d039600941a5867f0792063c08483790c72016c0784025874a00ac31f80e1021a040c2e684d1004a18dc1e6863882cb0384015850d0bda070c0ea84c9098a11540d284b5007e05940b382310445059e27985cd00ca1bfc2db850b09d20d2c15a86b307da045c1f94165840e086c0b085cc82c710b427a84e1105501de03b85ce82c31f8c11140f1801e03c431b823908820a9c27781d9099615c426b85551139057e277800904321402056c19b015901b603685ce80eb01d42e7415b8746173a07ec0fd0b9d055e2ec8115032d055614782310ede18ba052c4e5056d00f601e80a482a711e41288388828f0b6c10541438386116c1128171003505060e485d680fb01f4173413f8872104a002c0050c05005601d8431004e0054449413b89f2084c222413985e20bd4194413582160ce207fc0ff0ba504be0a985d2823f1bac2e9411b836e174a085c1850271036e06d85d2817f02fc2e940f7830a0ec2079c5c70ba5038624685d2817b02f42e940318062174a068c1ad0ba503260c685d2818f061424b4037830a00da019c0330ba5030e0c28180813306542e94089830a09ba042c47f0ba501f624785d280f306ec2e9407584ca174a017c25f0ba500b602a824f010a1c52012c0090436153c380858a801710dc10884f9005a00941fc8437042213e40168547001500b60e6861e803f09140e687d70aee15ec2c085c10aa608d42928189030e0552005c0d1003e00941e1800b06e600b408183e910ba0f92016c0250a321a1a012c025005a17b429f85370d0e144c354402d839a0844012802d086e0cf2016c2730f81009621b84f91052009400f80d100160844016802f00ea1074015841080eb1b8c0858424805f08b40818373029e00bc03a81c70fc6020c28d4075845a07bc111402f845a040c1b9830702120fa417983bd0fc6088c438852d04e211643d38690805b002c012822d01a2040c00f837304220fbc1a685af0ace00b40178073023a0264059832f07420b2416884250ca20db2017c211001600941a685af0ace00b427083ed00fa08b40688103051e177c1af802f0d6e1aec29b80790d7208bc2ae8688805f08440058025069a16bc2b3802d045a0344081801f06e6079c0178425060e04241f482f307061c343f1852d0a3d00be01280d10326144c131850f0a2201e4173869509161922016c22d096e1d6420e85d304c6047a012c11b0ba9008e17582e6803f007c29d8023032617aa011c543003f03240708023003e009427c8211086e002c0a785470d46197c09d834d00e616bc2be85670e8e1a1c12d8156804b17a401180c9004a13e4108843709be21542ee4025804a008c06480d1005a177c26f8140804b03842ea401f8046038406484df01a2002c21b821109f2040c06183ef025e007c0a1877306fa0c1c08483e9070621c429b80f70cdd007e06880c901c2008c061812f09f2084421b84df10aa002c116801f06960df403a850b00fa16d426c87250fae09c4111805f01e614dc35d401f8186002c11680d101920384011812f09be1484161814f003e02241a885df00e607a406c8133005e0cbc0e3830d0802100c264401f820608b43e8830708b2042401683e905ba0b541c188710aea007c01282430fc600dc130806b018d04be00580d109f2084421b84df10aa1adc335837d025e1b141a8813e825f01cc44f40c38016034408180e1019204bc33586e3045a0d342d5882f0f1a0e34061412f80160344081802301c2032426f8437042213e409781430cce0df41838109069a0fa41c185ab0a6e1e34337813b047a03dc1cf84230ba504be27c84370192008c20c80d10016040c11687d10ba613e4108843709be21542d587270f1a16d411e850b0a6e17b4359834b06a203dc2ef82a100e6194c06c402381c20324068800b0da2199401186cd069a16ac2a3878d0d3e08f4081822d0fa2174a011c437001603440ad84df042213e42b085b50a16151c29b85ed06961a7c081822d0e62008c3f18291078e115a011c2a100461ed418683e907d6131423d87b881e712e417c40e181920b0c2f081c909be084407085d3049a158a070c0e10bd213e4108843709be21542ee80d1001608441be830704760594068800b0b3a151c29b85ed01e61884291868481e70c1c3518109037a0e4c1cf842281c304d40e484df086e084427c8578819317ac2f4821109f2064c064853f01c203cc241815f09ca10dc42a85130d1103ce2728437042213e42bd85ad069a03cc42a802b0d6503ce01586cc81c3084407080f30af620ea079c5ad00560d3435140e181a2002c09781088193064c29580d10422032407083ed069a01f42d7857d090614fc0a380f30cca0d441e685de81e7051c068800b01e6177c1a8815e828f) (ReplayFast.packedGroup 6 0x1ee12a80fd0bca044c221847903da138402280e306f201ec15283030b4e1d5c06f85d481c7179423c825501b6177c0bc86610a8619ac10d80e7060e1f8c117825681b7110c108847909c207240bd824d0a8605441c585b301de0d2c18d83e507d61b140b7835a815317342f2821104aa00e40cd847903da01142a1866b0fc602841bc837d0bbe05e43304039822607b401c861280bb17ac12a805d005e02bc2f885430c12086c06980a903ca065c06cc1a1043a05bc06d40a981a60a7c0cd80a903a502be0178103045a02ba02ec05d0ba102b61cf810c8143040c0cd80ad03a501762f2805d03da06ec05085d4817306841f28499073e0e4c005819d05cd01460a882e705520e7c028404784e206440cd81d301e60414045804702ad02b61868101028e068a045c0ad0cd5017612a828f01fa01d402e80b904ba022c0ec40b980ea03f405c829f01a6059a05cc0fd0336074c07985430bd202b610d80a9861a04a4042823502de0b9a02ec2550ba201d407e854300ba0a7c044c0d30bd1017603a80fd03da06440cd81d3032e03cc15182330096069c0d585e904360c3404282e6809700c406781b700ba02a405c804a807b040c1138071053a0abc044403b82060de40b5803b007a047404840ab80e60de40a88034814f00bc098409d833e038a036c1f701e601ae0408734806f064404e401986ee0fac195830905fe07ac00c8036801b056c07e837900da089c03d83eb01b20ba4167800c808b069407e806b045a078c0ec80ad053a042c05380450155077e0c380d6823f089c08f40c78272031a01cc0390ad1040608081de84b7055c2ea4249810a09220bec4e102f909660c4819f07a20212073c03f01cd095e1be839c84ab0ff42ed424b8316021403e812e849304a4173420588a60812121c071044a21dc0f241b3844e088a06bc30708a606cc01380d681cf067c073423d8386115410540af8546022e14e819b01e5018e03180ce808b011404540ad82060df405680ae8347068c1f5403d86f600f2041c373078a020c073851a847706143f542378342067c0b042358fd608be01384c48453051c0d0421d853e0f64262421b8932002c0c3420f842613e41ac85788417061c102c7e7004104c60388048823f047c07680fb01e604c2101c29b053a03440f240cb820a212a031c0fd00c61fac05c80ca840302d419d41fb82060fa20d8c41f0362067c0d08151096107e61b9819f0595071e0e382a083ef01c415041f5801220720d1c02707d213141c181a3030907ce0d0819f0fc506fe0f28197037d03060a380c0837f0f4c0df81e4814713d428585b50b6e1c9438881f3014504ee0e6813a83df0ad41af85fc83cf08b411140eb81d616c4285402785ea11a401341d981fa069415141d38336065c02040b388be0c1c3b640ab816602ac1b98090838b1a0c106866c838301c4150801b07a606fe0c581a0837b0f7c0ef8040804f0e141734021830200560a882e6802700540138297002600820ddc2c70ba906e629e8000836f00c406541b388a60a320d6c3910afd03be08a871905d901ee036815b0655000e001807a80970f9402580ef00810216042812e81770ddc1ea84c5017613220bec499030e0fb40be40bb88c6061a044c0bb011101ee05d807a816f02ec05b40cb8196173a077c0ef0b9d06ae1d385ce834f0e5c2e740ed81da173a018c0310b9d03ee07d85ce834b09842e7405d80ba173a031c0630b9d01ae03585ce834714ac1e541a18a6a17b20cfc3c70bd9067625485ec83370a1c2f64197850a17b20cac4ad0bd9064613e85ec831b14c42f6418b894e17b20c4c49f0bd9061e25185ec830b14cc2f641838a5e17b20c0c5170bd9054628a85ec821f05440874015838a00520bfc2510b1104ee1ac813a8287003c0a1417d89fe0d0a0bdc24d064905e627c817c827f13fc09f415789de055a073c37d01cd007622d801c829b086c0a64177841e1efa052c219014905d61be83dc806b0cb43ff803482e300042f440978b7a155c02a809682df0efc2f64049844211dc02481fe82d316d401cc7250bae002401c405380a60d1a087c10f0841059e2a185e8828f0f0c2f6413584c6078a067c0cf0b9d04661168134820f01cc11681e881ef000435c40df849a21ca061c3e105fe0b9a051c6770cf20d4c2fb409d845a094c14e408d814612940a480c3034d013e1b181d280031444000804e804b0f7c1b9808c800300940b38001005605a2000c00102ce009404e83a501be110c22082e701ee18da06fc429023218fc183839a813b059c012809d104e10a428684b702de0b6431f8529073608e4131830701d203dc08381090cce1fac26482e7072a1b342e683b90796037c14a814703fe19f20b7c167004a027441384290a1a110c22087830c6e20b418380e901ee041c08487eb05ce0e5431d85cd07720f2c06f848b0c92132411c829503fe051c318409d885200ac0b4809d073618dc220863e82d310b421b863e82cf009425b802b02ce10d421682d901c21aca0b3c1c3004a10a423e87df06b61322012c50f0049059632e86770cea18c4217835f0759057610c83ac82ab016c10687150e02137207cc65d0afe19e207bc30708a61272070c1c303a900963f0802502fe05542944025804a06ac07040258fc214840128239049603e429440258fc2))) (q (q (ReplayFast.packedGroup 6 0xd41a5802307d100be0068019005e179412a80170a86087c089844308f20ee40cf814700721f8c02280dd0416061c22982bf084e05240f2801b053e088411c841b0ba9011600680930032179412a85430772051c01c82af033e1f8c1a583590562013c3468307048a077c283838b006a07940c584c502a2031a01cc21f08861384368835909ee00e2017c5e504aa005c2a1821f08f201140d0802f03ca059c0c380dd0696025415840458bca09542a1821f0226110c23c84e10772067c0a3862d008a1f8c028867906b203742858187040a16f4058867480a3087c089844308f2138410d847301ba091c28582050b7a159c034820f0d5d0116316821f0886138436883590073142c2da85b7027a1e3419b84d70b41005e2a1821f08f2066c0e981050072005c06e85e9061a061c3f182348073066c038819104e2150c22184e1028e00e43f186950d0204ec368403980e2051c316818503a604140cd82710a86087c089844308f2138402280dd0a16091c2da85bd0b6e1c942b3878d0b4200e4102806903e219d201cc681104a1b42016c2af0bb100662e8800d04aa150c016808904aa006403880a70bca00ec2ea815103020abc10f8443022a093c0a685d903960f241a582b10186008c1f481bf00a21b12016c255001a150c00c80a70baa179412a800d0a86006401683d903ca01c40cf80f30076029c0a38137043e110c0498115049e01540e8856f0dfe1c5c2db815f01d60d64368818b01d20d84097402d80e2067c079803b014e051c09b821f0886138414f80c5005a142c2de875704b500b60b7814706960d64158804f0da20ea4056825905cd00662f2809304aa006401681a1005e07940448038805f12640c5819500161a02016c093033e05bc079803903ca0f64016824b0d0100b6049819f01e600e41ec80e5028e18b410f844309c200b42ea8323005e067c079816f028e0d64368821b043a011e042807c80730a8414f802f046500b601d821f09c200b200cc21f0bca110c04984e104aa09c40c8819b03a603cc08280190072011c340830d00ba005c11a83e90fd6061c1c58027012213242ef846300ae0dc4051405d861a05bc0c28248808f074c082819b01e609c410f844309c213e402380170975011e27c8271043e110c2708147097601161a5835905621b4418381a28073095408280f300ea00c42eb808b0bd2086c186812f004e018a00cc1d3020a066c0798191043e110c04981cf022a10bc11982a3047201d433f804706b2005c0a38678802f0d2c33982b0801b17ac01c801904aa179400685f10bee01c42a18609008a17d4110813108ee069411c805d03ca06fc0c58149028a068428383d70722005c2ff405d85421f8c0cf81a1030e12f417d8506808b17c42a1860900e2044c221847909c2063c126888108360e2c01a80f503ca1f8c0c582af034217e40a8814703960f9c046403586960fac1f28307028e16c2006c5d104aa00e400c85e5088600d40068543008a01741138735010205842f4405d8cba1a0402e822d03ce058411b819f097a07ea022c2510226110c081847909c2073c10c803d1102106c1c5834b07ca051c036400d806a179401c811304aa040c23c801909c2150c0068045044e0a7415081a50cd605840e38237036a039c04181870cc2076c332400d8bca044c2218255020611e4270824d0432220420d838b06960f940cf814700da089c00681610d8a0d440d7406d8d0219e408483570ce90116022865c806b006401a825480bb0d2c1bc837d0bbe05fc33a40398032095402d80390bd5016e31885f100e2089c081806c8073006401c85cc807703f403a829e807309542f280af007200ec2a1805d0432016a02ec65d00ee19aa02dc5430206110c2708115049e016c1bc805d03420f94048822703ee054403c80d101a612c42b540918d02062404f405d86f2040c0cf814702de03cc14f82a1018a089c21786810cfe19e4056835705ce19d412c83a880b7040c147805d00b619dc362807781a606ca02dc24f0012016c04d81d10e6e0f9202ec0af0206067c0a380f30542089c33b839101f100ee221819100e219c40dd865d0482072c2a1811507921a041a5807a8073095403a80350406089c2eb403580e2175a00cc5eb0ba2179402e82550886006401c803b00ee17fc2a18609043606840cf814702de1f8c04885f5006a0f5c1ec84c502a204e4173403584aa06840cf87e302de0a7c15081dd02a20b9c01a859b017502462758863040a16c203bc443042213e4270839102a6150c2db86090a16086c11483108077179412a803b0a8601dc048821b046e08b42ea409186f2095408181ed0cd602e408c816b033e051c04840778422150c1bc810304a2110c23c84e1039205ec431815101de0e2c15283eb07ca067c0a3816f00ee205c0b04077835e0b9c1ab82ff0d6d00ee12a81030bca11e407185df045a05e415085430bba17a407387e28073006402e85cd0bca084412a81d3007207b403b83790a8601ec3358119007501ee0cd87e3014101de108844304e2074c128811308f2177c1c8817902a6150c41885dd0aee0df40ba87d7030a035c2f440198bca017412a80fd015201ec06d815b01be17d40d28077019e0064145833081bf179412685430b66049c30440db81fa036c2fa81a5053e150c304821b03e5) (ReplayFast.packedGroup 6 0x1a4039807e8013051c1b983e505561e3c312400180ae00d40168001001e0024037802b0c8a086403184e50012017c1608015001e1ae401e86d300460abc2c9870101150026081801702cd00060318057005a00d402f82c1001200040dd806f002a139402f802b00271ae400886d28003015c01a802d00120064000802b0389000601081d3032e09c400084b700c608c4065823909ca017c01586b90d06004c0d787cf0b2500860318231000212dc08181b105410066004806e8003018c02f82c1005200cc04084e5037600440008015828e0dcc19f40018da60004368400980ae00b401a82150a8601e402f80810376005412680090cea18c400c867906ae05040ae401980c606ec02f82c101820abc0b2400980f202040dd80150ba207240888008802b018c02f80810a06040c1608019002a066c0e980f300421a0402e830d007608d2010c063002a066c07982710032093c02f80810a06008410487250b6a07d41a5807b0bd10086031808100be17a431b80a102aa0de431c401580c60064127805f0102140c08182c1002a00c433a868101a6008424c803b0772051c33c859306ae01f42da403b8d02062c01d8679035a19dc1bc809107c900ee1b981f9037900860238021098900c6031800b093206840b78147033e01b401886b700221b42018c12f00430c04010401580c60204081809300be17a431b805b02aa18e41bc8085015a005200cc0810a42040c147801900ea175c01d819103a6065c025809b02b61b1431c8217006100ee01d85e88103040c02282310bd2003442940798a86197402f86610cd601e431781bb04360044332814706e601ec0d0401180c610d42c98357002101e6081814f008a070c00680f080df00ac336402d805a019601585ea805b150c10a8057006a01e40a7806f0baa00b402f802701021732026c07103420624032804c8103018c27a8437012e142a016c5d5006a020410a805700f2053c03785e900c601c402f802709ea10dc28585bd0eae00ec052802c8077034c01d408180c6085402f8057006a009c27a8079029e01bc21b850b0b7a159c041806300be009c27a84370101020e03186610cd6197410d815903520084180805380a6131203cc5d10bd200d402b8083016a01e2041c05f00e2020a03cc057006a175410a807900c6017c01384f5010d009e03182c10b620304046400d8386074c186800d098e009c11d408d856207bc2ff408b8c8a029434b403180c6072403a804701a60a7c13881d3041200c42bb834f0131021e21a808182d2142a03ec063027a1c9c2f184d7027d01e62ee805f8056017c2f5403d8206089c038803d030207dc05e80d100f203cc043807c80bf150c29b818102a20b9c02f85e880fb02dc040809c80df13b40c785f480c700ac2f5817300fa059a02bc64f01a9001e4438063000e08b402b806f0269022613180388013002410685bf107d02160b7839307c901f60c3807d004100d60b9853d000200d2022c0450bd100361ba800c8107050c006407f8f86003203ec12d0019007600e800c80b30164006407787ee0032036c0bf001901ae24a800c80d31d44006406587820032031c88900190186421800c805700ac006405f8a3a003202bc13300190156091800c80a7121c006405188060032027c40100190136206800c808f0494006404588b60032020c12b001900fe00681a5068100e61a0800c806b14ec2f4403382e219b2017c21f042217da014c0f70d6d006e030807f00510036006853b0035009613185ea8037003429b85e9001a06e42f5401980ea006403c801b01e5008e03a811e8037074c076829c80330a6c15180fb03a500360c980d50019005e0388227054201ac3f1400d832600342f5401380a60092006c00d04aa004c112824303ee070c0b34013805e003412a85e50a8617a40e1823d002e004c02f801b04460a8411c803f0316006407e81bf0342051c1eb83d90b6213142388035004600e410980330ce900e62f285fd006705fc2ef81391015008e2d885e507da13d427380eb0b6a16dc388878d07ea0a94019802306a60ca42ef402389ce16dc3c683f5054a0ca40114035838613140d0816f008d004e2f28255001a150c2f4823d005e081c1158231002600d40f2818b003206840a38044806b11e41158207047a00d401c401384aa070c00981e5052e062c06c401384aa070c2f282af040e08f427a801709ce00d428585b50e4e004c0a3804e8027095411e84f50bca070c00b82070a1616f43ab803b046208ac00981a100a2075418380270fd5004e12a823d09ea17940e18017040e142c2de87570b6a08ac118811b00760ee4009801900660194100866480671c9c30083ab0bf9004e0cf8255047a0b0c118822b040e070c020830d006601340288377002501462f2805100ca19840be866480a318040be85fc809b04bc26380c902da0132019c30d02de067c0e183eb004e096409784c902da03fc01982e6806b08c4115823d051e175401a80270136038416085b1056203042ff40458b620112027c1210341011623c803982c6045c2ea402f831a09540e98105001a066c20f8167061a060c11a40238d7a1abc1c8831c8033062c059400d8bd600342e84017885210b4105400d8bca006423c800d0126095410f8017005e06840c0815102ce062c0c381e501ba)) (q (ReplayFast.packedGroup 4 0x18c25b8009001a001c000822100e207fc024818100be0b04060800b03c2019c302808f033e01640fb84bf0099002e0318001000e088403881fd0012181c06681b50382001c000860700120884196833103ae013c02884c8801314f42a2800700020094098400780020074116800b0042000400e822d000e018c00a8211006a0064000801d0046177c271800b0206017c160803f0012004a005c0350032007400a85d70a86018c00080230bbe009c0d2839100be0b0429081030012002c24c821109be00dc0578437045a17a42ee8237002209c400f868c804f00e4000402381560002010c0070d050066000801d0112035200ac015003200d400085d1004a008200cc0190039005600e854900290086000822b04d2032c0e9401d80ca175c2a1806309be13d401a805f003a00bc21b8545004e142c2da85bd0e4a155c2b380230e8e017c01a8027005e0084031817702b217640d4800104a60644311810e8047018c27a843700be009c28585b50e4a002c24c85fd055e1a240e687d7041e09c411486ae80430abc2fc401d806a17a42a285d1001b000402f8041045601140e1806b001a0a8402181e8801b070c000822b00d60074149800c803b0004115805f047e0182003c263000d00662a1801580c6000411685d10082017c2f48045003a) (q (ReplayFast.packedGroup 2 0x17c0018077001e040c002853700e207dc00b81fd033211940668068800b00240008007044201cc083837900360cbc02a82de800714dc0b380630002002400380710092069411081fd096e00340058011019a052c00280030c0d00460038001044201c40048181036a062c0fb81a102a20f6402982e68017) (ReplayFast.packedGroup 0 0xff42ed806500c6002400080070442))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2447005 : (runProg 6 (evenMask 217) (s2447005,get4 s2447005 0) p2447005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h64 h124 h125
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u69 := Z3894
  have u97 := (R u3 Z3912 3)
  have u103 := (R u3 Z3918 3)
  have u60 := (R (R u3 Z3933 3) u124 124)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have good : Claims4 f s2447005 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1391 u89 89) u123 123),Z2583,Z3952⟩,⟨Z525,Z1585,Z2784,Z4046⟩,⟨Z802,Z2051,(R u57 Z3014 57),Z802⟩,⟨(R Z1074 u69 69),(R Z2273 u124 124),Z3591,(R Z1074 u69 69)⟩⟩,⟨⟨Z183,Z1421,(R (R Z2641 u113 113) u123 123),Z3973⟩,⟨Z577,(R Z1657 u128 128),Z2836,Z4072⟩,⟨Z897,Z2141,Z3158,Z897⟩,⟨(R u71 Z1172 71),Z2367,Z3778,(R u71 Z1172 71)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1506,(R u60 Z2661 60),Z3994⟩,⟨Z695,(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2906 u128 128),Z4134⟩,⟨Z948,(R Z2218 u105 105),(R u64 Z3272 64),Z948⟩,⟨Z1225,Z2412,Z3874,Z1225⟩⟩,⟨⟨Z470,Z1538,(R Z2694 u124 124),Z4022⟩,⟨(R u71 Z751 71),(R u101 Z1891 101),(R u60 (R u57 Z2948 57) 60),Z4153⟩,⟨Z1000,Z2238,Z3508,Z1000⟩,⟨Z1331,(R Z2482 u128 128),(R u3 Z3923 3),Z1331⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1396,(R Z2590 u113 113),Z3956⟩,⟨Z535,Z1597,Z2792,Z4053⟩,⟨(R u65 Z840 65),Z2055,(R u64 (R u60 Z3069 60) 64),(R u65 Z840 65)⟩,⟨Z1083,(R u101 Z2317 101),Z3653,Z1083⟩⟩,⟨⟨Z187,Z1428,Z2647,Z3978⟩,⟨Z588,Z1749,Z2843,Z4077⟩,⟨Z904,(R (R Z2164 u105 105) u122 122),(R (R Z3210 u122 122) u128 128),Z904⟩,⟨Z1182,Z2372,Z3784,Z1182⟩⟩,⟨⟨(R u71 Z368 71),Z1513,(R u60 Z2665 60),Z4000⟩,⟨Z700,Z1848,(R Z2911 u128 128),Z4139⟩,⟨Z961,(R (R Z2222 u105 105) u123 123),(R u64 (R u60 Z3281 60) 64),Z961⟩,⟨(R u57 Z1239 57),(R Z2432 u103 103),Z3879,(R u57 Z1239 57)⟩⟩,⟨⟨Z477,Z1542,(R u125 (R u101 Z2734 101) 125),Z4029⟩,⟨Z771,(R u101 Z1932 101),(R u57 Z2952 57),Z4160⟩,⟨Z1009,(R u60 Z2243 60),Z3563,Z1009⟩,⟨(R (R Z1338 u89 89) u122 122),(R Z2486 u128 128),(R u3 Z3931 3),(R (R Z1338 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u60 Z1403 60),Z2594,Z3961⟩,⟨(R Z545 u67 67),Z1634,Z2796,Z4059⟩,⟨Z875,(R Z2059 u103 103),(R u125 (R u121 Z3137 121) 125),Z875⟩,⟨Z1126,Z2348,Z3708,Z1126⟩⟩,⟨⟨Z287,Z1437,Z2651,Z3982⟩,⟨Z597,Z1755,(R Z2855 u103 103),Z4107⟩,⟨Z908,(R (R Z2168 u105 105) u122 122),(R u125 Z3253 125),Z908⟩,⟨Z1213,Z2376,Z3830,Z1213⟩⟩,⟨⟨(R u65 Z424 65),Z1520,Z2677,Z4010⟩,⟨(R u71 Z733 71),Z1860,(R u57 Z2920 57),Z4143⟩,⟨Z981,(R u60 Z2226 60),Z3333,Z981⟩,⟨Z1309,Z2463,(R u3 Z3899 3),Z1309⟩⟩,⟨⟨Z481,Z1553,Z2753,Z4034⟩,⟨Z790,(R u101 Z1937 101),(R u57 Z2956 57),Z4167⟩,⟨Z1018,Z2254,Z3569,Z1018⟩,⟨(R Z1363 u19 19),Z2545,Z3940,(R Z1363 u19 19)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u60 Z1409 60),(R (R Z2619 u19 19) u35 35),Z3965⟩,⟨(R (R Z571 u4 4) u11 11),Z1646,Z2806,Z4064⟩,⟨Z891,Z2117,(R u125 (R u121 Z3144 121) 125),Z891⟩,⟨(R u71 Z1161 71),Z2361,Z3716,(R u71 Z1161 71)⟩⟩,⟨⟨(R Z298 u69 69),Z1500,Z2657,Z3990⟩,⟨(R Z651 u69 69),(R Z1761 u97 97),Z2889,Z4112⟩,⟨Z913,(R (R Z2194 u11 11) u35 35),(R u64 Z3267 64),Z913⟩,⟨Z1221,Z2382,Z3861,Z1221⟩⟩,⟨⟨Z456,Z1530,Z2685,Z4015⟩,⟨(R u71 Z742 71),Z1867,(R u57 Z2927 57),Z4148⟩,⟨(R (R Z995 u4 4) u19 19),(R u60 Z2233 60),Z3341,(R (R Z995 u4 4) u19 19)⟩,⟨Z1313,Z2470,(R u3 Z3907 3),Z1313⟩⟩,⟨⟨Z487,Z1581,Z2771,Z4042⟩,⟨Z796,(R u101 Z1941 101),(R u60 (R u57 Z3003 57) 60),Z796⟩,⟨Z1022,Z2262,Z3575,Z1022⟩,⟨Z1384,Z2564,Z3944,Z1384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1392 u123 123),Z2586,Z3953⟩,⟨Z526,Z1586,Z2786,Z4048⟩,⟨Z803,Z2052,(R u57 Z3015 57),Z803⟩,⟨(R Z1075 u69 69),(R u101 Z2304 101),Z3593,(R Z1075 u69 69)⟩⟩,⟨⟨Z184,Z1423,(R (R Z2642 u113 113) u123 123),Z3974⟩,⟨Z578,(R Z1658 u128 128),Z2837,Z4073⟩,⟨Z899,Z2143,(R u64 Z3173 64),Z899⟩,⟨(R u71 Z1174 71),Z2368,Z3780,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z365 71),Z1507,(R u60 Z2662 60),Z3995⟩,⟨Z697,(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2907 u128 128),Z4135⟩,⟨Z952,(R (R Z2219 u105 105) u123 123),(R u64 (R u60 Z3275 60) 64),Z952⟩,⟨Z1226,Z2414,Z3875,Z1226⟩⟩,⟨⟨Z472,Z1539,(R Z2697 u124 124),Z4025⟩,⟨Z754,(R u101 Z1892 101),(R u60 (R u57 Z2949 57) 60),Z4154⟩,⟨Z1002,(R u60 Z2239 60),Z3509,Z1002⟩,⟨(R Z1335 u89 89),Z2483,(R u3 Z3925 3),(R Z1335 u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1397,(R (R Z2591 u113 113) u122 122),Z3958⟩,⟨Z538,Z1598,Z2793,Z4056⟩,⟨(R u65 Z843 65),Z2056,(R u60 Z3076 60),(R u65 Z843 65)⟩,⟨Z1119,Z2329,Z3658,Z1119⟩⟩,⟨⟨(R Z188 u67 67),Z1431,Z2648,Z3979⟩,⟨Z593,Z1750,Z2845,Z4078⟩,⟨Z905,(R Z2165 u105 105),Z3211,Z905⟩,⟨Z1195,Z2373,Z3786,Z1195⟩⟩,⟨⟨(R u71 Z369 71),Z1517,(R u60 Z2667 60),Z4002⟩,⟨Z702,Z1849,(R u57 Z2914 57),Z4140⟩,⟨(R Z966 u67 67),Z2223,(R u64 (R u60 Z3282 60) 64),(R Z966 u67 67)⟩,⟨(R u57 Z1242 57),(R Z2434 u103 103),Z3881,(R u57 Z1242 57)⟩⟩,⟨⟨Z478,Z1544,(R u101 Z2736 101),Z4030⟩,⟨Z785,(R u101 Z1933 101),(R u57 Z2953 57),Z4161⟩,⟨Z1011,Z2250,Z3564,Z1011⟩,⟨(R (R Z1339 u89 89) u122 122),(R Z2487 u128 128),(R u3 Z3935 3),(R (R Z1339 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u60 Z1404 60),(R Z2615 u35 35),Z3962⟩,⟨Z546,Z1635,Z2797,Z4060⟩,⟨Z877,(R Z2060 u103 103),(R u125 (R u121 Z3138 121) 125),Z877⟩,⟨Z1127,Z2356,Z3710,Z1127⟩⟩,⟨⟨Z289,(R Z1444 u124 124),(R u60 Z2652 60),Z3983⟩,⟨Z598,Z1757,(R Z2856 u103 103),Z4108⟩,⟨Z910,Z2170,Z3257,Z910⟩,⟨Z1215,Z2378,Z3833,Z1215⟩⟩,⟨⟨Z440,Z1527,Z2679,Z4011⟩,⟨(R u71 Z736 71),Z1861,(R u57 Z2921 57),Z4145⟩,⟨(R (R Z991 u4 4) u19 19),Z2227,Z3335,(R (R Z991 u4 4) u19 19)⟩,⟨Z1310,Z2465,(R u3 Z3901 3),Z1310⟩⟩,⟨⟨Z482,Z1554,Z2764,Z4035⟩,⟨Z791,(R u101 Z1938 101),(R u60 (R u57 Z3000 57) 60),Z791⟩,⟨Z1019,Z2256,Z3570,Z1019⟩,⟨(R Z1364 u11 11),Z2553,Z3941,(R Z1364 u11 11)⟩⟩⟩,⟨⟨⟨Z179,(R u60 Z1410 60),Z2627,Z3968⟩,⟨(R Z572 u4 4),(R Z1654 u128 128),Z2811,Z4067⟩,⟨Z892,Z2128,(R u125 (R u121 Z3149 121) 125),Z892⟩,⟨(R u71 Z1163 71),Z2362,Z3763,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z320 71),Z1501,(R u60 Z2658 60),Z3991⟩,⟨Z652,(R Z1763 u97 97),Z2892,Z4113⟩,⟨Z915,(R (R Z2195 u11 11) u35 35),(R u64 (R u60 Z3269 60) 64),Z915⟩,⟨Z1222,Z2388,Z3862,Z1222⟩⟩,⟨⟨Z459,Z1531,Z2686,Z4016⟩,⟨(R u71 Z746 71),Z1868,(R u57 Z2928 57),Z4149⟩,⟨(R Z996 u4 4),(R u60 Z2235 60),Z3433,(R Z996 u4 4)⟩,⟨Z1314,Z2472,(R u3 Z3909 3),Z1314⟩⟩,⟨⟨Z488,Z1582,Z2780,Z4043⟩,⟨Z798,Z1957,(R u57 Z3010 57),Z798⟩,⟨Z1023,Z2264,Z3577,Z1023⟩,⟨(R Z1388 u89 89),Z2565,Z3945,(R Z1388 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z1393 u89 89) u123 123),(R (R Z2588 u113 113) u122 122),Z3954⟩,⟨Z529,Z1588,Z2790,Z4049⟩,⟨Z804,Z2053,(R u64 (R u60 Z3057 60) 64),Z804⟩,⟨Z1076,(R u125 (R u101 Z2310 101) 125),Z3620,Z1076⟩⟩,⟨⟨Z185,Z1425,(R (R Z2644 u113 113) u123 123),Z3975⟩,⟨Z579,Z1712,Z2839,Z4074⟩,⟨Z902,Z2154,(R Z3183 u61 61),Z902⟩,⟨(R u71 Z1175 71),Z2369,Z3782,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z366 71),Z1509,Z2663,Z3997⟩,⟨Z698,(R (R Z1843 u4 4) u35 35),(R Z2909 u128 128),Z4136⟩,⟨Z954,(R (R Z2220 u105 105) u123 123),(R u64 (R u60 Z3276 60) 64),Z954⟩,⟨Z1227,Z2415,Z3876,Z1227⟩⟩,⟨⟨Z473,Z1540,(R Z2698 u124 124),Z4026⟩,⟨Z758,(R u101 Z1901 101),(R u60 (R u57 Z2950 57) 60),Z4156⟩,⟨Z1005,(R u60 Z2240 60),Z3512,Z1005⟩,⟨(R (R Z1336 u89 89) u122 122),(R Z2484 u128 128),(R u3 Z3927 3),(R (R Z1336 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u60 Z1398 60),(R (R Z2592 u113 113) u122 122),Z3959⟩,⟨(R Z540 u67 67),Z1605,Z2794,Z4057⟩,⟨(R (R Z859 u89 89) u113 113),Z2057,(R u125 (R u121 Z3132 121) 125),(R (R Z859 u89 89) u113 113)⟩,⟨Z1122,Z2341,Z3660,Z1122⟩⟩,⟨⟨(R Z189 u67 67),Z1432,(R u60 Z2649 60),Z3980⟩,⟨Z595,Z1752,Z2850,Z4105⟩,⟨Z906,(R (R Z2166 u105 105) u122 122),(R u125 Z3251 125),Z906⟩,⟨Z1210,Z2374,Z3789,Z1210⟩⟩,⟨⟨Z386,Z1518,Z2674,Z4008⟩,⟨Z703,Z1856,(R u57 Z2916 57),Z4141⟩,⟨(R Z969 u67 67),Z2224,(R u64 (R u60 Z3283 60) 64),(R Z969 u67 67)⟩,⟨(R u57 Z1248 57),Z2435,(R u3 Z3895 3),(R u57 Z1248 57)⟩⟩,⟨⟨Z479,Z1546,(R u125 (R u101 Z2740 101) 125),Z4032⟩,⟨Z787,(R u101 Z1934 101),(R u57 Z2954 57),Z4163⟩,⟨Z1016,Z2251,Z3566,Z1016⟩,⟨Z1341,(R u57 Z2490 57),(R u3 Z3937 3),Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1406,(R Z2616 u19 19),Z3963⟩,⟨(R Z569 u11 11),Z1643,Z2798,Z4061⟩,⟨Z879,(R Z2061 u103 103),(R u125 (R u121 Z3142 121) 125),Z879⟩,⟨Z1128,Z2358,Z3712,Z1128⟩⟩,⟨⟨Z293,(R Z1469 u61 61),(R u60 Z2655 60),Z3984⟩,⟨Z628,Z1758,(R Z2858 u103 103),Z4109⟩,⟨Z911,(R Z2191 u35 35),(R (R Z3262 u123 123) u128 128),Z911⟩,⟨Z1217,Z2380,Z3858,Z1217⟩⟩,⟨⟨Z452,Z1528,Z2680,Z4012⟩,⟨(R u71 Z739 71),Z1865,(R u57 Z2922 57),Z4146⟩,⟨(R Z992 u19 19),(R u60 Z2229 60),Z3337,(R Z992 u19 19)⟩,⟨Z1311,Z2466,(R u3 Z3903 3),Z1311⟩⟩,⟨⟨Z484,Z1566,Z2766,Z4038⟩,⟨Z794,(R u101 Z1939 101),(R u60 (R u57 Z3001 57) 60),Z794⟩,⟨Z1020,Z2258,Z3572,Z1020⟩,⟨(R (R Z1365 u11 11) u19 19),Z2562,Z3942,(R (R Z1365 u11 11) u19 19)⟩⟩⟩,⟨⟨⟨Z181,(R u60 Z1412 60),Z2630,Z3971⟩,⟨Z573,(R Z1655 u128 128),Z2833,Z4070⟩,⟨Z894,Z2138,(R u125 (R u121 Z3150 121) 125),Z894⟩,⟨(R u71 Z1165 71),Z2365,Z3775,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1504,Z2659,Z3992⟩,⟨Z682,Z1799,Z2895,Z4132⟩,⟨Z916,Z2201,(R u64 (R u60 Z3270 60) 64),Z916⟩,⟨Z1223,Z2409,Z3864,Z1223⟩⟩,⟨⟨Z467,Z1533,Z2689,Z4017⟩,⟨(R u71 Z748 71),Z1869,(R (R u57 Z2929 57) u61 61),Z4151⟩,⟨Z997,Z2236,Z3437,Z997⟩,⟨Z1326,Z2476,(R u3 Z3915 3),Z1326⟩⟩,⟨⟨Z491,Z1583,Z2781,Z4044⟩,⟨Z800,Z2011,(R u57 Z3012 57),Z800⟩,⟨Z1051,Z2267,Z3579,Z1051⟩,⟨(R (R Z1389 u89 89) u123 123),Z2567,Z3948,(R (R Z1389 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1394,(R (R Z2589 u113 113) u122 122),Z3955⟩,⟨Z531,Z1589,Z2791,Z4050⟩,⟨Z805,Z2054,(R u64 (R u60 Z3058 60) 64),Z805⟩,⟨Z1080,(R u125 (R u101 Z2316 101) 125),Z3652,Z1080⟩⟩,⟨⟨Z186,Z1426,(R (R Z2646 u113 113) u123 123),Z3976⟩,⟨Z583,Z1726,Z2841,Z4075⟩,⟨Z903,Z2161,(R u125 Z3194 125),Z903⟩,⟨Z1177,Z2370,Z3783,Z1177⟩⟩,⟨⟨(R u71 Z367 71),Z1512,(R u60 Z2664 60),Z3998⟩,⟨Z699,Z1846,(R Z2910 u128 128),Z4138⟩,⟨Z958,(R Z2221 u123 123),(R u64 (R u60 Z3277 60) 64),Z958⟩,⟨Z1228,Z2418,Z3877,Z1228⟩⟩,⟨⟨Z476,Z1541,(R u101 Z2729 101),Z4028⟩,⟨Z770,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2951 57),Z4157⟩,⟨Z1008,(R u60 Z2242 60),Z3515,Z1008⟩,⟨(R (R Z1337 u89 89) u122 122),(R Z2485 u128 128),(R u3 Z3929 3),(R (R Z1337 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1402,(R Z2593 u122 122),Z3960⟩,⟨(R Z541 u67 67),Z1606,Z2795,Z4058⟩,⟨Z864,(R Z2058 u103 103),(R u125 (R u121 Z3136 121) 125),Z864⟩,⟨Z1124,Z2342,Z3707,Z1124⟩⟩,⟨⟨(R Z190 u67 67),Z1434,Z2650,Z3981⟩,⟨Z596,Z1753,(R Z2853 u103 103),Z4106⟩,⟨Z907,(R (R Z2167 u105 105) u122 122),(R u125 Z3252 125),Z907⟩,⟨Z1212,Z2375,Z3792,Z1212⟩⟩,⟨⟨(R u65 Z415 65),Z1519,Z2676,Z4009⟩,⟨Z704,Z1857,(R u57 Z2918 57),Z4142⟩,⟨Z970,Z2225,Z3331,Z970⟩,⟨Z1288,Z2462,(R u3 Z3897 3),Z1288⟩⟩,⟨⟨Z480,Z1551,(R u101 Z2742 101),Z4033⟩,⟨Z788,(R u101 Z1936 101),(R u57 Z2955 57),Z4164⟩,⟨Z1017,Z2253,Z3568,Z1017⟩,⟨(R (R Z1362 u11 11) u19 19),Z2541,Z3939,(R (R Z1362 u11 11) u19 19)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1408,(R (R Z2618 u19 19) u35 35),Z3964⟩,⟨(R (R Z570 u4 4) u11 11),Z1644,Z2804,Z4063⟩,⟨Z882,(R u57 Z2067 57),(R u125 (R u121 Z3143 121) 125),Z882⟩,⟨(R u71 Z1158 71),Z2359,Z3713,(R u71 Z1158 71)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1494 u89 89),(R u60 Z2656 60),Z3987⟩,⟨(R Z650 u69 69),(R Z1760 u97 97),Z2859,Z4110⟩,⟨Z912,(R Z2193 u11 11),(R u64 (R u60 Z3265 60) 64),Z912⟩,⟨Z1219,Z2381,Z3859,Z1219⟩⟩,⟨⟨Z453,Z1529,Z2683,Z4013⟩,⟨(R u71 Z740 71),Z1866,(R u57 Z2926 57),Z4147⟩,⟨(R (R Z994 u4 4) u19 19),(R u60 Z2231 60),Z3339,(R (R Z994 u4 4) u19 19)⟩,⟨Z1312,Z2468,(R u3 Z3905 3),Z1312⟩⟩,⟨⟨Z485,Z1580,Z2768,Z4041⟩,⟨Z795,(R u101 Z1940 101),(R u60 (R u57 Z3002 57) 60),Z795⟩,⟨Z1021,Z2260,Z3574,Z1021⟩,⟨(R (R Z1366 u11 11) u19 19),Z2563,Z3943,(R (R Z1366 u11 11) u19 19)⟩⟩⟩,⟨⟨⟨Z182,(R u60 Z1414 60),Z2639,Z3972⟩,⟨Z576,(R Z1656 u128 128),Z2834,Z4071⟩,⟨Z895,Z2140,(R u125 Z3155 125),Z895⟩,⟨(R u71 Z1171 71),Z2366,Z3776,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z330 71),Z1505,Z2660,Z3993⟩,⟨Z691,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2898,Z4133⟩,⟨Z945,(R (R Z2217 u105 105) u123 123),(R u64 (R u60 Z3271 60) 64),Z945⟩,⟨Z1224,Z2411,Z3873,Z1224⟩⟩,⟨⟨Z469,Z1537,Z2692,Z4019⟩,⟨(R u71 Z749 71),Z1870,(R u60 (R u57 Z2947 57) 60),Z4152⟩,⟨Z999,(R u60 Z2237 60),Z3439,Z999⟩,⟨Z1328,Z2479,(R u3 Z3921 3),Z1328⟩⟩,⟨⟨Z522,Z1584,Z2783,Z4045⟩,⟨Z801,Z2048,(R u57 Z3013 57),Z801⟩,⟨(R Z1073 u69 69),(R Z2270 u124 124),Z3589,(R Z1073 u69 69)⟩,⟨(R (R Z1390 u89 89) u123 123),Z2580,Z3951,(R (R Z1390 u89 89) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2447005 ok2447005)
