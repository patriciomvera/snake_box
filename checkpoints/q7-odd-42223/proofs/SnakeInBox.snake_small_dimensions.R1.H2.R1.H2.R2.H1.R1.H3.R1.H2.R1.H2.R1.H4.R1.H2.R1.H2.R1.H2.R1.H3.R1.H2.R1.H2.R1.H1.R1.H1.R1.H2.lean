import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2478605 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3227987) (lf 286739) (lf 286739)) (lf 15704899755) (lf 120960776315028) (lf 69826572574827)) (node (node (lf 5570256915) (lf 3424627) (lf 5570256915) (lf 5570256915)) (lf 132503030833321) (lf 68725987057741) (lf 8523800663)) (node (lf 85837127663781805736230924) (lf 139650863194270) (lf 123710025212065) (lf 1157564758318907584)) (node (lf 6644129827) (lf 876621) (lf 13282160193960349040712) (lf 3309863))) (node (node (node (lf 40134926016521) (lf 3277149) (lf 40134926016521) (lf 40134926016521)) (lf 1062946280693907596) (lf 122060220711062) (lf 140203907735727)) (node (node (lf 1745045) (lf 3408255) (lf 1745045) (lf 1745045)) (lf 3825524759) (lf 123709890928797) (lf 114852675792889672658419772)) (node (lf 86441664369572614550798358) (lf 46734412161093) (lf 6778806307) (lf 3178761)) (node (lf 15369347237) (lf 14832771277) (lf 7315742763) (lf 3359023))) (node (node (node (lf 11611021453) (lf 3342691) (lf 11611021453) (lf 11611021453)) (lf 16040468655) (lf 123709622509721) (lf 111225898279994892218925104)) (node (node (lf 31338296188951) (lf 138551351017536) (lf 31338296188951) (lf 31338296188951)) (lf 1414197357230506010) (lf 69825498701911) (lf 115457138711701987074490430)) (node (lf 53330676293663) (lf 56630687899719) (lf 129757943210148) (lf 3358995)) (node (lf 57727112241189) (lf 12396716465226405969936) (lf 68726792478765) (lf 3375425))) (node (node (node (lf 3288604689) (lf 3539307) (lf 3288604689) (lf 3288604689)) (lf 35737416605713) (lf 6107586587) (lf 9445818463007429755056)) (node (lf 2080612379) (lf 4362592303) (lf 1008928926708973726) (lf 70926889525345)) (node (lf 106113677910169) (lf 114912455614661) (lf 130857454854342) (lf 3277083)) (node (lf 8560081976655523119240) (lf 5839151123) (lf 139104396091621) (lf 3424585)))) (node (node (node (node (lf 1351817) (lf 3424597) (lf 1351817) (lf 1351817)) (lf 59926403964965) (lf 1761367) (lf 69826572574767)) (node (node (lf 46730922074131) (lf 3449251) (lf 46730922074131) (lf 46730922074131)) (lf 106114751733905) (lf 51132995575837) (lf 974935)) (node (lf 990879889489084556) (lf 96716463925156082222497824) (lf 123709890961569) (lf 3195139)) (node (lf 55528088969251) (lf 1925325) (lf 132506789404873) (lf 3424553))) (node (node (node (lf 11342651529) (lf 3277151) (lf 11342651529) (lf 11342651529)) (lf 3288719403) (lf 48934106603545) (lf 1080995317913796782)) (node (node (lf 5838675991) (lf 3539327) (lf 5838675991) (lf 5838675991)) (lf 1396180759832100886) (lf 139103053717709) (lf 114852675792886373586534460)) (node (lf 10671579287) (lf 1459212463857270853) (lf 1876069) (lf 3178765)) (node (lf 2751782947) (lf 15906480325) (lf 7181459499) (lf 3359031))) (node (node (node (lf 385041) (lf 3457381) (lf 385041) (lf 385041)) (lf 12819226791) (lf 119311307448473) (lf 132507192107185)) (node (node (lf 84628054144109948558278664) (lf 1835104) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 8389140541) (lf 69825364418591) (lf 140754603065566)) (node (lf 35736342732817) (lf 127008023060679) (lf 1892455) (lf 3211543)) (node (lf 26940786647049) (lf 123709085556881) (lf 68727060930637) (lf 3506497))) (node (node (node (lf 10805715085) (lf 3285391) (lf 10805715085) (lf 10805715085)) (lf 62126769446953) (lf 14967070875) (lf 958547)) (node (lf 2080595987) (lf 69823350956063) (lf 53332690051161) (lf 141304359002353)) (node (lf 123705863938201) (lf 128106595147913) (lf 130857387475110) (lf 3490077)) (node (lf 1400875) (lf 51132995624981) (lf 139104396091565) (lf 3162443)))) (node (node (node (node (lf 1613965) (lf 3359063) (lf 1613965) (lf 1613965)) (lf 90673421238059478307651620) (lf 103367511432038939215052822) (lf 13503521126143666995246)) (node (node (lf 10537345173) (lf 3391869) (lf 10537345173) (lf 10537345173)) (lf 7084346957107568115856) (lf 123709890978005) (lf 1024123)) (node (lf 2214846487) (lf 96718788228421268019740704) (lf 9445746397716005191888) (lf 3285391)) (node (lf 1315106069726666786) (lf 5436448837) (lf 132506789388457) (lf 3244331))) (node (node (node (lf 110512261177481) (lf 3375457) (lf 110512261177481) (lf 110512261177481)) (lf 7449468971) (lf 53332287332425) (lf 62129856946257)) (node (node (lf 118208171548823) (lf 123155772080156) (lf 118208171548823) (lf 118208171548823)) (lf 4362543145) (lf 8265136760400524181660) (lf 16980476124)) (node (lf 14966579351) (lf 125907840344261) (lf 59930430971973) (lf 3244303)) (node (lf 3154436131) (lf 62127843418185) (lf 16040943787) (lf 3506487))) (node (node (node (lf 1433759) (lf 3408231) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 1008925627905540248) (lf 132507057856689)) (node (node (lf 84628054252200188107194376) (lf 1966192) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35738221912093) (lf 123710025195735) (lf 140203706269886)) (node (lf 53328528744465) (lf 1646665) (lf 61029808136231) (lf 3375385)) (node (lf 89462576903014139050622984) (lf 132505178546321) (lf 59930162339885) (lf 3227973))) (node (node (node (lf 11879456905) (lf 3408241) (lf 11879456905) (lf 11879456905)) (lf 91882494582086001678942224) (lf 68725987057755) (lf 1007715)) (node (lf 1286173) (lf 8523341871) (lf 53332555735073) (lf 141304358904001)) (node (lf 106113677861009) (lf 119311039013001) (lf 57731273498665) (lf 3277089)) (node (lf 58826892337187) (lf 51132995510293) (lf 130307497500845) (lf 3293515)))) (node (node (node (node (lf 882795696851353736) (lf 3490135) (lf 882795696851353736) (lf 882795696851353736)) (lf 90673421238059478307602444) (lf 999917878962077846) (lf 140203907735787)) (node (node (lf 14295441557) (lf 3506557) (lf 14295441557) (lf 14295441557)) (lf 8855301943827363070096) (lf 121510733455517) (lf 1007723)) (node (lf 6375596059) (lf 1153027620231053472) (lf 9445746397715736690848) (lf 3449251)) (node (lf 1384613) (lf 6241755205) (lf 1080992019110232232) (lf 3391789))) (node (node (node (lf 42334217707533) (lf 3490145) (lf 42334217707533) (lf 42334217707533)) (lf 91277957943850287122169894) (lf 123709622509781) (lf 111225898279995991999184944)) (node (node (lf 1253401) (lf 109962706092076) (lf 1253401) (lf 1253401)) (lf 4228358187) (lf 9298167940976408625308) (lf 115457138711704186634747998)) (node (lf 18144022470681) (lf 15369576645) (lf 107598678058756990325784612) (lf 3375377)) (node (lf 127005338443943) (lf 53331750363153) (lf 68727060930667) (lf 3440955))) (node (node (node (lf 5435957261) (lf 3539303) (lf 5435957261) (lf 5435957261)) (lf 62126769446959) (lf 6241869907) (lf 9445818464107210014896)) (node (lf 972861642219094152) (lf 1564735) (lf 140202833862815) (lf 70927023841345)) (node (lf 87046201075363972919820304) (lf 99135754527527676485877828) (lf 108203214782563847118569510) (lf 3490073)) (node (lf 89464347826477860678582280) (lf 5839167571) (lf 132507057873069) (lf 3293511))) (node (node (node (lf 14027202705) (lf 3506545) (lf 14027202705) (lf 14027202705)) (lf 106114751783081) (lf 68725718605853) (lf 8389566565)) (node (lf 51129505521685) (lf 140200686117039) (lf 106390194929471083827036192) (lf 141304224555201)) (node (lf 8264866511433774596240) (lf 8560226109437932765320) (lf 62129454227529) (lf 3178789)) (node (lf 10994736874783114616866) (lf 102762974708232082422267924) (lf 9298226494919463764140) (lf 3178833))))) (node (node (node (node (node (lf 17314365458) (lf 3277139) (lf 17314365458) (lf 17314365458)) (lf 1417261) (lf 118761551593620) (lf 62129856929839)) (node (node (lf 10109185061857406386195) (lf 3506547) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 106114751766673) (lf 53332555702301) (lf 1040503)) (node (lf 720662262378037388) (lf 139650795946142) (lf 123710025113761) (lf 1157563658807279808)) (node (lf 10699552938607316860963) (lf 876635) (lf 132506789404901) (lf 3326247))) (node (node (node (lf 40134926082057) (lf 3162463) (lf 40134926082057) (lf 40134926082057)) (lf 1062944631225090188) (lf 1777753) (lf 140203773485287)) (node (node (lf 1237015) (lf 3441023) (lf 1237015) (lf 1237015)) (lf 4228177943) (lf 139103322218701) (lf 114852675792889672658288700)) (node (lf 10805829783) (lf 55530505183301) (lf 7181492323) (lf 3211529)) (node (lf 15369347237) (lf 15906513101) (lf 7449960547) (lf 3457327))) (node (node (node (lf 95118293082253) (lf 3375461) (lf 95118293082253) (lf 95118293082253)) (lf 11745452199) (lf 119311441666201) (lf 132507192107241)) (node (node (lf 48930482233367) (lf 1638472) (lf 48930482233367) (lf 48930482233367)) (lf 1414197357364723738) (lf 53332690001951) (lf 115457101795695841518534718)) (node (lf 18143888220177) (lf 179226167279687) (lf 127558718357668) (lf 3391763)) (node (lf 57727649128487) (lf 123709085556937) (lf 68727060930661) (lf 3408193))) (node (node (node (lf 5436088337) (lf 3211631) (lf 5436088337) (lf 5436088337)) (lf 62126769446957) (lf 104576584825608357357961242) (lf 974965)) (node (lf 1946378259) (lf 4362592287) (lf 1144037465621479582) (lf 70926889525313)) (node (lf 123705863954585) (lf 119311039013063) (lf 130857454854310) (lf 3326235)) (node (lf 1044928033423917192) (lf 12470404365078758055954) (lf 132507057823949) (lf 3457353)))) (node (node (node (node (lf 1613961) (lf 3473749) (lf 1613961) (lf 1613961)) (lf 59927477723173) (lf 103367511432038939215151174) (lf 69826438324327)) (node (node (lf 46731190509587) (lf 3187075) (lf 46731190509587) (lf 46731190509587)) (lf 132504104607913) (lf 68725718556701) (lf 8523849851)) (node (lf 990879889489035404) (lf 96718788228421268288241712) (lf 123709890896033) (lf 3227907)) (node (lf 55528357404707) (lf 1925339) (lf 132506789404841) (lf 3457321))) (node (node (node (lf 13490135177) (lf 3293535) (lf 13490135177) (lf 13490135177)) (lf 3288719399) (lf 53332287348809) (lf 1144046262788374702)) (node (node (lf 5838659603) (lf 92369177608216) (lf 5838659603) (lf 5838659603)) (lf 1396180759429300246) (lf 121510330736797) (lf 140754468831452)) (node (lf 12819095707) (lf 1459221259950293061) (lf 57731139264581) (lf 3326221)) (node (lf 56627600613411) (lf 15906611405) (lf 109412288176133265261609002) (lf 3408183))) (node (node (node (lf 148437157003280) (lf 3506533) (lf 148437157003280) (lf 148437157003280)) (lf 16040452263) (lf 123709622395033) (lf 132507191877809)) (node (node (lf 84628054252200188107210772) (lf 139653010145376) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 4094009373) (lf 12913153249393756520478) (lf 140754603065534)) (node (lf 53328528777233) (lf 14362935495) (lf 57731273482311) (lf 3227927)) (node (lf 57728185999397) (lf 132505178579089) (lf 68727060930605) (lf 3522881))) (node (node (node (lf 11879456909) (lf 3309935) (lf 11879456909) (lf 11879456909)) (lf 62125695639569) (lf 122060556427418) (lf 1007735)) (node (lf 6107160603) (lf 516143) (lf 53332690051153) (lf 141304359002337)) (node (lf 106113677893777) (lf 119311039013061) (lf 1908841) (lf 3522845)) (node (lf 25841543503907) (lf 46734814781461) (lf 132507057627309) (lf 3195211)))) (node (node (node (node (lf 1351829) (lf 3408215) (lf 1351829) (lf 1351829)) (lf 90673421184014633310388236) (lf 103367511432038389123694614) (lf 13503584177088541573166)) (node (node (lf 10537345173) (lf 3416479) (lf 10537345173) (lf 10537345173)) (lf 8855301943827497320616) (lf 139103322218715) (lf 8523833451)) (node (lf 4228128799) (lf 96718788228420168508112928) (lf 8302034753247350751392) (lf 3293443)) (node (lf 11611218085) (lf 6241787981) (lf 128108474212521) (lf 3309867))) (node (node (node (lf 110512261243017) (lf 3408225) (lf 110512261243017) (lf 110512261243017)) (lf 4228243495) (lf 53332287332377) (lf 62129856716849)) (node (node (lf 10604445847) (lf 1277980) (lf 10604445847) (lf 10604445847)) (lf 4362543129) (lf 9298167940976811344028) (lf 2089087)) (node (lf 14966841503) (lf 13758963909) (lf 107598678076773038304280644) (lf 3260687)) (node (lf 6912532515) (lf 62128917192781) (lf 130857723322538) (lf 3522871))) (node (node (node (lf 11678236816) (lf 3424615) (lf 11678236816) (lf 11678236816)) (lf 26941189365801) (lf 1008925627771322520) (lf 141303419347121)) (node (node (lf 88520954929301) (lf 138554572243056) (lf 88520954929301) (lf 88520954929301)) (lf 68723839311917) (lf 140202833862875) (lf 2105473)) (node (lf 53330676293657) (lf 44535120453701) (lf 108203214782563847118798918) (lf 3408153)) (node (lf 89464347826477860678582308) (lf 132506252353681) (lf 68726792233005) (lf 3211591))) (node (node (node (lf 14026940553) (lf 3441009) (lf 14026940553) (lf 14026940553)) (lf 91882494649641645491191824) (lf 53332555816989) (lf 1007699)) (node (lf 18143888236565) (lf 8523341855) (lf 106390194929471084095537232) (lf 141304358772929)) (node (lf 123705863905425) (lf 128107668906121) (lf 62129454243913) (lf 3359011)) (node (lf 7181017131) (lf 102762974726248130400632900) (lf 9298240007368016167084) (lf 3342667)))) (node (node (node (node (lf 1122313) (lf 3539287) (lf 1122313) (lf 1122313)) (lf 130303739076749) (lf 122060287959190) (lf 132507192090799)) (node (node (lf 14295441557) (lf 3539325) (lf 14295441557) (lf 14295441557)) (lf 1351829) (lf 139103053766813) (lf 1007707)) (node (lf 4228112407) (lf 1153027620231053472) (lf 9445746396616225063072) (lf 3482023)) (node (lf 15369314469) (lf 5167947789) (lf 1080992018976014504) (lf 3440941))) (node (node (node (lf 42334217805837) (lf 3514795) (lf 42334217805837) (lf 42334217805837)) (lf 11879702699) (lf 119311441764553) (lf 111225344864161882050265136)) (node (node (lf 18143619768341) (lf 1409068) (lf 18143619768341) (lf 18143619768341)) (lf 1414197357364871210) (lf 1826911) (lf 115457138711704186634747966)) (node (lf 35736342749213) (lf 125908377247941) (lf 107598678076771388835266596) (lf 3440913)) (node (lf 11678318759) (lf 62127843385361) (lf 62129722712109) (lf 3473723))) (node (node (node (lf 2214731785) (lf 3228009) (lf 2214731785) (lf 2214731785)) (lf 35737416605737) (lf 6241869851) (lf 8892402629997261095088)) (node (lf 972865490711134344) (lf 532543) (lf 140202699612375) (lf 70927023743073)) (node (lf 87046201075363972919787536) (lf 99135754527523827993837576) (lf 108203214782563297027211302) (lf 3522841)) (node (lf 89464347826477860678565896) (lf 6107603027) (lf 139104127639781) (lf 3342663))) (node (node (node (lf 7674638256168252833928) (lf 3539313) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849705) (lf 53332555767885) (lf 8389566549)) (node (lf 51129237020685) (lf 140200686117023) (lf 106390194929469984315408416) (lf 141303419248833)) (node (lf 6644080675) (lf 8560262138234951729288) (lf 62129454227497) (lf 3309861)) (node (lf 129204361732267) (lf 102762974726246480931749908) (lf 9298240007367613317292) (lf 3211601))))) (node (node (node (node (node (lf 1155209) (lf 3375445) (lf 1155209) (lf 1155209)) (lf 26941055131685) (lf 120960574849172) (lf 69826572574823)) (node (node (lf 1220629) (lf 3539315) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 68725987057693) (lf 7986798679)) (node (lf 8117288054694580748428) (lf 1581121) (lf 123709890961617) (lf 3162371)) (node (lf 1351717) (lf 181426532859980) (lf 128108608659657) (lf 3375401))) (node (node (node (lf 1188989885655154697) (lf 3211615) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 1062946280693858444) (lf 53332287348821) (lf 140203773485231)) (node (node (lf 1677910035) (lf 3473791) (lf 1677910035) (lf 1677910035)) (lf 1396149973103722518) (lf 123709890863261) (lf 114852675792889672121417788)) (node (lf 12819112095) (lf 55531042054213) (lf 6913024035) (lf 3227913)) (node (lf 1876133) (lf 14027432077) (lf 8255299691) (lf 3178801))) (node (node (node (lf 11611119757) (lf 3391845) (lf 11611119757) (lf 11611119757)) (lf 12819226795) (lf 123709622493385) (lf 141303419363565)) (node (node (lf 31338296188949) (lf 1736788) (lf 31338296188949) (lf 31338296188949)) (lf 4362575917) (lf 69825498701855) (lf 141304358887647)) (node (lf 35736342732825) (lf 179227241021511) (lf 129757741613220) (lf 3424531)) (node (lf 57728185999399) (lf 132505178579145) (lf 62129722662989) (lf 3440961))) (node (node (node (lf 5436219409) (lf 3244399) (lf 5436219409) (lf 5436219409)) (lf 62125695672337) (lf 14967087323) (lf 1007733)) (node (lf 50029725442067) (lf 8523358271) (lf 1144036915530088606) (lf 70926889394241)) (node (lf 123708011454623) (lf 128107668906183) (lf 1071984270166769830) (lf 3375389)) (node (lf 1044931881915957384) (lf 1744981) (lf 132507057823917) (lf 3490121)))) (node (node (node (node (lf 1220749) (lf 3490133) (lf 1220749) (lf 1220749)) (lf 59926403915789) (lf 103367511432038939215151126) (lf 69826438324271)) (node (node (lf 46731190542357) (lf 3219847) (lf 46731190542357) (lf 46731190542357)) (lf 132503030800529) (lf 68725718491165) (lf 8389615723)) (node (lf 1302559) (lf 96718788228421268288241696) (lf 141302345474209) (lf 3252619)) (node (lf 55528357437477) (lf 15705260236) (lf 128108608430249) (lf 3506473))) (node (node (node (lf 13490266249) (lf 3318163) (lf 13490266249) (lf 13490266249)) (lf 7449485359) (lf 53332287348761) (lf 1144045712696983726)) (node (node (lf 5838725143) (lf 1245208) (lf 5838725143) (lf 5838725143)) (lf 11437512784544570589206) (lf 139103053717661) (lf 17181941996)) (node (lf 14966579355) (lf 1459221260487196741) (lf 59930162520133) (lf 3162383)) (node (lf 3154452519) (lf 1712209) (lf 16040960235) (lf 3424567))) (node (node (node (lf 1302673) (lf 3539301) (lf 1302673) (lf 1302673)) (lf 16040583343) (lf 1008925627905638600) (lf 141303419347177)) (node (node (lf 84628054252196339615170568) (lf 1867876) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 8389107757) (lf 12913288357932669026334) (lf 140754602934462)) (node (lf 53330676293661) (lf 15436677319) (lf 61029942616103) (lf 3277079)) (node (lf 57727112224777) (lf 132506252353737) (lf 68726792429645) (lf 3547567))) (node (node (node (lf 14026940557) (lf 3342703) (lf 14026940557) (lf 14026940557)) (lf 62126769446929) (lf 1810525) (lf 974947)) (node (lf 10404368998033204142098) (lf 516127) (lf 53332690051105) (lf 141304359002305)) (node (lf 123705863938193) (lf 114912455598217) (lf 62129454243941) (lf 3522847)) (node (lf 3154485291) (lf 51133264076869) (lf 139104127590605) (lf 3244363)))) (node (node (node (node (lf 1613973) (lf 3424599) (lf 1613973) (lf 1613973)) (lf 90673421238059478307651596) (lf 122610110881991) (lf 13503584176538450182190)) (node (node (lf 117108525703317) (lf 3441021) (lf 117108525703317) (lf 117108525703317)) (lf 8855234388183685070992) (lf 123709890977949) (lf 8523833435)) (node (lf 6375612447) (lf 140750441922736) (lf 9445746397716005191840) (lf 3326211)) (node (lf 11611218085) (lf 7315529805) (lf 132506789159081) (lf 3326251))) (node (node (node (lf 1155085) (lf 3440993) (lf 1155085) (lf 1155085)) (lf 7449468967) (lf 48933972287513) (lf 62129722499121)) (node (node (lf 117658348617879) (lf 1376296) (lf 117658348617879) (lf 117658348617879)) (lf 3825541145) (lf 9298167940976811278492) (lf 69827243663455)) (node (lf 8191210140627843104918) (lf 125908377215173) (lf 107598678076773038304280612) (lf 3293455)) (node (lf 6912598055) (lf 53331750395921) (lf 1941613) (lf 3359035))) (node (node (node (lf 1187857) (lf 3457383) (lf 1187857) (lf 1187857)) (lf 35737416622125) (lf 1794139) (lf 132507057660081)) (node (node (lf 720660063086346376) (lf 2064508) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723839311901) (lf 140202833862871) (lf 70927023841393)) (node (lf 53330676293649) (lf 40136939708425) (lf 108203214782563847118798886) (lf 3424537)) (node (lf 89464347790445215167578120) (lf 1008921229187940496) (lf 132507057873125) (lf 3227975))) (node (node (node (lf 11879587985) (lf 3457393) (lf 11879587985) (lf 11879587985)) (lf 106114751783085) (lf 68725718605909) (lf 811091)) (node (lf 15944730714125) (lf 8523341871) (lf 106389051217826615441096736) (lf 141304224686305)) (node (lf 123708011454617) (lf 8560262142083443769540) (lf 62129454243881) (lf 3391779)) (node (lf 3154468899) (lf 102762089264516544363790356) (lf 8855504637150434525356) (lf 3440973)))) (node (node (node (node (lf 22541666230281) (lf 3359067) (lf 22541666230281) (lf 22541666230281)) (lf 792728653582860428) (lf 118761685827734) (lf 140203907735783)) (node (node (lf 1286293) (lf 3359103) (lf 1286293) (lf 1286293)) (lf 1343636) (lf 123709890928845) (lf 2072701)) (node (lf 6375596055) (lf 140750441808032) (lf 6913040483) (lf 3514795)) (node (lf 15369314469) (lf 7315628109) (lf 1925227) (lf 3457325))) (node (node (node (lf 1207006483456327693) (lf 3539297) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 11879702695) (lf 119311441764505) (lf 111225898279995991998988336)) (node (node (lf 13745439023113) (lf 138550008840236) (lf 13745439023113) (lf 13745439023113)) (lf 1414197357364871194) (lf 53332690034775) (lf 115457138711704186634616894)) (node (lf 35736342749209) (lf 15369674949) (lf 107598678076773038304034852) (lf 3457297)) (node (lf 15436464295) (lf 62128917192721) (lf 68726792478821) (lf 3522875))) (node (node (node (lf 3288473609) (lf 3359083) (lf 3288473609) (lf 3288473609)) (lf 26941055115281) (lf 8255168603) (lf 9445818464107209818288)) (node (lf 972865490711117960) (lf 4362592287) (lf 140202699612319) (lf 70927023743041)) (node (lf 106113677910173) (lf 99135754527527676485877768) (lf 131407277777095) (lf 3195163)) (node (lf 792726454291169416) (lf 5704933395) (lf 130307900350637) (lf 3375433))) (node (node (node (lf 1812127763) (lf 3359091) (lf 1812127763) (lf 1812127763)) (lf 132504104607919) (lf 68725987057749) (lf 7852564565)) (node (lf 85837127663781805736280084) (lf 105565935485086) (lf 123710025212121) (lf 1157564759124345056)) (node (lf 2886000675) (lf 8560262142083443769480) (lf 57731139051561) (lf 3227943)) (node (lf 11678351531) (lf 102762974726248130400518164) (lf 1957999) (lf 3244369))))) (node (node (node (node (node (lf 1220745) (lf 3391829) (lf 1220745) (lf 1220745)) (lf 59926672416811) (lf 990910679573102740) (lf 62129856897071)) (node (node (lf 15944596496403) (lf 3252619) (lf 15944596496403) (lf 15944596496403)) (lf 132503030833297) (lf 68725718556749) (lf 974951)) (node (lf 990879889489084564) (lf 70922862583841) (lf 141302345474265) (lf 3187075)) (node (lf 24741763391523) (lf 1794253) (lf 128108608659625) (lf 3408169))) (node (node (node (lf 1188989886728896521) (lf 3244383) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 1433647) (lf 48934106603593) (lf 140203773452463)) (node (node (lf 2080579607) (lf 3506559) (lf 2080579607) (lf 2080579607)) (lf 1396180759832100902) (lf 139103322218653) (lf 114852565098911132447113276)) (node (lf 14966595743) (lf 55531042086981) (lf 13060772241828668530722) (lf 3326217)) (node (lf 1368103) (lf 14832738501) (lf 7449960491) (lf 3309873))) (node (node (node (lf 112711552966797) (lf 3424613) (lf 112711552966797) (lf 112711552966797)) (lf 16040452267) (lf 123709622493337) (lf 132507192107217)) (node (node (lf 84626873552489231146975240) (lf 1753174) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 4362575901) (lf 69825364451415) (lf 141304358887615)) (node (lf 53328528777241) (lf 179227241136199) (lf 1062977070777794724) (lf 3277077)) (node (lf 57727112241161) (lf 132506252353741) (lf 62129722662957) (lf 3473729))) (node (node (node (lf 82209907429036952849055752) (lf 3260783) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416572945) (lf 14832853147) (lf 958563)) (node (lf 6107144219) (lf 69823350956079) (lf 1843297) (lf 70926084087873)) (node (lf 106113677893785) (lf 119310502125705) (lf 127558852591782) (lf 3391773)) (node (lf 1044931881915941000) (lf 51133264076883) (lf 139104396091597) (lf 3539273)))) (node (node (node (node (lf 1351821) (lf 3539285) (lf 1351821) (lf 1351821)) (lf 90671650296583557193433100) (lf 103367511405016791359471638) (lf 69826438291503)) (node (node (lf 1243008891927830546) (lf 3375485) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 132504104607889) (lf 105180088500219139439820828) (lf 8389615707)) (node (lf 2214846491) (lf 96718788228421268288176160) (lf 141302345441441) (lf 3260675)) (node (lf 1315075283132653602) (lf 1679437) (lf 132506789388489) (lf 3522857))) (node (node (node (lf 110511187435657) (lf 3342687) (lf 110511187435657) (lf 110511187435657)) (lf 3154468903) (lf 48934106505241) (lf 1974385)) (node (node (lf 10256777031044749778962) (lf 94568469331996) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1396180759831953430) (lf 139103053652125) (lf 17181941980)) (node (lf 12819095703) (lf 117111747322053) (lf 55531981545509) (lf 3211535)) (node (lf 6912548903) (lf 53331750395977) (lf 15906726059) (lf 3473719))) (node (node (node (lf 1433745) (lf 3359079) (lf 1433745) (lf 1433745)) (lf 8781505959783715651750) (lf 977398781112287384) (lf 132507057856721)) (node (node (lf 84628054252200188107210760) (lf 1884262) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 8389107741) (lf 12913288357382577635358) (lf 1153061708313116862)) (node (lf 35736342700049) (lf 15436792007) (lf 61029808365639) (lf 3326231)) (node (lf 57728186064937) (lf 123709085524113) (lf 68726792429613) (lf 3178821))) (node (node (node (lf 10805715081) (lf 3375473) (lf 10805715081) (lf 10805715081)) (lf 91880723694654925561987088) (lf 53332555817045) (lf 974931)) (node (lf 14631026843) (lf 1040447) (lf 53332689952801) (lf 141304358904033)) (node (lf 123708011454621) (lf 128107668971721) (lf 57731273498697) (lf 3178785)) (node (lf 3020251171) (lf 51133264076821) (lf 139104127590573) (lf 3260747)))) (node (node (node (node (lf 1613989) (lf 3473751) (lf 1613989) (lf 1613989)) (lf 90673421238057828838834188) (lf 122060287959238) (lf 132507192090855)) (node (node (lf 1253525) (lf 3473789) (lf 1253525) (lf 1253525)) (lf 8855301943827497287824) (lf 139103053766869) (lf 1040507)) (node (lf 2080595991) (lf 140750441922720) (lf 9445746397716005126304) (lf 3350935)) (node (lf 125905692598437) (lf 5436448781) (lf 1049465172316979368) (lf 3375405))) (node (node (node (lf 24740957921293) (lf 3473761) (lf 24740957921293) (lf 24740957921293)) (lf 7449600047) (lf 53332287234073) (lf 111225898279995991999184976)) (node (node (lf 14362591383) (lf 105564659515436) (lf 14362591383) (lf 14362591383)) (lf 35737953443865) (lf 9298154428528259072156) (lf 69826438225983)) (node (lf 1318945) (lf 14295834821) (lf 107598382910851810972958756) (lf 3326223)) (node (lf 10847144907794660253730) (lf 62128917192777) (lf 62129722712165) (lf 3391803))) (node (node (node (lf 1140957193) (lf 3506535) (lf 1140957193) (lf 1140957193)) (lf 35737416622121) (lf 6376104027) (lf 9445818464107210014928)) (node (node (lf 972865490711134356) (lf 2080894) (lf 972865490711134356) (lf 972865490711134356)) (lf 68723570745373) (lf 123710025162911) (lf 70927023841377)) (node (lf 87046200935750735069642768) (lf 44535120437257) (lf 108203214755541699262988326) (lf 3473689)) (node (lf 89464347826474012186542088) (lf 1080978823225868432) (lf 139104396091627) (lf 3260743))) (node (node (node (lf 14027071633) (lf 3482023) (lf 14027071633) (lf 14027071633)) (lf 132503030849709) (lf 51133398294557) (lf 13651140118578578866258)) (node (lf 18143888187405) (lf 8523341855) (lf 106390194929471084095537184) (lf 141304224686273)) (node (lf 123708011454609) (lf 7969930299079227113608) (lf 57731273269289) (lf 3457315)) (node (lf 58827026554915) (lf 102762974726248130400632852) (lf 9298240007368015970476) (lf 3457357)))) (node (node (node (node (lf 40133852274697) (lf 3539291) (lf 40133852274697) (lf 40133852274697)) (lf 1062946280693907620) (lf 999917878962077846) (lf 132507192058031)) (node (node (lf 14295474325) (lf 3383707) (lf 14295474325) (lf 14295474325)) (lf 4228325415) (lf 139103322218709) (lf 114852675792889672658419804)) (node (lf 6375858207) (lf 1613893) (lf 7181475939) (lf 3547567)) (node (lf 1417381) (lf 100344827939109294114897932) (lf 7449976939) (lf 3522861))) (node (node (node (lf 1207006484530069517) (lf 3309923) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 12819243183) (lf 123709622509769) (lf 111225898279995991730552880)) (node (node (lf 31337759301653) (lf 1572928) (lf 31337759301653) (lf 31337759301653)) (lf 11585104751533024952346) (lf 69825498701915) (lf 115457138711704186097745982)) (node (lf 53328528793625) (lf 1630279) (lf 129757943210180) (lf 3490065)) (node (lf 1384489) (lf 12396644407632368042000) (lf 59930565189677) (lf 3350935))) (node (node (node (lf 5435957257) (lf 3441003) (lf 5435957257) (lf 5435957257)) (lf 62125695672361) (lf 6376087579) (lf 9445818464106941382832)) (node (lf 1269787) (lf 8523358271) (lf 140202699579551) (lf 70927023611969)) (node (lf 123705863954589) (lf 99135754527527676485861384) (lf 128108608413863) (lf 3244315)) (node (lf 1044931881915957412) (lf 6107619411) (lf 139104127639725) (lf 3408201))) (node (node (node (lf 5570224147) (lf 3391859) (lf 5570224147) (lf 5570224147)) (lf 106114751766697) (lf 53332555767837) (lf 8523800679)) (node (lf 85837127663781805736280076) (lf 139650863194286) (lf 123710025212113) (lf 1157564759124213952)) (node (lf 6644097059) (lf 8560262142083443753096) (lf 62129453998121) (lf 3260711)) (node (lf 128654538801323) (lf 120960776315076) (lf 62129856929895) (lf 3342673))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb1416d82630615 0xffa46cc8bb11a2 0x12f427b48db866a 0x120c27d48dd88e6) (w 0xb8c15448df8766 0x1552471c0ad11c3 0xe32303c1b50c0e 0xff2472c49b095e)) (q (w 0xa9a1fac3f50cd2 0x14a1fec1af0562 0x1e920afc16d02be 0x197a3d2c72d1116) (w 0x1a82473c3d3051a 0x221c3f648e98d22 0x23ae00183850e16 0x23b6026804f05f9))) (q (q (w 0xe32477c893100d 0x1f2a254c4970952 0x21dc42448f18e3e 0x1c2e386870a91e7) (w 0x2234397470d8006 0x23d6001804b0e12 0x23de07e80e301c2 0x1ea247cc8890f89)) (q (w 0x23f63e088fb913e 0x6bc18488ff854e 0x240634382b104b6 0x210c481c89f109d) (w 0x6340d785350aaa 0x2242482c6870a3a 0x24263e189079126 0xc32485c30d0d46)))) (q (q (q (w 0x54c485490d9212 0x243e10082209217 0x1982488c71d1019 0x6842a0491384a2) (w 0x81c18549158bca 0x13da48bc2bb0d42 0x1c5c39b4919890a 0x246e3ed87378096)) (q (w 0xaaa48ec46d0d3d 0x222c390491f8d0e 0x248602580270e5a 0x14a491c87d0ced) (w 0x122c351492582e6 0x24a644f888e924f 0x24ae33b86a310fa 0x1f02496c8930ea5))) (q (q (w 0x6bc2aa492f913e 0x24ce33386631263 0x228c49ac8891029 0x1eb644487ac926f) (w 0x1af415489399146 0x24ee15982e50152 0x13da49ec71f1151 0x161c2b1493f8982)) (q (w 0x214c44488a29283 0x1994331893a9287 0x251615b83109277 0x13da4a3c89f1139) (w 0x1eca4a4c47f029a 0x222442947b38e3e 0x1f2c49e86bc90a7 0x2276497889c8f97))))) (q (q (q (q (w 0x21c2497c94710dd 0x224c419493d920e 0x13dc448c8911297 0x20e641d8838929b) (w 0x254627b894f8f92 0xc4a47fc8ff0615 0x12b435749539212 0x255e250840092ab)) (q (w 0x1cbc4acc88d0fd5 0x1d424adc04b070a 0x1af24aec7a9113e 0x227c437495f85de) (w 0x258e47d878492c3 0x24024b2c9471061 0x21a43bf496785b6 0x25a6145865e8eff))) (q (q (w 0x211a4b5c443118d 0x25b63cd88479112 0x23124b7c3cd0a35 0x112c46449718892) (w 0x25d61e6837c92e7 0x25de1ec867d0ced 0x7724bcc5ef0d59 0x201a4bdc27f0326)) (q (w 0x1e624a5c4fb1296 0x22343ae47999126 0x25f626a841a8ebb 0x20d24bfc3d907f1) (w 0x25b429e47198e32 0x21124b6c5cf0432 0x260643888459126 0x14a4c1c6410a7a)))) (q (q (q (w 0x21dc3ce427984f2 0x1daa4c2c8970f3b 0x494029476b8e3e 0x20ec44c4987847e) (w 0x212443b880a9313 0x263619a85429317 0x263e18e81250629 0x264613f819303cd)) (q (w 0x1a824c9c877112d 0x1a8a4cac219130a 0x1a4435149978ce6 0x1a2c2e786a09333) (w 0x26761a4841c9337 0x1d343ebc8690fad 0xea41d386aa8e9b 0x26862f08540933f))) (q (q (w 0x1d9a4d1c5b50cb5 0x17bc2a047679126 0x14a4d3c1a1134b 0x258442749a9848a) (w 0x1b8423e84fa909f 0xbe417d805292c3 0x26b64a3888e9357 0x1b9446a49af8d7a)) (q (w 0x26a609289a89363 0x1fca4d9c4c10d79 0x12b420047178e2e 0x1b324dbc095136b) (w 0x1c743b449b989aa 0x1da616d82bc8e3b 0x10824ddc7eb0709 0x181431b49bd8692)))))) (q (q (q (q (q (w 0x270619a853e937f 0x79a4e1c24903c9 0xbbc15449c58516 0x222440449c78d06) (w 0xc3a4e4c8951013 0x9ec32f49cb9212 0x1a5c15d49cd8c42 0x1b0433586be939f)) (q (w 0x1b061ec840c8d7f 0xff634182e507f9 0x19024e8c68b0d41 0xe124e9c26d077a) (w 0x14a383c7070fd2 0x14a120c0750482 0x9f402949d587a2 0x26420149d7851e))) (q (q (w 0x276e2ea853e93b3 0x223a4eec27b00a5 0x24a43da49df91f6 0x2786172830a9253) (w 0x15824f1c4d1082d 0xcf42a149e58c2e 0xcec1c649e7833a 0xcd42c2854293d3)) (q (w 0x204644f881093d7 0x1ca24f6c4970809 0xe1401e87e91116 0xc2a3f4c3b3077a) (w 0x74a4f7c2e50dba 0x266a4f8c571035e 0x19c4350499b8cf2 0x242418549f38a6a)))) (q (q (q (w 0x1a4416d86a113eb 0x26be4d786a093ef 0x1a4436a82ef0d06 0x172c37189f693f3) (w 0x6bc15349fb84c6 0x16142b349fd8d0e 0xedc1ae49ff8692 0x58c4924a018afe)) (q (w 0x280e0058542924b 0x19c429a4a0583c6 0x23e43aa4a078d4e 0x282e19c85429413) (w 0x3ba3acc83b0eb1 0x90c10041298252 0x6b417582a6941b 0x28460238224941f))) (q (q (w 0x1c461c287110fdd 0xb1418547ef9042 0x284e14586609043 0x42250ac5870a81) (w 0x34250bc0df026e 0x286e21a8a198046 0xfd250cc1471431 0xc944bf4a1d864a)) (q (w 0x288625d84f4943f 0x14d250ec4311439 0x2872511c51d0b8e 0x54c0654a2588fe) (w 0x15e429e4a278866 0x227c43e4a29864a 0x1a141fc8977100a 0x14ca43ec51d07b2))))) (q (q (q (q (w 0x21143c349778a3a 0x24b649688069457 0xe12516c1450619 0xb1c51647ed8fda) (w 0x28be1db84fa945b 0x1e22518c8f90fc1 0x253c27d48f991f2 0x28d60468a189467)) (q (w 0x1e2251bc5830a81 0x23e40ed47899112 0x28ee0f788ea9473 0x12c3fc888b0e59) (w 0x1c6e38d878a947b 0x3ba3c5c0470445 0xa5418c412d825a 0x290628e8552947f))) (q (q (w 0x1d6a397c72f0095 0x22243aa471f8e3e 0x19e42e186a08eab 0x286621b8a188eb7) (w 0x13ea424c9931091 0x21242994993828e 0x1e963d2804a9487 0x9d4029426f84de)) (q (w 0xd042ab4a458506 0x292634482a8948f 0x24f43204a4b8152 0x14ca527c6a1149b) (w 0x27241fb4a51908e 0x295633d86a714a7 0x25da52bc4bb0841 0xb244fb4977864a)))) (q (q (q (w 0x29c05288f493ef 0x296e33983f694b3 0xc2452ec8fd1495 0xfda52fc2b305b6) (w 0x23aa530c67b08fa 0xdea531c5230a4a 0x20d427d4a658066 0x29a62d8865a94cf)) (q (w 0x1002535c49708d5 0x16d43584a6d8876 0x227c3d482aa94df 0x27c451585348f53) (w 0xc32538c51d0ae2 0xe12539ca4b11fa 0x121435147f38fe6 0x1c6440a4a758d22))) (q (q (w 0x18742b0471989ee 0x1c964438724902b 0xfca53bc0a50199 0x201e449831f100e) (w 0x1f4253cc0a90199 0x1c1400147d1910e 0x1b5c35e47059116 0x225434f4a7b8d16)) (q (w 0xa3401881e494fb 0x7fe2d881fe94ff 0x12ca540c0a30835 0x14fa259c4b9070e) (w 0x189c2b144b98b1e 0xedc3204a838372 0x2a1e1ec840e950b 0xfca544c66f07ed))))))) (q (q (q (q (q (q (w 0x1aa2545c6a30ce6 0x9e2406c80d1312 0xb644fe42798512 0xe9c1d083749313) (w 0x2a3e2328416951b 0x12ca548c0a301a9 0xe32259c16702ea 0x19841d58a938b5a)) (q (w 0xf6452a4a958cbe 0x2a661ec83f6952f 0xfea54dc1f30575 0x14e254ec31f010a) (w 0x105a54fc67507d6 0x3c425b4aa18692 0x162430e865e9547 0x2a9e34586bc954b))) (q (q (w 0x782554c5eb0cb9 0x21a43994aab830a 0x107e1a4841e8e67 0xc0a556c68b0d45) (w 0x1dba557c04f009a 0x102a558c72d1116 0x12a559c4f306a6 0x2a7c1f94ab19562)) (q (w 0x1324263895a956b 0xe841d5865c956f 0x2aee01980dc9573 0x1e5255eca530d45) (w 0x7e438bc3850e2e 0x1fac44688628f2b 0xbfa3f5c3850c22 0x1d7a17fc30100a2)))) (q (q (q (w 0xc0607680030e16 0x149c38a87bf1081 0x9dc029470b8006 0x227c4914277850e) (w 0xf3421f85108ebf 0x1d44c3484189aa 0x1ed644f87b49247 0x256a3dec7cd0f79)) (q (w 0x18dc320860104d6 0x2afe0d781d6930f 0xa560c32506b5 0x256441247098e12) (w 0x1ccc0254959870a 0x2b0e1a48a648e67 0x2b161ec80a90819 0x1a8a563c3490ac1))) (q (q (w 0x14742aa4ac994b6 0x7fa566c6051597 0x165453f41ff848e 0x181e3438606848f) (w 0x28a24e9c6e713a5 0x19a454f4a298cfa 0x2a7e2148ac494ff 0x259a482c5711209)) (q (w 0xb4c4fd4967858a 0x28d62188a3493f7 0x25b2471c68911c5 0x19f443e496d8cf2) (w 0x2ace2158ab290fb 0xa47bc2cb11ed 0x1c3c00147158e2a 0xe38980028e1f))))) (q (q (q (q (w 0x12a389c7310095 0x1cd4025472d8e5a 0x1cc639c80668097 0x19a39ac73f00cd) (w 0x1cec03347398e7a 0x1cee3a1808280cf 0x20a39ec7450105 0x1db409040838e82)) (q (w 0x1cfe3ba81828243 0x60a3a0c7770305 0x1e8c11c41838ee6 0x8e63d082388e87) (w 0xe7a1c2c7f10709 0x1fd41cf47458fee 0x1db640183e2873f 0x118a1f1c80107c5))) (q (q (w 0x20742314773903e 0x149e41f852688c7 0x16aa3bac8610b55 0x217c2d5477790ba) (w 0x1e8643f86768b57 0x19da3d1c8810ced 0x220c33b47f1910a 0x20e44f80828cef)) (q (w 0x8e20c1c89f0305 0x227c2314239913e 0x1dde44f877688c7 0x21523f1c8770fc5) (w 0x21dc43a47f590ee 0x1ce643b87388fef 0x1d0a3a0c8770e81 0x21dc3a2474390ee)))) (q (q (q (w 0x1f9641d87e48e8b 0x1cd2400c83b1031 0x224c3db47359076 0x1cee449873a8f6f) (w 0x1e8239fc8930e7d 0x22243f047a19126 0x1cf6444873c8fc3 0x1e7a3d1c8890f45)) (q (w 0x1f343c7479f8f9a 0x4863e681208f1f 0x1cb23e6c88b1045 0x2234384472d9116) (w 0x200e44689ba8e13 0x1d2a3eac8870fa9 0x221c3be474b910e 0x2066443885a8efb))) (q (q (w 0x219a1f1c88707c5 0x21a4387481d90d2 0x1f6641687d88e1f 0xa40fc82d1055) (w 0x20b40254003905a 0xe1641683848097 0x1caa393c7bf0e4d 0x1efc3a7472b8f7e)) (q (w 0x1d8e3df87628e9f 0x1c523c1c7bf0f05 0x1a2454f47158f7e 0x208e2ec838c8f7f) (w 0x1012415c51f0ebd 0x20ba416c3ab0752 0x1bbc330483b8e6e 0x16e44ad483f87a6)))))) (q (q (q (q (q (w 0x188c2b0485584b2 0xa9c33582ba90b7 0xa9a42ec1ad03da 0x6340ed485f8d06) (w 0xdc1dc873490c3 0x219e02682948e6b 0x7bc153866d0e7d 0x217452c81a9030e)) (q (w 0x344011801d1172 0x23ec3da87550196 0xc343e087c30f8a 0x2340a2886985b6) (w 0xb1c16288ae90eb 0xac415988aa90ef 0x220634b86bc90ff 0x12ec26a88d70d06))) (q (q (w 0x28c4e388d69107 0x220c28a84190dd6 0x231c46488cf0692 0xb6c4b388c311aa) (w 0x23ec2198429086a 0x51418987c1128e 0x98c320488584b6 0x63433e8a22910f)) (q (w 0x222e48d83469113 0x22360d4818703ad 0x29640d6825303b1 0x227e3c488729127) (w 0x97c32048ab8c82 0xedc3aa8a66915f 0x1ec4400840e9173 0x3344ae89c69237)))) (q (q (q (w 0x19f42e389049377 0x6a452c4a238c0a 0x1ed4153885d14cf 0x23d254fc01d11f6) (w 0xdc47b4ac583da 0xa9c42e81010352 0x1d4c47d87b50ece 0x198c5444acf8ea2)) (q (w 0x232454f847f1513 0x1d5421f80d10196 0x1f0c3e288c711de 0x21d41858a5f0f82) (w 0x22cc16d808d028a 0xad4211887704b6 0x2b46175885c90eb 0x299a569c0231375))) (q (q (w 0x10dc5004a67835a 0x299c42f4a018046 0x2a2415348cb9196 0x74465847f14ce) (w 0x232e04680d10196 0xad44e38a67054d 0x28d2544c2ef0d06 0x51c23f84331172)) (q (w 0x208612d88209173 0x1f0a56ac8fb13f9 0xc2c15e8ad78f6e 0x132a56cc25b058a) (w 0x740a78739077a 0x207439988250c22 0x3b401a87610eba 0x37c22f81f30212))))) (q (q (q (q (w 0x96c1628ad9139e 0x13ea40ec69701e2 0xedc50d835f07e2 0x2b6621980230afe) (w 0x1af405280a71039 0x1a0c34b89c70d76 0xb1442e89fd1496 0x54c56c481d85b6)) (q (w 0xc3c981f895b3 0x2b0256ec5a715b7 0xecc4ad4ac18afa 0x2b8605189c695bf) (w 0x169c025886b0c21 0x2b962e38a2895c7 0xa74085821b0d61 0x90c10e421b813a))) (q (q (w 0x17f42b481bb047a 0xd24134857b0c72 0x233c46188d1119a 0x16d42f485ef118e) (w 0x1ac452589fd1436 0x3447d87550fee 0xa743e087c50f8e 0x67c0a2808d145a)) (q (w 0x231443f821b1166 0x2b9e46a82db115a 0x296433581ef0575 0x289c068801d153e) (w 0xb1416d88fb10ba 0x217621981530f6a 0x21414e800f0215 0x235c37588c910ba)))) (q (q (q (w 0x23ec3e386af103a 0x1d543e089470f6a 0x207616d88210f8a 0x28c46488830831) (w 0x21a4065885d0692 0x22cc0a2808d110a 0x231c467881d10ea 0x251c3aa8a4b13fa)) (q (w 0x20843e087c511f6 0x21fc57388bb058a 0xb6c45688c511aa 0xa9c49c86ba8833) (w 0x207634181ad0c12 0x76a42ec3dd07ed 0x15ec544801d04d6 0x51c4654869856a))) (q (q (w 0x21d621984e7056a 0x21fe12e80370431 0x20e1ee80a50105 0x220e0f785250305) (w 0x11bc26284eb130d 0x19d445183f70d7a 0x14f429a87ad064e 0x2074219868310d2)) (q (w 0x15ec33e82b50d2e 0x21bc42188050f0a 0x221600e8a5890d3 0x232e15a80d10196) (w 0x86e45d821b1165 0x34406581891109 0x2074219875110d2 0x51c04682b50d2e)))))))) (q (q (q (q (q (q (q (w 0x28c25d89bc910b 0x1af44638987919e 0x251c52589fd138e 0x22e4461888511f6) (w 0x16d42f788cd0436 0x234437c88c9056a 0x235c34b86830dee 0x86e45d88bf0dda)) (q (w 0x180426283bd12b5 0x1eb425f88a30d76 0x21d446f84f709f6 0x1a0c3a888051062) (w 0x51c15a881d0866 0x86c358487588fe 0x15841a488c28437 0x232a442c56b0afe))) (q (q (w 0x74c32081a909de 0x181446388cf110a 0x1af435d84c10bfa 0x1e143a88683056a) (w 0x15fc0ed488590de 0x27fc4618a278046 0xa9c46388cf034e 0x22a43d98a4b13fa)) (q (w 0x1a0c43488cd110a 0xad434b881d0866 0x13bc32048698f0a 0x26ec45181cd0d7a) (w 0x5445448a590f5a 0x1a0c43481871196 0xad434b881d0866 0x736437875104be)))) (q (q (q (w 0xecc00e81510e71 0x12fc26287f30e26 0x1ebc3d688a30d7a 0x2f41de873089df) (w 0xad44e38a890176 0x1c5438684ee8e63 0x1edc16181ef03e6 0xd406f87310f56)) (q (w 0x214044810b020e 0x1a5c40e8683039a 0x23aa0e6c25f056a 0x3443ab87390072) (w 0x97c00e8151077a 0x271c05284331512 0x20dc27d4039856a 0xef43f9873908f6))) (q (q (w 0x42c5448715006a 0xe404280bb017a 0x2940d484bf0c02 0x271c15386bd0d76) (w 0x1a0c0e688fb128e 0x97c15a86970866 0x32c54f80d08073 0x51c23f8875159e)) (q (w 0x1a0c15a82cb011a 0x3420e6c4330d2e 0x256a277c01d02a2 0xe2398c4bf098a) (w 0x86c0e688b314de 0x1bb446b86f711a2 0x22b445f86f91192 0x3b41614039918a))))) (q (q (q (q (w 0x1ccc3c9876103f2 0xe435741cd8096 0x235c37683168073 0x22fc01c82d905de) (w 0x14742ab40398832 0x10663f088728437 0x1a1c0d785710435 0x1c4c3ea83448437)) (q (w 0x13343e6876e8e73 0x115c00e811502b2 0xfdc06680cb0f7e 0x1ec447787591002) (w 0xf6421482b50f56 0xe446a476f8152 0x19fc30286ba8073 0x20de34089b28f27))) (q (q (w 0x1cc2434c6011005 0x1fca43ac3b9075e 0x1c54442c46f08f6 0x171c1db89829367) (w 0x24dc205498384be 0x92c0dd49378d72 0xd244ff8a9f8ac2 0x1d5415b8ad8959f)) (q (w 0x1f2441c87c50fc2 0x2b9e34b879295b3 0xfda574c697106d 0x2bae219808d08fe) (w 0x1d424c0c9810c71 0x5144584aed9022 0x63429a48b182a6 0x1a5c16f883695df)))) (q (q (q (w 0x1d4c4778a1c95e3 0x2bd642287de95e7 0x23423f8af31469 0xf0438387f8946b) (w 0x1c1e383872895e7 0x28b257bc0e30581 0x1bac4644af985be 0x232257ec8d715f7)) (q (w 0x24bc31c4aff8a26 0x14402682969603 0x2c1634088c69607 0x2c1e19885850a7d) (w 0x1af225cc3310971 0x16dc31c4b0985e6 0x11bc1fb4b0b8c02 0x147c29a4b0d87b6))) (q (q (w 0x19fc35c45b78b6e 0x28ac0ea4b0f8c0a 0x54c56c83129623 0x2b9a56cc269056e) (w 0x1dfc3b04b1385be 0x5f422f80ed036e 0x1aec05280a7046a 0x273c15e8b130d7a)) (q (w 0x1ed44a389c7054e 0xb6c18687c111f6 0xa723b0c6970d06 0x1e8c451477f833e) (w 0x2c5e2fe8562962b 0x200a01cc0391169 0x2c662db853d064e 0xbc458dc6090d75)))))) (q (q (q (q (q (w 0xecc4344b1d8d2e 0x1d7a434c6410c72 0x2c7e0c4852114fe 0x2c8634b84c51611) (w 0x1af20accab102b1 0x2c22591c113022a 0xfda584c697023a 0x32a592c3db08ae)) (q (w 0x32a593c13d023a 0x2ca634b8b231612 0xc32595c5ef0d61 0x2b3a596c13d05ba) (w 0xe641fc4acf8b0a 0x2cc64018b2f87ee 0x2cce1c9839107e9 0x208259ac46f09ed))) (q (q (w 0x180c3f64b3785be 0x2ce6384870d0e5e 0x2cee163814d0619 0x190443483bd0e5d) (w 0x2cf60a584fa90d3 0x1cba59fc1890a69 0xc625a0c2f705ea 0x17b41c64b4384a2)) (q (w 0x740a180d0968b 0x2d261e38516968f 0xc325a5c25d03b5 0x12ec35e4b4d82a6) (w 0x8d451e83be969f 0x23aa51ec6390c82 0x17144014b518112 0xaa258cc5b71632)))) (q (q (q (w 0x1f342674b5385da 0x169c0fc47cf8f9e 0x2d5e022801896ab 0x6425acc14f0e25) (w 0x299c15441918ef2 0x6a40e94779854e 0x2d763868b5b830e 0x14525afc5ff0aa5)) (q (w 0x16142a04b61887e 0x2cfe2908b3e96c7 0x2d9613580630c81 0x121c5b3c5c90d3d) (w 0x2dae08b82bc96d3 0x1aea247c7ef091d 0x29c06747ef8c02 0x53c1894b6d827e))) (q (q (w 0x183435d4b6f84ce 0x2dc60d0829c8c1b 0x9ca5b9c3db07e5 0xbbc16142738f4e) (w 0x2dd617786ba8587 0x42a5bbc09d0539 0xb9c1854b79808a 0x2c6c4ad4b7b84ae)) (q (w 0x2d8258dc8031682 0x14843864b6189aa 0x18643644b7d8fda 0x646382819096ff) (w 0x2d4a382c6750aad 0x147c2994b53814e 0x2e0e08880cc9703 0x249a5c2c10f0579))))) (q (q (q (q (w 0x74a5c3c691059e 0x1e825c4c235045a 0x14843d04b8b87ba 0xb745c2830c971b) (w 0x44408e84f6970b 0xc7414189aa971f 0x2145b84b91862e 0x2e4e30d865c96e3)) (q (w 0xfca5cac51f15dd 0xfd25cbc8951012 0x1c4a5ccc8951012 0x2b9a5cdc2ed05d6) (w 0x2e7617789fd1272 0x242e33d847d1215 0xfe25cfc43314c1 0x61433a829d010a))) (q (q (w 0x2024423853d0a66 0x2ba449c8a4a9743 0x25825d2c2ef1747 0x2e9e21a83b7028e) (w 0x2ea6070813901f9 0x25825d5c5a30ebd 0x2eb621983bd02a2 0x2e9a54cc4291531)) (q (w 0x2e9e33d8b871122 0x25fa5d7c7e31015 0x69414e497f8852 0x2ece0d085429763) (w 0x293a5dac8010f61 0x1a8a527c5cb04be 0x19ec1ed8475172e 0x2340a28a1a976f)))) (q (q (q (w 0x1d8c3f94bb9856e 0xaec15e85a101da 0x2ef615e807d1777 0x2efe299867507e5) (w 0x2bba5e0c3250afa 0xa1418e4bc38b9e 0x2f1e12e8a58978b 0x6bc44682ab03b2)) (q (w 0x2f2601185770d0e 0x2342458b99170d 0x2c7c38a4bcb8cf6 0x16f433783dd0fe6) (w 0x2f045db83f30b9a 0x223c192857d143a 0x1a8c44a88471012 0x2c7e218847d0cf6))) (q (q (w 0x1ae25e6c2b51749 0x1a825e7c6810982 0x173c5e8c8f3112e 0x1d5441a4bd39786) (w 0x274449e863897ab 0x2f2615a8bc897af 0x1efa4a9c9530d51 0x105a38cc4330e32)) (q (w 0xf2c5544bd989aa 0x1ecc4fe4287850e 0xac42ab88591553 0x102a5edc687035e) (w 0x2f6c33a89fd176a 0x1e125edc6870aee 0x27c60c689f115aa 0x63412f85c714e1))))))) (q (q (q (q (q (q (w 0x2e562df8b9497bb 0x15842b4858d0375 0xffc00a840097bf 0x2f8e3fa87ae97c3) (w 0x2baa5f2c1230165 0xc7c1bb4be78cea 0x2d3636f8b4c97d3 0x1efa4eec28d13b9)) (q (w 0xd0a5daca4b176a 0xf742ab87090fa6 0x1b2a5f5c66f07b2 0x1a825f6c2490496) (w 0x98c2e5830f1212 0x122c5298b8697df 0x1f1a529c67b011a 0x2fc618786410fee))) (q (q (w 0xb8c5f9c1410619 0x2fde3d1889497eb 0x106a51cca390625 0x100a5fcc0a30976) (w 0x277c1554bfb867a 0x2d162ed8b4497fb 0x215a171c2e311e9 0x23f41884bff9002)) (q (w 0x30062f086ac91fb 0x32a5edc34117b5 0x181c52c4c03828e 0x103457680ca980b) (w 0x302613489ee980f 0x5141fb892d0195 0x21343c78a26925b 0x14cc4c583f29817)))) (q (q (q (w 0x303e12d89f0981b 0x102c608c8ef1025 0x332609c3d907ee 0xc7260ac2ab12ba) (w 0x1b6c4df4c178512 0x102c3398bce937f 0x215c42988011146 0x12a435748578aa6)) (q (w 0x306e35685d71833 0x18e24a2c1531289 0x15fc31f4c1d8b8e 0x253c1884c1f876e) (w 0x308e33787789843 0x30962068673106d 0x2d343e08811128e 0x14ea613c42d0dbe))) (q (q (w 0xef456f4c298cea 0x30ae34a86b895bf 0xc42616c69512b5 0x102a617c2e704b2) (w 0x1a4c6164c3187b2 0x1cb4394803c985b 0x30d600b853e9867 0x1eb440088a31849)) (q (w 0x1a4c35d4c258f62 0x2ca61bc63315be 0x30e620e84170262 0x13e261dc0850805) (w 0x19343584c3d876e 0xb4c1854c3f8d5e 0x310e18f85329883 0x31164e882e51219))))) (q (q (q (q (w 0x2b32623c09b17f5 0x18145204acd8ada 0xfca520c56d0cfe 0xffa624c8391566) (w 0x313618f8c4b88da 0x24625d7cbaf06bd 0x16bc1004919828e 0x6540228225043a)) (q (w 0xedc2b989be832b 0x2c00b81e2989f 0xc3450480ce98a3 0x31564a38a7a98a7) (w 0x256a4a6c94d0d45 0x1a8262bc6090c02 0x21544ad8c598d1a 0x16e462c485584b2))) (q (q (w 0x316e338869e98b3 0x256a526ca4d0d51 0x26fa25ec4c3097a 0xd6262ec69f127a) (w 0x255a57ac53315ea 0x21c3864c5f813e 0x190420c835e98c3 0x318e23a895a8833)) (q (w 0x1aea632c0890e11 0xd045434b019602 0xab2633c6870152 0x23aa156c6bb1272) (w 0x13da634c5bd0312 0x6ea4b2c6bd12ca 0x11f427b4c6b8492 0xad46114c6d8866)))) (q (q (q (w 0x31be3d982aa9847 0x155a638c6871036 0x103c33a82ab17c6 0x2a4217834118e2) (w 0x20442084c718d0e 0x31d65ea80ce98e7 0x31de0d681a911e9 0x33c32087f70ead)) (q (w 0x292a63cc15104d6 0x1c7c3d980cf0226 0x265c5cf4c7b8152 0x241c477847d0dca) (w 0x278636c89e0932f 0x31f634685c10d41 0x1a9a63fc9ad0d75 0x23bc1f98c818ce6))) (q (q (w 0x19c43534c83920e 0x1c16382840a990b 0x187436481330d95 0x135437786c8990f) (w 0x322e2c188149913 0x27565528c8713a9 0x30c2646c2811421 0x185c2b14c8f867e)) (q (w 0x324e14581de9923 0x80264ac617158d 0x325e112821d0bb2 0x12be25785e70d61) (w 0x14fa64cc5831229 0x8ac2aa4c9b8b06 0x48c06c4c9d845a 0x18142aa4c9f81ba)))))) (q (q (q (q (q (w 0x2df628f8b7c9943 0x13da651c1a703b9 0x14ca652c473097e 0x1a82653c3f90cea) (w 0x1a7a654c68d0b7a 0xcdc2014cab94b6 0x25be222896e995b 0x342657c2cb0579)) (q (w 0xe32658c023086e 0x32d62f38cb38bae 0x215c3388675126d 0xd04340842b0982) (w 0xd9e1b3834a90af 0x2a6249bc4851299 0x1c06d4cb78916 0x277c3514cb981ae))) (q (q (w 0x15a265dc2c913fa 0x134c3664cbd8c2e 0x330633d89fa997f 0x1dda661c6df106d) (w 0x79a319cadf0c66 0xcc0f340318062 0x331e5dd89d0998b 0x266a664c2ef055d)) (q (w 0x24e441b4ccb920e 0x1a0405482ef1992 0x2e1e33d8b86999b 0x19fc5664ccf920e) (w 0x14742b68534959b 0x334e33c85c319a3 0x335617c86210d95 0x2b9a66bc5cd0fe5)))) (q (q (q (w 0x30443604cd985de 0x1b0405f8a9899b7 0x20c4419881111de 0x19ec55e40bf89ee) (w 0x19ec23e80be957b 0xb4c4cd40bf885a 0x30466d8a6099bb 0x2fe1ec80bf018a)) (q (w 0x2bc2060c19b1341 0x31636f8697162a 0x234245880d07ed 0x170c5eb480d8cf6) (w 0xbbc57449a18cf2 0x1a0426080be94c3 0x2ba60ce81e6817f 0x19fc173860f0d75))) (q (q (w 0x183e49e869e85cf 0xde258ac5cb13a1 0x2fa66dc02d0672 0x18e205fc42d0dae) (w 0x1994352484f909e 0x240f246a58d52 0x2f4466946a983be 0x22443524cdf8b86)) (q (w 0x22460a3848509f6 0x14cc670c8490d49 0x100c200831f08da 0x12ac24c838c99c7) (w 0x23bc4838a8a99cb 0x11f467089769517 0x19f44bb4ce18cf2 0x339e24a846a92ef))))) (q (q (q (q (w 0x22544048847177d 0x1b844484bbf8d4e 0x2fc2674c437076e 0x2fc63738153076e) (w 0x29525d3c6e1174d 0x33ae1ec848b011a 0x16ae2ff81f30b55 0x14e2676c8010ced)) (q (w 0x23aa677c3250cfa 0xee41af4cf18646 0x15bc28e8a4699e7 0x33d600b8404948f) (w 0x13ea67bc3b909f1 0x1a9a67cc3b902aa 0x7cc3bb4cfb920e 0x332e66588a099fb))) (q (q (w 0x1a8267fc9ad15cd 0x2345124d018cf2 0x51c23f894b1a07 0x341600a85429297) (w 0x15cc30286db10ad 0x2ebe5d783f290af 0x341e42988a315cd 0x1512684c5db0d59)) (q (w 0x164c29f4d0b867a 0xd9420d4d0d866a 0xa2401843658842 0x14742b785348063) (w 0x18ce31a86329a1f 0x36a31ac57718e1 0x6bc31a4d11816e 0x282650480ca8c6b)))) (q (q (q (w 0x32ea689c8490d4d 0x300a65dc69105b6 0x1a92601c0a9085a 0x177c3564d158dc2) (w 0x346619a84029a2f 0x74a68dcc9f016d 0x11942724d1d8f1e 0x24b6245892c9a3f)) (q (w 0x292c690c7b30fe1 0x15d413481d29a47 0x1fcc1a18b5e9a4b 0xf6c1ee87150fb6) (w 0x2d7e2f08c9a8fb7 0x2c4a64ac5891929 0x1b7c5784b138dba 0x12e62f184b895e3))) (q (q (w 0x332264dc6f119a9 0x164c66d4cc98d06 0x25de2b7897699ab 0x18d2654c6791951) (w 0xadc5b74635856a 0x2da633d8b6896df 0x2f0a5dbc68f176d 0x1b746174bc38cf2)) (q (w 0x32362f58c8c985f 0x29d2633c42718cd 0x17ac4114a75859e 0x1cd60a587348bd7) (w 0x2b6201cc1bf0071 0x19ec4cb48238dce 0x2b6633d8c82932f 0x33324a5c4351295))))))))) (q (q (q (q (q (q (q (q (w 0x19ec5454c838d2e 0x333633c8cde9517 0x2f5a4d0c6d51341 0x19e45e94bd78daa) (w 0x2fbe3718bee97a7 0x242a5e0c67d1781 0x1b64622490b8dca 0x336e2b78ce0988b)) (q (w 0x329a655c67b1955 0x1a040624ca78cfa 0x32ee1588cba818b 0x2c624c1c57f1305) (w 0x19f45d04b198cfa 0x309e2608c269743 0x24b25dfc67b177d 0xad43bc492d8cf6))) (q (q (w 0x2d7615a8b5c8ef3 0x2faa3b0c6dd0ec1 0xef463c4beb8cea 0x337e33c8ce298f3) (w 0x2152434c6db10d1 0x1b6c61b485584da 0xa4c0278298986f 0x17cc1c485fa8527)) (q (w 0x1fe430283c08533 0x1f541a283910e5a 0x13dc27980630e26 0x20dc11b86c10236) (w 0xfcc44c88391566 0x130420588951012 0x109440883d90d02 0x1a8c4478947179e)))) (q (q (q (w 0x11f433d86d70d16 0x20e04480828be7 0x260a2fdc2d317dd 0xac45ed46c1831a) (w 0x2ace3408c269307 0x1d82496c08d1259 0x7463c47618566 0x2c6e3418b1a979f)) (q (w 0x2c5a42ac6e310a9 0x15f44304b17834e 0x25764ae82a890c3 0xe320abcab102ad) (w 0x256a558c5e30baa 0x274435185cd08e2 0x1f025edc68b1952 0x1ab25f7cb4d18aa))) (q (q (w 0x126c6594c278bae 0x1aba257c6ad095e 0x17542a04c558936 0x23bc4838caa98f3) (w 0x173c1928bbe99c3 0x349e025886a99c7 0x34a60a8801d019d 0x34ae35e82370d71)) (q (w 0x19e42e7818d1329 0x34b623e83f4932b 0x34be32f83a30cb1 0x1b02698c33d0809) (w 0x1aba360c67d064a 0x18144c04d33894e 0x2176044885c9303 0x234242fc2ef10bd))))) (q (q (q (q (w 0x34d646b88c90dde 0x34de331866b0d41 0x34e635683ab0d5d 0xe3269dc5c30a79) (w 0x20da69ec5dd0be2 0x128428948378d16 0x23442e188d48a27 0x19b41534d3f919a)) (q (w 0x350e049829c9a83 0x266a4c0c98119a1 0x33461698c411212 0x1eaa47fc1a711fd) (w 0x2941554d458f6e 0x278448489d09a8f 0x16440cd8c929a93 0x352e133830e9927))) (q (q (w 0xa726a6c0a30841 0x6bc1524d4f8326 0x354e0aa87369aa3 0x1a7a6aac5210305) (w 0x170c1f989c99392 0xa726abc67b064a 0x1c940124d59812e 0x35762368a6e9ab7)) (q (w 0x256a6afc5cb0d41 0x31dc1554d618726 0x3596134830a9ac7 0x102a6b3c5c90d49) (w 0x272c3524d698682 0xc3bd818e9397 0x1a2c3708c5c8007 0xedc2b9847d0cf6)))) (q (q (q (w 0x15ce21e8c46831f 0x35623bdc5b91635 0xef459e4c5d8332 0x30962608c24967b) (w 0xe4e27b839309f1 0x231445984ad11a9 0x35ae19a84069ab3 0x231c46189ff1199)) (q (w 0x10d446149ff919e 0x124c68b838c9adb 0x2bba6b7c6af0946 0x14d26b8c5c70af6) (w 0x198c6b84d738af6 0x10ec46d4d718cda 0x35de19b83749aeb 0x2a346bcc4650719))) (q (q (w 0x32542c48349082e 0x1cc03c81e49af7 0x35fe4e48b9e9afb 0x123a6c0c8f30a65) (w 0x119c0774d838b9a 0x133a077c1030216 0x158a22bc4fb08ae 0x1b9c1894d858c3a)) (q (w 0xc326c3c26302a6 0x46c0674d898dca 0x28be3738a2e8237 0x35fa6c5c62100a5) (w 0x195a6bfc47d0dc2 0xd6a6c6c5e7078a 0xcdc2034d8f9116 0x20562c488149b23)))))) (q (q (q (q (q (w 0x364e30e85890cad 0x151a6cac61d1911 0x255219dc33b0be2 0xf042794d978dda) (w 0x366e21f85189b33 0x1aba6cec9e90a85 0x1a144674d9f8dd2 0x178c1c64da1918e)) (q (w 0x36962ed85449b47 0x1b226d3c6e311a1 0x2544594da98dd6 0x11b424284011b57) (w 0x36be1348c1e9b5b 0xc4a6d8c02f00a5 0x1f343944db3929e 0xe3424883fe8e53))) (q (q (w 0x17c62a285f10bba 0x23d23e6c49d0719 0x96418548f583de 0x65c4d2425985c2) (w 0x26960488b56832f 0x22ca5abc13305f9 0x1e41ea4db591ca 0x2b1c32b8659133e)) (q (w 0x1b226dbc58316be 0x17ac45d4db989b6 0x36ee00584028bd7 0x36f60b8816100a5) (w 0x352002c00501a9 0x15126dfc01b010a 0x370e19e8dc18346 0x19826e2c4db0da1)))) (q (q (q (w 0x25cc4614dc7851e 0x36de2f08db69b93 0x26d2582cb0511ad 0x2dac5de49b5813e) (w 0x2cec44e8af096d7 0x23bc4008c48977b 0x31261ec88a1114e 0x1fac5bd88f91711)) (q (w 0x2406a48f98d76 0x5c51b4dcb824a 0x13da5afcb5f0bc2 0x1c044bc4dcd8282) (w 0x23bc55a8a1c9b9f 0x1c0255ac325108a 0x374635786b10bd2 0x2ad404581890e19))) (q (q (w 0x374e23f88ef144a 0x2fca6eac4c11861 0x11bc40142e985d2 0x1e021c9c4f70726) (w 0x52438947d98fb2 0x52c67b4bf38276 0x53416a893699ef 0x376602d81569baf)) (q (w 0x1ac435785e10e01 0xc3413381569bb7 0x19f44664ddd8616 0x19c435a85549bbf) (w 0xb9c30587308d6b 0x10826f0c6df0d76 0x1ee26f1c673169e 0x12fc59a4de58f46))))) (q (q (q (q (w 0x379e260840c966b 0xdd26f4c0931165 0x2f0a6f5c3350b1e 0x373a6f6c51d0ae2) (w 0x10944a44dcf96be 0x287e33e8a1e9bdf 0x23126f8c56f1185 0x68c4d24df3884a)) (q (w 0xeb45f441a38672 0xda61b4834c934b 0x100a5f4c7df06b5 0x1141124df5802e) (w 0x22ec2f281a11bef 0x22ea6fcc25104b6 0x377c4624dfb808a 0x14e456a88429bbf))) (q (q (w 0x23346ef83250a3a 0x1cba6fec577118a 0x200c1888b8904ce 0x147c23d84ed0d76) (w 0x1b7c29c8ab50ce2 0x131425f8325108a 0x1fac11381ba9bff 0x11bc33888f8844f)) (q (w 0x2ad45ca853908f6 0x1f043e18947108a 0x96c0c686c10616 0x23e62be83250dbe) (w 0xa9c15480ab18ed 0xd140478c129c03 0x1c2438787d30e8e 0xa9c15481a90156)))) (q (q (q (w 0x381644e88209c07 0x360640586711b01 0x310254fca9f0acd 0x15dc4614e0784b6) (w 0x1c3c3a3808e9c13 0x28741f9818907ba 0x23e19288ef156a 0x23e23a3c6df117d)) (q (w 0x23346fe88bb058a 0x23140d2819f1bbe 0xa7421188c3030a 0x381445d48f98126) (w 0x23e44b5819f15e2 0xb943a38093053a 0x22fa47cc8b5117e 0x37f645a8a1d8562))) (q (q (w 0x147c4d948f991f2 0x23e647c88c89367 0x12b4702ccf50539 0x25647c80951c17) (w 0x3022706c43d118d 0x302664c88d10592 0x283c4f0826717b5 0x23345edc6790592)) (q (w 0x381c47188bb1812 0x228447887b3120e 0x260c41b88cf1152 0x383426088c311aa) (w 0x1d1c224842305ca 0x23e404a88b5143a 0x2cea04ac8c9117e 0x6b411c48f98dbe))))))) (q (q (q (q (q (q (w 0x1fb42cf85a104ae 0x15f46e98bc10e26 0xebc04b8bb1119a 0x252427d8cf9098a) (w 0x23bc4228839194a 0x23e43e087c30f92 0x11fc17286df0846 0x110c461814d118a)) (q (w 0x23e604b8bb08473 0x22cc50e82391bbe 0x99c7004239812a 0x23ec47888e30622) (w 0x13046f78831107a 0x22cc0a68239118e 0x1b7c04a82e5118a 0x24345564239943a))) (q (q (w 0x5060a08d529307 0x19ec4c1c2d51305 0x22fc11c88b4994b 0x269e2c289a68473) (w 0x380211cc2391191 0x23ec41c88e319ee 0x130459d87c10f92 0x231c211874705ca)) (q (w 0x2544598a1d1186 0x22d411c843d0892 0x13ea04ac8c9117e 0xac0d1423980be) (w 0x33de05182a88347 0x2a041544d53883e 0x354e47d8d529503 0x22ec34b87cb1041)))) (q (q (q (w 0x22023e5ca1d1b9e 0x27f46e9c7ad1146 0x1d1c3e588cf1c1b 0xd323e5ca1d05ca) (w 0x208445d84170346 0x233c4fe88fb0f82 0x23ec54041a385ca 0x22ec4108e0f8f82)) (q (w 0x1f2c25d81a31b9e 0x28741728747012a 0x1f2e1728e0c8347 0x373e17287471101) (w 0x2084706cdd11175 0x2284478808f08da 0xb943a38dcf1152 0x26726e7c57d0862))) (q (q (w 0x384650e89c70146 0x3842709c01706f5 0x233c6e788c31ba6 0x23143a380b90f96) (w 0x377c4668a1d05ca 0x155c19f84168f97 0x14744fe87af0fea 0xb9446781af0ae2)) (q (w 0x2a026e7c4bb119a 0xd7a6e9c4bb05ca 0x13ac6ff83110392 0x1f8c3e088a309da) (w 0x23ec3d6808f0e36 0xc946e987ab0f5e 0xb943a384310afa 0x23c55088c2811f))))) (q (q (q (q (w 0x377c3e584bb1b9e 0x25405c81a3119a 0x22ea047ca1d118a 0x226c4788e071812) (w 0xb2465d8aad119e 0xb2435141a385ca 0x72646a88a1120e 0x2c7c4478d531185)) (q (w 0x19ec23e868b155a 0x2a9c25d8dcf0592 0x19ec0d188cd0392 0x23c46a868b08fa) (w 0x1d1c04a8a1d118a 0x380a047c8b505ca 0x1ecc4fe84251892 0x55427b41a39152))) (q (q (w 0xa9c6ed846d18ee 0x20e44718a490156 0x2bc445488a70f66 0x130450e82e50e8e) (w 0x3144d981a289d7 0x292405582a70352 0x377c57888a90f66 0x10941ec84eb119a)) (q (w 0x1d1c05c88c70982 0x231450e808f05ca 0x235416485f2818b 0x31dc0e941a3918e) (w 0x3140d188c489d7 0x23e45988b5011e 0x23ec4a484bb1501 0x3163e488390f82)))) (q (q (q (w 0x25417288c51676 0x231c3a3808f143a 0x2b3c56a88ce8347 0x231c0d184311186) (w 0xb944628b3b0f82 0x68e3a3808f143a 0x68c276c4c11bdd 0x231459d87c91072)) (q (w 0x1d1c0478a1d05ca 0xfcc19387ea8347 0x251c56a88ef0d7e 0x20cc33986930d2a) (w 0x5344a489651062 0x9a412b847f05ca 0x26ce1728b3a8f97 0x231417280c50e8e))) (q (q (w 0x2202062c8c70e8e 0x27f44674af1928e 0x2bc425d8d53163f 0x230c4d987c111f6) (w 0x231446380c50862 0x23c50e809505ca 0x1f2c61040c58e8e 0x314260842509da)) (q (w 0x23140d188cd1bbe 0x5343a38a1d05ca 0x1e9c138408f811e 0x316032804b186e) (w 0x22d20d1c22b054d 0x6bc42f408f811e 0x1d1e0d78aca89db 0xff2047c08f117d)))))) (q (q (q (q (q (w 0x181435f88a90f66 0x1ad43c943fd85ca 0x1ebc3fa81af0aea 0x1af235ac7ad1146) (w 0x1e9e34b885f1272 0x1dfa35ac6b513f9 0x10c451747cb812e 0xf641ee80ae9367)) (q (w 0x315c61686ba9597 0x308619c854695e3 0x251c5a7cb4f1501 0x1a5c59d87c111f6) (w 0x26dc36f88b305ca 0x22d40478095143a 0x22f616488bc9677 0x260a616ccf71339))) (q (q (w 0x260e0a686df090a 0x223c47d8ae10835 0x2a9c25d82c9155a 0xb943458dad0392) (w 0x2a9a0e4c6df11aa 0x23ec4a382a917f2 0x19e462388cc95c3 0x25450e81c911aa)) (q (w 0x72645a8b3b011e 0x1fac43683b50e6d 0x2ef256fcadf0c22 0x231c4db88b30dbe) (w 0x7240478095143a 0x2f6a047c8b505ca 0x302446682c905d2 0x381c45d89fd119e)))) (q (q (q (w 0xc3204ac2e50dbe 0x252174c14d05aa 0x228447887b3120e 0x231c17288371152) (w 0x22d436f8a1d11aa 0x31fa047c1c9011e 0xb9465d86a30c22 0x23c45f40958d16)) (q (w 0x14dc333853c811f 0x15dc1a087048393 0x229440087f50856 0x23c464442b914e) (w 0xb9435a83fc811f 0x170c6a443fd8562 0x19e436c82b104d2 0x534168830c8a6f))) (q (q (w 0x199e1288aaa8a7b 0x98c517894f061d 0x1c160cc829c8d6b 0x23a4a7c1f310e9) (w 0x19427d408f98ba 0x3124dbc1550622 0xc44062c4fb045a 0x2cee2628dcc9557)) (q (w 0x15e42e383b7110d 0x64c6f4829c910f 0x2f6e042829c977b 0xfca5fccbbd1175) (w 0x302642388091852 0x162c0604c29912a 0x30de04d87048183 0x23fa623c587119d))))) (q (q (q (q (w 0xa40f381e304a2 0x173c62248ff8332 0x2a1c3e983449893 0x33de0d78d249977) (w 0x2b42618c730f81 0x23c46b4bf597ea 0x1a5425f86bc811f 0x1e763ce87ba8d2b)) (q (w 0x13ea639c4c518ad 0xfd2692c47b0766 0x1e941384d53864e 0xf6c1ee80ec84e3) (w 0x36b61ee875e8f4b 0x3440d3801b03c1 0x1f1447d8755054e 0x122c6524dcd8f82))) (q (q (w 0x1aec63986bc9b9f 0x1c9e39387fe98e7 0x2ccc1ab83c1004e 0xfd427d80d100be) (w 0x8cc2aa4dd38866 0x1cc43ff8d988467 0x23c4564d998e6e 0x37fe2f086b09bdf)) (q (w 0xc42534c5d714d1 0x1b7c0a982b71bf2 0xc9455a8be89c07 0x196c2b58ddf119a) (w 0x378444588bb0bd2 0x130412d82510866 0x8c1338257075a 0x1b7c35d85fd075e)))) (q (q (q (w 0x1ecc5444e118d2e 0x99c7018e111152 0x1b7c0a982b70622 0xfd40d58c649c07) (w 0x212c48189110aae 0x15c428e81c91086 0x2332708c433119a 0x1aec4518ddf1812)) (q (w 0xe546fc8e1115be 0xf041a183810722 0x1f543fc86971c06 0x1c4c396872f0982) (w 0x18bc59d84f709f6 0x99c12b8433166a 0x1b7c0a982b70622 0x380e36f88809bf3))) (q (q (w 0x96c6fc846d1c19 0x54c36f82b70622 0x106c4634df99bde 0x1de2706c4bb0982) (w 0x28c70684f90772 0xd440118453019e 0x1b7c21982b7011e 0x245445d4e1182a6)) (q (w 0x385e461858f1c2b 0x200c39686930c19 0x18361e087fb0ff2 0xe5c1ca82c50431) (w 0x69c4fe89fe9c33 0x3864306801d03a2 0x2cd431785291c2e 0x1e2470887c30f32)))))))) (q (q (q (q (q (q (q (w 0x1f0447d89470eaa 0x13dc26084fb1676 0x1f1421986df02a6 0x7466f782b71bf2) (w 0x38661c883951811 0x15c44dec9bd119d 0x7469481db0146 0x377c4668e190c1a)) (q (w 0x230c59a862f03a2 0x251c3aa87891c22 0x13ec59d87c111f6 0x13dc26088c70976) (w 0x1f1421986df02a6 0x7466f782b71bf2 0x18346ef8e191199 0x74412d82671c2e))) (q (q (w 0x2cd43178b3b09f6 0x38440a986df0866 0x23ec4a387c50eaa 0x7466f78df90f82) (w 0xf0434983930ff5 0x1cc21c9c4f90d7a 0xafc35d81f30462 0x11ac06f8697058a)) (q (w 0x1ac46e88cb51176 0x18bc36f83930976 0x2df4537853a8727 0xe4c277808907e2) (w 0x11ec6ed8ddf119a 0x1d5470881d108da 0x23ec3da8947108a 0x37e43e087c30f8a)))) (q (q (q (w 0x54c15b8433166a 0x2ad20e8cdef0dbe 0x383470147fb8afa 0x8c22980cf0146) (w 0x1c7c219808f06a2 0x74441e8831128e 0x2ad66f78153056e 0x1cc4358859d11c9)) (q (w 0x17a436f869712ca 0x15c43084df99176 0xfd41f986bb14fe 0x377c46683270d2e) (w 0x13140258e1710d6 0x10cc6fc83811102 0x1b7c6f781530c5e 0xe042368dd08703))) (q (q (w 0x95c13388bb156a 0x23bc422831104b6 0x20f4419894711e2 0x1b7c15b81d11062) (w 0x1aea0e8cdef02a6 0x1b7c59d8aab0d2e 0x7460e888b48703 0x54c5a682c50701)) (q (w 0x22062f48df68703 0x3022555c1930502 0x233442e83251776 0x378446780c11bbe) (w 0x2aac45d8697058a 0x1f0c3e287b511de 0x33e41d783810f82 0x2cd459d84f709f6))))) (q (q (q (q (w 0x7440df80f10866 0x30636f8def02a6 0x2aac1c0c2c51175 0x30441e88f1169a) (w 0x3742060cdef03a2 0x17a410f8a6911ca 0x13ec1d688bb0326 0xb1436f831104a2)) (q (w 0x54c5a688c30b2a 0x23943584aab8866 0xa042f4821f14d2 0x167c51d4a698326) (w 0xb1435d8219041e 0x16406880890d2e 0x10cc306805f00ca 0x23d2107c6df02a6))) (q (q (w 0x1aec10c8217045a 0x2ccc0448697058a 0x83c1da8397072a 0x230c2ca8a691176) (w 0x1f143cc88ef0eaa 0x13ec1d68aab0f86 0x18bc2198b351676 0x2202107c6df02a6)) (q (w 0xc4412883810326 0x20f41c0c8f1169a 0x54c0e880c1041e 0x22a2060cdef0dbe) (w 0x54c0e880c10702 0x1e8a060cdef0dbe 0x32c04483e916fa 0x2d320e8c0a30eaa)))) (q (q (q (w 0x7443e2820f858a 0x330c25d88c70836 0xd4422986970d7a 0x11ec36f81530866) (w 0x37fc4668ddf08de 0x3420e8c8bb08da 0x15c0f981ef16a2 0x2eea1c0c2190422)) (q (w 0x167c3f5851d1716 0x12413082c50702 0x1e643aa88390726 0x1f0c3e287c90f6a) (w 0x1aec262820f0f82 0x10cc04781d10d7a 0x1b7c0a9862f01e2 0x377c237847b1bde))) (q (q (w 0x1a5c45d8dff119a 0x746060846d1ba2 0x74445488f1041d 0x3042368dd11176) (w 0x3066f782b31bde 0x7463578d1711c9 0x1c5401e81eb0425 0x1ab43f985b50e56)) (q (w 0x31cc332869310ba 0x2cec27d83bd15e2 0x1e643e0894704c6 0x349459a87c311de) (w 0x10cc0a987c91072 0x11b4357403d8dbe 0x1b7c188803d03d7 0xacc13180f102a6)))))) (q (q (q (q (q (w 0x1c0446881d11176 0x183201ecdef0182 0x199452d40c186ae 0x83e36f8af883a3) (w 0x84e01e88b31bde 0x13ec02f8b330181 0xfd40688b351676 0x1f2447787551072)) (q (w 0x1b7c10987c30f8a 0x37bc04681530866 0x18bc01e88b308fe 0x1fe412b872c8183) (w 0x2ccc1ab83c11ba6 0xfd459d84fb136e 0x23bc41c831101a2 0x228445388f10e3e))) (q (q (w 0x1b7c31780c11152 0x37bc04681530866 0x30601e88b308fe 0x315a107c20f1165) (w 0x13ec69286bb00be 0x7440688b351676 0x1f2447787551072 0x1b7c10787c30f8a)) (q (w 0x37bc04681530866 0x234401e88b308fe 0x9a4490420f8182 0x34459d89b71366) (w 0x1c7c41c8311185e 0x83c45488a711e2 0x10cc36f80c111a2 0x11fc6f7808d02a6)))) (q (q (q (w 0x183201ec03d1166 0xf2060c35718e6 0xf61728def0566 0xfd40e88b330181) (w 0x23bc3aa843301a2 0x1f043e187c5128e 0x30621984fb166a 0x259441988ef03a1)) (q (w 0x83e36f84c51676 0x9b41de8a330621 0x20e411c80d08427 0x8e63e287c90eaa) (w 0x10cc36f820f0181 0x8e43e4883902a6 0x83e1db894a8183 0x10cc36f80c11459))) (q (q (w 0x11fc04682df02a6 0xf601e88c88183 0x3321c0ca090621 0x1e021c9ca8715da) (w 0x29f2237c4cb103e 0x183633d85cd1c32 0x1cae1928c290d3d 0x18344ad83c10b7a)) (q (w 0x11f43458b3509f6 0x183639b87ff0cf6 0x242a3c0c9ad0d3d 0x22b446a868b0592) (w 0x207e2c888cc8fff 0x23c01e82e50ffd 0x1aec062830e8fff 0x22644a388f11072))))) (q (q (q (q (w 0xb24556888f1136 0x19ec4b284bf098a 0xadc46a868b08fa 0x1b7c6f7843302a6) (w 0x183440f865e818b 0x94412a8261075a 0x1aec18784fb0bfa 0x22644a388f11072)) (q (w 0x1314468888f1136 0xb4c4b285fb155a 0x22d4345847d0cf6 0x10cc0a982b711aa) (w 0x1bfc36f80c51bde 0xf601e87ff05ca 0x1aec34f85fd1345 0x1f043e18947120e))) (q (q (w 0x19f43fd40c58d16 0x16d43c086ba8c1b 0x1a2c32f86610bfa 0x8ac11682ac8dff) (w 0xc141f2803c855b 0x1acc6f7403d8d66 0x162c4674781860a 0x1ffe04e88b28ff7)) (q (w 0x1ffc3c082b30181 0x232401e8185053a 0x169c22f81cc807b 0x1aec5b7807d0183) (w 0x2d4c4e782bd154e 0x251c47889c7141e 0x223c44d88fb0f6a 0xb2434586d9056e)))) (q (q (q (w 0x1ed45b589c6839b 0x217a3c0c7c111f6 0x223c0e688fb0352 0x2c5c35d41cd856e) (w 0x207e47d894710be 0x241c4e782070d41 0x2bba440c68b0f6e 0x22d247ac51d0ae2)) (q (w 0x171c4c0494b8332 0x2ffc2ac49a3831a 0x26b62138341150e 0x2686302856d1341) (w 0x2f6a4d9c4750d45 0xb5449349b7830a 0xb4c58a49278cf6 0x28ce0a48d4a9413))) (q (q (w 0x25d251dc5771169 0x317445649758b2a 0x122419383f294b7 0x170c5e88d3a94d3) (w 0x2ada53ec67b064a 0xc146fe4aab890e 0x22544238976956b 0x36a576ccdd0b9e)) (q (w 0x296c55a4b158162 0x5a404980dc962f 0x2cee65a86ac9667 0xfca5a8c6af0926) (w 0xa40ee40fb81f6 0x29f62bc8a7c83bb 0x234e36c86dd11a5 0x2c5a5e8cd4f1175))))))) (q (q (q (q (q (q (w 0x1bd45a84b178566 0x249a5ffc8d116a3 0x5146e74c299212 0x31ce56a87c0985f) (w 0x2dec18681151bb9 0x30c05d8abc9987 0x1a8c44788fb1aa2 0x33e633d847507b6)) (q (w 0x167c35d8aa91151 0x2744351848712b6 0x4f467c8ad5111e 0x31cc5bd830d16de) (w 0xb94345867b162e 0x9b409e8c629553 0x96418686a318b2 0x2da4172867b13de))) (q (q (w 0x8c0ec42598d16 0x454136815693df 0x2a9c185830d0c12 0x226c4a388f10d76) (w 0x6da08ac68b111e 0x1faa0abc2bb02fa 0xaf435d8aa708be 0x23ec3da8947141e)) (q (w 0x330c5534c598d16 0x223c44d894711e2 0x53c47d877898e7 0x2c5c3508c45111e) (w 0x33e6172868b0cf6 0x19041dd83b11671 0x17142e387949673 0x2c2422f807d1672)))) (q (q (q (w 0xaf435d86bd0352 0x217c50789c70576 0x1ed44a387f71616 0xc2c3e087c711f6) (w 0x1e5634b8269162e 0x3582585c13d16b1 0x2dec1af8aad1952 0x1f744478b6f165a)) (q (w 0x2ce601186d90f82 0x2ce25acc7530199 0x16d44e84b3998b2 0x352e11a87ea9a77) (w 0x1e4415f823116a9 0x256a15fc70d0602 0x2adc2064791827a 0x24e649c89c6956f))) (q (q (w 0xb9c030859f1555 0x27445568aa70d76 0x241c451830b061a 0x206c409893511e2) (w 0x1b6433d8b1718ce 0x292a030c2e50d16 0x3374447893591f6 0x330a555c2e50db2)) (q (w 0x53c1384b558f82 0xff636e83fc98cf 0xe5c0128727077d 0x21fc10c81db0c82) (w 0x1f1c3cc87890fee 0x171c41087c30f8a 0x96c16f86dd0af6 0xb9435d43bf831a))))) (q (q (q (q (w 0x1a2c4e8888f128e 0x287a393c6050b86 0x2240014a1f884e 0x28a42998ca70a42) (w 0x2df2001c435064a 0x15e465385330112 0x319a653c435064a 0x1b644f0830d055a)) (q (w 0x352a156c2e50d16 0xa9435d8ca9090e 0x23ec4a389071516 0x2c5c15687c10f86) (w 0x2a2e172868b0db2 0xe060a2808d0701 0x2c4a633cd3d0a81 0x173434f49399272))) (q (q (w 0x2ab2661c67b090e 0x318e33d8b6f18c6 0x2ab423a8b6b0551 0x241c4938b6913a2) (w 0x1f043e188fb0f6a 0x1a2c33d8b170616 0x234c13482df0592 0x6845bb4cdd916a)) (q (w 0x33744684d4b9176 0xcc5994cdd91aa 0x6dc0bf892a9667 0x1df44e3885f1596) (w 0x1aec30487130e96 0x4ec47d89470f26 0x249c652888f0292 0x6fc58b82d50916)))) (q (q (q (w 0x22ea3a5c68b0cf6 0xb2408a8bbd1412 0x27d45044115915a 0x4523bec2d304c6) (w 0xf427382e50e96 0x19ec66e88d3162e 0x2c7405280c0822b 0xaf44e78aa70d76)) (q (w 0x23ec3da8947138e 0x223c12c40c18d16 0x5f44e742598f82 0x23ec3da80c110be) (w 0x1d8409e814f04b2 0x1df466e81bf0592 0x234c1728c2f0cf6 0xc42060cb17022a))) (q (q (w 0x234208ac14f04da 0x112c59940c18182 0x51404680ca84b3 0x112e06088d484db) (w 0x20da121c2430375 0x1a14523474b8dae 0x20de2218ac28ec3 0x3752469c6e71b5d)) (q (w 0x15c43a349f58d02 0x28261588cf68e8f 0x3412174c6e505d1 0x1a642d5419d833a) (w 0x291e36c8cd08b57 0x375a561c12f1b95 0x15c6194acb8dca 0x10ae342842a9667)))))) (q (q (q (q (q (w 0x26b23d3c2ef0f4d 0x19f460449ad8d0a 0x302636c8c2e977b 0x27ca40ec2f51039) (w 0x1b646a449f38cf2 0x32963378de2985f 0x84a11cc1510471 0x15c44d142138dce)) (q (w 0x26062b689809347 0x2fd235ac6e70d69 0x1a246914bf58d12 0x33763448e0099a3) (w 0x1f6a653c67d194d 0x1bdc60047db8cde 0x20de2c688369803 0x1d1a4fac42513e9))) (q (q (w 0x19fc1fe47478d0e 0x16ae2dd85aa87fb 0x35ea3d3c6830f4d 0x1b646e74cf78876) (w 0x5560aa82129a47 0x1f6a109c25f1345 0x161c0cb47db87b2 0x161e52d88b4832f)) (q (w 0x268e47d81170551 0x296e47d81ad054d 0x139c3ca83bf15b5 0x217c0d4881d007a) (w 0xaf447d89c700fa 0x1aec3da82bb0b4e 0x9a418587c1128e 0xb9434b82c7162e)))) (q (q (q (w 0x15463b43bf8dba 0x93c492813500a6 0x6fc31782030526 0x12ec58480a3034e) (w 0x251c35d85fd0d7a 0x88a09ac6970f82 0x6842f785450022 0x4d646681351176)) (q (w 0xf409a857b077d 0x1acc18282ff0896 0x271c03e885f115a 0x37c15d81e911f6) (w 0xc2c3e087b5057a 0x1b741638b1704d2 0x161c34b862f05ca 0x1a5c0ab885e826b))) (q (q (w 0x2460488b7882af 0x236217fc1110551 0xefe36e862f0122 0xaf416280911175) (w 0x1ed4049810701be 0x5a425383bf0f82 0x2c5c45688b30d2e 0x18bc172844b007a)) (q (w 0x112a048c683026a 0x329a09ac62f0d06 0x170c21a8d57090e 0x112e1a48568877f) (w 0x289a3cac1850539 0x112c4618a1b136e 0x4dc47e444b8bfa 0x22cc2538039138e))))) (q (q (q (q (w 0xf9421480a90702 0x4d434e80b90dba 0xb9404882b704d2 0x230c21f8c2c8703) (w 0x1f1447d87551772 0x1b740a283110f82 0xb9404882b704d2 0x112a47ec3fd119e)) (q (w 0x1e2442f86bb034e 0x1f1447d89470eaa 0x1a5c09b83110f82 0x23f445984a70072) (w 0xff44678381118e 0x2e436e83e505ca 0xadc13481350d3a 0xf201cc6830122))) (q (q (w 0xe601c83118d06 0xe0604e894b0539 0x2a41598939119d 0x1d421fec091118e) (w 0x112e159826d126a 0x23342e285790005 0x65c57887391bbe 0x45446c8b1d0406)) (q (w 0x20043e088a3150e 0x131c26488ef108a 0x1eac3d888fb0f5a 0xff42a489c7176a) (w 0xf9446384290152 0x22d409a86dd0c5e 0xb9404882b30072 0x257413640038d06)))) (q (q (q (w 0x227451641358566 0x24415986dd1626 0x22ca0cbc8cf05ca 0xe40cb83fd8702) (w 0x39c2378156832f 0x2d4c15e8b1d0d7a 0x1f0447d87b5128e 0x1b7434b8a2d058e)) (q (w 0xb9404882b30072 0x1024341803d09ce 0xff40cb85490006 0x2d4446a40038072) (w 0x2462e685328073 0x2c5c4938ad5111d 0x2a444e341978d16 0x22d447d80970052))) (q (q (w 0x249c0cb8137111e 0x1a2c4568b171a46 0x1e9c47d8b54832f 0x23fa237c1af13fa) (w 0x230c57688cd0b22 0x11bc45a8bf904b2 0x2c5c17281971166 0xc468803d09ce)) (q (w 0x2b8a0cbc2c9115a 0x273c35d89e10456 0x1ed44a388f110be 0x524447889b11f6) (w 0xc69189270276 0x966164868b162e 0x2cdc63e8c590f81 0x67c6a1446f8592)))))))))) (q (q (q (q (w 0x121c23785c59176 0x2c5c0018c730d46 0xb24345867b09ce 0xf445682591166) (w 0x22d42c588fe84b3 0xb940cb88cf04b2 0x22b400188d1162e 0x1e0c43641978592)) (q (w 0x8d42d381570c22 0x251c42f89cf0d76 0x37920abc8fb0f6a 0x168c26589cf07b2) (w 0x1af430883830b4e 0x65c01c42598d76 0x65e00188d1007a 0x23440cb86d90071))) (q (q (w 0xe63418003007a 0x31620cbc25b148d 0x30bc3e085cd0b7a 0x19e434186d90616) (w 0x76c1ab864088df 0x21143c487f70392 0x6343e187c50f8e 0x2e1469343578b8e)) (q (w 0x23c45bd8a33012a 0x223c44d859d0f6a 0x127445986a3071a 0x10044ab846d0922) (w 0x1a2c36c868305ca 0x23c22385370cf2 0x26c16486b30d06 0x28744568039118a)))) (q (q (q (w 0x2fec4664095860a 0x1a0c0478447012a 0x231404d86b3060a 0x77204ac8ad0072) (w 0x233c45d81b90326 0x1a2c36c87270bf6 0x337a0eec679116a 0x162c46785b50a3a)) (q (w 0x234437f865d0ad6 0xc3c2fe825103ba 0x226c4a388f10d76 0x2494286850b111e) (w 0x19e406e86a3026e 0x1a2c36c88cd0052 0x22d4200846d0592 0xc1404784470136))) (w 0x26c04a8bfb0d66 0x1a0c047844705ca 0xe446286b3060a 0x95915a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,69826572361793),(2,720660063086346381),(24,8560194579840548241553),(28,69824693149720),(30,1008876143438897217),(37,222654191878160),(48,21104030026470978262472066996128677913),(51,126940162754778232313184264),(65,1860033377093230611),(71,1144037463540572278),(72,881451091183166767883663024196),(74,69827377504280),(95,38388006895679902000291865),(96,76171181644902898663596097),(98,3579597675117707853648965478257746475364352062),(119,720662812335177868),(125,6896306493930186499712769287430157),(138,792320314938127972791786610705),(141,693273020692386448246155976712),(144,130869688240410236721250326),(148,14631002263),(150,14967062683),(154,292180448775620527311246532630),(160,1842025578270933025),(170,279803768724218858952743911441),(171,562167740377491012996253297723944343109672),(172,29016581061176261829951504),(175,123706736386205),(193,15237451980739866558499),(199,314474553079800153035560886345),(200,450384154476167186),(202,792729203540041885),(203,314474552636884617939814555689),(206,127558718136469),(209,11437512784544570679343),(228,13134568226422339960868),(230,63307059474796957740567329783345807385),(232,12544339963460102823956),(245,17181941853),(255,16040427691),(263,316946805938140662435688980505),(265,316951037731983703340608757801),(269,1612345298226036777),(275,415998329985427313484689522764),(281,886400735498763035597200678959),(284,6510970424742088986349317094801425),(288,131403519107230),(289,11476992167),(291,1085478022457639057),(300,19185066738726310914630656773034290250294170163843835034451998),(310,693273021504083733080027897878),(311,19344621101943065130811408),(312,33851730937318615227285520),(313,122105640140007374858846224),(315,132503030833310),(316,106114751733918),(323,9445818464105129156753),(329,1080969475564863656),(332,1135039063399366828),(342,29231449014098956903841069363296323087995492311062),(351,427414925831204744030031086992271553560594),(353,1414200110170325018),(369,2398360481649815339024),(371,115457138711704185627746351),(372,96718677692073663508447261),(383,11437512784544570548255),(384,3320567072149603573778),(392,123153825833025),(413,8560320691627646886052),(427,53337869759104901490456542479332515881),(434,1049460773398061206),(435,119311374540937),(436,128108541304969),(448,1286184),(450,222658218901580),(457,19607898005299889564447825843500253192),(463,126941195970631135958433804),(479,3969995450627646931354303933945995863840595993),(497,14647120165776485146642),(506,12544200349672429617172),(510,327708),(524,21269940112270350409158223820442959880),(527,8523395679932774949014),(533,948293203511548103772258770982),(549,217903744187042807160005402646),(555,479175728945957366103141122310153529720862),(561,124826092304153396034289690),(567,172884213855153324654685028873961604513833),(583,32040076413534074370097180),(596,139103926198485),(599,1153060609002807453),(601,9298154425228448768153),(604,132506520756425),(606,32040113316027771239383056),(629,6003850751135798351288827906244624),(630,1396185710385889321),(631,693275741697817789794676277265),(649,68010268680586249578479773),(659,14905446649199623692322),(667,38388006967745191277461545),(670,792320314347832162433081122845),(697,125908511531161),(707,327704),(725,15495773987504701325357),(731,107598678099292685909925924),(738,10537345068),(757,132507057733676),(760,69219305180665320205295780),(761,4686035998007800537148),(771,13208377720715449483311),(774,8458014897930527936529354805551140),(775,111528129788949442427977820),(793,562166743172481012388667231381406129405982),(794,463918595274252313),(819,8560050449806849876005),(827,15790962431128886853714),(842,115457138711701986202050622),(850,14020102025498287898684),(852,127555161366694),(858,18777313062001057206856292859377983520),(863,14093889002892771967038),(864,316946805938140662435689111593),(898,1384596),(899,147891428212812),(900,26374062098),(901,3911169165770642178066),(902,26642497554),(903,26910933010),(904,220459195646028),(905,217706389553168),(906,27447803922),(907,164384102629452),(908,316941969976585269989236539417),(909,3481897),(910,3514653),(911,3547417),(914,3252489),(916,2875661),(917,174245343525695838983103707213150439415844),(918,213858098855952),(919,215507366297616),(920,38387305919409498479771664),(921,220455168622608),(922,1062181872851422762905601449992),(923,224853215133712),(924,3763460089245669244944),(925,15384953866938338148371),(926,15532527819528014561299),(927,15385025933329542971427),(928,15680173838508895797283),(929,128452426897000134244384806),(930,128452353245149422426816524),(931,1612349146651205673),(933,14093884498192760496190),(934,2679063),(935,3350807),(938,3449113),(940,3514649),(941,114852675792889672457035836),(942,3219739),(943,15237560108917600305234),(944,13208332683068834390054),(945,3350811),(947,3416349),(948,1414197357566197786),(949,3547421),(950,14757800630218742456338),(951,423332202143578285781845620160614044475412),(953,130568489947322884614144026),(954,130568490019389275818967082),(955,124826092376219787239112746),(956,11437512784543563849744),(957,519972726879302072375993303327422701355024),(958,2596462903820604317379831049682989),(959,1417364),(960,53337849498979729297382626243346104348),(964,3449129),(965,8707786535833684967581),(967,3547433),(968,262470491963639805905658388496),(969,115457138711704186299146302),(970,1212453),(972,3416365),(974,2580781),(975,3547437),(976,15385134061507276718162),(977,15532708014096953131090),(978,10404346509172259651611),(979,576530577600479270),(980,1860051521048461334),(982,3449143),(985,3547447),(986,3383611),(987,3416379),(990,3547451),(991,1540282755446382617),(997,1417369),(998,1053966022695665877),(999,11990951153697100054558),(1000,3252549),(1002,3252551),(1003,3285319),(1004,2679079),(1005,59485244981182859578362135917439287330),(1008,3449161),(1009,3481929),(1010,3514697),(1012,34156065550755547924627469),(1013,33854018603831622046941230),(1014,217710416576588),(1015,945824880326280696912057032766),(1016,15938536383718563266642),(1017,224307486343244),(1018,3481959),(1019,3481969),(1021,132506788896870),(1023,1220636),(1024,3514711),(1025,216061149134924),(1027,126037785234458273242587218),(1028,3449173),(1030,2596457946921479298736985873817625),(1032,3383639),(1034,1148550411634417862),(1036,3252585),(1038,38690312250164136521359401),(1039,8377209640306557322789703263961144),(1040,96718788228421268019716137),(1041,279803768465896887926265290777),(1045,124826092412252982304612434),(1046,130306423758996),(1051,8523364146487770816665),(1052,3514721),(1053,192967377928208),(1055,77077913394053208400593041),(1056,77380661380305079072645321),(1058,3416421),(1059,3449189),(1060,3121509),(1063,108505815185863076356096048),(1065,3449191),(1066,63140865388220205011102408398063673374),(1067,4685981958111478079561),(1069,1148547113166889158),(1070,102762974726248130400165907),(1071,170432825589798),(1072,732891031327367254858969456648),(1075,8855234388183685071007),(1076,61147063951932887628704169165414842398),(1082,38387305919409498815537198),(1083,94568469504061),(1086,302088503152126531267633643540),(1087,742796666782169733297973993489),(1088,8458081755760810605370927309266989),(1089,15237474500387270852643),(1090,1837526928593756245),(1091,911162558709686628011282538541),(1092,881447463962981562626609618985),(1093,3763523139640452431888),(1094,89464347826476211411116040),(1096,2596457946921811353640012016230425),(1097,49183545353303553399384357288376664072),(1103,3023145),(1109,89767464981835224367890480),(1111,911162558709718157057434427433),(1112,1008892082800304153),(1116,2596428233035879711148225352409113),(1118,1135001668459929644),(1125,693273020065129596845199400980),(1129,111225344864155832655814697),(1132,11806997165651272409144),(1133,1031445275444158665),(1134,871548476862213607912668135453),(1135,871548477452536439868466921501),(1136,11437512786193837973526),(1137,1396163717603196959),(1138,139103926198429),(1139,77380144857964064948953233),(1140,14020102025498824900668),(1141,477431043625074706),(1142,12886466705),(1143,3416405),(1144,3547457),(1145,3481957),(1146,107598678076772488548032553),(1147,5760432122308610196046451635814416),(1148,1876121),(1149,3383607),(1152,31132238211062448756432928),(1153,3383655),(1154,35062907538965853551042601),(1155,3416445),(1156,3121473),(1157,2535603287145631800695834573996057),(1158,115154906977544363202510880),(1159,8707917141872414662796),(1160,3514709),(1161,9445818463007429754929),(1162,132506722279597),(1163,4237577201325272490634121355370101793507180589),(1164,871548477895258300936769216537),(1165,93998336303003415255498774),(1166,114856106900799831187292268),(1167,1396172513092091926),(1168,2656538334189280428041),(1169,12819243169),(1172,3121467),(1173,2596457951153826611652997247811644),(1174,2535519103596072255525511036608534),(1175,3137905),(1176,108203214782563847118798889),(1177,13208395738412560998441),(1178,1860034479021031449),(1179,21270183535851542438757254739513311261),(1181,38690312227635695104565273),(1182,3121521),(1183,871548477969045276132096270368),(1184,1071983720276500646),(1185,3137895),(1186,792320314347832162432544219161),(1187,3383679),(1188,871548476862227118711416299549),(1189,1351720),(1190,21270183535851542438757256940415844384),(1191,314466089934858450291757785131),(1192,97021019827457707991564320),(1193,21270183520993843931095401662654054432),(1194,140754468642973),(1196,192971404951628),(1197,3911115109377417396240),(1199,14093889002893577470046),(1200,871547570758171728897123156000),(1201,2548009),(1202,21270224100671354205007912149505785888),(1203,463906498767298592),(1204,77380144857964063808299177),(1205,119310501748822),(1206,2535558722512516134796365530431500),(1207,77380144799410671918325920),(1208,119310501748820),(1209,119310501748832),(1210,72846082639502610793832584),(1211,13134568225872584286281),(1212,140754468774061),(1213,869289847181066376),(1214,1148541614534877334),(1215,102762974703728481855021076),(1216,2596462901100410520285368350539812),(1217,314474553190431056988847144989),(1218,3121453),(1219,968384427649130519),(1220,1396220894757978153),(1221,2924885),(1222,1044961021927170212),(1223,140750441808031),(1224,1044941228033253512),(1225,871548476862218111511825719321),(1226,2596457951153199170125421045161996),(1227,1032479775274921298433713315860),(1228,14020102025498824769596),(1229,114852675801898520173576237),(1230,1040450275608436886),(1231,140754468577477),(1232,38388006967746293205008432),(1233,15237542063728738164763),(1234,7969898772228406386757),(1235,1139537714687320237),(1236,105014837387408),(1237,140200686117008),(1238,272378244514514779922241994774),(1239,21270224108100204141402147512174231612),(1240,138547122937921),(1241,940873120095352198416634126396),(1242,139102718173341),(1243,303125),(1244,1153061707440644286),(1245,38386641651936773682659336),(1246,999917328266346598),(1247,911162256478263253401684680784),(1248,1062977070777934025),(1249,8560149534498828394632),(1250,8892375584755768656008),(1251,170432825589782),(1252,103065649051647038205034588),(1253,2596457946921626782606587886698528),(1254,77380661380308926557708457),(1255,1414200106143940650),(1256,114852675801898521180602428),(1257,111225344855152483302383633),(1258,77380661380308376332140718),(1259,132504104607902),(1260,118761551593625),(1261,1085496718383685828),(1262,132503030800542),(1263,3121463),(1264,96718751605150747778809904),(1265,1013430327178879174),(1266,1085496718383702214),(1267,127558718496937),(1268,1053968221517553861),(1269,1040457422299799716),(1270,1139531116543770772),(1271,732891938021731965830582026265),(1272,31133566376633557022253097),(1273,7708197101385844351988185782779940),(1274,12618144956902162473030),(1275,38690238436163495743914032),(1276,38388006981262590115299388),(1277,4612208498110932385837),(1278,1396172513494892585),(1279,747653619948109896),(1280,99136086609449551411879961),(1281,127558718095497),(1282,1044961018974093476),(1283,63145550647122476612680803369643114532),(1284,10920981455023158665252),(1285,127558718398628),(1286,15704875175),(1287,1396180759429373993),(1288,8707786537483153735837),(1289,77380144848956864553558185),(1290,1062976521021759652),(1291,990878239079800859),(1292,693275741144415467583658205204),(1293,693272114366956623696335413268),(1294,12885368873),(1295,12544240881519320178708),(1296,106393699810843989130215456),(1297,38387564200851427316572201),(1298,102762421346442267177754644),(1299,732894658104826098746225098777),(1300,107598567396306945705582628),(1301,2924841),(1302,96718788228421268019585049),(1303,871543943390394556651951104032),(1304,2695489),(1306,250093207523047756379608817689),(1307,1085497268072390820),(1308,21269757464107774800830190233114116104),(1309,92366024007753),(1310,4103511359879034376755541690397597659153285136),(1311,5192891128091365953937219656089744),(1312,13208440776058035019846),(1313,115154464449364470646194244),(1314,106114751766686),(1315,314474552636884617939814580269),(1316,1396163717401870358),(1317,1396163717401870361),(1318,21270183520995355678841388287092293680),(1319,21270183535851543029098096696446263337),(1320,127243722645510762393256004),(1321,38690238310050062934450201),(1322,2535603290470436162648534027829268),(1323,118210788769887),(1324,207184276234625040),(1325,15237542063728738295849),(1326,1445703313302945817),(1327,3210026235789811384345),(1328,1720445434923327575),(1329,463925193485156370),(1330,70125667436420724566597785),(1331,184669026876842000),(1332,841834289289466077568756719645),(1333,1139532766214004890),(1334,990910129817329812),(1335,16980344941),(1336,287234733911821992300393078820),(1337,316938946591989954306971533337),(1338,14020102025498824810525),(1339,84628054252196339480944648),(1340,84628054391824970695213064),(1341,115457101809206639528230974),(1342,2596457951153642076651117640908836),(1343,107598235323379625314517013),(1344,93699942347398213012013112),(1345,1148545463831879849),(1346,911162558709718157058575507504),(1347,103367511405016791560798230),(1348,1396185706224885776),(1349,52251047520105391475973999911007578799426270039882145672223465494),(1350,8560284664479895593158),(1351,995415928669397190),(1353,131407546106060),(1354,77380144830936419401334960),(1355,2535603290470436162649633740783636),(1356,102762974726247580644352020),(1357,11585104776272170942509),(1358,102765963355508643740688466),(1359,127558852591784),(1360,1040453574210543817),(1361,9298154428528259072029),(1362,77380661380308376802107568),(1363,115457138711705835902058558),(1364,21270224108098994662040575441482620953),(1365,314474552636983698780884148249),(1366,114852675801898521180471356),(1367,17047216273),(1368,132507057823962),(1369,2576106206327918440218564139098134),(1370,11274821689),(1371,465527381835863706676182555875416408768528),(1372,9445818464106203160752),(1373,7969898756287098986644),(1374,2596457951152867254853227287904276),(1375,89464348038151441211490312),(1376,812119194395164532798566768648),(1377,860278249208619156),(1378,1660400640111547662352),(1379,1071984270166909129),(1380,63145226135999178799854289615189409812),(1381,309521886338924840862033125405),(1382,13208440776058035019814),(1383,1040457422434017448),(1384,94912114091320857258729513),(1385,314463369039994970548614643732),(1387,2629947),(1388,1032479775680781205898776838204),(1390,4095384374138521272338),(1391,274854729019146898384798203934),(1392,8377170021389596912164039060602936),(1394,107598567364772951415431204),(1395,14093889002892973367358),(1396,1044961019443880072),(1397,102762974748764479068282905),(1398,2596462903820124648001714927444013),(1399,881448370804924729788666847273),(1400,519972726879284738494511515009084951871504),(1401,33853834064321745101848592),(1402,19275996696640531701773554442528407620),(1403,11585104750432305258515),(1404,96718788507646094183997465),(1405,141304359002208),(1406,141304223744096),(1407,8191345279406278180960),(1408,21270224100671354795375788899416129584),(1409,1080969475564830879),(1410,17047404663),(1411,1062976521022054601),(1413,1783461189653897241),(1414,102762974748767778006278164),(1415,115457138711704186299146334),(1416,107900466539568310081847304),(1418,7969961801734012739720),(1419,532537),(1420,973128469445687188618243383332),(1421,63473233261632646730397480092740861968),(1422,14093889002893308993583),(1423,1396242332483256361),(1424,14093889002893308862495),(1425,115457138711704186634117151),(1426,102762974739760578751537172),(1427,693275137234948523123475161108),(1428,63476316190369793204533556160288202772),(1429,139103590645933),(1430,96718788228420168507973657),(1431,102762974708232082422341652),(1432,7971828808524580419138424331190292),(1433,2804112281281264459785),(1434,871548477969045275582340440096),(1436,237170924075179485977014544362136554757159643272499307000717570112775639257128985),(1437,140754468872410),(1438,871548477452536442068228349969),(1439,107598678076773038303813667),(1440,215512802385936),(1441,1153027620230922289),(1442,139104127590618),(1443,693273020434064475570141560849),(1444,77380144799411771899748512),(1445,732891937394493123879929782280),(1446,792320012116377258776055971865),(1447,63476924880561946406015282951297155128),(1448,16980517089),(1449,1396180759429242905),(1451,122608432963758),(1452,125731532119093731555180552),(1453,89464347826477860947042339),(1454,983013855540382385684296704018),(1455,139104396042469),(1456,77380661308244735919988896),(1457,1062976521022021796),(1458,911162558709718157054817083409),(1459,940873120095352198418110578765),(1460,114852675792889672456904781),(1461,6368978705862759486646085587533847),(1462,84628386437721897497206792),(1463,96718788228420167501291537),(1464,15369347093),(1465,102762974726249779869425732),(1466,14093889002893577470062),(1467,1343645),(1468,990887036516016276),(1469,792320315454636805756142608425),(1470,454917994230415378),(1471,1153061708514549982),(1472,107598678076774687773073476),(1473,693273020434028447872634224648),(1475,1711438235534270493),(1476,89464606297072073175277604),(1477,126035018231867610875207699),(1478,126035018231867611076509731),(1479,106390194929469984315006999),(1480,1153061705292816544),(1481,77380144848958513820860591),(1482,107598678072269438676475945),(1483,115154464377298079441371204),(1484,14056833363716612849684),(1485,26575626256),(1486,4722938502151640907817),(1487,102763306790157805840179220),(1488,127243427479589534390984772),(1489,38690312137559852588662809),(1490,4722938493354474143769),(1491,37783101264013718066536473),(1492,85837127663781255980458004),(1493,124826092412252982573097042),(1494,106390084321065884673318929),(1495,19275915537287626663686616996913905672),(1496,1876116),(1497,127558718357677),(1498,3468379745758382325785),(1499,38690238323562511285649468),(1501,52174673558427725714604733133211533330),(1502,1042378157802076468892043608100),(1503,20771662155537440301522509057554415676),(1504,7221379650771432515789579843346473),(1505,107599010100150317097525289),(1506,1153054008711422112),(1507,14811038593418514170847255),(1508,767612288667945320245138628633),(1509,38690238310050061994926105),(1510,4722938493354474020889),(1511,174243349399718713272202334999125107589137),(1512,11342610476),(1513,2596457951153310035264936822022185),(1514,2892057),(1515,2576175539736601717350269737992240),(1516,1148541614534877382),(1517,1343509),(1518,35063018196911195139973161),(1519,1071983718397690030),(1520,14765719765),(1521,2941239),(1522,10805772439),(1523,102762974757778275594117145),(1524,125732122559045669837373448),(1525,886396504000054387973374132258),(1526,140754602549415),(1527,21104030026469165131906984044103401497),(1528,18777536198219978401174215792364224537),(1529,1783461189653897245),(1530,2596388616234613258316957971054623),(1531,14056968488200189001810),(1534,1715936332972605462),(1535,16980385904),(1536,139104396026049),(1537,84628386433218297735618580),(1538,7261382443992048288346242730352656),(1539,19608019702233996458672799008914849812),(1540,314474552046588807581108772889),(1541,883923342897642492283918254105),(1542,19275996696640531701791573239889805380),(1543,31133566390147654976118825),(1544,2810197),(1545,2393611563733162676467502080901140),(1546,292180447705587753504718618632),(1547,1153027618821636241),(1548,140754468815061),(1549,140754468872405),(1550,911162558709727164258098479149),(1551,911162558709727160407928733737),(1552,1062977070777835684),(1553,11437355158556605882384),(1554,6308146337773475200461389282394134),(1555,140754468872427),(1556,97021019953573890250776605),(1557,115457138711701987074490459),(1558,767592647792980339543545200696),(1559,314474553190480596584614002736),(1560,103367511432038939215175750),(1561,2804112281281264484365),(1562,129757943210149),(1563,14295572633),(1564,118761685827736),(1565,118761551593493),(1566,871548477452536443167740338208),(1567,139104396058844),(1568,792320315380849830560816037933),(1569,107601666485343975495213154),(1570,314474553190480596584614002720),(1571,128108473950310),(1572,2576175539736158792804125976666144),(1573,118761551593565),(1574,118761550749765),(1575,111225861386506744732852297),(1576,127556570652838),(1577,21269432945554720984623190829835665416),(1578,140754468692125),(1579,38387564236874176417480720),(1581,114852675792886373586591836),(1582,1384601),(1583,123709555384477),(1584,1787947745710120981),(1585,284378990019267666743766292577735972335941092936761369),(1586,1769961385082691605),(1587,1044961022262485156),(1588,309517956776577236009778192402),(1589,12819169447),(1590,871548477895258300936567914521),(1591,1950123513595871254),(1592,31435871731112846224048153),(1594,106690950460167170545598472),(1595,184669027212345360),(1596,1085496718383685796),(1597,130869466992084537030418440),(1598,114852675792886373519163437),(1599,115154907256800529341071422),(1600,114852565071885135562563644),(1601,4722938493354473996313),(1602,114852565071885136032399420),(1603,1153061708514517151),(1604,1148550412104376535),(1605,1148550411634647238),(1606,8892253976570713374877),(1607,103370499912668569821438037),(1608,1085496718383702182),(1609,1085493417231065254),(1610,1085496718316462281),(1611,8892123372731543879820),(1612,132506655170733),(1613,140203907358895),(1614,108203214755541699262816303),(1615,972864940955304072),(1616,886403455877045606638934573094),(1617,792726454156722215),(1618,945851177082421079851427061822),(1620,14020102025498220863548),(1621,7708157487304587219812791068827668),(1622,118761551634580),(1623,11585104751532018212890),(1624,693275741144415467583859531796),(1625,1139543212782469324),(1626,139104396091610),(1627,841837009925958029092501790740),(1628,118757994471574),(1629,7951551351285401217082552576704534),(1630,1085496718316322982),(1631,1153061707440677054),(1632,4612194971918887485485),(1633,114852675792889671651598413),(1634,8560194570494699405465),(1635,284378441956153667655496561506096212356204640547864594),(1636,170432825442326),(1637,115759370166609492054605869),(1638,316950433490434824910536146980),(1639,1878071421746978845),(1640,302092432050355308020244086809),(1641,13134644792563942072356),(1642,1031438677367636137),(1643,15053106174030913511514),(1644,1720445434923458663),(1645,2596457946922032773125039213584444),(1646,93694961032856552475967504),(1648,1032480683002407275170045272084),(1649,20771662145633012960815346511126167597),(1650,128657693253789),(1651,1013431976647172250),(1652,309519165960682791220285775897),(1653,2535603290470288584192343247396889),(1654,12655015938598263078994),(1655,107598235323386772274618404),(1656,32040260867454665727688722),(1657,812120101421584147895967424520),(1658,120960574595220),(1659,8892371096552391483593),(1660,21270224108098994846508016178578137113),(1661,126035128930346452313145404),(1662,124826092376219787239112749),(1663,14056995514745554264126),(1664,114852675792889672121491516),(1665,102762421346442267177754649),(1666,127558718095509),(1667,13245338775502333993022),(1668,140754468823269),(1669,129757741752484),(1670,1062975420436652201),(1671,107598678076772488548261924),(1672,7969957298134318260360),(1673,107901241636127014692552764),(1674,114852565058374337016070204),(1675,140754468823213),(1676,1031443076219478164),(1677,7969957294285557760136),(1678,130870057148278909912268836),(1679,1144036915731415198),(1680,11474424317880851775570),(1682,871548477452536439869004161056),(1683,201763470950416),(1684,693275741697817789794676293649),(1685,115457138711704186634616879),(1686,102763306790159455309299732),(1687,9445818464106941358256),(1688,125908847075476),(1689,140754468741277),(1690,141295700803680),(1691,14020102025499026227260),(1692,17181941965),(1693,114856697196611289605898300),(1694,130307497607341),(1695,138554573095021),(1696,1396170314471637030),(1698,2580791),(1699,11437512781244827639827),(1701,15369216044),(1702,122060220710935),(1704,11437445230550160056342),(1705,102762421323925919114043412),(1706,15237465491538748669987),(1707,21270183535850635891957489159732084809),(1708,121504357056540),(1709,1787968636095430665),(1710,16979435613),(1711,940873120095352198418110316589),(1713,767558489734834402332453781520),(1714,792320314938127972792055300137),(1715,114852675792884723245228092),(1716,846786653983331405525146026057),(1717,8449599696438547783828),(1718,109957136162841),(1719,140754468741293),(1720,13134617770966043172905),(1721,881448370989410184924271812644),(1722,1031445275377049801),(1723,8560262144832692625606),(1724,128657827537100),(1726,1044950023857815697),(1727,20771662175347201271459659752184946708),(1728,103065464543666207076425796),(1729,2535571103425283910380594437718044),(1730,1148550411701772454),(1731,792315780876008606474164346905),(1732,792319407653467451461468618784),(1733,1148550412170936464),(1734,77380587593335931865243849),(1735,446467747433240150984278497232619707695112),(1736,990910679573143700),(1737,77380661380311127124738249),(1738,1148550411634614487),(1739,1148557007496159389),(1740,32154463441854623898315459030581878920089226690576),(1741,77379554490086765215948960),(1742,8634121187518332969124),(1743,140204713058524),(1744,15436791927),(1745,1085497818029531354),(1746,1139539913710534820),(1747,131950053400641),(1748,1148557009174143198),(1749,117108257234972),(1750,124826092412252981700501523),(1752,905319193217540233),(1753,106692426240240859199438880),(1754,139103926198300),(1755,633901773564607953291932598487),(1756,1153061708313092311),(1757,118761551200393),(1758,106114550341785),(1759,720660063085305865),(1760,129757741613229),(1761,129757741752493),(1762,1148548761561784510),(1763,77380144848956864553558161),(1764,119307280056392),(1766,3579585415647111685681742574770733780062904340),(1768,9372085523310244790445),(1772,29015916919841163728584713),(1773,9372085526059292524736),(1775,15302557813),(1779,846789374619841371450957774870),(1780,10268876828),(1781,72846230213461798211363014),(1782,13134644787066249257001),(1784,109958210052197),(1785,116554742833239),(1786,118761551339668),(1789,10537246764),(1790,12886278201),(1794,14765695124),(1795,792320315380849830560816013353),(1796,109958210052137),(1797,139102516387988),(1799,97024488351338443242455096),(1801,8560262138234951475336),(1802,132506722279468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478605,get4 s2478605 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478605 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25446a849f0801 0x26c341808f088e 0x1acc18288ad118a 0x34844fe40398072) (w 0x17a445d408f8a3a 0x77624887cc812b 0xc3e33c82d31891 0x143617280a91565)) (q (w 0x9a45008a311289 0x17ee12d8a388b47 0x251c47d8697169d 0x1c9e341881e8dff) (w 0x14fa3c1c8e700a5 0x6342fd47cd8bc6 0x17342de8b388bf7 0xc945548cf9176e))) (q (q (w 0xb7c33c86d9086a 0x14dc341857d056e 0x2143bf45378592 0x10bc05489bb103f) (w 0x65c45d8023118e 0xe446682df056e 0x227646188d5116a 0x317c3e08af91165)) (q (w 0x227421c8ae111cf 0xadc3418537118a 0x1b644618039116a 0x14de16f88cd11aa) (w 0x266c2648089057d 0x2e3455386bb12fe 0x1ed44a388ef120e 0x19e434587c10f86)))) (q (q (q (w 0x250c64e42bf87b2 0x15bc576827105ce 0xc34586d90a3a 0x2aac5968a8a913b) (w 0xb7c0548061057e 0xc945db8bcb0006 0xacc21a86d90592 0x17343c048fd8d06)) (q (w 0x1a2c36c8c45061a 0x1e0616482df0cf2 0x8ac41484cb0f4d 0x330c65482710e22) (w 0x22740ab888f1336 0xb2416f868b0db2 0x55a115c6830006 0x1f044ad894705ce))) (q (q (w 0x30bc4f085cd0b7a 0x1e0409e814f0456 0x2edc159868311fa 0xc21a83251796) (w 0x1a2c36c88c30072 0x235416482df0cf2 0xacc01c422b837e 0x2a9c22f8d82913b)) (q (w 0x32a44e88aad15f2 0x241c3e088a3057a 0x1eac47d87ad0f6e 0xb7c33c868b0db2) (w 0x1bfc47348fd8592 0x23f452588c70872 0x8ac462889d0d06 0xe427382df0a6e))))) (q (q (q (q (w 0x8ae46688d50db2 0xb243c084bf17dd 0xacc17286831306 0x19e411588c902a6) (w 0x8ae46a8039119a 0x14de23a83db1579 0x1fce2e985c10fe5 0x9c2473c43917c1)) (q (w 0x381a47fc79305ce 0xb9415986d914ba 0x314c0a288b31a96 0x10bc36c88b50046) (w 0xb9416482b30152 0x34ea492c03911aa 0x233c49a8a37111e 0x1b6433d80c100c2))) (q (q (w 0xb24159819b0d06 0x18601c88d505ca 0x123c2a3845513d1 0x31f40a285b50ba6) (w 0x223c18689d1155a 0x164463c89350f82 0x66c36c877d11a2 0xb2415980a91566)) (q (w 0x249e462803905ca 0x12c4358a9b0c21 0xd040a7826304aa 0x103c186830b0d76) (w 0x1edc40087c11146 0x1eac3d888fb0f5a 0x19a449d8a4b0992 0x1a0c34586d9124e)))) (q (q (q (w 0xb2415980a9085e 0x2de2435c03905ca 0x51445984a1013e 0x24d43e0830d026e) (w 0x184462886b1176 0x2a455988c9124a 0xb2436c88c3118e 0xe415988d50456)) (q (w 0x89c2b1406185ca 0x233c2c185d308ea 0x3044e88aad18fa 0xb24001867b1552) (w 0x1aec2fe87c3120e 0x22d470387c1128e 0x1a0c36c80390566 0x89e17288d50d16))) (q (q (w 0xcfc2c185a311a1 0x10e42b485631192 0xa9c57088cf034e 0xacc11588c313fa) (w 0x17f447d80610072 0x1a0c36c89470d76 0x168e17288d50d16 0x381c3e08227118a)) (q (w 0xacc46a822b0db2 0x21ae01c88b505ca 0x304492cc99119d 0x235416486d91552) (w 0x317a493c6830072 0x28b446488b30872 0x168c3e08939969a 0xacc46a82c90db2)))))) (q (q (q (q (q (w 0x2314030803905ca 0x22d443588bb124e 0x178c2a345a38456 0x2edc1c6831f10d7) (w 0x132c4d7492788aa 0x1ccc39b88290fe6 0xc2c09e814f04aa 0x242c33d86d9061a)) (q (w 0x16d42a0493b8d16 0x24ec3e1890713a2 0x1b640cd8c79124e 0xb94164867b0d06) (w 0x249e2c880390566 0xe446a84350182 0x24e401c49438d06 0x25162c885409273))) (q (q (w 0x25044abc34d0841 0xaa415380a3034e 0x2a9c35d84bb0bfa 0x24e43e088fb128e) (w 0xb2434586d91283 0xb9401c82b311aa 0x168c4a188c50d06 0x8ac46180610812)) (q (w 0x3042c889149287 0x250446240c191aa 0xb2434586d90182 0xe415988d50456) (w 0x168c030868305ca 0xd62030c9431176 0x1012060c87519e2 0xd66085822b8022)))) (q (q (q (w 0x184462800317fd 0x317c28783588b47 0x23644598d6f013e 0x292c47d87c1145a) (w 0xe446886dd0566 0x168c24f82df118e 0xd660308b5100c2 0x2a4287cc251495)) (q (w 0x1b7c01c82b305ca 0x1acc58283591192 0x230c01c88c7085e 0x168e59588ba86b3) (w 0x239a36ecd591bb5 0x234400188c5093e 0x239e030835916a2 0x182c0d980a50181))) (q (q (w 0x271c2b782e70aa2 0x23ec21b815710be 0x251c36f86bb0d7a 0x38465740c18d2e) (w 0x1cd454441578d2e 0x23ec3e4802304b6 0xb9e36f853d0f82 0x154647383111189)) (q (w 0x32c22fdc2c50bf5 0x2be43e28755103e 0x8c2be85fb1176 0x1b7c44e88b51186) (w 0xe447388c902a6 0x22cc04f8e0a8bf7 0x18446685fb103f 0x1a7436e45fb8aa2))))) (q (q (q (q (w 0x2dc465846dd87ca 0x1f1417387551176 0x17ec16f86dd145a 0x1acc18288b50aa2) (w 0xe40a988c300c2 0x227447388c90dbe 0x221c25f80c085cf 0x251c3f087f70d7a)) (q (w 0x24e43e087c50f8e 0x1b7c4618039058a 0x6fc44e88e71192 0x154434182e506b2) (w 0x2b72060c69705ce 0x1aec052817d045e 0x251c4e3885f0576 0x2be43e088fb0f6a))) (q (q (w 0x1a0c17286df058e 0x35646e8417d8d2e 0xc1406088bb02fa 0x18434e80390d66) (w 0xf9444e88e71192 0x11b435840c18aa2 0x21d453584fb168a 0x8bc06f84bb0b4e)) (q (w 0xaec15e86bd0d76 0x1ed44a3883910be 0x2be43e087c911f6 0x233436e8697058e) (w 0x154417286830182 0x54c36f8437113a 0x1acc18288e71192 0x18646180610072)))) (q (q (q (w 0xe32060c68b0eb5 0x10b4287417d865e 0x12ec70742e78152 0xcbe1728bef169a) (w 0x31fa1acc67b1255 0x962287cca90c16 0x318a12cc88f128e 0x21b412c8cc31952)) (q (w 0x2dec5968737105e 0x1a2c36c803916de 0x2c1458b867b0006 0x143c4ad42598d66) (w 0x14741ac8475090e 0x2dbc5bd8b2d04b2 0xf6401c868b0db2 0x1acc5828b17118e))) (q (q (w 0x14b45c5870c84b3 0x32a426387ed057e 0x2e345538cc313a2 0x1f043e18947120e) (w 0x19ec34586d904b2 0xe460488c707b2 0xb243598b05162e 0xe212cc2e5116a)) (q (w 0x1f0415642bf9556 0x271c5da88fb0992 0x9640df82bf0592 0xb9446380a90006) (w 0x1acc5828b170072 0x1e0212cc8d509ce 0x11d412b82670f22 0x330c5568ca908de))))))) (q (q (q (q (q (q (w 0x65c16481cd1552 0x19ec001868b0db2 0xe41598c090d06 0x184428e892a832f) (w 0x24ec1c1847507b6 0x251c478886d0d76 0x53c447889b0e6e 0x266c5238255027a)) (q (w 0x1a2c36c82d3061e 0xe4159867b0006 0x1ef415d41cd8d06 0x23fc13888a90452) (w 0x27841868b2d029e 0xe4159868b0db2 0x2d4c66342578592 0x241c5c58475090e))) (q (q (w 0x1f0c06288fb0f6a 0x1b6428e82570f82 0x3024341867b0d16 0x1842ca80390566) (w 0xc46888bb0502 0xe32062c2c9116a 0x233c1a48c9513c6 0x22ec0c98c8d018a)) (q (w 0x22cc0cb88b5039a 0x10fc16f82b31812 0x235401c82590812 0x234403083cd119a) (w 0x231418888c50006 0x65e0d28c20818b 0x231406281bf044d 0x292c0618926839b)))) (q (q (q (w 0xc3444087ab138e 0x234433d86d913c2 0xacc16f82c90006 0x121c5b540c38072) (w 0xaf455689d108b6 0x23ec3da8907138e 0x22d406187c10f86 0x19ec34586d9039a)) (q (w 0xe41598c090592 0x31446a88c505be 0xc468858f1c2a 0x30e46280c500c2) (w 0x12ec45983cd0a25 0x2a9c09b814511a2 0xb94341830f0efa 0xb4c4cd888f128e))) (q (q (w 0x30c22286d90072 0x227446a867900c2 0x12ec55088ce818b 0x1aec35f867f160a) (w 0x267446741cd8d66 0x27f446380a3044f 0xe447e8a4b0552 0x111427383e511aa)) (q (w 0xb9444e80610186 0x17f40e642578d06 0x165414089470cb6 0x16d469f87c1079a) (w 0x51416a8c45061a 0x95c45a8c5f1166 0x227406288bb05ca 0x111434586d90072))))) (q (q (q (q (w 0x233433c80610186 0x11b446d40c591aa 0x77212bc5cb0d4a 0x163c4e088db0baa) (w 0x6944f54259888a 0x241c12b4267919e 0x1b6413189e10f86 0x234446a82c9088a)) (q (w 0x18406180c504b2 0x17c212bc0390566 0xcd412b88bb0342 0x30c0308445018a) (w 0x95e67b88ce818b 0x1434463843b065d 0x232416482b30d06 0xe446a80c3018a))) (q (q (w 0x2a446340c380c2 0x316211843f026a 0x23443418b510079 0xe06188c50006) (w 0x370201ec42d127d 0x369425442ad8bde 0xab615688ba857f 0xb7e3418c2d118d)) (q (w 0xc030844517c1 0xc4616388b2861f 0x3f20e6c54d0399 0x12ec2748a6b01be) (w 0x1a0c33286bd1b9a 0x1f0c3b387c1128e 0x1a5c0e6885e865f 0x22d44a5832f0a66)))) (q (q (q (w 0xb7c467851d181e 0x1f0c47d8947108a 0x22cc168853d0f82 0x21418f8153136a) (w 0x16d46e888bb0802 0x1c043298c3f196a 0x1ac435786b3060a 0xb9c463843b07fe)) (q (w 0xb9418788c90dbe 0x18401c82b30d06 0x29620e6c0c30006 0xa9c15481b50366) (w 0xb7c4678037061f 0x356429e87c111f6 0xb9c463843b0d3a 0x30c24f88c90dbe))) (q (q (w 0xe415982e50d06 0xb7e030800307ca 0xb7c08080851959 0xb4429e87c30ece) (w 0x22c434e8d5908da 0x231c21d83e5095a 0x127c46486df05ce 0x1a0c17280c3039a)) (q (w 0xc03080390566 0xcbe4fe88b485bf 0x64c10f81e9139d 0x1ed42ef832f0502) (w 0x233c5a687c111f6 0x177c356870119ee 0xc1425482df1176 0xb9c46380610d66)))))) (q (q (q (q (q (w 0x232436f82b30d06 0x30c00181cd093e 0x3564163803905ca 0xc1f2869d039a) (w 0x111446d41cd8186 0xacc36f82e685bf 0xcbe34182e50072 0x231c19782df1191)) (q (w 0x1840e688cd1aea 0x1e2450442df8006 0x16143e288d1119e 0x22d436f830d0b1e) (w 0x22c416889c1030a 0x2d146d28d0d1192 0x12a424f84ad1ab2 0x30c34e82df092e))) (q (q (w 0xb9401c82b307ca 0x1840e688cd066a 0x233419a82ad0006 0x1840618003039a) (w 0xe62ca865e8007 0x21aa030c47516e5 0x30d42a040c38662 0xb7e16288bc839b)) (q (w 0x2df429c8c690a65 0x7bc4e742e580c2 0xd6634789b2865f 0xd62237c4871acd) (w 0x2cbc4ad43598cf6 0x12ec3df44978a6e 0x19b40bf82aa8953 0x13264dc88c682ff)))) (q (q (q (w 0xa72274c9590999 0x319424b450d8ffe 0x1a4433d81f303de 0x1b2c26c8d8a892f) (w 0x22ea287c6ef0d9a 0x347442645139a7a 0x14e62b88ded031a 0x256a29ec2770cb9)) (q (w 0x1e821c7c38d071e 0x3f20bfcc6502fe 0x6ac441454d88fe 0x136c59d4551830e) (w 0x15ec0c681d28be3 0x194e1ed83f68bf7 0x196e37484af1b3d 0x1abc35685ad11c9))) (q (q (w 0x34e454986ac8ccb 0x1b6641d84ce8d7f 0xef44e98d5d09f5 0x1b7e5ff88c88dbb) (w 0x1b6661e801f0db1 0x1c064cf85ed0a7d 0x23223bec00311ad 0x23223c0c8d5132e)) (q (w 0x1e4646389b91362 0x11be237835910a9 0x2322417c4a51691 0x22406548558866) (w 0x1a8c1ce8bbb16d6 0x241c3aa83590d42 0x1f043e187c50f6a 0x1a4433d82db061a))))) (q (q (q (q (w 0x22ec0228220873b 0x1cbc3ae87a5092e 0xaf415d81e90452 0x223c44a87b51012) (w 0x21ae12888b30d22 0x23445b08d9512ad 0x21ac351846f08da 0x1354348867b05b6)) (q (w 0x2dac11782a490eb 0x1a8c2d0848712b6 0x1ed448382bb06b2 0x27dc3e087c311f6) (w 0x1686348867b0616 0x18bc6ca8b1f04e1 0x9a40ca88b484e3 0x125c45d827111a2))) (q (q (w 0x8a4397875d0f4a 0x1ed440482bd0576 0x1a84447889511f6 0x168412888750b6a) (w 0x19ec16d839d029e 0x656459815f0d22 0x4bc0ca84230835 0x1b2412682fd021a)) (q (w 0x65618288c709aa 0x4ac4178ce70719 0x186412682fd02be 0x231c46884d51912) (w 0x57e18286e31166 0xc320cac4c9032a 0x1ed447882bd142e 0x2322138c88f1136)))) (q (q (q (w 0xb6c348890b032a 0x2b5c15d419591aa 0x1e2c12881e90616 0x16d469f81a11422) (w 0x129402382710d42 0x45443540478d22 0x23ec4788b530616 0x45616d888f1136)) (q (w 0x34fc0d080450445 0x233c34381150d42 0x19ec2d685b10c46 0x330445d88b30d22) (w 0xc2c596846e822b 0x19ec16d87c1111e 0x108c3438a8084e3 0xe343118115119e))) (q (q (w 0x231c26a86d119ce 0x1bbc66088bb008e 0x23ec33d88b31192 0x9c43da82bd01be) (w 0x1b4c001890b1a6a 0x45616d8691032a 0x22d40c980450439 0x22ec185825104d2)) (q (w 0x16d42d9439d83d2 0xe743e189070d42 0x4543638ce7071a 0xaf415d80df03d2) (w 0x22ec02382710f6a 0x34d426a86ef1982 0xc45988c71192 0x242c33d81950da6)))))))) (q (q (q (q (q (q (q (w 0x11e46a82db0d22 0x16a4243814f12b5 0xc341858b2d0452 0x1f0415d83590d46) (w 0x1eac47d87b7120e 0xb6c3488a4b19a2 0x45633d804707b2 0x13344128c651661)) (q (w 0x117c08c85a90302 0x1edc47782bd0576 0x292c0c0ccd10f56 0x4543728691176a) (w 0xf6416d80030cf6 0x11e46a80470852 0xe3408ac5d91175 0x8a648686a0832b))) (q (q (w 0x9c62f1858f0cad 0x2a415481811769 0x606348842907b2 0xd664fe8be30435) (w 0x6021cec6e31ac9 0x27f20c0c6890cf6 0x15d4444446f85b6 0xf3426a8d9a892f)) (q (w 0x1bbc42044c98dde 0x137626e86cc899b 0x298c2aa85a70e81 0x1bac69988b28b43) (w 0x12ec36445a9808e 0xc343e4883909ee 0x199446881530dce 0xb6c32d88551192)))) (q (q (q (w 0x176602386af08da 0xe022f1c12505f9 0x35c43bc4381837e 0x1b1e0cf850c8ccb) (w 0x1b7436386651175 0x231c56788cd0af6 0x11bc4618a4b119e 0x20e41c088b51046)) (q (w 0x1f2447d88450fee 0xc343e087c30f8e 0x215446488d102a6 0xb6c32d85d90da6) (w 0x11e45980470b52 0x354a1c0c4bb1769 0xadc1fe446f88f6 0x30a41864047808e))) (q (q (w 0x10840518134856f 0x31420d447b85b6 0x11ec09a834d0146 0x233c34384d505b6) (w 0x4d6054892c818b 0x3164688d950189 0x178c3c8447b918e 0xf342648595139a)) (q (w 0x231c23d84351186 0xc143488181056e 0x11c0a282db0006 0x11ee46a88d109ce) (w 0x17942c789130611 0x22ec47d88cd0f82 0x233c4b389fd06b2 0x230c19f8349079a))))) (q (q (q (q (w 0x314211843517b2 0x2344023814505b6 0x4d2062c47b116a 0x31446383d90852) (w 0x139c36f804711aa 0x4d624986ae818b 0x23543718691056d 0x1afa15bc14505b6)) (q (w 0xadc26a8da9026a 0x112a062c047018a 0xb6c46384290152 0x31602380c5026b) (w 0xd9621083650699 0x23543c087c305d1 0x112e464808d05b6 0x31422585f10269))) (q (q (w 0x1a1c187447b808e 0x23dc0d9855a8993 0x1eac3d787670fea 0x954130851d0992) (w 0x17a42f088bb119a 0xcfc1a683630cc2 0x4bc21083650836 0xb6c182825105fa)) (q (w 0x232423f808d028a 0x18842fe86cd0d0e 0x4d4467847b0d92 0x6ce02380c50896) (w 0x4040688057061d 0x1f1447d87670eaa 0x6cc18487c10f86 0x51416d88cf0d0e)))) (q (q (q (w 0x232423f8855011a 0x22d20d9c047018a 0x364c4ee88c3146a 0x32d425883a11572) (w 0x321c6db8db9119a 0xf9435781b30c3a 0x112c09a88c901e2 0x35520d9c047018a)) (q (w 0x9c0fb81b10312 0x1c3440187330656 0x209441487d10e4a 0x9e22f84cf104e) (w 0x13dc5c788df014a 0xfd413680d1145e 0x23bc3aa88390a9a 0x1f0c3e287c90ece))) (q (q (w 0x1b9c0aa830d0f82 0x4d420481b311a2 0x2340a282db0006 0x314464847f10aa) (w 0x1e02062c2b3008e 0xfd209ac6e90dde 0x1f408e8a2f004e 0x11fc60182390a9a)) (q (w 0x9b4068894911be 0xadc37588551192 0x1d5441c813511a2 0x1f143e4876711de) (w 0xacc18687c10f86 0x2340a282db0006 0x9e06280470da6 0x11e046867b196d)))))) (q (q (q (q (q (w 0xc32062c75311de 0x170c4a9413592a2 0x6ce4088c8e82ab 0x9e001802711ad) (w 0x35ca0fbc5fd0e8d 0x1dfa11cc69f0ce2 0x9c16288bb013a 0x95652588c6813b)) (q (w 0x9e013809d0621 0x2a4463843912f9 0x100204ec8c50146 0x27c52588c70872) (w 0x128418687c111f6 0x9c46288c905b6 0x368c41f426185be 0x32fc2878619051a))) (q (q (w 0x814184426d8d96 0x21143e082bb0a6a 0xaa43d588fb0f6e 0x1a1c28e85cf0cf2) (w 0x162c2c888cf119a 0x1a4416d82d30ad6 0x9c4f388c4856f 0x1b4c0af87908623)) (q (w 0x321c541878282bf 0x14741b2c8cf0c3a 0x116c24783990a76 0xaf435381f3040a) (w 0x1edc42289070576 0x57c52f8a4b0f56 0x1a4416d82d30da6 0x9c464809d056e)))) (q (q (q (w 0x235433c85cf1b4e 0xadc0788311119a 0x369c01388c9013a 0x98445a88bb11aa) (w 0xc4621c8bd884c3 0x1edc48387c1122d 0x1a4416987ab11f6 0x231c6ca88ce8733)) (q (w 0xe641548a4b0d0e 0x9c04e89fb11a2 0x134c235439985b6 0x66c2c88c79071e) (w 0x116c33c88cd0897 0x7b410380df0d4a 0xaf418588d903e6 0x1edc48387c10576))) (q (q (w 0x198c15487ab11f6 0x4f416d86910732 0x128445a8261029e 0x235445d82d3118a) (w 0xe6601388c9013a 0x37c208845f0895 0xaf41a081f303da 0x1edc40088cf0576)) (q (w 0xd2c3d587b11916 0x10243448a4b085e 0xb4c0a7813d02be 0x25bc4618307013a) (w 0x1a4436981371b4e 0x4f601388c511aa 0x11640f981ef19e1 0xaf429986a70102))))) (q (q (q (q (w 0x211448387a10576 0x147415487ab0f6e 0x173c34886870ade 0x365446340818cf2) (w 0x8ac082414f9496 0x1eac3db82bd01be 0x233404088cf029e 0xb4c078809f027a)) (q (w 0x4dc4b788c3013a 0x1a4401388c50942 0x235436983071b4e 0x22d445d88c90732) (w 0x16444f3408184c2 0x1fb4052870c820b 0x34dc24084710552 0x41446885cb1a2a))) (q (q (w 0x9c3e18907118a 0x1ed415d81ef03e6 0xc343e088fb0d22 0xb6c16986e502a6) (w 0x23342e78d00820b 0xc343e18907020a 0x22d40a982db0d22 0x22ec46a86e505a6)) (q (w 0x1bac4aa40818102 0x2332082c027118a 0x2fc4443856b13ce 0x231c4da843b1186) (w 0x1f1c3fb82db14be 0x23442da8d8704c6 0x1abc36986e90d62 0x2314078869d1ab2)))) (q (q (q (w 0x4144648153004e 0x20445a88bb058a 0x241c69b82a88103 0xc343e087c311f6) (w 0x7845f681bc820b 0x33c184801b04a2 0x10bc49a87510f82 0x15241a68311118e)) (q (w 0x230c013809d118a 0x322c6ca834a827b 0x9b416c813c829f 0x53c467819b0b22) (w 0x34d401388c504b2 0x4f646886b31192 0x226c47882db05d1 0x53e37284850d4a))) (q (q (w 0x22ec1688145027a 0x27416d8104827b 0x241c35284851192 0x1b8c13183130f86) (w 0xb440a28027027a 0x251446841059176 0x66c08285b50b96 0x20445d88b311aa)) (q (w 0x231418888c6820b 0x23440a282b6827b 0x57e01388c9013a 0xc24687801b0ccd) (w 0x1d443e08843019e 0x31c40d3842f126a 0xd3409e82db0ade 0x173c168814506a2))))))) (q (q (q (q (q (q (w 0x9c464809d0cf2 0x2dfc0ee409d8a92 0x25d209ec4d5099a 0x111409e834f005a) (w 0x23142a4809d1186 0x34d446488d1004e 0xd94459815f0d66 0x1acc4648d3502be)) (q (w 0xb440a788d11166 0x22ec2e780811166 0x27646a8105119a 0x27409ec67913f5) (w 0x22ec46a8105119a 0x4161d585f6813b 0x231446886e91835 0x127c357414f804e))) (q (q (w 0x57e01388c50dd6 0x24820eec2a3061d 0x31e0a280c711c2 0x231a0f0c2e30551) (w 0x180c3a1422b94be 0x1c3440181b103e2 0x133c1708827104a 0x32c59386d9014a)) (q (w 0x10dc61e826301a2 0x21469842598dce 0x237c236847304b2 0x1acc4618437145e) (w 0x1d543e386e7028a 0x361c3e488390f8a 0x231420482d11192 0xcd415f4259804e)))) (q (q (q (w 0x23140cd82591aea 0x274c0ee4259804e 0x1a1c2b6851d0aae 0x10744ce833f119e) (w 0x1f0448188fb0146 0x221c461843b0b8e 0x361c3e387f70dce 0x77601388c505a2)) (q (w 0x147430389d3018d 0x240c47d86870ada 0x171c3e287550f82 0x1f1c3fb86e7110e) (w 0x30e2063c2d11b0e 0x31a130c43b0692 0x30140f040c783ba 0x100c18f81c90316))) (q (q (w 0x274c0638085010e 0x1a1c2b6851d0c0e 0x230c21d8261119e 0x96446685c7110e) (w 0x1b9c01388c50172 0x21143e0890311f6 0x361c3e387f70f86 0x8ac0af88c905a2)) (q (w 0x53c1688263028a 0x27404088bb1166 0x295c61e4081916a 0x31e4f487cc813b) (w 0xb6c53a890905d1 0x57e33c814f8dca 0x30620eec5931319 0x28414e41e19a2e))))) (q (q (q (q (w 0x231445a81930457 0x1502040c081004e 0x54c6c442598bba 0x98e693861284c3) (w 0x9b61d883bb15e1 0x79a08dc1130235 0x72215bc19b0b22 0xb3445b42bf9092)) (q (w 0x72216fc2df1182 0x173c43082e19456 0xb8e2be825b031a 0x27ca06ccd1b01b1) (w 0x15f45e142e98b9e 0xc3612f85fa860f 0x103420580ad0e71 0xc3e4c58a1e815b))) (q (q (w 0xc461c3838b0bf1 0x23dc0f682530421 0x226c3b5879f10fe 0x19e42e786910d4e) (w 0xd960a384850596 0xe661c3838b0be9 0xbc415d82310d75 0x10460468c0285e3)) (q (w 0x10760a682d10625 0x112e33d85cf0e55 0xbcc15e81190d79 0x11ae1e8865e8233) (w 0x19ec47789071591 0x1a342de869e88e7 0x172c16b86a488f7 0x1336521869e891f)))) (q (q (q (w 0x2e7a287cbf70d4d 0x1cbc3d988ef02fe 0xbd40a8881b1026 0x2a438c87bf05ee) (w 0x1a2c26083d905ce 0x5fe23e867b0d06 0xf2062c0c50821 0x31bc3f8454d906a)) (q (w 0x162e2bb89ee8aaf 0x1d7a0bfc6d702fd 0x227c2c545a98d22 0x23448883f48bb3) (w 0x1776245869f1132 0x155a2f0c2450b65 0x2dd22abc51d035e 0xbbc37f45e38d2e))) (q (q (w 0x20604088d68bd3 0x174410c839b0391 0x17c667d87aa8737 0x344a069c0d317c9) (w 0x180e18385fb8b9e 0x184e36b8ccb0e95 0x2b120b8c1710639 0xaf44e780e101c6)) (q (w 0x17ec6f6465b8d2e 0x1b8424745fb8cf2 0x11a40964663890a 0x13ec03281da825b) (w 0x281a234c151003a 0x14ca332c845120e 0x199e33c85c30af2 0x241c422818d05d1)))))) (q (q (q (q (q (w 0x1af6446889285d3 0x1afe15e89290d41 0x55a363c8470ccd 0x10c4671415785e6) (w 0xd960c6836485e7 0x264a2a6c8090a99 0x66411546d188fe 0x6a40f781828db3)) (q (w 0x38415e46dd8a42 0x1340388d108dd7 0x1cae0a181008e33 0x2b92173c6db05cd) (w 0x341414e430f861e 0x29c09c80ca8e73 0x20e07180828e87 0x357a3a5c0a91bcd))) (q (q (w 0x54439b4755859a 0x2b7c3f5848109f6 0x184443684bf098a 0x1dfe34b895e8c23) (w 0x22ba3c0c2f514b5 0x11c434f47838b96 0x163c4e0478b8d1e 0x1e9621e84008f23)) (q (w 0x14da3e4c02915d1 0x11f44cc45378d1e 0x1b9c6d98a2e8f9b 0x226442582388fe3) (w 0x208e13586408473 0x16c1ae482f877a 0x1d56348875486bb 0x6da41fc15109f5)))) (q (q (q (w 0x2afa0dbc3450fb2 0xe941eb47d98046 0x3e607c80ce874b 0x195a329c4750ca5) (w 0x36041f948418baa 0x10c4370847d1aae 0x166242ac3250cfa 0x160c46745998a92)) (q (w 0xd362a4834c8b07 0xd3a316c5490c59 0x1874467434f8a92 0x15862b088ce8c3b) (w 0x233a2b3c567119d 0x159446745638ac6 0x15a62b488ce8acb 0x18a20dec5490379))) (q (q (w 0x162446746298a92 0x16162c288ce8b13 0x233a2cbc5490b2d 0x1574467458d8b1a) (w 0x185e30b88ce8abb 0x233a311c623119d 0x187c46746278c4e 0xd261a488ce8c3f)) (q (w 0x233a2afc55f119d 0x27ac46741b98372 0x21d655288ce90d7 0x233a42dc85b119d) (w 0x2c1c467488196c6 0x221e5ef88ce9107 0x233a444cc8b119d 0x32444674893990e))))) (q (q (q (q (w 0x227e64a88ce913b 0x233a458cacf119d 0x275446748b7958e 0x230665e88ce917b) (w 0x233a20fc41f119d 0x20544674837906e 0x23666c988ce902b 0x233a46fc5491b41)) (q (w 0x2a7c46748e1934e 0xda62a4836891cf 0x233a2a4cb5f119d 0x1c9c46748fd93ca) (w 0x23fe6c288ce8e4f 0x1332467ca15119d 0x170c42a86730cea 0x1b8433d8579064a))) (q (q (w 0x74435344cd88fa 0x215621d841683a3 0x242e2628b2309ed 0x2d1c01186bd0199) (w 0x196a35ec78f0e3e 0x8f40dd465b8596 0xa661018298921b 0x14a3d2c09b0f49)) (q (w 0xeec44549138372 0x4cc11f82fc922f 0x249e36586c90cb2 0x344066814314b1) (w 0x24ae197865a9253 0x13764d584dd00a5 0x1b22496c43b044d 0x5844eb49358c3a)))) (q (q (q (w 0x24ee6058a289273 0x338a49fc18d15c9 0x272402349418916 0x13b24a1c67b0916) (w 0x1b545804945856a 0x15d42e5825f0c0a 0xac41ce49518d16 0x225464083fa873b)) (q (w 0x72442588471222 0x254e33d83250afa 0x23fa4aac61d0d95 0x275c45e49578b06) (w 0x328a45ecc9b1126 0x163c4c649598052 0x76400e871292bb 0x122c0e8495f96ba))) (q (q (w 0x259e48388ef05ae 0x30e24b7c5951989 0x9fc18a49758692 0xfec33a866692fb) (w 0xbbc39343fb864a 0xebc24084fa8e4f 0x260e05487a892ff 0x23224c5c3490acd)) (q (w 0x1be44644445888a 0x5be0b788c88df3 0x2322379c6f31191 0x127c46446f58dea) (w 0x111e22388c8893f 0x2322283c5071191 0x13f446446fb8df6 0x129e25388c889fb))))))))) (q (q (q (q (q (q (q (q (w 0x23220b6c16d1191 0x1284464416982d2 0x1bbe37788c88943 0x23221e1c3c31191) (w 0x129446444a38946 0x127624e88c8894b 0x23221e3c3c71191 0x134c46444d589aa)) (q (w 0x136626c88c889a7 0x232226bc4d71191 0x140446444ff89fe 0xf361e688c88a03) (w 0x23221e7c3cf1191 0xf4c46445038a06 0xf261e488c887a7 0x2322282c5051191))) (q (q (w 0x10fc464450b8a16 0x110622088c8887f 0x232221cc4391191 0x1424464417582ea) (w 0x124624888c88a13 0x2322249c4931191 0x13444644495892a 0x5960b288c889a3)) (q (w 0x23220b1c1631191 0x5cc464417782ee 0x146e28d88c882e7 0x2322288c5111191) (w 0x145c46445158a2a 0x146628c88c88a2f 0x138a270c4e709c1 0x139c1ea44e389ce)))) (q (q (q (w 0x1c0e273870287ab 0x12c2228c4e708a1 0x139c25a44b189ce 0x5e62738178896b) (w 0x1132229c4e708a5 0x139c37e444d89ce 0x30636a80c089cf 0x11ea138c3c504e1)) (q (w 0x1a0c3bf43c58cf2 0x178e34185e288f7 0x254237ec6851ad1 0x1a0c4d1477f8cfe) (w 0x31e1c380c69193 0x1992173c68305cd 0x62c36e46658cf2 0x1e0634187808dbb))) (q (q (w 0xbfa3ecc5770fb1 0x15e41ab42ff8226 0x180e33c860286af 0xbc208cc6970231) (w 0x1a4435f42f18d2e 0x8e62e182388d7f 0x155a047c687011d 0x2fc0bf45578d0e)) (q (w 0x2b634480ac817f 0x24aa0bfc6830dfd 0x19e417246ff8596 0x600085a085cb) (w 0x146a2d0c6d70c21 0x197a308c97302ea 0x254602989d70c3e 0x144428d812702ee))))) (q (q (q (q (w 0x265e24f86ae824f 0x21524ccc3cd0cc1 0x16144e048558692 0x268e24e851a933b) (w 0xdd61a4843f06e9 0x269e1e781770a31 0x219a4d7c67b1afd 0xc45f486780a2)) (q (w 0x1eee3f187ba9363 0x146a4d9c787144d 0xad45ce43c7878e 0xf6421383f6936b) (w 0x16e02d81589373 0xfa4e0c6e71509 0x12441c649c9872e 0x1fb24e9c49d139b))) (q (q (w 0x278619489d58fa2 0x20a2420c6171081 0x21c07e47d78fae 0x124446d49e381c6) (w 0x279663c8d9c91b7 0x1bec0bb816512a1 0xdd4005837c92a3 0xf342c4843f0692)) (q (w 0x27ae1e6895086eb 0x27be04d8dbb01b9 0x35a4f9c6910bf5 0x277432f4a078136) (w 0x26662ca89989413 0xad43ec8963054d 0xb643bc4a11835e 0x22341298bc6942b)))) (q (q (q (w 0x285e0d780230b16 0x2812514c3d30a31 0x14a502c19b188e 0x1442516c16502ee) (w 0xd245474a2f887e 0x28ce1a4859a9463 0x89410f80691351 0x29144d583149353)) (q (w 0x151251bc16502ee 0x7dc32e4a438022 0xe9c25b41f78fea 0x291e0d08880896f) (w 0xc5418b816504f1 0x38c07388ea94af 0x11e435b846294b7 0x315c619865b14b6))) (q (q (w 0x19d402c8b1d0232 0x2e5459f839b17ae 0x293c5e989951ae2 0x171c0c6825f0af6) (w 0x1ed4166868b0daa 0x24bc5734059928e 0x1aaa08cc6db137e 0xe8428c44798946)) (q (w 0xb3447446b78a2a 0x59426b8518925f 0x124c251838c937f 0x24d444984e08947) (w 0x297e269893494bb 0x1aaa535c46d0a2d 0x9ec0de4a81893e 0x66c01487c903c6)))))) (q (q (q (q (q (w 0x9ee37d8bc483c7 0x29ca541c19b18f1 0x1eac3bc4a7385b6 0x2a3e6de80dc9517) (w 0x19c4299832711d5 0x2a461e28b3f0d3e 0x2df40c481a90e7d 0x6a43844a938e1a)) (q (w 0x2a6e15482a7014a 0x21c067813918ed 0x4e60d4892914ce 0x1f62494c6150c75) (w 0xad40c68ded1456 0x28ae3708a848fb3 0x16e065805b0199 0x256a279c06309e5))) (q (q (w 0x13da542c1f303da 0xf3432b44f389e6 0x2a7e4b98aba8caf 0x146a550c9510a2d) (w 0x2aa62228aa5879a 0x41c555c12b13ad 0x2ace0498317063a 0x145c28a83cd089d)) (q (w 0x5cc1e785189577 0x2b1e1e78052957f 0x2b260b9816300a5 0x2b3e46b86d511a9) (w 0x1382239c48b08e5 0x1bec4684ad588ca 0x2b6e4b588c295af 0x2b8628e856f19dd)))) (q (q (q (w 0x2b8e19185d115e9 0x1f32572c6710579 0x2b9e33d86e5172e 0x2ba607380e112b5) (w 0x13a2576c5fd0ac5 0x2c42274cb2f164a 0x125e2b88497031a 0x372578c01501b9)) (q (w 0x146257ac029012e 0x173c6754af98976 0x33fc3aa4b078852 0x2c46516831a9613) (w 0x10ec1a74b138df6 0x1ef44e74b1786fe 0x1dd630581f30eea 0x1e8c44784590d4d))) (q (q (w 0x143a22cc7b90f6a 0x116415e845b08c2 0x116e4a5822a88b3 0x2c22230c0371255) (w 0x2a41f1450f8daa 0x211c02c407f80fe 0x223c44d88950f3e 0x16616686790182)) (q (w 0x2eb2060c1410fe1 0x138a0a0c4ef17aa 0xd2411384170262 0x99c1a78dea844f) (w 0x21d21f1c3cd088a 0x10e41ff48758dde 0x149e293875e9257 0x265a584c5b51a29))))) (q (q (q (q (w 0x1941374b1f8df2 0x5bc2508aa880cb 0x10ec113426f8df6 0x2c8e37d8998844f) (w 0xc5c18a816513ad 0xbdc2654b258df6 0x18da35cc6b90d76 0xb92032c63900ca)) (q (w 0x24633a83dd0122 0x1a36346868f0fd9 0x2c9e365813309c1 0x150c2a285830bed) (w 0xf1466b869e9657 0x26ae4d58a3e965b 0x48251fc09b080d 0x29e05388c9098a))) (q (q (w 0x2eaa056c4bd0159 0x111446d44bd8b4a 0x236e21c84008b4b 0x2b1a4f5c9eb1551) (w 0x28b428a851b09b2 0x2cbe0508402958f 0xbc5474337866e 0x12144c94a8f8136)) (q (w 0x4fc17b80a69327 0x12ec051841e814f 0x2cde1dd8640883f 0x289a59cc6970e4d) (w 0x10dc45648ab9156 0x2ddc04f8cf4944f 0x32bc1978a5a9677 0x17a25a4c2cb0d2e)))) (q (q (q (w 0x2c9c5bf45e98872 0x8dc1194b278c32 0x2d3625f8c2a8467 0x1bf25a7c439082d) (w 0x20441ef875f08ba 0xcb64ea832c87bf 0x1f6a22ec2cd1175 0x1bf628e8325064e)) (q (w 0x1f6e0ba86f9062d 0x2abc097823f00a5 0x2a424eac317063a 0x2114483885d0f16) (w 0x2d02548c47d11de 0x351c4af4aaf8e12 0x21bc43d88fb0f1e 0x1dfc31c82f505ee))) (q (q (w 0x6bc34385cb04be 0x1b2a5a0c6050aea 0x2d46310865f047e 0x2bc2427c84f0e8d) (w 0xdf61be837b00ee 0x1a7c25d846d0a29 0x1a0c17786d5154e 0xd7a553c8a3112a)) (q (w 0x15e421a8ac1122e 0xa1445d49178046 0x2242438b7c95e3 0x287c1f980610cce) (w 0xc941ec88ef108a 0x51c63a89928ccf 0x2d5604883f2943f 0x1f7c47788450121))))))) (q (q (q (q (q (q (w 0x10d41928baf06be 0x2d525afc0230afa 0x10d419288ef108a 0x1b1c44a4b618afa) (w 0x170c6ab869f0cea 0x1b1e192868b0daa 0x2d8e34182f71ac5 0x2dae23e867b0d3d)) (q (w 0x6ae29281ab1941 0x13ce69584f30e5d 0x2d9a5b7c2ef139d 0x2b2428c4b678902) (w 0x18e031835c96e3 0x16aa088c1111491 0xb5c406435d8a46 0x1e0c49e86a48a47))) (q (q (w 0x13c0de45ab8b96 0x197c69783d51afa 0x20362bd884e87ab 0x23342bd88ff11a1) (w 0x213e0d7856b034e 0x13c40d0845d1a29 0x23542da86e10c7a 0x23146cb899d131a)) (q (w 0x1cbc0a38c651166 0x1fdc06780cd1a52 0x205c38f8c7b120e 0x6a40d6881b1026) (w 0x17f40e381c3038a 0x2a4461856b0ac6 0x15fc4ff842d117e 0x14a40d7895711a2)))) (q (q (q (w 0x263222ec1a7109e 0x117454388c5034a 0x15ac2b3833f085a 0x27fc05486891186) (w 0x6bc4ab88d10afe 0x11760d3884f0a52 0x169456383ab0719 0x24f6379899d088a)) (q (w 0x13744d58d3d148d 0x1c3463d871300aa 0xe4c54380891036 0x28b449e88c50852) (w 0x6fc054845d0de6 0x71c0e281a9035a 0x189c3118567067e 0x230c45f856b0ac6))) (q (q (w 0x23442bf89ff0d12 0x213c29481af12ae 0x13646d84393834e 0x23e4456445d8a32) (w 0x22ea1c9c84f0726 0xb6c18544dd948e 0xef463b493d91e2 0x21ec543863d0156)) (q (w 0x2fd431ec93d1036 0x159c19f81c3038a 0x14a44ff86890bfa 0x158c0cb85b50dce) (w 0x15fc46183930ad6 0x6bc427895711a2 0x23146f982c5034e 0x27fc47082671176))))) (q (q (q (q (w 0xe4c18287030a52 0x255c468857f1186 0x1c0e0d781a7109e 0x25e41c6849b10ed) (w 0xb2446a87010d5e 0x18f62da863c90ef 0x22ca470c1a5109d 0x18f4440493d98aa)) (q (w 0x37cc43b8bf511c2 0x1b9c3818267118a 0x159c19f81c3038a 0x15ac2b186230bfa) (w 0x27fc34488c30726 0x6bc4ab88d10afe 0x18f60d3884f0a52 0x22b456489730a29))) (q (q (w 0x134c24988c5004e 0x2bec380838d0b4a 0x1f0c66788b28e03 0xb6c28a839d092a) (w 0x9c456897309a6 0xf0c22e837e8e07 0x11764b98ac90662 0xb2422e87030719)) (q (w 0x117601388ad1592 0x16e43e083850a4d 0x1a444fb839d0b92 0x7140d781a905b6) (w 0xb2434484550386 0x19ec29489ff07b2 0x18f438088d51b4e 0x255c468857f1186)))) (q (q (q (w 0x158c31186270726 0x15ac0d781a7109e 0x2bfc1d5853e870b 0xe141c683310786) (w 0x2b244b9845d0d8a 0x23546d38027115a 0x15fc461863d0e02 0x188c313895711a2)) (q (w 0x6bc2b581a70ac6 0x35aa1c2c393109e 0xe8c1d5837f000e 0x16944ce8335071a) (w 0x18f41c288c5088a 0x188c468857f1186 0x69c42789570ac6 0x27a21c2c56b035e))) (q (q (w 0xe4e558853f113a 0x15ac4688ab10399 0xe8e0d28542873b 0x16b42b143318662) (w 0x65a22ec56b034e 0xe3422e88c30ad6 0x15fc2b588c30662 0xe8a198c1af073a)) (q (w 0x124c357439d8ad6 0xce41ce445d8df2 0xe76468857f1186 0xc45f88d51802) (w 0x862293c38511ae 0x226c3da879f08c2 0xbbc352853f911e 0x45c39b45c9859a)))))) (q (q (q (q (q (w 0x160439a89c7195e 0x22a445387b30f7a 0x1fb43f588190d76 0x17243f985c10ba6) (w 0x1b5c3458683090a 0x16d40e6411785de 0x23122e4c56b0b03 0x1a94236847d1676)) (q (w 0x22cc2e48727111e 0x245445d82cd022e 0x7142b581ad0dae 0x14a40e381c30382) (w 0x1a2c1988455035e 0x18bc1c288d70a4e 0x3541b38566822f 0x22b40ba809701ae))) (q (q (w 0xd9e05184090152 0x16d43238a6b0d4d 0x28b446281cd0cf6 0x158c20d861f0872) (w 0x28c1b388c709a2 0x125408443678df6 0xbbc01a84611166 0x174e0b788b28b93)) (q (w 0xc45f84610b92 0x160410c45c985de 0x1edc15e80df0b92 0xb341b389c70f56) (w 0x69c3cb89151176 0x70c0e081c50ad6 0xcc40d78003117e 0xbbc08b85270d16)))) (q (q (q (w 0xd9a2c0c38511ae 0x1a2c00188bf059a 0x160470a88fb138e 0x6bc0e2856b034e) (w 0x235c08b85270662 0x1c543f94367870a 0x37c03e85c90432 0x245445d82cd057a)) (q (w 0x23ec3da879f138e 0xbbc1b3888f1136 0x7040e2856b0352 0x1a2c19884550386) (w 0x45c1c288d70a4e 0x22ec0d08a0a822f 0x17dc0cb43678ad6 0x15fc46183670406))) (q (q (w 0x149c34e811711a2 0x15ac19883870716 0x1a2c2e786a6822f 0x1e7410843318cf2) (w 0x14ac5de4367939e 0x231c1ec8df30ebe 0x23ec4e380a3137a 0x1a5c34187970f36)) (q (w 0x22843614527918a 0x11843f587310f6e 0x149c43f82190076 0x124c232836703e6) (w 0x6b42da8cb508aa 0x70c0e081c5035e 0x11b42be88c30d06 0x377c165869705de))))) (q (q (q (q (w 0xc45f86f71836 0x15ec468838511ae 0x1bdc3568117119a 0x15ec4688003117e) (w 0xe1446b8117119a 0x173c29f833086cf 0xbbc165836711aa 0xe1446b81c30382)) (q (w 0xd9e2368117119a 0x1c9a293c6170719 0x22b229fc68b0dae 0x40c46380930152) (w 0x37c29f816f06ea 0x23ec3da89c7057a 0xcc410c888f006a 0x1a2c00188bf059a))) (q (q (w 0xcc201ac8cd0b9e 0x11b41668035130a 0xd646b82ef119a 0xd446a86f7095d) (w 0x15ac0d783671166 0x22fc0e181c1038a 0x23441c288d70006 0x23342be88c30af6)) (q (w 0x1abc46a4035822e 0x271c6a282bc8383 0xd9e34582ef059a 0x2aec40084a91189) (w 0x184c3d8816f04de 0x2a417782cd138e 0x233400188bf115a 0x59c559416f918e)))) (q (q (q (w 0x9bc4c5816e84df 0x70446b8003117e 0x1304216893682df 0x9be34586d7028e) (w 0x22fc58388c513d6 0xb5c34586790006 0x12bc4c588c6895f 0xf3430844af919a)) (q (w 0x25c404d84008a7f 0x231c29f85f3118a 0xb5c25788ad1316 0x22cc00188bf0382) (w 0x184a0b7c8d702de 0x262c46382ef059a 0x22fc37d86f711aa 0x234401a816f0006))) (q (q (w 0x23342be88c30af6 0x7141c288d7022e 0xd60d381af0ad6 0x2a452584291235) (w 0x34a409c416f87b2 0x100c3ac8423088a 0x443d888c51166 0x292c0b78045001a)) (q (w 0x187c4568c970152 0x158c3e588c7067e 0x69c0cf898b0ace 0x22fc1428683035a) (w 0xd417788bb0006 0x15ec468857d1186 0x7140e38117119a 0xe1446b81af0ad6)))))))) (q (q (q (q (q (q (q (w 0x11616c8314806b 0x33208bc2ef0d85 0x1462066c0a90852 0x254409cc53f08ca) (w 0x1f4a0e0c3cd12e6 0x319465d41c598ca 0x1bc445e41c78152 0x15a45198562850b)) (q (w 0x4821c2c5d70b5a 0xbdc5c788c905fe 0x27ba090c8fb098a 0x56a17fc44102ea) (w 0x2dc20adc7330ee2 0xbc1bf44af879a 0x8b431b402f87a2 0xb5c17445678c82))) (q (q (w 0xe5c22f87068b03 0x13dc27d80571392 0x20e4068810101fa 0x15e0a387590e3a) (w 0x1fca1cbc5e51175 0x161450544f78e9e 0x68445d45c9834a 0x16d42e585450343)) (q (w 0xa1e14388ba8baf 0x128a2f2c6e50f99 0x2542309c6f5184e 0x1aba30bc3cd0b12) (w 0x22ba309c6f50c26 0x97c60e463d8b8e 0x102e676840a8d77 0x9ca362c3af15c5)))) (q (q (q (w 0x115c27c404b8096 0x9ee13d88ba84e7 0x81c0e9445782ea 0x1c6c15d86a70412) (w 0x1eac3d787b7120e 0xb3434881af13fa 0x97c12e8262840f 0x13e634987ee8413)) (q (w 0x2b3210ec21d1175 0x25e445d46939a0e 0x14541d083d68deb 0x93431443a18a32) (w 0x1c065cc86a68c53 0x29da381c4410a29 0x2d8c15247078112 0x1c766948c77054b))) (q (q (w 0x94c386811b0e25 0x162c4468d5104ba 0x46e0d78023142e 0x2baa00ec01d1695) (w 0x19d457747279846 0x1d3e477884507ee 0x22ea141c2831175 0xa0445d41938326)) (q (w 0x67e0cf88ba8503 0x22ea2f7c5ef1175 0x87c45d4225844a 0x88611088ba843f) (w 0x22ea111c2231175 0x80c0fe4771921e 0xa56101829483fb 0x22ea148c2030521))))) (q (q (q (q (w 0x80c2fa427f84fe 0x17e610185f88beb 0x17da2efc5df1175 0x9d445d45f78406) (w 0x7ee0fd88ba84eb 0x22ea020c0411175 0x25ec45d40438086 0x1e764c888ba8f2f)) (q (w 0x7fa13bc2771175 0x291445d41ff8406 0x1fbe5d988ba8f9b 0x22ea40ccbc51175) (w 0x80c149484f9722 0xcee19d88ba8527 0x22ea43bcc671175 0x78445d425984b2))) (q (q (w 0xb7e10182de83c3 0x412188c2030621 0x249445d41058406 0x229e68b88ba9103) (w 0x22ea457c97d1175 0x80c43347cb8f96 0x22f64d488ba90cf 0x22ea470cdc31175)) (q (w 0x28dc45d453d8a7a 0x243e1018b2a9177 0x245a101c2030731 0x2a44dd4399864a) (w 0x1b545ce4915856a 0x121c38388ea922f 0x1d640308b3f1702 0x1e34477884516c2)))) (q (q (q (w 0x8c21a867b0f0e 0x312c3534061864a 0x170c6218691059e 0x241c42286790a3a) (w 0x19e413481549237 0xf45ea8c0282ab 0x153454c403d828e 0x249615a80c48a9b)) (q (w 0x2b7c43c88390da1 0x10cc58088690c02 0x22c1fb48698db6 0xe2c59343f787ba) (w 0x7960de81e490f3 0x32e2131c23104c5 0x10c42254937825e 0x121c642853a8897))) (q (q (w 0x1cfa29dc5cd064e 0x23c3fa8beb03de 0x13b417787ab0f5e 0x147433e81af056a) (w 0x1cfe0c686970ae2 0xc6a4abcc110f7d 0xb5c58349798492 0xc7445e831492f7)) (q (w 0x261639b87f292fb 0x1d76076875d0e5d 0x113a08ec11d099d 0x263628d851709a2) (w 0xb920d8c1b10e81 0x1d0642288ef0e0e 0x6342e782d70cc9 0x25604a86ac9323)))))) (q (q (q (q (q (w 0x2b224d4c2d305d1 0x1b6c36049ab849a 0xad4383811a8d83 0x1bec29f411b8046) (w 0x20ae34c882a9377 0x1aec0d385fd0ad1 0x173c62d49c9861a 0x273e48388451786)) (q (w 0x27624f4c04f151d 0x11aa4f5c3350892 0x69c57649ff8b2a 0x23a616788e89417) (w 0x2a92515c57f1455 0x2d52519c4450c2e 0x28de42288ef08fa 0x28ae12f85cb1455))) (q (q (w 0x197a250c4a11165 0x347c28c4a458a16 0x47c0324a478a36 0x814262863280cb) (w 0x5a60b488b28c67 0xfe2225c47d0895 0x235a1fcc6750a56 0xf3443a4a4994be)) (q (w 0x2b64419894890eb 0x39c070898494d7 0xaec15e86a703da 0x261634887b9112a) (w 0x346253bc43b1a31 0x1d8c5964a8f8136 0xbbc161869501da 0x27c45940ed8d16)))) (q (q (q (w 0x6e43fd85628ec7 0x245014aa58c3e 0x32bc0f68ae89567 0x16fc29a4abb8576) (w 0x5d418e45358a3e 0x28b42858b92958f 0x178630d85e0959b 0x2d230dc5d11691)) (q (w 0x2d609180d311b6 0x48e0f781f311d5 0x187a517c4d1145d 0x2b66330865d0b2e) (w 0x34d2381c4d10e05 0x2b8e31786fb1362 0x22fa200c4910801 0x39c38b4ae985b6))) (q (q (w 0x7e615d82bd03f2 0x8720bfc2ef02fd 0x1c5e3cb827f141a 0x67c5e88007001a) (w 0x2bb624c88b2941b 0xe3224dc49b1165 0xf3442084b90382 0x15f44664afb8df6)) (q (w 0xec542457d9186 0x15f2542c2190422 0x15f42b583a3067a 0x2bfe12185b28747) (w 0x20f447d871f0e39 0x246404382f71062 0xad4054803d1746 0x121436b84c1085a))))) (q (q (q (q (w 0x21e37b8c1a807b 0x27b238ec77d117e 0x21ac4ce8b450536 0x23442bd88cd066a) (w 0x233214dc3a30e3a 0x1c76468857b0b92 0x2e94463499d8746 0x25d204fc09f14da)) (q (w 0x2c9e4638b078876 0x27c45982cf04de 0x9ba04fc8ad0dae 0x126446388b3059e) (w 0xad4456809f04ae 0x22b413388cd0cf2 0x235446b83a3133a 0x1b5c5e6409f8536))) (q (q (w 0xe8c46b8227118e 0x27c456829b11aa 0x89e2248336813f 0x233204fc3a3013e) (w 0x227212bc8d10af6 0x127413e838d0376 0x1bec30b8aa9152a 0x99c466426f837e)) (q (w 0x9bc14dc8d10af6 0x27c3be88bf0ad6 0x1bec519426f8746 0x23342bd88d10933) (w 0xa6a4cec5a50922 0x27c4ce826f079a 0x27e3be88bf0746 0x101401e8ce51165)))) (q (q (q (w 0x28453b88c707c6 0x27ac60088ad11aa 0xde2137c33513b6 0x9bc468429b962e) (w 0x27c2b88575119a 0x235c2b583a3117e 0xf446e3409f8efa 0xe8e43f8a8484df)) (q (w 0xf8e35389df09d9 0x267621f84d10a31 0x196c38a87f310fd 0x32bc073832f0116) (w 0x13dc057465b8d16 0x39c03e80e10432 0x32bc15a81cb039e 0x1e7c42f82af08c2))) (q (q (w 0x1a0c01a87b30f7a 0x1ce20e5c2ef0d16 0x22ca27bc56b034a 0x239435747f38dfe) (w 0x239637b8c270dee 0xfe22dfc5bf19f9 0x217c66887ab11de 0x7121fcc42907b2)) (q (w 0xfe40e2c3450a42 0xbbc15a816f19a2 0x2c1446383d9006a 0x23142be835106ea) (w 0x23442b8809f1bbe 0x1a5c27b88cd0af6 0x22141f943f991ae 0x148428f852b0e2a))))))) (q (q (q (w 0x239446a452b8cea 0x3b411885a08e2b 0x29ec59085e3078a 0x1e841f487150dae) (w 0x23404488b30a56 0xbbc34184330d2e 0x3b648388ef0f6e 0x2521e2c6d71955)) (q (w 0xf1446a87150fe6 0x22ca1f4c3f50a62 0x1c5623f847d0e2a 0x14c437b83c511a9) (w 0x3b427783f507d2 0x241c3ac88391146 0x1ec43d687b711de 0xad4177885f0f56))) (q (q (w 0x15c46ef88d7006a 0x23441fc87150866 0x231427b88cd0af6 0xf163be88bf013e) (w 0x24c4ea80050205 0x2aac18b400582ce 0x15ec4688005063a 0x22fc0b384f7119a)) (q (w 0x161e288ad0efa 0x17cc463834911cd 0x23542e288d7059a 0x15ac0028ae30dee) (w 0x23143be88bf0afa 0x15ec4688571013e 0x22b40df84f7119a 0x5878a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,578539509111996046708225204029850734854179),(1,1040449),(2,139648513679401),(14,732891937394493123879929847825),(19,5704785945),(23,72846340893919642593206417),(24,8560194579840548241553),(26,7046766631),(28,77380144857950869198864553),(30,38388006895679899047272473),(32,9731940396),(33,86321394720812),(34,140750441807935),(35,12544348967910376710169),(37,33852284353152725176008720),(43,4783684087270920750041960155691652079209881620),(44,4686036006804832755753),(45,381132203472411016442488642173822348476436),(48,49350124912141942523934099249660502041),(49,99135754527523827993550865),(50,4103511359879074951480687860600971261949345832),(51,126940162754778232313184264),(63,14647120164676905934871),(64,567489290935009305),(65,1860033377294557203),(67,139104395894977),(71,302092432234885799152122789929),(72,484618585220825664877814812646832750493737),(74,140754468872236),(78,58490393022870678515030239725224534048),(79,139652271775785),(83,130881457555898974999928857),(86,465523892287833934692882319753780713078800),(90,8117526747673720447072),(95,4686035998007800537113),(96,556720729595717327283287714050132391886894),(97,8892375604549394178212),(98,37782510923167361946329113),(99,8892384613399527071949),(102,84628017489329624021368840),(105,10805764245),(108,972895177525067912),(118,2556488440656261866853455041785082737251848627517250543637),(119,720662812335177868),(124,5679304972468208996912593476165640),(125,6896306493930186499712769287430157),(130,9298240007368016109613),(136,11437373172956122062879),(138,132507057872940),(139,14093884496544902529118),(140,314470926117855854012431728702),(141,421999322097139948265607896758809983787033),(142,12913288357382577635351),(144,589437688042072946523697166956735190466591),(145,405365750925451282),(147,5192893615759578259755803716927584),(148,14631002263),(150,1826971),(154,21269615559050744104914389037461471264),(156,42540184468114814861500611899667193952),(158,4612194980714980507693),(160,20771479586611490278473903179972116497),(167,4612208489314839363613),(170,21270183513564088075198794412203515936),(171,1414200105002852381),(172,29016581061176261829951504),(173,29016581061176261829918736),(175,4612140935320428806173),(177,88521357598816),(178,106113677910112),(180,88520954478620),(182,88521223315552),(183,35666521794944841510486041),(184,1153027619291340945),(185,88520954880096),(186,106113677860960),(187,106113677795424),(188,5940563246247708852321),(190,1053962173867958469),(191,15237983500609692622904),(192,2555893124087361605546061311967257),(193,15237451980739866558499),(199,314474553079800153035560886345),(200,450384154476167186),(201,11342749740),(202,1085497816955584556),(203,129757943210185),(206,127558718136469),(207,1351724),(208,15369281580),(209,11437512784544570679343),(213,886403455877045606638934106147),(216,15680173841257943302179),(217,124828933210828237672472661),(219,30830265051100523125858338),(220,96218610196582),(222,11678310503),(224,5192893615759541298705412865704032),(226,252570297044001017616083918869),(227,56826890396704752056113189902390337557),(228,13134568226422339960868),(229,8782597832933957846714181222735901),(230,15839592677),(232,63145226128568818185899969870798749716),(238,1031441426146468004),(240,140754468642860),(241,8892375604546977865831),(242,8560081979404503285863),(245,17181941853),(251,8620657979698562476708015261917225),(252,52174673550995853722005951322941308957),(253,129204361715756),(254,11678343213),(255,16040419373),(257,1080994217999425581),(259,2535588433981444764841980054577193),(260,311994441502340580534131171358),(263,316946805938140662435688980505),(265,316951037731983703340608757801),(269,1612345298226036777),(270,792727003912568876),(271,1062946280492531756),(272,1062946280492335148),(273,1062942981554798636),(274,1062946280089681964),(275,14295834777),(276,21270183535851542844455005678278737952),(277,1745060),(281,108203214755541699262930991),(284,8681188260796184015344349456179236),(288,131403519107230),(289,11476992167),(291,1085478022457639057),(298,1396233536390234137),(299,131956697014313),(300,1058473471150161964),(304,792319407653467451461468618777),(305,38085295888491165583130640),(307,125908377215078),(310,519972726879284738494511537533131476549662),(311,77380144848956864083796113),(312,9445818464106740031689),(313,58493130974848311291855817734694895646),(314,106114751782956),(315,132503030710316),(316,106114751733918),(317,1085473623806574636),(319,106114751733804),(320,132503030800428),(321,106114751537196),(322,1148550409621086310),(323,9445818464105128927276),(328,7084346957107299483693),(329,1080969475564830765),(330,8855234388183416438829),(332,1135039063399366701),(333,70125556787483128968052839),(338,767561209817928539646143381520),(342,139103590449196),(347,1085493416090214536),(351,14056905430107817541668),(353,1414200110170325018),(367,138551350501421),(368,10957852425724612870180),(369,2535551286409799707734708096147464),(370,484618585220795953409697969947599150850066),(371,38387564173822131427541017),(372,1032480683002389265717458739241),(376,115464000905005954993979439),(377,20771662145633013145300801646731165741),(383,968391030826279008),(384,3320567072149603573778),(387,107599010086637867270250537),(390,89464680070537568997154854),(391,279804977465557526442846486548),(392,1135037413527871533),(406,3911160153072823009349),(407,11585127269531161829411),(408,114852638899389978756218925),(411,14497259721),(413,8560320691627646812204),(420,118210990497894),(422,13423403111),(423,14362927207),(427,6510970429578124238647167698706473),(428,3800484181233600233513),(430,1891573973084069933),(434,2535551293662505967096605746339860),(435,4686035975464993112086),(436,128106460422247),(442,1085485721185992800),(446,70125667436420721680720008),(448,8227639716775446642713),(450,626469297404211239444863565926),(455,70730203705302985696591888),(457,72846340952475784738816102),(459,132507057823788),(460,446469242814767595456099678278477804716057),(461,7221280614359363798183568682098724),(462,131956764123177),(463,126941195970631135958433804),(464,633897843854618834707288293472),(465,49848240565018882344051335584867926045),(466,1080978822956974221),(479,3969995450627646931354303933945995863840595993),(481,114912724066400),(482,139645023494169),(483,77380144776890474221011040),(484,114912723607648),(486,132505178546272),(487,114912455172192),(489,132505178087520),(490,5192893617573409638960328673648737),(495,8376927355220060474341318376218697),(497,21104030036378428360513183074258190377),(506,12544200349672429617172),(507,102762974726248130400198675),(509,59157542141214070751696524022722928660),(510,327708),(512,986407079945338976),(517,2474746160557239895515883312398406),(520,84628386433234242466193433),(524,21269940112270350409158223820442959880),(526,792320314347832159134009368605),(527,7969961824270175428631),(533,948293203511548103772258770982),(540,119311441764448),(543,119311441666144),(544,119311441272928),(546,119311307448416),(547,119311307055200),(549,2596457951153199336778950102065188),(550,977398781112287329),(552,977398780306587745),(553,977397680794959969),(555,1085473623336812588),(556,2535603293493636245479785000058940),(557,1744936),(558,139102919336032),(560,94905362591999277706485773),(561,124826092304153396034289690),(564,3925334070533581607396636953800405213100843025),(565,77380144857964063338397841),(567,102762421346443917250895892),(569,1032480683002317199327327658004),(572,1153060608667132000),(573,210015311880286),(583,114852675792884723244965917),(584,121510733455456),(585,139103053766752),(586,121510732996704),(587,2292167331389244654202109777199112),(588,72845898158551074480111712),(589,139103053766684),(590,121510330736736),(591,139103053717600),(592,121510329843740),(593,139103926198368),(594,121509793472608),(595,139103053258848),(596,1540353673946374169),(599,633898146086073738915277381728),(600,8154442781860312612961),(601,9298154425228448768153),(602,9298154428527721807969),(603,9298154428528259014812),(604,132506520756425),(606,15237542093419243724882),(612,11437445230550159925264),(614,4612194980717128228937),(616,122610245099616),(617,140202699612256),(618,140202699579488),(619,122609976205408),(620,140202699120736),(622,1062975419630534700),(624,1004422578033639521),(625,1144036915529629793),(627,1157564759124344929),(628,462804956706431909064834919353170910232596),(629,6003850751135798351288827906244624),(630,1396185710385889321),(631,693275741697817789794676277265),(633,4371466068857285607152385209274348754235490334),(635,1876073),(636,115457138711701987275923518),(638,122610379333728),(639,122610379268192),(640,122610378874976),(641,122609573568608),(642,121510599204960),(643,141302077005920),(644,121510598811744),(645,121510061940832),(646,1343516),(647,38388006981262589779492909),(648,9445732885817342951520),(649,130307497607212),(650,9445732885817342558304),(651,9445732885816805687392),(652,9445732883617782431840),(653,9445723876418527690848),(657,2596457946921479298736984867184665),(659,1085498916467212390),(661,6896306499068711605462442529431570),(666,107598678072269438676475940),(667,38690238323562511285583892),(668,309516143387694676285791215654),(669,7708197100478817914348242767151140),(670,77380144857966262831267884),(671,77380144776882227078439008),(676,139104396025958),(678,21270224085809726688531402261012881428),(680,1860043273973080099),(683,302092432234885799151720013846),(686,131407277514854),(687,128106460668006),(688,130857454583910),(689,130857454321766),(690,1071984267951915110),(691,111225898279994892218925103),(692,130855172620390),(697,125908511531161),(702,125357748199465),(704,1032480683002389265716452073501),(705,132506789388390),(706,128108474212454),(707,327704),(708,132506789159014),(709,732891635790277062173288349721),(710,128106594902118),(715,1049464070926041191),(716,1080992017096704103),(720,3925104039155244848519374330643055506375426073),(721,139103590645804),(722,1031444725486919776),(724,15237573619716482416722),(725,2596457948433226900589728927948841),(731,107598678099292685909925924),(735,124826092376219237080645677),(740,15369576550),(745,106113677393948),(747,1031432075196899437),(748,913630881525942582308560486425),(750,21270183535851542844558601114628628505),(751,139104127639596),(752,1085497268340514991),(753,210015311880302),(754,114852565071879087778701372),(756,1022603460071417899364297474104),(757,132507057733676),(759,139104127590444),(760,93998594710558779183431740),(761,4686035998007800537148),(762,8855504637150434525229),(763,9298240007368015970349),(764,9298226494919463764013),(765,309521885859327508242703425577),(769,2535603288355037357259617449910313),(771,13208377720715449483311),(774,8458014897930527936529354805551140),(775,111528129788949442427977820),(776,77379369959587935748825184),(777,16980516960),(779,8892235973166782791776),(781,777464732087859222271628779549),(782,140203907735654),(783,132507191599206),(785,140203773485158),(787,140203772993638),(788,1080995317913477223),(790,1144045712696524903),(793,37726427277000610661476864610225003236636349538341),(794,463918595274252313),(798,911162558709700141009657503785),(809,102763306875729497698246676),(811,77380144857966264442232928),(813,3501625356113642904131807002016288222495350805),(817,14020088508101597437981),(818,1032479775680835256241600561188),(819,69288544868725441329164940965304672281),(827,15790962431128886853714),(838,217711691915340),(841,38690312209626245336907814),(842,115457138711701986202050622),(850,14020102025498287898684),(852,127555161366694),(858,18777313062001057206856292859377983520),(859,9445732883617581105248),(860,63477735959042048969172322737552310358),(861,911162558709727164258098454569),(862,71946574860356863271315563797127831572),(863,38690238436163495542620186),(864,314470925859569901885890863145),(866,19275915559573570128121376235560943661),(867,2576175539736601676809075925098569),(872,871548476862200095464048795673),(876,1745065),(878,1860042174461452323),(879,16979460192),(885,11585104751533024862237),(887,141304358903904),(889,141304358510688),(890,140754468773932),(892,141304224292960),(893,141303418986592),(894,7261382443992048301885083051663394),(895,11585127269530155065360),(896,20771662175345689523848798709425340436),(897,77379370009135226016702560),(898,1384596),(899,84628054382817771440463880),(900,26374062098),(901,3911169165770642178066),(902,26642497554),(903,26910933010),(904,220459195646028),(905,217706389553168),(906,1085473619578691669),(907,70729281651866764982681644),(908,7969957307480301314193),(909,3481897),(910,1080974418534776873),(911,3547417),(914,3252489),(915,56498477655067465317802840493352230928),(916,2875661),(917,703177749821687039593298403340),(918,213858098855952),(919,215507366297616),(920,38387305919409498479771664),(921,220455168622608),(922,1062181872851422762905601449992),(923,224853215133712),(924,15571132580),(925,15384953866938338148371),(926,15532527819528014561299),(927,314467903544966814968720990233),(928,38093508697422917066079059699472168110753507909640),(929,84628054252199638619856916),(930,128452353245149422426816524),(931,1612349146651205673),(933,846789374619841371450957774873),(934,2679063),(935,567610264020821997588389257824494290280468),(938,14020102025498824941613),(940,3514649),(941,114852675792889672457035836),(942,27202528176907321505628176),(943,15237560108917600305234),(944,13208332683068834390054),(945,14295408668),(947,3416349),(948,1414197357566197786),(949,3547421),(950,14757800630218742456338),(951,423332202143578285781845620160614044475412),(952,8707917141872414392364),(953,130568489947322884614144026),(954,2576168109678292973379779710910509),(955,124826092376219787239112746),(956,11437512784543563849744),(957,519972726879302072375993303327422701355024),(958,2080833),(959,38388006967746290587639849),(960,1860056468850860073),(961,911162559152462532824600518697),(964,3449129),(965,114852675792886373586575451),(967,3547433),(968,1085497267938042057),(969,115457138711704186299146302),(970,1212453),(971,869287647956238380),(972,3416365),(974,1044941227764547628),(975,3547437),(976,15385134061507276718162),(977,15532708014096953131090),(978,120960709206169),(979,576530577600479270),(980,1860051521048461334),(982,3449143),(985,3547447),(986,3383611),(987,3416379),(989,2695483),(990,3547451),(991,1540282755446382617),(996,1044961019443880089),(997,1253420),(998,106114751643692),(999,11990951153697100054558),(1000,3252549),(1002,3252551),(1003,2875719),(1004,37782732347140043436269593),(1005,1139516821348753504),(1008,3449161),(1009,3481929),(1010,3514697),(1012,34156065550755547924627469),(1013,33854018603831622046941230),(1014,217710416576588),(1015,127558718357548),(1016,18777313062001057206856291759597944864),(1018,3481959),(1019,3481969),(1021,132506788896870),(1023,1220636),(1024,3514711),(1025,216061149134924),(1027,126037785234458273242587218),(1028,3449173),(1030,316946806270231605255845838889),(1032,3383639),(1034,1148550409621127270),(1036,1153054008711315500),(1038,38690312250164136521359401),(1039,16980287516),(1040,96718788228421268019716137),(1041,911162558709718157057434394641),(1045,15237542093418975240274),(1046,130306423758996),(1047,911162558709718157058575245329),(1051,7933005282983690838118),(1052,3514721),(1053,192967377928208),(1055,871548476862218111511825686545),(1056,77380144844453266335596646),(1058,3416421),(1059,3449189),(1060,3121509),(1063,1153061705292709932),(1065,3449191),(1066,999917329072070758),(1067,4685981958111478079561),(1069,1148547113166618726),(1070,102762974726248130400165907),(1071,170432825589798),(1072,732891031327367254858969456648),(1075,1080961228623568941),(1076,6378283309285216190499336270299197695019787502715828735025177),(1077,1031441426146426982),(1082,9408924955614798200928),(1083,1044961022262411308),(1084,9445881516151193387105),(1086,302088503152126531267633643540),(1087,742796666782169733297973993489),(1088,132506519912492),(1089,1062975419899781222),(1090,1837526928593756245),(1091,1071967225521750118),(1092,1148550411500175462),(1093,3763523139640452431888),(1094,89464347826476211411116040),(1096,2596457946921811353640012016230425),(1097,1153061708513927270),(1102,1085496718383169638),(1103,1085496717242605670),(1107,140754468823084),(1109,174243349399718708133714199318589193093145),(1111,1153027620230996012),(1112,1031442525658087526),(1115,1071984269093052518),(1116,2596428233035879711148225352409113),(1117,9445881489757947297836),(1118,8707723487087766544428),(1120,1085496716101468262),(1124,15237582596125384499227),(1125,693273020065129596845199400980),(1127,1062975417483559014),(1129,111225344864155832655814697),(1132,77380661380311125581176934),(1133,990910129816895584),(1134,871548476862213607912668135453),(1135,14362271847),(1136,129757741752364),(1137,1396163717603196959),(1140,14020102025498824900637),(1141,477431043625074706),(1142,12886466705),(1143,3416405),(1144,3547457),(1145,3481957),(1146,107598678076772488548032553),(1147,5760432122308610196046451635814416),(1148,1876121),(1149,3383607),(1150,1085496718383431782),(1151,1148550411701239910),(1152,31132238211062448756432928),(1153,3383655),(1154,35062907538965853551042601),(1155,3416445),(1156,3121473),(1157,63477776523861256272513163484960849951),(1158,11879645351),(1159,623992510409806742201983352877),(1160,3514709),(1161,761200156850913382),(1162,38386641791557158425493512),(1163,4686036006804967063593),(1164,871548477895258300936769216537),(1165,8458299659199629940526130559492125),(1166,114856106900799831187292268),(1167,1396172513092091926),(1168,2656538334189280428041),(1169,12819243169),(1170,37782510923167360939696153),(1171,77380661380312226972106944),(1172,500956458844291995273170048441107347800110),(1173,990910129817288800),(1174,968391031363125350),(1175,14020102025498824900653),(1176,108203214782563847118798889),(1177,13208395738412560998441),(1178,1153061708514443366),(1179,972882533611200665),(1180,1085473624947957913),(1181,18777536190788711387962550160942465049),(1182,140754468691996),(1183,107598567364772951415431209),(1184,20771662145633012813227876524625338397),(1185,316950433490412298115232276505),(1186,1396185710385766425),(1187,3383679),(1188,871548476862227118711416299549),(1189,1351720),(1190,21270183535851542438757256940415844384),(1191,314466089934858450291757785131),(1192,72846340857886445178503264),(1193,20771378184468201260301011912183021588),(1194,1153061708514181222),(1195,1535779155819012121),(1196,792726454156861479),(1197,3911115109377417396240),(1198,1085493418573504676),(1199,402911603534270138599555542141780420141074),(1200,871547570758171728897123156000),(1201,2548009),(1202,21270224100671354205007912149505785888),(1203,8458074324795401573762395369873428),(1204,77380144857964063808299177),(1205,119310501748822),(1206,2535558722512516134796365530431500),(1207,8892235963821471334553),(1208,119310501748820),(1209,119310501748832),(1210,972895730502140006),(1211,13134568225872584286281),(1212,9445602257236141596832),(1213,309521885785477477703784570905),(1214,9445795921366034448428),(1215,871548477895258297637496496160),(1216,2596462901100410520285368350539812),(1217,15237542077472633569305),(1218,8518921553605766172116544211099664),(1219,968384427649130519),(1220,1396220894757978153),(1221,1044953324540182630),(1222,5192841618348624176098336503431264),(1223,140750441808031),(1224,1032479775533247787902085439517),(1225,871548477895258297637697462297),(1226,2596457951153199170125421045161996),(1227,140754468642912),(1228,77380144848939819975647328),(1229,114852675801898520173576237),(1230,77379333097628834548940896),(1231,140754468577477),(1232,38388006967746293205008432),(1233,77379222408157193305325664),(1234,7969898772228406386757),(1235,77379443782593027605930080),(1236,1032480683002389265717794283561),(1237,1076465325107781728),(1238,272378244514514779922241994774),(1239,2535603291982183773509575847911444),(1240,1572991),(1241,1030000267533317364722014912537),(1242,4722938502151640784921),(1243,303125),(1244,102762974726247580644745236),(1245,8892321545959897243744),(1246,999917328266346598),(1247,77379222417164391754752096),(1248,911158025053409143213663985712),(1249,8560149534498828394632),(1250,8892375584755768656008),(1251,170432825589782),(1252,500944829559699508434464450596019970089001),(1253,2596457946921626782606587886698528),(1254,1053963823135424608),(1255,8458081755156015600148533045731369),(1256,114852675801898521180602428),(1257,128657693253728),(1259,132504104607902),(1260,118761551593625),(1261,1085496718383685828),(1262,132503030800542),(1263,3121463),(1264,3911115113777477517381),(1265,85837127663781805736271891),(1266,8892375604550266691748),(1267,127558718496937),(1268,7969952817077028069521),(1270,1139531116543770772),(1271,118761551298713),(1272,31133566376633557022253097),(1273,37782732347150489803399209),(1274,12618144956902162473030),(1275,38690238436163495743914032),(1276,38388006981262590115299388),(1277,4612208498110932385837),(1278,1396172513494892585),(1279,77380144857947019230388369),(1280,99136086609449551411879961),(1281,127558718095497),(1282,125905424138342),(1283,972894628239057046),(1284,77380144857964063808102558),(1285,127550798741543),(1286,128655813845036),(1287,1396180759429373993),(1288,35667112036707605231730713),(1289,77380144848956864553558185),(1290,11437841578102687473680),(1291,6003850765341599136523349137760279),(1292,693275741144415467583658205204),(1293,693272114366956623696335413268),(1294,12885368873),(1295,21270183473946077366390470860427411464),(1296,106393699810843989130215456),(1297,38387564200851427316572201),(1298,102762421346442267177754644),(1299,83569393999945),(1300,77380144785897670455730272),(1301,111225787599524400567001129),(1302,106114550341728),(1303,77379370009135229238321248),(1304,8154447287659701805158),(1306,250093207523047756379608817689),(1307,69288544868722721246111340996063690793),(1308,21269757464107774800830190233114116104),(1309,92366024007753),(1310,4103511359879034376755541690397597659153285136),(1311,990910679573102745),(1312,13208440776058035019846),(1313,129757741351053),(1314,633898146676441617863271522400),(1315,633902074873617554223677030496),(1316,9445818453654466510944),(1317,1396163717401870361),(1318,21270183520995355678841388287092293680),(1319,21270183535851543029098096696446263337),(1320,127243722645510762393256004),(1321,38690238310050062934450201),(1322,2535603290470436162648534027829268),(1323,1153027620230996064),(1324,207184276234625040),(1325,477423344225067035),(1326,77380661380301230378369121),(1327,9445881516150118727776),(1328,1720445434923327575),(1329,463925193485156370),(1330,70125667436420724566597785),(1331,184669026876842000),(1332,841834289289466077568756719645),(1333,1427417851835965919878472079498157698666954781),(1334,990910129817329812),(1335,16980344941),(1336,287234733911821992300393078820),(1337,38688836253903923938852889),(1338,14020102025498824810525),(1339,1031442526463664276),(1340,84628054391824970695213064),(1342,2596457951153642076651117640908836),(1343,107598235323379625314517013),(1344,1153060608667197536),(1345,1085496718383685801),(1347,103367511405016791560798230),(1348,1396185706224885776),(1349,15348222528169988792336),(1350,8560284664479895593158),(1351,1031443076219478169),(1352,4649879619237038906583308899168671811504513049),(1353,1032561982378251569851512725522),(1354,77380144830936419401334960),(1355,2535603290470436162649633740783636),(1356,102762974726247580644352020),(1357,118788399289921860985495577),(1358,102765963355508643740688466),(1359,7416352313939464454240),(1360,5192893615759652064746497064616032),(1361,9298154428528259072029),(1362,132502896582758),(1363,571716916104438389515741403857711046426720),(1364,77380144776888824685133920),(1366,114852675801898521180471356),(1367,571991789574176784),(1368,132507057823962),(1369,15571132553),(1370,11274821689),(1371,465527381835863706676182555875416408768528),(1372,9445818464106203160752),(1373,6368978704955548550049554537619472),(1374,2596457951152867254853227287904276),(1375,77379443782593024921575520),(1376,812119194395164532798566768648),(1377,860278249208619156),(1378,1660400640111547662352),(1379,1153027619291340896),(1380,95668317397088),(1381,309521886338924840862033125405),(1382,5192893616969057504202394837459040),(1383,139654889218161),(1384,94912114091320857258729513),(1385,314463369039994970548614643732),(1386,1004424227301081185),(1387,141300197097568),(1388,5192893616968799191242416038731944),(1389,119307279974472),(1390,4095384374138521272338),(1391,274854729019146898384798203934),(1392,13134545706773861965860),(1393,17248952416),(1394,1414184712981151770),(1395,2535541388632621027711233607344188),(1396,1572927),(1397,102762974748764479068282905),(1398,121510733455388),(1399,881448370804924729788666847273),(1400,132504104607788),(1401,33853834064321745101848592),(1402,118758598508697),(1403,11585104750432305258515),(1404,9445705857618749947999),(1405,596757225082605056390727516256),(1406,141304223744096),(1407,1071986469458215079),(1408,21270224100671354795375788899416129584),(1409,1080969475564830879),(1411,968391031363141734),(1412,114856697183092792263147580),(1413,1783461189653897241),(1414,102762974748767778006278164),(1415,115457138711704186299146334),(1416,9445602264932790157408),(1417,8892199942721503608928),(1418,7969961801734012739720),(1420,973128469445687188618243383332),(1421,63473233261632646730397480092740861968),(1422,14093889002893308993583),(1423,139102516682848),(1425,72846488400313838470504544),(1426,132504104714336),(1427,959377231749890134),(1428,63476316190369793204533556160288202772),(1431,14497259716),(1432,7971828808524580419138424331190292),(1433,2804112281281264459785),(1434,871548477969045275582340440096),(1435,911162558709718157056964689937),(1436,15238055510374907428920),(1438,871548477452536442068228349969),(1439,107598678076773038303813667),(1440,2596462903820493591874443575369753),(1441,1153027620230922289),(1442,139104127590618),(1443,693273020434064475570141560849),(1444,94905362790166458544791581),(1446,115457138711701987074515035),(1447,999917329072046176),(1448,9445881516150992011439),(1449,1396180759429242905),(1451,122608432963758),(1452,125731532119093731555180552),(1453,89464347826477860947042339),(1454,983013855540382385684296704018),(1455,2535588433074344540246085917286425),(1456,8458074324795143337359763824779289),(1457,767561210076250512321755103248),(1458,911162558709718157054817083409),(1459,940873120095352198418110619725),(1460,114852675792889672456904781),(1461,114852675792889672121458773),(1462,84628386437721897497206792),(1463,172631848878122),(1470,454917994230415378),(1472,107598678076774687773073476),(1473,693273020434028447872634224648),(1475,1711438235534270493),(1476,89464606297072073175277604),(1482,107598678072269438676475945),(1483,115154464377298079441371204),(1485,26575626256),(1486,4722938502151640907817),(1488,127243427479589534390984772),(1490,4722938493354474143769),(1491,37783101264013718066536473),(1492,85837127663781255980458004),(1494,106390084321065884673318929),(1495,19275915537287626663686616996913905672),(1496,1876116),(1498,3468379745758382325785),(1503,20771662155537440301522509057554415676),(1504,7221379650771432515789579843346473),(1505,107599010100150317097525289),(1508,767612288667945320245138628633),(1509,38690238310050061994926105),(1510,4722938493354474020889),(1511,174243349399718713272202334999125107589137),(1512,11342610476),(1515,2576175539736601717350269737992240),(1517,1343509),(1518,35063018196911195139973161),(1520,14765719765),(1523,102762974757778275594117145),(1524,125732122559045669837373448),(1525,886396504000054387973374132258),(1529,1783461189653897245),(1531,14056968488200189001810),(1534,1715936332972605462),(1536,139104396026049),(1539,19608019702233996458672799008914849812),(1542,19275996696640531701791573239889805380),(1545,2393611563733162676467502080901140),(1546,292180447705587753504718618632),(1547,1153027618821636241),(1549,140754468872405),(1551,911162558709727160407928733737),(1553,11437355158556605882384),(1555,140754468872427),(1560,103367511432038939215175750),(1563,14295572633),(1564,118761685827736),(1565,118761551593493),(1568,792320315380849830560816037933),(1571,128108473950310),(1574,118761550749765),(1575,111225861386506744732852297),(1576,127556570652838),(1579,38387564236874176417480720),(1582,1384601),(1584,1787947745710120981),(1586,1769961385082691605),(1589,12819169447),(1590,871548477895258300936567914521),(1595,184669027212345360),(1601,4722938493354473996313),(1609,1085493417231065254),(1615,972864940955304072),(1618,945851177082421079851427061822),(1622,118761551634580),(1623,11585104751532018212890),(1625,1139543212782469324),(1626,139104396091610),(1628,118757994471574),(1634,8560194570494699405465),(1636,170432825442326),(1638,316950433490434824910536146980),(1640,302092432050355308020244086809),(1641,13134644792563942072356),(1642,1031438677367636137),(1644,1720445434923458663),(1645,2596457946922032773125039213584444),(1646,93694961032856552475967504),(1648,1032480683002407275170045272084),(1649,20771662145633012960815346511126167597),(1652,309519165960682791220285775897),(1653,2535603290470288584192343247396889),(1656,32040260867454665727688722),(1657,812120101421584147895967424520),(1658,120960574595220),(1665,102762421346442267177754649),(1668,140754468823269),(1669,129757741752484),(1671,107598678076772488548261924),(1682,871548477452536439869004161056),(1684,693275741697817789794676293649),(1686,102763306790159455309299732),(1688,125908847075476),(1690,141295700803680),(1692,17181941965),(1695,138554573095021),(1696,1396170314471637030),(1699,11437512781244827639827),(1702,122060220710935),(1708,121504357056540),(1709,1787968636095430665),(1718,109957136162841),(1721,881448370989410184924271812644),(1722,1031445275377049801),(1723,8560262144832692625606),(1724,128657827537100),(1734,77380587593335931865243849),(1735,446467747433240150984278497232619707695112),(1736,990910679573143700),(1740,32154463441854623898315459030581878920089226690576),(1747,131950053400641),(1749,117108257234972),(1750,124826092412252981700501523),(1754,139103926198300),(1756,1153061708313092311),(1757,118761551200393),(1758,106114550341785),(1759,720660063085305865),(1762,1148548761561784510),(1764,119307280056392),(1772,29015916919841163728584713),(1775,15302557813),(1780,10268876828),(1782,13134644787066249257001),(1784,109958210052197),(1785,116554742833239),(1786,118761551339668),(1789,10537246764),(1790,12886278201),(1794,14765695124),(1796,109958210052137),(1801,8560262138234951475336),(1802,132506722279468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478605 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd245188a8d0961 0x24e1a888c715b6 0x204c04588ef0a55 0x11fc4fa8c130816) (w 0x15921f4c4c107b2 0x221a1fcc61f0492 0x102e6de831d0c92 0x14ae13e83f90629)) (q (w 0xcfc295840b0d59 0x1a5c0498df307d2 0x235430986af0d06 0x24e45988c50ad6) (w 0x22b42b5852b1b79 0x15c42bd88d1078a 0x13dc3be88bf119a 0x11840e7821887d3))) (q (q (w 0x23ec3da879f10be 0x173c198888f1136 0xbbc1f48819031a 0x22b4049848b059e) (w 0x15c42bd88d1078a 0x1df445f8ddf119a 0x231446b84f70afa 0xd400288b3013e)) (q (w 0x7bc0ad88f6839f 0x84443f808503da 0x9443b5879f01ae 0x2a5444d810d0262) (w 0x6342e78331148e 0x25cc29f81c10a32 0x17cc30b83cd04f6 0xb3c0e78349118e)))) (q (q (q (w 0x235c2b580930916 0x27c6ef88c50afa 0x23342bd88d10ae2 0x22b400288b309ee) (w 0x24e3be88bf078a 0x35e23d841f1991 0x2b6c47d8947006a 0x29d42f9888f118e)) (q (w 0x15f41a888d7059e 0x15c404f8ddf118a 0x1445983c5115a 0x1bdc46a8ae30da6) (w 0x23443be88bf0126 0x1627b88cd0af6 0x24e43a890d11fd 0x6fc04982b102bd))) (q (q (w 0x25c44628a8f119a 0x24e2b580050e3a 0x24c04fc285117d 0x2b9a049c71d000a) (w 0x1acc69a815f9be6 0xf6424583e50c5e 0x197c491851a8383 0xd840e0887912aa)) (q (w 0xe3444f885b118e 0x1874078869d096e 0xa1445f831f07ca 0x12ec6f98a6a8383) (w 0x24d437288c70b6a 0x187452f8db9124e 0x73e45f848b07ca 0x122c1f283d902bd))))) (q (q (q (q (w 0x57c45b88c682bf 0xccc0e081cf1a6a 0x1acc18f8285117e 0x53a0afc61d0c5e) (w 0x1acc69a814f8562 0x706002867b0c5e 0xb6425d82b10269 0x24d4372814d1be6)) (q (w 0x231c0e08a5f12aa 0x15ac14288bf116e 0x122c1f280050c3a 0x9dc5a88290826b) (w 0x297443a83cd09b2 0x159204fc09f060a 0x19ac0dd88310366 0x22fc56580511292))) (q (q (w 0x34d43788df309c2 0x1acc25d809f0da6 0x19ec1f2861d0c5e 0xac1bf409f918e) (w 0x53441c84fb075a 0x29d46f988bf1132 0x1acc3698d350de2 0x122c33d83e50c5e)) (q (w 0xb3c049815f118e 0x24d4002871d0ad6 0x57c0178135013e 0x24c2b581bf000a) (w 0xdea017c2cf0e3a 0x57c01783490056 0x1c7416780050ad6 0x2d44029402f8126)))) (q (q (q (w 0x1b944e5409f9126 0x1b2c45f82d9029a 0x9442da809f051e 0x27e30e865f11b2) (w 0x27c378814f117d 0x1c74167856b06c6 0x24c245867b000a 0x1c7440a802f12e6)) (q (w 0xb242f2402f800a 0x1a243d140938cf6 0x42e08588b2813f 0x213a015c02b01b1) (w 0x1b4c3708acf1176 0x23446d388bf0d3a 0xe2c07784b0826b 0xa5c10080750712))) (q (q (w 0x1d61128b030476 0x14f433085970c39 0x13446b8d3507a6 0xbc2be40ef91a2) (w 0x297c2f5402f8ae2 0x53e46b88d11a6a 0x10720afc4470801 0x6ce12d86e706ae)) (q (w 0x96c4d487c31881 0x22fc50e89f68383 0x230c2be82f2839f 0x11f434882cd0a52) (w 0x1c340f98af68477 0x84213bc71312b6 0x7bc59f81830386 0x31420c1c18d0a42)))))) (q (q (q (q (q (w 0x20dc64f837d1226 0x163404b803312d6 0x29620e1c8c70692 0xaec01b81ef03da) (w 0xa1633982cb0202 0x1bfa148c27f0439 0xaf214bc4610e56 0x2b1a179c2f10eba)) (q (w 0x235a199c28b0df6 0x2fdc350435789aa 0x276c063838c86c3 0x31e2d283350b1e) (w 0x33ca1b1c6ef11ad 0x167c320405d80ba 0xdee27888850c7e 0x2c521bec2db054d))) (q (q (w 0x2b6c662827902c2 0x58620483510066 0x27921e2c1a512b9 0x31ac6e243e9834a) (w 0x1874444834b07d2 0xe741e28e0911fe 0x16002856b037e 0x25cc1e681750271)) (q (w 0x51c080413995c6 0xb840e94101811a 0x2334461857d064a 0x173c35688d485c3) (w 0x1994545439d8b6a 0xfa600581e6878b 0x2382200c4d311ad 0x102e01388c50a26)))) (q (q (q (w 0x2b7216ec2dd0dd5 0x111c51f441d8462 0x12de2ed85b2883f 0xe92269c0a11059) (w 0xacc45f43a580da 0x30e2c780c289ab 0x22f2270c67b0ca5 0x164454144f19246)) (q (w 0x13ee2c1884089ef 0x2c8a295c973157d 0xa344ff453f8516 0xa460c98290851b) (w 0x2022b2c2f71191 0x10cc36840818006 0x78e2c881e28b4b 0x2d9a2e2c6871261))) (q (q (w 0x19fc0d545e58dc2 0x12be4b984ae8357 0x18f231fc57b0d75 0x19f4534463d8af6) (w 0x19ae09289368ca7 0x4022dfc6990b7d 0xb1c16e410188fe 0x1836218860c85bb)) (q (w 0x8e2350c42919d5 0x19ec4b342398cf2 0x1b463438a108d77 0x125a375c2b314e5) (w 0x1a240b7449784be 0x1b1e33e86c682df 0xe12104c22d0411 0x44c088422d8bb6))))) (q (q (q (q (w 0xe1633d853a8223 0x177229dc6fb1541 0x19ec1fd45dd8cf6 0x74633d81d087f7) (w 0xf7a377c2d71281 0xbd40d143df8d0a 0x55637181548347 0x285a342c67d1819)) (q (w 0x1a0c35c471d8aee 0x17a634185e88d73 0x118234cc6990ee9 0x1a3c22c44618596) (w 0x199e213866688b3 0x2d82347c67d0e9d 0x19f45af472b8cf2 0x1d76013876e8e9f))) (q (q (w 0x4823b7c2b51681 0xad435e41218d06 0x1dd63488aa68d7b 0x13ca0e3c689038d) (w 0xad403044f39216 0x1df62b6891a80c3 0x2aea3f9c2cd1309 0xad44af48158596)) (q (w 0x20de33d8a90905b 0x235a08dc4350235 0x1ba446b46ed8dda 0x1bc637888d68dd3) (w 0x235a30ec61d11ad 0x188446b46198c32 0x189e31388d68c43 0x235a26fc4df11ad)))) (q (q (q (w 0xbe446b44db89b6 0xbee17d88d685f3 0x235a312c62511ad 0x1bcc46b46238c46) (w 0x136626c88d68de7 0x235a367c6cf11ad 0x1b3446b46cb8d96 0x1b2636488d68d9b)) (q (w 0x18aa272c6b309c9 0x1acc316462b8d66 0x138e35984e28c5b 0x139a181c6b30605) (w 0x12ac45944e78d66 0x12b625688b28957 0x22ca0b3c1671165 0x37ec459416b82d6))) (q (q (w 0x10e02188b28d67 0x22ca0aec15d1165 0x12944594495892a 0x129e25388b2894b) (w 0x22ca0b6c16d1165 0x4244594107820e 0x40e08188b28213 0x12c225ac0f10969)) (q (w 0x3c40bc44b181e2 0xe64ee803881e3 0x5b60b684950a2d 0x5e636486290d99) (w 0x247a287c2ef0a1d 0x18a60d7878511f6 0x106a420c7811195 0xd5c1a5484f825e))))))) (q (q (q (q (q (q (w 0x216e31186c90ad2 0x10d40118b831435 0x138e09884e290eb 0x21e623689910941) (w 0x1e4a442c42f14f1 0x1fdc3038b0f00ca 0x223c44b8903128e 0x128420340658c0a)) (q (w 0x162432b44079b56 0x10e02181088caf 0x221e21c83570835 0x284a235c58908d5) (w 0x1bdc69c48898ff6 0x224e37b8c27071a 0xc5455281250605 0x22ce14586f7063a))) (q (q (w 0x1bfa45dc6f71279 0x1e6c16582ef10fe 0xe740c68ba10f72 0x22ec4668095064a) (w 0x184c2be88c50862 0x230c44986f70a92 0x1e6c45988b48f37 0xec19187448f37)) (q (w 0x1cd2241c5d10906 0x1e6a010c02104ba 0x138c42a425d810e 0x263c02944e3925a) (w 0x158a2e8c3d10caa 0xa2c13e86490376 0x158a39ac25d0b12 0x162432f85d10492)))) (q (q (q (w 0x1bdc12e8735062a 0x97430f830284bb 0x1cd418e8315024a 0x97637b86ad0dee) (w 0xf2e2f383cb0cb9 0x1abc35684651965 0xbe44eb80530796 0x187436586c905f6)) (q (w 0x235212ec6f704ba 0x174c18e43cb859a 0x179e17c81ba8ba3 0x187e30e86f10d96) (w 0x23ec6a38a0f1059 0x22d43a788ac8e6b 0xc723a2c8cd1186 0x92418a479b8a16))) (q (q (w 0x1b5c64148938376 0x22ce46a88c7115a 0x1a8203bc0770639 0x235446388ad0d16) (w 0x235410388b49177 0x231c21488ac917b 0x235416788ba9193 0xa7246cc5b511af)) (q (w 0x40a472cde91586 0x2a5a473c29d001e 0x235446383cb0d16 0x239447388c9010a) (w 0xc7440c89d70256 0x16d423686130ba6 0x4ae59286fb118a 0x2c9439c80131585))))) (q (q (q (q (w 0x2064328831111b2 0x23143098125063a 0x1e5a009cb250df6 0x324c2fc8bd1000e) (w 0xc7425988d891cf 0xf94551801313ae 0x12ce1d586fb0c26 0xdfe1e6858906fd)) (q (w 0x22b447fc2b51169 0xbbc0c2865a9227 0xc845318a49121e 0x26e42d483f3063e) (w 0xfdc463868907b2 0xe2c57184230882 0x184c46a867b08aa 0x6bc2b143f38f6a))) (q (q (w 0x14c17c82491992 0xc6c65c866b0146 0x193c323865507a6 0x1e7c40483f30a32) (w 0x223c44d889511f6 0x2314461867b0d4e 0x11b424881390622 0x5d445a83ab0b6a)) (q (w 0x2b8c34887cb0796 0x27ba09cc61311aa 0x4e455183f3888e 0x4e60ba83ab0c26) (w 0x2c9418e88e513ad 0xbfc05b465b82ea 0x2a8c50381310cd7 0x196c09c846509fa)))) (q (q (q (w 0x184c48983ab02ea 0x2a8a472cdfd15c6 0x14642328131140e 0x4c551491382ea) (w 0xbec48984470882 0x2c9418e89d70caa 0x1bec1d586130cb6 0x1884367401382ea)) (q (w 0x246e524838c9227 0x4cc504491f86c6 0x1fec36486cb09fe 0x197c14589b0924f) (w 0xc744d8492d8ff6 0x249c49686550a16 0x2822496cae311ca 0xd8c57a81630a16))) (q (q (w 0x135445641639362 0x37a409780d489ab 0x197c3678aa313ba 0x13f428384471362) (w 0xa40b185090a0a 0x23941d5861309aa 0x25e40de41638716 0xa2c32f86a90a16)) (q (w 0x24b447281630df6 0x35422080b682c7 0x1b6455146a981ba 0xeac309831d0ba6) (w 0x1944326838b11ca 0x105c06c493182c6 0x5a42848aa30132 0x26626a80290a02)))))) (q (q (q (q (q (w 0x4c405b89b106ad 0x36626a85191972 0x37a406a812f016d 0x11044d88aa30d9e) (w 0x26406c84fd088e 0xd3449884d50052 0x24b447283ab0c26 0x58c327864d0716)) (q (w 0x26647281630b2a 0x16541e686fb12d1 0xbec17c805281b3 0x324c12481bc825f) (w 0x184c18d827b0bf2 0x22ba098c28b0df6 0x164447385f90492 0x4c4516850b0cbe))) (q (q (w 0x184c26a86fb0516 0x26449688e50756 0x16442fc87ca82c7 0x26447283ab0c26) (w 0x17e40c9424982c6 0xa40f344178336 0xeac04c8509882e 0x9240b188e50c26)) (q (w 0xa040f185f88493 0x2640b1892d0492 0x26630983ab11ca 0x243a0b1cd790d9d) (w 0x9ec2fc81e38016 0x191c31689b112a2 0x105c0ef824b03ce 0x16b432186490c26)))) (q (q (q (w 0x9ee516827a8493 0x92c12481bd0c39 0xeac2d6841703be 0x190c32488e50c26) (w 0x2c944d840998132 0x22fa0efc24d0c42 0x2314124c8ad004e 0x77c13d838d0922)) (q (w 0x77e3e585ad0756 0x223c3da82ef052d 0x19ec353889b0ed6 0x235416b8691011a) (w 0x3532140c5b50c26 0x267416c82a9069a 0x18745168b130d0e 0x1a8446382810c42))) (q (q (w 0xe3432386490c8a 0x1a9c44788fb0b5a 0x235433d82d70d22 0x4e2140c5b50c26) (w 0x11b414088ad0a12 0x77c32486430132 0x231424a84650c26 0xeac2d6838d0922)) (q (w 0x190c30985088273 0x762140c6490b5a 0x21443c786bb1b7e 0x26b42ac80a310b2) (w 0x22d451d81af04b6 0x110446383410502 0x1a1c28c88c30846 0x188430e8ac9095e))))) (q (q (q (q (w 0x4e44d888bf0492 0x11942488495118a 0x2642da88d5071a 0x77c32386450bfa) (w 0x4e62d686130756 0x746477890703a1 0x27320efc2cf07c5 0x264446642818756)) (q (w 0x217c3d588d5116a 0x128404c846d0c26 0x15ac3fd861f034e 0x4542ea88fd1182) (w 0x1e1c00e42978502 0xf2c43c818d078a 0x235445688b5119a 0x1ec029824f05b2))) (q (q (w 0x2842018dbb0022 0x2cc20d86830a02 0x216c21c82ff137e 0x16243fd855f0696) (w 0x184c2b586510c9e 0x4e404c85b508da 0x16bc08a85d50df6 0x224a08ac2970502)) (q (w 0x37d44e2824f921a 0xd2c21c80a11b76 0x36412742818df6 0xa5c08a85630502) (w 0x79a08ac6fb0272 0x206420b85f903c6 0x197c551850b0716 0xeac309828b0ba2)))) (q (q (q (w 0x78e08a86fb0272 0x79e37d86550f35 0x197c0f1890d0ac5 0x78e09c86fb03ce) (w 0x2bec1c688d90929 0x184c2ea891f116e 0x4e408a88c50756 0x243444e41e78b12)) (q (w 0x197c57881e70bf2 0x184c1e680d90b12 0x79e37d81390756 0x93e1c58aa30ba1) (w 0x45437d83ab0c26 0xeac48d81e30ca2 0x23456942818df6 0xa5e45688b51186))) (q (q (w 0xa0408a88d91189 0x184c1d585f908ae 0x2fa2140c1e30b06 0x230c39583250046) (w 0x235445688b5119a 0xf166b688ac85ff 0x1cac01180a316b1 0x23344618421011a)) (q (w 0xbfc19f88ad116a 0x119424a828111aa 0x11b404c87fb0ad6 0xeac2fc8457078a) (w 0x79c0f185830c26 0xeac1c68115118a 0x4540f18651049e 0x45637d83ab0c26)))))))) (q (q (q (q (q (q (q (w 0x23424a83cb0bd5 0x212c5df891107ea 0x230c3458977064a 0x184c46a88ad119a) (w 0xf1408a85b508da 0x78c6f888cc83c7 0x291409841e3822a 0x4e41d588b50516)) (q (w 0x15ac70481150df6 0x4c60f185d5022a 0x16440cd8a03056d 0x1e1c08d41e78516) (w 0x744127c7ab0ea6 0x22d424a82d7011a 0x235455888ad1186 0x78c1cb813103ce))) (q (q (w 0x16d42368613078a 0xb5c3014131822a 0x233446185eb0a3a 0x116c46a868b1562) (w 0x4c446284910942 0x4c08a846d0c26 0x233433c88bc8027 0x2c9416c813191aa)) (q (w 0x11b40ca856b0c26 0x36408a80990756 0x31e06384910272 0x275c4df834f1aed) (w 0x11141e686fb0cbe 0x31e09c8115018e 0x264309846d0261 0x4c609c80d9022a)))) (q (q (q (w 0x22b44a282cf0be1 0x174417c88d50d16 0x4c422b8af104f6 0xb6437d81150c26) (w 0x36445a80c71bbe 0x4c623685b50272 0x4c445a85711199 0x4c609c80d9022a)) (q (w 0x146421f84b30255 0x275c491812f0266 0x4c42c7865f051e 0x31c46283cd0272) (w 0x12541c6412b8df6 0x12bc46b86ce8263 0x4c45518465133a 0x231432f827d145a))) (q (q (w 0x184c1e680c70b1e 0x175437d83ab0b6a 0x4c0b141318272 0x1bec1d581390262) (w 0x244c51641318baa 0x77a0b1c6fb0a02 0x119424a86cf0d16 0x2d0a0cac5b508da)) (q (w 0x17ac55185390ba6 0x22d446681af032a 0x231406c81310cf6 0x4e408a80c70256) (w 0x235437d80990756 0x4e4364412b8c26 0x4a098c46515c6 0x4c409cc9b10256))))) (q (q (q (q (w 0x174422d8aa28263 0xeac30988b50516 0x1a44301813115c6 0x454461851d0796) (w 0x184c46a846d0256 0x4c455888cd0bd6 0x74c0d3885a822b 0x17ec2be818d04b6)) (q (w 0x1f4678419585a6 0x14cc0c584590552 0x343c34382db0ed2 0x22d4493856f0a3a) (w 0x2b8c04c88c3032a 0xeac1c685ad0b3a 0x223c3da88fb0272 0x2254423889b0f1e))) (q (q (w 0x22fc16986910d4e 0x233433c85eb022a 0x184c46a81311562 0x2c2a0cac5b508da) (w 0xc24456824900fe 0x12bc22c82a9036a 0xb6c1be82510b52 0x147402884d90d0e)) (q (w 0x165449380390cbe 0x16b45718099116a 0x23ec09c83ab071a 0x1a9c44d88f1111e) (w 0x45445f82d30d22 0x2ac446686790bd6 0x11b430988d50262 0xe60ca83cd0b6a)))) (q (q (q (w 0x158c11e84d905f9 0x162432f86c90d96 0x6541e680390bf6 0x16b4571846d0d22) (w 0x2ac446683ab071a 0x45445f82d30272 0x184c46a81310bd6 0x1461ab8b4e8073)) (q (w 0x275a03fc3570d91 0x205204cc6cf09b2 0xbbc37f411585de 0x4e6008810a8263) (w 0x656256876314d9 0x1b2a0e8c139080d 0xa520efc61d0de2 0x77c365831b0c4e))) (q (q (w 0x158403f834a83c7 0x15042fb862303cf 0x188c57f8568847b 0x9f630e86ca84f7) (w 0x230a09ec13d1199 0xa0646888cd0af2 0x9c46280a11c09 0xaa60df8080852b)) (q (w 0x1ad217fc439118d 0x230c46882db144e 0xf8e00186e906fb 0x11b41f18c1b06f9) (w 0xb1c05c849f02a6 0x9c4628295095a 0xf8e60d88d086fb 0x231c37586d30dce)))))) (q (q (q (q (q (w 0x54c1be83370876 0xa5425682c7093e 0xa72163c027118a 0x101e050837d833e) (w 0xb1c0138417918a 0x23140508bb0858f 0x173c114441b804e 0xb6c37286910cf2)) (q (w 0x54c20d88cd11aa 0xb1c18282df0566 0x16cc2f081fc82a7 0xe457186190d96) (w 0x7fc12286ca8837 0xaa414941fd83fa 0x100c008800b00f6 0x140426c84fd00a6))) (q (q (w 0x106c15980a109fe 0x231424e8491071a 0xc0a98305004e 0x2404040400b852a) (w 0x2c36682d9028a 0x7f42d986230c4a 0x128416382df0566 0x231424e8491071a)) (q (w 0xc0a98305004e 0xcf409e400b852a 0x141c20188d511a2 0x1b2427e840280f7) (w 0x2c14c85ad067a 0x12741c6841b00f6 0x231405081530922 0xc14a82b3004e)))) (q (q (q (w 0x34fc114400b858e 0x235446686791b4e 0x1b240fd8b5680f7 0xe430c85b30d96) (w 0x5141c6840b00f6 0x23142508491093a 0xa541598305004e 0x1a4416482db0006)) (q (w 0x4f6163800b11aa 0x16d433c88e11199 0x1f0c48386a50d46 0x9c46286e504c2) (w 0x102c571807a82a7 0x1284248813d028a 0xb6c164869102a6 0x2314163800b11aa))) (q (q (w 0xa5423682b3004e 0x1ee01c82988017 0xbac5cd8c6111ed 0x296c34d8cae827b) (w 0xebc241414591d6 0x7f609781de82a7 0x7fe0ba86fb0a31 0x87e110800f043d)) (q (w 0x22aa110c6e90129 0x80c2584229876e 0x9160bb8c168407 0xc5418b82751459) (w 0x32600d80c884c3 0x1d8c25081390809 0xc64281865c8273 0x12e0d1804a8527))))) (q (q (q (q (w 0x7620d1c4ef1511 0xa920eccc770096 0x68c0ec8c77017a 0x145c01c865c817b) (w 0xc7417d89d6852b 0xa963788167062e 0x5c2154c44913d1 0x1bdc04a417193ae)) (q (w 0x40c24d8128858f 0xb260b3810b01aa 0xc6216fc12f0d99 0x10fc272440b825e) (w 0x115e2d688b68837 0x12842238dab03a1 0xc5c17d87cc83a3 0x13144b24459863a))) (q (q (w 0x10cc0a0413f827e 0x120e09786ca8283 0x162432b8039024d 0x189c5644127879a) (w 0x12be01c8510895b 0x11ae378846b03f9 0x76c0e981ad1665 0x44c11a8dd88967)) (q (w 0xc4c18681db0c72 0x7043e1878710e2 0x23446d3857b05d2 0x96c0c682d30b9e) (w 0x44403f88c68227 0x2ba430e83091bb2 0x22fc33c80b914e2 0x1e7c108822f15c6)))) (q (q (q (w 0x210c42688fb11e2 0x15f419282e30392 0xb4c2e788c305c2 0x22d4089825b031a) (w 0x233405c87cb117e 0x186453886568223 0x12542528039071a 0x5a44b983cd0a36)) (q (w 0x96c0c685cf0cf2 0x44e05c811315c6 0x44c08881d11189 0x23343e588bf116a) (w 0x1a4434f411182d2 0x242089c9070cf2 0x24642288ef0cf2 0x2bf40b4c4a70d5d))) (q (q (w 0x9ea088c11111aa 0x2c45641c18692 0x37f408888bf03a3 0x14544d586cc8223) (w 0x8be57e835700fe 0x24a211ac61900fd 0x218c012804900be 0x19c434240498e46)) (q (w 0x17e2e7832519c6 0x74c1cd893f1479 0x1e1c438879f108e 0x52409d889b112a) (w 0x1b8c0aa848f139e 0x122c16a867d0af6 0x5262e7825b031a 0x17e1ec842700bd))))))) (q (q (q (q (q (q (w 0x227432b83a90bf1 0x6bc30e858906fe 0x17c461897302ab 0x74c0ed81a70036) (w 0x122c34e89910f0e 0x17e46687cb031a 0xc22017c02f1199 0x254c4b680f715d2)) (q (w 0x96c0c682d5064a 0x1f2c4c887c30b9e 0x55446140f78916 0x11040d3801b01ee) (w 0x1e1c46381d303b6 0x2344017899100be 0x1f2c0c6825b0292 0x122c16a869d119a))) (q (q (w 0x17e46288bf0222 0xf64187842701f5 0x146207bc3250cfa 0x18ec56480fb875a) (w 0x1fc36685fd049a 0x3dc46383570882 0x1e7c48888730432 0x24fc426884b108e)) (q (w 0x2fca07bc5c7031a 0x1e7c184887f1ab6 0x556168825b11e2 0x200c38480e50ee5) (w 0x7240248671064e 0x213443d85b71ae6 0x76c5ad81ad02aa 0x96c0c68027061a)))) (q (q (q (w 0x12633e8bdd0b8e 0x21fc184813b19b9 0x1e2447d87990f8a 0xb6402487850f0e) (w 0x63436486cb0976 0xf642e382d104b6 0x146c1e185f48093 0x188c56484a30d56)) (q (w 0x19f45ee80490c4e 0x234407b88c312e6 0x233412d82d10c26 0x1e7c47183a28093) (w 0x96c421884d11f6 0x1ee457240e585a2 0x1c3452d80ab0e7a 0x35cc0e487ed07e2))) (q (q (w 0xb6c0728b3f0b6e 0xf6402484770912 0x171c0c6867d118e 0x1f2c168861311a2) (w 0x2f743114049919a 0x124117807f0946 0x95c07b88c312e6 0x96c168861311a2)) (q (w 0x22fc08887cb11aa 0x17c46688c50cfa 0x1f2c0a488d48093 0x12457e836311a2) (w 0x233446288bf0222 0x231401388ad143a 0x6c06e4049917e 0x1e1c18981db026e))))) (q (q (q (q (w 0x1f2c0c689a90f86 0x15ec13486e30136 0x2f0a02fc2d5088e 0x1e1c47d88451a82) (w 0x2ae0c681d30f0a 0x158a072c34b0ad1 0x2ac0d380e50b12 0x19e4538861d15d2)) (q (w 0x2ae3e585cf031a 0x2ac3d2823513a5 0xbc4688d3504b6 0x444466805f0f96) (w 0x17e50e8049117e 0x6c184813701b9 0x1e3c36581db05b2 0xe3442685ad11e2))) (q (q (w 0x107c18f899f0392 0x171c57e849f1502 0x23540af818d05a2 0x15ec134809b0f96) (w 0x111c45f8111119a 0x2352024c04900be 0x17c02480ab8dbe 0x22fc0e888bf0562)) (q (w 0x188c3644049916a 0x3963e588ac80bf 0x4461e684af1331 0x1a9a09bc1731451) (w 0x3174024413b972e 0x22b426a80808293 0x52445f8049037e 0x20615980808093)))) (q (q (q (w 0x1efc1af84bb01f5 0xc9433388130fbe 0x2e4461844f0046 0x3ee2bd88c70852) (w 0x1d742908801038d 0x10a45258cd10f62 0xad41ec80a90aae 0x1f3426c86cc8293)) (q (w 0xd440a482d90632 0x102a0a4c5d30de6 0x23440a78af101de 0xf642ab814901f6) (w 0x1bcc46688c70152 0xad46ef80490ba6 0x1f342e84149916a 0x1b3402486f305f6))) (q (q (w 0x2314348814906ae 0x235407280490de6 0x10fc4d382de8293 0x57e1ab86f302ab) (w 0x1242e981390291 0x234430e81268293 0x6b615a893a82e7 0xc5c56180090d51)) (q (w 0x7462e98de9053a 0xa540c08357118d 0xb6430e83ad0796 0x1f9418c88d106be) (w 0x76c425825104be 0x1f6421a80610392 0x230c2be8023064a 0x173c0c680490de6)))))) (q (q (q (q (q (w 0x8be15a88cd11aa 0x24440e384e90f7d 0x212c40886dd1056 0xf64344867d1086) (w 0x199440942b18852 0x71e21483f1038e 0x1d5c4ad871b0039 0x71c52a805b08ea)) (q (w 0x14d40e48b3f064e 0x60417582ed0562 0x15ec5ee83cb0d22 0x173c0c6867d060a) (w 0xf6405482b511aa 0x16e46288c70852 0xb6430e80990631 0xf2c34881810aae))) (q (q (w 0x2a41ec805b11a2 0x8bc1a8815f118e 0x23540e888ad056a 0x2334462867d116a) (w 0x52402485d30de6 0x16e02485d30272 0x56c386808b11ed 0x1b741768b9b05d6)) (q (w 0x14d40e48327102a 0x1dac3cf884710fe 0x223c44d88950f6a 0xb5c01786910d4e) (w 0x394456818d0b9e 0x122c0248305119a 0xfec0aa88c28117 0x26646383570de6)))) (q (q (q (w 0x231446183c51781 0x144409781628293 0x10fc1e689a70a32 0x211c04c88d10292) (w 0x231c44a83571012 0x122c37986a10d4e 0xb3c462808d0172 0x2b6458840998d22)) (q (w 0x1d1407783ad025e 0x5260248af10de6 0x216418c87b31311 0x17f43108747145a) (w 0xf34330865d0b12 0x170c69f8af10292 0x233415a80990b6a 0x2e424580490de6))) (q (q (w 0x377c46a88c50116 0x2620a4c05b116a 0x231404581490b9e 0x233445a8ddf11aa) (w 0x1452045c05b0092 0x2661ab8887016a 0x2a4442842f01f1 0xe34311807e816b)) (q (w 0x10e404c849d0922 0x3e609a88e88133 0x292c16c86f304c1 0x264463888f11f6) (w 0x3e415a86f30172 0x233431780490cf2 0x14446340f9916a 0x526461834d0c6a))))) (q (q (q (q (w 0x28c0548887118d 0x11143be87aa82ab 0x1a1c0d781490556 0x22d415a88cd01f2) (w 0xa4c36740f982aa 0x53c23580ef025e 0x234457886f30c3a 0x313435340ef8092)) (q (w 0x1eac42289070a66 0x15c40a482ab088a 0x3bc28e8687035e 0xad4466867901f2) (w 0x55434882cf116a 0xf340fb87ae81f3 0x1a1c0d781490556 0x170c69f80ef15e2))) (q (q (w 0xad40aa80f90b6a 0x16c02486f3119a 0x39446a88b50116 0x72418f841e81df) (w 0x173c0c6884510f2 0x2dc1ab813681f3 0xc6c46882fb025e 0x5d4379825104be)) (q (w 0x52609781e2826f 0x111c503804d0cd5 0x6bc0a4404d82ea 0x1e1c09b81d5009a) (w 0xbc06e801b01f2 0x6343798a070136 0x1240ba88cd116a 0x22c02d88ad088e)))) (q (q (q (w 0x2d2026c0ef11aa 0x1e1c3c689910eb2 0x15a207cc023056a 0x69c12f88d10c3a) (w 0x8c07c81d710c2 0x634461857d0696 0x26446382b5119a 0x4de02486f30172)) (q (w 0x146a0a4c2d91495 0x5dc1e787ab10f2 0xad4379812f0292 0xf3c4d1414f888a) (w 0x10045168053071a 0x1b34313862309b2 0x53c22286f30d96 0x2e404c88c70af6))) (q (q (w 0x4dc22281730de6 0x26602486f3119a 0x37b40d787a91085 0xad40aa80990d0e) (w 0x3bc02688cd116a 0x13602d808b11aa 0xf1a02dc3cf0c21 0x5d422c408b893a)) (q (w 0x188c36540998de6 0x4de0f9881481df 0x23120a7c5d30631 0x1bcc122415588b6) (w 0x56e024812f009a 0x136413c86f3062a 0x2b12026c04d0092 0x1dac15d8ba903de))))))))) (q (q (q (q (q (q (q (q (w 0x223c44d87b50106 0x19e4046848b0d4e 0x4da041c5cf0d22 0x1edc3f982bb091a) (w 0x4de34887ab0f5a 0x9020b1c245025d 0x5ce18b831502ca 0x122c21a83250e01)) (q (w 0x1b3a0e3c679011a 0x1bcc026815b02e6 0x4b4021404d8092 0x56e1c088c68087) (w 0x1ab469c85ad0be9 0x1b3c28086ae83a3 0x5ce379831702e6 0x13f45da80db1159))) (q (q (w 0x1abc36480b70976 0x372205bc6f300fe 0xad4456871901ee 0x231c1658257016e) (w 0xb6446688b511a2 0x129c4cb88c505f6 0x1fc03882510d5e 0x5dc18e828303a2)) (q (w 0x1343098173025e 0x5ca038c0490de6 0x1c43798245025e 0x73a024c049009a) (w 0x19e4072825b0b9e 0x11b4202404d8dca 0x1344664071863e 0x22d446a88bf0092)))) (q (q (q (w 0x1fe00588be809b 0x1ba4468404d809a 0x18742c48d8c816f 0x2b9407587e881b7) (w 0x35cc2db863d0966 0x1e243fb82190736 0x1f1c3da8799108a 0xc2c3e087c30f8a)) (q (w 0x63412d82c505b6 0x19f42e3857b0dce 0x12407288cd118a 0x3ae026881f117e) (w 0x1ab424d8cb511a1 0x3aa07bc0b70d5e 0x13445f80f7156a 0x1cb434d82dc81d7))) (q (q (w 0x9439187211006 0xe6c31c82310b4e 0x21143fb887f0422 0x1f0c3e387b50f32) (w 0xc4c0d98a390f82 0xb440a6818d04b6 0x3de2e3857b0dce 0x34e435682030d5d)) (q (w 0x3ac6fe80f682e7 0x22fc466804901ca 0x96c1ce8a7081ef 0xfe417e41b3831a) (w 0x10943448c31067e 0x12ec13e8133118e 0xe320e7c61d0d92 0x36c0e784db113e))))) (q (q (q (q (w 0x204430688c30b12 0xb6418487c10f86 0x6cc30e827d0d92 0x11fc33e818d04b6) (w 0x53446688c511a2 0x39407582d10092 0x13407b80b7117e 0x13407b80b707c6)) (q (w 0x13645a807f1bfa 0x2efc44a867114a1 0x26f205bc6790d4a 0x317402640db89b6) (w 0x3de4e181e481d7 0x22b20d9cc371189 0x1340df80eb0102 0x20637e8aea809b))) (q (q (w 0x3ae10b80f50581 0x73e01d83af073d 0x62c10a805d04ed 0x3ac07a80e10466) (w 0x73c09182c10576 0x1ed43cf8911144a 0x211c33983db07ba 0x1a14421884d1096)) (q (w 0xc9423f851d12ee 0xf8409182ba80bb 0xa8414f840f0ce6 0x14741a086c507be) (w 0x240c3b088110f6a 0x834105810081eb 0x1dac4798ae10a66 0x340c192880f1016)))) (q (q (q (w 0xb640a241cf8a3a 0x28c06441e38d96 0x13602688be8193 0x23420fbc0b90b0d) (w 0x4ba101c04d054a 0x1b3c0b8c2fb02e2 0x377c48284650bfa 0x1abc04385b5196a)) (q (w 0x317445a88cd0d5a 0x27ca105c04d0de2 0x2352106c2cb090a 0x22d4468820d0416) (w 0x31741018049119a 0x1ac00d82c88407 0xc5c18e8497025e 0x1a740b38de91ab2))) (q (q (w 0x1ae37681af0d5e 0x1ac0b982a90905 0x12446686ed03a2 0x13445a82030c5e) (w 0x2254497420b98ba 0x19e43708cd3108e 0x22d40c6820b11aa 0x80c2e38c5d0092)) (q (w 0x24e418b4203919a 0x2b520b8c171062a 0x1b245618df5087a 0x12404d829d0d96) (w 0x82e02686ed0d5e 0x82c0b9806b11a1 0x1bb40b881d103ee 0x1ae0268049119a)))))) (q (q (q (q (q (w 0x10f446389590ec1 0x614462831f13b2 0x211c68789770a66 0x1a9c44788951206) (w 0xa2c33c85cf0d22 0x235416b84850ade 0x147415288c3116a 0x235426681b282e3)) (q (w 0x1ac0b888d11186 0x2334024804d0406 0x8341524171916a 0x211c4398a2b11a2) (w 0x5c446188d51bda 0x134024820300d6 0x126c65a406b919a 0x1c120b8c6ad0d5e))) (q (q (w 0x73c46141b38ffe 0x6f407b82470ad6 0xc5409782f900de 0xa2c6ef88c5063a) (w 0x22b402488cd010e 0x13437681b300d6 0x3dc22d817281ef 0x1bb402488b50366)) (q (w 0x17f436440f7809a 0x32d46ef8465120a 0x1ab42da86af010e 0x233402686ed01ee) (w 0x27c416c86ca83ef 0x744468825f056a 0x233445680f703ee 0x3de02686ed00d6)))) (q (q (q (w 0xc5418e816b025d 0xa14175892082d7 0x40406880cb006e 0x51c219808d038e) (w 0x1dac38f888f0f6a 0x19e434886a71136 0x7de16b84850b9e 0x108c21b83371185)) (q (w 0x30ec06842038092 0x79400d837106da 0x165432c86610c42 0x34426985f881a3) (w 0xa2c0b5814701ee 0x346024804d0de2 0x102407e80e70ed9 0xffc2028451010a))) (q (q (w 0xd5415180ce81fb 0x16fc2aa8553028a 0x240c3da86870a3a 0x2e6c264420b8ade) (w 0x1db40a486ce841b 0x2ae41c6845508ca 0x1c3c07e820b0bfa 0x54c299818b063e)) (q (w 0x344461856f1a1e 0x2254423871f112e 0x51c44d876b13c6 0x23ec5a981f7118a) (w 0x1a44353888f0b52 0x19e416b84850b9e 0xa2c0b5851d0d0e 0x235402686f1116a))))) (q (q (q (q (w 0x12403588ad01ee 0x288436740d1919a 0xa3432f812f075a 0x82e14586f10b2a) (w 0x343c0a9818b03c5 0x167430c820b1186 0x1ed444b820301a2 0x226441c8895108e)) (q (w 0x51c44d876b13c6 0x23ec5a981f7118a 0x1a44353888f0b52 0x19e416b84850b9e) (w 0xa2c0b5851d0d0e 0x235402686f1116a 0x12403588ad01ee 0xbac4ad40d1919a))) (q (q (w 0x48c04185fd0eee 0x2ea446180370416 0x71c270810108de 0x20244478433011a) (w 0x278c44c8839112a 0x1a44353889b0ed6 0x12140a385cf0cf2 0xb40f2408385ae)) (q (w 0x51c2ca820b0c42 0x1bc445a828b02d6 0x512091c049009a 0x14742df8555053e) (w 0x51648187b50d0e 0xe3422a80f50ed9 0x62c38786870b52 0x147444a88471a1e)))) (q (q (q (w 0x226c3b589e30ade 0x1a44353888f028e 0xb5c24285cf0cf2 0x12d207ac8cd11aa) (w 0x2ae407a81e38716 0x1c3c07e81450bfa 0x54c299818b063e 0x48c461856f1a1e)) (q (w 0x225442388970406 0x223c2d488991072 0x226c3b589e30d0e 0x173c33c86910d4e) (w 0x34416b8485028e 0xa2c0b58083118a 0x3dc46a88b50de2 0x13428e806b115a))) (q (q (w 0x832041c8cd0092 0x746a385510e1a 0x63434382b5035e 0x21343c788fb0ae2) (w 0x23540418ded1086 0x3dc03588cd115a 0x4bc0ae83168107 0x3460b5828904f2)) (q (w 0x1d7c481818b0df9 0x1a4405b888f199a 0x171c28e82cd0eaa 0x11f434386790ada) (w 0x235422d88c50866 0x22d406886d3115a 0x62c0408154816f 0x20244238cd30a66))))))) (q (q (q (q (q (q (w 0x198c44788951206 0x2dc45688d50cf2 0x147446885c70ada 0xad429c88d48103) (w 0x234412f81af115a 0x1ac07b80830102 0x1ae4668049009a 0x231c1a48e1302c1)) (q (w 0x108c0268049084a 0xa3c0fe40338066 0x20e30e808188d6 0x6cc0cc822b02e5) (w 0x1bb412e8049116a 0x7f205bc06b009a 0x1fec145865f00ee 0x22d403586f10c3a))) (q (q (w 0xbac40a4077809a 0x2cf4329882b015a 0x70c019868907b2 0x1ac26688c30b1a) (w 0x1a4424288cd0cf2 0x202444788110f6a 0x198c44c8839112a 0x2dc46a81550092)) (q (w 0xff403b88d1116a 0x2b637088d48067 0x2dc03b88d10066 0x3241bc40338092) (w 0x12ec18f8349137a 0x31b41fa83ad118e 0x2342198961008e 0x33a44618147090a)))) (q (q (q (w 0x20e42c681550193 0x2264461871f1012 0x198c674889b112a 0x171c46a88ad05ae) (w 0xff401988b5015a 0x124466807711a2 0x2342019c0b700d6 0x1ac026807784ba)) (q (w 0x205416c81de815b 0x2e5404188c302a6 0x1ed43cf884710fe 0x223c44d8895112e) (w 0x121401786910d4e 0x13402482a505ae 0x19e4019818d00d6 0x235446888cd0b9e))) (q (q (w 0x1dc46a402f815a 0x8ea03bc06b009a 0x15f2056c61d0102 0x187402680330102) (w 0x19b450a408180d6 0xd2c20184150d9e 0x2bbc0d3831f0ad2 0x211c00e81d70392)) (q (w 0xad40c687890f5a 0x11b467a40b78046 0x2dc44a86a7053a 0x19e43b180831186) (w 0x1a4434e83cb0b9e 0xcc05688c50102 0x1bc430e88cd0092 0x22b403b804d00d6))))) (q (q (q (q (w 0x118c5be4083805e 0xaf407f811f0076 0x1c340f6871301c2 0x2bbc1b2867501d6) (w 0x211c4f1887f0306 0x22543da876b0f3e 0x51c353888f1136 0x1a440408083090a)) (q (w 0xcc0c680490796 0x19e434e802f115a 0x234446680770b9e 0x40c2338128805f) (w 0x2400780d50216 0x260b38de9053a 0x8b2007c6ed11a9 0xbec17c8ad50376))) (q (q (w 0x1abc2fa86cb0d92 0x1243568d3903a2 0xcc0df806b009a 0x3c46a802f0c5e) (w 0x24026403b809a 0x2dac4248b9480ef 0x2e24432868d0c2a 0x1e1c0c682b516ba)) (q (w 0x217433c847d139e 0xecc03b88ad0866 0x21c448887830c7e 0x231423e89cf0472) (w 0x15ec2e3818d00d6 0x233433c803304be 0xbc024803b0dc2 0x1e2c24089e080ef)))) (q (q (q (w 0x241c4e785b70392 0x171c0c68871108a 0x20637086790af6 0xe32041cb530965) (w 0x215453684db0956 0x1e3c04140ad8382 0x226c348899511f6 0x1a243aa83cb111e)) (q (w 0x1e0c1d980ad118e 0xd4445682b50102 0x97c2bd818d037e 0xf9437086790d3a) (w 0xad411440818ec6 0x204041c8ad1186 0x1ac02680770012 0x97c2bd85c7031a))) (q (q (w 0x12437088cd0066 0x18bc01d869d0532 0xa7c0ea4077805e 0x2bac15e802503b6) (w 0x1c94401832901ce 0x185443288630fa2 0x72411886710cea 0x18fc1088d730b6e)) (q (w 0x24443da879f108e 0x21c41db83bd0766 0x223c44d88950f0e 0x198c2c08a4d0472) (w 0x1b8403b82d7090a 0x1ac024803b0cf2 0x23342bd85c7031a 0x96019802f04be)))))) (q (q (q (q (q (w 0xbe4538db50d5d 0xce30e8af108d5 0x158a01dc46502f1 0x2ec04e406b8c46) (w 0x283445a40778146 0x1bb404ec8a70103 0x36a056c025009a 0x104406588c70146)) (q (w 0x2de0468433028e 0x1d4c47d88ef0e4d 0x4bc02a80b70ea2 0x230c0bc86cd05b2) (w 0x377c23282b5146a 0xe34072802f118a 0x88402488cd03c2 0x9469c86af114e))) (q (q (w 0xbe056804d0dda 0x1bc14885af0e2d 0xc7409784f100d2 0x1a60c9827f115e) (w 0x1962017c02f11a9 0x15c4019406f8c42 0x9402688cd0afa 0x1bc4578816a815b)) (q (w 0x19e41928a36816f 0x3ae01280e48177 0x4042678729007d 0x1a8444d876b1752) (w 0xb3c3488a750a6e 0x338441989190cf2 0x51c692847d0866 0x33844198bad0ffe)))) (q (q (q (w 0x11f421988d11a7e 0x231404286d30de2 0x22d422d8bd100d2 0xbc34e8049119a) (w 0xfe075804d004a 0x1ebc05d87f517d5 0x6bc4fe808f0f56 0x13207ac2b50cf2)) (q (w 0x2de01288d1016e 0x1f4c1c280011005 0x62442289070fea 0x1eac3d783db0686) (w 0x27f4047835901ea 0x19e416c82cf0d22 0xad40628a350866 0x1b32000c1af0d0e))) (q (q (w 0x418a408f89b6 0x233451a88c30066 0x2b4578802f0092 0x9446886f1056a) (w 0x2dc01f80eb009a 0x169c07082628003 0x1fd415d82bd0e8e 0x27f43d587af0f6e)) (q (w 0x1dc40f18cf48067 0xa1c29e806d044a 0x136c0a488c680db 0x1a9c44786c911f6) (w 0x187403685b50bd6 0xb3c34880a10066 0xbec09782f900aa 0x2bc433c869d05b2))))) (q (q (q (q (w 0x121446886f1056a 0x2dc00088c5062a 0x12401780eb007e 0x23443788af1119a) (w 0x35ca000c04d004a 0x308c33689af136e 0x2cfc3868b9b0ef2 0x2254404884710ba)) (q (w 0x10cc33c869116d6 0x44c4198bad0f56 0x15ec37085c308fa 0x9601284068067) (w 0x233401280331189 0xfc075802f0092 0x21c46240018002 0x12a4463402591a2))) (q (q (w 0xce2d38b48805f 0x40018009117d 0x161c1ce88f4807f 0x2ba024c8cd0172) (w 0xf6407083430e9a 0x1d7c15782bd0436 0x23ec3da89031b5a 0x233428e80491086)) (q (w 0xbbc16586970cfe 0x2e42c381af0002 0x174305861a8093 0x21443ef87b50b8a) (w 0x10c4570860d1086 0x1c5416582ef0092 0x63428e867f0ae2 0x1bdc12e80251bbe)))) (q (q (q (w 0x22fc46680870b0e 0xfc05c80010006 0x230c4a5896e8093 0x436b88cd19b6) (w 0xa2c46685cf02aa 0x230c3ca844a809b 0x13404b85f30386 0xb5c36b88cd0d16)) (q (w 0x22d402488d5007e 0x5540008003117e 0x21fc0988000809b 0x173c026818d00bb) (w 0x226c3cf888f0f6a 0x19e4242868b0d46 0xb5c00086d7119a 0x234401f804911aa))) (q (q (w 0xc0c02780f0807f 0xa2c18e8315024a 0x22fc37b8171116a 0x2024c8d50006) (w 0x73c466825d0e7e 0x377c0b880490ae2 0x21c37b825d004a 0xc45f88cd11aa)) (q (w 0x12601f88ad0002 0x1f401a801d05e5 0x1afc42f89c70d2a 0x1a2c34e83cb05de) (w 0x251c3da88fb0d06 0x1b5c44d80a70f1e 0x1d2a026c88f056a 0x19e4026406d8d06)))))))) (q (q (q (q (q (w 0x23340c680010b9e 0xfc45683fd125e 0x1b5c46685cf0cf2 0x6c2026c0010092) (w 0x1c34396818b03e2 0xf0457987fd0ff2 0x242c2378675006e 0x4042d28b3510ba)) (q (w 0x10cc0468523038e 0x51c34585cf0cf2 0x225c242803f115a 0x226c3b5888f128e) (w 0x226441c88951012 0x1b5c02682d71336 0x434188cd0092 0x23ec544403782aa))) (q (q (w 0x173c0c6887f111e 0xb5c4cd889b0f3e 0xdc46680010dae 0xfc4568049009a) (w 0x261c4e3403791a2 0xfe4a388fb08f6 0xbbc5b780330bc5 0x12634b875e8067)) (q (w 0x2aa019c2cb0065 0x24ac272404d806e 0x2aa4288817d02ca 0x31c22283110b5a) (w 0x41e680d90a7e 0x1f601b86fb0c26 0x2043c3d90275 0x109c04340a79362)))) (q (q (q (w 0x2ae01b8332810f 0x226c3da879f00b9 0x173c2458331111e 0x63434e83cb0002) (w 0x196c02688b5119a 0x17601b86fb0156 0x5d402e83f31189 0x17601b80a7115a)) (q (w 0x2ae37d828b0ba1 0xc44099841b0a35 0x197418c82950072 0x241453885fd04a2) (w 0x173c33c869d0002 0xf3405386fb009a 0x2b6466818d006e 0x129424a85270cad))) (q (q (w 0x1bec026869d00f6 0x271a03dc037014e 0x12ec3df881b0f66 0x231c054807b0a76) (w 0x23fc056858906ea 0x42e980ab116a 0xdc1e680a700ba 0x12ec2fe811680f7)) (q (w 0x251c45a811101b2 0x223c33f85fb13ae 0x1a9c1ba843f137e 0x1ec16b848b1176) (w 0x23342e786790d3a 0x2e4000804d0d16 0xf3405386fb00ba 0x1284554407b806e))))) (q (q (q (w 0x2f82056c6fb0ba6 0x23342fd846d088a 0x1f445a80010d16 0x1ec46280ad05ae) (w 0x1f60268037014e 0x49c04584910a4d 0x111403e86170932 0x29c37d807b118a)) (q (w 0x46c45a407b806e 0x2ac47d871f0f1e 0x25dc3778843109a 0x21d203ec5cf0ade) (w 0xd1c44587d318ca 0x1efc2278af88117 0x2b041d6808b0812 0x204438f87e506be))) (q (q (w 0x2134425801d04a6 0x184430888d1086 0x6342be80230392 0x174c05588ff116a) (w 0x1f419286fb0b9e 0x230c05c83e5078a 0x1a2c02e80a700f6 0x233401b804d0002)) (w 0xc3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1867902),(1,1040449),(2,125908376428585),(4,12953264156),(5,532505),(7,141300197212284),(9,72846525383877827868221536),(14,732891937394493123879929847825),(16,129660873150806793201623057),(18,139101173842004),(19,5704785945),(21,972895180746334356),(23,1540353682469199897),(24,8560194579840548241553),(25,115464000905005952175284253),(26,7046766631),(27,125351842553901),(28,132507057758304),(29,77380107946455471303409767),(30,38388006895679899047272473),(31,124829523880456059764916280),(32,9731940396),(33,8228238736763142897692),(34,140750441807935),(35,12544348967910376710169),(36,15237582626915737157714),(37,51510160994872855392900789334805037072),(38,125352647983149),(40,968391031161602144),(43,4783684087270920750041960155691652079209881620),(44,4686036006804832755753),(45,77379369928058337626300512),(46,1085492862038417432),(47,1153050712122310758),(48,8892357525821400129564),(49,99135754527523827993550865),(50,4248466205995916395820126277890405667311026216),(51,126940162754778232313184264),(52,1153027618821357612),(53,1058473466921992294),(54,103367843486943064869191705),(55,77380144848956862405927038),(56,117107921231941),(58,2676410687102271872708733624663997264463405100),(59,479153299643302124499337007191079505813525),(61,1085492868011655213),(63,1572889),(64,128655812821032),(65,33233783137829458072926227749610528804),(67,20771662175345689523844295110133579836),(71,1153041915560050814),(72,8458074321168365860501478462488617),(73,1711436584387780673),(74,140754468872236),(76,869278849178533932),(78,1153060605780131880),(79,15532708012996233453650),(83,1867968),(90,693274532735181256458353451016),(93,8458074321168365901035524510523433),(94,127541469085792913159143759410360816919057109393502514794027171856),(95,4686035998007800537113),(96,556720729595717327283287714050132391886894),(97,1085493418036633764),(100,263428731118538060318326107869453246217236186619158553),(102,84628017489329624021368840),(104,1153027618821357596),(105,10805764245),(107,7748648056709222302153860358914086),(109,8080642288715654217830),(114,360472),(118,2556488440656261866853455041785082737251848627517250543637),(119,1153050709974827110),(124,49350124902237514998723453425021067289),(125,23386412665623370562280598216186764769356551626777),(128,85837312243827926678839308),(129,720660612707876892),(130,9298240007368016109613),(131,990879889287708700),(132,990879889287643164),(133,990879888884989980),(138,777464732567474554443040792592),(140,314470926117855854012431728702),(142,12913288357382577635351),(144,71952842778573357729848923484550791199),(149,8892398118149216018528),(150,1826971),(151,106115691053182),(154,131950053400620),(155,770036487647293369414846750736),(156,117108726562844),(157,20771662175345689523848798710364930108),(158,5760432127446544929408625628356624),(159,21270224100671354204998902749482704921),(160,2535581004224924623306942522228753),(167,9445602264932789518364),(170,688168),(171,1414200105002852381),(172,29016581061176261829951504),(173,8228211673928122695705),(175,968384433756291168),(177,9445602265482075816032),(180,140754467684380),(182,77379443796107671557111836),(183,3210116313280856653849),(186,106113677860960),(187,106113677795424),(191,15237983500609692622904),(192,2555893124087361605546061311967257),(199,314474553079800153035560886345),(200,450384154476167186),(201,11342749740),(202,1139528917520556060),(203,129757943210185),(206,127558718136469),(207,1351724),(208,15369281580),(209,6288240261940991481839923644014612),(213,108203546837467972772372515),(214,2292179710789637620596498720129049),(219,30830265051100523125858338),(220,96218610196582),(222,11678310503),(225,905316444102508630),(226,252570297044001017616083918869),(227,2535603290470768190524463371231257),(228,13134568226422339960868),(229,8782597832933957846714181222735901),(230,15839592677),(232,9445872508402451382317),(236,231996579073709484876458347321260123122343916836356104),(238,1031441426146468004),(243,77380034150460426097049696),(245,17181941853),(252,52174673550995853722005951322941308957),(253,129204361715756),(254,1085473622733078630),(255,72845971959042016491544672),(259,2535588433981444764841980054577193),(260,38085258972453684080091166),(263,316946805938140662435688980505),(265,316951037731983703340608757801),(270,792727003912568876),(271,129754184630316),(273,1062942981554798636),(274,1062946280089681964),(275,14295834777),(282,9445818462456532418656),(286,2854838429919322027701466984096650156328091693),(289,11476992167),(292,12886147157),(295,1029997548557158494362302488601),(298,1396233536390234137),(300,1058473471150161964),(302,139104395731046),(307,125908377215078),(310,519972726879284738494511537533131476549662),(311,77380144848956864083796113),(312,9445818464106740031689),(313,58493130974848311291855817734694895646),(314,106114751782956),(316,106114751733918),(317,8707921657566266900582),(319,106114751733804),(320,131956697792617),(328,869288197913411628),(331,4056897914527400987275947439005718),(333,70125556787483128968052839),(342,139103590449196),(347,1085493416090214536),(351,14056905430107817541668),(353,1414200110170325018),(355,139104395730988),(367,1153043563350720638),(370,484618585220795953409697969947599150850066),(371,38387564173822131427541017),(376,115464000905005954993979439),(381,106115691176062),(383,119311306588246),(384,3320567072149603573778),(385,105015038689407),(387,107599010086637867270250537),(390,89464680070537568997154854),(406,3911160153072823009349),(407,11585127269531161829411),(411,14497259721),(413,8560320691627646812204),(420,118210990497894),(422,13423403111),(423,14362927207),(427,122609975935072),(428,3800484181233600233513),(430,1891573973084069933),(432,2596457951153826611658495208603708),(433,141303418437728),(435,4686035975464993112086),(436,128106460422247),(442,1085485721185992800),(445,67798092028711659381631303939569090593),(446,1212460),(455,70730203705302985696591888),(457,72846340952475784738816102),(459,132507057823788),(460,446469242814767595456099678278477804716057),(463,126941195970631135958433804),(464,633897843854618834707288293472),(466,131955422724237),(479,3969995450627646931354303933945995863840595993),(481,114912724066400),(482,109961364054101),(484,114912723607648),(485,16911933485),(486,132505178546272),(489,132505178087520),(490,5192893617573409638960328673648737),(500,1044943427257835684),(506,12544200349672429617172),(507,102762974726248130400198675),(509,7221379655909810011544118534676500),(510,327708),(512,122610244370528),(515,1744940),(523,688172),(524,21269940112270350409158223820442959880),(526,499923750779895826),(533,948293203511548103772258770982),(540,119311441764448),(543,119311441666144),(544,119311441272928),(546,119311307448416),(550,977398781112287329),(553,977397680794959969),(555,8744815164408538407014),(557,1744936),(558,139102919336032),(560,11585127269530155065357),(564,3925334070533581607396636953800405213100843025),(567,102762421346443917250895892),(569,1032480683002317199327327658004),(572,1153060608667132000),(573,210015311880286),(584,121510733455456),(585,139103053766752),(586,121510732496924),(590,121510330736736),(592,121510329843740),(593,139103926198368),(594,121509792972828),(597,121510330736668),(598,8818268830894268399712),(600,8154442781860312129565),(603,1139541563380900010),(604,132506520756425),(606,15237542093419243724882),(614,4612194980717128228937),(616,122610245099616),(619,122609976205408),(620,122606217838688),(621,122610245099646),(622,1062975419630534700),(623,122609976205438),(625,65894390228326215200850017),(626,1004422578033639551),(627,1157563658806485089),(629,6003850751135798351288827906244624),(630,1396185710385889321),(631,693275741697817789794676277265),(632,1062954526427062316),(633,533626229108555371966843897616497650663512),(635,132506923606185),(636,115457138711701987275923518),(637,9445818462457472614502),(638,122610379333728),(639,122610379268192),(642,121510599204960),(646,1343516),(647,4686036008454905978925),(649,130307497607212),(650,9445732885817342558304),(651,9445732885816805687392),(652,9445732883617782431840),(653,9445723876418527690848),(659,1085498916467212390),(661,9445732875367754113120),(667,38690238323562511285583892),(669,596757224824436216000735395936),(670,77380144857966262831267884),(676,139104396025958),(678,21270224085809726688531402261012881428),(680,1860043273973080099),(686,131407277514854),(687,128106460668006),(688,130857454583910),(689,130857454321766),(690,1860056468850728987),(691,111225898279994892218925103),(692,130855172620390),(697,125908511531161),(702,125357748199465),(705,132506789388390),(706,128108474212454),(707,327704),(708,132506789159014),(709,732891635790277062173288349721),(710,128106594902118),(715,1049464070926041191),(716,1080992017096704103),(720,3925104039155244848519374330643055506375426073),(721,139103590645804),(722,106390194929466135487422489),(724,15237573619716482416722),(725,2596457948433226900589728927948841),(740,15369576550),(744,1153027619290873884),(745,106113677393948),(747,1031432075196899437),(748,913630881525942582308560486425),(750,2596457951153457550663585053777945),(751,139104127639596),(753,210015311880302),(754,114852565098911132782698573),(755,869299742718615678),(756,124829523934499255293313080),(757,132507057733676),(759,139104127590444),(761,4686035998007800537148),(763,9298240007368015970349),(769,2535603288355037357259617449910313),(771,13208377720715449483311),(775,111528129788949442427977820),(776,77379369959587935748825184),(782,132507191197798),(784,132507191599230),(785,131407411134566),(787,131403384602726),(788,1337625717936300054),(789,1080995317913337983),(793,37726427277000610661476864610225003236636349538341),(794,463918595274252313),(798,111225898279991042317328425),(818,1032479775680835256241600561188),(827,15790962431128886853714),(839,69288200038047991198418368947961536532),(841,38690312209626245336907814),(844,314469414923683341227788828717),(848,309521886043731894736724926489),(850,14020102025498287898684),(857,9462710300),(859,9445732883617581105248),(860,7748747065312750118302769316839510),(861,1032479775680763189848315240468),(862,8782540876508406111507467429158932),(863,38690238436163495542620186),(864,314470925859569901885890863145),(867,314474553079768621790251360329),(868,140753462083710),(870,140752388079742),(871,1153052361390276734),(872,3800358076044577898521),(876,1745065),(886,141304224292990),(888,141303418986622),(889,141300197212256),(890,140754468773932),(892,141304224292960),(893,141303418986592),(895,11585127269530155065360),(897,77379370009135226016702560),(898,1384596),(899,84628054382817771440463880),(900,26374062098),(901,3911169165770642178066),(902,26642497554),(904,220459195646028),(905,217706389553168),(909,3481897),(910,732891635790277060524020801559),(911,3547417),(919,215507366297616),(920,38387305919409498479771664),(921,220455168622608),(922,562195653982816225214593326181876460929049),(923,224853215133712),(924,15571132580),(925,15384953866938338148371),(928,38093508697422917066079059699472168110753507909640),(929,84628054252199638619856916),(930,564561110403904761448157061200),(931,1612349146651205673),(935,309515538592874097627690770457),(938,14020102025498824941613),(940,3514649),(941,114852675792889672457035836),(942,51676294206979771213604189034506297364),(945,14295408668),(947,3416349),(949,3547421),(951,316951038064025096663622557721),(954,69789662610405076845183273539363242080),(956,11437512784543563849744),(957,519972726879302072375993303327422701355024),(959,38388006967746290587639849),(960,1860056468850860073),(964,3449129),(967,3547433),(968,1085497267938042057),(969,115457138711704186299146302),(971,869287647956238380),(974,1044941227764547628),(975,3547437),(976,15385134061507276718162),(977,15532708014096953131090),(979,576530577600479270),(982,3449143),(985,3547447),(986,3383611),(987,3416379),(989,2695483),(990,3547451),(996,1044961019443880089),(997,1253420),(998,106114751643692),(999,11990951153697100054558),(1002,3252551),(1003,2875719),(1004,37782732347140043436269593),(1005,1139516821348753504),(1008,3449161),(1009,3481929),(1013,33854018603831622046941230),(1014,217710416576588),(1015,127558718357548),(1016,18777313062001057206856291759597944864),(1018,3481959),(1019,3481969),(1021,132506788896870),(1023,1220636),(1024,3514711),(1025,216061149134924),(1027,126037785234458273242587218),(1028,3449173),(1030,316946806270231605255845838889),(1032,3383639),(1038,38690312250164136521359401),(1040,96718788228421268019716137),(1041,911162558709718157057434394641),(1046,49183545333496815149878661481647775762),(1047,911162558709718157058575245329),(1051,567612258207626542651617740422734426742809),(1052,3514721),(1053,192967377928208),(1055,871548476862218111511825686545),(1056,68627074671548672819115858917591293972),(1058,3416421),(1059,3449189),(1063,999917878962020511),(1065,3449191),(1067,4685981958111478079561),(1069,77379923325862104066211936),(1070,102762974726248130400165907),(1071,170432825589798),(1072,732891031327367254858969456648),(1075,1080961228623568941),(1076,6378283309285216190499336270299197695019787502715828735025177),(1077,1031441426146426982),(1082,693272114366956623696268304404),(1083,1044961022262411308),(1086,302088503152126531267633643540),(1088,132506519912492),(1089,1062975419899781222),(1092,77380144848943669407195238),(1093,3763523139640452431888),(1094,89464347826476211411116040),(1096,2596457946921811353640012016230425),(1107,140754468823084),(1111,1153027620230996012),(1112,1031442525658087526),(1113,9298122867041278631974),(1115,1071984269093052518),(1116,2596428233035879711148225352409113),(1117,623986462939563256149717778461),(1124,117657945448533),(1125,693273020065129596845199400980),(1127,1062975417483559014),(1129,111225344864155832655814697),(1131,76170222526802155291713565),(1133,990910129816895584),(1134,871548476862213607912668135453),(1135,14362271847),(1136,129757741752364),(1140,14020102025498824900637),(1141,477431043625074706),(1142,12886466705),(1143,3416405),(1148,1876121),(1149,3383607),(1151,11274756121),(1153,3383655),(1155,3416445),(1156,3121473),(1157,63477776523861256272513163484960849951),(1159,623992510409806742201983352877),(1162,38386641791557158425493512),(1163,4686036006804967063593),(1164,871548477895258300936769216537),(1166,114856106900799831187292268),(1167,8892384597999451160672),(1170,37782510923167360939696153),(1177,13208395738412560998441),(1185,316950433490412298115232276505),(1186,1396185710385766425),(1187,3383679),(1190,21270183535851542438757256940415844384),(1191,314466089934858450291757785131),(1195,1535779155819012121),(1197,3911115109377417396240),(1198,1085493418573504676),(1201,2548009),(1202,21270224100671354205007912149505785888),(1209,119310501748832),(1210,972895730502140006),(1213,309521885785477477703784570905),(1214,9445795921366034448428),(1215,871548477895258297637496496160),(1216,2596462901100410520285368350539812),(1217,15237542077472633569305),(1221,1044953324540182630),(1222,5192841618348624176098336503431264),(1225,871548477895258297637697462297),(1230,77379333097628834548940896),(1232,38388006967746293205008432),(1234,7969898772228406386757),(1239,2535603291982183773509575847911444),(1240,1572991),(1241,1030000267533317364722014912537),(1242,4722938502151640784921),(1245,8892321545959897243744),(1247,77379222417164391754752096),(1248,911158025053409143213663985712),(1251,170432825589782),(1252,500944829559699508434464450596019970089001),(1256,114852675801898521180602428),(1259,132504104607902),(1263,3121463),(1265,85837127663781805736271891),(1267,127558718496937),(1270,1139531116543770772),(1276,38388006981262590115299388),(1277,4612208498110932385837),(1278,1396172513494892585),(1280,99136086609449551411879961),(1282,125905424138342),(1285,127550798741543),(1287,1396180759429373993),(1292,693275741144415467583658205204),(1293,693272114366956623696335413268),(1295,21270183473946077366390470860427411464),(1297,38387564200851427316572201),(1299,83569393999945),(1301,111225787599524400567001129),(1302,106114550341728),(1303,77379370009135229238321248),(1306,250093207523047756379608817689),(1307,69288544868722721246111340996063690793),(1312,13208440776058035019846),(1313,129757741351053),(1317,1396163717401870361),(1318,21270183520995355678841388287092293680),(1319,21270183535851543029098096696446263337),(1321,38690238310050062934450201),(1323,1153027620230996064),(1324,207184276234625040),(1328,1720445434923327575),(1330,70125667436420724566597785),(1331,184669026876842000),(1335,16980344941),(1338,14020102025498824810525),(1339,1031442526463664276),(1342,2596457951153642076651117640908836),(1343,107598235323379625314517013),(1347,103367511405016791560798230),(1348,1396185706224885776),(1350,8560284664479895593158),(1353,1032561982378251569851512725522),(1356,102762974726247580644352020),(1357,118788399289921860985495577),(1358,102765963355508643740688466),(1359,7416352313939464454240),(1361,9298154428528259072029),(1366,114852675801898521180471356),(1367,571991789574176784),(1368,132507057823962),(1369,15571132553),(1371,465527381835863706676182555875416408768528),(1374,2596457951152867254853227287904276),(1380,95668317397088),(1382,5192893616969057504202394837459040),(1384,94912114091320857258729513),(1387,141300197097568),(1388,5192893616968799191242416038731944),(1391,274854729019146898384798203934),(1393,17248952416),(1398,121510733455388),(1400,132504104607788),(1401,33853834064321745101848592),(1402,118758598508697),(1406,141304223744096),(1408,21270224100671354795375788899416129584),(1411,968391031363141734),(1412,114856697183092792263147580),(1414,102762974748767778006278164),(1415,115457138711704186299146334),(1420,973128469445687188618243383332),(1421,63473233261632646730397480092740861968),(1422,14093889002893308993583),(1423,139102516682848),(1427,959377231749890134),(1428,63476316190369793204533556160288202772),(1431,14497259716),(1432,7971828808524580419138424331190292),(1435,911162558709718157056964689937),(1436,15238055510374907428920),(1438,871548477452536442068228349969),(1439,107598678076773038303813667),(1442,139104127590618),(1443,693273020434064475570141560849),(1444,94905362790166458544791581),(1446,115457138711701987074515035),(1449,1396180759429242905),(1454,983013855540382385684296704018),(1457,767561210076250512321755103248),(1458,911162558709718157054817083409),(1460,114852675792889672456904781),(1461,114852675792889672121458773),(1462,84628386437721897497206792),(1463,172631848878122),(1472,107598678076774687773073476),(1475,1711438235534270493),(1486,4722938502151640907817),(1488,127243427479589534390984772),(1490,4722938493354474143769),(1491,37783101264013718066536473),(1492,85837127663781255980458004),(1494,106390084321065884673318929),(1495,19275915537287626663686616996913905672),(1496,1876116),(1498,3468379745758382325785),(1503,20771662155537440301522509057554415676),(1508,767612288667945320245138628633),(1509,38690238310050061994926105),(1510,4722938493354474020889),(1511,174243349399718713272202334999125107589137),(1512,11342610476),(1515,2576175539736601717350269737992240),(1517,1343509),(1520,14765719765),(1523,102762974757778275594117145),(1534,1715936332972605462),(1536,139104396026049),(1539,19608019702233996458672799008914849812),(1546,292180447705587753504718618632),(1551,911162558709727160407928733737),(1560,103367511432038939215175750),(1564,118761685827736),(1571,128108473950310),(1575,111225861386506744732852297),(1579,38387564236874176417480720),(1582,1384601),(1586,1769961385082691605),(1589,12819169447),(1595,184669027212345360),(1609,1085493417231065254),(1618,945851177082421079851427061822),(1622,118761551634580),(1628,118757994471574),(1636,170432825442326),(1638,316950433490434824910536146980),(1640,302092432050355308020244086809),(1641,13134644792563942072356),(1642,1031438677367636137),(1644,1720445434923458663),(1648,1032480683002407275170045272084),(1652,309519165960682791220285775897),(1668,140754468823269),(1669,129757741752484),(1684,693275741697817789794676293649),(1686,102763306790159455309299732),(1688,125908847075476),(1695,138554573095021),(1699,11437512781244827639827),(1702,122060220710935),(1708,121504357056540),(1722,1031445275377049801),(1735,446467747433240150984278497232619707695112),(1736,990910679573143700),(1740,32154463441854623898315459030581878920089226690576),(1750,124826092412252981700501523),(1754,139103926198300),(1758,106114550341785),(1775,15302557813),(1780,10268876828),(1785,116554742833239),(1786,118761551339668),(1790,12886278201),(1794,14765695124),(1796,109958210052137),(1802,132506722279468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478605 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x173c03082d7038d 0x4026868b119a 0x18603d88c300ba 0x29c03ec5d30271) (w 0x22e03088c5006e 0x2ae03086d91189 0x233405587d91169 0x13403d88c300ba)) (q (w 0x100c6fa83e88157 0x101400b83e8815b 0x141444440178142 0x28405680170026) (w 0x1bec000828b0ff6 0x2b621c8be0802f 0x211c0e4831f165d 0x2b423686a7112a))) (q (q (w 0x1a2c2e786790872 0x13404582d70002 0x22d42be88cd031a 0x18446280ab002e) (w 0x2de03d8037014e 0x204c38f80b50cc9 0x1c7c05a40c59036 0xb5c1838603109a)) (q (w 0x1a9a05ac2b50046 0x19e42468323057e 0x147c1298ab6818f 0x218400e80c50cea) (w 0xad407c80a9016a 0x31c21786810046 0x434582d7031a 0x2dc46388cd0b9e)))) (q (q (q (w 0x1342be805d0116 0x23140558017116a 0x230c01b80a700c2 0xff200bc8d100f6) (w 0xad401f401d8af6 0x5c36d88cd0426 0x21bc4e440378002 0x84c1a480370f0a)) (q (w 0x400b86db119a 0xdec3474037856a 0x10cc12f85c7180e 0x2245ae404d87b2) (w 0x1c4c3c787f7009a 0x204c40b8bcf0e6e 0x2a417a82f71036 0x13041ec82e700da))) (q (q (w 0x1a0c15a8037118e 0x436d88cd0b8e 0x22b4219801704be 0x377c46283fd0012) (w 0x400188bf003a 0x22b200ec8cd002e 0x6544638009179a 0x5c36d88d507fa)) (q (w 0x400188bf003a 0x262c125862a803b 0x5a201bc8b708ae 0x22fc00e88d50df2) (w 0x18ca00ec0010006 0x181c31c8637169a 0x14742b68cd3161e 0x1a2c46685c70c0a))))) (q (q (q (q (w 0x251c48180170daa 0x1fdc44a8847111e 0x1360008683112e 0xff202ec43f12e9) (w 0x7400b88cd00b2 0x6d4398401d8002 0x1a4c4b283bd0766 0xbbc16586990232)) (q (w 0x1b6c34185c70d2e 0x5c2b6851d0002 0x1692030c47f119a 0x40456f87671066) (w 0x11842f18b1d09f2 0x4fc16587b5128e 0x11fc1778965097e 0x1a0c0a386970866))) (q (q (w 0x22842f1407b8db6 0x2cf42308c570f6e 0x2014418810108de 0x259425f807b0eca) (w 0x1a5c17782cb027e 0x11fc0a3843300c2 0x1a0c00b88cd0db6 0x132a030c08d0002)) (q (w 0xf6c07083430fae 0x12415e8a410d86 0x1a0c3da8903128e 0x147400086050d2e) (w 0x214c520407b919a 0x2d2461c87b9067e 0x1ec4218533064e 0x15b41a88409087e)))) (q (q (q (w 0xb2c00b85c70d32 0x1ee00088cd0a3a 0x21f43dc83271691 0x231c1ec8429013e) (w 0x171c28e869900f6 0x22d462e88cd002e 0xb2c0008697011a 0x2cc43e9407b803a)) (q (w 0x131c1a2851f11de 0x2ed40b78cd10f56 0xf6400088cd1496 0x7b40db408b8852) (w 0x33245b7832f081e 0x1a0c47d87b51022 0x20140f58a98814f 0xf6421480a9014e))) (q (q (w 0xb2c03d805d118e 0x18437c8a5705b2 0x377c62e8587011a 0xd4400188bf118a) (w 0x445a88d5003a 0x251c06b406188b6 0x6c4d2407b91f6 0x21bc0ea81c90c7a)) (q (w 0x69c03d87851086 0x6341a484430ad2 0x15ec1778b010bfa 0x23342e3868304be) (w 0x1ee0008697002e 0x12fc43440a780c2 0x51c2198965027e 0x1b6c580860908fe)))))) (q (q (q (q (q (w 0x52c3de86fe8157 0x37cc53089651152 0x22b405388c70982 0x15ec34182ef0156) (w 0x2604462801d08fe 0x171c6ef825f0db6 0x2334030818d002e 0x2332053c0010d2e)) (q (w 0x2ae00b80011446 0xc74433823f0605 0x2d637c81750fb6 0x2334186896310bd) (w 0x15a205bc0170002 0xd2405b81a703a2 0xad4046808b118e 0x1a5c17780b5115a))) (q (q (w 0x6fc0558ddf06a2 0x18bc03088c5003a 0x22fc05386f9002e 0x29e46a80010006) (w 0x23342e386051019 0x2c7c36d806104be 0xc45f88d5014e 0xaa055c001002e)) (q (w 0x18404d844900f6 0x23540538b1f0db6 0x400b8003117e 0x2f34593402b8156) (w 0x1b6c030802b115a 0x22fc46a80a7163e 0x2ac00080170006 0x3240e188ac8057)))) (q (q (q (w 0x171c2f9804d0b1a 0x2254404889b0e3e 0x1b543ad88991072 0x5c466801d05ae) (w 0x231401580010d16 0x994557404d916a 0x26843c98dad0316 0x251c33c851d199a)) (q (w 0x233436a875b111e 0x4341868b002e 0x5d44b98af480c3 0x25ec02e88c680f7) (w 0x134030807b115a 0xb5c00188bf116a 0x2314000868b119a 0x233402c801d0056))) (q (q (w 0x116c0158001002e 0x5c000802b00b2 0x83c2c3401d919a 0x5c46686db07fa) (w 0x231400e88c30002 0x12241d8839e8057 0x7c1dd8066809b 0x13408a814304ca)) (q (w 0xb2c23082bb03e6 0xb645d087b90d2e 0xff42c38a57086a 0x171c45a802b0df2) (w 0xa040008003117e 0x231419280170c5e 0x2354466801d1186 0x2d40d688ac803f))))) (q (q (q (q (w 0xc45f85c70c5e 0x4360818d037e 0x97c466801d1186 0x231446a801f002e) (w 0x211c5ed83fa803f 0x29f444a81851012 0xff416b848b13a2 0x1a2c36a8ddf0b8e)) (q (w 0x230c462801f0002 0x1644668017003a 0x5c00088cd003e 0x22015c45b003f) (w 0x251c3da80830066 0x21140e4832310de 0x97c36d864110e2 0xac0c685c7076e))) (q (q (w 0x230c00b862f0502 0xc45f88cd003a 0x22fc46a8b1f0002 0x2600f80010006) (w 0x233400480590055 0x2daa004c001002e 0x242e1856d00ca 0x147400086d70d16)) (q (w 0x243e54017919a 0x177c25886b0803b 0xff404083890716 0x23540048003117e) (w 0xb43ce401f8002 0x22fc00488c30b2a 0xae46880010006 0xd441a684531871)))) (q (q (q (w 0x7c05f88c70056 0x4462801d115a 0x2f44003879c8057 0x24468802b0ff6) (w 0x1e0008003117e 0x1144d780d31949 0x251c5e88085063a 0x2dac461888f0692)) (q (w 0x170c266801709ce 0x2fc46380070c5e 0x7446688c5115a 0x7c36b868b0d3a) (w 0xc45f800904fe 0x14f2003c8b50002 0x4cc27f8303049a 0xcda00bc0090002))) (q (q (w 0x9ac59b402b888a 0x13658f88d4808b 0x223c47d85e904a9 0x116c15a82ef11d2) (w 0x170c00480e50cf2 0x16600086d5119a 0x1d6415e80f3019d 0x292c3d587b10f6e)) (q (w 0x8c21780a9122a 0x213a02ec2ef056a 0x7ec18c8303002e 0x4c1c6821f159a) (w 0x10e40568491093a 0x2bc4167805d118e 0x230c02c8ad711a2 0x116c00480e500fa))))))) (q (q (q (q (q (q (w 0xac000804d0d16 0xc72009c0011362 0x64c13f88af09e2 0x1e043a1895a802f) (w 0x1d1c2c4404d968e 0xf3432e86610bfa 0x235437c809c80b3 0x400188bf0012)) (q (w 0x170c56b801680c3 0x22fc00488cd0b6a 0x1e5a00bc0010006 0x23ec42f81a7005a) (w 0x1a9c0e3888f1186 0x2407288b5002e 0x233433e8003117e 0xb3c24580010d2e))) (q (q (w 0x128c357402d80c2 0x18646a86f9114e 0x400188bf0012 0x217c0d481f880cb) (w 0x2447d87b5141e 0x417786830d2e 0x2dbc0f4821e80cf 0x400188bf15e2)) (q (w 0x296203dc009059e 0x1640d483c5168e 0x214c50789c710be 0x1d4403d87b90f5a) (w 0x2b5c578868300ce 0x170c2de85cd1a7e 0x1a7401688cd0b6a 0xc45f8065059e)))) (q (q (q (w 0x24072808d0002 0x234436a803e80cf 0x394000894506ea 0x230c03dc8fb0012) (w 0x1a9c0e388c7111e 0x2407280670d42 0x434b88cd0cfa 0x194167848b005a)) (q (w 0x22d413f831c805b 0x22fc01685d30012 0x1f72033c0010006 0x436a8b9d1672) (w 0x211404883be80fb 0x2d4c3d5808191de 0x1b1c23a807d0732 0x3ec19284350812))) (q (q (w 0x174c33e88c30b36 0x4c00188bf005a 0x15ec0df8683115a 0x1b5440e8b9d119a) (w 0x403380650d16 0x1eb4411877880fb 0x21bc28d8775075a 0x174c33e807b087e)) (q (w 0x22b400188bf005a 0x1a7469f82ef0d06 0x23342bd80010daa 0x194468807d00ce) (w 0x5bc0e28cd08107 0x233433e83d90116 0x2472042c00105de 0x231c03d8083111e))))) (q (q (q (q (w 0x2e7403e8351010a 0x19f44688d3f0daa 0x194345869d119a 0x1f603388ad0002) (w 0x145c56c84d70605 0xc45f800915e2 0x1c7c3a040838002 0xd7c24387e70fbe)) (q (w 0xc942be81bf0e8a 0x22b44618023119a 0x20c09984e48117 0x4c000898d0a2e) (w 0x129424a85268107 0x197433080830b2e 0x1941e2808b075a 0x2bc418c8067037e))) (q (q (w 0x22fc01685d30012 0x13b2041c0010006 0x198442c85890f66 0x2bc404183cd00b2) (w 0xc45f8009119a 0x22a02cc0670002 0x174c1e2898d075a 0x4c00188bf005a)) (q (w 0xe403380650002 0x1f400480590bd6 0x145c4ce815a80cf 0xe42f58067079a) (w 0x24177807d00b2 0xc45f802d0ba6 0xff202cc8ad0002 0x15ec0404067805a)))) (q (q (q (w 0xe6203ec435064a 0x1eac3ef8b531496 0x10d4363847500fa 0x2e741778683119a) (w 0x1f6000868b103a 0x5643d688a31651 0x1a0c4658b651512 0x2241f882e48103)) (q (w 0x2074456802d0102 0x19f459f86d30d16 0x15ec34e86fb1a7e 0x16456b88cd00ca) (w 0xb60008003117e 0x228c07484cb08f5 0x271c3d587ad0e76 0x1c444758829014a))) (q (q (w 0xfb41f383ef1702 0x1a7c5b48475005a 0x210c437888f167e 0x231c03d8751100a) (w 0x2e7403e88c3010a 0x233433e80670af6 0x2b5c36988ad0d16 0x22fc02c86fb1a7e)) (q (w 0x19434e80010006 0x22b415a80090f96 0x1661fe802d803a 0x2dbc0f4800d0521) (w 0xb3c353888f0f6a 0x5c5e880590916 0x24345802d116a 0x19f40008003117e)))))) (q (q (q (q (q (w 0x22fc0048061119a 0x4c46280010006 0x1e1f28007001b 0xfac234852f0091) (w 0xc00482e5017a 0x1e1c3a987ab056a 0x1a0c419890b111e 0x202442e88371142)) (q (w 0x2254423843308fa 0x436b868b16d6 0x1c466867d001a 0xad421981a28027) (w 0x5e0068001000e 0x4c05e83b5107d 0x242c404885d002e 0x1e1c41988a1112a))) (q (q (w 0x20dc5b587ab0ea6 0xc466867d0012 0x10cc23e86d70d16 0xad40008683001a) (w 0x12c2754013800e 0x1a0c006800908d2 0x1e1c3d582b50002 0x23ac25f84f2805b)) (q (w 0x436b868b18ca 0x16f4006843308fa 0x12604488cd0b9a 0xb43d0884514fd) (w 0x242c02485210312 0x1a2c00188cd0cfa 0x10cc003847d0dae 0x2240008683001a)))) (q (q (q (w 0x14b41f587a28093 0x12445088a3146e 0x10cc34588cd0cfa 0x1c0008683001a) (w 0xfac33b404b8026 0x20cc41c8a370a5a 0x1a2c466867d0096 0x4341800d0866)) (q (w 0x3662025c013000e 0x1eac3a984ef141e 0xad40008683001a 0x178c1ac87ea80b3) (w 0x2a4c1a182b903ea 0x200c3f688eb0fa6 0x164477885d161a 0x1b5c345867d1216))) (q (q (w 0x2fc341843308fa 0x1c15a8001001a 0x233400985cd0b7a 0x1ecc0d140138096) (w 0x10cc00088a90e3e 0x16600382b5001a 0x20f447d871f0345 0x12c02c80131062)) (q (w 0xad400684330002 0x217c0004013800e 0x22a43d9885e8097 0x16600380350002) (w 0x23bc670853107e9 0x762030c04b0f56 0x1d4c3c38b6d0e0e 0x8c3a783b90f56))))) (q (q (q (q (w 0x2cfc38640658176 0x1e0442380890e26 0x225400b890b175a 0x1d4c41988a1111e) (w 0x15ec41b8b6b0f56 0x233433e88d11a7e 0x11f436b868b0d3a 0x4341800d0866)) (q (w 0x1c00e88ad056a 0x23340328012802f 0x10cc23e80030012 0xad40008683001a) (w 0x20e40764013800e 0x19f402587ab0f62 0x23342b880350002 0x5c317801300b2))) (q (q (w 0x744568007056a 0x4c01a8061001a 0x233415a80170c5e 0x1c23e80010dae) (w 0x3400e88ad0866 0x31dc52c82aa8027 0x15ec3c0882f167e 0x23ec34e88d11a7e)) (q (w 0x217444b87f7108e 0x233433e88951012 0x11f436b81210d06 0x226441c8007056a) (w 0x7445684330002 0x5e006889b111e 0x2efc29783eb06c1 0x241c0018049005a)))) (q (q (q (w 0x2254404885d128e 0x1c15a81210d06 0x223c21988991072 0x19f436b86a31136) (w 0x11f4000868b119a 0x2962024c62f001a 0xb417a8b630312 0xc02484ef0ef2)) (q (w 0x217438f88fb120e 0x48434188951012 0x226441c8007056a 0x1a8c44d888f0866) (w 0x1a2c466867d0dae 0x18bc006847d0002 0xb401a804a805b 0x7445682b5002e))) (q (q (w 0x1a8c44788fb000e 0x233433e86d70026 0x3423e80010d16 0x392003c01d0492) (w 0x12fc3d340138012 0x21743978c771632 0x2014418884308d2 0x23342bd867d0f0a)) (q (w 0xbbc09f82b5103a 0x1a0c00684330d2e 0x1ffc1be40178002 0x254468401d8012) (w 0x2102016c6d30db6 0xad4402880f0e3e 0x5c0c488ca806b 0x2e7440e803f0ea2)))))))) (q (q (q (q (q (q (q (w 0x153446384330d2e 0x51c046847f0cfa 0xad451a88c30002 0x341f28007003e) (w 0x4e00e8013119a 0x2400982c711a1 0x23540008003117e 0x2446a802d000e)) (q (w 0xe00680070002 0xcfc16187bb06b5 0x278c0d4841c800f 0x1dac42f8b6f0bc6) (w 0x226c47d87b5128e 0x12141678a75111e 0x51c46686790dae 0x116c15a800d003a))) (q (q (w 0x4e000800901ca 0x1b6c07282b51671 0x166c0068003004a 0x26c4163845b037e) (w 0x1da00bc0090002 0x28640678a01067e 0x5c3a887dd1062 0x2c1c46184370046)) (q (w 0xad400e81470f96 0x9436d80e508b6 0x344d880090006 0x2f3446340178002) (w 0x9436d8017003f 0xc006801311aa 0x39400089b108b6 0x277c53a40138012)))) (q (q (q (w 0x233433c86d709da 0x116c15a801d001a 0x5e00480e50002 0x235401286db1739) (w 0x116c15a8013002e 0xc006800901ca 0xc46280011362 0x35d2001c5290003)) (q (w 0x2600084e315da 0x445a8c4713cd 0x158c02781ba801b 0x42c1861d03fa) (w 0x54441382728027 0x5e1a3888b0faa 0x2941c984550601 0x160c42f89c7034e))) (q (q (w 0x168423d401d8002 0x743d688a30bc6 0x2dbc15e81f303da 0x234444086d70d16) (w 0x178a00ec00105de 0x1eb4450885f1416 0x223400e87b90f6e 0x20c40118a2716da)) (q (w 0x2ce446187510f0a 0xf2c5e688c70012 0x2e446885831102 0x436b82b5000a) (w 0x11c4240832c803b 0xedc51385ab0832 0x2430088c30046 0x2f3417788c71602))))) (q (q (q (q (w 0x742e5825f0796 0x1405c83e50dae 0xc341868b080e 0x2a41b340098002) (w 0x236c08388c701be 0xad400484a10ba6 0x2004c4070ec6 0x1c420c401d8b92)) (q (w 0x1b8451383b70b56 0x230c12f85cb000a 0x4b428b40258002 0x1bcc0858107074a) (w 0x8c01284a10ba6 0x23441e5801d1186 0x1d8c20380090026 0x2242004c1bf0172))) (q (q (w 0xedc19e82cf0bae 0x2e4513888111a2 0x1704475402d8002 0x278c446897f0d4a) (w 0x1e14418888f097e 0xbbc59c89650eca 0xb5c01288d10b06 0x230c0118a27005a)) (q (w 0xad400280b914ee 0x12140a386830d16 0x401e88c70dae 0x1244289403f8142) (w 0x12600088e11a62 0xcf402e82ff0805 0x230c345804905ae 0xfc050800104ce)))) (q (q (q (w 0x172c674403f8012 0x21ac01688c28097 0xb600086e10342 0x172c67485c91185) (w 0xb6000802d05ae 0x412024c0a10091 0x100c2a284fd00be 0x4024833d1a62)) (q (w 0x1bcc0508001034a 0x6fc00988d1005a 0x1fc0068009007e 0x26c5d8400991aa) (w 0x4e5d88000801b 0x4004800d1159 0x362c980008013 0x2016c3350001))) (q (q (w 0x1644000403f8336 0x13e1cb80008093 0x202cce150001 0x1514000405f8a8e) (w 0x1962a0800080c3 0x2033c33d0001 0xc19540718bda 0x1ee19c800080ef)) (q (w 0x203ec58f0001 0x150c000407f834a 0x20e2ed80008103 0x2042cb450001) (w 0x1fbc000408b8972 0x2560ce80008123 0x204dccd50001 0x15cc000409d9a16)))))) (q (q (q (q (q (w 0x29e6498000814b 0x2055c8770001 0x73400040ad832e 0x2de12c8000816b) (w 0x205dc2710001 0x220c00040bd856e 0x31e2c18000818b 0x2064c8b10001)) (q (w 0x220400040d38b0a 0x36639c800081af 0x2074c8cf0001 0x257400040eb988e) (w 0x3c63c8800081db 0x2079c7c90001 0x137400040f5940a 0x3e627b800081ef))) (q (q (w 0x207dc4fb0001 0x77400040fd9486 0x406600800081ff 0x2082cd090001) (w 0x23e40004107921e 0x44e00181908223 0x208ac5a30001 0xcec00041178bae)) (q (w 0x46e47080008233 0x208fc5130001 0x17bc00041218dea 0x49655880008247) (w 0x2093c2ad0001 0xc385412994ee 0x1600280008007 0x2098c4b70001)))) (q (q (q (w 0x30c00041339566 0x4e611e80008187 0x2342000c5490001 0x48c08d40498092) (w 0x2744f68084827f 0x2403f80a100ce 0x27637681208013 0x1aa050c18500c1)) (q (w 0x9ea090c85b01a6 0x4411240838106 0x88c13a82008287 0x1841c58011044a) (w 0xde06980368023 0x352074c03f01d1 0xa422682790162 0x2bd400e809701e6))) (q (q (w 0x2407a81b91b7a 0x25604a87048053 0x54009409781d6 0x1d411140b1824e) (w 0x49c08a80fd002a 0x35c0048123033e 0x22544048d2c80eb 0x22b43538433011a)) (q (w 0x16d418f8691059e 0x3a41fe80810052 0x11f40df80eb007e 0x2446288d50cf6) (w 0x35c01b80f68053 0x217c5d68a66806f 0x226447d8839138e 0x1f7206ac2b5111e))))) (q (q (q (q (w 0x3ce18f835f02fe 0x1b5c06a8b6b022e 0x8c15a84330d16 0x230c22983b70afe) (w 0x2fc46888c7006e 0x23143e580e501ae 0x172c30740378012 0x1fc06c40bf9456)) (q (w 0x230c05f88d1018e 0x231433d847d003a 0xdc34586d70012 0xde01488d5116a) (w 0x200c5078bad0e5d 0xf6c08688fb106a 0x1f343ee87e10cde 0xc7c112835f175e))) (q (q (w 0x16d42dc811701fa 0x19ec23e8b6b16d2 0x1b8415a8433033e 0x1a441db857f0046) (w 0x5ec1ec809e81ab 0x75c2b38113002e 0x2eb418f8c77022e 0x2db43838a0106be)) (q (w 0x1e3c3f087f71072 0x225444b88990e3e 0xedc34880d51136 0x7446180230afe) (w 0x10cc15a88d10dc2 0x231433d80e501ae 0x49200bc8b50012 0xd2c05a86c909b6)))) (q (q (q (w 0x187406386f10ac2 0x1b8434880be81ab 0x7446180d511a2 0xa445a8037002e) (w 0x231446a867b08fa 0x242441040178012 0x37f437282db0126 0x9c0728097116a)) (q (w 0x231446a8017117e 0x32400f40178012 0x22b412e88d10db6 0x5c04b88b50222) (w 0x3cc030401f9362 0x19040bf886e8053 0x231c03f80290b6a 0xedc2bf8023174a))) (q (q (w 0x97c00f88c308a6 0x22b445a8433056a 0x1b6c08880970162 0x23144d8825d11a2) (w 0x36d200fc0170012 0xa637686af020a 0x185423680c110d9 0x234c4e085bb14de)) (q (w 0x23ec3da87f715a2 0xb1418587c10f8e 0x230c218857f05b6 0x1d413486e7003a) (w 0x22d401488bf1bfa 0x231400088d1012e 0xa600f80170012 0x15fc35e887b0c75))))))) (q (q (q (q (q (q (w 0x17f400e88c3076e 0x1194219808d0d92 0x1abc45685b5010a 0x444468825f0d5a) (w 0x231412e809d0dda 0x1fc446840378012 0x7446180010862 0x1d40a682d104b6)) (q (w 0x22d401b88bf1bfa 0x7c014847f012e 0x600488c5002e 0x5e30e836303cd) (w 0xf34578804f0cc1 0xbdc41d401f8df6 0x180427c80450d72 0xa634583830b72))) (q (q (w 0x10c3e6812f029d 0xde2e986f309b2 0x10e2e986f30a2a 0x247a022c12f01dd) (w 0x5c1e680bb01f6 0x5e30e80c706c6 0x4e401880450bed 0xea400b86f300d2)) (q (w 0x3a4075803f0102 0xe2c00a8106808b 0x14540398aa301ba 0x11041d086b70a32) (w 0x1ce00b800906ae 0x4c2038c07108f1 0x1ae311806b0486 0x100428a84ad0d91)))) (q (q (q (w 0x1aa03acafd0926 0x2bf404181210abe 0x10d40318a8880d7 0x1e04014804c80c7) (w 0xc843a988711142 0x250c2ee8ce1111e 0x1a2c33d86830d3e 0x10d4046848b056a)) (q (w 0xe32014c57f0daa 0x2b5c1e6808b01f6 0x2d2026c00111a2 0x20e46880c7024a) (w 0x21d40668b471b1d 0x202c3c0871f0fc6 0xad41fa8805101e 0x15fc04684350046))) (q (q (w 0x2da427c88028117 0xd1448388a30fa6 0x292c0b787ab0f5a 0x231436a80c9118e) (w 0x235434586830012 0x25c45a88ad056a 0x1252049c35105de 0x1eac29d88ef008e)) (q (w 0x231c5da8a4b0976 0x24c46880c9079a 0x24462800108aa 0x22b415a88d51362) (w 0x34c1778097116a 0x231c2638bb4813b 0x27402680930192 0xad44d88009118a))))) (q (q (q (q (w 0xbbc04b88b5115a 0xc646358562809b 0x174c4c686550c8e 0xe44d88ad7012e) (w 0x13400480c7016a 0x18a049c00111a2 0x108450d81cb067e 0x1d4c3ef80a31136)) (q (w 0xa5c35384d10f56 0x23446b805d0d76 0xf2c2da80930916 0x23440638059016a) (w 0x2354345867b0002 0x10d404b88b5056a 0x2314456804d1186 0x67c00840598012))) (q (q (w 0x18044a38b1a8023 0x223c1d883bb0aca 0x1d5452786bf17ae 0x1a2c1e585cb04be) (w 0x15fc46a86d505de 0x1ffc359810a80bb 0x174c000849500c7 0x16402e89b10002)) (q (w 0xad402688c308aa 0x19ec04b88b5115a 0x24e00488c511aa 0x24c00885b50051) (w 0x422a805900ba 0x231446a867b1362 0x22d445682b50012 0x4602688c3012e)))) (q (q (q (w 0x15a2014c5d300c5 0x40c2d880df000e 0xa42528015071a 0x88c18f81e90486) (w 0x67c08f80fd00c2 0x10d401188d50d16 0x15fc00488c5115a 0x25c45a80110106)) (q (w 0x42e9804d1186 0x117c35f40079362 0xf2c2e5805d13f2 0xa646a86d505de) (w 0x184245831f0115 0xa40cf811f000e 0x13446180110106 0x235433d88ad056a))) (q (q (w 0x25c45a8009118a 0x466f48012800f 0x4e2d481f30005 0x109c1978b6f07ee) (w 0x231c3da880907b2 0x1a9c381888f112a 0x31c05a85b50072 0x19ec34188d115ae)) (q (w 0xf2c00081750d16 0x7446182ef0f96 0x26c400380110916 0xa600488c511aa) (w 0x136304894704d9 0x2f5c526888f01c2 0x172c12f87550d7e 0x115401486d50afe)))))) (q (q (q (q (q (w 0x25c45a867b0d06 0x230c17787cb0796 0x1c008848b003a 0xa600488c511aa) (w 0x223c07080e70099 0x1d5435f8bd7149a 0x1b542bf85cb04be 0x4424580290106)) (q (w 0xf2c177801d1186 0x25c45a80070f96 0x2446288d50cf6 0x21435640078d06) (w 0x13637c845d0053 0x1e00089b1000e 0x188c09783c90719 0xf0c077838c80b3))) (q (q (w 0x1bcc02d8611025e 0x145a02dc0070002 0x1bcc36486cd00b2 0xb7a02cc0070002) (w 0x17637984010a56 0x145c09780790ba1 0x1bcc20084950d9a 0x174c02c40638ba6)) (q (w 0x1e6000800700c6 0x146c1d2812d0211 0x2403c8357089e 0x1c2e986f3002e) (w 0x179c07740798002 0x1e4252838d0242 0x1143798063003a 0x87200ec001000e)))) (q (q (q (w 0x80409c80410f9a 0x231c06d84210aba 0x4bc05982cf0302 0x1fc31382d905f6) (w 0xe2c20086c90d9a 0x5c00488c5070e 0x22b415a86f311aa 0x40038045116a)) (q (w 0x189c3674041803a 0x1e60bb8a2d025e 0x1c00086f300b2 0x231c4ab80468107) (w 0x312045c4bb06ae 0x20c049caa30756 0x22b400e808b0082 0x24462800711aa))) (q (q (w 0x22c02c40838002 0x244628001000e 0x1e63798078812f 0x67c12f86bb1365) (w 0xe9c08b8061030a 0x1e404b8aa30756 0x22c04188c3086a 0xad400e808d0082)) (q (w 0x234400488c5115a 0x11445a88d5002e 0x21a00ec001000e 0x1cc03088c7063e) (w 0x1742fb807f1186 0x1bcc33d83870716 0x1f2c2e583cb02ea 0x4003801711a2))))) (q (q (q (q (w 0x2446280110916 0x10646a801d0d22 0x44004809300b5 0x75202dc041003a) (w 0x15a400181a7030e 0xd5431d85fd097a 0x16a461883f706a6 0xf6434484270276)) (q (w 0x12ec1ab88c70696 0x1e3c447881104be 0x1fdc44a88091136 0x19ec24586a7112e) (w 0x1a442e58009118a 0x5c46888c30afe 0x4a001c001000e 0x8441ec868903de))) (q (q (w 0x11040c283f7118e 0xe9c35b80610846 0xc02c8aa30756 0x1e7c404804100b6) (w 0x1a9c447889b112a 0x172c12f848b0d22 0x1f2c0ba80110796 0x1bcc02288b5003a)) (q (w 0x4003801711a2 0x2446288d50cf6 0x27ec62e8dfc8007 0x22fc01388ad01ca) (w 0x231446a867b0006 0x1c00b88d10012 0x1d401440038002 0xc0038afd12e6)))) (q (q (q (w 0x2b2428b40138002 0x1b24476862707ae 0x5c24984010d9a 0x1aa00bcafd00e2) (w 0x5c042838d01d2 0x22fc01388ad0026 0xc57e8071009a 0x2400088c5000e)) (q (w 0x1ec0cf805e8003 0x1e03d80908007 0x1b8446885b501e1 0x2342004c6a30d4e) (w 0x61407680611612 0x1034261820903a6 0x24334893300da 0x241c38d87f51002))) (q (q (w 0xaac3d587af0f62 0x6bc05483cb0d22 0x231c2ce8005056a 0xe3445683fd080e) (w 0x11b42558aed1ab2 0x4a42118687080a 0x40168763195a 0x1f40014009918a)) (q (w 0x260c4634003809e 0xdcc5b58c39111e 0x1acc00c811706d2 0x1b8400387ff00f6) (w 0x67c001869111a2 0x1a1c45682b5035e 0x1bc02940078002 0x16d4056401393ae))))))))) (q (q (q (q (q (q (q (w 0x1fc03d8080802f 0x1e3c39a401980fa 0x81c447889b05da 0x1a1c15a81af0eaa) (w 0x1b84000857504be 0x11f4003801911a2 0x235445683fd0cf6 0x7a003c0110012)) (q (w 0x3364000400980fa 0xdbc1b580808033 0x174c01b80430a2e 0x1d8c6c8401d8de6) (w 0x200fc4450942 0x201c3d54027922e 0x10a408f82ab00c2 0x11b424a80a907b2))) (q (q (w 0x9c0af801d118e 0x19ec0cf800911a2 0xad4343801f118a 0x7600083fd035e) (w 0x146c28b843f005d 0x2b2014c3cd15c6 0x1ec440080290072 0x7c46285d3128a)) (q (w 0xa6000807d07fa 0x944543854b1059 0x1e8438d88010112 0x1ebc3d8875d0632) (w 0xb6417682eb0f56 0x2a41ec81810556 0x1a440af88c9118e 0x174c57183cb0052)))) (q (q (q (w 0x1a1c00f88c50cf6 0x741fe81af056a 0x400388d5115a 0x436a876e8053) (w 0x1d74044882c805f 0x60415582ed05d6 0x231c05486290796 0x97c2ba802f02be)) (q (w 0x6bc00e802911a2 0xff433d8687056a 0x7c46288d5115a 0x1e0088001000e) (w 0xcda00ec03f01fd 0x1f3c03b401f8876 0x16945d483910066 0x22843da876b0122))) (q (q (w 0x223c44d831f1066 0x2f2c4a6853708e6 0x19ec0a38485170e 0x1a44167808d0866) (w 0x3e4061838c8053 0x1b5c468812f011e 0x231401486d30dc2 0x3401f8031115a)) (q (w 0x7c204800706a2 0x2c342f2877a8053 0x241c67088a30e86 0x2144429871f11de) (w 0x10cc33d848510b2 0x2f9a018c68b011a 0xc40d58555006a 0x51c0a085750c0a))))) (q (q (q (q (w 0x19ec0d782b50d0e 0xc6000808d0866 0xb5c23987ab09d9 0xad401888d10006) (w 0x4003808d0866 0x15c2ff85548063 0x11cc44c867510a2 0x12141678b8714a6)) (q (w 0x15d4000808d0866 0xce000800311a2 0xd0c29282370ab5 0x1f543868a9b0e66) (w 0x47441388251052 0x13bc06587431232 0x21443a988331a8e 0xb5c23985370f56))) (q (q (w 0x10241a880310066 0x6bc15a8687028e 0x1c462808d0866 0x15409b40318002) (w 0xb5c16c812f13fa 0x137c36640338002 0x23c092826f0026 0x234403e80030066)) (q (w 0xc436986e10dae 0x231445a82b50cf6 0x1c00f8029115a 0x16d4032400391aa) (w 0x231c16786910d42 0xfc00e88ad118a 0x4e0018007001a 0x2bca00ecbfd14e9)))) (q (q (q (w 0x23741ca859f0c62 0x1a944998d291326 0x241c3fa87591072 0xaac3d587af0f62) (w 0x12141a882cf003a 0xad42168147000a 0x1600080a9035e 0x13d409784bb0d99)) (q (w 0x6c14d83ad07a2 0x1ec43ac8839019e 0x1b84468807d0556 0x2a401e80050da6) (w 0xb424282b5035e 0x231c000842d028e 0x237c00388ad116a 0x1600080130006))) (q (q (w 0x231445a8925118d 0x1c0098005115a 0x1d22001c8d50006 0xaf407180af0e12) (w 0x1ed42a88cc902ae 0x2ab4177888f11f6 0x1a4433d84850dae 0xa002c001035e)) (q (w 0x4e01580038222 0x7600183cd0135 0x19840958a2f0249 0xf3421f89bf13ae) (w 0x5c45d401f80fa 0x2403e82d7003e 0xc00388d115ae 0x252004c013118a)))))) (q (q (q (q (q (w 0x9c45a4017801a 0x143c0004027802e 0x5c47f80268053 0xaaa004c8ad0012) (w 0xad400081af0152 0x11c45a880511f6 0x237c1a788c7003a 0x231445688d1003e)) (q (w 0x4c00180090de6 0x57a00ec001000e 0x4d2004c0090006 0xf643508abd0b96) (w 0x1a4400488c70852 0x23400e862f059e 0x4c462848b115a 0x11945514009800e))) (q (q (w 0xf3403e8a8d03fe 0xc4b980071376 0x4c00f834e8027 0x400188d115ae) (w 0x360068a64803b 0x145435b805d1545 0x5d44b9800706ae 0xa200fc0030de6)) (q (w 0x1f2c462801d0cf6 0x3200ec009044e 0x364b98a9f153a 0x2400e800300b9) (w 0x104c0518cb8804f 0x2a8c2a785150976 0x25cc1d683c30c76 0x225c3fb888f1022)))) (q (q (q (w 0x3445a825f0aea 0x1a4435388951012 0x231c1ec85cb05ae 0x231433d80070916) (w 0x234446f81750de6 0x89c00f834f0026 0xc004801d0132 0x2840ea40298002)) (q (w 0xddc551801b0756 0x25cc01380290c22 0x97c2ba889b0f1e 0x202400688b5035e) (w 0x1a9c44a83d9013e 0x2314245867b0d22 0x23442e5800705ae 0x231c04c834f0026))) (q (q (w 0x240ba8227003e 0x4001801d0de6 0xff2001c8d500f6 0x408088d1136a) (w 0x5c4da88b4800f 0x4001810111a2 0xc08088d10db6 0x41401d80848013)) (q (w 0x2437686ad0d5e 0x40018101115a 0xea001c003009a 0xa004c0010716) (w 0x129428b40038222 0x4e0a18060801b 0x143200bc0031185 0x2bc4009401b80fe))))) (q (q (q (q (w 0x760cf8013809e 0x2dbc178894f1325 0x1eb43db88391146 0x259416b87ab0f62) (w 0x1b5c345848505de 0x7e00081470cfe 0x12ec00f8d4d1991 0x69c45982ef12ca)) (q (w 0x19fc001834d014e 0x121436b868b0d3a 0x22b40008147144e 0x5c468801d116a) (w 0x30e4463401f8036 0xd3422d802788a6 0x5c00f88570006 0x234200fc1110002))) (q (q (w 0x162a009c19f0026 0x1edc38d8b6f040a 0xbbc3d587af0da2 0xad40d783cb128a) (w 0x15dc12740298002 0xa4456402b8002 0x5c00f869d0026 0x16d40c784168027)) (q (w 0xc0cf859900ca 0x22b2016c0010c5e 0x6fc009802d005e 0x392009c017003e) (w 0xb5c2d5402d936a 0x460088012805f 0x6bc260842b14c1 0x29446340318002)))) (q (q (q (w 0xcc00288c48067 0xb5c05c86d70062 0x7c00880130f96 0x4cc05e4005802e) (w 0x234445a80490516 0x241c5c381548023 0x4436a80191142 0x2bc44be401187fa)) (q (w 0x2b5c468804f033e 0xc46188ad0052 0x1600880050d3a 0x12009c12500c1) (w 0xbbc3bf40058222 0x1436a802d0002 0x2342002c0010022 0x4600288d50202))) (q (q (w 0x16d414e801500c1 0x6445287f7189e 0x5c01f80110db6 0x235200ac001116a) (w 0x1400a8019809a 0x97c2ec8c1e802b 0xad445c88c5027e 0x6bc30288ad000e)) (q (w 0x5c46a80010db6 0x4400280150032 0x1c7406740058222 0x1ebc3d8871b0eb2) (w 0x295a003c0010046 0x552008c6f302c6 0x22b446888c3174e 0x5600280030de2))))))) (q (q (q (q (q (w 0xa2c1ea86210379 0x12c4688049014e 0x5403488ad1186 0xc45a801b059e) (w 0x9200ac001000a 0x1a7420387630796 0x22b400188c30046 0x2dc08c838c8033)) (q (w 0x108438e84db033e 0x287c41e80a30f1e 0x8c15a834d1326 0x230c31a88c7000a) (w 0x4a00dc0010006 0x1d8c702806715da 0x5400c88d100fe 0x66027811a8027))) (q (q (w 0x15443b380210279 0x2f243c287870f1a 0x640038a0f13fa 0x1a1c00a82b5090a) (w 0x51c00188c3086e 0x23440008013115a 0x289c2cc801a8033 0x540df800301ca)) (q (w 0xedc370862f0026 0xbc0008019002e 0x15d43708017076e 0x5400984850032) (w 0x18d401340138002 0x54001834d115a 0x4e00080170026 0x1ab435780090109)))) (q (q (q (w 0x1400788d50202 0xe3a007c0130013 0x1c0f981ed021e 0x1541e9816d08ea) (w 0x81c15382bb057a 0x6bc34382d9025e 0x10d433d82b51c12 0xd5c1e582350d22)) (q (w 0x7401587b70d3a 0x18d44638051118a 0xff400286f3069a 0x1e00080031186) (w 0x1b3c1c6864b0019 0x8d4003808f0632 0x231c1ab85d30de6 0xc46183fd0c6a))) (q (q (w 0x2aa003c001000a 0x23aa006c19f00c6 0x23ec2a8835d1a8e 0x11d424387850f12) (w 0x97c48386a70b16 0x341e5802b0b96 0x1a4400388d10b32 0x231c02888c50cf6)) (q (w 0x22b446182b50c6a 0x1a743438003069a 0x6bc00286f301a2 0x1e000800f07fa) (w 0x23421a8d4d1829 0x231c0288357118a 0x6bc15a80230c6a 0x3c008400d916a))))) (q (w 0x22b4461800d000a 0x3c3438003069a 0x240008007000a 0x22b400588bf0222) (w 0x222 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h60 h89 h90 h92 h94 h122 h124
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1270 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have u27 := (R (R (R Z4047 u60 60) u91 91) u124 124)
  have u29 := (R (R (R Z4062 u60 60) u93 93) u124 124)
  have u66 := (R (R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81) u97 97)
  have u2 := (R u66 Z35 66)
  have good : Claims4 f s2478605 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3701,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R (R Z1075 u69 69) u81 81) u93 93),(R (R Z2166 u105 105) u122 122),Z2808⟩,⟨⟨(R u1 Z405 1),Z3837,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1221,Z2343,(R u57 Z3011 57)⟩,⟨Z678,(R (R Z1602 u91 91) u93 93),Z2465,(R Z3315 u124 124)⟩,⟨(R u1 Z830 1),(R u37 Z1876 37),(R Z2668 u60 60),Z3505⟩⟩,⟨⟨⟨Z160,Z3746,Z160,Z160⟩,(R Z1126 u94 94),(R (R Z2222 u105 105) u123 123),Z2841⟩,⟨⟨(R u90 (R u66 Z486 66) 90),Z3882,(R u90 (R u66 Z486 66) 90),(R u90 (R u66 Z486 66) 90)⟩,(R u27 Z1349 27),Z2368,Z3180⟩,⟨Z728,Z1723,(R u57 Z2497 57),Z3351⟩,⟨(R u90 Z908 90),(R u101 Z1933 101),(R u37 Z2710 37),Z3536⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3774,(R u66 Z285 66),(R u66 Z285 66)⟩,(R u71 Z1165 71),Z2256,Z2885⟩,⟨⟨Z552,Z4077,Z552,Z552⟩,(R u29 (R Z1472 u25 25) 29),Z2388,Z3236⟩,⟨Z768,Z1773,(R (R Z2589 u113 113) u122 122),Z3401⟩,⟨Z974,(R Z2034 u39 39),Z2762,Z3614⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3809,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1196,(R u37 Z2294 37),Z2911⟩,⟨(R u29 Z602 29),(R u27 Z1558 27),(R Z2430 u103 103),Z3278⟩,⟨Z790,Z1845,(R (R Z2641 u113 113) u123 123),Z3446⟩,⟨Z1019,(R u57 Z2080 57),Z2790,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3710,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,Z1083,Z2170,Z2815⟩,⟨⟨Z444,Z3861,Z444,Z444⟩,Z1225,Z2347,(R u57 (R u27 Z3015 27) 57)⟩,⟨(R Z702 u94 94),Z1627,Z2474,Z3319⟩,⟨Z868,(R u101 Z1892 101),Z2679,Z3510⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3754,(R u66 Z181 66),(R u66 Z181 66)⟩,(R u7 Z1132 7),Z2227,(R Z2855 u103 103)⟩,⟨⟨(R u27 Z503 27),Z3886,(R u27 Z503 27),(R u27 Z503 27)⟩,(R u27 (R Z1364 u25 25) 27),Z2372,Z3184⟩,⟨(R u71 Z742 71),(R (R Z1734 u2 2) u33 33),Z2541,Z3372⟩,⟨(R u27 Z919 27),(R u101 Z1937 101),(R u37 Z2719 37),Z3572⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3780,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1172 71),Z2264,Z2889⟩,⟨⟨Z568,(R (R Z4150 u60 60) u124 124),Z568,Z568⟩,(R u29 Z1504 29),Z2401,(R (R Z3258 u123 123) u125 125)⟩,⟨Z772,Z1799,Z2594,Z3424⟩,⟨Z982,Z2052,Z2767,Z3618⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3823,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1200,(R u101 Z2317 101),(R u57 Z2917 57)⟩,⟨(R u29 Z611 29),Z1563,Z2436,Z3292⟩,⟨Z797,Z1854,(R (R Z2646 u113 113) u123 123),Z3456⟩,⟨Z1023,Z2124,Z2794,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3716,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,Z1098,Z2195,(R Z2829 u39 39)⟩,⟨⟨(R u66 Z477 66),Z3874,(R u66 Z477 66),(R u66 Z477 66)⟩,Z1229,Z2356,(R u57 (R u29 Z3112 29) 57)⟩,⟨(R u7 Z710 7),Z1631,Z2482,Z3324⟩,⟨(R (R Z889 u2 2) u26 26),(R u37 Z1906 37),Z2686,Z3521⟩⟩,⟨⟨⟨Z186,Z3758,Z186,Z186⟩,(R u7 Z1145 7),Z2234,Z2862⟩,⟨⟨Z526,Z3973,Z526,Z526⟩,(R u27 Z1399 27),Z2377,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨(R u71 Z749 71),Z1750,Z2553,Z3385⟩,⟨(R u27 Z928 27),Z2023,(R u101 Z2742 101),Z3578⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3786,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1182,(R Z2274 u124 124),Z2898⟩,⟨⟨Z572,(R (R Z4162 u60 60) u124 124),Z572,Z572⟩,Z1514,Z2409,(R (R Z3263 u123 123) u125 125)⟩,⟨Z776,Z1818,Z2613,Z3432⟩,⟨Z991,Z2056,Z2772,Z3635⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3827,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1205,Z2332,(R u57 Z2923 57)⟩,⟨Z652,(R u29 Z1568 29),Z2450,Z3299⟩,⟨Z801,Z1862,Z2651,Z3472⟩,⟨Z1030,Z2135,Z2798,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z3722,(R u66 Z87 66),(R u66 Z87 66)⟩,Z1102,(R Z2218 u105 105),Z2834⟩,⟨⟨(R u66 Z481 66),Z3878,(R u66 Z481 66),(R u66 Z481 66)⟩,Z1234,Z2362,(R u57 (R u29 Z3123 29) 57)⟩,⟨(R u7 Z720 7),(R Z1656 u94 94),Z2486,Z3333⟩,⟨(R u90 (R u66 Z904 66) 90),(R u37 Z1910 37),(R Z2698 u124 124),Z3528⟩⟩,⟨⟨⟨Z263,Z3762,Z263,Z263⟩,Z1151,Z2250,Z2881⟩,⟨⟨Z546,Z4005,Z546,Z546⟩,(R u29 Z1449 29),Z2381,Z3232⟩,⟨Z759,(R u66 Z1754 66),Z2565,Z3392⟩,⟨Z950,Z2029,Z2755,Z3593⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3792,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1191,(R u37 Z2281 37),Z2907⟩,⟨(R Z596 u92 92),Z1553,Z2418,Z3268⟩,⟨Z782,Z1839,Z2619,Z3437⟩,⟨Z995,(R u57 Z2067 57),Z2783,Z3649⟩⟩,⟨⟨⟨(R u71 Z370 71),Z3831,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1213,Z2339,(R u57 Z2951 57)⟩,⟨Z665,Z1588,Z2460,Z3306⟩,⟨Z806,Z1867,Z2659,Z3488⟩,⟨(R Z1046 u5 5),Z2141,Z2804,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),Z3703,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33)⟩,Z1076,(R (R Z2167 u105 105) u122 122),Z2810⟩,⟨⟨(R Z410 u25 25),Z3840,(R Z410 u25 25),(R Z410 u25 25)⟩,Z1222,Z2344,(R u57 (R u27 Z3012 27) 57)⟩,⟨(R Z699 u94 94),(R (R Z1605 u91 91) u93 93),Z2470,(R Z3316 u124 124)⟩,⟨(R Z833 u25 25),(R u37 Z1885 37),Z2674,Z3506⟩⟩,⟨⟨⟨Z161,Z3750,Z161,Z161⟩,(R Z1127 u94 94),Z2223,Z2843⟩,⟨⟨Z493,Z3883,Z493,Z493⟩,(R u27 Z1358 27),Z2369,Z3181⟩,⟨(R u71 Z736 71),Z1724,(R u57 Z2499 57),Z3352⟩,⟨(R u66 Z909 66),(R u101 Z1934 101),(R u37 Z2712 37),Z3540⟩⟩,⟨⟨⟨Z287,Z3775,Z287,Z287⟩,(R u71 Z1167 71),Z2258,Z2886⟩,⟨⟨Z553,(R (R Z4111 u60 60) u124 124),Z553,Z553⟩,(R u29 (R Z1473 u25 25) 29),Z2389,Z3237⟩,⟨Z769,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z2591 u113 113) u122 122),Z3403⟩,⟨Z977,Z2048,Z2764,Z3615⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3820,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1197,Z2299,(R u57 Z2914 57)⟩,⟨(R u29 Z605 29),(R u27 Z1559 27),(R Z2432 u103 103),Z3279⟩,⟨Z791,Z1849,(R (R Z2642 u113 113) u123 123),Z3449⟩,⟨(R Z1020 u92 92),(R Z2086 u33 33),Z2791,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3712,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,Z1094,Z2191,Z2817⟩,⟨⟨Z447,Z3866,Z447,Z447⟩,Z1226,Z2348,(R u57 Z3106 57)⟩,⟨(R Z704 u94 94),Z1628,Z2476,Z3321⟩,⟨Z871,(R u101 Z1901 101),Z2680,Z3512⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3755,(R u66 Z182 66),(R u66 Z182 66)⟩,(R u7 Z1135 7),Z2228,(R Z2856 u103 103)⟩,⟨⟨(R u27 Z509 27),Z3940,(R u27 Z509 27),(R u27 Z509 27)⟩,(R u27 (R Z1365 u25 25) 27),Z2373,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u71 Z745 71),(R (R Z1735 u2 2) u33 33),Z2544,Z3380⟩,⟨Z921,(R u101 Z1939 101),Z2722,Z3574⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3782,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u71 Z1174 71),Z2267,Z2895⟩,⟨⟨Z569,Z4152,Z569,Z569⟩,(R u29 Z1508 29),(R Z2404 u39 39),(R (R Z3259 u123 123) u125 125)⟩,⟨Z773,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2597,Z3425⟩,⟨Z985,Z2053,Z2768,Z3619⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3824,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1201,(R (R Z2325 u105 105) u125 125),(R u57 Z2919 57)⟩,⟨(R u29 Z615 29),(R u29 (R u27 Z1564 27) 29),Z2437,Z3293⟩,⟨Z798,Z1855,Z2647,Z3458⟩,⟨Z1024,Z2126,Z2795,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3718,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,Z1099,Z2196,(R Z2830 u39 39)⟩,⟨⟨(R u90 Z478 90),Z3875,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1230,Z2358,(R u57 Z3116 57)⟩,⟨(R u7 Z713 7),Z1632,Z2483,Z3325⟩,⟨(R u90 Z901 90),(R u37 Z1907 37),Z2689,Z3524⟩⟩,⟨⟨⟨Z187,Z3759,Z187,Z187⟩,(R u7 Z1146 7),Z2236,Z2869⟩,⟨⟨(R (R (R Z540 u67 67) u73 73) u91 91),(R (R Z3977 u60 60) u124 124),(R (R (R Z540 u67 67) u73 73) u91 91),(R (R (R Z540 u67 67) u73 73) u91 91)⟩,(R u27 Z1400 27),Z2378,Z3211⟩,⟨(R u71 Z751 71),(R u66 Z1751 66),Z2562,Z3386⟩,⟨(R u27 Z932 27),Z2025,(R (R Z2748 u113 113) u125 125),Z3579⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3787,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1183,(R Z2275 u124 124),Z2900⟩,⟨⟨Z573,Z4163,Z573,Z573⟩,Z1515,Z2411,Z3264⟩,⟨Z777,Z1819,Z2615,Z3433⟩,⟨Z992,Z2057,Z2773,Z3644⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3828,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1206,Z2333,(R u57 Z2924 57)⟩,⟨Z653,(R u29 Z1569 29),Z2456,Z3300⟩,⟨Z802,Z1864,Z2653,Z3477⟩,⟨(R u29 Z1032 29),Z2138,Z2801,Z3670⟩⟩⟩,⟨⟨⟨⟨Z141,Z3724,Z141,Z141⟩,Z1121,(R (R Z2219 u105 105) u123 123),Z2836⟩,⟨⟨(R u90 Z482 90),Z3879,(R u90 Z482 90),(R u90 Z482 90)⟩,(R u90 (R u89 Z1322 89) 90),Z2365,(R u57 (R u29 Z3124 29) 57)⟩,⟨(R u7 Z722 7),(R Z1657 u92 92),Z2487,Z3335⟩,⟨(R u90 Z905 90),(R u37 Z1912 37),(R Z2699 u124 124),Z3530⟩⟩,⟨⟨⟨Z267,Z3763,Z267,Z267⟩,(R u71 Z1158 71),Z2251,Z2882⟩,⟨⟨Z547,(R (R Z4014 u60 60) u124 124),Z547,Z547⟩,(R u29 (R Z1469 u25 25) 29),Z2382,Z3233⟩,⟨Z761,Z1755,Z2566,Z3394⟩,⟨(R (R (R Z964 u67 67) u81 81) u91 91),Z2030,Z2757,Z3594⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3795,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1193,(R u37 Z2285 37),Z2908⟩,⟨(R Z597 u92 92),(R u29 (R u27 Z1554 27) 29),Z2420,Z3272⟩,⟨Z783,Z1842,Z2620,Z3439⟩,⟨Z996,(R u57 Z2070 57),Z2784,Z3651⟩⟩,⟨⟨⟨Z386,Z3832,Z386,Z386⟩,Z1215,Z2340,(R u57 Z2952 57)⟩,⟨Z670,Z1589,Z2461,Z3310⟩,⟨(R u1 Z821 1),Z1868,Z2660,Z3495⟩,⟨Z1053,Z2142,Z2805,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3707,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,Z1077,(R (R Z2168 u105 105) u122 122),Z2811⟩,⟨⟨Z440,Z3841,Z440,Z440⟩,Z1223,Z2345,(R u57 Z3013 57)⟩,⟨Z700,Z1606,Z2472,Z3317⟩,⟨Z864,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2676,Z3508⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3752,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,(R Z1128 u94 94),Z2224,Z2847⟩,⟨⟨(R u27 Z496 27),Z3884,(R u27 Z496 27),(R u27 Z496 27)⟩,(R u27 (R Z1362 u25 25) 27),Z2370,Z3182⟩,⟨(R u71 Z739 71),Z1726,(R u57 Z2503 57),Z3353⟩,⟨(R u90 (R u66 Z910 66) 90),(R u101 Z1935 101),(R u37 Z2714 37),Z3545⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3776,(R u66 Z290 66),(R u66 Z290 66)⟩,(R u71 Z1169 71),Z2260,Z2887⟩,⟨⟨Z558,(R (R Z4137 u60 60) u124 124),Z558,Z558⟩,(R u29 Z1502 29),Z2392,Z3245⟩,⟨Z770,(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R Z2592 u113 113) u122 122),Z3405⟩,⟨Z979,Z2049,Z2765,Z3616⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3821,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1198,(R u101 Z2304 101),(R u57 Z2915 57)⟩,⟨Z606,(R u27 Z1560 27),(R Z2434 u103 103),Z3280⟩,⟨Z794,Z1852,(R Z2643 u113 113),Z3451⟩,⟨(R Z1021 u92 92),Z2117,Z2792,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3713,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,Z1095,Z2193,Z2821⟩,⟨⟨Z453,Z3868,Z453,Z453⟩,Z1227,Z2349,(R u57 Z3110 57)⟩,⟨Z705,Z1629,Z2477,Z3322⟩,⟨Z877,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2683,Z3514⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3756,(R u66 Z183 66),(R u66 Z183 66)⟩,(R u7 Z1139 7),Z2230,(R Z2858 u103 103)⟩,⟨⟨(R u27 Z512 27),(R (R Z3957 u60 60) u124 124),(R u27 Z512 27),(R u27 Z512 27)⟩,(R u27 Z1366 27),Z2374,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨(R u71 Z746 71),(R (R Z1737 u2 2) u33 33),Z2547,Z3382⟩,⟨(R u27 Z922 27),Z2011,(R u101 Z2729 101),Z3575⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3783,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1175 71),(R Z2270 u124 124),Z2896⟩,⟨⟨Z570,(R (R Z4155 u60 60) u124 124),Z570,Z570⟩,(R u29 Z1509 29),(R Z2406 u39 39),(R (R Z3260 u123 123) u125 125)⟩,⟨Z774,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2601,Z3427⟩,⟨Z986,Z2054,Z2770,Z3620⟩⟩,⟨⟨⟨(R u71 Z364 71),Z3825,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1202,Z2329,(R u57 Z2920 57)⟩,⟨(R Z621 u5 5),(R u29 (R u27 Z1565 27) 29),Z2439,Z3294⟩,⟨Z799,Z1857,Z2648,Z3467⟩,⟨(R u29 Z1025 29),Z2128,Z2796,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3719,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,Z1100,Z2201,(R Z2832 u39 39)⟩,⟨⟨Z479,Z3876,Z479,Z479⟩,Z1231,Z2359,(R u57 Z3117 57)⟩,⟨(R u7 Z714 7),(R (R Z1654 u92 92) u94 94),Z2484,Z3327⟩,⟨(R u66 Z902 66),(R u37 Z1908 37),Z2692,Z3525⟩⟩,⟨⟨⟨Z247,Z3760,Z247,Z247⟩,(R u7 Z1148 7),Z2238,Z2875⟩,⟨⟨(R (R Z544 u67 67) u91 91),(R (R Z3996 u60 60) u124 124),(R (R Z544 u67 67) u91 91),(R (R Z544 u67 67) u91 91)⟩,(R u27 Z1402 27),Z2379,Z3225⟩,⟨Z754,Z1752,Z2563,Z3388⟩,⟨(R u27 Z935 27),Z2026,Z2753,Z3589⟩⟩,⟨⟨⟨Z334,Z3789,Z334,Z334⟩,Z1184,Z2276,Z2901⟩,⟨⟨(R Z593 u92 92),(R (R Z4165 u60 60) u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1516,Z2414,Z3266⟩,⟨Z778,Z1822,Z2616,Z3434⟩,⟨Z993,(R Z2059 u103 103),Z2780,Z3645⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3829,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1210,Z2335,(R u57 Z2926 57)⟩,⟨Z657,(R u27 Z1571 27),Z2457,Z3304⟩,⟨Z803,Z1865,Z2654,Z3479⟩,⟨(R u29 Z1034 29),Z2139,Z2802,Z3674⟩⟩⟩,⟨⟨⟨⟨Z158,Z3733,Z158,Z158⟩,(R Z1123 u94 94),(R (R Z2220 u105 105) u123 123),Z2837⟩,⟨⟨(R u90 (R u66 Z483 66) 90),Z3880,(R u90 (R u66 Z483 66) 90),(R u90 (R u66 Z483 66) 90)⟩,(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),Z2366,Z3158⟩,⟨(R u7 Z723 7),(R (R Z1658 u92 92) u94 94),(R u57 Z2490 57),Z3337⟩,⟨(R u66 Z906 66),(R u37 Z1913 37),Z2700,Z3531⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3764,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,(R u71 Z1161 71),Z2253,Z2883⟩,⟨⟨Z548,Z4015,Z548,Z548⟩,(R u29 (R Z1470 u25 25) 29),Z2383,Z3234⟩,⟨Z764,(R u66 Z1758 66),Z2567,Z3395⟩,⟨(R (R (R Z969 u67 67) u81 81) u91 91),Z2031,Z2758,Z3596⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3801,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1194,(R u37 Z2290 37),Z2909⟩,⟨(R Z598 u92 92),(R u29 Z1556 29),Z2424,Z3273⟩,⟨Z787,Z1843,Z2626,Z3443⟩,⟨(R Z1017 u92 92),(R u57 Z2074 57),Z2786,Z3652⟩⟩,⟨⟨⟨(R u1 Z398 1),Z3833,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1217,Z2341,(R u57 Z2954 57)⟩,⟨Z675,(R (R Z1600 u91 91) u93 93),Z2462,(R Z3311 u124 124)⟩,⟨(R u1 Z823 1),Z1869,Z2663,Z3501⟩,⟨(R (R (R Z1070 u69 69) u81 81) u93 93),Z2143,Z2806,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3708,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,Z1080,(R Z2169 u122 122),Z2813⟩,⟨⟨Z441,Z3854,Z441,Z441⟩,Z1224,Z2346,(R u57 (R u27 Z3014 27) 57)⟩,⟨(R Z701 u94 94),Z1616,Z2473,Z3318⟩,⟨Z865,(R u101 Z1891 101),Z2677,Z3509⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3753,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1129,Z2225,Z2850⟩,⟨⟨(R u27 Z499 27),Z3885,(R u27 Z499 27),(R u27 Z499 27)⟩,(R u27 (R Z1363 u25 25) 27),Z2371,Z3183⟩,⟨(R u71 Z740 71),Z1729,(R Z2511 u33 33),Z3359⟩,⟨Z917,(R u101 Z1936 101),(R u37 Z2716 37),Z3550⟩⟩,⟨⟨⟨Z293,Z3778,Z293,Z293⟩,(R u71 Z1171 71),Z2262,Z2888⟩,⟨⟨Z567,(R (R Z4144 u60 60) u124 124),Z567,Z567⟩,(R u29 Z1503 29),Z2394,Z3246⟩,⟨Z771,(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z2593 u122 122),Z3417⟩,⟨Z980,Z2051,Z2766,Z3617⟩⟩,⟨⟨⟨Z360,Z3822,Z360,Z360⟩,Z1199,(R u101 Z2311 101),(R u57 Z2916 57)⟩,⟨(R u29 Z609 29),Z1562,Z2435,Z3284⟩,⟨Z796,Z1853,(R (R Z2644 u113 113) u123 123),Z3452⟩,⟨(R Z1022 u92 92),Z2118,Z2793,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3715,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,Z1097,Z2194,Z2824⟩,⟨⟨(R (R Z461 u2 2) u26 26),Z3873,(R (R Z461 u2 2) u26 26),(R (R Z461 u2 2) u26 26)⟩,Z1228,Z2351,(R u57 Z3111 57)⟩,⟨(R u7 Z707 7),Z1630,Z2480,Z3323⟩,⟨(R (R Z885 u2 2) u26 26),Z1905,Z2685,Z3515⟩⟩,⟨⟨⟨Z185,Z3757,Z185,Z185⟩,(R u7 Z1141 7),Z2232,Z2859⟩,⟨⟨(R Z515 u3 3),Z3961,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u27 (R Z1367 u25 25) 27),Z2375,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨(R u71 Z748 71),Z1749,Z2551,Z3384⟩,⟨(R u27 Z926 27),Z2022,(R u101 Z2736 101),Z3577⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3784,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1177,(R Z2273 u124 124),Z2897⟩,⟨⟨Z571,(R (R Z4159 u60 60) u124 124),Z571,Z571⟩,(R u29 Z1510 29),(R Z2408 u39 39),(R Z3262 u123 123)⟩,⟨Z775,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2606,Z3430⟩,⟨Z988,Z2055,Z2771,Z3632⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3826,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1203,Z2330,(R u57 Z2921 57)⟩,⟨(R (R (R Z651 u69 69) u73 73) u93 93),(R u29 (R u27 Z1566 27) 29),Z2444,Z3298⟩,⟨Z800,Z1861,Z2650,Z3469⟩,⟨(R u29 Z1028 29),Z2130,Z2797,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3721,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,Z1101,(R (R Z2217 u105 105) u123 123),Z2833⟩,⟨⟨(R u90 (R u66 Z480 66) 90),Z3877,(R u90 (R u66 Z480 66) 90),(R u90 (R u66 Z480 66) 90)⟩,Z1233,Z2361,(R u57 (R u29 Z3118 29) 57)⟩,⟨(R u7 Z716 7),(R (R Z1655 u92 92) u94 94),Z2485,Z3328⟩,⟨Z903,(R u37 Z1909 37),(R Z2697 u124 124),Z3527⟩⟩,⟨⟨⟨Z261,Z3761,Z261,Z261⟩,(R u7 Z1149 7),Z2241,Z2880⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u91 91),Z4002,(R (R (R Z545 u67 67) u73 73) u91 91),(R (R (R Z545 u67 67) u73 73) u91 91)⟩,Z1411,Z2380,Z3231⟩,⟨Z758,(R u66 Z1753 66),Z2564,Z3390⟩,⟨(R Z940 u3 3),Z2028,Z2754,Z3591⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3791,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1187,(R u37 Z2278 37),Z2906⟩,⟨⟨(R Z595 u92 92),(R (R Z4166 u60 60) u124 124),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1520,Z2415,Z3267⟩,⟨Z780,Z1831,Z2618,Z3436⟩,⟨Z994,(R Z2060 u103 103),Z2781,Z3647⟩⟩,⟨⟨⟨(R u71 Z369 71),Z3830,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1212,Z2336,(R u57 (R Z2929 u25 25) 57)⟩,⟨Z663,(R u27 Z1572 27),Z2458,Z3305⟩,⟨Z804,Z1866,Z2657,Z3483⟩,⟨Z1036,Z2140,Z2803,Z3675⟩⟩⟩,⟨⟨⟨⟨Z159,Z3741,Z159,Z159⟩,(R Z1124 u94 94),(R Z2221 u123 123),Z2839⟩,⟨⟨(R u90 Z485 90),Z3881,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u27 Z1346 27),Z2367,Z3179⟩,⟨(R u7 Z725 7),Z1712,(R u57 Z2493 57),Z3339⟩,⟨(R u90 (R u66 Z907 66) 90),Z1931,(R u37 Z2703 37),Z3534⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3773,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u71 Z1163 71),Z2254,Z2884⟩,⟨⟨Z549,(R (R Z4076 u60 60) u124 124),Z549,Z549⟩,(R u29 Z1471 29),Z2385,Z3235⟩,⟨Z765,Z1765,(R (R Z2588 u113 113) u122 122),Z3397⟩,⟨Z970,(R Z2033 u39 39),Z2760,Z3613⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3805,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1195,(R u37 Z2291 37),Z2910⟩,⟨Z599,(R u29 Z1557 29),Z2427,Z3274⟩,⟨Z788,Z1844,Z2630,Z3445⟩,⟨(R Z1018 u92 92),(R u57 Z2076 57),Z2788,Z3653⟩⟩,⟨⟨⟨(R u1 Z402 1),Z3835,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1219,Z2342,(R u57 Z3010 57)⟩,⟨Z676,(R (R Z1601 u91 91) u93 93),Z2463,(R Z3313 u124 124)⟩,⟨(R u1 Z827 1),Z1870,Z2666,Z3503⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2164 u105 105) u122 122),Z2807,Z3696⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
