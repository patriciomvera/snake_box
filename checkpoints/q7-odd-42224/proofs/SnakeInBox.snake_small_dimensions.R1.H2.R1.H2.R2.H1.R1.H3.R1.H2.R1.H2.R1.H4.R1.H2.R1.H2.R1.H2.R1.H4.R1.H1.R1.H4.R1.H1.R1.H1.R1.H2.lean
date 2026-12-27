import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2465302 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 8657838145) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 125358687682646) (lf 125906229436579) (lf 125906229436579)) (lf 140200686117039) (lf 140202833862871)) (node (node (lf 14026940553) (lf 3195205) (lf 14026940553) (lf 14026940553)) (lf 59926403964965) (lf 57729259987013) (lf 57731273482311)) (node (node (lf 963870386419851410) (lf 3424633) (lf 963870386419851410) (lf 963870386419851410)) (lf 12282388627) (lf 14430134419) (lf 1135037413930401964)) (node (node (lf 6375596055) (lf 100067101294636) (lf 6375596055) (lf 6375596055)) (lf 9224218816401005428890) (lf 8255152219) (lf 974937))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (node (lf 56628540153895) (lf 2064508) (lf 56628540153895) (lf 56628540153895)) (lf 4362592305) (lf 123710025212065)) (node (node (lf 7748434236364146507923) (lf 3195219) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 130303739076749) (lf 8560262142083443769480) (lf 1908841)) (node (node (lf 1269787) (lf 3408255) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 121510599237829) (lf 974899)) (node (node (lf 53330676293663) (lf 117659824472116) (lf 53330676293663) (lf 53330676293663)) (lf 35738221912093) (lf 68725987057755) (lf 17114816731))) (node (node (node (lf 110512261243017) (lf 3227927) (lf 110512261243017) (lf 110512261243017)) (lf 97318121824421) (lf 1153027620096835744) (lf 6913024035)) (node (node (lf 117110136283283) (lf 3277151) (lf 117110136283283) (lf 117110136283283)) (lf 11745452199) (lf 15906513101) (lf 128108407095464)) (node (node (lf 837756402579759250) (lf 1245208) (lf 837756402579759250) (lf 837756402579759250)) (lf 1107989974220062870) (lf 9076798002144061571222) (lf 2023603)) (node (node (lf 123705863938201) (lf 116560715481146) (lf 123705863938201) (lf 123705863938201)) (lf 139101174472885) (lf 105181121517887267174711324) (lf 9445872513900345000124))) (node (node (node (lf 1302673) (lf 3457325) (lf 1302673) (lf 1302673)) (lf 32438613270563) (lf 125907840311429) (lf 13134568226422339960868)) (node (node (lf 47832446984211) (lf 3506535) (lf 47832446984211) (lf 47832446984211)) (lf 106114751733905) (lf 123709085524113) (lf 68726792478821)) (node (node (lf 121506572230805) (lf 139648446742556) (lf 121506572230805) (lf 121506572230805)) (lf 532505) (lf 5973385241) (lf 1040503)) (node (node (lf 11476983971) (lf 116561655005256) (lf 11476983971) (lf 11476983971)) (lf 69823350956079) (lf 9298167940976811344028) (lf 140203773386943)))) (node (node (node (node (lf 1335443) (lf 141304224555201) (lf 1335443) (lf 1335443)) (node (lf 99517145063557) (lf 139652339056726) (lf 99517145063557) (lf 99517145063557)) (lf 140200551866551) (lf 1008928926708973726)) (node (node (lf 7674638256168252833928) (lf 3227975) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 59927477723173) (lf 99135164195684672269221896) (lf 108203214782563847118798886)) (node (node (lf 84122774184073) (lf 3539321) (lf 84122774184073) (lf 84122774184073)) (lf 1482805) (lf 48933972369477) (lf 69826438291503)) (node (node (lf 12819112095) (lf 116559775957036) (lf 12819112095) (lf 12819112095)) (lf 35738222026797) (lf 6107586587) (lf 8389615723))) (node (node (node (lf 40133852209157) (lf 3293449) (lf 40133852209157) (lf 40133852209157)) (lf 100616656707747) (lf 106115691421873) (lf 141302345441489)) (node (node (lf 29139004497941) (lf 3473749) (lf 29139004497941) (lf 29139004497941)) (lf 8707709976289488486540) (lf 1794253) (lf 7047274569)) (node (node (lf 50029725442067) (lf 85772107743256) (lf 50029725442067) (lf 50029725442067)) (lf 4228309015) (lf 8117540287063797563540) (lf 811091)) (node (node (lf 53330676293661) (lf 139650057355316) (lf 53330676293661) (lf 53330676293661)) (lf 68723570810909) (lf 68725718605853) (lf 2072701))) (node (node (node (lf 42333143965709) (lf 3195163) (lf 42333143965709) (lf 42333143965709)) (lf 128104984289447) (lf 55531042054213) (lf 15772475619)) (node (node (lf 99516071190661) (lf 3408225) (lf 99516071190661) (lf 99516071190661)) (lf 16040583343) (lf 15906611405) (lf 8255299691)) (node (node (lf 1286173) (lf 98966515908636) (lf 1286173) (lf 1286173)) (lf 532535) (lf 1777753) (lf 1859795)) (node (node (lf 123705863905425) (lf 1523770) (lf 123705863905425) (lf 123705863905425)) (lf 103915996946589) (lf 139103053766869) (lf 2089087))) (node (node (node (lf 1187857) (lf 3424565) (lf 1187857) (lf 1187857)) (lf 102816082665643) (lf 1026937276964839556) (lf 125909316706469)) (node (node (lf 10256777044239291965458) (lf 3244399) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 3959857203) (lf 1728595) (lf 68726792429613)) (node (node (lf 121508719730829) (lf 102265856147496) (lf 121508719730829) (lf 121508719730829)) (lf 94905178124558541550665770) (lf 119311441764505) (lf 8523800679)) (node (node (lf 1351717) (lf 126457259802696) (lf 1351717) (lf 1351717)) (lf 69823216705591) (lf 1826911) (lf 9445881521099197104318)))) (node (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 138553498501216) (lf 125906229502117) (lf 125906229502117)) (lf 140200551833759) (lf 53332555735073)) (node (node (lf 3422724115) (lf 3162443) (lf 3422724115) (lf 3422724115)) (lf 90673421238059478307651596) (lf 110514274869385) (lf 131407277777063)) (node (node (lf 119307280507017) (lf 3391869) (lf 119307280507017) (lf 119307280507017)) (lf 103915996881045) (lf 12544200349672429731908) (lf 140203773452463)) (node (node (lf 14966579355) (lf 1409068) (lf 14966579355) (lf 14966579355)) (lf 33539064504349) (lf 16846135515) (lf 8523833435))) (node (node (node (lf 84122371432581) (lf 3260687) (lf 84122371432581) (lf 84122371432581)) (lf 127005875314855) (lf 141300197744801) (lf 9445746397716005126304)) (node (node (lf 46732801187861) (lf 3408215) (lf 46732801187861) (lf 46732801187861)) (lf 7449468971) (lf 1679437) (lf 57731139051561)) (node (node (lf 10404369013426501148690) (lf 100065759117336) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 100617327796375) (lf 9003002018649834291348) (lf 2023669)) (node (node (lf 87046201075363972919787536) (lf 116560447045686) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 106115557187741) (lf 68725987057741) (lf 14020088513050138345532))) (node (node (node (lf 95117487743109) (lf 3178785) (lf 95117487743109) (lf 95117487743109)) (lf 128104447385737) (lf 55531042021381) (lf 57731139264581)) (node (node (lf 117108525670533) (lf 3375461) (lf 117108525670533) (lf 117108525670533)) (lf 26941055115281) (lf 53331750395977) (lf 16040960235)) (node (node (lf 51131384602653) (lf 109961632350236) (lf 51131384602653) (lf 51131384602653)) (lf 4362510377) (lf 48934106603545) (lf 16980549861)) (node (node (lf 1335331) (lf 116561118134336) (lf 1335331) (lf 1335331)) (lf 9298023808194401632412) (lf 123709890863261) (lf 69826438225983))) (node (node (node (lf 5436088337) (lf 3408183) (lf 5436088337) (lf 5436088337)) (lf 837765199746654370) (lf 179227241021511) (lf 134705543946405)) (node (node (lf 100615985504407) (lf 3482023) (lf 100615985504407) (lf 100615985504407)) (lf 3959840803) (lf 6107619411) (lf 139104127639725)) (node (node (lf 8117414157133615939724) (lf 117659019165736) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 94905178124557991190806554) (lf 123709622493385) (lf 7986798647)) (node (node (lf 55528088969221) (lf 117661971955796) (lf 55528088969221) (lf 55528088969221)) (lf 69823216672799) (lf 69825498701911) (lf 8658083965)))) (node (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 8412490009117514285188) (lf 139653278580836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9371806279240076607646) (lf 106390194929469984315408416)) (node (node (lf 10403094675) (lf 3342667) (lf 10403094675) (lf 10403094675)) (lf 130303739125925) (lf 128107668971721) (lf 8781695141208057757862)) (node (node (lf 972865490711134356) (lf 3506557) (lf 972865490711134356) (lf 972865490711134356)) (lf 1098981675319574676) (lf 12544200349672429617172) (lf 139654017630382)) (node (node (lf 8191210140627843104918) (lf 102266661453876) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860061) (lf 16846119067) (lf 16980599019))) (node (node (node (lf 110512261111941) (lf 3195157) (lf 110512261111941) (lf 110512261111941)) (lf 819750800968704162) (lf 869299194305052832) (lf 6913040483)) (node (node (lf 86321931657363) (lf 3195229) (lf 86321931657363) (lf 86321931657363)) (lf 11879702699) (lf 7315497029) (lf 128108608430249)) (node (node (lf 120409073885339) (lf 116558433779736) (lf 120409073885339) (lf 120409073885339)) (lf 855784546461073558) (lf 103367511405016791359471638) (lf 2007219)) (node (node (lf 123705863954585) (lf 138550679928886) (lf 123705863954585) (lf 123705863954585)) (lf 139100906021045) (lf 51132995575837) (lf 141304224653501))) (node (node (node (lf 918828891648401540) (lf 3227943) (lf 918828891648401540) (lf 918828891648401540)) (lf 1044931881915957384) (lf 125908377215173) (lf 13134568226422340206660)) (node (node (lf 7822122132367603810436) (lf 3359079) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751783081) (lf 1513262256791060496) (lf 16040943787)) (node (node (lf 85837127663780156267462668) (lf 125354795368476) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 434217) (lf 5973401625) (lf 16443547829)) (node (node (lf 11208532131) (lf 126456722931776) (lf 11208532131) (lf 11208532131)) (lf 35738356244511) (lf 139103053717661) (lf 115457138711704186097745982))) (node (node (node (lf 11879456909) (lf 3350935) (lf 11879456909) (lf 11879456909)) (lf 1053944579064422562) (lf 15436677319) (lf 9003056068993060733092)) (node (node (lf 118209782145171) (lf 3506547) (lf 118209782145171) (lf 118209782145171)) (lf 12148170915) (lf 14430150867) (lf 139104127393965)) (node (node (lf 4228128799) (lf 1376296) (lf 4228128799) (lf 4228128799)) (lf 7010609527555859234970) (lf 1008925627905638600) (lf 16577781975)) (node (node (lf 99517145063587) (lf 1736788) (lf 99517145063587) (lf 99517145063587)) (lf 140200686117051) (lf 12913153249393756520478) (lf 8658083905))))) (node (node (node (node (node (lf 141839281831940) (lf 141304359002337) (lf 141839281831940) (lf 141839281831940)) (node (lf 99517413531813) (lf 126458199326806) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117023) (lf 123710025162911)) (node (node (lf 11879587985) (lf 3227973) (lf 11879587985) (lf 11879587985)) (lf 26941055082509) (lf 40136939708425) (lf 61029942616135)) (node (node (lf 1253401) (lf 3449251) (lf 1253401) (lf 1253401)) (lf 12550824099) (lf 14698569875) (lf 1135037413527748780)) (node (node (lf 6375858207) (lf 102266124582956) (lf 6375858207) (lf 6375858207)) (lf 9224227823600260169882) (lf 6376087635) (lf 860249))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (node (lf 56628540137507) (lf 2080894) (lf 56628540137507) (lf 56628540137507)) (lf 4362592289) (lf 123709890961617)) (node (node (lf 1220629) (lf 3375445) (lf 1220629) (lf 1220629)) (lf 6936768500368374268044) (lf 8560262142083443753096) (lf 7047274597)) (node (node (lf 17044376608787) (lf 3441023) (lf 17044376608787) (lf 17044376608787)) (lf 4228309043) (lf 119311307415701) (lf 1007715)) (node (node (lf 53328528777241) (lf 125356405981236) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311917) (lf 53332555816989) (lf 17114816699))) (node (node (node (lf 900803498022609028) (lf 3277079) (lf 900803498022609028) (lf 900803498022609028)) (lf 92919941079177) (lf 1613893) (lf 15504023779)) (node (node (lf 86321931657349) (lf 3318163) (lf 86321931657349) (lf 86321931657349)) (lf 12819226795) (lf 14832738501) (lf 1925227)) (node (node (lf 981871590655615122) (lf 138548666662936) (lf 981871590655615122) (lf 981871590655615122)) (lf 3691421737) (lf 9076770979996205891734) (lf 2056419)) (node (node (lf 106113677893777) (lf 117660227125306) (lf 106113677893777) (lf 106113677893777)) (lf 106115557073053) (lf 123709890978005) (lf 9445872513899808129212))) (node (node (node (lf 1433745) (lf 3522861) (lf 1433745) (lf 1433745)) (lf 58827831877675) (lf 125908377182341) (lf 130307766132963)) (node (node (lf 47832447049751) (lf 3359083) (lf 47832447049751) (lf 47832447049751)) (lf 797232803100295312) (lf 123159329734856) (lf 59930565189677)) (node (node (lf 121508719730843) (lf 94569274638376) (lf 121508719730843) (lf 121508719730843)) (lf 335897) (lf 6510288969) (lf 974951)) (node (node (lf 12013854883) (lf 117661166649416) (lf 12013854883) (lf 12013854883)) (lf 69823350956063) (lf 9298167940976811278492) (lf 9445881521099734106334)))) (node (node (node (node (lf 10872832132) (lf 141304291885280) (lf 10872832132) (lf 10872832132)) (node (lf 125906229469349) (lf 125359358771296) (lf 125906229469349) (lf 125906229469349)) (lf 140200551866543) (lf 1144037465621479582)) (node (node (lf 1204243) (lf 3293511) (lf 1204243) (lf 1204243)) (lf 59926403915789) (lf 99135754527523827993837576) (lf 108203214755541699262988326)) (node (node (lf 119307280507029) (lf 3187075) (lf 119307280507029) (lf 119307280507029)) (lf 3557187605) (lf 46734814781461) (lf 1648378493627318318)) (node (node (lf 14966595743) (lf 117659287601196) (lf 14966595743) (lf 14966595743)) (lf 35738222026781) (lf 104576584825608357357961242) (lf 8389615707))) (node (node (node (lf 40133852274697) (lf 3162383) (lf 40133852274697) (lf 40133852274697)) (lf 127004935774371) (lf 106115691421857) (lf 9445746397716005191888)) (node (node (lf 46731190542357) (lf 3490133) (lf 46731190542357) (lf 46731190542357)) (lf 8707709974640019669132) (lf 1925325) (lf 7047274537)) (node (node (lf 50031738724379) (lf 92369177608216) (lf 50031738724379) (lf 50031738724379)) (lf 93696104730988573316399126) (lf 9003002018649834406036) (lf 811059)) (node (node (lf 53330676293657) (lf 102266795671606) (lf 53330676293657) (lf 53330676293657)) (lf 68723570745373) (lf 53332555767885) (lf 14020102025499227553884))) (node (node (node (lf 24740957888517) (lf 3244315) (lf 24740957888517) (lf 24740957888517)) (lf 128104447402121) (lf 55530236715013) (lf 15504007331)) (node (node (lf 117108257235077) (lf 3440993) (lf 117108257235077) (lf 117108257235077)) (lf 8781505959783715651750) (lf 14832738445) (lf 7449960491)) (node (node (lf 18143888236565) (lf 100066027552796) (lf 18143888236565) (lf 18143888236565)) (lf 3691323417) (lf 53332287348821) (lf 1859763)) (node (node (lf 123708011454617) (lf 138550948364346) (lf 123708011454617) (lf 123708011454617)) (lf 139100905971885) (lf 139103322218709) (lf 70927023726687))) (node (node (node (lf 3288473609) (lf 3506485) (lf 3288473609) (lf 3288473609)) (lf 102815948431523) (lf 1630279) (lf 134706081112293)) (node (node (lf 87421443301523) (lf 3285391) (lf 87421443301523) (lf 87421443301523)) (lf 3959873587) (lf 5839167571) (lf 59930162339885)) (node (node (lf 6936696433977169445004) (lf 105564391079976) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 94905178124558541550665754) (lf 123709622509769) (lf 8523800663)) (node (node (lf 55528088969251) (lf 1638472) (lf 55528088969251) (lf 55528088969251)) (lf 69823216705583) (lf 53332690034775) (lf 9445881518900173848766)))) (node (node (node (node (lf 10000343173) (lf 3195139) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565637) (lf 126459138850916) (lf 125905692565637) (lf 125905692565637)) (lf 7084410014100092207262) (lf 106390194929471084095537232)) (node (node (lf 5570207763) (lf 3195211) (lf 5570207763) (lf 5570207763)) (lf 90673421238059478307602444) (lf 128107668906183) (lf 128108608413863)) (node (node (lf 88520954912905) (lf 3416479) (lf 88520954912905) (lf 88520954912905)) (lf 134702322458773) (lf 12544200349672429731860) (lf 139654017663206)) (node (node (lf 12819095703) (lf 138550008840236) (lf 12819095703) (lf 12819095703)) (lf 68723570860085) (lf 14832853147) (lf 8523833403))) (node (node (node (lf 92918464454789) (lf 3293455) (lf 92918464454789) (lf 92918464454789)) (lf 100617059360931) (lf 106115557105825) (lf 9445746397715736690848)) (node (node (lf 46732801122309) (lf 3424599) (lf 46732801122309) (lf 46732801122309)) (lf 4228243495) (lf 5436448837) (lf 7047028777)) (node (node (lf 87421711769747) (lf 102264782405656) (lf 87421711769747) (lf 87421711769747)) (lf 105015642742935) (lf 1761367) (lf 2056437)) (node (node (lf 88521357631641) (lf 117659958689846) (lf 88521357631641) (lf 88521357631641)) (lf 139101174472891) (lf 53332555702301) (lf 14020102025498287898684))) (node (node (node (lf 95118293082253) (lf 3211553) (lf 95118293082253) (lf 95118293082253)) (lf 792726454291169416) (lf 11953940561512800755716) (lf 59930430971973)) (node (node (lf 117110136348821) (lf 3391845) (lf 117110136348821) (lf 117110136348821)) (lf 35737416605713) (lf 53331750395921) (lf 16846266603)) (node (node (lf 85835946946058649289785356) (lf 116558702215196) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 4362510361) (lf 53332287348809) (lf 16980549845)) (node (node (lf 2886000675) (lf 117660629778496) (lf 2886000675) (lf 2886000675)) (lf 9298010295745849426076) (lf 139103322218653) (lf 115457138711704186634747998))) (node (node (node (lf 5436219409) (lf 3359035) (lf 5436219409) (lf 5436219409)) (lf 1053937981860438178) (lf 179227241136199) (lf 9003074085041039229124)) (node (node (lf 118208171548823) (lf 3359091) (lf 118208171548823) (lf 118208171548823)) (lf 3959840787) (lf 5839151123) (lf 139104127590605)) (node (node (lf 8117414155484147122316) (lf 123156577386536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 105016045559979) (lf 123709622493337) (lf 17114783975)) (node (node (lf 55528894341157) (lf 123159530176596) (lf 55528894341157) (lf 55528894341157)) (lf 106115691405495) (lf 69825498701855) (lf 70927023841377)))) (node (node (node (node (lf 11074117765) (lf 3326211) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 1884262) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1581121) (lf 123710025212121)) (node (node (lf 14161191059) (lf 3457357) (lf 14161191059) (lf 14161191059)) (lf 97318390243469) (lf 7969930299079227113608) (lf 9076843046387410583718)) (node (node (lf 972861642219094152) (lf 3539325) (lf 972861642219094152) (lf 972861642219094152)) (lf 1098977826827436180) (lf 121510599237843) (lf 1007735)) (node (node (lf 1318945) (lf 105565196386356) (lf 1318945) (lf 1318945)) (lf 35738221977645) (lf 9224371956933029675162) (lf 16980599003))) (node (node (node (lf 92919001391241) (lf 3227925) (lf 92919001391241) (lf 92919001391241)) (lf 1035923583082487970) (lf 1153027620231151792) (lf 7181475939)) (node (node (lf 99516071190675) (lf 3277149) (lf 99516071190675) (lf 99516071190675)) (lf 11879702695) (lf 100344827939109294114897932) (lf 128108474212521)) (node (node (lf 102815008776339) (lf 117657945423896) (lf 102815008776339) (lf 102815008776339)) (lf 1107989974220161190) (lf 103367511432038939215052822) (lf 2056439)) (node (node (lf 123708011454623) (lf 139650191573046) (lf 123708011454623) (lf 123708011454623)) (lf 103916399599773) (lf 68725718556701) (lf 141304224522429))) (node (node (node (lf 918828892453707908) (lf 3309863) (lf 918828892453707908) (lf 918828892453707908)) (lf 1044931881915941000) (lf 117111478853765) (lf 13134568226422340206628)) (node (node (lf 7822230218758660702340) (lf 3408231) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 106114751766697) (lf 123709085556937) (lf 16846250155)) (node (node (lf 85837127663781805736230924) (lf 126454307012636) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 434201) (lf 53332287332425) (lf 16443416757)) (node (node (lf 11476967587) (lf 1572928) (lf 11476967587) (lf 11476967587)) (lf 69823350956091) (lf 139103053652125) (lf 115457138711701987074490430))) (node (node (node (lf 14026940557) (lf 3522881) (lf 14026940557) (lf 14026940557)) (lf 1417261) (lf 15436792007) (lf 9003074083391570215076)) (node (node (lf 118209782210711) (lf 3252619) (lf 118209782210711) (lf 118209782210711)) (lf 12148170899) (lf 14698586323) (lf 1135037413930598604)) (node (node (lf 6375612447) (lf 138549740404776) (lf 6375612447) (lf 6375612447)) (lf 9224227824150620029098) (lf 1008925627771322520) (lf 16577781943)) (node (node (lf 125905424130211) (lf 138552693194836) (lf 125905424130211) (lf 125905424130211)) (lf 106115691372719) (lf 12913288357382577635358) (lf 70927023611969))))) (node (node (node (node (node (lf 1204357) (lf 141304359002305) (lf 1204357) (lf 1204357)) (node (lf 95119098552453) (lf 1753174) (lf 95119098552453) (lf 95119098552453)) (lf 105015911309487) (lf 140202833862815)) (node (node (lf 14027071633) (lf 3162439) (lf 14027071633) (lf 14027071633)) (lf 59926672416805) (lf 57729796874311) (lf 61029808365639)) (node (node (lf 84628054144109948558278664) (lf 3473785) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12550824083) (lf 981902380739747986) (lf 1957999)) (node (node (lf 10805829787) (lf 105564659515436) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 8255168603) (lf 1693423836555182168))) (node (node (node (lf 7231862348606289805445) (lf 3547567) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10846928735012546469922) (lf 139654889193596) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 4362575905) (lf 141302345474265)) (node (node (lf 46731190509587) (lf 3391829) (lf 46731190509587) (lf 46731190509587)) (lf 8707709976289488486564) (lf 876635) (lf 57731273498697)) (node (node (lf 32437673631771) (lf 3506559) (lf 32437673631771) (lf 32437673631771)) (lf 3691405351) (lf 121510330671253) (lf 1007699)) (node (node (lf 35736342732817) (lf 1474612) (lf 35736342732817) (lf 35736342732817)) (lf 68723839311901) (lf 68725718605909) (lf 16846250171))) (node (node (node (lf 900812294115631236) (lf 3326231) (lf 900812294115631236) (lf 900812294115631236)) (lf 128104447402149) (lf 46734412161093) (lf 15772459235)) (node (node (lf 99516339658901) (lf 3342687) (lf 99516339658901) (lf 99516339658901)) (lf 12819226791) (lf 15906480325) (lf 7449976939)) (node (node (lf 981886983952629915) (lf 92369446043676) (lf 981886983952629915) (lf 981886983952629915)) (lf 450613) (lf 9076798002144061472918) (lf 2056403)) (node (node (lf 123708011454621) (lf 125356808634426) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472877) (lf 139103322218715) (lf 9335178535360133824700))) (node (node (node (lf 1433759) (lf 3375413) (lf 1433759) (lf 1433759)) (lf 10994736874783114616866) (lf 954875284611965060) (lf 128108474425541)) (node (node (lf 10256632915856673923090) (lf 3441003) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 864788446912544912) (lf 114912656949392) (lf 68726792478765)) (node (node (lf 121508719763613) (lf 98967321215016) (lf 121508719763613) (lf 121508719763613)) (lf 1531963) (lf 6510288921) (lf 974935)) (node (node (lf 15235080355) (lf 123158724870216) (lf 15235080355) (lf 15235080355)) (lf 34638576148527) (lf 9298154428528259072156) (lf 9445881521099734106302)))) (node (node (node (node (lf 1089541) (lf 141304291885248) (lf 1089541) (lf 1089541)) (node (lf 125905424130181) (lf 126458870415456) (lf 125905424130181) (lf 125905424130181)) (lf 140200551866527) (lf 1144036915530088606)) (node (node (lf 1543675923) (lf 3457353) (lf 1543675923) (lf 1543675923)) (lf 90671650296583557193433100) (lf 99135754527527676485877768) (lf 108203214782563847118569510)) (node (node (lf 88520954929289) (lf 3219847) (lf 88520954929289) (lf 88520954929289)) (lf 3557072917) (lf 48933972254741) (lf 1648386740300103726)) (node (node (lf 10671579287) (lf 125355869110316) (lf 10671579287) (lf 10671579287)) (lf 68723839311931) (lf 14967087323) (lf 8389615675))) (node (node (node (lf 40134926016521) (lf 3211535) (lf 40134926016521) (lf 40134926016521)) (lf 100617059377319) (lf 141300197744829) (lf 8302034753247350751392)) (node (node (lf 46732801155093) (lf 3539285) (lf 46732801155093) (lf 46732801155093)) (lf 8707709976289488437388) (lf 1925339) (lf 7047258185)) (node (node (lf 50031738707987) (lf 94568200896536) (lf 50031738707987) (lf 50031738707987)) (lf 105015642841255) (lf 9002984002601856041108) (lf 679987)) (node (node (lf 53330676293649) (lf 105565330604086) (lf 53330676293649) (lf 53330676293649)) (lf 106115557187765) (lf 68725987057749) (lf 14020102025499227553852))) (node (node (node (lf 42334217805837) (lf 3440925) (lf 42334217805837) (lf 42334217805837)) (lf 97318121808009) (lf 55531042086981) (lf 15772442787)) (node (node (lf 117110136316053) (lf 3490145) (lf 117110136316053) (lf 117110136316053)) (lf 1450033) (lf 15906480269) (lf 7181459499)) (node (node (lf 51129505521691) (lf 102265050841116) (lf 51129505521691) (lf 51129505521691)) (lf 450601) (lf 48934106603593) (lf 1728691)) (node (node (lf 123708011454609) (lf 139650460008506) (lf 123708011454609) (lf 123708011454609)) (lf 139100905971869) (lf 123709890928797) (lf 69827243663455))) (node (node (node (lf 5435957257) (lf 3522869) (lf 5435957257) (lf 5435957257)) (lf 129204227498147) (lf 56630687899719) (lf 130307766132901)) (node (node (lf 100615582834835) (lf 3309935) (lf 100615582834835) (lf 100615582834835)) (lf 3691405347) (lf 6107603027) (lf 68726792233005)) (node (node (lf 8117288054694580748428) (lf 109962437656616) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 94905178124558541550600218) (lf 123709622509721) (lf 8523800631)) (node (node (lf 55528357404707) (lf 138551887888456) (lf 55528357404707) (lf 55528357404707)) (lf 69823216705567) (lf 69825498701915) (lf 9408965512754617893054)))) (node (node (node (node (lf 11074084997) (lf 3227907) (lf 11074084997) (lf 11074084997)) (node (lf 125906229436549) (lf 1867876) (lf 125906229436549) (lf 125906229436549)) (lf 9371810785588751483038) (lf 106390194929471084095537184)) (node (node (lf 3422773267) (lf 3244363) (lf 3422773267) (lf 3422773267)) (lf 97318390292645) (lf 128106595147913) (lf 9076870068535266394310)) (node (node (lf 720660063086346376) (lf 3441021) (lf 720660063086346376) (lf 720660063086346376)) (lf 846776247694688404) (lf 12544182333624451366932) (lf 131407344877742)) (node (node (lf 14966579351) (lf 139649520484396) (lf 14966579351) (lf 14966579351)) (lf 33539064438813) (lf 16846151899) (lf 8255135803))) (node (node (node (lf 92919001325701) (lf 3326223) (lf 92919001325701) (lf 92919001325701)) (lf 127005875298467) (lf 141300197728433) (lf 9445746396616225063072)) (node (node (lf 83417800140907063963435012) (lf 3490135) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7449468967) (lf 7315529805) (lf 128108608659657)) (node (node (lf 102815008792731) (lf 105563317338136) (lf 102815008792731) (lf 102815008792731)) (lf 135802505322663) (lf 103367511432038939215151174) (lf 2007267)) (node (node (lf 106113677910173) (lf 123157516910646) (lf 106113677910173) (lf 106113677910173)) (lf 103916399665325) (lf 68725987057693) (lf 141304224768189))) (node (node (node (lf 112711552966797) (lf 3522851) (lf 112711552966797) (lf 112711552966797)) (lf 1044931881915957412) (lf 117111747322053) (lf 57731139018789)) (node (node (lf 117110136283269) (lf 3424613) (lf 117110136283269) (lf 117110136283269)) (lf 97318524526761) (lf 53331750363153) (lf 15906726059)) (node (node (lf 85837127663781805736280084) (lf 117658213859356) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 532533) (lf 6510288983) (lf 16980549813)) (node (node (lf 3422871587) (lf 123158187999296) (lf 3422871587) (lf 3422871587)) (lf 1564735) (lf 139103053717709) (lf 115457138711704186634747966))) (node (node (node (lf 82209907429036952849055752) (lf 3440955) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1053944579064430763) (lf 127008023060679) (lf 9003074085041039229092)) (node (node (lf 118209782161559) (lf 3391859) (lf 118209782161559) (lf 118209782161559)) (lf 12282405043) (lf 6107586579) (lf 139104127590573)) (node (node (lf 8117414157133615890572) (lf 125355600674856) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103916399583387) (lf 119311307448473) (lf 17114783959)) (node (node (lf 55528357404677) (lf 125358553464916) (lf 55528357404677) (lf 55528357404677)) (lf 106115691405487) (lf 69825364451415) (lf 70927023841345)))) (node (node (node (node (lf 13221601413) (lf 3350935) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113757855876) (lf 138553901154406) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4362592317) (lf 123710025212113)) (node (node (lf 10403111059) (lf 3178833) (lf 10403111059) (lf 10403111059)) (lf 130304812916909) (lf 8560226109437932765320) (lf 9076870068535266164902)) (node (node (lf 972865490711134344) (lf 3359103) (lf 972865490711134344) (lf 972865490711134344)) (lf 9002857884217955877012) (lf 121510330785941) (lf 974947)) (node (node (lf 35736342749213) (lf 109963242962996) (lf 35736342749213) (lf 35736342749213)) (lf 35738221977629) (lf 1810525) (lf 16980598971))) (node (node (node (lf 110511187435657) (lf 3326229) (lf 110511187435657) (lf 110511187435657)) (lf 1035927981531652258) (lf 1153027620231151776) (lf 6778806307)) (node (node (lf 117108257235091) (lf 3211615) (lf 117108257235091) (lf 117108257235091)) (lf 12819243183) (lf 14027432133) (lf 128108541542600)) (node (node (lf 120407194820755) (lf 125354526933016) (lf 120407194820755) (lf 120407194820755)) (lf 1107989974220161174) (lf 9076798002144061571270) (lf 2023651)) (node (node (lf 88521223381137) (lf 105565599039546) (lf 88521223381137) (lf 88521223381137)) (lf 106115557138605) (lf 68725718491165) (lf 9445872513900345131228))) (node (node (node (lf 253969) (lf 3326247) (lf 253969) (lf 253969)) (lf 1400875) (lf 125907571875973) (lf 13134550210374361710628)) (node (node (lf 7822230220957683957892) (lf 3424615) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 97318390276241) (lf 114912724066449) (lf 9224444023324234498218)) (node (node (lf 88521223397525) (lf 1277980) (lf 88521223397525) (lf 88521223397525)) (lf 4362412057) (lf 6510288981) (lf 1135041811574325428)) (node (node (lf 12013838499) (lf 138551351017536) (lf 12013838499) (lf 12013838499)) (lf 35738356211743) (lf 9298167940976811344076) (lf 141304358756543))) (node (node (node (lf 10805715081) (lf 3547567) (lf 10805715081) (lf 10805715081)) (lf 26941055131685) (lf 1646665) (lf 9003074085041038983332)) (node (node (lf 819742003801809042) (lf 3375481) (lf 819742003801809042) (lf 819742003801809042)) (lf 12550856883) (lf 14295916691) (lf 1135037413930598572)) (node (node (lf 6375596059) (lf 139649252048936) (lf 6375596059) (lf 6375596059)) (lf 9224227824150620029082) (lf 6376104027) (lf 16577650871)) (node (node (lf 99517413499043) (lf 139652204838996) (lf 99517413499043) (lf 99517413499043)) (lf 106115691372703) (lf 123710025195735) (lf 8658067553))))) (node (node (node (node (node (lf 1335429) (lf 141304358772929) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 138552827412566) (lf 125905692598437) (lf 125905692598437)) (lf 105015911309471) (lf 140202699579551)) (node (node (lf 14027202705) (lf 3211591) (lf 14027202705) (lf 14027202705)) (lf 59926672416781) (lf 99135754527527676485877828) (lf 108203214782563847118798918)) (node (node (lf 88520954929301) (lf 3506553) (lf 88520954929301) (lf 88520954929301)) (lf 6863008549520194945170) (lf 1744981) (lf 69826438324327)) (node (node (lf 10805829783) (lf 109962706092076) (lf 10805829783) (lf 10805829783)) (lf 35738222026805) (lf 6376087579) (lf 8523849851))) (node (node (node (lf 1122313) (lf 3211529) (lf 1122313) (lf 1122313)) (lf 96218610196643) (lf 96718788228421268288176160) (lf 141302345474257)) (node (node (lf 46732801122323) (lf 3424597) (lf 46732801122323) (lf 46732801122323)) (lf 8707655931444491223180) (lf 181426532859980) (lf 57731273498665)) (node (node (lf 32437539397651) (lf 3539327) (lf 32437539397651) (lf 32437539397651)) (lf 3691405335) (lf 9003002018649834406084) (lf 1007667)) (node (node (lf 53328528777233) (lf 138550545711156) (lf 53328528777233) (lf 53328528777233)) (lf 68723570810925) (lf 51133398294557) (lf 16846119099))) (node (node (node (lf 24740957921293) (lf 3522841) (lf 24740957921293) (lf 24740957921293)) (lf 97318121824393) (lf 55530505183301) (lf 15369789603)) (node (node (lf 117108525703317) (lf 3375457) (lf 117108525703317) (lf 117108525703317)) (lf 16040452263) (lf 13758931085) (lf 7449960547)) (node (node (lf 981886983952621714) (lf 94568469331996) (lf 981886983952621714) (lf 981886983952621714)) (lf 4362526761) (lf 9076798001593970114710) (lf 2056371)) (node (node (lf 106113677861009) (lf 126456320278586) (lf 106113677861009) (lf 106113677861009)) (lf 139101174472861) (lf 123709890977949) (lf 9445872510601273245884))) (node (node (node (lf 11678236816) (lf 3391797) (lf 11678236816) (lf 11678236816)) (lf 96218878664867) (lf 1026932878649892996) (lf 130307497681061)) (node (node (lf 10256777031044749778962) (lf 3211631) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1466419) (lf 123159329734800) (lf 68726792429645)) (node (node (lf 121508719730837) (lf 100066832859176) (lf 121508719730837) (lf 121508719730837)) (lf 94902964506261946789871642) (lf 5973286937) (lf 974903)) (node (node (lf 8338730055520019054755) (lf 125357748158536) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 34638576148511) (lf 9298167940976408625308) (lf 9445881521099733975230)))) (node (node (node (node (lf 2483200005) (lf 141304157438144) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 1835104) (lf 99517413499013) (lf 99517413499013)) (lf 140200551833775) (lf 1843297)) (node (node (lf 1812111379) (lf 3490121) (lf 1812111379) (lf 1812111379)) (lf 90673421238059478307651620) (lf 99135754527527676485861384) (lf 108203214782563297027211302)) (node (node (lf 119307817394327) (lf 3375485) (lf 119307817394327) (lf 119307817394327)) (lf 11363464594523139899412) (lf 51132995510293) (lf 140203773485287)) (node (node (lf 12819095707) (lf 126455380754476) (lf 12819095707) (lf 12819095707)) (lf 33539064504365) (lf 14832853203) (lf 8523833451))) (node (node (node (lf 9740061028098951421956) (lf 3244303) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 127005338443943) (lf 141300197744817) (lf 9445746397716005191840)) (node (node (lf 46731190509573) (lf 3359063) (lf 46731190509573) (lf 46731190509573)) (lf 1433647) (lf 15705260236) (lf 7047258153)) (node (node (lf 10404368998033204142098) (lf 98966247473176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015642841239) (lf 9003002017000365523092) (lf 13651140118577370775602)) (node (node (lf 87045020344130017658339344) (lf 109963377180726) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557187757) (lf 53332555767837) (lf 14020102025499227422780))) (node (node (node (lf 86321394720901) (lf 3522845) (lf 86321394720901) (lf 86321394720901)) (lf 128104984289445) (lf 46734412128261) (lf 1876069)) (node (node (lf 99516339626117) (lf 3514795) (lf 99516339626117) (lf 99516339626117)) (lf 35737416622125) (lf 1712209) (lf 109412288176133265261609002)) (node (node (lf 33537319477269) (lf 105563585773596) (lf 33537319477269) (lf 33537319477269)) (lf 450585) (lf 5973401685) (lf 9224480056518695862450)) (node (node (lf 8265006124671624773776) (lf 109964048269376) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 7084401006900703232156) (lf 139103322218701) (lf 69827243663423))) (node (node (node (lf 3288604689) (lf 3359031) (lf 3288604689) (lf 3288604689)) (lf 102816082649251) (lf 179226167279687) (lf 128108474179749)) (node (node (lf 118207768879251) (lf 3342703) (lf 118207768879251) (lf 118207768879251)) (lf 3691405331) (lf 5704933395) (lf 139104127639781)) (node (node (lf 8117414157133615939732) (lf 116559507521576) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 94905178115550791936065562) (lf 119311441666201) (lf 7986798679)) (node (node (lf 55528357437477) (lf 139651399532616) (lf 55528357437477) (lf 55528357437477)) (lf 69823216672815) (lf 53332690034719) (lf 2105473)))) (node (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113757855906) (lf 138553766936676) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 9371810785588483047582) (lf 106390194929471083827036192)) (node (node (lf 10134659219) (lf 3260747) (lf 10134659219) (lf 10134659219)) (lf 130304007577771) (lf 128107132035269) (lf 9076870068535266394278)) (node (node (lf 7969714099905612644488) (lf 3473789) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1098981675319574692) (lf 12544200348022960848916) (lf 139654017663150)) (node (node (lf 14966841503) (lf 100067638165556) (lf 14966841503) (lf 14966841503)) (lf 68723570860077) (lf 14967070875) (lf 17114833147))) (node (node (node (lf 110511187370117) (lf 3490065) (lf 110511187370117) (lf 110511187370117)) (lf 127005875364007) (lf 141300197630113) (lf 1859683)) (node (node (lf 83418980840614172431630340) (lf 3359067) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 7449600047) (lf 6241755205) (lf 128108608659625)) (node (node (lf 102814874558611) (lf 109961363914776) (lf 102814874558611) (lf 102814874558611)) (lf 135801968320663) (lf 103367511432038939215151126) (lf 2007251)) (node (node (lf 106113677910169) (lf 1490998) (lf 106113677910169) (lf 106113677910169)) (lf 103916399665309) (lf 68725718556749) (lf 139105067180253))) (node (node (node (lf 918820095555379332) (lf 3211559) (lf 918820095555379332) (lf 918820095555379332)) (lf 1044928033423917192) (lf 125907840344261) (lf 59930162274341)) (node (node (lf 6641530511650192507012) (lf 3457381) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751783085) (lf 1513254010118275088) (lf 16846282987)) (node (node (lf 85837127663781805736280076) (lf 123155772080156) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 3557105689) (lf 5973401673) (lf 16443547861)) (node (node (lf 87650737709102135901454371) (lf 125357211287616) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 35738356244527) (lf 121510330736797) (lf 115457138711704186634616894))) (node (node (node (lf 9731940489) (lf 3522875) (lf 9731940489) (lf 9731940489)) (lf 1053944578930204834) (lf 14362935495) (lf 8707908163813707907236)) (node (node (lf 100615985488019) (lf 3424627) (lf 100615985488019) (lf 100615985488019)) (lf 12550840499) (lf 12470404365078758055954) (lf 130307497500845)) (node (node (lf 2214846487) (lf 126455112319016) (lf 2214846487) (lf 2214846487)) (lf 105015911211163) (lf 123709622395033) (lf 17114783927)) (node (node (lf 95119098552483) (lf 126458065109076) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405471) (lf 69825364418591) (lf 8658083937)))) (node (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 139653412798566) (lf 1368103) (lf 1368103)) (lf 35738356260897) (lf 141302345490653)) (node (node (lf 12013723795) (lf 3211601) (lf 12013723795) (lf 12013723795)) (lf 103915460010125) (lf 8560262138234951729288) (lf 9076870067985174806694)) (node (node (lf 972865490711117960) (lf 3383707) (lf 972865490711117960) (lf 972865490711117960)) (lf 1098981675319459988) (lf 117112149942421) (lf 974931)) (node (node (lf 53328528793629) (lf 116560312827956) (lf 53328528793629) (lf 53328528793629)) (lf 68723839311925) (lf 53332555817045) (lf 17114816747))) (node (node (node (lf 110512261177481) (lf 3211543) (lf 110512261177481) (lf 110512261177481)) (lf 1384489) (lf 1153027620231053472) (lf 7181492323)) (node (node (lf 99516339626131) (lf 3244383) (lf 99516339626131) (lf 99516339626131)) (lf 16040468655) (lf 14832771277) (lf 128108541313192)) (node (node (lf 120409073901723) (lf 126454038577176) (lf 120409073901723) (lf 120409073901723)) (lf 1107986125593821334) (lf 8191327264458147414166) (lf 2023635)) (node (node (lf 106113677893785) (lf 109963645616186) (lf 106113677893785) (lf 106113677893785)) (lf 106115557138589) (lf 105181121531399715726917660) (lf 9445872513900345131196))) (node (node (node (lf 148437157003280) (lf 3195179) (lf 148437157003280) (lf 148437157003280)) (lf 32438747504683) (lf 125908377247941) (lf 13134568224772871192612)) (node (node (lf 1237015) (lf 3457383) (lf 1237015) (lf 1237015)) (lf 106114751766673) (lf 123709085556881) (lf 1941613)) (node (node (lf 103914654638235) (lf 138548935098396) (lf 103914654638235) (lf 103914654638235)) (lf 532521) (lf 5973385289) (lf 2023543)) (node (node (lf 15235063971) (lf 139650862661696) (lf 15235063971) (lf 15235063971)) (lf 69823350956087) (lf 8265136760400524181660) (lf 140204578693311))) (node (node (node (lf 11879456905) (lf 3178821) (lf 11879456905) (lf 11879456905)) (lf 33538124898341) (lf 44535120453701) (lf 1892455)) (node (node (lf 963857191877664914) (lf 3408249) (lf 963857191877664914) (lf 963857191877664914)) (lf 12282388643) (lf 14698602707) (lf 1067481769849749676)) (node (node (lf 4228112407) (lf 98967589650476) (lf 4228112407) (lf 4228112407)) (lf 9224227824150619963546) (lf 6241869907) (lf 974953)) (node (node (lf 125905692565667) (lf 123159664394326) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117047) (lf 140202833862875) (lf 8658067521))))))
set_option maxRecDepth 524288 in
private def p2465302 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xae413a4bf384620cea5f8c78511a62e3a5f7c20b062d2fb6108831c97d7131c33d4be981f20cfa5f3c7671375225644a84a697cb07b43718a4a97c718e432c4be181ea150a5e2c09d17892f7e0588bdd8b5e2f625edc65d0e5214525ecc55b17b12b662248ad897b3112428c4bd7837e05d25eac763143d2f4e07a833c97a31adc33a4bcf8d361a541638716979b04341294bcb8f2e288a5e4c0ed0015225e114833a88bf117c33d4819894e206444b4bc78582078413c4bc5831a051a5e1c45d0cf12f063d887230cb52e5632186b717292efe5cc820d177b095c33a8679098a005c2324a73837229ca5ddc0f5067e2ee608c811d176f004c5b0431f81ea0cfa18ac3150e720c7a5dac65b0e461eb25d9c37b06f21e9c0c68142974317245d04bb1923e22ba10ec2fd07e60df210bc217000e08725d7c0990b26050a5d6c1c705c210fa5d5c3ad05ee0c5a5d4c20d04ad2e9e0c58ba58106019a5d1c21303fe002a5d0c4fb0a5d2ac61e08ab0973f0f043e04b9d8c86116435a86789737117c2574b998eae08342318678972f03c40334b9583f619d25c9c0cb0a592e4601b845b093d224604182bf00cd20464088891094d2e3e31c865a971b11ec35c847697171e1c3d64a6585d20e4c1878a650f592e264818914970f1b143638658970b06442cb860a890f13ac29b406d891601b42434b83837a1f6e0d980668fb31f6c38d87d896bf1e4c1b44b138e421c9c3eb48ab8e721ccc0298b7a904316b4410830f0e4e1cb43d7851710d32454411c903114d2086434886b1042208c48a88ab16251f1e16d8b5e8f871f0c39987c6970303b4078800b00ce08a40fb82d504a52dfe274854096fb181c0334b7b96d6019c09a840706f92dae1348b6a96f311643394b778bae12ba5bac7430f892dce3be833c956320145584b718c8e19d25b7c6e9161d2db644984a696d710141bd4b6984160c6a5b3c77706792d96350878496c70ff4033440d93560e3c4c0440b881610340334b6185fe2a325afc1f704a52d76135838096b7031c2ec875309f214aa588c2fd026a101c5884b0387ea2c0a5acc5f10fad2cd60c2837d0702062459a4b5785aa019a5aac7310f812d4e204833c96a308b42028338969f02fc51c4b4d8f321e6c2574b4b86aa26925a4c0c712b92d1e1cd838713052d16550890e968710042018066968306fc08e4b3f84b2076412d4b3d87e60cf259dc229067d2ce61168066854b09ac1524a7d94fa0c3a59bc3050606002a59ac2c300cd2cce0fd825696630f2c597c1fd06392cb637a8674964b1d540fe8b2496571ddc208833c965308c412b4b278eaa2c961e5831696472b2c50d4b21869226da58fc7e51445207e40f88ff0f092c763d1838296371e1c37487ac963313f42964b178452002a52eca5d0d152c563c687ae9627145c39287ae96230cf439d837c961f0a4c43087ac961b23c448b4b0b8eae116433c4b0984520bfc19f4b078452094a582c3ff0eee1f92581c3f700cd2c061168af795ee0fec57fc74106812bf611482ff06712bee15e8af98312019a57bc3fb06712bd62ba89f894830b641168258909f20944274861922e23c443048d39482234a579c2d900cd2bc648988d295df07ec0054aed84b609640ec821a95d707e418b4ae987f20df2573c11d15cb15dc5074ae385f20c5a570c4a1093e12f42344adf9042232a56ec79914a12b6e2a78ad989d61452424c90d10912b5e0608ac495ab0bec05d8318955b2ab44524ad385b6080c1294ad193220b6c4ed4acf8aea02f408d4ac18b5e2b0242fc90d10bd2b364ce820b13cd2b2e31c86a30cb92b2605e800a958f072c5074ac589fa028246ac90311a92b0e2bb81cb02392b062ae8518957f1d543ad89fa957b1aec105825695771bbc5414ab99542231a55bc19102852ad6066874106312ace02f84a7105a24344494ab18f2e1efa466c8cf11992abe30a8911155b244c4644aab89f2150a554c2fb01820c62553c0c10015237648188dc954b2544551c5af03521852550c91f12392a7e4818900953b13f40054a9b8c861adc34b4a9991b223f254bc2fb152b0be40054a93840208540054a91818203540054a8f8bd21f4a546c30100152a2e17a823106761a6c34e864905921c5a544c537150f248c542c90311652a0e37984ae8b8f17442e384ae950320944364a7f8e5e1ebc479891f121d29f6531886a94f702f427e852a94eb19e453a867494f316ec3d74a7783d2096a53ac4c508c929ce0e4806694e323cc3974a6f81a60c72536c053055920d63ad80cd063d207602f881d106929ae0db81c700cd29a60dd81cd00cd299e221851494cb291c48a4a63904622aa530c2ad0552076c13c4a5f9226244252ec8d111b3247c46c486f923e21ba52dc0050012086252cc0f513c5295e0ad81550096049c0928a558006017c409890d1059205e0018815902e2052529c8f111ad21ee412887a94a317242ea84ae949f244c4524a4d80c2018c2094a4b8006129c40a88fb112929261e087be8bcb12b42f24a47904221a2522c78d0f59290e4888a41922623fa51fc8ff10cf244c4334a3d8f3e1e842574a3b8d461abc4f4823112d928e60fc8a378412002a51ac1db001528ce05d800a946327c42aa89f2945f15242aa856313c627c4516c4590a4d28ae50a8a298d46286a513c1f90015) (q (ReplayFast.packedGroup 6 0x313e627851098b7316c02f4c618c2611fc29a4c5f840a002a62ec55f0aba27920d7c05f035e316e415890b10a110660318061083114fe29f873f0a89171e2ce8b150b8e27341d48c598f0e1eba475c5770396138401e808900a60144561811f012e0372418c8eb10610dfe405844086f30dfc3a3837897cf1d845f34c578aba153c4ff4c558b22164c1be4c538f0e1f5a628c34506b624c22e3c5c71299313e394850b0cb9312e0778540987f014c3f54c3b89d6144a240c0df01ea25c427585390902144251dc6a104b22cfc12d8a3b03d230ec4f3430b8e5a0c2c2894c3b841a0c3c00580a31681207e40f891097ab0cf419d80f116712d06076811491e708b419d41cb837e072c2f04721803e0372018c03106b60e9c2ce85070f52276c4a08a230f0e1fc43b087af121e244448a891f1226240c45788f3123a23fc4538baf13d61c8450d8c3b0f0a0d644bc804116822814275851301460c2c058872f12ba1a040df853901be04525a0c35912f201041a289b70ade2f5407a8b410bc130ee2ae854f141e28145eac34506b226dc4bc882181ea010456147218e4215242ae854f141e28140e5834506b226dc5dd89788e431e141a283590d4226dc4bc877b04621c8402083fb07fa208412c4baf8ec2157c3c2834506b21a8435486ad136e25e450d8a150ef608c43908643175d2eee3bc8bba975f1a5c1ea87050fa9163e2c7858d0a792a3e3b08bd48c3b1c1454745d187fa0fec03340318ba200c430dc34506b2259a2f2c5e50d661aa44bb45e592da1aac4f44031806229a44ed827b0a0e1ea4184880703960ffc21e861b04f61ea418485e48c370ffc40381cb087a10fc3bb87e70fca187430d8605057e30ec03f811f023a059c04b83d3061a2ebc06e82fd0706001c1394a6986b625022e8c03106b609ec3d4830902d21ddc61f8c4b126a0ffc62787e70e8e1e8c51e833b0ba208b41e98a690879313e3108605189b10fc579c2e115e5312e4ed81cb07fe2eb421f82d91892187430d8c3a98931ddc3f487e70e8e1b5c19d82310e292c5e3bb803b006a2d84208833d067603b458b4411881e10440334c4789c218ca622c041188703d408e4bbb84622eea61fc80713b530ee319860500cd1fae01d80888fd31fac39d87e88bcb1e8c51e85d107a50c3625585e482c71944288403193b60d6c4a087a90a0e09ec61f859d141e15741ac87fd0bc206fc01881e9061a05a41ff877702c619dc26185dd095a1e842c687ed12f230ec38a82bf058e09520b1c6a102c62c544bc89c905fa0ec419d824908711dfe48088ff1206244c48a88a50f5e19f639285108cef19f439a8676861b07cc50a4163922a240c4538911122623fc3c2830d0e3e144a018c59d141e15741ac87fd074e141c018816907fe1ddc23287b3121e244448f8913115e23fc0b186a10efe1c84515482185c2019a390c97904620cec1a0874b01be03d434d8a0508d61a46275853888cb1ba450a416382d21ddc2ce83a706b21ff461787850e421c6c3d7891b10fa21b418780a302c625e20b4c345136d00c61a289b7141e1ea428385e1037e09ec61f83ff0eee119401887350e96191c321833d067603d4076800b01861a4433e8169049600dc35f4169837e030c348811f004a15e40b486bb08720aec11d4691802e3122232c7a90a0e09ec61f859d0aba0d642f08465067a0cec07681d9001608344bc44658e961ce423286a10ce6008c5b044658ffa0bf423280f516c208344b48971162a290c617446596c2030c00a811480630d143d4850704f630fc01884a90956130c33d87390e621ccc62289b707fe0cf407a80f10c1100c61d383450f52141c2f081bf04f630fc3fe85dd095a1e842c68c450886208405180310cea26dc1ff87770fda310c2328715057e0b1c5b0801708ba094c35f44658d6a1a442328341002e03d462340318a0e1ce439889b707fe0cf419d87ed01ea03b407882c700ce1c5411a800b0062312622e8c478af2047a622c67b0cee1ce439889b718870ffc19d87ed058e1a4438a4c3f89921c0425685dc82c71ea42f081bf02c630fc620c0f5140930fe58081150bcf00ec033416387fe06fc07883410bce04541238163087130f611787110d2d179e0cc8119022a181c02085788bc3179c25485e098771adc118864306760d0434d8b6101ea11dc5d4c03917512e265c487ae987307dc13582a2986f09ac0f34c35826e05ba619c03f04b113c627885eb0a6930c63c387f30fad30be3b287fd0f0930b60298c2c91571ccc39c8b7b115630b60de8174910723ec4414c2b846230a6020825890a706bc440890d10a52b7e24d8b8d094522ce56f88b2984f150c2a284ff0c15015e2658056984b1e34611c5b50f5d226644c84a6984328e418d4c1f8e7e149a60ec4d509192be619f833d058a2be260dc339067a090c398831a90d3303443487ae98331e9410e4b1587262c5260bc75b06361d342964531877e0c52294c5290e6e14c260ac0c3182702e40054c1191ae196a607c041093d30362d6851298171c942894c098eb22fba5f1c44917c5301e3d88c0590d2144a601c46d0d152c3616f82d700cd235e58688d6908f0ef418b4825904a211a416c82d00bd30061e08bff819a0c625fec0d3063106460c8814697f7135c02f889d121620aa5fcc12b14952fde43d842697eb) (ReplayFast.packedGroup 6 0x1cec3bd837b04d608ea48fc26b127612ba489c5650ac624da486c2fd08122c72485c7571459240e3d3813f043923ee26484c50a5d23e65478235001523de09a840706f123d617e840911e31e8c1bd48e580660222471c7a315d1237e1d782d705be233a182c7570cf504ee18284fd01d604ec05048cf9606019c09a837891871ecc3d685a90b7a1e2444a48b986060e0234ec7390e9a14ba34cc6990e7a1a7245bc77b151522d61dd8a2e90f31e3453248218eaa2082001c8790005217643c885c908b21e4422483d90f220f202fc8c300bd20a646188289117230c445485991f62162420c8fb108120ee47d883a911323ec44444f7921a13da450c90d16d9204e4868812910b243445c4881921a220241cc90d107120ae485882a90fb242c44241d790fa075a431c87d10c520de48188369067244c4194075919e01d244dc8cf1169223e467888e897723c425d488d91e2237a42ac8f1111920be48f882e8b17247c2c5472f91f21cba41bc8f70e5d20ce47a872e8d9f2394367482f91c61b3a2c5c8b70b1513de45084f68977226c25d41d790aa075a03ac83700e9017e419805e905720ac02f481b905e017a001c81b000528ee1ca8a569463154c63048ab877622aa517c2fd16f526ee2ae8a2e923b155461749018ee630f2457c5751721229e3518b8e914b0bf45b5486d85fa2d42410c2f916611e060208abc8a8b102463c43f78eae2e721fac75317410ea617c8b2486171d6c554413798ae28c2018c9db006204dc1d4835b061625043c0854f0aba157c2a4835918d20c240b488210b760fd44b8897312da03d463783f687eb153c2af85490a0e21b41fa88a50f0e1ebc487891f123a15144578041114d22be1fb89e2914f047c08e809701ea03c406e89e3003e00841298adf045a1384033454587aa314c2f4862d0a8a13842e848a5941231144f7486d8a92315c6228c5c904325144a8895710422552185c35b12ba16ec058894118d224044528c69112624041ac8a230f0e1ebc487891b122a247c43e8903115e247443688a712f20c2c0208a3a936b271c488c6a9137d240638d871f06fd22961ac8979112605a44e48b151236245443e890310da229c58b830a9127240447f890312262454452880798161eba1fbc56d0efa03d408e8119176e0cf21fac3ff100e10fa1d4c13713b600c41d7834508720f541f983f507ee0fe430d8c511296019c5f389bb075216ec058803b0f0e1ebc48789111236245448f891310fa240c48e88ff10da229c62985e9061615242af855d135e224c4da430b8f0a0c2c3508a77061d303e3bc84750d292bee23a8c0e906320c402f47c7900e283a09bc9db0062141c18483c30f8e314421c813715f531e63bb87a30fd930fe3b08a2295f70f0c1fd83fd0ba2014c0b881750132036c0a38007003e12b457d4ba38e7a1cc433d48139026000a57dc279054529860198252826f0f0c09b8b028f8f276c01883c308720d643d48afb02d217441fd83fd00a630b40b880b90186051c25484ad14c2002c37d8ba3054607843e3897895f70f0c21c83f31606186c0298c2d0172030c57d47c780761f1a5ddc979175f1abc50a4b898e0a1a2243bc87d10ed202e307880a90e7247c4394afb9872002a041c08315f52e0632381e682c303e419e413780a605840ba8171003e04dc06d4a71923e29c2561c26b06f524ee3d2837a909709b40f34815825e000c40a884a9127138431644a7894e1c2c449890d11cd0dde55088fc82c30eec0b88377054500c60188161132123ae48087871711072e17082d9087a06d4033416182d205840e589da8c3f153c2b0893a8bc31df407d833c8397072c16d8a588b8f1d1c3f345918b2216343f342a98992132c15441cb839629a2240cc490fce08b43a3833a83971ea4283830d0bc2072c2408439087e0ebc3f788070c4e189430f85c711d629661ac897891d7244448988ff121e247c48e88af087e201c3f783090a0e23ac5118a590abe153c2a280411586047c07a80ed15be008406e454593c61df45dd80f508f2151252cc7610f0a1a8452c80411586128c12d8023170129663c38a3b975e27aa475c03b0fd6047408f805101da0372240c3090a0e1ea42f0859d07aa0ffc1f98c690ba223ac51d8a590f0e1fc43b087af121e244448a8359123e244c481894512da22bc48e88ff114e02c42af8c530a261e142f484e909d612042f289710ef615b42a04a5986b225f251dc3f318d20ffc3d4850703960c342f08309007623ac5b185c7121e244448d891f122621f4457891d11fe21b451187870ec227241748a3b0f0a15242af854f14b2047251dcbaf14752d8e3f88a2286ff30143d7416182d20dfc4ed83c3187e0b6c16b82df16c6058463bc35b06b224aa0b0c1c5087a189430f816100cd31d607a853e82c303c40cc8161023130fe1e181c508720f0c0e2859d07aa0d6c1ac84410fde189c61f82e90f1a0e4c58a890f123e21cc1b583690242097463a80530ba131d63c6816b05520a8c05186df03d2299261fc3f3126625a461f85d098e7010408f4c7194861eaa1bfc9db06b20dfc16d897886ff276c0b487a90a0e0d6c1e1837f0872072c4a0437f8f520f0c1ff85d103860dfa637c11d18db00f42e84c6b83c61d3a634c3a907262532633c14306f9319627784ed1495318e2fb85f51565))) (q (ReplayFast.packedGroup 6 0x356416d82e100ce233c0c68c1904e514f623a8c0f0c3a14f2347c6390ed223643c38ab310361b84383882f10b21a3c0e982249ad71da41f087090fa900e601c8d69841a096a679c1a90b5e33ca430c861051d359e1858a3895d70be45754d6587d22daa6b1c3b7063135861ea8d169abf1e7417b83b906f935761d18b1a9ab70efc63f4d59876205bc21c4a478e5a291c1874d5788720b2c0b74d55954e14aa6a9c8d5122a2c6a32fc7ab122a235432f850b14fd33ce67986149aa31dac2f88bb11542121c1948b249a9f17c42d78d169a9b0f2418a4d4b94be2c6a6a4c2eb07d20caa6a3c03f04b535163fd8b2481ff063407f4d4385fe08d419f46938232004c08e43578d2611e21a9c35712d60d4c495435786a20d5c49a4d4186a20d0c4d6497392de25cc2a58970948f21ac5238a63122a201a69fc25500fe095a054c0b1015224e2611c78717d316d45574b518f0e308a57fc30117d12bbe1068aee86732bfc19c48e188da1dac2a985f111c21c8c3948b5097431d545d04beb85860b140f344cd899a2faa571c75904022b8a69ec39506d534ee60587aa9a731d6c1e48a6e9a6f1e2437087ac9a6b145439486589a67087c1294ca58c763292698c7450a5d0d0617082d90ba2019c07883409a5f03b45674d2d81ea1df42b48aaa9823304458d4cd38ef6334a695c8d30cb534a6065800a9a4f03c408e4d25823e061c08d4d2385fe348601a800a899702c40e1c44915b506d63a8867282df06d40e1806680b305bc0b584cb00b1347e3a887c099e306fc22045c787fe1ddc21e843b0b8e22422c8c58d0b2233c43f14b798eae2de268eca990d19346e3c486e50f592d3e5a78ca09a33260c37489c49a2f1f5c55c86149a2b12cc55948b39166184a689c68b111b223445445c7830e062c2e34d1187c20f8c559486989d616b44344aaf955e1eba687c013003e095a679ccf31191343604680e49a17233451885108a7f03d45f0853f0e9a1f7419e48b3916614d238ec71d0e46342663887849a0f083c00545c78b8e0cf2682c0c90015309e29f8543184e1d340cb85e09a07080c5934a8986760cfc1ea80df15121f62556caad0a2133fe3c78cfe9a0313ac29a4cff8f222aca67ec0c5063133ee394868699f319243a74cf788b62e4a5c4c7290cbd1f965c487e499eb1e6c2e487c099e7293c2894cf188021c52470c68711c2237444d89230a6a1c946624cef83860b842204ced81962b22675c3c11811339618d8c1705f60be46724ce98c861a6a673c20b06293396231800a99c70e0c1bd83b1028520de41b891499c30e7c1c6899881bb047408d81bd01b9301605585bb180a32aa66fc71f09d613bc3458813110e11ba66ec2c119b92b0e1818ac299bb07841394cdb84060bdc1da831699b3007c06c4b3d85fa2cf266bc46f1112225207ec18701f933563a0874b0d2a1a7c35c81e30471334e2e8833b067a08dc5cb4cb18dc632c2668c2f5067d333e2e8843e85db0bb41778812999b1d5c22c867919971cd43a4852c99930efc4a64cc799861ba452989170f5933163b585f10fa532e605585bb197232aa661c6e916fd33061638238997f19643948510995f0ef46574cbd92920f0c4bf46c7819e252a1aec34b06ba26b21f3c6c714e10f961f383e51035140e28182fb0e9d32ee095817a997324544118518996f24544118510996b19e4659c643143532c631d8b7e995f10f422082df168505de0bb81810c2932b617984ef106532ae3c6839914f132a631d8658994f1ca43454ca5912a18f440b4ca38ef6192c11a869699430c5c18a82fb05f2033a423c7590422211a536ca6d08712f6e5788a4f08a207c45ed40fb81f6019a64fc38d0726266a64ec3bf12b9326e1f487d4993325741e489908537014c2e8829a96cf0ffc5b34c97877e0ef44a3429b8a620a6c21c41eb8c7a07aa533c0a314cd2e7e3aa8b9e94db29b42e84c9587fe10f2649c46f0d153246323867a991f1d6450b4c8d8eee0bd41ff833a991717a43eb4c89888619ea541ca831429321e3b2848683d707ac32d4c8585ea0c5a2dfc3631281162e2c58513096e16fa641c0bf019f033c0054c8187820f344a74c7f85ea0c6263ec5ef0c29200e5118803141d12de28984b70a2916fe40c88bb0b7d20264048a0e82a305442894c7b93b631e64028a2298df26a4402899a8b1713b42be851282f713b42cf85ed0b1505e60bc817b0fad30f63c985f318791bd637a899096eb2dd433d4c61841e0c5262ec3db0fad315e1e28b9c988b13b42cf8512987b0fb43eb4c2f88ae1ad43394bb78bd214da5d0c3cd0f812e76220843d07fa2c325c8c3e107c6206a408c4d7102222725c7c79307b62c925bfc1ef0cb52dee368871496db0b1411d4b6b8f262c925acc38506312d5e004800701b12d463e98a870a692cc615f8714964b1dac5ac47719036222423842218ee208843538b1d8c721a2a58bc5ed0be62aca168c2d1008e0a4a58ac7990f362a0a37cc6f90de212ba574c2f903fa0c5a56fc2fb017e0c6255ec5e916fd295612f8a5495532aa44a3838912992aa61c583a113052a2e03082e280eb011c26a807494ef063404e810094cb1ccc3a2852a94af0b745ab45e7817a03b409d811510da179a516c3f3075e295c21c82d7161a03c45164a5785b610e2517c6fb055928b617e8339067a) (q (ReplayFast.packedGroup 6 0x2a6edc02116c1376617e833e9baf0bd46754dcf879a373a6eac44309392f4e3be82fd17a5374e16d80309ba311b429a4bed8eb22fb2537c75b14dd365e19d8d97067105460df8438829f053c0a84dcf8eaa371e0628c7e9ab7113c58b4d5789d617c46794d4181920c5269cc0c50a6133be0f0823899b3037c29d4425884a107468b4bfd8eb62ff261cc2f506353076076833e96bb1df45e94a5d87720c624efc1ad1039247e1028019055923de101831491bf034c3ad8d5a91731d541e08c8519b231fa1ddc0c51ab50d7631c846d14ba2f8a0e5c75515d505761d88cef1606072a09ccd7d080a019a06dc05502ba036c532813912d60d1e1a48966827301540ae80db07760d1c1ae81fd062a03144a040558776015413588b911ee277c47a813909561c4c6e683f3123d22e61dd826b00aa22e446f8c39054607f41a1c9b7068625e248fc26b0776015446f82a303b2355a45cc139077609ac02a86f71172247c0418c1d03ee277c155813516b9307637b8978923f30e44bc48b98dee0eec135805506f204d44ef8978827330740038139095e0eec02a826b117204d44ef891f13b625e446f83f3054626dc0fe83438686269260ec007027212bc1dd805504d622e409a89df06a30d7c4bc42a9814634ea0aeca6512f2057406d835082bb09ac181864b046a079c0fe89a481b7057402a826b000e04e41dd800911be0a8c0fe8c1d1a720fcc516891f01b60aa40ba4d39877609ac46f8055054607f46e34c3792421f5260ec3bb04d6237c5328055054607f40df8c7713492dde3b589a0868f35044cd8347132d2d76264817096471e943d1871685430d644d2415d860630744d2815d14ca296202ac00702720eec02a82a1123d29961158c3682bb0eec003813916ee247c02a826b06f204d44ef815d12f1277e52b8c3886a70d7c4ef415d860630741dd8b7715861ccc3a180070272247c22f8d3904d60de453280c7047e05741a9826b07760de409a8b0d0871299602a85d70f461d1439983bb14ca23ec29785490556110c22a81e916ba2c8c5104dc191a62b2a591ca8f16c61e1447f8af116460d644d14b7796ee0c0c60e8dc907e6371a69cc7531a712dde15083bb18720b7404182bd1b822dda6e6c9791b970d7c4ed4dc992f226941a8c35113b5371e0b489a486a70d4c4d246f793b60d1c4db445f83fe1bdc22f4dc5944628846e1c78716492dde135800702720eec0b888b916ed0a86135800702720eec181805500a612bc581840b0c9a22e43d2818f116a105c5f582c905421b726e0c18f00cd34e6003813907761e742ec86f90f8930760fe8d3896bb285435889ea81a3116c068852c966f1efc26487c0805b00b460e47a785ee0c6209cc3bb02721e9c59b8b5c91e30fe44784dbf89d2144a363c315062e0be43634dbd88c61a726ddca43163536e635187849a1316b42ae8d089a6b11242af8d349b6f16b428c4db5953e1e126d9c7d7056e1f4a476c05f11d936c63748449197d34ee5278a5f1a7522e63d288b892771b5449d4c4b8a02312a6d7c3df136d36b62dd84eb0a9a0dfa161cd7d0676079c16184149ac703146b14d0783fa341a61bc3030c9607dc61b4d7f8f4a1b541c14ccb96f211642ba8cca946300ec08a47038e621d0467e45918f4216420bfc5ad0fe61e1c3d7890f154233142a58bb109d61dac2f889151046144448c88cd14622c9415b848702fe1854309807109662fea37ec6fd09561c0a29ec7790a792a263b58a8899bf1ca466f429b877a0a6a6aac76b1afd35462a58d508b2312b42c84cfb8ede33ea672c75b1aa921a62a58868977f1d5c6724075834e01d248fc303123d2ea65d48bbe984b0e646124b758ea22dd265dc795197536463a08d9097c71a945f140398d7600e26a4c76d1a9135b63bb8d6c97c31df45f0417b8f2205ea617c643185d2e3e3fd8b8e990f153c6434d838df2264247cc8f917cd2cd60308b3495ff1df457f4cbd8efa360a64bcc97197904ee05e813a9b5706b440d4da983c208ea446c58d0c19145631c84eb08da1534224868b111a14526d3c7310e7a29d26d2c0c91b47082418d4da19a4a04026cfc07d0089367646b87b0863b086418e4ce38c721a9432d4a6d8706063467143c3878629b267dcbb111b233ec29c4d9b8e7a1cc433a4ce984621dec6744d4785c2351a530c2e114c136661f982fd0675365e3be80fe8927151c249854099af17c42f68cd697531aec5d44d95885a1ef2339c6bb0ce5364e0e58cef0ba133a635b8ce89b231d3419885468087290411682d90086005412a404380c6010c5204d8f8ba217840334d8d9a7e010c12b440585fa08b4202833a8bb70f1c2ed87c29b170b84019825a8397072c21d429d853a1b443804d89800e004c687802104b619e415d86430479352e6a589209b0f1a9458e4d85888619e26c1c50101f2151a6c0c4d5035a1862601c6a50c72300a6bfc5f11a8a1c9429a4d7d867e064c19d4d7b8f0e1fcc3e94d79949e2f726bbc4eb0b7602ac6034cbf8f62245441188d5197d35d627e8a390e9a0c6a6b9c52d0a56110c2ce86591ae3235c3d94d6f8a5a14ac26184669adb08b4207833a994f095400a8258912f0bfc44b4c198e9214ba607c0970679291e6538538919f08c419f482f948e0dfa07fc09d01fd187617e83f307620cf419d822d0452) (ReplayFast.packedGroup 6 0x30c44f6895f0d5236a62d784d10f09052e17a80c5029534865d888d90a6a1c9439487d71bce1a2a3edc03501862ce43ed811499171aa45ff4c5d8fae1e4c4df89c3187b11b46aa4b8588da122a59cc03b037a04524ecc355133d053e550814e93ab0e940bf497d91d623f45d88c87140923ae2f88a0491c32ce419c4353882a0af412c417b918e232c5d88aa1153e14d43ec86830f0905e627487251916151a0bbc3551291053e3c98c5c829703d43be833f1c46387c1148d20805b00b41a9897c80ab053c30a402d9b9a01544ec89d512d6372417a85490fee1aac0a589d10eb615a42ba80cd13a6273c18c8385005a26f41db83b9129e27742da88eb123900b635587f711c21c242f8846d17fe0c840818c3d0f0a23f44838bb1111e14d429d802d09e6395a0a5cdcd00aa27644b586ab13aa1fdc6e4854902061e1447e88ff120e2a845278a5f119a052c4ee87870b5a2e143d789d30be213ac30a814f02f1052e2a487f713b225ac3558785120e233447f8a4f11fa2a845d883210206373c4a785af1b52274c2f884eb190e185430985130a2205dc68681a7029612cc41f884302f62284418878f1b6536a63aa82f50a921df407a856f186e334419e8479058a10547228197014636fc2a34055941e37341af87fb1b92152402a896f0eb615a42ba80cd12e2179463f85f1070a2ffc5c7896907720edc4bd8e2712892fa60d48be897ff36d4491405586be37344bb87fb1b920bd42838bff12f616b45c289711c4a0e141c683a5074625a44a289631ac61cc43998054970b37246e685490efa15bc5c285e5070a3516475878497ff0d7c3fd8dc90a921d546e78945035216bc5ff89710be213ac30a8cf3118e028c5508c7f171e0ee44b44bff86be37246e7894503521d546e689770ff60bd42a4877d01ea15bc5c28c3719a20cf42f2896d079625a4162878512c61e4c11d841511fa242448381d11c8a2a8442788cd0146351220fc2f5070a107c455c75b17fd107e1c288fd15422e3c48388cd0be21fec4fd89c1083e0e941d1859d12a6262406288ab1b8d2e1617a80f50ade334419e8479058a36a411d81d9062e1ccc39b8547170a065c1c084149a8b35ac6c08a3a986f1d5417a83b906320c5c0858cd103b2390a5b6c63f0e0e20cc61b4a8982fe16b420f48b585fa37645b6833c835f0b046d4405589d617c417e87fb0a92015445288b5047601a419d833f15120f5406f810b0e12121c61688b117622a142ce8a4f118e248c30986150a22351425981a119fd05e66d986150c2605e403881ae883f314c20f861489a3241c4668d8111fa2a8430a86130fae1f640d084d10e1233fa72bc831108603926d5c1a11b5539564ad8e5388da2542717c39d128d37363bd8e3f1b9a08c466880ed14721dec1188cd10222042c07a82f51c5d394639a864b1b46002a727c6af0f0939360d483a517d1392e2f88c869c930e1418a4e4792d230944a24e459c5a0c6a721c755077231fc720c0bb1a0938de47e88ff1542297c71c8e371aba28045c789c4987716bc0588c3a9c7f2d2c4ed4e3d91fa1e123e9c5f104621dec59287d307aa1c1419d874b171934866908114833b06740d2881a9117222c42d4d018be2340271dc955171e253271cca07171e272a71bc98b171e260a71ac35506be2592719c60b0a8d350e0058ce18ef6350a5a3cb4713320e244bf4bd988922bc45278c4f17b10e7e670839f134d38c655d8a149c5f2ca418d86b90eb615e252ec75514b938b60308189022a00540224aad8be213ac0bf895f13da285c0d485af08922ab430a4a878be22dac54384869c5717c45c78921124a297c44d848713f626246ae89f49c531e1c6d64e278352308a712c97102fe25ba685c4eb12422494527889b1a15388e0878e21837a2be270fc50101f202845c28cbc9c3b1d6c18d82091add30fe11882f50c9607e41614b778f3233e259dcb0516ee26a2567cacf0236032c5b08b3b00152c163b18a1b0ece26dc5828c3f06b629641188e1907fe0ce407a89409c37122c036802e96fb2df43f34e1986aa276a5d4c7390e9608c45d48b60977303d42b48bb89c2f2c344c84e15804219e2709c457095d38463ff8a209c1f34b44fc4b938eae2e4a57bca6b046e2bda6fcc2311bf22d8419f4e0d84620ce25c9c4631725382e051837e965703c45954e0984620d02703c23106820962109c46304260c12702ca230ed62812701c0171add2cb63a8820716592d6e2b48b5a8fbf1d1c3a2833d0fbe1502388c7111719380603384110bc137fe2088bd4966708a45994dfd80c6073a6fdcdfb0a96156c4f14dfb93e2154c4f0487f807a019a43ec47110fa21fa6fcc03504620ce419f8ca71a1e020c08a4ba98d6e2ea26fac0350d26046c041801f04a5327e65b8c58943f287c3b4876b14052e3634f8b8d0d2d0e7e1848df5193e0e7c4de4df59bea27726fbc39d070e25322e3c8050f2e171a6fac387139537ce3b18765140537c60b78174994f08c46538b609bdf1adc3218b9916c21d3a6f6ca150d5a27aa6f5c455095d37a6280874e9bcb191c3a74b5385fa2d4a22dc45b0a511ace35989ea960b1d9450245c78b8e2c1250fcde5143d379e10f83d5067137963b78a089bc707440054de1918a17ea36dc6db03cd315662a84ae9bbf149c010852a886310c419e4ddd88ba)))) (q (q (ReplayFast.packedGroup 6 0x14ac2318201153910963c389710be21fec4b78e250b5a1092274c2f5155625c42f887fb14ba1d546e78969063625143c983db171e06a44928d17113616742d7896f0a5214ac01184e909fa002c29b80df19c1107e10a8201083d12561da899283cb05243fd8a07074a079206eca0f01ba276a20fcb190015045e3be80f5184e2aac08d8d2108f1037606e8495083e03743fd867f005a1a9c08b8e3505ea1d6c18c838506be25a44b8897b171e155449089231916297c54f896d17161e1436f86a10d46332c4ba4117822e1ce455546a7883e03743fd867f005a1d4c08b8e3505ea373c18d81e906be25a44b889450f260f6c5c785f10aaa06a468b892119161674578896d0a52110c22c8acb12e9107e06e841f092b033471a44918c721a9c661441f805a0bf455580dd0ff636a41af897112f617c42aa87871c6a1d6c18c8d63070a2fa44a241e5940e2d444aa40dd883e03740f28db91b6a00b407a877d014638d417a80c5067a0f5455e81a906be25120f2c0dd083e079409b8db50ff638d46e78d4e83cb36d433f802d01ea1df4613847908d6028c2ae8e3505ea373c05d80c919a20cf4005821f03ca08cc0ec88eb082a04740cb84950922150462e84e906be25144ba85af0c721a8c689851281bb037420f80a3005a22d46da8e35018a0d7c4b8897b13aa251245ac2fd0cfe1df407a8c271bb20cf445a847904660f54203806710fe04740cd81bd1b6a2af63fd855d06be25ec4a287870b5a0e9468b8abd06fd03766da802d0cfe037409b841f01461fec71a8dcf06be25c46ab894481bb0bf43be80f5184e22d46ec833d08f20024003823303b2101c033887f01ba36ce3aa83b9062d107e0168db3083e00b471a82f5155636e66da835f12d225c44bd838d02fd107e17e8aab026e36d417e8aab0cfe38d41af897112f605fc1c283a5074631fc18a894512c61cc420f81fd01be22d26d9cda9005a38d417a8dcf155604dc6d98db586be25ba6d9c7fb1a9f0d7c4b4894512e21e4c1ed81a91a9d36a617e8a5d1c69348601b8b6095571df407a818b8236046403e8af8822f03d43be8aab09f211e42a0852b0a5a1634248860b0316045a62ec7510cf1207e40f87ae98472284473870c805b00b45114c2183ee295c1294ab98fea38a2544c5f10ff62a22475c1891bfa10521c3c38b070e252216ac0350fb60b54102822d04a500b60168a0e8367204c42b822482972a84690402d93b638fc0168dcd0296037c07a80ed02161fec17a8549036615d42f3883d0be223ac51c895306360c540d48abf070a308a475c5f10ff60bd42758c8717622a1446388fd12462a8c3c2895b1c761a8c62e8ac51b5120f650189f11472255418d83150b5e1d543ac8385140e28043c387af0bdb1a8c40f45e78ff60bd46e78353083e28e418d83150eb20edc1e48e2b1381107e2f887fb190e2ec454288fd12461e145c78c5d143a272c3518c8f1ac50d4e3fd8a0314720c6c18a8759076e0f245008e371b7106ce17a85790eb630820a7c8cd120d052e3fd8e3f005a37342a4814b0bce15d4020814f13ee280c2f8841f0f0a1a841a989c703662e3c55c895a86a727dc2f68ac512b6275450e414f805a052c47580410aea1fec17a8549083e1e1435086a31b6a06cc0a78db305ea1d5441e89f90ff60d4c55ccab9154520f63aa804105ea25641058b331c820c6a1a9c4eb0ff638ec5c78cf3138a028c5b4414f8ff620f44e1814f118d06ce17a80c5167204540d98e2111c20cd41a94db58ff60bd42a485ed140a2b146d9cdb313f6254c3c38e4c9b671fec2758da90f0e16b4212817e9b53257c50b8cf304161d64051831a98bb30c420e817e883f1fec2a488fd120e2a84466841f18ba20f471d8b8f1546270262ec0c51b9e2ce408a8e39036630c41ea88e0883f241c46688ff14be1fec2a485ed107a2b1456689fb12a6107c5a84acd920e233447e8aa10ff62a8c544895e958b1d541dc8c7f15d6390241ec9f1154625522f6c2f5018a358c08a87311c41179e71f814b0ff60bd4184802d1b9a152408185790a0e1d6c066831906360e140f481f90406082410584d1159a30dc2f385ed0be2278c4c5800b1402255404584fd158a06a40908785121223fc4278af11596338c221844708961b8c29788990b3a20f405b8154986f1fec501898f14261e1447e88ff1542297c5c78d5d138e0ee450e45e79b9a00b471f8309029615e43ad82f5019a0c6c10584d10ff615243c28e3f005a052c2bc875b05ea033418d820b0a9223f45d888d91542179c61b83d507b60ce44e189bf138a30f610f8c02986f1fec62e45e78a9238fc0a588fd120e233447f8af1005a15e43ad82f5019a0c6c105820903f207a418c87fb077230dc1ea833d00161cfc2f3819b0c2a167429784431596285261bcaa1176230c44f68c3d140d2b363fd82f51b9e358c71b878489a313444f486ad1425134635486a31599052e17a802d1b9a1df42b4856f16120cf423c814b09a217a42a38cbd0e6e2a9651c800b136b032418d44d187aa1fec2a489b513ee27844a986a90f0a1fec2a488fd09a22a842da87d713f61e4c61b89c0936b1fec2a489b512b606a42d78d170f0e1e4c50e8c37138d26d63fd8549136a249449188cd153e1e143548aa4936b1fec2a487d70f2636cc61b894d137e26d46d44db38ff6) (q (ReplayFast.packedGroup 6 0x26044b38cdb0406105c4ef4d2185ea33f46908317062a078439880c900160cec1af822912d1348667e835f1a1b28e4683896283c333f417a8317062a1cc439980c906760dec0f0800a99fb0bd40768ad50e620cf25b8c20116e1033e067895e99e733046308361126533061b0894298c30bdc6d94beb8f92106c5f54c3f876a084418b4beb86c22faa244c877115911ce244848f0d5211ca61bc2f51a052d3e3aa83cd169d309e1598688850f0a1c0a94bf7889a14625f5c02d12812fa60628d4c971f2b8c5c4c00b0192085418a4b339a82002a594c459083e0fda570caeb13e52b3656a89f695870bec05d831a957314ac556c75b1ae9079606681e509fa0c6c1058e1c951323ec2574a879642276a508c3491371283646a88231712144220bc7330e721cd41358ac307022fac0c784169417028c18a49ff818a25724fbca39062923ae57588eb041227ce54b89f291d723ac18b49f394660c624f4c3cd018a279418a8209152d27963aa8cfc93bf390418a49578d6e286a482cd0304060f2c475cd41152d22de3aa83b905ee2bac52e8da514651b1e3aa894b0d8e0f3456f8a388d8f1d544a583cd15be1b1a41ec37b107a0e02269c4c50dfd129e38584a711de134c40e48b58046002a42ac993071a260a41ec18f028520e652e837b062e02ec3fdc0c914691c960648c608a1f0bdc6b1402d805a276a152c50f194a19720f8c1fd0549057e0f8815e805b0d2401689b68d4f0bdc7208a5c8bcf028c1b944e98342277a1a3c6f7068d127e2b48a04803b0074233437385ee29720e7c69b0d2a0764660417b83d219720afc4510cb9052e1ef83db135504e62248dc0826f112456541179ade008c29640b587aa2fda046c4eb0d5211b43c288fd11fe2ec452785390a6a144c2888181011a004468680b5107220fa016c02d1445037617a814b06a60792016c9db1c7e0bd406e802d022e00d401d814b026e1dec1188cd1027203b461f800a8297010401a80cd0eb60c6c0fc820b153a35ba09bc0dd022e00ec71f82f5005a05ec398873f026e02ec07680a102320c640c2815f039d04de3be8731008200d40138373026e1fec2748dfb05ea127c0a589f7001627a40fc8aeb0d5a0c6c1c28c37018a340c556414b8be21fec35187d30295127e6fd8a0313e2278c51c86a306361e1405180c511fe35e44aa43738efa1cc402082f504160c6c05180c5141e1fec6fd8a050be22fa44fb895b09d633ca0bdc0dd022e00ec71f82f5005a05ec05d80ed15f204620bdc02d01ba045c02084790d4e009c71f837302f604de50689f313ca27fc50587f9026e1a8c23684490f0a122c42a890482f7010401d8035093e17c46fd87fb02f627dc3e989e082f737ec3fd82f517aa0f540bd800b04522c2409c80df150e271a0bdc4eb0be237ec3fd817b0fa622d40058c2712a22c2406f85e689d33484509449f808237ec3fd803505ea002c58480df0212179c41e4373806a0bd4105875906e60c5a08bce3f05ea0374016835303ca045c24f86b914722ca224fca0f05ea1dec11884e908ee22dc3508cd101be0cec1a98ce103ca1fec6fd849f0e4a38f224fcdfb13e2278c51c8a0104a61e1404188ff023e293c05180c517ba25520f2c0cd0eb60c6c6d28a26822f00b406e8e3f03ca045c398877d141e11ec17a8da508ba1a8450285550ff61e144fc88fd15422e3c48388cd176217c43fd8c87116a037c08d80c5159a2b144a6445d86a6127c5998ae0822f079401680dd1c7e0d4c08b847b08ba283c502855513f217c43fd8a2b0f0a23f44838bb1154223346438b8f1512037c4e48a211612390a08bc0f5157a045a0f2c02d01ba38fc1a982f503ca1cc43be8d43141a27cc4f289ff14721fe409b86a909d611b418d83170f0a028c06280c9070a23f44ab800b17622ae411485391422037c1dc88eb0239350e3be8dfb140a286c5f4c7fb17d227aa613c0a3018a33cc4a8414b8be21fec17a89e10f0a23f44838aa1119a2e3c45a89bf1ac6052a0f2c479005a037471f83530d4e079450689f313ca27fc3fc81370d5211b43c288fd17621a4406f811b157b2c2468241e5805a037423c86a71c7e0d4c3fd8dfb157a28540f28a1b184e27aa0f2ca030d4618e40f24abd85ea082c3ac831b062e03241b9c00b0452225c32382c306e6079a1a9c0bb01da046a0f2cdfb0ff60bd44f889e308921e1447f8a4f15e2297c32e81e906a625545ee81e501461d5418d435385ea03146e78abd06a534866fd8a0117d2279a689c6a104b525ce2ae89d88fa71aa42368972829f18540a787848e4b17c45d88aa10a6e1c943e94ce18d6e2bbc5944cd98082116435d849e8297254472a86a902952cce5998ddc99972ccc0054be98d522fa2475c8eb067131763ed800a984f1a8c5f4c46d0be225ce4b9878488bb010435d8b330942127c22e800b16c203b408e808515f12af607680b9023527561aa89a292e7052c47e48b58a962a8a0a5cbb119b2052a353c0f5184d037606e8a0e89d30bd4212c0f50d4e2aaa06ec9db0ff6037421280a306be25dc71a80bb018a032406684e9128a25bc4b889731aad1a9e6708e4089d303d46a144258ff60374016835f12ee38d417a8aab12e217c42aa84e912f61e1c212875b06360c641c28be9128a0edc1e4896912c62e3c4908a5f18b22c6c2ce89750a52) (ReplayFast.packedGroup 6 0x39623684eb0abe3694072831b01460ea42c540e58abe1aa40fc800b01160f8c07243a989d6028c05d8ad9096e002c50b8ab307522bac0d2898d070a105e1698426833b1aa41ae88fd154223fc578890910f60bd45038ac51402373c6818aa9138618e42248acb17c625544c58793195a07d40f682851ad6205c0ce842687c720fc42188a110621114036408d85ea25040268351011a0f8c10587591b4a0c6c05d89eb00821aec66543e38f0e2fac1f1837f082e15dc0208353142a257451c8d5d018a326418a441793ce25446ae83e1130d0f8e33f890f122a2a8454f8c530bd20f8c515878487c70bd42a4854f07c601041a98a050efa03d455e8aaa87c711e463a89e2811b0d444a0878705ea0234105875906360314354835d11fe297c1bf895c811b19fc23e847906a208fc3c3830912820c840268beb0d520d742af88fd121223fc4838bb1154221ec5788a5f111e314c3ea8d6b06fe17a4383841708460704062851509d611b429c808d01be16dc08a8027091612342248c6307c60b4c03883a3084d14565008449159635740f48be91315108e4ac895508922f8c23685f50bee1b9c036868e883b11241af835d12c6251447f8be915e205ea20bc56d18e90f8e4ac898d07c3080c5f4437f874a29e21aec55f0f090c4e275854d1ba10b960f48a0a851f007c00541558d4a14520a5c7d30d5211b43e88d1d0f0901360268b4a812b12b43d28c66809b0f7c1ea804d012a052c49889b905ee1d541dc879d1071025602683db07aa2fac17a809502aa0a3c67e82e514720d7c4b442e599fa0bd41728c7f14ba1cc419d835f03b228dc4bd42e5803e0d7c513897b00161e740ed837a851f0f541ed831106be0a3c4b48a3901da0ce4121822d11050a3e18883b910da25ea0aac93312860dcc1dc879d1abe04c600f837b013228d204ac2f5009a0dfc13d83db07aa04c404a81e1062e1d544e5409587aa0bd41ed8beb0f92106c1af8095139625a43aa831b1b4a02ec0058229112e2bf439e877d021603c4083810903ce094c5fa82b905ca021c256860d0c5a1eec319409585ea0ee44bd8bd3140e153c0aa831b0e621d6419d8095142e087c1188577051e28744f687851532300a0aacbd305ea032405d800b0452225c57e873d021603c4083810903ce094c13782e5101a021c319888d0c6904c649989430772105a026cdaf02620dfc20e842108460f6c1ea82f502aa33f41af835d009a31fc398873306760c4c1bd861e8627076454981e904ba002c104897516361ba4430404d87aa33f40628313009a1344575894486bb04c40aa835f062a19544ff415582621e1c1bf841d08420f8c1f083db07aa2fac20d835d06be05543bd893f1302082c0f48783076e27144e38b1b0dd2235c453478386221ea413d83d112b2354c3c1498192d20edc4a2493f86221ea413d81490b760f443d7891511aa1e0c10589788f0707a43c1886d83f2082400580ed067221b4121888394e604523c1c97512ee1ba4453415586220bd4184833d067603b40ec8a9302aa13441db861f947225a2268ca37128905560aa85bb0f5e245454f8785121e2ec419e80f501be07a4268861f12ea011c5b744d186760254118857709a10d761ea82f502621ea41bf827b07b62fac20d878307a20d7c062896906361cc43ac833d067602544e280f5043e08c42bb828f0dd2270c4e3835d137d1e0e1db835f12ba19561ea82f502621e1c1bf841d0842108c1f183e117d616ec3d7890f122a2ec44118a9f009a0c6c3988759067a037c07a81550f0a0a3c04a897112ea187c27586e9008e144432a8b0e8c3f25c44ba86910d461ab43b8428f8aee37b20aac33d01ea15242a78971012b2f5401d81c9023d01363c385bb0f5e2454411891b109e0bd41f183e107aa028c06480bb02b60554025804d008e1624147877d0ef6002c50181d101290a3e19e80f5051d1626275854f0a250a3e4b88129912e002a04acb91103a205c2778129012a226431f8a7e82631e1c1bf841d07be0f6c1ea893312620bdc14783b7125216ec3d7891511aa04c40f4835f1256082c49e86e9114e24fc286c77b17e504c620e878707b624cc1bf828f076e24a42dd87af122a2a7c46a88231236213c48788d905ee0f7c49883d506be24ac09880a306361cc43ac833b127a08c4374893f0d4618e43c2850d0cb104c61af892b07be24c420e842307c60f841ed83d502b60554025804d008e2e4441688831112212409885130a2e1e0c2a7861f0abe1df4229846f0676087c1188b1d127d04c62c484ef02610a3e1ed893305ee0f7c498827b083a10841ea841703d20d7c495820b127a2c6c374891b122a218c46a828f114e097449f83790462365a20bc2f7062e0c54398873306be0cf419d837d06f624ac04b818d0452337464184ad02850dfe1ed83d506fe105c4c08d21092a272c1e58982892b0ee424a498187be052c4dc898118c20dcc1d4820f1465105e1ef8931125a250c61b835f12550dfe1ef83db082e350c1bf814b076a26021bfc3db06fe2722514c0f1021230821bfc2f50f0e10741ea83b5076e251c2dd87af122a2a7c1af896317a6262c275854f06fe1e140518d4d0636343410580ed131a38345144d4d85ea1cc43ac833b131a08c45144d4392660ed4496441787be0f6c1ea87c90836250469086f70296))) (q (q (ReplayFast.packedGroup 6 0x1a2a54cc2f5067523b6476870c94f309cc4864a7386163432537c4fb095d0586180816094cb0774183498384be0da24bfc6e903e6338a4a3c983186e25a21cdc945186e251a152c2a51c5e25fa152c3a107362522019c5ab0b3e0a92012c033040a00922cac5950c1920e641c8c8f134d29761e589908927151c2498478946f16ac5fb44138312104a51ac409067528ce17a8203062d28c63238c88944f0bd44db44ed89da144a07cc0f916e528762cb8ab694271ddc44b4a0b8db23372501c7a314450bc6178826116bd089e11381e693ef1ab42ab878489a31d5456a8aeb09a203144fb44d1929a134463049e58eaa26441e58b27041e2b5440a439d873a26924efc04d13f1271e49989c3131f0bd45ae498188b21d5c35d820b0cf233343238a90902b002c0fec1fd132116ce40a88170b6622524bbc793024a17cc5898d3c92c70bdc4b146e58dda1b9444c48d783e6235a4b1c3b714dd256e6ef8ce4927f0bdc1db8bfc91af1ba4608401d803a119c26282a688b7032c22d452988c6032c29448cf8c7235ca445c041006a35ba441c0c9042a0c6a026c761009921b635486a313cd218650380f5128521563bd88ce81330ee417b8d5f0eaa0c5c18c8aeb003e0264005413198c204c41b948439c2a29d241fc9e5018a0bec686831490731d443aa89a28d6f22dc4cb44158d6e105218fc2310ef61d0c3a3831f171920366e789448ff3222c23747838f1e1e0a2adc55b17b11fd63bd8e06868f0e8c1a341e58eb60792373c5570dcd1a3e3ab868e8cab1dec32a454b8a9630ea2fac54b0be91f7e3bb8dfe8b171ae42c5457785ee15da22fc75708bd154e2a98d0a8f9b064c72241798e3e05e23c1c76916d91dae3fe8d08868f0e941a347038eae2ca2373c76f19151b563a58e508d4b064c716468f8ef637ba32ac6b71bf1187e1068d888a7f1df429f45f78fe62d422fac76b1a0117963bd8e088b6f1ddc3ef458b8ade2bea0aac76f02a903de18080f68aef1d6461f43138ede0c4a2a6c57519ed145e3b78c0283e30ed40f845158fea357225bc7f31b8512560e38a3088bf191c22f448d8eb22dc2245c23f0bc911763bb8b5283970f040e54445877a23da212c3bf0e050076263801c88470b04677441d969e0dca20bc6a1145630ac6f644158c862cb21f1c03b04a50f26394851687530bf43ce8755077231fc1bd8cfd0ff631821cfc9930406125453289de86ff080c4c8437781be1a421a3c41b071a0e7c42a83e112990c762db86e70f550b0e3be831e82671bfc36a82f7070220f4002800901320c72067c95f017e033a026c361009903de07b8133014106766878d8c809b1fe40268b20811b106c1a340738076047a035cdf516c101361aa89a5128201345f587c90a0e106c17a806b00e60d440ce8a1b0ef608c419d833f1afa03b420b8b8d059229cc20a80670e2e2c8c25685050c1a1d3c3aa880d13d615dc623407397d611f41af808d00e6067423b817b99d2286a039c75908fa0bd45f587c9083625dc3bd817b00e625ec0d282c306360ea454942c38c861dec17a80c901762a4c0058235058505ee17a83e280e71e1c321877b0eb211f417a87c9083611dc4b88073063631fc54980ed19a20cf47168237082a0d944c0837f121e24545508a9f0faa0d7438286a10d2901ce05180c500e62512046c2f517d61f24283841b07920674046817b0ef608c419d833f1afa03b420b8b8d0592105438b8b23095a14143a78755144105ee2af82f51426280c50e84490d5a1d546e7835d12b623fc5278af102f5023623e8beb033a11dc17a8787011a1dec118833f01da105c5c6869b0e0a1a843ea837706b9105e39a864b154902363c3855f1426280c22486ad09d60d7404688ff12b6297c6ae83e1131d0f262af835f05ea2fac4bb897508921ab41ae88ff149e2bc41e4897b0eaa373c4a2817b12e20f8e2b6842482f713ac56d8511014602bc05285b90b4e0c6c652817a87931ab41ae88ff14be293c224855f06be11f45f5878706fe35744a2841d12c60704062872917d20f242888d0d041e16740768c2d008a04521d4c0ed19a20cf47168237082902362dd8cb706fd01ce1d28dac80d70bd44a0804d17d6141c33f808d00d60d7c039875912f206746d2847b13d615dc02086bb08b906963ac83b918c2039656a8a9280e72fac17a8351033a01cc3c98a210eaa3694072857700820d4c51c8c61139103963aa89bf07722b82039c67f05ea2fac51087551b9e340c072857700820d4c5158a0509d6153c3c288fd121223fc550887b149e1f546b587d70e0e17d42fb8a3913220c6c05184b712ba01cc55940e593ce278c4a889870d4613ac2a7878511fa242447f8aa110f6293c3ea8d6b0fae1c1c0398c630b72113428840738742069420b406b811a0bd44a0804d17d60d44354835d0abe23f448488ff120e2364550887b149e223c0ce80e504161d645f7831b070a028c50284eb0fa611b42fa85f707c612dc5f5860f0faa35ac3838ab30b160694213807300d612320cec2f50ada1df407a8aab16123902072c6a906ba23f446c8bb10abe0bd4190819d09d61f4c236853901be0ea407283e38e461f3434340e58bee17d423684eb0d520d7447e8bb10abe14e45508907111e23fc527890910f62fac30787d51ad61c1c07243a98e621d546688c3d142d) (ReplayFast.packedGroup 6 0x34ac3c24ccd85f2001c0048315062e1d6c06c4ccb8d762f0a55cc75b157101ce0e3807296a30eb45a847038aea1c0a29ec6b90a79330e01d825a98b7393c5e088fe9837316c0d848d785ea2c0424a8a6b0ba2306c08a43a78fe20e9c351863911ad1fd635c80410fe932de3f88dbb13ed32b615b870c994f32cc3a7439387262912652c7e90f3e19fa651c5bb1b61326e23a80ee91070bd44414c998ad22aaa647c6f1178e0a8a645c5e5183e071c3f547cb8f961e12644c2f114a9318e01d811c8a3b10e43dd843e8a371d3439f851b0a3a318c08f803b18cf17445ea4c638e7e1d3453581c707f62f5262ac229112e0d041fd85d1167e29ac03b80810fd5311e535811c9607192c3bd82ff0e9d2b3e56784791a590df6581837c988710bc5798c3f81e20ce209ac43906fa04d45794c118462095a600c391061d2fae0668ad6948f1b7c23285a5144128d65d888d9148d061e21e82bb030e2e92137c0c913e5089e181826f044d24ee17087ea8c6318c450748f5801209ac06d883c91e31bf44a048a58ea630023d1c4f90ef21d3a37ec34f136d0dd60a88d9685330d6c4d241e193920dd40f0429794d22692134c34f128107864ed83f903c21e8c14c89a505ee24ec1348c1109923152134c9b711e20bdc1fc86fd052e09a41a7843914d6250237ec6fd181217861a6897885330a644ed43af868a26921bac9db13920eb44d2829987f205a40f0c9db05fa07841ba84ad053235fa1bac3b3075e1ddc38084a9053228d4486429985fa1e8c1ba829914da117214cc09d08b907863d189db043a2fac13d81e114422fbc2cb8d8283c3276c47a8beb052e1e8c452821d05fa24ec3bb87a9053226940f088471ab217840b086fb0952050a14cc9db053229a25f5c8f505fa24ec3bb8a3599ba366214cc2fd146a24ec47a8cdd05822faa0f0c77705fa0eb447188f1153224ec22e8cdd01fe0a640f04a55872a295261ecb6101ea1a4a513cb050ece289c4d24c3b84561a62605ca230bff17fc5074b318efa2f8407a856d1c65286e60587b08e5b1c9c3968c068cff19fc59840998cfe0262388c7111435085e10b8a1a8c87190c50d4aa99552286a12bc25714352dee33f8b7a892719fc249439f873e286a18fc31f1435215642a8a1a8a1b143450d4415882a286a381c7031435122e33f848a8dab1b5450d4c3799c2286a0e7c1cf14352dde5bb8a1a8bcb179450d4c2f8cfe37ca54dca9b14352ea65d48a1a985b329c50d4a8f8cfe2a3a50fc67f143d30ae7068a1a95ef2bdc50d468f8d1e286a2c5c58b14351fd63fa8a1a8cab195450d4b8d971a286a29ec53d1435164633f8590979f2f3c50d4c2199aa286a60fccd3143530666178a1a972b328c50d49019202286a558cb9514350fde1fb8a1a846f08dc50d422f845e286a115c22b143508d611a8a1a88eb11d450d470f8e1e286a325c64b143508c61188a1a8ee71dcc50d47798ef2286a35cc6b914351dee3bd8a1a8d6b1ad450d423b8cfe08ea38ac67f0e2908f633f823c8d3f1a7c50d46998d32286a34bc69714351a6e34d8a1a8d2b1a5450d47138cfe1c4a515c67f14551c6633f87188c93192450d447b8cfe11ea35ec67f0d7911e633f84788d7f19fc35f48e385ee0eb44714a498eaa29222d2c755156113b62d284ec982320145cf4c038b76207a1a5c94112f20d2c4db4bf787662d4421e8bf585c22c0a5f9c04101ea2ecc5808a6a97df1ddc3cb83ff100a1f9a5f5ca6b145914862908525023d0dee1f982fd06f514de2f88bb1154214dc25b80df07aa0cf2583c1fb160d043e535810f16012fa62ba8cd897b3010412d419f8b5e067a5d9c56f18852df63ba8b4316f92e3e1e38cf0853f0a7c00d821a87630ec41f98150966700d46b44ad789f215a4295478b85f62b5a2d0c78b0b421eaa478c2f711e1210e18a83170e96210a1d4cad5171d0ae656a8ae91a0e2cca14ac30b0eb609ce575800b0412035418a419f833e18520d7c295057209ca04cc2f507521e746af837b013206bc6cb4b41888210f41fe8af2945f16ec2c440958efa0cf42f08af3112e058410e8bb3012a050c13984a9145d25de05d8b4087db0fb44bb43e385fe08a41f187de97a303b41808b390fbd0fd61fa84ae9783297c57881ef161d2dc65788a5f1781114e008845295531dcc554465b8e3a196a12bc0410d72095a321c64317a12b3e02085690efa03d456741918b2e06425b7cb0505d21e4c5384b6d841a362a077c50101de150a5b4c3ff131d2d4e1ff80ed06792ad63988ab496a3110421d81c7160529563c9836b16be04940938a548fe71fcc6a584b68d631ac43748d9c969f1cc460f40fd820e025c07e4217842e07645c648d391a61962597c79319352cb6386868896530be4597494f876e253a41bc8370f612c9e1d587b28dc31e2437087aa900f293c52f8806946b1ddc51a4b2387da0dac0be87d68b631ecc2d88894963b306418243eb85ea2da2158c3eb06d20ac43ea40eb895212b437f4005800a0024075821b01760452358c6b119852c4e2da87fd103d03e617a80f894e71d6c5398c84961f1ba45da4afb9b42046a388c22f0e212b6659c8066958b34dc68d898c8f5f1e1452187ae957b0bd46d147af8f5e1ecc3c68d18956f2b2c4e24aa98f3e33e2334c6690e9d00b60e48a6b00592a963b2846d0d52)) (q (ReplayFast.packedGroup 6 0xd6c3fb826d12822b1c0da85d50076131c25e82e1011105c60bd823115fe11da056c2311535010e0728979031a27e44d28b15046615745e587f70ec21d1c3a1804306b61e141a286a1036a131c22b84bd0bb61aa44a08c8b136d010e58a80a9041a07ec005818d0e761d1c3a18171014602b405882a3036a131c2618457097a09d421880431be224a2151c26d02d105c63ce8171015207a44848a81068a2c5410681fb0016081c3ce873b0e8e1d0c187835b081a09b40da84c7097a10c4496838f126509b6122833f01da2502072c0a9041603944bc4233901233a2072c3c101521d4407285be82e70f0464240a9854626943cd8799095e13140c6879b0f3a1cec3a387430ea21bcc266867b0cea115c25e84c308c20aac1ac835b04da028c13a8233015205cc494423381461e5c3cd87990f3a10c4119896f038e02c416d89450f6a05d213ac0a3068a314428f83c717ad09b61558169098a1d443a184cd0de619ec25e84c306b20d6c1a284570bb6118433a818d1796250435084430ec21e5c3cd87990f3a1cec3a28747086225bc119806300c2071c13a826d067e0d5c59889710b2a2b6c52788ff06ba1fbc3fb863084db1d1c3a180ed001609b40f342338e761d1c2e8833b067a03c407680670466002a2edc9af126e25b4218c76d0ba905ce1e385db02e605d45e284308bab1cec3a38c668a3f252c05889b085b71d1c3a182db01e203d40768595001618c42bc811f04da01140f3806304e90b6e39d87450e8e0cf419f811907fa0d5c59885950af218c2156c06515150aae3a187510de6133426287990f3a1cec3a383c5055a0aac16d8b0d178e35f430d44c593b606341e1c9df17950c164ef89da854706344fc87470ea20c5c1e08bcb009a276a136c6bf046906363cd87990e861d443278b9b031a2a0c33d418d969a17543a887990f362e6c13687450a5e06341008aa684db1e6c3cc8745003e12bc2ea852e831b26941ad8a590f321e6c5cd8743162a0c1410681fb15ba25043cc879b17361d143a88ac90a5d05c617489c881b7138424d405381b60f0c21c83fd0ba2014c151826d0df612a4264814702e102062dd8a4f1436146436f8a3080fb082c3ac818d16860b8420083f907fe1d8c5b68d3f04b608f403e808103960be46698aeb0c8e12341c2842d077e19e453a84c50a4a148c28f8a3d0c6a1d3c3ba89bb144227244ae85eb8f1a2c4a0c6cb430d421aa4515820b0117351c4f54011936e0ffc449818d136e13ac2d6855d0ffa1d8c17a877716ce35b454c82291812037c10f8a2b0f0a23f447f89071762236452788cd190e303428885e90bd6028c0088c7f062a1ccc10482410fda10e4382871503361a24361800b0c32190404584b31495224e0c684eb0b5a15743fe8385077e0eb43b189b712ba272417a8777153208a4602878d1282207c3ef8b530d421a8c685460785c22bcc16c8607194a2df2237c3c1100a169421d843d05b22e9c5bd87e8831b26dc3b182f50eee2d9c6b68d0f08de0b8457982db01f606340ca898b11c62fbc24089c3140e10d41cb8c090f5d11be68782f50ec611bc675875918120fac1c280a309db288425cc55d0ffa16b4449878488df343c3bb8a99043e08a417a8d6d0ec6157466a87ef100a1e1447e88ff11b2293c52f8a210b5a285450286390dc22d7470080f90d1625040058a391b161af423e846f110e34742768d3b0a3212e44504d1d814602ac298895c9a331ecc0f48e4899ab335421d838507820eb451087af8aba1ff42d687ae9a1f1a843518a050eee2a6411482f51ada380407c8d0b942a2db40054d098ad60104563811d087e03cc5794d0789c20734319403f85ea07e411488971afa1744579803f04a503f607e831a9a0318143f44cfd85ea255c1058c090a1a08c4214825499f3082c5614cf7958e04625bcc6b519662de2677c62f010a18aa674c5cf0f8533961048d408c3f0f043aa8c0919ce255c0e58dd705f6187c0054ce38b961f0264dc3951911052e3b4814a8fa71da43e942b18f260ac2591c79316452cbe20d8dd2941f1dbc6e844d1847e134241fc23f107d24ee2b78c9a8edb071c49d460f8eda2cba1a3c7a9068d00b6031802c88b715d422d45798c1e15e22bdc60f0af5178e30785e28bbf183c2ef45dd8c1e1772407c60f101d139e30784e689c7183c271460b8c1e182a304c60f0c1118ce3198a0e8c5b18b4507462f8c5e283a315c62b141d18d631a8a0e8393072450741cd839a283a0dcc1b9141d06ee0dd8a0e8bfb17f450745c58b8a283a2e1c5c3141d15b62b68a0e8ad715ac50746278c4e283a311c623141d137e26f8a0e8c5318a450744e189c2283a310c621141d180e3018a0e8c0b181450746018c02283a2e7c5cf141d136e26d8a0e8b9b173450741c18382283a2e9c5d3141d18963128a0e8ae715cc50745cb8b96283a0e2c1c5141d15c62b88a0e98331d443798c1899c3155c6e845b19a6e16c266ec7d10c2912862a484a081af002400380d699b31d6c17a83bd0631324e4438c92979b29ac1168bcd1601335616d83bd087529ce13d83bd14e53076076845c854f2f1c153472d86023072130c77b1b31075e31c86e9072e1e342dd8a1b197e36c460387b10e5a236c228891b19be09840f681d69437297c52783ab0b76286a669c2f903f20c6a38dc71b0e46) (ReplayFast.packedGroup 6 0x17c419086b9025e2ec45508d510bea35943ec87910f1e107423584710e0a0f0430f88870d320dc4450822f0b5e12c46108319062e028c10482430b1211a424e8823099e147a097c7670fee15541a4834d069e0d140e78171079611f427585f11146231c47e8785025e10745928921124a226c64385f5064e11c4419888711122204229859f0b5a16ac2d7889512be18ec522441d8f0e1e4c4a189cb14960eb456a412f91461d9c3fb855506920d341a781cf02e20f2c27583c1025e1e4c1b885af0a26028c18c82fb15050dc62688929083a24ca097c7670fee15541a4834d069e073c0b883cb078223f43c288c7114611f427585f1164a249c490892510ee226c64385f501c6038419384711066187c44388811092114c2cf85ab0b5e228409786cd0c760dc4268893c88a7144c28886130ca212cc22943cb89d617c44b5893511d60e140bf89dd19020f2c1dc85af130a26f43c982eb1aca354468b89271146069c43b8513015e326a0b8c1cf09d61d9c1a485550fee1d643aa865302e2275c2ed89dc8ca713ac1a685550fee1d9c4ba897b0bb71e1c2d68d51114623f448785110ca61e120b8c7310e6a073c2f887f70d72176c47e8bb1154217d43ec846b02e1176e3aa8759039e13ac3b3834f0aaa1fdc3c285db127a250c3c385ad1aa2228c48785110ca7194c3d545db8d721d540e787f70f9201042ed8a85124637122edc7310e6a17c464385f501be11ac34d822f045629ac7208114839f073c1d7875b13f1073e1a281cf13490a860208575023d073e1a4834d069e1fdc0e785db125625ac56a82a1075a0f041c2894512d225ec2fb8b451ac9176e0e7834f069213341a489db05f6030418d820b06161d9c1a285f10fee0a841e08a21070a314c4908a5f0bee2e2c64b86e912b11336004893913a2176c47584cd102226241c287f313e9073e3b38349069a0d3c2f885550fee14cc19084b7124e2484492892310ee297c4668a9f0f0a073c1b486d5127227444fd8a3911d634e41c285f712a51b563fb86d5126a250c51c8bab1266309449480d30a611b5635080cd0daa2ab45198b990a9a37b2519ca3911250da63fb892b12de25ec4b580cd0b662a4c686836912ea002c58d82f916b116ce5d58d391c8d0da60668a93002a25d457d86ad0aea25b20e7c6a10ece0c84178892b12de25ac4528a8b07821d2c3a0874d05f20c5400581cf0a9a11da178c7f714b224d44e888eb14722a2c1c28c8107960c6c541898505ce0be43c982f11a7a0da4005812b024a049c131800d14aa16cc5194a598f522a6c5458a589537133449c44b79aca12dc5258a83151624e44e884cd12dd2a2e06680d5001624d40e5892a95070dcc4b489bd14b328e41364a4b92f6277451c8bab1395224e449800a948b25ec4a18a17134e277406283bf19cd28ee51083cd134928ce68b8a3180e2184a25ec471111212f23afc80916821d7c0dd8af3087528a61de8a330e6211141018ccd045228a45844a1b8ac61e12130c23104c101ee17d8de880ef01ec03b849c879302bc22883c902bd270e535811e93771ff42b186ad103d26d602089ee86eb0fcc1ba821c93171aec58548f38efa17444798d8e92c72a3c3548b12926f0f0414a4273861609ca496cc7b14490c4e1df82a115d628e4641853080db11b431c844911fa23fc4838bb111b22bc444783130d22145c343806d03020ad45c388ec921716bc59348f98a2607442778a4a91c72ecc07a802d15f1196e68c865a8c7b1bac5f245a78abe1ab422486591a6a198465487290c7a003c05285110006169c2dc8898898f1d5426341738eaa05ca449c2f90635219e23e86ad022e15245898572908702ec07688d681ef03b405c8b3901ee019a408c75919f11f4e1db8c34816302c428c47b58caa03b461b467f8cfe340457940178eb232cc4ab820b0cf2005c0108b33098a047c69282bb17491e96571875915aa2e220a7c6a9029d1e0625988108b1f0bd4595457b872e29120a7c5e90c0220042b181a9029d13fe3be85c50b1a13fc2c7854701ea15ea1bcc3ab196d06be2ab87f70be21f4a0c2c2f7087610f45798b35030a1ccc3d2837917562bac0d740fd81e603f4626442b87aa10ac214811d023e037c1888d33065506c60d88a3a839b100c5a18af3039a11023afc5d1039a2d0237dc12717f11b1e21d843d03762bca339c4770d29182e0628bd68bb70ef439289f288eb11d4360459583760734033451f9196184a266c9fb157e131e1e088ea898b32cc105875912ae1e045de44c38eea18043f340ad8ef602b225ec8e90e15115e2e285cf095d0b6e3af8b050eca0b6c4d48a0903920bd407a8af885b72c143b289a9141215b416d443181ea2b1c08e8c3d007a17445ae440d819a1d6c08b811f1c06305a1abc5970c150b6e5f382f5058603d45558693017623e2155c4fb0b86242a151c215136a210c17b83d085430efc56f427585ea1dec3a7426d87820c5211dc963135508ce0668b28811b0d54046818d8d8e265a0b8c7050d29010e02184c481cb018426f86310c6a15b4306404381ca0a84021408983b208ea021c97901ca2d340218b150e861d4404480a988ae19ca044c9a502d22f2c3b080a9041a07ec00583c7070a2c540f4818d0f3a1cec3a3874313d627e44e4895d0abe0ba4058830f10ce23fc0b886a90f0a))))) (q (q (q (ReplayFast.packedGroup 6 0x17944e480fb140a00cc2868c1f067e0f541ff803b01da288c129879316d628e43ea89a50e0a0ba45c6863703be29c400584eb003e27e42b98072806727ac05684530f0a23fc52780fb08ee05ec50a8a0504c227242f2823114be2bc44848a8105ce1ce43a682f506020bfc4d2800b001a00d412981e9116a007c00d820513220e3c587830f144200cc4fc81170d3a043c28e832f022900ce5788a4f09d6112426580a70a2225742ce8033078e07140ba40fb84620b0c07a8aff01f60bd417f8ba916022bdc4fc89a50016285461e87db0ada2f7c4ae44538ec61d9451382310586281207dc2c301ea2bdc5dc40ad9bda1aa40bd87b5015a19545d4850d08ee00ec16480fa884b158c2aa89eb17e6281220ecb851409104e3ab820d08c62c720dcc1c90372019a208c20d0015102e2dd895c8787141c1e1439f8eea15b426187e319de0e7c31743cf84f60f3a1f8c75319c50fbe3f187e7073f104420582c908250de60e484e10c650dc6270863486d318c43178ae509c9069635087511576069433a86770d52191470989ea86531c3c511432393be288a18bcced0a55070e2b985cb14f505c65728c72826306fc4ae40d1868a01564d2813100120fc41f483df0be215543fb87c90ece0da402a80d109d60d3c191832902e2321c4588bb1118e23f43c28317149e1e1c2d68833038618544298452862f27744e5831712bd034602a89a506d200241f483df01a20d3c14a40d186e203444a6895305ee22aa068c379138226fc3ad8bfd0aea1d340688a9686f324fc4fc4295927224cc49f892880ab2694098800907d20f7c1ea85550fee1f2414a817100aa27744e583ad1016061214ac00906520d341b4813107de0fc41f483df0ece0de44ee89cb12f627ec1d6829486f317c42aa87f70f0e16d41bc88c71192232c5d88aa114be2a7c29d8d7b0f561e14362868309790de62da87870be215543fb81c30c260de45d88aa10a7635ec4158771113a1a0c26b8785096a31c21bcc787121e1eac25a8bfa86d315543fb839f083a01541b4837880ab16d43c385f109d605fc6a888a3118e015220ec13114410da600483e913920e141cf813100120f7c2f885550fee1d9c1d689dd0f0e16d42fb8b13121e2464194836886f327e4098875b06160a541bc834d12f50de61cf800907d20f7c3b3834d12d625a45d58a931a1a0de44ba43cb92d2251449f896e873f00241f489c90f9204c4405800907be276c1f4837107aa06142f0437186e20eb44a74371999226f21b4cbb1119a14ec2428612864f0b645354317901605720e7ccb312ae2e6461d800a826300241f483df07aa0ebc0e789c90f3a0bdc0988d5e85e3083466541c3946218520d2ccb30ce9067e3098617034e1702097c95712f1003e5508bb10be21ca429a87230d0a3312004c12f0a66003c23d834f069a0d141a485550fee1d9c0e187870f26067c3c288fd15420ebc3c98787157e12dc00481a5099a0c2c0e7841d13b9073e1dc83c113790696495897b0d4e25a20cfc6a90d46067c41c89791456082c0d28c61175627720d2c911034a24ca0e1c12f0a66003c23d834f069a0d141a485f10aaa1fdc3b38b25124e248449289230dce21dc52f88cd153e1e14351819f03861d544bc82f105f6133418580c107820c6c10589d683871a8c23d8321038624ac4b7896d12ea1d6c066857508b22c641b441c3928227ac51581a597d227e20cfc99f125e25944ce8be9134504be1a285550fee1d9c09781a5134e1e1c6a8819f1c79069609785550fee1f243b381a50f0a23f45508dc4834b04bc007834f069a0d141a486a3033e1e1c4ee88390839067e275800f0be21fdc3b38b251242249444d8c870bea0c9c340883282e30d3c1a683490fee24ac4b5897b0ca61e1c0bf87591aa20e144878ad5152616ca097c34d12f20ebc3b387f70aaa0d241a6834f0eaa0f2c1e084eb001e17c409788a3118e23f43c286a902e22484492889b190e17d419386810f0620cc3c9879106e216bc28886130c2a01c43c04171878213ac2f88d65164a1f641b887910f1e1c2434185af033e22cc288861500e23452097c3af0ece1fdc2aa8349069a0d3c3aa83cb078213ac00785f117622a846a88c870bea35943ec80e306e21c2434185af0f0a23fc4838a4f119a1444309861500e212cc67f400f868a003c4d240e1949e1622007c1cf0ece0d241a2834d069e17c43fb812f02e21c8c3c387930f2206944ee897b128627b44e5841d073e20e422489f70d5a23f447f8bb1149e2bc464381c30cba1964070800f0c7906960b88793025e073c275876706920d341a785550fee1d541e583c1034a187c1b885af1bda1e1447f8a4f0a26179c4e44171825e073c275876706920d141a6834f0be215543fb8b251aa2248449288a3118e23f444d8785190e17d41938833084a0c5c3aa83cb02e225e2212c4eb0aa621f422943178b5a16bc4f6895f13ee29120b8c61f1bd904be0e784eb0ece0d241a6834f0be215543fb87c908fa05c41e5812f125606945928d511242249445188c711fa226c3c28c870bea1a84193846b08e220cc44388890c6e2204229859f0b5616bc44a89450d8610945e741a5925615543fb8793083a25a42878373034a251405185af0b12293c47f8bbb0f0904be3b387f70aaa0d241a6834f039e05c41e5847d0a0e) (q (ReplayFast.packedGroup 6 0x174401d825304b608a419986a1022a028c3c288ff1442293c5028c1513f206de517895c834b28bc7294027809e20242b98ae50ada043c2a487ef00662bcc1708c43085e03c45ea8249048e04540db873d0e62028c013813d9c2a369a013c00d0ec628ac3c288fd11fe288452789eb140a28bc013404f821e00cc027813d15e60b8462180f111e608a4123811519da15e209ec00d009e11e400e810f006610e42e883fd07fe00ec405825304b608a419983350d7a04540218751027a002c04d874f0cc619945ba80bd0af213fc598413d8042006447284e3098212fc5ba404f97e615d4020801d021e1524019804f15e60b641708c43085e03c43ef8bd50452092408a873d0e6228144058173014603c400687630fde04f45158a23134a27e40d2867909d6240c22189c915b6003e3c982e91146003c538413d8ec61fbc3c288ff149e04f413cc7db1825013e2ba8bf3008200740068763021e15243f7841b08722f6412983d50ba20ffc1f983330d4208a424a880b02e61e1447e88ff1542293c502804f02772dac4e4404f98de27f460a8278803b003408785490fde00cc1908435085a2d7400e80410aea2b945ec849904a61a8411481df0fbe2d9c40287eb01da013c09d8a04809f013c005413b8ec61e1447f8a4f13f204ec0088a2083bf1d8c3f7880b07820f1c3c288ff149e077a13cc54b12c1077e502813d93f204ee4ae854b13490076019842d16ba15243f7801d0a0e15e43e3880913d6015e5ae8385001a1d8c056835d11fa23fc5108a5f144631642dd8a05004f2ec4006876308da1a444ae80df16020cf457e87db0e7e03dc005401d886a00340ef801d02221af412d401d83be00cc2168b5d05ce00742bc8809036d00762168afd19da15cc216833900660cf439f873115fa2c045ae8435001a1d8c08785490fde235c08a8495004e00d4005801d0a3a14bc51584430f0a241c447841d13d50076033813b01ee0f4c02b852f08ce0074255827880af03dc033813d00ae12ac15342e780660b9a09ec0f7014204f42f141df885a10d401981df04b600ec0888bd51b360b9e3dc81b683bf00cc2168b5d021e077c173833d067206dc5d1824b10120454291857885cf077c019842d16ba10d4087800d01da03c4088810b04a62c1c116833713f215cc3ab82e70a4219ec18f851d0e86191440587150fd90c7e2c6860885cf104c005429f81be1d8c43089ed08da2a94394853883bf00cc2168b5d086a00343dc866b0cc606dc07881110216094c116833716f627e42b9880b03be1d143cf87a11511077e3a787ed09f618220dbcb67101602ce2b989f8806700343a5873906020bf417f8033036e094c12d8bcd06620cb4350843f0872047408a87ef070a15246ed80b30cf61b7c3dc81df053e1d8c3c288ff14be1eb43c68d291381077e3dc86df0a920e143f781df0ada1f1c50f80a30f0a23fc52f8a2117160b9c60a896085cf16ec40341df8f72028c1c2876309d902ce0068217001a0bd417e82ff070a077c54780a30a921fbc35082e70f0a242447f8a81149e0c7c1c2800d0d7a202c1e283c7134a0c3c05981f3132102ce0598958863f003457a86bc853f34a44fd421795ca1af20efc5490fde1a8400687c7100a1af45f98575185e1e1447f8a4f14be075c4e08c1512a630944fd41d7814612e460a8a07134e152c4af41b780660bfc17e82f50e8e1d0439c82e70e9600345798341036e0ff4078821f0492349c08a81df1bb619e43b18c1519da028c4d285490836272456889f912ba28541c781f30c7228ac18781d710ca288446c88050fc9077e57981b7006603c408a80a31a4e1d041a082490e721d2c0068b610196030c010867914461da417a89a505fa0b9c006841b13922b444fc895d142a1e4c1c781f30c720c3c432886b14e2298c2758a0517e615b45ee89ea81672fcc572854b140100ce1808d22801b08c42f2800d04a600d401d8b61183d00362f2800d007609446168c1e801b00344218a38801b077c0e3806300d21ed40f482310ef60a7c28682c3067e0f541ff80ed001a07dc32582170e2e12b436886d701660c7c019432f9346285c4e2898d08ca21e2019c26108e22d041e980c7023e15cc07d8032863f14343bd875316ee146c6ca87c48167179413087f50a0a2c0c3ae89eb139228544d28a05006627e44c882e90fde0e3c5c7832f12ba02cc53e84ca801b08c414f82c30a1a0ffc3bd833f01da0f540ef81c700c601a43da85e504c21fd445a800b001a007c00d820511ca047c18f8717095612b42718bc50ae6188c0b6832f93d6272450a89a5140a288c4fc899112ba0ba4265848919350c7e0e3811f16761ed4118877b0fea0c7c5c687350c920cbc37f84e30c52188c5a087bd070a27ac50a8a051446264465b8a20865f1d2439a84bf09be14bc2bc429f83be071c18082ff053e03d4242429f85fe0c040ef81c7053e0cbc242c28f02290a7e18082ff116a077c0e387b50bca1fd46158bad08720a7c3f58485051e047a242c10b0c5215e427184bf0d39077e3bd8c1f0ba21d2c39c874d06020bfc61588b501e203d4033871103be11c63f780338fea27ac50285570065077e61580f50bca1fd421f8ac7020e043c2968dfb006603ee3fb8a22814f094c5e6803b199d00ce4f580ad08a61e1447f8a4f11fa2a843bd823104c2) (ReplayFast.packedGroup 6 0x2904535800f001a2b3c058805b116a02cc104820d003e006c1028033024a037c0788af300ce0964472821f06660cdc5d681b109c612a425584bf0c121c543f687331a6106c650287ef034a05e64ce898713ce27bc1d3804e8253003c0ec8b3f15e6031e1fe8c3e816702c4005405b801a2b3c23d80b1148229ac2ba88af1a4e002c5798b3e8047003400786a1049e02cc5f9847b004627e42ba8d2f00b6126c09481790362002c03980c7014603ec06e81c707e6091e0068763001e07a421289a5139225740ebc785147e009a0e3c1c7175a10e444b880b0f762d3a0d8c5d109ce002c25f8b4f112d04a60068bf308f615d424d8d2f158e13842e880210c4e2d3c094417987fe05563bb812880b734bc2ba86bb17e6003c122824f0d42110c45a8b61092e11540e881db03ee055402d83ff1425016e6978bf308fa00343b1800f03d20c8411f80fb00b6071c53585d50ba20abc58082cb0e0a1c4c2568a6d02f2286450089c50f2615545ff8cc482f31d8c31c8acb11a22bc446c88ff0d0e1a243c282250aaa1fe202dc0fb0aea03740068763001e07a415080a3018e016c3b685d1004210e440583b302f210943c24179921223fc5408af115962adc4d1802712b105560068ac7024a349c29080c70c6a18b402d87c70c1a1db425685d100ce1c4c165402388f6008c00f89f90aea116c0928073093612fc27340b3816627e209ec77707fe120421f8609158d02ce09e80b10166002a09ec00d001e083435e4125958e15cc08f40b3801e07ec05340b181da02f401940a78d7a0032036cb01188d00ce5808a6b0229009e1748c00803b003c121803b0ba20ce2007c01d001e2fcc4f5400f801e281200ec00f140a0034058806d03ae091c08a80a3023a1524053822900662b3c3be856d16ba0f544fc8c150fee11f423c86a90ec60d7447e88ff12ba2a8452785af02f2144a007c027144604940068033003a01b405381d7048e045408e800f03ce15cc09e83f3045227244f580b310863412092c06d014e075c1238115045208b413c40b392ba1e4c00680a7043e075c0368247023a152400e8b410066045400781e70ae604f4214825b0d4202cc275829f1246213443a80a30ba201a41ea876f070a106c08181550e56190431f8b5f06d604ac09281b10562097c3f88991078a28820d8c82d10562acc42f88510b7206c4132429f88da1dbc54288dd153e283c3e5868c82ab13ac3b78aa511b620cc17489a48167091c03681d7023a003c059413d8146087c21f833d049204f44f589f902aa285209ec7310e7a04f2123c0a700da007401d8247199d079e0208ae6801f00343b781d7014e08a400e806d16820e1401381e70082047408a85490aea288c07d89f909d605fc5108c1502e62fdc4ae89a51392003c2a541e78a66075c03681e7053e174401d857902390a7e0eb80a700da00745d6843f11c2091c2bc8d2683cf079c0ebc0a7045a00740eb41e7814e08a4036801d03ce10fc2e88ced0929079e1238ced0229029e00e806d1682029c5798429187d075e0788333175a019a058c027144501b61938bcc8043008421f4027803a00cc3ef83ff175900866938af2803b0034019801d016208b453581d708f6009c010806d1411075e07a8c6311e501b629f8a048043009c0068763003a02c411681af014629ac114803300da079c07680f106660424579843904b60e143508021001627bc06587c7100a278425c89ec80430074058822d035e00cc535802700da079c08480f115e6096c350833308720e1403380ed001a14cc3b182290fde00843e388050aaa33b43c288ff149e002c06481d713f10086299847b0016032c01089fd0936153c0ef84e083cf2d9c4da811c80db009c0068763003a02c411681af14d608a410f87ef006611f43548557034a037c5b3811d0d2600ec125800b0ba22f5405e89fd1b4e1e140368a18834b155c23686a90ec60a7a013c00d0ec60074058822d035e087c3f781e7004e037c078810915e6096c35081a508da155c14fca351c790696058822d004e00740d780ed0452002c065801d016208b40d78027021203c4579825b0d4229ac199843900ce03b400681e70a6611ec3e48229043e06944f0800b0042126c270855503bd069607680df0ec6028c3f781030a9e1e1447e88ff1762236451a8a4f090e392c2c485e91012167431684e100160a7c06181a4804f0074058822d14d6047402089eb016208b4535801d023a091c01d85d1087201040f387c9001a06bc11487ef0066155c013805719da27e2153c8430015099e020803b11e6278a0f3c01d016208b453580331882047401d88f3140906be5358073172e0462058c03305862814190800d00661fbc1618c4304aa1a841298041006a00ec3ef85d117aa1cf419c80df01da2f3421c838502121cc418d80f100ce040c00e80b1035e1cfc50f89eb0f0e1ea41c287ef0aae207c2ce80570a5627e20d7c2af143e08fc50489a913de002c236855703a2089c0f38785139a099c47e88ff0f1a26545d88a3514be207c29d8225072615f442e86e48163106c496873106361cfc21c8a1f0d421fbc027886113c626841e388090a3a1ee44ae86bd0ac6286c2958ba311fe27c42218a4f0b5e02c2027c9eb1442009e0d78808803b043c2a487ef001a1d8c00e804f0ada15cc40480270872))) (q (ReplayFast.packedGroup 6 0xc6555856d01ea140407b80a1197a063c2cb835708ba0512013c027005b001c4ed4027870a1df407a8b09004e0d941c5838d071200b41c38031168d00b611f802d107e0e6a016c993019e23da013c38501ea08fc013802d05ea22ac4ef8a2308ba251c1a389ca805b1df407a8b09005a26645a38df70063007416a800a805b0e743be80f51bb208c45678bd3080e1014033803b08ba2c240188b05005a04540198953009a2582019c77d01ea2c2460a40319292305459c4027870a1df407a8b0904f60e841d18027168e0a942028b11182a2b62013c0f505ea22ac2688b7313be272c2048a24804b1d546d2402181920082011c75b187100860288024803b0c041618501045a03da007c0c90eb22af2006c6a913d5001e006800f000e010401081fb10da00340038041003a037c07a8109001e0934086803b0ba210fc21c8385004207740fb81fb03f2090c06380671ada094462a873f02221cc408b802303b60b2c38287ef0ec607a40138267140204e41ae40278fde1d8c2a7878511fa33ec236817880471d8c4f089f113ea27f44c48cb7009d00860078007003a03b400a800a800f003c013800701ea1df457f803316120a3a003c00f006201b40768007051e001c018806d01da003c208803100e6175408f81bf033606bc007806d01da001c45a802300421574006847b004e031c57982590d421d8c35e849b099e139c25484ab0016050c1028057027a20143f78785120e233430c85af0b5a257a02bc3fb0aba1d8c07d87130f0a0b2c4838277119a0bf41be8619070a0ecc2d78056800f0084018800d08f6009c0638af30046141c007800703b607740fd807700b606bc03983fb1ada0b2c38984ab08d2139c24d405b804e031c5798259001e07ec0fb802300421574018806d01be1a84006876303d2041c02d83ff01f6288c4be878480ef003c0fd8027018e2bcc05382588043009c0638af304b2003c006807703f61af40078031158e047c03680ed0046141c03b81f90e4200840588a0480432b1c08f8021168217440b383708163008c2a784eb004e031c5798259001e2b1c08f806d01da141c0fc8721076207ec0fb80a30d4200343b181e90fde20243e38785065e23f431c8a23134a2dbc4e44077801e00c4563811f003e2f240364031804e031c57982590d42008c0068763001e152408780770062210c18080ed0e5a2c04019833916ce1cf4398873b014602e41f9871901622b9435e82070cda09c436e80b307a62d043f7878511fe288452781b7140902ce40481d68163009c03b803101da0ce41f980330172028c063830116ce210c57982590d4203ec1234077801e07ec0fb810f0a92009c0638af304b21a84011800d0ec607a435e8ae500b60f541ff83f301f61e1447e8aa1140a04ec511405b8ec60ce421f843901be016a018c10f0a92009c0638af304b21a84011800d0ec6003c0f4800b041a007c102803301be00c42e88217087e10e402dc7ef070a1e1447e88ff17622bc452f87ef1322281450a8b0f1c9631e45104031841a00c424c86bc804f003c114802701da01dc02d800b0412269203bc00f045a009c11480ed051e06ba02dc00f048208b45358027066610fc07a80f100ce08a40768337004601dc05887c71012016a058c507001e0904114822d001a15245358439087e02c4005820d1456077a058c309001e09041168a6b087e10e4114800d100a02c430481430166317c1e940b3945a24345058544816312b43d0800b0e2a1fb41028a1d14f20f4a03bc0230a0e003c120802701ea0ccc11480ed116a08b40788067001a11ec0858a6b087210fc19b82450c3a0f1c02d87c70af2127403b84dd016212b43d087150fda064418f816c8163051c2ee816c80b710fc007880b0c52002c018c01b11c9009e1168a6b0452008c0078033023a028c00f802701622d040e38c150fde174403483f307aa152400781e9001a00c410381b100b620244ae89c9072202ca02dc549001e0fcc0d887ef03d22884634840b00b506c61ff8a2280630c243f7822d14d6003c120822903d2003420d821b0062093c3b181b0849f1fbc00688091456091a0e3c00f003e08a415389a48163003c0198311038e02c44d241c7801e00cc1888027085a0cd419683f307fe007c12082450452008c28381c715da305400783110e42026c1e980430ea21d3c07d86670c8a075e22b87bc838f08b45358c5702532d8c51040b1804e10b41f9822d14d604742a48033014608a4011800d0ec6003c0f480b1182a04a41038c570363285c4af89cb0d46075a094c033001e0c4401185070452009c60a8721013610b41c285d100d20cd419683f307fe0f5400f80a30482091400681e915da0f4c02187510e9e199c32287bd1446115c059c9c90ec60ba43c9830f10ca21ac4ae899110e62a845318c9b16be0ac43eb8ac104c6356a058c00f06220fcc1168a6b04521ea45978c1507a5009e01980b116ce009a058c00f003e08a45464027801e00cc1168a6b048210e418880b1004e2692058c229182a257202bc95512c205fc4af4027867a1cf40078033045a29ac120843906220e1421f87ef023a152400f80a3048a008c0f4802703ce202402b89ed13de16ec02d402783d216bc40583c507661ee457681b5088614644568a81004e272202dc787105d008e01189f90252) (q (ReplayFast.packedGroup 6 0x1d8c356856310021e1447f8af111fa2ec45508907119a18e446c802f0892111c236868709e2145c15a81570dc6229c0f6844b0312221440985c109e6360409c82ef00bd062615a885703030d2411241579142206444c88e7117613a438685c119ba3552046c7630ac620043c288fd11b22ec41a4805f8ec611b434382b5014e06cc42d84f300be14e40c08ce0805f18e435687630ac620043c288fd11fe2bc45278bb10cba19640f481ef03e607d40f686e90dc61bac04681a9035600bc450881309ea06240ab846d09e106262cf851082af06240ab894103160d244a5418b831627ec4f4899e831728445ad8349136506264bd8971125625145ad896e82af00740c4402f835606b40d487630ac620043c28907111e23fc52788271c3600bc236848f0c220d240ab8177030e062649c892f1252034c0114187803a25ec4068e3482ef26e40c6896682af3194288412d825a00741e58e34825b0a54497408f856e309a046c6390d5a1d8c2b188010f0a23fc57886590dd61b8c374865d05120a140f681f503e607bc0f488fd11b2241c466888f121221ec213834906c20f540ab846d00a204b442b88e702ee023404785af02de206445d81790d1232b468887d109aa067a0bcc2b3044905de1ed83d7044a2cb2096c7630d5a158c400878511fe2bc431c865d03de19643748289050a0d24484887b084e0f5447e88d9120e223c0fa81ed06c2055c23680510dd61b8c14081f303d221cc450881302de02343ca82f3025a0dba0b7c5a3011d01464bd8cc100a226e2046c361011a05b60b68e3500a224ba0b6cc61138d055e0538e1b1052216a047c8010ac61d8c3568785120e23346c088fd11b223fc5788909109e06a41d086190c2a1bac37186390d5a1d8c0ac847f0cba07d4145815702b6161c047863c82b318e46c38687056a2c5c38688ed11ce17bc45041378892157c28c88ad1152213c529813717c607d40f686eb05161bec0ac411b8232367c08d410f85ea1d2439f84f909fa13ec54986750cf62e6c22c8463001611dc35f8235021e2e0209ac0d30d3a2ff2059c0b307e60bf409a4055932e01544d04167845e30a20b0c56b0c02130c6838b42829f13f427c8100828f0c2c005403d819a00f44e1413d8c6a1f74316413b8ae20aaa09cc6c907cd044e2e98ba082230334150410f8db21a7a086c75307e21f0c3a2879909a6149a084c6ad1436156c47f400595e6093400241078086347a07bc3c10eaa31fa041c0430105036e2758ae500c600f40198a67023d033e5638ae5086210f422083ff07fa17440438379111a18d2063c301190a0c543988c0e8173061c21d40b386f60bf421b816f05820dd202dc2310d72016a058caf300e5029e343868b056a0892050c54d00150226323898a80632b9401840838ea2329a03bc57319ed012e025804705d63222039c7c70b2a10fa036c5510dd235da035c64d0db61d3a02dc3fd0ba22bcc61940578bfe1714318404f85ea15b4555403380ce21fc0e480db023a11ac1bb403186660b14033887f00d900b617a818a804f03c403282f5004e00e4018802d00660c6a01cc75b13bd00c60138031006703344ef40318312009c07882f50f9a04642ba89de805b0ce419e80890ef5009e2c78a22803f0d9c393836c803b281407a877d003e15bc00e847904623344019401d804e2814028830115fe08b401880bb003a007c2b4802d06aa27e401c8948804f281407a877d1612002c50280f5009e1f6c013404f940a007c2b48051005a103c1914027940a007c2b489f9005a00e40bb8a0501ea00b4013801f009a258422e894d0ade254402d82f5001e009442a895912be1d8c2d6878d137500e6502801f0ade27ac02d85af005a0d54502804d01ea1df401c854700a2015c4d487e1009e08c434f874b0585015e17a88551446013e3b1814e807328143a687370a021df407a8b0900163694019cb4b0059007e502877d01ea2c2400f803301de002a019c01f140a01ac1618231159e01cc3be80f515f202140de8aab02260144041805b005a2c2423c800b0a020d4c6258763009e238c2db80331455007e502806b058608c456780731556044c10f80510106016c01680c9003e096c350807718ea11ac23c80390ec6015c47e88d90d1618e44ea407780a201cc0418a0500d62aac089801f04b61a8406482c304622b3c3be80f515f206f402d802d009f17a43b1880100ae241c4fc88cd0aba013a035c051140a03d4196806a80e7014450280f5023a1a4c020803b16c20b0c116823100ee019a02dc051140a1df407a856d00b62d84161822d046201cc57c806703ce01de0cb847918e901ce01d806d8392047202dca050ada01443be80f50d2637d40e4832d15f10146502877d01ea2d743a680510ada2d842a086930c0607244704051940a03d46158acf067208b410f8b5d0e9a1df40b0898f005a2c2402886390ec62004351805711fa241c46c88cd0d1611ac5f08d910a9217a402d8aa300da002c3ed894880db0d54016405b940a03d4615802d131e2b3c4ec4057900225cc3c2405180ae27ac2b1805080af28145ae87390e96263c0168b6105e22752028c02d1002281407a8c2b0ec6263c5678339045a2d743be8161161227ac23c800d1436364448385e9119a276462e8801009f2a8c0bb40338d76096c25186710cd1) (ReplayFast.packedGroup 6 0x277c1a48a230fbe26da0d6cae1077e276c4ef8349144626dc54b87de8357173455c41658c9e06ac4fc81ad134a1d6c556852d0a56222c2908165035f359c65041ad835627e40b4800701ba38fa0d5c64f0356047c01a80411bda27ac22481af136e001c22989db06aa06b20d7c4490ece0d140d6c55d134a0f844c881ad0ffa16b437487850e3a234a0d6c9a5144228ec3aa8ae08357141c0df8b8313b60d544ef89a51446067c59041a1944228ec3aa8acc833f0bd46b6419b84160bdc18d419788f2150a0c8c56909f20c5a0c7c0bb0889063653b810100c20df20c5c3bd0e4a08cc4f94189942a03d4094411d823a025c08f406580ca100c1568072830f03345498c16830725741df89a483032e7c59b85de82fb1f1c0e686c682f3234457888d911fe1a2c3c2846b094105de108899082df085435a8bc282db297c527844d0cfa0c720acc4f909fa2a7423b8aef011104fe09f822700cd055e1d58bc082a7172c3e241398ad6180468341358c020e7a096c56d158e13e420641238c921de4368869f08ea1a5a07ac75107820ea205bc651141902c61cb83e90f66243c48d887310c6012c149409983fe2642049c46b044101763e3807300ba1f9a048c7f10ec217b458d408f958e1f1c21f408d81ea1cc439c833d16ce31b4471407585d60fa45af405f8c0a02c202ec60515e500be0178a6b08020b6421d4051887a110420c8193057a019a023c3c1158e202421e402f887a11042018af2803f001c1f98261052e0ee404c40018ec61ab42b188010f0a23f447f890711b22bc4466802f088e017c0d4835f008e0b3c16983490002007c02884a5031a11fc0ac40518c721ab43b1881b10b220744628ab30dc6229c0f682250a2e1a2438385fa803f18e435687630ac61e1447e88d9103621642238907119a23fc57886150c2e168c23f8ab3014e1b8c0f688a68003017c0d487630d5a158c4008785120e233400085a318f900063b186ad0ac620043c2890900be01741b083550692011c16783a103520d7c017844b088e112448388cd11fe2bc442788fd11b221cc31c847d08f20144343868908da11fc30c86170b6a05f400086e3114e07a413e801f00e90006450889510ae20ec112800103da02dc14388a680a31d8c356856310021e1402f805d008e0b3c1d081a906be00bc2238449120e233447f8a5f15e223f4439847d08f2055c028846d08fe185c2f9817d18460d841aa83490dc61b2436588a706da07a403ac075011a0074047896e80a320043b186ad0ac61e1447f8a5f005e111c02382cf02ae242402f805d06c20d541a483a103520d7c2258af1109e23f455088d9176221cc31c847d08f2361c04886e3114e07b4028812303650246450885711ce029c38681d107da35544ef8075011e250c497893315220dca047c01d1a5a25c2046ccf3125d01d609a89b880bb1084023405183da0a0c11281b302a6215c048809302722282023c05f074220040d487630d5a158c3c2890910f60d7c017863911fa236448388cd084e023c0238d870a2e1a2423f84830316185c03a81830fa20622023c6ad0ec618e42b188010f0a23f446c805f074206a4484887b084e023c1a4835f005e112c2238907119a23fc52f8863025a07a432b81ed044a216442e88c300a2206c0238075031e0a4424188990d961a1a028c3d506c20d5402e83d9011a01440b6813592ce24c435b89aa825b1ab43b186390ac620043c288fd11b2017c1d081a9121221ec213808f06920d7c0178447120e233447f8af110c6229c371816f1142215c473817903a60a340238ab31a22060c656861708fe1a1a02fc35f005e110c224805f026a20043b186ad0ac61e14484887b005e110c224805f02ee0b3c31c88fd11b2023c0c081ab11fe297c578897f0dd20e8c5da857b03d204b41a489b1132e08ec4a54181884e0d7c1d1813482ef017c0178449088618e435687630ac620043c288fd11b223fc52f8af102ee1a241af818110ae04d440086e907462ed41a481ed044906063b186ad0ac620043c2802f11fa236431c81770d0e0d7c23f805f088e11242218907119a061c0c0885910ba064444c8dab031b063430c41918ec620043c288ff14be2bc454f86390dc61b3c453827f1a3604d20c0c56310021d8c3568785120e233431c88fd11b200bc224844700be05dc343847f030e0d7c344844b032229c40cb84f7000206020c3c885030e22843c4878f0b82186430981a109d237820cbc5830afe184a0c8c1d505da08920c3c5850b02184a0bbc35f10021d8c35685630f0a23fc52f802f088e055c02f8449088604d61a4835506c205dc0c38943127224bc49485d9079a04d20c5c56310021d8c3568785120e23340c784a50c7223f446c819110b2062c47687d10f9e0f7c30a86170afe11fc5388d8703aa029a0c5c7630d5a158c4008785120e233447e88d90c7217bc0c586150c2e16042bf847f14e207546c3419191d22e44386418f9b0213540c6c57d0c2d062e0c183dd0c2e11fc0534189903a37820abc27b0c9e1ba428a83a30b422b14611405f8c721ab43b1856310021e1447e88d911fe297c5788bb108da13c402f84910dd20d241d188a70b6207b442c80a680bf1d8c356856310021e1447e88d90a2e18e42368687056a2ec4278802f088e112448388cd11fe2bc455081571962)))) (q (q (ReplayFast.packedGroup 6 0x100403e8069047a092c5ab808110e2236c195842b0ada28142c4846d154a038c451868d0c7e21cc4c188ec80e7157c10587590636028c029895d0b7601cc50284eb069e301c4a086df10223694047800b0492123205fc05312ba16ec35d8d47168601cc502854f09d616246038a630dbe19d431b872e80e71f1c30086070fd20b1c03940ab8b7618e437487b1121e245446c8a71104623542d388a703da07d466f4011817e1d8c05f805312ba27244fc8001136e001c4a08011016a003c1ad89a5004a285405580db043e04241ff846f144212e402fc7c700bd042631c805312ba2724000800712820d6c4d280ab0ac2288c3c9805702e60f040f4875f0b5e068c3fb8785021223f447f890711b2293c46686890d1628dc30a870719ad015e029805712b9036e029895d139227e400089b7000e250400880b5001e0d6c4d280250ac23234511879301b622e402b40db939200046468a230f26001c4a0856100a6257457f8a0509d6036c51081291809036e2b080f70782025c3af83390b5e068c3fb85f11ac102fe02989c913f200044db80071282004405a835b134a2854118850d10aa323402d89eb089202fc45c809701ed02fe2b0805312ba28840948cb8816b0004003808b128100464db8001000e2504008808b85ea0a62008c9f9136e00040038941002202d45104011936e02fc4e48001004a014c4ae8007128202ac2b0835b0f1a1ff460289a510d21c7c1058cfd140a12e4008896311e61a8404540bf93920004012805312ba001c4a08561017e036c510878d0b76301438f84eb06b6207c50289a50d4223cc1058cfd1a8e003206dc001000e02d44a040bf8002001c4a087ef00be04a405acdd705310216000806b800e29a202fc3ff1ada017c6244057944204a4601402580a625741ca8391073226444d28d031441003e6f68a2b00b61432000c9c900a625744ed83550716269401288010352000439887590eb61d5401c89f91442203c51183610b5e15743c68c25155e25041a4891b122a17a44db887b153e1204229878507aa105c16684268003276c012800f00ae2c8450a815106aa269417a80cd01ba008c2ba8203147227ac4c880ed0002215202bc00f142a276c029895d004a06a44008355134a27241c589f906c216bc026894114460d2447589b705ea1ddc00e87df08a63694299803b00ae30e40f48a39021203b439689eb10aa045410f824508f628ac31c808502f2375432e405786c2250400e877706aa269405180bb062201aa007c9db00a6257401281a910020d544d289c90716082c02b89f906c216bc0268941144620441a489b70eee0fac00e800f014601ae005858907c6225c45682cd0169015e4ed8355134a082c1a489b7004603340a8402593b60d544d289c9004a01ac511803900ad01ae1aa89a500a625740358a211c2202fc39c87590eb628544fc83611956250448789151762208c54f8349136e0074229858f033e1f7c2a789f70372036c4f540bf86aa015c4d2406b86aa26943aa805786c223ac4a0402593b60d544d280bf13f20d840268941144605a41e18803026a14cc54382f5033e1f7c0dc803b12ee067c0dc82f50fbe00943bb87551472002c61c83e304522c2444b810b010e04f402b84570a0a01aa09aca05003a15b43ba8601098604d43f18a4d0b9e0b241f780670c66064c0f384e482d3276c1b0894106aa2694029895d13920e2c5108e1107a216ec3c68203069226dc00e845305ea163c2a7881f0fbe295c3508cc2817f276c05f815082cb1ddc511415d8c9a212a05fc9db06aa26942b9805981ba2c82029c0591282014c059c36113b5014e0b28059128206844d283bf06261d54029880b1b261bf2029c1a1134a0714029805912820efc0ae80b30df9014e0d089a506261d543ac83bf083601644a089c902d2264456884450406320c05f80530df905a60b281a1134a0c4c3aa812914421d6450a805912820efc0b485610e72288c3b0839701222c6c48a834f153e26dc3c2850d00b637b20d0c05914d102ce059873b0c39059602c8941053201644a0836113b605941ff86fc82cb01644a0816513f20d844ed83bf06261ce43aa8a2102fa0d3c4db80110a1905960d0816513b506862838059128206841df8298834301644a0829902d327e43ad81ae82cb01640a8c3611281016602c80c5015b02744d2405980b202b44ed8007136e0d140b24059815a276c00389b7075e02b44ed8007136e1d9c0df805907c20efc69c899119ce07a451c8a1508ca0c2c00289f902a233c40b4856d02e205f43128a0513d6288c3e98cb7072e27220b4c7ef0f521d9c2a485ad101604241fc89eb139215bc3c6839705d615ec502876b10d2245405bc0b70cbd02b6590835502ca26941f08991074601642a482f5015a082c51c8a1517a203b4511809110a902b600e853308a602b41aa89a507c226440b283a300b2008c61c831513f215e43ac83b71822285435187ae815b0d540b287ff134a0f844c880590ae607042b6817113f228144f58765069201344db8a23015a2f441ae8a3911fe30e418a8a5f0eb20edc232857b139105960d089a480b3016450a809d134a082c3ac853118722a1a02cc059013b0d544ed800702d101660b281c1023e00ec01a8119134a0f840d581ad0e7206cc18a8059013a28e20d9c3bf13b6) (q (ReplayFast.packedGroup 6 0x2144d289370eb629cc1398a9106222884094899103a208a40ce86a10f0a207c47e890911fe16a42de88731542209452f8b8b1a3611943728cfd1702211442e825d00062c8c1588b5f06de2acc112814b024e053401580e90209000e0048011136e00bc00089eb016a017c04289a515221d6c1398311126e04a45108a231392009400389410ace1d84114819d0d421e1447f8a5f17161b7c11f8a7313221194648844300a625743c9881f0b7a16a468d88a1113e221c372885d19fa241c44788fd11b2074439582f3014e000c2368029140a11cc479806909b100be0008011136e001c4a0808b000200444db80091392017c0128a23005e2a4401fc9a50002004401dc06b136d00be00080071282002402980d7039607e45148089007e28844c88a150efa1dec5028559012100460048345134a00ec0008345134a002449b8a210eb6004450a89c90f1a004c3b3805312ba2ab402b831b005e27ac4338268805f00241a289a50eb6000402b831b03d2334c5568937144209cc1de89910022119450a89c90f1a004c17587670836014c4ae857112b614b42ce85c31bd61ec4487891b122a21cc550884f11aa229c5548a2302520fa4017804b01622c8c158834f02b601bc60d4057800200241a289a50eb6334c17d800b04d200d40924051940a04b44a04011868a26940048051002215cc1344051868a2694004803b819a09a2017c009068a26943ad800101462ab41a789410ae6004444581248023082c5df400980220ebc008800904d1005e3df87c30f32115a004c02f0026000400480110ece27e44e484c714421e3400b80bb019228e4005822b098a095c6f6803b13d626442af83bd02fa015a00bc4c714422b1c4fc823f088a05c44c8803b0eb2082c321812f1966339c18d8a750cf21d0400b8b3308c215b414e8672807727ac2af805312ba28546f68ca2805f004c000800913920044175876713f2014c4ae85af0aba00bc511803b14421e343fe8cab103e24541a786a11046250402480a300a21cd43ac8901142a37b45358041023e15bc50284eb02c629fa028c9f90ffa014c4ae85af0aba207c4118049014611144c886a111d6014450a8ded148e01740f480b680bb01043b982570636351c5ec822f0e8e2d0c033843508661f9c0ca811480a3334c475820b10221314659831b001608bc3a3801716660bc46c5843516fa15e2024c6a100a625745178ac1140a110c2c58ded0eb2082c65a40138002106c4e4805312ba0e141ca8399004a26445688a2105f60be422282030016004c00c891f191e2b4a017c01113921fdc4fc855d00a625740048767000200bc6128a210077131c134402f8b5e0bac487891910e62a8465d88cd00ea0ac4591860f0d961c2c25388ef0c32069c40e4009939200441758767064227e4000805312ba00bc511879307d200ec2d7855d0fee0024502834f12820d144d284c714420e644b185f700e6207c4f5890f0d4228ac020856f10de21cc55087590416302412d836b186210ac5798433024217a40cc880b01f900ee028803b139200440178a2307d21e4c175876713f20004029895d0fde202451083990b7632ac487891b122e21bc4398aa1109e01d41b58b230562183c3eb834f0d96049c09585f9117e22f4460884110be228441880e700923524111881704ca02bc22786ed02b601c425d4051802209a400883af000200ec502802f00220c84028838500ba1a8451586a9041627ac5ec84291a1101462b68001158e23ac02887310e6e079c0cb405d8ada00044e48a230f260044175876713f2014c4ae83c1144204a402b8cab0abe243c4f5886f008210ac684403b939200440178a230f261d9c4fc80010a9e13ac1a789410076269402e802500fa131c02b407d80a6257451586a319d61d64105818914420c6c2dd8e0a80bb1ce447582fb14721ce43a584eb0a9e288c029895d070a0f04510812900ae16ec64f86a11b0a28aa017c0110642000401787410e8e025c1a289a505f60be451c800b0152017416c807c81532d0c200823d14c1025e01787470e821ce400889f900022724029807314420ebc4028b9f078216440c040738aba1ce43a5876700a625741cc878d16260d141a78a2b0d5226944a0881113d60be4178800a805f00443b389f900022724029895d005e157401d89a5004a01cc510878d0ffa2c4c612834f0d4228ac48a89410eb2082c40888231b4a0c6c00580a30c8e361456040738f922f2c402875519d60f042d28d0301d6060201dc345002100be0088269007600043e38011005e0f041d7403b80220c840008053007628ac35489eb00e60d3c4a08ac70082079c572811d012e18140804097958e1f1c6838b43011e18bc186867e80e71f1c300856b02c21d0c3998a3d0152136c264862a807700441d7805312ba28844e4878d073200043e3801105d601cc01d834f12822b1c0478bad15e619fc30284ab061a0da203ec08f04d100ee0be83bd13221f1c4fc805312ba2d0c21480ab140a1dd4300813913d6157c6518a150eb2082c03e831b14c2094c01d80d9012e026c24940ab80a625742dd876709d602ac50a8a470c7220da055c20b04a600ec1344073800205f41de899113f2014c4ae85bb13921e341cc87c900220bac3b38321043e02ac50a875904160c6c05180bf13d6157c03983d51686) (ReplayFast.packedGroup 6 0xb440f58b7f196219841e480a50e56113400988170df626dc1f28d3c803b00044bc834d1c9e26dc3b085c71445005e3aa87ef01f61e5c0c0400d949e2bc4289872916fd00263aa8ad505ee1e745d5850f06e61fec41e40058012001c4a0800112f2372c00089790782007c02383c110122b1c22082bd0eaa005c07a8001001a2e7c0028b3708ae171436886f102660b8c20c80f7019e09bc3608b94801b000401240098eaa001c4a089f900020024006801d0022276c1e08047158e005c22082bd0042008c012c7990f361edc25786f901ca0b8a011c755078200840238ac708820af400b864f00022e7c0028b370b3a115c2e2895d0d861bc46c1813305c6272420c839501ee033c051813713d500860008979003f171c00c401d800225e400389f91b9615743b1800112f21aac3aa89410782000c4db83bb05ea05cc07b85c712ba028c13780fb0b5e07643c282c311fe0384502400d801218e43b1800112f21aac003894113f21fbc006855d0f0a23fc5278af102be00444ed801300330d344db401387821d54000897907760bd407b895d13ca028c13785af1962311451b88f8802300041a8400d90120c144014009800225e40038941142a03d46e5400780020d8c4bc40059012044a001c5e1000300144a08361000a2504000800313b6098437e4005800202744d28011144200143f787ff001a276a002c09d134a000417b8003000a276c00389f9009a288c59084090a19001e00389eb000a276c04e89a50aea0162003c09d134a0044510805312ba00144ed83a50012000417b847d000e27e43ad80cd03ca336c18d819b155a15244c881e9142a37b443384650e35001e23e809d134a0044510805312ba00144ed83a50012000c000823f0a0e16ec0038a15196604bc3ac820b0aee0a8c53a40098ece114c4db40078abe1ab4224877f06b9001604e89a50022288400082f70006014c4ae83ad000e002445588eb181226dc4fc87350e661cdc50a87670b7600140be8ac714461e1c3d5890f122a2a8441188d50b4e27ac0208ae503ce14f408e818c800b000404e89a5001a0044002880a801b0eb45a88bf503090016000809d134a0bdc1d688ab13f2157400389b70ece23ac39a8c0900222884004841b00060d94029895d03c20fe40068991121624544118a9f0f0a1a840248901014629ac18a8439000a28e2001c003128202b400189410ec6014c4ae8011144200643ac875b142a28ac4fc86390b76004c4db834913b6002400e8a2302521e1c3d5890f122a236441188d5153e19642d387850a1211442a78a71064a0bb4649401d800625040088a21002626dc1a489db001200041d680190eb627e43ac8a2b0ec60d94029895d03c205f400687fd0aba26443c28a431215004e001894100222884029895d00321d6c4fc85bb0eb228ac50a800105ee1d8c003801d13b6153c70883a500721e1451188ff0efe1f7c0098af114be110c06480210cb611944c84019800625040088a2100020bdc4758cdb1b4a0e141d6899113b60d244db8013144601344fc80cd01ba066c2a480288027000c4a08001183a10240aa4011916e0002007c7c71445003600082f7076a080c3928cdb062a1cd439980bb001609ac47a81f107020b7409f400980020bdc36f841b075a3024232899115a2063c39281f10015000e0048a2b142a000c51081030002014c4ae835b06c20d3c4d289db136e0eb41f981850fde00340f48a3904060c2c07c899113f228141d584650ac21c6c036400d87e60eb417b8bab062a031c39887330eb6036459e8405043a006404a80fe801300041ad8361134a276c3ac820b1755000e000836113b6007c37e40018002000c4d2803b075e000e00880130006002400089c900a625743ad8273126e0ef451089910f1a16d43fe8c25122a23540068941000e03344db831b0ece07a41058a1508ca26ec45389eb02221ae4535843302cd00364e4805312ba000c0048001126e28843fe8c25122a2a7c0088565069e26dc00687850ec21d8c51183ff0a190036004875b0002004400783eb041633f454880890019004600980b5136e004413440139392014c4ae839100262692008c025013e008c0008003016a26dc3a387410e7200240088af301e606540c98a0501a2288c3f3843504e60eba011c0b514722992008c023004a027c0008003002227ac2b180b5144e00244e4805312ba094c12d81e30d420c1c49b85eb1441008e012809f016a26dc01a80230015009605a89b700460004001801113d6158c05a8a270e7200244e4805312ba33b4012800b060e082401a8013126e09cc08a8a2108661e346898b12804b02d401589b6802302d44db8025002200ae17d83ae804b02d44db802385f20eba008c0b5136e1d3439c8009001615341344003802226dc05a8003000200444db8009139208fc02f802514461d8401582310a1a016c4f58085134a03dc3ad8a7300460fac51089911472285457f8cb7140900ae01f8009005627ac2b889c9000200444db802500be000c11f80f70eb629cc4c08aad144204a44c88a15001e1194467402b800200444db805f144627240128003000e2504004823f0ace02144d280f70eb629cc1f58a21132200a60488a148007000400889b7000e250400489c900a6257411f80a3005e27ac2b380b500be009451187610f26))) (q (q (ReplayFast.packedGroup 6 0xc00283c1003b2694007c35900b500160018bcb01d6003c1f8801d000a00a200ecbcb001e10f400e80af163e18845aa402981d606c41a140258f7e2cdc01240038002000a00ec43d087606ec448400380b60d8c001401380122692001c94100b603ac56380130006003c0148035136e059400e843f05ea2a6419e82bb01e2019c03f8009019a049201ac02901d62b1c0078359030610f2014c003006a03aa009c003128203ac01a8ac7001e012405789b70162039c3a3809f002600a438a8c1e80932b1c00780ad1c2e10fa01ac1b1136d00760078ac7036210fc21e8165003a012450182fd167a00d407480ed018d00d60b28a03017e029c01a8382802f1d6c00b40eb8022276a05fca03017d021e3a980d9010d03a660580b081cb0be401140898362059404440cf85c20392026c04d019d00d601a833a804b1b440124079814a0ca404f80790d3d039e0d8800f087d02fe0b280be81cb02ac054806681c71524070c7610fe2351206ec759196609d2058c165036202c206dc64b18d503663a98cf481af04c422040d596922b5a05fc0a7163d00de01b80bf023d034e0a483ce8043052401040cf8292177a00ec1490039031e0a48142818b05240a240c382920502060c16b12b902fe061895c81770f1c4ae40b98bae257205bc7c90e2d02d63f18a2281631f9c51140af8fd2288a056c605144502ae2018a228153100451140a78812288a052c7731445028e3d08a22813f1e7c511404f820e013a04ec737021d026e3778122812f1d9465b406587820192029c75b00a5022e3ad808a80db1d6403640598ea2016204accb302dd024e3ad8bea81231d4c0e1408f8eb2220a046c0011775022e54888fa81130bd454c80b90679021e71887be810b05d44ae40818c8e0804585403f8eb600fa03ec8df12b901e621186dc80af03342b98bbe807b15d401e401780ae005c29640758eb613ec3cd827480e7034c4ae403d85ea00f460f407181a225c2037c17b12ae32cc3478b9902b101160228061029d01b617c8de480d711643ab8575019a2c640c340698eae107c61c40638d5e316a01ec06300790196659804302e631fc13a809b1525017e3e4880a80630bec0608030808303540608041001501763a9815280b700044bc405982ee1bd433d4017802e07f454e405783fa22d201fc03f1585014e0c58990809f09ec086404d84f603aa025c2131321012613d82ac808f33644c8404195d2264201fc27b14b500ee0ae8990807324144c8403584f6282a019c415132100c65f68990805f117c4c8402d908e2642015c821132100a616b8990804f09ec380402584f61bfa011c27b0431008613d83d0803b09ec1e94017841e2642009c2df132100361de8990801327e40008979000e2504004800d002615242af854f13d6281400c800105ea263c21882c313b6009c0184013800225e46e58941001a004c47f8a5f15e228840008979004228545d7801d144604a400189b705ea008c23284911636055c2bd8017183e0e144ae89c90b3a0ec403c860a80472b1c4c883bd05721c945168b9d0e622724655895d018a34e414d88150c1603b4312802c803b1f1c00e40219282297c3d283bf075a25744e48cab0fde2d8c00ec01d003f000c4db4013944200044bc80130fde2d8c70889db003200760008ac7195e01944c882f50eee2da41ff8c8d16ce32545a98a05011e0aec06f8385077e0eb43b284eb05c6021c4ae89c90b761e3400e875911062a4c0058c390146042c040863311622eda00ec765000225e450a8baf08ca07bc6d88cbf16e227ac22188b115ca00ca009ca21000225e41a689b70022276c0098823122a007c3ac87a507760eb44ae8cab1391004e0008979069a26dc00e8013003f285472787610eca0b6c5b48a04802700044bc834d136e1d6444183bb0816004a00ecac705ea00044bc80bb01da013c5b381191c0a2b943598784801b28844a0800112f21ff42ae85ad0022276c00687590f4a0e141df83ad12ba2724612891510462a7c1a689b705ea220c00980ed16ce288c3b0817f0f0a281435586b30efa24ea009c00112f20d344db8759152630e400580a30c8e146428984430e3e2d9433c400d8aba250400988ff14be28543fe855d128200044bc8baf0026003422489eb08a216b447f816d149e23f446c86e1002e11944c883bd05721c9400e8589188a144c50288950e3e13bc40b80211bc500764a087fd0aba16b450a800112f22ebc00988ff002e11944c883bd05721cc4392800d089227ac47e88d90146142c18a8815003a008400f8a0480431cc40008979011a24ec2b780ef012626da00fc0190e621ce45a98537144500763b187651276281200bcaf10552196a006c8ff149e16b43bf800d070a0b946db4013800225e45d78a150ffa24741a68e4f140a26dc3b08b69144500362d68a4f15e2313c6db4009800225e400483c11b9500264fc80050aba001c4a0800112f2002400889db01ea169450a8baf01f6007447f801915e2293c07a8a15000225e407b801301462f6a004c755000e250415c86df0eaa001c4a08001132200444ed80f501d600244e4800d018a06fc69c831905f2086400d801502d62f1408a400d800225e4003894101ea28540f78baf13f200142ae895d0b5e0e5400b871b003a23f448488ff10e6218c5278af1001a) (ReplayFast.packedGroup 6 0x1c007c0110039001e00989f9052e01f4003834a801b008407040018002005a001c041019209b2000c001003a003c006804d000500363bd8043006200a427d85c91606020c180801500150006000800f006200cc0068023003611dc0138a510062006c01380a50056014406680290a5e0fd427e8063007a0092015c031019a010c014808d09f61724281808300da02c40054027811a012403c4015819602c2000c001001e00c401385cb0ae60244015801508ee00bc00680cd00ce00a42958afb008a046a017c0310b9615cc03380910052023404d802f009a025c04288b500e500be04d84ad0016029c1158047005d0056018800f012215cc2e58015008600a4046877909f21e8c04980d503220c0c069805d009a17f42cd854101e6030a013c001006200cc01c801b0dee009a01cc0330002386402a4033801e010c0188029011a15a43bc84f90f46014c006807b1529003671f80018002003c018834307820032017c0b7057e0952013c07112cd0056007802f001e0054019861a802b023401389a4801f003c00a403191e200c4021806f18ee23c40188941011a00ec01e8049007212bc03a8361133500e6014803880772694001c04300de0274001403980ca2692017c043005200e401782ff046a026401d8a6f160500e604680af00961dec54e800b0602020a018c94106b60052002c3c10009009e057804b004e0162015c0ab0152028402484ae804f02bc021802914ba00c43e2800b0a4a00aa010c6b300b5005600f89a500c2288417a8029004e01fc03b80cd011e22ac61c80ad007e2a7400180391406027c010801480ff023401480a309f609d201cc029000614bc04f8050804f0bd40148027006a033404788ab1932016c61c838508ee1acc01f8a9d0006021c01c852f0a5a1674071407781662502013c029015601dc03f8081012a02b454e800301161b4c0134061803e269403e82f5005200d4066808f1156307c61c83ad00c200fc54e80030172031405a40b9811e166405ac00b01da1e2a043c77b011a1a6c34a82370dae02da001c0dd00050016002808680af015c00140b19b7a000a040c081000500c6018800280df01bc001406580ca000a034c069000501ae035800280db01b4001405980b2000a057c6f5000502b60bb8002806700cc001404b8096000a04cc099000500b60168002812b025400140838106000a055cb790005027604e80028087010c00140a98276000a053c1cf0005023e047800281433064001409b92ae000a04bc643000502366598002810b2ac4001407f8d6a000a03bc3f7000501ce0da800280cf14a400140639526000a029cb93000501465cd8002805f00bc001404f95c6000a026cabb000501263778002808f07ec0014041842a000a01fc201000500f63798002807319bc00140378eb2000a014c757000500960018cb30eae19ec03c8b9a8047000c06687028037000c0668cb30eae255c5cc820b1022224a008c003193a1e92006c7a50005001e0018073193a339a002c64f0007004400b89db0036000c0078005004a2692001c00f003600340018023133626b406889d309f2024c2ce86f713361d6c06680030ec200340028a1512d6001c014837f0f0e0e14561831b13760be405089ce8047006c002805b047e014c1a1401b94d2008c4fc801b13b5008e28380168027141c5348012801b003400bc05b06b2004a006c0eb000a008c2b9801d0eb600340668ad5002e0c52012c0cd008d008e534801b800a23c44d2875b001a01040234019817a03b403b400793ba00e44cd40058006285400e80070032016c00487610fe200444ed801b13d600141d58063012e159c028401b8032023400889db00061fc400e800900b61e1c50a800507560d3466389b70c720d8c01e8940800b007400480010022276c3ad805b000a16fa00cc007003a00444ed805b001228842e583c11012013c2b985be800f016c2df8001000e00444ed8a15003a00243ad805b000a019c01b834d13d600f44db400780b616fc001801113b6288400e80090eb60004452803f019a1d3417a82f904da26dc45a80d1093e14b2001c0070005005605c84ae8007000c00e80eb0012014c4a04005993a04c44ff83190f4e0c5417c8023002a006c08a80850182164c5e24003942a016c00e80eb0006009400289eb006e00642df40378ffa1abc37481ef0ac61c6c1d585b50e3a1ac200cc009019a1d6c64e8c7f0031001602d85bf003a002402d800501d600f400c402580b608fc00e8005014a03ac0018a21001231e45e5875514922e7c1e080d9004a29440448b1f016a02ac054860909f2026c06d8238800b001401ac5bf00b5001650a8003006e001402d81ef006a158c0268a20806b07bc23c89ed0dd21ff401a855d0aaa0d344f089e31a5a26ba002c0eb003a00dc63c8bcb0eaa0f040128005001203ac1e08c7917962e7c3aa8003019a229455a826d0e9a2c7c05a86a5022e15a418f400581d60014024404d8dd21ff401a4037803a00040758003142a00dc02d804d1442019e37483ab0ffa16d46b88490809b31e41e08089003100de0758131193a27fc18a80090aea22ac01b80e4800b03ac0018c7917961d541e081cb19ca051c0024049826231e405d843d019e035a01ac6a30ec62fc2014c37f1069001659b87bf009a1f02001c00101d6)) (q (ReplayFast.packedGroup 3 0x5c0444001800200d400f8005036200744c780070006002c0b282f5067a037c54c821f0fde0692003c01d003e0bd401a80050362263c0b2833d01be2a6410f80130ffa00040d28a04800b006c00380048017007c00e808f006e00444f683c10015001e000801d003e001c02d801109160bd4016800f07561e1c3b48479162600542aa855d1c1e278a003c0111226006c002801d003e0bd40168011000e0eac2da800c8037007400f805f078203dc0278a910011000e00e80370006281a002c01d14420024021800480070f04001800b95aa013c00540178782288200ac5631625004e4f58011806a00740358008800f) (ReplayFast.packedGroup 1 0x5b06be276c00e80350012000400e801f019a015c2b9801900d200fc45a4001803a007c00280070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465302 : (runProg 6 (evenMask 217) (s2465302,get4 s2465302 0) p2465302).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  intro h28 h56 h58 h60 h120
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have good : Claims4 f s2465302 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u60 Z3283 60),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z899,Z4141,Z899,Z899⟩,Z1588,Z2414⟩,⟨⟨(R u71 Z367 71),Z3633,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1083,Z1821,Z2597⟩,⟨⟨(R Z545 u67 67),Z3860,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u121 Z1277 121),(R u121 Z2106 121),(R Z2803 u120 120)⟩,⟨⟨(R u7 Z723 7),Z4000,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1498,(R u37 Z2284 37),(R u60 (R u28 Z3062 28) 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3333,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z926,(R (R Z4163 u56 56) u120 120),Z926,Z926⟩,(R u28 Z1611 28),Z2465⟩,⟨⟨Z436,Z3699,Z436,Z436⟩,Z1121,Z1869,Z2647⟩,⟨⟨Z599,Z3882,Z599,Z599⟩,Z1341,Z2154,(R u57 Z2922 57)⟩,⟨⟨Z768,Z4026,Z768,Z768⟩,Z1514,Z2332,(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z187,Z3425,Z187,Z187⟩,Z997,(R Z1658 u92 92),(R u57 Z2503 57)⟩,⟨⟨Z476,Z3754,Z476,Z476⟩,(R u71 Z1167 71),(R u101 Z1934 101),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R Z646 u69 69),(R (R Z3956 u56 56) u120 120),(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1392 u92 92),Z2219,(R u121 Z2938 121)⟩,⟨⟨Z797,Z4056,Z797,Z797⟩,Z1539,Z2354,Z3207⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3531,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1028,Z1757,(R Z2567 u58 58)⟩,⟨⟨Z509,Z3791,Z509,Z509⟩,Z1225,Z2055,Z2758⟩,⟨⟨Z685,Z3979,Z685,Z685⟩,(R u60 (R u28 Z1413 28) 60),(R u60 Z2239 60),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u65 Z849 65),Z4105,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1562,Z2378,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3306,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z904,Z4146,Z904,Z904⟩,Z1592,(R Z2430 u103 103)⟩,⟨⟨Z386,Z3645,Z386,Z386⟩,Z1094,Z1840,Z2616⟩,⟨⟨Z574,Z3864,Z574,Z574⟩,Z1288,Z2119,Z2824⟩,⟨⟨(R u71 Z739 71),Z4008,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1502,(R u37 Z2294 37),(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z156,Z3357,Z156,Z156⟩,Z945,Z1634,Z2478⟩,⟨⟨Z452,Z3712,Z452,Z452⟩,Z1126,(R u101 Z1891 101),(R u60 Z2655 60)⟩,⟨⟨Z606,Z3939,Z606,Z606⟩,(R u28 Z1347 28),Z2165,(R u57 Z2926 57)⟩,⟨⟨Z774,Z4033,Z774,Z774⟩,Z1519,Z2339,Z3158⟩⟩,⟨⟨⟨Z262,Z3443,Z262,Z262⟩,Z1003,Z1726,(R u121 Z2525 121)⟩,⟨⟨Z480,Z3759,Z480,Z480⟩,(R u71 Z1175 71),(R u101 Z1939 101),(R u37 Z2714 37)⟩,⟨⟨Z652,Z3962,Z652,Z652⟩,(R u60 (R u28 Z1401 28) 60),Z2223,(R u121 Z2942 121)⟩,⟨⟨Z802,(R (R Z4061 u56 56) u120 120),Z802,Z802⟩,Z1543,Z2361,Z3211⟩⟩,⟨⟨⟨Z334,Z3566,Z334,Z334⟩,Z1051,(R Z1763 u97 97),Z2577⟩,⟨⟨(R Z519 u3 3),Z3821,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u57 Z1242 57),Z2064,Z2771⟩,⟨⟨Z698,Z3983,Z698,Z698⟩,Z1469,Z2253,(R u57 Z3010 57)⟩,⟨⟨Z864,Z4109,Z864,Z864⟩,Z1566,Z2382,Z3261⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3318,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z908,Z4151,Z908,Z908⟩,Z1598,Z2450⟩,⟨⟨(R u1 Z395 1),Z3661,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1100,Z1848,Z2627⟩,⟨⟨Z581,Z3874,Z581,Z581⟩,Z1331,(R Z2138 u58 58),Z2850⟩,⟨⟨(R u71 Z746 71),(R (R Z4013 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1506,(R u101 Z2310 101),(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z178,Z3386,Z178,Z178⟩,Z952,Z1642,Z2485⟩,⟨⟨Z459,Z3718,Z459,Z459⟩,(R u7 Z1145 7),Z1905,Z2663⟩,⟨⟨(R Z625 u5 5),Z3943,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1381,Z2169,(R u121 Z2930 121)⟩,⟨⟨Z783,Z4041,Z783,Z783⟩,Z1529,Z2343,(R Z3183 u58 58)⟩⟩,⟨⟨⟨Z285,Z3469,Z285,Z285⟩,Z1012,Z1732,Z2544⟩,⟨⟨Z484,Z3775,Z484,Z484⟩,Z1194,Z2022,(R u101 Z2729 101)⟩,⟨⟨Z668,Z3968,Z668,Z668⟩,(R u28 Z1405 28),Z2227,(R u121 Z2977 121)⟩,⟨⟨Z811,Z4070,Z811,Z811⟩,Z1550,Z2370,Z3231⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3574,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1070 u69 69),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2587⟩,⟨⟨Z525,Z3830,Z525,Z525⟩,(R u57 Z1253 57),(R u57 Z2076 57),Z2788⟩,⟨⟨Z702,Z3991,Z702,Z702⟩,Z1473,Z2260,(R u57 Z3014 57)⟩,⟨⟨Z880,Z4132,Z880,Z880⟩,Z1572,Z2388,(R u60 Z3265 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3324,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z913,Z4157,Z913,Z913⟩,Z1605,Z2461⟩,⟨⟨(R u65 Z418 65),Z3670,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1109,Z1861,Z2643⟩,⟨⟨(R Z595 u92 92),Z3878,(R Z595 u92 92),(R Z595 u92 92)⟩,(R Z1337 u92 92),(R Z2143 u58 58),(R (R Z2857 u103 103) u120 120)⟩,⟨⟨Z754,Z4018,Z754,Z754⟩,Z1510,(R u101 Z2322 101),(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z183,Z3413,Z183,Z183⟩,(R Z964 u67 67),(R Z1653 u92 92),(R u57 Z2490 57)⟩,⟨⟨Z467,Z3743,Z467,Z467⟩,(R u71 Z1158 71),(R u37 Z1911 37),Z2683⟩,⟨⟨Z635,Z3951,Z635,Z635⟩,(R Z1388 u92 92),Z2194,(R u121 Z2934 121)⟩,⟨⟨Z791,Z4048,Z791,Z791⟩,Z1533,Z2347,Z3199⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3501,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1021 u92 92),Z1752,(R Z2562 u58 58)⟩,⟨⟨Z488,Z3784,Z488,Z488⟩,Z1213,(R (R Z2035 u39 39) u56 56),(R u101 Z2742 101)⟩,⟨⟨Z677,Z3974,Z677,Z677⟩,(R u60 (R u28 Z1409 28) 60),(R u60 Z2233 60),(R u121 Z2981 121)⟩,⟨⟨(R u65 Z840 65),Z4074,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1556,Z2374,Z3235⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3613,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1075 u69 69),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2591⟩,⟨⟨Z535,Z3840,Z535,Z535⟩,(R u121 Z1270 121),(R u121 Z2093 121),Z2799⟩,⟨⟨(R u7 Z713 7),(R (R Z3995 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1494,(R Z2270 u124 124),(R u121 Z3039 121)⟩,⟨⟨Z892,(R (R Z4136 u56 56) u120 120),Z892,Z892⟩,Z1583,(R Z2404 u39 39),(R u60 Z3271 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3293,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z901,Z4142,Z901,Z901⟩,Z1589,Z2415⟩,⟨⟨(R u71 Z368 71),Z3635,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1088,Z1822,Z2600⟩,⟨⟨Z546,Z3861,Z546,Z546⟩,(R u121 Z1279 121),(R u121 Z2109 121),(R Z2805 u120 120)⟩,⟨⟨(R u7 Z725 7),Z4001,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1499,(R u37 Z2287 37),(R u60 (R u28 Z3072 28) 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3337,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z932,(R (R Z4164 u56 56) u120 120),Z932,Z932⟩,(R u28 Z1612 28),Z2472⟩,⟨⟨Z440,Z3707,Z440,Z440⟩,Z1123,Z1870,(R u60 Z2649 60)⟩,⟨⟨Z600,Z3883,Z600,Z600⟩,(R u28 Z1342 28),Z2158,(R u57 Z2923 57)⟩,⟨⟨Z771,Z4028,Z771,Z771⟩,Z1515,Z2333,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3427,(R Z189 u67 67),(R Z189 u67 67)⟩,Z999,Z1712,(R u121 Z2516 121)⟩,⟨⟨Z477,Z3756,Z477,Z477⟩,(R u71 Z1169 71),(R u101 Z1936 101),Z2700⟩,⟨⟨(R Z647 u69 69),Z3958,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u28 Z1396 28),Z2220,(R u121 Z2939 121)⟩,⟨⟨Z798,Z4057,Z798,Z798⟩,Z1540,Z2356,Z3208⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3534,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1032,Z1758,Z2568⟩,⟨⟨Z512,Z3801,Z512,Z512⟩,(R Z1231 u120 120),(R (R Z2058 u103 103) u120 120),Z2760⟩,⟨⟨Z688,Z3980,Z688,Z688⟩,(R u60 (R u28 Z1414 28) 60),(R u60 Z2240 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u65 Z851 65),Z4106,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1563,Z2379,Z3258⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z3311 u120 120) u124 124),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z905,Z4147,Z905,Z905⟩,Z1594,(R Z2432 u103 103)⟩,⟨⟨Z387,Z3649,Z387,Z387⟩,Z1095,Z1842,Z2618⟩,⟨⟨Z576,Z3866,Z576,Z576⟩,(R u28 Z1291 28),Z2126,(R (R Z2829 u39 39) u56 56)⟩,⟨⟨(R u71 Z740 71),Z4009,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1503,Z2299,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z159,Z3382,Z159,Z159⟩,Z947,Z1635,Z2482⟩,⟨⟨Z453,Z3713,Z453,Z453⟩,Z1127,(R u101 Z1892 101),(R u60 Z2656 60)⟩,⟨⟨Z609,Z3940,Z609,Z609⟩,Z1367,Z2166,(R u57 Z2927 57)⟩,⟨⟨Z777,Z4034,Z777,Z777⟩,Z1520,Z2340,(R Z3179 u58 58)⟩⟩,⟨⟨⟨Z264,Z3445,Z264,Z264⟩,Z1006,Z1728,(R u121 Z2529 121)⟩,⟨⟨Z481,Z3760,Z481,Z481⟩,Z1177,(R u101 Z1940 101),(R u37 Z2716 37)⟩,⟨⟨Z653,Z3963,Z653,Z653⟩,(R u28 Z1402 28),Z2224,(R u121 Z2943 121)⟩,⟨⟨Z803,Z4063,Z803,Z803⟩,Z1544,Z2367,Z3219⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3569,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1054,Z1765,Z2578⟩,⟨⟨Z520,Z3823,Z520,Z520⟩,(R u57 Z1248 57),(R u57 Z2067 57),Z2772⟩,⟨⟨Z699,Z3984,Z699,Z699⟩,Z1470,Z2254,(R u57 Z3011 57)⟩,⟨⟨Z868,(R (R Z4110 u56 56) u120 120),Z868,Z868⟩,Z1568,Z2383,Z3262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3319,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z909,Z4153,Z909,Z909⟩,Z1600,Z2456⟩,⟨⟨(R u1 Z396 1),Z3663,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1102,Z1852,Z2630⟩,⟨⟨Z583,Z3875,Z583,Z583⟩,Z1334,(R Z2140 u58 58),(R (R Z2853 u103 103) u120 120)⟩,⟨⟨(R u71 Z748 71),Z4015,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1507,(R u101 Z2311 101),(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z179,Z3388,Z179,Z179⟩,Z954,Z1646,Z2486⟩,⟨⟨Z460,Z3719,Z460,Z460⟩,(R u7 Z1146 7),(R u37 Z1906 37),(R u60 Z2667 60)⟩,⟨⟨Z626,Z3944,Z626,Z626⟩,Z1384,Z2170,(R u121 Z2931 121)⟩,⟨⟨Z785,Z4042,Z785,Z785⟩,Z1530,Z2344,(R Z3184 u58 58)⟩⟩,⟨⟨⟨Z287,Z3470,Z287,Z287⟩,(R Z1017 u92 92),(R Z1735 u33 33),Z2553⟩,⟨⟨Z485,Z3776,Z485,Z485⟩,Z1196,Z2026,(R u101 Z2734 101)⟩,⟨⟨Z673,Z3971,Z673,Z673⟩,(R u28 Z1406 28),Z2228,(R u121 Z2978 121)⟩,⟨⟨(R u1 Z823 1),Z4071,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1551,Z2371,Z3232⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3589,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1072 u69 69),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2588⟩,⟨⟨Z526,Z3833,Z526,Z526⟩,(R u57 Z1254 57),(R u57 Z2080 57),Z2796⟩,⟨⟨Z703,Z3992,Z703,Z703⟩,Z1475,Z2262,(R u121 Z3036 121)⟩,⟨⟨Z882,Z4133,Z882,Z882⟩,Z1580,Z2392,Z3267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3327,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z915,(R (R Z4158 u56 56) u120 120),Z915,Z915⟩,Z1606,Z2462⟩,⟨⟨(R u65 Z422 65),Z3675,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1114,Z1866,Z2644⟩,⟨⟨(R Z596 u92 92),Z3879,(R Z596 u92 92),(R Z596 u92 92)⟩,(R Z1338 u92 92),Z2144,(R u57 Z2919 57)⟩,⟨⟨Z758,Z4019,Z758,Z758⟩,Z1511,Z2325,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z184,Z3415,Z184,Z184⟩,(R Z966 u67 67),(R Z1654 u92 92),(R u57 Z2493 57)⟩,⟨⟨Z469,Z3746,Z469,Z469⟩,(R u71 Z1161 71),Z1931,Z2689⟩,⟨⟨Z637,Z3952,Z637,Z637⟩,(R Z1389 u92 92),Z2195,(R u121 Z2935 121)⟩,⟨⟨Z794,Z4049,Z794,Z794⟩,Z1534,Z2348,Z3200⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3505,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1022 u92 92),Z1753,(R Z2563 u58 58)⟩,⟨⟨Z490,Z3786,Z490,Z490⟩,Z1219,Z2048,(R u101 Z2746 101)⟩,⟨⟨Z678,Z3975,Z678,Z678⟩,(R u60 (R u28 Z1410 28) 60),Z2234,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z843 65),(R (R Z4075 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1557,Z2375,Z3236⟩⟩,⟨⟨⟨(R u71 Z364 71),Z3619,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1076,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2592⟩,⟨⟨Z538,Z3854,Z538,Z538⟩,(R u121 Z1271 121),(R u121 Z2096 121),(R Z2800 u120 120)⟩,⟨⟨(R u7 Z714 7),Z3997,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1495,(R Z2275 u124 124),(R u121 Z3040 121)⟩,⟨⟨Z894,Z4138,Z894,Z894⟩,Z1584,(R Z2408 u39 39),Z3274⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3294,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z902,(R (R Z4143 u56 56) u120 120),Z902,Z902⟩,Z1590,Z2418⟩,⟨⟨(R u71 Z369 71),Z3642,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1089,Z1824,Z2606⟩,⟨⟨Z568,Z3862,Z568,Z568⟩,(R u121 Z1280 121),(R Z2112 u97 97),Z2806⟩,⟨⟨(R u71 Z733 71),Z4002,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1500,(R u37 Z2290 37),(R u60 (R Z3073 u58 58) 60)⟩⟩,⟨⟨⟨Z87,Z3339,Z87,Z87⟩,⟨(R Z938 u3 3),Z4167,(R Z938 u3 3),(R Z938 u3 3)⟩,(R u28 Z1618 28),Z2473⟩,⟨⟨Z447,Z3708,Z447,Z447⟩,Z1124,(R u37 Z1885 37),Z2650⟩,⟨⟨Z602,Z3885,Z602,Z602⟩,(R u28 Z1343 28),Z2161,(R u57 Z2924 57)⟩,⟨⟨Z772,(R (R Z4030 u56 56) u120 120),Z772,Z772⟩,Z1516,Z2335,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3430,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1000,Z1723,(R u121 Z2519 121)⟩,⟨⟨Z478,Z3757,Z478,Z478⟩,(R u71 Z1172 71),(R u101 Z1937 101),(R u37 Z2703 37)⟩,⟨⟨(R Z649 u69 69),Z3960,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u60 (R u28 Z1398 28) 60),Z2221,(R u121 Z2940 121)⟩,⟨⟨Z800,Z4059,Z800,Z800⟩,Z1541,Z2358,Z3209⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3563,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1046 u5 5),(R Z1760 u97 97),Z2570⟩,⟨⟨(R Z514 u3 3),Z3805,(R Z514 u3 3),(R Z514 u3 3)⟩,(R Z1232 u120 120),(R (R Z2060 u103 103) u120 120),Z2762⟩,⟨⟨Z694,Z3981,Z694,Z694⟩,Z1447,(R u60 Z2242 60),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u65 Z853 65),Z4107,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1564,Z2380,Z3259⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3312 u120 120) u124 124),Z35,Z35⟩,⟨Z906,Z4148,Z906,Z906⟩,Z1595,(R Z2434 u103 103)⟩,⟨⟨(R u1 Z389 1),Z3656,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1097,Z1843,Z2619⟩,⟨⟨Z577,Z3868,Z577,Z577⟩,(R u28 Z1302 28),Z2132,(R (R Z2830 u39 39) u56 56)⟩,⟨⟨(R u71 Z742 71),Z4011,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1504,(R u101 Z2304 101),(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z160,Z3384,Z160,Z160⟩,Z948,Z1636,Z2483⟩,⟨⟨Z456,Z3715,Z456,Z456⟩,Z1128,(R u101 Z1901 101),(R u60 Z2661 60)⟩,⟨⟨Z618,Z3941,Z618,Z618⟩,Z1378,Z2167,(R u57 Z2928 57)⟩,⟨⟨Z778,Z4035,Z778,Z778⟩,Z1527,Z2341,(R Z3180 u58 58)⟩⟩,⟨⟨⟨Z267,Z3454,Z267,Z267⟩,Z1008,Z1729,(R u121 Z2532 121)⟩,⟨⟨Z482,Z3762,Z482,Z482⟩,Z1182,(R u101 Z1941 101),(R u37 Z2719 37)⟩,⟨⟨Z656,Z3964,Z656,Z656⟩,(R u60 (R u28 Z1403 28) 60),Z2225,(R u121 Z2944 121)⟩,⟨⟨Z804,Z4064,Z804,Z804⟩,Z1545,Z2368,Z3225⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3570,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1056,Z1773,Z2580⟩,⟨⟨Z522,Z3824,Z522,Z522⟩,(R u57 Z1250 57),(R u57 Z2070 57),Z2773⟩,⟨⟨Z700,Z3987,Z700,Z700⟩,Z1471,Z2256,(R u57 Z3012 57)⟩,⟨⟨Z871,Z4112,Z871,Z871⟩,Z1569,Z2385,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3321,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z910,(R (R Z4154 u56 56) u120 120),Z910,Z910⟩,Z1603,Z2458⟩,⟨⟨(R u1 Z404 1),Z3665,(R u1 Z404 1),(R u1 Z404 1)⟩,Z1103,Z1854,Z2641⟩,⟨⟨(R Z593 u92 92),Z3876,(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1335 u92 92),(R Z2141 u58 58),(R (R Z2855 u103 103) u120 120)⟩,⟨⟨(R u71 Z749 71),Z4016,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1508,(R u101 Z2316 101),(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z181,Z3390,Z181,Z181⟩,Z958,Z1647,Z2487⟩,⟨⟨Z461,Z3722,Z461,Z461⟩,(R u7 Z1148 7),(R u37 Z1908 37),Z2676⟩,⟨⟨Z628,Z3945,Z628,Z628⟩,Z1385,Z2191,(R u121 Z2932 121)⟩,⟨⟨Z787,Z4043,Z787,Z787⟩,Z1531,Z2345,Z3188⟩⟩,⟨⟨⟨Z293,Z3486,Z293,Z293⟩,(R Z1018 u92 92),Z1749,Z2557⟩,⟨⟨Z486,Z3778,Z486,Z486⟩,Z1209,Z2029,(R u101 Z2736 101)⟩,⟨⟨Z675,Z3972,Z675,Z675⟩,(R u60 (R u28 Z1407 28) 60),(R u60 Z2229 60),(R u121 Z2979 121)⟩,⟨⟨(R u1 Z825 1),Z4072,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1553,Z2372,Z3233⟩⟩,⟨⟨⟨Z360,Z3593,Z360,Z360⟩,(R Z1073 u69 69),Z1799,Z2589⟩,⟨⟨Z529,Z3835,Z529,Z529⟩,(R u121 Z1265 121),(R u57 Z2083 57),Z2797⟩,⟨⟨Z704,Z3993,Z704,Z704⟩,Z1481,Z2264,(R u121 Z3037 121)⟩,⟨⟨Z883,Z4134,Z883,Z883⟩,Z1581,Z2394,Z3268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3328,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z916,Z4160,Z916,Z916⟩,(R u28 Z1607 28),Z2463⟩,⟨⟨(R u65 Z424 65),Z3689,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1117,Z1867,Z2645⟩,⟨⟨(R Z597 u92 92),Z3880,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1339,Z2150,(R u57 Z2920 57)⟩,⟨⟨Z761,Z4022,Z761,Z761⟩,Z1512,Z2329,(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z185,Z3420,Z185,Z185⟩,(R Z969 u67 67),(R Z1655 u92 92),(R u57 Z2497 57)⟩,⟨⟨Z470,Z3752,Z470,Z470⟩,(R u71 Z1163 71),(R u101 Z1932 101),(R (R Z2694 u120 120) u124 124)⟩,⟨⟨Z638,Z3954,Z638,Z638⟩,(R Z1390 u92 92),Z2217,(R u121 Z2936 121)⟩,⟨⟨Z795,Z4050,Z795,Z795⟩,Z1537,Z2349,Z3205⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3506,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1023,Z1754,(R Z2565 u58 58)⟩,⟨⟨Z491,Z3787,Z491,Z491⟩,Z1220,Z2050,Z2748⟩,⟨⟨Z679,(R (R Z3976 u56 56) u120 120),Z679,Z679⟩,(R u28 Z1411 28),(R u60 Z2235 60),(R Z2998 u124 124)⟩,⟨⟨(R u65 Z845 65),Z4077,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1559,Z2376,Z3247⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3620,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1077,Z1818,Z2593⟩,⟨⟨(R Z540 u67 67),Z3858,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u121 Z1274 121),(R u121 Z2100 121),(R Z2801 u120 120)⟩,⟨⟨(R u7 Z720 7),Z3998,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1496,(R u37 Z2278 37),(R u121 Z3041 121)⟩,⟨⟨Z895,Z4139,Z895,Z895⟩,Z1585,Z2409,(R u60 Z3276 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3300,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z903,Z4145,Z903,Z903⟩,Z1591,Z2427⟩,⟨⟨(R u71 Z370 71),Z3644,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1092,Z1839,Z2615⟩,⟨⟨Z573,Z3863,Z573,Z573⟩,Z1282,Z2117,Z2817⟩,⟨⟨(R u71 Z736 71),Z4005,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1501,(R u37 Z2291 37),(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z141,Z3352,Z141,Z141⟩,Z944,Z1630,Z2475⟩,⟨⟨Z450,Z3710,Z450,Z450⟩,Z1125,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2651⟩,⟨⟨Z605,Z3886,Z605,Z605⟩,(R u28 Z1344 28),Z2164,(R u57 Z2925 57)⟩,⟨⟨Z773,Z4032,Z773,Z773⟩,Z1518,Z2336,(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z261,Z3439,Z261,Z261⟩,Z1002,Z1724,(R u121 Z2523 121)⟩,⟨⟨Z479,Z3758,Z479,Z479⟩,(R u71 Z1174 71),(R u101 Z1938 101),(R u37 Z2712 37)⟩,⟨⟨(R Z651 u69 69),Z3961,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u28 Z1399 28),Z2222,(R u121 Z2941 121)⟩,⟨⟨Z801,Z4060,Z801,Z801⟩,Z1542,Z2359,Z3210⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3564,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1050,(R Z1761 u97 97),Z2574⟩,⟨⟨(R Z515 u3 3),Z3820,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1235,(R (R Z2061 u103 103) u120 120),Z2770⟩,⟨⟨Z697,Z3982,Z697,Z697⟩,Z1468,(R u60 Z2243 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z859,Z4108,Z859,Z859⟩,Z1565,Z2381,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z3316 u120 120) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z907,(R (R Z4149 u56 56) u120 120),Z907,Z907⟩,Z1597,Z2435⟩,⟨⟨(R u1 Z392 1),Z3658,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1098,Z1844,Z2620⟩,⟨⟨Z579,Z3873,Z579,Z579⟩,(R Z1313 u58 58),Z2135,Z2843⟩,⟨⟨(R u71 Z745 71),Z4012,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1505,(R u101 Z2307 101),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3385,(R Z162 u3 3),(R Z162 u3 3)⟩,Z950,Z1641,Z2484⟩,⟨⟨Z458,Z3716,Z458,Z458⟩,Z1129,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u60 Z2662 60)⟩,⟨⟨(R Z621 u5 5),Z3942,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1379,Z2168,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z779,Z4038,Z779,Z779⟩,Z1528,Z2342,(R Z3181 u58 58)⟩⟩,⟨⟨⟨Z284,Z3458,Z284,Z284⟩,Z1009,Z1730,Z2541⟩,⟨⟨Z483,Z3763,Z483,Z483⟩,Z1184,Z2011,Z2722⟩,⟨⟨Z664,Z3965,Z664,Z664⟩,(R u60 (R u28 Z1404 28) 60),(R u60 Z2226 60),(R u121 Z2945 121)⟩,⟨⟨Z808,Z4067,Z808,Z808⟩,Z1547,Z2369,Z3226⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3572,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1060,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2583⟩,⟨⟨Z523,Z3825,Z523,Z523⟩,(R u57 Z1251 57),(R u57 Z2074 57),Z2784⟩,⟨⟨Z701,Z3990,Z701,Z701⟩,Z1472,Z2258,(R u57 Z3013 57)⟩,⟨⟨Z877,Z4113,Z877,Z877⟩,Z1571,Z2386,Z3264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3322,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z912,Z4156,Z912,Z912⟩,Z1604,Z2460⟩,⟨⟨(R u65 Z415 65),Z3666,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1106,Z1856,Z2642⟩,⟨⟨Z594,Z3877,Z594,Z594⟩,(R Z1336 u92 92),(R Z2142 u58 58),(R (R Z2856 u103 103) u120 120)⟩,⟨⟨(R u71 Z751 71),Z4017,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1509,(R u101 Z2317 101),(R u121 Z3132 121)⟩⟩,⟨⟨⟨Z182,Z3397,Z182,Z182⟩,Z961,Z1652,Z2488⟩,⟨⟨Z464,Z3733,Z464,Z464⟩,(R u7 Z1149 7),(R u37 Z1910 37),Z2677⟩,⟨⟨Z631,Z3948,Z631,Z631⟩,Z1387,Z2193,(R u121 Z2933 121)⟩,⟨⟨Z790,(R (R Z4046 u56 56) u120 120),Z790,Z790⟩,Z1532,Z2346,Z3192⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3500,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1020 u92 92),Z1750,Z2560⟩,⟨⟨Z487,Z3780,Z487,Z487⟩,Z1210,(R (R Z2034 u39 39) u56 56),(R u101 Z2740 101)⟩,⟨⟨Z676,Z3973,Z676,Z676⟩,(R u28 Z1408 28),(R u60 Z2231 60),(R u121 Z2980 121)⟩,⟨⟨Z833,Z4073,Z833,Z833⟩,Z1555,Z2373,Z3234⟩⟩,⟨⟨⟨(R u71 Z361 71),Z3596,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1074 u69 69),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2590⟩,⟨⟨Z531,Z3837,Z531,Z531⟩,(R u121 Z1268 121),(R Z2086 u33 33),Z2798⟩,⟨⟨(R u7 Z710 7),Z3994,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1487,Z2267,(R u121 Z3038 121)⟩,⟨⟨Z891,Z4135,Z891,Z891⟩,Z1582,Z2401,(R u60 Z3270 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3331,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,Z4161,Z917,Z917⟩,Z1609,Z2464⟩,⟨⟨(R u65 Z427 65),Z3690,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1119,Z1868,Z2646⟩,⟨⟨(R Z598 u92 92),Z3881,(R Z598 u92 92),(R Z598 u92 92)⟩,(R Z1340 u92 92),Z2152,(R u57 Z2921 57)⟩,⟨⟨Z762,Z4025,Z762,Z762⟩,Z1513,Z2330,(R u121 Z3142 121)⟩⟩,⟨⟨⟨Z186,Z3424,Z186,Z186⟩,Z970,(R Z1657 u92 92),(R u57 Z2499 57)⟩,⟨⟨Z472,Z3753,Z472,Z472⟩,(R u71 Z1165 71),(R u101 Z1933 101),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨Z641,Z3955,Z641,Z641⟩,(R Z1391 u92 92),Z2218,(R u121 Z2937 121)⟩,⟨⟨Z796,Z4053,Z796,Z796⟩,Z1538,Z2353,Z3206⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3519,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1025,Z1755,(R Z2566 u58 58)⟩,⟨⟨Z493,Z3789,Z493,Z493⟩,Z1222,Z2052,Z2753⟩,⟨⟨Z681,Z3978,Z681,Z681⟩,(R u60 (R u28 Z1412 28) 60),(R u60 Z2237 60),Z2999⟩,⟨⟨(R u65 Z847 65),Z4078,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1560,Z2377,Z3253⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3632,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1081,Z1819,Z2594⟩,⟨⟨(R Z541 u67 67),Z3859,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u121 Z1276 121),(R u121 Z2102 121),(R Z2802 u120 120)⟩,⟨⟨(R u7 Z722 7),Z3999,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1497,(R u37 Z2281 37),(R u60 (R u28 Z3061 28) 60)⟩,⟨⟨Z897,Z4140,Z897,Z897⟩,Z1586,Z2411,(R u60 Z3277 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465302 ok2465302)
