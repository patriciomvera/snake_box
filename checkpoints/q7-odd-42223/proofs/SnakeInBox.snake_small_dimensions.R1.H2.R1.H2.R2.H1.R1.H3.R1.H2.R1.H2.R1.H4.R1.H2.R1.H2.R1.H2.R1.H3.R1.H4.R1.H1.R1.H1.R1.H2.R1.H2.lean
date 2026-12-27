import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2082006 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 11543371820) (lf 286739) (lf 286739)) (lf 35737416605737) (lf 69825498701855) (lf 70926889525313)) (node (node (lf 11879456909) (lf 16107044936) (lf 11879456909) (lf 11879456909)) (lf 12819325103) (lf 131407143297191) (lf 3522857)) (node (lf 990879889489035404) (lf 1053962173398220994) (lf 9298226494919463764140) (lf 3457381)) (node (lf 25841275035683) (lf 121510330785989) (lf 7852564565) (lf 15301927012))) (node (node (node (lf 4630814725) (lf 14227767348) (lf 4630814725) (lf 4630814725)) (lf 1466515) (lf 106390194929471084095537232) (lf 3227907)) (node (node (lf 1220629) (lf 123159530176596) (lf 1220629) (lf 1220629)) (lf 680003) (lf 132506789404901) (lf 3408193)) (node (lf 1318945) (lf 15906480269) (lf 140203773452463) (lf 3285391)) (node (lf 10920688686960707141640) (lf 53332287332377) (lf 17114833147) (lf 647192))) (node (node (node (lf 1368199) (lf 138550948364346) (lf 1368199) (lf 1368199)) (lf 138001260044443) (lf 7181492323) (lf 3211535)) (node (node (lf 116558702747780) (lf 138553901154406) (lf 116558702747780) (lf 116558702747780)) (lf 125907840311429) (lf 9224444023324234498218) (lf 3195211)) (node (lf 123156108132496) (lf 53331750363153) (lf 132507192074449) (lf 3441021)) (node (lf 130304007577771) (lf 9224371956933029675162) (lf 141304224768221) (lf 10469572636))) (node (node (node (lf 9961593105864873607174) (lf 14228676692) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8389140533) (lf 107598678058756990325784612) (lf 3490073)) (node (lf 10404369013426501156891) (lf 647245) (lf 132507057873069) (lf 3359067)) (node (lf 55528894275619) (lf 1794259) (lf 1007699) (lf 1105960)) (node (lf 11879702699) (lf 121510733455517) (lf 115457138711701987074490430) (lf 589864)))) (node (node (node (node (lf 1204357) (lf 125355869110316) (lf 1204357) (lf 1204357)) (lf 62125695639569) (lf 17114603743) (lf 141304359002353)) (node (node (lf 7674638256168252833928) (lf 14228774996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 140200551866527) (lf 1071984270166769830) (lf 3457327)) (node (lf 2080595991) (lf 7315529805) (lf 69826572574823) (lf 3408231)) (node (lf 15503515811) (lf 990910679573217428) (lf 17248887001) (lf 16912449543))) (node (node (node (lf 13221568645) (lf 16107044916) (lf 13221568645) (lf 13221568645)) (lf 3557072917) (lf 106390194929469984315408416) (lf 3293443)) (node (node (lf 29139004497941) (lf 138552693194836) (lf 29139004497941) (lf 29139004497941)) (lf 1859779) (lf 131957033582820) (lf 3522881)) (node (lf 18143888220177) (lf 778319) (lf 9372026984762097385646) (lf 3457393)) (node (lf 1400875) (lf 1777877) (lf 17114816747) (lf 15301640216))) (node (node (node (lf 22541666230281) (lf 589888) (lf 22541666230281) (lf 22541666230281)) (lf 1126004372998013082) (lf 15772475619) (lf 3326223)) (node (lf 1237139) (lf 1026932878448541828) (lf 62129722712109) (lf 3342667)) (node (lf 11208532131) (lf 101553901283135817486237712) (lf 9445818464107209818288) (lf 3359103)) (node (lf 130304007577765) (lf 53332555767885) (lf 140754468946140) (lf 123155772080156))) (node (node (node (lf 1302663) (lf 15436636262) (lf 1302663) (lf 1302663)) (lf 3557138461) (lf 1062977070778040516) (lf 3391779)) (node (lf 120409073868947) (lf 745539) (lf 139104396091621) (lf 3318163)) (node (lf 55528894308389) (lf 51132995625029) (lf 679987) (lf 1105972)) (node (lf 11745452199) (lf 123709890928797) (lf 1153061709118554302) (lf 15033172008)))) (node (node (node (node (lf 1335431) (lf 139649520484396) (lf 1335431) (lf 1335431)) (lf 97318457409680) (lf 17114587295) (lf 17249050865)) (node (node (lf 82814444134824463330082835) (lf 15302516836) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4362592305) (lf 62129454243913) (lf 3473717)) (node (lf 10805829787) (lf 7315496973) (lf 69826438324271) (lf 3359083)) (node (lf 22542605918217) (lf 14967054535) (lf 17181769944) (lf 327704))) (node (node (node (lf 13221666949) (lf 13087752250) (lf 13221666949) (lf 13221666949)) (lf 1564839) (lf 9445746397716005191888) (lf 3482023)) (node (node (lf 46732801155093) (lf 131956428636256) (lf 46732801155093) (lf 46732801155093)) (lf 55531042054213) (lf 109412288176133265261609002) (lf 3227975)) (node (lf 35736342700049) (lf 1827023) (lf 62129856716849) (lf 3359091)) (node (lf 102815948431523) (lf 6376104027) (lf 16846119099) (lf 17046683672))) (node (node (node (lf 79791760533807327459983364) (lf 15033172032) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4362559533) (lf 1876069) (lf 3211543)) (node (lf 48930482233353) (lf 12027736546106338197510) (lf 62129722662957) (lf 3260753)) (node (lf 11476983971) (lf 132506252353681) (lf 1007733) (lf 3473791)) (node (lf 1062944631225090188) (lf 53332555702301) (lf 69827243663455) (lf 138548935098396))) (node (node (node (lf 927837191354318982) (lf 16913031292) (lf 927837191354318982) (lf 927837191354318982)) (lf 1564735) (lf 1062977070777794724) (lf 3227943)) (node (lf 2214830101) (lf 1679555) (lf 139104396091565) (lf 3440993)) (node (lf 88255274414894044026257412) (lf 48933972254741) (lf 2056371) (lf 1597575)) (node (lf 16040452263) (lf 139103053717709) (lf 2105473) (lf 16912449576)))) (node (node (node (node (lf 873787397950718084) (lf 1597492) (lf 873787397950718084) (lf 873787397950718084)) (lf 3557187619) (lf 53332690018385) (lf 1157564759124345056)) (node (node (lf 14161191059) (lf 16912449615) (lf 14161191059) (lf 14161191059)) (lf 8657575969) (lf 62129454227497) (lf 3277117)) (node (lf 10671579287) (lf 15906480325) (lf 140203907735787) (lf 3309933)) (node (lf 57727112241161) (lf 122060287819926) (lf 8389615707) (lf 524312))) (node (node (node (lf 188423) (lf 123157785346106) (lf 188423) (lf 188423)) (lf 1531963) (lf 1859683) (lf 3178761)) (node (node (lf 117108525670533) (lf 131956697071716) (lf 117108525670533) (lf 117108525670533)) (lf 97926090784102505085681668) (lf 16040943843) (lf 3457353)) (node (lf 87046201075363972919820304) (lf 62127843418185) (lf 111225898279995991998988336) (lf 3187075)) (node (lf 1053944579064422562) (lf 16846135515) (lf 8389615709) (lf 102265050841116))) (node (node (node (lf 95118293082253) (lf 16912449600) (lf 95118293082253) (lf 95118293082253)) (lf 3959857181) (lf 59930162274341) (lf 3375385)) (node (lf 10330573015638421454856) (lf 99135754491495030974873608) (lf 110016382146554406048989228) (lf 3424597)) (node (lf 8338730055520019054755) (lf 5704933395) (lf 974947) (lf 1105944)) (node (lf 4228243495) (lf 123709890978005) (lf 115457138711704186634747998) (lf 12482723880))) (node (node (node (lf 5435957257) (lf 14227767368) (lf 5435957257) (lf 5435957257)) (lf 69823216705583) (lf 108203214782563847118569510) (lf 3408169)) (node (lf 720662262378037388) (lf 1925327) (lf 130307497500845) (lf 3539297)) (node (lf 125355869642914) (lf 102762974726248130400632852) (lf 137454121795762) (lf 14227767303)) (node (lf 62125695688749) (lf 9298167940976811344076) (lf 70927023743073) (lf 11543248940))))) (node (node (node (node (node (lf 548883) (lf 13892943916) (lf 548883) (lf 548883)) (lf 62125695672361) (lf 12913153249393756454942) (lf 70926889394241)) (node (node (lf 11879456905) (lf 16912449608) (lf 11879456905) (lf 11879456905)) (lf 12819325087) (lf 1071984270166999238) (lf 3195179)) (node (lf 1302559) (lf 1679437) (lf 1957999) (lf 3506533)) (node (lf 56627600613411) (lf 121510330785941) (lf 7852564533) (lf 15436144742))) (node (node (node (lf 78582687194285503361908741) (lf 15033172020) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12550824099) (lf 106389051217826615441096736) (lf 3252619)) (node (node (lf 29138736029715) (lf 125358553464916) (lf 29138736029715) (lf 29138736029715)) (lf 1614019) (lf 15638257893) (lf 3440961)) (node (lf 35736342749209) (lf 8707854109071898083468) (lf 9372026984762366017742) (lf 3375473)) (node (lf 10920940892388331929636) (lf 48933972287513) (lf 16980599019) (lf 1695768))) (node (node (node (lf 1630343) (lf 139650460008506) (lf 1630343) (lf 1630343)) (lf 855786745484361882) (lf 15504023779) (lf 3244303)) (node (node (lf 1237015) (lf 138554572243056) (lf 1237015) (lf 1237015)) (lf 125908377182341) (lf 1941613) (lf 3244363)) (node (lf 1335331) (lf 62127843385361) (lf 9445818464107210014928) (lf 3473789)) (node (lf 130303739125925) (lf 1810525) (lf 141304224653533) (lf 10469629980))) (node (node (node (lf 1302673) (lf 15033172035) (lf 1302673) (lf 1302673)) (lf 4362444829) (lf 107598678076771388835266596) (lf 3522841)) (node (lf 102815008792731) (lf 630851) (lf 139104127639781) (lf 3391835)) (node (lf 29140078370853) (lf 1728659) (lf 1007667) (lf 11543085063)) (node (lf 11879702695) (lf 139103053766813) (lf 141304358887615) (lf 647208)))) (node (node (node (node (lf 1335429) (lf 126455380754476) (lf 1335429) (lf 1335429)) (lf 62126769446929) (lf 15101321375) (lf 141304359002337)) (node (node (lf 1204243) (lf 15033172047) (lf 1204243) (lf 1204243)) (lf 17114325167) (lf 1908841) (lf 3375413)) (node (lf 4228112407) (lf 6241755205) (lf 62129856897071) (lf 3457383)) (node (lf 15503581351) (lf 972894631594852500) (lf 2105577) (lf 16912539772))) (node (node (node (lf 11074117765) (lf 16912449588) (lf 11074117765) (lf 11074117765)) (lf 11363716796102272647188) (lf 123710025212113) (lf 3326211)) (node (node (lf 46731190542357) (lf 139652204838996) (lf 46731190542357) (lf 46731190542357)) (lf 1613893) (lf 1925227) (lf 3547567)) (node (lf 35736342732825) (lf 909391) (lf 9372022478413690945710) (lf 3482023)) (node (lf 10994520702001000833058) (lf 1843417) (lf 17114816731) (lf 15435874328))) (node (node (node (lf 40133852274697) (lf 647232) (lf 40133852274697) (lf 40133852274697)) (lf 1126002723126591642) (lf 15504007331) (lf 3490065)) (node (lf 1302679) (lf 1026937276495052932) (lf 68726792478821) (lf 3178833)) (node (lf 11476967587) (lf 132506252353741) (lf 9445818464106941382832) (lf 3383707)) (node (lf 792728653582860428) (lf 68725987057749) (lf 139105000063196) (lf 125354795368476))) (node (node (node (lf 1433759) (lf 16107044931) (lf 1433759) (lf 1433759)) (lf 8389042221) (lf 1062977070778040484) (lf 3522851)) (node (lf 981871590655615122) (lf 876635) (lf 132507057823949) (lf 3342687)) (node (lf 55528088969221) (lf 46734814781461) (lf 111830139851395718072385586) (lf 12483354682)) (node (lf 12819226795) (lf 139103322218701) (lf 1153061709118423230) (lf 15301640232)))) (node (node (node (node (lf 1335443) (lf 12482723892) (lf 1335443) (lf 1335443)) (lf 131953275027600) (lf 9371954918371161129118) (lf 17249050849)) (node (node (lf 10134659219) (lf 15436734566) (lf 10134659219) (lf 10134659219)) (lf 4362592289) (lf 62129454243881) (lf 3506485)) (node (lf 10805829783) (lf 14027432133) (lf 69826438291503) (lf 3391851)) (node (lf 57727112241189) (lf 122060287918278) (lf 2056315) (lf 11543085080))) (node (node (node (lf 13221798021) (lf 12482838586) (lf 13221798021) (lf 13221798021)) (lf 1564823) (lf 8302034753247350751392) (lf 3514795)) (node (node (lf 46732801122309) (lf 138553498501216) (lf 46732801122309) (lf 46732801122309)) (lf 46734143692805) (lf 16040960235) (lf 3342663)) (node (lf 53328528744465) (lf 1958095) (lf 70926084186161) (lf 3391859)) (node (lf 129205167038635) (lf 104576584825608357357961242) (lf 9372081034554964132026) (lf 10469310492))) (node (node (node (lf 79791760605864921497911300) (lf 15301640256) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4362559517) (lf 59930162520101) (lf 3227927)) (node (lf 10330320810210796666888) (lf 1035941177349128326) (lf 68727060930637) (lf 3342673)) (node (lf 12013854883) (lf 1008921229322190992) (lf 958563) (lf 3506559)) (node (lf 1062946280693858444) (lf 68725718556749) (lf 69826975227967) (lf 139648446742556))) (node (node (node (lf 1187857) (lf 17047249022) (lf 1187857) (lf 1187857)) (lf 69823350956091) (lf 1892455) (lf 3309863)) (node (lf 6241361941) (lf 1794253) (lf 132507057627309) (lf 3473761)) (node (lf 125905692565667) (lf 51132995510293) (lf 1859795) (lf 589831)) (node (lf 16040583343) (lf 121510330736797) (lf 70927023841393) (lf 17046683688)))) (node (node (node (node (lf 1089541) (lf 589876) (lf 1089541) (lf 1089541)) (lf 3557187603) (lf 53332690018337) (lf 3162371)) (node (node (lf 10403111059) (lf 16913129596) (lf 10403111059) (lf 10403111059)) (lf 11806492703664705503264) (lf 57731139051561) (lf 3277119)) (node (lf 12819095707) (lf 13758931085) (lf 140203907735783) (lf 3162479)) (node (lf 26940786647049) (lf 122059885166742) (lf 8523833451) (lf 548888))) (node (node (node (lf 319495) (lf 125356808634426) (lf 319495) (lf 319495)) (lf 105015911211163) (lf 6913040483) (lf 3211529)) (node (node (lf 85771907383428) (lf 138553766936676) (lf 85771907383428) (lf 85771907383428)) (lf 97926681079912863791333380) (lf 16846282987) (lf 3490121)) (node (lf 123705863954589) (lf 62128917192781) (lf 111225898279995991730552880) (lf 3219847)) (node (lf 1417261) (lf 14832853147) (lf 8389501021) (lf 10469507100))) (node (node (node (lf 95118293049477) (lf 17046683712) (lf 95118293049477) (lf 95118293049477)) (lf 8389091381) (lf 107598678076773038304280644) (lf 3408153)) (node (lf 10330573015638421438472) (lf 99135754527523827993837576) (lf 110016824868412175078228012) (lf 3473749)) (node (lf 1351717) (lf 1745107) (lf 974931) (lf 10469212167)) (node (lf 7449468967) (lf 139103322218715) (lf 115457138711704186634747966) (lf 524328))) (node (node (node (lf 5436219409) (lf 15033172040) (lf 5436219409) (lf 5436219409)) (lf 69823216705567) (lf 128108608643271) (lf 3424553)) (node (lf 990879889489084564) (lf 1794243) (lf 139104127393965) (lf 3375461)) (node (lf 125355399856260) (lf 102762974708232082422267924) (lf 8389566565) (lf 14228185172)) (node (lf 35737416622121) (lf 8265136760400524181660) (lf 70927023743041) (lf 11543273516))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116559775957036) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 35737416572945) (lf 15101321435) (lf 70926084087873)) (node (node (lf 11879587985) (lf 17046683720) (lf 11879587985) (lf 11879587985)) (lf 17114325179) (lf 1071984270166999206) (lf 3309867)) (node (lf 2214846487) (lf 5436448837) (lf 69826572574827) (lf 3539301)) (node (lf 56628003282983) (lf 121510599237829) (lf 7852433461) (lf 16107044871))) (node (node (node (lf 10000343173) (lf 15301640244) (lf 10000343173) (lf 10000343173)) (lf 12550824083) (lf 106390194929471084095537184) (lf 3260675)) (node (node (lf 46730922074131) (lf 126458065109076) (lf 46730922074131) (lf 46730922074131)) (lf 1630403) (lf 16175145191) (lf 3473729)) (node (lf 53328528793625) (lf 663631) (lf 8855513644349823500462) (lf 3408241)) (node (lf 10920940892388331929608) (lf 53332287234073) (lf 16980599003) (lf 14227767320))) (node (node (node (lf 1122313) (lf 548928) (lf 1122313) (lf 1122313)) (lf 1126004372998078634) (lf 15772459235) (lf 3260687)) (node (node (lf 17044108140563) (lf 139654083887216) (lf 17044108140563) (lf 17044108140563)) (lf 1026937276964839618) (lf 62129722712165) (lf 3260747)) (node (lf 2617548835) (lf 62128917192721) (lf 9445818464107210014896) (lf 3506557)) (node (lf 130303739125901) (lf 53332555817045) (lf 1153060609606910172) (lf 13892812828))) (node (node (node (lf 1433745) (lf 15033983072) (lf 1433745) (lf 1433745)) (lf 8389140525) (lf 107598678076773038304034852) (lf 3195163)) (node (lf 102814874558611) (lf 745549) (lf 130307900350637) (lf 3490139)) (node (lf 55528357437477) (lf 14698569875) (lf 811091) (lf 11543830572)) (node (lf 12819243183) (lf 123709890928845) (lf 140204578824415) (lf 1695784)))) (node (node (node (node (lf 1597573) (lf 131952938975276) (lf 1597573) (lf 1597573)) (lf 132503030849709) (lf 140202833862815) (lf 17249067249)) (node (node (lf 1543675923) (lf 15034081376) (lf 1543675923) (lf 1543675923)) (lf 17114325151) (lf 62129454243941) (lf 3391797)) (node (lf 6375596055) (lf 7315497029) (lf 69826572574767) (lf 3539303)) (node (lf 1035923583015338118) (lf 990909030104334484) (lf 2105561) (lf 17046757502))) (node (node (node (lf 13221601413) (lf 17046683700) (lf 13221601413) (lf 13221601413)) (lf 1466535) (lf 141302345490653) (lf 3350935)) (node (node (lf 29138736029701) (lf 125359358771296) (lf 29138736029701) (lf 29138736029701)) (lf 46734412161093) (lf 7449976939) (lf 3178821)) (node (lf 53328528777241) (lf 1712335) (lf 1974385) (lf 3506545)) (node (lf 10994736881380318609451) (lf 15101272277) (lf 17114816699) (lf 16107044888))) (node (node (node (lf 40134926016521) (lf 1695808) (lf 40134926016521) (lf 40134926016521)) (lf 9224227823600260169882) (lf 15772442787) (lf 3522835)) (node (lf 48930482233367) (lf 1630279) (lf 68727060930661) (lf 3211601)) (node (lf 12013838499) (lf 123709085556881) (lf 9445818463007429755056) (lf 3408255)) (node (lf 1062946280693907620) (lf 53332555767837) (lf 140754468831452) (lf 126454307012636))) (node (node (node (lf 1695903) (lf 16107724912) (lf 1695903) (lf 1695903)) (lf 8389042205) (lf 1044961022799544484) (lf 3195173)) (node (lf 981886983952621714) (lf 12175328519692063703106) (lf 132507057823917) (lf 3375457)) (node (lf 55528894341157) (lf 51133264076869) (lf 2056419) (lf 524295)) (node (lf 16040452267) (lf 123709890863261) (lf 1153061708313116862) (lf 15435874344)))) (node (node (node (node (lf 1597587) (lf 524340) (lf 1597587) (lf 1597587)) (lf 1466419) (lf 1843297) (lf 141304224686305)) (node (node (lf 10403094675) (lf 16107044943) (lf 10403094675) (lf 10403094675)) (lf 8657575999) (lf 57731273269289) (lf 3522869)) (node (lf 12819112095) (lf 14832771277) (lf 110620845065368920025317422) (lf 3178861)) (node (lf 26940786663433) (lf 122060287918230) (lf 8523849851) (lf 426008))) (node (node (node (lf 7231862348606289805445) (lf 13893058618) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1368215) (lf 9445746397716005191840) (lf 3522821)) (node (node (lf 83418980840616371454885892) (lf 139653010145376) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 55531042086981) (lf 16846266603) (lf 3408201)) (node (lf 53330676293657) (lf 1712209) (lf 111225898279995991999184976) (lf 3252619)) (node (lf 129205167022243) (lf 14967087323) (lf 2072701) (lf 94568469331996))) (node (node (node (lf 1155085) (lf 15435874368) (lf 1155085) (lf 1155085)) (lf 8389140539) (lf 55531981545509) (lf 3277079)) (node (lf 10330573015638421454868) (lf 44535120437257) (lf 68726792429645) (lf 3375445)) (node (lf 12013887651) (lf 1728595) (lf 958547) (lf 3539327)) (node (lf 4228259887) (lf 105181121531399715726917660) (lf 69826975096895) (lf 11543085096))) (node (node (node (lf 2214731785) (lf 647240) (lf 2214731785) (lf 2214731785)) (lf 69823350956079) (lf 108203214782563847118798918) (lf 3326247)) (node (lf 121506840682651) (lf 1925325) (lf 139104127590605) (lf 3490145)) (node (lf 125905692565637) (lf 102762974726248130400632900) (lf 1859763) (lf 1105992)) (node (lf 8781505959783715651750) (lf 139103053717661) (lf 70927023841377) (lf 11543150636)))) (node (node (node (node (lf 2483101701) (lf 647220) (lf 2483101701) (lf 2483101701)) (lf 1532083) (lf 53332689952801) (lf 3187075)) (node (node (lf 14161240211) (lf 17046683727) (lf 14161240211) (lf 14161240211)) (lf 565315) (lf 62129453998121) (lf 3350935)) (node (lf 14966579355) (lf 15906611405) (lf 140203907735727) (lf 3211631)) (node (lf 57727112224777) (lf 1777753) (lf 8523833435) (lf 1597464))) (node (node (node (lf 581639) (lf 126456320278586) (lf 581639) (lf 581639)) (lf 138001528610987) (lf 7181475939) (lf 3227913)) (node (node (lf 116558702747794) (lf 139653278580836) (lf 116558702747794) (lf 116558702747794)) (lf 125908377247941) (lf 16040943787) (lf 3539273)) (node (lf 123705863938193) (lf 53331750395921) (lf 111225898279994892218925104) (lf 3391869)) (node (lf 90673421184014633310388236) (lf 16846151899) (lf 114852675792889672658419804) (lf 10469531676))) (node (node (node (lf 112711552966797) (lf 1597512) (lf 112711552966797) (lf 112711552966797)) (lf 4362510381) (lf 107598678076773038304280612) (lf 3424537)) (node (lf 1269787) (lf 99135754527527676485877768) (lf 132507057873125) (lf 3490133)) (node (lf 29139809902627) (lf 14698586323) (lf 974899) (lf 10470088732)) (node (lf 7449600047) (lf 123709890977949) (lf 115457138711704186634616894) (lf 548904))) (node (node (node (lf 82209907429036952849055752) (lf 15301640264) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11732417495893935505438) (lf 131407277777095) (lf 3457321)) (node (lf 990879889489084556) (lf 1925315) (lf 8855504637150434525356) (lf 3391845)) (node (lf 125355869642884) (lf 102762974726246480931749908) (lf 8389566549) (lf 15033171975)) (node (lf 62125695688745) (lf 1826911) (lf 70927023611969) (lf 13087637548))))) (node (node (node (node (node (lf 1106053) (lf 123156845821996) (lf 1106053) (lf 1106053)) (lf 62126769446953) (lf 140202833862875) (lf 17249067261)) (node (node (lf 14027071633) (lf 14227767375) (lf 14027071633) (lf 14027071633)) (lf 140200551866543) (lf 1044962122311188646) (lf 3391789)) (node (lf 4228128799) (lf 6241787981) (lf 62129856929839) (lf 3359079)) (node (lf 10847144907794593103878) (lf 990910679573217476) (lf 8523800679) (lf 16107233392))) (node (node (node (lf 11074084997) (lf 15435874356) (lf 11074084997) (lf 11074084997)) (lf 3557187621) (lf 106390194929471083827036192) (lf 3285391)) (node (node (lf 46732801122323) (lf 131955623329876) (lf 46732801122323) (lf 46732801122323)) (lf 1728707) (lf 16175145189) (lf 3506497)) (node (lf 53330676293663) (lf 647239) (lf 9372026984762365821102) (lf 3441009)) (node (lf 10920940892388331913224) (lf 15101272277) (lf 16980598971) (lf 15033171992))) (node (node (node (lf 22541666164741) (lf 1597504) (lf 22541666164741) (lf 22541666164741)) (lf 1126004372998078618) (lf 15369789603) (lf 3293455)) (node (node (lf 1252017190627065862) (lf 139654889193596) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 954875284410613892) (lf 68727060930667) (lf 3293515)) (node (lf 87650737709102135901454371) (lf 101553310987325458780586000) (lf 8892402629997261095088) (lf 3539325)) (node (lf 97318390243469) (lf 68725718605909) (lf 140754468946156) (lf 116558702215196))) (node (node (node (lf 1695889) (lf 15302418532) (lf 1695889) (lf 1695889)) (lf 8389140509) (lf 130307766132933) (lf 3178785)) (node (lf 120409073885339) (lf 876621) (lf 139104127639725) (lf 3277149)) (node (lf 29139809902597) (lf 1744981) (lf 811059) (lf 425991)) (node (lf 16040468655) (lf 139103322218709) (lf 1153061709118554334) (lf 14227767336)))) (node (node (node (node (lf 1204359) (lf 138550008840236) (lf 1204359) (lf 1204359)) (lf 132503030833297) (lf 17114587355) (lf 17249067233)) (node (node (lf 3422740499) (lf 15301640271) (lf 3422740499) (lf 3422740499)) (lf 1144019321196232862) (lf 57731273498665) (lf 3424565)) (node (lf 6375858207) (lf 7315628109) (lf 69826438324327) (lf 3211625)) (node (lf 26940786663461) (lf 990910679573102740) (lf 1908953) (lf 10469212184))) (node (node (node (lf 11074183301) (lf 12482773050) (lf 11074183301) (lf 11074183301)) (lf 1466519) (lf 141302345490593) (lf 3449251)) (node (node (lf 46730922074117) (lf 126458870415456) (lf 46730922074117) (lf 46730922074117)) (lf 55530505183301) (lf 7315742763) (lf 3227973)) (node (lf 53330676293661) (lf 1695943) (lf 62129856946225) (lf 3539313)) (node (lf 102816082665643) (lf 1794139) (lf 16846250171) (lf 16912449560))) (node (node (node (lf 40134926082057) (lf 14227767360) (lf 40134926082057) (lf 40134926082057)) (lf 4362559541) (lf 8634112179769926238370) (lf 3195157)) (node (lf 18143619751945) (lf 12027628456416746422278) (lf 62129722662989) (lf 3244369)) (node (lf 15235063971) (lf 132505178579089) (lf 974965) (lf 3441023)) (node (lf 1062946280693907596) (lf 68725987057741) (lf 2089087) (lf 131951865233436))) (node (node (node (lf 1695919) (lf 16912449603) (lf 1695919) (lf 1695919)) (lf 11658900736126495326236) (lf 1062975421309026468) (lf 3211559)) (node (lf 1286173) (lf 1695949) (lf 139104396091597) (lf 3408225)) (node (lf 55528894275589) (lf 51133264076821) (lf 2056403) (lf 1105984)) (node (lf 12819226791) (lf 139103322218653) (lf 1148555359906676926) (lf 16107044904)))) (node (node (node (node (lf 1597603) (lf 548916) (lf 1597603) (lf 1597603)) (lf 3959857203) (lf 53332690051153) (lf 17248952545)) (node (node (lf 12013707411) (lf 16107823216) (lf 12013707411) (lf 12013707411)) (lf 4362477601) (lf 62129454227529) (lf 3244349)) (node (lf 14966595743) (lf 14832738501) (lf 132507192090855) (lf 3195245)) (node (lf 57727649128487) (lf 118761350283414) (lf 8389615723) (lf 12482723864))) (node (node (node (lf 73735) (lf 116560715481146) (lf 73735) (lf 73735)) (lf 104465551376534) (lf 9445746396616225063072) (lf 3547567)) (node (node (lf 117108525670547) (lf 126459138850916) (lf 117108525670547) (lf 117108525670547)) (lf 55531042021381) (lf 15906726059) (lf 3424585)) (node (lf 53330676293649) (lf 53331750395977) (lf 111225898279995991999184944) (lf 3449251)) (node (lf 1053937981860438178) (lf 14832853203) (lf 8389615725) (lf 10469408796))) (node (node (node (lf 95117487743109) (lf 16107044928) (lf 95117487743109) (lf 95117487743109)) (lf 3959857197) (lf 59930430971941) (lf 3326231)) (node (lf 10330573011789929414664) (lf 99135754527527676485877828) (lf 68726792429613) (lf 3391829)) (node (lf 15235113123) (lf 6107603027) (lf 1007735) (lf 196615)) (node (lf 7449485359) (lf 105181121517887267174711324) (lf 69826438225983) (lf 426024))) (node (node (node (lf 3288473609) (lf 1695816) (lf 3288473609) (lf 3288473609)) (lf 69823350956063) (lf 108203214782563847118798886) (lf 3375401)) (node (lf 121506572230805) (lf 1794255) (lf 139104127590573) (lf 3514795)) (node (lf 94569074278532) (lf 102762089264516544363790356) (lf 1728691) (lf 1695879)) (node (lf 1450033) (lf 139103053652125) (lf 70927023841345) (lf 102266124582956)))) (node (node (node (node (lf 4630585349) (lf 1695796) (lf 4630585349) (lf 4630585349)) (lf 1466531) (lf 53332287299617) (lf 3195139)) (node (node (lf 7748434236364146507923) (lf 17047347326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 581699) (lf 13282160193960349040712) (lf 3375425)) (node (lf 14966841503) (lf 14832738445) (lf 140203773485287) (lf 3244399)) (node (lf 57727649128457) (lf 53332287332425) (lf 8523833403) (lf 589848))) (node (node (node (lf 1237127) (lf 131953878499386) (lf 1237127) (lf 1237127)) (lf 138001528610971) (lf 6778806307) (lf 3162383)) (node (node (lf 116558232961156) (lf 131956831289446) (lf 116558232961156) (lf 116558232961156)) (lf 117111747289221) (lf 15772442795) (lf 3162443)) (node (lf 88521290514576) (lf 62128917192777) (lf 141303419363565) (lf 3416479)) (node (lf 97318390292645) (lf 14967070875) (lf 141304224768237) (lf 13087506460))) (node (node (node (lf 253969) (lf 14227767363) (lf 253969) (lf 253969)) (lf 4362510365) (lf 107598382910851810972958756) (lf 3473689)) (node (lf 10404224882845128286226) (lf 99135754527527676485861384) (lf 139104396091627) (lf 3539285)) (node (lf 55528088969251) (lf 14295916691) (lf 1007715) (lf 327687)) (node (lf 91277957943850287122169894) (lf 139103053766869) (lf 115457138711704186097745982) (lf 1597480))) (node (node (node (lf 10805715085) (lf 15435874376) (lf 10805715085) (lf 10805715085)) (lf 11732696719070832476190) (lf 128108608413863) (lf 3506473)) (node (lf 990878240020267148) (lf 1925339) (lf 9298240007368015970476) (lf 3424613)) (node (lf 1368103) (lf 102762974726248130400518164) (lf 8389566517) (lf 15033491552)) (node (lf 62126769446959) (lf 69825498701915) (lf 70926889525345) (lf 11543314476))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdde1bb855506fd 0x1c217ec2fd0031 0x73a1bfc13d0276 0x1cfc34645558476) (w 0x232e073824a9193 0x1b0a317c62f0d1d 0x1417686210e6a 0x233639f86d68d1f)) (q (w 0x1c02354c6370d51 0x234634888cf8e56 0x188c31048d388ba 0x1cec3204621800a) (w 0x188e00280610c3e 0x1c1a46ac7370d45 0x236637d88d78e96 0x1b7246dc73f0e79))) (q (q (w 0x13b423546338c66 0x16403846dd894e 0x184316864891bb 0x74a46fc6b30c93) (w 0x1ce431c48e180b2 0x238e03080530c7e 0x15aa472c15b08d5 0x18cc34947318e62)) (q (w 0x23a639f865a91cf 0xd6c1c9468d8d1a 0x1a5631b869491d7 0x172a476c35d0af1) (w 0xd6c2bc48ef87ea 0x23ce1fe85d891e3 0x15e247ac70708ed 0x1d2c3a448f78b4e)))) (q (q (q (w 0x176447cc7230e93 0x236c39248fb8a6e 0x23fe1ad839691fb 0x1cf4480c73f0ddd) (w 0x1bd637b86f48e7b 0xea41c549038d4e 0x241e1f38388920b 0x1722484c3a90711)) (q (w 0xeb4483490b87ea 0x24362538590920f 0xe2a487c3e90711 0x244e1ad89118556) (w 0xbb4320873b0d81 0x1d2c391491580c2 0x24663a486ec922f 0x128c2c8491b8bb2))) (q (q (w 0x20c43b58018923b 0x1bfe39b86fe9063 0x1a0a430c8610031 0x232435046838e76) (w 0x248627b85c6923f 0x1a1a480c9010dad 0x1cec33246878e7e 0x248e1ae83888ccb)) (q (w 0x1bf2492c4f10b8d 0x249e39286fd8e7e 0x1c2494c6310d21 0x1b6a495c1e5022a) (w 0x1182496c7010e56 0x8aa468c22b11a2 0x1cac3a1492f8d2a 0x24ce2d6824c9263))))) (q (q (q (q (w 0x24d62c185851145 0x171249bc5a10b89 0x4fa49cc319062e 0x4fe2188437022e) (w 0x11a249dc4c30a8d 0x7ac038493d8886 0x20842c08824927f 0x9844074935926a)) (q (w 0x15fc454494184ba 0x9843d749438b0a 0x251e3038590928b 0x1c1a473c8e706f5) (w 0xf2c2144707922e 0x93c3fb49178bfe 0x1694180494984ba 0xe224a6c5a31297))) (q (q (w 0x45449f494f8ae6 0x44408ac2470496 0x18b631686c8927f 0x25462d385ad118d) (w 0x254e1fa835b0711 0xe524aac1b10495 0x10242f549578ade 0xa1c144807092b3)) (q (w 0xa2630385c8850f 0xbb24adc2810489 0x15b42e5495d8d82 0x2586284853492bf) (w 0x91a4adc1af12b5 0x1c44b1c0e30506 0x1cdc36c496592b6 0x17724b3c7410db3)))) (q (q (q (w 0x177a4b4c55d0ac6 0x104a2efc5e10aae 0xa6a2f0c11d077e 0x252a03bc07700ea) (w 0x17342e484df09de 0x82c1a2853c9297 0x25b639d861e92d7 0xbb24b7c43b08b9)) (q (w 0x17a230ec61d0d7e 0x111423446bf8ada 0xe1a4b9c4dd12e3 0xd841c9497586ba) (w 0x2140384977880a 0x1914390869a92f3 0x9fe030827f0d37 0x5e60bc800b02f9))) (q (q (w 0x252c2e383171299 0x5b40b487d482fb 0xb724a5c48b08ca 0x7424a6c49d067e) (w 0x235432e497b8366 0x198637b866092fb 0x74a08cc11901d9 0x189c362497f80ba)) (q (w 0xaf4237462785da 0x2606058837a8d8b 0x36a4c1c15b0455 0x261e1d18985809e) (w 0xdda4c4c3ab0b21 0x4b44c2498b8556 0x2636127885a930b 0x263e1cf82b106ed)))))) (q (q (q (q (q (w 0x2646230856506f5 0x169c421898d1059 0x26c08c498d8b42 0xe8409a80d48137) (w 0xac424b84648233 0x265637e86789327 0x23a436b499788ca 0x19f4395865e91d3)) (q (w 0x69c4cdc0db1333 0x4d44cec207009e 0x196032828e933f 0x10a2147c6c305d9) (w 0x235435b46c3867e 0x4d416f829b1343 0x235433d49a3867e 0x22d246ac1a70536))) (q (q (w 0x2ac4c249a58c26 0x26a6250846a934f 0x19ea4d5c31b08dd 0x1ce431f467b8e6e) (w 0x19f24d6c0610d96 0x1740e846318c62 0x26c608e80ec935f 0x1ad24d9c3a90b21)) (q (w 0x190403049b59192 0x18de31b86628c83 0x2612331c7370cb9 0xe943614985874a) (w 0x197439b86f1136f 0x1c0649887008cbb 0x1c0422d49318b7a 0x19f6494867c8e03)))) (q (q (q (w 0x24a6115856906f1 0x26e6027833f05bd 0xde24ddc56106f1 0x10a24dec57d0796) (w 0x16144c049bf8de2 0x270626185ca9303 0x270e0b48499034d 0xbb24e2c35b0715)) (q (w 0x98442d46c98d92 0x272646b8676938f 0x104a4e5c3ab0729 0x27361cb839906c2) (w 0x18f24e7c51b0905 0x1b5c1ba463d8e6a 0x1aba36bc73f0556 0x186c00246af8e6a))) (q (q (w 0x1d042de461b8e72 0x274e25e81b693a3 0x275622184450a55 0x275e06183fd0729) (w 0x152a4ecc33f0a79 0x1c22a5c333065a 0x1faa145c28b051a 0x1182146c16d02c6)) (q (w 0x23d21b5c56506d6 0x16407c48f58e96 0xee41dd824693b7 0x277e0b4880893bb) (w 0x90e12485710485 0x92628d86bf139d 0x182322c7210c89 0x1cec336469b8d36))))) (q (q (q (q (w 0x1afe281853a8cdb 0x199a28fc51f0bd1 0x199e030863f0e72 0x15221b5c36b06e9) (w 0x176c2de85030986 0x27862768470939f 0x22e2041c0830069 0x5a43d449e382d2)) (q (w 0x14642f449e58f22 0x16bc0d9824493cf 0x8da4f5c21d13d3 0x73a4f6c03f0082) (w 0x17aa18fc31d063e 0x1c724f7c3b9076a 0xbb428a86c10e76 0x27c62d782448d83))) (q (q (w 0x1c24f9c1b10489 0x1cc2106c20f041a 0x5a43ed47318e96 0x8aa4fbc85313eb) (w 0x27ee22e89f98ace 0x27f607e80950201 0x19d2495c0851255 0x12316c2ed0c5a)) (q (w 0x1a6c13e461f8c3e 0x14dc087820904fb 0x176c29b81fd0bb2 0x17be2d685ee8ceb) (w 0x1a6e002896d0ca1 0x1954322c64500c1 0x178619885e092db 0xb4a0f6c1ed13a5)))) (q (q (q (w 0xccc29542d3854a 0x113e154844e8a57 0x149a294c3330a51 0xccc29145278666) (w 0xb2e15182ca8a47 0xb12164c2a30591 0xcc420942c58546 0x149619985248827)) (q (w 0xd4a020c0410319 0xa8c163418d865a 0xd4e14285ee858f 0x31a2f7c33313a9) (w 0xc941a340c78072 0xb3e01e82ce868f 0x142168c03d05a1 0xdc0294051806e))) (q (q (w 0xae614e82b880a7 0x1452201c3290805 0xa7415d45158656 0xd2619283488577) (w 0x256a0c3c03b030d 0x139c4bd495b843a 0x25ae302896a92f7 0x238a4c9c5811325)) (q (w 0x1b449f48e3806e 0x24fe2c1894a80db 0x269a0bec2a302f9 0xcac360494b873e) (w 0x259610e89648d83 0x26724c8c5811321 0x12744cf499d893a 0x12cc29f8526933f))))))) (q (q (q (q (q (q (w 0x18ac00249a78bc6 0x189631280048c57 0x8a002c6290009 0x190c03040238c6a) (w 0x18d631f80608c53 0x1f2030c64700c1 0x1934048407d8c96 0x18fe33481468123)) (q (w 0x77a0a3c66b028d 0x1b1c17641df8d12 0x190e37183b285db 0xeca323c6e50765) (w 0x1c4c25843b38dc2 0x12c638884b08c97 0xeca2b5c7330ad5 0x1d2c25843b38e96))) (q (q (w 0x193639586b88963 0x1ca2334c72b0e15 0x1cac0ef466b8e56 0x1a2637b86ba83bf) (w 0x191a03ec6f700f9 0x1cfc31f46478dee 0x190e39f86428c7f 0x15aa325c73f0c95)) (q (w 0x1cdc35b456b8e7e 0x1a0635586808d6f 0x242011c6ab0045 0x1aac0a340918d56) (w 0x1aae39c871a828f 0x193a31ac7390c69 0x1cec38b464f8e76 0x187e39d861e8d73)))) (q (q (q (w 0x1ac235dc73b12b9 0x1cd432946b18e6a 0x19c639a86708ca7 0x1892363c7210da1) (w 0x1ba400246258e42 0x1863748060800b 0x195a176c6e905d9 0x1a7431546578d3a)) (q (w 0xaa615480188c57 0x62151c2a30031 0xa9c00c42f185e2 0xa961528018854f) (w 0x6217dc2fb0031 0x1ff400c469d90ba 0x1b863ef80188da3 0x62371c8730031))) (q (q (w 0x1efc00c46e590ce 0x1bde43480188dd3 0x62385c8190031 0x1e7400c4711908e) (w 0x1c5e43880188e27 0x6238dc8650031 0x54180401990da 0x360068300802b)) (q (w 0xc0200bc0170601 0xa7c16743018ee2 0xa7e14f82d0859f 0xa7a167c327059d) (w 0xcbc169429f864e 0xb4e0f989a685a3 0xc02152c0430549 0x1dd434e43018eee))))) (q (q (q (q (w 0x1b463b286d08d3b 0x1b8a370c7610dc1 0x1e0437246e38f1a 0x1ba63ae86e88dcb) (w 0x218237bc7830ded 0x1da438547218ef6 0x1c463b787108e17 0x1c5a389c7590e25)) (q (w 0x1dfc38d47178f16 0x663c380188e37 0x267a034c06900d9 0x54388406d874a) (w 0x21340d881b30e53 0x1cae42681b3001a 0x13b400b800d02f5 0x1cce0e781cb09c2))) (q (q (w 0xbea39ac0150e41 0x894125473781d2 0x1ecc0b487ca8e73 0x1cfe2b7838a8e77) (w 0x1fba3a5c2230495 0x9123aec7eb099a 0x1d8610e82850b5a 0x1d9607182830485)) (q (w 0x1cde2d88737048d 0x1dc610c821b0c41 0x1dd60e281c30069 0x1dde112822305f5) (w 0x1dee10e82851265 0xf023c0c4450af1 0x27a400a47838b62 0x27c400b4787844a)))) (q (q (q (w 0x1df4311479d8362 0xe22311c8631116 0x5940d347bf8ade 0x1ff625285908fbf) (w 0xc6416348198c22 0x110c423c46d08d6 0x130c22e485d8946 0xc9c46f829e90c3)) (q (w 0x14f433d872690cb 0xcfc33189be90cf 0xf34096898510d3 0x1844424885110ae) (w 0xdda436c0ab0c26 0x184c42842b38566 0x1cd600b873490e3 0x21ce02783a51299))) (q (q (w 0x1ba600b80150dd1 0x20c2445c04f1299 0x13ec418c017002a 0x17242e685a30b4a) (w 0x5c00a87129267 0xe84434894a92bb 0x176a434c12d079a 0xdcc214499f8e92)) (q (w 0x127419f898705be 0x1b424d3c3a1009e 0x269a368c015002e 0x1bd44d349bf826a) (w 0x13ec00649a78d6e 0x17242e685a30b4a 0x275619d891493a7 0x179a499c9d31265)))))) (q (q (q (q (q (w 0x12744d149e98ada 0x24ca4d1c04f040e 0xf242144933906a 0x274c00b872893ff) (w 0x173427d84e7109a 0x1c2a394c5c90b4a 0x1af2500c017002a 0x343884a038d02)) (q (w 0x1c2a502c017002a 0x281e00b8015001a 0x172426f84ef0b4a 0x216a504c81f0b9a) (w 0x26d416f4a0b8c0e 0xd641bc49b58456 0x1b9600a86e4941b 0x13bc368c00d0da1))) (q (q (w 0x22ba507c803101a 0x69a508c8b11032 0x36a509c04f093a 0x245250ac0490266) (w 0x173250bc3ff0802 0x344184a198986 0x126c15889909063 0x287635b87269437)) (q (w 0x287e2c385090bb5 0x288615582cd05ad 0x130c28184690906 0x1934335853d0a76) (w 0x141435d4a238886 0x289e1278798944b 0x28a61e283c90d91 0x1a3a515c2b108c1)))) (q (q (q (w 0x1e52516c0a70166 0x149a513c797144e 0x7c6241848703e2 0x184c14d81351045) (w 0x1adc33189be945f 0x26fe35386f50d46 0x181c51782731059 0x28bc4df881a945f)) (q (w 0x28be10386131046 0x11aa518c59f143d 0x289a519c4430946 0x13c4244a2f945e) (w 0x28de37a872c946b 0x28e606584130725 0x28ee4c882b11091 0x2052493c9270a6d))) (q (q (w 0x18dc4d34a2f945e 0x14ec39787270e5a 0x28bc40949a7867e 0xa6a517c6111052) (w 0x26fe1038135137e 0x17344e984fb1401 0x207c2e485a50b46 0x28f612887f49403)) (q (w 0x4ac3e44a019402 0x59422e4a3f826a 0x281e40f8a069483 0x281a521c4cf0a79) (w 0x204a522c4f509c6 0x280651788151402 0x28be32d88cd131d 0x1184523c6fd0d69))))) (q (q (q (q (w 0xf34517894a9493 0x1874365494b8156 0x123c22e4a2f8692 0x1b44194a4b8876) (w 0x15b4235815b00db 0x270a526c4f70b96 0x5a4036499b9336 0x18a2527c0b100db)) (q (w 0x31a528c27504ee 0x293441d4a538802 0x29360588949149e 0x20cc41e8509134d) (w 0x20ea527c48b0946 0x2c45268a4f00da 0x177a036c135040e 0x210a526c69f0e92))) (q (q (w 0x184c127883900da 0x1744fe406d8c0e 0xcc0b98711002a 0x168c2d2846908d6) (w 0x213427b85cb0ada 0x27f443687ba93fb 0x1fe2436c8710742 0x293e43689fd84ae)) (q (w 0x1a443188a351385 0x293c42981690456 0x162c10b80b10b0a 0x18cc4678a3a949f) (w 0x28ee11586930d22 0x21b442981690932 0x21c41d080b10b0a 0x293c10187f9042e)))) (q (q (q (w 0x28e651c839690db 0xb442e5856f0b4a 0x181c30984a309ee 0x28ea52ac5890ede) (w 0x122c52a885302d2 0x293c10187f910da 0x21c441783a1042e 0x1b6058858500da)) (q (w 0x1b441f824f10ad 0x24cc4a4406d8c22 0x35a436c06d049e 0x173251dc039006e) (w 0x58c4ef4a4f89ee 0x1ba600686e893bf 0x2812036c06d0e51 0x29562d28a05909a))) (q (q (w 0x18c452bca131091 0x95c4174a598d22 0x30c11b4a5b8ff2 0x21b40368a5a94bb) (w 0x8ac2b4898080db 0x1c1438186950c66 0x1b4500486d88c2 0x284c43c406d944e)) (q (w 0x3439a4a01840e 0x20dc12788208e6b 0x1b452dc84f144f 0x168c27185ca80db) (w 0x298647c853694bf 0x298e03580630425 0x23ee249850911f5 0x1772532c6f50cfd)))))))) (q (q (q (q (q (q (q (w 0x131429b4a6784f6 0x10742ef4a698a0a 0xf141bc4a6b8a76 0x10f422e4a6d86ae) (w 0x14c42ef44c5898a 0x161c2ec4a6f884e 0x93c42c4a718a12 0x29d6415884114e7)) (q (w 0x29d253bc3ab1165 0x93c3ed406d80da 0x5c00a86e094f3 0x29e43eb4a7b801a) (w 0x1f9453d4a798fb2 0x1b60368a7894f7 0x1aea4afc95f08dd 0x29e62628465056a))) (q (q (w 0x167c13c850d0bb5 0x14dc19d8a2494fb 0x10045334a258a7a 0xca42ec4a678b3e) (w 0x199c09c4a7f8656 0xdec18582ba8273 0x1ab430f835906f2 0x31a333c6350c82)) (q (w 0x2a061ac869b8d36 0xd5c1e283ff0765 0xd5c1d883788767 0x2a0e27b85ca8763) (w 0xdea542c811117a 0xf52543c2a1053a 0xdea1eac6270dce 0x109a185c3790616)))) (q (q (q (w 0x14da544c3250652 0x7640ee81a308b2 0xaa42bc4a8b83fa 0x1bd42134a8d854e) (w 0x1abc15d4a8f8692 0x22e2548c6cf08ba 0xc141bb4a9389ee 0xcac29d4a95860e)) (q (w 0xd242144a97864a 0xe401b80d89533 0x2a761e284249537 0x18843208507051d) (w 0xc2c1ea4a9f8c3e 0x19021eac3b106f2 0x289629e8a25068a 0x1e8c2d185a512b9))) (q (q (w 0x12409880da92bb 0x2a8e0ad8a129543 0x1fe2552c15f08b9 0x1fe2553c203040e) (w 0x169450347298e52 0x13a44044aa98b46 0x13c45494aab901a 0x5c00686e49527)) (q (w 0x2ab645c889109de 0x5c00680150031 0x13a427a8aaf912e 0x13c427d8aae9563) (w 0x12409480da955f 0x281427788568253 0x2ab65588aac9567 0x171252ac5a314a9))))) (q (q (q (q (w 0x344ae4ab189d2 0x25762d285a30f46 0x10ca39ac8890e69 0xff42ee4433866a) (w 0x3400a8716956b 0xd1a55bc89b002e 0x133c35d49ad935a 0x14da53cc4c514f2)) (q (w 0x5140d245078a0e 0x5ac0d34145834e 0x1fec48a4ab9808e 0x24523fdc8010ec6) (w 0x11ba51dca3b150e 0x262e26185bb1316 0x16f2552c43f1549 0x2af61e98abb89a6))) (q (q (w 0x1c6255fc5110bb5 0x2052176c4d905da 0x245226cc25504b6 0x188238cc75b0f7a) (w 0x141a560c28f087e 0x75c360450783fa 0x2b1608280d69587 0x2b1e0ed81d70345)) (q (w 0x2b26082810d0849 0x2b2e3a086d906ed 0x1b6a4dec3a11379 0x2b2c2de4acd8c9a) (w 0x2b2e2be83a10796 0x14ea48dc91b0841 0x4ac4c34acf91f2 0x23a406b412b8156)))) (q (q (q (w 0x2b4e26b8a4095a3 0xddc53682ad1229 0x198c3784ad5873e 0x2b6647c853495af) (w 0x23aa56dc5730715 0x8841514add8812 0x12d42a44adf843e 0xc5c3df44b58976)) (q (w 0xc4164473f8e7e 0x2b8e1c3838915c3 0x109246fc8df059d 0x198437a80d513ae) (w 0x237a572c22b0d26 0x237e23b8475030a 0x21b62c0816910d9 0x8aa254c4730951))) (q (q (w 0x159c2b288e791ce 0x21b62c0816910da 0xb42573c25f1055 0x2ba630b8591094a) (w 0x91a575c151036d 0x27ca576c22501ca 0x2bb438b89f38446 0x7400f88e695df)) (q (w 0x8ac010898091cf 0x36c32d88c9119a 0x2baa473c0ad11ce 0x24b42324aeb83d2) (w 0x1604158849b131e 0x2bc61d488ea925b 0x20aa579c4d9105d 0x19ac3524af5849e)))))) (q (q (q (q (q (w 0x98412a881295ef 0x2bee4c68ab095f3 0x20c257ec5770711 0x2bfe41a84e309ea) (w 0x2c060b9817505f9 0x204c3dc825f105d 0x2c161038a129607 0x268a583c64d0de5)) (q (w 0x28dc29e49a3874a 0x69c4cc80d89613 0xf9c30985c89617 0x2c3e30385e8961b) (w 0x171c0be856d08d1 0x175c213417d89d2 0x1a8c378853b0536 0x36c32f86630cd6))) (q (q (w 0x81c027833f093a 0x18dc4c24b11826a 0x2c561fe8af09627 0x20c258bc5a31061) (w 0x17342d285a307d6 0x262258cc8350b8e 0x2c44364b1b8c26 0x2c663098b1890db)) (q (w 0x168c1c383191061 0x172441a856f0b4a 0x184c1f38b190b1e 0x18dc0958796963b) (w 0x24fc409412b8fb2 0x20cc158812b0e0a 0xf6c3dc883109ce 0x20bc41a83eb07de)))) (q (q (q (w 0x20dc41d8b190986 0x974409412b963a 0x20bc30989330fee 0xb444bb412b8256) (w 0x163c0958aff0946 0x1492095cb190ed6 0x4ac4c4476b83e6 0xf8c418412b8c26)) (q (w 0x2f400480c09077 0xf8c1fb8b16817b 0x30641a85cd0b8e 0xa6a49fc5f912c1) (w 0x24cc3fb4961826a 0x24cc27d883a8fef 0x127429d483b906a 0x240c14d4933867e))) (q (q (w 0xff413884271207 0x20ea57fc5e70bd2 0x25243dc80c109ce 0xb1a060c82f04be) (w 0xf24516483b8066 0x5a45254a2d878a 0x150c0f385ee9497 0x2a44c241e78a9a)) (q (w 0x2c5e46b84748bdf 0x118a060c0c11025 0xd144ea4b198aca 0x2c761ef838893ab) (w 0xb5a58fc4490af1 0x2c8650b8865055e 0x24be35e80a1125d 0xe1a591c59d1229))))) (q (q (q (q (w 0x2a940d54b2586b6 0x9d40ff829a964f 0x2c8e2cd8b229653 0x14340ff8acf0bbd) (w 0x2bdc29c4acf84ea 0xbcc1644b2b8536 0x20ec2344b2d8062 0x138c597ca331077)) (q (w 0x69a598c44305ea 0x19ec33180db0452 0x27542cd85da9667 0x107429d45318a62) (w 0x2cde59986f0966b 0x2a441b89530f71 0xe9458880a10162 0x20e43ec88130f2e))) (q (q (w 0x20fc419858d1086 0x3042f886070c22 0x109a060c12b105e 0x62411b412b867e) (w 0x1cf42104833843e 0x2be4420473d8b7a 0xb7a060c82f0182 0x124449f483f959a)) (q (w 0x141448a4acd867e 0x9dc48a4b398a1a 0x5a40d14b3b84ea 0xac44364b3d8932) (w 0x116c2af85bc967f 0x13340b4896e9683 0x16f447e893e92df 0x2d0e4668374927f)))) (q (q (q (w 0x291e22d8a4705ad 0x29825a2c66b0a6d 0xb7a5a3ca1f0a12 0x187a50ec53d143a) (w 0x176a5a4c0a5015e 0x185c4c44a6194c2 0x132c0af868e9697 0x177448c8424969b)) (q (w 0x2d3e31b87549233 0x2d461d083cb0849 0x56c2364b53826a 0x2d5e56b80d896ab) (w 0x36429e866b0cbd 0x2d1a5acc1330412 0xd6c4844b5b891a 0x2d7619f88e29213))) (q (q (w 0x2d7e03c8075084d 0x13be1fb84ef0b95 0xe4a250c4a11279 0xc3415c4b618812) (w 0x11825b1c46108ba 0xe2415580a113f2 0x3cc21449f9870e 0x10f456040f181e2)) (q (w 0xdec2b2845a81e7 0x86c051822a86f7 0x26ec2de4ac182d2 0xc8619089aa96cb) (w 0x7be0f581ef02b1 0x26ae2d385b1156d 0xd542b08ab50781 0x13c1d280da8783))))))) (q (q (q (q (q (q (w 0x4460888978956b 0xd6c1d383e715c5 0x27401982a692f3 0x15e45198469049a) (w 0x6242d784b3097a 0x128c24381f10906 0x1ba225ec21d0886 0x1bf44c846e98f8a)) (q (w 0x125c29d8725119a 0x97c42c47c58562 0x4c0bd499184da 0x18144614b678012) (w 0x17cc4584b698c06 0x2cfa5b5c8b51166 0x22b459fc3a30936 0x21ec3d388a10fd2))) (q (q (w 0x2dbe10f82a496db 0x16ae20385ab0bd5 0xdf25b8c1351569 0x11da5b9c2a1053a) (w 0x11725bac43b091a 0x13345bbc43b091a 0x14742f44b798af6 0x2df60f581b696f7)) (q (w 0x2dfe2bf857b1049 0x215a5c0c61710ad 0x21625c1c85b0c1a 0x1c425c2c8570c22) (w 0x20425c3c21f0442 0x229a5c4c80f0c0e 0x22c25c5c8a90c22 0x2d6a5c6c8b30c22)))) (q (q (q (w 0x14e25adc595099a 0x144c2ed45398986 0x16f25c7c58704ea 0x13341e5853711fa) (w 0x209c5bc882491fb 0xaac46689809723 0x1c1e38385369727 0xb225cac4b90af1)) (q (w 0x2e5e1c58389062e 0x2e661f983e10019 0x11d25cdc28512b1 0xea43d248d991b2) (w 0x2e7e07280fe973b 0xd061a081370851 0x2e8617983b515c5 0x2dda5d1caf11472))) (q (q (w 0x5b62c1816d09a2 0xdd25d2c3f70b99 0x24c154483f907e 0x2e9e1c383890062) (w 0x7c417a84b3165d 0xe1a241c4430906 0xd6c4848a39165a 0x28841c34b2d8752)) (q (w 0x28861d4835b165a 0x141428681331641 0x19ac37a85350852 0x1d0c3a284010d6e) (w 0x13342de873d0e82 0xcfc1d285f90b2a 0xed451c4b21892e 0x2e405b870a965b))))) (q (q (q (q (w 0x2b6656c85de965f 0xbfc39b8b7d0495 0x3a411280130012 0xc8c07a80ea81d3) (w 0x6fc0e182470112 0x15c0048033004e 0x3d627385cc804f 0x1b8a39bc6a30535)) (q (w 0x2df644f8017002a 0x2ea61ec83e5002d 0x17225d5c97d01a9 0x6cc1254bad9416) (w 0x24460508910975f 0x68a5d8c6111249 0x1020d1c493040e 0x345be4bb382a2))) (q (q (w 0x10c1684b7d913e 0x26ae2d789aa85a3 0x1b42418c8351061 0x2a4c55546d19006) (w 0x2aae2738aae9527 0x2142250c4e90941 0x18c0344aaf9702 0x283e5558a0e80d3)) (q (w 0x2bd2432c03d10c9 0x16741d94af584aa 0x2bce57c8af28767 0x3a24d4c4431351) (w 0x15f455e40e98b62 0x2b4e2bd8ad2957b 0x2ca2574c04315d1 0x17ec5674b298bf6)))) (q (q (q (w 0x2d4e3018b52959f 0x1e725adc5f316b5 0x1f0c38c479d8446 0x2a0601c8a808e33) (w 0x25ba4dfc605137d 0x15cc5d3496f8926 0x285e1948a16974f 0x23ea4d1c6051345)) (q (w 0x161447348fb8b0e 0x2c463028b1091cf 0x2ce24eac32513a9 0x15f45b24b398656) (w 0xdee2c0837a96cb 0x24a21e0c55b0781 0x160453c49298b0a 0x2a2e24c8a8a94f3))) (q (q (w 0x23f2537c5f914dd 0xcac54f48fd8bfe 0x269e24e89a6953f 0x2d621eac32907a9) (w 0x17e45124b59868a 0x2b565b98ad4944b 0x14c2333ca870ccd 0x29fc33a45318bf2)) (q (w 0x241e1ad89068ceb 0x2b02074c00f01d1 0x160c5254ac18b06 0x2a061508a809497) (w 0x2c424b7c57f12dd 0x160447e4b11874a 0xf5654383d491fb 0x14c25acc04916b1)))))) (q (q (q (q (q (w 0xf7c2e24531864a 0x39c3c14b73931a 0x2ed659f87ae8f07 0x6cc27085170981) (w 0x2ede07380fe8a2f 0x2ee627984e1156d 0x20aa5ddc7fd05a1 0x129c45d87f1176a)) (q (w 0x2eec47f88a90b22 0x2cfc4414bbb9106 0x22a45dfc8bb177b 0x10244b488c69783) (w 0x8ac45982930532 0xff40278b7101a6 0xa663a886910cbe 0x2adc51c84b90bd1))) (q (q (w 0x1f4418b83b507d2 0x2840548adb129e 0x2ea4a7c8eb06b6 0x113c55b800b07e6) (w 0xe2c1c384b9076a 0x7dc26182ab0a92 0x233c0d38a4b08c2 0x15e44a782990c62)) (q (w 0x5a42c188c10876 0x22a4475835b009e 0x12e645d87af167e 0x179455b83e50825) (w 0xaac2a484b5070e 0x292c23081f70986 0x10ec31888cf034e 0x12d61de81690b06)))) (q (q (q (w 0x284060873f1355 0x12e425a8299049e 0x8bc454835b11d6 0x13c06580c90466) (w 0x2eec06187af167e 0x230416888830916 0x22ec0b48583094a 0x21642c887f1094e)) (q (w 0xe9409a8422896b 0xe241e1842b1166 0xd6c37982990142 0x17a214cc33507fa) (w 0xc5451c8ab70b52 0xaac1c3842b076a 0x150414c88cf08c2 0x23ac25a823310b2))) (q (q (w 0x1ebc59f88a906b6 0x2eec061858302d2 0x1fc416888830916 0x22ec25288c10876) (w 0xa664158591094e 0x2e5a211c49b0fbd 0x264a215c3891732 0xff41a944b5932a)) (q (w 0x2c4437888c70256 0x30441580b11666 0x140c02783a315ea 0x127409a8207134e) (w 0xc8a25cc8c316d2 0x341f684f9069a 0x91c577805901ce 0x8743c5889b12ca))))) (q (q (q (q (w 0x13e4237454193d6 0x15062a0856d1356 0x2bbc07382c10019 0x3f22a4c89b048e) (w 0x25fc0f0824106fe 0xc841f684f9135e 0x15042a4856d1356 0x27ac10e878b1136)) (q (w 0xfb402e80fc8483 0x1c5c09089ab01ca 0x5d40b9899d15de 0x20ac058824102b6) (w 0x12e445988c30746 0x22ec59f882a8483 0x137455b42418482 0x574310432189d6))) (q (q (w 0x55c5d344b982ce 0x16c447683b5049a 0x2bc451c803f0bc2 0x93610e835b11fe) (w 0x15063228655018d 0x27c22a4c4df0b8d 0x39c12345e5896e 0x11aa4a7c5b10fbf)) (q (w 0x16bc3a5499d89ba 0x27c646689288e97 0x2b6e46688db16c9 0x3624f3c5a913cd) (w 0xdda5b2c1330092 0x39c07e4b998796 0x6d60da874a9777 0x285a493c509124d)))) (q (q (q (w 0x28325e1c20903fa 0x2c41bc4bc5814a 0x16c43bb8954978f 0x16942e5495581ce) (w 0x183c4284bc989ee 0xc742e44bcb90b6 0x181c2d08bcd8b8e 0x13344cb8a12979f)) (q (w 0x214c3ed857f0936 0x1e64424881510b2 0x1334232457f90ae 0x2f461308824932f) (w 0x265e5bf86fd132e 0x19e458282611035 0x9844144997932e 0x1e524cbc99716ff))) (q (q (w 0x265e4cb8bd384c2 0x2f5645c849b1101 0x2f5424c849d10f9 0x1f5a4cbc99717ab) (w 0x27e24cbc99704c2 0x160c33c88c90dfa 0x22ec4618bd5160a 0x1fc43d788831056)) (q (w 0x7dc106857f132e 0xaf44d781cf02b6 0x38c1c382ab0632 0x90c2d383f300ba) (w 0x2c4aa89f30f3a 0x15e24cbc1b10022 0x53c49580fd047e 0xc5c18d89af039e))))))))) (q (q (q (q (q (q (q (q (w 0x4400582c90632 0x5a11fc1b10446 0xe1c1f980f70e96 0x2c4aa8b97047e) (w 0x8fe4cb81b10022 0x11bc1f984e5002d 0x2f5e2238173070e 0x1d2c0e8811b11b9)) (q (w 0x2f5c15e801709ca 0x8fc0b9844703de 0x2c4aa8223132e 0x2daa0f7c1b10022) (w 0x12343f6423f8bea 0x22fa46ec7eb0fde 0x22e24cbc48f0932 0x23744cb88b70926))) (q (q (w 0x265e27c801691bb 0x1cce0e784f30e65 0x2f5e27d84e7002d 0x16400b85af12c9) (w 0x44005895500ba 0x4d44a2879497b3 0x265e272899697b7 0x14b45ea84970fd5)) (q (w 0x2f6e5ed829a97bb 0x7be1ad83a903dd 0x20a440d8a130fad 0x81c4584bdf8f2a) (w 0x13e43624be18fd2 0x83439946c582e6 0x2f64008800b12aa 0x6c4122824b0236)))) (q (q (q (w 0x81c3eb4be38446 0x265c0e84be59052 0x2d6c3f64be782e6 0x2fa63f587ef0fe6) (w 0x1fc45f5c2610fb5 0x214a5f7c7d717db 0x1d3410386fd16f2 0x2de62ca8a1f168e)) (q (w 0x20b25f8c5a71215 0x2de65bc885b04c2 0x278e3f789e31051 0x22ec45c85a717c5) (w 0x25540d88bd917ce 0x2ee25f1c0110016 0x17c42e34bf397ae 0x1c9c535829a97eb))) (q (q (w 0x186c31c4a6b8d46 0x2fde59f887a8c73 0x1a3a5fcc8a10f4e 0x133c20c8bc710be) (w 0x14dc29d83ff006e 0x2b040d38ab9152e 0x233433d866b0bbe 0x1a8c35287491192)) (q (w 0x12644b0869f0d42 0xac45a187248833 0x1e943cf839f1266 0x268a20ccbf90832) (w 0x206c41088230562 0x106649a84190f2a 0xe7c19f80b10f89 0x1f843eb87e70fd2))))) (q (q (q (q (w 0x1faa20cc4190f22 0x21f445188ad137e 0x2cfc44247c58f52 0x1fcc45587b1110b) (w 0xd543e28419105a 0x140c2e385e30af2 0xfdc00b84ab0982 0x2f9c0a183c307de)) (q (w 0x56c0f7800b12aa 0x91413881f7029e 0x169c5fa81d10446 0x6c40088bd9039e) (w 0x22020a1c5a70b96 0x1fbc20cc7ad167e 0x7bc5f188a71052 0x1f1659f88488bc7))) (q (q (w 0x2f8e4278b438f32 0x50c40a87db10a6 0x2c4aa8be70bc6 0x6c40088bd903de) (w 0x22a45da88828287 0x178e5f388bb03de 0x20ac008800b12aa 0x50c5ec81b10fe2)) (q (w 0x14a63b085288287 0x2ed624c89271495 0x2f6441585e30fe1 0x25540a18bd70362) (w 0x8320a1c0110016 0x2fcc0e785e38eca 0x4400589550286 0x178a0a1cbd90362)))) (q (q (q (w 0x216a2f1c1b10022 0x24c25f9c6010be6 0x106441449318786 0xac42bf4bf5914e) (w 0x16d4130884f1092 0x56c5f381cf03ee 0x12d45ef457f8362 0x20840fb815b1036)) (q (w 0x178c5fa84cd0afe 0x6c45ec8143039e 0x7bc008800b12aa 0x1a0458287948aff) (w 0x208440d89930e0a 0x9845f145e3902a 0x15fc2f1c4c30bc6 0x2f8e0f7814302b6))) (q (q (w 0x23142da85ff16d5 0x1b64494423f847e 0x16f43a387410d2a 0x2dae05883cb0742) (w 0x189a5fac74d0bb5 0x2fc0804627898a 0x2fee130885297f3 0x25545ec8be717c6)) (q (w 0x5640a180110016 0x88c0d8844b0312 0x22e420c88a697fb 0x7bc0a18beb17fa) (w 0x6c45ec8be70e66 0x1066008800b12aa 0x209441485e30fad 0x112c0c4815902b6)))))) (q (q (q (q (q (w 0x10640d881cf0446 0x2f9c39981ef0286 0x2c4aa81b117b2 0x15fc5fd44198022) (w 0x2f645f3814317d6 0x5640e4800b12aa 0x1064111844b0312 0x1f5a0e4c1b10022)) (q (w 0x724412882917c6 0x2c4aa8bd917ce 0x88c225818902b2 0x1d940088419041a) (w 0x1bf41bd41898362 0xac40d28679119a 0x84a0e4c04f0746 0x5660e5815903c6))) (q (q (w 0x18045bc8261104d 0x22dc0b4882683c7 0x20945ad882c86f7 0x78c1bdc37b04c2) (w 0x81c0c488dd0ec2 0x6c43ce827117ce 0x5c27084c317b2 0x50c008800b12aa)) (q (w 0x10642da8bee8833 0x2dfc0a144198286 0x255400b84e10832 0x215a20cc0110016) (w 0x2c4aa801709c2 0x2de22bfc4190022 0x21543b085e397e6 0x6c45ec8be70312)))) (q (q (q (w 0x25543ce82710286 0x106426180110016 0x5a440a46018afe 0x12644294b7990a6) (w 0x25540d88bd917ce 0x18025f1c0110016 0x15fc5f18be716f2 0x4400589550832)) (q (w 0x10643ed8bd90362 0x7940c485288833 0x10640e784c1041a 0x11343a585af01c6) (w 0x6c45ec80170f3a 0x1066008800b12aa 0x2fa2260c4cd1769 0x215a294c1f7041a))) (q (q (w 0x2dfa2bfc8550bc6 0x16d45f7857f03c6 0xdec5bc41e391ba 0x278c0e581f70a52) (w 0x13345e8437b82b6 0x2d6c42b452996fe 0x14a4429885510b6 0x78c26181cf03ee)) (q (w 0x2c4aa8be706f6 0x1d943b081430022 0x73a0f1cbd90362 0x2fe21bdc20d09e6) (w 0x2c009823f06fe 0x2fa11fc5b50022 0x2e42294c00b0026 0x16f43a082610dfe))))) (q (q (q (q (w 0x178e13088228aff 0x178c1e582611041 0x73c2618b7f0afe 0x6c40e5893502b6) (w 0x1e645b588508aff 0x130c2bf884f102a 0x72c49a815b039e 0x14a4080837f0362)) (q (w 0xc7c0a481f5047e 0x2c4aa8be70396 0x1d84291814303de 0x9c44f9859305ea) (w 0x10643b2837b03c6 0x52600881b117b2 0x216c42b84c11029 0x1ea20fac85310aa))) (q (q (w 0x2dda11fc8a30162 0x20b4266831f924e 0x209441484c1904e 0x7d649a81f504c2) (w 0x2fcc46285f710ad 0x130441241f583ea 0x16d40fa8bee8983 0x2fe20fac1f711ba)) (q (w 0x7440ac831d010a 0x15b4111801302b6 0x7bc0f1827113e6 0x1d9420c837b0292) (w 0x440d8800b17b2 0x25545f381ef03ea 0x1d941bd81490016 0x1d840088bd90832)))) (q (q (q (w 0x6240a4c1430362 0x6261d6859082b3 0x78e30983ef0b91 0x207a0fac3e30f05) (w 0x8442a5441984c2 0x2132033c06f00ce 0xbdc5558bb90832 0x1844033406f912e)) (q (w 0x114417c82ef0a02 0x69c02787a280cf 0x1c14340884d0402 0x224c0b2881f1496) (w 0x19c24584a510ee 0x130c44b806f1006 0x99442640678fca 0x2ab427683211006))) (q (q (w 0xbdc17c80671122 0x30c1cd4067912e 0x14431e862880df 0x173203ac075024e) (w 0x984426439b87de 0x150c30884199136 0x225c1968333094e 0x207a033c81f00ce)) (q (w 0xcc45788889167e 0x1f940338891065e 0x21da033c7a310ee 0x81c393853d067e) (w 0x264c43b432d80ce 0x12640b4832d0dfe 0x222426184f71122 0x1ba44d58bf10b8e))))))) (q (q (q (q (q (q (w 0x97412f80c11006 0xbdc17c82ef049e 0x19c2fd889b00ce 0x1ba44d581e2865b) (w 0x2234127825f0182 0xbdc17c82ef065a 0x14ea177c2611136 0x93c41a42f795ee)) (q (w 0xccc177889f06a6 0x16f2177c84d0662 0xac4266837512ce 0xbbc40f42f98afa) (w 0xcb625c828e85df 0xcce59e8aa5030d 0x12740278b370255 0x10621a9c135040e))) (q (q (w 0x2c4443b45018c0e 0x140444f80b100ce 0x2bc444482ef103e 0x21343d1832f0662) (w 0x2234309841880cf 0x1f9440f82ef00ce 0x16542ff893e80cf 0xcfc24883cb0afa)) (q (w 0xbde17b829a85df 0x2d52197c2b11301 0xcc64c0822b0556 0x66423084db0a6d) (w 0x6b415c83490c7e 0xba4175804f0c3e 0x1a1406383d701b2 0x194c37386cb0e2a)))) (q (q (q (w 0x18d403086410d5e 0x15742a78a510c8a 0x2a6c37e85fd0ab2 0x9dc13a85d3026a) (w 0x153c5b14199860e 0x6b40a342b98ab2 0xb8c173861f028f 0xf5a0d6c5590aba)) (q (w 0xd24214842707fe 0x3640278195035a 0x1b9c3658685018e 0x18d403086410ca6) (w 0x18dc54d86290c8a 0x2a4c2e542e39512 0x242445442e98b4e 0x17244848b8a8833))) (q (q (w 0x1ba2248c4190b4e 0x14061fa83df07e2 0x2e2c4028925114d 0x2ada291c5a70a02) (w 0x22a43e883f307c2 0x254a291c5230a53 0x1ef442f886f0752 0x42433280de8a97)) (q (w 0x2b0c28a86430e3a 0x1bb437787490bbe 0x2a6c06c8a17084a 0x4262c3855b0aae) (w 0x1c643c483f50ef1 0x15fe1ff8401142e 0x1c743108683028d 0x42428a81950e3e))))) (q (q (q (q (w 0x1d2431b85df1536 0x15fc21286ed0df2 0xf0c29184ab0a96 0x28405880a30922) (w 0x3042c385590aba 0x145435586ca8213 0x51e21385df0692 0x18a40018653018d)) (q (w 0x2a240a38401142e 0x1b2c1eb8a98828f 0x2a2432286350dce 0xd2436386e68a97) (w 0x1004564842707ae 0x12b454843d78a96 0x153c21385df0692 0x169c2e5454b8ab2))) (q (q (w 0x180626188830aff 0x18a435782bb08ba 0x2f1c1e1854b0802 0x51c17583d71302) (w 0x35406d8a89033e 0x1bd44678a9b16e2 0x1a443a486610c66 0x424115868b0d26)) (q (w 0x97c12782910182 0x15642ae854f04c2 0x4d42fe85870ab6 0x81410381fb0402) (w 0x109418384268213 0x171c3088880828f 0xae615c88831526 0x65c15c833705b9)))) (q (q (q (w 0x1a0c14f81ad032a 0x1c7c38e86af0d62 0x2a6c28a80b10146 0x1bf435b85df0456) (w 0x1bc43a486950c6e 0x51c37686f90dde 0xb9c2c3855d0a9e 0x65e18180c11356)) (q (w 0x31c0d6819501b1 0x18432086530d0a 0x1be431b8a9b0c52 0x28c24883c30852) (w 0x30417080a10162 0x67c35782b8835b 0x2dc406d830b0c52 0x198431988cf1536))) (q (q (w 0x6b411586930d22 0xb842ad855d0a9e 0x100418180c11356 0x9841278291032e) (w 0x7ec10382050212 0x6b62fe81350402 0x1f3a14fc2e91105 0x171c5c5861107ea)) (q (w 0xb8644182b99526 0x233c1858463053e 0x8ac34986910c66 0x156c2ac855d0a9e) (w 0xb8a14fc3031356 0x118c38287030dea 0x2c4051849105c2 0xc24182829f0142)))))) (q (q (q (q (q (w 0x65c20081ad066e 0x93c14880c11356 0x424181826104be 0x4d42fe85590a9e) (w 0x81410381fb0402 0x36c346822a8213 0x15742a78047015a 0x201454188a2815b)) (q (w 0x8742f08246832f 0x65c1ad83a9072a 0x2cf433388830b4e 0xd240638001030e) (w 0x194c33886cb0786 0x18d40a38425084e 0x9d413b85d514a2 0x2a2414d80c304e2))) (q (q (w 0x2a6c5b880d5142a 0x18cc37a86310d46 0x1a44317825d0cc2 0x8ac13080c10d26) (w 0x173c2ae854f049e 0x4242fe84150b0e 0x21e20cbc135015a 0x6620d6cb051212)) (q (w 0x17542128427068a 0x93c544829b04c2 0x198437a86a30e4e 0x17f433c867f0cf6) (w 0x2c409a80ad0212 0x28e0cb80a30152 0x1094056c5d50535 0x21e41fa87c08213)))) (q (q (q (w 0x2c140d681999106 0x2a405880a10146 0x1f3a051c261032e 0x112428b41ad8c22) (w 0x16bc460880f1186 0x201455585c6853f 0xea440c42e19716 0xfd43e687cf05c7)) (q (w 0xbfc2d7829f05c2 0x97405184910a46 0x2a412780c104c2 0x161c0cb80a10162) (w 0x16bc15c829e8147 0x161c12780c10a46 0x65e051816302d2 0x65c1148b110331))) (q (q (w 0x2b20cbc2610146 0x1bc406d84250336 0x1b7c36c86a90c6e 0x97c0cb80b1178e) (w 0x17f42ad854f0786 0x422056c0a3026a 0x1b7c36c86a90de2 0x17f42ad854f178e)) (q (w 0x180429b4109826a 0x18d40ce86cb0692 0x2a6c5b880db142a 0x1dcc3334197826a) (w 0x27820ccc9a7068a 0x203c46188bb094a 0x66415cc2e91182 0x156c2a789810556))))) (q (q (q (q (w 0x65a0ccc0b10b0e 0x1b7c36d86370cd6 0x56c54484270332 0x5740b3816302d2) (w 0x98405880ad0146 0x4241e4824f0182 0x175413b82750ba6 0x65e09a85fd0536)) (q (w 0x199c1558a970571 0x36c50a8981033a 0x23343358a9b16e2 0x1be437786f30c6e) (w 0xa6c13a8277032e 0x56c2c3855b0a9e 0x5740b3816302d2 0x98405880ad0146))) (q (q (w 0x17f409a824f0182 0x12bc28382b8832f 0x314333851103be 0x1abc30e861b14a2) (w 0xaec0ce81910d5a 0x36c50a8a890556 0x260454d8b7101aa 0x198c33586f5150e)) (q (w 0x1a8c35286a7119a 0xf241e281970d42 0x161c2ad854f0212 0x59c0b1816902b6) (w 0x2c405680a302ba 0x4d412780c104c2 0xaac15c41978bfa 0x36c32d88cd1302)))) (q (q (q (w 0x3040cb82070336 0x156c12780b104c2 0x5a40ad81350b0e 0x65e05680a302c6) (w 0x6660508909047d 0x230a0cdc9091149 0x77e549880f09da 0x106444180a11621)) (q (w 0x23b40218ade847f 0x1b440f882c30b4a 0x8fc27b84e3100a 0x11b418c81df0a5a) (w 0x173c25184431466 0x8fe0b1816902b6 0x20644f18b1110f9 0x22ec45181990752))) (q (q (w 0x2b40518169047e 0x2c44174423f832e 0x284127887f0182 0x161c11f88c10336) (w 0x2b4051816302d2 0x932051c261032e 0x242405b80b9054a 0xb2418c85ca815b)) (q (w 0x8742d385790886 0x21fc441824f0182 0xd6c1c383890062 0x28c1ce83a504c2) (w 0xfd444141978b0e 0xf7c294423f8f82 0x97c11f424d85fe 0x98405183a5032e)))))))) (q (q (q (q (q (q (q (w 0x28c1d283a110f2 0x1f220cbc87b0147 0xae61f1823f84be 0x2c41d18ad1178d) (w 0x2b7a170c55b0a9e 0x11ac49e82e78066 0x128c2e085c30af2 0x10c5b6891d0886)) (q (w 0x13dc47242e99472 0x15cc175c4a30456 0xba44568695100e 0xe8c5e386df04ba) (w 0xfd44508b3f0162 0x65c15c825f0f92 0x15742a788af1166 0x28c2c385cf0ab6))) (q (q (w 0x97c39d41978786 0x171c43087ca8573 0x69c33c825f0dfa 0x15642a7891d0572) (w 0x1f3215cc5910916 0x97c37442e984be 0x229a15cc2b90b46 0x81c45c83d7967e)) (q (w 0xba440c891d0572 0x97c3e042b9809e 0x161c30982b905d3 0xfac1ed83e707de) (w 0xa6630b82988573 0xd8c2728b0108d5 0x30c12e89cb101e 0x10b4441804f05c2)))) (q (q (q (w 0x2ef445d891d0946 0xf744548ab70892 0x97c3e883e907da 0x65c15c878b1182) (w 0xbaa0cbc3c30b0e 0x22b434a88070886 0xae659f86df04ba 0x228443d80b1178e)) (q (w 0x153c1d588af0752 0x28c2c3855b0aba 0x65c53b839d0786 0x19409f41978146) (w 0x241c18985a7016e 0xb2c16482370af2 0x262448e847f08f6 0x88400486130816))) (q (q (w 0xd8c0648397072a 0x97c05b87c880cb 0x173c03288a11212 0x93c41c40658146) (w 0x87c22585790b4e 0xd6c48480310e36 0xc642e6413f9142 0x1182170c9790597)) (q (w 0x13c0b489c3132a 0x229c43c88a3040e 0x262448e848b05c2 0x153c032813f0c26) (w 0x206415580a30ab2 0x247416582c480cb 0xb6a09fc3670c26 0x1b6c0f8864d059a))))) (q (q (q (q (w 0x260422184a31662 0x2cfc1d1849d115a 0xd9c2ad887b009e 0x173c032813f1422) (w 0x206415580a30b0e 0x2c415c898080cb 0xeac1d488a110f6 0x153c1558065073a)) (q (w 0x196051855b0aba 0x24f427b825d100d 0x21ec59f88ad0946 0x4fe1d583a91142) (w 0x78c0f8c5a70181 0x2cfc12f824f0f8e 0x1174261839a8573 0x8ac3e08691119e))) (q (q (w 0xae443c80b104be 0x15642ae854f02d2 0x19f458242b98c26 0xb162ae854f0456) (w 0x16945eb84fb0dc9 0x3d44e981e30b9a 0x97c3e582c513be 0xae40cc887d1172)) (q (w 0x184c4c4891d0916 0x28c09f8b251032 0xb1207ac06700ca 0x128c236887b02b6) (w 0x2fdc45641998886 0x228450880b10332 0x19409f8b2501ea 0x66a032c0a30b0e)))) (q (q (q (w 0x30207ac0a10162 0x17142d3813f849e 0x1a44467845d0986 0x15742a781690456) (w 0x184c4c4848b0ab2 0x19407a80a3115e 0x293c40541998b0e 0x21fc45f82c502c6)) (q (w 0x3d40cc88b7094e 0x19445786131312 0x1960cb80a30b0e 0x10141b08783027d) (w 0x28cc27284f9156e 0x5a40b188bb101e 0x2c420c40f582b6 0xb1444141998142))) (q (q (w 0x97c3e880f50332 0x230453b82991186 0x161c0cb80651166 0x12944c440658146) (w 0x3d62538b4a8147 0x31a032c26100c9 0x11720cbc6530116 0xf5c44041998932)) (q (w 0x18cc4de42b99172 0x8ac441887b0d26 0x15742a780b1167e 0x28ca162c1690ab6) (w 0x1fe411584ed02b6 0x26f436f826b0d2a 0x214c48e8aaf0597 0x153c40c88590f8a)))))) (q (q (q (q (q (w 0x2c442b855b0aba 0x15742a782ca85d7 0x2162165c0b10ab6 0x214c1658b8502fa) (w 0xeac4288849167e 0x213c42b84a505d6 0x19c032858710aa 0x1a5446683308597)) (q (w 0xb344a686bd0d6a 0xe844248483009e 0x14b42ad855d0a9e 0x128c221884f0162) (w 0xcc61b0878285d7 0x13e4006840507ba 0x1fe4519885d09ca 0x8ac579826b02b6))) (q (q (w 0x157413687bb0a9e 0x7f4551439b80ce 0xaac1a1813908da 0x35c16d82dd020a) (w 0x19843448631130e 0x9b41cd86930d22 0x13c1d1849d059a 0x21c4424848310b2)) (q (w 0x128c17588511312 0x1db4425852d0886 0x214a082c84f0162 0x213c08282eb8f8a) (w 0x1942c385cf10aa 0xb1445d41058596 0x1334469822a8597 0x15742a781690932)))) (q (q (q (w 0x8d4243439b8ab2 0x17043df43d791fe 0x8bc06b85790142 0x169400b44198186) (w 0x2b7c3888a5f0af2 0xe1c05b80b9057a 0x4b41e187bb1212 0xe541fe812b0842)) (q (w 0x1adc31b86f10832 0xcfc1d2888b0d7a 0xd6c2e788510c32 0x10c166891d0be2) (w 0x110c25183a907ae 0x13c082858710aa 0x19c03288571092 0x118e12d882e8833))) (q (q (w 0x2b7c50285790b5e 0x24241c38031057a 0x10c1ad8405085a 0x216422184a307ae) (w 0x10161d4891d0c26 0xaf450285b115e5 0x11fe1ad83a9070e 0x11fc1f283d91409)) (q (w 0x8bc24285790976 0x216420289cb046a 0xd6c22184190c26 0x4141d4891d0946) (w 0x1016032858710aa 0x5cc20cc26b0ff1 0x28cc23480330e22 0x32411a84850a7e))))) (q (q (q (q (w 0x14b45c284a30886 0x2b211ac3a9123a 0xea42d98a0507e6 0x1c4405b80f888ff) (w 0x151c0198211038e 0x13740c68a3308d2 0x20cc240847f05ea 0x18c08f8117046e)) (q (w 0x9b420987bb00d6 0x8d41ca85e1077a 0x20641ad85cf0ae2 0x2ba448e852d170a) (w 0x215422184a307ae 0x4141d484050b0e 0x14fc234406b80ca 0x8b438884850586))) (q (q (w 0x1ac2bc821f0442 0x128c1ad8443080a 0x215408283a9123a 0x2422035c0650b0e) (w 0x15742a78a21125e 0x2a40968ae4823f 0x47c1e183f50f76 0x21641ad83a902d2)) (q (w 0x2f742ae854f10a6 0xe942fc841500d6 0x1940828849067e 0xb841c3411f8b9e) (w 0xea4309818d87ce 0x47c42c885106b6 0x47e032810500d6 0x47c42c82e310ad)))) (q (q (q (w 0x414032858710aa 0x11744988908823f 0x12641cd84cd0142 0x155c2a7885302d2) (w 0x47c03285f30ab2 0x23420e3c10500d6 0x24241c380a10556 0xd6c2ac855d0a9e)) (q (w 0x16bc28b42118752 0xf841f98a050892 0x9b413587bb0ff2 0x212424d821115e6) (w 0x2154429885702d2 0x19408f81c70b0e 0x23da032c06b020a 0x93c02187d915be))) (q (q (w 0x1fac3ed844307ae 0xc42e785910c32 0x194484835b070e 0x41625187ea80d7) (w 0x1f62035c06500d6 0x18643ed824f0afe 0x47e03285cf0b22 0x1f6c0e3c24f0fb1)) (q (w 0x1d743f885a70423 0x15e41d2833f148e 0x153c08f847b0fd2 0xc6424b82ab0ab2) (w 0x28e40218adf059a 0x1ac22882c905e6 0xc42e787e10a5a 0x194484835b070e))))))) (q (q (q (q (q (q (w 0x1ae2c380650fda 0x2fb208fc2610fe1 0x19408285910c26 0x184c170421f80d6) (w 0x11445f6835b070e 0x1fb40358065043e 0xb9a035c58700ca 0x28cc49e85790086)) (q (w 0x17042e184431472 0x164430c87eb07be 0x1f6210fc35b020a 0x11242bc821d04b2) (w 0xfc43d98a7b0b46 0x2c843f883f507be 0x1f8c3ee875f0fd2 0xd6c03285870a9e))) (q (q (w 0x1ac296821f0786 0x87e2e780650fc2 0x1f6c116c25f0f65 0x1ac032821f07d2) (w 0x1ae2c380650fda 0x87e3f7881917d9 0x161c3f6806500d6 0x13d42e5406b80ca)) (q (w 0x116a11acb3114f6 0xac436d88cf1382 0x153c3f58bdd065e 0x169c1d0855b0ab2) (w 0xd8411a42e18fc2 0x169c17084430af2 0x186412787d9043a 0x14b42e785910fb6)))) (q (q (q (w 0x1943f4806b0fce 0x1fc41708210846b 0x1b6c467845b0eba 0x128c082832f0562) (w 0x153c11a848b0fc2 0xe84296855b0ab2 0x1943f4806b0fce 0x2b241058b5c820b)) (q (w 0x42447380db0852 0x157409a8b290232 0x1aa42fc80b100ca 0x1b6437886df0c6e) (w 0xe842a7855b178e 0x4141e187db0213 0x1ac3f187e70fd2 0x286422d410580ca))) (q (q (w 0xcbc15886db119e 0x184c48e87eb17ba 0xe8c2ad85590a9e 0x1945f642118fc2) (w 0x8441f7822c846b 0x1ac3f387db046a 0x21ea035c065020a 0x19410f41058746)) (q (w 0x1942c387ed00d6 0xb842d38a8280d7 0x9741e187d90faa 0x1943f18109049e) (w 0x1ac1d487e70fb6 0x13c43ea410980ca 0x1f642d3825d0b8e 0x1fbc30887db049e))))) (q (q (q (q (w 0x8d403287e90212 0x116a032c06b0756 0x24e4570406b919e 0xe22084c3870712) (w 0x462108c3870062 0x6cc3da421f8162 0x2df2116c3f50a02 0x139c27d87d301ce)) (q (w 0x17242e586071712 0x1f4a11ac5b512a2 0x2a32170cbcf07ee 0x19c4f58787001a) (w 0x7b42f4881085c7 0x277417082e31712 0x25441238245046a 0x97412f824f0182))) (q (q (w 0x25444f689f30b6a 0x93c060821d0b6a 0x2dc05c82fa83db 0x139c27d80ff16fa) (w 0x25441fa85cb046a 0x1f4c0ac878d0b6a 0x2214542423580ce 0x25ec34a898285cf)) (q (w 0xf8c5e38b7d0dbe 0x15742a783c305c2 0x2c403287d30ab6 0x8d445583a105ce) (w 0x1f4c45a807100b2 0xa1414187f30f1a 0x97c12e895b03da 0x16d412780c112a2)))) (q (q (q (w 0x1b420f6c06700ca 0xa143b089ef096e 0x20442e48bcd0b8e 0x3044a881ed1712) (w 0x16d4032825d049e 0x1eec12c80c083db 0x27bc1f18285046b 0x1d8412b80c085c3)) (q (w 0x281427384b70ff2 0x2f3c2e485c705c2 0xb8642d8a0b0b42 0xf6c37484e70f69) (w 0x17245e685c703c6 0x304309895105cf 0x97412f824f03da 0x7b62da806505c2))) (q (q (w 0x5400683011519 0x231a170c06713ba 0x9843dd4405938e 0x1dd223fc9910fa2) (w 0x8ac4e180a1008a 0x117438286950d02 0xc6445d81690932 0x15742a784c309f2)) (q (w 0xb0423840458ab2 0xe3a243c1750903 0x220a248c0b9057e 0x9843f888a90482) (w 0x12be27c84868483 0x1f6c42782c510a6 0x183430784910482 0x11fc142858d0b16)))))) (q (q (q (w 0x112162c065080a 0x1165dc88c3040e 0x90225bc0b91211 0x1fc41658487094e) (w 0xc8a165c2611152 0xdfc1a681010062 0x1fc402282cb0977 0x15c10e89ed04c2)) (q (w 0x215a022c067096e 0x13e427988530736 0x83451985248597 0x56c0b488e110a6) (w 0x12ec428439b80ce 0x8ac3498633137a 0x213c05882cb0736 0x12dc02287db10b2))) (q (w 0x15742a782c50bd2 0x256c4f587610ab6 0x2a344b2805701c6 0x91c07382e315da) (w 0x101414289ed0b5a 0x11fc0ac8065043a 0x22c06703da 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048942596),(6,1053962173398220933),(10,1053962173398220947),(11,1053962173398220963),(12,1080952980809744496),(17,130868728892618215167950853),(19,22838394147670992534588661047346903572227323732101),(32,126455515504802),(34,8117409660678263185433),(40,9740205143287027277828),(41,9740205152083120300036),(48,14942214005766452543494),(50,69826974752793),(51,207),(52,1126002723126517919),(53,128452648465125391567962180),(54,8117522257818525106300),(55,122059885166615),(58,16118471655124202188164312564787888132),(59,11806492703664705249289),(62,129660245848911147956273160),(65,59243896047190635223023749),(72,130869245464505973024653331),(77,119859250946199),(81,140753663484129),(86,5152286702964014169661390554677405),(94,14228357269),(96,1523770),(99,152834129715218),(116,120409074008211),(120,106390194929467784754864149),(121,2048768509300306193827614299308036),(122,16175112417),(130,1008859099062509593),(132,633901773896604304574244364498),(136,7600855791170697257094),(138,619032286222284303674125713542),(140,84628386424216046014742548),(143,138542827610152),(148,84628054184644544429195281),(149,871548477452536443167740338208),(156,1947304459941199242945950717706246),(159,12482781237),(161,7600900826617349382268),(162,10920940892388331905032),(163,106390194929471083827011616),(164,8486430118245580431517),(172,927844339186688157),(182,13134590743870720876589),(188,15302230181),(190,9445872508951737442510),(195,1324114368627269666),(196,140753059455189),(198,77380587534781988810170578),(203,218262923362327),(204,881448370989410184924271812644),(205,1035948870507216980),(209,89464680079549715785760804),(214,1157564202925031452),(218,129205166956698),(227,102258943893544),(228,17946687563784724360679942313751027732),(239,8744788083430233243692),(241,139104999973021),(243,633902075796053850299727372496),(246,139096207302681),(247,7859240819739455676573),(248,16980598842),(250,9335052420824927002781),(262,8892258482369632387206),(264,990910679573217413),(271,84628386424216047893815318),(278,76472712510875411365068828),(282,102265050890293),(287,1008892084880941109),(288,41875550170473733930666093801099403289),(289,104466155389082),(292,77380661380308928101400766),(294,8154447286004326498332),(318,193137991266184144307630505990),(319,311984466277949301900057903110),(323,9408767324131020636294),(324,140204713132252),(325,1148531167496110214),(326,125347882704933),(327,14610298737421724516418),(332,1135039612349775996),(335,76170997447677589051981868),(337,887298196832829572),(338,109412279795844),(339,950348591616016516),(340,1022406185653944452),(345,102762089264516543759417349),(348,72543961847000059248713753),(349,11953940561512800755716),(355,116561924366468),(356,125358017388676),(359,21878079559),(360,1884359),(361,141303285129407),(368,619040749957517312626043273378),(369,5071142204432273437151764843610246),(371,9445872513899068489756),(372,85766739337269),(373,8412098138767811223577),(374,2271899778577775274351287710793772),(375,314474553079800153035560886345),(376,923326993851793540),(379,2596428236965589632700717736525856),(380,21270183535850635891957489159732084809),(381,986377388634980484),(382,1058434982672908420),(384,128657491853447),(389,102762974708232082422341652),(399,21270224085814562982182242230318006308),(400,9298244510967307911292),(406,17614096554156082120614530692296097798),(407,841829755338013664344149499929),(408,999920078253678749),(409,32521712341093312059399160824286593396496407052329),(416,871548476862218111511356252177),(419,12396644407632368042000),(420,12396716465226405969936),(425,21269940085032647230299291603280666649),(437,484618585038254266976980523600410250084373),(443,12544200349672429617172),(445,596749366179207732329419210886),(447,8301962670360853979270),(472,102762974739760578751537172),(473,15237582615369187237914),(480,7748499505113581238418908828557374),(490,462804624399432962835866693401405840130068),(491,8560329705974465732806),(513,1576312652513886238),(514,139654889193525),(521,1144037465621479582),(524,94566389121077),(529,89464237222574612355031048),(533,579424855127228824541451231380),(537,8302034753247350358097),(551,1053968771944571042),(561,102262970515509),(575,16912711733),(576,8707908163812298358917),(577,76775645027646455691247814),(579,8707908163812298432645),(584,8117540287063461699717),(592,1139543212379906244),(596,131957033566311),(599,1044961021390069893),(600,124826092376219787239112746),(602,89766911556991165378666532),(604,119988322805682997972582406),(606,628946084029577252632121532550),(608,345765104721258635275984516160205344866340),(610,107598678099292685909925924),(620,1024059),(631,1139548160853123229),(640,1139539363417989148),(655,9445881521098995851454),(658,1080995317913796782),(659,1144046262788374702),(660,9298212976966775767068),(661,1144045712696983726),(664,34894767849227468366422464835095647484215759716358),(668,111229919737759704493457456),(672,23575750718060684598444038),(676,1153060609606951147),(682,71333670855769177309012108),(693,126035018231867610875183154),(703,139104060407995),(725,1153061707440677054),(751,14093889002892771967038),(753,123153691705409),(754,1067482317055287474),(759,84628386370166254490329113),(781,14351864145614343290884),(782,14352044320389790793794),(783,14499438098204019703812),(784,14647012050793696116740),(785,554626153516774707917492453380),(786,14794586003383372529668),(787,545872069540037044059867312504847427190820),(788,14610172612439680614406),(789,15089733908562725355524),(790,10884056434532395089986),(792,3481897),(793,3514709),(794,14351918195407746891782),(795,3547417),(796,9777071615334374490116),(800,14462598659850004201478),(802,14794640053176776130566),(803,129661795582611912733114394),(804,15089787958356128956422),(805,126035018195834416413818922),(806,3481929),(807,3219733),(809,3252503),(811,3350807),(814,695760991874012443031546101785),(816,3514649),(817,3449113),(818,3219739),(819,254428802028591282491371421251298301037893019624325124),(820,3481959),(821,3481969),(822,3219749),(826,285879952200806503542544436731755618769465816775991302),(829,3449129),(832,3547433),(833,3219755),(835,3416365),(836,3514697),(839,2150158270771006118228631549427716),(842,3547445),(845,19948530537359028045004804),(846,89070240825416),(852,3547457),(855,3252549),(859,3449161),(860,3219821),(861,14499618272979467206722),(863,111229993524735998929010736),(864,277332120402588647808542720046),(865,871548477452536442068228710432),(866,8449626716386507464867),(868,15053020595190753755202),(872,1053962173263740972),(875,126037785234458273242587218),(876,3449173),(878,1085493419445690532),(880,89070240825384),(881,1144003375592931454),(884,1053962173263609884),(890,3514721),(891,1035916984536039526),(894,3416421),(895,3449189),(896,115154464449364470646194244),(899,108505815185863076356096048),(901,89070240825396),(904,89070240825408),(905,89070240825368),(907,1134996176338190460),(909,1008895386771816544),(912,954852191243370580),(916,1153060607592235052),(917,8043699253277296517184),(920,124826092412252981700476978),(921,72845824340035837013344396),(922,1053962173800874068),(923,15495841518406615826464),(924,1126002722589589651),(925,1026906480504512540),(926,21270183535851542844599138460688384080),(927,1130522268021661844),(932,3383679),(944,17114292394),(946,102815747006621),(949,1080995317913796799),(952,14647012061241271173124),(955,986391134744920196),(957,140200283291802),(960,1126029114828538034),(961,8191345281055680061597),(991,1130524467246309524),(994,3726625144045585113113),(1007,9224358429639325401245),(1019,9445872497403776942124),(1021,425883413369146834369548369936),(1022,140753663484120),(1036,139104396042456),(1048,1053962173263855674),(1053,71335183677961896250146981),(1055,19275915537287626663686616996913905672),(1059,8560320698774942154884),(1072,107603142224867673034735652),(1074,459406197741830160),(1075,89767464981835224367890480),(1076,316946805790512660051266871321),(1078,257522056795314166893839196185),(1080,141304223498304),(1081,99136086609449551411879961),(1093,812122821504678280811744927769),(1124,3416373),(1125,9224358427989453914269),(1126,3416405),(1127,3481957),(1130,2596405940442917354560615774158856),(1131,3383655),(1132,107900983327660189825122374),(1133,3416445),(1135,3991994022093162792976290963155454355017170950),(1136,8707655931444088512657),(1137,193140408490553001469529890820),(1140,2793753),(1141,122060287942854),(1142,1126024166355148978),(1143,1139548160517644445),(1144,137454121820338),(1145,115460643597584540124495982),(1146,124825944802264998271008806),(1147,1139534964633067698),(1148,3137905),(1149,2596462902913799249707311642837033),(1150,2535603291982257592019865177858096),(1151,118761551610006),(1152,2892117),(1153,13023977812529535909920),(1154,117112082825364),(1156,14765695124),(1157,1153060609606721693),(1158,140753663467736),(1159,8302007727800892760212),(1160,972894631593811989),(1161,118761551200325),(1162,2150158270771006118235229424582662),(1163,871547570758171728897123156000),(1164,21270224100671354205007912149505785888),(1165,21270224100671354684636769964616515664),(1166,140752992379096),(1167,2629941),(1168,1153060609606852781),(1169,990912329042010260),(1172,841892317396766186440424194068),(1173,927846538478362758),(1174,2190750330402161762012256058769428),(1177,911162558709727160407928733737),(1179,1153061709319864540),(1181,8892402627796626964589),(1182,1062977070912282820),(1184,138550008356917),(1185,138552693137461),(1186,138542827610136),(1187,140204712984792),(1188,102266124640309),(1189,30528955996465789566951449),(1190,812122821504678280811744927752),(1191,986392784549593245),(1193,1139529467276009620),(1195,138003609223318),(1196,1153061709118447806),(1197,137451504263341),(1198,139105066909720),(1199,9335115476717939490980),(1200,96718788372538105765691417),(1201,1126002723126501533),(1202,75565464626740940365758598),(1204,14093889002891697963059),(1205,111225344855152483302383633),(1206,10293634499191645536262),(1207,107599010140683813456879657),(1208,1062978720246833348),(1209,1085496718383685828),(1210,990912329042010308),(1211,123709756735686),(1213,9335110950025413558412),(1214,2629913),(1215,8707786537483153735837),(1216,102761941677051505598177305),(1218,84628386370159656615223316),(1219,84627943648301887787311124),(1220,17181769953),(1221,6896586310089920551600577051271188),(1222,16980598910),(1223,102762421346446116274118676),(1224,16911867933),(1227,8744788135113588580515),(1228,2433305),(1229,18777394181725372475888011872353550344),(1230,8892389116999154548900),(1231,124826313813717562738720830),(1232,2695489),(1233,279803768023152512159233417241),(1234,1157564759190519904),(1235,21269940117219994835403415933627400217),(1236,1085497268072390820),(1237,138002401026172),(1238,1947311891813782304172406491709446),(1239,8707786535833684967581),(1240,1004422576154566802),(1241,17181769941),(1242,157908300000310788546391429370743462461448),(1243,871548477452536442067221741593),(1244,6652910155882276769684387766018073),(1245,102763233088753752615854100),(1247,279803768465896887926399508505),(1249,89464680070535919931039752),(1250,118761551593620),(1252,2941225),(1253,123709958013078),(1254,76775054659764756971503766),(1255,285881049754437377475386290081202595417892831091195966),(1256,126941933989035964405481564),(1258,2292174757820739162940200003551238),(1259,118761349439511),(1260,911162558709718157058575507504),(1261,6383294111765882896529),(1262,995415926924337330),(1263,1026915276597567525),(1264,8892375604548789969060),(1265,131956697071653),(1266,125347882639384),(1267,1153061708514549950),(1268,1153061708313157854),(1269,129205368479917),(1270,12752142471),(1271,1153061707172241598),(1272,1032535083446714748774889324564),(1273,1126004372998037667),(1274,55529632604197),(1275,125348620967973),(1276,484613270235919058516339064566510153801764),(1277,7221300425027028199148616788770836),(1278,94562295439413),(1279,871548476862200095464049188896),(1280,732924580494727196850478415897),(1281,2695465),(1282,128657491853376),(1283,128657491853364),(1284,1153060609002799156),(1285,141304223744064),(1286,102762974726248130400124947),(1287,9335119983066211024940),(1289,89464679944432381115793433),(1290,84628386437713650757304337),(1291,2576128492272046993798200480104454),(1293,7221379648655332684584615657373716),(1294,21269940112270350409158223820442959880),(1295,115457138711704186299146302),(1297,578518576063276784119375275388010012155952),(1298,33615953909756450349072306871418365109981552033798),(1299,116560715481153),(1300,123314344747336099095494722),(1301,881448370657337264749968695332),(1302,17614238568164229386743450646725435398),(1303,2271892346101135253292025345753104),(1304,115457138711699237825396795),(1305,129757876101284),(1306,35187123757065),(1307,3023201),(1308,9371954915622247874758),(1309,254443782598804386995916655380211666936254822057410576),(1310,94562362548276),(1311,1008892082800304153),(1312,881448370804924729788666847273),(1313,911162558709700141009657765936),(1314,1139541013222342708),(1316,99438428776358243396517924),(1317,13134568225872584024105),(1318,11843386225900206669886),(1320,119688341966159519812812806),(1321,10256961715467876229138),(1322,139105066909760),(1323,89464679903899984469458969),(1324,93393688817647529287254041),(1325,14228602964),(1326,104465551376407),(1327,139103993372892),(1328,21270224100671354795375788899416129584),(1329,16107577503),(1330,2892073),(1331,115457138711701986201788447),(1332,911162559226249510770317238320),(1333,571737849660438248545005954364753733730352),(1334,102762974748767778006278164),(1335,63477776521381144031128456706700746784),(1336,115457138711704186299146334),(1337,138546787082293),(1338,16912957564),(1339,138553028739168),(1340,65305546110558776927524043133746167844),(1341,128657491853352),(1342,115457138711701987275530287),(1343,14093889002893577470031),(1344,3136320309993406652420),(1345,1139548160047939757),(1347,12544308436063486500884),(1348,12987084341976047935520),(1349,7464659633336867307865620447879209),(1350,9224173766658688598148),(1351,583980371808579126925946035595439958654992),(1354,12544182333624384331796),(1355,13577380161131920351280),(1357,1261056276323049479),(1358,871548476862227120360885231648),(1359,153826074712310752356334116195437035700228),(1360,84628054292737532555853841),(1362,107598678076773038303813667),(1363,94565583691817),(1364,139105066909748),(1365,1139541012483776624),(1366,9335119983066211024996),(1368,9445872513900143747292),(1369,9335119983066211024960),(1370,84628386370159656816549908),(1371,1135035763589218428),(1372,89464348029139843910148101),(1373,940873120095352198418110578765),(1374,114852675792889672456904781),(1375,945824880326280696911654010927),(1376,11363649242107258019859),(1378,84628054148616846921859080),(1379,10920972448372451778596),(1380,106390194929469984315006999),(1381,2596457951153457591195981700079636),(1382,111225861386506744732852297),(1383,38387564205351178317865007),(1385,107599010100150317097525289),(1386,31058203380799044118089469299689727936318880743430),(1387,2892057),(1388,2596462900193605475110503498514494),(1389,1032480683002407275170045272084),(1390,1148541614534860998),(1391,108313908920452),(1393,8412706208291128754380),(1395,138546787131421),(1397,128654404575399),(1398,1126004372997906579),(1399,623997344674162589130818617468),(1400,14899912902),(1401,1523837),(1402,16911966267),(1404,12483272769),(1405,9445872508951536042110),(1406,990910679572963476),(1407,348491517940598329840767146237027168944160),(1408,8671001134076987064454),(1409,12483526714),(1410,89464679944441726964629529),(1411,2892105),(1412,106692426456440032813776944),(1413,2109588490735310581555671108599816),(1414,139104999973077),(1415,1148557009979556030),(1416,314470925711887851907893633044),(1417,130869798970419222547734548),(1418,14295810143),(1419,124825944802264998271008838),(1420,107598678076771387828633636),(1421,16980443361),(1422,9335038908376978964628),(1423,1126029114962755762),(1424,11602063200798745742999876106039829057556835409926),(1425,2576170576490284032236265043787782),(1426,120960776315076),(1427,484611606591286300595988332630410715815977),(1428,11806488226453558517792),(1429,2596428236965737206653307412938784),(1430,76775054691298201908691142),(1431,959355791609077812),(1432,9335110974768318030036),(1433,8539151961263848210167951115100168),(1434,7464243680950084929600146872074273),(1436,2576145827663652890332513010057222),(1437,21103644591356310488466182758950109190),(1438,89464680070535919931039782),(1439,3726625148993387438105),(1440,63145550654552837226653139162414940228),(1441,454910295904002089),(1442,128453091209504457738747952),(1443,2596462902913799249707862002745392),(1444,118780098020886115820675078),(1445,16175136993),(1446,1393944954803470532306562123364968728857985028),(1447,3137817),(1448,871548477895258300936567914521),(1449,106390084249006641368277017),(1451,13023797650400015990792),(1452,21269940112270350741235628349161914385),(1453,38388006967746293205024816),(1455,106390194929471083826520073),(1456,1148541614534836422),(1458,84628386437713650757320721),(1459,15302172819),(1460,1135039056150536257),(1461,21270183535851542844599133510268387353),(1463,109413420646532),(1464,84628386370172851560062996),(1465,9445872506202085826686),(1466,108203214796077944535818278),(1469,9445881521099398168751),(1470,1144042962843959422),(1471,131949784858689),(1472,141302344581184),(1473,141295700803648),(1474,141295566585920),(1475,12013568064),(1476,1157519670690938924),(1477,1157541660789178452),(1478,1157548257858945120),(1479,115457138711704185627746351),(1481,126037785108353634982600729),(1482,1126031314254446770),(1483,8412688192243149996164),(1484,102763306790159455309299732),(1485,1153061709118447803),(1486,14563311640),(1487,8117409651884117090444),(1488,8412719720739479658706),(1489,76775202269751642232078534),(1490,1153060608667132061),(1491,68614657803417266240544902),(1492,8634089657922559262883),(1493,11843206029682604687380),(1494,1139548159443189824),(1495,9224430485583491866778),(1496,139105000104109),(1497,126455515537575),(1499,8117553783565471350924),(1500,9298244510966569345148),(1501,8117553783565672751244),(1503,76170738909512336157253657),(1504,76170739305850543842598937),(1505,21103786607843360405955800021114101766),(1506,102762974726248130400165907),(1507,841834288957424684241984593945),(1508,1139536614571860141),(1509,141295700672576),(1510,140754468946125),(1511,17114833101),(1513,8389140504),(1514,131956697014313),(1515,9335119974269313196195),(1517,96723363304697566570463280),(1519,1333197434587054116),(1520,1080987062314213425),(1522,131945757835313),(1528,1153060607123480733),(1530,125733008178428534619750462),(1531,67703572573114420141826073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082006,get4 s2082006 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082006 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc54013808311c1 0x11407b8317063a 0x38c546805705c6 0x91c576896501ce) (w 0xa143b0815913da 0x194202821d0b5a 0x11603381ed08fe 0x15e0608af314e5)) (q (w 0x1964a0841910b1 0x1160f68057008a 0x1202041c4e716f9 0x98442a41ed89f2) (w 0x16b402b42c59182 0x19c1bf42cb8b42 0x1c60338070862b 0x4521bfc06712c9))) (q (q (w 0x19c4e6411580ce 0x836033820c8737 0xa2a143c067050d 0x19c495428b80ce) (w 0x5e03380168833 0x3200ac0670029 0x19c0be400d80ce 0x446033811082fb)) (q (w 0x50a0f7c06703dd 0x19c5d4414380ce 0x12de03387328903 0x2f5a25dc067132d) (w 0x19c21544dd80ce 0xdee033837a8857 0x5620a4c0670291 0x13ec164406780ce)))) (q (q (q (w 0xfd42e58211070e 0x119e23385c482b3 0xa3614689df0fa9 0x2c12283c5a11215) (w 0x8c4244451182d2 0x23fa124c2490a36 0x3454645158466 0x111428bc0150602)) (q (w 0x11c4234814f0aea 0xf9c084414f870a 0x14fe1f88a048a47 0x295a2a5c3a3065d) (w 0x183c459455d954e 0x269446345718c0e 0x9c412045718ae2 0x175608580d88b67))) (q (q (w 0x17861f184e714f5 0x1cd2300c6050d85 0x18be2e484e707c6 0x152e450854b1159) (w 0x22a231ec98d1215 0x1c231fc8bb167e 0x17ac2f484110a3a 0x10c1cb44118516)) (q (w 0xeac5b0451d807e 0x19c63048ab08c87 0x19f642b84df1565 0x1a162d6821d0af1) (w 0x1a3631b80c301b1 0x182c2d083e70b91 0x12461f984908d57 0x1ac61f884f5126d))))) (q (q (q (q (w 0xc0400a80170545 0x5da361c2c3057a 0x5c38d46c7802e 0x24f2372c015001a) (w 0x1b0c59246e78556 0xa944754719874e 0xe9c240800d002a 0x8845b7448187ca)) (q (w 0x1c6e1f185c88443 0x3fc089807f0281 0x1404294471d81f6 0x87411b471f86ce) (w 0xfc43724733850a 0x1d7630485c88e97 0x20da3b9c4e308dd 0x22a23bac84f049e))) (q (q (w 0x1c423c3c84f04c2 0x1c008878b04c2 0x93c3dc478d801e 0x120211ac23504be) (w 0x182c2f3448187b2 0xfdc2bf460b8b42 0x39c389800d09f6 0x91c0a189eb15da)) (q (w 0x1e4c3cb85a7043a 0x974127878f0f5e 0x1e763cc825f04c2 0x84416185c31279) (w 0x1ee6361893c8f47 0x15e42d185a50b7e 0x110c1eb87a30442 0x2cc429343d786b6)))) (q (q (q (w 0x163422183d7090a 0x5621ebc6110b16 0x292416b47a386b6 0x1e8c3d2839f0562) (w 0xcfc1eb87a913ca 0x1eb4166879f093a 0x169c14182810736 0x1e5c11982310c22)) (q (w 0x1e743c787af0f26 0x97c130825d049e 0x1ec43cc85870f56 0x153c2c687910f4e) (w 0x1e621cdc0450ab2 0x139c28b43d7928a 0x17245e685c707c6 0x1e5c03385a7043a))) (q (q (w 0x974127878f0f26 0x1143cc851784be 0xf5a1cdc39b0f3b 0xe6e1cd87d9808a) (w 0x1f641cd86130f39 0x153c24d8a2a8737 0xe7c1ba479d8ab2 0x1f662ad854f0562)) (q (w 0x1b9a3eec2071265 0x145a373c3750986 0x1141eb80450c0e 0x11602287990736) (w 0x2c3a1cdc62d030d 0x139c372462d8b42 0x17843ea47e1900e 0x1b9c2de45e18f66)))))) (q (q (q (q (q (w 0x155c2a787430db6 0x5438946e78ab6 0x231c2c388c08fcb 0xb0c0ba846e9007) (w 0xfe618b83f8903f 0xb8a28fc5a90a3d 0x5c3f242e38602 0xc423647e5801a)) (q (w 0x20d6072809e9067 0x2f944df85d3134d 0x4d402287d71052 0x168c58f48378bfa) (w 0xf841f98a069073 0x62c1408236909b 0x21de1ae878290bb 0x120a43ec5051451))) (q (q (w 0xcc4d444838946 0x21fe25084e9058e 0x29d20e3c1c70fad 0x49c212488595f2) (w 0x23341b5898e9113 0x28b21b5c2b10dfa 0xdac50d843d087e 0x28f4409436b88c2)) (q (w 0x47c3eb443f9292 0x20ac13287f4823f 0x5a41b5488d9282 0xdae15886fd119a) (w 0xa6a43fc31710fd 0x22463148a5103f6 0x8dc12281e90081 0x224e1f180fa8083)))) (q (q (q (w 0x225e12e825f0f69 0x1fd444dc2630f6d 0x94c5814897912e 0x8dc0a88244913f) (w 0x3944ed807082a3 0x81451748af801e 0x22de14d8147084e 0x1092020c1510081)) (q (w 0x7a45d941518526 0x10962d385c683d3 0x22fe276820d03a5 0x1104287856b17e9) (w 0x157c2e884768ad7 0x2e3c2878a168ba3 0x1eda287c5fd0bb6 0x452468c253049e))) (q (q (w 0xffc54e48d39356 0x10610e804091bb 0x2b4a280c5010f8d 0xdfa472c43b091e) (w 0xf7c29f48e780e6 0x241e4e484788a7f 0x210c033825d1021 0xd8c41a4925849e)) (q (w 0x202415887fe906b 0xd41dd83f8924f 0xd602d810101f2 0x1aa1ddc4f70849) (w 0x1a72035c6db0abe 0xfe62738015001a 0xdd234ec0e71125 0x2c8c5148421060a))))) (q (q (q (q (w 0x2aa2449c1370c92 0x89441a492b87ee 0x1b062cd86c0906b 0x2f92497c02d0591) (w 0x11da44bc8971762 0x129c0be49318882 0x16d44588b8d02fb 0x81c481812a926b)) (q (w 0x1d2e1ef874a9207 0x142445b81271125 0x15842cd859d0a26 0x1182449c5dd0bbe) (w 0x6bc03848b786e2 0x5f6308817c9273 0x4dc53c81270c81 0x177c14d859d0a1a))) (q (q (w 0x1d2435486fd0bba 0x17f437686f90dde 0x13440b68332927f 0x1d44e1416d8932) (w 0x81c35486810536 0x157c45b822a80eb 0x23242c285dd12d2 0x107c56743338dfa)) (q (w 0x17f435480750536 0x219203ac499040e 0xb5c026850d0a12 0x1ad439282df0a76) (w 0x16141b582b1067e 0x25ec006404d8932 0xf8c1fb805b02ea 0x3216bc5a71506)))) (q (q (q (w 0x2ebc00a436b81ce 0xf8c45bc22501ca 0xf8c26f8a0e9283 0x203430885c90b8e) (w 0xf8c26f8a06928b 0x184427785c90b8e 0x209c40c88289293 0x255624e8a2292a3)) (q (w 0x62026c39f0099 0x5f4406806705ae 0x22e45d888088033 0x206c25189549013) (w 0x24ac50448b9904e 0x20a43088bb11257 0x137c39a49558fea 0x17245e685c707c6))) (q (q (w 0x5d40b982a292cb 0x110c0ef846b08d2 0x1844486496788a2 0x1424526829a92f3) (w 0x28dc3004983840e 0x263e103839f1266 0x1802075c11b01d5 0x29c506411b873e)) (q (w 0x29bc14d49938b0a 0x17742ce8b38932b 0x2c8c2ed49978bbe 0x9a43dd49a59672) (w 0x88c47b49a787c6 0x4bc44b829a9353 0x1edc44f85a70f6e 0x13f618c84fc825f))))))) (q (q (q (q (q (q (w 0x3ae12280eb0495 0x6cc2e584fb0dd1 0xd741af80eb045a 0x32116c5a70aee) (w 0xa9c12284910366 0x15dc2b7835d06be 0x89438841ef83de 0x154c23246e98f02)) (q (w 0x2cb4578445f88be 0x14ea2a9c90905a2 0xca42ef48978cd6 0x1ec214489f8656) (w 0x222203dc1370536 0x2c641ba48898802 0x1d044dec6ff0db2 0x271e03387109383))) (q (q (w 0x2c7208bc1170825 0x11143b949cd86ba 0x1e9409a84288ee7 0x17724e9c2b5060a) (w 0x17f42ce83ff02a2 0x1de410f875682a3 0x31c10f49db8072 0x277e34a86371582)) (q (w 0x31c3498661043d 0x277c36f8bc51252 0x17f444488910ca6 0x277e1d080b1026a) (w 0xa7442f89810f35 0x16c38942a18542 0x31a457c8af0202 0x18ec328805300be)))) (q (q (q (w 0xcbc4c082b70c3e 0x17e2b482190436 0x18ec398859b0d75 0xcbc4c0805308aa) (w 0xb545298426865f 0x186c32886ad0576 0x86c4c0801f0c3e 0x31a00fc5690432)) (q (w 0x11562cd8a290cae 0x176c06381d712d9 0x17c00f445588aa 0x25a420084548c37) (w 0x29bc19786ec8caf 0x1ab60b783a10782 0x238c02980c50c71 0x1ab43a986f50256))) (q (q (w 0x5842fe829b1652 0x2c406d811902de 0xcba029c1350742 0x14c34f87490782) (w 0x17f4058813501b6 0x2652029c16f0742 0x198c3a486a30de2 0x36a0b0c5fd0cb2)) (q (w 0x574471407780ee 0x10a454082d500f2 0x740588bc706ee 0x1e60ae8666803b) (w 0x1abc02889c30575 0xdd435d828f0c76 0x2ce42ed85610b36 0x222421486010676))))) (q (q (q (q (w 0x233433d86f502a2 0x1a8435186a70e92 0x1614103829b0d3e 0x1645db416f8bfa) (w 0x13ec27381410fca 0x16d40a185cb115e 0x169c4ad821d12c6 0x5bc00388e68283)) (q (w 0xf8c45b87910e26 0x284059814107ee 0x50c3ab879b0f42 0x97c3c7825d0f26) (w 0x27c20b7c5a70b6a 0x14c421442bb9192 0x2ca414d88dd1112 0xaec35086ef0e9a))) (q (q (w 0x1d5c3cd85fd02de 0x232437e89fa82df 0x81c24c829b0d42 0x130c0508791065f) (w 0x2a0c2e581410f52 0x17f42c2816f0786 0x2ec43d6825f0f1e 0x1e4c12780c10b4e)) (q (w 0x2ce42ed416f84ba 0x19ec02881448a63 0x29ac31d862b009a 0x17f459c86bb0d92) (w 0x26f4393404d8932 0x274c19d84cf0a7a 0x6043408b3c80a3 0x1b24026862b0eaa)))) (q (q (q (w 0x191c3a9404d922a 0x16741ff815106ae 0x17f42c28051009a 0x12643ab879b0f42) (w 0x1074521804c8303 0x1bcc49f83b30cd6 0x126406e81810dda 0xb5c02d87a901f2)) (q (w 0x22dc3c884ab0e26 0x1a741e183f70fca 0x28405980a70282 0x1d5c3cd87a10bfa) (w 0x1e3c12e87930286 0x4842d385b504be 0x13614b8137024e 0xfdc1f188b70e25))) (q (q (w 0x16d40a18a8305ae 0x133c07940dd8b4e 0xccc232846107fe 0x1a7c35087490dfa) (w 0x16140b7829b06e2 0x1d5c3cd87a10bfa 0x126410380a70166 0x169c5d887ad0f22)) (q (w 0x93c06080dd0f52 0x97c3c7825d0f26 0x6062678996814f 0x1d4382875508ca) (w 0x1341cf83710836 0x12640538127026e 0x17f42c280b30f22 0x1eb43ab879b0f42)))))) (q (q (q (q (q (w 0x3743d485a71762 0x9743c9824f0182 0x1e7a026c25f0f1e 0x2cd2053c16f073e) (w 0x1440a889971672 0xaec37787250e9a 0x1d5c3cd85fd0b0a 0x14614b8137024e)) (q (w 0x16c0e287390e25 0x139c3f280e701fa 0x16d40a185cb09f6 0x60429e40b38b4e) (w 0x107c03a872f0eaa 0x6c028839f0836 0x22dc3c887130932 0x2cc1e183f707c6))) (q (q (w 0x4840938137052e 0x1e6c3d085fd014e 0x1eb42da81430eae 0x3743d485a71762) (w 0x9743c9824f0182 0x136026825f0f1e 0x1461fb84fb0b95 0x245459c843d0c95)) (q (w 0x279402640759646 0x1e4c12780c101ba 0x13612f878f04ba 0x8744f587df0019) (w 0x1341388aed0e26 0x3040a185a700a2 0x974127878f0f26 0x21f2026c5b504be)))) (q (q (q (w 0xf8c3f240a78c56 0x100459c40b387ee 0x25a41e485db024f 0x29b411589290ac6) (w 0x2a041bc41378b0a 0x1ffa0a1c5fd1112 0x54612e80b11622 0x1bd408c861b01b5)) (q (w 0xf243aa87530c6e 0x233415d822b026e 0x2c42fe85851192 0x29ba0b7c1350742) (w 0x2ca414d89a50802 0x105c59541818bfa 0x2ce44d2899703fe 0x5443ea41ff8bfa))) (q (q (w 0x3042d3894504ba 0x29a0a8c25d049e 0x130c0ff8537018a 0x6741e183c90afe) (w 0x1bd408c80db0286 0x1a9435386630cd6 0x59c0ae89610d46 0x17f444f8135040e)) (q (w 0x16141d080b114da 0x285c15a87ea814f 0x1fb428685050886 0x15e450f85db0bba) (w 0xde41bb83550ac2 0x39c0b080528287 0x139c0ff8a7b0802 0x2a0c2bf87eb0986))))) (q (q (q (q (w 0x4d40a183c30792 0x17f444f85a700a2 0x16141d080b114da 0x54409b8227014e) (w 0x17f412780c1043a 0x1d7a0a1c3a10162 0x198c351829b040e 0x23340a1416193b6)) (q (w 0xcec21441439192 0x23740c0c1810792 0xe840a186a10dde 0x50e2fe889f026a) (w 0x46453784010a81 0x18dc3788b290536 0x2a1c36f86d90d52 0x2c42c281430006))) (q (q (w 0x17f444f81350742 0x198c50a86e08287 0xa6c00780070d46 0x4d4039820b06fe) (w 0x222400e419d80ce 0x17f41d08a890b0a 0xff43c1401d826a 0x29ec073805306c2)) (q (w 0x2c42c28a6d0fd6 0x2a0c2bf84e70742 0x89c00e83c30792 0xa84544820702de) (w 0x2ca414d811901b6 0x1aa431b88cd0dea 0x50c3aa874d0ea6 0xe840588161033a)))) (q (q (q (w 0x3042d3815100a2 0x1342fe8135049e 0xff41988aaa80a7 0x8ac1e189690afe) (w 0x23242fe85850576 0x644a08a828287 0x50a00cc5a700a2 0x2ec41d080b113c6)) (q (w 0x169c12e81510032 0x195a0a1c24f0182 0x17f42c2822b1582 0x285c2ee41618162) (w 0x233c22e855f087a 0x15fc26181610d22 0x67c4ef83c30792 0x17f414d858503f6))) (q (q (w 0x2ec43f74161826a 0x58412780c10b4e 0x2ec444a886b0f0a 0x3042d380191012) (w 0x36c08c86a1049e 0xe8437780b10cb6 0x645d889e3026a 0x50c12780c10b4e)) (q (w 0x1da0b0c15104ba 0x5840a186a10cb6 0x4d41d080b10bfa 0x15fc0cf886080ef) (w 0x8ac1e1856700be 0xe8405885850576 0x1e144f186fd119a 0x644048bb110d6)))))))) (q (q (q (q (q (q (q (w 0xa6c08c80db0b4e 0x1d3435486950c6e 0x54402980770eaa 0x93c06083a10162) (w 0x97402685fd026a 0x4dc05387b28033 0x1d6c2fe824f0182 0x233446487cf0f7a)) (q (w 0x1f02029c3a10162 0x1a8c33180db0096 0x17f4029820b0536 0x1f3c09a83a10162) (w 0x3042d387b51762 0x82c0c0404b849e 0x1a84377829b11ba 0x1f0c3ad83a10096))) (q (q (w 0x1ed45d887cf0f7a 0x4d412780c10b4e 0x81c3d9404b8bfa 0x12c3aa86a90536) (w 0x643da8bb10f9e 0x3042d3825f04ba 0x1342fe8135049e 0x2ce4261864a8033)) (q (w 0x28a42b185670b96 0xaec11583c30792 0x16144668a6d1192 0x5a40b380788097) (w 0xe8405885851622 0x6a402587d500a7 0x2004324821d048a 0x169c46683a10162)))) (q (q (q (w 0x2452025c24f0182 0x29fc26181a90c96 0x159c2e58b39048a 0xf0c1e482150ac6) (w 0x23242d382bb0456 0x17e2c288cd14da 0x27ac12380e705c5 0x169c0288067043a)) (q (w 0x9d413b804b00ef 0x12e12780c104e2 0x179436884f5124d 0xf0c2b485cb1302) (w 0x2c42c282bb0456 0x91c07388cd1192 0x297203cc5a7043a 0x18dc25f811915d6))) (q (q (w 0x10a41aa86f90af2 0x29e09a83a106f2 0x179436884f50519 0x1e405383c30b96) (w 0x874123824501ce 0x169c1d080b10b0a 0x14143254079919a 0x91414784c30352)) (q (w 0x158c2b387710b96 0x8ac1e183c9042a 0x29b446485a70576 0x1e2053c585119a) (w 0xa84025834500ee 0x6413883a1119a 0x1342fe824f0182 0x12c03b87628097))))) (q (q (q (q (w 0x64138824f0182 0x14e02987b28097 0x23341d080b100be 0x93c06087c30eb6) (w 0xadc3e5405f8bfa 0xf0c2b48a831302 0x161415d822b014e 0x23242d383a10162)) (q (w 0x1e63e1875b119a 0x4de1d08a150f65 0xf0c2eb85390b95 0x1bc421484270287) (w 0x4dc32f86630cd6 0xa84025805f068a 0x169c1d080b1119a 0x17f409a824f0182))) (q (q (w 0x9d413b8271009a 0x64148825d04be 0x1fec4ea89fe8097 0x2bac3ea84ab0092) (w 0xe8410e8237048a 0x2d7c0a1842880bf 0x1dc02f4137868a 0x4d446e827504ee)) (q (w 0x9c42d385fd0742 0xe00180c68287 0x1f020a8c9dd07f5 0xc0a187b31622) (w 0x30c09b8a510ca6 0x276c08c80db1512 0x12c32d86ef0e4a 0x3042d383a10162)))) (q (q (q (w 0x1342fe8135049e 0xa4412e825f04ee 0x152436840038032 0x2034073861109de) (w 0x169c10e8077048e 0x1ed45d887ce8097 0x97c12e80030096 0x9c412780c10b4e)) (q (w 0x7c06d40038032 0x6b42e441618232 0x1e20b7c3c3079a 0x17c0a1813700a6) (w 0x169c12f825d0522 0x9dc138824f0182 0x2c44668a6d04ea 0x17f41d08a890b0a))) (q (q (w 0xaea029c0c3026a 0x1bd43a688cd003a 0x18dc06d81190ea6 0x4d41d080b10eaa) (w 0x5bc12e804a803b 0x36c1508053003a 0x1bd433589db0232 0x1d4c3a88637119a)) (q (w 0x2c400187550e9a 0x93c06085a70742 0x9d4138804d026a 0xff40fa40038032) (w 0x15844bd85dd0dca 0xaec1bc815b06aa 0x21ea00cc8cd0b0a 0x1b9407383c10a96)))))) (q (q (q (q (q (w 0xf0c2e58a8309ce 0x233402880b10032 0x3042d3837f00b2 0x97c3e4877f049e) (w 0xa6a00cc25d100e 0x762fd852d17c2 0xaea025c3e31775 0x15fc0ad804d8786)) (q (w 0x12c37284e712f6 0x1d54354801d0242 0x1dfc1bf80590032 0x1442fd87a70162) (w 0x1f2412780c10b4e 0xc12e880704be 0x14e16b82fc8033 0x17e27381b30399))) (q (q (w 0x22dc4bd805b05f9 0x169c033877f0dca 0x1e9c082801880f3 0x143431140198006) (w 0x2b042b182190bb6 0x158429841378456 0x1a4c31983d50762 0x21b415a8997026e)) (q (w 0x6c45687e90932 0x12ac17e815b02ea 0x12c37288b700f2 0x16400e81210246) (w 0x16142da837f00e6 0x2c43bf877d10c6 0x169c02880670bf6 0x1a843a681050f92)))) (q (q (q (w 0x93c40380c10032 0xc3d3825f04ba 0x1f2403b88068033 0x9cc060825f04ba) (w 0x66001801904e2 0x1e9c4568bf70fd1 0x1e65e68150803b 0xc00c89350039)) (q (w 0x2ac443f84a08007 0x7612e88048033 0x8a450041058006 0x17f44b086a30cf6) (w 0x21e209bc2071142 0x1e9445081371622 0x4de00187e70006 0x9c413980770181))) (q (q (w 0x1f1a082c105026e 0xc082813784be 0x50e2d38964820b 0x2e2c4538775026e) (w 0xe2da8003020a 0x47c13089bf1105 0x22ca082c00307ae 0xc082813784c2)) (q (w 0x1942968240820b 0xc13883d708fe 0x4160018057020a 0x2dc41e182bb0cb5) (w 0x151c043888301fa 0x15540e781b30a56 0x98405884a709da 0x17720a8c0590742))))) (q (q (q (q (w 0x8ac34587490a1e 0xad415b8b230ee2 0x54445d848f10da 0x21bc1d080b108e6) (w 0x18a42fe824f0182 0x54613087891132 0x26455b831701fd 0x73c11e857906ca)) (q (w 0x259c221893d0aaa 0x1c402c821d09da 0x230c25282810506 0x36c474898082df) (w 0x15a43b88047056e 0x5bc5e041818162 0x1c40a888c1053e 0x230c4a182830502))) (q (q (w 0x546130824f0182 0xc0c3a4850f12d1 0x2bbc06d89ab0cb2 0x158c3b8801b008e) (w 0x1e2443781350bfa 0x199c00080c682df 0x2dc406d80470003 0x1a4c3308633043e)) (q (w 0xe84058816f0456 0x22643148653026a 0x19620b7c2610f12 0x151c5b88503133e) (w 0x164c4d583131106 0x23044b3893d15da 0x114425384ed02de 0x30413088c30162)))) (q (q (q (w 0x1cc20b7c5fd049e 0x2c8c21e819d86b2 0x277c1e48a2908aa 0x1d2433086f5043e) (w 0x604115868b0d26 0x7dc0a8816f1176 0x17f4058894317b6 0x18a443781350742)) (q (w 0x9843c488990c92 0x36c0c0801e82a3 0x1bd411583c9043e 0x232446682bb0cc6) (w 0x54435086a30d4e 0x17f405889430c52 0x1e2443781350742 0x2f6a00fc2611132))) (q (q (w 0x5461028a1512fa 0x7a0b7c04701b5 0x2c42fe83a102a2 0xd403488be803f) (w 0xa4016856d0aea 0x278423587170062 0x22ec0ef808b094e 0x7c0ad81690972)) (q (w 0x22643c4886f0c52 0x30403382611186 0x17f41d08151049e 0xf24547401f8162) (w 0x25a448c86cf0ea6 0xa61d085630302 0x29b444981470d81 0x1bd42ee85df006b))))))) (q (q (q (q (q (q (w 0x1a2c34987490c66 0x22ec31f80290456 0xe842fe80b11286 0x22643c4886f026a) (w 0x1bd40b0402984c2 0x1d4c1e48637119a 0x25a448c87550e9a 0xe842fe80b10ac6)) (q (w 0x2dc401a4069826a 0x18cc37a85dd0bbe 0x1a2c34987490cc2 0xa422880690456) (w 0xe842fe80b11286 0x22643c4886f026a 0x25a4115402984c2 0x1a7c35087491192))) (q (q (w 0x17f405889430052 0x11ac2b6837e8053 0x22ec0ef84a711c2 0x834014815b02d2) (w 0x230c00f81030802 0x54412780c104c2 0x7e05885fd0742 0x1a8c3318b711105)) (q (w 0x2c400f81fb17b6 0x47c12e82610bfa 0x4141eb80650f1a 0x31a00fc00308fe) (w 0x28a4591843d033a 0x11c00089df0792 0x1bd410f8b7101b6 0x1a2c34986610c66)))) (q (q (q (w 0x4d41d080b10456 0x2e4c23440018c92 0x2bbc06d856d0cb6 0x77c00d8047094e) (w 0x15a40c087711176 0x230c3c4886f0162 0x8ac48f80008053 0x2c452886530052)) (q (w 0x22643c4886f0742 0x9c409a824f0182 0x6130827504ee 0x260415584691781) (w 0x8ac0d385690916 0x2324466863109e6 0x196c32f856d1356 0x1cc50a804906fe))) (q (q (w 0xe8405889430002 0x98412780c11186 0x91c0f6836a8003 0x129c235856d15de) (w 0x56c0b488bb03be 0x27ac10e88c30002 0x9c412780c104c2 0x19400f8291023e)) (q (w 0xf5c3c6825d08fe 0x2382000c003020a 0x15b400fc37f041e 0xa625384ed08d6) (w 0x1e1c0018001026d 0xcec54f40018006 0x36c21485db008e 0x1bbc3a683ff0802))))) (q (q (q (q (w 0x2c415d89190cb6 0x86c10c85630742 0x214c0c086968007 0xf0c1e68a8304de) (w 0xe843b688450006 0x169c11c87f90b6a 0x22dc00d8a8c8007 0x16434b804b0ee2)) (q (w 0x1eec137805100ce 0x1cc0018121025a 0x16d43b7876d108a 0x6e2d382390ff2) (w 0xc15d865b0251 0xdfc3dd812d079a 0xe84058876f0036 0xe10e85a70ff2))) (q (q (w 0x214c34c84990c4d 0xf341e48a8304de 0x16d4422884b0786 0xad4429401b8ff2) (w 0x100442a8a3b0886 0x177450f850d0a0a 0xd542b085790bb6 0x29b400d837906ee)) (q (w 0x198431988cf142a 0x1a2c34986910e92 0x169c10e80030456 0xe84058884b0472) (w 0x222c42440038b0a 0x29f45188a1510ca 0x1d24330868914ce 0x85c115868b0d26)))) (q (q (q (w 0xe840588003105e 0xe3cc88510b0a 0x3fa01ac67914ad 0x6f40058055017e) (w 0x92c14081a9036e 0x281407380e9048e 0x6644298a5f09ea 0xaec1e1857f0986)) (q (w 0x159c01a86870dfa 0x21442c283a10162 0x169c10181bb0f32 0xd6000884f043a) (w 0x12e2ed81270bb9 0x20bc01a8a590455 0x9a412b82030f76 0x213c2c280b10006))) (q (q (w 0xbaa001c0010f32 0x213c001885702fa 0x2b52001c0010f32 0x275442484290266) (w 0x176c200850d0a0a 0x212c1bc85610bba 0xe84536876d108a 0x400187da806b)) (q (w 0x1a64c288488007 0x169c2e440e98cc2 0x1fe44d3867c8207 0x215c2e48bb10b8e) (w 0x19f45d28a04820b 0x169c2d285a3046a 0x17c42fc8105820a 0xe00088510006)))))) (q (q (q (q (q (w 0x1a5c3a980e904dd 0x2f142b084b90bb6 0x2c43b6884506f2 0x3a60b185850742) (w 0x100446f818f1265 0x177c50a855f0ba2 0x1d2431b866b143e 0x1b5436f86db11ae)) (q (w 0x49e28484930bf2 0x4a61fb83e31409 0x1dcc4af8137846a 0xddc07482ab0472) (w 0x28cc42a8509024e 0x58c42987f909ee 0x2c43b6884b02d2 0x17e40ad85b50742))) (q (q (w 0x3a642887990fb6 0x25fc0f080850425 0x169c502806d135e 0x2a0c27b8a5f1792) (w 0x5a40b188530ff2 0x3fa0a3c15b0b6a 0x2c05f81010222 0x25fc0f081b90026)) (q (w 0x168c502805d135e 0x2e3b785cb0b4a 0xf343dd81470fb5 0xc42780e90786) (w 0x442885f90a5a 0x1a603487ba8007 0xc074cb850209 0x1572001c5b50002)))) (q (q (q (w 0x2c415d867900ee 0x28d406b41118f32 0x194c3198bc5018e 0x9ec11586290d26) (w 0x444417821714fa 0x196c138876d1096 0x1e6405882bb0e9a 0x2854034884f0b0a)) (q (w 0xe8415d865b0bf2 0x213c3cc80b110a2 0x1a600080030fb6 0x2814073821d048d) (w 0x9c42d3857f09ea 0x65c388411194be 0x3540ba81730c52 0x13dc330800b142a))) (q (q (w 0x48411587f90d26 0x85c12b827904f6 0x212c088882f00da 0x1e641d080b10eda) (w 0xf0c00185b50b0a 0x17e403483cd0f76 0x2e000884f10a2 0x1dc433a8505051d)) (q (w 0x5b2036c22b0ac6 0x6c53c82030cde 0x2a2c0368691119e 0x130c33c87250e9a) (w 0x8e42d3857f014e 0x2c43b688451096 0xf241e182710b0a 0x21b415b85f9078a))))) (q (q (q (q (w 0x1e6442883a10932 0x10f450a8a3a8037 0x1a4c39886610c66 0x9e413d822b0d16) (w 0x6c417859f042e 0x214c24c886d06d2 0xe84058884b0016 0xf2400185850f32)) (q (w 0x213c4288069078a 0x2e00087db0002 0x2c00dc5b501d1 0x168c094400b8002) (w 0x1b627d8a0480d3 0x1fe4094806700a5 0x5a40b1814710a6 0x9c457687db0ede))) (q (q (w 0x169c42885f90a5a 0x2144434884880a7 0x14c3ed87bb109e 0x14e42885f90f32) (w 0x1b6c424864d1371 0x4a43b982ab06ee 0xe8405881470786 0x124c2968799109e)) (q (w 0x1fe427b8a3310aa 0x5a4429815b02c6 0x14c2fc87db046a 0x2c001800110a2) (w 0xe00085b501d2 0x8a005c4d31671 0x13c0d04023808e 0x2b1c28981db093e)))) (q (q (q (w 0x187c314870f03ae 0x86410d80230ee2 0xddc36f86950456 0x1614176830d0622) (w 0x12b405882bb0cf2 0xffc200800b0f8a 0x211442585db0bba 0x17d45b5826b0eda)) (q (w 0x28543a685850b2a 0xe841e582bb0cb6 0x212c13e400b8162 0x196c50a876d0047) (w 0x1e6405883a10576 0x76451a81a0808f 0x41c5a8405383aa 0x11a053c5f50802))) (q (q (w 0xe8415d867900a6 0x2c05387990162 0xf2c15d86ef04b6 0x2c442883a110b2) (w 0xd2005c7db0f32 0x1d04377874d0db2 0x17d41d085bd15b6 0xcb201ac3cb0b2a)) (q (w 0x49c023ca6d178a 0x5a44298a3310aa 0x2c43b688451096 0x1f6c0ad85850742) (w 0xd426184c709a6 0xd61e585850162 0x1dbc0b4802910a5 0x56c02b806508fe))))))))) (q (q (q (q (q (q (q (q (w 0x216401a88570fb6 0xab459c8534806b 0x2124536833f093a 0x1c9436c8a15014e) (w 0x2b6c3a0865b0dde 0x1db44228acb0b7a 0xf2c2ca85f50742 0xe84058804680a7)) (q (w 0x24cc42440478b0a 0x1d243358a711786 0x142402386d50db6 0x131c2698a3310aa) (w 0x5a442980530986 0x2c43b688451096 0xf2c2ca85f50b0a 0xd442c87db02b6))) (q (q (w 0x214442780030016 0x2812029c0010f32 0x2bb40738711090e 0x15b42ba8445048e) (w 0x19c25384ed08d6 0x9c4029885713ee 0x15c005815b006a 0x213c001847f00ca)) (q (w 0x6000879910a2 0x13c40d40038f2a 0x184449589488017 0x14e4df881a806b) (w 0x299408d40a79052 0x20a45f2881b17be 0xc411813501ab 0x1c92074c001006a)))) (q (q (q (w 0x12645ac8a2500ea 0x291411b88250186 0x91407381a915d6 0x87426185e5048e) (w 0x3042d380770afe 0x9c4139827704ea 0xf0c1e483c5014e 0xd45f2882901d2)) (q (w 0x17f440e88170ece 0xc00088230742 0x20944a5881a80eb 0x1edc1e680d502fa) (w 0x4411813500ea 0xe00087d70006 0x2afa03ac2010845 0x1b2c35d86350b36))) (q (q (w 0x26f2074c3490d9a 0x26ea088c3050612 0x12c07441278aa2 0x169c3fb404b85aa) (w 0xa7402540e98b92 0x36c1bb8127152a 0x198c1d08a9b113e 0x1a843518749119a)) (q (w 0xe8421488dd0d3e 0x1bbc46681268097 0x17f420088891232 0x8143318736828f) (w 0x12a0a8c135142a 0x4d41d085fd028e 0xa6a025c6a70dea 0x1bd45a941479756))))) (q (q (q (q (w 0x16f447e87450bae 0x16542fe84cd0932 0x27420b0c57d0796 0x4462be84d50222) (w 0x132c15889c10b79 0x10a408889150692 0x15f41e5859511ba 0x2452088c6490da6)) (q (w 0x37c26a84cb0766 0x233446d8bc50b7a 0x199408886ed0dde 0xf2c2ca83a10c82) (w 0x236c4e740df8afa 0x165434f86a10e92 0x13b40ba81d282db 0x7dc0fd8111104a))) (q (q (w 0x205c3b38bdb00f6 0x16c29683a1103a 0x17f41e582670f6e 0x20ac13287f5026a) (w 0x32c4ab41818f2a 0x24ea065c21d12c6 0x236c2ed85bd0a06 0x165434f86a10e92)) (q (w 0xd8c0648394831f 0x60419a818e832f 0x2464200857d0852 0xe842fe83cb026a) (w 0x63e41585950f2a 0x37c0e981751049 0x16f410281fb0986 0x1bbc35488db17b6)))) (q (q (q (w 0x1c2c02d818f0df2 0x162c065820d032e 0x205c3b387690b1a 0x10041fe857d103a) (w 0x99c3db806704aa 0x4d448c82650fea 0x1e541d085fd0796 0x1f5c296882b0b2a)) (q (w 0x66600580d8831f 0x63e30c818f1109 0x20942c784ed0a99 0x7ec3858111032e) (w 0x2f6c03d818103ee 0x1fd440e88170ece 0x10a419a852d04ca 0x4d441583cb0bfa))) (q (q (w 0x150a0c0c7950742 0x32c28184c30b1e 0x236c10685db0b7a 0x1a7c350816d0e92) (w 0x1da421483350302 0x1edc033840107fa 0x246413287f504ce 0x16541d085fd026a)) (q (w 0x20ac1e5857d014e 0x129c412416d8f2a 0x81426180df0a8a 0x16f428181d703ee) (w 0x1aa446d85db17b6 0x1bb437c86ef0e92 0x99c40e88170ece 0x17f409a89190802)))))) (q (q (q (q (q (w 0x14b42ca82550742 0x20ac1e5857d014e 0x22143eb816d0f2a 0x5b608d881a81bf) (w 0x22fa06fc18f01bd 0x6bc25b418182ea 0x1cc1bf80710b62 0x16c0c088250222)) (q (w 0x19c065870b041a 0x17f444682670f6e 0x205c3b387691056 0x6060cb852d103a) (w 0x4d41d08b5307fa 0x63e13a82771056 0x66609a83a10331 0x5fc32280490341))) (q (q (w 0x30c06382370caa 0x87440e87670332 0x23345e282910182 0x1be437786370d02) (w 0xe842c6818f0333 0x9c4415857d0796 0x9cc060827504ee 0x37c3ca86190fae)) (q (w 0x8340df8764831f 0x13b40f3854d08d6 0x206c1a08111104a 0x99c0c087b70b1e) (w 0x205c3b38769111a 0x17f42148335103a 0x9dc296882b0796 0x4d413980c104ea)))) (q (q (q (w 0x20ac5a983fd0742 0xf2c3ca813501aa 0xe840cc40d59056 0x9c4415857d0796) (w 0x354139827504ee 0x37c0c787950fae 0x37e057816e81ab 0x352088c0390a81)) (q (w 0x173c1b380010006 0x2b6c22c83768007 0xf2c08c865b119a 0x115c0d240d58742) (w 0x197c46d86310b7a 0x19045b280490cb6 0x15f40af80d51692 0x224208cc3a10796))) (q (q (w 0x1a8c378862100f6 0x36406a8663014a 0xe8409a83cb0bfa 0xb1a03dc15f02d6) (w 0x64c58b416f805a 0x196416780f3030e 0x2d941a0833d0232 0x19543398a51018e)) (q (w 0x189400286210d66 0x9dc14885950c56 0x23740af816b04ea 0xf2c1d081350852) (w 0x165a985d70bfa 0x1d0439884530b79 0x35436a86d9011e 0x15f40528359178a))))) (q (q (q (q (w 0x2d92047c3a10796 0x1437c80c70c6e 0x189432a82770742 0x1654047862114a2) (w 0x1d9c0af816b0bfa 0x22e2002c81d102e 0xcfc4c786f30a12 0x3562fe881b0236)) (q (w 0x1da41e580291052 0x9cc40983a1026a 0xa443db8005104a 0x56c3eb888d04ce) (w 0x43ca85b50006 0xd22002c5cf06ce 0x1bd42de842909aa 0x224435086a711b6))) (q (q (w 0x31c03d8049009e 0x189431086d30caa 0x5ac0af808f0c56 0xe8448c84010afa) (w 0xf2c2ca85fd026a 0x1ec014882480f7 0xc0ad80a70a5a 0x207440b87690ece)) (q (w 0x223457c82670f6e 0xd9c0008795000a 0x43eb85b50b9e 0x206a002c5cf06ce) (w 0x1edc41480ab1622 0x169c3fa80771762 0xa613882731026 0x29142bf83c301a9)))) (q (q (q (w 0x20a413187b701ce 0x8040b2882502fa 0xe8409a82470052 0x204c10e85a704e2) (w 0xa63ca87d704e6 0xf3409781510095 0xe842fe80ef0156 0x29406281468097)) (q (w 0x1edc01a80a680f7 0x1e5400180290096 0xd9c00080051056 0xd9c00087d70b9e) (w 0xd9445b40038b9e 0x2e7c04f805d0ade 0x208a002c0e50e3a 0xc2e783670002))) (q (q (w 0x17dc2fd88c28007 0x2dd44e48b3c8053 0x22dc2d780148097 0x27e1ee83ed011f) (w 0x692053c3431035 0xf401b803b120e 0x29fc47c8a96806f 0xdb41b980da8077)) (q (w 0x2dd422d85bd0322 0x235c31b86fd11b6 0x14dc391872f0e4a 0x209426084cd0876) (w 0x6aa01ec4930afa 0x1904220864b0d06 0x69c0c180491676 0x142424982070346))))))) (q (q (q (q (q (q (w 0x2cea055c27704ea 0x31602481911262 0x30c06c836f01a5 0x3140d2817f046e) (w 0x2af42de83c70156 0x235c31b868111b6 0x14dc391872f0e4a 0x142401b857d04ca)) (q (w 0x165410384930076 0x13c4d640ab84e2 0xb0438540c58092 0x65c1f6805d0646) (w 0x2cec1d78a070756 0x29c06ac3fd102e 0x69c33b874914e2 0x81c20a8335018a))) (q (q (w 0x46613b82750926 0x14ec397868117bd 0x142424982070232 0xe8c36b41198f2a) (w 0x1d341f6805d0646 0x1b4c5388a07068e 0x192406a83af06ae 0x16542be84151676)) (q (w 0xcd413b8275102e 0xd3449c40a7814e 0x281c1d580cb135e 0x205c59d80d5075e) (w 0xff413889eb0ed2 0x7440d782128197 0x12403e805503a6 0x1d2453880cb00e6)))) (q (q (q (w 0x29c29d87230e5a 0x134c2dd811902b6 0xf405584c3098e 0x173c138829313d6) (w 0x142401b821d0006 0x165410384930076 0x1edc0a488170f2a 0xf6060826104ce)) (q (w 0x68c0d381850189 0x11da02ac493040e 0x33c0c883790aca 0x841be407d81a2) (w 0x19b45a4835702e2 0x6940c28641122a 0x4c402a807d028a 0x19ac14d853b0246))) (q (q (w 0x1aa434088cd0cd2 0x1d4426384d30b76 0x2d6c5a387550e9a 0x1e5440b803d143e) (w 0xdc01d888d04c2 0x124c2848af504ca 0x16542be8003082a 0x209a01bc029040e)) (q (w 0x47c5bf8037058a 0x26ac3ef8ab6806f 0x22341b385b28077 0x1ebc57a80c108fe) (w 0x15aa01ec0371056 0x1ae430f84db06b2 0x61402781a480fb 0x1f43668641068e))))) (q (q (q (q (w 0x5a40b3815d044e 0x14ec091813100aa 0x1aa4340866b0536 0x287c5a387550ea2) (w 0x124c1038003082a 0x15612e85850a12 0x12c23b84db0e0d 0xe8c0a3404b8926)) (q (w 0x260c17b810d068e 0x12c0c286410246 0x1aec03986cb0e2a 0x166c2ce837f0c3a) (w 0x105402a85930abe 0x142424982070006 0x225a025c25d0162 0x287c5a387510612))) (q (q (w 0x100c2ef40558a12 0x2f1a03ec68b0e92 0x1d3404888cd019a 0x100c4c185df0eaa) (w 0x24605885850a12 0xc3c183840315b1 0x1f411584b90122 0x18a433286eb01c2)) (q (w 0x161428486410c92 0x15842b182e50162 0x1f6103849300aa 0xa6c0d280d10615) (w 0x1c243548681119a 0x2d12048c4770e1a 0xa6c17b86a50612 0x2440c2807d0246)))) (q (q (q (w 0x1cc02a855f0ac2 0x12c18189ab06fe 0x223412f847f007a 0x1ebc06085850162) (w 0x124c2848af51056 0x1e2c46188c1040e 0x1fc43c4886f1132 0xa40018415006e)) (q (w 0x12c437e8b26806f 0x29a421e87230e4a 0x9cc1038b3b1672 0x9d413b86410d06) (w 0x16c072870a807b 0x12e033810101f6 0x3f202ac49d1035 0xdf203ec1af062a))) (q (q (w 0xad45a4861f06b2 0x124062864107a6 0x2ae40d28aa50a7a 0x1a0436c86ff0cd6) (w 0x15f43a387410e86 0x12406940918932 0x19bc3398b4900c2 0x2a9411b81870186)) (q (w 0x24431b86ff02fe 0x12642be87470e82 0x2460e4881a80c3 0x19ac5528a690735) (w 0x34c32d865f0dfa 0x2440bf82370186 0x1264103857d08e6 0x1c12048c049102e)))))) (q (q (q (q (q (w 0xc5422d885d0d1a 0xdcc1b7804b01e6 0x24405080a5015e 0xf0c1e3803d0092) (w 0x1edc0308abd0b7a 0x205c3b48767111a 0x11cc00184150932 0x165413382070afa)) (q (w 0x99413b827504e2 0x9cc060821d0526 0xd0c0888b0a8093 0x22c24e804f143a) (w 0xaac40d870b0746 0x28cc49e848702b6 0x27ac4a78a0709f2 0x128c44687b700ce))) (q (q (w 0x99c1038049104a 0x9dc13a82710052 0x9cc060821d0526 0x17403e82428093) (w 0xa94503809f01ca 0x12f403389eb129e 0xcc3b4888d0f6e 0x20942518a33127a)) (q (w 0x87402484c3099a 0x9c413380030b9e 0x2f4c01b82730182 0x1f625a8b048093) (w 0xa6c16d812310c9 0x1d1c3a086a90d6e 0x1884091807a8117 0x16f41e3828f122a)))) (q (q (q (w 0x57c19c83430116 0x13c158807d143a 0x1434282857d0746 0x1654103849914c2) (w 0x209440d807d02d6 0x1ee23988170ece 0x1ee03d84cd1049 0x12c07e80950e15)) (q (w 0xfb402e84f9090e 0xc544a789eb140e 0x1da410e818b0462 0x154530407d80ce) (w 0x56c5ef40558b2a 0x1a0402a84c31466 0x121428185db0eaa 0x110c44687b700fa))) (q (q (w 0x81c001807b0946 0x954060859504ce 0xa401b8bd30092 0x98440e402984c2) (w 0xa65bf811f0052 0xa441540498f5e 0x28cc0478b0080ab 0x149c16982f505fe)) (q (w 0x26241188281090a 0x11fc22184a30482 0x9744078bbf110a 0x1fc43c5804900aa) (w 0x173c1b380370052 0x6bc1bd40298006 0x10c421b840b062a 0x281c1a583ed00ba))))) (q (q (q (q (w 0x1eda01bc76913d6 0x8ec07c404984ce 0x1640448025096e 0x1c41b182a706a2) (w 0xa0c1cb8315041a 0x19c01b82330502 0x2be41d589770ed2 0x99c3db82650fea)) (q (w 0xb4400180290c2e 0x12945a58002806f 0xde1308029006e 0x15620a8a770531) (w 0xa60018029006e 0x40a01bc3db140d 0x139c01b407b87de 0x169c21280e9179a))) (q (q (w 0x2aa201bc7f50472 0xfbc0f185cd09f6 0x974173408b91a2 0x93c0f8861304be) (w 0x1ec44d80368123 0x304045843e806f 0xc03dc613006e 0x13741fc408b8052)) (q (w 0x244045409f8ffe 0x1092001c0030052 0x1394006402989e2 0x22e235884709f2) (w 0xc82053c31b125d 0x13c45dc40ab89d2 0x32e1b3824c818b 0x2e9a066c3e70e95)))) (q (q (q (w 0x111c36240cf807e 0x34e1f18bc881a3 0x178206ac5a10eb9 0x18143ee40e1863a) (w 0x3ce5f8814281d3 0xc7a07cc60506a5 0xea40564103891a 0x4362c189f8815b)) (q (w 0x9a08cc57b1641 0xe9407c402780c6 0x9e179802680c7 0x1e5207cc2350f6d) (w 0x20d208dc003008a 0x1434432412f8192 0xa6c16d85370246 0xd0c35486890e4e))) (q (q (w 0x287438287030dfe 0xf2091c2b108b6 0xf1c1b9836d1542 0x1bf455e85bd08b6) (w 0x1cbc39280610c6e 0x126413285370526 0x153c2fd84cd02c2 0x20ac2c385590aae)) (q (w 0x1143b3881d102e 0x174c138811b040e 0xf613a82770006 0x281c06484af0e15) (w 0x27ac03e894f046e 0x208c13287f500ce 0x2094251881b106e 0x161c4138271007a)))))))) (q (q (q (q (w 0x46c41582670f6e 0x14b40018045043a 0xe8c0278122807b 0x161c2ac854f0bf6) (w 0x206c24c811b040e 0x20ac01e8825099a 0x10ca030c003008a 0xb741e183fd0242)) (q (w 0x1adc37385df0536 0x1c9c33587490d52 0xb6a091c7230e5e 0x56c1558bdf1406) (w 0x14dc2618a33127a 0x1f424285030246 0x127402788230756 0x206c16683a3106e))) (q (q (w 0x18425184430906 0xd9c01e82650fea 0x81c2e78587104e 0x46c41582670f6e) (w 0x14b400180450bf6 0xc02287d7110a 0x3400b8a8c807b 0x1f6022800280c3)) (q (w 0xf2091c8371035 0x48c411403d80f6 0xc08d852d007a 0xf84047403d80fa) (w 0x16002811b87e6 0x15bc4ae8319070d 0x172a091c5c90b9a 0x2e4389413189ba)))) (q (q (q (w 0xc5ce4143816e 0x24320a3c795008a 0xd6c51c41498c2e 0xed422380ce82a3) (w 0x28e41de822f0af2 0x33e1ad88eb11fe 0x130c2bf415f85a2 0x81c12781030f2e)) (q (w 0x27943d385fd0f5a 0x48a081c7a90b06 0xc3d281030c22 0xb440a84103808a) (w 0x173c3d5810307be 0x24402280030f4a 0x19c0a181408207 0x97412f87930f1e))) (q (q (w 0x24402280030f4a 0x20e2091c24f0f2e 0xfc41ef87e506b6 0x93c3cb821d0246) (w 0x11400187a50206 0x1e4c06e878e8207 0x93c12e825f0f2e 0x51c5e987af0206)) (w 0x1ff206ec7910f2a 0xd6c08441038c2e 0x247 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9371954912317739548725),(1,69826907906113),(2,554661519799628861577698115731),(5,28590053990409),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,77380587633869977712107732),(13,139095737630773),(14,954857684640210997),(15,619042866131027389897327747206),(17,19345137664821423367127046),(19,340316931007193313763440874919893052563589),(20,1153060609002528941),(26,139104395436084),(27,9445872500152623177780),(29,623992509487406483174860234876),(30,69826572361793),(32,1126026363432034454),(34,974901),(35,31058091864822055346328412373163492962974998667270),(36,85770296107060),(37,66497819940298878983766068),(38,126038670552069171094781972),(40,1139548158436941981),(41,279803768465860857479442014233),(42,138554640179324),(43,16912957493),(47,9335110950025614958756),(48,75566497784037700388667526),(49,279803768797938281252567457817),(50,16912842805),(51,102815948365981),(52,1139548709266366528),(53,103065464543666207076425796),(54,9335119983066211524672),(55,122059885166615),(56,95668115996806),(58,89464237222583958203867144),(59,1139515171880149149),(60,42540427933784759448543389433671860380),(61,139103320940596),(62,69824693149749),(65,76776124665503221772820606),(69,70126147164367627889254564),(71,8043699253277296402579),(72,139103320940597),(77,119859250946199),(79,9335119974269178150956),(81,140753663484129),(83,15302434957),(85,1085497817693896828),(86,628941247920398362501526601885),(89,1139539363417530392),(94,14228357269),(96,1523770),(98,1085497816955330684),(99,152834129715218),(101,995415928467324956),(102,1139539363417989216),(103,9371977436918919635142),(104,1031441426414936227),(105,1139536614504374429),(106,140204713058524),(110,8523358232),(111,84628054382809525573066757),(112,9335119975907707912220),(116,111225344864155832655814697),(117,75565907348601459046580370),(120,106390194929467784754864149),(121,9445872508948716953684),(122,16175112417),(124,12483526684),(129,132506655138008),(130,1153060600344477749),(132,633901773896604304574244364498),(134,59156893339345588197795289370320085028),(136,2877899257575767162896),(138,75564763609927145485369478),(139,1144037465621479585),(140,1416267480067569535053966754091104943032442886),(141,8154420250116200046739),(143,16911966248),(145,77380587633862830148223189),(147,12544339963460102823956),(148,1139539363417530432),(149,871548477452536443167740338208),(151,102814874501267),(152,9335178522164785946787),(155,9335106465118355456053),(156,1947304459941199242945950717706246),(159,12482781237),(162,10920940892388331905032),(164,132506520920280),(167,5071186778737607447326195296411852),(172,626473226154816525665526194333),(175,9371981943267862970581),(182,871543943390394555002146684960),(183,116561924366477),(188,15302230181),(190,16980517093),(196,140753059455189),(198,77380587534781988810170578),(203,14899937427),(205,1035948870507216980),(218,129205166956698),(227,12482781224),(241,139104999973021),(244,15436439719),(247,534854480056560543610554261638),(262,1085464828586475654),(264,990910679573217413),(272,13356130436),(278,626462042963665165456484171804),(282,12483526709),(287,1008892084880941109),(288,41875550170473733930666093801099403289),(289,104466155389082),(292,9445881516150992199878),(319,311984466277949301900057903110),(323,1148522920890466438),(324,140204713132252),(325,140200551514246),(337,887298196832829572),(339,950348591616016516),(340,1022406185653944452),(345,102762089264516543759417349),(348,72543961847000059248713753),(349,126033911292098154030465044),(354,138553900974133),(356,125358017388676),(357,17114816565),(360,1884359),(363,9335083928427649278085),(368,619040749957517312626043273378),(372,85766739337269),(375,314474553079800153035560886345),(376,923326993851793540),(379,2596428236965589632700717736525856),(380,21270183535850635891957489159732084809),(381,986377388634980484),(382,1058434982672908420),(384,128657491853447),(394,1013405584475791494),(407,1427405602501747387287999328289936222783275028),(447,9224214305103387164806),(477,1153060608197222573),(491,16911867928),(514,139654889193525),(520,9445881521099397791878),(521,1144037465621479582),(524,105015240040582),(530,140754468831419),(533,70730573135648049870381204),(543,12483657793),(551,1053968771944571042),(559,13134568226422339960868),(561,102262970515509),(563,77380587633865579531305157),(575,16912711733),(576,1053966022762799317),(577,9372026980363983814854),(584,972894631258988677),(596,131957033566311),(599,1044961021390069893),(603,8892312525015405117580),(605,1067479020399337635),(610,107598678099292685909925924),(620,1024059),(622,1139541012483776675),(638,8855504637150434468012),(640,9335106465116342353948),(643,1153061709319676061),(648,732894659137920337414279471129),(650,118761551610047),(651,1153060597190271000),(654,14497235079),(655,1153061708111863998),(657,633901773896604307323023433938),(658,1080995317913796782),(660,9298212976966775767068),(671,1139539363417989184),(676,1153060609606951147),(681,76775276056727937070284948),(682,71333670855769177309012108),(696,141295700901984),(703,139104060407995),(725,1153061707440677054),(746,84628054283725385901481992),(753,123153691705409),(759,84628386370166254490329113),(773,1148557009174143198),(790,140204713033918),(791,5192923331761314468430139832377428),(792,3481897),(795,3547417),(798,1153060607123234942),(801,140202833756358),(807,3219733),(814,695760991874012443031546101785),(816,3514649),(817,3449113),(821,3481969),(824,9408979025752724644060),(826,285879952200806503542544436731755618769465816775991302),(829,3449129),(832,3547433),(834,140202900865211),(836,3514697),(839,2150158270771006118228631549427716),(842,3547445),(845,19948530537359028045004804),(852,3547457),(853,140204712927445),(856,9445881522747860492493),(859,3449161),(863,111229993524735998929010736),(865,1053968221517553861),(867,8634058123376567033988),(876,3449173),(878,1085493419445690532),(881,1144003375592931454),(884,619041052484147141409508458560),(890,3514721),(891,1035916984536039526),(894,3416421),(895,3449189),(896,115154464449364470646194244),(901,89070240825396),(904,89070240825408),(905,89070240825368),(907,1134996176338190460),(908,8634107674520561860821),(909,1153060609606770845),(911,1053963823134769180),(912,954852191243370580),(916,1153060607592235052),(917,8043699253277296517184),(921,140200283259030),(922,1053962173800874068),(925,1026906480504512540),(926,21270183535851542844599138460688384080),(927,1130522268021661844),(932,3383679),(944,17114292394),(949,1080995317913796799),(955,986391134744920196),(957,140200283291802),(960,1126029114828538034),(963,138552692867125),(974,107598788725701835930017828),(977,76473782489601626667851933),(988,71335257478451739890499797),(991,1130524467246309524),(1004,102763085447249917576388681),(1008,76473302856242410617045036),(1022,140753663484120),(1025,1144052859253260407),(1036,139104396042456),(1039,8707894651364685750405),(1048,1053962173263855674),(1049,8560320698771720806533),(1051,594249606642517281868748431385),(1053,71335183677961896250146981),(1055,19275915537287626663686616996913905672),(1062,1053963823135039540),(1075,89767464981835224367890480),(1080,141304223498304),(1081,99136086609449551411879961),(1083,8191345281055881388189),(1090,16912957505),(1094,16912842817),(1124,3416373),(1125,9224358427989453914269),(1126,3416405),(1127,3481957),(1128,10469515323),(1129,505136059878268190525427335292),(1130,2596405940442917354560615774158856),(1131,3383655),(1132,107900983327660189825122374),(1133,3416445),(1134,871548477969045275582340440096),(1138,13134644787066249257001),(1142,1126024166355148978),(1143,1139548160517644445),(1144,137454121820338),(1145,115460643597584540124495982),(1146,124825944802264998271008806),(1147,1139534964633067698),(1149,2596462902913799249707311642837033),(1151,118761551610006),(1152,2892117),(1153,21269940085032647230299291603884646432),(1154,117112082825364),(1156,14765695124),(1157,1153060609606721693),(1158,140753663467736),(1159,8302007727800892760212),(1160,972894631593811989),(1161,118761551200325),(1162,2150158270771006118235229424582662),(1163,871547570758171728897123156000),(1165,21270224100671354684636769964616515664),(1166,140752992379096),(1168,1153060609606852781),(1169,990912329042010260),(1170,9371680162503832641589),(1174,2190750330402161762012256058769428),(1177,911162558709727160407928733737),(1179,1153061709319864540),(1182,1062977070912282820),(1187,140204712984792),(1189,30528955996465789566951449),(1190,812122821504678280811744927752),(1191,986392784549593245),(1192,1139529460497563700),(1193,1139529467276009620),(1194,1139497024904134700),(1196,1153061709118447806),(1197,137451504263341),(1200,96718788372538105765691417),(1205,111225344855152483302383633),(1207,107599010140683813456879657),(1208,1062978720246833348),(1209,1085496718383685828),(1210,990912329042010308),(1211,123709756735686),(1212,139104396026072),(1213,9335110950025413558412),(1215,8707786537483153735837),(1219,84627943648301887787311124),(1220,17181769953),(1221,6896586310089920551600577051271188),(1222,16980598910),(1224,16911867933),(1225,12544200349672429494291),(1228,2433305),(1229,18777394181725372475888011872353550344),(1230,8892389116999154548900),(1232,2695489),(1233,279803768023152512159233417241),(1236,1139534964633067683),(1237,138002401026172),(1239,8707786535833684967581),(1240,1004422576154566802),(1241,17181769941),(1242,157908300000310788546391429370743462461448),(1243,871548477452536442067221741593),(1247,279803768465896887926399508505),(1250,118761551593620),(1251,6899861492624369156160),(1253,123709958013078),(1254,1139531116745236628),(1259,118761349439511),(1260,911162558709718157058575507504),(1264,8892375604548789969060),(1267,1153061708514549950),(1268,1153061708313157854),(1269,129205368479917),(1271,1153061707172241598),(1273,1126004372998037667),(1274,55529632604197),(1278,94562295439413),(1281,2695465),(1282,128657491853376),(1283,128657491853364),(1284,1153060609002799156),(1285,141304223744064),(1287,9335119983066211024940),(1289,89464679944432381115793433),(1290,84628386437713650757304337),(1291,2576128492272046993798200480104454),(1295,115457138711704186299146302),(1297,578518576063276784119375275388010012155952),(1299,116560715481153),(1305,129757876101284),(1308,9371954915622247874758),(1309,254443782598804386995916655380211666936254822057410576),(1311,1008892082800304153),(1312,881448370804924729788666847273),(1317,13134568225872584024105),(1322,139105066909760),(1323,89464679903899984469458969),(1324,93393688817647529287254041),(1325,14228602964),(1327,139103993372892),(1329,16107577503),(1334,102762974748767778006278164),(1341,128657491853352),(1345,1139548160047939757),(1348,12987084341976047935520),(1350,9224173766658688598148),(1365,1139541012483776624),(1366,9335119983066211024996),(1370,84628386370159656816549908),(1371,1135035763589218428),(1372,89464348029139843910148101),(1373,940873120095352198418110578765),(1376,11363649242107258019859),(1378,84628054148616846921859080),(1380,106390194929469984315006999),(1382,111225861386506744732852297),(1387,2892057),(1389,1032480683002407275170045272084),(1390,1148541614534860998),(1391,108313908920452),(1393,8412706208291128754380),(1395,138546787131421),(1398,1126004372997906579),(1399,623997344674162589130818617468),(1400,14899912902),(1401,1523837),(1402,16911966267),(1404,12483272769),(1405,9445872508951536042110),(1406,990910679572963476),(1407,348491517940598329840767146237027168944160),(1410,89464679944441726964629529),(1411,2892105),(1412,106692426456440032813776944),(1413,2109588490735310581555671108599816),(1414,139104999973077),(1416,314470925711887851907893633044),(1417,130869798970419222547734548),(1418,14295810143),(1421,16980443361),(1426,120960776315076),(1431,959355791609077812),(1433,8539151961263848210167951115100168),(1436,2576145827663652890332513010057222),(1439,3726625148993387438105),(1440,63145550654552837226653139162414940228),(1441,454910295904002089),(1443,2596462902913799249707862002745392),(1446,1393944954803470532306562123364968728857985028),(1447,3137817),(1451,13023797650400015990792),(1456,1148541614534836422),(1459,15302172819),(1460,1135039056150536257),(1464,84628386370172851560062996),(1465,9445872506202085826686),(1469,9445881521099398168751),(1470,1144042962843959422),(1471,131949784858689),(1472,141302344581184),(1473,141295700803648),(1474,141295566585920),(1475,12013568064),(1476,1157519670690938924),(1482,1126031314254446770),(1483,8412688192243149996164),(1484,102763306790159455309299732),(1485,1153061709118447803),(1487,8117409651884117090444),(1488,8412719720739479658706),(1489,76775202269751642232078534),(1494,1139548159443189824),(1495,9224430485583491866778),(1496,139105000104109),(1499,8117553783565471350924),(1505,21103786607843360405955800021114101766),(1506,102762974726248130400165907),(1509,141295700672576),(1510,140754468946125),(1511,17114833101),(1514,131956697014313),(1522,131945757835313),(1528,1153060607123480733)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082006 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe1a0a0c21d1025 0x16bc2d881438d86 0xcc15141478ade 0x586222899c82a3) (w 0x20a20b3c0031041 0x5c6410816b807a 0x59c2c380a3104d 0x2d32051c1710c2e)) (q (w 0x1e7422d88dd014a 0x233c3788b7101be 0x1b6c36c83370c6e 0x4d43ec883f0dbe) (w 0xe8c158849b0796 0x1f5c41185f7009e 0x2074412882b1036 0x156c4108767102e))) (q (q (w 0x3740b3854f0ab2 0xc3c340a38146 0x2e8a051c0a3008a 0x40a052c3a906b6) (w 0x2dc15140df875a 0x243c081c3870422 0x2c1c16e416787d2 0x27ac426417f884e)) (q (w 0xd6c28e8167015a 0x104a056c3a900ce 0xa0c11983951742 0x1edc0338167015a) (w 0xea41ad851d111a 0x30413380a30b9e 0x26844b040ad84aa 0xb6a0b3c20710e6)))) (q (q (q (w 0x198c35b8b711222 0x20aa0c0c3a5009e 0x13cc2a640ad815a 0x61e13080ac8307) (w 0x4320c5c0b90201 0x1f4446486fd07d2 0x230c582825f0cf2 0x3741d6805506b6)) (q (w 0x10aa0c7c49b02d2 0x19c0f785290206 0x1e2c1b3806513d6 0x40c1c441918fa2) (w 0x14a40d984b68207 0x3fa065c3670196 0x1c5c06280b90aaa 0x32c081835f06ba))) (q (q (w 0x203c461806700b2 0x1c40fb8201040e 0x9c4141828111aa 0x126c0b4878b0322) (w 0xea43e888bb1106 0x17f4127825f0182 0x13c0c788b3026a 0x22ec44180dd0146)) (q (w 0x61c3f880ad030e 0xeac0a481708147 0x261a056c0a304c2 0x4bc36f80a10c6e) (w 0x5d4155870b06ea 0x13b403386dd127a 0x47c44687b70886 0xe8409a88271036))))) (q (q (q (q (w 0x99c25388230796 0x161c2ad857d02d6 0x37457c88210006 0x2065c0ad0146) (w 0x2b4065812f808a 0xf9450340ad8b9e 0x32e2d785b1028e 0xc540338b2f0095)) (q (w 0x32c3db895b07d2 0x28c1338769111a 0x32e57c80ad075a 0xd6c4bb87810e31) (w 0x12020b8c14702d7 0x15e42d78147085a 0x51e221891d06b6 0x1b0a065c2610195))) (q (q (w 0x16c42bc41878b62 0x6461d480ac831f 0x8442bc84470545 0x24c1da85b1164a) (w 0x154c47f8af11472 0xd6c28e821d05a2 0x13b401786c68327 0x24f41c5846d09d6)) (q (w 0x18642d785b10d86 0x128c221891d0af2 0x173c10e835b0326 0x206c1d288228333) (w 0x6440cc8af8833b 0x2b606580ad0146 0x15601e80551185 0xf9455b89ab0f01)))) (q (q (q (w 0x32e1ad897702e2 0x874065814705a1 0xeb40518af50182 0x15605680551152) (w 0xc45483a90325 0x20aa065c5cf1006 0x1ee20a3c003008a 0x18642d785b10156)) (q (w 0xea41ad85910af2 0x128c22181471152 0x22142e7821d0196 0x15605680550146) (w 0x8b430983ad0a45 0x28e2d387b50f92 0xd4504803700f1 0x87401e88290c22))) (q (q (w 0x203cc5a71042 0x173c03c80450122 0x26a422684fc80f3 0x2b630985228157) (w 0x32e308825f0f9d 0x29447b847b05a1 0xd6c0568591043a 0x2c920a3c5a70752)) (q (w 0x1e8c08185cb0156 0xd6c28e85a707ea 0x3c40c086f08157 0x2f5419f8b11059a) (w 0x67441487b7014a 0xea42e787d71046 0x275c585417186b6 0xe94031804f17aa)))))) (q (q (q (q (q (w 0x28c3d9873b0f9e 0xa440b8825f04ba 0x51c30880ab147e 0x1e41d4835b015a) (w 0xa542d382710b9e 0x184405582e880f3 0xc43c83a9028e 0x173c03c881b008a)) (q (w 0x184c1dd801c80f3 0xc2e788210002 0x20a43088018803b 0x161c4108827007a) (w 0x662d3801d008a 0xb440c983e702d5 0x169c10e88f70886 0x6400ec35b0752))) (q (q (w 0x9cc06080790b9e 0x22c203cc0dd00aa 0x206a051c5fd0bf6 0x93c41440ad85d2) (w 0x5c64aa87b682d7 0x6062e780011041 0x5220b8c25102e1 0x16940a14149875a)) (q (w 0x25c20a1c56f0b46 0x24401b4191870a 0xf444040378c26 0xae4414419390f2) (w 0x1ee048807a8333 0x152048c35b0319 0x25ac59c407b80f6 0x1164335840107fe)))) (q (q (q (w 0x235448182f7055e 0xe9419f89a30d4a 0x217c4508961026a 0xf410388a30ef2) (w 0x2f540c98199009e 0x8fc411418d8146 0x4ac1668b148327 0x1bd40c983a502ce)) (q (w 0x28fc103829b0d4e 0x64c06588288327 0xea40a380ab015a 0x2b605185cf031a) (w 0x2c44065c24f1045 0xea40c989530142 0x64e127881a828f 0x3040b5818d028e))) (q (q (w 0x15403d80a3015a 0x21e203dc0dd00f2 0x254203ec81b00fa 0x289a056c0450b0e) (w 0xc0488055006e 0x184429683ab015a 0x140201bc05500f6 0x51e079880504c6)) (q (w 0x208c01a894b0f6d 0x51c0018045104a 0x2ec42e485c709be 0xd603e85a70c22) (w 0x51e129824f02e1 0x5c641080450301 0x37401a81470181 0xdc03d852d00aa))))) (q (q (q (q (w 0x206416880a4806b 0xdc01a83a9028f 0xd602a85cf00f6 0x11400180910fcd) (w 0xde30983ab0fae 0x97c3d980ab027d 0x1f5c02280010752 0x15401a80370b9e)) (q (w 0x11400083a9028e 0x173c01a80370fae 0x2b4001400180aa 0xd61d58a5b007a) (w 0xf400188371161 0x1f400c803502e2 0x402a80dd02fa 0x2c940a184668033))) (q (q (w 0xea43098b1b07ce 0x5ac0b380ca806b 0xb340c989790146 0xd400e80cf0182) (w 0x3742e780190752 0x66000807900aa 0xe00180450fad 0xc3f3801d038d)) (q (w 0x1542e780010032 0xe03386f68003 0x5ba00cc83b08d5 0x99c573401d8636) (w 0x2e7c02e808e806f 0x17402c88d280ab 0x2eba03cc0ff01f6 0x183c4ac407b8b5e)))) (q (q (q (w 0x11f4168407d84e2 0x10244c486430bda 0x9c403e856f0c1e 0xc8c0e0808880fb) (w 0xd340258031004a 0xc54503870b07da 0x19c02c8aed129e 0x8744ad837f13d6)) (q (w 0x22343b087b70b5a 0x1da42da826715f2 0x394013870a804b 0x1edc03384f3003e) (w 0x99c4468761048e 0x1da42da80c1043a 0x281c12a834f04e2 0x17a4208840f0a32))) (q (q (w 0x1da4138860d0bd6 0x364005811e8097 0x3a440d400b8216 0x2c13f81dd023e) (w 0x1be437986370cd6 0x4d43b3881d0002 0x256c03880730742 0x38c3b485b5111a)) (q (w 0x304138821d048e 0x4d40b682670f6e 0x12c5bf88230796 0x60a005c25500fa) (w 0x2a025c34f041e 0x16b4442400b84c2 0x2e2da800b00e7 0x2c03ec4051059))))))) (q (q (q (q (q (q (w 0x2102005c0010b6a 0x20aa044c5a10b5a 0x5403040918016 0x171c25980a38602) (w 0x17a42e489ef179a 0x171c2598a068157 0x2aa056c607179e 0x9c4000898d0c0e)) (q (w 0x2b431640cb8122 0x2444c686070e36 0x502048c2710002 0x246065809111a2) (w 0x8341a7802712fd 0x6bc038894f018a 0x2b612380e3048a 0x2bbc0d98ab70482))) (q (q (w 0x15c032894f048a 0x244138836708fe 0x15a062c00b0f16 0x31604880c5043a) (w 0x222065c4091395 0x2c04880c5049e 0x2ae10e80aa818b 0x9c4062898d0c0e)) (q (w 0x246048813f0002 0x1f4c40880771085 0x20b412f825d049e 0x400588c704e2) (w 0xe444f4400b8122 0x129428d8489090a 0x92203bc60d0ffa 0xa140554091894a)))) (q (q (q (w 0xa2c29085e88157 0x8c42f640c580e2 0x1ff403b851b0722 0x2dea03bc60d0122) (w 0x7a048c071050e 0x1c2c1a784f3004e 0x27ac4a78aed140e 0x874142876106fe)) (q (w 0x9843b487b700ce 0x22142d68037111a 0x2bbc056803a803f 0x1f4410e828513d6) (w 0xdc2d6801f0f16 0x47a00fc885111a 0xa14012882300a6 0x7c00582611052))) (q (q (w 0x16b45cd4025910a 0x220c4df88b30ae2 0x47c00088c30016 0x9600f8885004a) (w 0x44c686070155 0x137c4064027804a 0x27a01dcaab141e 0x3843f0803b137e)) (q (w 0x2c01380c104a2 0x78c07785c7179e 0x263430385c907c6 0x302012c0250002) (w 0x96013802511a2 0x9e07f807f01f5 0x1eda01dcac90221 0x1b8a029c26304ba))))) (q (q (q (q (w 0x19c06982d7011e 0x9400087f280ff 0x1a84026857e811f 0x81c197829b0986) (w 0x1fc45e808f02d2 0x14409a83a10c0a 0x78c5d888b5118a 0x26342c280b10016)) (q (w 0x204412f87d3080a 0x20b4127884304ba 0x2b72005c001004a 0x16843384025874e) (w 0x1f5413287f0809b 0x181c055843e80ff 0x53a03fc07f0b42 0x173c274804d16e6))) (q (q (w 0x2bfa026c6b10b42 0x181419f83a50d7e 0x27e4f78bb6811f 0x12056c3e1176d) (w 0x18344864005844a 0x40c1f982e081bb 0x38610e806713d6 0x38e028862f0b8d)) (q (w 0x29ea055c5a10155 0x171c2e484e707be 0x1f9c30385a1179e 0x1fe03f811f0016) (w 0x69a074c1070ba9 0x5943ed40ef82d2 0x3b2083c8530ff2 0x1fe2076c5a70b4a)))) (q (q (q (w 0x2dc002410b8002 0x4464db8848800b 0x1be442885f9025a 0x3aa08fc7990786) (w 0xea4592413f8b5e 0x17320a0c45f0556 0x13d40a184690b12 0x16943618a0507e2)) (q (w 0x1c420a3c56d0b46 0x11fc03280b702e6 0x1eea0a7c815005e 0x1eea08fc3f5023e) (w 0x534502882f1196 0x13d412b82690296 0x2a0c2e587f902ee 0x2eb20a5c81514be))) (q (q (w 0x2f0c438414d931a 0x14cc29785cd0bb2 0x167c0a084c3099e 0x131402b83f5029a) (w 0x1d2431888cf1426 0x85c115868b0d22 0x2ec0338799105e 0x114050876d108a)) (q (w 0x1f6c24b88150b06 0x17342d284dc8283 0x5020a6c3f51216 0x214c0bc817b16ce) (w 0x28120a0c02f02b6 0x171c5e683df09c6 0x2c4c3dd41678b92 0x1e640a583f5023e)))))) (q (q (q (q (q (w 0x2c3442881671416 0xbc05087db028e 0x21240a0814f0282 0x215c0be814e823f) (w 0x19c02b4141823e 0x2ec5c2814c828f 0x51c05d414b8b6a 0x5e40bd8b670296)) (q (w 0x20540a0811f005e 0x176c08785d8823f 0x213c1fa87ba821f 0x1ec20a0c0b10152) (w 0x51e00088ab0016 0x8d449080690b99 0x1a641789fd09ee 0x19c00280b90e21))) (q (q (w 0x1dec0f487328297 0x8741428246829b 0x5ae203860a829f 0x5ae0b5876b0b55) (w 0x2452047c135011d 0x16f20b6c20903fa 0x16bc0c3416f8e02 0x215c308806482e3)) (q (w 0x83c1bf4177902a 0x1cac2d784e1039e 0x24220bcc76f140a 0x16c056817907e6) (w 0x52c03380050e22 0x2bcc40a812f08fe 0x2e0c5c2860d0c22 0x2b60bb8b8110ae)))) (q (q (q (w 0x1f6a0bbc4a713c1 0x214c0bec8151686 0x215c017803102ee 0x4be097885a82ef) (w 0x41c42484d71259 0xf2c25387db10a6 0x39c0a741078ff2 0x96c00680bd105e)) (q (w 0x11c423684eb0ada 0xbc0be885302c2 0x2840bb81070062 0xd9c40a812f10ae) (w 0x11fc40a40bd882a 0x16d405e884f0172 0x6e00d8814817b 0x1e6205ec0bd10b2))) (q (q (w 0x1f6a083c7db167e 0x1e64427814f967e 0x212400d847f0172 0x3d4429401b902a) (w 0x215c05e88510036 0x2f607a88568037 0x3d6056810500c9 0x11fc07a80b7138d)) (q (w 0x6c056810500ae 0x41c40a4161902a 0x58442780bd10a6 0x213c0a78814817b) (w 0x2162083c1610f32 0x534417806904b6 0x2fc03b8093012a 0x6c0568815025e))))) (q (q (q (q (w 0x2f442b810710a6 0x41c42984a71366 0x15a00dc0ad10ae 0x2122034c0ad020a) (w 0x2364525401b8036 0x1de022843b091e 0x91a049c0ad0b21 0xa1c04885eb023a)) (q (w 0xa1404f81788123 0x874048804b00b2 0xeac1d4812f0596 0x41402b847f01ea) (w 0x6c05688570ede 0x2bc159404b8126 0x12e02588148123 0x59a04ac49b0fb5))) (q (q (w 0x1b204fc6070b42 0x134486406d89ce 0x29c0bc404d894e 0x10ac1c582f505fe) (w 0x1642488178815f 0xd741af837f0e22 0x2cfc42780af0ade 0x24c25388531092)) (q (w 0x19c00d88570ede 0x163c025401b8f32 0x3d4034847f0036 0x4ba00dc7db020a) (w 0x2052025c3a90756 0x181c097401b8036 0x2b400d40598c26 0x18642e081428037)))) (q (q (q (w 0x1a448e815e80d3 0x2812034c01b0a5a 0x2162049c4f909ca 0xec08c80d70282) (w 0x4340fe82090786 0x21140b48ac101de 0xe942fc876d1096 0x20543cc804f093a)) (q (w 0x18dc34086fd0de2 0x1af435a86b70d2a 0x114405282cd129a 0xd6c42d84730036) (w 0x13c42883a50752 0x11a201dc7991092 0x88410882c30b86 0x33c03486190af2))) (q (q (w 0x214c48e84430946 0xd6c00d852d0076 0xd40af803b8752 0x57a01ac9470fb6) (w 0xd604f80350946 0xf9c309814302cd 0x173c0254035806a 0xa8c15383868097)) (q (w 0xc0400b800d002a 0x27e03687f880d3 0x256459285a90901 0x17a2052c60f0812) (w 0xa22056c5a9172a 0x16c3bb40af8b42 0x1e607380ff00f2 0x281205ec3bf1361)))))))) (q (q (q (q (q (q (q (w 0x242442740bf8b62 0x8ac05081410162 0x159c2c1879902c6 0x80c3cc816314b2) (w 0x295a077c1bb00ca 0x1a040b187990406 0x12640778a410e0a 0x6c077c58309a2)) (q (w 0x41602d818a81eb 0x41e4c389991425 0xe05c80b70005 0x436413825f10a9) (w 0x2152001c0030f9a 0xc405882704ba 0x215412788268007 0x2152001c003107a))) (q (q (w 0x4763d581198016 0x66a001c003114a 0x2292001c003023a 0xfd416241198232) (w 0x209c08687cd0232 0x5aa001c7ab0006 0x4388410d85fe 0xfc1d488fe8233)) (q (w 0x2c3ac403f8086 0x3c01f87210e22 0xdd2003c011000e 0x17fc1e582f900d6) (w 0x3e1588581073e 0xb42008c4a50005 0x110c001403f88e6 0x1ae22480028087)))) (q (q (q (w 0xa08ec473089d 0x11cc292414d890a 0x57e2518002829f 0xa0b0c44b0005) (w 0x247400141678a42 0x5de511800282d7 0x7a20bcca330005 0x24f4001418188e6)) (q (w 0x61e28f80028307 0x1020c5c4830005 0x37c001404188e6 0x6363fe800281bf) (w 0xa062c0c50005 0x11cc08640038076 0x15842b2816e8077 0x125c15884cd001e))) (q (q (w 0x3e1e585ff0afa 0xbf412d86851061 0xa9c15482f105f6 0x1c2c00380010dc6) (w 0xfd405d8904821b 0xa8c00086e3015e 0x1c840868717054e 0x1a6a05dc0070016)) (q (w 0x1c03840398072 0x436003811480e3 0x106208ac0070515 0x1c178416f800e) (w 0x66600382a68327 0x2a320cdc0070eed 0x1c56f419d800e 0x68600381ee833f))))) (q (q (q (q (w 0x182081c0070205 0x1c0624061800e 0x38600380e0818b 0x1e20a8c00702a1) (w 0x19c0754007800e 0x33a03cc0130362 0x68407040cf8752 0x2bc27380cc81c3)) (q (w 0x9a43e440cd884a 0x22d4066880717e2 0x141c12c87c8819b 0x22d42b880cd0182) (w 0x442840cd9166 0x2c3d340cd819a 0x33606688a110a2 0x208a075c4e3126d))) (q (q (w 0xfc06740cd819a 0x5844768078819f 0x19e437e88e482c3 0x6cc27281d08347) (w 0x9c08680fa834b 0x21442f180cc804f 0x5ec040897a819b 0x256c141800900e2)) (q (w 0x85403c8245027e 0x214c2c185a70456 0x1a4c37a81108013 0x6c2fc89f50012) (w 0x1e643dd812d0152 0xfc4395853f0786 0xd4429857f07be 0x4bc066885b0096)))) (q (q (q (w 0x4fc04e8b968013 0x88c388407b80f6 0x47c015807b044a 0xd4004805f039e) (w 0xf7c29f804b0e56 0x4bc42d857f07e2 0xd740258ae28013 0x13dc27d806d07be)) (q (w 0x4bc42d82350012 0x1c03640098ff2 0xfd42da814b0afe 0x1c404280fc8057) (w 0x44c1ca405f81da 0x2f41ca406d822e 0x17c03680fd0136 0x2dc4bf89af03c2))) (q (q (w 0x12c02e8389023e 0x27c477856f14aa 0x1fe401583f510b6 0x12c0ac402b825e) (w 0xac2d280d306ba 0x216c09787f90012 0x214c07a87da8013 0x216c004804b006a)) (q (w 0x1c9c33a4009825e 0x142437d86ff0e92 0x126412d800312de 0x1db409784cd0fb6) (w 0x6c06685f9008a 0x216c00488590b2a 0x4bc06780028013 0xe3ed800910a6)))))) (q (q (q (q (q (w 0x97c202863d0fa5 0xe144b98b7c8013 0x2bec25383f107be 0x684081402b92f2) (w 0x2e4003404b80ce 0x142738b7d0dc6 0x23bc1fa805100ce 0x2e2406087d30b4e)) (q (w 0x93c12f84050012 0x51c000826104ba 0x14404140038006 0xcac23a400591de) (w 0xea40a14007864e 0x212c09a87a08013 0x181c00140519512 0x1ee2e7800280db))) (q (q (w 0x65416e4081882a 0x225443a87e30a76 0x11e421d888f009a 0xc942c8848b000e) (w 0xea444e832b064e 0x105403680450102 0x1adc37688d71132 0x144379866b0de2)) (q (w 0x146000884a800f 0x1ac4075803b00d1 0xf9c30983ad0292 0x223c03b87e28077) (w 0x227449b84c30076 0x33430983e700a2 0x22641958327000e 0x227401f8024800f)))) (q (q (q (w 0x1ec01dc051004b 0x8cc05680a280d3 0x13408483f1045e 0x103c4258605112a) (w 0xea401f839715e2 0x1a444e898d06b6 0x1c2f8803b019a 0x2c3d040079132)) (q (w 0x1e00388871096 0x1aac01dc0511139 0xe941d180cd110e 0x226400388750f42) (w 0x40128886800f 0x963d0884b0016 0x5fa01dc60f0075 0xc941d28495009e))) (q (q (w 0x1fc43a8329064e 0x212c0018603026a 0x1c3d08025019a 0x965b080cc800f) (w 0xa028c3ab0199 0x18c43a40698c1a 0x3343f183291096 0xec03488950f42)) (q (w 0x2254288888e8077 0x62406f806982be 0x18dc3408b71019a 0x2c44388750fc6) (w 0xec00387a11096 0x221c0af89b280db 0x8cc06540778016 0xaac06680a506b6))))) (q (q (q (q (w 0xb7416c839d074a 0x1af403b888f0936 0x2274193832500da 0x221c43a804f0002) (w 0xec003884b0016 0x244a036c7a10fc6 0xc9416e82d9073a 0x122c4d94077864e)) (q (w 0x2c4d9888680f7 0x1fe01d87a11096 0x1a0403f801100d1 0x28403d80770d7a) (w 0x221c43a804f00da 0x1e8401d884b0016 0xa003c0070fc6 0x332001c6090c2a))) (q (q (w 0x184c066403b8c1e 0x1b61d680cc80d3 0x33203bc3e70199 0xfa4066407b827a) (w 0x2061f580cc80ff 0x332041c3e50199 0x101c06640858812 0x27620680cc8137)) (q (w 0x332051c42f0199 0xf6406640a5869a 0x2f61ed80cc815b 0x332065c13b0199) (w 0x10c406640cf886e 0x33621a80cc81a7 0x21da06fc4150c31 0x184402640eb87c2)))) (q (q (q (w 0x1722015c02b009b 0x1c40e40ed80ee 0x33404380d2800f 0x3d61ad8ae2810f) (w 0x3ee28581f90a75 0x4363c9800b0ff1 0x5400b800d0231 0xe32088c46f09ea)) (q (w 0x15bc017800d07e2 0x462017c5a50b46 0xbc4c68015002e 0xbe2d185a50d86) (w 0x44401783f10011 0x16942d1856d0d86 0x4c02f4009931a 0xc53181e10372))) (q (q (w 0x8d42e681d303a2 0x1c42009c5a30b4e 0x5c0048735007a 0x263427a8015001a) (w 0x168c2d28451155a 0xf60038a3a805f 0x11a02fc0070271 0x1c3474047800e)) (q (w 0x1e003816c8223 0x4da089c5f91265 0x17342d180010b4e 0x40048059005e) (w 0x26340008815131a 0x17140c8853e8013 0x2401a858d0b1e 0xbc02c85c6805f))))))) (q (q (q (q (q (q (w 0x4a42e4402f8012 0xbc27180090f76 0x45e40a836700b2 0xbc27b82690ff1) (w 0xd2017c815022e 0xbc42780358752 0x1b40348590805f 0x46630385c6822f)) (q (w 0x4a65098a0310e5 0x3ec50a81250079 0x1614058810714da 0x2447788ab0316) (w 0x130c26884c9117a 0x1c9c16f853d061a 0x19ec46686610d12 0x1f4c16686790cfe))) (q (q (w 0x127419f81291426 0x58c29682690406 0x216a01ec3a5009e 0x97c3e940fb828e) (w 0x216c127884301e6 0x3ec462800306ce 0x16c407380268007 0x201407187c6804f)) (q (w 0x97412f82cb01c7 0x213c00088ab0f0e 0x445587870c0e 0x182407940fb909e) (w 0x1c603d807081e7 0x1ee1fe833501a5 0xa069c0510725 0x2d2001c82d0a5a)))) (q (q (q (w 0x23406386510c9e 0x2d62ff89d8811b 0x1de03680770245 0x12063c1471415) (w 0x1f4c421881101d6 0x97c127803d07fa 0x23142f887b100c6 0x31c4c68a0b0c22)) (q (w 0x3c4046403d905a 0x2dc406c8ab901d2 0x18dc34086f512c2 0x125c397872d0d52) (w 0xe940278207067e 0x15c401e87f280c7 0xff4066403d918e 0x33608a85ea818f))) (q (q (w 0x92075c35f0331 0x67a012c06d06b6 0x441641078062 0x42e0858b88822b) (w 0x422091c3df12e9 0x4a61ef85a506ba 0x26ca097c88d0ff1 0x18f43da40118022)) (q (w 0x4086880504be 0x1fd43fc85b50216 0x43603180b48217 0x4ba09bc15f0305) (w 0x242e4410b8216 0x4be0ad898a8013 0x15bc2d184fd070d 0x284a076c0ed0b9a))))) (q (q (q (q (w 0x1c209cc4d110ce 0x12bc00640718196 0x9144f9819d0366 0x15dc2b7836106c6) (w 0x4ee1428af28197 0x4ec416413d8bd6 0x223209dc8150002 0x20ac13387b701c2)) (q (w 0xf209fc00b1042 0x20ac30388150002 0x45608a8814807b 0xec08a41438c1a) (w 0x1f5c5f2810c828f 0x133424b85f1026a 0xf40a18829001e 0x206c4128795102a))) (q (q (w 0xf0c03d400f828e 0x1d3c2de85350bb2 0x1ee2ca87410e4e 0x1e5400580771041) (w 0x20ac40a8001131a 0x20b203bc03d08a2 0x23a086c001179e 0x20a45f2860500c6)) (q (w 0x1f5c24d800b026a 0x17a41d4851480c7 0x4a20a1ca070a32 0x114408681430752) (w 0x4401f882b0b42 0x205201ec815007a 0xf4086c8210016 0x2094026810c807b)))) (q (q (q (w 0x13401e881a809b 0x68c03a403d9056 0x2b404380cc809b 0x2c3ca40758136) (w 0x2054043c3a91042 0xf601e87948137 0x382056c5b500e5 0xdc3db40cd850a)) (q (w 0x16d426c80c1019a 0x2b440a800b1042 0x63440a804d0216 0x1e543eb804f0c1a) (w 0x37401e88251036 0x1c402440378136 0x31404180a5019e 0x17a404e8a0702ce))) (q (q (w 0x61c410813d00ea 0x12a441280770276 0x206c40a800b0b22 0x1dc2da8073006e) (w 0xf640d8815104a 0x168440982551055 0x209401e80630b5a 0xf640d8815006e)) (q (w 0x1262d685a11109 0xb7c07880210119 0x2dc407480d9160a 0x1a0435b86f512c2) (w 0x1c9c39686a90c6e 0x1814024808f0e5e 0x2c1d2833f026a 0xfc012804f093a)))))) (q (q (q (q (q (w 0x20a42c8803d02be 0x2f943eb800b1042 0x8640d8037102a 0xff40618b570255) (w 0x20a401f8af111fe 0x13c01b800b1042 0x4d440d83a50fae 0x2214138813e804b)) (q (w 0x57c0bb86a512c2 0xe9419f8049004a 0x17c400786070076 0x20a440d849d0042) (w 0xdc40a8be50fae 0x2d2007c815010e 0x3c3ca4021899a 0xf3c55d400f822a))) (q (q (w 0x17e419f8138804b 0xde0b2849b0406 0x5aa01dc1730215 0x1524059403d80a2) (w 0x1e62024c0d50c12 0x145c30387b10002 0x12a026c7990f2a 0x42a025c10b00fe)) (q (w 0x7cc0a740638396 0x1d61f1802680e7 0x42a03bc1750215 0x74c085408389c2) (w 0x23627d810a810f 0x42a02ec05d0215 0x6c4085408f83a2 0x16e02d810a8137)))) (q (q (q (w 0x42a04ec1c30215 0x139c08540a589ca 0x2ce0dd84fe815b 0x42a062c1b30215) (w 0x27ac08540cd838a 0x346068810a819f 0x42a06ac4bb0215 0x6ec032406780ce)) (q (w 0x22e045810a80cb 0x42a06cc11b0215 0x24c08540dd8262 0x386082810a8127) (w 0x42a002c0050215 0x584085407980f2 0x3c60d2810a81d3 0x42a009c0130215))) (q (q (w 0x15408540298052 0x41640f810a80ab 0x3b2065c0cb0215 0x35423540ed8376) (w 0x264419819881ab 0x9c02a40998ae6 0x7ac0f28062804f 0x3405d871280ab)) (q (w 0xe0c06e400d802a 0x2b5c55a401586ba 0x13345a040bb936e 0x14fa085c5ff0af6) (w 0x5c006410d815a 0x180c2ff801a801b 0x1ebc00588a8802f 0xfc44f38060822b))))) (q (q (q (q (w 0x42411782330192 0xd6c1d483970252 0xfc2e7802b0b42 0x38a008c60d0022) (w 0x2c410825704be 0x6c306804d0022 0xa2008c5a10a5a 0x183400880c100a6)) (q (w 0x122014c52d0036 0xa42d080f30016 0x14b400d80110182 0x46296801b003e) (w 0x6c000800300f9 0x1b8a001c0110a5a 0x2e405b882d124a 0x7e2ca88f28023))) (q (q (w 0xa61d2865d01b5 0xae3e980010f75 0x11fc30380ab01f1 0x52015c02b001e) (w 0x97c42d40158ade 0x169c0024049905a 0x44421821d00ea 0xac202882d049e)) (q (w 0x97400588ab105a 0x20b4024885b0f62 0x1c40198054800b 0x2e402d80e1071e) (w 0x19c025810301d6 0x2e02b847f00fe 0x4652a809f0b8d 0x1263948081017a)))) (q (q (q (w 0xaa013c0d9004d 0x8740c7404b87c2 0x14e1f1802a809b 0xaa02ac0a50209) (w 0x21400240618202 0x1d61b0804c80e3 0x1c5a03ec0fb001d 0x9a040c0b9016e)) (q (w 0x1c7c1c64027844a 0x16c161807701e2 0x125c58440858056 0x2da444189b7067e) (w 0x130c04181f71186 0x4d402d808f00c6 0x20c0a889048107 0x1c5c1ad80851176))) (q (q (w 0xf0c0338081004e 0x3141eb802b00fe 0x4541b3825f0a52 0x9e12e805704c2) (w 0x9c03380811211 0x15c130825d022a 0x12013c25f0056 0xf8c05740018002)) (q (w 0x464056808d001a 0x984127825d0112 0x4013825f0056 0x3622280548003) (w 0x242013c0010281 0x88c03c40558746 0x962ff802480cf 0x8201dc03b01a9))))))))) (q (q (q (q (q (q (q (w 0x88c0744021892e 0x2e032800a80f3 0x1ea004c00901d9 0x16b4002407b8be6) (w 0x206142800480ff 0x12041c5eb0009 0x173c06f40058bce 0x226072802a810b)) (q (w 0xaa048c0e70055 0xfcc01540a587ee 0x17602e802a8157 0xaa056c0b70055) (w 0x2e401540af87ea 0x2e607b802a816f 0xaa02dc05b0055 0x3f401540bd81fe))) (q (q (w 0x1642c689cc8057 0x542df85788183 0x21c031815702aa 0x2dc056811f0e22) (w 0x172a00ac0af0e52 0x5406087bf013e 0x205405787290b1a 0x14c0528010802b)) (q (w 0x205400a80590e52 0x5603880d28023 0x1600280730105 0x1c4040807f0105) (w 0x28c01540539796 0x7418b8089032e 0xec045801902a2 0x14403a8093026e)))) (q (q (q (w 0x1940218367007a 0x2054017899100ae 0xf60be885302be 0x33404d80990179) (w 0x6412583b7013a 0xbcc2d88091009a 0x24045cc404d843a 0x2f409080a1122e)) (q (w 0x54418b80890056 0x4dc00c82ab003a 0x134049803b0116 0x6c424839f067e) (w 0x19442c804306ce 0x2054017899100ae 0xf40be885302be 0x287c5a789868033))) (q (q (w 0x7f4104802300be 0x13c5628986803b 0x1d2408740238746 0x19d2011c0230cb2) (w 0x18c43358a13025e 0x196c32f8749119a 0xae1d185950cb2 0x90c03b80890325)) (q (w 0x162c01d808b140a 0x10411b85b10302 0x5f44298367019e 0xe201dc21d0032) (w 0x233402a8bc5028a 0x1d543a685bb0d02 0xec1388a1f168e 0x7401580d70186))))) (q (q (q (q (w 0x9b402b84d90046 0x2c402780650746 0x2f2c3cc85090b2a 0x161402288450eda) (w 0x124c0be8853102a 0x212400d87db0032 0x32a015c5f110b2 0x87404085790b16)) (q (w 0x214c12d882f00fe 0x21440a826b02fa 0xae42c80030056 0x233456d812f0575) (w 0x11a42c783988073 0x108406182ab07fa 0x1ad437780d705be 0x1d404980390cb6))) (q (q (w 0x2c4027825b105e 0xe7c19f826b0f32 0x214c40a80170796 0x6c3ed849302fa) (w 0x216400c803f1092 0xe64284801e8077 0x30c02b805100a6 0x6c32d874d01ae)) (q (w 0x216400c803f008a 0x1f6c02788150162 0x212401d87990746 0x23ec09080c6803f) (w 0x8c03d801d1666 0x11402880530a12 0x13c05884930b0a 0x16e42dd83c30746)))) (q (q (q (w 0x9b412d80570072 0x6c00c876d003e 0x2054058802b10b2 0xec3cc83a30fb6) (w 0x76424817d10a6 0x205412d8053105d 0x6c01d801d0be6 0x5f4429802f10b2)) (q (w 0x5f40178852803b 0x6c2f98014803f 0x6401f801d0ae6 0x742b980148047) (w 0x176200ac019007e 0x30c1fe80d7169e 0x165402883970726 0x8c00a802b8a12))) (q (q (w 0x742b980450036 0x20540588019007e 0x561d187db009e 0x44c0c288f50e45) (w 0x134c2638bc3142e 0xbbc28485951236 0x8e19f83cb0926 0x940ae84c70221)) (q (w 0x29b402a81271326 0x233446d82bb15b6 0x141fe84210dde 0xcfc01481330046) (w 0x1db400a80170796 0x11400d8003108a 0x15b421c80190b0a 0x5f4429801d088a)))))) (q (q (q (q (q (w 0x2054058801f10b2 0x161d187db009e 0x131c46680470575 0x108439e86ef09a6) (w 0x561e580b10b0a 0xfc32d806f01ad 0x11a00bc3a3009e 0xaec56d84c7004a)) (q (w 0xff400b88cd11b6 0x1614422876d002a 0xcfc1e583a30162 0x1c9400380b4802b) (w 0x16dc41f8adb055a 0x542b085970b32 0xf2c19f8029024a 0x124c2c288450eda))) (q (q (w 0x1e1d1804f0162 0x17c4003802b1795 0x2c402783a3000a 0x1f6c40a80450036) (w 0x6401f801d0ae6 0x21243cc801f10b2 0x17408f8012800b 0x15bc52a858d0712)) (q (w 0x130c26885cb0b9a 0x1403e80af0036 0x1ca408685c6800f 0x2634505800500fa) (w 0x214c3ed801b01de 0x1403e8815006a 0x9c09680ba8027 0x26d200ac3c3015e)))) (q (q (q (w 0x242459280a10556 0x15fc41782170752 0x17e419f83a5002a 0x122c2c180130036) (w 0x2054017885302d2 0x1403e8799009e 0x12200bc8490fb6 0x2200bc01700d2)) (q (w 0xdc057806d00d2 0x1ca2004c00304d2 0xf7c1ae8ae30b1a 0x2400b809f011a) (w 0x6c3ed88490f32 0x2054009800500fa 0x4aa00bc02f10a6 0x1bf437884c51786))) (q (q (w 0x2ec32d866307a2 0x2a409685ef1336 0x5a424c85f90b06 0x3aa00cc3a5009e) (w 0x2954571812301ba 0x163402d805d014e 0x76002807d0e52 0x19ec39380070a79)) (q (w 0x7400881f71426 0x1db400480150032 0x17e4002807d108a 0x214c0b484990026) (w 0x6c19f8815005e 0x45c3ed88490f32 0x1e002807d002e 0x2600283a900f9))))) (q (q (q (q (w 0x2e5a008c11d11e1 0x1f438880eb015a 0x92a009c009000a 0x5604d80670122) (w 0x20400a80cf0021 0x194566807f043a 0x96c417800b1322 0x1f6c52586ff0e4e)) (q (w 0x24002807d1092 0x21642668451102a 0x1c42008c01b000e 0x2b40b8819b002a) (w 0x1403e899100ae 0x2fa00bc815000e 0x6611180150b5e 0x1ba200ec04b1245))) (q (q (w 0x342d7806701d6 0x1b0c055838e801b 0x1f400e800d140a 0x444298009000a) (w 0x205403280571322 0x34400c400d800e 0x3405680b70e22 0x1f44c8805700ca)) (q (w 0x214c40a8007000a 0x16bc02b400d8022 0x42a008c007102a 0x8439286fd11b6) (w 0x2124031809503ee 0x3140a88711005a 0x15c0328079044a 0x6c1c085790016)))) (q (q (q (w 0x1c42c800500fa 0x3403588150012 0x2e42982ab0022 0x184031816f0489) (w 0x29c05b80330aee 0x19406282c915c6 0x1403e899100ae 0xbd440a8009000e)) (q (w 0x3d2005c00b0022 0x1403e800b0786 0x2422005c2f50012 0x1403e8179023e) (w 0x54c3884019801a 0x5344788909012e 0x1403e80190966 0x6e006815f00d6))) (q (q (w 0x6c1c08b870af1 0x1ac008800b0586 0x2e006800500fa 0xee4476819b08c5) (w 0x2054161800710b2 0x1f4361800d0086 0x5a008c00b000a 0x4449180190166)) (q (w 0xc16182bd0d86 0x1c004800500fa 0x41c57e40038016 0x46004800500fa) (w 0x54047811f0e7d 0x15c03280130136 0x1c002807d1322 0xc6400888150012))))))) (q (q (q (w 0xe00180a70592 0xc415f89231409 0x24002807d0006 0x264402540038016) (w 0x1f40018317140a 0x2c40a8007000a 0x1e405b80ea8007 0x15bc4c8805700ca)) (q (w 0x2e40da8a048017 0xe1c38880ab0096 0x1f400580b7015a 0xc0068009000a) (w 0x1c40a80571322 0x24002807d138a 0x400740038006 0x6))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h91 h92 h100 h107 h122 h124
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u124 (R u92 (R u91 Z1424 91) 92) 124)
  have u96 := (R u124 (R u92 (R u91 Z1427 91) 92) 124)
  have u84 := (R u124 (R u92 (R u91 Z1429 91) 92) 124)
  have u76 := (R u124 (R u92 (R u91 Z1430 91) 92) 124)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2082006 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4006,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1193,Z2392,Z3279⟩,⟨⟨(R u71 Z363 71),(R Z4110 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u91 Z1590 91),Z2639,Z3515⟩,⟨(R Z704 u94 94),(R u101 (R Z1904 u69 69) 101),Z2804,Z3780⟩,⟨Z918,Z2148,(R u57 Z2954 57),Z3928⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4025 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u121 (R u91 Z1277 91) 121),Z2456,Z3321⟩,⟨⟨Z440,Z4133,Z440,Z440⟩,(R u37 (R u1 Z1677 1) 37),Z2674,Z3615⟩,⟨Z758,(R u101 Z1941 101),Z2850,Z3823⟩,⟨(R Z991 u28 28),Z2236,(R u121 Z3132 121),(R Z3949 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4063,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1493,(R u57 Z2499 57),Z3384⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4160,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,Z1757,Z2748,Z3663⟩,⟨(R (R Z809 u76 76) u96 96),Z2029,Z2891,Z3876⟩,⟨Z1106,Z2325,Z3187,(R Z3968 u100 100)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4086,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u30 Z1513 30),Z2565,Z3437⟩,⟨(R Z623 u5 5),(R u37 Z1873 37),Z2783,Z3733⟩,⟨Z873,(R u121 (R u107 Z2102 107) 121),(R u57 Z2924 57),(R Z3900 u84 84)⟩,⟨(R u71 Z1158 71),Z2362,Z3236,(R (R Z3987 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4011,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1201,(R u107 Z2414 107),Z3292⟩,⟨⟨Z386,Z4115,Z386,Z386⟩,Z1595,(R Z2645 u123 123),Z3540⟩,⟨(R u7 Z716 7),(R u37 Z1908 37),Z2811,Z3786⟩,⟨(R u91 Z958 91),(R Z2166 u122 122),(R u124 Z3095 124),Z3935⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4030 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u30 Z1305 30),Z2461,Z3325⟩,⟨⟨Z452,Z4138,Z452,Z452⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2696 u84 84) u100 100),Z3619⟩,⟨Z769,(R u37 (R u7 Z1973 7) 37),Z2857,Z3829⟩,⟨Z1023,(R u124 (R u107 Z2252 107) 124),(R u121 Z3142 121),(R Z3954 u76 76)⟩⟩,⟨⟨⟨Z158,(R (R Z4067 u96 96) u100 100),Z158,Z158⟩,(R Z1497 u94 94),(R u121 Z2525 121),Z3390⟩,⟨(R u107 (R u91 Z535 91) 107),(R Z1761 u100 100),Z2757,Z3670⟩,⟨(R u65 Z840 65),Z2034,Z2909,Z3880⟩,⟨Z1115,Z2340,(R (R Z3207 u94 94) u122 122),Z3973⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4094,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u30 Z1517 30),(R Z2588 u122 122),Z3479⟩,⟨Z644,(R u37 Z1882 37),Z2790,Z3756⟩,⟨Z879,Z2122,(R u57 Z2928 57),(R Z3904 u90 90)⟩,⟨(R u71 Z1167 71),Z2368,(R Z3259 u123 123),(R Z3992 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4016,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1229 u84 84) u96 96),(R u107 Z2427 107),(R u124 Z3301 124)⟩,⟨⟨Z410,Z4121,Z410,Z410⟩,(R u30 Z1608 30),Z2653,Z3568⟩,⟨(R u71 Z733 71),(R u37 Z1915 37),Z2821,Z3801⟩,⟨Z973,(R u107 Z2201 107),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R (R Z3940 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4052,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u92 (R u91 Z1372 91) 92),Z2482,Z3335⟩,⟨⟨Z456,Z4149,Z456,Z456⟩,Z1726,Z2722,Z3645⟩,⟨Z775,(R u101 (R u71 Z1999 71) 101),Z2869,Z3833⟩,⟨Z1054,(R u37 Z2278 37),(R u121 Z3150 121),(R Z3959 u76 76)⟩⟩,⟨⟨⟨Z163,(R Z4072 u96 96),Z163,Z163⟩,(R u30 Z1502 30),Z2541,Z3424⟩,⟨Z564,(R Z1791 u43 43),Z2766,Z3692⟩,⟨(R u65 Z849 65),Z2057,(R u57 Z2915 57),Z3884⟩,⟨(R Z1127 u94 94),Z2344,Z3225,Z3978⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4100,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1553,(R Z2593 u122 122),Z3501⟩,⟨(R u30 Z664 30),(R u101 Z1890 101),Z2794,Z3760⟩,⟨Z889,Z2132,(R u121 Z2941 121),Z3914⟩,⟨(R u71 Z1174 71),Z2372,Z3264,(R Z3997 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4021 u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 Z1244 57),Z2440,(R Z3314 u96 96)⟩,⟨⟨(R u65 Z422 65),Z4128,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u30 Z1622 30),Z2660,Z3602⟩,⟨(R u71 Z742 71),(R u101 Z1937 101),Z2834,Z3816⟩,⟨Z980,(R (R u107 Z2221 107) u123 123),(R u57 Z3111 57),(R (R Z3945 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4058,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1447,Z2488,Z3351⟩,⟨⟨Z484,Z4154,Z484,Z484⟩,Z1734,(R u101 Z2738 101),Z3656⟩,⟨Z782,Z2023,Z2883,Z3866⟩,⟨(R Z1075 u69 69),(R u101 Z2310 101),(R u30 Z3168 30),Z3964⟩⟩,⟨⟨⟨Z287,(R Z4077 u96 96),Z287,Z287⟩,(R u30 Z1506 30),Z2560,Z3432⟩,⟨(R Z571 u28 28),Z1841,Z2776,Z3710⟩,⟨Z859,(R u57 Z2074 57),(R u57 Z2920 57),(R Z3896 u76 76)⟩,⟨(R u7 Z1146 7),Z2356,Z3232,(R Z3983 u84 84)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z4105 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1568,Z2619,Z3509⟩,⟨(R Z699 u94 94),(R u101 Z1896 101),Z2798,Z3764⟩,⟨(R (R Z912 u84 84) u90 90),Z2140,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3921⟩,⟨Z1186,Z2376,Z3272,(R Z4002 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4007,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1195,(R Z2404 u43 43),Z3280⟩,⟨⟨(R u71 Z366 71),(R Z4112 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u91 Z1591 91),(R Z2641 u123 123),Z3519⟩,⟨Z705,Z1905,Z2806,Z3782⟩,⟨Z921,Z2150,(R u57 Z2955 57),Z3930⟩⟩,⟨⟨⟨Z61,(R Z4027 u90 90),Z61,Z61⟩,(R u121 Z1279 121),Z2457,Z3322⟩,⟨⟨Z443,Z4134,Z443,Z443⟩,(R u101 (R u65 Z1692 65) 101),(R u124 Z2675 124),Z3616⟩,⟨Z764,Z1957,Z2853,Z3826⟩,⟨(R Z992 u28 28),Z2238,(R u121 Z3136 121),(R Z3950 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4064,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1494 u94 94),(R u121 Z2516 121),Z3385⟩,⟨⟨Z493,Z4163,Z493,Z493⟩,Z1758,Z2753,Z3665⟩,⟨Z811,Z2030,Z2906,Z3877⟩,⟨Z1109,Z2329,Z3198,Z3969⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4089,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u30 Z1514 30),Z2566,Z3439⟩,⟨Z628,(R u37 Z1874 37),Z2784,Z3735⟩,⟨Z875,(R u121 (R u107 Z2106 107) 121),(R u57 Z2925 57),Z3901⟩,⟨(R u71 Z1161 71),Z2365,Z3246,(R Z3988 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4012,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1202,(R u107 Z2415 107),Z3293⟩,⟨⟨Z387,Z4118,Z387,Z387⟩,(R u91 Z1597 91),Z2647,Z3563⟩,⟨(R u7 Z722 7),(R u37 Z1910 37),Z2813,Z3789⟩,⟨(R u91 Z961 91),(R Z2167 u122 122),(R u124 (R u92 Z3096 92) 124),Z3936⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4032 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1312 u28 28),Z2463,Z3327⟩,⟨⟨Z453,Z4139,Z453,Z453⟩,Z1712,Z2700,Z3620⟩,⟨Z770,(R u37 (R u7 Z1974 7) 37),Z2858,Z3830⟩,⟨(R Z1044 u5 5),(R u124 (R u107 Z2255 107) 124),(R u121 Z3143 121),(R Z3955 u76 76)⟩⟩,⟨⟨⟨Z159,(R Z4068 u96 96),Z159,Z159⟩,(R Z1498 u94 94),(R u121 Z2529 121),Z3397⟩,⟨(R u107 (R u91 Z538 91) 107),(R Z1762 u100 100),Z2758,Z3689⟩,⟨(R u65 Z843 65),Z2051,Z2910,Z3881⟩,⟨(R Z1123 u94 94),Z2341,(R (R Z3209 u94 94) u122 122),Z3974⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4095,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u30 Z1518 30),(R Z2589 u122 122),Z3486⟩,⟨(R Z647 u69 69),(R u37 Z1885 37),Z2791,Z3757⟩,⟨Z880,Z2126,(R u57 Z2929 57),Z3908⟩,⟨(R u71 Z1169 71),Z2369,(R Z3260 u123 123),(R Z3993 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4018 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1233 u84 84) u96 96),Z2432,(R u124 Z3302 124)⟩,⟨⟨(R u65 Z415 65),Z4123,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u30 Z1609 30),Z2654,Z3569⟩,⟨(R u71 Z736 71),(R u101 Z1932 101),Z2824,Z3803⟩,⟨Z974,(R (R u107 Z2217 107) u123 123),Z3105,(R Z3941 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4053 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u92 (R u91 Z1373 91) 92),Z2483,Z3337⟩,⟨⟨Z460,Z4151,Z460,Z460⟩,Z1727,(R u101 Z2729 101),Z3651⟩,⟨Z776,(R u101 (R u71 Z2000 71) 101),Z2874,Z3835⟩,⟨Z1058,Z2299,Z3155,(R Z3960 u84 84)⟩⟩,⟨⟨⟨Z164,(R Z4073 u96 96),Z164,Z164⟩,(R u30 Z1503 30),Z2548,Z3425⟩,⟨(R Z567 u28 28),(R Z1814 u100 100),Z2767,Z3696⟩,⟨(R u65 Z851 65),(R Z2059 u100 100),(R u57 Z2916 57),Z3885⟩,⟨(R Z1128 u94 94),Z2346,Z3229,Z3979⟩⟩,⟨⟨⟨Z334,Z4102,Z334,Z334⟩,Z1557,Z2594,Z3505⟩,⟨(R u30 Z671 30),(R u101 Z1891 101),Z2795,Z3761⟩,⟨Z897,Z2135,(R u121 Z2942 121),(R Z3915 u100 100)⟩,⟨(R u71 Z1175 71),Z2373,Z3266,(R Z3998 u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4022 u90 90) u100 100),Z35,Z35⟩,(R u57 Z1245 57),Z2442,Z3317⟩,⟨⟨(R u65 Z424 65),Z4129,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1631 u28 28),Z2663,Z3610⟩,⟨(R u71 Z745 71),(R u101 Z1938 101),Z2837,Z3818⟩,⟨Z982,(R (R u107 Z2222 107) u123 123),(R u57 Z3116 57),(R Z3946 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4059,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1487,(R u57 Z2490 57),Z3352⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4156,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,Z1735,(R u101 Z2740 101),Z3658⟩,⟨Z788,Z2025,Z2884,Z3868⟩,⟨Z1076,(R u101 Z2311 101),(R u30 Z3178 30),(R Z3965 u96 96)⟩⟩,⟨⟨⟨Z290,(R Z4078 u96 96),Z290,Z290⟩,(R u30 Z1507 30),Z2562,Z3433⟩,⟨(R Z572 u28 28),Z1842,Z2778,Z3712⟩,⟨Z864,(R u121 (R u107 Z2093 107) 121),(R u57 Z2921 57),Z3897⟩,⟨(R u7 Z1148 7),Z2358,Z3233,(R (R Z3984 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z4107 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1569,Z2623,Z3510⟩,⟨(R Z701 u94 94),(R u101 Z1898 101),Z2799,Z3775⟩,⟨(R (R Z914 u84 84) u90 90),Z2141,(R u57 Z2951 57),Z3922⟩,⟨Z1187,Z2377,Z3273,Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4008,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1199,(R u107 Z2409 107),Z3284⟩,⟨⟨(R u71 Z368 71),(R Z4113 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u91 Z1592 91),(R Z2642 u123 123),Z3524⟩,⟨(R u7 Z710 7),(R u37 Z1906 37),Z2808,Z3783⟩,⟨Z924,Z2154,(R u57 Z2956 57),Z3931⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4028 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 Z1280 121),Z2458,Z3323⟩,⟨⟨Z444,Z4135,Z444,Z444⟩,(R u101 (R u65 Z1698 65) 101),(R u124 Z2678 124),Z3617⟩,⟨Z765,(R u37 (R u7 Z1962 7) 37),Z2855,Z3827⟩,⟨(R Z995 u28 28),Z2241,(R u121 Z3137 121),(R Z3951 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4065 u96 96),Z141,Z141⟩,(R Z1495 u94 94),(R u121 Z2519 121),Z3386⟩,⟨⟨Z494,Z4164,Z494,Z494⟩,(R Z1759 u100 100),Z2754,Z3666⟩,⟨(R u1 Z814 1),Z2031,Z2907,Z3878⟩,⟨Z1112,Z2330,(R Z3205 u122 122),Z3970⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4090,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u30 Z1515 30),Z2567,Z3443⟩,⟨Z631,(R u37 Z1875 37),Z2786,Z3739⟩,⟨Z877,(R u121 Z2109 121),(R u57 Z2926 57),Z3902⟩,⟨(R u71 Z1163 71),Z2366,Z3251,(R Z3989 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4013,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1212,Z2418,(R u124 Z3295 124)⟩,⟨⟨(R u1 Z389 1),Z4119,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u91 Z1598 91),Z2648,Z3564⟩,⟨(R u7 Z723 7),(R u37 Z1911 37),Z2815,Z3792⟩,⟨(R Z966 u84 84),(R Z2168 u122 122),(R u124 (R u92 Z3097 92) 124),Z3938⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4033 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u92 (R u91 Z1369 91) 92),Z2464,Z3328⟩,⟨⟨Z454,Z4147,Z454,Z454⟩,Z1723,(R u37 Z2703 37),Z3632⟩,⟨Z771,(R u101 (R u71 Z1988 71) 101),Z2859,Z3831⟩,⟨(R Z1047 u5 5),(R u124 Z2261 124),(R u121 Z3144 121),(R Z3956 u76 76)⟩⟩,⟨⟨⟨Z160,(R Z4069 u96 96),Z160,Z160⟩,Z1499,(R u121 Z2532 121),Z3410⟩,⟨Z553,Z1765,Z2764,Z3690⟩,⟨(R u65 Z845 65),Z2052,Z2911,Z3882⟩,⟨(R Z1124 u94 94),Z2342,(R (R Z3210 u94 94) u122 122),Z3975⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4096,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u30 Z1519 30),(R Z2591 u122 122),Z3489⟩,⟨(R Z651 u69 69),(R u37 (R Z1888 u5 5) 37),Z2792,Z3758⟩,⟨Z882,Z2128,(R u121 Z2939 121),(R Z3909 u96 96)⟩,⟨(R u71 Z1171 71),Z2370,(R Z3262 u123 123),(R Z3994 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4019 u90 90) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1235,Z2435,Z3304⟩,⟨⟨(R u65 Z418 65),Z4124,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u30 Z1610 30),Z2657,Z3570⟩,⟨(R u71 Z739 71),(R u101 Z1933 101),Z2829,Z3810⟩,⟨Z976,(R (R u107 Z2219 107) u123 123),(R u57 Z3106 57),(R (R Z3942 u76 76) u90 90)⟩⟩,⟨⟨⟨Z87,Z4055,Z87,Z87⟩,(R u92 (R u91 Z1375 91) 92),Z2484,Z3338⟩,⟨⟨Z465,Z4152,Z465,Z465⟩,Z1729,(R u101 Z2734 101),Z3653⟩,⟨Z777,Z2011,Z2880,Z3854⟩,⟨Z1067,(R u101 Z2304 101),Z3158,Z3961⟩⟩,⟨⟨⟨Z247,(R Z4074 u96 96),Z247,Z247⟩,(R u30 Z1504 30),Z2551,Z3427⟩,⟨(R Z569 u28 28),Z1831,Z2770,Z3707⟩,⟨(R u65 Z854 65),Z2064,(R u57 Z2917 57),Z3886⟩,⟨(R u7 Z1137 7),Z2353,Z3230,(R Z3980 u84 84)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4103 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1562,Z2615,Z3506⟩,⟨Z682,(R u101 Z1892 101),Z2796,Z3762⟩,⟨Z909,Z2138,(R u121 Z2943 121),(R Z3916 u100 100)⟩,⟨Z1177,Z2374,Z3267,(R Z3999 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4023 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 (R u91 Z1274 91) 121),Z2444,Z3318⟩,⟨⟨(R u65 Z431 65),Z4130,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u37 (R u1 Z1666 1) 37),Z2666,Z3613⟩,⟨(R u71 Z746 71),(R u101 Z1939 101),Z2841,Z3820⟩,⟨Z986,Z2223,(R u57 Z3117 57),(R Z3947 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4060,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1488,(R u57 Z2493 57),Z3353⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4157,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,Z1755,(R u101 Z2742 101),Z3660⟩,⟨Z799,Z2026,Z2885,Z3874⟩,⟨Z1099,(R u101 Z2316 101),Z3179,Z3966⟩⟩,⟨⟨⟨Z293,(R Z4080 u100 100),Z293,Z293⟩,(R u30 Z1511 30),Z2563,Z3434⟩,⟨Z599,Z1843,Z2780,Z3713⟩,⟨Z866,(R u121 Z2096 121),(R u57 Z2922 57),Z3898⟩,⟨(R u7 Z1149 7),Z2359,Z3234,(R Z3985 u84 84)⟩⟩,⟨⟨⟨Z360,(R Z4108 u100 100),Z360,Z360⟩,(R Z1574 u27 27),Z2626,Z3512⟩,⟨(R Z702 u94 94),(R u101 Z1899 101),Z2802,Z3776⟩,⟨(R (R Z916 u84 84) u90 90),Z2142,(R u57 Z2952 57),Z3925⟩,⟨Z1189,Z2382,Z3274,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4010,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1200,Z2411,(R u124 Z3291 124)⟩,⟨⟨(R u71 Z369 71),Z4114,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1594,(R Z2644 u123 123),Z3528⟩,⟨(R u7 Z713 7),(R u37 Z1907 37),Z2810,Z3784⟩,⟨(R Z943 u27 27),(R Z2164 u122 122),(R u57 Z3010 57),Z3932⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4029 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u30 Z1293 30),Z2460,Z3324⟩,⟨⟨Z450,Z4136,Z450,Z450⟩,(R u101 (R u65 Z1703 65) 101),(R u124 Z2684 124),Z3618⟩,⟨Z768,(R u37 (R u7 Z1971 7) 37),Z2856,Z3828⟩,⟨(R Z996 u28 28),(R u107 Z2250 107),(R u121 Z3138 121),(R Z3953 u76 76)⟩⟩,⟨⟨⟨Z155,(R Z4066 u96 96),Z155,Z155⟩,(R Z1496 u94 94),(R u121 Z2523 121),Z3388⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4167,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,(R Z1760 u100 100),Z2755,Z3668⟩,⟨Z833,Z2033,Z2908,Z3879⟩,⟨Z1114,Z2335,(R (R Z3206 u94 94) u122 122),Z3971⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4092,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u30 Z1516 30),Z2579,Z3469⟩,⟨Z635,(R u37 Z1876 37),Z2788,Z3746⟩,⟨Z878,Z2117,(R u57 Z2927 57),(R Z3903 u90 90)⟩,⟨(R u71 Z1165 71),Z2367,(R Z3258 u123 123),(R Z3990 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4015,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1224,(R u107 Z2420 107),(R u124 Z3296 124)⟩,⟨⟨(R u1 Z401 1),Z4120,(R u1 Z401 1),(R u1 Z401 1)⟩,(R Z1603 u96 96),Z2651,Z3566⟩,⟨(R u7 Z725 7),(R u37 Z1913 37),Z2817,Z3794⟩,⟨Z971,(R Z2169 u122 122),(R u124 (R u92 Z3098 92) 124),(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4050 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u92 (R u91 Z1370 91) 92),Z2471,Z3333⟩,⟨⟨Z455,Z4148,Z455,Z455⟩,Z1724,(R u37 Z2710 37),Z3635⟩,⟨Z774,(R u101 (R u71 Z1997 71) 101),Z2863,Z3832⟩,⟨Z1051,Z2276,(R u121 Z3149 121),(R Z3958 u76 76)⟩⟩,⟨⟨⟨Z161,(R Z4070 u96 96),Z161,Z161⟩,(R u30 Z1501 30),Z2537,Z3413⟩,⟨Z557,(R Z1787 u43 43),Z2765,Z3691⟩,⟨(R u65 Z847 65),Z2053,(R u57 Z2914 57),Z3883⟩,⟨(R Z1126 u94 94),Z2343,Z3211,Z3976⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4099,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u30 Z1524 30),(R Z2592 u122 122),Z3500⟩,⟨Z652,(R u101 Z1889 101),Z2793,Z3759⟩,⟨Z884,Z2130,(R u121 Z2940 121),(R Z3910 u96 96)⟩,⟨(R u71 Z1172 71),Z2371,(R Z3263 u123 123),(R Z3995 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4020 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1242 57),Z2437,(R u124 Z3307 124)⟩,⟨⟨(R u65 Z421 65),Z4125,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u30 Z1620 30),Z2659,Z3601⟩,⟨(R u71 Z740 71),(R u101 Z1936 101),Z2833,Z3811⟩,⟨Z977,(R (R u107 Z2220 107) u123 123),(R u57 Z3110 57),(R Z3944 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4056,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R u91 Z1393 91) u123 123),Z2487,Z3339⟩,⟨⟨Z473,Z4153,Z473,Z473⟩,Z1732,(R u101 Z2736 101),Z3654⟩,⟨Z778,Z2022,Z2881,Z3861⟩,⟨(R Z1072 u69 69),(R u101 Z2307 101),(R u30 Z3167 30),(R Z3962 u90 90)⟩⟩,⟨⟨⟨Z285,(R Z4075 u96 96),Z285,Z285⟩,(R u30 Z1505 30),Z2554,Z3430⟩,⟨(R Z570 u28 28),Z1839,Z2771,Z3708⟩,⟨(R u65 Z856 65),(R u57 Z2070 57),(R u57 Z2919 57),(R Z3895 u76 76)⟩,⟨(R u7 Z1139 7),Z2354,Z3231,(R (R Z3981 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z4104 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1563,Z2616,Z3508⟩,⟨Z685,(R u101 Z1895 101),Z2797,Z3763⟩,⟨(R (R Z911 u84 84) u90 90),Z2139,(R u121 Z2944 121),Z3920⟩,⟨Z1182,Z2375,Z3268,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4024 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 (R u91 Z1276 91) 121),Z2453,Z3319⟩,⟨⟨Z436,Z4131,Z436,Z436⟩,(R u37 (R u1 Z1672 1) 37),(R Z2668 u60 60),Z3614⟩,⟨(R u71 Z751 71),(R u101 Z1940 101),Z2843,Z3821⟩,⟨Z989,Z2234,(R u57 Z3118 57),(R (R Z3948 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4061,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1489,(R u57 Z2497 57),Z3382⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4158,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1756,(R u101 Z2745 101),Z3661⟩,⟨(R (R Z805 u76 76) u96 96),Z2028,Z2887,Z3875⟩,⟨Z1103,(R u101 Z2317 101),Z3186,Z3967⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4085,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u30 Z1512 30),Z2564,Z3436⟩,⟨(R Z620 u5 5),Z1844,Z2781,Z3715⟩,⟨Z868,(R u121 Z2100 121),(R u57 Z2923 57),(R Z3899 u84 84)⟩,⟨Z1151,Z2361,Z3235,(R Z3986 u84 84)⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z4109 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1579 u27 27),Z2630,Z3514⟩,⟨(R Z703 u94 94),(R u101 Z1901 101),Z2803,Z3778⟩,⟨Z917,Z2143,(R u57 Z2953 57),Z3926⟩,⟨Z1191,Z2385,Z3278,(R Z4005 u100 100)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
