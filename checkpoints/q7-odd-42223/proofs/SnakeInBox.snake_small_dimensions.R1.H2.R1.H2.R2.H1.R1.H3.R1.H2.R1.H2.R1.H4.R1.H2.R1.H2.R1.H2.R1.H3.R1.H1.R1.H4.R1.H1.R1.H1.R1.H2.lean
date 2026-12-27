import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s1798905 : Store4 := (node (node (node (node (node (lf 286725) (lf 15906513101) (lf 14020102025499227553884) (lf 286725)) (node (lf 86321931657349) (lf 136903762026649) (lf 3522881) (lf 86321931657349)) (node (lf 88255274378863047984037892) (lf 13134568226422340206628) (lf 3539325) (lf 88255274378863047984037892)) (node (lf 66524279021593) (lf 68726792233005) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 40134925950981) (lf 5839151123) (lf 141304224751841) (lf 40134925950981)) (node (lf 84628054252200188107194376) (lf 68725718605853) (lf 3211601) (lf 84628054252200188107194376)) (node (lf 1384489) (lf 57731273498665) (lf 125355869110316) (lf 1384489)) (node (lf 139100905906333) (lf 1648379043718709294) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 1319049) (lf 122060287959238) (lf 3514795) (lf 1319049)) (node (lf 8117414157133615939732) (lf 139103322218653) (lf 3391845) (lf 8117414157133615939732)) (node (lf 1450033) (lf 66527500509225) (lf 136354743648356) (lf 1450033)) (node (lf 125908377215173) (lf 1007715) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 46730922074131) (lf 48933972287513) (lf 3178789) (lf 46730922074131)) (node (lf 1335331) (lf 106390194929471084095537184) (lf 3359091) (lf 1335331)) (node (lf 11363464596172608782372) (lf 7315742819) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 7969930299079227113608) (lf 1745077) (lf 7969930299079227113608) (lf 7969930299079227113608)))) (node (node (node (lf 10872832132) (lf 1712209) (lf 16980484317) (lf 10872832132)) (node (lf 117108257235077) (lf 136903761928345) (lf 3211591) (lf 117108257235077)) (node (lf 99517413531813) (lf 1062977070777794724) (lf 1245208) (lf 99517413531813)) (node (lf 4094074925) (lf 132507057873069) (lf 4094074925) (lf 4094074925))) (node (node (lf 10268778629) (lf 51132995510293) (lf 141304157634784) (lf 10268778629)) (node (lf 118757994471572) (lf 68725987057741) (lf 3424597) (lf 118757994471572)) (node (lf 89464347826477860678565896) (lf 66527500755017) (lf 126455917625396) (lf 89464347826477860678565896)) (node (lf 11806492700915523780640) (lf 1974385) (lf 11806492700915523780640) (lf 11806492700915523780640))) (node (node (lf 1712289) (lf 1777753) (lf 3227913) (lf 1712289)) (node (lf 2214846487) (lf 9298167940976811344076) (lf 3539301) (lf 2214846487)) (node (lf 3288703017) (lf 136904835915945) (lf 138553901154406) (lf 3288703017)) (node (lf 1630279) (lf 811059) (lf 1630279) (lf 1630279))) (node (node (lf 29138736029701) (lf 66526963769369) (lf 3522857) (lf 29138736029701)) (node (lf 29139809902627) (lf 9445746397716005126304) (lf 3424633) (lf 29139809902627)) (node (lf 11363464596172608667668) (lf 1941613) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 8560262142083443753096) (lf 7986798679) (lf 8560262142083443753096) (lf 8560262142083443753096)))) (node (node (node (lf 4630814725) (lf 1513271052884082760) (lf 70926889590881) (lf 4630814725)) (node (lf 7822230220957683957892) (lf 14967087323) (lf 3408201) (lf 7822230220957683957892)) (node (lf 99517413499013) (lf 13208400238713586335814) (lf 98967321215016) (lf 99517413499013)) (node (lf 8389107741) (lf 132507057823917) (lf 8389107741) (lf 8389107741))) (node (node (lf 11342651529) (lf 12544200348022960848916) (lf 3187075) (lf 11342651529)) (node (lf 1270064574955216914) (lf 68725718491165) (lf 3359063) (lf 1270064574955216914)) (node (lf 15772000427) (lf 62129454227529) (lf 126457259802696) (lf 15772000427)) (node (lf 55531042054213) (lf 111225898279995991730552880) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 1543675923) (lf 48934106603545) (lf 3260687) (lf 1543675923)) (node (lf 2214846489) (lf 53332690001951) (lf 3178861) (lf 2214846489)) (node (lf 11216124826914795126824) (lf 128108474212521) (lf 1966192) (lf 11216124826914795126824)) (node (lf 15436677319) (lf 2040037) (lf 15436677319) (lf 15436677319))) (node (node (lf 46732801187861) (lf 123709622509769) (lf 3391797) (lf 46732801187861)) (node (lf 29140078370853) (lf 7181475939) (lf 3539321) (lf 29140078370853)) (node (lf 3825639449) (lf 68726792478765) (lf 3825639449) (lf 3825639449)) (node (lf 1925339) (lf 13872528070710259417144) (lf 1925339) (lf 1925339)))) (node (node (node (lf 13221666949) (lf 5839167571) (lf 8658067553) (lf 13221666949)) (node (lf 1253401) (lf 53332555817045) (lf 3244363) (lf 1253401)) (node (lf 15503532195) (lf 1908841) (lf 131952670539816) (lf 15503532195)) (node (lf 12684992669) (lf 139104127590573) (lf 12684992669) (lf 12684992669))) (node (node (lf 13758603405) (lf 990910679573102740) (lf 3326211) (lf 13758603405)) (node (lf 1286173) (lf 139103053766813) (lf 3408225) (lf 1286173)) (node (lf 8707709976289488486540) (lf 57731139051561) (lf 138553498501216) (lf 8707709976289488486540)) (node (lf 55531042021381) (lf 1007735) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 10403094675) (lf 53332287332425) (lf 3277079) (lf 10403094675)) (node (lf 10805813401) (lf 15034212570) (lf 3244399) (lf 10805813401)) (node (lf 16174686377) (lf 136904835670185) (lf 16174686377) (lf 16174686377)) (node (lf 99135754527527676485877828) (lf 2072789) (lf 99135754527527676485877828) (lf 99135754527527676485877828))) (node (node (lf 99516071190675) (lf 136903762043033) (lf 3522869) (lf 99516071190675)) (node (lf 55528088969221) (lf 1876069) (lf 3391869) (lf 55528088969221)) (node (lf 66524279119897) (lf 68727060930637) (lf 66524279119897) (lf 66524279119897)) (node (lf 6241755205) (lf 140754200363224) (lf 6241755205) (lf 6241755205))))) (node (node (node (node (lf 141839281831940) (lf 15906480325) (lf 14020102025499227553852) (lf 141839281831940)) (node (lf 99516339658901) (lf 136904298930377) (lf 3547567) (lf 99516339658901)) (node (lf 95119098552483) (lf 13134550210374361710628) (lf 3383707) (lf 95119098552483)) (node (lf 1400987) (lf 110016382146554406048989228) (lf 1400987) (lf 1400987))) (node (node (lf 40134926082057) (lf 1744981) (lf 141304224686305) (lf 40134926082057)) (node (lf 88520954912905) (lf 53332555767885) (lf 3244369) (lf 88520954912905)) (node (lf 26940786647049) (lf 66528037642343) (lf 131952938975276) (lf 26940786647049)) (node (lf 1441222253529727024) (lf 132507192090855) (lf 1441222253529727024) (lf 1441222253529727024))) (node (node (lf 1450121) (lf 14899937495) (lf 3547567) (lf 1450121)) (node (lf 8117414157133615939724) (lf 121510330736797) (lf 3424613) (lf 8117414157133615939724)) (node (lf 3288719405) (lf 132506789404901) (lf 138553766936676) (lf 3288719405)) (node (lf 117111478853765) (lf 1007699) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 29139004465171) (lf 66526426865689) (lf 3408169) (lf 29139004465171)) (node (lf 1351843) (lf 106390194929471083827036192) (lf 3252619) (lf 1351843)) (node (lf 11363464596172608782356) (lf 109412288176133265261609002) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 8560226109437932765320) (lf 1135043460841767092) (lf 8560226109437932765320) (lf 8560226109437932765320)))) (node (node (node (lf 2483101701) (lf 62128917192781) (lf 1153060608667254972) (lf 2483101701)) (node (lf 117110136316053) (lf 9150593986187843240136) (lf 3227975) (lf 117110136316053)) (node (lf 95119098552453) (lf 1892455) (lf 98966515908636) (lf 95119098552453)) (node (lf 4094074909) (lf 130307900350637) (lf 4094074909) (lf 4094074909))) (node (node (lf 11342520453) (lf 12544200349672429731908) (lf 141304157569248) (lf 11342520453)) (node (lf 118757524668552) (lf 68725987057693) (lf 3473749) (lf 118757524668552)) (node (lf 1044931881915941000) (lf 66527500754985) (lf 131953475846196) (lf 1044931881915941000)) (node (lf 1613893) (lf 62129856716849) (lf 1613893) (lf 1613893))) (node (node (lf 1712305) (lf 53332287348821) (lf 3162383) (lf 1712305)) (node (lf 6375596055) (lf 1826911) (lf 3359079) (lf 6375596055)) (node (lf 62125695672361) (lf 128108608430249) (lf 1884262) (lf 62125695672361)) (node (lf 56630687899719) (lf 679987) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 46730922074117) (lf 66526426767385) (lf 3309867) (lf 46730922074117)) (node (lf 55528088969251) (lf 9445746397715736690848) (lf 3449251) (lf 55528088969251)) (node (lf 12148056213) (lf 62129722712165) (lf 12148056213) (lf 12148056213)) (node (lf 181426532859980) (lf 2039929) (lf 181426532859980) (lf 181426532859980)))) (node (node (node (lf 10000343173) (lf 132506252353737) (lf 8658067577) (lf 10000343173)) (node (lf 17044108140563) (lf 14832853147) (lf 3490121) (lf 17044108140563)) (node (lf 125905692565637) (lf 15638257863) (lf 109962437656616) (lf 125905692565637)) (node (lf 68723570810925) (lf 139104396091597) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 13490135177) (lf 12544200349672429617172) (lf 3195139) (lf 13490135177)) (node (lf 10537361555) (lf 139103322218715) (lf 3211615) (lf 10537361555)) (node (lf 128654404575394) (lf 62129454227497) (lf 1638472) (lf 128654404575394)) (node (lf 46734143692805) (lf 8892402629997261095088) (lf 46734143692805) (lf 46734143692805))) (node (node (lf 3422724115) (lf 66526963769431) (lf 3293455) (lf 3422724115)) (node (lf 2214830105) (lf 1576312652513886238) (lf 3244397) (lf 2214830105)) (node (lf 11879686313) (lf 136905372803273) (lf 138555109113976) (lf 11879686313)) (node (lf 15436792007) (lf 2040021) (lf 15436792007) (lf 15436792007))) (node (node (lf 46732801122309) (lf 136904298930391) (lf 3424565) (lf 46732801122309)) (node (lf 55528357437477) (lf 6778806307) (lf 3187075) (lf 55528357437477)) (node (lf 8120639541) (lf 68727060930661) (lf 8120639541) (lf 8120639541)) (node (lf 15705260236) (lf 13872528070710259286072) (lf 15705260236) (lf 15705260236)))) (node (node (node (lf 13221798021) (lf 6107603027) (lf 8658034801) (lf 13221798021)) (node (lf 48930482233365) (lf 68725987057755) (lf 3293515) (lf 48930482233365)) (node (lf 1892521) (lf 62129454243941) (lf 136350717116456) (lf 1892521)) (node (lf 16980091053) (lf 130307497500845) (lf 16980091053) (lf 16980091053))) (node (node (lf 95118293049477) (lf 1761367) (lf 3416479) (lf 95118293049477)) (node (lf 85837127663781805736280084) (lf 123709890928797) (lf 3490145) (lf 85837127663781805736280084)) (node (lf 8707709974640019669132) (lf 66528037642313) (lf 1835104) (lf 8707709974640019669132)) (node (lf 11953868503918762827780) (lf 974947) (lf 11953868503918762827780) (lf 11953868503918762827780))) (node (node (lf 10335977619) (lf 66526963769429) (lf 3522841) (lf 10335977619)) (node (lf 123705863938201) (lf 14967062742) (lf 3285391) (lf 123705863938201)) (node (lf 3557187619) (lf 9150666052579048063144) (lf 3557187619) (lf 3557187619)) (node (lf 99135754527523827993837576) (lf 2072757) (lf 99135754527523827993837576) (lf 99135754527523827993837576))) (node (node (lf 117108257235091) (lf 123709622493385) (lf 3350935) (lf 117108257235091)) (node (lf 29140078338053) (lf 59930430971941) (lf 3416479) (lf 29140078338053)) (node (lf 3825541145) (lf 68727060930605) (lf 3825541145) (lf 3825541145)) (node (lf 7315497029) (lf 8389615723) (lf 7315497029) (lf 7315497029))))) (node (node (node (node (lf 1335429) (lf 15906611405) (lf 14020102025499227422780) (lf 1335429)) (node (lf 117108525703317) (lf 123709622395033) (lf 3178821) (lf 117108525703317)) (node (lf 99517413499043) (lf 13134568224772871192612) (lf 92369177608216) (lf 99517413499043)) (node (lf 12617859226) (lf 110016824881924623630434348) (lf 12617859226) (lf 12617859226))) (node (node (lf 1188989885655097348) (lf 46734814781461) (lf 141303956250849) (lf 1188989885655097348)) (node (lf 87971199090824) (lf 68725987057749) (lf 3375445) (lf 87971199090824)) (node (lf 10920940896786848227364) (lf 62129454243913) (lf 1409068) (lf 10920940896786848227364)) (node (lf 1441222253529727008) (lf 16108085478) (lf 1441222253529727008) (lf 1441222253529727008))) (node (node (lf 1712265) (lf 14497276102) (lf 3178761) (lf 1712265)) (node (lf 8117414155484147122316) (lf 139103053717661) (lf 3457381) (lf 8117414155484147122316)) (node (lf 3288719401) (lf 136905372803303) (lf 1867876) (lf 3288719401)) (node (lf 125907571875973) (lf 1007667) (lf 125907571875973) (lf 125907571875973))) (node (node (lf 46732801122323) (lf 66526963769417) (lf 3424553) (lf 46732801122323)) (node (lf 1400995) (lf 106390194929469984315408416) (lf 3375481) (lf 1400995)) (node (lf 11363446580124630417428) (lf 16040960235) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 8560262138234951729288) (lf 8121147495) (lf 8560262138234951729288) (lf 8560262138234951729288)))) (node (node (node (lf 4630585349) (lf 62128917192777) (lf 2105473) (lf 4630585349)) (node (lf 99516339626117) (lf 9150593986187708924056) (lf 3342663) (lf 99516339626117)) (node (lf 125905692598437) (lf 108203214782563847118798918) (lf 138548935098396) (lf 125905692598437)) (node (lf 8389107765) (lf 139104127639725) (lf 8389107765) (lf 8389107765))) (node (node (lf 92919001325701) (lf 12544200349672429731860) (lf 141303889133792) (lf 92919001325701)) (node (lf 118757994471560) (lf 68725718556749) (lf 3490133) (lf 118757994471560)) (node (lf 1342097980676988962) (lf 57731273269289) (lf 136351522422836) (lf 1342097980676988962)) (node (lf 46734412161093) (lf 62129722499121) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 936845490254872712) (lf 48934106603593) (lf 3211535) (lf 936845490254872712)) (node (lf 1318945) (lf 53332690034775) (lf 3457383) (lf 1318945)) (node (lf 7583703085) (lf 132506789388457) (lf 136355548954736) (lf 7583703085)) (node (lf 179226167279687) (lf 13651140118577370775602) (lf 179226167279687) (lf 179226167279687))) (node (node (lf 46732801155093) (lf 119311441764553) (lf 3244337) (lf 46732801155093)) (node (lf 29140078338083) (lf 9445746396616225063072) (lf 3473785) (lf 29140078338083)) (node (lf 103366241058964) (lf 68727060930667) (lf 103366241058964) (lf 103366241058964)) (node (lf 1794253) (lf 70926621024345) (lf 1794253) (lf 1794253)))) (node (node (node (lf 11074084997) (lf 15101206729) (lf 70926889525345) (lf 11074084997)) (node (lf 1252017190694215698) (lf 14967070875) (lf 3162443) (lf 1252017190694215698)) (node (lf 8412526037914533249156) (lf 16040911047) (lf 125355600674856) (lf 8412526037914533249156)) (node (lf 68723570810909) (lf 139104396091565) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 110512261243017) (lf 121510599237829) (lf 3227907) (lf 110512261243017)) (node (lf 14698127515) (lf 123709890977949) (lf 3277151) (lf 14698127515)) (node (lf 1417261) (lf 66527500738633) (lf 1736788) (lf 1417261)) (node (lf 55530236715013) (lf 9445818464106941382832) (lf 55530236715013) (lf 55530236715013))) (node (node (lf 1812127763) (lf 66526426882121) (lf 3178773) (lf 1812127763)) (node (lf 6509830173) (lf 1576312102422495262) (lf 3309933) (lf 6509830173)) (node (lf 132503030833321) (lf 136905372803241) (lf 2031736) (lf 132503030833321)) (node (lf 1646665) (lf 2039989) (lf 1646665) (lf 1646665))) (node (node (lf 83418980732527781374738436) (lf 123709622509721) (lf 3473717) (lf 83418980732527781374738436)) (node (lf 29139809902597) (lf 7181492323) (lf 3219847) (lf 29139809902597)) (node (lf 31339638497305) (lf 62129722662989) (lf 31339638497305) (lf 31339638497305)) (node (lf 5436448837) (lf 13872496543862660726840) (lf 5436448837) (lf 5436448837)))) (node (node (node (lf 7231862348606289805445) (lf 5704933395) (lf 8658034785) (lf 7231862348606289805445)) (node (lf 84628054252200188107210772) (lf 53332555816989) (lf 3342667) (lf 84628054252200188107210772)) (node (lf 1892515) (lf 66527500755045) (lf 138549740404776) (lf 1892515)) (node (lf 16980091037) (lf 139104127393965) (lf 16980091037) (lf 16980091037))) (node (node (lf 18119770142) (lf 103367511432038939215151174) (lf 3449251) (lf 18119770142)) (node (lf 121506572230805) (lf 139103322218701) (lf 3514795) (lf 121506572230805)) (node (lf 8707709976289488437388) (lf 66528037642281) (lf 126459138850916) (lf 8707709976289488437388)) (node (lf 117111747322053) (lf 974931) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 1220629) (lf 53332287332377) (lf 3195163) (lf 1220629)) (node (lf 15100813469) (lf 1843297) (lf 3457393) (lf 15100813469)) (node (lf 3557187603) (lf 1925227) (lf 3557187603) (lf 3557187603)) (node (lf 99135754527527676485877768) (lf 1876181) (lf 99135754527527676485877768) (lf 99135754527527676485877768))) (node (node (lf 99516339626131) (lf 123709622493337) (lf 3408193) (lf 99516339626131)) (node (lf 55528894341157) (lf 59930162274341) (lf 3441021) (lf 55528894341157)) (node (lf 8120639529) (lf 68726792429645) (lf 8120639529) (lf 8120639529)) (node (lf 7315628109) (lf 8389615707) (lf 7315628109) (lf 7315628109))))) (node (node (node (node (lf 1335443) (lf 8707854109071898083468) (lf 14020102025498287898684) (lf 1335443)) (node (lf 99516071190661) (lf 136904298930329) (lf 3227973) (lf 99516071190661)) (node (lf 125905692565667) (lf 13134568226422339960868) (lf 123155503644696) (lf 125905692565667)) (node (lf 1548349) (lf 139104396091627) (lf 1548349) (lf 1548349))) (node (node (lf 1188989886728839172) (lf 51133264076821) (lf 141304157634800) (lf 1188989886728839172)) (node (lf 972865490711117960) (lf 53332555767837) (lf 3391829) (lf 972865490711117960)) (node (lf 10920940896786378424328) (lf 62129454243881) (lf 125356405981236) (lf 10920940896786378424328)) (node (lf 1441222253261226016) (lf 16040935654) (lf 1441222253261226016) (lf 1441222253261226016))) (node (node (lf 1450145) (lf 14899929286) (lf 3211529) (lf 1450145)) (node (lf 8117414157133615890572) (lf 139103053652125) (lf 3506533) (lf 8117414157133615890572)) (node (lf 7583703087) (lf 132506789404873) (lf 131956831289446) (lf 7583703087)) (node (lf 1026937276964839556) (lf 811091) (lf 1026937276964839556) (lf 1026937276964839556))) (node (node (lf 29139004497941) (lf 53332287234073) (lf 3457321) (lf 29139004497941)) (node (lf 1351717) (lf 9445746397716005191888) (lf 3408249) (lf 1351717)) (node (lf 11363464594523139899412) (lf 130857723322538) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 8560262142083443769480) (lf 8121147479) (lf 8560262142083443769480) (lf 8560262142083443769480)))) (node (node (node (lf 4630683653) (lf 1513262256791060552) (lf 70926889590897) (lf 4630683653)) (node (lf 117108525670533) (lf 6376104027) (lf 3375433) (lf 117108525670533)) (node (lf 125906229469349) (lf 13208400242012188368994) (lf 1277980) (lf 125906229469349)) (node (lf 8389107757) (lf 139104396091621) (lf 8389107757) (lf 8389107757))) (node (node (lf 110511187370117) (lf 12544182333624451366932) (lf 3162371) (lf 110511187370117)) (node (lf 972865490711117960) (lf 68725718556701) (lf 3539285) (lf 972865490711117960)) (node (lf 11611234467) (lf 66528037642341) (lf 1474612) (lf 11611234467)) (node (lf 55530505183301) (lf 111225898279995991999184944) (lf 55530505183301) (lf 55530505183301))) (node (node (lf 1204243) (lf 66526426882133) (lf 3244303) (lf 1204243)) (node (lf 2214846493) (lf 53332690034719) (lf 3359083) (lf 2214846493)) (node (lf 7583703081) (lf 136904835899561) (lf 138554572243056) (lf 7583703081)) (node (lf 127008023060679) (lf 2072825) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 29139004465157) (lf 119311441764505) (lf 3375413) (lf 29139004465157)) (node (lf 55528894275619) (lf 6913040483) (lf 3506553) (lf 55528894275619)) (node (lf 3825639465) (lf 68726792478821) (lf 3825639465) (lf 3825639465)) (node (lf 1925325) (lf 13872528070710259417176) (lf 1925325) (lf 1925325)))) (node (node (node (lf 11074183301) (lf 16174948553) (lf 8658067569) (lf 11074183301)) (node (lf 1252047977422446610) (lf 1810525) (lf 3195211) (lf 1252047977422446610)) (node (lf 1384611) (lf 130857454854342) (lf 126455112319016) (lf 1384611)) (node (lf 12685058205) (lf 132507057627309) (lf 12685058205) (lf 12685058205))) (node (node (lf 11611119757) (lf 14832836821) (lf 3252619) (lf 11611119757)) (node (lf 119857237680274) (lf 121510733455517) (lf 3318163) (lf 119857237680274)) (node (lf 6936768500368374268044) (lf 66527500738601) (lf 1753174) (lf 6936768500368374268044)) (node (lf 55531042086981) (lf 9445818463007429755056) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 3422740499) (lf 66526426882073) (lf 3211543) (lf 3422740499)) (node (lf 6509830169) (lf 123710025195735) (lf 3162479) (lf 6509830169)) (node (lf 16174686381) (lf 132506789159081) (lf 2064508) (lf 16174686381)) (node (lf 48933166948361) (lf 2072805) (lf 48933166948361) (lf 48933166948361))) (node (node (lf 86321931657363) (lf 119311441666201) (lf 3506485) (lf 86321931657363)) (node (lf 55528894308389) (lf 6913024035) (lf 3375485) (lf 55528894308389)) (node (lf 66524279119913) (lf 62129722662957) (lf 66524279119913) (lf 66524279119913)) (node (lf 7315529805) (lf 13872528070709319761976) (lf 7315529805) (lf 7315529805)))) (node (node (node (lf 1122313) (lf 6107619411) (lf 141304224751857) (lf 1122313)) (node (lf 84628054252200188107210760) (lf 68725718605909) (lf 3178833) (lf 84628054252200188107210760)) (node (lf 15436415138) (lf 57731273498697) (lf 1376296) (lf 15436415138)) (node (lf 103915996946589) (lf 62129856929895) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 1319053) (lf 103367511405016791359471638) (lf 3482023) (lf 1319053)) (node (lf 6936696433977169445004) (lf 123709890863261) (lf 3375461) (lf 6936696433977169445004)) (node (lf 7449485359) (lf 62129453998121) (lf 131956697071716) (lf 7449485359)) (node (lf 125907840344261) (lf 974899) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 29138736029715) (lf 66526426865737) (lf 3522845) (lf 29138736029715)) (node (lf 15100813465) (lf 53332690051153) (lf 3482023) (lf 15100813465)) (node (lf 1482805) (lf 7449976939) (lf 1482805) (lf 1482805)) (node (lf 8560262142083443769540) (lf 1876149) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 117108525670547) (lf 119311307448473) (lf 3440961) (lf 117108525670547)) (node (lf 55528894275589) (lf 13134568226422340206660) (lf 3473789) (lf 55528894275589)) (node (lf 8120639513) (lf 68726792429613) (lf 8120639513) (lf 8120639513)) (node (lf 14027432133) (lf 2072701) (lf 14027432133) (lf 14027432133))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb820a6c14d0345 0x4e214ec29d059a 0x11c20c1c1990306 0x156e273855989f6) (w 0x13e42aec4fb09cd 0x158620183f10abf 0x12622b1c43d08e5 0xc0f5843509c6)) (q (w 0x159e27d84a68acb 0x1312240c4430901 0x15ae23a856989be 0x10dc21a456d8602) (w 0x13ac23f44358006 0x15be0d2843789d2 0x15c612d841d07ea 0x13e2265c5030995))) (q (q (w 0x15d623e857389f6 0x13f22bbc4410959 0x5041db45798ac6 0xfd422184f08af7) (w 0x3f40b0457d88f2 0x1322c0c1930aff 0x3c40b0404d806e 0x161615582e08b07)) (q (w 0x11122c3c0370279 0xf4013844b09e6 0xf3627083cc8b13 0x11da270c2af0809) (w 0x110c23c458b8aee 0x163620883f288f3 0x69a2c7c4eb09d1 0x354170417b82f6)))) (q (q (q (w 0x12f425d4591854e 0x113427a84968977 0x130a2c9c03d03d6 0xc8c1f844c389d6) (w 0x16562b384e68647 0x165e13f807b0155 0x11722ccc55908f9 0x10dc0d3445d89ea)) (q (w 0xcbc20d83f10b37 0x167e10c822e8b3b 0x79c0f281ff038d 0x168627d84c083ff) (w 0x117a2d1c55d0981 0x137c255445f8886 0xc7418145a5898a 0x137c27f45a785de))) (q (q (w 0x8c41e1840489ff 0x16ae21b81a88b53 0x13b22d6c1cf0489 0x13141f885af887e) (w 0x16ce0aa812a8b63 0xe541db45b58212 0x156c1f845b782aa 0x16ee14483f88b73)) (q (w 0x16f60aa810d0255 0x169a2dfc58b045d 0x94c1f945c18b62 0x17161ac85ba8b87) (w 0x6122e3c41d07e5 0x96c1f945c9825e 0x17362d583f28b97 0x16a24bc49703d5))))) (q (q (q (q (w 0xf1420245cf8166 0x13f425685a88ba3 0x11cc23b843d0882 0x110627584a8887b) (w 0x101411884a989fa 0x10f40b383c50796 0x3dc2a04167854a 0xd041fb42318a5a)) (q (w 0xc0c2b58160887b 0x14b61e083c5095b 0x9840b183cb045d 0xa5416c456b80da) (w 0x174e27584fc8b53 0xc022eac4f50865 0x12540f545d785de 0xb5c12044318862))) (q (q (w 0x10bc2798454892b 0x100a03ac00300ea 0xa4c05b44558abe 0x64c0b0405980b2) (w 0xa4e28184b0816f 0x582258c06d02d1 0xf0420145d98ab6 0x156c0b145db8602)) (q (w 0x177e13583f68bbb 0xcfe19f820d03b9 0x4ea2f0c26507ed 0xfda2f1c19b0262) (w 0x16b42a545e58bba 0xeda2f4c3e50bcf 0x17741f945eb86ae 0x17b619483f48bbb)))) (q (q (q (w 0x8ba2f7c3e504be 0xf942a545f180da 0x17d60d882328be7 0x17d22cfc1b10b3d) (w 0xf1c11745f584b2 0xa9c2fa45f78606 0x35c04e45f980e2 0x7c09445fb84ba)) (q (w 0x17fe17782fe8bfb 0x17da300c2190455 0x1542260c4a70982 0x12640f546038836) (w 0xc0c2d2822e8933 0x139c1fa83bb077a 0x14ea21dc4c10876 0x13ac23244218842))) (q (q (w 0xfd42ca822c88cb 0xfda260c3e70432 0x107406a85ab8b56 0x10fe21f84668c0b) (w 0xfd2233c5af08cd 0x113401e45af8bb2 0x110e221845a889b 0x116e0b2855b07ed)) (q (w 0x1312303c3730805 0x13fe17f84c589fe 0x1512304c1cb0621 0xf2c116460b81ee) (w 0x11c425381650c1b 0x17fe0d885fe8c1f 0x8b2308c17102d1 0xa0c1fc46138786)))))) (q (q (q (q (q (w 0xa94116461586a6 0xbd417b85648c2f 0xbde01a81e485eb 0xbfa30cc28906b2) (w 0x9340d8822f0b4a 0x1314180461b8432 0x5e403680a08c3b 0x185c25484048c3f)) (q (w 0x188e2b783f28c43 0xcbc1b9845507ed 0x13e42ae83f288ab 0x15760cb816c89f3) (w 0x189607b83330251 0x101224ec49d03d5 0x18342ee46278556 0x139c27d84a700e2))) (q (q (w 0xf3c215462987e6 0x162c116462b87f2 0x59a316c1630b17 0x62c297462f8362) (w 0x16562ca822a8c63 0xa241ac803503d1 0x112627184488c67 0xa243c4e3090d)) (q (w 0x31a31ac4f3085e 0x8f231bc03701b2 0x177210fc21f059a 0xc405246398ba2) (w 0x4da31ec0d90c77 0x1632081c103025e 0x10441df85d10abe 0x11cc2e984048c7f)))) (q (q (q (w 0x10122e9c1630772 0x157c31c464189f2 0xefc2e9463987e6 0xcf41f845d38c72) (w 0xee42024639881e 0x13ac27384fd0b1a 0x160c238847309f6 0x10440c981770c7e)) (q (w 0xb260f882c888e3 0x8aa239c219047d 0x129c31fc4050786 0x139c27584fb09fa) (w 0x13e420344a789d2 0x13ae01a80ac89d3 0x13e6289832b0a61 0x13e41a083290a2d))) (q (q (w 0x144e0bb863889f3 0x14c6116805d0151 0x7ca321c11b0a3d 0xed41db820506ca) (w 0x191e08d85f28c8b 0xc0a324c2190459 0xfca112c3c7044a 0x165610c824f0b2a)) (q (w 0x13205fc037017d 0x98c283404d842e 0x136c228450784b6 0x136e112822a88a3) (w 0x6ac184c3910611 0xef42c581648c97 0x13ec27383f3077e 0x3dc29f44fb8c1e))))) (q (q (q (q (w 0x13ee03684fa8c1f 0x2ba2afc55f0801 0x103c2a8464d806a 0x13ee13184fa8c9f) (w 0x242306c60d02c5 0xcc0264091800a 0xf3628183cc809b 0x1182328c34107e9)) (q (w 0xc080842f09e6 0x194e1e48300885f 0x195619b833d0a7d 0x115a219c4330005) (w 0xf22eac0030baa 0x73c17b445188a2 0x195e0e7831685ef 0x185202cc0bd00b1))) (q (q (w 0xd342de40bd884a 0x16f618e85d6869b 0x187a2f1c38d0bc5 0x103c22a461584c6) (w 0x130612784c088ab 0xf2001c4390005 0x112c01e4439889e 0xf6229803c8897)) (q (w 0xd8a0f5c49b03d5 0x13321b1c503099e 0x137c26e444f89be 0x124e25e849288a7) (w 0x135a234c48308d1 0x13cc225448389e6 0x10ce27a84328897 0x122a24bc4f5092d)))) (q (q (q (w 0x12dc01e448b89c6 0x7ae25b81ea807b 0x17a2001c47b0005 0xe240f9447b84ee) (w 0xdf4080449b8272 0x18d421a84610932 0xac41fd84988203 0x118620384030542)) (q (w 0x17cc25bc11d0011 0x56c0ae8434897b 0x14241358532899b 0x14ec1298536899f) (w 0x1424134853a89af 0x137e03d863a89bb 0x164a271c1990b0d 0xcfa279c14706da))) (q (q (w 0x90a133c02304ce 0x82c2c9433f8596 0x13d603681628417 0x102a281c21d0459) (w 0xe54205458786d2 0xce40d885f68c3f 0x196617783108c77 0x159232dc1b10605)) (q (w 0xc0232ec06500e6 0x11d232fc2ef0642 0x7340b2830d089e 0x17c2227c48b099a) (w 0x11e42bb81650796 0x122e18184c9098e 0x8b2330c59902c1 0xc02331c21b0532))))))) (q (q (q (q (q (q (w 0x5b21b5c36b05e2 0x125a332c08d0222 0xc1e1b58307036e 0x3ac17982250799) (w 0x86c147822c879b 0x344065809c851f 0x199e1eb8544813b 0xcf40a7859b07ed)) (q (w 0x19a61cc853e8b37 0xc02335c0d50349 0x133424c40eb81d6 0x148c1c785208cdb) (w 0x14861ca8668871f 0x125a1cec39d03e5 0xc1e1b5830706ea 0xc321b5c03b0039))) (q (q (w 0x10dc0d14375873e 0x3ae17980ea873f 0x148e292819f0a1d 0x7ae1c181eb09a9) (w 0x159c0dc80f90bed 0x4fc09243838b42 0x32406582e089ab 0x8ac0fa82108193)) (q (w 0x7d606b82a505ca 0x14dc109827105d9 0x1902108c53b0a66 0x110411545f7854a) (w 0xf9c108466989fa 0x17de12d85f68cdf 0x77c1d181bf03e5 0x9c40e78317092a)))) (q (q (q (w 0x17cc29985370426 0x94432441bf87ce 0xa7c3348404862f 0xa0c17646498436) (w 0x8aa334c4250426 0x6c419c82ff078e 0xf3407c80028ce3 0xef410e8225093a)) (q (w 0x8ac1be836f0796 0xce42fa86710c92 0x130c22084f70362 0x964152840509fa) (w 0x13de2bc8160879b 0x19261b980f70806 0x122a339c5b902c5 0x16fc0b2448b81ee))) (q (q (w 0x3dc24583c9078e 0x6ac0f0417582ea 0x15642b3856a83c3 0x4ce07281328917) (w 0xc422b5c0ff02c9 0x7dc2c945bf8996 0x5d603681748ceb 0x5ea2d2c5a50455)) (q (w 0x159c116417b81ae 0xa64151865c8cef 0xa8e07b865e8533 0x8f2186c4cb0619) (w 0x3c4094465d8432 0x19e610682e28cbf 0x1d233dc18f0345 0x157c1f7467d801e))))) (q (q (q (q (w 0x19fe1dd83c10abf 0x12e2340c0510129 0x1b430b44b98cee 0xa9431046778432) (w 0xfec20146218432 0x51c27985930d07 0xdb61b6868289e7 0x1a0e19980f70249)) (q (w 0x1262342c1b102e9 0xf0c2c5468786de 0x1b42e8840509ea 0x11e4220860c8b17) (w 0x1b42c5850109fa 0x192e073864a8b17 0x175e1b980f70bad 0x10cc266805f02c5))) (q (q (w 0xe82344c44d0872 0xf0417f468b89aa 0xb4416685928d1b 0x6c429683cc8d1f) (w 0x12621e6c33901ee 0x101420181fd0536 0x1a461fe840483fb 0x10ca349c0850471)) (q (w 0x191234ac06100d6 0x10c33482eb0522 0x109410981e70082 0xa9417040438506) (w 0xb4a148c0d704ba 0xdc420142d38966 0xcac1f842eb87f6 0x1a34201437187ca)))) (q (q (q (w 0xe8e1d186568967 0x10d20a8c0fd02a1 0x3dc0a8464581de 0x5841e4830282a3) (w 0x19a603181628caf 0xfc22dbc4230b6d 0xf2419b80f70bb2 0x4fc18745d98776)) (q (w 0x1a6620e85c28d2f 0x163c0b183bf07e5 0x1a6e23e847f0ab2 0x107412d82a70c51) (w 0xc02314c18b02e6 0x12140dd469d8b46 0x119c1fa44858c6a 0xf142014467824a))) (q (q (w 0x1a7e07e837f016e 0x100c15082b10d0d 0xf140ad85d1086a 0x5a40b0806300de) (w 0xa843484687832a 0x1a8613782448d23 0xefc1e4869d07e9 0x8bc1e382fe8d47)) (q (w 0xfec1b784028d4b 0x184e30984008d4f 0x1aa60a7816f0345 0x17e429746ab831a) (w 0x17e62a285330a6a 0x1a12356c1710349 0x1412130c2610672 0x1012282c16f02e2)))))) (q (q (q (q (q (w 0x4c0564685854a 0x9fc11c40138152 0xeac1b146af810a 0xd4095420b8416) (w 0xe9a1d5c35906c7 0x67c0b6436586ca 0x1ace0b8852e8d63 0xc0225cc4b905c1)) (q (w 0x155a35ac2ef0636 0x80c0e346b7879e 0x35415384b88d73 0x159c2b9863e8973) (w 0x6142d482468c7f 0x6bc0da85648d77 0xc7c17786088d7b 0x66405980c48d7f))) (q (q (w 0x1b0e2b984068d83 0x8ba32cc31f0cb1 0x6342c546c58362 0x1b1e12e8419054a) (w 0xc0a105c3ad0415 0x101a0dac1b501fe 0x10941fc43ad8af2 0xc940ec46c986aa)) (q (w 0xd4055420d841a 0x4c60988184864b 0x2aa365c35507f1 0x76c117801f00ba) (w 0xc0c26384930aee 0x864177831f0362 0xdd2366c24d0396 0xdd6246849d039a)))) (q (q (q (w 0xdd2072c0e5023d 0xe10d821d0006 0x6341bac6670aad 0xec0598008891b) (w 0x12760cc80c70182 0xe721c7c521071d 0xd1c1d1438d871a 0x148618f85fe8747)) (q (w 0x19da021c3530085 0xf9c34c45ff84ba 0xa4620c82908cef 0x17da34cc2770b59) (w 0x5f42cd45f78822 0x175e19385d68b37 0x16b2310c24b0c41 0x10640fa46cf84e2))) (q (q (w 0x16561f3859483eb 0x7d22cdc41b0b35 0x105c27941f584ba 0x864125862c84bb) (w 0x17f2279c2a700e2 0x6ac1db81e90282 0x15a4151830306d2 0xc8417780f7087e)) (q (w 0x3d407484348547 0x17860be85e08bfb 0x25a316c41307e1 0x40204bc45108b2) (w 0x15cc309410181ee 0xec09e46138ace 0x1b4e1c3840a8da3 0x1a9236ac0b50185))))) (q (q (q (q (w 0x157a36bc1b104be 0xfba2afc2a504b6 0xeec31c46d9863a 0xcf4261858f0602) (w 0x18603085028db7 0x592035c06b0705 0x2d42e443838d46 0x1bc26645c98332)) (q (w 0x15cc2e8816280df 0x7bc16446dd8ab2 0x30401f80c48593 0x146418d8516807f) (w 0xccc2a340c18a2a 0xc9c29f46df8642 0x30606086df0a7a 0x126a193c39b03e5))) (q (q (w 0xc9a1cdc139072e 0x38c09d43278716 0x17240ab839a8717 0xe6e0978199006e) (w 0x11f42d085d70a89 0xc9c09d449b8d56 0x126c2974107820e 0x1aac36d847e864f)) (q (w 0xc9c29e852902de 0x18b42d185bc8baf 0x14ac29f854702de 0x155c2f9864f0bae) (w 0x14fe060851f0aaa 0xdcc2a945d787b2 0x81a2a0c5410a9a 0xe941b381f30586)))) (q (q (q (w 0x139c2d083030356 0x5f420d837105de 0x3041b9851d0a92 0x15041b481390096) (w 0x4bc01b81070736 0x81e1e981990b92 0xdc4161c4370d51 0x5bc2a4c18d081e)) (q (w 0x149c2a185150a7a 0xf841cd8541040e 0x17240978037020e 0xdc2103c3d30332) (w 0x5bc0c68413073e 0x14642a7852b0a8e 0x4e40a08541040e 0x41c1e985d706d2))) (q (q (w 0xf641cd85c9025e 0x81e1f080370332 0xe7e28c860f0a55 0x3dc2a185490a79) (w 0x18b228ac52f02ee 0xf940b981a3086e 0x147428b840f031a 0x146a28bc5150a22)) (q (w 0x5041cf85170462 0x30410380e7026e 0x1724097810707a6 0xdc0cc83d90736) (w 0x54c081420787c2 0xdc0cc82070207 0xe6e2d185a6840f 0x176a103c11d040d)))))))) (q (q (q (q (q (q (q (w 0x1aa423e85a10ae6 0x145e0c68333082e 0x1a021c6c38d0aad 0x18d422245198baa) (w 0x14761e785548a37 0x66409780370715 0x176a1c5c5c9071a 0x11d42b1856909fa)) (q (w 0x139c02e8612871b 0x96c16483f7018e 0xb261ff82dd054a 0x8c629f85150461) (w 0x14d42a585210a65 0xba417682db04e2 0x14d4164853a85b7 0xb2416d85448593))) (q (q (w 0x12f431684e70b42 0x105c002800702fa 0x109c0b680590aaa 0x41409b80470096) (w 0x6640c283ff0b92 0xe240608369025e 0xffc10381070462 0xdc09781030716)) (q (w 0x7cc1c483690332 0x14a2002c11d0b92 0x105c193853d0a2e 0x14f407b85288097) (w 0xf540258059864e 0x4bc083811d000a 0x17241b48199006e 0x5b2002c38b082e)))) (q (q (q (w 0x1428f42318106 0x15440cc80370206 0x162e481f30712 0xd9c0ab811d0749) (w 0xdc0f980050272 0x160cc85c9025e 0x126c02583730a79 0xba620b85508593)) (q (w 0x12e28f804b0aa1 0xe7c20b80590a3d 0xdcc164852680b3 0x147c02582e90aa2) (w 0xa94309404b80b2 0x17404185070a76 0x3342d080c705b6 0x17cc316859d09ce))) (q (q (w 0x151429a855502fa 0x105c2a640598aa2 0x80421380590c9e 0x50428f8369040a) (w 0x41409b813b07aa 0x172408380c10096 0x141c583ff040e 0x66401b812f0206)) (q (w 0x55c1cb81388097 0x4bc01b80050096 0x12e08e80058332 0x68a02cc29705cd) (w 0x16c42de40c182fe 0x4240b64103863a 0x4be08586d0820f 0x100209bc18b0cd5))))) (q (q (q (q (w 0x6c41b9822b0952 0x4ee2fe84988273 0xe0a037c06f02d1 0xac4203420181ee) (w 0x53c0d1420586f2 0xac61bc8406840f 0x532164c1cb0479 0x6c42f8414d8312)) (q (w 0xefc0c6864885b7 0x19840d442e78772 0x84c0ef41a9877e 0x7240ed4327868e) (w 0xdcc2b6816486cf 0xeec1df80f70666 0xe262b482fe86f3 0xe2e03681710bf5))) (q (q (w 0x14321cbc18d0aad 0x90a1cfc18b031a 0x15b40b043a58b52 0xee420c8626884f) (w 0xefc20b86488937 0x10640d244a98772 0x108621085568a0f 0x152a286c3e90a6d)) (q (w 0x14dc1f485158236 0x1486286854a8a2f 0x149e29d82c10a1d 0x14ec2a582730a19) (w 0x151413085348a1b 0xd6428f45298a3e 0x2f429d452b8a66 0x14cc1bc85510d8e)))) (q (q (q (w 0x151429a852900da 0xf441e785570a3e 0x17fc29d453d87a6 0x154423b80bd0aee) (w 0x1b4299837902ca 0x151429a852901ee 0xefc2ab85370a3e 0xde61e983d1079e)) (q (w 0x15e41dc84170c0d 0x46c1bc453f89ea 0xde404c850486f3 0x1b3c29d43798236) (w 0x14d429486c70a66 0x14a429945418aae 0xf441e785408a53 0x264282837907a6))) (q (q (w 0xe5c29f855086f3 0xefc2ab85450a6a 0x14161e983d1079e 0x14ea1bcc11b06f1) (w 0x14d428286c70d92 0x14f41e983cf0aae 0x14d4363850c8a0b 0x1adc282837907a6)) (q (w 0x14da1bcc15f0d66 0xde42aa83e70bd2 0xc4c18a83b48a0b 0x16ac2a882090282) (w 0x10a41cb826703ba 0x14d412283d90392 0x13bc22184930c2a 0xd042f0802309e2)))))) (q (q (q (q (q (w 0x14dc2f985050a66 0x107404c84dd07ce 0x14ec06b83790aaa 0x3dc19b845a83bb) (w 0x155c3338267877e 0x9b429a806d0d8e 0x155420e83e70a6e 0xe5c356431386f2)) (q (w 0x1784278848107b2 0xc4c299828d0682 0x137420e80d703ba 0xde42aa80990a76) (w 0x6f60de81f283bb 0x9c40e783a3064e 0xc4e1ee8544851b 0x104c14685510c92))) (q (q (w 0xefc1ec8557072e 0x73c13884950772 0x15541f385370be6 0x12342f2428d86f2) (w 0xefc20d833d04ce 0xde42aa826300da 0x151419b8174862b 0x154419383d70356)) (q (w 0x9c42f981cf062a 0x155413183e70a6e 0x6fc2a8417586f2 0x99c18c833d0a8a) (w 0x155c1cb84130bca 0x14d4036826302ea 0x15541df81d5051a 0xf74305417586f2)))) (q (q (q (w 0x10f4278847902c2 0xf642ab83970826 0x155404c84cf077e 0x7740ba853306f2) (w 0xe5c20985e4851b 0x14a403683d70aae 0x14cc1a0828d0a6a 0x147c0ee8175099e)) (q (w 0x2641bc83bf0aaa 0x53c19e85aa82eb 0xa361c6816083bb 0xde418ac6470aa9) (w 0x17cc2aa417582ea 0x5d60b88174864f 0x74412243798a12 0x2141628636871b))) (q (q (w 0x62c0c4850f0a4a 0x3642874429830e 0x116e1e88544887b 0xa9407b84f70809) (w 0x151429a816f0832 0xf4428f853b0aae 0xe5c1e983b9077e 0x12a422d44dd879e)) (q (w 0x147c210855102de 0x10941e782dd072e 0x914290442189ba 0xa1c05e834503a2) (w 0x15440b784a889ef 0xe5c28f85570a8a 0x10841fc84f707a2 0x13741e78379050e))))) (q (q (q (q (w 0xeec19c865a8843 0x108621085548953 0xd261a4835903a1 0x18cc00d86b90765) (w 0x7c410b83ab074e 0x46c0e882d902b2 0xd241e9862b0486 0xde413c83d1048a)) (q (w 0x37c27543a78a2e 0x145c08d824503a2 0x15541d38379050e 0x3540d443798842) (w 0x96411541a98316 0x2ba1d3c3bd0362 0xa405743b381b2 0xeec1df84ac8843))) (q (q (w 0x55c06c804c895b 0xee420c8684809b 0xdae040836a89bb 0x100a275c0f70951) (w 0x6b424c44f78c3a 0x7c31245058bfa 0x13c402e8469014e 0x5d428483f704ce)) (q (w 0x14d2286c379067a 0x13742ab451787b2 0x13ac2a244dd872e 0x14861ee853489d7) (w 0x58c20283f7044e 0x11fc2ac85730b1e 0xe5c2ab86a908fa 0xee41df833d07ae)))) (q (q (q (w 0x190c1bc841b02e6 0x97c23d8532844f 0x14342ab83d90a6a 0xf9c29b814f05ce) (w 0x106c0b981750a12 0x89c32183790a8a 0xa5c0d08586844f 0x6c41d3850f05fe)) (q (w 0x14941eb85450bf2 0x16842b9814d09ba 0x13c427384810ace 0x10b429d833b07ee) (w 0x9dc13a85350a66 0x106c113824904de 0xfac0af83bb0752 0xf9c29b81750a12))) (q (q (w 0x1782113c37902e6 0x192c11542e78682 0x11e4220852502c2 0xa9428084fd08e2) (w 0xf7429a825b09ba 0xef41df83970aae 0xd0c1eb837902e6 0x7c11483668677)) (q (w 0x124c0538405048a 0x139c277805d0ae6 0xefc12f83f70bca 0x14241f385370772) (w 0x104c290837902ea 0xd041eb83970aae 0x147c19d853b037e 0x15440b983430236))))))) (q (q (q (q (q (q (w 0x14920dfc379044e 0x6242998229809a 0x168428781610952 0x13c4273807108f2) (w 0x14d412d83f704ce 0x5d428483bf07b2 0x3dc19b841d02e6 0x14ca133c3790a8a)) (q (w 0x14d428782970d5e 0x137424d84050bc2 0x158c2ac84fd09ce 0x155c25681610356) (w 0xcdc07b8267072e 0x5d428483b9077e 0xde420e854502e6 0x7ca133c53b0c86))) (q (q (w 0x19bc1d182bd0566 0xb741f385370a66 0x47424e43438846 0x17428785270a4a) (w 0x12b421d818b0312 0x14d41a1825f0362 0x99c16e817307b2 0x3dc19b82270aa2)) (q (w 0x89e1bc81bf0a8a 0x1a6429981d7024d 0x156421f84e707ee 0x12b40b0841308ea) (w 0x3dc11383970aae 0x5d428483bf066e 0x15140b983e70a6e 0x13aa0dfc379037e)))) (q (q (q (w 0x16842b984dd07ae 0xd0420e83f709ce 0x9d429a85330a76 0x6fc124826f04ee) (w 0x14240b9811b0a3e 0xde41f3853702ea 0x75e1eb8396837f 0x10740bb825b03ba)) (q (w 0xcec2a8852106f2 0x77629d81bf019a 0x15440a781a90879 0x7742a2826701ee) (w 0x5d4284853b083a 0x37c1bc8177037e 0x190c0df81750a12 0x6a604083b282eb))) (q (q (w 0x6fe1a082c30bc1 0x776209841d0a71 0xe61638039018d 0x17ca113c0710971) (w 0x14bc0bac37902ea 0xcee1d2805a84cf 0x41608281110011 0x39c09481490a4a)) (q (w 0xd9e0c581688687 0x13321bcc2790aa9 0xf3422d40218042 0xf3c2ab83970832) (w 0x147c299853502de 0xa04144852f0a76 0x15521d2c11b0aaa 0xe961d283a787aa))))) (q (q (q (q (w 0x16842b384db0be9 0xbcc14c43bb8362 0xc0c1dd863b05e2 0x6c42d0856701ee) (w 0x6b40df81ea8533 0x101c1fd83fd08e2 0x155c2fb82a50c7e 0xa642a283d7072e)) (q (w 0xd041f984e70ae6 0x14bc28f853302e6 0x6fe1d2841d0492 0xbce0b9817d0a21) (w 0xfda1dfc1bf0a2d 0x21431b442d886e 0x11060a481a2887b 0xe5c11b843d0a4a))) (q (q (w 0xfcc27884810a6a 0x147c1d2841d0492 0xefc0df83a505e6 0x8424c41bf8a5e) (w 0x160c094829b0552 0x11c4175814901e2 0x14cc2ab85250682 0x11e423485730a3e)) (q (w 0x9241f984f109ce 0x14bc0cc8187083a 0xe9417983bf037e 0x6fe0a484668043) (w 0x143a037c06f02c1 0xfcc27884810cd6 0x107411bc249073e 0xbcc01083bf0a5e)))) (q (q (q (w 0x53c2334021874a 0x151432a855101ee 0x147c29283d7009a 0xbcc12480210312) (w 0x15c2ee429b874a 0x154202bc681012a 0x1104292804d0d52 0x8414d851f083a)) (q (w 0x9241f984f10902 0xa6e1d2841d05e6 0x1940fd813b02c1 0x174420383fb07fa) (w 0xa942fb85d3094e 0xe5c28f85570a6a 0x11e4010827f0536 0xfcc273857309e2))) (q (q (w 0xe9420e82f30492 0x143c31485348537 0x8413f83a50536 0x17f403740218a5e) (w 0x33e067843880df 0x1d2010c0210a75 0x17740b080f501d2 0x13c423c83cb0442)) (q (w 0x82074c17707e6 0x20400440218236 0x6fe0df85248443 0x6fa14dc3e10515) (w 0x242a28111066e 0x5b42e783df01ce 0x5f40418249032e 0x4741d280210a3e)))))) (q (q (q (q (q (w 0x6fe0c3816c8223 0x644154c3db0aad 0xd041dfc571073f 0x14d4299817d01aa) (w 0x9dc29d851f0a1e 0x44401083a504de 0x5141fd8674887b 0x101420382e505a2)) (q (w 0x64415585850b9a 0x12ec14e83db0aae 0x92427384ef0ae6 0x143c06a817d083a) (w 0x147c29b817d0cee 0x10f40888021074a 0x1102010c11b0a76 0x2cc05f41118312))) (q (q (w 0x2140d08636817f 0xa64333429d858a 0x9bc13b85350a66 0x147c010854b0656) (w 0x92429783f309ce 0x4421d2c41d05e6 0x1a0c2a2443d883a 0x1342a883d7029e)) (q (w 0x1204234843d0a4a 0x110620e83f309e2 0xa2a163c2c703e5 0x14941f5829d0882) (w 0xfcc2788481087a 0xe9428f841d0492 0x143a14ec2f30a5e 0x120414e8137826e)))) (q (q (q (w 0x107429783f309e2 0xa7629d82f30492 0x129c03285050b5d 0x1b741e283fb07fa) (w 0x155c29985f7054a 0x9241f984e7072e 0x13e414e81dd05e6 0x9bc29a802104ee)) (q (w 0x16bc0fd813a874b 0xff42ca840700ca 0x1b7419583c507f6 0x152c29b85f7054a) (w 0x139c2b983970aae 0x68a09dc24907e6 0x11642288441828a 0x8f411f82d100ae))) (q (q (w 0x3a413f85330396 0xe5c2a585370a6a 0x8404c83a50276 0x120427282930172) (w 0xbcc12483f309e2 0x14bc28f829d03ba 0x14bc179823680af 0x14ec14e81dd00ae)) (q (w 0x15642b3860c80af 0x11fc232812481d3 0x77602b851c8277 0x524078813b0221) (w 0x55c09e413b82de 0x1408f413d8722 0x13cc1e28620846f 0x8dc292423f80e2))))) (q (q (q (q (w 0x8fc287851f0276 0x14dc2998535065a 0xa24140816f0832 0xe5c2ab854b04f2) (w 0x840ee85550a3e 0x15e29d852f00ae 0x9dc0e880e50d75 0x6c42d2830281cb)) (q (w 0x524291413b85de 0x61c2b881a301aa 0x13c4240805701ca 0x1074124817d07ee) (w 0x152c28f832b0a76 0x173c08240e58042 0x61c0c7816d0a4a 0x941a141058aae))) (q (q (w 0x65c2e7844502da 0xfec1fe81fb0862 0x2640828405080e 0x139c2b984f108d2) (w 0x1074124817d07ee 0x152c28f832b0a76 0x6442b841058aae 0x3c082850f01aa)) (q (w 0xa9430b859500ba 0x8640ea83db0aae 0x88c07285370516 0xfdc273856700ae) (w 0x14ec20e824902fa 0x152c28f85550656 0xf8429a40e58042 0xf5402b80e5020b)))) (q (q (q (w 0x45c004405780ae 0x1dc0cbc08101cb 0x5cc34d81a283bb 0xa2e042863c846f) (w 0x18f214ec0810c79 0x36405242f38106 0x77431e43438106 0x10c631483a58a1e)) (q (w 0x116629d85550a5e 0x143c2c882cb048d 0x13bc25d845905e6 0x14cc20e832907de) (w 0x9dc2aa853503a2 0x14ec124827904de 0x10c402b42f38a96 0xc42218c53b0aaa))) (q (q (w 0xa2c29a42f585ea 0xfcc2788481026e 0x924218841d02e6 0xa2e29d855500ae) (w 0x151427383730d85 0xd5c1a883ef0aa2 0x1b642a244318632 0x4ac0d5810f094e)) (q (w 0x155c0c8843103c6 0x924023804907b6 0xd0c28782a703a6 0xa6c13f8535006a) (w 0x155420e828b0a5e 0x15c010854b05e6 0xa6c01a80a50a76 0xa2c297802105e6))))))))) (q (q (q (q (q (q (q (q (w 0x21c072410f80ae 0x14bc087807903c7 0x2c2087c0570516 0x15404a845708ba) (w 0xa4c22f84730176 0xb3416884a5095e 0x1c41538227045a 0x15610c80d50316)) (q (w 0x15142a881b10419 0x1ada04ac34f06aa 0x1541d240b18832 0xa0429a82490132) (w 0x2c414485330396 0x2ee1ea852e80ab 0xbcc29b810f00aa 0x8402b853b0a96))) (q (q (w 0x15601983b28043 0x7ec2424057871a 0x83602080a8821f 0x52432f42278156) (w 0x1bc0ae86688503 0x1e4043800880df 0xa26113811d010f 0x36408f80070121)) (q (w 0x9140e88033015a 0xf042134007844e 0x65c1134091878a 0x79c02480ac823f) (w 0x47a0cbc03506a2 0x2b208fc22700ee 0x224004428b81b2 0xcfc170429b8b2e)))) (q (q (q (w 0x7b400d81c6859b 0x12416c812b0c66 0xd240e88243008e 0x7b61e88245015a) (w 0x16ca168c01903fd 0x14428c42f386aa 0x11cc11e822f0196 0x123c24882930ace)) (q (w 0x1b340ed80ef01fe 0x26410c824d0362 0x2aa028c1cb063e 0x44c1b5433f80f2) (w 0x1dc19d41c5838a 0x165416f81d88677 0x12342ee434384b6 0x6cc17a815d00ca))) (q (q (w 0x87c11e8343035a 0x132c14981cb0532 0x13bc24984e709ca 0x96c0be83f30656) (w 0x143a0d6c219083a 0xdd20d9c629000a 0x8240f0421f854a 0x33410f82e50456)) (q (w 0x7140048077014e 0x12ec273856705f2 0xd6a0f0c52509de 0x169c0d581e5009a) (w 0x6cc0f0854501ee 0x18a428784e70b42 0x13c4240843d0a4a 0x107412d817d07e6))))) (q (q (q (q (w 0x6b4299821903a6 0x155428f854b0a6e 0x20400280088367 0x14ca002c2270676) (w 0x14dc0d981ad0066 0x18a42878021000a 0x12042a5843d0a4a 0x96c0be83f309e2)) (q (w 0x155428f853b083a 0x29c06682cc800b 0x12dc27784bb0102 0x20612d841d043e) (w 0xa640408029096d 0x147c12d85330682 0x14ec19d869909ce 0x130402e83b28103))) (q (q (w 0x14cc1a08299043e 0x96c0be83f309ce 0x14dc314850f083a 0x2403b8054835b) (w 0x143c292804b0352 0x12040d681110c52 0x96c0be83f309e2 0x2fc0044055883a)) (q (w 0x1740cc80d90052 0x149410f811d045a 0x864314850f0ace 0x5f41f984e70532) (w 0xa041a0841d04b6 0x13c423485330682 0x107412d817d07e6 0x154019801f0a6e)))) (q (q (q (w 0x18a428780050102 0x147c0be83f30042 0x14ec2aa841d04b6 0x5b40738126800b) (w 0x19ea014c083033e 0x7c01485250292 0x20c1ed85570156 0xfcc27884690902)) (q (w 0x14ec20e825b02fa 0xa628f854b0656 0xa428780d5077d 0x147c0be854b0656) (w 0x6440d240298a76 0xa24014405581aa 0x155401080050a5e 0xa607e8168800b))) (q (q (w 0x143c0028021023d 0x20629d85550c52 0x89a088c0210155 0x44208ec52f0106) (w 0x14010833f03c6 0x14c208fc0810a5e 0xb2c12185370432 0x13bc2b384bb05c2)) (q (w 0x96c19483ef09ce 0xd402085330a2a 0x143c06a82a7023e 0x10740028081023a) (w 0x1629d80210aaa 0x5bc074847d0349 0xa9c038818b01aa 0x92c00385368083)))))) (q (q (q (q (q (w 0x84145850f0082 0x14d4297851f0a76 0x1429d80b107aa 0xe5c1e640078a6a) (w 0x2c429983cf0aae 0x141e885450a76 0x147c297816f0a6a 0x3a6010828a8103)) (q (w 0x96429b85ad0a65 0x143a08ec53b0496 0x2c429780e90082 0x1c08e851f0a76) (w 0xf540108535000a 0x202003c535000a 0x141ea80070066 0x132c35f40078a6a))) (q (q (w 0x18ac04a848f0083 0x39c07e852505e6 0xf442a281cb0d9a 0x14dc29d824b0a96) (w 0x1c002811b03da 0xeaa040c5350042 0x18ac0ff81590036 0x204299852b0c32)) (q (w 0xf4409081ed03a6 0x14d400280070236 0x91429b40818042 0xd429981d100a2) (w 0xf442a28081003e 0x14003811b0a96 0x1405d80210a6a 0x21402b40058a6a)))) (q (q (q (w 0xdc42788481026e 0x14ec0b7841d0a96 0x57433e40078a3e 0x169c2d7816902b6) (w 0xe5c1ee854501ee 0x88c04c80b907b2 0x139c2d0832b000a 0x152c1b884f108f2)) (q (w 0x155429d816f083a 0x120400384d7026e 0x842a5837109e2 0x107428f816f000a) (w 0xe5a003c5550a76 0x57403a40518852 0x16bc0b481b502b6 0xf742a280f70bb2))) (q (q (w 0x88c04c85330682 0x168427884790172 0x5bc26b83f309ce 0x14429d8555083a) (w 0x3c0874057800a 0xc0c180815b02ba 0xd042b785e08103 0x10740b785ad0a66)) (q (w 0x188a04ac18b01aa 0x3540c5809509ae 0x25629d841d02de 0x6ac11c82b705b1) (w 0x1784277849303b6 0x72412182650682 0x10742d686a10a66 0x582058c0850a76))))) (q (q (q (q (w 0x3dc2ec81690102 0x16841ee8545066e 0x75427884e708f2 0x2c426b805707e6) (w 0x143c02880e9003e 0x155420e8007012a 0x14111853b0042 0x14bc1e9851f02de)) (q (w 0x1e00283e1000a 0x14611381170535 0x15e03d808901c9 0x15c010820d0221) (w 0xe6a002c005000e 0xc0a003c5ef0362 0xf041c440218372 0x1dc2e740578956))) (q (q (w 0xbe01781c48103 0x792010c0f90041 0x7ca00dc1ff0036 0xa6204ac0b30262) (w 0x68430f40b184b2 0x35603285028173 0x39612d83350775 0x143c29281090461)) (q (w 0xeb2074c191031e 0x1ac207cc58106fe 0x111c013410f8106 0x56c0ae82db0866) (w 0x24c28d41118796 0xae436a4093804e 0x47e24381ba823b 0x1b740b1829f0cd9)))) (q (q (q (w 0x55c27141318ab2 0x67e175859282af 0x8b2089c1130279 0x101209ec219049e) (w 0x93416441a9853e 0x97c1f741ad8432 0x6d60c884e08367 0x882084c109021d)) (q (w 0x132c32c41bb80ee 0x6d62ba81b4838b 0x4c62b9836d0261 0x76e15a82bf0129) (w 0x78635485990961 0x1620f1c0d10871 0x9342cf40598596 0x167c02084a483db))) (q (q (w 0x7fe13183f28083 0x27604e828f0b25 0x8ba104c15b0d11 0x12c41e582090022) (w 0x159c27884790bba 0x1b413183f309ce 0xec40fb820e8413 0x5740b141f7875e)) (q (w 0x144a107c065041b 0x5d4314421f82ea 0x5c60b886c68443 0xb9a04ac1990129) (w 0x1fc2e74231883a 0x6b61f481ac847b 0x76a08ec19d0239 0xf9408141db8332))))))) (q (q (q (q (q (q (w 0x90e13b82f68207 0x177202ac41900a9 0x5d42d7428182ea 0xa2e025849c8513) (w 0x8fa05fc199017d 0x61c074423f832a 0x3e60c980f881d3 0x2c2147c4110abd)) (q (w 0x63c0cf40b18672 0xa660ba844e833f 0x90a001c3bd0005 0x5e427d42438696) (w 0xa7e0bb85d88537 0x4ea15ac1930d3d 0x9641dd413b863e 0x50e0a1819e856f))) (q (q (w 0x1012001c2190005 0xc841778303098a 0xa1c1338004833f 0xafe044842084cf) (w 0x77a047c08f018d 0x1160e081e5008a 0x1392063c0f70c21 0xd42da41e5861a)) (q (w 0x8bc1e582808593 0xfc427385670597 0xb3619a825f0362 0xb2216dc07106cd) (w 0x3b405b42c986ae 0x5a2076c435099a 0x3b407dc07301f6 0xe3c19b820085c3)))) (q (q (q (w 0x108c05c420186d2 0x31601b80c485cb 0xb9e03e80370d81 0x6a2172c2c105c9) (w 0xab415841a987fa 0xab41be84068563 0xbce0d486a70b26 0xab61568381080d)) (q (w 0xbd61b682b10b25 0xbd217bc1a90ac9 0xbd60d4818d09fa 0x3d42b982b10261) (w 0x105c17a40f588fa 0xa8c2a542f589fa 0x10c1a981cf08ea 0x147c29480c70426))) (q (q (w 0xf4421285450d92 0x9ce139806d0446 0x8bc1e183c70415 0xb8c33c8589001a) (w 0x12d433180a105aa 0x4013420b88a2 0x82c16a812d0cf2 0x10e422480a10cc6)) (q (w 0xf42358451096a 0xccc07981248003 0x28610d822c807b 0x3f4096c6a30511) (w 0xfd42d186d68417 0xb942a8421b866a 0xab40d48142845f 0x50e24085730346))))) (q (q (q (q (w 0x34415881a904b9 0x68a12ec1a50346 0xa260a7833d085a 0xb9a103c417040d) (w 0x15cc12e41db83b6 0xa8e27884e70902 0x51c0d280d10411 0x7fa104c2370d36)) (q (w 0x6d40d242d58836 0x69421b81fe836b 0xb8c1dc81b485c7 0x17aa0dac0d30826) (w 0x1a5c17942e7842e 0x132c24085730346 0x34427284f109ce 0xbbc18e82e303fe))) (q (q (w 0x13f412e430387ca 0x97626484c30902 0xc3606b841d05c5 0x14ca104c41b0411) (w 0x46c05e854b0082 0xf54297806d02ea 0x16418b404184a2 0x72414985770cba)) (q (w 0x84c021846f08ee 0x147c29480c70506 0x9441e885450082 0x5d403682730a6e) (w 0x88c21283d50a5e 0x155c0b8852e8083 0x10429d83cf07aa 0x3d40f040418aaa)))) (q (q (q (w 0x1b42a882e9040e 0xbd42b186888087 0x1ab40d180d1028e 0xbfc0db813108fa) (w 0xbbc18d80ef01fe 0xf54297806d0d6a 0x9741e8854506e6 0x15541e7855705d2)) (q (w 0x147c28a80410aa2 0xf542ab852f0086 0x1062aa8041079e 0x13c427380d10285) (w 0x104c13183f305c6 0x51417940438082 0x15cc0d281a301a2 0xfdc27884e70902))) (q (q (w 0x1042098263066e 0x104c181851480b3 0x151402c851f0082 0x60c061405987be) (w 0x3341c880370332 0xb8c14b81410a4a 0x1b42c582370086 0x16429783e302ea)) (q (w 0x104c13183eb0446 0x1042ab81b50a1e 0x147c32382d48087 0x10c2a882890546) (w 0x10413185570826 0x16628a851e8087 0x6c41fa848b09cd 0x2f60ba8263066a)))))) (q (q (q (q (q (w 0xfd4068c31d0a29 0x3f4258855909ce 0x98c1ab85b70a4a 0x151405e85330426) (w 0x5d4186853b07ae 0x10402183db0a5e 0xcdc2be80c6817b 0x8242a840c782ea)) (q (w 0x1b4063851f017a 0xf5c297854502ea 0x104131804307b6 0x5fc1d386b28083) (w 0x72020c0410087 0x25a00ec02b0216 0xdbc24b402b8192 0x10d422580eb059e))) (q (q (w 0x128c250849f036e 0x8c11281f50456 0x35c2cd82910246 0x51413182a500c2) (w 0x7b400580268047 0x11340008445060e 0x24a000c6630896 0x1994004400b81de)) (q (w 0x22013c04b03b6 0x7d203ec08d00fa 0x19c41e186950942 0x104c309840101d6) (w 0x35c2cd8337054a 0x15cc2d0856704c6 0x8c015809e811b 0xdbc1be809d0d1e)))) (q (q (q (w 0x1841488145011a 0x168403584bb02f6 0x13bc24084430ace 0xcdc1fb84f109ce) (w 0xf7c2a281070a3e 0x14ec06b82a500fa 0x63c292804b004e 0x98c02081870826)) (q (w 0x143a011c2a9074e 0x8e0208023073e 0x8c29783cf072d 0x3fc32240278082) (w 0x4bc2f1839c8057 0x47405980090216 0x14ec29380dd0186 0x54c28780370096))) (q (q (w 0x44400685f080c3 0x4340b285450796 0x3628f806d01ce 0xe0c00081b90015) (w 0xcbc352821b028e 0xe641ca85450aa2 0x185400684e306d2 0x10740a9806d034e)) (q (w 0x159c23c848109ca 0x13bc25d84e70b42 0x171c27884430716 0x5d4013855504c6) (w 0x149428f850f00c2 0x14bc1cb818b0312 0x35c02081870046 0xe5c0c3851f00c2))))) (q (q (q (q (w 0x14bc0c485250316 0x14ea000c0410046 0x2e20e841b045e 0x128c0f184d503ed) (w 0x166c0a78165099a 0x3dc130832f00d6 0x14ec172848d0aa2 0x11e4273826300da)) (q (w 0x13c4276845308d2 0x2c000817503fe 0x62429280270aaa 0x14bc1cb818b0a1e) (w 0x452006c0410046 0xa5c06283d7002e 0x48c0ab829b0306 0x18540a085510402))) (q (q (w 0x3406b817b0b36 0x120423c8443006e 0x48400581ff09e2 0x9c2aa82630002) (w 0x62428785250096 0x5d41cb806d0316 0x1040c380230a5e 0xff40fe40018086)) (q (w 0x704184400d8932 0x141a011c357021a 0x9e278848101ae 0x12020c0f70251) (w 0xdfc2ed404381be 0xf60a5803c80c3 0xcbc0bc80910ac1 0x5e41f8406b82ea)))) (q (q (q (w 0xfc2036c175065e 0x1aa03ec32f081e 0x1422035c373081e 0x1702046c5350002) (w 0xdbc2004093863a 0x13fc200409787f6 0xd141a9838c813b 0x13da04fc27907f2)) (q (w 0x24614680910792 0x82a05ec3d30aa9 0x62401440c3865e 0x3161a985ba8053) (w 0x31e0ba84950009 0xbac15681a90931 0xd413780508193 0x3ae33f830080a3))) (q (q (w 0xdec05b83c50ac1 0x3d610782f6816f 0x2da02fc05f0419 0x5dc0ba819301e2) (w 0xfa05bc33d081e 0x3cc03040b38166 0x242030c5730b42 0xec04740f186e6)) (q (w 0x9a4013858c811f 0x41e1bf84b2804f 0x692045c08b044d 0x42e0b9841d01ae) (w 0xd5c1da836505cd 0x9dc0564111842e 0x46e0158498822b 0x5a2076c0ed0191)))))))) (q (q (q (q (q (q (q (w 0x47603982cb0022 0x194a01fc0b5007d 0x48e2bf80fd06ee 0x18b415086dd09cd) (w 0x56c07f82fb0aca 0x5d402f81630c22 0x19c1b7837d0826 0x11e42b980ec8263)) (q (w 0x13c4273807300ca 0x2da032c3f30502 0x19ca039c21f0ab6 0x1a42b540b782ea) (w 0x4e402b822a80d3 0x6c412c8415054a 0x4e61a2854a80af 0x74a0a0c30b03a1))) (q (q (w 0xd1c2a541438616 0x51e0e7854a828b 0x152a08cc1190a95 0x1a642a5414b8746) (w 0x596121854a82af 0x4420b8c30b064d 0xf1c04e41118616 0x6c41b980570786)) (q (w 0x15e15284150662 0x276209818d0501 0x4020bdc41307e5 0x58403483fd01de) (w 0xad42e88405080e 0x902034c6a700be 0x9542f6410184da 0xa9412d84e882ff)))) (q (q (q (w 0x12040a641838822 0x5d40b9832309e2 0x48e0c48122829b 0x5d418e85b90051) (w 0x50435041a782e6 0xd042ef405180a2 0x6541578406836b 0x64c0ba80648383)) (q (w 0x3f418e809080cb 0x47a0e7c19306fe 0x8142308011055e 0x15cc17f8301080e) (w 0x158427383c10b42 0x47e197840f07e2 0xee41e0869d07dd 0x1a40fc848483a3))) (q (q (w 0x16842b982ff00be 0x3fc07783c108f2 0x1ac2b084f109ce 0x40ba818d00da) (w 0xd8a034c32f06e6 0x50c28a406d86ae 0xccc07b809083a7 0x46c0f541db86e6)) (q (w 0x12040c6810a8237 0x9a420883f309e2 0x142429d817502e6 0x1422085c175000a) (w 0x145a0f0c175000a 0x155c0f081e38002 0xe5c0ed410b8216 0xc8404841e18aae))))) (q (q (q (q (w 0x2f404641eb81ee 0x160858175000a 0x12046c3d30119 0x9ec29d40058846) (w 0x7d6143853a8217 0x14ea0fbc27d0a75 0xb0429d41fd884a 0x37606e853a8403)) (q (w 0x14ea06dc0db0a75 0xaf429d42078576 0x82e109853a8413 0x14ea106c2150a75) (w 0x9c429d4213850a 0x85e13a853a842b 0x14ea10dc2b30a75 0x37c29d421f85ae))) (q (q (w 0x88e176853a81bf 0x10aa112c2dd05b1 0xfa40bf422f85ba 0x30e1bb80c282ff) (w 0x47a11bc1750599 0x82c1db411f86e6 0x52c0de81de8483 0x82c085821f028e)) (q (w 0x6d60c081b4837b 0x9dc019820d03cd 0x51c10a81de841b 0x87e0be862c83bf) (w 0x6fe20380e7037d 0xfac195817107e9 0x6f60a281bc8487 0x98c0ba81050a5d)))) (q (q (q (w 0x51c0de810084a3 0x133c29b85510203 0x18e412b82690132 0x18b20dec18104a2) (w 0x14d40de832b02e2 0x5c6131818107d6 0xf9c29b82150bcd 0x8560008534837b)) (q (w 0x6d41f981bd0a65 0x6040b882430826 0x51c0228544837b 0xc6419b853304da) (w 0xf9c1fb81b50a6e 0x8540de858d0822 0x1160c081710486 0x89c00980790979))) (q (q (w 0x5c614a82248027 0x14dc23d82310a65 0x606022850907ce 0x14ba0dac17d07e5) (w 0x55c1b881770116 0x94c29985350a6e 0x6d4124826504b6 0x11428484110302)) (q (w 0x14bc06f80128117 0x1424124821f02ea 0x151419b808b008a 0x104c0be83f68303) (w 0x14dc10b8012837b 0x4e0ba83e70a5e 0x151419b81810379 0x4e06f80128303)))))) (q (q (q (q (q (w 0x114284808b043e 0x14dc0a3820c837b 0x6d41ee8535049e 0xcac1a085330826) (w 0x60400981bd0632 0x22e02285090116 0x4420c0c3570481 0x36c057411182b2)) (q (w 0x5fc0e581e4836b 0x15ec094417f8652 0x79c0f9801f0406 0x51c063814b03be) (w 0x14cc29b820b028a 0x31e124825f049e 0x145a094c3370ccd 0x118c27383f5018e))) (q (q (w 0x4a40f1850902ea 0x31e1eb854501ee 0x143c29380db0421 0x14d412f824f05b6) (w 0x3dc0f1850907b2 0x15140b980c70ab2 0x1074209855707ae 0x6240964145881a)) (q (w 0x2c205852506d2 0x5cc2878527033a 0x104c2ab841d081a 0x4b616d85168017) (w 0x15640a2800b8016 0xf5c2a280f7018e 0x104c2ab812902e6 0x155a063c40d083a)))) (q (q (q (w 0x13c423c84130016 0x199c0ba817307ea 0x2e20985570252 0x2c0a2c0f70ccd) (w 0x155a005c4130aae 0x6f6209814b87ae 0x134414c84830d15 0x52409241df89a6)) (q (w 0x840fd81df070a 0x10fc2b485bd0b4e 0xb6c0f9847506ba 0x824293821b00e2) (w 0xbbc2098557083a 0x842010c173000e 0x1c12780210086 0x78c284817302ea))) (q (q (w 0x2c0a281290752 0x103420e84130aae 0x145c06381bd0a8a 0x12fa003c4130aae) (w 0x51c2d382ef0b7e 0x7a40f381ab0392 0x14dc1058357006a 0x97c12785090a66)) (q (w 0x5d41ec85350002 0x147c2098557083a 0x2e1f68249000e 0x604299825f0a2d) (w 0x3f42928155072a 0x10740de85450016 0x147c20684130aae 0x5d4021400b800e))))) (q (q (q (q (w 0x71c00c80a68043 0x7a401082230412 0xbe41058357006a 0x149c03882328033) (w 0x62432b4021852e 0x66c20540a781fa 0x840538525072a 0x139c23c85670b42)) (q (w 0xcd40d883f509e2 0x2c1ec853502ea 0x103420e84130aae 0x84c00c400b82e6) (w 0x4284800b0a66 0x107420683d90a6a 0x1c28f84130aae 0x1e20985570cce))) (q (q (w 0x7ec0b080650235 0x129c20385d107f6 0x139c2b981a90c82 0xfcc2788479041e) (w 0x6ec145400b82ea 0x133406485250096 0x15cc00085090502 0x11e42738567023a)) (q (w 0x5cc0ba83f309e2 0x8614585248033 0x36c00c805d01da 0x2c14b82af0a1e) (w 0x155c1cb820f023a 0x11e42b3857307ae 0x5d41f984f109ce 0x142400383a902e6)))) (q (q (q (w 0x20400440198002 0xd412b850880cb 0x29e10782e08103 0x3e008800f02d1) (w 0xc52008c0770c79 0x104c15440c787aa 0xf8429a81b301db 0x15541ef8545066a)) (q (w 0x1492092c0c707aa 0xabc2878109020e 0x6c420980e9094e 0x97c1ef8545066a) (w 0xf542aa83e10a6a 0xaa427385730b42 0xabc15440e9824a 0x4961f08535020f))) (q (q (w 0x17429b82770155 0x49411582330432 0x49601a83e10a6a 0x14940a2c37f0551) (w 0x4261ef85450212 0x49608481250a1d 0x51e17f82ef0a29 0xfba0c0c3df0a8a)) (q (w 0x6042d084e701da 0x31c1ea8555024a 0x14da076c0e90a66 0x84c13b82a50c02) (w 0x46404380aa824b 0x15141ea8555063a 0xaa208cc03507be 0x14d40768119024a))))))) (q (q (q (q (q (w 0x3b6074853307c2 0x15541ef80d10a89 0x39c2ae412587aa 0x155c208828f03a2) (w 0x1514041810907b6 0x15541f0853507be 0x3aa084c0c707aa 0xb242a840eb837e)) (q (w 0x3ac1bf83730a4a 0x3ae27385a10ae6 0x1740c0c0430149 0x42428782a7027a) (w 0x84c13b8537024a 0xf542aa83e10a6a 0x3a42998035018e 0x4560218114824b))) (q (q (w 0x8b4070821d0ac9 0x28602e80870142 0x139c2b980970156 0xf6c2ab841107de) (w 0x1554084850f054e 0x6dc01a80c707aa 0xf7c2a280ed0372 0x49408c83e10a6a)) (q (w 0xfba04bc0e90a66 0x15541ef854501d6 0x7a2055c0c707aa 0xaa2075c3570416) (w 0x14cc09281190156 0xc0b240ab81d2 0x8b407082f10a6e 0x17404380a1027a)))) (q (q (q (w 0xfbc27284cb0156 0x6dc06383d50aaa 0x14d41ef85450372 0x3ac2a8811907c2) (w 0x3b40d58125012e 0xe0748533006a 0x15441ea841b0aa9 0x2ae04181b48143)) (q (w 0x2ac28781070005 0x49404b80eb0142 0xf8429a80ed0356 0xe0748533006a) (w 0x3ac0d58145028d 0x46401a83df0a8a 0x28420e82c90a4a 0xf542aa811907de))) (q (q (w 0x10742aa4097818e 0x3441f740a187aa 0x139c04b82130142 0xc25585670ad2) (w 0xf542aa83df0a8a 0xe0748533018e 0x14cc01a80c70229 0xc127853701d2)) (q (w 0xf542aa83e10a6a 0x15e02b852a8007 0x41204bc2070a1d 0xc28480a18002) (w 0xd841af817e8007 0x180a055c3fb0806 0xcbc0784007800e 0x6ac04081e8818f))))) (q (q (w 0x404182820b0a6e 0x14d41e082ab0492 0x704201840707e6 0x15642b484fd09ce) (w 0x15440ba84750ac6 0x147c18c8103018e 0x24419a8533066e 0x9fc1924081832a)) (q (w 0x1c403385350a12 0x14cc040816900ba 0x24419b83350a3e 0x3441f84081832a) (w 0x1a1c27e858f0123 0x139c04840c782ea 0x31e0ba80c70ab2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,696345),(1,1482921),(2,141304224686133),(3,8658034741),(5,21270183533374453249872415576413372469),(6,980563363789814058595396452412),(7,11363505130768479723525),(8,92919269892243),(9,84120760672352),(12,72846229785555504126926901),(13,574473094970082794893888233608),(14,7231902892548345135237),(16,990879889489035308),(17,8892362084954150379689),(19,37783396506501085791715353),(20,11363649243757330931732),(21,1787984580960362514),(23,8449514104402369257605),(28,9334975842585475784852),(30,10920981453923043090473),(31,990912327162503316),(32,732891939054749636707565772808),(33,10805780598),(34,1693422187488550937),(37,11611168925),(38,1085478022726000793),(40,968391029215666279),(42,1441220606745313309),(43,616564564105306909766318727208),(44,835624),(47,11363464596172608577555),(48,1032480683002389265717458739241),(50,89070979195012),(52,2596457950851410621740312380743705),(53,309521583996807468466944901145),(54,8892235963821471334553),(55,119997251061348118198296605),(57,4612231016108263841833),(58,25388696716618210033680388),(62,113643639274794003492282424),(64,2596457950851226154290778990739485),(67,99516675203221),(69,206716575621161),(70,2039960),(71,66498779238551853317988485),(72,113645262619799336927404088),(73,316949224416996220593685069860),(74,981896880563921043),(75,121510329843740),(78,37783396371370556512419860),(79,1153058409979502745),(80,1482777),(83,983017483092771122101178769453),(85,517250467903359840731521475011113938026552),(88,126034243374023878791045161),(89,990895282651824275),(91,316949223900293707005822386196),(92,9445872508950931677341),(93,2039860),(94,1745016),(95,779210707002622099),(96,11806492734450896863257),(97,299615645388104792445418905645),(98,1153058409979388057),(99,3428044173450585788914811311259677),(100,119697676243873785040044077),(103,217706389577757),(104,92916853579877),(106,12544200349672429494291),(109,88521223381088),(110,10805813344),(111,10805780576),(114,1032478566496729694434828558372),(122,4237560836867048489306864580926226115422601220),(124,316950432715576972380815638573),(125,93090424327065744601096197),(128,8892299034559366611040),(129,38690090826179362685386788),(130,1482836),(131,99512044134429),(133,119311307448416),(135,815246651317002393),(136,1153054009248260199),(137,8892362071208375713925),(138,968384431072018550),(141,2271899778577406276405672693506066),(142,56498437119966072623012864652336340997),(143,2535600817613446962715299821322269),(145,881506399428733672723329753133),(148,139096341946409),(150,11364333790900691173405),(151,71333560125763489614766213),(152,51177813438534154027758640054657064985),(153,15704883371),(155,11806618839091237027893),(156,136905372803174),(157,255046176864330879080394727460),(160,13423403111),(161,14362927207),(165,1876092),(166,4722911480553876660269),(168,91882494816277030928498725),(171,118210990121062),(179,2596457943596822537759024623157268),(184,14966546529),(186,974901),(189,13872514559911377174584),(192,84122572750966),(193,309521584181306454744544804920),(203,8449581673792694198425),(207,21270183535847613577408441590000984100),(211,38690090803660261815590932),(212,14020102025497146990652),(214,12618036868861838139465),(221,89070979195029),(224,114852675792881973996199965),(226,15237542086271746777158),(231,316950433453496299664311754797),(233,14362927273),(235,15368429621),(237,316950433158339364745715818537),(238,92919269892245),(240,76167049511166794640302121),(241,2072601),(245,2596457946922032773104696302149673),(246,12544240881519320178708),(250,136903761535072),(251,119311307055200),(254,141303956250720),(255,113643749955258443870175257),(256,139103053258848),(258,114852675792884722238455837),(259,121510330343520),(261,132505178546272),(265,119310501748832),(267,119311441272928),(272,544988886930464797),(273,9445723876418527690848),(275,14496768148),(276,1085478021652226092),(279,141304157569121),(280,1693419986854944809),(283,2596448041285434096849452943187988),(286,14295474323),(287,316950432567980517736122327069),(307,136903761756313),(329,3383639),(334,92919269892229),(335,38690090794651963519049769),(340,1482876),(344,114852675792884722775466044),(346,940927521867928823721949044781),(347,1032473428561996332260836057124),(351,972894628239057029),(353,13909421554455739277353),(355,1139539363418030237),(360,4706083593994918255770734557307016),(361,1765463836863447070),(365,11363577186163292930077),(372,16107184253),(393,1744996),(415,972877035583201416),(420,136904835653801),(422,1085493415888887944),(438,14020102025498623565884),(444,119311441272952),(459,16911933493),(469,9187383869000824160409),(486,21270183483852317948311664950535168041),(535,30224768984008544149979140),(537,216056316706820),(541,2454429084098647435464511446089748),(543,3481897),(544,11806492700915523772457),(548,3252489),(554,309521886523464343041457225784),(557,2039908),(563,299617156656059772974584373284),(564,3547433),(569,103367511405016791560798230),(572,3547445),(576,3547457),(578,25390246441303525124358148),(585,3514697),(587,216061149134924),(588,217710416576588),(600,93090424327065744601022489),(613,3383655),(614,218256615301124),(615,109961364316249),(623,959359640101134483),(625,1062946280693858461),(634,93090424327065744601137177),(650,1384550),(654,2072696),(656,1876052),(659,139103052759068),(662,304564685462062108636824903716),(684,3416373),(688,2596457951153937301130137123127352),(689,3449141),(691,3416405),(697,3416445),(703,93091014622876103306788909),(720,3416421),(737,113643749955258444675735608),(738,1153058407294771353),(739,13872496543862190964792),(741,113643749955258444675719224),(744,14020102025497213894707),(753,1139539909952176268),(770,299612925157436706940099362845),(772,108203214755541699263127625),(780,9187383881097264046233),(781,267426484283635823224025587732),(785,38690090871207109870420000),(790,13872514559911377305656),(791,21270183483852317948311664950333702164),(792,12080095261),(793,9187415407943923081369),(795,8117414164280441512084),(798,92919269892244),(806,7969898756287098986644),(808,113643491687314119574618153),(811,7221300421399992323735570958688292),(813,107598235323386772274618404),(819,2072676),(835,7708078259142072923930206574772253),(838,13134635782615975370820),(840,14020102025497146785821),(841,8117540287062857719961),(843,108203214755541699262816303),(851,14020102025498220863548),(852,11806492730052850393129),(857,12080062489),(859,2039932),(862,32040260867454665727688722),(866,102762421305909871135760404),(869,1153058409979510953),(870,534836342184368728903346888740),(873,9445872508951938695356)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1798905,get4 s1798905 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1798905 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xd3407386870a89 0x5541ab80350256 0x13c423c80070a4a 0x5cc31684e70ae6) (w 0x4c42b040e182ea 0x58c01183c50a8a 0x142400080670a6a 0x18b4278847901c2)) (q (w 0x5cc0c5852502ea 0xdfc0404023800e 0x34401140e181fa 0x3dc28f8557026a) (w 0xbfc03186bc8047 0xfec1fe85a1016e 0x158427383c50782 0x6540ba83350c5a))) (q (q (w 0x8c2a840d182e6 0x3bc0688533023e 0x155c0ca81750102 0x2da011c00702e6) (w 0x1a4408d815d00c6 0xbec31684e70ae6 0xdcc0b9819502ea 0x1a1a040c37d06de)) (q (w 0x13c427384790ae6 0x22c063851e81a3 0x1494011808101a2 0x155c0b9800701c2) (w 0x7e435e84848047 0xbfc20381c100c6 0xff42d08573016e 0x139c1e283c107f6)))) (q (q (q (w 0x6540ba83f10ac2 0x8e1ff802280c7 0x102063c1110a29 0x147c0a48337004a) (w 0x14cc2198447018e 0x39407d855102b6 0x3f40c480c30afe 0x13c423484790002)) (q (w 0x172c273856701aa 0x96c003817502e6 0x2c402685328083 0x22026c0010a12) (w 0x5540258095025e 0x1b4c14b80410a4a 0xe1c0f881ef033a 0x2c615c82c6812b))) (q (q (w 0x7cc05a81330309 0x2e40ce840b0726 0xf6c29780050162 0xc0b9852e8163) (w 0x2e60f18508816b 0x31e058819d0da5 0x2d60bb80b50a3d 0xf3c2a280950aa9)) (q (w 0xb1410083d70a6a 0x2c4001852f018e 0x149402684e6812b 0x1554020825b0b8e) (w 0xf5c29a83cf0a8a 0x5bc14b82c50402 0x25428f8175018e 0x1361ed852e8083))))) (q (q (q (q (w 0x2d428e40418082 0x104002804c812b 0x7dc10386928083 0x1360d581b10a6a) (w 0x88a058c2130c99 0x18a05ac10b0416 0xa9400540638102 0x29c064408184b6)) (q (w 0x13c427384790ae6 0x3fc0778062814f 0xfc427884790d0e 0x2b2031c17302ea) (w 0x196a063c0350426 0x14ca064c2ef063e 0x47421740d18652 0x56c21740d582b6))) (q (q (w 0xb6c0b1811d046e 0x159c29a850f0316 0x1ec03b824908f2 0x2b427884e700ba) (w 0x1c02183f1014a 0x13c0b98121026a 0x642a8404f8062 0x143c2a2814d0442)) (q (w 0x1dc12481a70a6a 0x294056805d00f6 0xf9400385250086 0x3441f28031009e) (w 0x6ec31e404f8a66 0x77428740778a16 0x1dc0ba8043014a 0xc3188031022e)))) (q (q (q (w 0x16c0b882468087 0x2b202dc227042e 0x85c018807781be 0xc4056407b8a6e) (w 0x3861f281148063 0x14540a083490aaa 0x89c05180170256 0x91401880470a6e)) (q (w 0x59c29a40178a6e 0x39c0d585570a5e 0xeac31983cf081a 0x1ec02185550b8a) (w 0x144024805d008e 0x28c19f85150282 0x45c0048031044e 0x5040708537002e))) (q (q (w 0x145401882270146 0x5e29b82450a6e 0x14ba018c53706f2 0x143c03d82210006) (w 0x5c13785350062 0x45c004829d0a6e 0x9dc027852e8063 0xc402d80790a2a)) (q (w 0x9e42aa8537002e 0x1452018c537002e 0x5c13b80310282 0x125c16940318a6e) (w 0x11e07180868087 0x139c15b82a50551 0x1262aa83370462 0x49c00f80df0149)))))) (q (q (q (q (q (w 0x4c32884f108d2 0x97c21d805d0092 0x6c4073833702fa 0x5ac113401f8aaa) (w 0xcc1f38180809f 0x14cc13b8537008e 0x155428f801f009e 0x154287401f87aa)) (q (w 0x14941ed810f0aae 0x13e0be8149008f 0x120402783e708cd 0x92420e83f709e2) (w 0x84c13b853702fa 0x1812028c3370a66 0x43c2ab850f0322 0x144079852507b6))) (q (q (w 0xfdc2788481009e 0x5f42998213083a 0x11a027c249066e 0x12427880f30902) (w 0x1554027817d0462 0x143c0878524808f 0x61c20982af00c2 0x1741ed816d0aae)) (q (w 0x8642b386c50456 0x85c1fa853709ce 0x13c0d880470026 0x155419b817d0492) (w 0x8cc083850e808f 0x159c113805d0106 0x97c0d8865109ce 0xcc03b404982fa)))) (q (q (q (w 0x155400980490a66 0x147c1ea801f008e 0xf6c02a85568067 0x120411380830a1e) (w 0x107412d83f709e2 0xcdc00f80470066 0x147c1ea855502fa 0x7c1ef8544803f)) (q (w 0x22c2ab401f820a 0x12240e683108067 0x132c23c805f0866 0x139427880ff01de) (w 0x104c0c6862d0126 0x9ac12b817302ea 0x302023c2ef063a 0x1262024c3a1027e))) (q (q (w 0x654348806f06da 0xff424c404f840a 0x15842d0868c80a3 0x1f41b9832f09ce) (w 0x5d405381fe80ab 0x18603f800880b7 0x68a03bc10d0a49 0x5240c784810832)) (q (w 0x13e2b9804e80f3 0x129203ec3ff072d 0xa940d8822b038a 0x1fe0e5824b0432) (w 0xfa041c193014d 0x664292403f8572 0x28e0a98524810f 0x1492052c1a10a49))))) (q (q (q (q (w 0xdc292403b8076 0x3062f18524806f 0x1492070c6370a49 0x12c29240e389c6) (w 0x2fe05f85248097 0x1492017c02f0a49 0x4bc29240e58226 0x7600e852481cf)) (q (w 0x1fa047c08f0a49 0x124187407f87d2 0x3d403184d900ea 0x3c0ad8053099a) (w 0x24c0b4816106fa 0x11e424081cf0206 0xbbc27284cb09e2 0x139c2b9818d0d4e))) (q (q (w 0x1260ba831d07e2 0x11b40d1869702a1 0x132c2788481099a 0xc740ba83f109ca) (w 0x4ea029c0ff05de 0x6b40fa81d905be 0x72c366824d0432 0x124c25f82930362)) (q (w 0x151407b80c9098e 0x27c29b4063865a 0x27e1e985348127 0x9409340c9854a) (w 0xf4c29a81b10372 0x10fc27e800d0892 0x2640b084750ac6 0xdf41b7832101ee)))) (q (q (q (w 0xe5c206816f03d6 0x89a006c41f0aae 0x140423c816900ba 0x57c13380f7080a) (w 0x155c1cb840d02de 0x143a012c3c5083e 0xa9415585350d26 0x6ac0068025052e)) (q (w 0x107c2ab815f04ce 0x14b4064819e801b 0xe5c2ab816f001a 0x3dc190840d083e) (w 0x27c0318532801b 0x151400680c50126 0x564036400d8176 0x1fc29980350036))) (q (q (w 0x8ec2ab85350286 0xc41e7826707a6 0x151428f800306aa 0xf54133400d801a) (w 0x1e4280401b87f2 0x143c11480f90ba2 0x5bc1e6823f0a66 0xe5c02c82a50832)) (q (w 0x14d41e785570a5e 0x3dc317402587a6 0x55c28f805d0a66 0xe5c29b8017044e) (w 0xf542978267004a 0xf4c2ab85350832 0x360068545079e 0xf5404f80630a5d))))))) (q (q (q (q (q (q (w 0x31404985330a3e 0x7d41fc81390d96 0x2341e8800d03fa 0x15cc17e8402801b) (w 0x2dc2738047078a 0x151418e80490c5a 0x5e40ba83a907ba 0x14d412b85370202)) (q (w 0x103404c84cf04c6 0x155413480050aae 0x2cc0044017801a 0x8e40e180870096) (w 0x143c2a28207039e 0x5c02e806707ba 0x5e420680050aae 0x133c13481010492))) (q (q (w 0x14d412b85370132 0x16006855504c6 0x143c10380dd0169 0x98c29a800500ce) (w 0x342aa84cf04d2 0x14c0b440058132 0xfc405b84f108f2 0x155418e81750752)) (q (w 0x15140bc8007001a 0x14d412b85370202 0x1554267826904c6 0x1400bc099001a) (w 0x1554131853507ba 0x1c3114005801a 0x342aa817902ea 0x62c2874005800a)))) (q (q (q (w 0x1403e85570082 0x14050852e800b 0x961f0852e800b 0x1402080d30a1d) (w 0x34c04b8534808f 0x429040498002 0x21c047806080a7 0x15cc15a80210096)) (q (w 0x5e427884e708f2 0x143c00085350826 0x5ec04d801680b3 0x1f4069804900b2) (w 0xc297817502f2 0x14066800d0aaa 0x14c2a280470aae 0x14d402c8024802f))) (q (q (w 0x33400080d30092 0x5c28f80450a8a 0x11c2ab800500a6 0x1406b800d0aaa) (w 0x5e0658042800b 0x104c0b980a702f5 0x13c4234803c804b 0x98c0098508807b)) (q (w 0xf41fb83f104b6 0xf640194013866e 0x4e0098535007a 0x14d4000801f0a11) (w 0x692001c00307c2 0x120423c806f019e 0x5dc0ca808b09e2 0x5dc22080030a5e))))) (q (q (q (q (w 0x65404584f10902 0xfc200fc0030a5e 0xfc2019c33d0586 0x14bc0bb81750252) (w 0x7c0a5403d8006 0x151407b812c8087 0xf427884790086 0x14bc0bb801f0aae)) (q (w 0x1564027401f8006 0x11f4354403d832a 0x342a8816f007a 0x14742ab81950aaa) (w 0x7e00f80030a5e 0xf5c2a280130a39 0x1544001852f02de 0x4e00f850f0082))) (q (q (w 0x1cc0ed845b0aa9 0x14bc2ab818902de 0xad4189403d8006 0x20c23c85730a6a) (w 0x155404584f109ce 0x155c01e8551001a 0xc297816f0026 0xbc02580648027)) (q (w 0x20412f8018805f 0x342aa80030a5e 0xec07240198aa2 0x21c025823d0012) (w 0xbc29980190a6a 0xc297839702de 0x143c2a880410aae 0xdf407a8074805f)))) (q (q (q (w 0xc04007815b02ba 0x195c353816902c2 0x151407b829f066e 0x11e42d08573005e) (w 0xe5c04584f109ce 0x3402085550aae 0x14bc0b7850f0aa2 0x2ba007c0990006)) (q (w 0x96c233402f84ce 0x14d400a802f0aaa 0x80416280c10012 0x38401b80bf03e6) (w 0x6ec01f80d90072 0x3dc0f080a50096 0x5bc28781750666 0x3c0a780030a5e))) (q (q (w 0x3a00ac01f0026 0x14bc0ba816f0066 0x75c297400f8006 0x3c2aa40338006) (w 0x542a283d10066 0x782007c01f0026 0x5bc029854507b2 0x429a80030a5e)) (q (w 0x3c28480050aa2 0x3417486b6801f 0x14bc003c0070aaa 0x1c00740138006) (w 0x232003c0030a5e 0x224017400f8132 0xb440584015805a 0xd641e980350c32)))))) (q (q (q (q (q (w 0x54004401f83ea 0x14cc30d853509be 0xc08b80df003e 0xc6c03d823b0286) (w 0x1454177800d0aa2 0x1c28f83d10a8a 0x1514006855106e6 0x37c054401587a2)) (q (w 0x7d400a805d003f 0x3e2ab800f0a12 0x8ec10981d3032d 0x84c00f401580f6) (w 0x7dc00f402d80ba 0xac40d48016803f 0x14d40d6801908e6 0x14540e580ab003e))) (q (q (w 0x1394149805d00fa 0x9541f984e70ae6 0x155c03d802d0a66 0x1c28f81730026) (w 0x14bc0ba800f0aaa 0x2c29a40178006 0x8402a8297040e 0xad428780db009a)) (q (w 0x15cc00b85450046 0xfcc27884e708f2 0x174016853304aa 0x155c03e801302ea) (w 0x1c28f817300f6 0xc297800f0aaa 0x14540688608802f 0x27427283c90996)))) (q (q (q (w 0x5d4299825507e6 0x5cc03d85570026 0x3c2aa80070a3e 0x5e00b80030a5e) (w 0x56003851f002a 0x8c28780db0159 0x84c01a80150a8a 0x155c003851f002e)) (q (w 0x3c2aa80030a5e 0x14bc0bc8068802b 0x14c2a240178006 0x142a881d5002e) (w 0x3c2aa80150a12 0x12c200bc0130aae 0x14d402d84f501aa 0x159c00382f907ba))) (q (q (w 0x13c423c805f09ce 0x4c00b84cf07e6 0x3c2aa817902ea 0x155c03e80150a12) (w 0x14200cc0030a5e 0x15422a802b035e 0xdb400c854500d6 0x139c23c857300be)) (q (w 0x14cc26783f309e2 0x140bc8551002e 0x3c2aa80150a12 0x14bc0ba855700fa) (w 0x78c002c0130006 0x561e78004801f 0x143c06180410aa1 0xf6429a8071049e))))) (q (q (q (q (w 0x142403d81890052 0x147c001852f001e 0x542aa8005000e 0x143c2938020801f) (w 0xc297805d00e2 0x7b40638532802f 0xfcc2738567002e 0x142403d80df049e)) (q (w 0x14bc00981750002 0x147c00a85550006 0x3e0078005000e 0x3c29a83d90009) (w 0x2442aa400f8a8a 0x1c28f8175079e 0xc29780050026 0x1514007855909ce))) (q (q (w 0x14001852f012a 0x39a002c00507ae 0x4407080090812 0x29402581bb0146) (w 0xcbc27385a10246 0x13c423c80410aa2 0x94c0ba81730b8e 0x14d4110850f0062)) (q (w 0xf3c2aa800507b2 0xc29780070a3e 0x170a007c0b90cce 0x2f4008c17502e6) (w 0x9a42e340138062 0x142435983d30aaa 0x5d42ac84e70026 0xc29780070a3e)))) (q (q (q (w 0x3c2ab80050832 0x1f40ba80268027 0x5cc0078557000a 0x7200ac0030a5e) (w 0xdc07082bf046a 0x8f4043800901b2 0x15cc0b982b5022e 0x147c018801109ce)) (q (w 0x3c2ab8419000e 0x214001852f000a 0xc4c00980150a12 0x442788481026e) (w 0x5cc00a85090062 0xc29780070a3e 0x3c2ab80050832 0x15c2a24009817a))) (q (q (w 0x154411783d10036 0x3c2ab8005001a 0x2429a80010a12 0x28c071400d800e) (w 0xdcc287854500ee 0x884005802506d2 0x342aa81730306 0x428480310496)) (q (w 0x10640048535054a 0x14007855700fa 0x14bc0ba80070a3e 0x6) (w 0x0 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h63 h75 h89 h91 h92 h93 h122
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u95 := (R (R (R u91 (R (R Z1390 u75 75) u89 89) 91) u92 92) u123 123)
  have u83 := (R (R (R u91 (R (R Z1391 u75 75) u89 89) 91) u92 92) u123 123)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u95 (R u93 (R u91 Z1580 91) 93) 95)
  have u87 := (R u95 (R u93 (R u91 Z1590 91) 93) 95)
  have u79 := (R u95 (R u93 (R u91 Z1591 91) 93) 95)
  have u127 := (R u95 (R u93 (R u91 Z1592 91) 93) 95)
  have u3 := (R (R Z3937 u63 63) u127 127)
  have u67 := (R (R Z3938 u63 63) u127 127)
  have u32 := (R (R (R Z4078 u63 63) u96 96) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u39 := (R (R Z4130 u63 63) u127 127)
  have u103 := (R (R Z4131 u63 63) u127 127)
  have u72 := (R (R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87) u103 103)
  have u8 := (R u72 Z334 72)
  have u19 := (R u83 Z917 83)
  have good : Claims4 f s1798905 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u101 Z1934 101),(R Z3179 u58 58),(R u1 Z6 1)⟩,⟨Z477,Z2265,Z3619,Z477⟩,⟨Z887,(R Z2563 u58 58),Z3879,Z887⟩,⟨Z1414,Z2773,Z1414,Z1414⟩⟩,⟨⟨Z157,(R u57 Z2080 57),Z3302,Z157⟩,⟨Z572,Z2339,Z3690,Z572⟩,⟨Z970,Z2651,Z4011,Z970⟩,⟨Z1546,(R (R Z2830 u39 39) u63 63),Z1546,Z1546⟩⟩,⟨⟨(R u72 (R u71 Z365 71) 72),(R (R Z2217 u105 105) u123 123),Z3337,(R u72 (R u71 Z365 71) 72)⟩,⟨Z701,Z2371,Z3776,Z701⟩,⟨Z1182,Z2667,Z4155,Z1182⟩,⟨Z1752,(R u57 Z2923 57),Z1752,Z1752⟩⟩,⟨⟨Z444,Z2238,Z3488,Z444⟩,⟨Z811,Z2458,Z3833,Z811⟩,⟨(R Z1310 u58 58),(R u37 Z2706 37),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z1866,(R u122 (R u121 Z2982 121) 122),Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z2011,(R u122 Z3201 122),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z481,Z2269,Z3644,Z481⟩,⟨Z901,(R Z2590 u113 113),(R (R Z3959 u63 63) u127 127),Z901⟩,⟨(R u32 Z1511 32),Z2783,(R u32 Z1511 32),(R u32 Z1511 32)⟩⟩,⟨⟨(R u72 Z178 72),Z2135,(R (R Z3313 u96 96) u127 127),(R u72 Z178 72)⟩,⟨(R (R Z595 u75 75) u92 92),Z2343,Z3710,(R (R Z595 u75 75) u92 92)⟩,⟨Z996,Z2655,Z4029,Z996⟩,⟨(R u32 Z1632 32),Z2859,(R u32 Z1632 32),(R u32 Z1632 32)⟩⟩,⟨⟨(R u72 (R u71 Z369 71) 72),Z2223,Z3353,(R u72 (R u71 Z369 71) 72)⟩,⟨(R u7 Z710 7),Z2376,Z3783,(R u7 Z710 7)⟩,⟨(R u32 Z1193 32),Z2682,Z4160,(R u32 Z1193 32)⟩,⟨Z1765,(R u57 Z2927 57),Z1765,Z1765⟩⟩,⟨⟨Z454,Z2242,Z3515,Z454⟩,⟨Z866,Z2485,Z3860,Z866⟩,⟨(R Z1314 u58 58),Z2753,(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z1870,(R u57 Z3013 57),Z1870,Z1870⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z2034 u8 8) u39 39),Z3276,(R u1 Z45 1)⟩,⟨Z491,(R u101 Z2304 101),Z3653,Z491⟩,⟨Z907,(R Z2618 u19 19),Z3981,Z907⟩,⟨(R u32 Z1516 32),Z2792,(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩,⟨⟨(R u72 Z184 72),(R Z2142 u58 58),Z3318,(R u72 Z184 72)⟩,⟨(R (R Z625 u5 5) u29 29),Z2349,Z3716,(R (R Z625 u5 5) u29 29)⟩,⟨(R u93 Z1058 93),Z2659,Z4109,(R u93 Z1058 93)⟩,⟨Z1726,Z2884,Z1726,Z1726⟩⟩,⟨⟨(R u1 Z389 1),Z2227,Z3386,(R u1 Z389 1)⟩,⟨(R u32 Z764 32),Z2389,Z3810,(R u32 Z764 32)⟩,⟨(R Z1205 u8 8),Z2689,(R (R Z4164 u63 63) u127 127),(R Z1205 u8 8)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),(R u122 (R u121 Z2974 121) 122),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩⟩,⟨⟨Z459,Z2254,Z3564,Z459⟩,⟨Z875,(R u57 Z2493 57),Z3864,Z875⟩,⟨(R u32 Z1406 32),Z2762,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u101 Z1901 101),(R Z3074 u58 58),(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u57 Z2067 57),(R u32 Z3280 32),(R u65 Z70 65)⟩,⟨Z546,Z2330,Z3665,Z546⟩,⟨(R u83 Z947 83),Z2647,Z3995,(R u83 Z947 83)⟩,⟨(R u93 Z1534 93),Z2797,(R u93 Z1534 93),(R u93 Z1534 93)⟩⟩,⟨⟨(R u72 Z288 72),(R Z2165 u105 105),Z3327,(R u72 Z288 72)⟩,⟨Z652,Z2365,Z3759,Z652⟩,⟨Z1126,Z2663,Z4151,Z1126⟩,⟨Z1732,(R u57 Z2919 57),Z1732,Z1732⟩⟩,⟨⟨(R u65 Z418 65),Z2234,Z3427,(R u65 Z418 65)⟩,⟨(R u72 Z795 72),(R (R (R Z2432 u79 79) u103 103) u127 127),Z3821,(R u72 Z795 72)⟩,⟨(R u72 Z1227 72),Z2693,(R u72 Z1227 72),(R u72 Z1227 72)⟩,⟨Z1839,(R u122 (R u121 Z2978 121) 122),Z1839,Z1839⟩⟩,⟨⟨Z469,Z2259,Z3570,Z469⟩,⟨Z880,Z2541,Z3874,Z880⟩,⟨Z1410,Z2767,Z1410,Z1410⟩,⟨(R u37 Z1910 37),(R (R Z3103 u92 92) u123 123),(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u101 Z1937 101),(R Z3180 u58 58),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z478,Z2266,Z3620,Z478⟩,⟨Z891,(R Z2565 u58 58),Z3881,Z891⟩,⟨(R u95 (R u93 Z1487 93) 95),Z2776,(R u95 (R u93 Z1487 93) 95),(R u95 (R u93 Z1487 93) 95)⟩⟩,⟨⟨Z161,Z2117,Z3304,Z161⟩,⟨Z583,Z2340,Z3691,Z583⟩,⟨Z982,Z2652,Z4013,Z982⟩,⟨(R u32 (R Z1628 u31 31) 32),Z2833,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩⟩,⟨⟨(R u72 (R u71 Z366 71) 72),(R (R (R Z2219 u75 75) u105 105) u123 123),Z3339,(R u72 (R u71 Z366 71) 72)⟩,⟨Z702,Z2373,Z3778,Z702⟩,⟨(R u32 Z1184 32),Z2674,Z4156,(R u32 Z1184 32)⟩,⟨Z1753,(R u57 Z2924 57),Z1753,Z1753⟩⟩,⟨⟨Z446,Z2239,Z3509,Z446⟩,⟨(R u83 (R u65 Z840 65) 83),Z2460,Z3854,(R u83 (R u65 Z840 65) 83)⟩,⟨(R Z1311 u58 58),Z2722,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z1867,(R u122 Z2998 122),Z1867,Z1867⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2025,(R Z3208 u125 125),(R u1 Z38 1)⟩,⟨Z482,Z2270,Z3645,Z482⟩,⟨Z902,Z2594,Z3962,Z902⟩,⟨(R u32 Z1512 32),Z2786,(R u32 Z1512 32),(R u32 Z1512 32)⟩⟩,⟨⟨(R u72 Z179 72),(R Z2138 u58 58),(R (R Z3314 u96 96) u127 127),(R u72 Z179 72)⟩,⟨(R (R Z596 u75 75) u92 92),Z2345,Z3712,(R (R Z596 u75 75) u92 92)⟩,⟨(R Z1022 u92 92),Z2656,Z4030,(R Z1022 u92 92)⟩,⟨Z1712,Z2869,Z1712,Z1712⟩⟩,⟨⟨(R u72 (R u71 Z370 71) 72),Z2224,Z3382,(R u72 (R u71 Z370 71) 72)⟩,⟨(R u7 Z723 7),Z2382,Z3784,(R u7 Z723 7)⟩,⟨Z1195,Z2683,(R (R Z4161 u63 63) u127 127),Z1195⟩,⟨Z1773,(R u57 Z2928 57),Z1773,Z1773⟩⟩,⟨⟨Z455,Z2243,Z3524,Z455⟩,⟨Z868,Z2486,Z3861,Z868⟩,⟨(R u122 Z1334 122),Z2754,(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3052,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2054,(R u32 Z3277 32),(R u65 Z63 65)⟩,⟨Z494,(R u101 Z2311 101),Z3658,Z494⟩,⟨Z909,(R u83 Z2630 83),Z3987,Z909⟩,⟨Z1518,Z2793,Z1518,Z1518⟩⟩,⟨⟨(R u72 Z185 72),(R Z2143 u58 58),Z3319,(R u72 Z185 72)⟩,⟨(R u93 Z631 93),Z2358,Z3752,(R u93 Z631 93)⟩,⟨(R (R Z1072 u69 69) u87 87),Z2660,(R (R Z4113 u63 63) u127 127),(R (R Z1072 u69 69) u87 87)⟩,⟨Z1727,Z2908,Z1727,Z1727⟩⟩,⟨⟨(R u1 Z395 1),Z2229,Z3388,(R u1 Z395 1)⟩,⟨(R u32 Z770 32),(R (R Z2406 u39 39) u63 63),Z3813,(R u32 Z770 32)⟩,⟨(R u72 Z1220 72),Z2690,Z4165,(R u72 Z1220 72)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),(R u122 (R u121 Z2975 121) 122),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩⟩,⟨⟨Z460,Z2255,Z3566,Z460⟩,⟨Z877,(R u57 Z2497 57),Z3866,Z877⟩,⟨(R u32 Z1407 32),Z2764,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z3075 u58 58),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u57 Z2070 57),(R u32 Z3282 32),(R u65 Z71 65)⟩,⟨Z559,Z2332,Z3668,Z559⟩,⟨(R u91 (R u83 Z952 83) 91),Z2648,Z3996,(R u91 (R u83 Z952 83) 91)⟩,⟨(R u93 Z1535 93),Z2798,(R u93 Z1535 93),(R u93 Z1535 93)⟩⟩,⟨⟨Z290,Z2170,Z3331,Z290⟩,⟨Z675,Z2368,Z3762,Z675⟩,⟨Z1127,Z2664,(R (R Z4152 u63 63) u127 127),Z1127⟩,⟨(R Z1734 u33 33),(R u57 Z2920 57),(R Z1734 u33 33),(R Z1734 u33 33)⟩⟩,⟨⟨(R (R (R Z436 u75 75) u89 89) u105 105),Z2235,Z3439,(R (R (R Z436 u75 75) u89 89) u105 105)⟩,⟨Z797,(R (R (R Z2434 u79 79) u103 103) u127 127),Z3823,Z797⟩,⟨(R u57 Z1244 57),Z2695,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1842,(R u122 (R u121 Z2979 121) 122),Z1842,Z1842⟩⟩,⟨⟨Z470,Z2260,Z3613,Z470⟩,⟨Z881,Z2554,Z3875,Z881⟩,⟨(R u32 Z1411 32),Z2768,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u37 Z1911 37),(R u57 Z3110 57),(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u101 Z1939 101),(R Z3181 u58 58),(R u65 Z22 65)⟩,⟨Z479,Z2267,Z3632,Z479⟩,⟨Z895,(R Z2566 u58 58),Z3940,Z895⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),Z2777,(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩⟩,⟨⟨(R (R Z163 u3 3) u8 8),Z2126,Z3307,(R (R Z163 u3 3) u8 8)⟩,⟨(R (R Z593 u75 75) u92 92),Z2341,Z3707,(R (R Z593 u75 75) u92 92)⟩,⟨(R Z992 u19 19),Z2653,(R (R Z4016 u63 63) u127 127),(R Z992 u19 19)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R (R Z2857 u87 87) u103 103) u127 127),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩⟩,⟨⟨(R u72 (R u71 Z367 71) 72),(R (R (R Z2220 u75 75) u105 105) u123 123),Z3351,(R u72 (R u71 Z367 71) 72)⟩,⟨Z703,Z2374,Z3780,Z703⟩,⟨(R u32 Z1187 32),Z2678,(R (R Z4157 u63 63) u127 127),(R u32 Z1187 32)⟩,⟨Z1754,(R u57 Z2925 57),Z1754,Z1754⟩⟩,⟨⟨Z450,Z2240,Z3510,Z450⟩,⟨(R u83 (R u65 Z849 65) 83),Z2461,Z3858,(R u83 (R u65 Z849 65) 83)⟩,⟨(R Z1312 u58 58),(R u101 Z2729 101),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z1868,(R u57 Z3001 57),Z1868,Z1868⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2028,Z3264,(R u1 Z39 1)⟩,⟨Z483,Z2275,Z3651,Z483⟩,⟨Z903,Z2615,Z3978,Z903⟩,⟨(R u32 Z1513 32),Z2788,(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩,⟨⟨Z181,(R Z2140 u58 58),(R (R Z3315 u96 96) u127 127),Z181⟩,⟨(R (R Z597 u75 75) u92 92),Z2346,Z3713,(R (R Z597 u75 75) u92 92)⟩,⟨(R (R Z1044 u5 5) u29 29),Z2657,Z4031,(R (R Z1044 u5 5) u29 29)⟩,⟨Z1723,Z2875,Z1723,Z1723⟩⟩,⟨⟨(R u72 Z386 72),Z2225,Z3384,(R u72 Z386 72)⟩,⟨Z758,Z2383,Z3789,Z758⟩,⟨(R u32 Z1197 32),Z2686,Z4162,(R u32 Z1197 32)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R u57 Z2929 57) u58 58),(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R (R Z1787 u3 3) u33 33) u39 39)⟩⟩,⟨⟨Z456,Z2251,Z3547,Z456⟩,⟨Z869,Z2487,Z3862,Z869⟩,⟨(R (R Z1335 u89 89) u92 92),Z2755,(R (R Z1335 u89 89) u92 92),(R (R Z1335 u89 89) u92 92)⟩,⟨(R u101 Z1891 101),Z3069,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u72 Z2055 72),Z3278,(R u65 Z64 65)⟩,⟨(R (R Z514 u3 3) u27 27),(R u101 Z2317 101),Z3661,(R (R Z514 u3 3) u27 27)⟩,⟨Z914,(R u83 Z2639 83),Z3993,Z914⟩,⟨Z1519,Z2794,Z1519,Z1519⟩⟩,⟨⟨Z187,Z2154,Z3321,Z187⟩,⟨(R u93 Z635 93),Z2359,Z3754,(R u93 Z635 93)⟩,⟨Z1076,Z2661,(R (R Z4139 u63 63) u127 127),Z1076⟩,⟨Z1728,Z2910,Z1728,Z1728⟩⟩,⟨⟨(R u1 Z398 1),Z2231,Z3412,(R u1 Z398 1)⟩,⟨(R u32 Z774 32),(R (R Z2408 u39 39) u63 63),Z3816,(R u32 Z774 32)⟩,⟨Z1221,Z2691,(R (R Z4166 u63 63) u127 127),Z1221⟩,⟨Z1818,(R u122 (R u121 Z2976 121) 122),Z1818,Z1818⟩⟩,⟨⟨Z462,Z2256,Z3568,Z462⟩,⟨Z878,(R u57 Z2499 57),Z3868,Z878⟩,⟨Z1408,Z2765,Z1408,Z1408⟩,⟨(R u37 Z1906 37),(R Z3076 u58 58),(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩⟩,⟨⟨⟨Z87,(R u57 Z2074 57),(R u32 Z3283 32),Z87⟩,⟨Z569,Z2333,Z3670,Z569⟩,⟨(R u91 (R u83 Z958 83) 91),Z2649,Z3997,(R u91 (R u83 Z958 83) 91)⟩,⟨(R u93 Z1536 93),Z2799,(R u93 Z1536 93),(R u93 Z1536 93)⟩⟩,⟨⟨(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u39 39),Z2191,Z3333,(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u39 39)⟩,⟨Z685,Z2369,Z3763,Z685⟩,⟨Z1128,Z2665,Z4153,Z1128⟩,⟨Z1749,(R u57 Z2921 57),Z1749,Z1749⟩⟩,⟨⟨Z440,Z2236,Z3443,Z440⟩,⟨(R u72 Z799 72),Z2435,Z3829,(R u72 Z799 72)⟩,⟨(R u57 Z1245 57),Z2700,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1843,(R u122 (R u121 Z2980 121) 122),Z1843,Z1843⟩⟩,⟨⟨Z472,Z2262,Z3615,Z472⟩,⟨Z882,Z2560,Z3876,Z882⟩,⟨(R u32 Z1412 32),Z2770,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u37 Z1913 37),(R u57 Z3111 57),(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1957,(R Z3184 u58 58),(R u65 Z31 65)⟩,⟨Z480,Z2268,Z3635,Z480⟩,⟨Z897,(R Z2567 u58 58),Z3953,Z897⟩,⟨Z1500,Z2781,Z1500,Z1500⟩⟩,⟨⟨(R (R Z164 u3 3) u8 8),Z2130,(R (R Z3312 u96 96) u127 127),(R (R Z164 u3 3) u8 8)⟩,⟨(R Z594 u75 75),Z2342,Z3708,(R Z594 u75 75)⟩,⟨(R Z994 u19 19),Z2654,Z4028,(R Z994 u19 19)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R (R (R Z2858 u87 87) u103 103) u127 127),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩⟩,⟨⟨(R u72 (R u71 Z368 71) 72),(R (R (R Z2222 u75 75) u105 105) u123 123),Z3352,(R u72 (R u71 Z368 71) 72)⟩,⟨Z704,Z2375,Z3782,Z704⟩,⟨(R u32 Z1191 32),Z2679,Z4158,(R u32 Z1191 32)⟩,⟨(R Z1763 u97 97),(R u57 Z2926 57),(R Z1763 u97 97),(R Z1763 u97 97)⟩⟩,⟨⟨Z452,Z2241,Z3512,Z452⟩,⟨Z864,Z2482,Z3859,Z864⟩,⟨(R Z1313 u58 58),(R (R Z2748 u113 113) u125 125),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z1869,(R u57 Z3002 57),Z1869,Z1869⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z2033 u8 8) u39 39),Z3275,(R u1 Z44 1)⟩,⟨Z484,(R u37 Z2278 37),Z3652,Z484⟩,⟨Z905,(R Z2616 u19 19),(R (R Z3979 u63 63) u127 127),Z905⟩,⟨(R u32 Z1515 32),Z2790,(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩,⟨⟨Z182,(R Z2141 u58 58),Z3317,Z182⟩,⟨(R Z598 u92 92),Z2348,Z3715,(R Z598 u92 92)⟩,⟨(R u93 Z1054 93),Z2658,(R (R Z4033 u63 63) u127 127),(R u93 Z1054 93)⟩,⟨Z1724,Z2881,Z1724,Z1724⟩⟩,⟨⟨Z387,Z2226,Z3385,Z387⟩,⟨(R u32 Z761 32),Z2386,Z3801,(R u32 Z761 32)⟩,⟨(R u32 Z1200 32),Z2688,Z4163,(R u32 Z1200 32)⟩,⟨Z1799,(R u122 (R u121 Z2973 121) 122),Z1799,Z1799⟩⟩,⟨⟨Z457,Z2253,Z3563,Z457⟩,⟨Z873,(R u57 Z2490 57),Z3863,Z873⟩,⟨(R u32 Z1405 32),Z2758,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u101 Z1892 101),(R Z3073 u58 58),(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u72 Z2056 72),(R u32 Z3279 32),(R u65 Z69 65)⟩,⟨(R (R Z519 u3 3) u27 27),Z2329,Z3663,(R (R Z519 u3 3) u27 27)⟩,⟨(R u91 (R u83 Z945 83) 91),(R (R Z2641 u113 113) u123 123),Z3994,(R u91 (R u83 Z945 83) 91)⟩,⟨(R u93 Z1532 93),Z2795,(R u93 Z1532 93),(R u93 Z1532 93)⟩⟩,⟨⟨(R u72 Z287 72),(R u122 Z2155 122),Z3322,(R u72 Z287 72)⟩,⟨(R (R Z647 u69 69) u79 79),Z2362,Z3756,(R (R Z647 u69 69) u79 79)⟩,⟨Z1123,Z2662,(R (R Z4146 u63 63) u127 127),Z1123⟩,⟨Z1729,Z2911,Z1729,Z1729⟩⟩,⟨⟨(R u1 Z401 1),Z2233,Z3424,(R u1 Z401 1)⟩,⟨(R u32 Z777 32),Z2409,Z3818,(R u32 Z777 32)⟩,⟨(R u72 Z1224 72),Z2692,(R (R Z4167 u63 63) u127 127),(R u72 Z1224 72)⟩,⟨Z1833,(R u122 (R u121 Z2977 121) 122),Z1833,Z1833⟩⟩,⟨⟨Z467,Z2258,Z3569,Z467⟩,⟨Z879,(R u57 Z2503 57),Z3873,Z879⟩,⟨Z1409,Z2766,Z1409,Z1409⟩,⟨(R u37 Z1908 37),(R Z3078 u58 58),(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩⟩,⟨⟨⟨Z141,(R u57 Z2076 57),Z3301,Z141⟩,⟨Z571,Z2335,Z3689,Z571⟩,⟨(R (R u83 (R Z966 u67 67) 83) u87 87),Z2650,(R (R Z3998 u63 63) u127 127),(R (R u83 (R Z966 u67 67) 83) u87 87)⟩,⟨Z1543,Z2807,Z1543,Z1543⟩⟩,⟨⟨(R u72 (R u71 Z362 71) 72),Z2194,Z3335,(R u72 (R u71 Z362 71) 72)⟩,⟨Z699,Z2370,Z3775,Z699⟩,⟨(R u7 Z1139 7),Z2666,Z4154,(R u7 Z1139 7)⟩,⟨Z1750,(R u57 Z2922 57),Z1750,Z1750⟩⟩,⟨⟨Z443,Z2237,Z3458,Z443⟩,⟨(R u72 Z802 72),Z2437,Z3830,(R u72 Z802 72)⟩,⟨Z1288,(R u37 Z2703 37),Z1288,Z1288⟩,⟨Z1865,(R u122 (R u121 Z2981 121) 122),Z1865,Z1865⟩⟩,⟨⟨Z473,Z2264,Z3616,Z473⟩,⟨Z884,(R Z2562 u58 58),Z3877,Z884⟩,⟨(R u32 Z1413 32),Z2771,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u101 Z1932 101),Z3158,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
