import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2206298 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 126454307012636) (lf 286725) (lf 286725)) (lf 8707709976289488486540) (lf 120960574849172) (lf 14093884494345342271550)) (node (node (lf 3288473613) (lf 1695939) (lf 3288473613) (lf 3288473613)) (lf 94905178124558541550665754) (lf 123710025195735) (lf 3506467)) (node (node (lf 10404368998033204142098) (lf 139653412798566) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1859779) (lf 7181459499) (lf 3424597)) (node (lf 12013854883) (lf 6241755205) (lf 958563) (lf 3506559))) (node (node (node (lf 78582687194285503361908741) (lf 15435874344) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12819226791) (lf 48933972287513) (lf 3227907)) (node (node (lf 10134659219) (lf 17047249022) (lf 10134659219) (lf 10134659219)) (lf 68723839311901) (lf 7181459491) (lf 3440941)) (node (lf 121506572181645) (lf 125908377247941) (lf 68727060930605) (lf 3277151)) (node (lf 15369281669) (lf 909391) (lf 2056371) (lf 13422362631))) (node (node (node (lf 1237127) (lf 131952938975276) (lf 1237127) (lf 1237127)) (lf 132503030849709) (lf 16846119067) (lf 3211535)) (node (node (lf 117108525670533) (lf 15435874383) (lf 117108525670533) (lf 117108525670533)) (lf 4362592303) (lf 107598678076773038304034852) (lf 3326269)) (node (lf 12819112095) (lf 48933703852101) (lf 139104127393965) (lf 3309933)) (node (lf 57727649128457) (lf 6107603027) (lf 8389615707) (lf 16912539772))) (node (node (node (lf 9887797121270329483268) (lf 139650460008506) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1548437) (lf 139103053766813) (lf 3195163)) (node (node (lf 48929945346069) (lf 125358687682646) (lf 48929945346069) (lf 48929945346069)) (lf 139650796044446) (lf 62129454243941) (lf 3424585)) (node (lf 123705863938193) (lf 745539) (lf 132507192090855) (lf 3252619)) (node (lf 102815948431523) (lf 46734814781461) (lf 68727731888189) (lf 16107044888)))) (node (node (node (node (lf 1335429) (lf 11543085096) (lf 1335429) (lf 1335429)) (lf 3288719399) (lf 103367511432038939215151126) (lf 1148555359906676926)) (node (node (lf 82209907429036952849055752) (lf 14362894422) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 9224227824150620029082) (lf 9371954918371161129118) (lf 3309863)) (node (lf 120409073885339) (lf 55531042054213) (lf 15772442795) (lf 3359063)) (node (lf 1351717) (lf 14027432133) (lf 974947) (lf 10469212167))) (node (node (node (lf 10000375941) (lf 102266124582956) (lf 10000375941) (lf 10000375941)) (lf 35737416622121) (lf 6376087635) (lf 3326211)) (node (node (lf 12013723795) (lf 15034024008) (lf 12013723795) (lf 12013723795)) (lf 12685107357) (lf 15772475619) (lf 3359031)) (node (lf 8117414155484147122316) (lf 8412634141899923931268) (lf 68726792233005) (lf 3375461)) (node (lf 3154452519) (lf 1958095) (lf 137454121795762) (lf 14227767303))) (node (node (node (lf 22541666164741) (lf 12482797626) (lf 22541666164741) (lf 22541666164741)) (lf 483379) (lf 51133398294557) (lf 3326223)) (node (node (lf 1237015) (lf 16912449615) (lf 1237015) (lf 1237015)) (lf 69823350956063) (lf 1062975421309026468) (lf 3408193)) (node (lf 12819095703) (lf 99135754527523827993837576) (lf 9298240007367613317292) (lf 3309935)) (node (lf 10920940892388331929608) (lf 14430150867) (lf 8523833403) (lf 327704))) (node (node (node (lf 112711552966797) (lf 647232) (lf 112711552966797) (lf 112711552966797)) (lf 4228276247) (lf 123709890863261) (lf 3375389)) (node (node (lf 18143619751945) (lf 139652339056726) (lf 18143619751945) (lf 18143619751945)) (lf 1441187619047702576) (lf 57731273269289) (lf 3162443)) (node (lf 1335331) (lf 1679555) (lf 1974385) (lf 3375485)) (node (lf 1417261) (lf 102762974726248130400632900) (lf 14020088513050138345532) (lf 94568469331996)))) (node (node (node (node (lf 1335443) (lf 1597480) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 122609976631447) (lf 17114734817)) (node (node (lf 11879456905) (lf 15302418532) (lf 11879456905) (lf 11879456905)) (lf 35738222026797) (lf 15101321377) (lf 3457321)) (node (lf 1286173) (lf 46734412128261) (lf 68727060930667) (lf 3490135)) (node (lf 55528357437477) (lf 15906480325) (lf 1007699) (lf 11543085063))) (node (node (node (lf 13221666949) (lf 109962706092076) (lf 13221666949) (lf 13221666949)) (lf 62125695672361) (lf 104576584825608357357961242) (lf 3514795)) (node (node (lf 46730922074131) (lf 138551887888456) (lf 46730922074131) (lf 46730922074131)) (lf 16980091053) (lf 1876069) (lf 3506487)) (node (lf 4228128799) (lf 98530627489893313900199942) (lf 130307900350637) (lf 3539301)) (node (lf 127005338427555) (lf 62127843385361) (lf 8523800679) (lf 1835015))) (node (node (node (lf 40133852274697) (lf 13893058618) (lf 40133852274697) (lf 40133852274697)) (lf 1532083) (lf 68725718556701) (lf 3490067)) (node (node (lf 5838675991) (lf 117661971955796) (lf 5838675991) (lf 5838675991)) (lf 69823216705583) (lf 108203214782563847118798886) (lf 3547567)) (node (lf 1318945) (lf 114362699792580) (lf 62129856929839) (lf 3441009)) (node (lf 58827026571307) (lf 14430134419) (lf 16980598971) (lf 548888))) (node (node (node (lf 1302673) (lf 1835072) (lf 1302673) (lf 1302673)) (lf 1396149972701069334) (lf 9298167940976811344076) (lf 3178785)) (node (node (lf 10330573011789929414664) (lf 16913268860) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1597507) (lf 62129453998121) (lf 3293515)) (node (lf 2886000675) (lf 1925327) (lf 13577312605488510992432) (lf 3473789)) (node (lf 97318390292621) (lf 102762974726246480931749908) (lf 1139548160517701820) (lf 13087506460)))) (node (node (node (node (lf 1089541) (lf 14227767336) (lf 1089541) (lf 1089541)) (lf 16040468655) (lf 118211594469526) (lf 139654890127584)) (node (node (lf 14027202705) (lf 16107724912) (lf 14027202705) (lf 14027202705)) (lf 68723570860077) (lf 1859683) (lf 3309867)) (node (lf 88521223397517) (lf 117111747322053) (lf 68727060930661) (lf 3490139)) (node (lf 125905692565667) (lf 15906480269) (lf 679987) (lf 524295))) (node (node (node (lf 188423) (lf 117659287601196) (lf 188423) (lf 188423)) (lf 62126769446953) (lf 14967070931) (lf 3326217)) (node (node (lf 10537312403) (lf 1835087) (lf 10537312403) (lf 10537312403)) (lf 1564735) (lf 107598678076773038304280612) (lf 3440955)) (node (lf 6375596059) (lf 7896134315035445444742) (lf 132507057627309) (lf 3457383)) (node (lf 26940786663433) (lf 132505178546321) (lf 974935) (lf 15436144742))) (node (node (node (lf 1155085) (lf 125356808634426) (lf 1155085) (lf 1155085)) (lf 12550824083) (lf 123709890978005) (lf 3424537)) (node (node (lf 117657878806662) (lf 131955623329876) (lf 117657878806662) (lf 117657878806662)) (lf 96114251527134608856825886) (lf 130857387704486) (lf 3227975)) (node (lf 35736342700049) (lf 114362699776136) (lf 69826438324327) (lf 3359091)) (node (lf 10994736881380318601250) (lf 48933972369477) (lf 16846250171) (lf 14362001432))) (node (node (node (lf 1695903) (lf 16912449600) (lf 1695903) (lf 1695903)) (lf 1396180759831953430) (lf 69825364418591) (lf 3359011)) (node (node (lf 32437673631771) (lf 138553766936676) (lf 32437673631771) (lf 32437673631771)) (lf 811075) (lf 7315742819) (lf 3244369)) (node (lf 11208532131) (lf 1679437) (lf 16175194349) (lf 3383707)) (node (lf 130304007577741) (lf 121510330671253) (lf 14093884496544902529118) (lf 116558702215196))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131951865233436) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8707709974640019669132) (lf 1761367) (lf 17114816751)) (node (node (lf 5435957261) (lf 14227767363) (lf 5435957261) (lf 5435957261)) (lf 94905178124557991190806554) (lf 140202833862871) (lf 3522851)) (node (node (lf 10404369013426501148690) (lf 138554572243056) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1613893) (lf 16040960235) (lf 3473749)) (node (lf 15235080355) (lf 7315497029) (lf 958547) (lf 3539327))) (node (node (node (lf 10000343173) (lf 16107044904) (lf 10000343173) (lf 10000343173)) (lf 16040452263) (lf 1549287205854937160) (lf 3252619)) (node (node (lf 10403094675) (lf 13422420040) (lf 10403094675) (lf 10403094675)) (lf 68723570745373) (lf 15504023779) (lf 3457325)) (node (lf 6936696433977169445004) (lf 125907840311429) (lf 68726792429645) (lf 3318163)) (node (lf 1026915284114751620) (lf 1712335) (lf 1859795) (lf 13422878792))) (node (node (node (lf 1368199) (lf 138550008840236) (lf 1368199) (lf 1368199)) (lf 132503030833297) (lf 9224371956933029675162) (lf 3244303)) (node (node (lf 14295474325) (lf 15436734566) (lf 14295474325) (lf 14295474325)) (lf 4362592287) (lf 129757741859012) (lf 3277119)) (node (lf 10671579287) (lf 44535120437257) (lf 9298240007368016167116) (lf 3211631)) (node (lf 10920688686960707141640) (lf 5704933395) (lf 8389615675) (lf 17046683655))) (node (node (node (lf 9887797121271134814221) (lf 548928) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 1351829) (lf 123709890928845) (lf 3244315)) (node (node (lf 18143619768329) (lf 126458199326806) (lf 18143619768329) (lf 18143619768329)) (lf 139650795946142) (lf 57731273498697) (lf 3457353)) (node (lf 123156108132508) (lf 876635) (lf 140203907735783) (lf 3449251)) (node (lf 129204227498147) (lf 51133264076821) (lf 14020088513050675347548) (lf 16912449560)))) (node (node (node (node (lf 1597573) (lf 12482723880) (lf 1597573) (lf 1597573)) (lf 4228259887) (lf 103367511405016791359471638) (lf 2089213)) (node (node (lf 9731940489) (lf 1835075) (lf 9731940489) (lf 9731940489)) (lf 9224227824150619963546) (lf 9371950412022486253726) (lf 3375401)) (node (lf 120409073868947) (lf 46734143692805) (lf 9224444023324234498218) (lf 3408215)) (node (lf 24741763391523) (lf 14832771277) (lf 974931) (lf 10470088732))) (node (node (node (lf 11074117765) (lf 11543248940) (lf 11074117765) (lf 11074117765)) (lf 62125695688745) (lf 6376087579) (lf 3350935)) (node (node (lf 14161240211) (lf 125357748158536) (lf 14161240211) (lf 14161240211)) (lf 16980091067) (lf 15504007331) (lf 3408183)) (node (lf 8117414157133615890572) (lf 8412670172895966150788) (lf 110016382146554406048989228) (lf 3391845)) (node (lf 6912548903) (lf 1712209) (lf 8389566565) (lf 14228185172))) (node (node (node (lf 40133852209157) (lf 13087752250) (lf 40133852209157) (lf 40133852209157)) (lf 417827) (lf 68725718605853) (lf 3457297)) (node (node (lf 17044108140563) (lf 16913129596) (lf 17044108140563) (lf 17044108140563)) (lf 4228341807) (lf 129757741613220) (lf 3440961)) (node (lf 14966579351) (lf 99135754527527676485877768) (lf 1957999) (lf 3342703)) (node (lf 10920940892388331913224) (lf 14698586323) (lf 8255266875) (lf 11543085080))) (node (node (node (lf 918828891648401540) (lf 1695808) (lf 918828891648401540) (lf 918828891648401540)) (lf 3422871575) (lf 121510330736797) (lf 3391773)) (node (node (lf 48930482233353) (lf 15302656100) (lf 48930482233353) (lf 48930482233353)) (lf 1441187619047702560) (lf 62129454227529) (lf 3195211)) (node (lf 2617548835) (lf 1794253) (lf 62129856946281) (lf 3391869)) (node (lf 90673421238059478307651620) (lf 102762089264516544363790356) (lf 14020088509751603462204) (lf 102265050841116)))) (node (node (node (node (lf 1597587) (lf 13422362664) (lf 1597587) (lf 1597587)) (lf 11879702699) (lf 118211661586583) (lf 2072817)) (node (node (lf 14026940553) (lf 15435874371) (lf 14026940553) (lf 14026940553)) (lf 35738222026781) (lf 15101305041) (lf 3506473)) (node (lf 85837127663781805736280084) (lf 55531042021381) (lf 68726792478821) (lf 3539287)) (node (lf 55528088969221) (lf 13758931085) (lf 1007667) (lf 11543830572))) (node (node (node (lf 13221798021) (lf 11543371820) (lf 13221798021) (lf 13221798021)) (lf 35737416605713) (lf 14967087323) (lf 3547567)) (node (node (lf 15944596496389) (lf 139651399532616) (lf 15944596496389) (lf 15944596496389)) (lf 16980091037) (lf 55531981545509) (lf 3522871)) (node (lf 6375612447) (lf 98531217785703672605851654) (lf 139104127639725) (lf 3359079)) (node (lf 95668720124038) (lf 12396716465226540220488) (lf 8523800663) (lf 1835143))) (node (node (node (lf 40134926082057) (lf 116560715481146) (lf 40134926082057) (lf 40134926082057)) (lf 1466531) (lf 68725718491165) (lf 3277079)) (node (node (lf 84023517438318590189256710) (lf 15034122324) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 69823216705567) (lf 108203214755541699262988326) (lf 3178821)) (node (lf 35736342749209) (lf 936859236700815496) (lf 69826572574823) (lf 3457393)) (node (lf 32438613270563) (lf 14698569875) (lf 17114816747) (lf 1597464))) (node (node (node (lf 1433745) (lf 15301640256) (lf 1433745) (lf 1433745)) (lf 1396180759832051750) (lf 1826911) (lf 3244321)) (node (node (lf 10330573015638421454856) (lf 17047486590) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 565315) (lf 13282160193960349040712) (lf 3342667)) (node (lf 6644097059) (lf 1794243) (lf 13577312605488510795824) (lf 3506557)) (node (lf 95119232770189) (lf 102762974726248130400518164) (lf 2089087) (lf 109961632350236)))) (node (node (node (node (lf 2483101701) (lf 14362001448) (lf 2483101701) (lf 2483101701)) (lf 11745452199) (lf 122060220711062) (lf 3162371)) (node (node (lf 1204243) (lf 16912449603) (lf 1204243) (lf 1204243)) (lf 68723570860061) (lf 6913040483) (lf 3326251)) (node (lf 86322065875085) (lf 125908377215173) (lf 62129722662989) (lf 3277149)) (node (lf 15369281699) (lf 663631) (lf 111830139851395718072385586) (lf 1105984))) (node (node (node (lf 319495) (lf 15033794604) (lf 319495) (lf 319495)) (lf 62125695639569) (lf 16846151899) (lf 3178765)) (node (node (lf 117108525670547) (lf 1835215) (lf 117108525670547) (lf 117108525670547)) (lf 4362592315) (lf 107598382910851810972958756) (lf 3522875)) (node (lf 6375596055) (lf 8486430125394151096454) (lf 139104127590605) (lf 3506535)) (node (lf 26940786647049) (lf 8855378520966094717072) (lf 2056315) (lf 16107044871))) (node (node (node (lf 24740152582149) (lf 126456320278586) (lf 24740152582149) (lf 24740152582149)) (lf 1466533) (lf 123709890977949) (lf 3473689)) (node (node (lf 117658348609670) (lf 138552693194836) (lf 117658348609670) (lf 117658348609670)) (lf 140200551866543) (lf 127008761233574) (lf 3342663)) (node (lf 10625473221738958618640) (lf 630851) (lf 69826438291503) (lf 3391859)) (node (lf 96218878664867) (lf 48933972369429) (lf 16846119099) (lf 1835032))) (node (node (node (lf 1695919) (lf 17046683712) (lf 1695919) (lf 1695919)) (lf 1531963) (lf 12913148743045081579550) (lf 3391779)) (node (node (lf 32437539397651) (lf 139653278580836) (lf 32437539397651) (lf 32437539397651)) (lf 1614019) (lf 7315742763) (lf 3342673)) (node (lf 11476967587) (lf 5436448837) (lf 16175177937) (lf 3408255)) (node (lf 130303739076749) (lf 120960574963908) (lf 14093884496544902529086) (lf 117658213859356))))) (node (node (node (node (node (lf 1106053) (lf 138548935098396) (lf 1106053) (lf 1106053)) (lf 8707709976289488437388) (lf 52232775720983) (lf 17114718431)) (node (node (lf 3288473609) (lf 14228676692) (lf 3288473609) (lf 3288473609)) (lf 7010609527555859234970) (lf 123710025162911) (lf 3309861)) (node (node (lf 102815008792731) (lf 139654083887216) (lf 102815008792731) (lf 102815008792731)) (lf 46734412161093) (lf 16846266603) (lf 3490133)) (node (lf 15235113123) (lf 5167947789) (lf 958515) (lf 196615))) (node (node (node (lf 11074084997) (lf 16912449576) (lf 11074084997) (lf 11074084997)) (lf 16040583343) (lf 6376104027) (lf 3285391)) (node (node (lf 14161191059) (lf 116561655005256) (lf 14161191059) (lf 14161191059)) (lf 11658900734477227884572) (lf 15772459235) (lf 3522861)) (node (lf 8117414157133615939732) (lf 125908377182341) (lf 68726792429613) (lf 3342687)) (node (lf 1368103) (lf 1695943) (lf 1859763) (lf 1695751))) (node (node (node (lf 1630343) (lf 139649520484396) (lf 1630343) (lf 1630343)) (lf 131953275027600) (lf 1810525) (lf 3260687)) (node (node (lf 14295408773) (lf 16107044943) (lf 14295408773) (lf 14295408773)) (lf 8523358271) (lf 129757741858980) (lf 3350935)) (node (lf 12819095707) (lf 48933703852041) (lf 9298240007368016167084) (lf 3244399)) (node (lf 10920940892388331929636) (lf 6107619411) (lf 8523833451) (lf 17046757502))) (node (node (node (lf 95118293082253) (lf 1597504) (lf 95118293082253) (lf 95118293082253)) (lf 12684927125) (lf 139103322218709) (lf 3277083)) (node (node (lf 48930482233367) (lf 131955757547606) (lf 48930482233367) (lf 48930482233367)) (lf 35738356162593) (lf 57731273498665) (lf 3490121)) (node (lf 123156108132496) (lf 12175328519692063703106) (lf 140203773485287) (lf 3187075)) (node (lf 129205167038635) (lf 48933972254741) (lf 14020088513050675347516) (lf 17046683672)))) (node (node (node (node (lf 1204359) (lf 524328) (lf 1204359) (lf 1204359)) (lf 7449485359) (lf 103367511432038939215052822) (lf 2089201)) (node (node (lf 10805715085) (lf 1835203) (lf 10805715085) (lf 10805715085)) (lf 9224218816401005428890) (lf 15101321437) (lf 3408169)) (node (lf 981871590655615122) (lf 55530236715013) (lf 1941613) (lf 3424599)) (node (lf 55528088969251) (lf 15906513101) (lf 974899) (lf 327687))) (node (node (node (lf 13221601413) (lf 11543273516) (lf 13221601413) (lf 13221601413)) (lf 62126769446959) (lf 6107586587) (lf 3482023)) (node (node (lf 7748434236364146507923) (lf 126457259802696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103916399599773) (lf 15772442787) (lf 3424567)) (node (lf 1302559) (lf 1630279) (lf 132507057873069) (lf 3424613)) (node (lf 6912598055) (lf 62127843418185) (lf 8389566549) (lf 14362001415))) (node (node (node (lf 40134925950981) (lf 109963645616186) (lf 40134925950981) (lf 40134925950981)) (lf 417811) (lf 68725718556749) (lf 3358995)) (node (node (lf 1677910035) (lf 17046683727) (lf 1677910035) (lf 1677910035)) (lf 4228341791) (lf 1892455) (lf 3473729)) (node (lf 14966841503) (lf 99135754527527676485861384) (lf 62129856929895) (lf 3375473)) (node (lf 1400875) (lf 14295916691) (lf 16980599019) (lf 12482723864))) (node (node (node (lf 139271) (lf 14227767360) (lf 139271) (lf 139271)) (lf 4228177943) (lf 139103053717661) (lf 3440925)) (node (node (lf 10330320810210796666888) (lf 15436873830) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1441187619047604256) (lf 62129454227497) (lf 3244363)) (node (lf 2885984291) (lf 1925325) (lf 62129856946257) (lf 3416479)) (node (lf 90673421238059478307651596) (lf 102762974726248130400632852) (lf 16980599005) (lf 10469507100)))) (node (node (node (node (lf 1597603) (lf 647208) (lf 1597603) (lf 1597603)) (lf 11879702695) (lf 122060220809414) (lf 2072801)) (node (node (lf 11879587985) (lf 15436636262) (lf 11879587985) (lf 11879587985)) (lf 68723839311931) (lf 15101206689) (lf 3522857)) (node (lf 85837127663781805736230924) (lf 97926090784102505085681668) (lf 59930565189677) (lf 3211609)) (node (lf 10773348923200854310916) (lf 15906611405) (lf 811091) (lf 12482723847))) (node (node (node (lf 7231862348606289805445) (lf 13892943916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62126769446957) (lf 16846135515) (lf 3178761)) (node (node (lf 46731190542357) (lf 14227767375) (lf 46731190542357) (lf 46731190542357)) (lf 139100905906333) (lf 59930162274341) (lf 3359035)) (node (lf 2080595991) (lf 98531217821735768159698950) (lf 139104396091621) (lf 3408231)) (node (lf 126455515504774) (lf 12396576851988690042896) (lf 1040503) (lf 15301640199))) (node (node (node (lf 79791760533807327459983364) (lf 117660227125306) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1466515) (lf 12839352759550854397980) (lf 3375385)) (node (node (lf 118208171532435) (lf 125358553464916) (lf 118208171532435) (lf 118208171532435)) (lf 8523341871) (lf 108203214782563297027211302) (lf 3227973)) (node (lf 18143888220177) (lf 110514207752328) (lf 62129856897071) (lf 3482023)) (node (lf 10994736874783114616866) (lf 8043744303020015894674) (lf 17114816731) (lf 1695768))) (node (node (node (lf 1695889) (lf 15435874368) (lf 1695889) (lf 1695889)) (lf 1396180759832051734) (lf 69825364451415) (lf 3277089)) (node (node (lf 10330573015638421438472) (lf 126459138850916) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 581699) (lf 1925227) (lf 3178833)) (node (lf 6644129827) (lf 1925339) (lf 13577312605488242360368) (lf 3539325)) (node (lf 130303739125901) (lf 121510330785989) (lf 69827243663455) (lf 10469629980)))) (node (node (node (node (lf 2483134469) (lf 1835048) (lf 2483134469) (lf 2483134469)) (lf 12819226795) (lf 48934106603545) (lf 3187075)) (node (node (lf 1812127763) (lf 16913031292) (lf 1812127763) (lf 1812127763)) (lf 35738221912093) (lf 7181475939) (lf 3375405)) (node (lf 88521223348365) (lf 117111478853765) (lf 62129722662957) (lf 3162463)) (node (lf 11611185285) (lf 647239) (lf 2056419) (lf 1105987))) (node (node (node (lf 581639) (lf 125355869110316) (lf 581639) (lf 581639)) (lf 62126769446929) (lf 14967070875) (lf 3195149)) (node (node (lf 14295408787) (lf 15301640271) (lf 14295408787) (lf 14295408787)) (lf 35738356244511) (lf 107598678058756990325784612) (lf 3244349)) (node (lf 10805829787) (lf 8486466157489704943750) (lf 139104127590573) (lf 3539303)) (node (lf 57727649128485) (lf 1728595) (lf 8523849851) (lf 16107233392))) (node (node (node (lf 24740957888517) (lf 131953878499386) (lf 24740957888517) (lf 24740957888517)) (lf 1466517) (lf 139103053766869) (lf 3490073)) (node (node (lf 18143619768341) (lf 139652204838996) (lf 18143619768341) (lf 18143619768341)) (lf 140200551866527) (lf 130857387475110) (lf 3375433)) (node (lf 10625612834976808796176) (lf 745549) (lf 110620845065368920025317422) (lf 3424627)) (node (lf 102816082665643) (lf 51132995625029) (lf 9372081034554964132026) (lf 15301640216))) (node (node (node (lf 927837191354318982) (lf 13422362691) (lf 927837191354318982) (lf 927837191354318982)) (lf 94902964506261946789871642) (lf 12913288357382577569822) (lf 3424547)) (node (node (lf 50031738724379) (lf 131956831289446) (lf 50031738724379) (lf 50031738724379)) (lf 1630403) (lf 7449960547) (lf 3375445)) (node (lf 15235063971) (lf 6241787981) (lf 974965) (lf 3441023)) (node (lf 6936768500368374268044) (lf 120960574963860) (lf 14093884496544902398014) (lf 15033663516))))) (node (node (node (node (node (lf 1204357) (lf 139648446742556) (lf 1204357) (lf 1204357)) (lf 1433647) (lf 103367511432038939215151174) (lf 17114587327)) (node (node (lf 5436088337) (lf 14362001475) (lf 5436088337) (lf 5436088337)) (lf 9224227824150620029098) (lf 140202699612375) (lf 3227943)) (node (node (lf 102814874558611) (lf 139654889193596) (lf 102814874558611) (lf 102814874558611)) (lf 55530505183301) (lf 15906726059) (lf 3539285)) (node (lf 8338730055520019054755) (lf 7315496973) (lf 1007735) (lf 1105944))) (node (node (node (lf 13221568645) (lf 17046683688) (lf 13221568645) (lf 13221568645)) (lf 1450033) (lf 6241869851) (lf 3293443)) (node (node (lf 10403111059) (lf 117661166649416) (lf 10403111059) (lf 10403111059)) (lf 12685107373) (lf 15369789603) (lf 3178801)) (node (lf 8117414157133615939724) (lf 7822338331541218279556) (lf 59930162339885) (lf 3514795)) (node (lf 2751782947) (lf 1827023) (lf 1728691) (lf 1695879))) (node (node (node (lf 1122313) (lf 12482773050) (lf 1122313) (lf 1122313)) (lf 1466419) (lf 68725718605909) (lf 3293455)) (node (node (lf 954848892909928580) (lf 16107823216) (lf 954848892909928580) (lf 954848892909928580)) (lf 69823350956079) (lf 125909249589412) (lf 3375425)) (node (lf 14966579355) (lf 99135754491495030974873608) (lf 9298240007368015970476) (lf 3285391)) (node (lf 10920940888539839889416) (lf 6107586579) (lf 8523833435) (lf 10469212184))) (node (node (node (lf 95118293049477) (lf 13422362688) (lf 95118293049477) (lf 95118293049477)) (lf 103366039732372) (lf 123709890928797) (lf 3326235)) (node (node (lf 48929945346057) (lf 138552827412566) (lf 48929945346057) (lf 48929945346057)) (lf 11806208975238779502624) (lf 62129454243881) (lf 3539273)) (node (lf 123156108116112) (lf 1695949) (lf 9372026984762365821102) (lf 3219847)) (node (lf 1053937981860438178) (lf 51132995510293) (lf 14020088513050675216444) (lf 10469310492)))) (node (node (node (node (lf 1335431) (lf 548904) (lf 1335431) (lf 1335431)) (lf 4228243495) (lf 103367511432038389123694614) (lf 2089185)) (node (node (lf 10805715081) (lf 15301640259) (lf 10805715081) (lf 10805715081)) (lf 1548349) (lf 15101321425) (lf 3424553)) (node (lf 981886983952621714) (lf 55531042086981) (lf 62129722712165) (lf 3473751)) (node (lf 24741763391493) (lf 14832738501) (lf 1007715) (lf 1105960))) (node (node (node (lf 11074183301) (lf 13087637548) (lf 11074183301) (lf 11074183301)) (lf 35737416605737) (lf 8255135771) (lf 3490053)) (node (node (lf 1220629) (lf 131954818023496) (lf 1220629) (lf 1220629)) (lf 12684992669) (lf 8634112179769926238370) (lf 3473719)) (node (lf 2214846487) (lf 56630687899719) (lf 139104127639781) (lf 3457381)) (node (lf 88859811084653856798556166) (lf 62127843418129) (lf 7852564565) (lf 14362402902))) (node (node (node (lf 22541666230281) (lf 12482895930) (lf 22541666230281) (lf 22541666230281)) (lf 3959840787) (lf 51132995575837) (lf 3424531)) (node (node (lf 2080579607) (lf 17047347326) (lf 2080579607) (lf 2080579607)) (lf 8523341883) (lf 108203214782563847118798918) (lf 3522881)) (node (lf 8191210140627843104918) (lf 114912455614661) (lf 69826572574827) (lf 3408241)) (node (lf 32438747504683) (lf 14698602707) (lf 16980599003) (lf 524312))) (node (node (node (lf 9961593105864873607174) (lf 14362001472) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7986470935) (lf 139103053652125) (lf 3522845)) (node (node (lf 10330573015638421454868) (lf 16107962480) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1441187618913386528) (lf 57731139051561) (lf 3260747)) (node (lf 3422855203) (lf 1794255) (lf 62129856913457) (lf 3441021)) (node (lf 90673421238059478307602444) (lf 102762974708232082422267924) (lf 16980353213) (lf 10469531676)))) (node (node (node (node (lf 873787397950718084) (lf 1695784) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819243183) (lf 122060220809366) (lf 1974497)) (node (node (lf 14027071633) (lf 16107044931) (lf 14027071633) (lf 14027071633)) (lf 33539064438813) (lf 1013431976714698912) (lf 3195179)) (node (lf 88521223397525) (lf 97926681079912863791333380) (lf 68726792478765) (lf 3359067)) (node (lf 11611185315) (lf 14832738445) (lf 811059) (lf 12483354682))) (node (node (node (lf 73735) (lf 116559775957036) (lf 73735) (lf 73735)) (lf 35737416572945) (lf 14832853147) (lf 3227913)) (node (node (lf 46730922074117) (lf 14362001487) (lf 46730922074117) (lf 46730922074117)) (lf 1135011022429847708) (lf 107598678076773038304280644) (lf 3391803)) (node (lf 4228112411) (lf 127008023060679) (lf 132507057823917) (lf 3424615)) (node (lf 57727112241189) (lf 123709085556937) (lf 974951) (lf 15301927012))) (node (node (node (lf 79174032212100) (lf 15033909306) (lf 79174032212100) (lf 79174032212100)) (lf 12550824099) (lf 12839492372788972978204) (lf 3408153)) (node (node (lf 86871553228934) (lf 126458065109076) (lf 86871553228934) (lf 86871553228934)) (lf 8523341855) (lf 130857387704518) (lf 3211591)) (node (lf 35736342732825) (lf 114362699792520) (lf 69826572574767) (lf 3539313)) (node (lf 10994736881380318609451) (lf 1744981) (lf 17114816699) (lf 14227767320))) (node (node (node (lf 1433759) (lf 16107044928) (lf 1433759) (lf 1433759)) (lf 1396180759026647062) (lf 69825364451359) (lf 3326241)) (node (node (lf 1269787) (lf 131956697071716) (lf 1269787) (lf 1269787)) (lf 680003) (lf 7449976939) (lf 3211601)) (node (lf 87650737709102135901454371) (lf 1053962173398220994) (lf 13577312604388730732592) (lf 3359103)) (node (lf 130304007577765) (lf 117112149942421) (lf 69826438225983) (lf 13892812828)))) (node (node (node (node (lf 4630618117) (lf 15301640232) (lf 4630618117) (lf 4630618117)) (lf 16040452267) (lf 48934106505241) (lf 3195139)) (node (node (lf 82814444134824463330082835) (lf 17046683715) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 68723839311917) (lf 6778806307) (lf 3391789)) (node (lf 121506840682645) (lf 125907571875973) (lf 68727060930637) (lf 3211615)) (node (lf 15369347237) (lf 778319) (lf 2056403) (lf 1597575))) (node (node (node (lf 1122439) (lf 126455380754476) (lf 1122439) (lf 1122439)) (lf 91882494582086001678942224) (lf 14698569883) (lf 3162383)) (node (node (lf 10537312389) (lf 15302516836) (lf 10537312389) (lf 10537312389)) (lf 69823350956091) (lf 107598678076771388835266596) (lf 3277117)) (node (lf 10805829783) (lf 1646665) (lf 130307497500845) (lf 3211625)) (node (lf 57727112224777) (lf 5839167571) (lf 8389615723) (lf 16912449543))) (node (node (node (lf 9887797112474236461060) (lf 138550948364346) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1548453) (lf 121510733455517) (lf 3522841)) (node (node (lf 13745439023113) (lf 15034138710) (lf 13745439023113) (lf 13745439023113)) (lf 139650796044462) (lf 1071983720075411622) (lf 3408201)) (node (lf 123705863954589) (lf 876621) (lf 110621361578709332567638062) (lf 3539315)) (node (lf 129204361732267) (lf 51132995624981) (lf 2072701) (lf 15435874328))) (node (node (node (lf 1187857) (lf 1695811) (lf 1187857) (lf 1187857)) (lf 94905178124558541550665770) (lf 12913288357382309134366) (lf 3457315)) (node (node (lf 10404224882845128286226) (lf 138553901154406) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1728707) (lf 7449960491) (lf 3391829)) (node (lf 11476983971) (lf 5436448781) (lf 1007733) (lf 3473791)) (node (lf 8707709976289488486564) (lf 117112082825364) (lf 14093884496544365527102) (lf 125354795368476))))))
set_option maxRecDepth 524288 in
private def p2206298 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe7c23e431585e60c5202ac03700a90cd601e8334866700f41994331807a0cc21dac39b07690ece1cd83b287770e7c23f40d38072034a10cc3a904310c9e17d832680af00fc02b43a387460eea06bc04101ad036e02080da836b010c0da41b3808606ca244c3a709110f5617f83d486530bec19445678752159a257c301095d122e1d3848a867b0bf419e433985fa0ce219dc2fd0675036602080d88c030e9c30040a78082029a522c5531487126c2684a4193f6179a51fc33709ad28f61df80d10811194e329828b851601ba51dc33710a9255623d836512aa1c7a30fc61f000528e61848348946f078c0ff46bb8da21aea35ac7790d6925b604a896c925f129c0c342438ef224ba120c243048201f251ac1e1050d198e2ec82868c43078c0c342e18202000c310866285bf0b8403b82de8dd70d942ae86eb0ece1d0a100c395072e08024fac9f50bcd28ce2d1859f0a1528c62ec81e5050d28be29b84ca945b11e423a8956944b0c2451283e88e8f16f42f346e9834a09ca361c33708351916374836485b308ac11d82d90d8601ba145c7470c890a1614585a1050928ae21a8437051128a60328122944f16f42fe432b85f60caa512c59507c212f2511c3bf07d928861df840a943f149429088f6943b128c26b4a1b8192105a50cc0c9142f11cc20b4a1583c2061a30dc7650c36000a36ac7610da918de3b08636942712ac2d44a118b6e2402507c5b911d11bce3798364941b09b407649a18b0a2682505c973123a0baa504c251054e099a503c0f313920bba502c49b09ca1c244ed84b89407119c2004a0187fe27fe2d382668e070fbc38184b693fb0aec12482e7123a25ca4fdc59107d927e606780cd122d270e14a89c293ef16641f649f5934a0fb24f9c5e5129215da4b9c0d10b7209d2353c6a700dd1cbe4b9872e93e316ac32fc5190bc919663b186588c6718cc32f46418c8201ba4f7c303069127b60a3810e93d71b2c35689c48d2301a4101462d8c5a1a4237ac06f0dea1d9431f49e98b3a13124f3c91903951a3e3b1868e93cb067c13349e3872613224f0c249057606ac4e2895d0391277e176891992321a3a4eec29313b91bb6376836493bb055c175465b8d221d5432d49db8e561a324ecc30909d613024ebc4bd0b2a0fba4eac42100a603d24e9c18f0395274614882e88ddf1c6c312c3650c4a1bba4e7c61511e527360348204859706a416582728cbb1c9c32e49cb863e131a4e4c9190cb1271e251833709b527162db81ab04e525662e182cf0b6a25642f249c38b860aec2f289c192460ba24dfc039007609da4dec4b912eb163c2f249378b5625d2384c4e50356071230ec5930b1a24da232c1ab09d2071a107c465080106563bc870882df05bc0ca4087810e07140e5820f00de18fc30e86710dea056c02983b48d8719143a386c29377025403e49b986420fea4dbc4a312e126d624083cf082926ce16282e8926724cc35a4219812a086403e46e9862e1ba43b286d2936318743748364935f16f42f2421f8a06159c112821f050d26b619b89771357168c26d41678b6a0b142a984e707e5058e0b1807102cd18060a3843d091117fe30085870bfd26a62e4827e934f16342c985fc934b1dbc380c7630e01268e2da82cf04e926862c985e6933f0f0422383f0933b129c262499b8dd60d924ccc2a70511265e478829f1075265616d82dd00f9264e0d2818693230b3c43d498f83c20a324c6c46d13170f241fe49898ba2175c483498385c60a220a0c289051a05044c149878b460ff24acc5fd128a1da2399c9590e6526160f081fe9307087403e49818946130a4bfc2b112fb065c133497b833e14f4262466b8eda19aa4bcc2bb05cd25de19b841892eb16f429285e492d307bc4b485e492e71d543b849718636131a4b7c2fb05fa0d52381c72f0eaa1c0a4b6c217028201f24b5c707022a19be319866e92d31dc4351c7550d451cae3b6872a8d4314940f786a10981259e1e583fc87130d5c1aa8389065525961df83ee8cc31d9c330469f8eda1a7a34bc7670d2d2216442801692c70c6c26185a307f525861e680ac8d431a84396c7630e59212e4258797002d257e2bf857d126f24dc174491f8576247a4aec91b0d15256e25384c692b31de43a646a98d521de432a495780de0d9432089558ece1baa4a9c46707f9254623283fc929f248c177494d879210624a5c50309ad25263b5874e928f25143a649378bf61dde49b87768e6f1d8c39b46b38c661aca4a2c7790eed250e39b87630ef9050e2e885a8814f050c05380d69283055c177493f8efa1ab63b186ac8e1b1d8c386493d879616a249dc5810afa24e60d584d0926f1de43634935879210523acc59b0bce1d64499c7790ed124c622885e6925f1d642cd492d8186099a495c0650409192636d862b80de18ac32449298a6e249e0cf84c48e0b14dc26246318c621c12492c2eb12471b243b5c76d0ed524863bc8732923f16dc11781ab05ce09cc48ec6c712371de435441a3800e00440d149198ec61b2a48bc00300de187c3b386408c47000c310c6230c4124563aa872e8d9f18cc3674913819209d237fc76d0dfd24460578266921f000c1b286210ec21bb2486c5c30bc91a9e31f87650d4d242e0b0815f00f90fce0d584d10b2e09ca1f5c3eb0b060fca0d6c1ad0aaa1342484c31b07f5) (ReplayFast.packedGroup 6 0x55c4ee86c70d96246c32c8a5c86a70cdc1a94a61802a004c4254a5f802a004c3914a3191ce23fc4588a3111e1228605a815705762774365865913aa0924363891b12e6271430a860b1152237c47688a111e5297605a80f501de0124027888b117223cc44a8a578352295a52dc72108f5296606888de83a709242da85c913520a042fe81d305c310ac170404b809629520e7c1cf122d295e0d389d694ab294443c4a538d621b942054a518c2a21c2527c2310aed293634787508c930e7432483348097247c13e804b149a201430a87fc949b27e44cdc99b1086292e30a883a9337266c4488a4990be291e30a8856912308bc0ab82ef0d96196436386b51236108415d8763148e092420e889111ce23c447f8a318c1e22844834891883a224412480b5149209d413880ed0b0e069c024804f050203ec07c8a309493032430a860b11be23b447989ad0b6a1ba2523c8b1085f1854454427d885e1fa414887ea8097012c13e87e90fd61f1c3f38805045e092415d82e90d8e246c4b989c50ff6200430588a1100d09f613e89f9904a191e30a881c84fb266c05a815703a2210c41482490576277436386cb123619644b989c501ea03bc41c883f008e03243098977066e26b42d183d105fe0e240bc81b10c16135c26285030acd07460e882bb058a217c305886083a3055c05a822f05de1b2c32c80f5009e012401b80ef0d921bfc36386b51236074444d88c910be09f4124864683a302d40ab822f05de1b2c32c80ef01ea013c02480370d921bfc34f86c7123628f40e8824b034e27e20e8c84f1092033411780b5067e275c311861b03521b4c4fc85850b320fb41f7844f08920c5c376819103a214540f549f984e616d44fc4a3d82ae02d411782ef0d96196407a804f009203bc36386b5123609244488a3d034e062c0e982730b12193251ec0cf019a28c630a88848097012c3f487eb0f8e1f9c3f98805045e092414882bb00a60ba436386cb12361a3c4e288010c26200c27881cb031206443ff89d98946172e26384c507220c9a025c04b085f0a4c14e882880972764404880b102a1e3440788130f92209412482bb13ba02d40ab86c70d921b2c35a86ff0cb203bc07a804b00a209f40e989a90c16209a13ec0cd016a092431489d7039e09f413f842f0afe16442e583ed089e1bca4ecc961133724ac3f14961816a055c451c8a3057620a4426822f00a60bbc4e480f491470bac36386c90d96246c35a865901de03d40248053009e21f44518831109a224412489d70c8f069c0c581d304e61624323492b8c2a1f6a48fc89d11b522862da855f04e603240d289ac913b185446948998322072a44ac5b504e5224612481a9039e09cc2c3827e8acb159426b488d902a203c48b48898b3e0ff2442c88b11721ec448b4881845a14444ab4865855a24aa417c62b0e49181e30384968cc7078433180149023096451880128fe30964515846b020e004c2ec82888fa712942d447bd84b2095c1b9476d8bb61db414447ab84b225823cfc81f0a32208a3cec5eb0bca112c22985bf0dd91de621b85db0ef21e6e12b828c8ef3176c1b9876d04b20a323b6c10b06e51d9e29b852d002a1c723b2c1dd03c21b1403e40878262021a3b1c249123d1d862dc89d8802f1ef400b475d8f661d723adc7c10eb51d563c387548ea71e6c3a9475f8f56221239cc7af0e711c9e3dc87268e471e2c391471d8f6e1c7238cc7c50e311c5e3c787168e231e4c38843778f4e0dda17ec04505f90bc63ce82f0867b0e9419e4339874a0ce219dc3a506751b163d386c4866b0e7419a4333873a0cca198c39d06610cd617a833486670bd4199433185ea0cc21bbc79f06ed005600a83768017002c1bb401380260dda00bc899002d1d7644680168eb7227400b47558fa6005a3a9c865002d1ce644480168e4f225400b47238fe2005a38ec891002d1c6645080168e2f204400b4711905e005a362c881002d0dce1b9801685fb0bf400b42f185e2005a17fc2ff002d0da61b4801685f70bec00b43018602005a314c6c50c511b0636286c08d371b1434d46778d8a19da333c6c50ccd18e6362863886cb1c8c1b2406f8e4601ba001c72300051a1e3b086868db31d8436c46f18ece266a30fc7670c3d18f63b3863c8c5f1d9431746d18eca1c720bbc6d102ed1a5636886948d4b1b44352467d8ec619f2326c7630c99190e3b186428dc31d8c370467b8eda19ea323c76d0c8d1ade3b686b68cf31c9c33c463f8e4e18fa010c72700411b9639387108dc71c9c372464b8eaa192a044c75501111a0e3aa87528d031d5439c467f8eaa1b8a218c7790861193e3bc864e813f1de404f459b8ebe166a33ec75d0b3519ee3ad859a88631c5c21846798e3210c21b2c6f106c905de34181768ca31a040bb464f8cf205da326c67d02ed192e33f81768c8f19ec0bb409f8c9a027a321c64f013d18fe328809e8113192c044406f8c8e01ba317c63f00dd189e321806e804318bc01040038c4e000a314c629000527e630589ce810f0e6c04342d984720b624ebc03913f125be2d789d68d4316ac35046eb87421baa10fc3a9043d247e148891e871325bc1c449d9883a28f24d1c5af13b106b62db81ac933f16b44cf497f84a625fa2afc249134506be01d81ae8abb0e842af431785e60c5a23fc3a10ab911ee1cf847a88fb)) (q (ReplayFast.packedGroup 6 0x2a9612482cf04e625cc0d289c711cd2a8e550862313a701244e94aa18316069c0e24a9f84e6295c13a4a9d835209ca180c4a706012a6e25384c8953301240c981ca82d7072c0b581c8950f2a1c26c42cd859a09d2245c50f0916146c3784a97849e188a108c5710aee084437ac6f507692a5646580150016004c3ad4a938b9a173c02c4a91846208e44154a8f85ae0b543204a8d831a12e2545c0b9017e212a544c04f02b203d2543c1a50312071222bc197139a00521f6c13307da0e0422b401b838a006c0e44a85817202fc3aa45518c3e188c32085510dd92a0e41d819f11d52a0615f878694ff00e401b80f28aeb0e6c1d0857494fb0df41bd83ea94f70bfc18085a88e371bc41c0c3ed07020fba22bc6250e36115a53cc13308f529de17b82f307dd0af60a982bd05d529d629e85f094e708dc0ac82ec94e3054c09d80ee82670f0421283ec826304c409985fc94df0e841cf85f885a3172416885570bf527e6189861e8917143c260830f0de1000600089f8828f051c2454a6d8a961362535c2bf1335143e287849d097129a62a7850f0ae1299e25c81c5093229960d284d880ef01dc038824494c3251c2b84a5f857e277202cc86b00b129760058a5e94a300e401b80f094970cb451ec54b09ad1b7e39586de9473064425c4a3182ae1ff24edc1950ca926fe25184c49357004400480c693371724338496189ae136c111856692570cdc25189c709ae088c2b381b30a0605e426247938a1a152c2b846d18b920afc17487770ce316c42a985fa800300043c9887882bb03441df841d0d561ac437f865d0dca0fb407880ef0ec21094027813302ba11f43688670923f189c36c8332914706ac24d84d29143002c530428380de0a2c34c866503aa0404141489180a613c40e547b981ea03bc02789d68f270004528409f8786033404f467f80161e4a283c3c307d90eb6305887a80b30054009800b0ea5012e2da81a90aae09cc49f85fa8003012c46d87e310be00044218291075a20140ab80b5112201621d6c1110fc60aec12487870d8e246c4b9894511e2183c48385b50b92157c48f85fd019a033c28343178836106430283168003236c15d82490fc600044028157016a277436386cb123619644b989c513aa28c2000c2af03d21f8c0008305057609244e288ff12e6239c464889b0f7e16d42e4855f04e603240d281a9135a22c402988f10c2e240c11c84f1075a0bb436386cb128a196434785fd13aa072c23980af031227fc20b43ad8842014c06785c90b6a0aec3dc400180020c16483816d8c1e23c2000c6ad0efa246c36386b10dca1abc33f862d0d561bfc35b82bb0fc6232444d87bf0b6a17242fd85fd08e623c430b849712060eac11c85570aa6153c176815302b218bc037828b0c561b4c34c87210db6000423d86f3083a0efc068840b0666014c27883050699012e025816d148d0c5e2d184d682db05b4495427d817e04aa0b6c6130c1618540f4827d0d561abc358891b0d5a1adc37f862d0cfe1b94363877d11a623cc15d85b50b9217ec2fe83a10b9216d415d87b1111623bc11c85570aa6153c176815302b218bc037828b0c561b4c34c87210db6000423d86f3083a0efc068840b0666014c2788305075a0d32000c24906ba1094215828303aa00040d3816d0386071402980eb01d213b418b83ea84fb182c30a88f3057609244e289730c2618542da85c90abe09cc06481a511a609f412482bb0b6a09cc0d481a50abe033c06489bf0b9227144b9888b1172237c47688ef135a08e445482ed00a6108427887b982b20374531828b0c920c2c39083490dba1b7c4a286ff0bfa0fac212847a84fb1b1c4a285fb0bfa152c239827c8f17106c20b8045079e0f4400a82fe8cc313bc51c427d8c2a237c476841703a7168c26c41d180061a640ea404b8096291c4958a4b0c2a182c47982bb0f0e1b1c4a2891b0cc1012e13e804b0fd620a442987cd02ae02d44cd805983a2228a025c04b003218543ed860b0c2a09f402c87e9106e266c52e40598c16016440388a111b9016615d82490c2a1e2c363891b138a25cc4a286b504fa16d42af89bf04e6032406680cf034a074c450805911a226b446b41d38fde074a02cc27d11a61ff444889608097012c02c836700ea01e41b7806b05661ebe09581270172043a330c2bb049225cc2da85c90abe17f406680cf0cc11e4e00980150e21016649580590082010c02287930f2e08bc148824905760ba4363891b12e627143d787b91356106202cc6150c16184c02c885693a3168c20a405985761e2c363891b128a016447982bb049227144b985b50b92157c13985fd0192033406781a50cc220e44d6883e8cc31724088891f0a0f10ac08086610e3e11ea02cc2bb0f161b1c48d88d311e616d415d82490abe25cc13980c9034a237c2e480590b3e105c23985fd0f061b3c3c54059856617c42868a3d0b46169c1e882ff13a2141c2978187031201644188841107a014c27882391346276c0e54059845e0a4448f82e901ee1b24093869f00b207ba51ec4170832180419d812501720bf41298a1293a30f3c1e882ff002a0e6409380f71076247e117829105d20a0435b86c892230624488478b90761e1e11789d08097247c025827d0f261e5c3c587870576224451e4a63859e16d4124855f14ae09ca52ec2bb0492) (q (ReplayFast.packedGroup 6 0x27bc42d8239041e1e54424884f0d56246c356876b0d8e1df453982e90bf6289c51e82a10a9e155c2d184ab0fd628b45458953155a214a4f7c1ab13de19c259bc59908152cb61e48935129a2c340a583fd162b10cc24446df8dbe08e457846df8dbe13c45784a178bf627be49f82788dbf2bc43e68053148e217c36f8421083e214c42a88570792183c43085b5058a285c0d281ab10b627bc17482a10fd62bbe061895293df0b142da8a4710be16f43e686c70d96251434785fb0b06152c0c484d9162a1694255828f15de099a36fcb310dbe16d459746df96261f3402985690dbe214c4308a170356216c4f781a5148e217c2de8b2d0dce1e0c2fd854b09ba136419684ab06922bbc1818ad8965b014c36786330d661a5417480f104ea160c14780af048e1cea4f7ca4710be21842de87cd0192034442a83c9129a105c19684730c3217f4246878107f61b8c4f74a178f9a291c42f81c916661a2c06480d1128a215451383c9142d1b7e3e68053148e217c424884f1662215c30788610b7a16d436f81c916661a2c34686930d1e246c4a286ff0cba1b8c36582730bf62cb4539824b0aae275a36fc5b5148e217c2de87cd00a606940d5885b0dbe143428c852110b220a40cf89be8dbf083c530854b09ba136419684990946216418483490dbe12da530ca610bf52cd63bd872b096d2cce0e4895d04f12cc61628b2f96262182596c7cd041e02dc18580f106920fbc4b280c9065a0ef420c8854965702c405b861e9653111c4ab4b27855e27fe06189ff12a5071e16182c10d661a540e381c90326063411b89d70c822b7413b4b25815e03b2591c6710aa62982590c76b0d192c7e2e085e695cf0b1457385530472187258ec58f0bc5258e2de820f0bce26bc222850d0a32258c42c42c9858e0b244ab4b1b8a222c6a440c22d1102255c58dc5bf0bc92c662ab854f12ad2c5e17589c901e52a5e2de89af0bce2ab42888447152d2bc6578885c948b13845224a3d8ce217ec51e885a962b08e4523885f041e26cc36386c9123624843b58167135e216c2868519137e2162589c60f10ad2c464d782c512492c3e14f82e88e770624133440d8e761032586c419082a052c05080d696170e3c1954b0989460db42978b07937e2be657c84c2960b18bc31d805e9607248436e4b0187920fea57fc4a90b51117622e83fc95fb165425f4afb8b32162c54f4af980660c9a57bc51d0ae12bd6398869511212b9e11c82c513d626ca524c1ab10b5083e1078a4910a500be192802f0995083e573820f15df02f4062884a95cf1f34577880b041e02bc578885d148e217c2d685ab10a6216413180c3094e1fac26388470542055c18d8941109a1b2c0298ae695e3185c42b4aef9492214c577884d148e217c2d58859094e066c4b84a498b5a2922577c80b041e16142be8421083e214c42b885507921854307861710be2184423885d0b5608e442c80c30336094c25387eb0b5213141508505058a26cc2ee86c70902246c56bc913082d25460d689d6841f083c42b491d938a2474176473b8dca1cea107c20f10a616b430a885e841f083c42c85ab1491252e0e5865b01e5160e11c8890841f2144577885715e2099c2c1820f08022b64233845908c6132415b85311141160e3cb8aef10ae1f344058af104ce214418d8321109a25442d183c90796215419c88a101a2107c2c1885b129626fa2c1c5850b0615f40d5832f15ad2546190885107fa25444a98459056e2284579c531094a1312578c5a704aa094c1ff832510952bbe0d0819f0336202c414884b079a2bbc42f88470f9a0a7c117885703120ffc4a9831b0fd621340ab8af10d1e1b2c1774af19122185c42e49e793ce0bba577c1a10336212c1e6895110ad2bb62d383fc95d7246c1394ae98dae0cc2573c65901e928d612b8a3495ab09640838288826f25cc56a876080c3044c08a813700c218f43204ae5827e035a571c6810d5d2b8602480b301e92b1e2c985fa8a2b14545634adf832208c428e8a0495bb092c126861e95b70c6c2638ad98b460ffa517c5e30b7e1704379494f929e17aa4a4c9af129215c22fcc9b50a4a24543b885e4880f16cc0ca8945080e292c2fc49b58a4a28e23d7c4db09ae199e11181b286af067c51741018502027413f828109f6040433386f2811702d40ab89d4804f0cdc24b8351136a0d5c24287af004e022a4f9c521046227ca56bca5304ed2b5637286b0959b200405f8acc92cb10744b24ad3855e02e4133494184722502511c41d14452b4612482cf138a24fc4cd4ab991722ae2567c8a9066e237a045c08b00ad2b3640080b90e4d2b2e2518928959311ec2fe4a97956e2a5a563c49d14710d2e19a834a8cf702fc05c875e849f093c1e1867a958b170c14d89309587083437542cb84920b2a166c249019e0b32560c6ed093e188a55fc7890fde255a54bc96f12ae054c16482ea92df08a416382e88e831cac37f8313032625ba295ca9704fd0d9629583650e812af63e1889f12ad2aee3dd889712ad2ae63d8888b12ad2ade11b815905dd2ad640182af10812ace3fe82af10751bbe47b88eb0c2223ea22ac6ef08a92ac609a8280955f1ff405c80bf0eb92ab6226851f0bc50fa617b82f307d12a3624f8a8c94a3294453b8956955720cc3c8882d12ad2aa645e888f0f6a255a553c3cf0b51) (ReplayFast.packedGroup 6 0x3cc05b8b2b01a2275c36b83b106952d7e36f8b3296bb269c4e24b4187fa2d0459e489989de22624efc9df039124460d585b700a6071c4884b5b879224d4586814b167a001c06b4911835616dc02986b30d2a271413c84650392092c0c982370452275a383c5af0e0e1cc41f78911097929b60d28a6c967f14e42968a9495b32b642614211807608421f6ca7707d9027e058809e8217003408548a18bae174c2ea88a08087010c02284dc8a930e941d484dc8a8b15141b68548910308f444043e18b5a0f82108c57504212ce62d58b3e87db0e7c1f6455187421542552c5b51549122e2d7848a963300dc59c432f883e0cba427c5af109d2bee1d08b188dbf00ec36f42f785ee2bea1f9c5b707e528b61cf8a2c8bf316ac2fc4457855e115a524c5ab149120a61798828957b233455e4abb918a2aea55fc7f5157d1d9e29c8766911b1e34446466384ae198a4dac5ab13692ab62d68aac813f093404f4a378a6228da085c5db021521562d5885495a709545694649807a192233dc0c30cf5159625485648cff20d433f48a190a222824f1c5d913c50cf6022833c8677011419d4a37833228da5acc2ad0256049403381070e31138e467800b09c52ce60278b3896af03c45448b3980922ce25aac97316a71acc2cd4b518eda22ca5a7c1e505192d3604980568293052406d4b4b86360ffa5a4c9c901dd1db60d5876c968f116423180148edb13a420744e3919e0054009871889131b2c17641e78936138c25c414d829a10e4244410b82160964008800706ea1db40f3828c960f128c26b896106da140c5834339808a0ce25a2c0bd0eb92d0e18184c6965f0ab40838128963f1ffc05f8b1e899f0a3c1548b2e881b0f542d4432f8b6e0cbc068840d099d2d06235845f00152cbe59785e4967f0ffc1fe8303088a12dc39785e8967b0ffc1fe838f06512cee14d87ec8bd7183c30688ee8bd317ac2bf85e896631ccc2b8455b8a4226ba163c5b1058e156c2fd47818b7a14643c04b2f8b86009a591c60f10e12c7e38e80b90ffd2c4e2e8825105560a22560cac110e12bc654588f095c70a7c49b49f58b5a27d2562c39106552b0630b8876954f0ff41fd80bd05f5079e10e81e687c3178c3b7872d097e0f843ac4a978936138425c4a498a3216f45244a8b8c2623ba539c5ad1589297612a875c9493178c2d885530ed22484523c49b09c2134251ec41d10dd28ee3ed88d313ef107446f49bb88a2288a4ccc25113311fde3fb8a5c827b04f44dd49e38ba2176c54a49c7843a08840c349638baa2a9a4a9c39913c52176157892c90ab16fc28985e4909f0fbc2ca84b6909b1274560484b88962c7a424c5930bc920a630d86d3062915862b084a909b1202e25189c70cce28fa3f5c59312e51e5e48d86ff13ee09d2013c02710151e562df85170bc91e062708b22804f009c42346df8352069c48b448f8296035a207c5b701a2107c197840f081616642ca827715c6134a207c5b70e261c3c359868104ee165c26940279662009a107c2a1129d009e5788b2f081e214c013832d0dbe21343e68a4710be083c3ca8849109e16f4247879710b60cdc42a841d0f011e5e338894302cd1e062da85bd01a2288413c87130e161c340d486cf0ed61df45398aad0bf6289c2a78a2c891f16d4523885f0b7a103c42980270dbe21343e6820f0f2a212442786ab12361ab43b586c70efa2ab453985fb144e19c42a7855710b628b451d440f965e28f43e68797004e1b7c4268a4710be16f42da848f10aa0cf442b80d10c2e217411c878104f2069420786c70d9225143b585fb12c6152c15084d90fd6168c577440f8b6a1f34247885501a2291c42f86df109a009c51e840f10ae185c42e82390f0209e40d4897308f21e54424884f14e626cc5878641054220a456e87eb164e0064061819710960f344a947818d56246c3b586c712c60bb415081510fd6119c0618497069e1002247c5b5148e217c2de8a3d004e1b7c42683370792216c20b80c913de2bc2207c5b5148e217c2de8027065a1b7c42687cd0bfa1e0c3c086b30dca103c42a8337091e216a207c0d112e616642074a3d804e1f341968a4710be11cc51e83bd079221542dc80d11626103c430870d0b7a1df42fe4a3d88e6009c36f884d148e217c247885b066e21542dc8b1310c216f442b85fd0c2e12343c1885d07fa1b3c11c80c313660a843f5448f965e16dc523885f0b7a17f43c1877f0d661a040b38af0804f2a2c42a8b1310c2123c01383c9126a2cb442ccb0d091a0ff2247c5b5148e217c2de86ab0ef617ec513854b08e6105420d85a30192135c5248278804f2c4c43085b5148e217c2de8a8b10aa1b7c426820f0e56009c20a841908e603242fe87830d6609e413a81ab0b2e215c42d8617091e24ac42e835110b20c0c28c84ed096d009e3b58853162621842da8a4710be16f454588550f9a1b7c426820f0f2a21244278a3d08e617f43c1877f0d9e1acc34088570c2e1234247849110ba2a5c0b3828f0542216c01387ea947b2a2c42a85a3148e217c58988610b7a106c0648af10b6a28f44f7878310b61acc26d81a504f12a2e5458b2e96732b743204a8b8f9a03442dc8a4710be16f442b861710ba08e44f7885b151609e40d284db09ba128c2a588590a3213b45304a8b8f9a291c42f85bd10ae185c42e85b901a2)))) (q (q (ReplayFast.packedGroup 6 0x243de80150d52041433184ad032e1b8c30788ee8133003c00487bd002a0ab40f086a9020a198c2568099032e1b8c1b0c60f103909e60cb81e104ae09e204cc00f00121ef400a82ad03c2198c25682570132065c13cc187138e06d204cc00f00121ef400a852d055a198c15c804d801e013412b81e1055a175c143899503f61d9c00487bd03320064255819703fa0264048818716f62b140088a1314120f541a9860f1152234c0d2823909da16ac18480af14260ef430787db00a610840e483ef0c621a4a0adc44d0a3208e4276815b0e521cc4396891b0d2a1d440e4801b0aee0d841da415b888e113428c823909da16ac1ee827913be0724345868f12361d4413885770ae200e409783b50aa21bec04f867702b50f7627685ab03260c4c1864279806e09e43ab8577076a1be437b83610c6e188c56e86b100aa0f0c066863e84f300dc36786b305da2e0425b83dd06c20ed42bb874d0ea2190c30d863500aa038c138c2790b1a09c2321c24d013e190c02a812f0c6e19cc0ad4361806e1be437b86370c462b7402a80cd04e1013625581fb03c20ab412b804d032e07de0fe8187042a0912026c009055a003c3de81e103f606645bd8ac500321d9c12b807300e20b8c51a8663050a16ec1bc8395071a03dc182807f095605a40fb80950122061c09581a500990d1602984210612072434686ff0e56213a098c0530842072432d80f0809b02bc28c823909da16ac088804d0d561abc358891b0d5a1bfc395876b0c5a1a0c363877d0bc6072400d85750aee15c41768037068a0d8453485b50aae17f40988473084a125c55c4361815e227c46e84470fca054c2a8824d078618fa1a2c03701c604bc0ad86730cea18dc14580550aae0d141a1884f11b9013628c823909da16ac26683611106237445a85b514c209e42ab87d70eee03444eb88d10c920d4c02688a486c32e0411c84ed06c216342c585b50e0e09c21b0cb810a3208e427685ab04e609e42cc80390e0e29843bb89510742155c1798361051612dc39087290fa225140688ac88e0f1f9406888e906a622cc184805308421c1c34a81c892a300e411c8a610742155c3bb8afb0c8218ac2238add145e2c8400d4777825e04ec1768777144d1d9e255801916f60ab400780090f7a07840fd819904ae004444787b511aa065c0fe8203030e089c2868ac50ece069410a88f700ee091403f809101321af437188fb061628d433182850b6a167c1bc80f701ae262413982790b3225424c4c5bd0b5a1aac48d86ad0ed61b1c3be85e305da17ec223813115f525463ee85b50b7a23dc46a87b5111e033c06888e106a615b44558a6100a6105c57d81c908e6111c33c86928d7b183c475440b832e061a100c20108e100660fd81e1001e00243de82ad00322cfc5be4019855a07840fd8019060b065c0fe4207883a0bda00cc009055a003c3de81e103f606645bd8b7f158a2dc428681f7104a21e447c88db03c20ab40f4800902221f8c00c86bd040e0c140488056840f21e400c8257081623fc24d81ab040d1af615c82c5131228d2205c4ab030e0854122809108150c162dc85b711ce23fc19b8388840f095c2d7887900322ba448184ed044e07240238b83032609ec0b482070d561abc3958681096e0c0c35e88ff148e154c18246bd8956061c10a8245081702641ac42f7877e102a103c04f008e240c2768879044e226c46487bf05ee09cc13c824d13ae034407180e70c46081c47386bd048a0a9404c82e70d8e1b3c490870712a20c0c1a988fe95d3089c48184ed1706064c19f889b0f7e1a2c48d8921170e23fc24d81ab0b6e2714269827915ba03445744b878d1a1cac345891b120613b42558187034a0854122809101322e0425b8b8586060d62205c0d108152e0e50288ff0956061c0d281c50d161a3448d872b09722e062cb858904e52dfe15681e103f62df259fcb71167d2df60cb820296f7095c5b74b7981a211ea0fdc00f00121ef4156806903f6198a5bbc12f0e912dd640f8823104e1e044104199833208941014b73903a08e44774b6d8ad215b4275881e844b14c45b641fb83c2003c00487bd055a095c0348065002a265425686a90bb2051417189c7044a07ec2854b718a8214cc00a4b6f832e21725b6c53f0029085e10b82e296d72dac5b688f509ce23da5b6c4e509da23f25b5c81f1046138441046e384ae271c171456d8ada13b427888aa8adb23dc27788ae861b1464260404d8326013418681cb0d1a1a4c39586e3098215b41a34b698c1e21125b3c57d0b0e17925b2c7c30c1e1ec25b1cb2310f51d261d0864100de187c3a4801b047215725b0c08d00d52256167889496bf0ad429e898f8b9e17c23dec2ad0212176c3de898e8e8302dc3a045078162141a4b4c5ab0a4a06444b44a578336099a3cdc4a512e11aa62ec879a8697176c084828886170b1447d4019916223c448184f10472014c21083d711921efc44d860f120e0b142da834b02a605640ab8b5f16c206a431586410db61aa418581ab116213c402988ff0032224434a86930dce19741a480f101a20cd2354ca5715ba03c435482748033062400c819313b223e25b0c5b503921a2c346891b128a1bfc13985850b2616644d385fb0a9e0fb25afc0b1016e03745af434b89e208e4029842105da277c36581ab0352069c32c86e101ea) (ReplayFast.packedGroup 6 0x198c005801305fa24d2383c00b0026005439c47038026002c00a875c8df70c9419083770dc7004c00a82fa8d8b0c8429f84ca8cbf0c7420040418082011420c457d8b0e15f432f46bd8d7a23ea354c6a9139e241a354c60b02d9158e2b184d88d27264c0e4468587922d6c20c448f891e1052031c3c91211000e00180628043000c01040558006015233bc0030ecd19d60018b408ce7000c5b8422580060892331c003168d066600181988033000c00c413d800604f222bc00308ad002e001800a8027000c009465b80061fc2321c003102118f6001878a802b000c00a4639800625b231bc0031329090600182408283000c0a0407d800601f231ac0031215186e2dc886e886f048c0958437021d181e18184008bc3148c22a459987f600c41fe458d884222a22aac43b0b510f1e2c4857d078d154627684b8878f14742768a38875f17442f8437191ce23fc46d88b1066e24d21b7c1b901e50d7e2c4858d06b60d7c30f81d702ed0d9e08d82028007000c40b42798a3e17a210bc0bf00ce04a20fdc3af0aed06d611c82e88123147c22985e880f7089c10240798542250203ac1ab1489000e03c809100ea230c2738003051e21ac11c836f06e20d9c03d82a9054e1fdc41a8521036a25043ea41b581221b3434185710aa615520b7c19b03420f3417f407b90a2024403a88c300060a3c43582391176183c36888ce80eb000c0488217117e01ec41a82b11196146403a407b80f2085c45f80910a3a01d610b88bf0b560244001828f10d608e42cc4003812221ac11c8003106a01d4465829f00f6230c10b85e1117d01ee435800300ea232c41a829f012215442aa4003800601e646580758c2a22ea001c1e9012221ac11c887f0f4a01ec13c84b1042e230c0da84e7035601d457388cf03f60ba436386cb12361a3c4e281c50036092c126816f00061a1203ac19f0f4e0dbc03c807506e20d9c15082950fee009c56982510a7202fc3628765125d09e643585df012208e403a856900f609143d3836f00f20dc41b388bf0a8614642d589c3004e178415087f704f2230c502818914122b4c1e345e18b56024428c859982b61556467860f117515462a984e7046214844a485710e6624ea2a6c9a50bc5152624f864e875305fc0d940918122231a1d3c29f0bf107ee1d38367075207ea29cc19f1411102e4e884de878f07fc05f8764874b06ac138402980520812182c249112909e61d2807b0752135c2a484ab0365085e1d283a9143907ee15c82bb114218220d6c15713f9056e4d98131924626ba04cc24d019a09da048c6171175018e23784610029013614f8b0f124624da010c257001e002415687bd03c207ec0cc8b7b003202641bc812f00aa12ac010880d101e1e3440f8819032e07f410181871412089c2868ac50a720e340d280af104607dc3e4807f01220d8441385b5058a26241388b8104e603442cc881b06a6204c5b6830908421c0a010c09900aa056c5bf838d0a720024156800f0f7a07840fd819916f62b1428682570956065c0fe818703ee282411381a5012202bc010886d10ee1f3c276834506b2219a010c197141202bc12b82ad03c207ec0fe8055095602640ad8b7f0a7207dc0488187034a089c1c68009001e1ef40cc8b7b158a143401088d90fc20d642b68345115d00860fd809900aa056c5bf82ad03c2065c0fe8257095614e40fb8a09015e024403f8187034a089c1c68009001e1ef40cc8b7b158a0de40f48169022213b402682b9058a0b041618a350bae1f9444f87c3119a2374320863d00c600844eb813106b222ca010c19300360c4c02480210d25056e02a82ad001e00243de81e103f606643b38872825f16b42d588d4819705440954055801e032c15681fb00121ef40f081990032026402a812f0a722df2097c2ad025e089c15c836116e904be0f081fd02fa09e2065c05500320ab400780090f7a07840fd8199146a0a142eb8105101a209c1628305044e09045ba405583c20ab412b80cb07de015451a859d0815032e15681e103f60c1202ac00f00aa026415681e103f62df44b683950a720e3403b82170c0e23ba02ac09906f20064156800f00121ef40f081fb0332095c0b481110ad2065c0fe8203044e01dc2868395071a0fbc0c3859d14120a1c14680af022e085c4ca80f700fe126402a860710e1015615c856916d6032c2d5805509721cc439686cf0d2a1d4417681c5025e28143ef412f8b06054c10840cb8c0e23aa02ac0550c1e23b202ac1930572126c2d581ab00aa1b1c36486cb0d9a246c395876b0d1e1a0c4e28271096e07242ba8577049a00e41a1863480ab16dc0d5878109360bb402a86ab0e6a1a344e2827107e6134c0d6824d007204bc2a682f50e91015617681ab093616ac39584b705e6015448d8921138a09c41f981ad049a00e409783a1122d015624d85ab0e5612dc179876b05d20bb42db81ab0f021a2c3a681c90aea15c42bb8037068615342aa85510d621acc30d863500aa056c2f08455078e166a02ac0370bc628bc2c886390c5618fc06580548c6b0bcc2d588290c52056c517461b85e616ac2c9824d0bc6056c414455183562714138824d16ed0fbe10a81b481330ab40f081fb16fa078400780090f7a00542568197055a198c354810501322c8c3714099801e00243de80150a5a026415681e1001e)) (q (ReplayFast.packedGroup 6 0x6ce14a802681e31f6c07882c5103a055c18f883b053a08bc1738157016a1b2c32c89d50d921bfc363894512361ec444588b903662a2457081df14522a7c06780d10e3e161453c89a6863f207405a8157063e0fae3098b72863f177c17686cb0cb227540d9882f15e106ce51d841d063d03c616287db0366207411780f11476108420e88a9063e0bb407280eb04222a2c3458167039623b4276853511d50c7e45486c70d961a3c10880c901ce070c0d281ab062326b44764211928a246c1d2840a81e3207411787fd0f62222c45c85df0a1605440ac815312ba03c442b80010b920a443c38249088a118423786c70d921c0c48d86b5128a1bfc27a82cb14c60a042fe83eb0c5610ac18886f281e322e4445881d045e1ff4285815902a625742ef8a8b02ce23b407881a90aae08443c186b30d2a09c407181c2842317ec2ff857f0b261b0418f40f1951620743d8888b1172189c32080f111d616bc276851d0dfa224454c81c5154628a41e186ab0d5e1bfc341838104211bf6345868d12361d0451440f1951615a42e8881d05661ec444588b91286128c196893b0dfa264c46f80d101e2288402487130d6628a24c9c535079e2c2438146fd88de2872078c0d11442276c078450b911622e417686c70d96246c4a286590d1e1bf40278049153e142c2c985fb0aae2a2a37ec0f30386032406881a50356237c47689ad11522244545450b8d961a3c363894512361ec444588b9153e28a44d3824b0c82275c23c8a8b074a237c448840b91da2b3c20541df96920bb20d9c81d1076184c4778b7302ce23b40d98a3b08421074567899311d613b40ef82ed01ca03ac0e5868b1236251420541df8d8e1b2c48d89450d1e102c07381ca8367207441d861311de059c4768b73111622e4417815102b2054c4ae8ab103660ba436386c90d96246c3478aa083671ff441d861311de20743d8888b1172177c37e85fb0a96155c14586bf054a09ec000846108de1c0c2e685330952142c0f181df03652ac644588b90f061dec35986951543264c47584ed0e822a760e281cb153e06a458c46fd8afe164c2c885c90b8a0a941c086bf0dfa0a2c48d8a9c92bb02dc05880e901ba1b7c138895d038520be0b388ed0f62222c45c82ed0d8e1b24365891b128a1cac32c868f132623ac2d784ed0e8207140e5850f0352069c02787b916562a7c05886410b2e269c31184770aa212f41c186ec88f720bc23d4a97910e21f44d68892948b02e452244898cb21222523c7ef017202fc1784a45817e005a521c7e71012008405c80bf0e2d28be37f89fa81bf06a40e180df04e128a656e8a9e93f715fc4fd46c195d61bf22e2c5c90b8a171c15286c10de517b62f68000943b14ec2f84a199122219a509c0cd0c5128063fe8a31124b114449246a7809203d22a0c6d50629095e12b88ea847f1a9c11f43ed88de15042f8431f8b2217141f643018996131418f830082df0c6c0b789b68ca70c6c500816f82de0ffa2fac5251621160648f85fa88bb0f2c22e40d38ca6034a20dc5ab047214640ad4167858a17d40b344138246049403481f30ef211c2123c91b048e104c133841b033a065c17e4413928a246c06484130815052e4c583ff06360cec49a841902962c5225dc4bb0b021302508ca190bf9283e3b485e6821b0a1c086828c8a7b246c4678a190749050e255814284af14f44df414384ae050a4cac91b128a09d450c8a2692ef25dc19b899490bf2544540885e9287128c33389610a5e26fa1cec1a9073905160c48a96821b051408645f58bea250c2c989c49287154c27386710bea250c1f9493f8b920c1449f85fc8beb1ab43be86af0d0206ac27385f50ce1074e2af83050192069420d841703a60cea0e8c09d03a127e627681910a3a2a844fc84c093fb0ce40044167858a154c2ff87830efe1acc340816693bf09640838b4f002527460d58a42938f06ac18249a5958e09ca4c2c197130906ce0d984d887130e240198354922f064c48b46c3928a246c3614247848e169c56b46c3866e1b0c4cac0c9081518060ce8266881709c413a81a50b26269c2fd84730a96102a0a6c6c312ee18042d3814c8a6b0cdc251892b0cce14d24c9c4a312f524962d682a1124a1d1a374c6e909b1263601c803b04e100b6016832892db16f45568afa92a308bc587466789b6135c0bc8666927709440a1400989461ebc26d800902f2276248fc54b034a137248bc3130979242e0d486ea91a3041c56a859f0159233e48d894516b9213e427826690230f4440848cb967a00cc1ff48c791ce16f4473881b11c6238441c849b0bf1230e47188e5117f08e436848bb839a061a450c43f07a922561538842829b0534144487f86360d42435cb03069117d62c785f509a121460068107145201f229ac5350989213e0cd81a10ea520d64738739053e067441c439d873a247a01ec039007a28843d6410195620402414c0c31319205e46e85b311a1204e05e80c514f5204608380ac8fef00c426347f18ba6175400a47d58a6213223e9c5d715a91f462da89068f7b241c2d988e680c30e1400f8060845b0b0411682e88c0b168c30284148f4f1f4c37d47a58b6a28423c5c5b510f51e062da8a0e8eef16d43f2466388b2198a3b3c00d000a1c9a3b2cb0d07fd1d2637d85d30fa51cce0928129027e02340b2466388c6) (q (ReplayFast.packedGroup 6 0x2552214c04f00a61bd2208ca6f128e15d21c5c5bd00fe059c3ef82e710020e2c147829f052a20fc013825107db01543b38acd1412067439383eb820e0ebc597812507a701a403281410bb60e9a1d7c45b08d20e9e4ef85d900250e2e1628893118208e42de85ad083626cc0ad88f50d8e1b2428f852112361ad43b5883f0bce111c1b781018202009a1b7c80100aa2b3429c405182b20144503431f82ae2492188c49b074d0b9e1508941051b248c10f4283846a2bda12bc5231459088614f855a843f16b41508930843b11343784217888e179a081c42d0786040a109c2ab11290846404819d032e1c5a03fc07f1039063e18488ea81e306941824035872200d203fc7db058a01fc078883b045e0a3c0c788f105560acc01387fd14620b9c36386cb1236196404588a90abe0c140d687630192069418888de831f1f6c162807f01e220ec11785ad14022c3c02682a90d8e1b24475802712361dac267850d04be063a0f9c1590c81063e4df89c711d903c615882af140223c203fc07f01e20644475818b031e17cc0c482c503e623c4545861302ce23b44df84a30a5e14ec3818213004e172410887868427173c128893b043e10fc26c8b13051a08841d441f3845e0b143ed888b0f6222e42d6829f161e056c36386c90a1a145c294891b128a1dac4df8a270e8e23b421283a5029b284c37940f181e223c441d83d700fe062416287db029a25fc5048267004e16942d082550b92084c30983ed0eba23bc5b9806702ce23b40f9815105da08463638201923625141828a6d0bf507ce4788001086e118403b831f0e05053607888f110760f5c03f82c50fb6222c3d888b9015e08042e881f3029a184c3fe8a3107d61114227844911de0bb41d78a750d8e1b2c366850d11d619643418193031a13b4045857114d2155c37987b90c5228ec20e80cd0421080605780f111e220ec1eb807f03120b143ed80270492084c0888613155e23bc5b9816711da000c000815105da1b1c365891b0cb2157c182897313aa03240d2820111bd084e12487fd14620fac14989dd035a247436386cb11be23b448d86590abe0c1404580c9034a08064d688a8829b03c4478883b00fe06242e8861311de2dcc0b388ed03e605342d7825683e7044400c8aae829b02bc2f982c50fb61ff451882ed0d8e1b2436586ff0cb2288c04588df11522b3c361814d08222c32078c83b00fe062416287db0f621ecc45c85ad0b7a28040888ad301e22abc3ae8a0900ce009c14a80df0e8e1794222850d042e04ac1018205042604f2078c7db058a280408885bd0b5a20ec03f818911161ec445c8021004e0a5412480df03e501fe2f983d7058a1f6c44588b901e223c42d685bd1402044403f8027052a080442f86c70d92246c35a876b0e8e179422684470203092408042018be60f5c07888f100fe009c14a87db058a280408885bd0b5a222c3d888b910760874557824901be1d1c2f2844d088e080414a888b0f6222e417482bd12de2adc5b989570a2611bc47540df8ed2037c48d81a70609087641d85f307ae03c4478807f004e0a543ed82c5140204442de85ad11161ec445c8169032e092406f81f38e8e1794226844703e60806363891b0d6a0406080855e83e7143414a888b0f6222e417482bd12de2adc1138b7312ae07fc28981850e0a23aa06fc249052a16f43b4877512361ad44a286cf0abe0b2c16689a90502289c2fd8ab7013a13fc215828280ff17cc3ed82c507ae03c44788a01022216f42d6888b1172094403f822f12a20a7c02686c70d9223ac48d89450ed617ec3a387950bca113422386f10a1a14843a180d5155e099c0d0875d025a0e9413881a908fd03560cd899c80ff17cc1eb82510fb60b1407888f1140204442d687b3107600845578267033a1d74083841302a204b406a81df088a01fc06f41df820e1ccc59780ad00d2167c1e989de81ab17cc3ed82c514020f5c128811100422abc133819d0eba041c06a40df81be077a096c0c901a2204446f40df81de0dbc3cb865480ff0f5c3d985f301e21f6c16288f1140220ec0888021155e0944133819d0eba041c209815100fe035651d842110220354454873302ca01cc047809705c628ac1ac838f0c8501fe2f987db016e0b141eb80f111e2280441d802104a204445578267033a1d7404d853911d616f42d6888b0f6201fc09682ed0d8e1b24365891b128a1dac3478a270bf6178c06f87090a261464291847f0dd61d143a184290c462b7424f867c825b20ec010875d020e026c13d88f10fb6222c3d887b31172089c114823703e61dac2f18513071604b41718073043a0594100812487171ec445c86410a161a5c0eb41f38d560dbc51480cf0c8101fe2f987db016e0b141eb80f111e22804010825102222abc133819d0eba041c29c88eb0b7a16b444587b10f6622e44688ad5050a032439985db03e607742388123071e0e2c09f807d00fe023c29982ed0d8e1b24365891b128a1dac3478a29074a17ec2f180df0e86144c28c847e8a670dbc37f872b06b222a42778a2486df1aac32b836f04e1142e44587b11172190436f888514522b7424f864b0d5d13d628984b8863f14cc102400382421184001867303c6080a106c31f10090826104820d142d091e1e8824688df27942d28928881702dc35342018ef2080218fc0bf0eb5) (ReplayFast.packedGroup 6 0x146c28e8843003208341338189033a07140e5875b034e013c04d8a9f0dbe188c4d384770dd9083640280b9041906de40286cb0d1e08e427685af0d9a1a0c364872b0ae2152c0db88430032299c0c48a0915a608320dbc5af036d0a0e3668683047213b453486cb0d1e2a6432c86c71236232444d87bf02ae02d404588b10506146c15e85930b8e09d413986ed019a069c31142bd8d96196436389451236232444d87bf0bf617f42ab84730d86239c20e80d112e611e45ab42838d961a3c2768a990b5e1b3434186590d921cac36389451236232444d8a8d0ae2152c2ab87b9083a239c4bb85a3147d06de27686cd0d061b2c34786c90e5608e40c882830a3a152c533417180721f8a06ec9bf0f26136201cc0550072208c3f0807f01ba03a614f82950542210401380df81e2200a06ec8970b7a16b4266807f058a0c7c40180e901be14344df898101aa067c13181a104be210400b89510a52145c36386c901ba1dac01385e7020e1114094812507262d8206fc803058a23143dd85bd0bca056c117884101be042e078802681d30b1418f8803112e23143dd85bd0b5a01fc47b80e9143e148c289884101e2009c06f80dd0bce1b1c223896f156e0af455d40f184a20aa401083ea81d30b142de85ad0bca2c440ad87690ede054c0ac822912362514396862b0c8228a42fd874b0626064c23f84fd097d037612485bd12361ad44a282cb050217ec513842b0dd500e602a838b007201fc162831f0fce03a4147829f052a202401382511486040406e821081d30b1418f85ad099a03a4078850d0a4226fc0cf880881e3128c2de85e502b61da411a891b128a20242fd819f0a96040426c80f1004d03a618f88150f1a16f42d6879f103e17943b487750ede246c35a89450d9e1cb42fd82e905d6155c2b78235047a054c037868901d204040138305049209fc0b881ae820320245218a0881d3062410884b90982026c24f8313111900e62de85ad00aa08e401c839b074229bc208877b0efe13b43b58683117a08842b984a3106614344934039871616f4173823900aa17cc1628101051e0a7c14a80270072128c12880e90a1a130c4df80d50312067c01982630e221fa40858107036e0bb40a88123024a0e5c33f806b0bb201cc0388982836f16f417386cb08921a3c2c140e987ae17cc03f84a30b7a0b9c11c85ad01d213c422482ed02a2054c0ac81b7033e14e44df84c7015e14fc298830300620c9c4b0892b069e01141ce85e3088a125c2398a270ef61bfc4b28372873b16f42d687690ede251438085fb144e267c4b285570f5a11ea0dbc15902a613c411c85bd0be620b43c88831125620e420e80d1073a19543b48aad131210b44b981b7035225745ab439d906224ac41c80d1083a1e44266891b032a10b41ce8a208893128c2de85ad0be60f5c36386c91236251437f85fb0a96010c26c81a5085a067c29c89bf098e02bc29f8531060600c44b2832712560dce3fd870700422b4c1b9442d906209c449580d1107103a625184b10b7a0b9c11c85ad14c2152c2a7855709ae13640d2842d05da054c0ac80e9155a178c2238aab157e19dc0cf853915a602fc17e40e98eea1dbc3b886950e021a0c0e480e90aed10b62de8a610aae1b1c36486cb0d9a246c4a2876b0d1e1a0c5138aad039215dc01b8429027609c201cc5bd05ce01fc178851900710bc612887ff107a008458f8a09033a037438e40398b7a0b9c11c85ad09da29842a78557089211c455685e3088a111c21682ed02a2054c0ac8abf05e225b401c803700762cca178c021148e2824092819d020e0bc2216c4ed0b5a1b1c364891b0e56113c4c6823909da16b42de8a610aae11c42f18447155a153c21686ec88e313b411c87750ede1dc436786950e021cb434182ed0aee054c07481c9007611be1f9844f85e60be425b444989da08e42d6882d0f220fcc55685e3088e1bb4379842d05da054c0ac862a885b13b42d686c70d92246c39583dd151a188c066824d04e90fce3b4877512361b3c34a82ed1532054c0ac8a290c8104062de82e7047216b417486c70d921b2c48d86b5128a1dac34785fb04422ab458d89af0bce152c2b5850d0a32111c067888f107a1bb408087ff111e1ed40108b1f141206240ce81c503961c740d380490136188a074c03701d603a453e842887171f242d6805500fe0b140a2422d820e0ebc0924145828a0a3c14f829505421f2c3e3802704a200845428a09033a03743aa4145847216f417486c70d921b2c4a2876b0d1e17ec4d7854b0a1a14642b587dd019f128c54389be80ab0154412890302ce23fa02ac0551042208c40a880f0f1a16f42d687c9058a19c418f87830ef61f9c367872b0ed6088440482af019e0a54013825114862794504879f028a207a067c5bd155a0b142d689b3045a0bac2f38b1b047a054c5944055871623f444b88c50f7601fc3f082c5063e200c067828f053e0a54420802704a201541f5ca451412067400b80dd801a0faa067c1ab058a16f42d680cf12de0bac55b81530c561b6c39280dd085a1da44d785e7089a255c27b84f90bf61e0c3bf86b30d020e941f984d501a210de2748330885b246c4678b79074903762d684470782179c3b4891b074a039406e89f4819f16f42d686c70d92246c4a288cf0ed60e942fd85e701a2033c2ac844d088e))))) (q (q (q (ReplayFast.packedGroup 6 0x289a039c0eb00a616f4272849b0b6213342d5832f00e6064c3b688c70f5a1fec0f3839d01860abc10d81890eea2b4c50485e50e72009c286806700f62782179c3cd033a0bfa0f3c5b100e6126c272832f00a616ac2de87ad058a11941ce84b10d161cc43ba878302a6056446781e710aa179c163846080e7014c27282f505e6221c20f8072865f0e841cf832f116d064e3b684b3031a064c0ab85b10b561eb4162839d03562c4417587750a46144c363884b12361bb4139824d0c4512ce0ab805309630b14232891905d50b260ab85ab0b7a2c5c50380f3046e195c3b582c90bc9122e20f88de859321544258523059111fe2d5829f0be908ce2da823308ab006446944258786234a119c0eb0c2e08ca183c0d11236109c48f8270846708cc1e1818911b6235440c88d90b56064428c8239106e106c4e182a110a61fe450480210cf508ce2da8019116a220c45288db11aa206446c82330b7a16ac28c85830d161a344a2872b0ed6143c15289af0bc60c1c1508455084a0b1451344778be60f0c40b403380660bea238c96109ae199c28189be88d708e406788e288bf167c2ec85db0df60fea067c5bd058a128c4d986c70d96246c4a2868f0bf6152c26c81a504e616140ad850d0ad6033a075c3c301d5112624d8b53138903ae3eb80eb0fb505e6281817909b103ae07586150fc503ae07587da828b077c235845f049d03ae3e48477089211fc23885f30eee15a40a284a301d511fe14a829f0f9a14e43e544498f92030c22487c7094e0a842388145858a17cc3bb8569047226cc0a280eb08f71b1c2c2895f1236152c37444778f921f742d58471028b0b142f987770ad2051407544718c2e1f82230c523084a255a1a1c51d03221b2436586cd0e561a3c34184bb03960d0c2bb404d845e0132227c5bd0b6a26cc36389450bf6153c51386cd0d061b243b5891b0a42081c2f485770b0a10941be83b104ea04ec55441718b5616c40b84449818a02f43aa417d82fa204a216c2b90a962982188c4e5062110a62848185095d109e2da891b128a2b1c4b943ed83b6061a055c0ab11410fae005801514f50f5613387f70b950f0e2da8018875f251448d8557035226921d4c3c10cf10e9e0f0810c873708c41d34037873600da173c5b505cd059e2d88166857b16dc15e43a78b5e27e21afc69706bd0e76277891081c716d407143978b6a1b0a1c5c5b916a90d16277834486e716c44f74037806e10a2096c25902590c362d589bc80970b5402542e7859e24fa171c2f910990b861568850856b00845ac422d855a08b2001c2b500050b2e2d78916857b13944e841ad852606b203ac5b100e90a962d5830c85230ab41d74283854e2612127c2ad074d091e2308b5e84670cfc5b6421b84a62dba016c3930059083610d83a8826729c40998a50841319c424d8b34840f0a7c11a89c1044107ce02a885a82170a7c14a810b1081074e0cf8100836f0a5445f40e58a4a03940a98b10835f054c0f941718aa614642de89af0ed2251416285fa80ff056c47f401980fe185400c4017833a005a075c7e102ce1f7a072c0d1058a16f40268ae3041208cc3b4862712361a1c4b98271049606ba038c7e710120abc0808a4300e20842071c7130e1a1acc3be858104e1022e0ce8a0880e721ac4514071875e2cbc03483a680ab094440083ed107d006603f8617003100e65c084d2803305c401c805500fe17cc1eb82c505060a3c00c88f900e21b1c365891b032a251434780730116038c01385c9154a17ec2fe89fd0a9611cc0e9408b8946240c41281890cce160c19688b11256081c473407387ae01fc02a803902e2209416285f305060a3c00c80710d961964363891b11f2240c05a808b116224ac15e87eb11cd01c62f988f91206209411c82ed02a2055c402807110be0004421845b08d2067c54a8531137d01c640288f901c6067c13181a103361d6c0838123024a0e5c03589e300e601c41718ad481c7094440288f9094620944df84c704ce0e4401880b9041a278c4ec86770b5224ac2a3837507a90066141828f007201544128171058a240c11c801905da1b1c36581b71236251432c80270b9209242af82910bfa25cc064884308e6239c20b86c3048e22c405789d4803300e4481882509da16bc141828f02e20b1411c88c911361efc1eb815102ae054c0ac80e50d561abc35886ad0dfe1cac316877d1532038c0c68019004e00042e482d1088a1904595861f0786093c25983f081c713b411c8a990cba05640a985af12ba072c0e280e301d606a436f8b570c820f0c283863f084e122a072c4ed1192226c3df82a5004e0b2c2af8a630c82039437e8a98854b13b414788c911361efc13d801905c21a2c34689450e560b9c28d851d0b8a0a942fd86bf0aae0a2a173c4ed0b5e1544260859706262a7a170ca9915390066128880503120644133884300320832141c0390be601544128171058a240c11c83d705d21b2c34786e1050623e425182e111ce24ac4588b07084213c40298583065a06245a1834885c30ba436381951236107406889731442292c30e428384720ba4365868f0d8e251435a891b11361efc2768a99050606dc01385c904920b34182855f050217f40d380cd05c106de14188050d9a1a0c11c84ed14d21b2c3478a990d8e251448d88c911361efc12882a9036e) (ReplayFast.packedGroup 6 0x1dac363877d050221544d7874714be289c21585e081970644065407f855224b2028c07f11e201fc1e188db00a203ac2f988250fa20b141fc83c90c2e240c0b388ff0946079c5778027100a0bcc17341e784a2079a1fcc82511620ce4473876d11fe128c30b8470865f03145a2407f80fe0cbc2de805101d617cc204802707f22cb419d84a30c322b2c207c2bf103a20ec0e986c7150110262f983f907922cb419d84a304a216a42ec85db0df60ffc13184c687f317cc19c83f90946135c33386190af226fa1fcc39d10390f1624588a8873b22a446f876d11d90b262ed86fa84030f2442c893483cf0f242d485d908be123433141b781a2079a03fc32f00a203ac03f8027052a0afc2de81b70c2e208c16488210946074c36389b314be08d43f3820110110b9e36389dc85930afc33886d10f0608d4367880914be067c59387e6836f0a5415f85bd036e128c30b83f903a61b1c4a88a5f1082200c100c19f164d074e2da820081bb08e4251805309e203742c141b7852a0afc2f9833b0f4a185c0db88fd049208e44d986c71236157c4b980c9129a11aa0dbc295036e0cec45781ab0eda0b9c1ce88c281bb07240c481a501b901fe197805101d601fc14f82a1051e0b241e280550812074a1e2c4a3078a1fa457789ff07920ce4333440982ce1db40c983c90c2e095a03fc61700fd079e48d819503cd01fe03f84a3078a10244048823046a148416285b5136611ec0ad440989460f142de83f910820b142da822f05d21b1c48d8945144e17ec239854b09ae136419c81a50792286c13843f9847216d406743c584a2067c29c84c707ee0fe422f85a880ff16f42f987a500fe208c4108553058a17ec3c186cf13660bac11a815703a7074c404407f80fe22bc47e84e903560b1420788e50792095c1d0c53d01c7055c071407f84a208e403f8167115a20fc02984f1033e14e44d980c5017a1b2c393868f03c2129c349407f847217cc3d2852102ce22b4460889300fe13c416289b30b0a1b1c36586cd12361a3c34189d30aee0ec454f439d88e624d2197c42500a20cbc013829507862064119861711b10cbe19783c310310cbe30b832987862364119829f054220dc3fc80210cf614e2119c2390b6a2b9c06788d681c71b1c17540c181c60ff2039c0c1025501460398825046601440398685067617cc3e888f911e222c427780eb00a60b141e4861715de240c402823902ae0bb436386cb06861a3c4218583039206240d282f3004e094450480c5017a1d6c2558a1485e7251448d85c91422157a028c073104a01cc075823311e222c447380d1058a014c20f85f30f7a1efc44d88c911f2185c481823900a20a3c135815102ae20140618467005b04ac016840084d71224079405180a613bc59981a905d22c5c02886c70d9606bc48d868f153228a2065c22f13cd01ce039881f0466032c2f9830b11d616d445580eb00a60f2457786170ffe23dc2b681570542250411c86c70d96279c1d789950cb21a3c0c4844f0492072441e802704d62c9450440cb8466032c40f41e7966e25ca065c0cb051e0a5414f82a1004e0bc447540cb91d622ac075805311c2107c2d985f301961ffc0618467080200b418580d1162e054430b812b11ee15b41578239107a2ccc0d4844e8197055c18580d1162d01ce1198073052a009c06582a1053e290c0808211079a232a065c073052a009c150829f051e08cc07580cb0792094417987fd0186079a183c599154d0bce1e485ab0b7a185c577856d04ae0b142da87890fde1fa43fa8519047229842ab83f30bc611144c58b010b3202f401683290e460e440cb81e10405032e15080cb02171ff41478251125a030c4cb8021033a05143ae40cb8be61e0419c82a1053e0a3c0c980d10592014c277876d083e015430b82f3018627fc233810b0802062411c802d0196252a179c2c50b5616f43c487ef0fea200c28c823914c22ccc2a58557034a0fcc26f85e30b4612ac22283fd0b3202f439142c984a21e8c41887f3004221741798aee8327094441c87fb0042217457783cd1069038e1fd859901760bea039c23301d601cc0c980e31039079e465892c81c70f242d586170f3e2bbc0718b10832701cc11980eb03262074072c5f30f0216ac40a878d1036185c072879f10122c440ab87e715de2c9c1e68210832720740b886171045038e0ab87e680e701cc20d88af0c2e22a2039c07301d608cc27780e307921a1419d81e70836064c162804d11de1ff4559883b018619d41ff88cb0a5a1584016820d0405064e20d84ef0b5616f40ab82c50b6a2c4417585230a261ec444588b90325079e1e4861703ce106c12bcaef1005079e2d585bd02ae04c444b88c50f760b142da8b1105d6148c28981938d8e1b243658945132a1dac34785fb049609344258ac30de62a6431440e38672064c44580530be61e04476848b0b5616f446f82c501a20c1c58b80e30f621b1c3b4815302b225bc2f288550a462ae451683c50811064e0f386170836014c4018193058a030c2338151009a100455a802d0255079e02981570262064c30b848b1116237c3d880d111720b220c9c8e5058a034420f8b16826316ac28c8131128101ce07585ab0b7a08cc26685b106761a14039887d0f42229c16280d1074a1aac48d86ad0ed61b1c3be85e510aa01ee55b896f04ae)) (q (ReplayFast.packedGroup 6 0x30c577812501ca280c1e58667069e051c24b404389da04ba01bc5f30f0203ac30b803b0b7a0a5414f82a101d2009c178823903260b142d584ed0a3210440688a610a96155c01b85e30ed21dbc48d872d131a11ba01bc0430472111407284d9034a09c459986af12361a0c363857705da0df40a9803681cb168c2558306802f038c26680eb0032005c41280e5103d005e2f9878101d6185c00b88c911361efc473890311f208e427682c5136604be36386cb0d9a246c4a28427075e1a3c34189730a9e2a6412589a7049a188c23a84790c4e1bb428d81fa802f13340758617007604bc472889711ee0b1402688410262095c40183cd13fe086c00b41318b560b14068815705d62c4436386c90a46144c48d84270ed609c4425890a825f03ac11c812f004e0b1417486c70d92246c3b580b308c22382097c23901d60944162841b13661edc47086c70d92034448d84270ed625cc138854b1342069422284d90b3a12ac409898681c700b401d861700320f5c19e812f01c600fe18d835506a200fc0498653018a015a097c0cb0b7a03ac14a829f0542009c0f98193058a0344074837300e31e3c40487e700e2119c10d83cb0181038e06580e301e3207c41081711045038e2f9878101d6038c0678027058a239444b88c511ee09240f389728197032c48140e38b7a033c47288fd11ee0c440d582c501a2210413880f11236038c40140cf95ce106c47a401982b6113c2f987810032206430b841f0472059c46b8051019e0ca40d94051805a006440c8239058a220c3d488b50b7a03ac09788d5040e146420d84ed106e270c53082a1004e155c3fc83f30042178c33d8445141206743af822d165e12540b0806900ae0cac1ac403b807601441598163055604c42ef85ef04c2262c000413180a200ec07582ab05620acc01383c51039014601d88f1005a07440be831b00a20f2413083fe80a305f40e8813100a100be18d887f06aa0ee42bd8057005e2b62028c02d063600ec14780eb103a237c477835700a220ec222822f058a0ba436386c912361dac4d0897283a300ec47885f3007605f41eb82090f020742104c5f3005a00ec0be828f165a0f24130833703ab0ff422285bd103a23ac47685ab058a14f450741d1903a03ac46f888b117223ac06882c5009a20ec15381ad804e09240f3855e82fb00ec212415b8be6236c3de8018826317cc01d85690c31032e412816711fd02ce2de89f080971384104403b8c2a00ec016804b04be098456d40518636242420085a304ca25c2025c0eb0c2e0f5c1478051004e0afc2e4804b0196240c44b88c5156a23dc52f85ab0d8e1b243b588550bca1d1c4258523088a1bc437989b10dda1c5434d86d301661724130898703a502ce41180eb14be1b2c32c86c90e561b1c4a286b502ae23dc3dd88970b920afc016833f11fa2dac2d882c7093617f4098804915c202cc0768405084504c618a84bd031a075429540cb8096014401385c9057e03ac01683d7067e17cc0658843055e201452f86c7128a29ac41287d1047217f40d6847306e1032e2e482bf051e032c098823905d21b243b589f1107a0abc3ff41318fce0abc40440cb8b9200b40758a5f0d8e1b2448d89450ed629ac4f8881f11ea08e42af8305035a03240d289ad11c1012e0288027057e0a3c30b81e9056e030c50183030096240c47b804d1045012e11a82e90d8e1b24395876b009623e4412851d09da064425d4051851e185c154805102861ffc40288030b56149411a815a80a30a9c14780eb0c2e055c0288213107a2104098880880a3185c028890308fe23da028c02d046a0bbc36686830d921dac39586c7009623e4412851d09da064406585770976011c1d58b848097251448d80eb005a185c2f985bd143e24dc1108b670b0a0c2c3388a2712e623d4239839711c100ee30a8617051e0f0c01d88db11b208cc40c403b8096009c15f828f01d6185c01d83c311b61fe446c812f055e081c41b403b878600ea025c2ab009601440a1c2a9054e1fa2028c04b01d6084c1538837058a0c7a025c04b0786236c30b83291031012e07585b50032236c46a82a908fe055c3fc403b91b6206446a813111b100b6016803b00a2012c2f986150286009c2e48b2d0676128c4bd840e828718541e4893b165a128c19d403b8076191c028403b80a2184c01d404b83a2109201dc0eb005a0b1402881d10286009c2b68425115223bc414823900a628c417686cb0d1e072401d88eb11161ff4149804a828717442f98251084a0f2449d8041028605f446541438792010412882ab0ba2099c596881302860cea0e8c61500a1012e12485c9009608e402989b30d8e1b2c366834312361ad434786830abe26a41408a9902d629a40e8402d80a203ac135802c878b237c3fe883b045e06b2135c6470c26185419c85f312860e72016c2c500a203ac0168027085e184c30a881d0c2a0f1420480530ada09ac22a818916e6072c34588df12361186124897288ab030c159846d15da099a135c05314622dcc52c826a889f11dc22a441f88ee006446c402d8c26185445482ab081218541e2881d16e6237c02980d104d60544518846d018600b2204c5f30f02006444e407f84a201fa1fcc42113aa102c0588628878314a428b86f285cf111c1e089f483cf0a5415f85ab0b7a1aac48d86ad0d6e) (q (ReplayFast.packedGroup 6 0x2bf41f840e18b82111c1d4406d8e5a16b44ab806d0a26127433e83d9097d033e55b804f046e1b2c32c868f00aa03b2065c03b002e0ae402880cf01961f0c30687ba819700ec00b82b900a2033c02b814304f616b4037862b0d321b6c06580e10ed21dd43b789210d9e18cc380872d05de03bc07a840b13aa29dc137826d01a209a40dd81c113ae0cc4022816901622c7c071858f0b2a1284173838112ad038e0b482510c9a134c0e68acd050e2b2c2eb890481c3050c01d801705720144067805705161c84065862b0db616b4020847d01c60bbc36386c90d96065449086ff0cb21d8453b80ef01ea102c4ea804504de09b413489d7066203c40b488550b7e03842508b1f0bca06240df850d137e134c56640e385161c84020847d0c561b6c15c80510b5a089c07180ef0caa195c0ca89210dfe1d8453b804501e221542df85e50a1a0a0c58f819f137e2b340d585b701d5038e11380410c561b6c15c805104f616b4137826d01a209a402280e30caa195c49086ff14ee03ac078c957089a2902075c8550b7e179428684f909ee0a0c58f819f137e2b3426a843709a1038e06880410c561b6c03786990b5a03d420589d5037603a419889d701c2075c4ab844d0bce163c4fd86310ca103860b488550b7e128458f85e5033e143427b84fb137e05dc566873d09a9033e02b85ad04720bbc36486cb0dfe1dac32c80411636010c52840cb80ae01bc34c827b0b5a005c03d87690eea1dbc36786330e021cb407780f5081629dc136826913ae013417780b1837607042a48a8d0a26075a03dc041019e01ea02bca8913922ada01dc2c3007500fe02089a10c9e243a01dc017057202bc02880b70162050c13d8057007610741f183db07ca00fc3ba876f0ee61b3c39682ef0472013407486df16ca01bc3208b2b01961a6407080e3031a0d7a065c0af00a202dc05886df0286013413d828b00de190459587210cca1a6407080e3093e0eec07f85870cf2032a074c89f0c1a225a065c6410b5a2cac4ab818d0a2612fa01fc1430b5a01042f385e90b7e01c4049403b80ae005c15c8051016e02c40a1827b01961da43ba876f0ee61b3c31987010e5a0bbc53f82d9051601bc32086650d3203fc01f835b089a1b7c56e8b2b01c618cc53f826f00760d7a01fc6330b5a00fc1f4863314fe190459580b715ba02c436f806f0d320a2c390827b05b202bc2d680e30b0e16242c585b904de01341dd80f3031a19e40e084f512ad038e057827b009a127c0c6817703ae16fc28983e0807f29fc320827b05b202dc05880af0b5a111c1f383df009a0b8c03680e1048609bc07981bb038200fa070c24b15ba221444f8611112d01b62df806c8197005c05781430196033e22680710bd1032e02b8143008202bc2d6801700f62c6c049cabd0c1e2ae203dc04d10aa01b655d8abd0c222ae202bc0b7016202bc0a182510b5a0ae400b806d00a22adc36386c912361dac02080570842107407083e30bce26842f485870b7616fc144828700e209dc053820d034e06ac54b890e80e3010c291804c80af005c15c80af00a22adc365868f046e013c0a18251140e0156136873b038501460a187e7104e1f4c1088100809b094402289e50ddd0116422883b0c222102020c5ad0081010e22682788083170410b403f85c612f201dc1bb01e500de19681b6805f17645a7402d84a2003405c8b2f07a608b2015cb2f00d2093a011caf90989005e0118017103900962538812802f00b400b8023004a17cc5968337005d005e075802d00760094011881d006e0b1400b86130be61e0446f87b311de2dcc01f82ed02a228c423680c308aa03941fe812b08ba100444483cd00560c642f8875d02f21c0a01fc0d11172222c3d886c70086246c21388eb04e2152c2518a64806f008c017c0170bbe2bc40b388ec804b1094011c615002f008c4788023005a005c30b83c311b600dc0654023804600b400b85f3004a2cb401f8071005d00fe19b83c90636052c06280bd04c6256c17e402f805a005c2f98023004a2cb419b83c9007e00bc40e403f8be600b400b8023004a2cb419b83c901860752017c0eb14620b1417586c70a7a23b2012c425004700b400b803b0c2e009414a829f054203a4013802307922bbc3f38167006e0152011c617004a03a41e18295004e20641948022804b00b400b8025005e00de19b8200805f03ac01686170076005c012802f079201040318653091a198c131879a805f03c41e480cf11fa095c16283a0804b0f0c0168617002e17cc40c88d915ce235c49580238b6a014200cc31b06aa0d440498057004a008c56d4017807600b42f98019002e00fc30c8569005e00dc03888f0806f23c4022881c805f26dc0178263006d011626682c50be61e041eb80eb11be222c45c88eb01a204c402687fd107606b410d80c304a201fc0ce875d03be041c3d581490cb500fe0168019002e00ec19e88f100e200fc0224071852a0a840858026808b23c440e88eb0be61e0407585ab058a237c06887b1111623b41d286ab12361ab43b586c70efa215403d89ae802f00b400c80e3002e26dc25182630cce00de022816e802f006400b8037104a0a5414f82a100e2009a01bc017005a038c2f980eb00761e0430b8019006e1f04464889b0f7e239c48188f904720b1402182ed02a2055c40289ff08ce) (ReplayFast.packedGroup 6 0x16e02984f101ba063c1a4401b8b5a222c45c87b111de2dcc47682e909ce06ac36386c90d96246c3b5868f138a2c6c021804100360934125890e807b170c20e83bf080603441248275026e0e2c35586b1073e0be435b86ff0dca09fc140803d00b5017611a852105d21b1c364891b0ed621244b9405b885604e4280817508fa1c7c595871a80af0bac174815300860104440401d802e0074354404d86ee0132028c18300221032026c01307d500fe2768191038900d6020890e803b007415d8026803b007445c80170c1e2332014c0bf0c01007600e829f05420a3c12882b9002e00a42eb85d90bb601343e288f3108a201c2718635004207741428117020e099c0ce83688053007414f82a1051e094415c8017050e00a43e288f3108a201c51a81e503ba0d2c56a871909c618d401f4029803a0a840288251057200741478289050e005c1a58ad5020a00a408b811900ae28d40f281dd0c1e00d202bc29f015500d63d9875d0e06059409e819d011e00d44324029857200a400e4045802e02aa014c29f0542005c022401d802e00a40a88157003a013415c8044809b050c2eb85d90bb623cc422880709c600842348069056a049c05180bf0e3101160a18251050e01144798845100e28d40f2834b15aa138c01f8718808b050c01d80aa807f11a4034827c807728d4128860f0ffa1ecc5578ad50c0229ea00ec05700520b940ac815302ae09ec15c8017058200ec0268b650b5a1e5402085b901a20a2c037862f0e421a6431d847d0ec21c4c35986a5003a14842948abb0c2e2ae200ec5ad0f2a17942f48593089a09dc00e81a703b100ee2d68b65051618bc313862b0c821c8431d83bb007616ec2eb85d90bb6227c479880711d2138c15483790c2e241429085e50ed21dd43b786a50d2a1cb400e81cd050a03dc04f8aa30736139c27888fb120224ac459403b96ca094401f805b05120a1c07b81cd008a16b401d824b0316069c0f5869d0d46193c3b88974803b07b40f5801d00bd01362dc80d1083a100c160815902a6005c3b481950ec200f4510828b05ea1c8423e835d06c616e4068841d077e100c16081590b5a1da43ba876f1236065431987010ec200f40368133035e170422380b716562b74026875880af005c02a4045878201040708772807716b401d80410f2a08742f4403b8ed21dd404f86a50c4607b400e81ea805300ec22880b5005216b400b804505de015c4a786c90a42149428b866b0dfe1dac08a8041043e01742c889fb01d20fc42108644807700a42d6804505de1b243b580410f2a015c01d85210bca16ec030406d883a005c161876101a211f4510871f05ea1bc2030c2ef0d921a7c36382510572005c5b2803f05120a1c07b81cd03da07ac00e80550316016c04f890e80b7222c307889e80ab0d84413403f85520144403403b807600fc02282ef0d921dac020805480af16b42268529129d015617786cb0cb2107453f86c7032a005c16082c30ec2034423e8a070e42013c145403b84a20ae400b85ad0052011417786c90ed6039c01d828901ee03a45b2803f0f2a0104365868f0d8e248416082c3013e015c4a785e70a5214942c3858f0de21bb44ab86d70e7e1d0c55180550aba108419884f30356135202bc0170b5a00a402282ef0d921dac0738b65007e1e54020844d05860b0417786cb0d1e196436686c704a20ae400b803b051203a407b86f30de2255c04f86f7009e015421083e3076603b4044826d00b6070c0c5862880ab013c17786cb0d1e015c50380af00a9014630787fc809b16240b98276808b00a41178235007f005c2f5882680770aa440388030c221ff2014c2b9007600fc364802904160bba01fc0b5002e00fa014c03b016a0ae400b803f0d9200a4177403f88a219ac3b58113043e03dc2dd8999015500a6161801704f600ec5b28451016a16b401482d9046e03a41458665007e1dd43b7866f0e02044c08a810300c20fc201fc4510b5a010410f85e9016216442df836507060e1c4b583f0805300ec22880b50572005c40480290eea19bc08980f71332175c413402980762024113845102220ae41eb821f0bd200fc2dd850d054e266405180c7042200a201fc03b043e16fc2c8858f0b7611442f480410586094400b803f047a010c28c8aab15520a9c4f2403f88a217a415c8b65016a09442d680e9047e01140428081054e266408a8071050e013407b86690cda073404f86590e0203b41f8826d096a0c4c01f403b85820b0c00b82b916ca014401d85ad00da024c03d823905de1b243b580411636010c5558957157e0084523407b802e01ea065c0df11dd02c6020885512ae113429185e88127005c15c8051028616b41eb8ab7009e08dc36486cb0ed6196434780ed04da07240e1818900f613b427386bd012602ae5b4883a812709441b784a3137e0f5428685e50b760a2451a85a9101602aa03dc5eb01c501b600b82b900a200ec0a182510b5a033c036823905de1b243b580411636010c049406d802e0ae40658b6504a2050c01d8051019e01bc34c864104f616b40748045009a01ec3b487750ede1dcc36786330e5a0bbc03680ed009206e458c80b10c3e027c07b899901cf175c071c8f30c2e2412036c72d0e02005c20e828b0e420eec33285ad01ce09bc1368269019a071c07f81bd01c201b42268523061e)))) (q (q (ReplayFast.packedGroup 6 0x153402f401d854208e428c85ab1282253c36486cb08a61cac3b5868f096e1e7454c854080330064475805d0bbe1ec440e8871002e23cc2f584ed0a3208e400e883b132e064402186c90d1a1d3c1778951128215dc043837f06f61a8200ec05d0a3221c42d582391386009c00e832f141206743ae83cd005a05043fe8a31088a083a00ec23909da005c479805d0b561ec444588b902d2086c0cb87fd1462007415082eb0d921b2c3b5868f109621542be8091007a2a640a6403981c624f40a24019803223cc00b88708033006406b808500760ce41e480ef07fe0c84192803904a6297201cc96300721c0a077c3c901ae098c12e84c712c600e437d403b807602f4089408581ae037408580ef01be03dc30184c70302021200cc81d0296033c00c81188297054c066814a82a70f2418d83ff04c6256c197414b879224d40068b0d090e09543a483fe80bb0174438414995ea268a0a3c3b10c91051600881e1004204320a1c1e90a8900d61e485a8800b001401a4013800a004a019c005006500960028024803b001400e40c1800a0302072c00501c90506002830682270014089413f800a0c0209ec0050ca504e60028812826f001417f4133800a18e2098c005048104be0028218825b00140a0407d800a01f2050c297014104ae06b84c6801f005c38c860f0eb900362478418800b0034002800f0eba0014007800d0ea6005c3078718816f13342144039807202da01dc03b016d048e2b180b6823313341ce411583a602da072c0e5016d044e0b780b68217199c05b4009801202da082c981016d040e26683ee820328fc05b40ff92c202da07cc407016d03de3d780b681e726fc05b40f194ce02da077c565016d03b64db80b681d726b405b40e9836202da073c337016d038e25580b681c3136405b40df89b602da06ec4d7016d036e25480b681af128c05b40cf899a0cf2066c4cd0675032e24c8550818f067c25287d481771cbc4f840b791da21d400b860f120102d62908a4e8163177c2f6403587960fdc01a40ad850224cc2f2407380ce01ca055c225153500d62d183cd006a0bfa021c76b0e56064402140a78b56146427584b6814710f44f640a18b920a044d480f901f6073a04fc0a115c9004e18e83190dc5002e1bb80150016004c17d82ff07f5025e29381ef070a12ea049c2cf05e5023e29f853100b1023624d81ab0b361acc13b408984a625f2042c93d0df502062ec82c880ff0624504804080f708ec115895680e31b5437c406f8bb216a2036c2490d761acc139827f034a22ea030c2d3050204e42fe405b802e237400d87e480af1db4437403f846200fa016c0bb0059010e292830c808321cc4158191101900ee4db819b03420bf201cc5d315fd00de2ea8442804b0944153819f0a72009403f80bd102624f41d3402584a2009429c402d855a09640a24029814e035c09f8122803b0ae415d80270bae0a9c1288a09146a204a00dc017003a006c0148861052a1aa2014c01d002e23cc00b801d003600a440382a10c2a241a014c017003a273c00e801704a2006c1478907053e211401080290e3200b44794035844a1322017c129011a049200ec60b02da006c14a80270c1a183c017836100360a843fe825100360a3c01a8029004227dc2eb829f054216b400e83d70f66237c0658b73155e1d742dc8a09020e2b540c48a8308260b7428c815101b6281417680ad11da1b1c2d180370f5d00be307860d00360a54013801b05421ff401c803500360a8414783d704a200a401085d70f6600ec557875d0c6e0b6c16e8539020e0f440ef82e1005e16a404b808f095e2c2c1a9403980360a84147860f0b1a207401a82510bae1ff4454803b01962dcc010802909e2014c16d82dd155e1d741708a09025a05440c4894a806b265c00dc0170d52006c00b8061120a209c01a88e9113e233400e85ad036a1b1c36486cb0ed61964347804100862c6c37886f30dae246c20e801d01a2016c02b83a5066500d6201801b002e0184482889f119a007435485ad104e06d436386c90d96246c490876b0cb21a3c0218b1b00821bc437986d700ae22cc1988039125623ec2be84ed13e2163c01a403992021e9427381ab0071015e11c8017113e23343e184f100a605ac03681c8806b006c00b8905113e23343e1801d036a146402b86c9007a2a3425b82cb0ed603341878b1b006901b60d481af07f1018600b801b0c2e23ca02bc01d0e621cb4367876f00ad00f636386c912361dac13a859313e1006e307801b13ee00f200dc4030c1e005c30686a90036207202ec0170d5100f6307803d0c1600740ab80b500ba23c202fc0b50b5a26ea02ec45105d6017451786c880bb0a34175403d8c1600f202dc5b9036d00f601e816c805b041c148802c807b0d842d6801d00b6107401e87ef0f121fd4068860d100606d436386c90d96246c3b5865912e609c458d80430082093412581a90dda1bc431181af081500f602d83610c1e18342d68017003a00f43d988ef004e01740da85d704a20aa441d86c70d920084014891b0ed62abc53d897303be11144d0403d8b7216b401e405b86c2183c46f860d003716b400e888b117223bc5b9801b05d2133436386c90d961b3448d876b0d1e1b843418b1b0086010437686d9066a017c210805a80bf2b3c18b80c904e2069426d860509b9) (q (ReplayFast.packedGroup 6 0x112087c197008904260ce804482070abc02241018506011207ec2bb132102ae055804481f7094c52b40ed84622bda074c19f0089031e063804481c30a8c02140db920a005c56040d991f6005c439409f877e03444b9841d14a5017e276805e8033027c00c40d381221da2060c3c90ec9026602984eb084219840a3834c80bf2cc415e403d8aa6139c0d585b70a4208c401e857105aa0b5c3a6875712361a5404c805e81270f24049406d8b9201b205dc5c9012101be06d806e812b0ff44448401079a025414340b795b6097c09e40b181ae037407f810b0a0603ca022c0451055007e14c85ab01661da43ba876f0d4a1cb400f40ad89c2126c2d585190b8602ec25b40a3879a04da04bc0a3024900862de8a270bf609d42a7813b0042296a039c1510fca016c0ab880702320abc10d807301820f3438c408381ae038203bc2bb0492282a034c5a301ed01863418915097601742bb40518532243200fc9450d6a0a642de851d032208c427689f30bf225a41e38515151a025c25d89490b2e165404182d1003e018457d805100d201dc22585f7086101de07d80fd00c900de14a8249057627ac0da4015802a0b5c01b807702aa013c50681c8813b027446e40a181ae024204ec01710d900be2ed8109005d02560bd8032811b0f2c0b1890880fb052c0b184e280f7005c406405f81da017a00ec0ed003901de076807a80d303b4050406581da243a028c0ed160900de0768a8e804303b4312401581da1bc2001c0ed0dd900060b58037055e02e405f8753032e1f3c010809d011a0f5c0008879000604d442385c30b5a094c04a8051024600540f180ad03fd005601082af002a115c034807680a3203401080b100a200541cc838d024e028c00c4051811e21cc010884706da078c25685050a06061c2d48051077a07f403280b701d2040403e83a302b6006205bc24902d20b3c5b140b183f201de03b810f024d025640680af07ae04840a2805903c612b40cc820303fa061c43985050a06089c0d28103068a219c0808050811b047440680b9017e1d4c010884704a6065c157815f022a01f40ed81fd026204cc09780950b3a038c04681590c11023643b8ad110f5000e05c80bf0ea6094c0cb82af011a21bc1e78003023e047408b816702be0454221807d0b3a076c04a813103f9000e04683d7016100060108003000102c640680b9017e1d4c0108165000204d4437816702ca0f3c1ba836b017202fc3a98197055e02c42ce84a701c602dc221854306cd00062ef8000816321bc05c80bf0ea6094c4b1887b10ee059c0b283cf06d6008442382af01a6049c00c806515a201c41d1408d86d6203405c80bf0ea600844238253032e1f3c1578111015e100c04684a7048e02c443c85370b5a21dc0b2809501a604fc093806503ea061c0d2861b01b2046c12480d1029e09dc03e815d15a203a204ac11d02be045403e81db03ed023605c80bf0ea60084423887301de21e42e185af077e100c1ba836b101a094c0cb87cf055e04440578ac101b215a412480d10a8602340b280e3012a034c0938065023604fc0a7807d01d20fb209fc4390aa9046e423824905720b7c4b985f302b9034e21f84410b51025608e8205012a080a04ec0b9017e1d4c0cb82af0a1a02741b58165016221cc069898f10f1034e28c8ac081631d4c1eb811b1535027628680b9017e1d4c1298197055e0f5c091813510ee027443c851910e62a6c06980b1015a0e3c00a41358ad22b02091c4a701c602dc25686910029046e09f83268163129c0108253032e0abc0698077015a043c05840d3855e28dc22b40b1802a254c3488095024d02b631081e3042a080c0328244813b02e405f87530042065c15780030be217342e780b11526115c348809580ee02540b6403782d6006c00b87e5024600dc00d80bf01721d5401087cd002e16b43e485c3052a143412981970fca046c04e86ab0ed6179204ec24905761e144e280e3030e069413982710b7203b412482bb052a02b44e18135013a08dc11480d282db076c03e403782da02fc05c801b0eaa094c0cb80170fca0abc01b81238c161f8a01bc01b00421f3415d87c9002e1f9408d8203024200da08dc5c3052a092415d81cd02fe0614091403780421f342e185ad04921f240f8811b00d201940b78187125e168c07184ad0fba05a400a83bf006e121c3ec416f820603a4306824482db006c05f80b90eaa00843e68197002e1f9415781ff040a27340e6817f030a04843f885f10fc60a542e187c905760924091c27f0d721ad435686c7138a06d409187e082d71f2c00d882a81db02a40b5403b80760c6c076835506a206845a6416b919a005c434408d8b6e02320b4c5b7089102b62e180ac80c31724030403d8b6200f200cc4970031057e0af801882cf120400c416588b600620b1c45900310586249801882b7121400c4159892200620a9c4830031053624680188297118c00c414588d20062096c3b7003104662338018822b058400c41138c2e0062077c615003102a63078018814f02a43d34091859e0452036c2cf00d9022e062808a8023039c07b80110019021618483f10b2a029a038c0e7161900be017812d0249017e55181c9009e189a02ec37b062a01c41da401980321f6a01ec5bd09ce1484118855314c1006600c88d3003621c2016c5ad08a2) (ReplayFast.packedGroup 6 0x21ec02d8005016e0c6c007826312b5001643d8021003200044138113120a08c4459802d019a209c459805302262414278800513c20034013402d80a613c414e82310d52250429086cb0d9a1a3c341802b839215c4014c1a50a96020a002c1130009008608980c30232262c05b800591d20ce400280b0803721ec0898905104e13b4000819104621f0c00d80ef120e008414f86c90d1a1d3c55b81b505de01e42c189d3016a021c02e837f0d41003e05e80c5001d00963b5872b136a149458e401981520062010c29f0085006640380170fd900361e480c1126a25340068b0d07fa020421980a6802b00f4000400b8b5614644f8872f0aa100165a88826800705042d3859f014604e432f4001815203bc08980db000a009c1288111003221ec43c85bd000221b402f800b006600942d480d9093214642d580030bc611140a083fb01ca04bc18182b90095000e40684ed004a044412887690ede24843968075097200e409c807e800303bc00c887910f616f40028027101a1e6443187cf0222094408980db0b5a000409a812100fe022406c81090a3213b43a9809b002a178c3b4876f12421cb403a83dd0972143c15289a3151a188c24c8595061e219c001810b0042039c4374021883a11d407c4015888a11443f6802f005500063c585ad07ae21ec2de880d0f32218c3e78251015e000413187ed1356114400e80d9004200a424c80d709ce154c49c873d0e6a1cdc31986950dfe1dac3be8aad0bc619c42868511002a132c181899e805316a426285db011d00862d180a50fee04da00ec451015e16b42de880d0a3200b42f1886f0ed21dbc49087010e5a01d4042886701ce01a403840198032044c06d8005004e005c413823901de241c44f804504a2237402f88070fca015c15089410066009436486cb0d9a16a406c872b0cb21a0c24c85190b5613b400e8b39096e15dc02980af068203d2002c11301b603bc0108005002e241c41385c3052a00a446e805f017a03143f28057100e1c6403c803304a61b242d4876b094e27c406c4029800a00661eb805a800b03bc43c887b0b7a008408980db0b6a03f40148037013a017c05e80c504c602cc3a989f104a6036400284a700da1e0c4cd80190b5100de53980010fd900a607e824910f616d407788790b7a1f3c08980db0ed21dbc48d89450dc2157c4b982cd04e617ec168899b019221bc0d2854b01d6020c433804d01b221b440683090131008601b824910f60b3c07788790b7a1e2c3cc88630f9e044c06d880d005206240748109021e03643a985190b5613b404d806713e2178c059805f10da2ab422380210e52143c54683dd00c9008648d894512e60082033cad10ed21dbc048872d019500a601b887b0226036c13d880d15a20924167878b01de21e43e78073051e02cc133808900be049c2d285a701ee21b43a9832d013e019c4378029082e05340ac809680e703bc01b887910f616f43e7811301b601dc06c85190b5627c44ac876900e611cc04880c901a2168c20b886e80ef21ec2de80d701e60244286808f0ed217942f485ad088a259c04e40378226036c0778017008a241c41385c3052a08e401b89790d921dac4f880d901d203cc09e850d022e17a4271805b088a259a039c7690eea246c36780730abe21ea039c017008a0aec175404d812621ea019c05f0b46169c1e583cd079202ac019844502960fd402680c701b214642d58073014604240458267004e0a3c2e185e90ed2246c03b887b101a271c04840738b4e022403e828f00e6009a055c3c9079a0f2c2d3805f02720fdc08780ab01b201f401380ad01670a5459d40ad8b561464039407d8222047408640738f02043c2e180ad0bc900ce1e483cd0796169c2d184010066099c090828f004e1e042e1807300fa03644f880ad8eea02b403bc017008a1f9403b88e8815b169c2d1806d10f501f609984c480e70c0c1e485a301460c74192833901b202b407b4033821e00ca02fc10300be046406181310b4e0f34200803304cd017e08c80c307f9015e2dd859f0016201c5b187e511ba0a8441380790d8e1b2448d876b13e223ec02b805f07f6031c03e405f96c6209c040803710c1015e0748b630b3a00ec09580f3027a04ec07f8081064a1bec286833910c210ec5b382490576244c31e400b8b76005c3f6886d00ae006406c85190b56002c22281630296178c02c87690bb2009c2dd859d0121002e06c85bb0b3e16741fe826300e6002c2ec805e80e716ec2ce85db00bf009c14d80d30165002e2cf83fb0282002c2ee83910726044408e811a8033005c40687cf0b76167c2ce803b01d204ac433813d0606020437d805309e202c4013843b086a259c048832d06721b741a384170756006202bc0170f9e167c406805f0a0a01cc02c8543011a10ec0668867126a015a039c391072a0fea02fc5530b3e01cc06c85190356017c5248227088a05045688101004d01ce07489e8808b01cc022402b80560112045c08b008900e601c8044800b0014022413f83d2068a047c08f008902260448044808307a4020413d95e60112012c025008904ee3628044826b14e40224133844a0112098c21b008904be51a8044824f2b4c022412383d22a42090ca090089047e0f4854680cf019c022411d83c20112035c1e900d5046e1018044822f14fc0224111854e))) (q (ReplayFast.packedGroup 5 0x1c01b800d10ce00ec43980410b56002c0e5400d8002044c01380ef10f22b042908007006e0cfc006887301ae2d8c2de85b5008a0ce41e4802d001e211c05d82cf0d16298401481c8801f001c01b83c901ae0944037803500b210d422f400d8b5622640c8800b8d1a1cac01280e10976111401086068013001c01b831b011a00241a880cf00c6003c0a5826300b212942634009800e00dc046831b025a0164252897104c6058420040078012001c147803300022b0407788790a420034032400990e6001c147803300022b040778b6310f2203402085bd0022002c24c8018800f001c1318007000200244398041101a004452a8033158200043e7880d0032038c026801d16c5006606f80dd034a152c01f8a4d0071004656087cf0002044c013851d0292219c01980e70031002600380af00661f3c1eb80f302560c0c1c88031064e002419680e710de186c20e80d114421c2c37f89650b5a2952004c0d70002044c02280dd075a140c08f400780661f3c00083d71582044c0038267101a16942d3825504a6009c3a98011007a008c0958867001200bc28683030842014c19683490dce1b8434a8751005500460008113101a009c3e78033158221cc020851d0292219c00880f70033186c00c400784b6001c427804680332b043e780010226009c28e814910ce16bc0198018808f2b043e78189101a0004089802710e614740a48867101a2b0443984ed0b5e000428e8113004e06243e7803307ae2d8c2da804b0396011c1c480198032019c01c870f0a960172025c5af101a1a2c34681950e56019c51c8499021500663a68757032a1a540338a18800f00cc0008ac1000e04fc5b180ef10f216b4290800d0b7a01444d785e3108e0a8c222804b00b6006402b806b07320e4c082404d80aa01343a9403d84ce03ec2d2825513961d4a019c80d16c61f3c0008ac110c61e64077803d10f1006e0198414801b2b0400085210f9e1dd434a8769032a16b41eb811301ae2d8c00d800d004e16d44238251008a019c433889100be062414783d480cf039c51e8066808b035c08980df01ba03dc11180450a060352033c32d01ce0bdc43740658b5a26bc5b1405f80a60cfc089802f158207240d281ab0106152c4a48b6280bb2b04276862d122a03c200cc1290031016e092801880af045400c4055817e0062026c0b90031012e0838018808b17cc2b3400d8b920032021caed012900e627680ec806f21b400b800581520012019c153000900be43b84f110cd00b60a589b88047169426183230045009e117812310ed00860618018803701ec02a400f87922d2a006cad1014100163f2801b11f6) (q (ReplayFast.packedGroup 2 0x1c01b8ac10226000c01784ed007621ca001c0010226009c0778879158214843e78007006e218c3cc800b00a6013c024886700762d8c4398143008216f42da801f0b560184423877104a227c42f1828f0546111401084010006259c1fe8267002605ec021842d1465002e0008113004e03bc43c8ac10a42) (ReplayFast.packedGroup 1 0x28017101a000407788791582000c00388730b562b7a003c0030012033443380ef10f22b043e78007006e218c3cc876d002a21bc1e4801a8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2206298 : (runProg 6 (evenMask 217) (s2206298,get4 s2206298 0) p2206298).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  intro h27 h48 h90 h92 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u124 (R u92 (R u90 Z1433 90) 92) 124)
  have u84 := (R u124 (R u92 (R u90 Z1435 90) 92) 124)
  have u76 := (R u124 (R u92 (R u90 Z1436 90) 92) 124)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u92 Z3085 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u108 := (R u128 (R u124 (R u92 Z3097 92) 124) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2206298 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3975,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1126,(R (R Z2169 u108 108) u122 122),(R Z3236 u64 64)⟩,⟨⟨(R u7 Z337 7),Z4084,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1470,Z2409,Z3485⟩,⟨⟨(R Z621 u5 5),Z4161,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u101 (R u65 Z1704 65) 101),(R u37 Z2719 37),Z3710⟩,⟨(R u65 Z851 65),(R u37 Z1910 37),(R u57 Z2916 57),Z3885⟩⟩,⟨⟨⟨Z61,(R Z3994 u84 84),Z61,Z61⟩,(R u71 Z1172 71),Z2238,Z3321⟩,⟨⟨(R u65 Z415 65),Z4102,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1516,(R u57 Z2506 57),Z3530⟩,⟨Z696,Z1755,Z2768,Z3754⟩,⟨(R u90 Z910 90),(R u37 (R u7 Z1974 7) 37),(R u121 Z2941 121),Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4013,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1212,(R u101 Z2322 101),Z3384⟩,⟨⟨Z484,Z4122,Z484,Z484⟩,(R u27 Z1558 27),Z2567,Z3604⟩,⟨(R u71 Z739 71),Z1829,Z2799,Z3816⟩,⟨Z989,(R u57 Z2070 57),(R u57 Z3111 57),Z3936⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4064,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u92 (R u90 Z1326 90) 92),Z2365,Z3443⟩,⟨⟨Z550,Z4141,Z550,Z550⟩,(R (R Z1602 u91 91) u96 96),Z2648,Z3654⟩,⟨Z799,(R u37 Z1882 37),Z2833,Z3854⟩,⟨Z1054,Z2126,Z3168,(R Z3956 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3980 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1135 7),Z2193,(R Z3263 u123 123)⟩,⟨⟨Z360,Z4088,Z360,Z360⟩,Z1496,Z2432,Z3505⟩,⟨Z635,Z1726,(R u101 Z2745 101),Z3716⟩,⟨Z864,(R u101 Z1932 101),(R u57 Z2920 57),Z3897⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4001,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1187,(R u37 Z2287 37),Z3327⟩,⟨⟨(R u65 Z427 65),(R Z4107 u48 48),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u90 Z1532 90),(R u121 Z2525 121),Z3572⟩,⟨Z703,Z1761,Z2773,Z3775⟩,⟨(R u27 Z922 27),(R u101 (R u71 Z2000 71) 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3921⟩⟩,⟨⟨⟨Z155,Z4051,Z155,Z155⟩,(R u57 (R u27 Z1248 27) 57),Z2336,Z3390⟩,⟨⟨Z493,Z4128,Z493,Z493⟩,Z1563,(R Z2592 u122 122),Z3615⟩,⟨(R u71 Z748 71),Z1842,Z2805,Z3824⟩,⟨(R Z995 u28 28),(R u121 Z2093 121),(R u57 Z3118 57),(R (R Z3940 u76 76) u84 84)⟩⟩,⟨⟨⟨Z293,(R Z4068 u96 96),Z293,Z293⟩,(R u27 Z1353 27),Z2370,Z3451⟩,⟨⟨Z557,Z4146,Z557,Z557⟩,(R (R Z1628 u28 28) u64 64),Z2657,Z3661⟩,⟨Z811,(R u101 Z1890 101),Z2859,Z3873⟩,⟨Z1076,Z2138,(R Z3182 u64 64),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3986 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1148 7),Z2209,(R u128 Z3298 128)⟩,⟨⟨(R u71 Z366 71),Z4092,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1502,(R u128 Z2471 128),Z3512⟩,⟨Z652,Z1730,Z2755,Z3722⟩,⟨Z877,(R u101 Z1937 101),(R u57 Z2924 57),Z3901⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4005,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1195,Z2299,Z3337⟩,⟨⟨Z444,Z4112,Z444,Z444⟩,(R u90 Z1544 90),Z2541,Z3578⟩,⟨(R u7 Z713 7),Z1787,Z2786,Z3783⟩,⟨Z956,Z2030,(R u57 Z3010 57),(R Z3925 u48 48)⟩⟩,⟨⟨⟨Z159,Z4055,Z159,Z159⟩,(R u121 (R u90 Z1268 90) 121),Z2348,Z3408⟩,⟨⟨(R u27 Z503 27),Z4132,(R u27 Z503 27),(R u27 Z503 27)⟩,Z1568,Z2616,Z3620⟩,⟨Z758,(R (R Z1865 u108 108) u116 116),Z2810,Z3828⟩,⟨Z1027,(R u121 Z2106 121),(R u121 Z3138 121),(R Z3946 u76 76)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4072 u48 48) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R u27 Z1362 27) u28 28),Z2376,Z3469⟩,⟨⟨(R Z570 u28 28),(R Z4151 u48 48),(R Z570 u28 28),(R Z570 u28 28)⟩,Z1659,Z2666,Z3668⟩,⟨(R u1 Z823 1),(R u101 Z1896 101),(R Z2881 u64 64),Z3877⟩,⟨Z1105,Z2142,(R Z3209 u122 122),Z3967⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3990 u84 84),Z35,Z35⟩,(R u71 Z1165 71),(R (R Z2220 u108 108) u123 123),(R u128 (R Z3314 u96 96) 128)⟩,⟨⟨(R u71 Z370 71),Z4096,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1509,Z2488,Z3524⟩,⟨Z680,Z1749,Z2764,Z3739⟩,⟨Z897,(R u101 Z1941 101),(R u57 Z2928 57),(R Z3909 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4009,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1200,(R u101 Z2313 101),Z3359⟩,⟨⟨(R u90 Z472 90),(R Z4118 u48 48),(R u90 Z472 90),(R u90 Z472 90)⟩,Z1553,Z2563,Z3593⟩,⟨(R u7 Z720 7),Z1813,Z2795,Z3789⟩,⟨Z976,Z2056,(R u57 (R u27 Z3015 27) 57),Z3930⟩⟩,⟨⟨⟨Z247,Z4059,Z247,Z247⟩,(R u121 Z1280 121),Z2356,Z3434⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4136,(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,Z1577,(R (R Z2642 u116 116) u123 123),Z3645⟩,⟨Z775,(R (R Z1870 u108 108) u116 116),Z2817,Z3833⟩,⟨(R Z1049 u5 5),Z2119,(R u121 Z3149 121),(R Z3952 u76 76)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4077 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R u27 Z1366 27) u28 28),Z2401,Z3477⟩,⟨⟨Z602,Z4156,Z602,Z602⟩,(R u37 (R u1 Z1678 1) 37),(R u37 Z2706 37),Z3691⟩,⟨(R u65 Z840 65),Z1905,(R u128 Z2887 128),Z3881⟩,⟨Z1118,Z2161,(R Z3232 u64 64),Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3976,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1127,Z2170,(R u128 Z3239 128)⟩,⟨⟨(R u7 Z338 7),Z4085,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1473,Z2414,Z3486⟩,⟨⟨(R Z625 u5 5),Z4163,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1712,(R u101 Z2729 101),Z3712⟩,⟨(R u65 Z853 65),(R u37 Z1911 37),(R u57 Z2917 57),Z3886⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3995 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1174 71),(R (R Z2244 u48 48) u60 60),Z3322⟩,⟨⟨(R u65 Z418 65),Z4103,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1520,(R u121 Z2516 121),Z3531⟩,⟨Z699,Z1757,Z2770,Z3756⟩,⟨(R Z913 u84 84),(R u101 (R u71 Z1988 71) 101),(R u121 Z2942 121),Z3916⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4015,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1224,Z2325,Z3385⟩,⟨⟨(R u90 Z485 90),Z4123,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u27 Z1559 27),(R (R Z2588 u116 116) u122 122),Z3610⟩,⟨(R u71 Z742 71),Z1831,Z2800,Z3820⟩,⟨(R Z991 u28 28),(R u57 Z2074 57),(R u57 Z3112 57),Z3937⟩⟩,⟨⟨⟨(R Z271 u5 5),(R Z4065 u96 96),(R Z271 u5 5),(R Z271 u5 5)⟩,(R u92 (R u90 Z1328 90) 92),Z2366,Z3445⟩,⟨⟨Z551,Z4142,Z551,Z551⟩,(R (R Z1604 u91 91) u96 96),Z2650,Z3656⟩,⟨(R (R Z807 u76 76) u96 96),(R u37 Z1885 37),Z2837,Z3861⟩,⟨Z1056,Z2130,(R Z3179 u64 64),(R Z3958 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3983 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1137 7),Z2194,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨(R u71 Z361 71),(R Z4089 u48 48),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1497,Z2434,Z3508⟩,⟨Z644,Z1727,Z2748,Z3718⟩,⟨Z865,(R u101 Z1933 101),(R u57 Z2921 57),Z3898⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4002 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1189,(R u37 Z2291 37),Z3328⟩,⟨⟨(R u65 Z431 65),Z4108,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u90 Z1533 90),(R u121 Z2529 121),Z3574⟩,⟨Z704,Z1763,Z2776,Z3776⟩,⟨(R u27 Z926 27),Z2011,(R u57 Z2951 57),Z3922⟩⟩,⟨⟨⟨Z156,Z4052,Z156,Z156⟩,(R u57 (R u27 Z1250 27) 57),Z2339,Z3395⟩,⟨⟨Z494,Z4129,Z494,Z494⟩,(R u27 Z1564 27),(R (R Z2593 u116 116) u122 122),Z3616⟩,⟨(R u71 Z749 71),Z1843,Z2806,Z3825⟩,⟨(R Z996 u28 28),(R u121 Z2096 121),(R u57 Z3123 57),(R Z3941 u76 76)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4069 u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u27 Z1355 27),Z2373,Z3452⟩,⟨⟨Z564,(R Z4147 u48 48),Z564,Z564⟩,(R (R Z1629 u28 28) u64 64),Z2659,Z3663⟩,⟨(R u1 Z814 1),(R u101 Z1891 101),Z2860,Z3874⟩,⟨Z1098,Z2139,(R Z3184 u64 64),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3987 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1158 71),Z2211,(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨(R u71 Z367 71),Z4093,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1503,(R u128 Z2475 128),Z3514⟩,⟨Z675,Z1732,Z2758,Z3724⟩,⟨Z880,(R u101 Z1938 101),(R u57 Z2925 57),Z3902⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4006,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1196,(R u101 Z2304 101),Z3339⟩,⟨⟨Z451,Z4113,Z451,Z451⟩,(R u90 Z1545 90),Z2551,Z3579⟩,⟨(R u7 Z714 7),Z1788,Z2788,Z3784⟩,⟨(R (R Z964 u84 84) u91 91),(R Z2032 u48 48),(R u57 Z3011 57),(R Z3926 u48 48)⟩⟩,⟨⟨⟨Z161,Z4056,Z161,Z161⟩,(R u121 (R u90 Z1270 90) 121),Z2349,Z3427⟩,⟨⟨Z515,(R Z4133 u48 48),Z515,Z515⟩,Z1569,Z2618,Z3632⟩,⟨Z764,(R Z1866 u108 108),Z2811,Z3829⟩,⟨Z1028,(R u121 Z2109 121),(R u121 Z3142 121),(R Z3947 u76 76)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4073 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R u27 Z1363 27) u28 28),Z2382,Z3471⟩,⟨⟨(R Z571 u28 28),(R Z4152 u48 48),(R Z571 u28 28),(R Z571 u28 28)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2668 u60 60),Z3670⟩,⟨(R u1 Z827 1),(R u101 Z1898 101),(R Z2883 u64 64),Z3878⟩,⟨Z1108,Z2143,Z3211,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3991 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1167 71),(R (R Z2221 u108 108) u123 123),Z3317⟩,⟨⟨Z387,Z4099,Z387,Z387⟩,Z1510,(R u57 Z2490 57),Z3525⟩,⟨Z683,Z1752,Z2765,Z3746⟩,⟨(R u90 Z899 90),(R u37 (R u7 Z1962 7) 37),(R u57 Z2929 57),(R Z3910 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4010 u48 48),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1201,(R u101 Z2316 101),Z3372⟩,⟨⟨Z473,(R Z4119 u48 48),Z473,Z473⟩,(R u27 Z1554 27),Z2564,Z3596⟩,⟨(R u7 Z723 7),Z1814,Z2796,Z3791⟩,⟨Z982,Z2060,Z3105,Z3931⟩⟩,⟨⟨⟨Z259,Z4060,Z259,Z259⟩,(R u92 (R u90 Z1316 90) 92),Z2359,Z3436⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4138,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,Z1594,(R (R Z2644 u116 116) u123 123),Z3651⟩,⟨(R Z780 u48 48),(R u37 Z1874 37),Z2824,Z3835⟩,⟨Z1050,Z2121,(R u121 Z3150 121),(R (R Z3953 u48 48) u76 76)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4078 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1447,(R Z2404 u48 48),Z3479⟩,⟨⟨Z605,Z4157,Z605,Z605⟩,(R u101 (R u65 Z1692 65) 101),(R u37 Z2710 37),Z3696⟩,⟨(R u65 Z843 65),(R u37 Z1906 37),(R u128 Z2899 128),Z3882⟩,⟨Z1121,(R (R Z2164 u108 108) u122 122),(R Z3233 u64 64),Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3978,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1128,Z2177,(R u128 Z3245 128)⟩,⟨⟨(R u7 Z340 7),Z4086,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1494,Z2415,Z3495⟩,⟨⟨Z628,Z4164,Z628,Z628⟩,Z1723,(R u101 Z2734 101),Z3713⟩,⟨(R u65 Z856 65),(R u37 Z1912 37),(R u57 Z2918 57),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3997 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1175 71),(R u37 Z2278 37),Z3324⟩,⟨⟨(R u65 Z422 65),Z4105,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1525 u26 26),(R u121 Z2519 121),Z3534⟩,⟨Z701,Z1758,Z2771,Z3757⟩,⟨Z917,(R u101 (R u71 Z1997 71) 101),(R u121 Z2943 121),Z3918⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4016,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1233 u84 84) u96 96),Z2329,Z3386⟩,⟨⟨(R u90 Z486 90),Z4124,(R u90 Z486 90),(R u90 Z486 90)⟩,(R u27 Z1560 27),(R (R Z2589 u116 116) u122 122),Z3613⟩,⟨(R u71 Z745 71),Z1836,Z2801,Z3821⟩,⟨(R Z992 u28 28),(R u57 Z2076 57),(R u57 Z3116 57),Z3938⟩⟩,⟨⟨⟨Z287,(R Z4066 u96 96),Z287,Z287⟩,(R u90 Z1331 90),Z2367,Z3446⟩,⟨⟨Z553,Z4143,Z553,Z553⟩,Z1614,Z2651,Z3658⟩,⟨(R (R Z809 u76 76) u96 96),(R u37 (R Z1888 u5 5) 37),Z2843,Z3866⟩,⟨Z1058,Z2132,(R Z3180 u64 64),(R Z3959 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3984 u84 84) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1139 7),Z2195,(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨(R u71 Z362 71),(R Z4090 u48 48),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1498,(R u128 Z2464 128),Z3509⟩,⟨(R Z647 u69 69),Z1728,Z2753,Z3719⟩,⟨Z868,(R u101 Z1934 101),(R u57 Z2922 57),(R Z3899 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4003,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1191,(R u37 Z2294 37),Z3335⟩,⟨⟨Z436,Z4109,Z436,Z436⟩,Z1534,(R u121 Z2532 121),Z3575⟩,⟨Z705,Z1765,Z2783,Z3778⟩,⟨(R u27 Z935 27),Z2023,(R u57 Z2952 57),Z3923⟩⟩,⟨⟨⟨Z157,Z4053,Z157,Z157⟩,(R u57 (R u27 Z1251 27) 57),Z2346,Z3401⟩,⟨⟨(R u27 Z496 27),Z4130,(R u27 Z496 27),(R u27 Z496 27)⟩,(R u27 Z1565 27),Z2594,Z3617⟩,⟨(R u71 Z751 71),Z1844,Z2807,Z3826⟩,⟨Z1023,(R u121 Z2100 121),(R u121 Z3136 121),(R Z3944 u76 76)⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4070 u96 96),(R u7 Z303 7),(R u7 Z303 7)⟩,(R u27 Z1358 27),Z2374,Z3454⟩,⟨⟨(R Z567 u28 28),(R Z4148 u48 48),(R Z567 u28 28),(R Z567 u28 28)⟩,(R (R Z1631 u28 28) u64 64),Z2660,Z3665⟩,⟨(R u1 Z817 1),(R u101 Z1892 101),Z2862,Z3875⟩,⟨Z1100,Z2140,(R u128 Z3187 128),(R Z3965 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3988 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1161 71),(R (R Z2217 u108 108) u123 123),(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨(R u71 Z368 71),Z4094,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1504,(R u128 Z2481 128),Z3515⟩,⟨Z678,Z1734,Z2760,Z3726⟩,⟨(R Z889 u26 26),(R u101 Z1939 101),(R u57 Z2926 57),Z3907⟩⟩,⟨⟨⟨Z87,Z4007,Z87,Z87⟩,Z1197,(R u101 Z2310 101),Z3351⟩,⟨⟨Z453,Z4114,Z453,Z453⟩,Z1546,Z2560,Z3589⟩,⟨(R u7 Z716 7),Z1791,Z2790,Z3786⟩,⟨(R (R Z968 u84 84) u91 91),(R Z2033 u48 48),(R u57 (R u27 Z3012 27) 57),Z3927⟩⟩,⟨⟨⟨Z163,Z4057,Z163,Z163⟩,(R u121 (R u90 Z1271 90) 121),(R Z2351 u48 48),Z3432⟩,⟨⟨Z532,Z4134,Z532,Z532⟩,(R u27 Z1571 27),Z2620,Z3635⟩,⟨Z769,(R (R Z1868 u108 108) u116 116),Z2813,Z3830⟩,⟨(R Z1046 u5 5),Z2112,(R u121 Z3143 121),(R Z3950 u76 76)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4074 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R u27 Z1364 27) u28 28),Z2394,Z3472⟩,⟨⟨(R Z572 u28 28),Z4153,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u37 (R u1 Z1672 1) 37),Z2700,Z3689⟩,⟨(R u1 Z830 1),(R u101 Z1901 101),(R Z2884 u64 64),Z3879⟩,⟨Z1112,Z2148,Z3225,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z3992 u48 48) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u71 Z1169 71),Z2227,Z3318⟩,⟨⟨(R u1 Z398 1),Z4100,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1514,(R u57 Z2493 57),Z3527⟩,⟨Z689,Z1753,Z2766,Z3750⟩,⟨(R u90 Z907 90),(R u37 (R u7 Z1971 7) 37),(R u121 Z2939 121),Z3913⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4011,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1202,(R u101 Z2317 101),Z3373⟩,⟨⟨(R u90 Z476 90),Z4120,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1556,Z2565,Z3601⟩,⟨(R u71 Z733 71),Z1817,Z2797,Z3792⟩,⟨Z983,Z2064,(R u57 Z3106 57),Z3932⟩⟩,⟨⟨⟨Z264,Z4061,Z264,Z264⟩,(R u92 (R u90 Z1317 90) 92),Z2361,Z3437⟩,⟨⟨Z547,Z4139,Z547,Z547⟩,Z1595,(R (R Z2645 u116 116) u123 123),Z3652⟩,⟨(R Z782 u48 48),(R u37 Z1875 37),Z2829,Z3837⟩,⟨Z1051,Z2122,Z3155,(R Z3954 u76 76)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4079,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1468,(R Z2406 u48 48),Z3481⟩,⟨⟨Z609,Z4158,Z609,Z609⟩,(R u101 (R u65 Z1698 65) 101),(R u37 Z2712 37),Z3707⟩,⟨(R u65 Z847 65),(R u37 Z1907 37),(R u57 Z2914 57),Z3883⟩,⟨Z1123,(R (R Z2166 u108 108) u122 122),(R Z3234 u64 64),(R Z3973 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3979,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1129,Z2191,(R u128 Z3247 128)⟩,⟨⟨(R u7 Z343 7),Z4087,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1495,Z2420,Z3501⟩,⟨⟨Z631,Z4167,Z631,Z631⟩,Z1724,(R u101 Z2736 101),Z3715⟩,⟨Z859,(R u37 Z1915 37),(R u57 Z2919 57),(R Z3896 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3998 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1182,(R u37 Z2285 37),Z3325⟩,⟨⟨(R u65 Z424 65),Z4106,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u90 Z1531 90),(R u121 Z2523 121),Z3545⟩,⟨Z702,Z1760,Z2772,Z3763⟩,⟨(R u27 Z919 27),(R u101 (R u71 Z1999 71) 101),(R u121 Z2944 121),Z3920⟩⟩,⟨⟨⟨Z141,(R Z4050 u96 96),Z141,Z141⟩,Z1235,Z2335,Z3388⟩,⟨⟨(R Z488 u76 76),Z4125,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1562,(R (R Z2591 u116 116) u122 122),Z3614⟩,⟨(R u71 Z746 71),Z1841,Z2803,Z3823⟩,⟨(R Z994 u28 28),(R u57 Z2083 57),(R u57 Z3117 57),(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z290,(R Z4067 u96 96),Z290,Z290⟩,(R (R u90 Z1339 90) u122 122),Z2368,Z3449⟩,⟨⟨Z555,Z4145,Z555,Z555⟩,(R Z1627 u28 28),Z2654,Z3660⟩,⟨(R (R Z810 u76 76) u96 96),(R u101 Z1889 101),Z2856,Z3868⟩,⟨(R Z1072 u69 69),Z2135,(R Z3181 u64 64),(R Z3960 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3985 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1146 7),Z2196,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨(R u71 Z365 71),Z4091,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1500,(R u128 Z2469 128),Z3510⟩,⟨(R Z651 u69 69),Z1729,Z2754,Z3721⟩,⟨Z876,(R u101 Z1936 101),(R u57 Z2923 57),(R Z3900 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4004,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1193,(R u37 Z2296 37),Z3336⟩,⟨⟨Z440,Z4110,Z440,Z440⟩,(R u90 Z1543 90),Z2537,Z3577⟩,⟨(R u7 Z710 7),Z1773,Z2784,Z3780⟩,⟨Z940,Z2027,(R u57 Z2954 57),Z3924⟩⟩,⟨⟨⟨Z158,Z4054,Z158,Z158⟩,(R u57 Z1254 57),Z2347,Z3405⟩,⟨⟨(R u27 Z499 27),Z4131,(R u27 Z499 27),(R u27 Z499 27)⟩,(R u27 Z1566 27),Z2615,Z3619⟩,⟨Z754,Z1845,Z2808,Z3827⟩,⟨Z1025,(R u121 Z2102 121),(R u121 Z3137 121),(R (R Z3945 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4071 u96 96),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u27 Z1360 27),Z2375,Z3458⟩,⟨⟨(R Z569 u28 28),(R Z4149 u48 48),(R Z569 u28 28),(R Z569 u28 28)⟩,(R (R Z1632 u28 28) u64 64),Z2663,Z3666⟩,⟨(R u1 Z819 1),(R u101 Z1895 101),Z2866,Z3876⟩,⟨Z1102,Z2141,(R u128 Z3200 128),Z3966⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3989 u84 84),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1163 71),(R (R Z2219 u108 108) u123 123),(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨(R u71 Z369 71),Z4095,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1508,(R Z2483 u108 108),Z3519⟩,⟨Z679,Z1735,Z2762,Z3733⟩,⟨(R u90 Z895 90),(R u101 Z1940 101),(R u57 Z2927 57),Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4008,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1199,(R u101 Z2311 101),Z3353⟩,⟨⟨Z455,Z4116,Z455,Z455⟩,(R Z1550 u96 96),Z2562,Z3591⟩,⟨(R u7 Z719 7),Z1799,Z2792,Z3787⟩,⟨Z974,Z2048,(R u57 (R u27 Z3014 27) 57),Z3928⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4058 u48 48),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u121 Z1279 121),(R Z2353 u48 48),Z3433⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4135,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,(R u27 Z1572 27),(R (R Z2641 u116 116) u123 123),Z3644⟩,⟨Z770,(R (R Z1869 u108 108) u116 116),Z2815,Z3832⟩,⟨(R Z1047 u5 5),Z2117,(R u121 Z3144 121),(R Z3951 u76 76)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4075 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R u27 Z1365 27) u28 28),Z2398,Z3475⟩,⟨⟨Z599,Z4154,Z599,Z599⟩,(R u37 (R u1 Z1677 1) 37),(R u37 Z2703 37),Z3690⟩,⟨Z833,(R u101 (R Z1904 u69 69) 101),(R Z2885 u64 64),Z3880⟩,⟨Z1115,Z2152,Z3231,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z3993 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1171 71),Z2232,Z3319⟩,⟨⟨Z410,Z4101,Z410,Z410⟩,Z1515,(R u57 Z2497 57),Z3528⟩,⟨Z691,Z1754,Z2767,Z3752⟩,⟨(R u90 Z908 90),(R u37 (R u7 Z1973 7) 37),(R u121 Z2940 121),Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4012,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1205,(R u101 Z2320 101),Z3382⟩,⟨⟨(R u90 Z483 90),Z4121,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1557,Z2566,Z3602⟩,⟨(R u71 Z736 71),Z1818,Z2798,Z3794⟩,⟨Z986,(R u57 Z2067 57),(R u57 Z3110 57),Z3935⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4063,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u92 (R u90 Z1325 90) 92),Z2362,Z3439⟩,⟨⟨Z548,(R Z4140 u48 48),Z548,Z548⟩,(R (R Z1601 u91 91) u96 96),(R Z2646 u123 123),Z3653⟩,⟨Z788,(R u37 Z1876 37),Z2830,Z3841⟩,⟨Z1053,Z2124,Z3158,(R Z3955 u76 76)⟩⟩,⟨⟨⟨Z334,Z4082,Z334,Z334⟩,Z1469,(R Z2407 u48 48),Z3483⟩,⟨⟨(R Z620 u5 5),Z4160,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u101 (R u65 Z1703 65) 101),(R u37 Z2716 37),Z3708⟩,⟨(R u65 Z849 65),(R u37 Z1909 37),(R u57 Z2915 57),Z3884⟩,⟨Z1124,(R (R Z2167 u108 108) u122 122),(R Z3235 u64 64),Z3974⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2206298 ok2206298)
