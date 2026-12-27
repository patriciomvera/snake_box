import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2040528 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 15101305051) (lf 141839281831940) (lf 141839281831940)) (node (lf 7969822186296669536392) (lf 13503521126143666995246) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 401449) (lf 3547567) (lf 401449) (lf 401449)) (lf 119310502109321)) (node (node (lf 110511187370117) (lf 106390194929471084095537184) (lf 110511187370117) (lf 110511187370117)) (node (lf 14966841503) (lf 2023651) (lf 14966841503) (lf 14966841503)) (node (lf 1396149973103861782) (lf 3244363) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 62128917192781)) (node (node (lf 7748434236364146507923) (lf 131407277777063) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 56628540153895) (lf 1693423835615526968) (lf 56628540153895) (lf 56628540153895)) (node (lf 12416639129) (lf 3383707) (lf 12416639129) (lf 12416639129)) (lf 52232775720983)) (node (node (lf 118209782145171) (lf 132506789404841) (lf 118209782145171) (lf 118209782145171)) (node (lf 8560118005452542083208) (lf 9445881521099197104318) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1441222253663944736) (lf 1753174) (lf 1441222253663944736) (lf 1441222253663944736)) (lf 6510288921))) (node (node (node (lf 10872832132) (lf 1810637) (lf 10872832132) (lf 10872832132)) (node (lf 221203) (lf 132507192058031) (lf 221203) (lf 221203)) (node (lf 132503030800529) (lf 3522841) (lf 132503030800529) (lf 132503030800529)) (lf 181426532859980)) (node (node (lf 9664831620) (lf 123709890961569) (lf 9664831620) (lf 9664831620)) (node (lf 123705863954585) (lf 2056403) (lf 123705863954585) (lf 123705863954585)) (node (lf 9076626847213796245654) (lf 3440993) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 132505178546321)) (node (node (lf 10268876947) (lf 9076843046387410583718) (lf 10268876947) (lf 10268876947)) (node (lf 127005875314855) (lf 17114816747) (lf 127005875314855) (lf 127005875314855)) (node (lf 21072691226) (lf 109961363914776) (lf 21072691226) (lf 21072691226)) (lf 9076798002144061571270)) (node (node (lf 963870386419859607) (lf 7449960491) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 352291) (lf 8658083953) (lf 352291) (lf 352291)) (node (lf 13490495621) (lf 2080894) (lf 13490495621) (lf 13490495621)) (lf 14564384921))) (node (node (node (lf 10000375941) (lf 123710025195735) (lf 10000375941) (lf 10000375941)) (node (lf 10805829787) (lf 1974385) (lf 10805829787) (lf 10805829787)) (node (lf 1466515) (lf 3359035) (lf 1466515) (lf 1466515)) (lf 15705260236)) (node (node (lf 11678236816) (lf 9445746396616225063072) (lf 11678236816) (lf 11678236816)) (node (lf 12013838499) (lf 1728691) (lf 12013838499) (lf 12013838499)) (node (lf 3825655833) (lf 3211631) (lf 3825655833) (lf 3825655833)) (lf 1728659)) (node (node (lf 1220741) (lf 7584161895) (lf 1220741) (lf 1220741)) (node (lf 57727649128487) (lf 1941725) (lf 57727649128487) (lf 57727649128487)) (node (lf 8523341879) (lf 109962437656616) (lf 8523341879) (lf 8523341879)) (lf 9076798002144061472918)) (node (node (lf 84628054252200188107210760) (lf 16040943787) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 7449468971) (lf 1056865) (lf 7449468971) (lf 7449468971)) (lf 56630687899719) (lf 14564270233))) (node (node (node (lf 1122313) (lf 140202699612319) (lf 1122313) (lf 1122313)) (node (lf 10671579287) (lf 9445818464107210014896) (lf 10671579287) (lf 10671579287)) (node (lf 1515669) (lf 3506497) (lf 1515669) (lf 1515669)) (lf 15906480325)) (node (node (lf 10134659219) (lf 128658297348258) (lf 10134659219) (lf 10134659219)) (node (lf 11342749859) (lf 17114783927) (lf 11342749859) (lf 11342749859)) (node (lf 466985) (lf 3506553) (lf 466985) (lf 466985)) (lf 120960776290452)) (node (node (lf 100615582834835) (lf 7584161865) (lf 100615582834835) (lf 100615582834835)) (node (lf 128104984289445) (lf 1720445434923302974) (lf 128104984289445) (lf 128104984289445)) (node (lf 140200551833759) (lf 1490998) (lf 140200551833759) (lf 140200551833759)) (lf 53332287348761)) (node (node (lf 101715631349909) (lf 131957302051020) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819226795) (lf 17248952545) (lf 12819226795) (lf 12819226795)) (lf 15436677319) (lf 16846151899)))) (node (node (node (node (lf 1204357) (lf 1810651) (lf 1204357) (lf 1204357)) (node (lf 7969822190145161576584) (lf 132507192090855) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 925745) (lf 3383707) (lf 925745) (lf 925745)) (lf 8560262142083443769540)) (node (node (lf 92919001391241) (lf 106390194929469984315408416) (lf 92919001391241) (lf 92919001391241)) (node (lf 270361) (lf 2023635) (lf 270361) (lf 270361)) (node (lf 105015642841255) (lf 3359063) (lf 105015642841255) (lf 105015642841255)) (lf 62128917192777)) (node (node (lf 1220629) (lf 9076870068535266394310) (lf 1220629) (lf 1220629)) (node (lf 100616656707747) (lf 2089211) (lf 100616656707747) (lf 100616656707747)) (node (lf 101717107875993) (lf 3441023) (lf 101717107875993) (lf 101717107875993)) (lf 1540282755513507910)) (node (node (lf 118209782210711) (lf 128108608430249) (lf 118209782210711) (lf 118209782210711)) (node (lf 8560118009301034123400) (lf 9445881518900173848766) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 11806492702015035408416) (lf 1835104) (lf 11806492702015035408416) (lf 11806492702015035408416)) (lf 5973286937))) (node (node (node (lf 1409359877) (lf 1826911) (lf 1409359877) (lf 1409359877)) (node (lf 745499) (lf 140203907735727) (lf 745499) (lf 745499)) (node (lf 97318457376912) (lf 3424553) (lf 97318457376912) (lf 97318457376912)) (lf 1794253)) (node (node (lf 1302673) (lf 9445746397716005191888) (lf 1302673) (lf 1302673)) (node (lf 123705863905425) (lf 2056371) (lf 123705863905425) (lf 123705863905425)) (node (lf 9076653868811560468630) (lf 3490145) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1008921229187940496)) (node (node (lf 1220755) (lf 9076870068535266164902) (lf 1220755) (lf 1220755)) (node (lf 127005875298467) (lf 17114816731) (lf 127005875298467) (lf 127005875298467)) (node (lf 1564735) (lf 117657945423896) (lf 1564735) (lf 1564735)) (lf 8191327264458147414166)) (node (node (lf 963870386419851410) (lf 16040960235) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11678343330) (lf 8658083937) (lf 11678343330) (lf 11678343330)) (lf 13758931077) (lf 119311441666201))) (node (node (node (lf 11074183301) (lf 140202833862875) (lf 11074183301) (lf 11074183301)) (node (lf 10805829783) (lf 132507192107241) (lf 10805829783) (lf 10805829783)) (node (lf 12282388643) (lf 3350935) (lf 12282388643) (lf 12282388643)) (lf 1679437)) (node (node (lf 10805715081) (lf 15772475619) (lf 10805715081) (lf 10805715081)) (node (lf 15235080355) (lf 1126035161941164210) (lf 15235080355) (lf 15235080355)) (node (lf 466999) (lf 3252619) (lf 466999) (lf 466999)) (lf 14430134419)) (node (node (lf 1237015) (lf 62129454243881) (lf 1237015) (lf 1237015)) (node (lf 57728185999399) (lf 140754267504860) (lf 57728185999399) (lf 57728185999399)) (node (lf 8523341879) (lf 1376296) (lf 8523341879) (lf 8523341879)) (lf 9076798001593970114710)) (node (node (lf 84628054252200188107194376) (lf 9224444023324234498218) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11879702699) (lf 8657969249) (lf 11879702699) (lf 11879702699)) (lf 179227241021511) (lf 123709622395033))) (node (node (node (lf 22541666164741) (lf 1144037465621479582) (lf 22541666164741) (lf 22541666164741)) (node (lf 12819095707) (lf 9445818464107209818288) (lf 12819095707) (lf 12819095707)) (node (lf 101167016476820) (lf 3522881) (lf 101167016476820) (lf 101167016476820)) (lf 15906611405)) (node (node (lf 10403111059) (lf 1892455) (lf 10403111059) (lf 10403111059)) (node (lf 11342749829) (lf 16577781975) (lf 11342749829) (lf 11342749829)) (node (lf 466969) (lf 3539321) (lf 466969) (lf 466969)) (lf 118761350267028)) (node (node (lf 118207768879251) (lf 7584161833) (lf 118207768879251) (lf 118207768879251)) (node (lf 128105521225897) (lf 9445881521099734106334) (lf 128105521225897) (lf 128105521225897)) (node (lf 105015575691422) (lf 131953610063926) (lf 105015575691422) (lf 105015575691422)) (lf 5973401673)) (node (node (lf 119309428007061) (lf 1957999) (lf 119309428007061) (lf 119309428007061)) (node (lf 16040452267) (lf 3227907) (lf 16040452267) (lf 16040452267)) (lf 114912455614661) (lf 9224371956933029675162)))) (node (node (node (node (lf 1335429) (lf 1843421) (lf 1335429) (lf 1335429)) (node (lf 7969822190145161560200) (lf 140203907735787) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 7583703081) (lf 3424537) (lf 7583703081) (lf 7583703081)) (lf 8560262138234951729288)) (node (node (lf 110512261177481) (lf 123710025212121) (lf 110512261177481) (lf 110512261177481)) (node (lf 794657) (lf 2023603) (lf 794657) (lf 794657)) (node (lf 9076653869361651925158) (lf 3424599) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 132506252353741)) (node (node (lf 1677893637) (lf 9076870068535266394278) (lf 1677893637) (lf 1677893637)) (node (lf 127004935774371) (lf 2056427) (lf 127004935774371) (lf 127004935774371)) (node (lf 12416524441) (lf 3539327) (lf 12416524441) (lf 12416524441)) (lf 1540282755513507862)) (node (node (lf 819742003801809042) (lf 132506789159081) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8560118009301034107016) (lf 9408965512754617893054) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1441222253261226016) (lf 1884262) (lf 1441222253261226016) (lf 1441222253261226016)) (lf 15101272279))) (node (node (node (lf 10000343173) (lf 69825498701915) (lf 10000343173) (lf 10000343173)) (node (lf 10604470418) (lf 140203773485287) (lf 10604470418) (lf 10604470418)) (node (lf 1499315) (lf 3359031) (lf 1499315) (lf 1499315)) (lf 1925325)) (node (node (lf 1433745) (lf 8302034753247350751392) (lf 1433745) (lf 1433745)) (node (lf 88521290481808) (lf 1859795) (lf 88521290481808) (lf 88521290481808)) (node (lf 1515577) (lf 3514795) (lf 1515577) (lf 1515577)) (lf 1761491)) (node (node (lf 10268876933) (lf 9076870067985174806694) (lf 10268876933) (lf 10268876933)) (node (lf 127005875364007) (lf 17248919773) (lf 127005875364007) (lf 127005875364007)) (node (lf 516151) (lf 1245208) (lf 516151) (lf 516151)) (lf 9076798002144061571222)) (node (node (lf 1253401) (lf 15906726115) (lf 1253401) (lf 1253401)) (node (lf 128654538793122) (lf 8657969249) (lf 128654538793122) (lf 128654538793122)) (lf 112163609419908) (lf 15101272265))) (node (node (node (lf 13221666949) (lf 140202833862871) (lf 13221666949) (lf 13221666949)) (node (lf 12819112095) (lf 132507192107217) (lf 12819112095) (lf 12819112095)) (node (lf 12282388627) (lf 3375425) (lf 12282388627) (lf 12282388627)) (lf 14027432133)) (node (node (lf 11879587985) (lf 15504007331) (lf 11879587985) (lf 11879587985)) (node (lf 8338730055520019054755) (lf 17114783975) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 3825655849) (lf 3424633) (lf 3825655849) (lf 3825655849)) (lf 14564237461)) (node (node (lf 47830433718291) (lf 7047274569) (lf 47830433718291) (lf 47830433718291)) (node (lf 89464347826477860678565896) (lf 2089087) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8523341871) (lf 131952670539816) (lf 8523341871) (lf 8523341871)) (lf 1777753)) (node (node (lf 88520954929301) (lf 16175177963) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819243183) (lf 17249067249) (lf 12819243183) (lf 12819243183)) (lf 127008023060679) (lf 1008925627905540248))) (node (node (node (lf 40134926082057) (lf 1144036915530088606) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819095703) (lf 9445818463007429755056) (lf 12819095703) (lf 12819095703)) (node (lf 1499191) (lf 3342663) (lf 1499191) (lf 1499191)) (lf 8707854109071898083468)) (node (node (lf 12013723795) (lf 61029942616103) (lf 12013723795) (lf 12013723795)) (node (lf 92370051022980) (lf 16577781943) (lf 92370051022980) (lf 92370051022980)) (node (lf 3825541145) (lf 3219847) (lf 3825541145) (lf 3825541145)) (lf 120960373522580)) (node (node (lf 118208171548823) (lf 7047028777) (lf 118208171548823) (lf 118208171548823)) (node (lf 6789194545579406164104) (lf 9445881521099734106302) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 139650795946142) (lf 117661166649416) (lf 139650795946142) (lf 139650795946142)) (lf 5973401625)) (node (node (lf 119309428072601) (lf 69826572574827) (lf 119309428072601) (lf 119309428072601)) (node (lf 12819226791) (lf 3326211) (lf 12819226791) (lf 12819226791)) (lf 128106595147973) (lf 1810525)))) (node (node (node (node (lf 1335443) (lf 15101305037) (lf 1335443) (lf 1335443)) (node (lf 1269787) (lf 140203907735783) (lf 1269787) (lf 1269787)) (node (lf 132503030849705) (lf 3490073) (lf 132503030849705) (lf 132503030849705)) (lf 8560262142083443769480)) (node (node (lf 110512261243017) (lf 123709890961617) (lf 110512261243017) (lf 110512261243017)) (node (lf 6509830169) (lf 2056419) (lf 6509830169) (lf 6509830169)) (node (lf 9076653869361651925142) (lf 3375457) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 132506252353737)) (node (node (lf 10268876947) (lf 8781695141208057757862) (lf 10268876947) (lf 10268876947)) (node (lf 100617059377319) (lf 2056411) (lf 100617059377319) (lf 100617059377319)) (node (lf 21072691242) (lf 92369177608216) (lf 21072691242) (lf 21072691242)) (lf 122610110881991)) (node (node (lf 963857191877664914) (lf 128108541313192) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1400875) (lf 1056895) (lf 1400875) (lf 1400875)) (node (lf 13758963909) (lf 1966192) (lf 13758963909) (lf 13758963909)) (lf 14564384969))) (node (node (node (lf 13221568645) (lf 69825498701911) (lf 13221568645) (lf 13221568645)) (node (lf 14631026843) (lf 1144045712696983726) (lf 14631026843) (lf 14631026843)) (node (lf 1466531) (lf 3424567) (lf 1466531) (lf 1466531)) (lf 1925339)) (node (node (lf 1433759) (lf 9445746397716005126304) (lf 1433759) (lf 1433759)) (node (lf 11208532131) (lf 1859763) (lf 11208532131) (lf 11208532131)) (node (lf 3825655849) (lf 3539297) (lf 3825655849) (lf 3825655849)) (lf 1794259)) (node (node (lf 1253525) (lf 1908841) (lf 1253525) (lf 1253525)) (node (lf 1384489) (lf 2105565) (lf 1384489) (lf 1384489)) (node (lf 1040447) (lf 100066832859176) (lf 1040447) (lf 1040447)) (lf 9076770979996205891734)) (node (node (lf 84628054252200188107210772) (lf 16040943843) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 15704899755) (lf 1056881) (lf 15704899755) (lf 15704899755)) (lf 1630279) (lf 15101272217))) (node (node (node (lf 13221798021) (lf 140202699612375) (lf 13221798021) (lf 13221798021)) (node (lf 14966595743) (lf 9445818464107210014928) (lf 14966595743) (lf 14966595743)) (node (lf 1515699) (lf 3440961) (lf 1515699) (lf 1515699)) (lf 14832738501)) (node (node (lf 14027202705) (lf 15772442787) (lf 14027202705) (lf 14027202705)) (node (lf 1351717) (lf 17114783959) (lf 1351717) (lf 1351717)) (node (lf 3825655833) (lf 3449251) (lf 3825655833) (lf 3825655833)) (lf 120960776290500)) (node (node (lf 47832447000599) (lf 7047274537) (lf 47832447000599) (lf 47832447000599)) (node (lf 128104984289447) (lf 1720445434923434046) (lf 128104984289447) (lf 128104984289447)) (node (lf 140200551833775) (lf 109963377180726) (lf 140200551833775) (lf 140200551833775)) (lf 6510288983)) (node (node (lf 88520954912905) (lf 16175177933) (lf 88520954912905) (lf 88520954912905)) (node (lf 16040468655) (lf 17249067233) (lf 16040468655) (lf 16040468655)) (lf 14362935495) (lf 14967070931))) (node (node (node (lf 92919001325701) (lf 1843297) (lf 92919001325701) (lf 92919001325701)) (node (lf 14966579351) (lf 2056439) (lf 14966579351) (lf 14966579351)) (node (lf 1396149973103861798) (lf 3195211) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 1712209)) (node (node (lf 14161207443) (lf 131407277777095) (lf 14161207443) (lf 14161207443)) (node (lf 1368103) (lf 16577650871) (lf 1368103) (lf 1368103)) (node (lf 12416639145) (lf 3359103) (lf 12416639145) (lf 12416639145)) (lf 120960776175764)) (node (node (lf 118209782161559) (lf 132506789404873) (lf 118209782161559) (lf 118209782161559)) (node (lf 8560118009301034123428) (lf 9445881521099733975230) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1441222253663944752) (lf 1638472) (lf 1441222253663944752) (lf 1441222253663944752)) (lf 6510288969)) (node (node (lf 7969822190145161576596) (lf 69826572574823) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1450033) (lf 3449251) (lf 1450033) (lf 1450033)) (lf 110514274869385) (lf 6510321741)))))
set_option maxRecDepth 524288 in
private def p2040528 : Prog := (q (q (ReplayFast.packedGroup 6 0xd920d9c1ad03d206e20ccc2f5072901d60de819902d90156105814b070100060e281c300aa000202dc1b300b6073a01cc07500720efa0a9c2ad046e0f4a084c1530211071e0e3817682ab0aec0d682b3021e0baa078c155028e03c416b4397856a0e5a040c3dd01010d5608083548177043409f80ba868f04ec09c834687bf0b2c0fd40b1815e02c40924137829a04da1c0c38102c10de61d5827506cd0416082825b06f1009609f8024865b04340a0832c87ab021c105818487a706dc1e3c16703210ea6156823505d50d5608183548603015c051832082130df41b6810907390bae18e83d4832f005c004401f804e007c0cb425584aa0d7a095c2bd019204aa033c13f057a019a0ecc2eb03b105c60ed817083b30764180430382a60c0a187c14f061d061e0a08186874f0bc41d44061857e018218fc2b507e109b615f83a684cb09b411c40df820a0c7a012c265020e009406380de804b0994083802500610ebe15e83ae80c306cc03081cc864b0c9414d43218642058a106c20d05b10e0e0298382808f0444023811a874706bc1e34173814a04cc0a882eb02e501ce03983ca86ef0e8c1b6831505f9042608482d8861f0bac1bb430387ca0c3c16c42ed84060fba0b9c30307a500060008172835304340a181a9004e007c027811b01720fac0cb41a9830e013c08d83df017200220c3c04700b2020203fc1a9030d00ce15f805f010201fc01982ec864b067c111417182e20c921fdc10107590fe609c810102c90dde1c6837706790f2616283c887ef012c0288008875309741d443f5829605821f9c10701c5037614b8037806e0a62009c01f001a0204140801301b90fc6146823304990fbe104819087a30d9c12cc25906bd045608a83d087db09741af42f38206029c1798164872f0a1c122431d836e00540dc4045836e06e41cb804483f307e41594309826605340af4137826e0c22000c00106390fae0d8800887d304340a0811a865b0afc19643e7829a0e32183c053060d094e1a9836504a60d9a1f2c153023d0f8e1b4815106b10ea609c83a887c30ecc10182d28787001c1e1433d85d60cf21a4c2e90691090e12f824287bf013405dc0bb02350f761e7806a86430c840374337800e0cda094c32303850276094809d02490f6e00780dc87b306c41e082b102350f0605c83c0832f06ec0dc819702d90cde089833687af06c401c81bc80cf0324094403b8076019a1eac1b900960022012c02501c90f4e175839a80cf0264033400d80fe003404143d182260022198c2e906610f3e042809301010e4e17a82b50725090e141823304850d16141823304890c06053839b00e20c041a24065839e072404f803900c90f3602781b8879706b40db43c984660aca1e3c203037103de14e829701ee0a3a1e2c09704390f0e087813f066d0f0605d80088213014c105819a820f042408343b785d60eda1dfc09300c901ce0dc8045802a05b201ec03d00d5006e00d804500e50ef603081b307210eee15e82350196091213ec27d05ad0ee605180f2876f029c0b043b58202028c1bd43ab86ce0e7e13b8190871b02940b04375829e0bf21a5c14f05b10d260a7827e8683053c1d5433d829e0e6a01fc03f05650c9619281c28663053c18fc15f06ee09fe13f82d68627026c05081fa85fb04040af42a1855206e20e5c1cb06ea0d220e5c1db03c60d2a0cdc1cb039a0aec0bc4199833606640de424b856206f2123c2470542092a0d1c1df03450616163818480030c4c17e8000834709640d142ff85760e7a0c2c1af05fd03ee0f8818481db03ec0764243857605d4121431184b60d9a171c34106210a0601a838c83130624140831f067a0cc20e8c05f0397072c15181d085c3052c13d82d682b3055c0ac8030853f0b8c14f82e084e30afc15940ed84e203b21c5c29f04ee0b4a1b7c30906de058219ac1ad03ce06e217fc20303f50bb6094812701fa0e2a0d1c2ed03460b0417f8334866f030c1c2430980ae0482182c33706090c06180830881e7040c09d80f287670b0c1b443b183c204ec08183ac80f70aa40db807b037903ce177837a81df03cc07743af819204921d6c2f1014a0dea185c33706150eae0518160865b017c093401d803a01ca183c2c100de0ce4196830686430c8418243a983be0b021d3c05f02510e960f182c08747030408f432386820c8a1d0c1af036d041e0838030830b00840b4818487270b0c1c9439f82ea0e441568248873b054c090439b841e0b621ccc2ad03710e5e0cc819705a50e5616182d287270a1c16e439182ea0aec0e7438f8186044c094438d81ea0e2e04a8030865306bc0dc42ff84460bfc1944041836201021c4c04f03e202021bfc37f02bd0e1e0a982d8870b0494094809d00cd0e0e0b0836f02410e06110831906570cb4195433f835a073a181c33f06060c540b0437f85ae0dde1bb833e86fb0d0419f437b866605921bcc15f06670ccc160430d866e0cd211ec161062a0c5c18182ff061a0cfc19a811f05ae08f41604343835a0732187c343066e0c3a192c343066e0c921bbc34106290dd60ee835c86e706b40e44371809206c40dc436f862a0db61a0830c817b000c00380bc86670cd4190c337062d0c6e180831a85f700ac016815a83ff00040c482fb06660c82071c2610192038a0d0c1a103fe088a1b5c25106cd) (q (ReplayFast.packedGroup 6 0x16c01682f9032209dc03dc21f025d00b6002807b032209dc17c812f05520a9c0d280f704ce081c01880d70536070c016802f01b206cc0f280dc81b3001417c80bd03de02b41b840d781b6036406b80ef023602d41fb40dd834a09dc002820705f207e41158097020e0844056407b85f2016e0c6827503a1011612b835280630aac16940058586037413b800500f60b0c17c819104260112002c07b0522001410983ab000a08940cc4005800a069403d819105f20b0c11380dd030a06bc14a829f0136000a002c07b05860be400282df053e0a8c145805b006203ec1148091071607ec0c840fb85f203ea02dc2f900b603ee102822e80b700ac161800505f20b7c151807b04520e2c0c883df0007000c046400583de01ec17c805b023a0b0c17c836300f609dc0c882c305f603ec0f681af0009047617c820503de08bc04a80ac80f709d416180dc80f3081409781d1054201ec0ca807881f707240f281e902f1037617b812e81a706b417040bd836e0c740b6818b034a0eec1e2823080b70b541f0805b032101e603c8230808f02f402340c7850e0a0c0ba8263018e03ec00440d183620022060c04f028502ae05581f88153069c0f982f9040a013c1b7822b074602a410e405d86760ce418d832b02ca03fc02e407f84ea0e7a039c1d504620dbc0d28073039501760fe82cf0649016e10481988043008402d836900ba05cc102405d8042016c1b4817307da07b408e83e306220344069824f018202fc03f805d037206fc1518345078d01fe194805d80860b9c027834d03ba0c0202dc3110042096c06880d3049e030405f8397046e0a9c123816f05ea0bfc06e836302960de4105821303ae0bc40af81290629008606080bf0306093c18883ed069a0d8413681eb050e08e4123805b056a08d4144800900ba008403f8030830702fc060811d00da08ec18883ed06c2060c0f3818684db0fb40ba8360848b0a3c13281bf0652091414683c6849b0fac17540dd872e0a9c06e423b84ba093c1af8361062205d411b824683d308141e582b7042a0bdc1b9817b0455074609782c5058e06420ddc1e506e50376147823701b906ae0f28108806f00dc0d54187835a01941d18186836305a402881ba830f0a1c0414143835a07940dc4123809e06fa08ac2f107cd02ce0498030810706b40f3808280eb07941e54007835a06c4151810d027e0f0408d804f066e0fda002c10d05720acc10282f7025e08ec0868007000a02cc1c2811900e9041610281ed05d60ea40df40e1819608d41268238818f098c1bb408382ea0ab41b9809f043501de10183a080cf079419f405f83ca055200bc01707b501361278257072e0c42011c13905de0412006c36103d20032009c10d00cd003601183610286004c00682bf00be00cc03b838f030e0022011c14306c2004c0268032802703841b0805f0286048c0098114801b03841b0805f0286020c00680270046045413680c7019200c4050817903a103861968360809301240204085879e0f2404240c3818602e407043d383e206a20e4c1e5035a0adc0e440ab815602a401843c9815600c21d4c1b102d200221bbc235018a08e21b8c21d045d0dbe0f681a70461012e0f7820506e1000e001800700960bac0de81ed02d90d960a6836e83ff0434064809d072104be10282d28113051c0a480e90111022e097814d06ed0226044808b03fd0576144823702b9072610a81c8840f08041038190830706b4143817506ca09340c143a5821a097c1594363851e0ea2121c287035a0d8a0aac26502a9084601681c3053507e60d2823083ef07dc0fc413d827a0e920c1c1a703da08440ba8243078e060a00ec13d003901ce0d6807287770694103822a86c705d41b24045840a08ac0d38295008a0a8c16d42e9874606e410d820481bf0ba406f428383d60eea10fc1ed050507d610f81f48357087c0d5421b843e086a116c22d06c508be1178362845708ac1b1423184620d8a055c0ab06c502a60548362842308441b1420184020d8a114c22906c507960f2836283e707cc1b14227844e0d8a0d3c1a706c5084e1098362842b08541b141a5834a0d8a103c20706c50896112836283df07bc1b14205840a0d8a17cc2f906c50bde17b836283db07b41b1428385520b14163828284730a1c0ba8238877f05041d74065850e05d403243bd821a04fc08d43bb82ea016a1d2c25d07490ebe0f48032875308dc16d42ed84c2091a170c1e705590a0e17683d282b30b140e7828304e5037616e82db0532037405080f502b2056a15dc0cb05760b8409241b3809e06ca1b2c1e7039105560aa8364872f0e5c1b2426587520d92095c12b06c908ee11d826480cf019c1b24395875e0d921c9c3c906c90e461f98364863f0c7c1b242538476094a07bc23b01ed090e1218364868b0d141b242ff87260d9215ec3bd06c90aee1dd8364856b0bfc1b242ad87220d92066c0cd06c9031606283648197032c1b2417582ea0d92144c28906c909061208364851b0a341b2428385060d9211ac23506c903260648364847f08fc1b2428f856a0d92143c2bb06c90986130836484c7098c1b242678476099a12fc2bd06c9093612f8364849309341b24247848e0d92122c24506c908e61248364846f0a1c1b24233847608e20e7c23306c9070e11d828e82f308ec0bc40e381c6) (ReplayFast.packedGroup 6 0xac40878111001200540fe813b05560a9415782050412080c00582f103220074012827301d6003c07c80950186082c110832f06360bcc1b34025815202d41b583b906cd00760fe82ab054a0b34135801781760154060401583aa06c402f400f821e0aac15280eb01da03e405d400d801a043c088800907ee092c0b4800b005e02541e883b106cd003601a806d021e044400483f70496003c0b5819702d20ac418e81d5021a04ec15582a5055e0b4c00581170146005400e827904d603040e380a102b603d407e8249002e094c199800c803b0ac4155800504ea07d40c880ab062602340c2401585560a9405e80bb04d609e40c88005015607d2006c2ab054a05940b080ff0202040c0a5814d069e0d6c05d829301c9002e005805b026604ec1a6803700b604ec1a68133001a06a41ac400d80b6007410280a503fa04ec1a682e703aa0054006820f04420c9c1be833c803b04b402d813b069a013c1ec81b903de005402883bd001a02e4107800900b2004c1af81710679005609983588017053c005801d07da0b9c17e8317060a0c34160835f0042017c00a81db021a0d341df8360803b0b9c00e8317061a0094002820507a20b0402f835f069a076c0d98360804b0b9c00e8317061a0c541be82e3004a075402f81df03ae0d341a8835d035206b40848356804b0b9c10682c104b209541e882d705b205240a380f10416021c0738269031206140338193032100761c6815f000a040c1b34015809e00741a6400b806600fc0058015029e0f4c1a6805105ce0edc18a837d073609fc16c836106ce082c0f382bf00c201f400480630172009200ac033001600fc173835902a200540528145004e0e0c1c4401586b20d340f080a702a20b9c11e400b807e002c1ac817306c2079c0638064801704fc08683950296004c02983d3069a032412f809d007e002c1b38391002a00640ec83608017029c0f082e70206058c1908315062e0c64171837d060a0cac13e807100160684044403f83da0014102821f007e0dac132804b000e0e92025c1ed043e08140aa836105ce0d64025834d014601e2025c1ed028a013c013804b010100fe0028367043e08140f682e70206053c198815f02aa0c5418b836106da0df418682d9058207740e0834d073a00de1e98358806700cc1a682e706a6028c08083f9062a0c5c1be830d029e00dc0f68005040a087c188836706f6037c0ee815506c100de173834b0416053c0f0839b05820d84022824280670b9c0f8804f006e0d4c05283f9062a0df4010810d028200cc0a7839b06c100de02781f1040a0e6401b803f000a0d54082835300d20c5403b837d06920d9a03bc2e7062a0df4010814f0282032c03b807b04f605f4124401d8086028c00e402180420d6206dc023010606ea06cc10d04e1035e1fa80bc812304ec1a6408b8122022c0c840d380260d62062c09705d9027e0d681e50106008c03e819a80cb06b4069824300ca027c1d180c481a3082c06040cd812e0a5a062c2d50435030e172836881830b6c1b440bd85be0da205dc2dd06d102d61468368816708641b440ad82ae0da2055c21706d102a61428368812f08dc1b4409585ea0da2049c28f06d10246165836881170b241b44083856e0da203fc2b906d101f60f3834280bb0174002407b82260aea03cc13106c901de173837e80e704cc08a406b827e07fa00ec1e3003901a61738374809b04fc0614011809a0042028c0510175019e13a815880bf078c1af405b82720d4a01fc1ef024500f6035803d007d00de15183cc806b0bbc1788031800a0d9a017c2f706d100b60a6811e804708541b44021826a0404010800506ce0bbc0458309029a0c54011836d06fa047c0908205017e00b41b0805f035a0ecc10f81aa805b075409b81db03820d341af8387009e0da419481bf048a0f1c0be831e80430404178813501160c240a68315062e0db41868121023e0e9c029802106be0b040eb80d306c100a601b8296802b03840d681e7057a0342008c25b00220da41b38139061e0012008c36904ae0974173813900220d64010836106be090c105830280230d8412b825b04ba097c1af8367035a00140f382e10486038404182bd00c60ba403b8015001100160148011000a0da4173813b029e0d0418a82e306fa05241ea834a8057032412f838480530be40088201000a0d340d781ef018202a405e401185f200b403f820503a204bc0d282a70552016c015803500ce01a401c8073006a063401880ad005e024400881bd008205ac00480ef021602e406280b4802306d40ce8011005101ce1158097015901a603f82f9025e08140f7804f0541019e02d802b006a0a0403f820505f207441c58031005a01a4039806700fa01e2039c281020e024c0954069824a049c06680b280cf00d4085802f015900ae02d800500fe0be410281d1034a00b4118822f03de079410e834d005e00ac033829704c2042a033c0ff06d209ec173814f02760dfa02dc02d05f200141b4807f03a2069414e8261040a0a6c144805b068e0d3411f8241049e0e2c018807b06a601cc04a80d70072019c0554039812600e40a1806881af049408c81430157072c0554095812a0572039c2f9000a0da403f8205005a07440d2829d04c20d4c14d828900b60d1c1a6824f00e602ae17383b480b707bc055402d85f2))) (q (ReplayFast.packedGroup 5 0x2c00a803506ce005c002818f035e02cc083807906b204fc03f83c303ee0fdc1758233037a07d40c080e2801f00341b08003000200441a680a3003a00d4081825102ca0c5419181c500a6015c069400d800600441a68009001600540d68083001a02ac1d982b3001e005c12c83b8802f0ecc1b38379012a0b4a006c00b0106000c008834d0146007400a8035002e0cd41d9800d058203cc19d83670636025406b400d8766095400683d0802f002c04181ad000600441a680a30012007401a804307ee005c0f383b3056608d40bc8255060e074a00bc083035a028c01a81cd00a601bc182831702ca0584081814b06ce0ecc04a80bc80070004008834d001600540ea805f03ba07841b08143013e036c011807507ee05f40bf817b009a00e4116400180220d34051801d0016005401a8353020200841fc807f062e0c3409e835f00020d840d6833503ce06dc1fb81670116055406c804502a60dec055818503c201f404c8002800300441a68353006a028c1fc8317061a04f4182831506460b8c005802100fe00740ee82c10036011418883b3012e025405d80c10296082c0a380e90001004600e800b002a00d402781b306c2005c1a98101004201fc0a083e9008e02dc00f81bf0732065c05780b10022052c056815f062e0c2c18680d5058200640eb8084803f07540f881ef07da0eb200bc0150366013c00e800b006a05141ec81bd037207540f881ef02ee005c1ac8073062a0c5c1b6830d005a0b0405f8255018a0f4200bc145009e0434028807f002e0fa200ec00b002a04b4099805b01220d64027810d00a2001c1e9807f07d206f400bc16d0782062c02c8049004e049a00ac205006a029400a8353003a0d34048800903c2002c10182090322005c1ac800b0766078405281fd006a0b3c0128079029a0d841c0808301a1005e1d981fd000e01fc159826f059e005a00ec01506a6013c0a283d9001600a41ac8133029a01cc00e831503aa077c1b6801f06be048402983888053080c1048191028a013c1d983d9021a0ef403f82b307820b3c1378059008202ec013c09b011d007610182090322002c1d9801506a6051402780a503fa00d400e83670206068c1bd835f04a20f4c01381f10126031c0e78389079e00f200ec209012a09d4054805d0582093c0148299004e07c41e78106802b02940fe8035019e0fe40108139063204341958015069a013c0a083af06c2075c1fd82230016093c1888045033e0b3c16880cc802b00d405283f906320cac09c8021019e078400583fb04420ecc03f8311008a082c006c0950019003e0d681e70362054c126400d812e0302004c00d0146) (q (ReplayFast.packedGroup 2 0x964128809300f20d6409f8007002600ac1c9803b07ae06141e3400f801a0d84008834d014600d4007807906b1003e1b3800d000200441a6800900160054003807f07860fdc17581bd006207d40c083b3002e01ac159818f046500161058005000600441a6800f077100160068361000200441a680a30012) (ReplayFast.packedGroup 0 0x35002a002c008834d0012028c0008003001a0d84002800f0772))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2040528 : (runProg 5 (evenMask 217) (s2040528,get4 s2040528 0) p2040528).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  intro h58 h60 h90 h94 h114
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3927 u50 50) u114 114)
  have u67 := (R (R Z3928 u50 50) u114 114)
  have u33 := (R (R Z4091 u50 50) u114 114)
  have u97 := (R (R Z4092 u50 50) u114 114)
  have u39 := (R (R Z4120 u50 50) u114 114)
  have u103 := (R (R Z4121 u50 50) u114 114)
  have u106 := (R (R (R Z4134 u42 42) u50 50) u114 114)
  have u126 := (R (R (R Z4156 u50 50) u62 62) u114 114)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have u14 := (R (R (R Z3974 u50 50) u78 78) u114 114)
  have u22 := (R (R (R Z4011 u50 50) u86 86) u114 114)
  have u29 := (R (R (R Z4059 u50 50) u93 93) u114 114)
  have u32 := (R (R (R Z4073 u50 50) u96 96) u114 114)
  have good : Claims4 f s2040528 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u106 Z2356 106),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z596,(R Z2829 u39 39),Z596,Z596⟩,⟨(R u32 (R u22 Z1193 22) 32),Z3339,(R u32 (R u22 Z1193 22) 32),(R u32 (R u22 Z1193 22) 32)⟩,Z1859⟩,⟨⟨Z182,Z2458,Z182,Z182⟩,⟨(R u71 Z751 71),(R u121 Z2936 121),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1364 u25 25) u59 59),Z3665,(R (R Z1364 u25 25) u59 59),(R (R Z1364 u25 25) u59 59)⟩,Z2025⟩,⟨⟨Z436,Z2627,Z436,Z436⟩,⟨Z926,(R u60 (R Z3077 u59 59) 60),Z926,Z926⟩,⟨(R u90 Z1423 90),Z3881,(R u90 Z1423 90),(R u90 Z1423 90)⟩,Z2177⟩,⟨⟨Z535,Z2680,Z535,Z535⟩,⟨Z1020,Z3261,Z1020,Z1020⟩,⟨(R u32 (R Z1629 u30 30) 32),(R (R Z4141 u50 50) u114 114),(R u32 (R Z1629 u30 30) 32),(R u32 (R Z1629 u30 30) 32)⟩,(R u60 Z2242 60)⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u126 (R u106 Z2372 106) 126),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u29 (R u14 Z605 14) 29),Z2839,(R u29 (R u14 Z605 14) 29),(R u29 (R u14 Z605 14) 29)⟩,⟨Z1227,Z3439,Z1227,Z1227⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩,⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),Z2474,(R (R (R Z294 u69 69) u78 78) u86 86),(R (R (R Z294 u69 69) u78 78) u86 86)⟩,⟨Z791,(R u121 Z2940 121),Z791,Z791⟩,⟨Z1391,Z3760,Z1391,Z1391⟩,Z2056⟩,⟨⟨(R u106 Z470 106),Z2644,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z952,(R u121 Z3142 121),Z952,Z952⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z3948,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,Z2217⟩,⟨⟨(R Z544 u67 67),(R u37 Z2716 37),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u29 (R u22 Z1028 22) 29),(R u32 Z3273 32),(R u29 (R u22 Z1028 22) 29),(R u29 (R u22 Z1028 22) 29)⟩,⟨(R u106 Z1753 106),(R (R Z4157 u50 50) u114 114),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u106 Z2253 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2409,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z733 71),Z2859,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z3589,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z2487,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u65 Z845 65),(R u121 Z2944 121),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1400 32),Z3820,(R u32 Z1400 32),(R u32 Z1400 32)⟩,(R u121 (R u106 Z2100 106) 121)⟩,⟨⟨(R u106 (R u90 Z486 90) 106),(R u60 Z2652 60),(R u106 (R u90 Z486 90) 106),(R u106 (R u90 Z486 90) 106)⟩,⟨Z977,(R u126 (R u94 Z3204 94) 126),Z977,Z977⟩,⟨(R u32 Z1560 32),Z3987,(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2221⟩,⟨⟨Z571,(R u101 Z2742 101),Z571,Z571⟩,⟨(R u7 Z1145 7),(R u60 (R u32 Z3283 32) 60),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z1773,(R u106 Z2264 106)⟩⟩,⟨⟨⟨Z141,Z2424,Z141,Z141⟩,⟨(R u71 Z742 71),Z2907,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z3618,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,(R u101 Z1937 101)⟩,⟨⟨(R u65 Z415 65),(R (R Z2537 u97 97) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z892 90),(R u121 Z3038 121),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u60 (R u32 Z1412 32) 60),Z3863,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,(R (R u106 Z2166 106) u122 122)⟩,⟨⟨Z522,(R u60 Z2664 60),Z522,Z522⟩,⟨Z1009,(R (R Z3234 u59 59) u61 61),Z1009,Z1009⟩,⟨Z1598,(R (R Z4044 u50 50) u114 114),Z1598,Z1598⟩,Z2230⟩,⟨⟨Z584,(R (R Z2802 u86 86) u114 114),Z584,Z584⟩,⟨(R u71 Z1169 71),(R u126 Z3304 126),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u101 Z2316 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 (R u106 Z2361 106) 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z597,Z2833,Z597,Z597⟩,⟨(R u32 (R u22 Z1197 22) 32),Z3341,(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,Z1865⟩,⟨⟨Z184,Z2461,Z184,Z184⟩,⟨(R u32 (R u14 Z770 14) 32),(R u121 Z2937 121),(R u32 (R u14 Z770 14) 32),(R u32 (R u14 Z770 14) 32)⟩,⟨Z1378,Z3716,Z1378,Z1378⟩,Z2028⟩,⟨⟨Z440,Z2641,Z440,Z440⟩,⟨Z945,(R u126 (R u121 Z3132 121) 126),Z945,Z945⟩,⟨Z1428,Z3883,Z1428,Z1428⟩,(R (R Z2191 u41 41) u59 59)⟩,⟨⟨Z538,Z2683,Z538,Z538⟩,⟨Z1021,Z3262,Z1021,Z1021⟩,⟨(R u32 Z1631 32),(R (R Z4147 u50 50) u114 114),(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R u60 Z2243 60)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2382,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 (R u14 Z609 14) 29),Z2841,(R u29 (R u14 Z609 14) 29),(R u29 (R u14 Z609 14) 29)⟩,⟨(R (R Z1229 u86 86) u96 96),Z3510,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,(R u101 Z1891 101)⟩,⟨⟨(R u71 Z320 71),Z2482,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z802,(R u121 Z2941 121),Z802,Z802⟩,⟨Z1393,Z3762,Z1393,Z1393⟩,(R Z2059 u103 103)⟩,⟨⟨(R u106 (R u90 Z476 90) 106),Z2645,(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨Z958,(R u121 Z3143 121),Z958,Z958⟩,⟨Z1553,Z3952,Z1553,Z1553⟩,Z2218⟩,⟨⟨(R Z545 u67 67),(R u101 Z2729 101),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R (R Z1070 u69 69) u86 86) u93 93),(R u32 Z3274 32),(R (R (R Z1070 u69 69) u86 86) u93 93),(R (R (R Z1070 u69 69) u86 86) u93 93)⟩,(R u106 Z1756 106),Z2258⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2411,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z736 71),Z2886,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u121 Z1276 121),Z3613,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z1905⟩,⟨⟨(R u71 Z365 71),(R u121 Z2525 121),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u65 Z853 65),(R (R u121 Z2945 121) u122 122),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u60 (R u32 Z1401 32) 60),Z3854,(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,(R u121 Z2106 121)⟩,⟨⟨Z493,Z2654,Z493,Z493⟩,⟨Z979,(R u126 (R Z3205 u122 122) 126),Z979,Z979⟩,⟨(R u29 Z1566 29),(R (R Z3993 u50 50) u114 114),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2222⟩,⟨⟨Z572,Z2748,Z572,Z572⟩,⟨(R u71 Z1158 71),(R u32 Z3284 32),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2267⟩⟩,⟨⟨⟨Z155,(R Z2432 u103 103),Z155,Z155⟩,⟨(R u71 Z745 71),Z2909,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R u90 Z1338 90) u122 122),Z3619,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,(R u101 Z1939 101)⟩,⟨⟨(R u65 Z424 65),Z2594,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z904 90),(R u121 Z3039 121),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u60 (R u32 Z1413 32) 60),Z3864,(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,(R (R u106 Z2167 106) u122 122)⟩,⟨⟨Z523,(R u60 Z2665 60),Z523,Z523⟩,⟨Z1014,Z3258,Z1014,Z1014⟩,⟨(R (R Z1600 u93 93) u96 96),Z4046,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,(R u60 Z2231 60)⟩,⟨⟨Z588,Z2806,Z588,Z588⟩,⟨(R u71 Z1171 71),Z3321,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z1845,Z2325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 (R u106 Z2367 106) 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z598,Z2834,Z598,Z598⟩,⟨(R u32 Z1200 32),Z3434,(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z1868⟩,⟨⟨Z186,Z2462,Z186,Z186⟩,⟨(R u32 (R u14 Z774 14) 32),(R u121 Z2938 121),(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,⟨Z1389,Z3719,Z1389,Z1389⟩,Z2051⟩,⟨⟨(R u14 Z451 14),Z2642,(R u14 Z451 14),(R u14 Z451 14)⟩,⟨Z947,(R u126 (R u121 Z3136 121) 126),Z947,Z947⟩,⟨(R u90 Z1434 90),Z3886,(R u90 Z1434 90),(R u90 Z1434 90)⟩,(R (R Z2193 u41 41) u59 59)⟩,⟨⟨(R Z540 u67 67),Z2692,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1022,Z3263,Z1022,Z1022⟩,⟨(R u32 (R Z1632 u30 30) 32),(R (R Z4153 u50 50) u114 114),(R u32 (R Z1632 u30 30) 32),(R u32 (R Z1632 u30 30) 32)⟩,(R u106 Z2250 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2385,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z646 u69 69) u78 78) u93 93),Z2843,(R (R (R Z646 u69 69) u78 78) u93 93),(R (R (R Z646 u69 69) u78 78) u93 93)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z3572,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R u101 Z1892 101)⟩,⟨⟨(R u71 Z321 71),Z2483,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z805 u78 78) u96 96),(R u121 Z2942 121),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1394,Z3763,Z1394,Z1394⟩,(R u121 (R u106 Z2093 106) 121)⟩,⟨⟨(R u90 Z480 90),Z2646,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z961,(R u126 Z3198 126),Z961,Z961⟩,⟨(R u32 (R u29 Z1554 29) 32),(R (R Z3954 u50 50) u114 114),(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,Z2219⟩,⟨⟨Z546,(R u101 Z2732 101),Z546,Z546⟩,⟨(R (R Z1072 u69 69) u86 86),(R u60 Z3281 60),(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,(R (R Z1761 u97 97) u114 114),(R u106 Z2260 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2414,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z739 71),Z2888,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u121 Z1277 121),Z3614,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u101 Z1932 101)⟩,⟨⟨(R u71 Z368 71),(R u121 Z2529 121),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z859,(R u121 Z3036 121),Z859,Z859⟩,⟨(R u60 Z1403 60),Z3860,(R u60 Z1403 60),(R u60 Z1403 60)⟩,(R u106 Z2158 106)⟩,⟨⟨Z497,(R u60 Z2655 60),Z497,Z497⟩,⟨Z996,Z3211,Z996,Z996⟩,⟨(R u29 Z1568 29),Z3995,(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2223⟩,⟨⟨Z573,(R u126 Z2781 126),Z573,Z573⟩,⟨(R u71 Z1163 71),(R u126 Z3292 126),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z1799,(R Z2274 u124 124)⟩⟩,⟨⟨⟨Z161,(R Z2434 u103 103),Z161,Z161⟩,⟨(R u71 Z748 71),Z2911,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1341,Z3651,Z1341,Z1341⟩,Z1957⟩,⟨⟨(R u65 Z427 65),Z2601,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z913 u86 86) u114 114),(R u121 Z3040 121),(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨(R u60 Z1414 60),Z3868,(R u60 Z1414 60),(R u60 Z1414 60)⟩,(R (R u106 Z2168 106) u122 122)⟩,⟨⟨Z526,(R u60 Z2667 60),Z526,Z526⟩,⟨Z1017,Z3259,Z1017,Z1017⟩,⟨(R (R Z1603 u93 93) u96 96),Z4106,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,(R u60 Z2233 60)⟩,⟨⟨Z591,Z2808,Z591,Z591⟩,⟨(R u71 Z1172 71),Z3327,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z1847,Z2329⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u126 Z2369 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z599,Z2837,Z599,Z599⟩,⟨Z1215,Z3437,Z1215,Z1215⟩,Z1869⟩,⟨⟨Z187,Z2472,Z187,Z187⟩,⟨(R u32 Z777 32),(R u121 Z2939 121),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1390,Z3758,Z1390,Z1390⟩,Z2054⟩,⟨⟨(R u90 Z469 90),Z2643,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z948,(R u126 (R u121 Z3137 121) 126),Z948,Z948⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z3940,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,Z2201⟩,⟨⟨(R Z541 u67 67),(R (R Z2697 u114 114) u124 124),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1023,(R u60 (R u32 Z3271 32) 60),Z1023,Z1023⟩,⟨(R u106 Z1749 106),(R (R Z4154 u50 50) u114 114),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u106 Z2251 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2388,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z649 u69 69) u78 78) u93 93),(R Z2858 u103 103),(R (R (R Z649 u69 69) u78 78) u93 93),(R (R (R Z649 u69 69) u78 78) u93 93)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z3575,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R u101 Z1901 101)⟩,⟨⟨(R u71 Z330 71),Z2485,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u65 Z840 65),(R u121 Z2943 121),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1399 32),Z3764,(R u32 Z1399 32),(R u32 Z1399 32)⟩,(R u121 (R u106 Z2096 106) 121)⟩,⟨⟨(R u106 (R u90 Z482 90) 106),Z2647,(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨Z970,(R u126 (R u94 Z3200 94) 126),Z970,Z970⟩,⟨(R u32 (R u29 Z1557 29) 32),Z3982,(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,Z2220⟩,⟨⟨Z569,(R u101 Z2738 101),Z569,Z569⟩,⟨(R (R (R Z1073 u69 69) u86 86) u93 93),(R u60 (R u32 Z3282 32) 60),(R (R (R Z1073 u69 69) u86 86) u93 93),(R (R (R Z1073 u69 69) u86 86) u93 93)⟩,Z1765,(R u106 Z2262 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2420,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z740 71),Z2906,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z3616,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,(R u101 Z1936 101)⟩,⟨⟨(R u71 Z370 71),(R u121 Z2532 121),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z864,(R u121 Z3037 121),Z864,Z864⟩,⟨(R u60 Z1404 60),Z3861,(R u60 Z1404 60),(R u60 Z1404 60)⟩,(R (R u106 Z2164 106) u122 122)⟩,⟨⟨Z503,(R u60 Z2656 60),Z503,Z503⟩,⟨Z1003,(R (R Z3233 u59 59) u61 61),Z1003,Z1003⟩,⟨Z1597,Z4038,Z1597,Z1597⟩,(R u60 Z2229 60)⟩,⟨⟨Z583,(R u126 Z2793 126),Z583,Z583⟩,⟨(R u71 Z1165 71),(R u126 Z3293 126),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u101 Z2313 101)⟩⟩,⟨⟨⟨Z181,Z2435,Z181,Z181⟩,⟨(R u71 Z749 71),(R u121 Z2935 121),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1363 u25 25) u59 59),Z3663,(R (R Z1363 u25 25) u59 59),(R (R Z1363 u25 25) u59 59)⟩,Z2011⟩,⟨⟨(R u65 Z428 65),Z2626,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z917,(R u121 Z3041 121),Z917,Z917⟩,⟨(R u90 Z1422 90),Z3880,(R u90 Z1422 90),(R u90 Z1422 90)⟩,(R (R u106 Z2169 106) u122 122)⟩,⟨⟨Z529,Z2679,Z529,Z529⟩,⟨Z1018,Z3260,Z1018,Z1018⟩,⟨(R u32 (R Z1628 u30 30) 32),(R (R Z4108 u50 50) u114 114),(R u32 (R Z1628 u30 30) 32),(R u32 (R Z1628 u30 30) 32)⟩,(R u60 Z2240 60)⟩,⟨⟨Z595,Z2811,Z595,Z595⟩,⟨Z1182,Z3333,Z1182,Z1182⟩,Z1848,(R u14 Z2344 14)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2040528 ok2040528)
