import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2483662 : Store4 := (node (node (node (node (node (lf 1335429) (lf 1098981675319574692) (lf 123709890961617) (lf 3408231)) (node (lf 7822230220957683957892) (lf 106115557073053) (lf 16040960235) (lf 100067101294636)) (node (lf 14966579351) (lf 128107668906183) (lf 16980549861) (lf 116561655005256)) (node (lf 1351817) (lf 8191327264458147414166) (lf 141304359002353) (lf 1351817))) (node (node (lf 10268844169) (lf 450613) (lf 15772442787) (lf 3449251)) (node (lf 88520954929301) (lf 106115691405495) (lf 139104396091597) (lf 1474612)) (node (lf 123705863938193) (lf 15906480325) (lf 17114783927) (lf 125358687682646)) (node (lf 12684992683) (lf 14967087323) (lf 3514795) (lf 12684992683))) (node (node (lf 1187981) (lf 9224218816401005428890) (lf 9003074085041038983332) (lf 3506559)) (node (lf 102815008776339) (lf 7084410014100092207262) (lf 140203773452463) (lf 131953610063926)) (node (lf 55528894341157) (lf 1080978823225868432) (lf 16846250171) (lf 139654083887216)) (node (lf 16174669997) (lf 139103322218709) (lf 3350935) (lf 16174669997))) (node (node (lf 117108257235091) (lf 68723839311917) (lf 62129454243913) (lf 94568469331996)) (node (lf 121508719730837) (lf 125908377215173) (lf 2023669) (lf 117660629778496)) (node (lf 161631833538599) (lf 121510599237829) (lf 9335178535360133824700) (lf 161631833538599)) (node (lf 3959857203) (lf 140202833862815) (lf 3359063) (lf 3959857203)))) (node (node (node (lf 11074084997) (lf 1098981675319459988) (lf 141302345375905) (lf 3309935)) (node (lf 118207768879251) (lf 139100905971869) (lf 16040943787) (lf 109962706092076)) (node (lf 53330676293661) (lf 8560226109437932765320) (lf 16443547829) (lf 126457259802696)) (node (lf 1400875) (lf 9076798001593970114710) (lf 141304358904001) (lf 1400875))) (node (node (lf 95118293082253) (lf 4362510361) (lf 1603340847951945764) (lf 3187075)) (node (lf 119307280507017) (lf 106115691372719) (lf 8855504637150434525356) (lf 125356405981236)) (node (lf 123708011454617) (lf 8707854109071898083468) (lf 25233899624) (lf 125359358771296)) (node (lf 1433771) (lf 9224371956933029675162) (lf 3326217) (lf 1433771))) (node (node (lf 14027071633) (lf 35738222026797) (lf 1612353544764842022) (lf 98966247473176)) (node (lf 981886983952621714) (lf 4362592317) (lf 1974385) (lf 109963645616186)) (node (lf 99517413499043) (lf 14698602707) (lf 1711436586065690684) (lf 99517413499043)) (node (lf 1581229) (lf 139103053717709) (lf 3547567) (lf 1581229))) (node (node (lf 86321931657349) (lf 68723570745373) (lf 7047258185) (lf 105563585773596)) (node (lf 8117414155484147122316) (lf 117111747289221) (lf 2007219) (lf 131954281152576)) (node (lf 15503581351) (lf 8117540287063797563540) (lf 14093884496544902529118) (lf 15503581351)) (node (lf 12148170915) (lf 1008928926708973726) (lf 3490135) (lf 12148170915)))) (node (node (node (lf 11074183301) (lf 100617327796375) (lf 9445746397716005126304) (lf 3457393)) (node (lf 100615985488019) (lf 9298010295745849426076) (lf 62129722662957) (lf 125355869110316)) (node (lf 123705863954589) (lf 1794253) (lf 974951) (lf 117661971955796)) (node (lf 837765199746654370) (lf 123709622509721) (lf 141304224555201) (lf 837765199746654370))) (node (node (lf 1302673) (lf 1531963) (lf 1603340847951945764) (lf 3441021)) (node (lf 972865490711134344) (lf 140200686117023) (lf 1648386740367253550) (lf 139650057355316)) (node (lf 8265006124671624741008) (lf 1513271052884049936) (lf 8523833403) (lf 139653010145376)) (node (lf 11745452199) (lf 68725987057693) (lf 3375405) (lf 11745452199))) (node (node (lf 10403111059) (lf 33539064504349) (lf 9076843046387410583718) (lf 1245208)) (node (lf 33537319477269) (lf 12953575613) (lf 1657386792662171728) (lf 125356808634426)) (node (lf 15369347237) (lf 1744981) (lf 141304224768189) (lf 15369347237)) (node (lf 16174817453) (lf 8265136760400524181660) (lf 3490121) (lf 16174817453))) (node (node (lf 117108257235077) (lf 103916399665325) (lf 15638257893) (lf 117658213859356)) (node (lf 10805829787) (lf 1026937276964839556) (lf 2023603) (lf 1736788)) (node (lf 127005875364007) (lf 9003002018649834291348) (lf 14093884494345342271550) (lf 127005875364007)) (node (lf 12282388627) (lf 53332555735073) (lf 3440993) (lf 12282388627)))) (node (node (node (lf 145137145610249) (lf 1107986125593821334) (lf 15772459235) (lf 3391859)) (node (lf 963857191877664914) (lf 69823350956087) (lf 139104396091627) (lf 139649520484396)) (node (lf 88521223381137) (lf 14027432133) (lf 8523800663) (lf 131955623329876)) (node (lf 59927477723173) (lf 119311307448473) (lf 1157564758318907584) (lf 59927477723173))) (node (node (lf 5435957257) (lf 7010609527555859234970) (lf 9003074085041039229092) (lf 3359103)) (node (lf 102815008792731) (lf 140200551866543) (lf 132507192058031) (lf 109963377180726)) (node (lf 15235063971) (lf 132506252353737) (lf 16980598971) (lf 139653278580836)) (node (lf 16040452263) (lf 139103053766869) (lf 3473717) (lf 16040452263))) (node (node (lf 46732801155093) (lf 35738221977645) (lf 62129454243941) (lf 125354526933016)) (node (lf 121506572230805) (lf 17248559265) (lf 16175194349) (lf 139650460008506)) (node (lf 99517413499013) (lf 22817710100) (lf 9445872513900345131228) (lf 99517413499013)) (node (lf 16174817425) (lf 123710025195735) (lf 3391829) (lf 16174817425))) (node (node (lf 117110136348821) (lf 139100906021021) (lf 132506789388489) (lf 131951865233436)) (node (lf 10671579287) (lf 15436792007) (lf 1859795) (lf 1884262)) (node (lf 15637733541) (lf 188024407908374) (lf 9445881521099733975230) (lf 15637733541)) (node (lf 33538661720085) (lf 1585320401323032608) (lf 3391845) (lf 33538661720085))))) (node (node (node (node (lf 1335443) (lf 1098981675319574676) (lf 123709890896033) (lf 3424615)) (node (lf 1237015) (lf 139101174472861) (lf 15906726115) (lf 102266124582956)) (node (lf 14966841503) (lf 128107668971721) (lf 16980549845) (lf 117661166649416)) (node (lf 1908901) (lf 9076798002144061571222) (lf 141304359002337) (lf 1908901))) (node (node (lf 110511187435657) (lf 4362526745) (lf 1053968771944571042) (lf 3473785)) (node (lf 84122774184073) (lf 106115691405487) (lf 139104396091565) (lf 109963242962996)) (node (lf 123708011454621) (lf 13758931085) (lf 16577781975) (lf 126458199326806)) (node (lf 12684992653) (lf 14832853147) (lf 3547567) (lf 12684992653))) (node (node (lf 10805715081) (lf 9224227823600260169882) (lf 1892455) (lf 3539327)) (node (lf 120409073901723) (lf 9371810785588751483038) (lf 1080995317913796782) (lf 138550679928886)) (node (lf 11611185315) (lf 14430150867) (lf 16846119099) (lf 139654889193596)) (node (lf 1581231) (lf 123709890928797) (lf 3375425) (lf 1581231))) (node (node (lf 99516339626131) (lf 68723839311901) (lf 7047274569) (lf 98966515908636)) (node (lf 8117288054694580748428) (lf 117111478853765) (lf 2056437) (lf 123158187999296)) (node (lf 12282290339) (lf 119311307415701) (lf 9445872510601273245884) (lf 12282290339)) (node (lf 3959873587) (lf 140202699612375) (lf 3408215) (lf 3959873587)))) (node (node (node (lf 13221568645) (lf 1499191) (lf 9445746397716005191888) (lf 3375473)) (node (lf 100615985504407) (lf 139100905906333) (lf 9224444023324234498218) (lf 116559775957036)) (node (lf 53330676293649) (lf 8560262138234951729288) (lf 16443416757) (lf 131954818023496)) (node (lf 102816082665643) (lf 123709622509781) (lf 141304358772929) (lf 102816082665643))) (node (node (lf 774704907479523460) (lf 532533) (lf 1603340847951945764) (lf 3375485)) (node (lf 720660063086346376) (lf 106115691372703) (lf 9298240007368015970476) (lf 126455917625396)) (node (lf 123708011454609) (lf 1712209) (lf 2056315) (lf 126458870415456)) (node (lf 1433767) (lf 1810525) (lf 3162383) (lf 1433767))) (node (node (lf 1712273) (lf 35738222026781) (lf 13208400242012188368934) (lf 100065759117336)) (node (lf 1286173) (lf 35738356260897) (lf 62129856946257) (lf 116560715481146)) (node (lf 125906229436579) (lf 14430134419) (lf 1711436586065559612) (lf 125906229436579)) (node (lf 1417361) (lf 121510330736797) (lf 3375433) (lf 1417361))) (node (node (lf 99516339658901) (lf 106115557187765) (lf 7584161865) (lf 1277980)) (node (lf 8117414157133615890572) (lf 125908377182341) (lf 2056439) (lf 138551351017536)) (node (lf 15503646887) (lf 9003002018649834406036) (lf 14093884496544902529086) (lf 15503646887)) (node (lf 12148170899) (lf 1144037465621479582) (lf 3318163) (lf 12148170899)))) (node (node (node (lf 13221666949) (lf 855784546461073558) (lf 9445746397715736690848) (lf 3482023)) (node (lf 118209782145171) (lf 9298023808193998979228) (lf 68727060930605) (lf 126455380754476)) (node (lf 106113677910169) (lf 1925325) (lf 974935) (lf 123159530176596)) (node (lf 1053937981860438178) (lf 119311441666201) (lf 141303419248833) (lf 1053937981860438178))) (node (node (lf 1433745) (lf 94905178124558541550665754) (lf 125909316706469) (lf 3473789)) (node (lf 972865490711117960) (lf 105015911309487) (lf 132507192090855) (lf 102266795671606)) (node (lf 11208532131) (lf 1513271053890756624) (lf 17114833147) (lf 126459138850916)) (node (lf 12819226795) (lf 68725718556701) (lf 3522861) (lf 12819226795))) (node (node (lf 7748434236364146507923) (lf 68723570860085) (lf 9076870068535266164902) (lf 109961363914776)) (node (lf 51131384602653) (lf 17248559295) (lf 1657386792662138960) (lf 126456320278586)) (node (lf 12148056197) (lf 22817767509) (lf 141304224653501) (lf 12148056197)) (node (lf 1581201) (lf 9298154428528259072156) (lf 3178833) (lf 1581201))) (node (node (lf 117110136316053) (lf 103916399665309) (lf 132506789404873) (lf 123155772080156)) (node (lf 10805829783) (lf 127008023060679) (lf 2056419) (lf 1753174)) (node (lf 1035927981531652258) (lf 1761367) (lf 140203773386943) (lf 1035927981531652258)) (node (lf 12550824099) (lf 1585320401457348688) (lf 3490145) (lf 12550824099)))) (node (node (node (lf 10268778629) (lf 1107989974220062870) (lf 15369789603) (lf 3375481)) (node (lf 963870386419859607) (lf 69823216705591) (lf 139104127639781) (lf 100067638165556)) (node (lf 106113677893785) (lf 14832771277) (lf 7986798679) (lf 138552693194836)) (node (lf 11068532865973856059428) (lf 123709622395033) (lf 1157563658807279808) (lf 11068532865973856059428))) (node (node (lf 5436088337) (lf 9224227824150620029098) (lf 8707908163813707907236) (lf 3383707)) (node (lf 120407194837147) (lf 140200551866527) (lf 140203907735727) (lf 116560447045686)) (node (lf 11476983971) (lf 123709085524113) (lf 17114816747) (lf 131956831289446)) (node (lf 16040583343) (lf 121510733455517) (lf 3522869) (lf 16040583343))) (node (node (lf 46732801187861) (lf 35738221977629) (lf 7047274597) (lf 126454038577176)) (node (lf 121508719730843) (lf 1153027620231151776) (lf 9445818464107210014928) (lf 1572928)) (node (lf 125906229502117) (lf 186923151433748) (lf 9445872513900345131196) (lf 125906229502117)) (node (lf 1080969475363537040) (lf 140202833862875) (lf 3424597) (lf 1080969475363537040))) (node (node (lf 117110136283269) (lf 106115557138605) (lf 16175145189) (lf 138548935098396)) (node (lf 12819095707) (lf 1646665) (lf 1859763) (lf 1966192)) (node (lf 1368201) (lf 1540295950055694358) (lf 9445881521099197104318) (lf 1368201)) (node (lf 11363464594523139899412) (lf 123710025212121) (lf 3424613) (lf 11363464594523139899412))))) (node (node (node (node (lf 10872832132) (lf 1098977826827436180) (lf 141302345474209) (lf 3457383)) (node (lf 87421443301523) (lf 103915996946589) (lf 15906726059) (lf 105564659515436)) (node (lf 1318945) (lf 8560262142083443769540) (lf 16980549813) (lf 123158724870216)) (node (lf 1908873) (lf 9076770979996205891734) (lf 141304359002305) (lf 1908873))) (node (node (lf 13490069641) (lf 532535) (lf 1876069) (lf 3506553)) (node (lf 119307280507029) (lf 106115691405471) (lf 139104127590605) (lf 116560312827956)) (node (lf 106113677861009) (lf 15906611405) (lf 16577781943) (lf 131955757547606)) (node (lf 15906349229) (lf 16846151899) (lf 3383707) (lf 15906349229))) (node (node (lf 1187977) (lf 1548349) (lf 1612353545167503463) (lf 85772107743256)) (node (lf 981871590655615122) (lf 9371810785588483047582) (lf 1144046262788374702) (lf 105565599039546)) (node (lf 12148056227) (lf 14698586323) (lf 2072701) (lf 12148056227)) (node (lf 1974447) (lf 139103322218701) (lf 3506497) (lf 1974447))) (node (node (lf 117108525670547) (lf 68723570810925) (lf 7584161893) (lf 100066027552796)) (node (lf 8117414157133615939732) (lf 125907571875973) (lf 2007267) (lf 125357211287616)) (node (lf 15503515811) (lf 121510330671253) (lf 2089087) (lf 15503515811)) (node (lf 12282405043) (lf 140202699612319) (lf 3424599) (lf 12282405043)))) (node (node (node (lf 10000375941) (lf 4228309043) (lf 8302034753247350751392) (lf 3408241)) (node (lf 118208171548823) (lf 7084401006900703232156) (lf 1941613) (lf 117659287601196)) (node (lf 88521357631641) (lf 8560262142083443769480) (lf 2023543) (lf 138551887888456)) (node (lf 102815948431523) (lf 119311441764553) (lf 141304224686305) (lf 102815948431523))) (node (node (lf 918828891648401540) (lf 434201) (lf 195720049893412) (lf 3391869)) (node (lf 972865490711134356) (lf 140200686117047) (lf 1957999) (lf 131953475846196)) (node (lf 7084274890716363292816) (lf 62128917192777) (lf 8523849851) (lf 131956428636256)) (node (lf 1564847) (lf 68725987057749) (lf 3293455) (lf 1564847))) (node (node (lf 10134659219) (lf 68723839311931) (lf 9076870068535266394310) (lf 102264782405656)) (node (lf 51129505521691) (lf 4362575905) (lf 62129722695761) (lf 117660227125306)) (node (lf 12148121765) (lf 14698569875) (lf 14020088513050138345532) (lf 12148121765)) (node (lf 1974445) (lf 139103053717661) (lf 3408201) (lf 1974445))) (node (node (lf 117108525703317) (lf 106115557187741) (lf 132506789404901) (lf 109961632350236)) (node (lf 6375596055) (lf 954875284611965060) (lf 2023651) (lf 139650862661696)) (node (lf 100617059360931) (lf 9002984002601856041108) (lf 14093884496544902398014) (lf 100617059360931)) (node (lf 12550856883) (lf 1144036915530088606) (lf 3375457) (lf 12550856883)))) (node (node (node (lf 13221798021) (lf 1107989974220161190) (lf 9445746396616225063072) (lf 3506545)) (node (lf 118209782210711) (lf 1564735) (lf 68726792429613) (lf 131952938975276)) (node (lf 123705863954585) (lf 1925339) (lf 974903) (lf 125358553464916)) (node (lf 1053944579064430763) (lf 123709622493385) (lf 1157564759124345056) (lf 1053944579064430763))) (node (node (lf 1433759) (lf 94905178124558541550600218) (lf 130307497435301) (lf 3506557)) (node (lf 1269787) (lf 105015911309471) (lf 140203907735787) (lf 105565330604086)) (node (lf 11476967587) (lf 132505178579145) (lf 16980599019) (lf 131956697071716)) (node (lf 16040452267) (lf 123709890978005) (lf 3375413) (lf 16040452267))) (node (node (lf 1220629) (lf 68723570860077) (lf 9076870067985174806694) (lf 116558433779736)) (node (lf 103914654638235) (lf 141300197744801) (lf 1657386792527921232) (lf 131953878499386)) (node (lf 15369412773) (lf 186923151433748) (lf 141304224522429) (lf 15369412773)) (node (lf 1974465) (lf 1826911) (lf 3342673) (lf 1974465))) (node (node (lf 99516339626117) (lf 139100906021045) (lf 16175145191) (lf 125354795368476)) (node (lf 12819112095) (lf 14362935495) (lf 2056403) (lf 1835104)) (node (lf 1368229) (lf 188024407965783) (lf 9445881521099734106334) (lf 1368229)) (node (lf 12550824083) (lf 1585320401457348640) (lf 3514795) (lf 12550824083)))) (node (node (node (lf 110511187370117) (lf 4362526773) (lf 15772475619) (lf 3408249)) (node (lf 963870386419851410) (lf 69823216672815) (lf 139104396091621) (lf 102266661453876)) (node (lf 123705863938201) (lf 15906513101) (lf 17114783975) (lf 139652204838996)) (node (lf 11068532865973856010252) (lf 1008925627905638600) (lf 3416479) (lf 11068532865973856010252))) (node (node (lf 9731940489) (lf 9224227824150620029082) (lf 9003056068993060733092) (lf 3408255)) (node (lf 102814874558611) (lf 140200551833775) (lf 140203773485287) (lf 117659958689846)) (node (lf 8338730055520019054755) (lf 132505178546321) (lf 17114816731) (lf 138553901154406)) (node (lf 1433773) (lf 139103053766813) (lf 3359035) (lf 1433773))) (node (node (lf 86321931657363) (lf 68723839311925) (lf 57731273498697) (lf 131951596797976)) (node (lf 103914654638229) (lf 117111747322053) (lf 1007735) (lf 109964048269376)) (node (lf 125906229436549) (lf 186923151433748) (lf 9445872513900345000124) (lf 125906229436549)) (node (lf 1466419) (lf 140202833862871) (lf 3473749) (lf 1466419))) (node (node (lf 6641530511650192507012) (lf 106115557138589) (lf 15638241481) (lf 139648446742556)) (node (lf 14966579355) (lf 180326886932553) (lf 1728691) (lf 2064508)) (node (lf 1908903) (lf 119311441649815) (lf 9445881518900173848766) (lf 1908903)) (node (lf 103915996881045) (lf 123710025212113) (lf 3457381) (lf 103915996881045))))) (node (node (node (node (lf 10000343173) (lf 9002857884217955877012) (lf 141302345441441) (lf 3506535)) (node (lf 100615582834835) (lf 139100905971885) (lf 16040943843) (lf 1409068)) (node (lf 53328528777241) (lf 7969930299079227113608) (lf 16443547861) (lf 125357748158536)) (node (lf 127554490237064) (lf 9076798002144061472918) (lf 141304358904033) (lf 127554490237064))) (node (node (lf 13490135177) (lf 450585) (lf 195720318353509) (lf 3539321)) (node (lf 119307817394327) (lf 140200686117051) (lf 139104127590573) (lf 117659824472116)) (node (lf 123705863905425) (lf 15906480269) (lf 16577650871) (lf 138552827412566)) (node (lf 7449468967) (lf 14967070875) (lf 3293449) (lf 7449468967))) (node (node (lf 1319057) (lf 35738222026805) (lf 13208400242012188368934) (lf 94568200896536)) (node (lf 981886983952629915) (lf 1581121) (lf 1144045712696983726) (lf 1523770)) (node (lf 15369281699) (lf 14295916691) (lf 1711436586065690716) (lf 15369281699)) (node (lf 16174817455) (lf 139103322218653) (lf 3522881) (lf 16174817455))) (node (node (lf 117110136283283) (lf 68723570810909) (lf 62129454227529) (lf 102265050841116)) (node (lf 8117414157133615939724) (lf 125908377247941) (lf 2007251) (lf 126456722931776)) (node (lf 12282355879) (lf 9003002018649834406084) (lf 69826438225983) (lf 12282355879)) (node (lf 12550840499) (lf 140202699579551) (lf 3473751) (lf 12550840499)))) (node (node (node (lf 13221601413) (lf 4228309015) (lf 9445746397716005191840) (lf 3441009)) (node (lf 118209782161559) (lf 9298023808194401632412) (lf 68727060930661) (lf 123156845821996)) (node (lf 106113677910173) (lf 8560262142083443753096) (lf 1040503) (lf 139651399532616)) (node (lf 102816082649251) (lf 119311441764505) (lf 141304224686273) (lf 102816082649251))) (node (node (lf 148437157003280) (lf 532505) (lf 195720318328868) (lf 3416479)) (node (lf 972861642219094152) (lf 140200686117039) (lf 69826572574823) (lf 138550545711156)) (node (lf 8265006124671624773776) (lf 53331750363153) (lf 8389615675) (lf 138553498501216)) (node (lf 1958063) (lf 53332555767837) (lf 3309863) (lf 1958063))) (node (node (lf 10403094675) (lf 33539064504365) (lf 9076870068535266394278) (lf 105563317338136)) (node (lf 18143888187405) (lf 1441187619047702560) (lf 1657386792662171752) (lf 123157785346106)) (node (lf 11611185285) (lf 981902380739747986) (lf 1711436585126035516) (lf 11611185285)) (node (lf 12953428113) (lf 139103053652125) (lf 3457353) (lf 12953428113))) (node (node (lf 99516071190661) (lf 139101174472891) (lf 128108608659657) (lf 116558702215196)) (node (lf 6375858207) (lf 1026932878649892996) (lf 2023635) (lf 1638472)) (node (lf 127005875298467) (lf 9003002017000365523092) (lf 14093884496544365527102) (lf 127005875298467)) (node (lf 12282388643) (lf 1843297) (lf 3408225) (lf 12282388643)))) (node (node (node (lf 1122313) (lf 1107989974220161174) (lf 15504023779) (lf 3359091)) (node (lf 819742003801809042) (lf 69823350956091) (lf 132507057873125) (lf 138550008840236)) (node (lf 123708011454623) (lf 15705260236) (lf 8523800679) (lf 126458065109076)) (node (lf 1417261) (lf 123709622493337) (lf 1157564759124345024) (lf 1417261))) (node (node (lf 11678236816) (lf 105016045559979) (lf 9003074085041039229124) (lf 3539325)) (node (lf 87421711769747) (lf 140200551866551) (lf 140203907735783) (lf 1490998)) (node (lf 12013838499) (lf 132506252353741) (lf 16980599003) (lf 138553766936676)) (node (lf 12819226791) (lf 139103322218715) (lf 3391797) (lf 12819226791))) (node (node (lf 46731190542357) (lf 68723570860061) (lf 1908841) (lf 117657945423896)) (node (lf 103914386186389) (lf 17248559293) (lf 132507192107217) (lf 138550948364346)) (node (lf 15369281669) (lf 186923151433748) (lf 139104127525053) (lf 15369281669)) (node (lf 1974417) (lf 69825498701911) (lf 3375445) (lf 1974417))) (node (node (lf 117108525670533) (lf 103916399599773) (lf 15638257865) (lf 126454307012636)) (node (lf 14966595743) (lf 15436677319) (lf 2056371) (lf 1867876)) (node (lf 11208532105) (lf 1540295950055694358) (lf 9445881521099734106302) (lf 11208532105)) (node (lf 1482805) (lf 1585320401457250336) (lf 3375461) (lf 1482805)))) (node (node (node (lf 13490004101) (lf 3691421721) (lf 15504007331) (lf 3424633)) (node (lf 1253401) (lf 69823216672799) (lf 132507057823949) (lf 105565196386356)) (node (lf 106113677893777) (lf 14832738501) (lf 17114783959) (lf 123159664394326)) (node (lf 11611234469) (lf 1008925627905540248) (lf 3449251) (lf 11611234469))) (node (node (lf 10805715085) (lf 9224227824150619963546) (lf 9003074083391570215076) (lf 3441023)) (node (lf 120407060603027) (lf 140200551833759) (lf 140203773485231) (lf 125356540198966)) (node (lf 1351717) (lf 132506252353681) (lf 17114816699) (lf 138554572243056)) (node (lf 12953444525) (lf 123709890928845) (lf 3522875) (lf 12953444525))) (node (node (lf 99516071190675) (lf 35738221912093) (lf 7584161895) (lf 138548666662936)) (node (lf 121508719763613) (lf 125907840344261) (lf 203417839386674) (lf 116561118134336)) (node (lf 1368103) (lf 119311307530437) (lf 9445872513899808129212) (lf 1368103)) (node (lf 3691421747) (lf 123710025162911) (lf 3490133) (lf 3691421747))) (node (node (lf 7822122132367603810436) (lf 139101174472885) (lf 16175145161) (lf 98967589650476)) (node (lf 12819095703) (lf 180326886875144) (lf 9224480056518695862450) (lf 2080894)) (node (lf 15637733513) (lf 9076798002144061571270) (lf 9408965512754617893054) (lf 15637733513)) (node (lf 846776247694688404) (lf 123710025212065) (lf 3359079) (lf 846776247694688404))))))
set_option maxRecDepth 524288 in
private def p2483662 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc401088dc8bf7226430d457d896a0c5a2bdc57d09d615ea220c4e10ae910be31886210bf610ba21dc44109ca10ea476c1c311d7022c0e9803691d306bc26148e7804200da447c32d09a910c62328430803f007c44748e58912064a25cc4e109ca05a425c844e90eb1384272887491c714b42b6418b8a2614a2014c4e309d2062c014811901d5238611086b491bf144c232852891bb02c446dc0b3009a027246cc52909a6187e30f86210c1d235e04183788bcb1fa41a9459f8b3e179246ac4eb09c212842ac4349870a0e1c1a483ea91a70ec42a548d183ce09c410348cf879a0daa466c343071a0daa405c219042e06dc40543718a16081427e836c86d30da42738370919713ac10a48c980d2231e02e8004918b0eb41ab41cf8a1222e20dfc1cf037e00da40cc4270bfb20642fe48c384f60802460c07304051d9e3b381fa8c5301e410145d382060fb22d5c5330dfd03f607e80c886630cc401785d30c5216aa45fc5c7059d22f60d48194917714a42fc84289173055410048b7865a0fe245ac81306b122ce04982189163119c21848a380a2228a457c05b06b922b608d80ea915713cc271847d087122a60478216914f11c421c41d9909214d427a84e303b122960b18214914703e406448a185ca10f244fc88102ae22760c38439087a0c8400582ec9137055c401477f822a1dfa104c08f043107fe0ff84e90411221e1dc8886913318ec2f0489783da0a8411e43a3809e0e8c062489584d6079c100489388ca123c29488918eae1522447c157030d223607b888b808e00da444c2e706cd221e1a2836e910b09fc2ae488385ce0c5a440c50702ae0bac21e487f85be0c5a43ec08b006d21ee0e2803690f3125c43bc419086d21d60b5845090e701c41b641d98ec60b741b341c783b2071c01b4871893221be250831690db011c0d7803690d7023c179838490d312bc1eb856e90cf0be423b82f490cb14b42a4486381fa0e9c1f5403985fe00e417e4571821a00da2b7c57109ba15ba014c4e909c600a40c5485d8a96176e1ad86310ac718842ed455f8abe138c2b1418b831600dc05c82b50479062e0c5885c90c3149c10b485f84e208f242ec2b30475216e12486d690b3055410248578a42085a15dc4570a510ae615c82bb006d168e2d181fa90ab1b9423286e88f2f07bc3cb481d80da0f34281834306d50a960f680b9056a2072151c2a30549214e1eb856c906b03c411e824101ea20d2428c1bd006d090e270855c81af08ec06b8242909f0adc10b484d82ce0acc109484b80c61d4a424c535108f14dc18b48458a06210e1e682830ab9210612c82470d0520fe31c862a907b0abc15880368c17182c2ff483b82c6086241cc167006d20de12c825d0d2d20d60d980369067051c0c344a7894e10e2414c505029220a2418c49d087120be190831f0ab120b60b5818690571414414c2870401209e29985588b3b1674412c61d0a51208e29684950a9120861a3836c8edf1dbc224481f8a5e152a40ec217103713ac11e48198c2618ca40bc50705c210f240ac16303de08622efc45b085916862ef85290b421892152c2a5006d204e2fe86130bb920260b3880905522046278821a901f058c0f78212901b06b4405c0f5006d202615482128bf31d542fc4807838600da402c62f0bf1200e0a380049003051410047ff83d208023fec34506d51fee186830b06320bc22cfc59f0be11fe62ad85630fef14d43b147f58a0e13e420d87df06d91fce28f838286bb0ebc1ae47f18a0a09fc10147c583d6017c10145d98f8a17623f7c7ef0392073437447ef8d0a075434a47e5829a1f923f6c39900c202ba3f5c3590fd31d7c30e47e789ee15823f2c1cd0d591f8e19c830c8fc31a8c0aa87068fbf018400247dd868e014a3edc6210bf51f662c186e28faf1c1c23d870a8fab1414285871a8fa711f40aa81868fa3126c2dd47cf8c7217b2305c63b0c151f3627c835f08791f2e1e6855c8b8b17142f9c5f50be51f261fa87c78c5a1f1631785ee8f870d0c1c247c18ee618323dfc6390c151ef60f5806704051eee0f580048c07188430147b98cda1ede1d7810907e91ed63ce82048c7318ec31c47b38c42187a3d8c5ff088d1ebe1a380048f5b105c238844e8f57111c3d4c76d0c351e9e17587a583d61e8e0f480048f430f5c2d2c5a50bc20dda3cfc3d707e91e760a5815d00091e6e033879980f600123cbc1f100091e561e685608f2707940b5821508a2114c20e81bb09891e461bb878f8c7e1e3631085e48b77129418b45a38b4616ea3c5c6310f13167c2ed83528f0f01841a3836a8f0b1424039806f00be001420d8781887a1e0421c47838766152a3c0c32105d91dfe09380368efb01e4103477b8a1601cc10447798226049401b477787620fd23bac11f006d185e2d2861709bd1dce317862c8ee305640a480048edf17dc3b6c63b0bfd1dae294861d0ed316742ec83568ecf16e43b2c6130bf9171e2d185c68ec70ee41e483168ec316842ef83568ebf18bc2ec475d806200cc160475b8c3a16742fc84268eb314bc2a447578c5a1d56317861c8b6f18bc2db41218a7614f418b41118242044401b4753828a1d460a980048e9f04d4002474d80be00123a5c2e106cd1d263a3873308be1cd23a3c46508b61cea3a2c6bf08ca1b02111c1450009087610e82230c91) (ReplayFast.packedGroup 6 0x282e28c83d7113218e41bb820f10a5087610e864a940f145c1c34229850a07fa10fc229043e1ad2114c229140d28263b9882286f70f5c257837b088f1164223421f8d3e087c3274a07843a1a6a502c0f90131280e036839906d128060f7816f043127fe0c7813c800f02b400380b0933b12bc4ce49fd87660d5a4fdc1ef00090116022818693f314b43e4c3b10f91234e29688d2916707c4459485f83ce217a408c5d907e5084e4088212934714641eb89a288a7148c23b82f308a506de0d981b702791ffe284814b0ffd086e0e981c311e600dc045821a93ef023c293838f0f8527d61d9892890fb149443e49f38eae21924f8c08b016127be05980f3015d27b605980af01e621ea4f5c01b000927a60b5852504291fce10c84fd0fe5279e20b89e58a0210da4f1c3cf094215823bac10f0ee91fe628187f893c309944f085090d392786122826504d21a743338155131d17862f0861a817702ec1d4484b9096263a4efc683092a1b424eec56d0f9e0fd23dfc7bf0ad5276e03683688b9b109c2e682fc93b312bc36a45dd89de0db22d6c5ad0bb9275e041821893370f544cd47c98f92152a4eac0070022061a4e9c06500ee00123bbc1070eed1da63b485ee8b3f167c1ba438788b20e1a4e8c083020a02c21bdc94b06f50fde19683f685e30c7c17849cf80de00121a4c381070a0d2427e8103123d20ae0a6882a939b085410c829501061e442b749c7938e10da2ecc5d906a5272e03582029393107427f487387720daa263c2e310e506be26d81af098d20364068576938f005417648478922133a3fcc7f9093212843b188469347268c22249c589320c5a409c42710260d4a4e1c0f707d9270603887de937f1f4421f44d5875e0cb408484d4937b09fc0e749bb8c72214a4a5c5e90c0d13561fc894b09a9266e4cd85748f4f08143d383709373105c22849b789fa0daa4dac31705d6221a4d9c15503fd26c61b784350ac120c623d8830935f1db422449ad87320db24d5c6b30a5e1b0a4d4c25d049a1a72492c1b1135107ce0f98924935304ec0c9487b83ae21ea4d3c14d03ce09c4100409781e6025a43ec8f3042a085c0b8887c934b079410c49a38c0e17a41ba49a18a0e0b8421e84e509f20db24cfc27d0ccd267643287c18f82133a4cdc4ad0889266628c83d70ad10a0633182810cfd0c0e2088303081d0d361a681eb09fd265e1d6878b0a8d26563c5854a9327145435b49918a4a107c0b7844e931f08040ff81eb03d225c2461c50902b6230a04ac095006d094e12682530d3d164e2c986f48d2b19e4142869490af0ab442b498d84fa09ec330498b875a17924c4c05506b122162828884930f106c21f49858a121cda4c1c32b08192606280849d0ab125fe18b84a10dd125f6356849d0d5125ee289837692f30a2433549778a2a1a6a4bac1e5040125ce031897180ea00122c8c5910de925be30b81e30d6d128e251868692db09fc144866892d7161437f496983ca080a398c5850b221cc23ecc7d90dd9259e2c185810e59034e069835692cb259437685810dd125962c2858f0e81258e35885850d3d258629881e10c2d257e0ac81fe92bb0a5c2b6495b852e25124acc41b0009255e25785170ad1255616f846f086d1efe3df84ce92a714d424d8560908f211c2ae45cd900a17324a8c531052e214a4a7c4810985253610a821901fe013404c494b8be618524a4c04d0009251e2988852928b14c449e4943850603aa3c7c78f06e9250626f82fc90a71464429493f875e04241fc493d8a2e12bc2b54139827213fa49dc4a30abd24e629a85370b75214624888b0829307a40a48200903707ac03182028f270bcc22684f906fd1d2e2eb83548c5f03e4028809c8c33138c27a836a8c27072c428414383da06340a18163027a13b410c821501160acc0e580368c23141c20c84fe8a87141c3a540c38a86030c44b4605864a0c841b745f589e2206a2f5c507087d172627484fd06dd170629287928b5317042d4402f8bd600ba2d3c5eb0b4d16ce2e485b284ef18bc13b45e98bea17a22e8c5f50ba1173e30986108b5b184c30244df8c26173a13bc61909bd00be2d6802e805309dc01448e588b610a2426c1ed10991f4e01387d2897311d425c48878a06221a414c1e910511ef628587bc874706d447240d981b20e8a49bc4630d9124d629182f3089924ce27684e1087d24c611086b6925f0154462480d895a111a2dfc5c90b7d18ee30b85b48b7b18ec2de4755808e2032316c62d0eaa2462496c41b027924ae049821692531794294492788c614a2492c18d0475248e31c861a9243074c0e182db021e00da48fc527012a085a15dc61d057517fe31d85ff0889247604783809237009c059486790ce113a48cc51111ed245e2358528922b072434349138eae152a1c3c4af08950e061c084ef070d08fe296854a847308fc27b8238922301543b4490f8a26145435e490d8d9e1b641eb86cc83a30744343490b844208b432547b18c761ec21e9c0cb07a524261ab85e10bad16762ce862c920f085c10a808b1071178631d85e106e92416479821492070f5c1ba490182ce085247fc63b0bc20de247ec797043123ee14a84ad0ad523e6041837691ef117c29448f5863e0c6c18248f385560aa401b480783a6201a478c2bd057e00da477c33b0825237604780b08c43)) (q (ReplayFast.packedGroup 6 0x1f9457ac4650d512a660f68a8f157229dc0528a9895e70f5c44c863912f625440418a8f0d3915a61eb816b0a4a214c2b48295095a085427d825c93d727ac0554abf82d6023c4598ad913520014034801b157d2bc630d8aef91322bb648186f295d719c44a8866695d31c9c4a886d695cf1a344a886829403186c31c895093531494500484190821a74124867e84a726a412986ae95cb20b410284770a160e72468c50511a117661eb8a0f0cf604241d785d907e91e461eb8791128d2b8e1eb879112a12b860b5852508ea114427d8adf843e21ea56dc52d10b92ae60538aaf8232202a431c34b0126014c431832e9547142c10281531445264e0b581e5083e05140d9450d8a1a2ae2435c7ed015e01c441dc7970fe720ec002450d932621ac551850d02d62abc1ee8adb011e0e443f9486b8a2a21ac35b40bd817a014a54fc87b0dd10bfe116822b0c9d006617f803900310f9e0e983e70af1293631285d1149921ae2868adb15ae2b6c551850d155e023c56f82bf02d6086427d84fd10d6007c54f822b0dc61b7437288f110f6072c3748685065a12442e64a9f88ae2a7c559401f89d213ec0b5801f0f2d2b7e56d8aaf011e2b624a0c9410c452b76009843c95b708b432848fd82d62b0447e4ad982d6084a56bc16b04350f9e1f38036808301040714ad5809600da253c50102a2129a40ec38f10392b4e05680b3011a239a568c119006d276e1e689da959f012c26d4acd8a7a220a565c06900092b2647889069067058c4194ac7806604ba561c02315852b1601180369587046405947c18f821522560c01b02d6084c4ea8abf8eaa02aa00fc471003d2aee3aa800690cf1e2c11f425d90ce1152129c1f71576094c12e86c495772aec375425184a22af612d82470ccd2aee12386d684a31b141288668947b0a0c51e4ab98a221be255bc5110a261c8a3bac77501d5184629d8610956b005c17f4ab395661cd4234870a956711ac2328706910f221c3e84a6586860e345324ab1869613fa557c5130de52ab6443831690871614421484f83da213a555c04d00f92aa61718368954f18942e882fe92ff1ba424c897e954b0b7418b4aa38a1e1bfa3e5c5ab0f952a8638983c70cdd2a7e25b844e95370d0c54d4837906e1bac132868490eb11dc1798874953b0d9c009836a95370e342a14a99808203aa183c013060d2a5e1728004952b004c3cb4a9385c20da2548c083151f07b410c4a8d83ca26f2543c289150d22a629381ed11512a2e04182129513124c2a4477d8a161df2520c2151482084a069c3d706ed034606880d2950f1414542c06b12d12a0e03781fe95030b3416489dc94ff055441846298a1618a253ec1e5040929ee29388a891a309d4101415b8a12056c468498d829a07fa301c0790a16180a3b7c76f131929e6282880094971ccc5258728924309b40e982a3124129de10f82b3006d29d6292816f042929ce2a0853f0989104620886f494e31abc11086c294df14e4536c5030f9529ae31c8a6694d31d0439f8a678a5a214a532c2dd07960d9a192c55b064a15723f3c7e7040d26be26e854881d326bc30d403f81ca03a401f802c94c7085c27484f703ca156435745fb86ea17ec2944a618f1e214a52fc2eb0b91297622d852894b71ecc2944609805e1822519c495145528b624b8438938b156c4f183bd138906ce10f8215027a06cc1614a1780d6285a50fc021015521ae293886a941f0eb4296854b0c56273644c89b08a3314644e6496d92da28b24d8c519120523fe28089b0913f146c47f47c784c61f1a3d3c5070f4d007e00f889e90d70e4c43549e184aa278243bc50710ed0846278821089b31364519498d88ba109a4aac589141d254e2908a1e906314044184835882e2552018c031106922ce29388b2865f149c1974281931a0a023ecc50112a51cc639887d894b30e841f645ad889216b41ac4a5780aa02ba52ac4e109da1e02529c06f14a3054c102409d93de027206bc4eb09e2035a527c2e106d91186196846105f9293619682fc94971c1c4d18720949311742144a4789da138421c4a45845a1a82521c16b0a4a26e2520c52700a10c061c483010705007e23e801e947f11f421b487785c211f443b4a3d924228ee0e988f2937311c44dc4a398936156a51bc295128d084627e82110711247e479891f006d0ace0f6816705660852506c1410922283251ac22d044e1a6a4d1c461095e268a519c1a5090212aa504c00113aa004c21e81ab082e05ca41fc83f12890fe6504863c865f0d2c049838882170cbc08583f894631174224421f843203fc10a421d843e087432742ed80260bb2517c75f06b928b6122869f0cd207ec0a0828b0d091d9e24881410ece2832515c8190a9928a61a3875309fa08123e3c3b102121f1a513c36b0756289621385fd0a9d288e1b6836b063e0bba3e3c3f90f8e153a510c04503b5287e0b382bd042928760f788a48c17182c2674a0582d60862028c0511409134624684d08ed304241d7876889970eb41eb852d0c6217c431f854707e6132c4cc4a1b800a20060f4880094330a6c4a34a1784e6080a42ec3b310b9285629c81e704ea08f2509c2611045284628d837b87ae0dec257815f1399180e13e896886f712bc28c844706f6180c041863f042e0a544344a0f855e12ec2bb4a0d88b210a23b4c76907e9) (ReplayFast.packedGroup 6 0x18fc294895115d21cf436b845b130a285a166c7230ea608140ff850904e60a1439082cd14b915b60f2839d0a1629ba1aac5f30c4900a62b880450ada1f841cc802700521c5c39183d706aa1b4c54089510f9e19da1aac717155e2be433b8afb0e7900a6013856d03ca00a41eb8355121a0a5c4ec8a810ce2042412586cd0a52116c39081550a122b9a366c2970bdf22fc313435587321c4401381e5155e19c41d78af90e4e14b4131854b0c62158c3d9852908b61c840aa850916220d52014c0270732079401485291232115c22d85ef15021b34526802703ca141458a895d15e21c524aec95d0f9f1f3c3db4b158a0a009c0f2867515e30554573c8330b4208124aecaeb12a21da4368805510b11b3657886cd12ba17b2540c06b15fe02ac0868ae7107117be0f28aaf0bde2be4526ca810e3619bc2968a4c95032c4c29683ad1502283a589c67b0e6e1da40aa8509162301541024ae991c60b2450745ef8e2219c457887250e420ebc2f781cd02aa14243b9868d0402097c13a823f0e4d00a630d86250c7217cc0148ae915e22bac4a887b70d952ba60358a8715fe02ac574810d11c60a5441c40298c4a17cc30e8773155e2bc457c8b0d0e3619bc01488d2961b18942f9861b0c721edc55f867a95f3141413a896910021682578c7110f6e19c2557c1e500d6285c05584e1155d277639186930e6614a430d861d0c721dcc4a88a130da609d439e47e1808a15c40fb856d073a142c0f28073040a05543f089dd0a512b960af8a3093bb15c42b68af08fc31f8438484690e651f86231845b0fc115b60f280450a4e0e3c1c98815042e0bdc431856d07aa0e2419784e70f731d4c002806f040915b614a86f10ada19dc08483af13ba14b4298873d15ca1b4a2b6c56d0c8218fc2f987b30a52118c3dc456d8ada14c457c8ae50d8d2be647186fc90c7079403588628ae30114580869f0dce15c41ea83d70dc2149c047838f0726205436f82f70dba0e24197846309fa00142948af90c3a19a43af88ae8ae32c0402286e70ae2020c047808b16071b844bd89099132186c48c8a9e8ae32c0434f80450dce15c43348b030dc2242436f83991619242637083af00b62422581c38f16061b7a2b8cb01008a1b9c2b886df071e0e64587c6e1161b1b74585c4630bf515c6580869f008a1b9c1a88b030dc20e740138b090c3618e45828295101e084c0b38570961314a448c845708b61ba43728833038a15c6583800500ba15c2582c94710d2238c36286e90dd609e4152887a9607011437385270726205436e84630a52186c30e86390ebe2c0c14a8213042e059c0f88005160a2c1e00d80690ae32bfc2b880aa960701141c982f70ada14c43628b03160b22bc3344b038a4e07b442688a9056a00dc40a8aff15f2231a580c22b0d412bfe010811901552bf611586a492bb18e44ae4afb84c6283a568c10d15a12be6034886295ef2464115887b0d592bd652d863e95e70ebc2cf83f493b3115c294861b0c7211fc4ec83d7121a256c39248399072084a573c1ad0585276622b847f0a52186c31c856d0ade14c44ec4ab98fd614a24fdc22b0cc51fce02e806913f6149c3f94a8584561a8a4aec53112b927ae115869c90c7023c29382191572218c0b189ea918303441fa402983ca091401482cb8a162302014c2450c3618e44a886250be60f5c38d86cb0596098c13083ab0cde1a2c035802915092b9628281e504ea080c10080a5134a04cc2e14abf941e0eb4165c8e305960fd254cc22b0d4d2a4614b86c68153096c33040458a4a01140b589a5010e1d4c292816b134a02a4052808f03ca2b92537c753040929ae29683d7149b042413187c8920709140ff45c38a0a09d44b485a180be273a166c61b0c3a18e43b98ae915ce284c390815192a21b42022c52502d6054434f86ed0dc6011433482cd0ad2175c30d852913720e6445786de8ad31b841eb816b0a4a226431c85690a620ddc54886c4859b05ac292808f071e0e4c10c86df0dba007c1d7805b0dca0d5423485a0808b054437186ed157e1b8402286c50a6215a432085e9120501160a886e30dda2afc37083d702d614940f68a8f042a087c53b8083010e0a5443d85990dd20b3423b804512f6226c44c86e50c36237a166c6e10dc626e42e1852904f20b324dcc6dd05ea11a44dc86e48b871b8437186dd073a11ac5378529059b1bac535861a82a31bd40b5852502a208ac35886630212170c34e8531052e293435383d713ba0ebc352839905ea0b3457086ac949b04240b58525011e0e3c1c988b3043226a435286a3003e00141d786a908d22b0429484750c4a1ab43f2c5f3116d170e0b5852503da2a3c10f808f015221ec35386ad07ae0b3423b882d15e629341fbc61b0a510b3635386a305ea0fdc4dc85f10d521ecc46f415182d6149411586b10fca1a9c1eb82cd02a21f94353816b0a4a0e74013847715e620b42e1861b0a52293434e82970f220b3c0418105043226a405581f1159529360b5852503da2a3c10f808710f6226c57a86ac8fcb05ac0478393116626a435180051582115c23a8529149a1ab20a8c16b0a4a2afc35383d702a20b361cc86a305ea26e435484690a52186c44c863912a21a7447c8a8e82a32afc35383d7048a05ac292839d004e11dc4168af30bda186c29482cd07ea0eac54c884102a2))) (q (q (ReplayFast.packedGroup 6 0x842f881e50052088c02f8087101602b2111c0290342009c17b8349002e17c4111835d0a331cac382872908b62a9c29444cb89be188a1aec0270042006c1ae83d709961c5c5858700899707944838295099600140b1881514ee020c3c886d289970f5c2cf8b0b0f6e0014446866d10aa20521bbc7ed0e650d7600d81e5000a205404180a30d9a1f82111c01b03ca05542848909040106862f881e5005223e40e581a1044611dc3a9882c84470794292816b043e21ec10a88f9113626a40e582230e261c7c394872d11be1d5430e85ff0165088e0f2852502d6087c43d89a905ea170422b89a50106085447c81cb04461e841fb42238e2214a43aa861d01661d7c02a806b06ba19c20e5c0730a1606f61028a530445068601485f111f207940de81cb09da138429382f914a60dec22b847f08fa0ddc002872d0e521cac3a98163100212bc09e89190342188c34785cf108d0dde17c81e514a60dec23f84570de60ddc29484cb0e2d0dde1eb88f90a52186c44c863909961c64002886906ee058c14a8a8a8997186c31c89510c4a17cc44c83d712f61edc04180af00d62c3457c866686f723e418588330ff5072e0de80290be223e40f282bb05f20b9441d837b0e521cb4395845f095e14a430d86230eda18e42e7844712b6057c3678a770396133c248868e86f70be447c86f307ae0dec54b87170e76132c46f437b87ae0794166851906f61c6228cc3d703ca28443a485290c36189444c86390be625ec4a8856d01061b5439f88150b850b360f287350e9212bc48c85190c36057c3d842bb811e204445f41bd805217c447c81e5037a138429382cd0e561c4c382871f0ea6118c10282010a520154035806f048a186c339800511322b6c0b183790e5e020c13a82bb01610b362938727059a0f5c49f87170e121cec2358529099718943d985f309961edc525493f955e1c2c22f85fa911b015403587690cd90b3639187110e061c9448c832d059a189433885f3127d1c9e29384e109da079439383d71372273c39987170e1211a444649cf949a1fb24dcc15508f6081403787808e4f149c27088f903ca1d4c39382050e4201bc23d8a54837b0bdc01485f111f20d240de872b0e0a1c7c23185290c3622641bc8083015e204640a89ce837b00a417b83490be223e40f2883b137206f439383d713a21c5c384873b065a20441d783ad149719dc543873c93a32abc508870a8e4f1c8c22d8726937307940aa8509040a08040378909800a08de0b18a1d083606cc11b813c91f3017c04380ae911b14a430d861d11321d7c4bd83590106295a41dc88d13da017c41d808b10f5223603789ec90ab020c366472783ca1c44294861d0ebe20143b9842d027e0b34338835d0e4e01542828204859b07940358a8714960b323f6c721155e1c1a2f8c6f500522c0434f87ed0a4a05ac56586e107ae15a430d85291372009c44686690be21b7c573808710a922362928a4f14962156045889b10f621523f6c69f00521b9c44682f90dc20f5c58586dd004e24243348ae909c213bc2f886df157e131c372845b0a52186c44c863911f2009c05887ed000a203c14a80f510d22a7a2f8c3af115e175c2b188990be225ec4e883f495d30f5c58586dd05ca1b9422d85290c36187444c875f115e1b7c47c8ae7804e21aa484c3d715ce020c045890906ed2b9e1eb8b0b0dba009c58480b10c360464086863910720a5458248cf8a06233a527ca4b149d223601485270692223417b435587ea0d54294488d8a4e00a4446489b88e2226c4164ae382d6149400f87ad095a1462565c16b0a4a023c4598ad9102a2aec0024ac7804e2afe170847d06152a5e399847d061620ce4198a96955f118c2fd48cf80da233a540c83300090cf623f833c81d3116c0744a6f8f5214a215dc2bb042529765838004949f205456580ae949b116c2fdc3d70bf50b96013847d10660c3418582e5000a1e5c04380b10092202a446c027011e02c43aa8027011e02c410b821309fa059c44683829497021c02e80ae942f08ac354433d867a0c321a4c08f069126a60f2808f008626a42d0495d84e21a5a393c0cb0e4e098c4ae49f9875e0d4a3b5c05500d601cc33486df075e1daa074c0e90a5122fe293808f0692010c05788bf05ed276617084790609257639388d30ce124362828275040122fe00e87968087149c04780af015a010c40548638a0e293a2ffc75f1311167625785fe8ae316742a5402980521bfa2b6c3d7157d0aee07a8ac70585091e12582470cc506f65258734820b06f4583402980521bd2022c84d003600840028037056a203a014c04500521b9c0828083011e022c37083d71605041601480450dce15c42b686e107ae2c3c1cc80270dbe041402a805f00d601bc3348005075e058c0a28357030e1d7c15d410587321b7c01383d7015604144318af30cd1218e0138aaf150115b602286e7071e0e4c36f82f70dba218c23186690a520ebc2f240298ae201140148083011e021c05281e50ada0e6436687e107ae22fc3a9866f040a07fc08487d5048a27e245fc3d703ca25ec44c878d0bda186c31f87b70a5219dc575845b15d22be458947e18e461c443a98671040a07fc1d785050a12091439387210a5a152c3e7c45b0b391b360f28a87059a1b343a981ff04e62b8c36546cd87ae25ec44c878d0c36) (ReplayFast.packedGroup 6 0x85c05584ef0042014c0608036809727ac0f685450aca0b1c0708159042a084c27585f501160294050823b01b206a4309887b03b6165c025841481c315142b282c702b20854109808b014a0284309887b0526165c07080d7082a06a456a415980aa14b40ac805d04562174331415982c60154002806904562b6c331413b818a03e61158648818b0a6414a80f9018a068432586c303ce141413a85390615031607c8297052a1cac0f280c502761ec414a81fd0ea6021c109817702ce176a09dc64d0cbe07d413a8539142a004411d804f0e9d03160f280f902b2065c14b8295018a09c409d82010a0a1b5a138c29503ca0a5c3958565058e09c436b8505040a294c02f800502c6287440784ed0a4e029404580a1027a21ec45e81a903b6012c18a83ed081a1554209427183ca09d411e820509c2142410b821504e21cdc0af816b07360d6c39e870d0a521ea4518423d91520794037805f000a058c50e880f09da029404580a1027a063c43d81db0b2e012c2098a590829066e1bc894b08950316326865f04ea031207cc2990d6e03e414a85b30f221d4c07c85b302b207fc11e806b033516ce07c815905920a5c14a872b058e16cc2ea852502aa04fc31b82730da21b4c41184950bfa239231bc1fd0a8a065c147814502a600140438213109a05dc2edc77f015517560f28217042a021c09987508b670a540f280f90a8a05640cb82970e560b1c2d9828f00d608142708509042e085413886d102be05ac1cd835b092a1b4c3b786c88b670a540f280f902b21cac139823d033608142708509042e0854138867502be05ac1cd835b092a19dc3b7866c83370a540f2806f00be00140b1880f0116028c0c3887b08ae066a11ec29503ca03e429682c90e560ecc2a586310f6608f410284e10a12085c294827106b7022c1cd887b156509c64838021024e02ca11ec52d0766176c2a5419b85920a54002867914ea124c4ce867681f314b40ac82c905320a5c14a864d0c96079c07c82730c8a0ecc2a586310fb6066c09f81550cb2125447289e90cb5066e164852d052e19340ac80f904e619141d9854b0c621f6c2b181e70532192c14a835b00aa08142708509042a19640b584950cb6116c213418d8926267207cc2970c9a079c14c864b032e0b2414a80c5027e055432c8823092a18dc31885b30fb6066c47281890cb608e40b58a40818b079c10081ff09c2138c10b8215047a08ec02680f902c624944b983150189056614b8295031a09c40ac87e10b3e1b5c14386828b3f09d44ae41598532068436186810ed207d441481590e9909c614c864b0c8e1cbc32f418d831a0a5c363852d059209c41398661076626520c6c299052a159416385d50fc2068434089a7029a06342cf47e183ca1e443d8820103fe138403788a500091ec63c8875282771e440f2820103fe1384271806f042a08ec09d80048f23079404387c509c2085a2eac295052e0a64326864b0c8e079c4d3814d09c2138c28481ff042e287442f865912e601442ea89f50c891dae4b8867a8ed3079c48645db80aa176a395c565058e08bc39545d588b611a432d88750ca50f3e1e785d48e7725cc335472f83ca20aa396c5050512212a395c0170ca11ca611586da8bab12942b045a98b52175215dc53904f20aea114c06b04511c9e002806f02ba07fa391c0710fe91c7e27d82048e2f20042e147138f8a17fa384c1eb00be0812382c503068a21ca373c50b14511b8e28581ff0f7a20043a846cf80e6072c1a3820502aa2a8a162c6c10d7a268c35c41f3848a219a0dbc2250d85063627184e909ca06340f98241036e03ec16246cd844a1b6a347c4670922223a339c61d0ce311a429445c5916e171416745ff8ea607fa2f8c8010ada054c2e1c7a50b8515b62b682008bb301bc3d245c38e9a080a2e0c5051395167e2d081fe8adb2a0c3d245698a0a09d40f3880111a2294c3a6451987ae29821c0c01500090dde34b824d0d050d7625787b08693175c1a9428b851624ea185c8d10476080402f806f0e9d0b96037895e859b02341c042bb938a157200bc6db044a005a111c7fb002a0c2a00bc0170d6d003e00782ee83eb079c46840bd83ea02f20d0c299052e1aca0bfc5050fcd02f61a580bc81ab288c00a836c808b1d5410a4017802e1bfa014c1e5008a23e40e54017802e1b8c2f881e50052035429289a902d615a4370821f0c360f5c57186e511be2a7a06ac0170dc600a437380d5004e1b7417b8aaf0dc2149c1a440d5802e1b8c2f881e5005223e406a84e114a600140b18145030e081422b876a81ab00a42f888f9002e1b9c37181e505760be437083d716161b7441d82e5059a284437440178be2079401481a10036008402280170a4a05ac4d28a77010e264c0024045804e006c039850b040a05140aa87af1445005e0d080210be20794014822309c213bc00b805f010e014c056820301e2035409740178a4e1384013801b002e011428c837703ca05fc5268717000a1c240a2880108d2081412289dd00d620ac2ec417f8e461c443a9845b040a14a402a806b0c3a28bc33840458a4e13842768027003607940aa8a55137208140bf805500d6028c109829506ba1cac396804512321b3c30d863912890d761ae83d7127e1c5c3b4867686bb1c8c38887030e4a19c448c8109075e1f9431242238342)) (q (ReplayFast.packedGroup 6 0x9c00d8a22894f142c03c83cd05120dac27e8202889701bc0ae8204884b1b1c298896e881b1494502404f83ce2854282820104062004008804f0009102630e84038ebe015c1ac43e795ba1e0205ec093017902de28780b686eb0dd434143cf8b8201ac0f585fe870f140428286a886f715a434d418988e206221bac45708be119436981890da10d76164861a86b7109c35440c584c203121a7c50b0d9d0a5e2928296867b148456442238a66088a185c31b063a157a183c51f07cd06ce0f781b2818b098c06243038a2e0d72164c5170b390b0e28d878e852f11c447e429382ae2822138c52515ad053e28d814e812307c4048425d8a360dd2129c399098d08f6012833c846f146c51842358a0e1f32114c5030f95088e2818842824b049450f42098a42213a0fec27f14f106f613d898c801f0c8c007419b8e5a07d20c4c417094d05de28083ce82b327a437c413b829a1a1a062c2c7049a094c33380c506ed04d6293820881f319ec031876a816f08bc0044091812202dc02940e18a461e4a004c009019b089435b40a5844a1ae2051c2250d790026580865100121cac2b28351058e079405180a5026a1be4292816b042a086410f808701ae097425681bb0efe0b0c01b802110f6226c2628a73062a0d3c1f684ff0a0a165c066870d0e0e1c2c559852d091e1efa066c39b11dd02960f2872b0aca0d4416382fb014a142409a81551172294c17a8205048a0154035805f148619dc0028adb02c608dc20d813d0e7a29540c480f908ae1b4c29485310c36189c30e85bd0b8e1d7c11a82cf019a0d5a052c2fb03ca1cac2b28351058e04d417a80a50df214940b582150432087c04380d704ba11440dd845708ea0b0c29484c514e6187418a875f100a0d3c27f85050e6e1cfc216842706b204fc24880550b3e07fa052c2fb0e5604d417a81e50a5a0294292816b0432021c06b825d08a212b422b8af50ad5035e272841f0f710296296873308d214a4052861d0cee1dcc50980c50d2502961d9878b0149028e0f2865100121cac1a8844301ae028c0708509026a055452982f9040a017c0ac80f902ee1b24298813a82ef0e6c013847d06f504ee0a1813a82b31c3400281630fa5050e49e8923123103e628482750ed21f143ce40e18e560794163813501c214c407c850514a6050c1cd802711f21d4c3b486c68287141436482750e2d03e629884430aca04d417c81e50e6e1c3436b845b0736009c29488f901f2186c30e873f0eda18e43af84af070e15bc0af83d5028602cc0938a7709c206f20a1c39b004e03e42cb88f906a20154037835706f600141d5814502860c0c3aa823c81c3110c39582f90dde0e6c01380f90e9214a430d8639127a1bea051c0d703ca194439584630a5218743af813501c2055428480a2826b07941c88527011e010c40a85a081c3118c294861b0eda22640f286f306f2020c09a84630a521874402875f01c104d62708505134a2b9439b40e1814604fc2ef86f681af0794328800901ae038409a81550a12294c102805f0276009c23e8a80827710943eb8784826b14b422181e50e5604ec05281590736009c47c8177026a03e20bbc7350cf21d4c509806b0d2a07fa0acc7070cda284c06286888277110c0f286310f6614a422b845b0e921c1c19c839b004e0c3447c813585f2149c0478811008503e623f87e281c3002432880d70a5a07941a882fb01c205542848a53040a01ac02f84630a5218743b980a50cf2001420d89b881c3110c17d82f70a5a1944004872b08c614a430d861d0c4a226431c88050ee6174447180a507aa0384335811d00d603e41bc8083156a02aa07cc7210bbe284c09f82290d1903861c8891c81af14b449e863f0f6623da062c14d045102961318782814726241024009853203140258009018a03e4115829713d60a540f688a9026a085429282f90426022c043808309d6138454c872b0d561abc05180a50d460e6c0138af70166186c30e8623113220142e7897b0ace035c09f80e10656102420183390ab2134435640e1861a11f42ef86a881af009c109808b01c2061c33f887b08ae11f435684cf09221aa2052c4630a52227c30d40a381060d4439580550142029405180d7030e21ec22b86ad0a5212bc30d861d0c4622643af85cf12f60d5c26983d50756260a09ac295052e27ac4548a990e56057c0b1816b02ce0be409a822b0275053e22e85ac82771aac06c86a2826b1dfc1cd802713e202cc0588037009a0cec183800481b32c2c231856701831eac2944009818a0a64004804b84561a6a004c545052e03144f582c9052a1cac1a882c7027607b4454804b027e030410a821309d6149404382f901ae00240028143028e04d406c823b0736009c149811d0165002609f8009029e055c06c839b0446115c23f819a81b308ac355867f0d461aa441184950bfa292206bc0110102001409a80d68183012c062813b052e27ac14a88a915320b24395815f02d6059c0bb877f02b20362025c0c502760a5c4f5829511522a64164872b009607f40af816302d6059c3bf80c1000a006c06cc0ab0166020c1cd822b01b107f64f581ed042a084c2768525010e022c07081fd0036008400289ff006d07f60c3887b08ae066e11586ab0cfe063435640e18426022c30940d98d561a8c58584630ace066a060c1ed010e) (q (ReplayFast.packedGroup 6 0xbcc22840178a1a005c17f47f585c20e643fa45dd89c21772408c49504aa14bc1d98a2a8ff707a40a282048eaf137445d457f82ca15fa38bc52f0e2e1d5c48b47f388fa22823f6c38f069d0c260f683088fcf255401b42358a0e0b844d0823506dd1f961d98a328fc70d8c102438585e60e12225c1e508951f8625b85748bdf17bc294448b8a6a1074259848a87ef0b241fb47d791e6241a218c39908611f362528147130d15ae2b582f713ed1f2e13c872a8f7313244b385330a3a1ee23dfc083113d1ee625b84750aee15d45678103057206b447882c08f63140451c47ad85a6201c3b5c08b042505be0b7876b11f608523d5c0730e591be61a1852309fd0dfe1c6837e81c709d407142c988c60b2224bc4bb055e15ea233c467091e125a221c44311d106d622181b48afb15f437c457f8afe1be23d4c443129d0c06221830087cb110c1f2448989121be2070c0e10df1035e06b86f8881b103437c479994861be20c4c1890df11e5657086f88f27226c37c427184e21be23c8c443156d1e3e3d686f8803f007c37c478595b21be23c1cac10df10a5e14b86f888a7114c37c41af888606ba3bfc9350df11dc643e86f88edf20d437c476b93221be225cc4b90df105c60b886f882d305a437c416582ca1be20b7c16f0df10bce17986f88983130437c44bd897a1be2259c4b30df1107e20f86f882d705ac37c451d8a3a1be2291c5230df111d623a86f888e311c437c447788ee1be2292c5250df111be23786f888e711cc37c44c38886130a0b9c44302e5115622a86f8889f113c37c445188a21be2226c44d0df11d1e22187468e93110c3a444b7896e1be220ec41d0df1105e20b86f885f3110c17c42f788860bda236c46d0df1125e1d688128547125c26d426f84de0b6c0e982a28ecb14bc38b4761924a29023a8c027011e1ccc40487788e9f0a840f6823a83f31434294861d0ee620143af83ad091e231421481f90a9d029e3bc80a710111d361cc8ac68e7b023c3f9473387262372396c343071e0daa395c5030f291c8e2c088268e2f095454443e783fe080427d83e68da722d442846cf8f7a142c3b881490d571e640ff419f83ce073a0c9c19f0352064a34aca3b05b51a4e24a84268d1b021c0f88aff06791a260b18a408d0708bc00446818fb226d233bc06d1285180e2c7855a8bbf07a40a2877c8b771d5c2a7459b87960b74501457f804e11dc0c3457d882e229a2b5c027071e149c047886a81fb0e9c07e44878a1a25821c2c34b01120e12219c50b05d6057438f85ea87f30fe453340978142013404b44318ad611f444088028847143428986a688431d9421843a58e0a0c5a1bbc4fd11ae086202bc3b30a8e18d402b876084e709cc33443618686289a1afc49304d2153a184c5210bbd0afe184832b11b1052e30f8528826f079442c41338b7610fa090c9650451044618883150951038e29c855c81ab28dc370409d876215c2028c4950851010604e80ae802b2bfc01b400f80f2142c06a800f0dce0dba007c52103ca01e4285820501aa003c0a5843307020d1c1b0400f80f2079428582050a42035400780150702254c08886e701220dac01b838d073205d410c80510081005616e852103ca01e42858205000604dc0998121057e23c410c834306be2b0c04c400f80f207942858205002a080c13980d5001e0bbc188811101c50d861b78611159a13fa11ec3770dd61a1412a86c481ab035403c86e681b714a43ab80da81ab0f2c1dd852103ca035430883168273142c098c1e514a1035628581e50a420eec1e580d502620c5a06ac50b00f2079409c80d50409036e2a5854f0a5e277a06ac50b00f20db42be80db07960eec1e183cd0a42180c0f2812101aa00542118005062e1f744a9853b012600dc27f82f9074a08f424341398a1601e40f2852107760f2c1b083170a7613fc21082050ea615f406d83c30a42180c0f280790a1602443ee857f01260e9409c457d83ca18a2243c59b090e15d209cc3bb078615f2090c121027115fe15f81e500f2142c1a3836f06da15fc33b80930fba036c40d467780f2142c4b481e5078601e406d87dd010e0e7a2bfc0790a160d1c1b783cb07760c5c29081e50a7613fc24383c3079a0db4301838d07d215d443d859a8afb15fc2bc83cd079615f42cd466181e60262211c091000904c629d89c8822301e430181e50a16254c1028ad102221b9c0a98145000a02440238130874b0fa41d283150845038e29081e501c6228c0ba82188cb7244c48c4137826604dc10a4609824e1de400b44b18c1212c231bc1f112550f9637784610df102ee1f280ba8c471cbc34142598e5e1982054c259015219fa12cc25f04b2198a1c3c387130a1aba2ffc05713f90c061c4830105ed17f60a088b083bf077c0f086b281eb03d416045df856e08522edc49f08f2136a244c82f094a279a211c42309fd06d624481b5098517560f281588a7f14fc37f45c184e619aa24ec49d0ab509062a0824086ef0ddc130885a8b7b271c21c45b380361e5a2d6c5050f8a20042d6806b0bfd16b633387510ed10026378850f001110be24a8823028210ba2d2c1e514f5158629c82750ac1167e2d285ec84831214120459d850e24ea01ec03d01c5165e0f382730c5115be20c8a2c8ad70b8423e88170e4626822aac0711551134600780e2898f) (ReplayFast.packedGroup 6 0x18f43b988d310ca0a0424a86748007000c32a86df0b8617c433287e10d1609141fc8714909f1454112822706e6210c425c6410bd22bb2421ca1914ce20cc21f88430caa199436f484380e601ec00281fd0c9d10fe0fa86c50ea610fa419c6eb0ea6225436b483186e61454577403b80760fca40bc1eb1561200e00b85988ae311a42b847eb838a1faa400c47d102d1fde29388f31202247a355c4950a9d11fe28587bd100206ae3a986aa82e706ac0b9430f88fe0ce418747338e66023c304880a8853213c21447eb8166182401b455183ca05ac56f444b8a0a1542048c1550a12000400d844b030e07140b9405d810e017457f8091006d1f8628488428f27140c1e085588e4f0a5c043879289b7142420b847102aa10f400580130cae02cc4f781ab111510de3ff85090f8a1c9a18cc4370632136a1aac46306a91f7e1ed84408eb3071c168884a8cef045c1ef841284ab09543ac4541881e0c6c209435587aa0f74084835484730f142ac419387ae19da018c1e705b6201c01880f109c6150411c88951002064a3e9c2db022e201a3bac2f50899170e13d82e50b8504ae08b812b006d1cb600889808ccb1c6c3ea827f0be1195e20b81550a1211c43e9889c8b6f144c338449d8a1209fc008849c858b149416245a3876e0f1418b43eb874e0faa1dac345076a150a295c2e1153621e416f44b384fa206a151c4b30545110628e87e086ff0f54291834306fd10fe13f81fe860311042ad42df877e0ed418b42a98e5a1e1c020421987b60c5a02cc22105521ad2008c0590db616ac008868283bf0cdc20a405990be212402c893909e614040ef82df147d077e0ea86a10506091421f813f002216ac29c821903be088435c41df83be11ac37d41df83be143c29482210c4e19942d142198b56143c21f8157028e00141418245027e004429c82190e161c6436a867903c2016c0fd85b70c3a249c154c79902d622cc17a42198b5614cc29a852b09d613dc10c8295055213140a182c582d61e3a10cc50f02b218dc10b845f0106021c294822d0c36227c32b405990be004402c86a5045a088442e865480b316ac28780590432115c238847d08f614a4418861a843324e441985ab0a1e13cc4f2831f05be157c351858f0d5a05e623587f680b324e42d5850f09e6016411685290442115c4f2831f05be157c42d801708d6118c32e82710d81016649c88330b5610fc0ab8147000a004429584eb09ea13dc279861b0c721fac02a805900b605e44f28323063e1f7c40181c30eea19120bcc47108fa11ec0bc821904421b0210cc95704420f54162864b01120c020bcc47102f2086410a8087052a050c32e48338b2220ca42fc155087d154613f8974887f154421f86a090631a8c16486ac8fef0cb44a08528887f14dc29a843f062d1f7e02a82211216199414188ac887f24c43fb850109e6129421f822d04420b7c42d85ab100620c42be865d0fbe246242ec8030d75216e35c86531007074c3ebc4eb09ee1f5a332c66500b61aea3fbc0110b561a0c27988310b56143c29b85350a020c5c37484a5115610e42be86dd08ae0fda3efc2c90c351f3635282210d75154627b85010aa208123b1c29b0285154627b8501040209fc2a884f31092129421f8013063e07dc00885ab0a7214ac27585450d061b14418857d0dd2050c14a829b0d6a28744a48a628bd71a0c36d4133948a1922008c5350a6e220c279801110b501f6065807c802314d429b888309e614040998157028e05e40aa80110fee1f32008c5350ec614d429b888309d613d427b850106de00440028649009a086451a4011845a14d429b888309e624e42f58157028e05e400880cb0a6a14dc44184eb09ea13dc28081f70fee0dbc3e6807d009a088410c864a8f9b14d429b888309ea14043ef836e8023140429a8537110613d43b1836f09e6200c42484a50f9a17ac008800500c208b4322485b8fa22792401c5010a6a14dc44184f50ec60dbc27989bf00ca01dc4014859845e194242ac52f0139213e2a7813f1205036e1d680da909b0cec095841290970f842bd484783ca073c16881589087055438444cb899614a241dc337077e102a41ac33f10790dfe179837e8093103c024840a90670f142af482f82a62a0a416c1d910530f042ae46f5873604a420a40d98a2e036233bc517161510be132842e8bfb046c33b45db892217f21c2c39307090cd619a85da818b151406241d9872a076224bc589092d182601986088aab0e642aa459587822a8200bc58f002d0fbe1f78594873b0fbc1ce412f87de04ba1e8c3ef07a10e7e1f7839e8b330fbc2cc43eb87de0faa1f4c3ef07d1104e20986f4881f103c37a440b88161bd220ac4150de9049e09386f4825704ac37a4115822a1bd208bc1170de90f661ec86f4876f0edc37a4405880a1bd21dac3b50de904a609486f487170e2c37a4407880e1bd21c8c3910de90e6e1cd86f48803100437a433f867e1bd219dc33b0de90ce619c86f487ff0ffc37a43fd87fa1bd21efc3df0de90f861f086f487b70f6c37a43dd87ba1bd219bc3370de90efe1df86f4878b0f1437a45878b0e1bd21e1c3c30de9047608e86f4878f0f1c37a43fb87f61bd21cbc3970de90f061e086f48b1b163437a45838b061bd22c5c58b0de9048e09186f4872b0e5437a40178b02163400b44518a46))))) (q (q (q (ReplayFast.packedGroup 6 0x59c47540d981a2058c0fa817b138202aa068c07103ea1a5440382d10ed5029e03881f50d2a0214138880705a2022c407821302be05ec05589c108be146c294861b0c3a1d7c18185a111921c740fd86b0810b036c0e9833c80e323b403887ad02ce1de40bd80b080e301c42c883970736164c05380db04e2201c0e987ad05a6022c483817d02f602ac06c84ed09c2015404280c395ba2952042c2710a221d2455c4071814e036c038880703a61eb404587f702c605ec05589c1073901c60ea8399004e0b5c05380db100e070c0e987ad05a6022c3eb833d120e057c0b180ab09c20fbc2258055011609c428882c703ba117c3a487470e8201c438c8085018603441ac821b8a62078430b85d683bb0fbc28885290c3618743af821b03ba2c1c463421b92c61c7446481fb915e19f20eec3030e3219e445786ac8393117c1ae891882871c2c3838a070e1d044e1d083e881b329ec42b821307de057c1cb871d0e361c0438c87110a5a03640a140db8b6607bc0f681f103ca13dc27884e903ba13ec13888070436044c155808b02be05f44f880ab058a2a5421e85111192270402a81c3100e07240ea80810026036c356869d0d5219fc352866308b20afc40885850d5d036e0e188070392075416380db0daa1fbc38c86790e6a093c0a0874903f620442da873f0eda161440640db860e1b443488715049e117c15f858b0b0a036c39b42bf88be0afa183c30706921b1a183c4590d160d5c15fc3070af215dc17c83e1095a0afc1ce43578b1616140fc8696858b201c08985b3011602ac02a84f1043605f40e481d503da079427481dd09f609c43cb8013087a0d5c28b82c486af1d0435886d90e721a641a4c24f0ecd0b160f284f10436057c0e481d504e20b1435686a90cfe12bc22c8a070922182a162c4f10436057c0e481d503da077416382c50daa1fbc39a8531049e050431d81fa858b1bdc13884af088e18044028a0d0d0d0a5e29485f910a1025602d86d2803f1e6439382c5052e007c0ac82f5004206ec04a423588fa08d219dc127022a00da198c4ef02c60dda15cc22f06a200242d5429f832e0a3214ec50310510a6606e812c850315d42bc88f1057206ec07a4277824e0cec209408588ae14043e88085087210ec231841910fe1c2a119c41f02ca1142107c395041b0ce420a419d86220cdc2e98410833714e42ca85030ab9013e1cb83c10f0d00ee1cd891a80630884001c04f00060a6c14c83d70aca1454018820d041e25ec2f1803b0a5a09da01dc6eb0dae067433d40318d42013c001829b05320a542b2803b05021bac36b826b033600c201dc003041e0834119804f053a0a7c14d82990a2a00ec37586d70e3609ac23f403b87ae167c1d8852d07ae00ec1f986170a5a186c31585290a8e13341984281876214b41eb8a0f1416175c2f688c084e71d4c4c7423384e60754119427380060a6436d42338df6145423585291062186a100c20104d609ca100c99f0d8907d60e18778833b24840cdc1d507dd033e03d868080e31ab44be8602809f14542fd804f027e089c001829b053202d4282828103fe1da410085d90c99013e113800305360a6414a83d70a2a088410787a10b62175c2f680b50502033c0278070819f0a04067804f01a31b140ea86d4819f066c1d783f507e60d5c06884cd00aa033c0ce81f506e9061e0ab87f2807700ec1fa4085882e10e2038c69d0d96193414080730f7a10fa020c58f0939000e038837300820be41138221044a14540c3852d0a6208cc294861b0c720214298852d0faa210c00187bd0502078c375428184ea09fc362423388c6116c119838708be116c140874903aa1b92140c15505021da444a86ea850324dc326874d0dbe075438c42338d4a1924351874d0d5101c6110823305021abc2968070850301041eb8515050214a430d889904b90a061198041044e0884112845b00e214b4375838703c508ce0428515044a089c36d83731062175c425827f143227e40cd408580820884112869f0466186c31c8869010908ce48c808583aa1ab2020c22100821a82038c8530c8217a44d840418a2a0dcc5778515044a089c03886db06e6010404281e38a5a14c432f86d7106609ac3e240418bae0894113804100e21b6c13f81870a62066c1d7835700aa080c0f5843e833716b4322819b0c99061e28a8518810b212c4294071808208942828071010a1baa038c071139a186a042c52d075a282c1a440718a0a08842b281d513621e3431f8a6714d2237c1c3404180e2010428586f0808301c41138221044a0f5c28a820b0d4a192434f85030a0e1abc35488e30c7e1ecc33888df0d461ab402084b900c21de40a64071810a02d2020c37308ee009c1cc804100e200140b2841f0392061c0ea84310cfe04fc35686a911be1244232861b0eae26ea0a6c027073202ca05ac2210d41021642781eb044e089400187bd00ce09141028155029a021432786590c8e09fc1fc865e810b07ac0338205029a05543de8245068e1454112856505021b9434283f90dd609d4362853103c62864321863f0b7e1ecc11988df0ce202d437480850db90a060f58067040a05543de8245068e145411083d70aca12cc135827f05021cdc36b853103c62864321863f0b7e1ecc11988df0ce202d439f870d010b014c0138399010a1faa140c24511c6) (ReplayFast.packedGroup 6 0x2cc2778044817f223c1cb40bb8a060f3417d86e9002e06a4082822105fe1ad440e800705ea02f43ca81930dda16ac391897f068a02ec43d40bd80da140c1e680bd023a0e5c02780fd09a2276a01fc0110e560f343ec817700f2033c127803f110610d405f87a30ef9081e103824a84a318942e883e4849f0f343ec8aac8493140c1e68321064e18141b485fd049109360a0842a849701e41b785c9068e1d4c3be419b94da163439583cd00f2066c2548317068a23fc0ff419b86420c9c1b4840701d504d60658591024604d40cd84f50a6a14dc18b83cd0abe140c1858605064e104403280fd01cd09261a1839e8463140c118424789e610742ad8325095107d60fa826e8467141413f856c84631644416421f8a160b8c03d836c843708443e8421386860e2c1b54211872a0ed2104c0730299081e03c850b0bbe07fc259838083bb13a44db41a9802e1cb20c7c7571125058628483e68087079c1034033873600cc021414381e600da09ac5910539049e2c4849702561042082c017057503e62228449034e058201ec503009e0e5c1e08583053a0a3403688cf017a047427e80fd016600f419e40e988ee08ca06dc41b1001031e0818112817b04741cb83c3081d02a627e84ef068e0d0c3308216811f2a74555836a80bf29042fa405d907e1d92029c00706e60cf401083090a421c9c4968791117a184419885e709be1182021c037158a049c46b80b0802b0ea418b4007813e1bcc047852700a6001c1c9838f00860bdc0b589a5001208ac35886f3011e149c003839300860bdc0b589a5102a22cc002878308ea0054029805d052a02a41c7822b0d5a1a8c35282bd160e198c08483af0b89010e06386f300ba07c445981670086017c0a18007071e014c11586f1017a198a063c6f3011e149c40a80050de6023c06d8b07018d036e3798007071e0174029809f057a002437f40c78de6001c1c786f100a602f44fd86f3011e014c00a8007071e1a0c33e82090cce0e4c33680a903ca04c40c7840d0cea19ec28883ad0a5e15c205ec6f3000e0e4c05e86ee818b079420640bd81520ebc029822b0de6001c1c78683011e149c05e838900ba031c3588573018a05ac22a84fb0269031e0f2840d0dfe03162888354817b1bcc003838f09fa139c1a58527011e20540028a53026a059c583816b072602a4029851101b614a430e875f04561a944fc8662800f001c3aa805c800f0174379808f0162001c01380210f2e04d40b3816b018a00da054c05d0de6149c047839101521e5c09a816702d602f4405803701b2031608182f7123902f60108127016102a6379839100ba023c55d405d8de6149c0478a7b09fa01741c887970706001c1ef812710710176379808f0f0a084c0af805d0a2203a202ec05d0de629ec27484fb0b4a014c3cb8187142d017602986f3011e1e1428885a50ad6084c0b38a7b0a4e18dc40a82f701b614a4108862507aa17cc57e8a5d0f6e27ea029c0710db5010e0218391011e0d2c02e8053065e03ec1d383eb0412031a00ac527011e20540388245002a02a42f885050dd616844c681ff0d0a08f43a98269017a19a2054c0150a4e023c038869f0a1a02a436281ed115208241598a8f056a05ac01b856b0042182436f87330156015406d8ab881530054293808f102a01c4118824f04a204143424015848a149c0478815002a08c4125824d049202a41238105108102a605483cf04b102a634b80f913190056122808f013e005405481e50596002437f82090c46031436b40a98a4e023c40a80a90d3a210455e81058286041400240a98a4e023c04f8209151e05ac2b580a904b6002435840a98a4e023c547816b0ad622a415a82b3006e008410488150152143430480ab0e7a19bc05b867c8153198c4648afe802b0914293808f102a065c12f82610352210405482b3054a232400a41a9811e027c0f282cb0b5a218400486d7056e1d0a0c7c50514a505ee2858a7c82eb246430f868e829f02cc473816303de0acc0c784ed09c213bc09e8147098d050e0f881350696059c02e413180de142409840db80e2115c22f846308b61c2c36e870701a2036c00280911509036e231845b0e0e01c436e87e1150903460f78163028e24b40d4887b039a022c10f821309c20ad42b7819481831fa4457407180e20302061c2ad0dfd01c60ba80708183201c155876a814f14444028824810b07841a4407183aa03440af82710a22021405380710ea203043854071810a09c428881d500e203440af87250183117c06040a7810a09c428881d500e203440af8463014e030439240a784e202140ea81f503ba05ec0558055016203440b1815f0ad60e4437888c908c6144429480c10c3a28bc33c4085810a1bfa038c1f503ba05ec05580b101a201c434a808501b609c405380d9072e0b4406140c1895e0302061c51b00aa057c10b81d502fa030c10d81430e0e1ce422f83f68287086c37884590a36053c537814284371c2c38c814f0e69030e27084ed018505ee0bd80d081b3009c1cd80b0814f09c428d81dd01a2058c03881f50d2a091404280a701b2009c05880ab073207543a08719141e1cfc464844b04de19e435686d5043622ba0fdc5291246251a06cc37303ba07d406c81fb11e600841ce80b083f7077406881f503a620e40bd839d13e1036606c81dd81a2)) (q (ReplayFast.packedGroup 6 0x6622e804f0b9600e400c82fc84830d9400982f0847b064c37d423783ca1e94037864a832f1ad4117864a805f065c0174111832e0442001c197000508c60cb824684531b3c343422385ca1a1a0a4c1490d0d086e0cb823c841f0a2c343418983121a1a103c72f0d0d07de309868683c3065c41b41bd837a1a1a0adc15b0d0d076e4158686839b065c51041c191861a1a0dfc1bf0d0d06ce0cb88bc8347068c34341b183821a1a0d6c197095506960d286868353065c254402b832e00aa0d3c19703b506560cb81948337065c1474199832e0a420c9c1cd0d0d0646142868682ff09ec3434177900a244421441758682104a0b5c1550f4d058e1c8840e82bf13643ba415d8376130a06bc4fb01ad053e0aa81e704090536209840f06360d0209ac0070d6902c60398212809b02c402680b2824b141c27c82530fe9048619c839b0b1a0f04039820f08161c1408a83ec821701cc3ce8370820f0a1c343410588ca0a5a07ec49f063103e6239877e81df142c37c40ed82ba11bc45040eb872a150a073c59d0d0d0396196848f0f8d02a619c80a881b70ce437a40d38a5a041c1eb87c8819f124c26740c98a1e1f3c41140bf88d6245c30f888e81770ce42c3840a81530cec2094053875a151a027c51b11321db44cd825c807f06b42bb402f874606440d8844e802f1444234803f005e179c26f8225045e005a01fc00f08d2181c3b685d10c360bf401c8919045e006619985a9003100be2888469005e132c01c402f846e11a41128511088a069c07c85af06f200bc076825c807b21243c9400f88d21444294861d100a003c213401781f200642d385ae801f1254246851108d214a431285d10c3a201431385c702ea1bec37e842d05fa05040cc86a10a0a003c1d583f10e4615841678a910dfd003e28884690a521874402842d02821a8409f84950dfa12343af800f06a619ac378828900f20f340bf400f8a2211a429486250be6042c30d876d0c4e171c0ba810904be0fd42228a31034e0b3c07785670961000e34380030de2003c13c828905061a7c36e86c5007a0e5401f80170e621ba402986e50922013c24385f680a70f340298a92807f00f40ec82830f2600fc10d86e4807f00f414182890d3e00fc17f811d007500fe14182890d3e050401e81d90f26123413c86c503c20f34065805501ba25b410785b908421ba201ec03d05060a2434f8503079a00fc05f855901521b94170888681530a0c28183cd05121a7c01f88cd0dc200f405f85590152237c17f86e90732009c4f640a9891a0a0c144869f0a060f3430e880505fe0e643fe804f12fd00f614182890d3e200c470828305121a7c01f828305121a7c1e682ff073215543cb8ac30679003e00186ef0de2003c01e884914d900f6378803d04620e54253869f007e08b4327811d029900fe03682fe807b1b6c01e800f0de20f34343858f007e02a405d80bf0e5612a437d83cd017e1cac2428483091a163c11180c909fa140c1e688cd0846088c06780d30e721afc39083d70bc208b448c865907322b0c3b840d388ca14a430e8805009d033e21189630d521a9c23285fa819302fc28188cd06de0b8c35b874f0f2e13fc292874912321874064880506b5032630d861d0c72201402787390da21c842578531133102fe28184f50a6a14dc552836e817702a435b88490d0e163c37d806500ee01b439584a909021214002874f026607bc02a822d0cb219340b1808508a614944a640a985c2093c029c9d3008b051c06d403f816a00f63788503079a081c378850300f200fc00788490dca1cac246803d12d21ad201ec503079a01e446686e10062048423288df0c3a177c125880505c610ac002813f03d61df2007c6f10b360b7401e864f008a014c0078059844e1ad2029c59b0c9e0c4c0ec819b00a5003e0078053845a1a7a007c503079a01e4007836f0b3213d44f1404f88ca0932022c50314ca1b842cd82dd079a08a4536882d0062013c35b403d85ba166c2818a65079a014c01e8845009e00b201ec3cd00a60c4c01e80450059014e03c85c90c5101161888503079a013c3958327008a0b5415580eb01ce0194064404f89ee13d4275836f129a058c4e94045809e274c0f78044809f0dbc05480ea808b0b6434480e6807b14e42cb802d112e1d3c0f682a10ec100b648586a08007000c378400b8a6a1ec2001c00b050604d4001850d05f600b44858a3d0b1e08b40bc865c805b0a0c28183cd103a17f408d806d00e2039431781250156006c016832304920dbc27a872a80070a0c09a82230a060f3410386b1148a1924038881d0d36000c353400b8a06002c34f8289103609ca005c503079a143405d800b05fe207403689db0dc20dbc2e4839709de11ac11086b50a52186c44c803d0dda0cf446b8afe807b226416480d302d6275a005c68700160bfc032850305f6207402786e1044202fc02c86b513461a34376400b8d0e002c00282ff05f6207417a86e100da07dc343804504421ad43cb80bf00220b9c20d81470f32014c08e8397007a053c1d282790f9602e41204053828e268c02986ec807b0e5c01e88cf09de06ca05fc50d0dca176c4028672808b058c470400b85d61b9424885db0bee1f6c3b6860f0016057c17f881d0dc208dc0b588e080170bac3728469001601dc17f8503079a02fc46782a903ba) (ReplayFast.packedGroup 6 0x21ea152c10310f50a2e073812105160c5a151c5bb0a51029e22d80a711c90a6e0bb882484f30674061826a824306bc0d18316805f00bc090419b8f8a07f40024077872e01b413c836a80cb019403b800480d312b4123401d803a01a4059405d853601720aec27702ba09aa04bc097062d032e065819a825f032c097429f81960f420ccc0cb033101fe065807e8103032c0404191832219aa14cc3c70cd50436086866a821f043c33540df81be19aa034c0690cd501de03b866a80eb01d4335411f823e19aa08cc1190cd5046e08d866a84db09b43354283850619aa13ec27d0cd50196032866a80c7018c335406b80d619aa144c3cb0cd502e605c866a850f15941f742818aca131213bc5750dfd09ae2bc86fe849715dc37f42478af61bfa118c3e10dfd08762c586fe843312f437f4217897e1bfa109c2b10dfd083e15786fe83f70af437f41ef87c61bfa0f1c4c10dfd077e15386fe83b312dc37f41c78b121bfa0d9c5810dfd06c628e86fe835f14f437f41a38a761bfa0cfc51f0dfd067629086fe82ef1dcc0bb416f83de05ba0c9c509048d05f616381e282e309a43f240d78a46035a0b1c51303f5053e272823081530e6c054409188f602420a1c501091104f6284814e81db105c07640d188f6034209cc39b04ed04de23682a280f701ec21940f1876e03c2096c26b033d049e28587aa824b01ec09c41218932122a080c509026d03ee293863681f31384278820480c3049403040f787b61bfa079c5830dfd03c62c885371109035e1c280d701f1039e2c386fe81bb0f7437f40d38ff6001205ec4f7119502c60a981fe814301cc1cb87a6813714244978204812f0ef4335408f877619aa02cc507077e222201ec6bd0d7200141a1821e80330f640b1400383aa000a00aca450ca1000e001800d8e521a82001c003001308bc36d40038a0a163400183b70e5a00543288009068a0e5c058812101a5002600a8008800716340ea800310e203741e08503007a1e4c2af833709e613d429c8059008e026c047809701420034144821c801b011c2af83130032140c09680f1001a0dbc3ee82e9000a02f4073821c817b0a7c0d981450057059409e400d86c60ca40d1800d00550286205861901ee0a62047c05903aa21c42c680dd0f2614e41e0855f011e02841cb80bd067618640d88073053d026e02c80470eaa21c406e83c10b1a00f446a80190006085410b81710285016600a81d510e2163406e83c1007a235419b8019082a10441cb838b07da19440ce8101042e08bc02c409781e6025c109809a81bb075407d4003800602862c681d5002a1bfc39683c10bd5000e00184990b1a07540934003800607542c68317094203ec047c1d90f25000e00a81d50b1a0bdc0e383170b46128446a855f04321bc4281879309ea05f404780d3072e1944050820f045e000a050c58d03aa071c18b85a30942157c10c86f10f2605f429c829f0325023e1c582130f86077c06e80a1011d05f60ea8015038e0c5c250858d04321bc43c9853909e6140c19b81af0b460064125818302fa06cc102813d0f3508660ea8015050d071e2c68499024f0c4c01e80fb802a17ac37f40bb86760e4456940498cee071a01fc27f0d41006627484f70ab1005615280190942086401f80150b1a049c41a82ac8033005400c803f024e0f840e3403f854a168a00cc2a50b46005419f883d0a66163439182ad09c20f843f340158a66163400a804900320f1446a81df0e4600fc282833b01f500fe25d803e8093128400cc015054a14cc2c680bb062e0f6c1db86ef0816103c024801881770a9410c85a30175006619582b705010056152801507b621bc00a83fb0e46141400c80fb8ca208bc17f869e80331ee400a83fb0e4614141ee801915321b8200cc58d0a6600541fd87231302151400c86e504560e1a00cc58d0a6600541cd809f07f61c8c28284c900322a1436e401989c2006200ac2a50a661634154832b066e0cfc19c84010dde0ab415b857509ae12ec391803709ce03ec00a42b78b1a14cc4c0844109c2209c24686f708ba1732156c5330af215ec27084d7104d0aa62c682a5055a14cc154858d0af215ec15b84bb0676216215bc4bb0a42163415285a30d6a104419d82b5844e1942156c5a308210aa615285a30b1a1d5420842a5896a0a9415442ab8ca2089c0cb42a98a66163424c8575060214843ac80cd0db50a961f0887a853b1ecc48b42978a1a25da004c6ff00121b6a025c29700961ad214bc22504421a7a148c6b5016e1aea03cc0790cd50a3e1a1838d10c50a3628487b485171f7c37f42878dfe0a161a885ea84f714b424a8996823b0474335406d80da19aa030c50705c210c40308347135903a629180e880670e6c01389f1006509e61e1866a8247048c335427384ae207a138c5910f25042e1708507073201cc410810a84df0984355425d873200a212dc073027605ea074c0e9070a001212cc06f003602ca071c50501c5093e09d85050e12088c50d40338c362264019803681b7164c06d424d83760cea125c4a3020e14142ad824b0de20ae40e886da8497041c3fc414980f6019c0a4800484930e5419c850708f20b844ec8211049221e418b82f9093e1dba124c5070a55034e0698366848f1f8c21e40d3953a0bbc18883371076270c20a404f84d2034a01cc0070d79))) (q (q (ReplayFast.packedGroup 6 0xeb41378631075a1e22057c5290eae224202ac191003200f437b849100aa08ac35080af00d61b9c2858225018e0366104839904a60dac3d280df0595031e03586e7011e00e428980bf0ddd02be37e86f108ca124413083ad1449015637b86eb026a015437880af0d3e142c2f88245022e0802057c465092207840a0818e812b08241cc80df06d5023e285806b071e1fb40a98a22807b1b6c01e86cd011e2c041038196811f027c580813b020e076c11b81fe810f04ec3bd40378232043401b403d8db608bc37e823d0db6006437b865108ca123c11582250d4204ec0b983b104c6153c31887b30316001c01c80870de2142c039838f0e1208140f881e9122e00f2043c22508ca0ec424782630a9e18c43d9818b0072001c23387c71232029419582f3004e11dc1c9830c810b0a24047831680ab0eb409a8465091e14a40fc861d02ee1a7a028c1d90066031c13b403f864a156c088855c806706c40434019806601442d58055007e006202ac21d015e09e201fc0ff04fe28d200cc051000616ac019821d0ca201c40948019072e09c41e08415063a103c11880dd01b218841a040198066014437b800302ce087437d8915092216ac00c8807038608c4123826b09c206c43d482bd0ab1006601986f700a2006401f80fe8033083c109821d0ca207d407f82830d8e04a448a80030df616ac04a801901ba0e4405d82b70a8201540428316812b04a403880d904421aec04a86b881ff074c15685ab043a0b6c07f824704960ffc12140e9815e03a2042c085043105d62ad8325090206a20b3c2c50ded014602886fc8113067c044405180660144095c1d50df5014609580330dee014448a82690dee123c232812b006608744038231048e12b406787c10c1e137452d4051891e119410e8123122a201c118824701d212b406782db0c1a09f4402877304aa01440a0869c825705ec019411d8ca2089c35b41178a5e224a082c7170d6503fe16d811710d903a610e853f04da075413584f1030903860d881a30432092a05ec17f043a04a40df40a981ee0c5a034c23100d100d60bf821d03be079c0e881cb030900ce36d822f0ca21b6c5808033072e142c03986e7098e0dac05982df067610141ff82170eaa091a019c6db045e00cc2d580f30ca208ac01a8373000e02a201ac03300061bec37b8465006a1b6c248822f0ca2089401c875b11bd02a6112837b01fe03a201ac6db006608bc328822b0d42041c12740338db621640ba86f10db600cc1b98007036e00cc06e86db0dee028c01a86fb01ce1bbc0e280a8806b1bdc36d80a300662c0437781fb006a0382051c261092a11a405e8819135d00d61d986f7092a116440c835e80671bf436d86f7006a001c28980bd0e521a840f28167067600cc37d80e70dde0904095403383ca059c003851311be00cc377403581461bec0738035121e1bbc05ec469017a14a2051c90f04561a84051811d00d600ec0528717020a0894359813f0b8207fa01ac03510f506663c5854c81b3009c1cd88db01b105d60ba819190b21b6a0bac6f70db61bf411e86f108ca123c0ba83b3057500ce19d8033000d028e23281ed014505d65808173827606440934167833a059a04ac141012903a600180f30b56067c06e839103320adc13583c5037603d43ae817481c303741cd847701d20bcc0708259028a21b207fc19f01ba0adc13581bb01ea0b0407f80d882cf059c0b941358a26145409a41fb823a01ac01d41f186c2243a0f6c3b30a26123c14d41dd84ae1b1201ac03503b9066607985ab01ba0adc207824d04d504ae1cd820c80eb01d400240bd8c3a2014349409981321a5448a8807033208c429f82788133030c10e8071033a045c09581671012085405e81f104f2037404c41dd846202a20ebc19d043a030c0ea8807046209ac12384f70346110c0ac41bf85b6084c0df41cb846206fa0dac48309021dfa00cc3b7025200620d0c2ad04d502c605887bb0fe1061629f8247047609ac0da81b08303117c25789190c3e033a08fc11f006d05ee0e982ac8223044414f417383f608520a9c15303fe096406f81dc82c704a42c984128043087401082ad03aa201c0e18185030208c412387a90986291c0a8c1a304d500be0d882ad024200ba0a2c39104620b32093c06b03fd02be118880681130374135408783b2092a02fc44d056e0bd2017c1d9038e092a000c00102e62752014c1ed02ce017c159401796021a0c163850b0dfa0894117847f0ca209d44bc80730dce005c1cc8209004e0974129836b015e27bc0d086b30f4a0f040e5812f0112075c35e874502c5005e341847f12f2041c13a8245045e1944112801707560f041e483b902120c5c043834f005213ec27881e9014a068435f85c5001e1b0423a802e810f1a0c23f897904ea041c00b83c102120eac117865100e60e3c164812502f6001c0a283d7000a0fd404385ed018a18e4377800f02a1005e341822f0ca201cc373850b024e0dac1cb82c9024a05ec003814507ae001404380c50dde005c16181508593089405286b30d7a1afc50085b6858b119437d42bf885e1bda08ac11504110af61d582bb90261bc215cc70d0e6e1c6c2348812856f03740cf82768563000c37e42af836e1baa156c213041e00da154cb0111c109061cd80270076090418742a78cbe089c3614115822a) (ReplayFast.packedGroup 6 0x1a096c12d000d064e146800680c3018400341918326001a0c7c28f000d042e085800682d705ac00341898312001a09ec13d000d03ae07580068317070400340ed81da001a068c0d1000d011602280068017002c003418789b6001a008c011000d03f607e80068083010400340918122001a0c2c211000d05de4008006826f04dc0034175846a001a0b8c7e1000d05be393800682cf195c0034161830e001a0aec879000d04c6098800682b7211c003415988e2001a0abc78f000d05562be800682a7105c003414f82c2001a0a1c143000d051e549800682832794003407b80f6001a080c101000d04fe546800682770cd400341358b7a001a097cabf000d04963c08006823f2a6c003411982b6001a08bc877000d04563ff800682270a4c003411194fe001a087c9e1000d04364d98006821326f400341078fa2001a081c933000d03fe0e7800681df126c00340e9887a001a072c147000d037e0ab800681b311e400340d5894a001a069c419000d032623d8006818f055400340c58a12001a061c501000d02e61708006814f11f400340958a0e001a043c00704fa10da03cc00700e6105c283847111021f840694043892609a4432401783be03a2007c00700f209f44d94007800e025436d4007810e003c0218017045e098c08483b10ca2234c31a85f3014e001c06640af8caa089c35d4043812a1b6c58080af008605ca057c0950321029e043879f001d025e1a08410811f08b43574087812a003c2f58043010e0e540478027012a025c053807313de07da053cb010d3d025e04a87288127098c0ee40878126132402186f7011e0e5c5598095012e123c006850b00e6021c3738245144d02560218914811f216404a86db0086023a04ac0430d42245417f4093808608f2047c17f045101de13f809280871bdc02184910992059c007850f011d013e3bf81b508a206e414040438df6075400481d50085011e212862a8087194402785450086011c04a80a70de2142c1cb8073069e1b9c23f81e7019601da053c04f001e143c29686f7092a011c1a886830dba11a40b885290c3a20143b9842b10ca04fc1228126812b011c007804f0a5a1bdc24a804303f6045413486f107660662027c6fb0562010e37d80470086025405381d50de2013c0578650809f1bdc134800f11a618d42f983b10a1e14b42b8822f009e1b74064877706fe1b82057c3b1001e143c13486f70a5a15c42a280c70dba11fc06581e70fda29ac381409583aa02ba049c82f0a0a066a028c27f0df9010e0ea80b9014e011c378847f0086003c296850f0dee0914411862b0c7211d40288651045e0aac1008525024a05bc06285d5000a024c06a4051801e143c37b8245104618c43d986710dde01e4373850b0129010e03c850b0a8a003c37b80c300a2032409f80430435030e37b800f048a032205cc00f0dee09ec05340af850a003a053c1d5012d011e3508047057e003a023c0470df6075417f40a58a1e14a4243861a808f011c04bc00f002e1b6a01fc19f035e07bc135401987420572007c00f0032245201ec0970ab900e628a8227122e194a00cc03d0dee00fc00c80390df6059c24886fd04d20ec4512403d801e00f405c80c30dee00fc00c80a7038e1bec0b38491014a1adc28a86fd044e02ba061c0c30ba9029637b800f0172029c0e386fb0922059c13e8071024e1adc09f8515117500fe05c803d0362003c00c896b0b561414442827f03aa053c0ba824b04ee084c0898817014a00fc07781e90355035e087811e81731a8400781d502ce1bdc0a0850d0df6124445d40b180e21aea057c27d015e195403c86e2815f0eb414d40a784fa074c40382ad021e0b6a052c27f03fa1cec05840a384da14fc44b80b9100d015613e812680a31254053404780e224c201ec6f700721bec24884590eb6246201cc1d5001d00ce08d896b050605ec16d400f8db600e401e80190dee2c040238033045e1944232849104be0424007822500a21ae434784d50c1e185437887b30be601cc48b88b70dce243c1d5838f01ca1f541b54051800e07940ac8513052a17ba019c6fb10b2011c00c86f7160200f4019800f00aa035c028405583621542028c6f7003200f401c825f1602011c01980510de201cc28586e7014a0abc23483b10546289c1c7890e80a300e400c83af06a21bdc01e804700660ae405186ee806716ac0d9800f0362076401982a504ed003e00786ee808f08bc3288051160200e401e80190dee009c02a86f100e608241cc89ef008e04ba02ac46509220ebc409405180321bdc5808039007a1bec02880af00aa035e24a86fc80ab015412f845b0a221bf41d882a2815f1bdc00c803d00722c0402886fb018e1bc4057849501b206c42a882ae818f009c06340af8df602bc0d885510199014637d8859004e014437880c780e60e644f64051836614142d580c7091a156406c81b103b2035c02840d9875e116c2888928818f06cc2d5887b015e06c40ec8033020609da057c45b0a22023e3ad852880731b6c42c86db00722c04282897900d61c4a01cc6db0072216202ac1b10aa20aaa01cc6fd0dee006401e86db160201ac06386f10a161b9c06c86cd0dee006401e80550df61b6c580806b018e1bc4373850b04c21254377808f08d2003c01c82f5036211d40ec8513089a02bc09f871e818f)) (q (ReplayFast.packedGroup 6 0x632012c00302160092013c017004604a40078061004d0036011821d02520e6c00780dd033e103c2a0800d07a5009e038800180060e6c05380270076000401b4025804a0be437d802980460e6c00780db0672036447a816307420f4a012c02307361bec19c85930091005e00b80250052000c378812b006a187448c4035801e0ecc011877306be09cc01a84030c9900a60128017000614b400781d50df600a41d9803f04d2196a01fc0c5037a062c27d81eb02c201fa015c00308122462014c003015e07940c5862d008500960118025043a003c04c802c804b003c00b852d004a04ac00189190cb61874133875f0c9217fc3524025802e003c1d986f0802f004c001801705f2008c007802b0052008c1df821d072a061405c80a7025e0c1401283fd055a091c18b8481022d00ae001802303321bec00b82f9001e14b4257802907561a84133854b000618cc2e781990df60e5405c80a7060a0cac22f84d280530e5404a80eb028e13e41a38028802f008c1ca8199030a003c1a1818f00b200fc015821f002d00ae08f83ab031e025437d802b0d4100fe1ca834300b2061410e80dd033e213418b82ad02a100ae001852d04ce08fc3158639127a0a5418b802d01a603ec014c16100f9008e37e80030a22003c1d880228027031c0628045002613ec3cd820480472454134812b003b000c22f804e802f019c0cd8013818e05da007c013010e1bf4007801300e21adc001891503aa1bec22f801d043a005c110869d0eca18cc2e781d3100e0ab403480ce803b000c48a81d503021bea009c0130dfa003c350802d122a0994001851103ae075437d845f02b5003e0078087001e007437e800303aa1bec4c58918803b046c00f820b0162025405c839900da26b42ee801d015a02cc27e87af0116008c562816d1209007e03087cc801f003c009c27d018a007c009400f801e023c32f400f8006003c48a8029075a1a84132822d0c9a14bc32d812a805300b4150826d014600a406b869503aa0a1a009c0a7007d003e378800f005a1bf448a8045014e02e40998265045a0194009802b0a5a14bc051864c8057000c04a83ab010a196c0ae86fa8027011405c809502ea0dbc06f87ae801307ac03182028007000c0098008803f25d44b480630ea5004e00f802702dd003610e81af01ee04e40d04003801a004c02580530006004406181530312055406a80ef00be06c4079804700d60654015806f000a03b418b83b701ee09ac3ae80f5012d01be00880c3069a041a015c0c702a607a4015406b805e038a02fc013009601e400685eb00a7164413f80f100ae013600583168097012c0068013009a014a02bc0110186035411c405381e600440ac814302f603cc0d8801104d60384054404d80f217ac00680130036164400180c30df600b409481f5009a02d434d86b90d6611ac052404d80f2054c0b0839b004e00ec01bc04d010100be1db81068037164400880c305320a0c2ae401380ae06c400d80c5001a01e40a98159018e055402380e9064200bc0b3817102ca0014076801300a6053a017c00d0036015c1558155018a05640a980c701d20c84017821d122a074c01b81ac80af1bf400d805703520ecc0ac81f300dd015e00d8155018a031c0a9815901d20c840068079007e0aac0358167024e07ec07c816900a702ec0af403f84fa01ba017c1d908ea039c0178339027604dc145401b8d42006c37e8079055208840ea86bb122a1bec02d83b306be18c42b189fc806f0ab4070401b8036012a017c02f09c6054c0ec80e701fa0482017c1b102a60764073805e80370034017801b052e005c0ea86fb122a1bf4018c6ef0e2e1b1a017c0790bd6006c48a81d50df61a8437e82970a5a099424985490c621ecc48b86ee8037012c006802d02460e6c013804d003a0014072857e801b006c017800d055615a4062803100f2054c0c481590222031c0aa8047039a05c406a80ef02ca00140768317030e053c1ce81a70aa61d7401f401b801a00bc01881b1008e0aac0628159018e055403c816702e2059400280ed030e006c1ce803714a6053c0f380cb034900de062815301d20c84035803703fe02ac26c837d08990036006802f833a044c017403982fe062c11187a4805f0674018807902b204b40aa8053091a01bc13e802f0d761b0c4d580570c9500be0ac80c502a6031c074806f04fa09140aa832100f2123437e83b10a9e02bc31885e50ac6026c0f481eb000a03b40e98039005e1bea037c0c501fe043408a806e807b25ac00880c305060c9400880c30506002c01e404f89260a8a023c1b103c6055a018c047035606cc03c86f10a1e054c088815505221bec01880b70dc2013c0bc86dc836700340d5c047033a044e13f80c302b2023608481fd021a01be0f581130009011e03c85eb033a011c029c0c500f2059c0b8816902ca1de4002825901da01bc00d839d100e0234055404782aa123403c80af054e04b4287852d008e014a0aac0c5018e05520d4c0790de1067649886a0809f054c23b804e82af05a40ab4105820a1ae203cc0790012018400f415b8a52124c4f940798d6e002403c80b4801319441168651001204740ad86a0819303bc18b402181921bea003c021000d066e4ac800681430284003405980b2001a0ccc249000d065e52f80068137026c003401f803e) (q (ReplayFast.packedGroup 5 0x2004c0d10011003e0b88008801b04c400440039232000a000c6f1001600240398001072e05aa000c0090002002c0398171018e064c0ff87a500f6155c0cb40018dfa000c006845f0a22002c00783b10002098c00e80030012003c005800d08be0004131851100e6151412d8119044a26ac04e40018012000c000851100e604f4362809310a9003e001800d0a22002c0078493017e004c377400f82e60022006c009001601cc00180090df605c404887a30325002e580800680132164003c6db0003006c0038001027e1bf2000c00f0016000400380510011002e0018001000e002c06380a10de201540048245017a003428883b30039003e0058007018e003c11986fc801f000c005800d000e031c02a812d0a220ec4007810f0039002e0008007018a006c15a86c3002225ac13f8041110a002c1928317003213c40844009843a05ec3e94001823a002400086b7000e01dc0018007025a027c062817d0ec61b5a004c6fb0002001c02086fc8003000c0038015025a003400485170002005c0828038802f000c003812d001a145c000800f00860174318829d0d910056001812b0012145c00380c50002005435c864b025a00ac35986bb0e2e05fc0a481bc802b000c003812d0a5a1d8c113864c801f00e4003400d8006001c0b880c7018a000437d80210122066c092800500e605ac0f481908013001c062827d001204543a9807503fd001e00a8071001a009400a801b001e05ec001800702561324094821d00020bdc0e98807038608c40a28247029a110c3d4839701a60c4c0d1834104d6104427083ab026a060c08182ed0156020c538803304421af4058889f00b61d2a007c00d004a005400d812b0d5e003c10e82d1002d003e001821d00ae00440008007099204a40e9808906821a9c40381c30462091c135814d08221ea427683970756003c352818302060bb41a980ab0f7e175a00dc00d004a04ac00185110002245400d81df0061006e001845f043a14444038231048e12b40a580ce802b00b401281d7001b04ac001800d0a22245c0008250801f030c09a831f028100363778001801a007c2c880570046003c038801f002a003c094800d0002006a00fc00f003e01dc006401f801e01c40078003001a0094095803d0d42007c06089188033000c18a8018804b000c0e4812a804709fc078804c802f0044061855d005e156a00ac00d0b22015c0088185019209c2007c00d002a04fc006827f0186029c046400d8dfa000c00b80270216009400687910006008c05e810b001a0be401486fb0926003c37883b304d2117c1514025802e009c001800f004a117c001891504d2) (ReplayFast.packedGroup 1 0x16001c00281010002000a002c00b000e003437d800f00120012003c0cd000d000630e875f1312))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483662 : (runProg 6 (evenMask 217) (s2483662,get4 s2483662 0) p2483662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h28 h33 h44 h58 h64 h84 h88 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u33 Z3911 33)
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u60 := (R (R u33 Z4097 33) u124 124)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have good : Claims4 f s2483662 := ⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z1336 u92 92),Z2472,Z3786⟩,⟨Z491,Z1540,(R u101 Z2729 101),Z4000⟩,⟨(R u71 Z749 71),Z1852,(R u121 Z2977 121),Z4105⟩,⟨(R u88 (R u84 Z1008 84) 88),Z2218,Z3292,(R u88 (R u84 Z1008 84) 88)⟩⟩,⟨⟨(R u84 Z184 84),(R u60 (R u28 Z1398 28) 60),(R u121 Z2532 121),Z3861⟩,⟨Z573,Z1580,Z2793,(R u33 Z4020 33)⟩,⟨Z799,(R u101 Z1937 101),(R u121 Z3038 121),Z4141⟩,⟨(R u88 Z1104 88),(R u101 Z2304 101),Z3337,(R u88 Z1104 88)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z1498,Z2593,Z3885⟩,⟨Z637,Z1600,Z2850,Z4046⟩,⟨Z882,(R Z2060 u103 103),(R u121 Z3149 121),Z4164⟩,⟨(R u88 Z1212 88),Z2367,Z3613,(R u88 Z1212 88)⟩⟩,⟨⟨Z470,Z1515,Z2653,Z3961⟩,⟨Z697,Z1752,(R u121 Z2930 121),Z4071⟩,⟨(R (R (R Z938 u3 3) u17 17) u20 20),Z2154,Z3209,(R (R (R Z938 u3 3) u17 17) u20 20)⟩,⟨(R u57 Z1242 57),Z2418,Z3716,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1340 u92 92),Z2481,Z3824⟩,⟨Z523,Z1545,(R u101 Z2742 101),Z4005⟩,⟨Z774,Z1867,(R u121 Z2981 121),Z4109⟩,⟨Z1023,Z2222,Z3299,Z1023⟩⟩,⟨⟨Z287,(R u28 Z1406 28),(R (R Z2563 u49 49) u58 58),Z3866⟩,⟨Z581,Z1584,Z2802,Z4028⟩,⟨Z803,Z1957,(R (R u60 (R (R Z3073 u44 44) u58 58) 60) u64 64),Z4147⟩,⟨(R u88 (R u71 Z1158 71) 88),Z2325,Z3359,(R u88 (R u71 Z1158 71) 88)⟩⟩,⟨⟨(R u71 Z369 71),Z1502,(R (R Z2618 u35 35) u49 49),Z3942⟩,⟨(R Z651 u69 69),(R u28 Z1607 28),Z2859,Z4053⟩,⟨Z895,(R u121 Z2102 121),(R (R Z3180 u58 58) u64 64),Z895⟩,⟨(R u88 (R u84 Z1219 84) 88),Z2372,Z3620,(R u88 (R u84 Z1219 84) 88)⟩⟩,⟨⟨Z477,Z1520,(R u60 Z2661 60),Z3965⟩,⟨Z703,Z1756,(R u121 Z2934 121),Z4075⟩,⟨(R u84 Z950 84),Z2165,(R Z3232 u64 64),(R u84 Z950 84)⟩,⟨(R u121 Z1270 121),(R Z2430 u103 103),Z3722,(R u121 Z1270 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1381,Z2485,Z3829⟩,⟨Z531,Z1551,Z2766,Z4011⟩,⟨Z788,(R u101 Z1891 101),(R u60 (R u57 Z3001 57) 60),Z4132⟩,⟨(R Z1070 u69 69),Z2256,Z3306,(R Z1070 u69 69)⟩⟩,⟨⟨(R u71 Z320 71),Z1447,(R (R Z2567 u34 34) u58 58),Z3876⟩,⟨(R Z597 u92 92),Z1589,(R (R Z2830 u39 39) u53 53),Z4033⟩,⟨Z809,(R (R Z2034 u38 38) u39 39),(R u57 Z3118 57),Z4152⟩,⟨(R u71 Z1167 71),Z2345,Z3527,(R u71 Z1167 71)⟩⟩,⟨⟨(R u65 Z424 65),Z1506,Z2644,(R u33 Z3946 33)⟩,⟨Z664,(R u88 Z1634 88),(R (R Z2883 u24 24) u64 64),Z4059⟩,⟨(R u84 Z903 84),Z2117,Z3188,(R u84 Z903 84)⟩,⟨(R u88 Z1223 88),Z2377,Z3658,(R u88 Z1223 88)⟩⟩,⟨⟨Z481,Z1531,(R u84 Z2677 84),Z3972⟩,⟨(R u71 Z733 71),(R Z1763 u97 97),(R u121 Z2938 121),(R u33 Z4085 33)⟩,⟨Z961,Z2169,(R Z3236 u64 64),Z961⟩,⟨(R u121 Z1277 121),Z2450,Z3760,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u20 20),(R Z1391 u92 92),(R u121 Z2519 121),Z3835⟩,⟨(R Z541 u67 67),Z1560,Z2781,Z4016⟩,⟨Z795,(R u101 Z1932 101),(R u57 Z3011 57),Z4136⟩,⟨Z1094,Z2264,(R Z3315 u124 124),Z1094⟩⟩,⟨⟨(R u7 Z341 7),Z1494,Z2589,Z3880⟩,⟨Z628,Z1594,Z2839,Z4038⟩,⟨(R u65 Z847 65),Z2054,(R u121 Z3138 121),Z4157⟩,⟨(R u71 Z1174 71),Z2361,Z3568,(R u71 Z1174 71)⟩⟩,⟨⟨Z456,Z1511,Z2648,Z3954⟩,⟨Z685,(R u88 Z1652 88),(R u88 Z2889 88),Z4064⟩,⟨Z907,(R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58),Z3205,Z907⟩,⟨(R u88 Z1228 88),Z2409,Z3708,(R u88 Z1228 88)⟩⟩,⟨⟨Z485,Z1536,Z2685,Z3976⟩,⟨(R u71 Z742 71),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 Z2942 121),(R u33 Z4093 33)⟩,⟨(R u84 Z1000 84),(R (R (R Z2194 u35 35) u41 41) u44 44),Z3260,(R u84 Z1000 84)⟩,⟨Z1305,(R (R Z2461 u44 44) u64 64),Z3776,Z1305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1337 u92 92),Z2476,Z3787⟩,⟨Z493,Z1542,(R u101 Z2732 101),Z4001⟩,⟨(R u71 Z751 71),Z1861,(R u121 Z2978 121),Z4106⟩,⟨(R u88 (R u84 Z1009 84) 88),Z2219,Z3293,(R u88 (R u84 Z1009 84) 88)⟩⟩,⟨⟨Z185,(R u28 Z1400 28),(R Z2537 u97 97),Z3862⟩,⟨Z574,Z1581,Z2794,Z4022⟩,⟨Z800,(R u101 Z1938 101),(R u121 Z3039 121),Z4142⟩,⟨(R u88 Z1116 88),(R u101 Z2311 101),Z3339,(R u88 Z1116 88)⟩⟩,⟨⟨(R u71 Z365 71),Z1499,Z2594,Z3886⟩,⟨Z641,Z1603,(R Z2855 u103 103),Z4048⟩,⟨(R u84 Z891 84),(R u121 Z2093 121),(R u121 Z3150 121),Z4167⟩,⟨(R u88 (R u84 Z1213 84) 88),Z2368,Z3614,(R u88 (R u84 Z1213 84) 88)⟩⟩,⟨⟨Z472,Z1516,(R u60 Z2655 60),Z3962⟩,⟨Z700,Z1753,(R u121 Z2931 121),Z4072⟩,⟨(R u84 Z945 84),Z2158,Z3210,(R u84 Z945 84)⟩,⟨(R u57 Z1248 57),Z2420,Z3718,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1341,Z2482,Z3826⟩,⟨Z525,Z1546,Z2748,Z4008⟩,⟨Z778,Z1868,(R u121 Z2982 121),Z4110⟩,⟨Z1051,Z2250,Z3300,Z1051⟩⟩,⟨⟨(R Z294 u69 69),(R u60 (R u28 Z1407 28) 60),(R (R Z2564 u34 34) u49 49),Z3873⟩,⟨(R Z593 u92 92),Z1585,Z2803,Z4029⟩,⟨Z804,Z2011,Z3105,Z4148⟩,⟨(R u88 (R u71 Z1161 71) 88),Z2329,Z3382,(R u88 (R u71 Z1161 71) 88)⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z1503,(R Z2619 u35 35),Z3943⟩,⟨Z652,Z1609,Z2862,Z4056⟩,⟨Z899,(R u121 Z2106 121),(R (R Z3181 u58 58) u64 64),Z899⟩,⟨(R u88 (R u84 Z1220 84) 88),Z2373,Z3652,(R u88 (R u84 Z1220 84) 88)⟩⟩,⟨⟨Z478,Z1527,(R u60 Z2664 60),(R u33 Z3966 33)⟩,⟨Z704,Z1758,(R u121 Z2935 121),Z4077⟩,⟨(R u84 Z952 84),Z2166,(R Z3233 u64 64),(R u84 Z952 84)⟩,⟨(R u121 Z1271 121),(R Z2432 u103 103),Z3756,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1388 u92 92),Z2486,Z3830⟩,⟨Z535,Z1552,Z2768,Z4012⟩,⟨Z790,(R u101 Z1892 101),(R u60 (R u57 Z3002 57) 60),Z4133⟩,⟨(R Z1072 u69 69),Z2258,Z3310,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z321 71),Z1470,Z2577,Z3877⟩,⟨(R Z598 u92 92),Z1590,Z2833,Z4034⟩,⟨(R u65 Z840 65),(R (R Z2035 u38 38) u39 39),(R u121 Z3132 121),Z4153⟩,⟨(R u71 Z1169 71),Z2348,Z3534,(R u71 Z1169 71)⟩⟩,⟨⟨Z436,Z1507,Z2645,Z3948⟩,⟨Z668,(R u88 Z1641 88),(R (R Z2884 u24 24) u64 64),Z4060⟩,⟨(R u84 Z904 84),(R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58),Z3199,(R u84 Z904 84)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z2380,Z3689,(R u88 (R u84 Z1225 84) 88)⟩⟩,⟨⟨Z482,Z1532,Z2679,Z3973⟩,⟨(R u71 Z736 71),Z1799,(R u121 Z2939 121),(R u33 Z4087 33)⟩,⟨(R Z969 u67 67),Z2170,Z3257,(R Z969 u67 67)⟩,⟨(R u121 Z1279 121),(R (R Z2456 u44 44) u64 64),Z3762,(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z1392 u92 92),(R u121 Z2523 121),Z3858⟩,⟨(R Z544 u67 67),Z1566,Z2784,Z4017⟩,⟨Z796,(R u101 Z1933 101),(R u57 Z3013 57),Z4138⟩,⟨(R Z1098 u24 24),Z2267,(R Z3316 u124 124),(R Z1098 u24 24)⟩⟩,⟨⟨(R u7 Z343 7),Z1495,Z2590,Z3881⟩,⟨Z629,Z1595,Z2841,Z4041⟩,⟨(R u65 Z849 65),Z2055,(R u121 Z3142 121),Z4158⟩,⟨(R u71 Z1175 71),Z2362,Z3570,(R u71 Z1175 71)⟩⟩,⟨⟨Z459,Z1512,(R u60 Z2649 60),Z3955⟩,⟨Z688,(R Z1655 u92 92),Z2906,(R u33 Z4065 33)⟩,⟨Z908,(R (R (R Z2142 u34 34) u41 41) u58 58),Z3206,Z908⟩,⟨(R u88 Z1232 88),Z2411,Z3710,(R u88 Z1232 88)⟩⟩,⟨⟨Z486,Z1537,(R u84 Z2686 84),Z3978⟩,⟨(R u71 Z745 71),Z1818,(R u121 Z2943 121),(R u33 Z4095 33)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z2195 u35 35) u44 44),Z3261,(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z1313 u58 58),Z2462,Z3778,(R Z1313 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z1338 u92 92),Z2477,Z3789⟩,⟨Z520,Z1543,(R u101 Z2736 101),Z4002⟩,⟨Z758,Z1865,(R u121 Z2979 121),Z4107⟩,⟨(R u88 (R u84 Z1015 84) 88),Z2220,Z3294,(R u88 (R u84 Z1015 84) 88)⟩⟩,⟨⟨(R u84 Z186 84),(R u60 (R u28 Z1401 28) 60),Z2541,Z3863⟩,⟨Z576,Z1582,Z2796,Z4025⟩,⟨Z801,(R u101 Z1939 101),(R u121 Z3040 121),Z4143⟩,⟨(R u88 Z1117 88),(R u101 Z2316 101),Z3341,(R u88 Z1117 88)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z1500,(R (R Z2615 u35 35) u49 49),Z3939⟩,⟨(R Z647 u69 69),Z1604,(R Z2856 u103 103),Z4050⟩,⟨(R u84 Z892 84),(R u121 Z2096 121),Z3158,(R u84 Z892 84)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z2369,Z3618,(R u88 (R u84 Z1215 84) 88)⟩⟩,⟨⟨Z473,Z1518,(R u60 Z2658 60),Z3963⟩,⟨Z701,Z1754,(R u121 Z2932 121),Z4073⟩,⟨(R u84 Z947 84),Z2161,Z3211,(R u84 Z947 84)⟩,⟨(R u121 Z1265 121),Z2424,Z3719,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u28 Z1342 28),Z2483,Z3827⟩,⟨Z526,Z1547,Z2753,Z4009⟩,⟨Z785,Z1869,Z2999,Z4112⟩,⟨Z1054,Z2251,Z3304,Z1054⟩⟩,⟨⟨(R Z296 u69 69),(R u60 (R u28 Z1410 28) 60),(R (R (R Z2565 u34 34) u49 49) u58 58),Z3874⟩,⟨(R Z595 u92 92),Z1586,Z2806,Z4030⟩,⟨Z805,Z2028,(R u57 Z3106 57),Z4149⟩,⟨(R u88 (R u71 Z1163 71) 88),Z2341,Z3388,(R u88 (R u71 Z1163 71) 88)⟩⟩,⟨⟨(R u65 Z415 65),Z1504,Z2641,Z3944⟩,⟨Z656,(R u28 Z1618 28),Z2871,Z4057⟩,⟨(R u84 Z901 84),(R u121 Z2109 121),(R Z3183 u58 58),(R u84 Z901 84)⟩,⟨(R u88 (R u84 Z1221 84) 88),Z2374,Z3653,(R u88 (R u84 Z1221 84) 88)⟩⟩,⟨⟨Z479,Z1529,Z2674,Z3968⟩,⟨(R u7 Z723 7),(R Z1760 u97 97),(R u121 Z2936 121),Z4078⟩,⟨Z954,Z2167,(R Z3234 u64 64),Z954⟩,⟨(R u121 Z1274 121),(R Z2434 u103 103),Z3758,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1389 u92 92),Z2487,Z3831⟩,⟨Z538,Z1553,Z2771,Z4013⟩,⟨Z791,(R u101 Z1901 101),(R u60 (R u57 Z3003 57) 60),Z4134⟩,⟨(R Z1073 u69 69),Z2260,(R Z3311 u124 124),(R Z1073 u69 69)⟩⟩,⟨⟨(R u71 Z330 71),Z1471,Z2586,Z3878⟩,⟨Z599,Z1591,Z2834,Z4035⟩,⟨(R u65 Z843 65),Z2049,(R u121 Z3136 121),Z4154⟩,⟨(R u71 Z1171 71),Z2356,Z3563,(R u71 Z1171 71)⟩⟩,⟨⟨Z440,Z1509,Z2646,Z3951⟩,⟨Z681,Z1642,(R (R Z2885 u24 24) u64 64),Z4061⟩,⟨(R u84 Z905 84),(R (R (R Z2139 u34 34) u41 41) u44 44),Z3200,(R u84 Z905 84)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z2382,Z3696,(R u88 (R u84 Z1226 84) 88)⟩⟩,⟨⟨Z483,Z1533,(R u84 Z2680 84),Z3974⟩,⟨(R u71 Z739 71),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u121 Z2940 121),(R u33 Z4089 33)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R (R Z2191 u35 35) u41 41) u44 44),Z3258,(R u88 (R u84 Z997 84) 88)⟩,⟨(R u121 Z1280 121),(R (R Z2458 u44 44) u64 64),Z3763,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨Z182,(R u28 Z1395 28),(R u121 Z2525 121),Z3859⟩,⟨(R Z545 u67 67),Z1571,Z2790,Z4018⟩,⟨Z797,(R u101 Z1934 101),(R u121 Z3036 121),Z4139⟩,⟨(R Z1102 u24 24),(R Z2270 u124 124),Z3331,(R Z1102 u24 24)⟩⟩,⟨⟨(R u71 Z361 71),Z1496,Z2591,Z3882⟩,⟨Z631,Z1597,Z2843,Z4042⟩,⟨Z859,Z2056,(R u121 Z3143 121),Z4160⟩,⟨(R u88 (R u84 Z1209 84) 88),Z2365,Z3589,(R u88 (R u84 Z1209 84) 88)⟩⟩,⟨⟨Z467,Z1513,Z2650,Z3956⟩,⟨Z690,Z1749,(R u57 Z2919 57),Z4067⟩,⟨Z910,(R (R (R Z2143 u34 34) u44 44) u58 58),Z3207,Z910⟩,⟨Z1235,Z2414,Z3712,Z1235⟩⟩,⟨⟨Z487,Z1538,(R u84 Z2689 84),Z3979⟩,⟨(R u71 Z746 71),(R (R (R Z1839 u34 34) u35 35) u44 44),(R u121 Z2944 121),(R u33 Z4099 33)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z2205,Z3262,(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1331,Z2463,Z3780,Z1331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z1339,Z2480,Z3791⟩,⟨Z522,Z1544,(R u101 Z2738 101),(R u33 Z4003 33)⟩,⟨Z771,Z1866,(R u121 Z2980 121),Z4108⟩,⟨(R (R u84 Z1020 84) u92 92),Z2221,Z3298,(R (R u84 Z1020 84) u92 92)⟩⟩,⟨⟨(R u84 Z187 84),(R u60 (R u28 Z1404 28) 60),(R (R (R Z2562 u34 34) u49 49) u58 58),Z3864⟩,⟨Z579,Z1583,Z2797,Z4026⟩,⟨Z802,(R u101 Z1941 101),(R u121 Z3041 121),Z4145⟩,⟨(R u7 Z1148 7),(R u101 Z2317 101),Z3357,(R u7 Z1148 7)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),Z1501,(R Z2616 u49 49),Z3941⟩,⟨(R Z649 u69 69),Z1606,(R Z2858 u103 103),(R u33 Z4051 33)⟩,⟨(R u84 Z894 84),(R u121 Z2100 121),(R (R Z3179 u58 58) u64 64),(R u84 Z894 84)⟩,⟨(R u88 Z1217 88),Z2371,Z3619,(R u88 Z1217 88)⟩⟩,⟨⟨Z476,Z1519,Z2659,Z3964⟩,⟨Z702,Z1755,(R u121 Z2933 121),Z4074⟩,⟨(R u84 Z948 84),Z2164,Z3231,(R u84 Z948 84)⟩,⟨(R u121 Z1268 121),Z2427,Z3721,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u28 Z1347 28),Z2484,Z3828⟩,⟨Z529,Z1550,Z2764,Z4010⟩,⟨Z787,Z1870,(R u60 (R u57 Z3000 57) 60),Z4113⟩,⟨Z1060,Z2253,Z3305,Z1060⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u60 (R u28 Z1413 28) 60),(R (R (R Z2566 u34 34) u49 49) u58 58),Z3875⟩,⟨(R Z596 u92 92),Z1588,Z2811,Z4032⟩,⟨Z808,Z2029,(R u57 Z3112 57),Z4151⟩,⟨(R u88 (R u71 Z1165 71) 88),Z2342,Z3505,(R u88 (R u71 Z1165 71) 88)⟩⟩,⟨⟨(R u65 Z418 65),Z1505,Z2642,Z3945⟩,⟨Z663,(R (R Z1630 u24 24) u64 64),(R (R Z2881 u24 24) u64 64),Z4058⟩,⟨(R u84 Z902 84),(R Z2112 u97 97),(R (R Z3184 u58 58) u64 64),(R u84 Z902 84)⟩,⟨(R u88 Z1222 88),Z2375,Z3656,(R u88 Z1222 88)⟩⟩,⟨⟨Z480,Z1530,Z2676,Z3971⟩,⟨(R u7 Z725 7),(R Z1761 u97 97),(R u121 Z2937 121),(R u33 Z4079 33)⟩,⟨Z958,Z2168,(R Z3235 u64 64),Z958⟩,⟨(R u121 Z1276 121),Z2435,Z3759,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨Z141,(R Z1390 u92 92),(R u121 Z2516 121),Z3833⟩,⟨(R Z540 u67 67),Z1557,Z2780,Z4015⟩,⟨Z794,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z3010 57),Z4135⟩,⟨Z1076,Z2262,(R Z3312 u124 124),Z1076⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1475,Z2588,Z3879⟩,⟨Z626,Z1592,Z2837,(R u33 Z4036 33)⟩,⟨(R u65 Z845 65),Z2051,(R u121 Z3137 121),Z4156⟩,⟨(R u71 Z1172 71),Z2358,Z3564,(R u71 Z1172 71)⟩⟩,⟨⟨Z453,Z1510,Z2647,Z3952⟩,⟨Z684,(R u88 Z1647 88),Z2888,Z4063⟩,⟨(R u84 Z906 84),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3204,(R u84 Z906 84)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z2388,Z3707,(R u88 (R u84 Z1227 84) 88)⟩⟩,⟨⟨Z484,Z1534,(R u84 Z2683 84),Z3975⟩,⟨(R u71 Z740 71),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u121 Z2941 121),(R u33 Z4091 33)⟩,⟨(R u84 Z999 84),(R (R Z2193 u41 41) u44 44),Z3259,(R u84 Z999 84)⟩,⟨Z1288,(R (R Z2460 u44 44) u64 64),Z3775,Z1288⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R u28 Z1397 28),(R u121 Z2529 121),Z3860⟩,⟨Z546,Z1572,Z2791,Z4019⟩,⟨Z798,(R u101 Z1936 101),(R u121 Z3037 121),Z4140⟩,⟨(R u88 Z1103 88),(R Z2274 u124 124),Z3333,(R u88 Z1103 88)⟩⟩,⟨⟨(R u71 Z362 71),Z1497,Z2592,Z3883⟩,⟨Z632,Z1598,Z2847,Z4044⟩,⟨Z864,Z2057,(R u121 Z3144 121),Z4163⟩,⟨(R u88 Z1210 88),Z2366,Z3596,(R u88 Z1210 88)⟩⟩,⟨⟨Z469,Z1514,(R u60 Z2652 60),Z3958⟩,⟨Z694,Z1750,(R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58),Z4070⟩,⟨Z917,Z2145,Z3208,Z917⟩,⟨(R u57 Z1239 57),Z2415,Z3713,(R u57 Z1239 57)⟩⟩,⟨⟨Z488,Z1539,(R u84 Z2692 84),Z3999⟩,⟨(R u71 Z748 71),(R (R (R Z1842 u34 34) u35 35) u44 44),(R u121 Z2945 121),(R u33 Z4101 33)⟩,⟨(R u84 Z1006 84),Z2217,Z3263,(R u84 Z1006 84)⟩,⟨(R Z1335 u92 92),Z2465,Z3784,(R Z1335 u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2483662 ok2483662)
