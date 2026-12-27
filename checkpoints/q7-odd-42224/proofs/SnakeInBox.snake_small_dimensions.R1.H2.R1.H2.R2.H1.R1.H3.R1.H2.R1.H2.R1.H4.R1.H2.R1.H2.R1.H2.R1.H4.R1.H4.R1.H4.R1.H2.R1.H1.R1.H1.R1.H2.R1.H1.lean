import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2053708 : Store4 := (node (node (node (node (node (lf 286739) (lf 1515577) (lf 69826438291503) (lf 286739)) (node (lf 1220741) (lf 1613893) (lf 3195139) (lf 1220741)) (node (lf 35736342749209) (lf 9076798002144061571270) (lf 3359079) (lf 35736342749209)) (node (lf 8560081976655523119240) (lf 141302345441441) (lf 2080894) (lf 8560081976655523119240))) (node (node (lf 40134926082057) (lf 12953526441) (lf 9445818464106941382832) (lf 40134926082057)) (node (lf 819742003801809042) (lf 99135754527527676485877828) (lf 3195157) (lf 819742003801809042)) (node (lf 106113677861009) (lf 14564384969) (lf 3473785) (lf 106113677861009)) (node (lf 130303739076749) (lf 9076870068535266394310) (lf 130303739076749) (lf 130303739076749))) (node (node (lf 2214731789) (lf 69823350956091) (lf 1933532) (lf 2214731789)) (node (lf 1269787) (lf 1679437) (lf 3522861) (lf 1269787)) (node (lf 95119098552483) (lf 53332555702301) (lf 1245208) (lf 95119098552483)) (node (lf 35737416605737) (lf 132506789404873) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 945840594210685075) (lf 140200551866551) (lf 70927023743073) (lf 945840594210685075)) (node (lf 990879889489084564) (lf 132506252353737) (lf 3211591) (lf 990879889489084564)) (node (lf 127005875298467) (lf 53332690034719) (lf 117660227125306) (lf 127005875298467)) (node (lf 132504104607889) (lf 62129722712109) (lf 132504104607889) (lf 132504104607889)))) (node (node (node (lf 10872832132) (lf 31339772715033) (lf 132507192058031) (lf 10872832132)) (node (lf 47832447000599) (lf 112163609419908) (lf 3375365) (lf 47832447000599)) (node (lf 53328528777241) (lf 9076798002144061472918) (lf 3457387) (lf 53328528777241)) (node (lf 10994520702001000833058) (lf 15772475619) (lf 10994520702001000833058) (lf 10994520702001000833058))) (node (node (lf 110511187435657) (lf 1414164371881812010) (lf 16510632146) (lf 110511187435657)) (node (lf 1253401) (lf 128106595147973) (lf 3424537) (lf 1253401)) (node (lf 8265006124671624741008) (lf 15101272217) (lf 3219847) (lf 8265006124671624741008)) (node (lf 3154468903) (lf 9076870068535266164902) (lf 3154468903) (lf 3154468903))) (node (node (lf 9731940489) (lf 69823350956079) (lf 1720445434923302974) (lf 9731940489)) (node (lf 102814874558611) (lf 14832738501) (lf 3506487) (lf 102814874558611)) (node (lf 11342749829) (lf 14832853149) (lf 102265856147496) (lf 11342749829)) (node (lf 62125695672337) (lf 128108541313192) (lf 62125695672337) (lf 62125695672337))) (node (node (lf 1243008891927830546) (lf 140200551833759) (lf 8657969217) (lf 1243008891927830546)) (node (lf 6375596055) (lf 1728659) (lf 3195211) (lf 6375596055)) (node (lf 1384489) (lf 123710025195735) (lf 123158187999296) (lf 1384489)) (node (lf 12349374612) (lf 132507057873069) (lf 12349374612) (lf 12349374612)))) (node (node (node (lf 13221601413) (lf 4362543145) (lf 62129856913489) (lf 13221601413)) (node (lf 10256777044239291965458) (lf 179227241136199) (lf 3547567) (lf 10256777044239291965458)) (node (lf 35736342700049) (lf 53332287348761) (lf 3375473) (lf 35736342700049)) (node (lf 129205167038635) (lf 1892455) (lf 129205167038635) (lf 129205167038635))) (node (node (lf 42332338626565) (lf 12550750362) (lf 16577781975) (lf 42332338626565)) (node (lf 84628054252200188107210760) (lf 8560226109437932765320) (lf 3522847) (lf 84628054252200188107210760)) (node (lf 15235063971) (lf 14967087323) (lf 3473791) (lf 15235063971)) (node (lf 11745452199) (lf 62129454243913) (lf 11745452199) (lf 11745452199))) (node (node (lf 11879587985) (lf 69823216705591) (lf 1153061708850118846) (lf 11879587985)) (node (lf 120409073901723) (lf 15906480269) (lf 3195197) (lf 120409073901723)) (node (lf 30239321546787) (lf 15101305037) (lf 1376296) (lf 30239321546787)) (node (lf 97318524526761) (lf 1630363545496281130) (lf 97318524526761) (lf 97318524526761))) (node (node (lf 1220755) (lf 96718788228421268288241712) (lf 17249067201) (lf 1220755)) (node (lf 12819112095) (lf 120960776290500) (lf 3424599) (lf 12819112095)) (node (lf 57727112241161) (lf 1008928926708973726) (lf 117661166649416) (lf 57727112241161)) (node (lf 1396149973103861798) (lf 15906480301) (lf 1396149973103861798) (lf 1396149973103861798)))) (node (node (node (lf 1122313) (lf 12416639145) (lf 111225898279994892218925104) (lf 1122313)) (node (lf 100615985504407) (lf 15436792007) (lf 3211535) (lf 100615985504407)) (node (lf 106113677910169) (lf 53332287234073) (lf 3252619) (lf 106113677910169)) (node (lf 90671650296583557193433100) (lf 1612345848116068390) (lf 90671650296583557193433100) (lf 90671650296583557193433100))) (node (node (lf 1302673) (lf 35738221912093) (lf 17248919773) (lf 1302673)) (node (lf 119309428072601) (lf 181426532859980) (lf 3424553) (lf 119309428072601)) (node (lf 1017906985415508131) (lf 14698569883) (lf 92369177608216) (lf 1017906985415508131)) (node (lf 16040583343) (lf 7584161865) (lf 16040583343) (lf 16040583343))) (node (node (lf 1543675923) (lf 106115691372719) (lf 2105473) (lf 1543675923)) (node (lf 1286173) (lf 62128917192777) (lf 3506497) (lf 1286173)) (node (lf 96218610196643) (lf 1810589) (lf 102266795671606) (lf 96218610196643)) (node (lf 97318390276241) (lf 16040943787) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 10268876933) (lf 141300197744825) (lf 17248821441) (lf 10268876933)) (node (lf 12819095703) (lf 120960776175764) (lf 3375457) (lf 12819095703)) (node (lf 89464347826477860678565896) (lf 106390194929471084095537232) (lf 1835104) (lf 89464347826477860678565896)) (node (lf 1107989974287311014) (lf 62129856929839) (lf 1107989974287311014) (lf 1107989974287311014))))) (node (node (node (node (lf 141839281831940) (lf 35737953558569) (lf 13503521126143666995246) (lf 141839281831940)) (node (lf 1237015) (lf 178125984563269) (lf 3227907) (lf 1237015)) (node (lf 53328528793625) (lf 8191327264458147414166) (lf 3424615) (lf 53328528793625)) (node (lf 8560118005452542083208) (lf 9445746397716005191888) (lf 139654083887216) (lf 8560118005452542083208))) (node (node (lf 9740205143287027277828) (lf 12953526425) (lf 2023651) (lf 9740205143287027277828)) (node (lf 963857191877664914) (lf 99135754527527676485877768) (lf 3277079) (lf 963857191877664914)) (node (lf 123705863905425) (lf 14564384921) (lf 3506553) (lf 123705863905425)) (node (lf 792728653582860428) (lf 9076870068535266394278) (lf 792728653582860428) (lf 792728653582860428))) (node (node (lf 5435957261) (lf 35738356211759) (lf 2089087) (lf 5435957261)) (node (lf 10404368998033204142098) (lf 6241787981) (lf 3359031) (lf 10404368998033204142098)) (node (lf 11342749859) (lf 1567303803656044572) (lf 117658213859356) (lf 11342749859)) (node (lf 26941055115281) (lf 132506789404841) (lf 26941055115281) (lf 26941055115281))) (node (node (lf 1220629) (lf 140200551866543) (lf 70927023743041) (lf 1220629)) (node (lf 990878240020267148) (lf 132505178546321) (lf 3227975) (lf 990878240020267148)) (node (lf 127005875364007) (lf 69825498701911) (lf 1523770) (lf 127005875364007)) (node (lf 12416491669) (lf 1639371844329750572) (lf 12416491669) (lf 12416491669)))) (node (node (node (lf 2483101701) (lf 3825655849) (lf 140203773485287) (lf 2483101701)) (node (lf 47832446984211) (lf 1630279) (lf 3449251) (lf 47832446984211)) (node (lf 35736342732817) (lf 9076798001593970114710) (lf 3195245) (lf 35736342732817)) (node (lf 10994736881380318601250) (lf 15504007331) (lf 10994736881380318601250) (lf 10994736881380318601250))) (node (node (lf 110512261243017) (lf 1414164371881811994) (lf 17114783975) (lf 110512261243017)) (node (lf 13745439023113) (lf 110514274869385) (lf 3490073) (lf 13745439023113)) (node (lf 1335331) (lf 14564270233) (lf 3359103) (lf 1335331)) (node (lf 7449468971) (lf 9076870067985174806694) (lf 7449468971) (lf 7449468971))) (node (node (lf 10805715085) (lf 69823350956063) (lf 141304358953151) (lf 10805715085)) (node (lf 120407060603027) (lf 15906480325) (lf 3522871) (lf 120407060603027)) (node (lf 11611185285) (lf 14832853149) (lf 105564391079976) (lf 11611185285)) (node (lf 35737416572945) (lf 1925227) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 10268876947) (lf 7084410014100092207262) (lf 8657838145) (lf 10268876947)) (node (lf 86441664369572614550798358) (lf 14430134419) (lf 3244363) (lf 86441664369572614550798358)) (node (lf 57727112241189) (lf 140202833862871) (lf 1572928) (lf 57727112241189)) (node (lf 1343636) (lf 15906726061) (lf 1343636) (lf 1343636)))) (node (node (node (lf 11074183301) (lf 4362543129) (lf 111225898279995991999184976) (lf 11074183301)) (node (lf 87421443301523) (lf 127008023060679) (lf 3383707) (lf 87421443301523)) (node (lf 53328528744465) (lf 5973401673) (lf 3441009) (lf 53328528744465)) (node (lf 102816082649251) (lf 61029942616103) (lf 102816082649251) (lf 102816082649251))) (node (node (lf 918820095555379332) (lf 104466155389082) (lf 16577781943) (lf 918820095555379332)) (node (lf 84628054252200188107194376) (lf 8560262138234951729288) (lf 3178789) (lf 84628054252200188107194376)) (node (lf 11476983971) (lf 14832853203) (lf 3506559) (lf 11476983971)) (node (lf 12819226795) (lf 62129454243881) (lf 12819226795) (lf 12819226795))) (node (node (lf 14027071633) (lf 69823216705583) (lf 1153061708849987774) (lf 14027071633)) (node (lf 120409073868947) (lf 1712209) (lf 3350935) (lf 120409073868947)) (node (lf 30239724216359) (lf 15101304989) (lf 131952670539816) (lf 30239724216359)) (node (lf 132503030849709) (lf 16040960235) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 10537345173) (lf 96718788228421268288241696) (lf 141304358904001) (lf 10537345173)) (node (lf 10671579287) (lf 120960776290452) (lf 3490135) (lf 10671579287)) (node (lf 89464347826477860678582308) (lf 1144037465621479582) (lf 1638472) (lf 89464347826477860678582308)) (node (lf 1396149973103861782) (lf 1080994218401956012) (lf 1396149973103861782) (lf 1396149973103861782)))) (node (node (node (lf 22541129293829) (lf 12416639129) (lf 9445818464107210014928) (lf 22541129293829)) (node (lf 118208171548823) (lf 1646665) (lf 3244303) (lf 118208171548823)) (node (lf 123708011454623) (lf 6510288921) (lf 3375481) (lf 123708011454623)) (node (lf 90673421184014633310388236) (lf 13208364209916567142438) (lf 90673421184014633310388236) (lf 90673421184014633310388236))) (node (node (lf 1433745) (lf 1423172670715166748) (lf 17181802716) (lf 1433745)) (node (lf 7969714099905612644488) (lf 1794253) (lf 3457321) (lf 7969714099905612644488)) (node (lf 1351717) (lf 999920078253867162) (lf 105563317338136) (lf 1351717)) (node (lf 1450033) (lf 7584161833) (lf 1450033) (lf 1450033))) (node (node (lf 10134659219) (lf 106115691372703) (lf 8658083953) (lf 10134659219)) (node (lf 51129237069845) (lf 62128917192721) (lf 3522881) (lf 51129237069845)) (node (lf 100616656707747) (lf 1826911) (lf 109963377180726) (lf 100616656707747)) (node (lf 132503030833321) (lf 15772442795) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 1253525) (lf 1153027620231119024) (lf 141303419248833) (lf 1253525)) (node (lf 14966579351) (lf 52232775720983) (lf 3440993) (lf 14966579351)) (node (lf 101716168335525) (lf 106390194929471084095537184) (lf 139653010145376) (lf 101716168335525)) (node (lf 1107989974287310998) (lf 69826572574823) (lf 1107989974287310998) (lf 1107989974287310998))))) (node (node (node (node (lf 1204357) (lf 35737953558553) (lf 132507192090855) (lf 1204357)) (node (lf 30238247673875) (lf 13758963909) (lf 3252619) (lf 30238247673875)) (node (lf 53330676293663) (lf 9076798002144061571222) (lf 3457383) (lf 53330676293663)) (node (lf 8560118009301034123400) (lf 8302034753247350751392) (lf 8560118009301034123400) (lf 8560118009301034123400))) (node (node (lf 92919001325701) (lf 12416524441) (lf 2023635) (lf 92919001325701)) (node (lf 963870386419859607) (lf 114912455614661) (lf 3326231) (lf 963870386419859607)) (node (lf 123708011454617) (lf 119311441666201) (lf 3539321) (lf 123708011454617)) (node (lf 1062946280693907620) (lf 8781695141208057757862) (lf 1062946280693907620) (lf 1062946280693907620))) (node (node (lf 5435957257) (lf 35738356211743) (lf 1720445434923434078) (lf 5435957257)) (node (lf 102815008792731) (lf 7315529805) (lf 3424567) (lf 102815008792731)) (node (lf 11611185315) (lf 15101305051) (lf 1277980) (lf 11611185315)) (node (lf 62125695672361) (lf 128108608430249) (lf 62125695672361) (lf 62125695672361))) (node (node (lf 15944596496403) (lf 140200551866527) (lf 70927023611969) (lf 15944596496403)) (node (lf 990879889489035404) (lf 1761491) (lf 3342663) (lf 990879889489035404)) (node (lf 819750800968704162) (lf 53332690001951) (lf 131953878499386) (lf 819750800968704162)) (node (lf 1507492) (lf 1639371844329504812) (lf 1507492) (lf 1507492)))) (node (node (node (lf 78582687194285503361908741) (lf 3825655833) (lf 140203773452463) (lf 78582687194285503361908741)) (node (lf 47832447049751) (lf 179226167279687) (lf 3457285) (lf 47832447049751)) (node (lf 53328528777233) (lf 1777753) (lf 3211631) (lf 53328528777233)) (node (lf 102815948431523) (lf 15772442787) (lf 102815948431523) (lf 102815948431523))) (node (node (lf 1155085) (lf 12752216234) (lf 17114783959) (lf 1155085)) (node (lf 18143619768329) (lf 128107668906183) (lf 3522841) (lf 18143619768329)) (node (lf 11208532131) (lf 1008925627905540248) (lf 3383707) (lf 11208532131)) (node (lf 12819243183) (lf 1908841) (lf 12819243183) (lf 12819243183))) (node (node (lf 14026940557) (lf 34638576148527) (lf 141304358756543) (lf 14026940557)) (node (lf 120409073885339) (lf 13758931085) (lf 3359035) (lf 120409073885339)) (node (lf 774711505958748292) (lf 1843421) (lf 109962437656616) (lf 774711505958748292)) (node (lf 62126769446953) (lf 7315742763) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 10268876947) (lf 9371810785588483047582) (lf 17249067249) (lf 10268876947)) (node (lf 10805829787) (lf 14832836819) (lf 3342673) (lf 10805829787)) (node (lf 57727649128487) (lf 140202699612375) (lf 131954281152576) (lf 57727649128487)) (node (lf 12349374612) (lf 16175177933) (lf 12349374612) (lf 12349374612)))) (node (node (node (lf 13221666949) (lf 3825541145) (lf 111225898279995991999184944) (lf 13221666949)) (node (lf 100615582834835) (lf 14362935495) (lf 3227913) (lf 100615582834835)) (node (lf 53330676293657) (lf 5973401625) (lf 3457393) (lf 53330676293657)) (node (lf 1053937981860438178) (lf 1612349146718330950) (lf 1053937981860438178) (lf 1053937981860438178))) (node (node (lf 918828891648401540) (lf 35738222026797) (lf 16577650871) (lf 918828891648401540)) (node (lf 88520954929301) (lf 8560262142083443769480) (lf 3195173) (lf 88520954929301)) (node (lf 15235080355) (lf 14832853147) (lf 3539327) (lf 15235080355)) (node (lf 16040452267) (lf 7047274569) (lf 16040452267) (lf 16040452267))) (node (node (lf 14027202705) (lf 69823216672799) (lf 1153061708313116862) (lf 14027202705)) (node (lf 981871590655615122) (lf 62128917192781) (lf 3375425) (lf 981871590655615122)) (node (lf 56628003282983) (lf 1810637) (lf 102266124582956) (lf 56628003282983)) (node (lf 132503030849705) (lf 15906726115) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 10537345173) (lf 96718788228421268019740704) (lf 17248952545) (lf 10537345173)) (node (lf 12819095707) (lf 118761350267028) (lf 3539287) (lf 12819095707)) (node (lf 89464347826474012186542088) (lf 1144036915530088606) (lf 131954818023496) (lf 89464347826474012186542088)) (node (lf 1396146674501730326) (lf 1957999) (lf 1396146674501730326) (lf 1396146674501730326)))) (node (node (node (lf 22541666164741) (lf 106115288719513) (lf 9445818464107210014896) (lf 22541666164741)) (node (lf 118209782145171) (lf 44535120453641) (lf 3260687) (lf 118209782145171)) (node (lf 88521223381137) (lf 5973286937) (lf 3424633) (lf 88521223381137)) (node (lf 90673421238059478307602444) (lf 131407277777063) (lf 90673421238059478307602444) (lf 90673421238059478307602444))) (node (node (lf 1433759) (lf 1564735) (lf 2097388) (lf 1433759)) (node (lf 7969822186296669536392) (lf 1925339) (lf 3522857) (lf 7969822186296669536392)) (node (lf 24741763391523) (lf 1810525) (lf 109961363914776) (lf 24741763391523)) (node (lf 35737416622121) (lf 62129453998121) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 10403094675) (lf 140200686117047) (lf 8658083937) (lf 10403094675)) (node (lf 33537319477269) (lf 12396644407632368042000) (lf 3547567) (lf 33537319477269)) (node (lf 127004935774371) (lf 53332690034775) (lf 1490998) (lf 127004935774371)) (node (lf 132503030833297) (lf 1071986469458690218) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 10537312389) (lf 1153027620231119008) (lf 1157564758318907584) (lf 10537312389)) (node (lf 14966841503) (lf 1540282755513507910) (lf 3490145) (lf 14966841503)) (node (lf 101716705222823) (lf 106390194929471083827036192) (lf 1884262) (lf 101716705222823)) (node (lf 1107986675685179542) (lf 62129856897071) (lf 1107986675685179542) (lf 1107986675685179542))))) (node (node (node (node (lf 1335443) (lf 4362543159) (lf 140203907735783) (lf 1335443)) (node (lf 30238650343447) (lf 13490495621) (lf 3350935) (lf 30238650343447)) (node (lf 35736342732825) (lf 9076770979996205891734) (lf 3539303) (lf 35736342732825)) (node (lf 1400875) (lf 9445746396616225063072) (lf 1400875) (lf 1400875))) (node (node (lf 110511187370117) (lf 864792845495894168) (lf 1859795) (lf 110511187370117)) (node (lf 963870386419851410) (lf 119310502125765) (lf 3375385) (lf 963870386419851410)) (node (lf 123708011454609) (lf 15101272265) (lf 3187075) (lf 123708011454609)) (node (lf 1062946280693858444) (lf 9076843046387410583718) (lf 1062946280693858444) (lf 1062946280693858444))) (node (node (lf 5436088337) (lf 69823350956087) (lf 1720445434923434046) (lf 5436088337)) (node (lf 120407194837147) (lf 6241755205) (lf 3473719) (lf 120407194837147)) (node (lf 11611218085) (lf 1810651) (lf 94569274638376) (lf 11611218085)) (node (lf 62126769446957) (lf 131957033582760) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 15944596496389) (lf 140200551833775) (lf 8657969249) (lf 15944596496389)) (node (lf 2080595991) (lf 1794259) (lf 3490121) (lf 2080595991)) (node (lf 1035923583082487970) (lf 69825498701855) (lf 117660629778496) (lf 1035923583082487970)) (node (lf 1507476) (lf 16175177963) (lf 1507476) (lf 1507476)))) (node (node (node (lf 11074117765) (lf 35737953443865) (lf 1974385) (lf 11074117765)) (node (lf 10256777031044749778962) (lf 179227241021511) (lf 3482023) (lf 10256777031044749778962)) (node (lf 53330676293661) (lf 6510288983) (lf 3285391) (lf 53330676293661)) (node (lf 129204227498147) (lf 128658297348258) (lf 129204227498147) (lf 129204227498147))) (node (node (lf 15944059559941) (lf 12752216218) (lf 17114783927) (lf 15944059559941)) (node (lf 84628054252200188107210772) (lf 8560262142083443769540) (lf 3195163) (lf 84628054252200188107210772)) (node (lf 11476967587) (lf 6376104027) (lf 3441023) (lf 11476967587)) (node (lf 16040468655) (lf 7584161895) (lf 16040468655) (lf 16040468655))) (node (node (lf 10805715081) (lf 34638576148511) (lf 1153061708850118878) (lf 10805715081)) (node (lf 102815008776339) (lf 15906611405) (lf 3522875) (lf 102815008776339)) (node (lf 1368103) (lf 15101304989) (lf 117659019165736) (lf 1368103)) (node (lf 62125695639569) (lf 7449960491) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 10537312403) (lf 1581121) (lf 17249067233) (lf 10537312403)) (node (lf 10805829783) (lf 14832787605) (lf 3359063) (lf 10805829783)) (node (lf 57728185999399) (lf 140202699612319) (lf 139650862661696) (lf 57728185999399)) (node (lf 1499191) (lf 16175177901) (lf 1499191) (lf 1499191)))) (node (node (node (lf 13221798021) (lf 12953526455) (lf 111225898279995991730552880) (lf 13221798021)) (node (lf 118207768879251) (lf 15436677319) (lf 3326217) (lf 118207768879251)) (node (lf 53330676293649) (lf 6510288969) (lf 3482023) (lf 53330676293649)) (node (lf 1417261) (lf 1612349146718330918) (lf 1417261) (lf 1417261))) (node (node (lf 148437157003280) (lf 35738222026781) (lf 1693423835615526968) (lf 148437157003280)) (node (lf 119307817394327) (lf 876621) (lf 3375401) (lf 119307817394327)) (node (lf 15235113123) (lf 14967070875) (lf 85772107743256) (lf 15235113123)) (node (lf 12819226791) (lf 7047274537) (lf 12819226791) (lf 12819226791))) (node (node (lf 1204243) (lf 140200686117051) (lf 1148553160883421374) (lf 1204243)) (node (lf 981886983952621714) (lf 53331750395921) (lf 3440961) (lf 981886983952621714)) (node (lf 56628540153895) (lf 14832738461) (lf 1409068) (lf 56628540153895)) (node (lf 132504104607919) (lf 15906726059) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 10268876933) (lf 96718788228420168508112928) (lf 17248952513) (lf 10268876933)) (node (lf 14966579355) (lf 120960373522580) (lf 3195229) (lf 14966579355)) (node (lf 89464347826477860678582280) (lf 1843297) (lf 1753174) (lf 89464347826477860678582280)) (node (lf 855785096552431766) (lf 62129856929895) (lf 855785096552431766) (lf 855785096552431766)))) (node (node (node (lf 22541666230281) (lf 101717107875993) (lf 8892402629997261095088) (lf 22541666230281)) (node (lf 118209782210711) (lf 48933703852041) (lf 3326223) (lf 118209782210711)) (node (lf 123705863938201) (lf 15101272279) (lf 3449251) (lf 123705863938201)) (node (lf 130303739125925) (lf 131407143297191) (lf 130303739125925) (lf 130303739125925))) (node (node (lf 11678236816) (lf 35738356244535) (lf 2097372) (lf 11678236816)) (node (lf 7969822190145161560200) (lf 15705260236) (lf 3195179) (lf 7969822190145161560200)) (node (lf 1315075282931302404) (lf 53332555816989) (lf 117657945423896) (lf 1315075282931302404)) (node (lf 62125695688745) (lf 7047028777) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 10403111059) (lf 140200686117039) (lf 8658083905) (lf 10403111059)) (node (lf 51131384569877) (lf 12396716465226405969936) (lf 3195205) (lf 51131384569877)) (node (lf 127005875314855) (lf 69825498701915) (lf 109963645616186) (lf 127005875314855)) (node (lf 132503030800529) (lf 1941613) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 1286293) (lf 1153027620231053472) (lf 3162371) (lf 1286293)) (node (lf 1318945) (lf 1540282755513507862) (lf 3514795) (lf 1318945)) (node (lf 128105521160357) (lf 106390194929469984315408416) (lf 1966192) (lf 128105521160357)) (node (lf 1107989974220062870) (lf 69826572574767) (lf 1107989974220062870) (lf 1107989974220062870))))))
set_option maxRecDepth 524288 in
private def p2053708 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3bc05e449d880a0e2424e4655880a0e241d146538642166a328c4070856113c07e8450818f031c19d448582a6054424245e7822a067405884910a69170622485c106f50a0614082f687630b641d885e68c9f0b641be40a1860e0c0407d805b0141193603d82f28c970b941784649871210a2323c34705e5078614381e08c8b0d1c21f45af822a16ba2f3c4610bcd190e03886418102002231fc43d087e0fac255c347095518f608480ae8c6f14ac0ce462581060d6c18144ab86aa0afa0efc1b1026606520eac1df03a909662328636843b051c0f241fb895613f4057862506f5058e07780a080cf0bc417980150511007600e80670165026610e825903f207ec0b180988993132427382fe888b0d8c222463b813a0bac2e7459f8bee167c29f4639810e18e2259c17908ff11fc259413d827a05440b944b3896604fa31cc24f03e518de08a82728387070c0bc463587e20afa28bc5170afd18ce1f7857e8c63085c0f24621803e04440594611821a0dfa275c237021e09ca005c173001605da1fcc003090612641fc84ea8c0300840ba457b842e079a1b0c36106f515be23884790af515a62b4856e8b1f0eec0e6858f086d15b6300856f08da15b2300c47108ee160a2f5c14b03d916ce1d983fb0b65178e007814c8b970904303459d8482067229fc3fb088d14f601b84e3051d04c609884288a5303d407e833a8227007c08980b28a3300841de81788413082405980af003e184228bc3ed057d14560e086008547008418c82a2893f054c0a886108523127c148450b81e6017c05345098c5e0afa282c5050b3a14f2282c313063a14fa181c303060a10c414b44ff859e0b2c17b43a989a608ba049c261045901861748093019e018219ac33504610e961d284230751134e069800889170c5c24544a589a6129224bc4d3092d138e28c84e289ef14a42f140038a52000a279c5290a15137e29484f689bb14a426f44d18a521342250c529094103ae26e80ea897b137425e44c189ba1302273c4ff09e512c627f84e687a3145c1e8400d8a2e003224dc5170a29123628b850487a314241e840eb896203aa01bc49b006d0036246800c89131224006448b8772122a296c4310bd5143617385ca83af0cac0eb41b5836a188224ec43105260e82240c49d006d000e2408002899f0eec2bf44cd89ba133a1cfc52d099907761cf81fe83a707740e9803e89d306341164403831e04e215cc2b9080613a4294850c8c5f0644116450f87ae08b2184c42d08ad0c0e1818425061112d629484b4893b143c24e462d866a08ba315c019056918a604b830486670fd4223425b86660cc4180425984b6096401f462784ce09a401f462581060d6c1824623886a10a2310c3d90329187e0c681388a4f0324070447f8a4e11fc00144958a32125230ec38b0851186e17b82f905ca0cb230cc22103d9185e28f859504e508ce0ca82328c2b0c841e6461385ca0c8417945cb868e0cea1a7c34f064e0be20dbc1fd03f606dc2e5451d8382130a245c46705b210dc245851c8c23021c04284848c1f056c2dc451f811207ca254c51f095112b604485fe89231244256460d838e084c3064499893200da25dc07f03cd123e24784ba8c1b11a4261460b82be07e2304c46b021e130a25cc51f0971181e11b860689d713ac15c4607820e09ca302c0210165180e16880e48c0308d4138424d82a609340f845ff886e02bc2fec523095713fc255458d8b1a12a22fdc317086d0a8e1de82d9054517e618e84368bef055c0f845f5848e118c13845f3868e17ca277c52d09dd17ce17382f68be310c417284288bdf0f9c20d45ed880a0e241d04099813200fa159c2e705e107560ea803e83c301e417a41d7804e0a1c15941af83c2075c01f405180a206bc01f45eb8526173c21383a68bd309440f945e787f6104a2f2c4710879178e27482b88bc308fc11545df84c6099401f45dd84a215ba2edc18d0461175611e822e80eb01d41e6c35905ca0bca0cec363089103c6117823101e2175205dc32b00ea02ea0ccc199033a0f340c545d9884e0bca2ebc18d034917560d9803e8ba705140f545d1828a0792247c48f0a41173e1498431060d0e7e1cf84568b9b097421784508b9703c401f45c9828607922e3c3ef087913ee17382f289170dfc24584fa8b1f163c13a44af8a5212ba2e2c06b03cd12fe29484be8b87051c2ab456988de15a22e0c52b09f116fe03d81e68b7b094422445bb806e0ae424c852909d116e60fc81fd01f2028a2dbc359087d16d61bd84d909fb13fc27e45b3882a111429585108b6301c40f345038a3e140a265c491099514ae296852a8b5f083c13a44c3898609da2d6c2710987163c21b44938a3e14721c9c4d509ae124c24584c30a5614740f88447072610da2d5c4370b530e5c280851a8b4f03cc02f80a08b4b0d8c1bd45a385ca0c122d0c3590881167e29784c58a3e1312278c51f09e1167618a85708b370b94180459980da0ba4179459780fe07aa24fc4e5090f00dc243849e8a0314b4280459589aa164e29684c28b230014003814c8b1f14742c6c51f09ad12160018037090214a424c44838006121424144db8922136a1e1c0030572120c28c84ea830b0f0c0af81848b1704bc004458982ae0e5a16ac2d506820dfa1aec33f06ba0dea2c3c30f063614fa2c2c3af0afd) (ReplayFast.packedGroup 6 0xbf4046853c814f01c40f54093814e02f2027c23f0bed00e603f81e7043608641ac842f00fe165c22080b7018e0fac1ea83d70852024c17282e900720cb40278017029a04b40ff82690222189a027c07f06b2165c05b84410436031c1f5842f07aa10a41eb809300720ba4172843f08de013c30d403981c2039406b800f0071031e06382be816f0d6421f846f0882086c03f84ff05960b4417282e90c360394027c0b7009d031e2178359087e11bc22085970d06188403f82bb05ce17cc1f98131002e068406380e481db07042a940b780fe0d3c1348261085e188402980b7025203b417b811181ae012a076c42f05da165c098811080a701fc076404f80fe014c02780ed86b20be2029c5ad00fe10bc07780ed03fe0d642cb844101c604b40d085e2809f10bc05b832d00fe0d3c3108129009e0dc4173833105ed013e01d842f03fe16b403f804f02ce04b40f5404f80a6013c0ee432d81de028a109c2130a96085429d42138426084429c4111885e0cb41ac811108810cb625d821b00fe10bc32485b5065a0d222dac42f0c92165c25d821b00fe1884255864905ee005c14280c7857e031c094804b019600222d6c07f0d35035e17482e701ad07e609681f88aab012c078436f847e19b2063c36f018d15262aa86990a91012e071804b01c10e7623685c6856316d413941dd885e07fc22b81dd073a0ac2088c11108510ab618582ad052d145e28b83e70afd16960e683bb0b5905661dd8550828f07ac0a381e68273056409c4311862216920a3c147044d1326044831109910bc617886a9850a0afa353c4270716197a2a9c1c70aa51326264851e8d4b022408383a88c4b0ba416445e98a56164c31285e88cbf0f9432f467780f219da351c01700110ed61da8572871f086430540f3843210cc079413787b604dc1c7405d845e08640f281e70b92004c02e80088d0b051c0f545e78b26147a073c59301ce07ca232c4650bcd087e105821e891f0844247441b8866106a2f3c3110bcd077621781dc8ceb08040f2448f88d219d21dec215091d078619581e0874311ac1d0409d886a0272166c42b0d090a6e14d83bc80230b34008459f877605da2c5c415082e0b1416e4077843618cc11685c503ca01dc2c5411187aa0e3a080c101022106560cb83f307ae08c406a8005000e01740ca446388c6167a350c0c10675182e219860a8a8f0d5c2a3814b028a002234fc13b03c904460888498813b0bac04e83048d3b00841df817887530ea413a469b8432079a34cc2190439125e24b84ec8d2f0fac0c881a48d2b0fc4220435f86be1122349c52b0a7d01ae03581e88c8f0b9c32345bf844a16fa344c10f047209ca2cfc203048e167a312c6250891035611680d504610fb61f686888d2319a42ae45fb8ae6124c2fd40d581ea03522f5c0770bd50e5e0ab83b7072d175e0a285d6807300e401a468f8016008a346c14b03d5042e0e5810b04e91a2e0e0823904e1004600882888d130f9c15f4663848e09042ac421f8b2617da04ac2c9002e0bd2012c21f012a00ac012807b03d2050c33382c8812b025403d81e90cc6050c004409580d6025405e42e385c60ad2343c239023906c61208562826706c4099465b84720704304411d8422070413b40b7816e04720dbc4330cb5047605c811d036d19e603f83cc8837001c33c43a1877e0e82090c121023200fa0eac23d04e501d61918074830b07540c240558836015420e468588160e241d542a785e60a9c17b468388da10fa340c57f07730ee42b9467f80be07fa33ec347057d19ee1df857283f70cf40fd447388e216da0b2c4730526101c1e081648cf305842dc4675839a19d233bc28705f119d61dd84c28ce7101c1d143e98c5a0afa1f2c2f1002a0bca1f1c38907d10b0e1bd82c306f90ade1f182b707c913261b184c88ce3081c11f82708cdf04543064045808a105a308c2db0c2119b6106851e8cd7005c14440df844616fa06ec0df01ba0dea330c1f90cc207da334c07b0c65199e17480088ccb11dc21e4635843607a2319c21b03cd18a611f84ea8c4301fc2bd426d888609b230fc2210b91176e04185fe8b3b05742ce43bd881e0ef42a845198a320d642b4c56908810ef62bf83bd0ae50b3e21e82cf087d173612881f08a3303342ed448f877617e4247851889470f9c21e448185d618a2048c48109460242206c581048e15721d0c2110bf5059621583a507420e2c2e6840d02c916761c581410c3d0d261a482f287d306441f4840507b9163e234858e88c3118429f458f8422163a107c20f0c4115be232859c893b0f0424e456987d618d20dcc56f0ad101b6319855680c301b403041b3884606cc0dc83dc826704cc0b3466380ee05240f440a78cae029a31ec1910461163604483110c790ea62c680ae832b05340f540d381a6001c00282bd075206541184661886a017a156c30b055a0c12307c3df088107f6003860e81f30a2417b407d83fa03e40fc406f8a8a01f4037435782860524004434986ae0d2415f42c985ea0bcc164828888030ba402d82f681e7057c0fe405f80be03ca124c2490802111a037c00900de151232fc2f300e200220cac1b30329197608a820f016503ce07980a28cb705840fe40b380420c64059465984461712206c42b0819026621980988c7f18fc2aa440d881a097c2284657817e)) (q (ReplayFast.packedGroup 6 0x15120d7c31f0b35045e1bf832f06f9041608281170931015621383c7065a10740d78054821b04342b9837506b201fc309856b08e607242c0800d0aed0726310855c821b043410084ba821b15ac06f856b06ea155c18b8473070e16b42c0847306f204341ac862100fe150414d84370a4a146c2ae800d010e183c290849b0a4612c416c83b1082610641ff81c50392153c14882e505020a821c3c57f06f30d6423b843e86eb177c2b5425580fe0bdc17483570b2d040e24281f4810f040c12a8086866f0834084848a82cb0b940b2833686e30074104436785ca0cde050825f8c8e0d9a014c22300f600a42ca4123850e020417a40f7866e03dc1b8403d807a097c0d5812308a90d9e1e282b681d70b9418f82f281cf1a3c2cf4087810e039c1b380ea86c301ec17c435386a617c21a1c10306c10b5e17b84ff0cd607aa163c3bf042a180215bc2e50642081a119c471059d07f618f864a8147028c02f803d046507a617282e9084a08641ab81e900f607f4321408d869a0c9c32f808d05f105860b0838b074a0d22159c35b06c60d34193847505c20e0a147c06303d50a0e1a68475087d022e1e0808a833308642e481990d35081e14984070b3603ec1b941998b6219020c4c3470565060e18f857c82e30c3c2bb40bd875a0edc05e84ce82d70ca4020834d0d460be206dc21108d2169205fc65701b602fa0adc15b0286060a0aec3750709048e1988370821b119c22e858281b7048c01f408d85d20a1c004408b871605741a44069864e0b841c340478652191a020c329069a1662006c00d04a2158c221823d048e11741878041081e011c1b180df0a82083404482ff09de13c427c851b0a5e10dc22283bb082215441be85ad02121512023c377008710fc21e850f095501062b5804108ee15fa020c43f087a18b428b40318ad600be06f8540801b0034103820b041a08042b585510b9215042e2807b0012052430c400d88ba1324017851b061e067429a84cb03e210dc00685510b7e1502017c45d0c6d00360a8815302ae053c22e820b09920d8c18783ad07760efc0b6816b02e2067429a85330a6214ac26684c109ce13f417f808b011a0bf4145828f071213841fa84dd0942000c0188283008e00bc19f8069001a0104021837c805f137c25f84f3005e13da023c5c1008e0de2017c343005e122406e80db045606640c482b707a100c616b82c300620de408682c700d212221ccc089010e00dc27183988c2f12140ba4595824202fa098c01f0261001e002800700e2197c17b83270511145611f86168037073c00d81788407080c11f804f0b2a1452305c2350cdd096e1e2829304b518161b483828be311bc21f43b388da16da180c46f0841049e216836b08a5012e066804a823711ec093811b07650abe17283c505260c041d282ae8bdf11642104451878e1142178c3c505ca0bc22f6c07b0ba5063e0c783eb034903f61d683b701f915f62a5855286730ce42144431842a15f2157c2e1064e0da414984310d520aba2f4c2150c090bc6149830085d70bac17845e3869a10ea2efc4790841173e23481cd0779167632382f306e60d32210c34d087d0ece01f81af080a1082178c32705e105561d981548af30c942ce447d865619da1bbc37708f90dce1bb837286e30ddc1b84385870a15e21c1c3830af10e1e1c385788247048c2bc4127824e15e208dc11b0af10da61b48578868b0d142bc4125824a15e218fc31f0af10e061c0857885c30b842bc436b86d615e21a8c3510af1047e08f857886a70d4c2bc447b88f615e2194c3290af10d361a6857888eb11d42bc446f88de15e223cc4790af10c9e19385788b6b0f242f74349878a0a4c1a441d981021a320e8c2230bd503c60ec81d1007d02861e282930141012e02580f101c116b611084ba8b3b0a4c05a457d877e17e2228c32d089d0f7611c860c860f0c8420342f189560bc2135c30707920f720eec38b035b0e9c21440fd878e0156228844f083a015407e85df035a189c135419380f6077209cc1930271155616582f88a33001c0c6851901a90e66146839886030c841804391838a105202ec39100b904de1c881368aa717c42be40bd817a15f2156c3910559152e353857c8a7b17b42be40f381e615f21c7c38f0af914e6305857c8a5b18742be41b7836e15f224ec6490af9106e20d857c830b06142be42cd859a15f20b2c1650af90f8e1f1857c886716742be4431893a15f2215c6550af9109e328857c813302642be440b8c7615f2204c52d0af9101e2e7857c82bb05742be416182c215f2149c2930af91016204857c87fb102c2be43c9880a15f21c5c38b0af9057e0af857c878f10ac2be43c5886215f21e0c3c50af90eae1c883c8874f10cc2be43a5878215f21d1c3ab0af90e261d2857c869f0e8c2be4349874e15f2196c4070af90c1e1c4857c85330e4414c42ed87220f1a14bc391052d0bae1f3843a84d311c421f4253841a021c08185fe8427085421b41dd85ca0c8c17941ab885a1142099c5b10b9200240a4808103d9017603b822f045a0174099866082c703242aa40b585d6025c183405b816a016c0b14167884e0e34178415587fa05541cd4131839e05da094c2510bd1044610082130cea16c41ab40d7821e08e413b40c784a608a40d58446817b10ac33940b785760af41f9408d85fe) (ReplayFast.packedGroup 6 0xa404c42db823e151214dc147044e05b4321427d830e0de2014c03b0051063e195802482fb0b9c14d404f831e05f4027421d84fa087432142d982ee11020a0c2e5060d01e603c81e105ea02540088140858b019405740c3818612bc24c42458342171412280088543170c2a8429f84fe0bda14ec2e705de077a14dc1d90486199a13fc1a103d6045c333419782421a8a035c1f500d5011602285568147065c05140b7832e02da086c197021909f6342855684f71a542ab418f831e155a127c5ed0aad09162f5855683a307442ab41d983b2155a121c5190aad03c60788556843b10cc2ab420387c6155a0fac1970b21077e2b48556809f013c2ab4147828e155a0edc63d0aad075e34b855683a71a642ab41c389d2155a069c19701a506e60cb81de836b08742ab41ab8a12155a0d3c197036906960e98556834718bc2ab41a18ba6155a0c8c1910aad067e0d08556831b0fac2ab4177833e155a0bac19707e5055e0c68556829b065c0a64035832e00d20a5c3f10aad05160d285568283069c2ab412787de155a092c1410aad04860a28556822f052c2ab40e783b6155a025c34b009502b600f81c28153022418a80af0bce129a047c34d03d60bcc27f814901f101562eb8556809f0e34201404786460b942cc83e5001100f60d1855680630f142bc82930782022c0eb800880030fec000400b807a00c400580450aae080c2b5404580f6174c0b581ea801700c42b5803d076e082c0058437061e013c2c984d50c5201d201ec541076e082c005843700620c3418d8431062a15ac17585730aee118c197403184160edc005843701be150418d85de8047048c004400b8a3600f400581570416164c2fb823d0b9a013c018400b82ae082c28d85930b9a160400580230416146c2c9804f0a7611cc29b40238016055c28d820b0b2617dc11e81f500020fd402281ab0b6e008a022c1570416146c2c981f5011217dc11e804f00020fd4022835b061211c42b34045807a0c6c10581570a36164c1db850103ea1734126804f0a4613f429284bd02ae05a40f784710ada089c02280ad0d3e05d2022c1570262193c1cc400b807a082c28d85930bee093c11e815703ea1734126804f0a4613f429284bd0a0200041fa83b7008e14ec00580890636159c0d580450ad9011e023803d0416146c2c985f7047a148c27e800107ea11c40d584550b0e0d6c2a0810906f60cf413440478416146c2c981570b9a1602022c10902ae0fdc09882d5073216ec16c8116807b082c28d85930bee055c0fa85cd009e00f42ef823d0a76002c04481b9024e159a01ec20b0a36164c2fb823d06020a6c00540238a6e02242a1400b847e1772000c00b08b20004210400b8046055c1db820b054200f40058176807b0a84011800105c602a40ab83b70416011c022851b0a42140424d839b007a105c14e80e7092e162a022c2a100020b8c0548157076e082c21b85890a02144401e8415082e0b1414f8044808f008c005c1cd0ad60b8c00081250376002c11e847904fd011616e849701cd00f60e78044804715fc00082e30046145c03d804680470154000c00100460b8a018c581007a15aa011c0a90061002e047820b0bed0006105808f0bee11ac028831705c602a40ab83b70416091c122824300020e6c283850109b612f4288800b024215fa005c1cd082e002c0bb82db0046125401b4121824207040e5c557073a1602090c121027f11b42c0412188d6171c2db85570233035c2a24001811e055c1db820b0b1207d428384bd0001023e1db84c7091a1622000c051062e0c3c14684e5094a091417180a9011e0004121848704160edc0ab81cb001605cc27084b508d60e5c28384db027e035c03ac57700ea1512028c349066100f62388269044609f413d81210232014401e4331876e082c21b846b08ce0d42150c3b7054212da171c54106620dd4171851b070e0c3418e831505d715fc2b9857708ea0d3417282ea870f0edc10585ef086d0cbe197858086eb0cc41db820b06360d2421b846b06a311742b5858104d217941a385168693055c1db85a88663055c1db820b06620c6c23385aa86630edc105837508c611a419885f9086e16042b9830d062a0cbc2bb43318542146a192c48709d90b8e280839685c3119c1c84233885204dc118416f8b8e155a0b6c5d10aad046e2f2825708e208cc287867d087d03e6193834d01f101a61a6844080ab11d42f1402782ae0eb401384cf0cf601542c0800d05c205b42b5847b023601a41a885b5068a0afa034c00d08f601a20b6c02700aa16040b6800d069905b601380550b02003433d832703de1034267816d02de0eb40ab814f05c602d417982f9084a10ac35442e389f602d6031845f00f601fc2a08545062a1a9202ac4cf07760eb40ab846d00aa114404dc517066210fa013c157029e0e1c1d684cf0cf615042bb83c9064a0f141a48389016a10241c584050012026c01382e3007d0e1e0a7815703de02a41c384cf0cf615dc157832106cd0f2633d82930aed0a5621583c9078a0a541c443d1878e152c17c84fb069e0ff435443b18cce197a1c3c3bf075a15cc2bb84cf05260cb41c44383871600221bcc25104510bae170860505d50cbe1a6864b085a0dac237859b054a0e0a150c5010b110a6e111812508f209f2140c2e50c4507262b5857f06f2))) (q (q (ReplayFast.packedGroup 6 0xc9c141834d00d2133c2bf83df039a10541fd857d0a9615dc18a80b7074e06b404f804d0132040414e404d869a0c9c2a582f9009a1aa205bc57704de089c2ae80b503cd01862a880350a82117c05b851302320c9c141834d00d2133c2bf83df086e073420a831507f6018208cc551006a150422f831b086e0eb41dd82dd099e03642bb83210046028206cc00d0232157205bc551006a150422f84c50a0602dc18d8437075a0eec16e82e3099e157401181190aed02de2a880350a82117c1938283069a01a4267857f07be10dc0e683150aee15f400083fb0b6615741ca835b086a0a2c32940618afa15da01ac69100c20cac03d864701b20a0c1a680bb016e064c23e85d9050a1aa401a804d811a01a40f583d3025a0e8c154834e806b03b4123845f05da0a640d9827504e203fc11c8165006a012402682b48367091c26a821f0aa103661238061065601ec323845f001a15dc0c980d904b61a2426a85930bee1542030c32b00f6191c13781a10c6607640ee808d00120d5412d82bf031a10f412b8551057e063422f855d048e003403084eb046e002c26a80d7012f0e7c13e4061857e09bc2bb8563012e01840d5826d04aa06cc0ad426580c6026408380ee800b0014312400f8aba003c2b541af805a05840d741d583aa083a06cc14101b20bc2131c4770c8a103c28b866484c303cc2ae425f84ae10fa12ec45f0c0e096404c8235034103ee172831f02c200b40ad830281ef0b9407b40a185ca050417880a101f6191c12a40d981f60952019c0d90065038e071854484b70d642a2407380e61512066c0cd0a89032e0658544819303242a2425788860dda12ac44306e5094e22b85808493113c2c0420f88a61602106c2630b01081e1328580840b099c2c041f586da16020f8c2570b0107be2258580835309742c0419b889a16020cac32d0b01062e1308580830711c42c04163878e16020b0c42d0b010576217858082b70c842d1404b8632012a05ac247016902a610680a8824b116c349404f824a013a08fc3bb05c1046e22f8248821b081428a41058636182a080c10707b903f618d8252800f0ba400340ef863a17a2072c2150d39038622f85ca817b08640ad4015817a005206bc3e704d5035618e8572818b08442a840bb86520d8205bc4250c99026e234846b050615fa048c5770502157203fc35504f501d6237858080b30c6c1088059027607ac031865d041e058202cc69d02f2007c0b0404b804202cc0588059012100e619082e5074a0bc4149840706b6020c1be80b105a618aa016c36b0b01003e10581c1001e00e4141857f08d200b42b1800b0ce208fc26a80db0b2614ac0f881f3069a053c02581830aed012e186836f06260bec2a085730b7a01ec2c084fb05f20f4435482a9059900b60078039050615fc0e0820b03de05a40258581081a000406d834d030601a4186802d0aee02dc0ca80b50aa9012e141835308de10fc167804b0879003e11c800f0a8900e61378039002a0edc1dd84cf078e0cb4236844f013603f201cc1c1004e158c235820b03de01d429284db04e2035c20680390a8901d62b1846b041605a41d084370ae60c34187831b0aee15041728679032601ec0f0834703d605340fa812f01a9009e235820b001619c411f84d509ae164c24981f303e20e8404180270ae610dc1878053828215da01cc039076615fa01cc443081e00e415e805280730d6403f85a10072180c0ba40538b020d4c06c81ef02d2014c08d856b0976168411385170a1e01d411e830f01b5014e2c0856306b20d4c22082690a2e15ac11f80db061a0c3c33c857680970d140ca402d8416160400a81ef021a0a0c0e0840d08be15fc01684d509ae164c2958493086e11240f980ef05f615da016c10d0bea003e03f8359021a09bc11a85630b2e168425d843f009604ec1ef820108b2145c207803901ca0384293802d001e0b440628009057e00d409581430796143c024804d0aa208f408083cd00a60044082837704c2142c05d8226820b11bc0ae41018776071c186858f086e149426084bd033605cc0d4818b097e040408283290a8100e61ac826f0b4201fc0258517081e10fc25d8163023e095402980b90702089c01c8376823f03fc03f804b0a2e165c35180170596050c09782890aa208b430a823d0aee163c18a830f023e1502061c0c7018608aa0eec27f05e50596072854482c30c9416f40298c42151200ac3bb0afe0a0c00a856b077615fc1df8573076e05a423b816f02ca085c01480230af618c420d816082cb16042ae8165001a0cac03d825f0aed0586040814c8047058417283210816008a0b2c55d001a15dc190816480530cac01440478696151200ac3ad077e0edc1dd8015008e15cc2c081198afe0e9c0b4811905ce0d1c0ee86430be60a1c220806d029a07aa08cc283061e0acc22f821107da062429e849d05160bf427a84f109b614bc2b7856302fa16840e0811883130fb415f83550881027e17381ac808f00542c083bb0afe15740068282802b0eec1db83bf002a15dc1e285730afe0b9419082af040e096c1b3852d008d00562bb83b707760efc1d385730afe0b941418321060e0bc40b082b70816027c2ce8189002a0022171c027048e07c2077c07f01d502960af83a70b71016e077805b01d6029216ec3b70aa1026603f85448053) (ReplayFast.packedGroup 6 0x15440e6827f00fe00cc15f818d0062110421e802b067a122c2b9832b03c200240138563035608f40cd81ef0b1e12040b84027846e009a019c07f068e17cc27d832b03b20a22008c0990022052c0c682bf004a10e42f981eb032e067c06580e2805703fc08781150a8201cc01581650882067c0f5402b821e096a012c43d087e0b3c0c68047057d008e17283210246059c1d84021803a17f421b4017832a0922008c25b088100160028007840204cc0624005804600ac002825b0132001c18680d505f215042208011002e0b6c0b240078132096c22f826f000e10fc22082d703d60ba4173817d02760d5c1f680ed0d02095c21b852509b612f413a80ff02ca004405d85410ae603942a8400788be001c04c825b05061a0421b852509b6108401082e904fe07ac1ab80ed04e208d42b1402185ee0bcc008838102c9001e04c825b0ac6008400385410882005e12d826f002e0b9c21f83ed04ad005e04c82f705e613fc008828902ca005c05c81ec8043117c26a852b033a15dc17282d70881001e12d826f04b208d4220812704bd0016015802308be0014003867b004a00cc21b85250a46136c24884bd09fa042c01c803504fe00ec08784eb0b1e09cc13a8565037606f409380210a8218cc2ac800d0ac20c8c03c82c88043043c22f801d004202cc0f580b101ba04ec0748363058e127c025403b85060d3417983290a82041c070858f0ac900e62af84eb046e0a0c06d85748067001c012830d01aa150403d81dd00660d32012c67b08be0152003c45f000e017426b8493004a0a0c1a68681086e03542b985410626064c2bb402588be001c02e84d709261354295839f00720c3406a8317061e15042af854d0ae2009417281290ab500e622f835f047210dc2b183b9076a1a042238449045608a4063835b0182061c1e782b90a1a035c16082be800f117c0038283024e15442b182a10266086407384eb046e15740a2809709a9001e22f826f0d02001c12b863f09d617ec26b4033862e15ca003c007006201fc15f4031831a01a2003c34d0d02117c15d82e700ce0c34194831f086e150428d85250b26136c07085490ac219b42ac40058056008c22f826f007200140ec817d00fe0a2401880610d0201b412b834d00d201140fe8007031a150428280090a8e0afc083843702ae14a429284db04ea06ec01e8033007609b40e9855080db01fc21e8645031a0afa030c023005600e4002812708820d1c1218643054207aa002c45f00ba135426b852b09260014040807b00e2150406a8437076a1a041c18283033a154c2bb405d84721a241388283038e15fa002c1eb000a079c22f8437075a0ed43408551009a05240bd8009052a034c0c44005861a001404a82e506ae153c189854c807300ac011845f0cf600e402ac68b09ae12a424984370ae60c5c1898035069a03ac2bb4039804619ec015845f0072068412782430a820d1c06a8107088210dc2c781270a4a15d42488034807309bc0ec807f0062008c144817d0cf605a4015845f0c860b242f9829f061a03e415f833d086e043c0ed818d0a36148c07a843d0a5613f412b837f0406069416983ab0666107a018c22f045a070c0c880388057008c123802b0aba00c411e845f036201dc2a080d5020e015432181c30472154433d851c80ab00c411e81b100ee15040f580550ae6117c02e85250862154202ec10708be136c343855080ab08b4097822f022e068c03f803989a60afa01ac07b04ca1502018c241047a00c42b1809903d618cc12d822f045a11040648177025e143c16b81b9084a0b9405181fe8063026412d823d04de198c117822d087e11040f381eb019a089c09783ed04ae05aa015c2470aba090411e82190a7201742b14023806a066401a802300561574006857706420b9409180590b7e1574123845f04de150418d81150062024412c82750ac606ec11c85c300fe051c0eb8643057e015401c864480b3096c04c86128063091c22f8392804700ac011855d001a15dc19080310141010604c81e68047086429c823d01e6020c0c7854102be0e9c03e802b008215fc0c28023003211942bb4041822a0c6c0e9845f038e0ea4031869a80570c9c141834d00da16142a5802b03d206b2015c327069a15f42bb80610aba091c0158541020e02a4031805880570c9c112807b00560104049406d80c20a0c2bf834d064e117c02c806300f6190c2a081430b92041c10c855d00da0a740ef808b013a15dc18a84ac813b1574123854104de0da4092833b09aa169c070815b0ac6108c0e1813901a209b2045c2470afa02a42bb406d848e190c22f8239038e09c405a84d50aee14ac29f808a80c3026402cc08d009b050c0f54039824e095a01ac0350a82154403085250a46136c24884fd009a00e402c857706420b94091806d01230904070825d04b60ec2036c57705ca15442a0831b022a027c22f826f0ac602442d781bb03820a6c03684350c46110402a8233026e002419a80cf04aa0272048c563047a091c1168137012101662a880610a3614ac01a85410a4a124429184fd009a00e416e811b0636045404f857f097a136c22f82b306220df4161833d0882049c0e085af0496016201cc31b022a027c2bf845f074a00e406c8576813f09bc207858f04ae08f412080430ac5013603085210936154401a854108be)) (q (ReplayFast.packedGroup 6 0x163401185730aee0004190861302c207ea00bc0030afe004c0ac855108ce00542a08109063600142b586310aba001c2928491097a00640ec80a70011002e2bf84670006004c0ac80150a821544003852509220c6c1058109003a148c25884bd0a36164c0058639049a008c03280110162003c0418089052215dc1518016802302ac00840238416042418d80ef0bfe16342b9808300a50066105801d0256068403183710bfe06fc0a9808508fe05ca00ac0050ad6088c32c81d102da0022009c0050ad608840da40078afe119c002856b000e004a001c0050ad6098c0014013899e082c21b4003800a15ac0018007863600ba001c0030afe119c002856b01be150400385b103ca0d5c2a884cf0425001e002856b04020884003843680070064290849b0a4613f429284bd0922146c29585010afe00142b580150b6207941ab8551099e00bc002856b0b6207941ab8551038a04ec18d8109042a03940b9814f000615742bd8063002602bc00480830045000e10a846702120c6c01081c5027a054c00180650411005600c85210936148c27e8525097a124428d85010afe00142b582010446085c11085410aba154418d8109066e133c0e2801d027a000c04282c480070c6c233810906f60d6c2b982d50c22120c00184e1002a0d0c1ae80370aee0a340aa82f0802b0d6c1e183e1023e0fe41fb83650029006629284bd092215fc002856b067a0d0419f80190402088c10b82210a8215742a884cf038a04f4006828f0636042400e846701de044c057858d01fa15cc04180850aee0fe40288140801b00142b582210aa2085c2ae82230a8204ec0f180e50ae6184c21f8577001a060a00cc525097a124428d852b0afe119c002856b0b62079409d83570aa2133c0e280df0a820c6c0848215004205cc056814f0032079c03180af0106127c2ae802383ee06dc11e8461035100660a6801303cd005e0a08572802b0bc42bb4011803e040a007c131039e05442594007899e1542002c09b0022009c11c802b000a003c2a08107003200b400b85770046005408083b9075e058c0038563021a157410c81e901e6029424e805f0802143435440078022009c11c809b000e003c2a08107002a071c13b84d7095213542c9802d002e15dc0028101075e058c0118019005610fc03a80310aba062c1c740318cda163411e806304a608b402681a680470d6c00a802d001e150401380110046040200ac005005600542bf4023802e15dc0168019004e003c2a08107000e026c0088239038e0ebc13b84d509de0bfc041808904c1005e016800f0a820014015802700220b940b0801703ea10a4011803107720402018c57f0a2e04fc21d4017800a05840168027001e150408380070056026c00882390062184c00b84370c1a14942bf84db027e075200bc3b5002e1a02018c00502c20b940168027001e1504083800701360044031864300620c84214838b052e0ed42ed830a806305841728107013608e41828083015e12a426b827704e6071c11e857f027e083a016c019001e1504002802b061a035418a831b0aee03ac07d81af005a07f432182a905560a9405e805b07090066013800f0a82041c00380050056026c00882390aa2070408e84d7092610c42b980190aee0c842be82dd09860c6c03a84208033003c2a085510136009c08380110472047426b8493000a001c0158315086e133c00ac13f087d003e00380050056026c0088027047209bc03d81930aee16fc2a881c1001e057410d863500d604ec01882f90bb21a8c09681f9002a08f4102827109ae12e42498179086e006418780be80630c3419583290cf61822015c34d067a0044013823904de043c015855100661504088831b000a0d1c1aa82bf006a157401c8163006215fc2c281008073001401c823d047e158c11685d507b20f6c12980f7085100e618d809b04e60ac426a835b0b26147c0f9857701060b94185815b052e127201ac1e902ba10a41c686430d3500ce01585bf0aa100c609f84a28057009c19e801104de003c01586690a8100ae04d810f0d0e136427e821104de003c0b4831b000a196c1bd815d099e0b741ad8017827e005a013c02b0aa20044137800f0136070401385410132001412d815d03d6110421f813b00ea04fc18d81150afe133c2c783bd020a08f42b98563045a143c1178059037219fa015c09903d6009c2a08099002205240a18667008205ec0bf800504b6110421f82f705960b5c047813f02ea0a9c2bf83d307ae0f541c484290b0a07bc082822d0ac5009e01382250081009e137809900221544319800e8023009c0088005039615fc04d826f00f601fc3218541022205b414e8107005615440e9804f0aba0afc322834700ea00c42b182370c52043426a8577073e17840fa86a08063009c03d8541000a01fc321816d039615fc008829d0056154402782bf0c8a01d418d81d30aba041c090826f0222018c04d821d02ae070c11883af040e08340cd81ef0b4e0ce42ff80f1007e04d4044803d0aee0124156818080571504083807f04de05a4113815d08520e3415f864500ea0c6c247858f046e08f40e18562804f004400281cb0afe06840138541020e01fc0f5813b0542173c2b9808d0636123c2c78237047a158c0d1822d07d20b62013c1a1002200140e5857f0c6609142ae8201044a) (q (ReplayFast.packedGroup 3 0xd7c0614015800a15ac0c18024801f007c00d800e802700142b585630192009413c822e802307ac0018001001615440038525097a15fc08b81c5001b096c006400b800a15ac110861f00de079a001c001000a103c0e44001800a15ac001800108ee05ba000c003000a15ac00b8121022e0024000855d00e215ea000c003002a150418d857f002605642338551042a10dc29284bd0a36164c00b8121022e002402b813b0212008400580010032021c008800f0c2d00662b180050ad6060c0f880428003000c00b8121022e002400a85410afe119c009815900e2002c2b1817d0636154410a84370a4a1244291810901de) (ReplayFast.packedGroup 2 0x2856b0bbe00142b58001000600a42ae4003800202640018001001615440038525097a15fc00481a103ce07ac0e28001001900260018001001615440038525097a146c295839f0b26082c267857f08ce00142b581e704461504008800900ae07ac09d814d0026093431c800f0932134411d801504a2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2053708 : (runProg 5 (evenMask 217) (s2053708,get4 s2053708 0) p2053708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h58 h60 h89 h94 h106 h114 h125
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3927 u50 50) u114 114)
  have u67 := (R (R Z3928 u50 50) u114 114)
  have u90 := (R (R (R Z4028 u26 26) u50 50) u114 114)
  have u33 := (R (R Z4091 u50 50) u114 114)
  have u97 := (R (R Z4092 u50 50) u114 114)
  have u39 := (R (R Z4120 u50 50) u114 114)
  have u103 := (R (R Z4121 u50 50) u114 114)
  have u126 := (R (R (R Z4156 u50 50) u62 62) u114 114)
  have good : Claims4 f s2053708 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1394,Z2824,(R u1 Z15 1)⟩,⟨(R u106 (R u90 Z486 90) 106),Z1712,Z3319,(R u106 (R u90 Z486 90) 106)⟩,⟨Z764,Z2217,Z3784,Z764⟩,⟨Z1019,Z2480,(R (R Z4157 u50 50) u114 114),Z1019⟩⟩,⟨⟨Z161,(R u90 Z1431 90),Z2910,Z161⟩,⟨(R Z540 u67 67),Z1839,Z3413,(R Z540 u67 67)⟩,⟨Z801,(R u106 Z2251 106),Z3862,Z801⟩,⟨Z1121,Z2641,Z1121,Z1121⟩⟩,⟨⟨(R u7 Z336 7),Z1557,(R u126 (R (R (R Z3209 u94 94) u122 122) u125 125) 126),(R u7 Z336 7)⟩,⟨Z599,Z1905,Z3534,Z599⟩,⟨Z891,Z2344,(R (R Z3954 u50 50) u114 114),Z891⟩,⟨Z1193,Z2679,Z1193,Z1193⟩⟩,⟨⟨(R Z436 u89 89),Z1592,Z3272,(R Z436 u89 89)⟩,⟨(R Z701 u94 94),Z2054,Z3644,(R Z701 u94 94)⟩,⟨Z958,Z2386,Z4057,Z958⟩,⟨Z1228,Z2757,Z1228,Z1228⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1402,Z2839,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z503,(R (R Z1761 u97 97) u114 114),Z3329,Z503⟩,⟨Z771,Z2221,Z3806,Z771⟩,⟨(R Z1044 u5 5),(R u121 Z2525 121),(R Z1044 u5 5),(R Z1044 u5 5)⟩⟩,⟨⟨Z185,(R (R Z1469 u25 25) u61 61),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),Z185⟩,⟨Z546,Z1847,Z3434,Z546⟩,⟨Z809,(R u106 Z2262 106),Z3868,Z809⟩,⟨(R u7 Z1141 7),Z2645,(R u7 Z1141 7),(R u7 Z1141 7)⟩⟩,⟨⟨(R u71 Z361 71),Z1562,(R (R Z3234 u59 59) u61 61),(R u71 Z361 71)⟩,⟨Z631,(R u101 Z1936 101),Z3578,Z631⟩,⟨(R u90 Z904 90),(R u106 Z2362 106),Z3983,(R u90 Z904 90)⟩,⟨Z1198,(R (R Z2697 u114 114) u124 124),Z1198,Z1198⟩⟩,⟨⟨(R (R Z463 u26 26) u42 42),Z1598,(R u60 Z3282 60),(R (R Z463 u26 26) u42 42)⟩,⟨(R u7 Z723 7),(R u121 (R u106 Z2100 106) 121),Z3663,(R u7 Z723 7)⟩,⟨Z970,Z2409,Z4072,Z970⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z2783,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u60 Z1412 60),Z2865,(R u65 Z68 65)⟩,⟨(R Z519 u3 3),(R (R (R Z1791 u3 3) u33 33) u39 39),Z3339,(R Z519 u3 3)⟩,⟨Z775,Z2230,Z3826,Z775⟩,⟨Z1058,Z2594,Z1058,Z1058⟩⟩,⟨⟨Z260,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u121 Z3039 121),Z260⟩,⟨Z571,Z1867,Z3467,Z571⟩,⟨(R u65 Z847 65),(R u101 Z2304 101),Z3884,(R u65 Z847 65)⟩,⟨(R u71 Z1167 71),Z2653,(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z368 71),Z1566,(R Z3259 u125 125),(R u71 Z368 71)⟩,⟨Z641,(R u101 Z1941 101),Z3599,Z641⟩,⟨Z919,(R u126 Z2369 126),(R (R Z3993 u50 50) u114 114),Z919⟩,⟨Z1209,(R (R Z2722 u49 49) u61 61),Z1209,Z1209⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),Z1628,(R u126 Z3294 126),(R u106 (R u90 Z476 90) 106)⟩,⟨(R u71 Z739 71),(R (R u106 Z2164 106) u122 122),Z3719,(R u71 Z739 71)⟩,⟨Z980,(R Z2430 u103 103),Z4106,Z980⟩,⟨(R (R Z1363 u25 25) u59 59),(R u126 Z2799 126),(R (R Z1363 u25 25) u59 59),(R (R Z1363 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨Z141,(R u90 Z1422 90),Z2885,Z141⟩,⟨Z525,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3384,Z525⟩,⟨Z790,Z2241,Z3854,Z790⟩,⟨Z1097,(R (R Z2618 u49 49) u59 59),Z1097,Z1097⟩⟩,⟨⟨(R u71 Z320 71),Z1514,(R u126 Z3198 126),(R u71 Z320 71)⟩,⟨Z591,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3510,Z591⟩,⟨(R Z859 u89 89),(R u101 Z2320 101),Z3940,(R Z859 u89 89)⟩,⟨(R u71 Z1175 71),(R u60 Z2664 60),(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨(R u1 Z389 1),Z1584,Z3264,(R u1 Z389 1)⟩,⟨Z652,Z2028,Z3618,Z652⟩,⟨Z944,(R u126 (R u106 Z2374 106) 126),Z4034,Z944⟩,⟨Z1220,(R u101 Z2742 101),Z1220,Z1220⟩⟩,⟨⟨(R u106 Z481 106),Z1639,(R u126 Z3306 126),(R u106 Z481 106)⟩,⟨(R u71 Z748 71),(R (R u106 Z2169 106) u122 122),Z3758,(R u71 Z748 71)⟩,⟨Z996,Z2456,(R (R Z4147 u50 50) u114 114),Z996⟩,⟨(R Z1389 u89 89),Z2810,(R Z1389 u89 89),(R Z1389 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1399,(R Z2829 u39 39),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z493,(R (R (R Z1733 u33 33) u42 42) u50 50),Z3321,Z493⟩,⟨Z765,Z2218,Z3787,Z765⟩,⟨Z1020,Z2482,Z4164,Z1020⟩⟩,⟨⟨(R Z163 u3 3),(R u90 Z1432 90),(R u121 Z2936 121),(R Z163 u3 3)⟩,⟨(R Z541 u67 67),Z1843,Z3427,(R Z541 u67 67)⟩,⟨Z802,(R u106 Z2253 106),Z3863,Z802⟩,⟨(R Z1123 u94 94),Z2642,(R Z1123 u94 94),(R Z1123 u94 94)⟩⟩,⟨⟨(R u7 Z338 7),Z1558,Z3211,(R u7 Z338 7)⟩,⟨(R Z621 u5 5),(R u37 Z1907 37),Z3572,(R Z621 u5 5)⟩,⟨(R u90 Z892 90),(R (R Z2354 u42 42) u62 62),Z3972,(R u90 Z892 90)⟩,⟨Z1194,Z2680,Z1194,Z1194⟩⟩,⟨⟨Z440,Z1594,Z3273,Z440⟩,⟨(R Z703 u94 94),Z2056,Z3645,(R Z703 u94 94)⟩,⟨Z961,Z2388,(R (R Z4059 u50 50) u114 114),Z961⟩,⟨(R u90 Z1328 90),(R (R Z2775 u50 50) u62 62),(R u90 Z1328 90),(R u90 Z1328 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u60 Z1403 60),Z2843,(R u1 Z38 1)⟩,⟨Z509,Z1765,Z3333,Z509⟩,⟨Z772,Z2222,Z3811,Z772⟩,⟨(R Z1049 u5 5),(R u121 Z2529 121),(R Z1049 u5 5),(R Z1049 u5 5)⟩⟩,⟨⟨Z187,(R (R Z1470 u25 25) u61 61),(R u121 Z3036 121),Z187⟩,⟨Z548,Z1848,Z3437,Z548⟩,⟨Z811,(R u106 Z2264 106),Z3880,Z811⟩,⟨(R u7 Z1145 7),Z2646,(R u7 Z1145 7),(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 Z362 71),Z1563,Z3244,(R u71 Z362 71)⟩,⟨Z632,(R u101 Z1937 101),Z3579,Z632⟩,⟨(R u90 Z907 90),(R u126 Z2365 126),Z3984,(R u90 Z907 90)⟩,⟨Z1199,Z2700,Z1199,Z1199⟩⟩,⟨⟨(R u90 Z469 90),Z1600,(R u60 Z3283 60),(R u90 Z469 90)⟩,⟨Z728,(R u121 Z2106 121),Z3665,Z728⟩,⟨Z974,Z2414,(R (R Z4073 u50 50) u114 114),Z974⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R u126 Z2788 126),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u60 Z1413 60),Z2880,(R u65 Z69 65)⟩,⟨Z520,Z1799,Z3341,Z520⟩,⟨Z776,(R u60 Z2231 60),Z3828,Z776⟩,⟨Z1060,Z2601,Z1060,Z1060⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z1499 u89 89) u125 125),(R u121 Z3040 121),(R Z295 u69 69)⟩,⟨Z572,Z1868,Z3488,Z572⟩,⟨(R u65 Z849 65),(R u101 Z2307 101),Z3885,(R u65 Z849 65)⟩,⟨(R u71 Z1169 71),Z2654,(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z369 71),Z1568,(R Z3260 u125 125),(R u71 Z369 71)⟩,⟨Z644,Z2011,Z3613,Z644⟩,⟨Z922,(R u126 Z2371 126),Z3995,Z922⟩,⟨Z1212,(R u101 Z2729 101),Z1212,Z1212⟩⟩,⟨⟨(R u90 Z478 90),Z1629,Z3299,(R u90 Z478 90)⟩,⟨(R u71 Z742 71),(R (R u106 Z2166 106) u122 122),Z3722,(R u71 Z742 71)⟩,⟨Z992,(R Z2432 u103 103),(R (R Z4108 u50 50) u114 114),Z992⟩,⟨(R (R Z1364 u25 25) u59 59),(R Z2802 u114 114),(R (R Z1364 u25 25) u59 59),(R (R Z1364 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨Z153,(R u90 Z1423 90),Z2906,Z153⟩,⟨Z526,Z1818,Z3385,Z526⟩,⟨Z794,(R u60 Z2242 60),Z3858,Z794⟩,⟨Z1099,(R Z2619 u59 59),Z1099,Z1099⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1526 u26 26) u62 62),(R u126 (R (R Z3205 u122 122) u125 125) 126),(R u71 Z321 71)⟩,⟨Z594,(R u101 Z1891 101),Z3512,Z594⟩,⟨Z864,(R Z2325 u125 125),Z3945,Z864⟩,⟨Z1182,(R u60 Z2665 60),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z415 65),Z1585,(R u60 Z3269 60),(R u65 Z415 65)⟩,⟨Z659,Z2031,Z3619,Z659⟩,⟨Z945,Z2382,Z4038,Z945⟩,⟨Z1221,(R u101 Z2745 101),Z1221,Z1221⟩⟩,⟨⟨(R u106 (R u90 Z482 90) 106),(R Z1654 u94 94),Z3310,(R u106 (R u90 Z482 90) 106)⟩,⟨(R u71 Z749 71),Z2177,Z3760,(R u71 Z749 71)⟩,⟨Z998,Z2458,Z4152,Z998⟩,⟨(R Z1390 u89 89),Z2811,(R Z1390 u89 89),(R Z1390 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1400,Z2833,(R u65 Z21 65)⟩,⟨Z496,(R u106 Z1749 106),Z3322,Z496⟩,⟨Z768,Z2219,Z3789,Z768⟩,⟨Z1021,Z2483,Z1021,Z1021⟩⟩,⟨⟨Z181,(R u90 Z1434 90),(R u121 Z2937 121),Z181⟩,⟨(R Z544 u67 67),Z1845,Z3430,(R Z544 u67 67)⟩,⟨Z803,Z2258,Z3864,Z803⟩,⟨(R Z1124 u94 94),Z2643,(R Z1124 u94 94),(R Z1124 u94 94)⟩⟩,⟨⟨(R u7 Z341 7),Z1559,(R (R Z3232 u59 59) u61 61),(R u7 Z341 7)⟩,⟨Z628,(R u37 Z1908 37),Z3575,Z628⟩,⟨(R u90 Z895 90),(R u106 Z2356 106),(R (R Z3974 u50 50) u114 114),(R u90 Z895 90)⟩,⟨Z1195,Z2683,Z1195,Z1195⟩⟩,⟨⟨Z441,Z1595,Z3274,Z441⟩,⟨(R Z704 u94 94),(R u121 (R u106 Z2093 106) 121),Z3651,(R Z704 u94 94)⟩,⟨(R Z964 u67 67),Z2389,Z4061,(R Z964 u67 67)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R Z2779 u50 50) u62 62),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨Z61,(R u60 Z1404 60),Z2850,Z61⟩,⟨Z512,(R (R (R Z1787 u3 3) u33 33) u39 39),Z3334,Z512⟩,⟨Z773,Z2223,Z3820,Z773⟩,⟨Z1054,(R u121 Z2532 121),Z1054,Z1054⟩⟩,⟨⟨Z247,(R (R (R Z1495 u89 89) u94 94) u125 125),(R u121 Z3037 121),Z247⟩,⟨Z551,Z1852,Z3439,Z551⟩,⟨(R u65 Z840 65),(R Z2274 u124 124),Z3881,(R u65 Z840 65)⟩,⟨(R u71 Z1163 71),Z2647,(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z364 71),Z1564,Z3247,(R u71 Z364 71)⟩,⟨Z635,(R u101 Z1938 101),Z3589,Z635⟩,⟨(R Z913 u114 114),(R u126 (R u106 Z2367 106) 126),Z3987,(R Z913 u114 114)⟩,⟨Z1200,(R u37 Z2710 37),Z1200,Z1200⟩⟩,⟨⟨(R u106 Z470 106),Z1604,(R u126 Z3292 126),(R u106 Z470 106)⟩,⟨(R u71 Z733 71),(R u106 Z2144 106),Z3696,(R u71 Z733 71)⟩,⟨Z977,Z2420,Z4075,Z977⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R u126 Z2793 126),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u60 Z1414 60),Z2881,(R u65 Z70 65)⟩,⟨Z522,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3353,Z522⟩,⟨Z777,(R u60 Z2233 60),Z3829,Z777⟩,⟨(R Z1072 u69 69),(R (R Z2615 u49 49) u59 59),(R Z1072 u69 69),(R Z1072 u69 69)⟩⟩,⟨⟨(R Z296 u69 69),Z1502,(R u121 Z3041 121),(R Z296 u69 69)⟩,⟨Z573,Z1869,Z3489,Z573⟩,⟨(R u65 Z853 65),(R u101 Z2311 101),Z3886,(R u65 Z853 65)⟩,⟨(R u71 Z1171 71),(R u60 Z2655 60),(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z370 71),Z1572,(R Z3261 u125 125),(R u71 Z370 71)⟩,⟨(R Z647 u69 69),Z2025,Z3614,(R Z647 u69 69)⟩,⟨Z924,(R u126 (R u106 Z2372 106) 126),Z4001,Z924⟩,⟨Z1215,(R u101 Z2732 101),Z1215,Z1215⟩⟩,⟨⟨(R u106 Z479 106),Z1631,(R u126 Z3304 126),(R u106 Z479 106)⟩,⟨(R u71 Z745 71),(R (R u106 Z2167 106) u122 122),Z3724,(R u71 Z745 71)⟩,⟨Z994,(R Z2434 u103 103),Z4110,Z994⟩,⟨(R (R Z1365 u25 25) u59 59),Z2806,(R (R Z1365 u25 25) u59 59),(R (R Z1365 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨Z155,Z1426,Z2907,Z155⟩,⟨Z535,Z1825,Z3386,Z535⟩,⟨Z795,(R u60 Z2243 60),Z3860,Z795⟩,⟨Z1102,Z2627,Z1102,Z1102⟩⟩,⟨⟨(R u71 Z330 71),Z1553,(R u126 (R (R (R Z3206 u94 94) u122 122) u125 125) 126),(R u71 Z330 71)⟩,⟨Z596,(R u101 Z1901 101),Z3515,Z596⟩,⟨Z865,Z2329,Z3948,Z865⟩,⟨Z1187,Z2666,Z1187,Z1187⟩⟩,⟨⟨(R u65 Z418 65),Z1586,(R u60 Z3270 60),(R u65 Z418 65)⟩,⟨Z664,(R Z2033 u39 39),Z3620,Z664⟩,⟨Z947,Z2383,(R (R Z4044 u50 50) u114 114),Z947⟩,⟨Z1224,(R Z2748 u125 125),Z1224,Z1224⟩⟩,⟨⟨(R u90 Z483 90),(R Z1655 u94 94),(R Z3315 u124 124),(R u90 Z483 90)⟩,⟨(R u71 Z751 71),(R (R Z2191 u41 41) u59 59),Z3762,(R u71 Z751 71)⟩,⟨Z1001,Z2460,(R (R Z4153 u50 50) u114 114),Z1001⟩,⟨(R Z1391 u89 89),Z2813,(R Z1391 u89 89),(R Z1391 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u60 Z1401 60),Z2837,(R u65 Z31 65)⟩,⟨Z499,(R u106 Z1753 106),Z3328,Z499⟩,⟨Z770,Z2220,Z3792,Z770⟩,⟨Z1023,Z2487,Z1023,Z1023⟩⟩,⟨⟨Z182,(R Z1445 u124 124),(R u121 Z2942 121),Z182⟩,⟨(R Z545 u67 67),Z1846,Z3432,(R Z545 u67 67)⟩,⟨Z804,(R u106 Z2260 106),Z3866,Z804⟩,⟨(R Z1128 u94 94),Z2644,(R Z1128 u94 94),(R Z1128 u94 94)⟩⟩,⟨⟨(R u7 Z343 7),Z1560,(R (R Z3233 u59 59) u61 61),(R u7 Z343 7)⟩,⟨Z629,(R u37 Z1910 37),Z3577,Z629⟩,⟨(R u90 Z901 90),(R u126 (R u106 Z2361 106) 126),Z3980,(R u90 Z901 90)⟩,⟨Z1197,(R (R Z2695 u114 114) u124 124),Z1197,Z1197⟩⟩,⟨⟨Z451,Z1597,(R u60 Z3281 60),Z451⟩,⟨(R u7 Z716 7),(R u121 (R u106 Z2096 106) 121),Z3658,(R u7 Z716 7)⟩,⟨(R Z966 u67 67),Z2392,Z4071,(R Z966 u67 67)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R u126 Z2781 126),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1411,Z2859,(R u65 Z67 65)⟩,⟨(R Z515 u3 3),(R (R (R Z1788 u3 3) u33 33) u39 39),Z3335,(R Z515 u3 3)⟩,⟨Z774,(R u60 Z2229 60),Z3823,Z774⟩,⟨Z1056,(R (R Z2537 u97 97) u114 114),Z1056,Z1056⟩⟩,⟨⟨Z258,(R (R (R Z1496 u89 89) u94 94) u125 125),(R u121 Z3038 121),Z258⟩,⟨Z569,Z1865,Z3443,Z569⟩,⟨(R u65 Z843 65),(R u37 Z2278 37),Z3883,(R u65 Z843 65)⟩,⟨(R u71 Z1165 71),(R u60 Z2652 60),(R u71 Z1165 71),(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z365 71),Z1565,(R Z3258 u125 125),(R u71 Z365 71)⟩,⟨Z637,(R u101 Z1939 101),Z3596,Z637⟩,⟨Z917,(R u106 Z2368 106),Z3991,Z917⟩,⟨Z1201,(R u37 Z2716 37),Z1201,Z1201⟩⟩,⟨⟨(R u90 Z472 90),Z1606,(R u126 Z3293 126),(R u90 Z472 90)⟩,⟨(R u71 Z736 71),(R u106 Z2150 106),Z3716,(R u71 Z736 71)⟩,⟨Z979,Z2424,Z4078,Z979⟩,⟨Z1341,(R u126 Z2794 126),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u90 Z1421 90),Z2884,(R u65 Z71 65)⟩,⟨Z523,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3359,Z523⟩,⟨Z778,(R u60 Z2240 60),Z3830,Z778⟩,⟨Z1076,(R (R Z2616 u49 49) u59 59),Z1076,Z1076⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1503,(R u60 (R Z3077 u59 59) 60),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z579,(R u37 Z1876 37),Z3508,Z579⟩,⟨(R u65 Z856 65),(R u101 Z2317 101),Z3939,(R u65 Z856 65)⟩,⟨(R u71 Z1172 71),(R u60 Z2656 60),(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨Z387,Z1583,(R Z3263 u125 125),Z387⟩,⟨(R Z651 u69 69),Z2026,Z3616,(R Z651 u69 69)⟩,⟨Z926,(R u106 Z2373 106),(R (R Z4011 u50 50) u114 114),Z926⟩,⟨Z1217,(R u101 Z2736 101),Z1217,Z1217⟩⟩,⟨⟨(R u90 Z480 90),Z1632,(R u126 Z3305 126),(R u90 Z480 90)⟩,⟨(R u71 Z746 71),(R (R u106 Z2168 106) u122 122),Z3743,(R u71 Z746 71)⟩,⟨Z995,Z2435,(R (R Z4141 u50 50) u114 114),Z995⟩,⟨(R Z1388 u89 89),Z2807,(R Z1388 u89 89),(R Z1388 u89 89)⟩⟩⟩,⟨⟨⟨Z158,Z1428,Z2908,Z158⟩,⟨Z538,Z1836,Z3390,Z538⟩,⟨Z797,(R u106 Z2250 106),Z3861,Z797⟩,⟨Z1109,Z2639,Z1109,Z1109⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1554,(R u126 (R (R (R Z3207 u94 94) u122 122) u125 125) 126),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z598,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3519,Z598⟩,⟨(R (R Z889 u26 26) u50 50),Z2333,Z3952,(R (R Z889 u26 26) u50 50)⟩,⟨Z1189,(R u60 Z2667 60),Z1189,Z1189⟩⟩,⟨⟨(R u65 Z424 65),Z1588,(R u60 Z3271 60),(R u65 Z424 65)⟩,⟨Z671,(R Z2034 u39 39),Z3633,Z671⟩,⟨Z952,Z2385,Z4053,Z952⟩,⟨Z1227,Z2753,Z1227,Z1227⟩⟩,⟨⟨(R u106 (R u90 Z485 90) 106),(R Z1656 u94 94),Z3317,(R u106 (R u90 Z485 90) 106)⟩,⟨Z758,(R (R Z2193 u41 41) u59 59),Z3763,Z758⟩,⟨Z1011,Z2461,(R (R Z4154 u50 50) u114 114),Z1011⟩,⟨(R Z1393 u89 89),Z2815,(R Z1393 u89 89),(R Z1393 u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2053708 ok2053708)
